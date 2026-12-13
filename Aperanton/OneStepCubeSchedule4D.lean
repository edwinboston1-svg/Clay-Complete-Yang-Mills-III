/-
  Aperanton/OneStepCubeSchedule4D.lean -- THEOREM S FOR THE 24-FACE CUBE FIELD OF LANE ΕΥΚΥΚΛΙΑ:
  ONE FIXED NON-NEGATIVE TEST FUNCTION, EVERY RUNG, AND A SCHEDULE OF COUPLINGS, POSITIVE AND
  TENDING TO `+∞`, AT WHICH THE LATTICE VARIANCE FUNCTIONAL OF THE CUBE FIELD IS POSITIVE.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 8 (staked before this module, commit a67280a98a); second half of prediction S9.

  `cube_schedule_one_rung`, `cube_schedule_all_rungs`: the statements of `schedule_one_rung` and
     `schedule_all_rungs` with `plaqCubeCellField` in the place of `plaqCellField`.
  `carrier_cube_schedule_fit`: for the plaquette function of every carrier, a schedule with
     `0 < β_lat m`, `β_lat → +∞` and `0 < latVar` at the symbol at every rung.

  The cube field is the field of `ContinuumO4Restoration4D`: it is invariant under the 24
  permutations of the axes on a cubic torus (`plaqCubeCellField_ofPerm`).

  What is NOT in this module.  No bound for the normalised cube field; no limit; no rotation
  beyond the permutations that lane ΕΥΚΥΚΛΙΑ proved.  No term of `GroundedYangMills4D G L`.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepCubeInequality4D

set_option linter.style.header false
set_option maxSynthPendingDepth 3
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
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D

noncomputable section

section CubeSchedule

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THEOREM S ON ONE RUNG, FOR THE CUBE FIELD.** -/
theorem cube_schedule_one_rung {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ}
    (hs : IsCentralSym s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0) {a : ℝ}
    (ha : 0 < a) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) {k : ℕ} (hk : 1 ≤ k)
    (hlayer : ((k : ℝ) + 1) * a ≤ t₀) (vstar : Spacetime4) (hvpos : 0 < (x.1 vstar).re)
    (hvlayer : ⌊vstar 0 / a⌋ = (k : ℤ) + 1)
    (hroom : R + a * (2 * (k : ℝ) + 2) < (n : ℝ) * a) (B : ℝ) :
    ∃ β : ℝ, B ≤ β ∧ 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β N a
      (plaqCubeCellField s) R hR t₀ ht₀ x.1 hbdd hpos := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hak : 0 ≤ a * (k : ℝ) := mul_nonneg ha.le hk0
  have hcont : ∀ σ : Site4D N, Continuous (plaqCubeCellField (G := G) s σ) :=
    fun σ ↦ continuous_plaqCubeCellField hs.cont σ
  obtain ⟨y, hy⟩ : ∃ y : Sym, y = symShift (-(a * (k : ℝ))) x := ⟨_, rfl⟩
  have hxy : symShift (a * (k : ℝ)) y = x := by
    rw [hy, ← symShift_add, show a * (k : ℝ) + -(a * (k : ℝ)) = 0 by ring, symShift_zero]
  have hq : symShift (a * ((1 : ℕ) : ℝ)) y = symShift (a * (((1 - (k : ℤ) : ℤ)) : ℝ)) x := by
    rw [hy, ← symShift_add]
    congr 1
    push_cast
    ring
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
  have hreq : ∀ v : Spacetime4, 0 ≤ ((symShift (a * ((1 : ℕ) : ℝ)) y).1 v).re := by
    intro v
    rw [hqval, hyval]
    exact hre _
  have hR₁ : 0 < R + a * (k : ℝ) + a := by linarith
  have hhigh₁ : R + a * (k : ℝ) + a + ((2 : ℕ) : ℝ) * a < (n : ℝ) * a := by
    push_cast
    nlinarith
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
  have hσval : ((timeShiftSite (cellSite N a vstar) (1 - (k : ℤ))) 0).val = 2 := by
    rw [timeShiftSite_zero_coord, cellSite_apply, hvlayer, ← Int.cast_add,
      show (k : ℤ) + 1 + (1 - (k : ℤ)) = 2 by ring]
    have hv2 : ((((2 : ℤ) : ZMod (N 0)).val : ℕ) : ℤ) = 2 := by
      rw [ZMod.val_intCast]
      exact Int.emod_eq_of_lt (by norm_num) (by omega)
    omega
  have hcσ : 0 < cellCoeffR N a (symShift (a * ((1 : ℕ) : ℝ)) y).1
      (timeShiftSite (cellSite N a vstar) (1 - (k : ℤ))) := by
    rw [hq]
    show 0 < cellCoeffR N a (shiftFn (a * (((1 - (k : ℤ) : ℤ)) : ℝ)) x.1)
      (timeShiftSite (cellSite N a vstar) (1 - (k : ℤ)))
    rw [cellCoeffR_shiftFn ha, timeShiftSite_add_neg]
    exact cellCoeffR_pos ha x.1 hre vstar hvpos
  obtain ⟨β, hβB, hβ⟩ := cube_one_step_latVar_all_heights hN hev hN0 hn hs hs0 h1 ha hRy hty
    hlow k hhigh y hymem hk le_rfl (R + a * (k : ℝ) + a) hR₁ hb₁ hp₁ R hR hb₂ hp₂ hq2 hreq
    hhigh₁ hσval hcσ B
  refine ⟨β, hβB, ?_⟩
  rw [Aperanton.ClaySpecZeroPropagation4D.latVar_eq_conn hs.cont β hcont x R hR t₀ ht₀ hbdd hpos]
  rw [Aperanton.ClaySpecZeroPropagation4D.latVar_eq_conn hs.cont β hcont
    (symShift (a * (k : ℝ)) y) R hR (t₀ - a * (k : ℝ)) hty hb₂ hp₂, hxy] at hβ
  exact hβ

/-- **THEOREM S, THE SCHEDULE, FOR THE CUBE FIELD.** -/
theorem cube_schedule_all_rungs (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) {s : G → ℝ} (hs : IsCentralSym s)
    (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0) (x : Sym) {R t₀ : ℝ} (hR : 0 < R)
    (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) (B : ℕ → ℝ) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, B m ≤ β_lat m) ∧
      ∀ m : ℕ, 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s (β_lat m) (cube4 (N_lat m))
        (a_lat m) (plaqCubeCellField s) R hR t₀ ht₀ x.1 hbdd hpos := by
  have key : ∀ m : ℕ, ∃ β : ℝ, B m ≤ β ∧
      0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField s) R hR t₀ ht₀ x.1 hbdd hpos := by
    intro m
    obtain ⟨k, hk1, hlayer, v, hv, hvl⟩ := exists_layer_point (ha m) x hpos htight (h2 m)
    have hroom' : R + a_lat m * (2 * (k : ℝ) + 2) < (n m : ℝ) * a_lat m := by
      have e : a_lat m * (2 * (k : ℝ) + 2) = 2 * (((k : ℝ) + 1) * a_lat m) := by ring
      rw [e]
      linarith [hroom m]
    have hNm : ∀ μ : Fin 4, 3 ≤ cube4 (N_lat m) μ := fun μ ↦ by
      show 3 ≤ N_lat m
      have := hN0 m
      have := hn m
      omega
    have hevm : ∀ μ : Fin 4, 2 ∣ cube4 (N_lat m) μ := fun μ ↦ ⟨n m, hN0 m⟩
    exact cube_schedule_one_rung (N := cube4 (N_lat m)) hNm hevm (hN0 m) (hn m) hs hs0 h1
      (ha m) x hR ht₀ hbdd hpos hre hk1 hlayer v hv hvl hroom' (B m)
  choose β hβ using key
  exact ⟨β, fun m ↦ (hβ m).1, fun m ↦ (hβ m).2⟩

/-- **THE SCHEDULE FOR THE CUBE FIELD OF EVERY CARRIER, POSITIVE AND TENDING TO `+∞`.** -/
theorem carrier_cube_schedule_fit {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, 0 < β_lat m) ∧ Tendsto β_lat atTop atTop ∧
      ∀ m : ℕ, 0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd
        hpos := by
  obtain ⟨β_lat, hB, hV⟩ := cube_schedule_all_rungs N_lat n hN0 hn a_lat ha
    (isCentralSym_wilsonPlaq C) (integral_wilsonPlaq_eq_zero C) (wilsonPlaq_one_pos C).ne' x hR
    ht₀ hbdd hpos hre htight h2 hroom (fun m : ℕ ↦ (m : ℝ) + 1)
  refine ⟨β_lat, fun m ↦ ?_, ?_, hV⟩
  · have h0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h := hB m
    linarith
  · exact tendsto_atTop_mono hB
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

end CubeSchedule

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.cube_schedule_one_rung
#print axioms Aperanton.OneStep4D.cube_schedule_all_rungs
#print axioms Aperanton.OneStep4D.carrier_cube_schedule_fit
