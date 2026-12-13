/-
  Aperanton/OneStepScheduleAll4D.lean -- THEOREM S: ONE FIXED NON-NEGATIVE TEST FUNCTION, EVERY
  RUNG, AND A SCHEDULE OF COUPLINGS AS LARGE AS ONE WISHES AT WHICH THE LATTICE VARIANCE
  FUNCTIONAL OF THE PLAQUETTE CELL FIELD IS POSITIVE.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 7 (staked before this module, commit 838a8a8d62); prediction S7.

  `exists_layer_point`: a symbol whose support reaches down to `t₀` exactly (it is positive at
     points of time below `t₀ + ε` for every `ε > 0`) is positive at a point of the lattice layer
     `⌊t₀ / a⌋`, for every spacing `a` with `2 a ≤ t₀`.
  `schedule_all_rungs`: for such a symbol with `0 ≤ Re x`, on cubic tori of side `2 n_m` with
     `n_m ≥ 8`, `2 a_m ≤ t₀` and `R + 2 t₀ < n_m a_m`: for every sequence `B` there is a schedule
     `β_lat` with `B m ≤ β_lat m` and `0 < latVar` at `x` at every rung, in the binder shape of
     the hypothesis `hV` of `OffDiagSchwingerCompactness4D.selfNorm_offDiag_variance_eq_one`.
  `carrier_schedule_all_rungs`: the same for the plaquette function of every carrier.

  What is NOT in this module.  The schedule is not tied to the spacing.  No bound for the
  normalised field; no limit.  No term of `GroundedYangMills4D G L`.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepSchedule4D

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

section ScheduleAll

/-- A symbol whose support reaches down to `t₀` is positive at a point of the lattice layer
`⌊t₀ / a⌋`. -/
lemma exists_layer_point {a : ℝ} (ha : 0 < a) (x : Sym) {t₀ : ℝ}
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : 2 * a ≤ t₀) :
    ∃ k : ℕ, 1 ≤ k ∧ ((k : ℝ) + 1) * a ≤ t₀ ∧
      ∃ v : Spacetime4, 0 < (x.1 v).re ∧ ⌊v 0 / a⌋ = (k : ℤ) + 1 := by
  have hK2 : (2 : ℤ) ≤ ⌊t₀ / a⌋ := by
    rw [Int.le_floor]
    push_cast
    rw [le_div_iff₀ ha]
    exact h2
  have hKle : ((⌊t₀ / a⌋ : ℤ) : ℝ) * a ≤ t₀ := by
    have h := Int.floor_le (t₀ / a)
    exact (le_div_iff₀ ha).mp h
  have hKlt : t₀ < a * (((⌊t₀ / a⌋ : ℤ) : ℝ) + 1) := by
    have h := Int.lt_floor_add_one (t₀ / a)
    have h' := (div_lt_iff₀ ha).mp h
    linarith [mul_comm a (((⌊t₀ / a⌋ : ℤ) : ℝ) + 1)]
  obtain ⟨v, hv, hvt⟩ := htight (a * (((⌊t₀ / a⌋ : ℤ) : ℝ) + 1) - t₀) (by linarith)
  have hvne : x.1 v ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hv
    exact lt_irrefl _ hv
  have hvlow := hpos v hvne
  have hfloor : ⌊v 0 / a⌋ = ⌊t₀ / a⌋ := by
    rw [Int.floor_eq_iff]
    constructor
    · calc ((⌊t₀ / a⌋ : ℤ) : ℝ) ≤ t₀ / a := Int.floor_le _
        _ ≤ v 0 / a := div_le_div_of_nonneg_right hvlow ha.le
    · rw [div_lt_iff₀ ha]
      linarith [mul_comm a (((⌊t₀ / a⌋ : ℤ) : ℝ) + 1)]
  have hk : (((⌊t₀ / a⌋ - 1).toNat : ℕ) : ℤ) = ⌊t₀ / a⌋ - 1 := Int.toNat_of_nonneg (by omega)
  have hkR : (((⌊t₀ / a⌋ - 1).toNat : ℕ) : ℝ) = ((⌊t₀ / a⌋ : ℤ) : ℝ) - 1 := by
    have h := congrArg (fun z : ℤ ↦ (z : ℝ)) hk
    push_cast at h
    exact h
  refine ⟨(⌊t₀ / a⌋ - 1).toNat, by omega, ?_, v, hv, ?_⟩
  · rw [hkR]
    linarith
  · rw [hfloor, hk]
    ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THEOREM S, THE SCHEDULE.** -/
theorem schedule_all_rungs (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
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
        (a_lat m) (plaqCellField s) R hR t₀ ht₀ x.1 hbdd hpos := by
  have key : ∀ m : ℕ, ∃ β : ℝ, B m ≤ β ∧
      0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β (cube4 (N_lat m)) (a_lat m)
        (plaqCellField s) R hR t₀ ht₀ x.1 hbdd hpos := by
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
    exact schedule_one_rung (N := cube4 (N_lat m)) hNm hevm (hN0 m) (hn m) hs hs0 h1 (ha m) x
      hR ht₀ hbdd hpos hre hk1 hlayer v hv hvl hroom' (B m)
  choose β hβ using key
  exact ⟨β, fun m ↦ (hβ m).1, fun m ↦ (hβ m).2⟩

/-- **THEOREM S FOR EVERY CARRIER.** -/
theorem carrier_schedule_all_rungs {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) (B : ℕ → ℝ) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, B m ≤ β_lat m) ∧
      ∀ m : ℕ, 0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos :=
  schedule_all_rungs N_lat n hN0 hn a_lat ha (isCentralSym_wilsonPlaq C)
    (integral_wilsonPlaq_eq_zero C) (wilsonPlaq_one_pos C).ne' x hR ht₀ hbdd hpos hre htight h2
    hroom B

end ScheduleAll

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.exists_layer_point
#print axioms Aperanton.OneStep4D.schedule_all_rungs
#print axioms Aperanton.OneStep4D.carrier_schedule_all_rungs
