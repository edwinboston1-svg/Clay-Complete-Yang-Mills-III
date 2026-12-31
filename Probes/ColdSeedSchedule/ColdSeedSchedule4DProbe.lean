/-
  ColdSeedSchedule4DProbe.lean -- the ACCEPTED side of the two-sided probe of
  Aperanton/ColdSeedSchedule4D.lean (slope page section 65).  The known answers K-1 to K-5, fixed
  on the page before any run.  It must elaborate with no error and no warning.
-/
import Aperanton.ColdSeedSchedule4D

set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.flexible false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagGapMesh
open Aperanton.CubeMeshContraction4D Aperanton.ColdScheduleGap4D
open Aperanton.ColdSeedSchedule4D

namespace Aperanton.ColdSeedSchedule4DProbe

noncomputable section

/-- K-1: `⌈2ℓ/t₀⌉₊ = 2` at `ℓ = 1`, `t₀ = 1`. -/
theorem k_1_ceil_base : ⌈(2 * 1 / 1 : ℝ)⌉₊ = 2 := by
  rw [show (2 * 1 / 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

/-- K-1: `⌈(R + 2t₀)/ℓ⌉₊ = 3` at `R = 1`, `t₀ = 1`, `ℓ = 1`. -/
theorem k_1_ceil_room : ⌈((1 + 2 * 1) / 1 : ℝ)⌉₊ = 3 := by
  rw [show ((1 + 2 * 1) / 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

/-- K-1: the base `8`, the half side `1024`, the spacing `1/8`, the room `128 > 3`. -/
theorem k_1_nums : 2 ^ (0 + 2 + 1) * 1 = 8 ∧ 2 ^ 7 * 8 = 1024 ∧ (2 : ℝ) * (1 / 8) ≤ 1 ∧
    (1024 : ℝ) * (1 / 8) = 128 ∧ (1 + 2 * 1 : ℝ) < 128 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- K-4: the rate is positive. -/
theorem k_4 {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < Real.log (20 / 17) / ℓ :=
  div_pos (Real.log_pos (by norm_num)) hℓ

/-- K-5: `m + 1 ≤ β₀ m < β_lat m` gives `β_lat → +∞`. -/
theorem k_5 {β₀ β_lat : ℕ → ℝ} (h0 : ∀ m : ℕ, (m : ℝ) + 1 ≤ β₀ m)
    (h : ∀ m : ℕ, β₀ m < β_lat m) : Tendsto β_lat atTop atTop :=
  tendsto_atTop_mono (fun m ↦ (h0 m).trans (h m).le)
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- K-2: the seeds `β₀ = 0`, `N₀ = 1` are cold for every carrier. -/
theorem k_2 {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    swapDefect4D G C.wilsonPlaq 0 1 ≤ 1 / 80 := by
  rw [swapDefect4D_beta_zero]
  norm_num

/-- K-2: so SS2 has an instance for every carrier: a schedule with positive couplings, a cold
base and a positive lattice variance. -/
theorem k_2_schedule {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    {κ r nb : ℕ → ℕ} (hr : ∀ m : ℕ, m + ⌈(R + 2 * t₀) / ℓ⌉₊ + 4 ≤ r m)
    (hnb : ∀ m : ℕ, nb m = 2 ^ (κ m + 1) * 1)
    (hbig : ∀ m : ℕ, 2 * ℓ ≤ (nb m : ℝ) * t₀)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ r m * nb m))
    {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, 0 < β_lat m) ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos :=
  cold_seed_schedule C (fun _ ↦ 0) (N₀ := fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ ↦ k_2 C) hℓ x hR
    ht₀ hbdd hpos hre htight hr hnb hbig N_lat hNlat ha

/-- K-3: on the schedule of SS4 the base is cold and the seed is hot, at one coupling. -/
theorem k_3 (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    {κ₀ : ℕ} (hκ : ⌈2 * ℓ / t₀⌉₊ ≤ κ₀)
    {r nb : ℕ → ℕ} (hr : ∀ m : ℕ, m + ⌈(R + 2 * t₀) / ℓ⌉₊ + 4 ≤ r m)
    (hnb : ∀ m : ℕ, nb m = 2 ^ (κ₀ + 1) * rungN M m)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ r m * nb m))
    {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) :
    ∃ β_lat : ℕ → ℝ, ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80 ∧
        1 / 80 < swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (rungN M m) ∧
        (rungN M m : ℝ) * a_lat m = ℓ / (2 : ℝ) ^ (κ₀ + 1) := by
  obtain ⟨β_lat, hgt, hcold, _⟩ := simple_seed_schedule L hM hℓ x hR ht₀ hbdd hpos hre htight
    hκ hr hnb N_lat hNlat ha
  exact ⟨β_lat, fun m ↦ ⟨hcold m, seed_hot_of_simple L hM hgt m,
    seed_physical_side ℓ (κ := fun _ ↦ κ₀) (fun m ↦ rungN_pos hM m) hnb ha m⟩⟩

/-- The statement forged in G-3 is false: SS5 is its negation. -/
theorem g_3_false (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {β_lat : ℕ → ℝ}
    (hgt : ∀ m : ℕ, Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M m < β_lat m)
    (m : ℕ) :
    ¬ swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (rungN M m) ≤ 1 / 80 :=
  not_le.mpr (seed_hot_of_simple L hM hgt m)

end Lattice

/-- SS1 under a short name: lean breaks the list of axioms of a long name after its first member,
and the runner keeps the line that holds the head of the list. -/
alias ss1 := seed_schedule_arith

/-- SS2 under a short name. -/
alias ss2 := cold_seed_schedule

/-- SS3 under a short name. -/
alias ss3 := seed_cube_meshContraction

/-- SS4 under a short name. -/
alias ss4 := simple_seed_schedule

/-- SS5 under a short name. -/
alias ss5 := seed_hot_of_simple

/-- SS6 under a short name. -/
alias ss6 := unboundedCold_seed_schedule

end

end Aperanton.ColdSeedSchedule4DProbe

#print axioms Aperanton.ColdSeedSchedule4DProbe.ss1
#print axioms Aperanton.ColdSeedSchedule4DProbe.ss2
#print axioms Aperanton.ColdSeedSchedule4DProbe.ss3
#print axioms Aperanton.ColdSeedSchedule4DProbe.ss4
#print axioms Aperanton.ColdSeedSchedule4DProbe.ss5
#print axioms Aperanton.ColdSeedSchedule4DProbe.ss6
#print axioms Aperanton.ColdSeedSchedule4DProbe.k_3
#print axioms Aperanton.ColdSeedSchedule4DProbe.g_3_false
