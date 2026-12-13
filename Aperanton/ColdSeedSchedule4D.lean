/-
  Aperanton/ColdSeedSchedule4D.lean -- A SCHEDULE FROM COLD SEEDS: THE BASE IS A DYADIC MULTIPLE OF
  THE SEED, THE COUPLING OF A RUNG IS TAKEN IN THE WINDOW ABOVE THE SEED'S COUPLING WHERE THE BASE
  IS COLD AND THE LATTICE VARIANCE IS NOT ZERO.  FOR A COMPACT CONNECTED SIMPLE GROUP THE SEEDS ARE
  THE LAST COLD COUPLINGS OF THE BOXES `13^m M`, THE BASE IS A FIXED MULTIPLE OF THE SEED, AND
  NOTHING IS ASSUMED.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 65 (staked at 198162dee0; its rows corrected at 17e858e580, 65.4; both before any run).
  Seat iii-6f, 2026-11-18.

   SS1   `seed_schedule_arith`: the arithmetic of a seed schedule.
   SS1b  `seed_physical_side`: `N₀ m · a_lat m = ℓ / 2^(κ m + 1)`.
   SS2   `cold_seed_schedule`: for a carrier and cold seeds, couplings above the seeds' with the
         base cold and `latVar > 0` at every rung.
   SS3   `seed_cube_meshContraction`: on it, the condition on `latVar` gives the relaxed gap field
         at the rate `log(20/17)/ℓ` and the mesh `ℓ`; with `hoffB`, `hrot` the conclusions of A3.
   SS4   `simple_seed_schedule`: for a compact connected simple group, the seeds
         `(lastColdOf G L (13^m M), 13^m M)` and the base `2^(κ₀ + 1) · 13^m M`, `κ₀` fixed; no
         hypothesis on (UNB), on `latVar`, or on a coupling being small; under (UNB) the couplings
         tend to `+∞`.
   SS5   `seed_hot_of_simple`: on that schedule the seed box is hot at the rung's coupling.
   SS6   `unboundedCold_seed_schedule`: under (UNB) there are cold seeds with `m + 1 ≤ β₀ m`, and
         every schedule above them has couplings that tend to `+∞`.

  WHAT IS NOT PROVED.  The condition on `latVar` ((V), (M)): the coupling of a rung is chosen
  after its torus.  `hoffB`, `hrot` for any schedule; (UNB); `hUrsell4_lb`; the corrected bundle.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdScheduleGap4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.ColdSeedSchedule4D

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

noncomputable section

/-! ## Part 1. The arithmetic of a seed schedule -/

/-- **SS1.** A positive base `nb m` with `2ℓ ≤ nb m · t₀`, doublings
`r m ≥ m + ⌈(R + 2t₀)/ℓ⌉₊ + 4`, the spacing `ℓ / nb m`: the spacing is positive and at most
`t₀ / 2`, the half side `2^(r m) · nb m` is at least `8` and leaves room for the reference
function, and the doublings tend to infinity. -/
theorem seed_schedule_arith {ℓ R t₀ : ℝ} (hℓ : 0 < ℓ)
    {r nb : ℕ → ℕ} (hnb_pos : ∀ m : ℕ, 0 < nb m)
    (hbig : ∀ m : ℕ, 2 * ℓ ≤ (nb m : ℝ) * t₀)
    (hr : ∀ m : ℕ, m + ⌈(R + 2 * t₀) / ℓ⌉₊ + 4 ≤ r m)
    {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) :
    (∀ m : ℕ, 0 < a_lat m) ∧ (∀ m : ℕ, 2 * a_lat m ≤ t₀) ∧
      (∀ m : ℕ, R + 2 * t₀ < ((2 ^ r m * nb m : ℕ) : ℝ) * a_lat m) ∧
      (∀ m : ℕ, 8 ≤ 2 ^ r m * nb m) ∧ Tendsto r atTop atTop := by
  have hnbR : ∀ m : ℕ, (0 : ℝ) < (nb m : ℝ) := fun m ↦ Nat.cast_pos.mpr (hnb_pos m)
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ by
    rw [ha m]
    exact div_pos hℓ (hnbR m)
  have h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀ := by
    intro m
    rw [ha m, ← mul_div_assoc, div_le_iff₀ (hnbR m)]
    linarith [hbig m]
  have hna : ∀ m : ℕ, ((2 ^ r m * nb m : ℕ) : ℝ) * a_lat m = (2 : ℝ) ^ r m * ℓ := fun m ↦ by
    have h := boxSide_mul ℓ (hnb_pos m)
    rw [ha m]
    push_cast
    rw [mul_assoc, h]
  have hpow_gt : ∀ m : ℕ, (r m : ℝ) < (2 : ℝ) ^ r m := fun m ↦ by
    exact_mod_cast (Nat.lt_two_pow_self : r m < 2 ^ r m)
  have hroom : ∀ m : ℕ, R + 2 * t₀ < ((2 ^ r m * nb m : ℕ) : ℝ) * a_lat m := by
    intro m
    rw [hna m]
    have hc : (R + 2 * t₀) / ℓ ≤ (⌈(R + 2 * t₀) / ℓ⌉₊ : ℝ) := Nat.le_ceil _
    have hk : (⌈(R + 2 * t₀) / ℓ⌉₊ : ℝ) ≤ (r m : ℝ) := by
      exact_mod_cast (show ⌈(R + 2 * t₀) / ℓ⌉₊ ≤ r m by have := hr m; omega)
    have h1 : (R + 2 * t₀) / ℓ < (2 : ℝ) ^ r m := by linarith [hpow_gt m]
    exact (div_lt_iff₀ hℓ).mp h1
  have hn8 : ∀ m : ℕ, 8 ≤ 2 ^ r m * nb m := by
    intro m
    have hk4 : 4 ≤ r m := by have := hr m; omega
    have hpow : 16 ≤ 2 ^ r m := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ r m := Nat.pow_le_pow_right (by decide) hk4
    exact le_trans (by norm_num) (hpow.trans (Nat.le_mul_of_pos_right _ (hnb_pos m)))
  have hr_top : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (show m ≤ r m by have := hr m; omega)) tendsto_id
  exact ⟨ha_pos, h2, hroom, hn8, hr_top⟩

/-- **SS1b. THE PHYSICAL SIDE OF THE SEED.**  With the base `2^(κ m + 1)` times the seed and the
spacing `ℓ / nb m`, the seed has the physical side `ℓ / 2^(κ m + 1)`. -/
theorem seed_physical_side (ℓ : ℝ) {κ N₀ nb : ℕ → ℕ} (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hnb : ∀ m : ℕ, nb m = 2 ^ (κ m + 1) * N₀ m)
    {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) (m : ℕ) :
    (N₀ m : ℝ) * a_lat m = ℓ / (2 : ℝ) ^ (κ m + 1) := by
  rw [ha m, hnb m]
  push_cast
  rw [div_mul_eq_div_div]
  exact boxSide_mul (ℓ / (2 : ℝ) ^ (κ m + 1)) (hN₀ m)

/-! ## Part 2. A schedule from cold seeds -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The condition of MC3 (`cube_meshContraction_of_cold`) on `latVar`, word for word, for the
doublings `k`. -/
def LatVarDecay {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (k : ℕ → ℕ) : Prop :=
  ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
    (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)

/-- **SS2. A SCHEDULE FROM COLD SEEDS.**  For a carrier and seeds `(β₀ m, N₀ m)` that are cold,
the base `nb m = 2^(κ m + 1) · N₀ m` with `2ℓ ≤ nb m · t₀`: couplings above the seeds' at which
the base is cold and the lattice variance of the cube field on the torus of the rung is
positive. -/
theorem cold_seed_schedule {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β₀ : ℕ → ℝ) {N₀ : ℕ → ℕ} (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hcold₀ : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β₀ m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    {κ r nb : ℕ → ℕ} (hr : ∀ m : ℕ, m + ⌈(R + 2 * t₀) / ℓ⌉₊ + 4 ≤ r m)
    (hnb : ∀ m : ℕ, nb m = 2 ^ (κ m + 1) * N₀ m)
    (hbig : ∀ m : ℕ, 2 * ℓ ≤ (nb m : ℝ) * t₀)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ r m * nb m))
    {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, β₀ m < β_lat m) ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos := by
  have hnb_pos : ∀ m : ℕ, 0 < nb m := fun m ↦ by
    rw [hnb m]
    exact Nat.mul_pos (Nat.two_pow_pos _) (hN₀ m)
  obtain ⟨ha_pos, h2, hroom, hn8, _⟩ := seed_schedule_arith (R := R) hℓ hnb_pos hbig hr ha
  have hex_eps : ∀ m : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, β₀ m < β → β < β₀ m + ε →
      swapDefect4D G C.wilsonPlaq β (nb m) < 1 / 80 := fun m ↦ by
    rw [hnb m]
    exact Aperanton.VerticalCurvatureConstruct.carrier_cold_open_interval_of_cold_box C
      (hcold₀ m) (κ m)
  choose ε_seq hε_pos hε_cold using hex_eps
  obtain ⟨β_lat, hβ_win, hV⟩ := Aperanton.OneStep4D.carrier_cube_schedule_near C N_lat
    (fun m ↦ 2 ^ r m * nb m) hNlat hn8 a_lat ha_pos x hR ht₀ hbdd hpos hre htight h2 hroom
    β₀ ε_seq hε_pos
  exact ⟨β_lat, fun m ↦ (hβ_win m).1,
    fun m ↦ (hε_cold m (β_lat m) (hβ_win m).1 (hβ_win m).2).le, hV⟩

/-- **SS3. THE RELAXED GAP FIELD AND A3 ON A SEED SCHEDULE.**  With seeds at nonnegative
couplings and a base that tends to infinity: on the schedule of SS2 the condition on `latVar`
gives the relaxed gap field at the rate `log(20/17)/ℓ` and the mesh `ℓ`, and with `hoffB` and
`hrot` the conclusions of A3. -/
theorem seed_cube_meshContraction {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β₀ : ℕ → ℝ) (hβ₀ : ∀ m : ℕ, 0 ≤ β₀ m) {N₀ : ℕ → ℕ} (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hcold₀ : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β₀ m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    {κ r nb : ℕ → ℕ} (hr : ∀ m : ℕ, m + ⌈(R + 2 * t₀) / ℓ⌉₊ + 4 ≤ r m)
    (hnb : ∀ m : ℕ, nb m = 2 ^ (κ m + 1) * N₀ m)
    (hbig : ∀ m : ℕ, 2 * ℓ ≤ (nb m : ℝ) * t₀) (hnb_top : Tendsto nb atTop atTop)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ r m * nb m))
    {a_lat : ℕ → ℝ} (ha : ∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, β₀ m < β_lat m) ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      (∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos) ∧
      (LatVarDecay C N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos r →
        MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos)
          (Real.log (20 / 17) / ℓ) ℓ) ∧
      ∀ C₀ : ℝ, 1 ≤ C₀ → (∀ v : Spacetime4, (x.1 v).im = 0) →
        CubeOffBound C N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos C₀ →
        CubeRotLimit C N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos →
        LatVarDecay C N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos r →
        CubeLawsGap C N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos C₀
          (Real.log (20 / 17) / ℓ) := by
  have hnb_pos : ∀ m : ℕ, 0 < nb m := fun m ↦ by
    rw [hnb m]
    exact Nat.mul_pos (Nat.two_pow_pos _) (hN₀ m)
  obtain ⟨_, _, _, _, hr_top⟩ := seed_schedule_arith (R := R) hℓ hnb_pos hbig hr ha
  obtain ⟨β_lat, hβgt, hcold, hV⟩ := cold_seed_schedule C β₀ hN₀ hcold₀ hℓ x hR ht₀ hbdd hpos
    hre htight hr hnb hbig N_lat hNlat ha
  have hβ : ∀ m : ℕ, 0 < β_lat m := fun m ↦ lt_of_le_of_lt (hβ₀ m) (hβgt m)
  refine ⟨β_lat, hβgt, hcold, hV, fun hdecay ↦ ?_, fun C₀ hC₀ hf_im hoffB hrot hdecay ↦ ?_⟩
  · exact cube_meshContraction_boxSchedule C N_lat a_lat β_lat hβ R hR t₀ ht₀ x.1 hbdd hpos hV
      r nb hnb_pos hnb_top hr_top hNlat hℓ ha hcold hdecay
  · exact carrier_cube_laws_gap_boxSchedule C N_lat a_lat β_lat hβ R hR t₀ ht₀ x.1 hf_im hbdd
      hpos hV C₀ hC₀ hoffB hrot r nb hnb_pos hnb_top hr_top hNlat hℓ ha hcold hdecay

/-! ## Part 3. The seeds of a compact connected simple group -/

/-- **SS4. THE SEED SCHEDULE OF A COMPACT CONNECTED SIMPLE GROUP.**  The seeds are the last cold
couplings of the boxes `rungN M m = 13^m M`; the base is `2^(κ₀ + 1)` times the seed, `κ₀` fixed
with `⌈2ℓ/t₀⌉₊ ≤ κ₀`.  Nothing is assumed on (UNB), on `latVar`, or on a coupling being small:
the couplings are above the seeds', the base is cold, `latVar > 0`; the condition on `latVar`
gives the relaxed gap field, and with `hoffB`, `hrot` the conclusions of A3; under (UNB) the
couplings tend to `+∞`. -/
theorem simple_seed_schedule (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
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
    ∃ β_lat : ℕ → ℝ,
      (∀ m : ℕ, Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M m < β_lat m) ∧
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      (∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField L.carrier.wilsonPlaq)
        R hR t₀ ht₀ x.1 hbdd hpos) ∧
      (LatVarDecay L.carrier N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos r →
        MeshContraction (cubeFam L.carrier N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos)
          (Real.log (20 / 17) / ℓ) ℓ) ∧
      (∀ C₀ : ℝ, 1 ≤ C₀ → (∀ v : Spacetime4, (x.1 v).im = 0) →
        CubeOffBound L.carrier N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos C₀ →
        CubeRotLimit L.carrier N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos →
        LatVarDecay L.carrier N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos r →
        CubeLawsGap L.carrier N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos C₀
          (Real.log (20 / 17) / ℓ)) ∧
      (Aperanton.UnboundedCold.UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) →
        Tendsto β_lat atTop atTop) := by
  have hrung : ∀ m : ℕ, 0 < rungN M m := fun m ↦ rungN_pos hM m
  have hpow_le : ∀ m : ℕ, 2 ^ (κ₀ + 1) ≤ nb m := fun m ↦ by
    rw [hnb m]
    exact Nat.le_mul_of_pos_right _ (hrung m)
  have hbig : ∀ m : ℕ, 2 * ℓ ≤ (nb m : ℝ) * t₀ := by
    intro m
    have h1 : κ₀ + 1 < 2 ^ (κ₀ + 1) := Nat.lt_two_pow_self
    have h3 : ⌈2 * ℓ / t₀⌉₊ ≤ nb m :=
      hκ.trans ((Nat.le_succ κ₀).trans (h1.le.trans (hpow_le m)))
    have hc : 2 * ℓ / t₀ ≤ (⌈2 * ℓ / t₀⌉₊ : ℝ) := Nat.le_ceil _
    have hk : (⌈2 * ℓ / t₀⌉₊ : ℝ) ≤ (nb m : ℝ) := by exact_mod_cast h3
    exact (div_le_iff₀ ht₀).mp (hc.trans hk)
  have hnb_top : Tendsto nb atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ ?_) (Aperanton.UnboundedCold.tendsto_rungN hM)
    show rungN M m ≤ nb m
    rw [hnb m]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  obtain ⟨β_lat, hβgt, hcold, hV, hmesh, hlaws⟩ := seed_cube_meshContraction L.carrier
    (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M)
    (fun m ↦ (Aperanton.SimpleLieMatrixReduction4D.lastColdOf_pos G L (hrung m)).le)
    hrung
    (fun m ↦ (Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L (hrung m)).le)
    hℓ x hR ht₀ hbdd hpos hre htight (κ := fun _ ↦ κ₀) hr hnb hbig hnb_top N_lat hNlat ha
  refine ⟨β_lat, hβgt, hcold, hV, hmesh, hlaws, fun hU ↦ ?_⟩
  exact tendsto_atTop_mono (fun m ↦ (hβgt m).le)
    ((Aperanton.UnboundedCold.unboundedCold_iff_tendsto_lastColdScheduleOf G L hM).mp hU)

/-- **SS5.** Above the last cold coupling of the seed, the seed box is hot. -/
theorem seed_hot_of_simple (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    {β_lat : ℕ → ℝ}
    (h : ∀ m : ℕ, Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M m < β_lat m)
    (m : ℕ) :
    1 / 80 < swapDefect4D G L.carrier.wilsonPlaq (β_lat m) (rungN M m) :=
  Aperanton.SimpleLieMatrixReduction4D.hot_above_lastColdOf G L (rungN_pos hM m) (h m)

/-! ## Part 4. The seeds of (UNB) -/

omit [T2Space G] [SecondCountableTopology G] in
/-- **SS6.** Under (UNB) there are cold seeds with `m + 1 ≤ β₀ m`; every sequence of couplings
above them tends to `+∞`. -/
theorem unboundedCold_seed_schedule {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hU : Aperanton.UnboundedCold.UnboundedCold (swapDefect4D G C.wilsonPlaq)) :
    ∃ (β₀ : ℕ → ℝ) (N₀ : ℕ → ℕ), (∀ m : ℕ, (m : ℝ) + 1 ≤ β₀ m) ∧ (∀ m : ℕ, 0 < N₀ m) ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β₀ m) (N₀ m) ≤ 1 / 80) ∧
      ∀ β_lat : ℕ → ℝ, (∀ m : ℕ, β₀ m < β_lat m) → Tendsto β_lat atTop atTop := by
  have hseed : ∀ m : ℕ, ∃ (β : ℝ) (N : ℕ), (m : ℝ) + 1 ≤ β ∧ 0 < N ∧
      swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 := by
    intro m
    obtain ⟨β, hβ, N, hN, hc⟩ := hU ((m : ℝ) + 1)
    exact ⟨β, N, hβ, hN, hc⟩
  choose β₀ N₀ h1 h2 h3 using hseed
  refine ⟨β₀, N₀, h1, h2, h3, fun β_lat h ↦ ?_⟩
  exact tendsto_atTop_mono (fun m ↦ (h1 m).trans (h m).le)
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)

end Lattice

end

end Aperanton.ColdSeedSchedule4D

#print axioms Aperanton.ColdSeedSchedule4D.seed_schedule_arith
#print axioms Aperanton.ColdSeedSchedule4D.seed_physical_side
#print axioms Aperanton.ColdSeedSchedule4D.cold_seed_schedule
#print axioms Aperanton.ColdSeedSchedule4D.seed_cube_meshContraction
#print axioms Aperanton.ColdSeedSchedule4D.simple_seed_schedule
#print axioms Aperanton.ColdSeedSchedule4D.seed_hot_of_simple
#print axioms Aperanton.ColdSeedSchedule4D.unboundedCold_seed_schedule
