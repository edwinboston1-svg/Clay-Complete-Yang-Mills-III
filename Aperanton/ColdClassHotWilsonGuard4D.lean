/-
  Aperanton/ColdClassHotWilsonGuard4D.lean

  A GUARD: A CLASS OF THEORIES THAT IS COLD AT A SIDE EXCLUDES WILSON'S THEORY AT EVERY COUPLING
  ABOVE THAT SIDE'S HOT THRESHOLD.

  The page: DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md,
  section 8 (staked at b6bdd2780d, 2026-11-21 18:03 EST, before this file existed).

  WHAT THIS FILE PROVES, for every `L : IsCompactConnectedSimpleLieGroup G`, every side `M` and
  every class `𝒜 : Set (SideTheory G)`, with
  `W β := wilsonTheory G L.carrier.continuous_wilsonPlaq β`:
    CG1 `exists_threshold_wilsonTheory_notMem_of_coldAt`:
        `ColdAt G 𝒜 M → ∃ b, ∀ β, b < β → 0 ≤ β → W β ∉ 𝒜`.
    CG2 `not_coldAt_of_unbounded_wilsonTheory_mem`:
        `(∀ B, ∃ β, B ≤ β ∧ 0 ≤ β ∧ W β ∈ 𝒜) → ¬ ColdAt G 𝒜 M`.
    CG3 `not_coldAt_of_forall_wilsonTheory_mem`:
        `(∀ β, 0 ≤ β → W β ∈ 𝒜) → ¬ ColdAt G 𝒜 M`.

  HOW IT BINDS THE LATTICE MEASURE.  `ColdAt G 𝒜 M` is `∀ T ∈ 𝒜, theoryDefect G T M ≤ 1 / 80`, and
  the defect of Wilson's theory is `swapDefect4D` (`theoryDefect_wilsonTheory`).

  WHAT IS CLASSICAL (`W = 0`).  The proof is two lines from `theoryDefect_wilsonTheory` and
  `SimpleLieMatrixReduction4D.exists_hot_threshold_of` (at a fixed side every large coupling is
  hot).  What is earned is the form: a class offered as cold at a side can be tested against it.

  WHAT THIS IS NOT.  It does not say that any particular class contains Wilson's theory at a hot
  coupling.  It shortens no open statement of the lattice half.  `(UNB)` is not proved.  The
  four-dimensional continuum gap is not proved.
  No sorry, no axiom, no native_decide.
-/
import Aperanton.GradedBridgeReduction4D
import Aperanton.SimpleLieMatrixReduction4D

set_option linter.style.header false
set_option autoImplicit false

namespace Aperanton.ColdClassHotWilsonGuard4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.GradedBridgeReduction4D Aperanton.SimpleLieMatrixReduction4D

/-- **CG1.**  If every member of the class `𝒜` is cold at the side `M`, then there is a coupling
    `b` above which Wilson's theory of `L` is not a member of `𝒜`. -/
theorem exists_threshold_wilsonTheory_notMem_of_coldAt
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} [NeZero M]
    {𝒜 : Set (SideTheory G)} (hcold : ColdAt G 𝒜 M) :
    ∃ b : ℝ, ∀ β : ℝ, b < β → 0 ≤ β →
      wilsonTheory G L.carrier.continuous_wilsonPlaq β ∉ 𝒜 := by
  obtain ⟨b, hb⟩ := exists_hot_threshold_of G L (Nat.pos_of_ne_zero (NeZero.ne M))
  refine ⟨b, fun β hβ hβ0 hmem ↦ ?_⟩
  have h1 : theoryDefect G (wilsonTheory G L.carrier.continuous_wilsonPlaq β) M ≤ 1 / 80 :=
    hcold _ hmem
  rw [theoryDefect_wilsonTheory G L.carrier.continuous_wilsonPlaq hβ0 M] at h1
  exact absurd h1 (not_le.mpr (hb β hβ))

/-- **CG2.**  A class that contains Wilson's theory of `L` on an unbounded set of couplings is
    cold at no side. -/
theorem not_coldAt_of_unbounded_wilsonTheory_mem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} [NeZero M]
    {𝒜 : Set (SideTheory G)}
    (hunb : ∀ B : ℝ, ∃ β : ℝ, B ≤ β ∧ 0 ≤ β ∧
      wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈ 𝒜) :
    ¬ ColdAt G 𝒜 M := by
  intro hcold
  obtain ⟨b, hb⟩ := exists_threshold_wilsonTheory_notMem_of_coldAt L hcold
  obtain ⟨β, hBβ, hβ0, hmem⟩ := hunb (b + 1)
  exact hb β (by linarith) hβ0 hmem

/-- **CG3.**  A class that contains Wilson's theory of `L` at every coupling is cold at no side. -/
theorem not_coldAt_of_forall_wilsonTheory_mem
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} [NeZero M]
    {𝒜 : Set (SideTheory G)}
    (hall : ∀ β : ℝ, 0 ≤ β → wilsonTheory G L.carrier.continuous_wilsonPlaq β ∈ 𝒜) :
    ¬ ColdAt G 𝒜 M :=
  not_coldAt_of_unbounded_wilsonTheory_mem L fun B ↦
    ⟨max B 0, le_max_left B 0, le_max_right B 0, hall _ (le_max_right B 0)⟩

end Aperanton.ColdClassHotWilsonGuard4D
