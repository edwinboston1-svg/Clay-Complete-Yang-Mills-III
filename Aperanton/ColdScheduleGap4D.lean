/-
  Aperanton/ColdScheduleGap4D.lean -- (T) COMPOSED WITH A3: THE CONCLUSIONS OF A3 FROM COLD BOXES;
  THE SCHEDULE WHOSE SPACING IS DEFINED BY ITS COLD BOX; THE UNCONDITIONAL SCHEDULE OF A COMPACT
  CONNECTED SIMPLE GROUP; THE DOUBLINGS FREE AT A RUNG.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 63 (staked at 40d7809e12 and cceaa84d10, before any code and before any run).  Seat
  iii-6f, 2026-11-18.

   CG1  `decay_of_floor`: `0 ≤ ρ`, `0 < c ≤ 1`, `c ≤ V`, `ρ m ≤ (c m)^m / (m + 1)` give
        `ρ m · (V m)⁻¹^p → 0` for every `p`.
   CG2  `exists_doublings`: for `0 < c`, doublings from some `K₀` on have
        `(17/20)^(2^(k m)) ≤ (c m)^m / (m + 1)` and tend to infinity.
   CG3  `cubeLawsGap_of_mesh`: ML5 in the abbreviations `CubeOffBound`, `CubeRotLimit`,
        `CubeLawsGap`.
   CG4  `carrier_cube_laws_gap_of_cold`: ML5 after MC3, at the rate `log(20/17)/ℓ`.
   CG5  `cube_meshContraction_boxSchedule`, `carrier_cube_laws_gap_boxSchedule`: the schedule with
        `a_lat m = ℓ / N₀ m` and the mesh `ℓ`.
   CG6  `simple_cube_meshContraction_lastCold`: along the unconditional schedule of a compact
        connected simple group, from `latVar > 0` and the condition on `latVar` alone.
   CG7  `simple_cube_laws_gap_lastCold`: the conclusions of A3 on that schedule.
   CG8  `unboundedCold_cube_meshContraction`: MC3 on the schedule of `ColdBaseSchedule4D`, under
        (UNB).

  WHAT IS NOT PROVED.  The floor of `latVar` at a rung ((V), (M)); `latVar > 0` along the
  unconditional schedule; `hoffB`, `hrot` for any schedule; that the couplings of the
  unconditional schedule tend to `+∞` ((UNB)); `hUrsell4_lb`; the corrected bundle.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CubeMeshContraction4D
import Aperanton.UnboundedColdCouplings4D
import Aperanton.ColdBaseSchedule4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.ColdScheduleGap4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap
open Aperanton.OffDiagOSDatum Aperanton.OSRealTime Aperanton.OffDiagTimeGap
open Aperanton.OffDiagGapMesh
open Aperanton.CubeMeshContraction4D

noncomputable section

/-! ## Part 1. Real sequences: the doublings are free at a rung -/

/-- **CG1. THE CONDITION ON THE VARIANCE FROM A FLOOR.**  If the variance `V m` has a floor
`c m ∈ (0, 1]` and the error `ρ m` is at most `(c m)^m / (m + 1)`, then `ρ m · (V m)⁻¹^p → 0` for
every `p`. -/
theorem decay_of_floor {ρ V c : ℕ → ℝ} (hρ0 : ∀ m : ℕ, 0 ≤ ρ m) (hc : ∀ m : ℕ, 0 < c m)
    (hc1 : ∀ m : ℕ, c m ≤ 1) (hV : ∀ m : ℕ, c m ≤ V m)
    (hρ : ∀ m : ℕ, ρ m ≤ c m ^ m / ((m : ℝ) + 1)) (p : ℕ) :
    Tendsto (fun m : ℕ ↦ ρ m * (V m)⁻¹ ^ p) atTop (𝓝 0) := by
  have hlim : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero' (Filter.Eventually.of_forall fun m ↦ ?_) ?_ hlim
  · exact mul_nonneg (hρ0 m) (pow_nonneg (inv_nonneg.mpr ((hc m).le.trans (hV m))) p)
  · filter_upwards [eventually_ge_atTop p] with m hm
    have hVpos : 0 < V m := lt_of_lt_of_le (hc m) (hV m)
    have hinv : (V m)⁻¹ ≤ (c m)⁻¹ := inv_anti₀ (hc m) (hV m)
    have h1 : (V m)⁻¹ ^ p ≤ (c m)⁻¹ ^ p := pow_le_pow_left₀ (inv_nonneg.mpr hVpos.le) hinv p
    have hcc : c m * (c m)⁻¹ = 1 := mul_inv_cancel₀ (hc m).ne'
    have hcinv1 : 1 ≤ (c m)⁻¹ := by
      have h0 : 0 < (c m)⁻¹ := inv_pos.mpr (hc m)
      have h7 : 0 ≤ (1 - c m) * (c m)⁻¹ := mul_nonneg (sub_nonneg.mpr (hc1 m)) h0.le
      have h8 : (1 - c m) * (c m)⁻¹ = (c m)⁻¹ - 1 := by rw [sub_mul, one_mul, hcc]
      linarith
    have h2 : (c m)⁻¹ ^ p ≤ (c m)⁻¹ ^ m := pow_le_pow_right₀ hcinv1 hm
    have h3 : ρ m * (V m)⁻¹ ^ p ≤ ρ m * (c m)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (hρ0 m)
    have h4 : ρ m * (c m)⁻¹ ^ m ≤ c m ^ m / ((m : ℝ) + 1) * (c m)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_right (hρ m) (pow_nonneg (inv_nonneg.mpr (hc m).le) m)
    have h6 : c m ^ m * (c m)⁻¹ ^ m = 1 := by
      rw [← mul_pow, hcc, one_pow]
    have h5 : c m ^ m / ((m : ℝ) + 1) * (c m)⁻¹ ^ m = 1 / ((m : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, h6]
    exact (h3.trans h4).trans (le_of_eq h5)

/-- **CG2. THE DOUBLINGS.**  For a positive sequence `c` there is `K₀` such that every schedule of
doublings `k ≥ K₀` has `(17/20)^(2^(k m)) ≤ (c m)^m / (m + 1)` at every rung and tends to
infinity. -/
theorem exists_doublings {c : ℕ → ℝ} (hc : ∀ m : ℕ, 0 < c m) :
    ∃ K₀ : ℕ → ℕ, ∀ k : ℕ → ℕ, (∀ m : ℕ, K₀ m ≤ k m) →
      (∀ m : ℕ, (17 / 20 : ℝ) ^ (2 ^ k m) ≤ c m ^ m / ((m : ℝ) + 1)) ∧
        Tendsto k atTop atTop := by
  have hlim : Tendsto (fun n : ℕ ↦ (17 / 20 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (17 / 20 : ℝ) ^ n ≤ c m ^ m / ((m : ℝ) + 1) := by
    intro m
    have hε : 0 < c m ^ m / ((m : ℝ) + 1) := div_pos (pow_pos (hc m) m) (by positivity)
    have hev : ∀ᶠ n : ℕ in atTop, (17 / 20 : ℝ) ^ n ≤ c m ^ m / ((m : ℝ) + 1) :=
      hlim.eventually (eventually_le_nhds hε)
    exact eventually_atTop.mp hev
  choose n₀ hn₀ using hex
  refine ⟨fun m ↦ max m (n₀ m), fun k hk ↦ ⟨fun m ↦ ?_, ?_⟩⟩
  · have h1 : n₀ m ≤ k m := le_trans (le_max_right m (n₀ m)) (hk m)
    have h2 : k m < 2 ^ k m := Nat.lt_two_pow_self
    exact hn₀ m (2 ^ k m) (le_trans h1 h2.le)
  · exact tendsto_atTop_mono (fun m ↦ le_trans (le_max_left m (n₀ m)) (hk m)) tendsto_id

/-! ## Part 2. The schedule whose spacing is defined by its cold box -/

/-- The spacing `ℓ / N₀` is positive. -/
lemma boxSpacing_pos {ℓ : ℝ} (hℓ : 0 < ℓ) {N₀ : ℕ} (hN₀ : 0 < N₀) : 0 < ℓ / (N₀ : ℝ) :=
  div_pos hℓ (Nat.cast_pos.mpr hN₀)

/-- The spacings `ℓ / N₀ m` tend to `0` when the sides tend to infinity. -/
lemma boxSpacing_tendsto (ℓ : ℝ) {N₀ : ℕ → ℕ} (hN₀ : Tendsto N₀ atTop atTop) :
    Tendsto (fun m : ℕ ↦ ℓ / (N₀ m : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ ↦ (N₀ m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN₀
  exact Tendsto.div_atTop tendsto_const_nhds h

/-- The physical side of the box is `ℓ`. -/
lemma boxSide_mul (ℓ : ℝ) {N₀ : ℕ} (hN₀ : 0 < N₀) : (N₀ : ℝ) * (ℓ / (N₀ : ℝ)) = ℓ := by
  have h : (N₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN₀).ne'
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ ℓ h

/-- The mesh `ℓ` is `N₀` lattice steps. -/
lemma boxMesh (ℓ : ℝ) {N₀ : ℕ} (hN₀ : 0 < N₀) : ℓ = ℓ / (N₀ : ℝ) * (N₀ : ℝ) := by
  have h : (N₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN₀).ne'
  exact (div_mul_cancel₀ ℓ h).symm

/-- The physical side of the torus is `2 · 2^(k m) · ℓ`, and it tends to infinity with the
doublings. -/
lemma boxIR {ℓ : ℝ} (hℓ : 0 < ℓ) {k N₀ : ℕ → ℕ} (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hk : Tendsto k atTop atTop) {N_lat : ℕ → ℕ}
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m)) {a_lat : ℕ → ℝ}
    (ha : ∀ m : ℕ, a_lat m = ℓ / (N₀ m : ℝ)) :
    Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop := by
  have hlow : ∀ m : ℕ, (k m : ℝ) * ℓ ≤ (N_lat m : ℝ) * a_lat m := by
    intro m
    have h := boxSide_mul ℓ (hN₀ m)
    have e : (N_lat m : ℝ) * a_lat m = 2 * ((2 : ℝ) ^ k m * ℓ) := by
      rw [hNlat m, ha m]
      push_cast
      linear_combination (2 * (2 : ℝ) ^ k m) * h
    have hpow : (k m : ℝ) < (2 : ℝ) ^ k m := by
      exact_mod_cast (Nat.lt_two_pow_self : k m < 2 ^ k m)
    have h3 : (k m : ℝ) * ℓ ≤ (2 : ℝ) ^ k m * ℓ := mul_le_mul_of_nonneg_right hpow.le hℓ.le
    have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ k m * ℓ := by positivity
    rw [e]
    linarith
  have hk' : Tendsto (fun m : ℕ ↦ (k m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  exact tendsto_atTop_mono hlow (hk'.atTop_mul_const hℓ)

/-! ## Part 3. A3 after MC3 -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The hypothesis `hoffB` of ML5 (`carrier_cube_laws_gap_ball_mesh`), word for word. -/
def CubeOffBound {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (C₀ : ℝ) : Prop :=
  ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
      y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
      |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
        C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))

/-- The hypothesis `hrot` of ML5, word for word. -/
def CubeRotLimit {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) : Prop :=
  ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
    Tendsto (fun m : ℕ ↦
      latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k
          (schwartzO4N k
            (Aperanton.ContinuumO4Restoration4D.rot01Orthogonal (3 / 5) (4 / 5) (by norm_num))
            F.1) -
        latticeSchwinger C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k F.1)
      atTop (𝓝 0)

/-- The conclusion of ML5 at the rate `Δ`, word for word. -/
def CubeLawsGap {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (C₀ Δ : ℝ) : Prop :=
  ∃ ν : ℕ → ℕ, StrictMono ν ∧
    ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
      (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
        Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
          (cube4 (N_lat (ν j))) (a_lat (ν j))
          (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
      OffDiagLimitLaws C₀ S ∧
      (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
        S n (offDiagO4N n Q F) = S n F) ∧
      EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
      (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
        (∀ x : SpacetimeN r, (F.1 x).im = 0) → (S r F).im = 0) ∧
      ∃ hS : OffDiagOSHyp S,
        Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
        ∃ ψ : OSHilbert (osDataOfOffDiag hS),
          inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0

/-- **CG3.** ML5 in the three abbreviations. -/
theorem cubeLawsGap_of_mesh {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : CubeOffBound C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos C₀)
    (hrot : CubeRotLimit C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos)
    {Δ δ : ℝ} (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hgapV : MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos) Δ δ) :
    CubeLawsGap C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos C₀ Δ :=
  carrier_cube_laws_gap_ball_mesh C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
    hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hδ hgapV

/-- **CG4. A3 FROM COLD BOXES.**  ML5 after MC3: on `hoffB`, `hrot`, one cold box of physical side
at most `ℓ` at every rung, a mesh of whole lattice steps and the condition on `latVar`, the
conclusions of A3 at the rate `log(20/17)/ℓ`. -/
theorem carrier_cube_laws_gap_of_cold {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 < β_lat m)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : CubeOffBound C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos C₀)
    (hrot : CubeRotLimit C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ)
    {δ : ℝ} (hδ : 0 < δ) (hmesh : ∀ m : ℕ, ∃ q : ℕ, δ = a_lat m * (q : ℝ))
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) :
    CubeLawsGap C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos C₀
      (Real.log (20 / 17) / ℓ) := by
  have hℓpos : 0 < ℓ :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (hN₀ 0)) (ha_pos 0)) (hℓ 0)
  have hΔ : 0 < Real.log (20 / 17) / ℓ := div_pos (Real.log_pos (by norm_num)) hℓpos
  have hN_even : ∀ m : ℕ, Even (N_lat m) := fun m ↦
    ⟨2 ^ k m * N₀ m, by rw [hNlat m]; ring⟩
  exact cubeLawsGap_of_mesh C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f hf_im
    hf_bdd hf_pos hV C₀ hC₀ hoffB hrot hΔ hδ
    (cube_meshContraction_of_cold C N_lat a_lat ha_pos ha_zero hIR β_lat hβ R hR t₀ ht₀ f
      hf_bdd hf_pos hV k N₀ hN₀ hNlat hcold hℓ hmesh hdecay)

/-! ## Part 4. The box schedule -/

/-- **CG5. MC3 ON A BOX SCHEDULE.**  Cold sides that tend to infinity, doublings that tend to
infinity, the spacing `ℓ / N₀ m`: the relaxed gap field at the rate `log(20/17)/ℓ` and the mesh
`ℓ`. -/
theorem cube_meshContraction_boxSchedule {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (hβ : ∀ m : ℕ, 0 < β_lat m)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m) (hN₀_top : Tendsto N₀ atTop atTop)
    (hk_top : Tendsto k atTop atTop)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ha : ∀ m : ℕ, a_lat m = ℓ / (N₀ m : ℝ))
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80)
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) :
    MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos)
      (Real.log (20 / 17) / ℓ) ℓ := by
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ by
    rw [ha m]
    exact boxSpacing_pos hℓ (hN₀ m)
  have ha_zero : Tendsto a_lat atTop (𝓝 0) :=
    (boxSpacing_tendsto ℓ hN₀_top).congr fun m ↦ (ha m).symm
  have hIR := boxIR hℓ hN₀ hk_top hNlat ha
  have hside : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ := fun m ↦ by
    rw [ha m]
    exact (boxSide_mul ℓ (hN₀ m)).le
  have hmesh : ∀ m : ℕ, ∃ q : ℕ, ℓ = a_lat m * (q : ℝ) := fun m ↦
    ⟨N₀ m, by rw [ha m]; exact boxMesh ℓ (hN₀ m)⟩
  exact cube_meshContraction_of_cold C N_lat a_lat ha_pos ha_zero hIR β_lat hβ R hR t₀ ht₀ f
    hf_bdd hf_pos hV k N₀ hN₀ hNlat hcold hside hmesh hdecay

/-- **CG5. A3 ON A BOX SCHEDULE.** -/
theorem carrier_cube_laws_gap_boxSchedule {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (hβ : ∀ m : ℕ, 0 < β_lat m)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : CubeOffBound C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos C₀)
    (hrot : CubeRotLimit C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m) (hN₀_top : Tendsto N₀ atTop atTop)
    (hk_top : Tendsto k atTop atTop)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ha : ∀ m : ℕ, a_lat m = ℓ / (N₀ m : ℝ))
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80)
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) :
    CubeLawsGap C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos C₀
      (Real.log (20 / 17) / ℓ) := by
  have ha_pos : ∀ m : ℕ, 0 < a_lat m := fun m ↦ by
    rw [ha m]
    exact boxSpacing_pos hℓ (hN₀ m)
  have ha_zero : Tendsto a_lat atTop (𝓝 0) :=
    (boxSpacing_tendsto ℓ hN₀_top).congr fun m ↦ (ha m).symm
  have hIR := boxIR hℓ hN₀ hk_top hNlat ha
  have hside : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ := fun m ↦ by
    rw [ha m]
    exact (boxSide_mul ℓ (hN₀ m)).le
  have hmesh : ∀ m : ℕ, ∃ q : ℕ, ℓ = a_lat m * (q : ℝ) := fun m ↦
    ⟨N₀ m, by rw [ha m]; exact boxMesh ℓ (hN₀ m)⟩
  exact carrier_cube_laws_gap_of_cold C N_lat a_lat ha_pos ha_zero hIR β_lat hβ R hR t₀ ht₀ f
    hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot k N₀ hN₀ hNlat hcold hside hℓ hmesh hdecay

/-! ## Part 5. The unconditional schedule of a compact connected simple group -/

/-- **CG6. THE RELAXED GAP FIELD ALONG THE UNCONDITIONAL SCHEDULE.**  For a compact connected
simple group, the box of side `rungN M m` at the coupling `lastColdOf G L (rungN M m)` is cold, so
MC3 holds along that schedule with the spacing `ℓ / rungN M m`: from `latVar > 0` and the
condition on `latVar` alone.  (UNB) is not a hypothesis. -/
theorem simple_cube_meshContraction_lastCold (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq
      (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M m) (cube4 (N_lat m))
      (a_lat m) (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField L.carrier.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (k : ℕ → ℕ) (hk_top : Tendsto k atTop atTop)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * rungN M m))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ha : ∀ m : ℕ, a_lat m = ℓ / (rungN M m : ℝ))
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar L.carrier.wilsonPlaq
        (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M m) (cube4 (N_lat m))
        (a_lat m) (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField L.carrier.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) :
    MeshContraction (cubeFam L.carrier N_lat a_lat
        (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M)
        R hR t₀ ht₀ f hf_bdd hf_pos)
      (Real.log (20 / 17) / ℓ) ℓ :=
  cube_meshContraction_boxSchedule L.carrier N_lat a_lat
    (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M)
    (fun m ↦ Aperanton.SimpleLieMatrixReduction4D.lastColdOf_pos G L (rungN_pos hM m))
    R hR t₀ ht₀ f hf_bdd hf_pos hV k (fun m ↦ rungN M m) (fun m ↦ rungN_pos hM m)
    (Aperanton.UnboundedCold.tendsto_rungN hM) hk_top hNlat hℓ ha
    (fun m ↦ (Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L (rungN_pos hM m)).le)
    hdecay

/-- **CG7. A3 ALONG THE UNCONDITIONAL SCHEDULE.** -/
theorem simple_cube_laws_gap_lastCold (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar L.carrier.wilsonPlaq
      (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M m) (cube4 (N_lat m))
      (a_lat m) (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField L.carrier.wilsonPlaq)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : CubeOffBound L.carrier N_lat a_lat
      (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M)
      R hR t₀ ht₀ f hf_bdd hf_pos C₀)
    (hrot : CubeRotLimit L.carrier N_lat a_lat
      (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (k : ℕ → ℕ) (hk_top : Tendsto k atTop atTop)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * rungN M m))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (ha : ∀ m : ℕ, a_lat m = ℓ / (rungN M m : ℝ))
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar L.carrier.wilsonPlaq
        (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M m) (cube4 (N_lat m))
        (a_lat m) (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField L.carrier.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) :
    CubeLawsGap L.carrier N_lat a_lat
      (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M)
      R hR t₀ ht₀ f hf_bdd hf_pos C₀ (Real.log (20 / 17) / ℓ) :=
  carrier_cube_laws_gap_boxSchedule L.carrier N_lat a_lat
    (Aperanton.SimpleLieMatrixReduction4D.lastColdScheduleOf G L M)
    (fun m ↦ Aperanton.SimpleLieMatrixReduction4D.lastColdOf_pos G L (rungN_pos hM m))
    R hR t₀ ht₀ f hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot k (fun m ↦ rungN M m)
    (fun m ↦ rungN_pos hM m) (Aperanton.UnboundedCold.tendsto_rungN hM) hk_top hNlat hℓ ha
    (fun m ↦ (Aperanton.SimpleLieMatrixReduction4D.lastColdOf_bar G L (rungN_pos hM m)).le)
    hdecay

/-! ## Part 6. The schedule of `ColdBaseSchedule4D`, under (UNB) -/

/-- **CG8. MC3 ON THE SCHEDULE OF `ColdBaseSchedule4D`.**  Under (UNB): a schedule with couplings
that tend to `+∞`, a cold base of physical side `ℓ`, a positive `latVar`, on which the condition on
`latVar` gives the relaxed gap field at the rate `log(20/17)/ℓ` and the mesh `ℓ`. -/
theorem unboundedCold_cube_meshContraction {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (hU : Aperanton.UnboundedCold.UnboundedCold (swapDefect4D G C.wilsonPlaq)) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε) :
    ∃ (nb r N_lat : ℕ → ℕ) (a_lat β_lat : ℕ → ℝ),
      (∀ m : ℕ, NeZero (N_lat m)) ∧
      (∀ m : ℕ, 0 < nb m) ∧
      (∀ m : ℕ, N_lat m = 2 * (2 ^ r m * nb m)) ∧
      (∀ m : ℕ, a_lat m = ℓ / (nb m : ℝ)) ∧
      Tendsto β_lat atTop atTop ∧
      Tendsto a_lat atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop ∧
      (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (nb m) ≤ 1 / 80) ∧
      ∀ [∀ m : ℕ, NeZero (N_lat m)],
        (∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ x.1 hbdd hpos) ∧
        ((∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ r m) *
            (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ x.1 hbdd hpos)⁻¹ ^ p) atTop (𝓝 0)) →
          MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ x.1 hbdd hpos)
            (Real.log (20 / 17) / ℓ) ℓ) := by
  obtain ⟨nb, r, N_lat, hNe, a_lat, β_lat, hnb, _, hNlat, ha, hnba, ha_pos, hβgt, hβtend,
    ha_zero, hIR, hcold, hV⟩ :=
    Aperanton.ColdBaseSchedule4D.unboundedCold_cold_base_schedule C hU hℓ x hR ht₀ hbdd hpos
      hre htight
  refine ⟨nb, r, N_lat, a_lat, β_lat, hNe, hnb, hNlat, ha, hβtend, ha_zero, hIR, hcold, ?_⟩
  intro _
  have hβ : ∀ m : ℕ, 0 < β_lat m := fun m ↦
    lt_trans (by positivity : (0 : ℝ) < (m : ℝ) + 1) (hβgt m)
  have hV' : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
      R hR t₀ ht₀ x.1 hbdd hpos := hV
  refine ⟨hV', fun hdecay ↦ ?_⟩
  exact cube_meshContraction_of_cold C N_lat a_lat ha_pos ha_zero hIR β_lat hβ R hR t₀ ht₀ x.1
    hbdd hpos hV' r nb hnb hNlat hcold (fun m ↦ (hnba m).le)
    (fun m ↦ ⟨nb m, by rw [ha m]; exact boxMesh ℓ (hnb m)⟩) hdecay

end Lattice

end

end Aperanton.ColdScheduleGap4D
