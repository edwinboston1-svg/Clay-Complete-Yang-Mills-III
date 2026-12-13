/-
  Aperanton/OffDiagCompactnessBall4D.lean -- THE REPAIR OF THE HYPOTHESIS `hoff`: THE BOUND ASKED ON
  THE SHELL INSIDE A BALL, THE COMPACTNESS THEOREM ON IT, AND THE DATUM AND THE EXCITED VECTOR ON IT.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 32
  (staked before this module, commit 10c8494f10); predictions R1 to R4.  Section 31 (`OffDiagWrap4D`)
  shows that the bound asked on a whole shell of `ℝ⁴` reaches the diagonal through the period of the
  torus.  Here the bound is asked on the shell inside the ball of radius `ρ_m`, with `ρ_m → ∞`.

  R1.  `norm_latticeSchwinger_le_of_ball_shell_bound`.
  R2.  `exists_subseq_offDiag_euclidean_limit_ball`: the seven conclusions of the compactness theorem
       of lane ΣΥΜΠΑΓΕΙΑ under the bound on balls.  The proof is that lane's, on the kernel cut off
       outside the ball: it composes `exists_subseq_offDiag_kernel_pairing`,
       `norm_integral_le_of_shell_bound` and the lattice identities, and edits none of them.
  R3.  `wrap_not_in_ball`: with the radius a quarter of the period, the pair of section 31 is not in
       the ball.
  R3′. (an addition after the stake) `cell_eq_of_pointSite_eq`, `pointSite_ne_of_shell_ball`: inside
       that ball two points with one site of the torus have one cell, so no two points of a shell of
       width at least two lattice steps have one site.  The bound on balls reads no moment of the
       field at one site.
  R4.  `exists_subseq_offDiag_osHyp_ball`, `selfNorm_limit_excited`,
       `exists_limit_with_excited_ball` (the general form, for any fields with the four properties
       and a positive reflected variance), `carrier_exists_limit_with_excited_ball` (the plaquette
       cell field) and `carrier_cube_exists_limit_with_excited_ball` (the 24-face cube cell field,
       an addition after the stake): sections 29 and 30 on the bound on balls.
       `OffDiagLimitLaws` holds the laws of the limit along one subsequence;
       `carrier_cube_selfNorm_laws` the four laws of the lattice field of the target.
  A1.  (page 32.2, staked at 8441b12190) `OffDiagLimitLaws.euclideanFields`: the laws, the
       invariance under `O(4)` and the variance are the record `EuclideanFields`.
  A2.  `carrier_cube_euclideanFields_ball`: for the self-normalised cube field on a schedule the
       caller names, `hoffB` and the vanishing of the defect of the rotation of cosine 3/5 give one
       subsequence with the convergence, `EuclideanFields`, and the excited vector.
  G1 to G3.  (page section 35, staked at fdeab4a04e) `form_tendsto`,
       `offDiag_hasMassGap_of_contraction`, `offDiag_hasMassGap_of_lattice_contraction`: the gap in
       its contraction form, asked for each `(x, t)` eventually in the rung, passes to the limit.
       It is taken as a hypothesis; no bound is derived for the lattice.

  WHAT THIS IS NOT.  The bound on balls is not proved for any schedule.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagExcited4D
import Aperanton.OffDiagWrap4D
import Aperanton.OneStepCubeSchedule4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagWrap

noncomputable section

/-! ## The ball -/

/-- The configurations of `n` points in the ball of radius `ρ`. -/
def ballN (n : ℕ) (ρ : ℝ) : Set (SpacetimeN n) :=
  {x : SpacetimeN n | ∀ i : Fin n, euclidNormSq4 (x i) ≤ ρ ^ 2}

lemma measurableSet_ballN (n : ℕ) (ρ : ℝ) : MeasurableSet (ballN n ρ) := by
  have h : ballN n ρ = ⋂ i : Fin n, {x : SpacetimeN n | euclidNormSq4 (x i) ≤ ρ ^ 2} := by
    ext x
    simp [ballN]
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    (isClosed_le (continuous_euclidNormSq4.comp (continuous_apply i))
      continuous_const).measurableSet

lemma euclidNormSq4_nonneg' (u : Spacetime4) : 0 ≤ euclidNormSq4 u := by
  rw [euclidNormSq4_eq]
  positivity

lemma euclidNormSq4_le_two (u w : Spacetime4) :
    euclidNormSq4 u ≤ 2 * euclidNormSq4 (u - w) + 2 * euclidNormSq4 w := by
  rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (u 0 - 2 * w 0), sq_nonneg (u 1 - 2 * w 1), sq_nonneg (u 2 - 2 * w 2),
    sq_nonneg (u 3 - 2 * w 3)]

lemma euclidNormSq4_sub_le (u w : Spacetime4) :
    euclidNormSq4 (u - w) ≤ 2 * euclidNormSq4 u + 2 * euclidNormSq4 w := by
  rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (u 0 + w 0), sq_nonneg (u 1 + w 1), sq_nonneg (u 2 + w 2),
    sq_nonneg (u 3 + w 3)]

lemma euclidNormSq4_sub_le_four (c c' : Spacetime4) {a : ℝ} (h : ∀ μ : Fin 4, |c μ - c' μ| ≤ a)
    (ha1 : a ≤ 1) : euclidNormSq4 (c' - c) ≤ 4 := by
  rw [euclidNormSq4_eq]
  simp only [Pi.sub_apply]
  have hk : ∀ μ : Fin 4, (c' μ - c μ) ^ 2 ≤ 1 := fun μ ↦ by
    have h2 := abs_le.mp ((h μ).trans ha1)
    nlinarith [h2.1, h2.2]
  linarith [hk 0, hk 1, hk 2, hk 3]

/-- **R3: THE WRAP CANNOT BE REPLAYED INSIDE THE BALL OF A QUARTER OF THE PERIOD.** -/
theorem wrap_not_in_ball (L : ℕ) (a : ℝ) (hLa : 0 < (L : ℝ) * a) (y : Spacetime4) :
    (![y, y + timeVec ((L : ℝ) * a)] : SpacetimeN 2) ∉ ballN 2 ((L : ℝ) * a / 4) := by
  intro h
  have h0 : euclidNormSq4 y ≤ ((L : ℝ) * a / 4) ^ 2 := h 0
  have h1 : euclidNormSq4 (y + timeVec ((L : ℝ) * a)) ≤ ((L : ℝ) * a / 4) ^ 2 := h 1
  have h2 := euclidNormSq4_sub_le (y + timeVec ((L : ℝ) * a)) y
  rw [normSq_add_timeVec_sub] at h2
  nlinarith

/-! ## R3′ (an addition after the stake). Inside the ball, one site is one cell -/

/-- Two points of the ball of a quarter of the period that have one site of the torus have one cell
index in every direction: the floors of two numbers of `[-L/4, L/4]` differ by less than
`L/2 + 1 ≤ L`, and a multiple of `L` of absolute value less than `L` is 0. -/
theorem cell_eq_of_pointSite_eq (L : ℕ) (hL : 2 ≤ L) (a : ℝ) (ha : 0 < a) (u v : Spacetime4)
    (hu : euclidNormSq4 u ≤ ((L : ℝ) * a / 4) ^ 2)
    (hv : euclidNormSq4 v ≤ ((L : ℝ) * a / 4) ^ 2)
    (hsite : pointSite L a u = pointSite L a v) (μ : Fin 4) :
    ⌊u μ / a⌋ = ⌊v μ / a⌋ := by
  have hLr : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hr : 0 ≤ (L : ℝ) * a / 4 := by positivity
  have hcoord : ∀ w : Spacetime4, euclidNormSq4 w ≤ ((L : ℝ) * a / 4) ^ 2 →
      |w μ / a| ≤ (L : ℝ) / 4 := by
    intro w hw
    rw [euclidNormSq4_eq] at hw
    have h1 : (w μ) ^ 2 ≤ ((L : ℝ) * a / 4) ^ 2 := by
      fin_cases μ
      · show (w 0) ^ 2 ≤ _
        nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
      · show (w 1) ^ 2 ≤ _
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 2), sq_nonneg (w 3)]
      · show (w 2) ^ 2 ≤ _
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 3)]
      · show (w 3) ^ 2 ≤ _
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have h2 : |w μ| ≤ (L : ℝ) * a / 4 := abs_le_of_sq_le_sq h1 hr
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    linarith
  have hU := abs_le.mp (hcoord u hu)
  have hV := abs_le.mp (hcoord v hv)
  have hfu1 : ((⌊u μ / a⌋ : ℤ) : ℝ) ≤ u μ / a := Int.floor_le _
  have hfu2 : u μ / a < ((⌊u μ / a⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hfv1 : ((⌊v μ / a⌋ : ℤ) : ℝ) ≤ v μ / a := Int.floor_le _
  have hfv2 : v μ / a < ((⌊v μ / a⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have hz : ((⌊u μ / a⌋ : ℤ) : ZMod L) = ((⌊v μ / a⌋ : ℤ) : ZMod L) := congrFun hsite μ
  have hdvd : (L : ℤ) ∣ ⌊v μ / a⌋ - ⌊u μ / a⌋ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hz
  have hlt : |⌊v μ / a⌋ - ⌊u μ / a⌋| < (L : ℤ) := by
    rw [abs_lt]
    constructor
    · have h : (((-(L : ℤ) : ℤ)) : ℝ) < ((⌊v μ / a⌋ - ⌊u μ / a⌋ : ℤ) : ℝ) := by
        push_cast
        linarith [hU.1, hU.2, hV.1, hV.2]
      exact_mod_cast h
    · have h : ((⌊v μ / a⌋ - ⌊u μ / a⌋ : ℤ) : ℝ) < (((L : ℤ) : ℤ) : ℝ) := by
        push_cast
        linarith [hU.1, hU.2, hV.1, hV.2]
      exact_mod_cast h
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega

/-- **R3′: INSIDE THE BALL OF A QUARTER OF THE PERIOD, NO TWO POINTS OF A SHELL OF WIDTH AT LEAST TWO
LATTICE STEPS HAVE ONE SITE.**  The bound asked on the shell inside that ball never reads a moment
of the field at one site: the other side of section 31. -/
theorem pointSite_ne_of_shell_ball (L : ℕ) (hL : 2 ≤ L) (a : ℝ) (ha : 0 < a) {δ : ℝ}
    (hδ : 2 * a ≤ δ) (n : ℕ) (x : SpacetimeN n) (hx : x ∈ offDiagShell4D n δ)
    (hb : x ∈ ballN n ((L : ℝ) * a / 4)) (i j : Fin n) (hij : i ≠ j) :
    pointSite L a (x i) ≠ pointSite L a (x j) := by
  intro hsite
  have hcell : ∀ μ : Fin 4, (x i μ - x j μ) ^ 2 < a ^ 2 := by
    intro μ
    have h := cell_eq_of_pointSite_eq L hL a ha (x i) (x j) (hb i) (hb j) hsite μ
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [← sub_div, abs_div, abs_of_pos ha, div_lt_one ha] at h2
    have h3 := abs_lt.mp h2
    nlinarith [h3.1, h3.2]
  have hsh : δ ^ 2 ≤ euclidNormSq4 (x i - x j) := hx i j hij
  rw [euclidNormSq4_eq] at hsh
  simp only [Pi.sub_apply] at hsh
  have h4 : δ ^ 2 < 4 * a ^ 2 := by linarith [hcell 0, hcell 1, hcell 2, hcell 3]
  nlinarith [mul_nonneg (sub_nonneg.mpr hδ) (by linarith : (0 : ℝ) ≤ δ + 2 * a)]

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## R1. The lattice bound inside a ball -/

/-- **R1.**  A test function supported in a shell and in a ball has
`‖latticeSchwinger F‖ ≤ C ∫ ‖F‖` when `|siteCorr| ≤ C` on the shell inside the ball. -/
lemma norm_latticeSchwinger_le_of_ball_shell_bound (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ)
    {δ ρ C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ offDiagShell4D n δ, x ∈ ballN n ρ → |siteCorr s β N a φ n x| ≤ C)
    (F : SchwartzMap (SpacetimeN n) ℂ)
    (hF_supp : ∀ x : SpacetimeN n, F x ≠ 0 → x ∈ offDiagShell4D n δ)
    (hF_ball : ∀ x : SpacetimeN n, F x ≠ 0 → x ∈ ballN n ρ) :
    ‖latticeSchwinger s β N a φ n F‖ ≤ C * ∫ x : SpacetimeN n, ‖F x‖ := by
  rw [latticeSchwinger_apply_siteCorr]
  have e : ∫ x : SpacetimeN n, F x * ((siteCorr s β N a φ n x : ℝ) : ℂ) =
      ∫ x : SpacetimeN n,
        F x * (((ballN n ρ).indicator (siteCorr s β N a φ n) x : ℝ) : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : F x = 0
    · show F x * _ = F x * _
      rw [hx, zero_mul, zero_mul]
    · show F x * _ = F x * _
      rw [Set.indicator_of_mem (hF_ball x hx)]
  rw [e]
  refine norm_integral_le_of_shell_bound δ ((ballN n ρ).indicator (siteCorr s β N a φ n))
    ((measurable_siteCorr s β N a φ n).indicator (measurableSet_ballN n ρ)) hC0
    (fun x hx ↦ ?_) F hF_supp
  by_cases hb : x ∈ ballN n ρ
  · rw [Set.indicator_of_mem hb]
    exact hC x hx hb
  · rw [Set.indicator_of_notMem hb, abs_zero]
    exact hC0

/-! ## R2. The compactness theorem on balls -/

/-- **R2: THE COMPACTNESS THEOREM OF THE OFF-DIAGONAL LIMIT, WITH THE BOUND ASKED ON THE SHELL INSIDE
BALLS WHOSE RADII TEND TO INFINITY.**  The seven conclusions of
`exists_subseq_offDiag_euclidean_limit`. -/
theorem exists_subseq_offDiag_euclidean_limit_ball
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (ρ_lat : ℕ → ℝ) (hρ : Tendsto ρ_lat atTop atTop)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ, x ∈ ballN n (ρ_lat m) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
            (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F))) ∧
        (∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0) ∧
        (∀ (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n),
          IsOffDiagWithSep n δ R F.1 →
          ‖S n F‖ ≤ (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1) ∧
        (∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S n F‖ ≤ C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * (n : ℤ) + 3))) * ∫ x : SpacetimeN n, ‖F.1 x‖) ∧
        (∀ (n : ℕ) (c : Spacetime4) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagShiftN n c F) = S n F) ∧
        (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n),
          S n (offDiagPermN n σ F) = S n F) ∧
        (∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
          (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
          (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
          0 ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) := by
  let M : ℕ → ℝ → ℝ := fun n δ ↦
    C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))
  have hM_nonneg : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → 0 ≤ M n δ := by
    intro n δ hδ
    dsimp only [M]
    have hC0 : 0 ≤ C₀ := zero_le_one.trans hC₀
    have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
    positivity
  -- the kernel cut off outside the ball
  let K : ∀ (m n : ℕ), SpacetimeN n → ℝ := fun m n ↦
    (ballN n (ρ_lat m)).indicator
      (siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n)
  have hK_meas : ∀ m n : ℕ, Measurable (K m n) := fun m n ↦
    (measurable_siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n).indicator
      (measurableSet_ballN n (ρ_lat m))
  have hKM : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ, |K m n x| ≤ M n δ := by
    intro n δ hδ
    filter_upwards [hoffB n hδ] with m hm x hx
    by_cases hb : x ∈ ballN n (ρ_lat m)
    · show |(ballN n (ρ_lat m)).indicator
        (siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n) x| ≤ M n δ
      rw [Set.indicator_of_mem hb]
      exact hm x hx hb
    · show |(ballN n (ρ_lat m)).indicator
        (siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n) x| ≤ M n δ
      rw [Set.indicator_of_notMem hb, abs_zero]
      exact hM_nonneg n hδ
  obtain ⟨ν, hν, S, hconv_int, hL1_max⟩ :=
    exists_subseq_offDiag_kernel_pairing K hK_meas M hKM
  -- a test function is inside the ball eventually
  have hball_ev : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ ballN n (ρ_lat (ν k)) := by
    intro n F
    obtain ⟨δ, R, hsep⟩ := F.2
    have hR : 0 < R := hsep.2.1
    filter_upwards [(hρ.comp hν.tendsto_atTop).eventually_ge_atTop R] with k hk x hx i
    exact ((hsep.2.2 x hx).1 i).trans (pow_le_pow_left₀ hR.le hk 2)
  have hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F)) := by
    intro n F
    refine (hconv_int n F).congr' ?_
    filter_upwards [hball_ev n F] with k hk
    rw [latticeSchwinger_apply_siteCorr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : F.1 x = 0
    · show F.1 x * _ = F.1 x * _
      rw [hx, zero_mul, zero_mul]
    · show F.1 x * (((ballN n (ρ_lat (ν k))).indicator
        (siteCorr s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n) x : ℝ) : ℂ) =
        F.1 x * _
      rw [Set.indicator_of_mem (hk x hx)]
  have hL1 : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S n F‖ ≤ M n δ * ∫ x : SpacetimeN n, ‖F.1 x‖ := by
    intro n δ hδ F hsupp
    have hb := hL1_max n hδ F hsupp
    rwa [max_eq_right (hM_nonneg n hδ)] at hb
  have hzero : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0 := by
    intro F
    have hconst : (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_lat (ν k)) 0 F.1) = fun _ ↦ F.1 0 :=
      funext fun k ↦ Aperanton.RungSchwingerLimit.latticeSchwinger_zero_apply hs (β_lat (ν k))
        (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) F.1
    have h := hconv 0 F
    rw [hconst] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨ν, hν, S, hconv, hzero, ?_, hL1, ?_, ?_, ?_⟩
  · -- the tempered bound
    intro n δ R F hsep
    have hδ : 0 < δ := hsep.1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hN : 0 ≤ schwartzNorm8 0 F.1 := schwartzNorm8_nonneg 0 F.1
      have hzp : 0 < δ ^ (-(4 * ((0 : ℕ) : ℤ) + 3)) := zpow_pos hδ _
      have hval : ‖S 0 F‖ ≤ schwartzNorm8 0 F.1 := by
        rw [hzero F]
        have h := SchwartzMap.le_seminorm ℂ 0 0 F.1 0
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        exact h.trans (seminorm00_le_schwartzNorm8 0 F.1)
      have hcoef : (1 : ℝ) ≤ (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ 0 * (Nat.factorial 0 : ℝ) ^ 2 *
          (1 + δ ^ (-(4 * ((0 : ℕ) : ℤ) + 3))) := by
        rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, one_mul]
        linarith
      exact hval.trans (le_mul_of_one_le_left hN hcoef)
    · have hb := hL1 n hδ F (fun x hx ↦ mem_offDiagShell4D_of_sep hsep hx)
      have hI := integral_norm_le_schwartzNorm8 n F.1
      have hpow : (2 : ℝ) ^ (8 * (n + 1)) ≤ (2 ^ 16) ^ n := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hpi4 : (0 : ℝ) ≤ (Real.pi ^ 4) ^ n := by positivity
      have hN : 0 ≤ schwartzNorm8 n F.1 := schwartzNorm8_nonneg n F.1
      have hM0 : 0 ≤ M n δ := hM_nonneg n hδ
      have hC0n : 0 ≤ C₀ ^ n := pow_nonneg (zero_le_one.trans hC₀) n
      have hfac0 : 0 ≤ (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) := by
        have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
        positivity
      calc ‖S n F‖
          ≤ M n δ * ∫ x : SpacetimeN n, ‖F.1 x‖ := hb
        _ ≤ M n δ * (2 ^ (8 * (n + 1)) * schwartzNorm8 n F.1 * (Real.pi ^ 4) ^ n) :=
            mul_le_mul_of_nonneg_left hI hM0
        _ = C₀ ^ n * (2 ^ (8 * (n + 1)) * (Real.pi ^ 4) ^ n) *
              ((Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) *
              schwartzNorm8 n F.1 := by
            dsimp only [M]
            ring
        _ ≤ (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n *
              ((Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) *
              schwartzNorm8 n F.1 := by
            have hK : C₀ ^ n * (2 ^ (8 * (n + 1)) * (Real.pi ^ 4) ^ n) ≤
                (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n := by
              rw [mul_pow, mul_pow]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hpi4) hC0n
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hfac0) hN
        _ = (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1 := by ring
  · -- the invariance under translations
    intro n c F
    obtain ⟨δ, R, hsep⟩ := F.2
    have hδ : 0 < δ := hsep.1
    have hRpos : 0 < R := hsep.2.1
    have hF_shell : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ :=
      fun x hx ↦ mem_offDiagShell4D_of_sep hsep hx
    have hex : ∀ k : ℕ, ∃ c' : Spacetime4, (∀ μ : Fin 4, |c μ - c' μ| ≤ |a_lat (ν k)|) ∧
        ∀ H : SchwartzMap (SpacetimeN n) ℂ,
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            (schwartzShiftN n c' H) =
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n H :=
      fun k ↦ Aperanton.RungSchwingerLimit.exists_near_shift_invariant s (β_lat (ν k))
        (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) (hcov (ν k)) n c
    choose c' hc' hinv using hex
    have hH_shell : ∀ (k : ℕ) (x : SpacetimeN n),
        (schwartzShiftN n c F.1 - schwartzShiftN n (c' k) F.1) x ≠ 0 →
        x ∈ offDiagShell4D n δ := by
      intro k x hx
      change F.1 (x - fun _ : Fin n ↦ c) - F.1 (x - fun _ : Fin n ↦ c' k) ≠ 0 at hx
      by_cases h1 : F.1 (x - fun _ : Fin n ↦ c) = 0
      · rw [h1, zero_sub, neg_ne_zero] at hx
        exact (offDiagShell4D_sub_const n δ (c' k) x).mp (hF_shell _ hx)
      · exact (offDiagShell4D_sub_const n δ c x).mp (hF_shell _ h1)
    have hspacing : Tendsto (fun k : ℕ ↦ |a_lat (ν k)|) atTop (𝓝 0) := by
      have h2 := (ha_zero.comp hν.tendsto_atTop).abs
      rw [abs_zero] at h2
      exact h2
    -- the supports stay in one ball
    have hBst : 0 ≤ 2 * R ^ 2 + 4 * euclidNormSq4 c + 16 := by
      have := euclidNormSq4_nonneg' c
      positivity
    have hH_ball : ∀ (k : ℕ), |a_lat (ν k)| ≤ 1 →
        Real.sqrt (2 * R ^ 2 + 4 * euclidNormSq4 c + 16) ≤ ρ_lat (ν k) →
        ∀ x : SpacetimeN n, (schwartzShiftN n c F.1 - schwartzShiftN n (c' k) F.1) x ≠ 0 →
          x ∈ ballN n (ρ_lat (ν k)) := by
      intro k hak hρk x hx i
      change F.1 (x - fun _ : Fin n ↦ c) - F.1 (x - fun _ : Fin n ↦ c' k) ≠ 0 at hx
      have hρ2 : 2 * R ^ 2 + 4 * euclidNormSq4 c + 16 ≤ ρ_lat (ν k) ^ 2 := by
        have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hρk 2
        rwa [Real.sq_sqrt hBst] at h3
      have hc4 : euclidNormSq4 (c' k - c) ≤ 4 := euclidNormSq4_sub_le_four c (c' k) (hc' k) hak
      have hck : euclidNormSq4 (c' k) ≤ 2 * 4 + 2 * euclidNormSq4 c :=
        (euclidNormSq4_le_two (c' k) c).trans (by linarith)
      have hc0 := euclidNormSq4_nonneg' c
      by_cases h1 : F.1 (x - fun _ : Fin n ↦ c) = 0
      · rw [h1, zero_sub, neg_ne_zero] at hx
        have h4 : euclidNormSq4 (x i - c' k) ≤ R ^ 2 := (hsep.2.2 _ hx).1 i
        have h5 := euclidNormSq4_le_two (x i) (c' k)
        linarith
      · have h4 : euclidNormSq4 (x i - c) ≤ R ^ 2 := (hsep.2.2 _ h1).1 i
        have h5 := euclidNormSq4_le_two (x i) c
        linarith
    have hdiff_ev : ∀ᶠ k : ℕ in atTop,
        ‖latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            (offDiagShiftN n c F).1 -
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            F.1‖ ≤
        M n δ * ∫ x : SpacetimeN n, ‖F.1 (x - fun _ : Fin n ↦ c - c' k) - F.1 x‖ := by
      filter_upwards [hν.tendsto_atTop.eventually (hoffB n hδ),
        hspacing.eventually_le_const zero_lt_one,
        (hρ.comp hν.tendsto_atTop).eventually_ge_atTop
          (Real.sqrt (2 * R ^ 2 + 4 * euclidNormSq4 c + 16))] with k hk hak hρk
      change ‖latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
          (schwartzShiftN n c F.1) - _‖ ≤ _
      have e1 : latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (φ_lat (ν k)) n (schwartzShiftN n c F.1) -
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (φ_lat (ν k)) n F.1 =
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (φ_lat (ν k)) n (schwartzShiftN n c F.1 - schwartzShiftN n (c' k) F.1) := by
        rw [map_sub, hinv k F.1]
      rw [e1]
      refine (norm_latticeSchwinger_le_of_ball_shell_bound s (β_lat (ν k))
        (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n (hM_nonneg n hδ) hk _
        (hH_shell k) (hH_ball k hak hρk)).trans (le_of_eq ?_)
      congr 1
      have h := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
        (fun y : SpacetimeN n ↦ ‖F.1 (y - fun _ : Fin n ↦ c - c' k) - F.1 y‖)
        (fun _ : Fin n ↦ c' k)
      refine Eq.trans ?_ h
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      show ‖F.1 (x - fun _ : Fin n ↦ c) - F.1 (x - fun _ : Fin n ↦ c' k)‖ =
        ‖F.1 (x - (fun _ : Fin n ↦ c' k) - fun _ : Fin n ↦ c - c' k) -
          F.1 (x - fun _ : Fin n ↦ c' k)‖
      have e2 : x - (fun _ : Fin n ↦ c' k) - (fun _ : Fin n ↦ c - c' k) =
          x - fun _ : Fin n ↦ c := by
        funext i μ
        simp only [Pi.sub_apply]
        ring
      rw [e2]
    have hvec : Tendsto (fun k : ℕ ↦ (fun _ : Fin n ↦ c - c' k : SpacetimeN n)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro μ
      show Tendsto (fun k : ℕ ↦ c μ - c' k μ) atTop (𝓝 0)
      refine squeeze_zero_norm (fun k ↦ ?_) hspacing
      rw [Real.norm_eq_abs]
      exact hc' k μ
    have hL1_zero : Tendsto (fun k : ℕ ↦
        M n δ * ∫ x : SpacetimeN n, ‖F.1 (x - fun _ : Fin n ↦ c - c' k) - F.1 x‖)
        atTop (𝓝 0) := by
      have h := ((Aperanton.RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub n F.1).comp
        hvec).const_mul (M n δ)
      rw [mul_zero] at h
      exact h
    have hlim0 := squeeze_zero_norm' hdiff_ev hL1_zero
    have hlim1 := (hconv n (offDiagShiftN n c F)).sub (hconv n F)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)
  · -- the invariance under permutations
    intro n σ F
    refine tendsto_nhds_unique (hconv n (offDiagPermN n σ F)) ((hconv n F).congr fun k ↦ ?_)
    exact (Aperanton.RungSchwingerLimit.latticeSchwinger_perm s (β_lat (ν k))
      (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n σ F.1).symm
  · -- the two-point reflection positivity
    intro R hR t₀ ht₀ f hf_bdd hf_pos
    exact rp2_of_lattice_origin
      (fun k ↦ N_lat (ν k)) (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat (ν k))))
      (fun k ↦ hN_even (ν k)) (fun k ↦ a_lat (ν k)) (fun k ↦ ha_pos (ν k))
      (hIR.comp hν.tendsto_atTop) (fun k ↦ β_lat (ν k)) hs hs_conj hs_inv
      (fun k ↦ φ_lat (ν k)) (fun k ↦ r_loc (ν k)) (hr.comp hν.tendsto_atTop)
      (fun k ↦ hloc (ν k)) (fun k ↦ hcont (ν k)) (fun k ↦ hcell (ν k))
      R hR t₀ ht₀ f hf_bdd hf_pos _ (hconv 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos))

/-! ## R4. The laws, the datum and the excited vector on the bound on balls -/

/-- **THE LAWS OF A LIMIT OF THE LATTICE ON THE OFF-DIAGONAL SPACE**, as the compactness theorem
returns them with the constant `C₀`, and the positivity of the time-ordered pairs at every order.
`zero`, `tempered`, `shift`, `perm` and `rp2` are the fields `hSchwinger_zero`,
`hSchwinger_tempered` (with `C_OS = C₀ · 2¹⁶ π⁴` and `q_OS = 8`), `hSchwinger_shift`,
`hSchwinger_perm` and `hSchwinger_rp2` of the target; `l1` is the bound on every shell; `pos` is the
positivity from which section 29 builds the Hilbert space. -/
structure OffDiagLimitLaws (C₀ : ℝ) (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) : Prop where
  zero : ∀ F : OffDiagSchwartzSubmodule 0, S 0 F = F.1 0
  tempered : ∀ (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n),
    IsOffDiagWithSep n δ R F.1 →
    ‖S n F‖ ≤ (C₀ * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
      (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F.1
  l1 : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∀ F : OffDiagSchwartzSubmodule n,
    (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
    ‖S n F‖ ≤ C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 *
      (1 + δ ^ (-(4 * (n : ℤ) + 3))) * ∫ x : SpacetimeN n, ‖F.1 x‖
  shift : ∀ (n : ℕ) (c : Spacetime4) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagShiftN n c F) = S n F
  perm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n),
    S n (offDiagPermN n σ F) = S n F
  rp2 : ∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
    0 ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re
  pos : ∀ {M : ℕ} (C : Fin M → SlabOrderedChain4D) (α : Fin M → ℂ),
    0 ≤ ∑ p : Fin M, ∑ q : Fin M,
      (star (α p) * α q * S ((C p).r + (C q).r) (timeOrderedOSPairOffDiag (C p) (C q))).re

/-- The laws of a limit hold the four properties from which section 29 builds its datum. -/
theorem OffDiagLimitLaws.osHyp {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (h : OffDiagLimitLaws C₀ S) :
    OffDiagOSHyp S := by
  have hC0 : 0 ≤ C₀ := zero_le_one.trans hC₀
  refine ⟨h.zero, h.shift, ?_, ?_⟩
  · intro n δ hδ
    have hz : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
    exact ⟨C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))), by positivity,
      fun F hF ↦ h.l1 n hδ F hF⟩
  · intro M C α
    exact h.pos C α

/-- **A1: THE LAWS OF A LIMIT, THE INVARIANCE UNDER `O(4)` AND THE VARIANCE ARE THE RECORD
`EuclideanFields`**, with `C = C₀ · 2¹⁶ π⁴` and `q = 8`.  That record is the Euclidean input
`hEuclid` of the bridge of `OffDiagOSWightmanWeld4D`. -/
theorem OffDiagLimitLaws.euclideanFields {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ} (h : OffDiagLimitLaws C₀ S)
    (ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F)
    (hvar : ∃ (R t₀ : ℝ) (hR : 0 < R) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
      (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
      0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
        ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2) :
    EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 := by
  have hC0 : 0 < C₀ := lt_of_lt_of_le one_pos hC₀
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨h.zero, by positivity, ?_, h.shift, ho4, h.perm, h.rp2, hvar⟩
  intro n δ R F hsep
  exact h.tempered n δ R F hsep

/-- **A LIMIT OF THE LATTICE WITH ALL ITS LAWS ALONG ONE SUBSEQUENCE, UNDER THE BOUND ON BALLS.** -/
theorem exists_subseq_offDiag_laws_ball
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (ρ_lat : ℕ → ℝ) (hρ : Tendsto ρ_lat atTop atTop)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ, x ∈ ballN n (ρ_lat m) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
            (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F))) ∧
        OffDiagLimitLaws C₀ S := by
  obtain ⟨ν, hν, S, hconv, hzero, htemp, hL1, hshift, hperm, hrp⟩ :=
    exists_subseq_offDiag_euclidean_limit_ball N_lat hN_even a_lat ha_pos ha_zero hIR β_lat hs
      hs_conj hs_inv φ_lat r_loc hr hloc hcont hcov hcell ρ_lat hρ C₀ hC₀ hoffB
  refine ⟨ν, hν, S, hconv, ⟨hzero, htemp, hL1, hshift, hperm, hrp, ?_⟩⟩
  intro M C α
  exact offDiag_timeOrdered_os_positive (fun k ↦ N_lat (ν k)) (fun k ↦ hN_even (ν k))
    (fun k ↦ a_lat (ν k)) (fun k ↦ ha_pos (ν k)) (hIR.comp hν.tendsto_atTop)
    (fun k ↦ β_lat (ν k)) hs hs_conj hs_inv (fun k ↦ φ_lat (ν k)) (fun k ↦ r_loc (ν k))
    (hr.comp hν.tendsto_atTop) (fun k ↦ hloc (ν k)) (fun k ↦ hcont (ν k))
    (fun k ↦ hcell (ν k)) S hconv C α

/-- **A LIMIT OF THE LATTICE WITH THE FOUR PROPERTIES, UNDER THE BOUND ON BALLS.** -/
theorem exists_subseq_offDiag_osHyp_ball
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (ρ_lat : ℕ → ℝ) (hρ : Tendsto ρ_lat atTop atTop)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ, x ∈ ballN n (ρ_lat m) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
            (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F))) ∧
        OffDiagOSHyp S := by
  obtain ⟨ν, hν, S, hconv, hlaws⟩ :=
    exists_subseq_offDiag_laws_ball N_lat hN_even a_lat ha_pos ha_zero hIR β_lat hs
      hs_conj hs_inv φ_lat r_loc hr hloc hcont hcov hcell ρ_lat hρ C₀ hC₀ hoffB
  exact ⟨ν, hν, S, hconv, hlaws.osHyp hC₀⟩

/-- A value of the self-normalised field depends on the configuration only through the value of the
field: gauge invariance and locality pass from a field to its self-normalised form. -/
lemma selfNorm_congr {s : G → ℝ} {β : ℝ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
    {φ : Site4D N → (Link4D N → G) → ℝ} {R : ℝ} {hR : 0 < R} {t₀ : ℝ} {ht₀ : 0 < t₀}
    {f : SchwartzMap Spacetime4 ℂ}
    {hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2}
    {hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0}
    {x : Site4D N} {U V : Link4D N → G} (h : φ x U = φ x V) :
    selfNorm s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos x U =
      selfNorm s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos x V := by
  unfold selfNorm aff
  rw [h]

/-- **THE FOUR LAWS OF THE LATTICE FIELD OF THE TARGET FOR THE SELF-NORMALISED 24-FACE CUBE FIELD OF
A CARRIER**: gauge invariance, covariance under the shifts of the torus, locality with the radius 1,
and continuity. -/
theorem carrier_cube_selfNorm_laws {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    (∀ (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G),
      selfNorm C.wilsonPlaq β N a
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos x
          (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
        selfNorm C.wilsonPlaq β N a
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos x U) ∧
    (∀ (x v : Site4D N) (U : Link4D N → G),
      selfNorm C.wilsonPlaq β N a
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos (x + v) (shiftConfig v U) =
        selfNorm C.wilsonPlaq β N a
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos x U) ∧
    (∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) →
      selfNorm C.wilsonPlaq β N a
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos x U =
        selfNorm C.wilsonPlaq β N a
          (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
          R hR t₀ ht₀ f hf_bdd hf_pos x V) ∧
    (∀ x : Site4D N, Continuous
      (selfNorm C.wilsonPlaq β N a
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos x)) := by
  refine ⟨fun x g U ↦ ?_, fun x v U ↦ ?_, fun x U V h ↦ ?_, fun x ↦ ?_⟩
  · exact selfNorm_congr
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_gauge_inv C x g U)
  · exact cov_aff _ _
      (fun z w W ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_shift C.wilsonPlaq z w W)
      x v U
  · exact selfNorm_congr
      (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_local C.wilsonPlaq x U V h)
  · exact cont_aff _ _
      (fun z ↦ Aperanton.ContinuumO4Restoration4D.continuous_plaqCubeCellField
        C.continuous_wilsonPlaq z) x

/-- **THE MEAN AND THE REFLECTED TWO-POINT FUNCTION OF A LIMIT OF SELF-NORMALISED FIELDS ARE 0 AND
1**: they are 0 and 1 at every rung. -/
theorem selfNorm_limit_mean_variance
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hV : ∀ m : ℕ, 0 < latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (ν : ℕ → ℕ) (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (selfNorm s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k))
          R hR t₀ ht₀ f hf_bdd hf_pos) n F.1) atTop (𝓝 (S n F))) :
    S 1 (oneOffDiag R hR f hf_bdd) = 0 ∧
      S 1 (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)) = 0 ∧
      (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re = 1 := by
  have hone : ∀ m : ℕ, latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos) 1
      (oneOffDiag R hR f hf_bdd).1 = 0 := fun m ↦
    latticeSchwinger_one_selfNorm hs (β_lat m) (a_lat m) (hcont m) (hcov m) R hR t₀ ht₀ f hf_bdd
      hf_pos
  have hone' : ∀ m : ℕ, latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos) 1
      (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)).1 = 0 := by
    intro m
    unfold selfNorm
    rw [latticeSchwinger_one_eq (β_lat m) (a_lat m) (cov_aff _ _ (hcov m)) R hR (reflFn f)
      (reflFn_bdd hf_bdd), fieldMean_aff hs (β_lat m) _ _ (hcont m), sub_self, mul_zero,
      Complex.ofReal_zero, mul_zero]
  have htwo : ∀ m : ℕ, (latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos) 2
      (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re = 1 := by
    intro m
    have h := latVar_selfNorm hs (β_lat m) (a_lat m) (hcont m) (hcov m) R hR t₀ ht₀ f hf_bdd
      hf_pos (hV m)
    unfold latVar at h
    have h0 : ‖(0 : ℂ)‖ ^ 2 = 0 := by simp
    rw [hone m, h0, sub_zero] at h
    exact h
  have h1 : S 1 (oneOffDiag R hR f hf_bdd) = 0 :=
    tendsto_nhds_unique (hconv 1 (oneOffDiag R hR f hf_bdd))
      (tendsto_const_nhds.congr fun k ↦ (hone (ν k)).symm)
  have h1' : S 1 (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)) = 0 :=
    tendsto_nhds_unique (hconv 1 (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)))
      (tendsto_const_nhds.congr fun k ↦ (hone' (ν k)).symm)
  have hv : (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re = 1 :=
    tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp
      (hconv 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)))
      (tendsto_const_nhds.congr fun k ↦ (htwo (ν k)).symm)
  exact ⟨h1, h1', hv⟩

/-- **A LIMIT OF THE SELF-NORMALISED FIELDS WITH THE FOUR PROPERTIES HAS A VECTOR OUTSIDE THE LINE OF
THE VACUUM.**  It takes the convergence and the four properties and no bound. -/
theorem selfNorm_limit_excited
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hV : ∀ m : ℕ, 0 < latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (ν : ℕ → ℕ) (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (selfNorm s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k))
          R hR t₀ ht₀ f hf_bdd hf_pos) n F.1) atTop (𝓝 (S n F)))
    (hS : OffDiagOSHyp S) :
    ∃ ψ : OSHilbert (osDataOfOffDiag hS),
      inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨h1, h1', hv⟩ := selfNorm_limit_mean_variance R hR t₀ ht₀ f hf_bdd hf_pos N_lat a_lat
    β_lat hs φ_lat hcont hcov hV ν S hconv
  exact offDiag_excited_of_variance R hR t₀ ht₀ f hf_im hf_bdd hf_pos hS h1 h1'
    (by rw [hv]; exact one_pos)

/-- **R4, THE GENERAL FORM: FOR FIELDS WITH THE FOUR LAWS OF THE LATTICE AND A POSITIVE REFLECTED
VARIANCE AT EVERY RUNG, THE ONE HYPOTHESIS IS THE BOUND ON THE SHELLS INSIDE THE BALLS OF RADIUS A
QUARTER OF THE PERIOD, ASKED OF THE SELF-NORMALISED FIELDS.**  Along ONE subsequence it gives: the
limit at every order; all the laws of `OffDiagLimitLaws`; the field `hPos_variance` of the target in
its own form; and a vector of the Hilbert space of the limit orthogonal to the vacuum and not 0. -/
theorem exists_limit_with_excited_ball
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_im : ∀ v : Spacetime4, (f v).im = 0)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger s (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm s (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j)) (φ_lat (ν j))
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        OffDiagLimitLaws C₀ S ∧
        0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
          ‖S 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 ∧
        ∃ hS : OffDiagOSHyp S, ∃ ψ : OSHilbert (osDataOfOffDiag hS),
          inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  have hρ : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m / 4) atTop atTop :=
    hIR.atTop_div_const (by norm_num)
  obtain ⟨ν, hν, S, hconv, hlaws⟩ := exists_subseq_offDiag_laws_ball N_lat hN_even a_lat ha_pos
    ha_zero hIR β_lat hs hs_conj hs_inv
    (fun m ↦ selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos) r_loc hr
    (fun m y U V h ↦ selfNorm_congr (hloc m y U V h))
    (fun m y ↦ cont_aff _ _ (hcont m) y)
    (fun m y v U ↦ cov_aff _ _ (hcov m) y v U)
    (fun m y U ↦ readsCell_aff _ _ (hcell m) y U)
    (fun m ↦ (N_lat m : ℝ) * a_lat m / 4) hρ C₀ hC₀ hoffB
  obtain ⟨h1, h1', hv⟩ := selfNorm_limit_mean_variance R hR t₀ ht₀ f hf_bdd hf_pos N_lat a_lat
    β_lat hs φ_lat hcont hcov hV ν S hconv
  have hS : OffDiagOSHyp S := hlaws.osHyp hC₀
  refine ⟨ν, hν, S, hconv, hlaws, ?_, hS, ?_⟩
  · rw [hv, h1, norm_zero]
    norm_num
  · exact offDiag_excited_of_variance R hR t₀ ht₀ f hf_im hf_bdd hf_pos hS h1 h1'
      (by rw [hv]; exact one_pos)

/-- **R4 FOR THE PLAQUETTE CELL FIELD OF EVERY CARRIER, ON THE SCHEDULE OF THEOREM S.** -/
theorem carrier_exists_limit_with_excited_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) (him : ∀ v : Spacetime4, (x.1 v).im = 0)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) (B : ℕ → ℝ)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, B m ≤ β_lat m) ∧
      ((∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
          |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos) k y| ≤
            C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) →
        ∃ ν : ℕ → ℕ, StrictMono ν ∧
          ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
            (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
              Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
                (cube4 (N_lat (ν j))) (a_lat (ν j))
                (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
                  (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos) r F.1) atTop
                (𝓝 (S r F))) ∧
            OffDiagLimitLaws C₀ S ∧
            0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ x.1 hbdd hpos)).re -
              ‖S 1 (oneOffDiag R hR x.1 hbdd)‖ ^ 2 ∧
            ∃ hS : OffDiagOSHyp S, ∃ ψ : OSHilbert (osDataOfOffDiag hS),
              inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0) := by
  obtain ⟨β_lat, hB, hV⟩ := Aperanton.OneStep4D.carrier_schedule_all_rungs C N_lat n hN0 hn a_lat
    ha x hR ht₀ hbdd hpos hre htight h2 hroom B
  refine ⟨β_lat, hB, fun hoffB ↦ ?_⟩
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  exact exists_limit_with_excited_ball N_lat (fun m ↦ ⟨n m, by rw [hN0 m]; ring⟩) a_lat ha
    ha_zero hIR β_lat C.continuous_wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv
    (fun _ ↦ plaqCellField C.wilsonPlaq) (fun _ ↦ 1) hr
    (fun m y U V h ↦ plaqCellField_local C.wilsonPlaq y U V h)
    (fun m y ↦ continuous_plaqCellField C.continuous_wilsonPlaq y)
    (fun m y v U ↦ plaqCellField_shift C.wilsonPlaq y v U)
    (fun m y U ↦ plaqCellField_cellRefl0 C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv y U)
    R hR t₀ ht₀ x.1 him hbdd hpos hV C₀ hC₀ hoffB

/-- **R4 FOR THE 24-FACE CUBE CELL FIELD OF EVERY CARRIER, ON ITS SCHEDULE OF THEOREM S** (an
addition after the stake: the field of the first row and of the rotation row of section 27). -/
theorem carrier_cube_exists_limit_with_excited_ball {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) (him : ∀ v : Spacetime4, (x.1 v).im = 0)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) (B : ℕ → ℝ)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, B m ≤ β_lat m) ∧
      ((∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
          |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ x.1 hbdd hpos) k y| ≤
            C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) →
        ∃ ν : ℕ → ℕ, StrictMono ν ∧
          ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
            (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
              Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
                (cube4 (N_lat (ν j))) (a_lat (ν j))
                (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
                  (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
                  R hR t₀ ht₀ x.1 hbdd hpos) r F.1) atTop
                (𝓝 (S r F))) ∧
            OffDiagLimitLaws C₀ S ∧
            0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ x.1 hbdd hpos)).re -
              ‖S 1 (oneOffDiag R hR x.1 hbdd)‖ ^ 2 ∧
            ∃ hS : OffDiagOSHyp S, ∃ ψ : OSHilbert (osDataOfOffDiag hS),
              inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0) := by
  obtain ⟨β_lat, hB, hV⟩ := Aperanton.OneStep4D.cube_schedule_all_rungs N_lat n hN0 hn a_lat ha
    (Aperanton.OneStep4D.isCentralSym_wilsonPlaq C)
    (Aperanton.OneStep4D.integral_wilsonPlaq_eq_zero C) (wilsonPlaq_one_pos C).ne' x hR ht₀ hbdd
    hpos hre htight h2 hroom B
  refine ⟨β_lat, hB, fun hoffB ↦ ?_⟩
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  exact exists_limit_with_excited_ball N_lat (fun m ↦ ⟨n m, by rw [hN0 m]; ring⟩) a_lat ha
    ha_zero hIR β_lat C.continuous_wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv
    (fun _ ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq) (fun _ ↦ 1) hr
    (fun m y U V h ↦
      Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_local C.wilsonPlaq y U V h)
    (fun m y ↦
      Aperanton.ContinuumO4Restoration4D.continuous_plaqCubeCellField C.continuous_wilsonPlaq y)
    (fun m y v U ↦
      Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_shift C.wilsonPlaq y v U)
    (fun m y U ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_cellRefl0 C.wilsonPlaq
      C.wilsonPlaq_conj C.wilsonPlaq_inv y U)
    R hR t₀ ht₀ x.1 him hbdd hpos hV C₀ hC₀ hoffB

/-- **A2: ROWS 2 TO 4 OF SECTION 27 AS ONE THEOREM.**  For the self-normalised 24-face cube field
of a carrier, on a schedule `β_lat` that the caller names and with a positive reflected variance at
every rung: the bound on the shells inside the balls of radius a quarter of the period (`hoffB`)
and the vanishing of the defect of the rotation of cosine `3/5` along the rungs (`hrot`) give ONE
subsequence with the convergence at every order, the record `EuclideanFields` of the limit, and a
vector of its Hilbert space orthogonal to the vacuum and not 0. -/
theorem carrier_cube_euclideanFields_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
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
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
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
        atTop (𝓝 0)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S, ∃ ψ : OSHilbert (osDataOfOffDiag hS),
          inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  obtain ⟨ν, hν, S, hconv, hlaws, hpv, hS, hψ⟩ :=
    exists_limit_with_excited_ball N_lat hN_even a_lat ha_pos ha_zero hIR β_lat
      C.continuous_wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv
      (fun _ ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq) (fun _ ↦ 1) hr
      (fun m y U V h ↦
        Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_local C.wilsonPlaq y U V h)
      (fun m y ↦
        Aperanton.ContinuumO4Restoration4D.continuous_plaqCubeCellField C.continuous_wilsonPlaq y)
      (fun m y v U ↦
        Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_shift C.wilsonPlaq y v U)
      (fun m y U ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_cellRefl0 C.wilsonPlaq
        C.wilsonPlaq_conj C.wilsonPlaq_inv y U)
      R hR t₀ ht₀ f hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB
  have ho4 : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F :=
    Aperanton.ContinuumO4Restoration4D.continuum_o4_of_lattice_perm_and_asymptotic_rot01
      N_lat a_lat β_lat C.wilsonPlaq_conj C.wilsonPlaq_inv
      (fun m ↦ selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos)
      (fun m σ y U ↦ Aperanton.ContinuumO4Restoration4D.selfNorm_ofPerm_invariant σ C.wilsonPlaq
        (β_lat m) (a_lat m) (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        (fun z W ↦ Aperanton.ContinuumO4Restoration4D.plaqCubeCellField_ofPerm σ C.wilsonPlaq
          C.wilsonPlaq_inv z W) R hR t₀ ht₀ f hf_bdd hf_pos y U)
      ν S hconv hS.l1 (fun n F ↦ (hrot n F).comp hν.tendsto_atTop)
  exact ⟨ν, hν, S, hconv,
    hlaws.euclideanFields hC₀ ho4 ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpv⟩, hS, hψ⟩

end Lattice

/-! ## G1 to G3 (page section 35). The gap in its contraction form passes to a limit of families -/

/-- **G1: THE FORM IS CONTINUOUS IN THE FAMILY.**  If families converge at every order on every
off-diagonal test function, their forms converge on every pair of combinations of generators. -/
theorem form_tendsto {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {Sk : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk k n F) atTop (𝓝 (S n F)))
    (x y : PChain →₀ ℝ) :
    Tendsto (fun k : ℕ ↦ form (Sk k) x y) atTop (𝓝 (form S x y)) := by
  have hpair : ∀ P Q : PChain,
      Tendsto (fun k : ℕ ↦ pairVal (Sk k) P Q) atTop (𝓝 (pairVal S P Q)) :=
    fun P Q ↦ hconv (P.r + Q.r) (timeOrderedOSPairOffDiag P.toChain Q.toChain)
  have hkern : ∀ P Q : PChain,
      Tendsto (fun k : ℕ ↦ kern (Sk k) P Q) atTop (𝓝 (kern S P Q)) := by
    intro P Q
    unfold kern
    exact (((Complex.continuous_re.tendsto _).comp (hpair P Q)).add
      ((Complex.continuous_re.tendsto _).comp (hpair Q P))).div_const 2
  simp only [form_apply]
  refine tendsto_finsetSum _ fun P _ ↦ tendsto_finsetSum _ fun Q _ ↦ ?_
  exact (hkern P Q).const_mul (x P * y Q)

/-- **G2: THE GAP IN ITS CONTRACTION FORM PASSES TO A LIMIT OF FAMILIES.**  The hypothesis is asked
for each `(x, t)` eventually in `k`; no bound uniform in `t` is asked. -/
theorem offDiag_hasMassGap_of_contraction {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S) {Sk : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ Sk k n F) atTop (𝓝 (S n F)))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ k : ℕ in atTop,
      |form (Sk k) x (shiftLin t x) - (form (Sk k) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (Sk k) x x - (form (Sk k) x (Finsupp.single vac 1)) ^ 2) * Real.exp (-Δ * t)) :
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ := by
  have hcl : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t →
      |form S x (shiftLin t x) - (form S x (Finsupp.single vac 1)) ^ 2| ≤
        (form S x x - (form S x (Finsupp.single vac 1)) ^ 2) * Real.exp (-Δ * t) := by
    intro x t ht
    have h1 := form_tendsto hconv x (shiftLin t x)
    have h2 := form_tendsto hconv x (Finsupp.single vac 1)
    have h3 := form_tendsto hconv x x
    have hL := (h1.sub (h2.pow 2)).abs
    have hR := (h3.sub (h2.pow 2)).mul_const (Real.exp (-Δ * t))
    exact le_of_tendsto_of_tendsto hL hR (hgap x ht)
  exact ⟨hΔ, os_semigroup_mass_gap (osDataOfOffDiag hS) hΔ
      (fun x ↦ form S x x - (form S x (Finsupp.single vac 1)) ^ 2) hcl,
    fun ψ ↦ os_vacuum_unique (osDataOfOffDiag hS) hΔ
      (fun x ↦ form S x x - (form S x (Finsupp.single vac 1)) ^ 2) hcl ψ⟩

section LatticeGap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The lattice Schwinger functionals of a rung on the off-diagonal spaces, as one family. -/
def latS (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ where
  toFun F := latticeSchwinger s β N a φ n F.1
  map_add' F H := by
    show latticeSchwinger s β N a φ n (F.1 + H.1) = _
    exact map_add _ _ _
  map_smul' c F := by
    show latticeSchwinger s β N a φ n (c • F.1) = c • latticeSchwinger s β N a φ n F.1
    exact map_smul _ _ _

lemma latS_apply (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    latS s β N a φ n F = latticeSchwinger s β N a φ n F.1 := rfl

/-- **G3: THE GAP OF A LIMIT OF THE LATTICE FROM THE CONTRACTION INEQUALITY ALONG THE RUNGS.**  The
inequality is asked along the full sequence of rungs, for each `(x, t)` eventually in the rung. -/
theorem offDiag_hasMassGap_of_lattice_contraction
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ) {s : G → ℝ}
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (ν : ℕ → ℕ) (hν : StrictMono ν)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F)))
    (hS : OffDiagOSHyp S) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)) x (shiftLin t x) -
          (form (latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)) x
            (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)) x x -
          (form (latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)) x
            (Finsupp.single vac 1)) ^ 2) * Real.exp (-Δ * t)) :
    Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ :=
  offDiag_hasMassGap_of_contraction hS
    (Sk := fun k ↦ latS s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)))
    (fun n F ↦ hconv n F) hΔ (fun x {t} ht ↦ hν.tendsto_atTop.eventually (hgap x ht))

/-- **A3 (page 36.2): THE THREE HYPOTHESES ON THE LATTICE IN ONE THEOREM.**  For the self-normalised
24-face cube field of a carrier, on a schedule `β_lat` that the caller names and with a positive
reflected variance at every rung: the bound on the shells inside the balls (`hoffB`), the vanishing
of the defect of the rotation of cosine `3/5` (`hrot`) and the contraction inequality at the rate
`Δ > 0` (`hgap`, for each `(x, t)` eventually in the rung) give ONE subsequence and one `S` with the
convergence at every order, the record `EuclideanFields`, the four properties of section 29, the gap
`Δ` of the datum, and a vector of its Hilbert space orthogonal to the vacuum and not 0.  None of the
three hypotheses is proved for a lattice. -/
theorem carrier_cube_euclidean_gap_ball {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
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
    (hoffB : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((N_lat m : ℝ) * a_lat m / 4) →
        |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
            R hR t₀ ht₀ f hf_bdd hf_pos) k y| ≤
          C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hrot : ∀ (k : ℕ) (F : OffDiagSchwartzSubmodule k),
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
        atTop (𝓝 0))
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ (x : PChain →₀ ℝ) {t : ℝ}, 0 ≤ t → ∀ᶠ m : ℕ in atTop,
      |form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (shiftLin t x) -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2| ≤
        (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x x -
          (form (latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos)) x (Finsupp.single vac 1)) ^ 2) *
          Real.exp (-Δ * t)) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
        (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
          Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
            (cube4 (N_lat (ν j))) (a_lat (ν j))
            (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
              (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
              R hR t₀ ht₀ f hf_bdd hf_pos) r F.1) atTop (𝓝 (S r F))) ∧
        EuclideanFields S (C₀ * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
        ∃ hS : OffDiagOSHyp S,
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag hS) Δ ∧
          ∃ ψ : OSHilbert (osDataOfOffDiag hS),
            inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨ν, hν, S, hconv, hEuc, hS, hψ⟩ :=
    carrier_cube_euclideanFields_ball C N_lat hN_even a_lat ha_pos ha_zero hIR β_lat R hR t₀ ht₀ f
      hf_im hf_bdd hf_pos hV C₀ hC₀ hoffB hrot
  exact ⟨ν, hν, S, hconv, hEuc, hS,
    offDiag_hasMassGap_of_lattice_contraction N_lat a_lat β_lat
      (fun m ↦ selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (Aperanton.ContinuumO4Restoration4D.plaqCubeCellField C.wilsonPlaq)
        R hR t₀ ht₀ f hf_bdd hf_pos) ν hν S hconv hS hΔ hgap, hψ⟩

end LatticeGap

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.wrap_not_in_ball
#print axioms Aperanton.OffDiagOSDatum.cell_eq_of_pointSite_eq
#print axioms Aperanton.OffDiagOSDatum.pointSite_ne_of_shell_ball
#print axioms Aperanton.OffDiagOSDatum.norm_latticeSchwinger_le_of_ball_shell_bound
#print axioms Aperanton.OffDiagOSDatum.exists_subseq_offDiag_euclidean_limit_ball
#print axioms Aperanton.OffDiagOSDatum.OffDiagLimitLaws.osHyp
#print axioms Aperanton.OffDiagOSDatum.exists_subseq_offDiag_laws_ball
#print axioms Aperanton.OffDiagOSDatum.exists_subseq_offDiag_osHyp_ball
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_selfNorm_laws
#print axioms Aperanton.OffDiagOSDatum.selfNorm_limit_mean_variance
#print axioms Aperanton.OffDiagOSDatum.selfNorm_limit_excited
#print axioms Aperanton.OffDiagOSDatum.exists_limit_with_excited_ball
#print axioms Aperanton.OffDiagOSDatum.carrier_exists_limit_with_excited_ball
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_exists_limit_with_excited_ball
#print axioms Aperanton.OffDiagOSDatum.OffDiagLimitLaws.euclideanFields
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_euclideanFields_ball
#print axioms Aperanton.OffDiagOSDatum.form_tendsto
#print axioms Aperanton.OffDiagOSDatum.carrier_cube_euclidean_gap_ball
#print axioms Aperanton.OffDiagOSDatum.offDiag_hasMassGap_of_contraction
#print axioms Aperanton.OffDiagOSDatum.offDiag_hasMassGap_of_lattice_contraction
