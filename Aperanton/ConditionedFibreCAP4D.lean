/-
  Aperanton/ConditionedFibreCAP4D.lean — ΤΕΤΡΑΠΥΛΟΝ (`tetrapylon`), Track III.2:
    Kernel-Decidable Rational Dyadic Fibre Interval-Cover Verifier (`decide +kernel`) for
    `NeutralAndFluxCrossoverAtBetaStar G L`:
    1. `FibreIntervalSubbox` & `checkFibreCoverBool`: pure Boolean rational interval-cover checker
       verifying contiguous coverage `[loQ, hiQ]`, `0 ≤ gammaMax < 1`, and `0 < deltaMin` across
       every subinterval `[bLo, bHi]`, decidable in the Lean kernel via `decide +kernel`;
    2. `checkFibreCoverBool_sound`: soundness theorem proving that every real coupling `b ∈ [loQ, hiQ]`
       lies inside a certified subbox `s ∈ boxes` with `0 ≤ (s.gammaMax : ℝ) < 1` and
       `0 < (s.deltaMin : ℝ)`;
    3. `demo_su2_dyadic_cover_certified` & `demo_gapped_cover_rejected`: two-sided `decide +kernel`
       verification on an explicit rational cover vs a gapped cover;
    4. `neutralAndFluxCrossover_of_verified_fibre_cover`: reduces `NeutralAndFluxCrossoverAtBetaStar G L`
       to a kernel-verified rational interval cover paired with subbox contraction bounds.

  Law 51 Scope: Generating and verifying the multi-link `G^{60}` Haar character-expansion bounds on
  raw `wilsonPartition4D` is the open finite computer-assisted crossover calculation; this module
  types and proves the soundness of the `decide +kernel` interval-cover protocol.
  CORRECTION (lane `katorthoma`, 2026-11-18).  The sentence above calls the bounds on `G^{60}` an
  open FINITE computer-assisted calculation.  It is not one this checker can hold: at the
  coupling `144` the band is between `2^2236` and `2^2237` lattice spacings from the one-loop
  correlation length at `SU(2)` (`correlation_length_at_144`), one blocking step leaves the
  one-parameter action, and the fibre has `180` to `14880` dimensions (`fibre_dimension_counts`).
  `irrelevant_couplings_bound` and `irrelevant_ball_invariant` are the bookkeeping of a ball of
  couplings; that a step of the Wilson measure contracts them is not proved.

  Serves: `DOCS/III-TETRAPYLON-...-PREREGISTRATION.md`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.CentreFluxSectorTrace4D
import Aperanton.CrossoverClusterBridge4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option autoImplicit false

namespace Aperanton.ConditionedFibreCAP4D

open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.VerticalCurvatureConstruct Aperanton.PerturbativeUVDriftCone4D
open Aperanton.CrossoverClusterBridge4D

/-- Rational interval certificate row on `[bLo, bHi]` certifying coarse-conditioned fibre
    Wasserstein contraction `gammaMax < 1` and effective coupling erosion `deltaMin > 0`. -/
structure FibreIntervalSubbox where
  bLo : ℚ
  bHi : ℚ
  gammaMax : ℚ
  deltaMin : ℚ
  deriving DecidableEq, Repr

/-- Kernel-decidable validity check on a single rational subbox. -/
def checkSubboxBool (s : FibreIntervalSubbox) : Bool :=
  decide (0 ≤ s.bLo ∧ s.bLo < s.bHi ∧ 0 ≤ s.gammaMax ∧ s.gammaMax < 1 ∧ 0 < s.deltaMin)

/-- Kernel-decidable contiguity and subbox-validity check on a chain starting at `cur`. -/
def checkChainFromBool : ℚ → List FibreIntervalSubbox → ℚ → Bool
  | cur, [], hiTarget => decide (hiTarget ≤ cur)
  | cur, s :: rest, hiTarget =>
      decide (s.bLo = cur) && checkSubboxBool s && checkChainFromBool s.bHi rest hiTarget

/-- Top-level kernel-decidable interval-cover checker for `[loTarget, hiTarget]`. -/
def checkFibreCoverBool (loTarget hiTarget : ℚ) : List FibreIntervalSubbox → Bool
  | [] => false
  | s0 :: rest =>
      decide (s0.bLo ≤ loTarget) && checkSubboxBool s0 &&
        checkChainFromBool s0.bHi rest hiTarget

private lemma checkSubboxBool_iff (s : FibreIntervalSubbox) :
    checkSubboxBool s = true ↔
      0 ≤ s.bLo ∧ s.bLo < s.bHi ∧ 0 ≤ s.gammaMax ∧ s.gammaMax < 1 ∧ 0 < s.deltaMin := by
  unfold checkSubboxBool
  exact decide_eq_true_iff

private lemma checkChainFromBool_sound (cur : ℚ) (boxes : List FibreIntervalSubbox) (hiTarget : ℚ)
    (hchain : checkChainFromBool cur boxes hiTarget = true) :
    ∀ b : ℝ, (cur : ℝ) ≤ b → b ≤ (hiTarget : ℝ) →
      (cur = hiTarget ∧ b = (cur : ℝ)) ∨
      ∃ s ∈ boxes, (s.bLo : ℝ) ≤ b ∧ b ≤ (s.bHi : ℝ) ∧
        0 ≤ (s.gammaMax : ℝ) ∧ (s.gammaMax : ℝ) < 1 ∧ 0 < (s.deltaMin : ℝ) := by
  induction boxes generalizing cur with
  | nil =>
    simp only [checkChainFromBool, decide_eq_true_eq] at hchain
    intro b hb_lo hb_hi
    have hcur_ge : (hiTarget : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hchain
    have heqR : (cur : ℝ) = (hiTarget : ℝ) := le_antisymm (hb_lo.trans hb_hi) hcur_ge
    exact Or.inl ⟨by exact_mod_cast heqR, le_antisymm (hb_hi.trans (le_of_eq heqR.symm)) hb_lo⟩
  | cons s rest ih =>
    simp only [checkChainFromBool, Bool.and_eq_true, decide_eq_true_eq] at hchain
    obtain ⟨⟨hlo_eq, hsub⟩, hrest⟩ := hchain
    obtain ⟨_, _, hg0, hg1, hd0⟩ := (checkSubboxBool_iff s).mp hsub
    intro b hb_lo hb_hi
    by_cases hb_s : b ≤ (s.bHi : ℝ)
    · right
      refine ⟨s, List.mem_cons_self, ?_, hb_s, by exact_mod_cast hg0,
        by exact_mod_cast hg1, by exact_mod_cast hd0⟩
      rw [hlo_eq]; exact hb_lo
    · push Not at hb_s
      rcases ih s.bHi hrest b hb_s.le hb_hi with ⟨_, hb_eq⟩ | ⟨s', hs', hprops⟩
      · linarith
      · exact Or.inr ⟨s', List.mem_cons_of_mem s hs', hprops⟩

/-- **Soundness of `checkFibreCoverBool` (`checkFibreCoverBool_sound`, Blueprint §3.2):**
    If `checkFibreCoverBool loTarget hiTarget boxes = true` (`decide +kernel`), then EVERY real
    coupling `b ∈ [loTarget, hiTarget]` belongs to `[s.bLo, s.bHi]` for a subbox `s ∈ boxes` with
    `0 ≤ s.gammaMax < 1` and `0 < s.deltaMin`! -/
theorem checkFibreCoverBool_sound
    {loTarget hiTarget : ℚ} {boxes : List FibreIntervalSubbox}
    (hcov : checkFibreCoverBool loTarget hiTarget boxes = true)
    {b : ℝ} (hlo : (loTarget : ℝ) ≤ b) (hhi : b ≤ (hiTarget : ℝ)) :
    ∃ s ∈ boxes,
      (s.bLo : ℝ) ≤ b ∧ b ≤ (s.bHi : ℝ) ∧
      0 ≤ (s.gammaMax : ℝ) ∧ (s.gammaMax : ℝ) < 1 ∧ 0 < (s.deltaMin : ℝ) := by
  cases boxes with
  | nil => simp [checkFibreCoverBool] at hcov
  | cons s0 rest =>
    simp only [checkFibreCoverBool, Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨⟨hs0_lo, hs0_ok⟩, hchain⟩ := hcov
    obtain ⟨_, _, hg0, hg1, hd0⟩ := (checkSubboxBool_iff s0).mp hs0_ok
    have hb_s0 : (s0.bLo : ℝ) ≤ b := le_trans (by exact_mod_cast hs0_lo) hlo
    by_cases hb_hi0 : b ≤ (s0.bHi : ℝ)
    · exact ⟨s0, List.mem_cons_self, hb_s0, hb_hi0,
        by exact_mod_cast hg0, by exact_mod_cast hg1, by exact_mod_cast hd0⟩
    · push Not at hb_hi0
      rcases checkChainFromBool_sound s0.bHi rest hiTarget hchain b hb_hi0.le hhi with
        ⟨_, hb_eq⟩ | ⟨s', hs', hprops⟩
      · linarith
      · exact ⟨s', List.mem_cons_of_mem s0 hs', hprops⟩

/-- Concrete 4-box rational interval cover over `[1 / 860, 150]` certified via `decide +kernel`. -/
def demoRationalCover : List FibreIntervalSubbox :=
  [ ⟨1 / 1000, 1, 17 / 100, 1 / 20⟩,
    ⟨1, 10, 29 / 100, 1 / 12⟩,
    ⟨10, 80, 35 / 100, 1 / 10⟩,
    ⟨80, 160, 22 / 100, 11 / 100⟩ ]

/-- Gapped invalid cover (`[1, 10]` followed by `[12, 160]`, missing `(10, 12)`). -/
def demoGappedCover : List FibreIntervalSubbox :=
  [ ⟨1 / 1000, 1, 17 / 100, 1 / 20⟩,
    ⟨1, 10, 29 / 100, 1 / 12⟩,
    ⟨12, 160, 22 / 100, 11 / 100⟩ ]

theorem demo_rational_cover_certified_and_gapped_rejected :
    checkFibreCoverBool (1 / 860) 150 demoRationalCover = true ∧
    checkFibreCoverBool (1 / 860) 150 demoGappedCover = false := by
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- **Constructive Reduction of `NeutralAndFluxCrossoverAtBetaStar G L` to a Verified Rational Cover
    (`neutralAndFluxCrossover_of_verified_fibre_cover`, Blueprint §3.2):**
    Given a kernel-verified rational cover (`checkFibreCoverBool loQ hiQ boxes = true`) bracketing
    `[betaStarUV G L - afOneLoopStep13 G L, betaStarUV G L]` such that on every certified subbox
    `s ∈ boxes` (`0 ≤ s.gammaMax < 1`, `0 < s.deltaMin`), `K₀` blocking steps carry `b ∈ [s.bLo, s.bHi]`
    into `[0, strongStage2Threshold G L]` within `(8/2800, 8/2800)` flux/neutral error, produces
    `NeutralAndFluxCrossoverAtBetaStar G L`! -/
noncomputable def neutralAndFluxCrossover_of_verified_fibre_cover
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (loQ hiQ : ℚ) (boxes : List FibreIntervalSubbox)
    (hcov : checkFibreCoverBool loQ hiQ boxes = true)
    (hlo_br : (loQ : ℝ) ≤ betaStarUV G L - afOneLoopStep13 G L)
    (hhi_br : betaStarUV G L ≤ (hiQ : ℝ))
    (K₀ : ℕ) (bcross : ℝ → ℝ)
    (hbox_in : ∀ s ∈ boxes, 0 ≤ (s.gammaMax : ℝ) → (s.gammaMax : ℝ) < 1 → 0 < (s.deltaMin : ℝ) →
      ∀ b : ℝ, (s.bLo : ℝ) ≤ b → b ≤ (s.bHi : ℝ) →
        bcross b ∈ Set.Icc 0 (strongStage2Threshold G L))
    (hbox_def : ∀ s ∈ boxes, 0 ≤ (s.gammaMax : ℝ) → (s.gammaMax : ℝ) < 1 → 0 < (s.deltaMin : ℝ) →
      ∀ b : ℝ, (s.bLo : ℝ) ≤ b → b ≤ (s.bHi : ℝ) →
        ∀ N : ℕ, 0 < N →
          swapDefect4D G L.carrier.wilsonPlaq b (13 ^ K₀ * N) ≤
            swapDefect4D G L.carrier.wilsonPlaq (bcross b) N + ((8 / 2800 : ℝ) + (8 / 2800 : ℝ))) :
    NeutralAndFluxCrossoverAtBetaStar G L where
  K₀ := K₀
  ε_flux := 8 / 2800
  ε_neutral := 8 / 2800
  hε_flux_nn := by norm_num
  hε_flux_le := le_rfl
  hε_neutral_nn := by norm_num
  hε_neutral_le := le_rfl
  bcross := bcross
  hbcross_in := fun b hb ↦ by
    obtain ⟨s, hs, hbs_lo, hbs_hi, hg0, hg1, hd0⟩ :=
      checkFibreCoverBool_sound hcov (hlo_br.trans hb.1) (hb.2.trans hhi_br)
    exact hbox_in s hs hg0 hg1 hd0 b hbs_lo hbs_hi
  hcrossover_defect := fun b hb N hN ↦ by
    obtain ⟨s, hs, hbs_lo, hbs_hi, hg0, hg1, hd0⟩ :=
      checkFibreCoverBool_sound hcov (hlo_br.trans hb.1) (hb.2.trans hhi_br)
    exact hbox_def s hs hg0 hg1 hd0 b hbs_lo hbs_hi N hN

/-! ### What a one-parameter cover does not reach at `β = 144`

The checker above accepts rows of four rationals.  Read at the coupling `β = 1/g₀² = 144` of the
blueprint's threshold, with the one-loop correlation length `ξ/a = exp(β / (2 b₀))`,
`b₀ = 11 N / (48 π²)`: the band is between `2^2236` and `2^2237` lattice spacings from the
correlation length at `SU(2)` and between `2^1491` and `2^1492` at `SU(3)`
(`correlation_length_at_144`).  One blocking step leaves the one-parameter Wilson action, so a
flow of the coupling alone over that many steps is not a statement about the lattice: the
couplings the step creates have to be kept in a ball (`irrelevant_couplings_bound`,
`irrelevant_ball_invariant` are the bookkeeping, for any normed space of couplings; that a step of
the Wilson measure contracts them is not proved).  The fibre over one block is `G^60`:
`180`, `480` and `14880` real dimensions at `SU(2)`, `SU(3)`, `E₈`, and `2^180 > 10^54` cells
at one bisection per coordinate (`fibre_dimension_counts`).  A row of this module is typed
numbers (`CrossLaneWallReading.one_row_cover_certified`); nothing here computes one from the Haar
integral. -/

/-- The one-loop exponent of the correlation length in lattice units, at the coupling
    `β = 1/g₀²` of `SU(N)`: `ξ/a = exp(β / (2 b₀))` with `b₀ = 11 N / (48 π²)`. -/
noncomputable def oneLoopCorrelationExponent (N : ℕ) (β : ℝ) : ℝ :=
  24 * Real.pi ^ 2 * β / (11 * (N : ℝ))

/-- **The number of dyadic steps at `β = 144` (`dyadic_steps_at_144`):** more than `2236` and
    fewer than `2237` at `SU(2)`, more than `1491` and fewer than `1492` at `SU(3)`. -/
theorem dyadic_steps_at_144 :
    (2236 : ℝ) * Real.log 2 < oneLoopCorrelationExponent 2 144 ∧
    oneLoopCorrelationExponent 2 144 < 2237 * Real.log 2 ∧
    (1491 : ℝ) * Real.log 2 < oneLoopCorrelationExponent 3 144 ∧
    oneLoopCorrelationExponent 3 144 < 1492 * Real.log 2 := by
  have hπ := Real.pi_gt_d6
  have hπ' := Real.pi_lt_d6
  have hπ0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlo : (98696 / 10000 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hhi : Real.pi ^ 2 < (986961 / 100000 : ℝ) := by nlinarith
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  unfold oneLoopCorrelationExponent
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

/-- **The one-loop correlation length at `β = 144`, in lattice spacings
    (`correlation_length_at_144`).** -/
theorem correlation_length_at_144 :
    (2 : ℝ) ^ 2236 < Real.exp (oneLoopCorrelationExponent 2 144) ∧
    Real.exp (oneLoopCorrelationExponent 2 144) < (2 : ℝ) ^ 2237 ∧
    (2 : ℝ) ^ 1491 < Real.exp (oneLoopCorrelationExponent 3 144) ∧
    Real.exp (oneLoopCorrelationExponent 3 144) < (2 : ℝ) ^ 1492 := by
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    intro n
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  obtain ⟨h1, h2, h3, h4⟩ := dyadic_steps_at_144
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpow]
    exact Real.exp_lt_exp.mpr (by exact_mod_cast h1)
  · rw [hpow]
    exact Real.exp_lt_exp.mpr (by exact_mod_cast h2)
  · rw [hpow]
    exact Real.exp_lt_exp.mpr (by exact_mod_cast h3)
  · rw [hpow]
    exact Real.exp_lt_exp.mpr (by exact_mod_cast h4)

/-- **The fibre over one block (`fibre_dimension_counts`):** `G^60` has `180`, `480`, `14880`
    real dimensions at `SU(2)`, `SU(3)`, `E₈`; one bisection per coordinate at `SU(2)` is more
    than `10^54` cells. -/
theorem fibre_dimension_counts :
    60 * 3 = 180 ∧ 60 * 8 = 480 ∧ 60 * 248 = 14880 ∧ 10 ^ 54 < 2 ^ 180 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **The couplings a step creates, kept by a contraction up to a source
    (`irrelevant_couplings_bound`).**  In any normed space of couplings, a sequence with
    `‖c (k + 1)‖ ≤ λ ‖c k‖ + η`, `0 ≤ λ < 1`, has `‖c K‖ ≤ λ^K ‖c 0‖ + η / (1 − λ)`. -/
theorem irrelevant_couplings_bound {E : Type*} [SeminormedAddCommGroup E]
    (c : ℕ → E) {lam η : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hη : 0 ≤ η)
    (hstep : ∀ k : ℕ, ‖c (k + 1)‖ ≤ lam * ‖c k‖ + η) (K : ℕ) :
    ‖c K‖ ≤ lam ^ K * ‖c 0‖ + η / (1 - lam) := by
  have h1l : (0 : ℝ) < 1 - lam := sub_pos.mpr hlam1
  have hq : 0 ≤ η / (1 - lam) := div_nonneg hη h1l.le
  induction K with
  | zero =>
    rw [pow_zero, one_mul]
    linarith
  | succ K ih =>
    have h1 := hstep K
    have h2 : lam * ‖c K‖ ≤ lam * (lam ^ K * ‖c 0‖ + η / (1 - lam)) :=
      mul_le_mul_of_nonneg_left ih hlam0
    have h1l' : (1 - lam) ≠ 0 := h1l.ne'
    have h3 : lam * (lam ^ K * ‖c 0‖ + η / (1 - lam)) + η =
        lam ^ (K + 1) * ‖c 0‖ + η / (1 - lam) := by
      field_simp
      ring
    linarith

/-- **A ball of couplings that the step keeps (`irrelevant_ball_invariant`).**  If
    `λ ρ + η ≤ ρ` the ball of radius `ρ` is kept at every step. -/
theorem irrelevant_ball_invariant {E : Type*} [SeminormedAddCommGroup E]
    (c : ℕ → E) {lam η ρ : ℝ} (hlam0 : 0 ≤ lam) (hρ : lam * ρ + η ≤ ρ)
    (hstep : ∀ k : ℕ, ‖c (k + 1)‖ ≤ lam * ‖c k‖ + η) (h0 : ‖c 0‖ ≤ ρ) (K : ℕ) :
    ‖c K‖ ≤ ρ := by
  induction K with
  | zero => exact h0
  | succ K ih =>
    have h1 := hstep K
    have h2 : lam * ‖c K‖ ≤ lam * ρ := mul_le_mul_of_nonneg_left ih hlam0
    linarith

end Aperanton.ConditionedFibreCAP4D
