/-
  Aperanton/ColdBoxHighDimFibreAndSlope4D.lean — Blueprint Module 4 (2026-11-18 Blueprint Step I.2)
  + Scratch Salvage:
  HIGH-DIMENSIONAL G^{60} FIBRE CASIMIR LOOP CENSUS, SALVAGED LINEAR SPARSE HESSIAN COERCIVITY
  CERTIFIER WITH GENUINE `Fin d_f → ℝ` BOCHNER-INTEGRAL GAUSSIAN NORMALIZATION & RESCALING
  CANCELLATION, PEIERLS 3/1600 HOT-COLLAR CLOSURE, 2-LOOP LATTICE SPACING a(β), AND SHARP
  CUBIC-VS-LINEAR SUBLEVEL SLOPE GAIN THRESHOLD ON KERNEL `swapDefect4D`.

  Serves: `DOCS/III-BALABAN-MULTISCALE-FIBRE-SLOPE-4D-PREREGISTRATION.md`
  (committed FIRST at `4165f92eec`, Section 6 peer audit `9cd78f3329`, Section 7 addendum `49a96e947c`).
  Seat `ym-rg-fibre`, 2026-11-18.

  LABEL DISAMBIGUATION (Section 6 item 6 / Section 7 item 6):
  All labels (`Step I.2`, `CF1–CF4`) in this module refer to the 2026-11-18 blueprint plan, NOT to
  `ClaySpec` section labels (`CP-10` of §§76/78/83, `K57` of `ClaySpecMeanCluster4D`, `E1–E7` of §56,
  or `UR1–UR6` of `RungOrbitUnboundedCold4D`).

  LAW-38 DEDUPLICATION & SCRATCH SALVAGE NOTE:
  - `UnboundedColdDichotomy4D` (`Q10–Q13`), `UnboundedColdCouplings4D` (`Q14–Q20`),
    `UnboundedColdRetype4D` (`T10–T12`, `Q9c–Q9e`), `SeamResolventControl4D`,
    `TempleKatoFeynmanHellmann4D` (`TriedSolution1`), `SwapDefectSublevelSlopeAll4D`, and
    `RungOrbitUnboundedCold4D` (`UR1–UR5`) are ALREADY landed in `Aperanton/` and are NOT duplicated.
  - `TriedSolution2_DomCertLinear.lean` (not yet in `Aperanton/`, previously dependent on
    `CertKernel.RationalPSD`) is SALVAGED here as a self-contained `Aperanton`-native single-pass
    sparse diagonal-dominance PSD & coercivity certifier (`FibreLoadTree`, `FibreHessianDomCert`,
    `soundR`, `soundR_psd`, `decide` KATs & negative controls) for `G^{60}` fibre Hessians,
    coupled directly to genuine `Fin c.n → ℝ` Lebesgue Bochner integrals!

  WHAT THIS MODULE PROVES UNCONDITIONALLY FROM `[propext, Classical.choice, Quot.sound]`:
  - **Section 1 (CF1a–c — `G^{60}` Casimir-Loop Census, Salvaged Sparse Hessian Coercivity Certifier,
    & Genuine `Fin c.n → ℝ` Bochner-Integral Gaussian Rescaling / Normalization Cancellation):**
    1. Exact `G^{60}` fibre coordinate counts (`180 ≤ fibreDim60 R ≤ 14,880`) and adjoint-Casimir-
       contracted loop factors `casimirFibreLoopDim R := R.dualCoxeter * fibreDim60 R`
       (`360 ≤ casimirFibreLoopDim R ≤ 446,400` at `E₈^{60}`: `30 * 14,880 = 446,400`) across all
       rank-`≤ 8` compact simple groups and an explicit verified 20-group benchmark roster.
    2. Salvaged `FibreLoadTree` + `FibreHessianDomCert` (`soundR`, `soundR_psd`, `decide` KATs
       including coercive 4-mode fibre Hessian and massive Dirichlet Laplacian, plus indefinite &
       out-of-bounds negative controls).
    3. **Genuine `Fin c.n → ℝ` Lebesgue Bochner integrals (`fibreHessian_exp_integrable`,
       `fibreHessian_anharmonic_integrable_and_partition_pos`, `fibreHessian_bochner_norm_and_rescaling_cancel`):**
       for ANY coercive `FibreHessianDomCert` (`c.check = true`, `0 < c.γ`), proves `Integrable`
       of Gaussian & bounded-below anharmonic weights over `Fin c.n → ℝ`, strict positivity of the
       Bochner partition function `0 < ∫ x : Fin c.n → ℝ, Real.exp (-(c.quadFormR x / 2) - V x)`,
       and exact cancellation of BOTH action shift `Real.exp c₀` AND coordinate-rescaling Jacobian
       `(s ^ c.n)⁻¹` (`g^{-14880}` at `E₈^{60}`) in the genuine `Fin c.n → ℝ` Bochner expectation ratio!
    4. Uniform Casimir-contracted quartic remainder ratio scaling `O(c₄ * g² * h^∨ * d_f)` across
       all rank-`≤ 8` compact simple groups up to `E₈^{60}` (`g² ≤ η / (446,400 * c₄)`).
  - **Section 2 (CF2 — Peierls Hot-Collar Suppression Inside the Exact `3 / 1600` Slack):**
    Proves exact `17 / 1600 + 3 / 1600 = 1 / 80` cold-box closure, explicit exponential Peierls
    coupling threshold, weighted-cold Wilson closure via `ColdBoxOptionEvaluation4D` directly on
    kernel `swapDefect4D`, and two-sided refutations for any overshoot `> 3 / 1600` (witness `1 / 500`,
    and `4 / 9` resolvent seam from `SeamResolventControl4D.rescaled_seam_exceeds_3_1600_budget`).
  - **Section 3 (CF3 — Exact 2-Loop Asymptotic-Scaling Lattice Spacing `a(β)`):**
    Defines `twoLoopLatticeSpacing Λ_lat b0 b1 g2 := Λ_lat⁻¹ * (b0 * g2)^(-b1 / (2 b0²)) * exp(-1 / (2 b0 g2))`,
    proves positivity, exact universal exponent `-51 / 121` across every valid `CompactSimpleRootType`
    (composing `TraceAmplitude.twoLoop_exponent`), exact logarithmic derivative, and continuum limit
    `a(g²) → 0` as `g² → 0⁺`.
  - **Section 4 (CF4 — Sharp Cubic-vs-Linear Slope Gain Threshold on Kernel `swapDefect4D`,
    `analyticControl` Divergent-Gain Refutation, & Raw Transfer Feynman–Hellmann Composition):**
    1. `cubic_log_slope_doubling_gains_bounded`: proves unconditionally that cubic-in-side defect
       slope `c * 8^k * (k + 1)` yields uniformly bounded doubling gains `≤ 1 / (1050 * c)` for all `n`
       (never diverging), sharply contrasting with `Klitys.lastColdOf_dyadic_tendsto_of_linear_slopes`
       where linear-in-`k` sublevel slope `c * (k + 1)` on kernel `swapDefect4D` diverges harmonically.
    2. `analyticControl_refutes_divergent_sublevel_gains`: proves that `UnboundedColdCouplings4D.analyticControl`
       (`Q14–Q20`, satisfying all 12 soft laws + real analyticity on `(0, ∞)`) admits NO divergent
       sequence of cold dyadic couplings `b_k → +∞` with `analyticControl (b_k) (2^k * M) ≤ 1 / 80`.
    3. `raw_transfer_feynman_hellmann_and_periodic_zero_seam`: composes
       `TempleKatoFeynmanHellmann4D.transfer_feynman_hellmann_logSlope_of_aggregate` and
       `SeamResolventControl4D` directly on raw partition traces `2 log Tr(T^N) - log Tr(T^{2N})`.

  WHAT THIS MODULE IS NOT (LAW 51):
  No Peierls hot-collar probability bound `≤ 3 / 1600` and no slope bound on bare `wilsonPartition4D`
  is proved unconditionally here. Neither `(UNB)` nor the 4D continuum Yang–Mills mass gap is proved.
-/
import Aperanton.BalabanMultiscaleDescent4D
import Aperanton.ColdBoxOptionEvaluation4D
import Aperanton.SeamResolventControl4D
import Aperanton.NonPerturbativeCrossoverBase
import Aperanton.RectExpMoment

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false

namespace Aperanton.ColdBoxHighDimFibreAndSlope4D

open Finset Real Filter Topology MeasureTheory
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.ContinuumRungBridge4D Aperanton.UnboundedCold
open Aperanton.BalabanUVMultiscale Aperanton.TraceAmplitude
open Aperanton.AllCompactSimpleLieGroups Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SeamResolventControl4D Aperanton.TempleKatoFeynmanHellmann4D
open Aperanton.ColdBoxCompanionSpecs4D Aperanton.SectorPurity
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxSectorTrace4D
open Aperanton.Klitys Aperanton.RungOrbitUnboundedCold4D
open Aperanton.SimpleLieMatrixReduction4D

/-! ## Section 1a (CF1a): `G^{60}` Fibre Dimension & Adjoint-Casimir Loop Census -/

/-- Real coordinate dimension `d_f = 60 * dim 𝔤` of the single-block fibre `G^{60}` for a compact
    simple root type `R`. -/
def fibreDim60 (R : CompactSimpleRootType) : ℕ :=
  60 * R.lieDim

/-- Adjoint-Casimir-contracted quartic loop factor `h^∨ * d_f = R.dualCoxeter * (60 * dim 𝔤)`
    entering the 4-point anharmonic remainder `O(c₄ * g² * h^∨ * d_f)` on `G^{60}`
    (`30 * 14,880 = 446,400` at `E₈^{60}`). -/
def casimirFibreLoopDim (R : CompactSimpleRootType) : ℕ :=
  R.dualCoxeter * fibreDim60 R

/-- Exact `G^{60}` fibre coordinate counts across low-rank classical and all 5 exceptional simple
    types up to `E₈^{60}` (`14,880` real fibre coordinates). -/
theorem fibreDim60_exceptional_and_low_rank_census :
    fibreDim60 (.typeA 1) = 180 ∧
    fibreDim60 (.typeA 2) = 480 ∧
    fibreDim60 .typeG2 = 840 ∧
    fibreDim60 .typeF4 = 3120 ∧
    fibreDim60 .typeE6 = 4680 ∧
    fibreDim60 .typeE7 = 7980 ∧
    fibreDim60 .typeE8 = 14880 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact adjoint-Casimir loop dimensions `h^∨ * 60 * dim 𝔤` across low-rank and exceptional types
    up to `E₈^{60}` (`30 * 14,880 = 446,400`). -/
theorem casimirFibreLoopDim_census :
    casimirFibreLoopDim (.typeA 1) = 360 ∧
    casimirFibreLoopDim (.typeA 2) = 1440 ∧
    casimirFibreLoopDim .typeG2 = 3360 ∧
    casimirFibreLoopDim .typeF4 = 28080 ∧
    casimirFibreLoopDim .typeE6 = 56160 ∧
    casimirFibreLoopDim .typeE7 = 143640 ∧
    casimirFibreLoopDim .typeE8 = 446400 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every valid compact simple root type has `180 ≤ fibreDim60 R` and `360 ≤ casimirFibreLoopDim R`. -/
theorem fibreDim60_and_casimir_ge_su2 (R : CompactSimpleRootType) (hR : R.isValid) :
    180 ≤ fibreDim60 R ∧ 360 ≤ casimirFibreLoopDim R := by
  have h180 : 180 ≤ fibreDim60 R := by
    unfold fibreDim60
    cases R with
    | typeA r =>
      simp only [CompactSimpleRootType.isValid] at hR
      simp only [CompactSimpleRootType.lieDim]
      have h3 : 3 ≤ r * (r + 2) := by nlinarith
      omega
    | typeB r =>
      simp only [CompactSimpleRootType.isValid] at hR
      simp only [CompactSimpleRootType.lieDim]
      have h10 : 10 ≤ r * (2 * r + 1) := by nlinarith
      omega
    | typeC r =>
      simp only [CompactSimpleRootType.isValid] at hR
      simp only [CompactSimpleRootType.lieDim]
      have h3 : 3 ≤ r * (2 * r + 1) := by nlinarith
      omega
    | typeD r =>
      simp only [CompactSimpleRootType.isValid] at hR
      simp only [CompactSimpleRootType.lieDim]
      have h28 : 28 ≤ r * (2 * r - 1) := by
        have h1 : 7 ≤ 2 * r - 1 := by omega
        nlinarith
      omega
    | typeG2 => decide
    | typeF4 => decide
    | typeE6 => decide
    | typeE7 => decide
    | typeE8 => decide
  have hh2 : 2 ≤ R.dualCoxeter := dualCoxeter_ge_two R hR
  refine ⟨h180, ?_⟩
  unfold casimirFibreLoopDim
  exact Nat.mul_le_mul hh2 h180

/-- Every compact simple root type of rank `≤ 8` satisfies BOTH `fibreDim60 R ≤ 14880`
    AND `casimirFibreLoopDim R ≤ 446400` (`E₈^{60}` ceiling). -/
theorem fibreDim60_and_casimir_le_E8_of_rank_le_eight (R : CompactSimpleRootType)
    (hr : R.rank ≤ 8) :
    fibreDim60 R ≤ 14880 ∧ casimirFibreLoopDim R ≤ 446400 := by
  unfold casimirFibreLoopDim fibreDim60
  cases R with
  | typeA r =>
    simp only [CompactSimpleRootType.rank] at hr
    simp only [CompactSimpleRootType.lieDim, CompactSimpleRootType.dualCoxeter]
    have h80 : r * (r + 2) ≤ 80 := by nlinarith
    have hh9 : r + 1 ≤ 9 := by omega
    have hmul : (r + 1) * (60 * (r * (r + 2))) ≤ 9 * (60 * 80) :=
      Nat.mul_le_mul hh9 (Nat.mul_le_mul_left 60 h80)
    omega
  | typeB r =>
    simp only [CompactSimpleRootType.rank] at hr
    simp only [CompactSimpleRootType.lieDim, CompactSimpleRootType.dualCoxeter]
    have h136 : r * (2 * r + 1) ≤ 136 := by nlinarith
    have hh15 : 2 * r - 1 ≤ 15 := by omega
    have hmul : (2 * r - 1) * (60 * (r * (2 * r + 1))) ≤ 15 * (60 * 136) :=
      Nat.mul_le_mul hh15 (Nat.mul_le_mul_left 60 h136)
    omega
  | typeC r =>
    simp only [CompactSimpleRootType.rank] at hr
    simp only [CompactSimpleRootType.lieDim, CompactSimpleRootType.dualCoxeter]
    have h136 : r * (2 * r + 1) ≤ 136 := by nlinarith
    have hh9 : r + 1 ≤ 9 := by omega
    have hmul : (r + 1) * (60 * (r * (2 * r + 1))) ≤ 9 * (60 * 136) :=
      Nat.mul_le_mul hh9 (Nat.mul_le_mul_left 60 h136)
    omega
  | typeD r =>
    simp only [CompactSimpleRootType.rank] at hr
    simp only [CompactSimpleRootType.lieDim, CompactSimpleRootType.dualCoxeter]
    have h120 : r * (2 * r - 1) ≤ 120 := by
      have h1 : 2 * r - 1 ≤ 15 := by omega
      nlinarith
    have hh14 : 2 * r - 2 ≤ 14 := by omega
    have hmul : (2 * r - 2) * (60 * (r * (2 * r - 1))) ≤ 14 * (60 * 120) :=
      Nat.mul_le_mul hh14 (Nat.mul_le_mul_left 60 h120)
    omega
  | typeG2 => decide
  | typeF4 => decide
  | typeE6 => decide
  | typeE7 => decide
  | typeE8 => decide

/-- Explicit 20-group benchmark roster of distinct valid compact simple root types up to `E₈`:
    `A₁..A₅` (5), `B₂..B₅` (4), `C₃..C₅` (3), `D₄..D₆` (3), and exceptional `G₂, F₄, E₆, E₇, E₈` (5). -/
def compactSimple20Types : List CompactSimpleRootType :=
  [.typeA 1, .typeA 2, .typeA 3, .typeA 4, .typeA 5,
   .typeB 2, .typeB 3, .typeB 4, .typeB 5,
   .typeC 3, .typeC 4, .typeC 5,
   .typeD 4, .typeD 5, .typeD 6,
   .typeG2, .typeF4, .typeE6, .typeE7, .typeE8]

/-- All 20 compact simple benchmark types are pairwise distinct, valid, rank `≤ 8`, and satisfy
    `180 ≤ fibreDim60 R ≤ 14880` and `360 ≤ casimirFibreLoopDim R ≤ 446400`. -/
theorem compactSimple20Types_verified :
    compactSimple20Types.length = 20 ∧
    compactSimple20Types.Nodup ∧
    (∀ R ∈ compactSimple20Types,
      R.isValid ∧ R.rank ≤ 8 ∧
      180 ≤ fibreDim60 R ∧ fibreDim60 R ≤ 14880 ∧
      360 ≤ casimirFibreLoopDim R ∧ casimirFibreLoopDim R ≤ 446400) := by
  decide

/-! ## Section 1b (CF1c): Salvaged Single-Pass Sparse Diagonal-Dominance Fibre Hessian Certifier
    (Salvaged from `TriedSolution2_DomCertLinear.lean`, 100% self-contained in `Aperanton`) -/

/-- Weighted off-diagonal symmetric edge `(i, j, v)` representing `2 v x_i x_j` in a sparse Hessian. -/
abbrev FibreWPair := ℕ × ℕ × ℚ

/-- Computable absolute value on `ℚ` for pure-kernel reduction. -/
def absQ (q : ℚ) : ℚ :=
  if 0 ≤ q then q else -q

lemma absQ_cast (q : ℚ) : ((absQ q : ℚ) : ℝ) = |(q : ℝ)| := by
  unfold absQ
  split_ifs with h
  · have hr : 0 ≤ (q : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg hr]
  · have hr : (q : ℝ) < 0 := by
      have hq : q < 0 := lt_of_not_ge h
      exact_mod_cast hq
    rw [abs_of_neg hr, Rat.cast_neg]

/-- Lazy sparse binary tree over `[0, 2^d)` storing accumulated rational vertex loads
    by pure structural recursion (reduces directly inside Lean's kernel `decide`). -/
inductive FibreLoadTree : Type
  | zero : FibreLoadTree
  | leaf : ℚ → FibreLoadTree
  | branch : FibreLoadTree → FibreLoadTree → FibreLoadTree

/-- Pointwise semantic lookup at index `k < 2^d`. -/
def getFibreLoad : ℕ → FibreLoadTree → ℕ → ℚ
  | _, .zero, _ => 0
  | 0, .leaf w, _ => w
  | 0, .branch _ _, _ => 0
  | _ + 1, .leaf _, _ => 0
  | d + 1, .branch L R, k =>
      if k < 2 ^ d then getFibreLoad d L k else getFibreLoad d R (k - 2 ^ d)

/-- Add `dv : ℚ` to slot `idx < 2^d` by pure structural recursion on `d : ℕ`. -/
def addFibreLoad : ℕ → ℕ → ℚ → FibreLoadTree → FibreLoadTree
  | 0, _, dv, .zero => .leaf dv
  | 0, _, dv, .leaf w => .leaf (w + dv)
  | 0, _, dv, .branch _ _ => .leaf dv
  | d + 1, idx, dv, .zero =>
      if idx < 2 ^ d then .branch (addFibreLoad d idx dv .zero) .zero
      else .branch .zero (addFibreLoad d (idx - 2 ^ d) dv .zero)
  | d + 1, idx, dv, .leaf _ =>
      if idx < 2 ^ d then .branch (addFibreLoad d idx dv .zero) .zero
      else .branch .zero (addFibreLoad d (idx - 2 ^ d) dv .zero)
  | d + 1, idx, dv, .branch L R =>
      if idx < 2 ^ d then .branch (addFibreLoad d idx dv L) R
      else .branch L (addFibreLoad d (idx - 2 ^ d) dv R)

theorem getFibreLoad_addFibreLoad : ∀ (d idx : ℕ) (dv : ℚ) (t : FibreLoadTree),
    idx < 2 ^ d →
    ∀ k < 2 ^ d,
      getFibreLoad d (addFibreLoad d idx dv t) k =
        getFibreLoad d t k + (if idx = k then dv else 0)
  | 0, idx, dv, .zero, hidx, k, hk => by
    have hi0 : idx = 0 := by simpa using hidx
    have hk0 : k = 0 := by simpa using hk
    subst hi0; subst hk0
    simp [addFibreLoad, getFibreLoad]
  | 0, idx, dv, .leaf w, hidx, k, hk => by
    have hi0 : idx = 0 := by simpa using hidx
    have hk0 : k = 0 := by simpa using hk
    subst hi0; subst hk0
    simp [addFibreLoad, getFibreLoad]
  | 0, idx, dv, .branch _ _, hidx, k, hk => by
    have hi0 : idx = 0 := by simpa using hidx
    have hk0 : k = 0 := by simpa using hk
    subst hi0; subst hk0
    simp [addFibreLoad, getFibreLoad]
  | d + 1, idx, dv, .zero, hidx, k, hk => by
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    simp only [addFibreLoad]
    by_cases hi : idx < 2 ^ d <;> by_cases hkl : k < 2 ^ d
    · simp only [hi, hkl, ↓reduceIte, getFibreLoad]
      rw [getFibreLoad_addFibreLoad d idx dv .zero hi k hkl]
      simp [getFibreLoad]
    · have hne : idx ≠ k := by omega
      simp [hi, hkl, getFibreLoad, hne]
    · have hne : idx ≠ k := by omega
      simp [hi, hkl, getFibreLoad, hne]
    · have hi' : idx - 2 ^ d < 2 ^ d := by omega
      have hk' : k - 2 ^ d < 2 ^ d := by omega
      have heq : (idx - 2 ^ d = k - 2 ^ d) ↔ (idx = k) := by omega
      simp only [hi, hkl, ↓reduceIte, getFibreLoad]
      rw [getFibreLoad_addFibreLoad d (idx - 2 ^ d) dv .zero hi' (k - 2 ^ d) hk']
      simp [getFibreLoad, heq]
  | d + 1, idx, dv, .leaf _, hidx, k, hk => by
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    simp only [addFibreLoad]
    by_cases hi : idx < 2 ^ d <;> by_cases hkl : k < 2 ^ d
    · simp only [hi, hkl, ↓reduceIte, getFibreLoad]
      rw [getFibreLoad_addFibreLoad d idx dv .zero hi k hkl]
      simp [getFibreLoad]
    · have hne : idx ≠ k := by omega
      simp [hi, hkl, getFibreLoad, hne]
    · have hne : idx ≠ k := by omega
      simp [hi, hkl, getFibreLoad, hne]
    · have hi' : idx - 2 ^ d < 2 ^ d := by omega
      have hk' : k - 2 ^ d < 2 ^ d := by omega
      have heq : (idx - 2 ^ d = k - 2 ^ d) ↔ (idx = k) := by omega
      simp only [hi, hkl, ↓reduceIte, getFibreLoad]
      rw [getFibreLoad_addFibreLoad d (idx - 2 ^ d) dv .zero hi' (k - 2 ^ d) hk']
      simp [getFibreLoad, heq]
  | d + 1, idx, dv, .branch L R, hidx, k, hk => by
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    simp only [addFibreLoad]
    by_cases hi : idx < 2 ^ d <;> by_cases hkl : k < 2 ^ d
    · simp only [hi, hkl, ↓reduceIte, getFibreLoad]
      exact getFibreLoad_addFibreLoad d idx dv L hi k hkl
    · have hne : idx ≠ k := by omega
      simp [hi, hkl, getFibreLoad, hne]
    · have hne : idx ≠ k := by omega
      simp [hi, hkl, getFibreLoad, hne]
    · have hi' : idx - 2 ^ d < 2 ^ d := by omega
      have hk' : k - 2 ^ d < 2 ^ d := by omega
      have heq : (idx - 2 ^ d = k - 2 ^ d) ↔ (idx = k) := by omega
      simp only [hi, hkl, ↓reduceIte, getFibreLoad]
      rw [getFibreLoad_addFibreLoad d (idx - 2 ^ d) dv R hi' (k - 2 ^ d) hk']
      simp only [heq]

/-- Prepend `m` zeros onto `acc` using pure cons operations (`O(m)`, zero `++`). -/
def prependZerosQ : ℕ → List ℚ → List ℚ
  | 0, acc => acc
  | m + 1, acc => 0 :: prependZerosQ m acc

theorem length_prependZerosQ (m : ℕ) (acc : List ℚ) :
    (prependZerosQ m acc).length = m + acc.length := by
  induction m with
  | zero => simp [prependZerosQ]
  | succ m ih => simp [prependZerosQ, ih, Nat.succ_add]

theorem getD_prependZerosQ (m : ℕ) (acc : List ℚ) (k : ℕ) :
    (prependZerosQ m acc).getD k 0 = if k < m then 0 else acc.getD (k - m) 0 := by
  induction m generalizing k with
  | zero => simp [prependZerosQ]
  | succ m ih =>
    cases k with
    | zero => simp [prependZerosQ]
    | succ k' =>
      simp only [prependZerosQ, List.getD_cons_succ, ih k', Nat.succ_lt_succ_iff, Nat.succ_sub_succ]

/-- Linear-work `O(2^d)` cons-only in-order flatten of `FibreLoadTree` onto `acc`. -/
def flattenFibreLoadsAux : ℕ → FibreLoadTree → List ℚ → List ℚ
  | d, .zero, acc => prependZerosQ (2 ^ d) acc
  | 0, .leaf w, acc => w :: acc
  | 0, .branch _ _, acc => 0 :: acc
  | d + 1, .leaf _, acc => prependZerosQ (2 ^ (d + 1)) acc
  | d + 1, .branch L R, acc => flattenFibreLoadsAux d L (flattenFibreLoadsAux d R acc)

theorem flattenFibreLoadsAux_spec : ∀ (d : ℕ) (t : FibreLoadTree) (acc : List ℚ),
    (flattenFibreLoadsAux d t acc).length = 2 ^ d + acc.length ∧
    ∀ k : ℕ, (flattenFibreLoadsAux d t acc).getD k 0 =
      if k < 2 ^ d then getFibreLoad d t k else acc.getD (k - 2 ^ d) 0
  | d, .zero, acc => by
    cases d <;> (
      refine ⟨length_prependZerosQ _ acc, fun k ↦ ?_⟩
      simp only [flattenFibreLoadsAux, getD_prependZerosQ]
      simp [getFibreLoad])
  | 0, .leaf w, acc => by
    refine ⟨by simp [flattenFibreLoadsAux, Nat.add_comm], fun k ↦ ?_⟩
    cases k with
    | zero => simp [flattenFibreLoadsAux, getFibreLoad]
    | succ _ => simp [flattenFibreLoadsAux]
  | 0, .branch _ _, acc => by
    refine ⟨by simp [flattenFibreLoadsAux, Nat.add_comm], fun k ↦ ?_⟩
    cases k with
    | zero => simp [flattenFibreLoadsAux, getFibreLoad]
    | succ _ => simp [flattenFibreLoadsAux]
  | d + 1, .leaf _, acc => by
    refine ⟨length_prependZerosQ (2 ^ (d + 1)) acc, fun k ↦ ?_⟩
    simp only [flattenFibreLoadsAux, getD_prependZerosQ]
    simp [getFibreLoad]
  | d + 1, .branch L R, acc => by
    obtain ⟨hlenR, hgetR⟩ := flattenFibreLoadsAux_spec d R acc
    obtain ⟨hlenL, hgetL⟩ := flattenFibreLoadsAux_spec d L (flattenFibreLoadsAux d R acc)
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    refine ⟨by simp only [flattenFibreLoadsAux, hlenL, hlenR, hpow, Nat.add_assoc], fun k ↦ ?_⟩
    simp only [flattenFibreLoadsAux, hgetL]
    by_cases hkl : k < 2 ^ d
    · have hk2 : k < 2 ^ (d + 1) := by omega
      simp [hkl, hk2, getFibreLoad]
    · simp only [hkl, ↓reduceIte]
      rw [hgetR (k - 2 ^ d)]
      by_cases hk2 : k < 2 ^ (d + 1)
      · have hsub : k - 2 ^ d < 2 ^ d := by omega
        simp [hk2, hsub, getFibreLoad, hkl]
      · have hsub : ¬ (k - 2 ^ d < 2 ^ d) := by omega
        have heq : k - 2 ^ d - 2 ^ d = k - 2 ^ (d + 1) := by omega
        simp [hk2, hsub, heq]

/-- Tree depth `d` guaranteeing `n ≤ 2^d`. -/
def fibreTreeDepth (n : ℕ) : ℕ :=
  Nat.log2 n + 1

theorem le_two_pow_fibreTreeDepth (n : ℕ) : n ≤ 2 ^ fibreTreeDepth n := by
  unfold fibreTreeDepth
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp
  · exact Nat.le_of_lt Nat.lt_log2_self

/-- Sparse symmetric Gaussian fibre Hessian diagonal-dominance certificate over `ℚ`. -/
structure FibreHessianDomCert where
  n : ℕ
  γ : ℚ
  diag : List ℚ
  pairs : List FibreWPair

namespace FibreHessianDomCert

/-- Total off-diagonal `ℓ¹` Gershgorin load contributed by `pairs` to coordinate `k`. -/
def pairLoadQ : List FibreWPair → ℕ → ℚ
  | [], _ => 0
  | (i, j, v) :: es, k =>
      (if i = k then absQ v else 0) + (if j = k then absQ v else 0) + pairLoadQ es k

/-- Single-pass edge accumulation verifying `i < n ∧ j < n` and updating `FibreLoadTree`. -/
def accumPairs (n d : ℕ) : List FibreWPair → FibreLoadTree → Option FibreLoadTree
  | [], t => some t
  | (i, j, v) :: es, t =>
      if decide (i < n ∧ j < n) then
        let av := absQ v
        accumPairs n d es (addFibreLoad d j av (addFibreLoad d i av t))
      else
        none

theorem accumPairs_spec (n d : ℕ) (hn : n ≤ 2 ^ d) :
    ∀ (pairs : List FibreWPair) (t t' : FibreLoadTree),
      accumPairs n d pairs t = some t' →
      (∀ e ∈ pairs, e.1 < n ∧ e.2.1 < n) ∧
      (∀ k < 2 ^ d, getFibreLoad d t' k = getFibreLoad d t k + pairLoadQ pairs k)
  | [], t, t', h => by
    simp only [accumPairs, Option.some.injEq] at h
    subst h
    refine ⟨fun _ he ↦ by simp at he, fun k _ ↦ by simp [pairLoadQ]⟩
  | (i, j, v) :: es, t, t', h => by
    simp only [accumPairs] at h
    split_ifs at h with hlt
    · have hij : i < n ∧ j < n := of_decide_eq_true hlt
      obtain ⟨hes_b, hes_l⟩ := accumPairs_spec n d hn es _ t' h
      refine ⟨?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hij
        · exact hes_b e he'
      · intro k hk
        rw [hes_l k hk,
          getFibreLoad_addFibreLoad d j (absQ v) _ (lt_of_lt_of_le hij.2 hn) k hk,
          getFibreLoad_addFibreLoad d i (absQ v) t (lt_of_lt_of_le hij.1 hn) k hk]
        simp only [pairLoadQ]
        ring

/-- Single-pass `O(n)` lockstep check of `γ ≤ diag[k] - loads[k]`. -/
def checkDiagLoads (γ : ℚ) : ℕ → List ℚ → List ℚ → Bool
  | 0, _, _ => true
  | rem + 1, d :: ds, l :: ls => decide (γ ≤ d - l) && checkDiagLoads γ rem ds ls
  | rem + 1, [], l :: ls => decide (γ ≤ 0 - l) && checkDiagLoads γ rem [] ls
  | _ + 1, _, [] => false

theorem checkDiagLoads_spec (γ : ℚ) :
    ∀ (rem : ℕ) (diag loads : List ℚ),
      checkDiagLoads γ rem diag loads = true →
      ∀ k < rem, γ ≤ diag.getD k 0 - loads.getD k 0
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | rem + 1, d :: ds, l :: ls, h, k, hk => by
    simp only [checkDiagLoads, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      simpa using checkDiagLoads_spec γ rem ds ls h.2 k' (Nat.lt_of_succ_lt_succ hk)
  | rem + 1, [], l :: ls, h, k, hk => by
    simp only [checkDiagLoads, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      simpa using checkDiagLoads_spec γ rem [] ls h.2 k' (Nat.lt_of_succ_lt_succ hk)
  | _ + 1, _, [], h, _, _ => by simp [checkDiagLoads] at h

/-- Single-pass sparse diagonal-dominance coercivity checker (`decide`-compatible in Lean kernel). -/
def check (c : FibreHessianDomCert) : Bool :=
  let d := fibreTreeDepth c.n
  match accumPairs c.n d c.pairs .zero with
  | none => false
  | some t => checkDiagLoads c.γ c.n c.diag (flattenFibreLoadsAux d t [])

/-- Positive-semidefinite checker (`0 ≤ γ` and `check = true`). -/
def checkPSD (c : FibreHessianDomCert) : Bool :=
  decide (0 ≤ c.γ) && c.check

/-- Off-diagonal symmetric pair sum `∑ (i, j, v) ∈ pairs, 2 v x_i x_j` over `ℝ`. -/
def pairQuadR (n : ℕ) : List FibreWPair → (Fin n → ℝ) → ℝ
  | [], _ => 0
  | (i, j, v) :: es, x =>
      (if h : i < n ∧ j < n then 2 * (v : ℝ) * x ⟨i, h.1⟩ * x ⟨j, h.2⟩ else 0) +
        pairQuadR n es x

/-- Full real symmetric quadratic form `xᵀ H x` represented by sparse certificate `c`. -/
def quadFormR (c : FibreHessianDomCert) (x : Fin c.n → ℝ) : ℝ :=
  (∑ k : Fin c.n, ((c.diag.getD k.val 0 : ℚ) : ℝ) * (x k) ^ 2) + pairQuadR c.n c.pairs x

lemma continuous_pairQuadR (n : ℕ) :
    ∀ pairs : List FibreWPair, Continuous (fun x : Fin n → ℝ ↦ pairQuadR n pairs x)
  | [] => continuous_const
  | (i, j, v) :: es => by
    have hhead : Continuous (fun x : Fin n → ℝ ↦
        if h : i < n ∧ j < n then 2 * (v : ℝ) * x ⟨i, h.1⟩ * x ⟨j, h.2⟩ else 0) := by
      by_cases h : i < n ∧ j < n
      · have heq : (fun x : Fin n → ℝ ↦
            if h' : i < n ∧ j < n then 2 * (v : ℝ) * x ⟨i, h'.1⟩ * x ⟨j, h'.2⟩ else 0) =
            fun x : Fin n → ℝ ↦ 2 * (v : ℝ) * x ⟨i, h.1⟩ * x ⟨j, h.2⟩ := by
          funext x; split_ifs; rfl
        rw [heq]
        exact ((continuous_const.mul (continuous_apply (⟨i, h.1⟩ : Fin n))).mul
          (continuous_apply (⟨j, h.2⟩ : Fin n)))
      · have heq : (fun x : Fin n → ℝ ↦
            if h' : i < n ∧ j < n then 2 * (v : ℝ) * x ⟨i, h'.1⟩ * x ⟨j, h'.2⟩ else 0) =
            fun _ ↦ 0 := by
          funext x; split_ifs; rfl
        rw [heq]
        exact continuous_const
    exact hhead.add (continuous_pairQuadR n es)

/-- Every sparse fibre Hessian quadratic form `c.quadFormR` is continuous on `Fin c.n → ℝ`. -/
theorem continuous_quadFormR (c : FibreHessianDomCert) : Continuous c.quadFormR := by
  unfold quadFormR
  refine Continuous.add ?_ (continuous_pairQuadR c.n c.pairs)
  exact continuous_finsetSum Finset.univ fun k _ ↦
    continuous_const.mul ((continuous_apply k).pow 2)

lemma two_mul_ge_neg_abs_sum_sq (v a b : ℝ) :
    -(|v| * a ^ 2 + |v| * b ^ 2) ≤ 2 * v * a * b := by
  rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hv]
    nlinarith [mul_nonneg hv (sq_nonneg (a + b))]
  · rw [abs_of_nonpos hv]
    nlinarith [mul_nonneg (neg_nonneg.mpr hv) (sq_nonneg (a - b))]

lemma pairQuadR_ge_neg_load (n : ℕ) (x : Fin n → ℝ) :
    ∀ pairs : List FibreWPair,
      (∀ e ∈ pairs, e.1 < n ∧ e.2.1 < n) →
      -(∑ k : Fin n, ((pairLoadQ pairs k.val : ℚ) : ℝ) * (x k) ^ 2) ≤ pairQuadR n pairs x
  | [], _ => by simp [pairLoadQ, pairQuadR]
  | (i, j, v) :: es, hb => by
    have hij : i < n ∧ j < n := hb (i, j, v) (List.mem_cons_self ..)
    have hes : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n := fun e he ↦ hb e (List.mem_cons_of_mem _ he)
    have hih := pairQuadR_ge_neg_load n x es hes
    unfold pairQuadR
    split_ifs
    have hsplit :
        (∑ k : Fin n, ((pairLoadQ ((i, j, v) :: es) k.val : ℚ) : ℝ) * (x k) ^ 2) =
          |(v : ℝ)| * (x ⟨i, hij.1⟩) ^ 2 + |(v : ℝ)| * (x ⟨j, hij.2⟩) ^ 2 +
            (∑ k : Fin n, ((pairLoadQ es k.val : ℚ) : ℝ) * (x k) ^ 2) := by
      have hterm : ∀ k : Fin n,
          ((pairLoadQ ((i, j, v) :: es) k.val : ℚ) : ℝ) * (x k) ^ 2 =
            (if i = k.val then |(v : ℝ)| * (x k) ^ 2 else 0) +
            (if j = k.val then |(v : ℝ)| * (x k) ^ 2 else 0) +
            ((pairLoadQ es k.val : ℚ) : ℝ) * (x k) ^ 2 := by
        intro k
        simp only [pairLoadQ, Rat.cast_add]
        have hi_cast : (((if i = k.val then absQ v else 0 : ℚ) : ℝ)) * (x k) ^ 2 =
            if i = k.val then |(v : ℝ)| * (x k) ^ 2 else 0 := by
          split_ifs
          · simp [absQ_cast]
          · simp
        have hj_cast : (((if j = k.val then absQ v else 0 : ℚ) : ℝ)) * (x k) ^ 2 =
            if j = k.val then |(v : ℝ)| * (x k) ^ 2 else 0 := by
          split_ifs
          · simp [absQ_cast]
          · simp
        linarith
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsi : (∑ k : Fin n, if i = k.val then |(v : ℝ)| * (x k) ^ 2 else 0) =
          |(v : ℝ)| * (x ⟨i, hij.1⟩) ^ 2 := by
        rw [Finset.sum_eq_single ⟨i, hij.1⟩]
        · simp
        · intro k _ hne
          have hne' : i ≠ k.val := fun heq ↦ hne (Fin.ext heq.symm)
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hsj : (∑ k : Fin n, if j = k.val then |(v : ℝ)| * (x k) ^ 2 else 0) =
          |(v : ℝ)| * (x ⟨j, hij.2⟩) ^ 2 := by
        rw [Finset.sum_eq_single ⟨j, hij.2⟩]
        · simp
        · intro k _ hne
          have hne' : j ≠ k.val := fun heq ↦ hne (Fin.ext heq.symm)
          simp [hne']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsi, hsj]
    have hedge := two_mul_ge_neg_abs_sum_sq (v : ℝ) (x ⟨i, hij.1⟩) (x ⟨j, hij.2⟩)
    linarith

/-- **CF1c Soundness (`FibreHessianDomCert.soundR` — Coercivity over `ℝ`):**
    If `c.check = true`, then `(c.γ : ℝ) * ∑ k, (x k)^2 ≤ c.quadFormR x` for every `x : Fin c.n → ℝ`. -/
theorem soundR (c : FibreHessianDomCert) (hchk : c.check = true) (x : Fin c.n → ℝ) :
    (c.γ : ℝ) * (∑ k : Fin c.n, (x k) ^ 2) ≤ c.quadFormR x := by
  unfold check at hchk
  set d := fibreTreeDepth c.n
  have hn_le : c.n ≤ 2 ^ d := le_two_pow_fibreTreeDepth c.n
  cases hacc : accumPairs c.n d c.pairs .zero with
  | none => simp [hacc] at hchk
  | some t =>
    simp only [hacc] at hchk
    obtain ⟨hb, hload⟩ := accumPairs_spec c.n d hn_le c.pairs .zero t hacc
    have hdiag := checkDiagLoads_spec c.γ c.n c.diag (flattenFibreLoadsAux d t []) hchk
    have hflat := (flattenFibreLoadsAux_spec d t []).2
    have hpair := pairQuadR_ge_neg_load c.n x c.pairs hb
    have hterm : ∀ k : Fin c.n,
        (c.γ : ℝ) * (x k) ^ 2 ≤
          (((c.diag.getD k.val 0 : ℚ) : ℝ) - ((pairLoadQ c.pairs k.val : ℚ) : ℝ)) * (x k) ^ 2 := by
      intro k
      have hk_d : k.val < 2 ^ d := lt_of_lt_of_le k.isLt hn_le
      have hdk := hdiag k.val k.isLt
      have hfk := hflat k.val
      simp only [hk_d, ↓reduceIte] at hfk
      have hlk := hload k.val hk_d
      simp only [getFibreLoad, zero_add] at hlk
      rw [hfk, hlk] at hdk
      have hdkR : (c.γ : ℝ) ≤ ((c.diag.getD k.val 0 : ℚ) : ℝ) - ((pairLoadQ c.pairs k.val : ℚ) : ℝ) := by
        exact_mod_cast hdk
      exact mul_le_mul_of_nonneg_right hdkR (sq_nonneg (x k))
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
    rw [← Finset.mul_sum] at hsum
    have hsplit_sum :
        (∑ k : Fin c.n,
          (((c.diag.getD k.val 0 : ℚ) : ℝ) - ((pairLoadQ c.pairs k.val : ℚ) : ℝ)) * (x k) ^ 2) =
        (∑ k : Fin c.n, ((c.diag.getD k.val 0 : ℚ) : ℝ) * (x k) ^ 2) -
          (∑ k : Fin c.n, ((pairLoadQ c.pairs k.val : ℚ) : ℝ) * (x k) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    unfold quadFormR
    linarith

/-- **CF1c PSD Soundness (`FibreHessianDomCert.soundR_psd`):**
    If `c.checkPSD = true`, then `0 ≤ c.quadFormR x` for every `x : Fin c.n → ℝ`. -/
theorem soundR_psd (c : FibreHessianDomCert) (hpsd : c.checkPSD = true) (x : Fin c.n → ℝ) :
    0 ≤ c.quadFormR x := by
  unfold checkPSD at hpsd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpsd
  have hγ : (0 : ℝ) ≤ (c.γ : ℝ) := by exact_mod_cast hpsd.1
  have hsq : (0 : ℝ) ≤ ∑ k : Fin c.n, (x k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k)
  exact le_trans (mul_nonneg hγ hsq) (c.soundR hpsd.2 x)

/-- **CF1b/CF1c Genuine `Fin c.n → ℝ` Lebesgue Bochner Integrability of Coercive Gaussian Fibre Weight:**
    For EVERY certified coercive sparse fibre Hessian (`c.check = true`, `0 < c.γ`), the Boltzmann
    Gaussian density `x ↦ exp(-c.quadFormR x / 2)` is genuinely `MeasureTheory.Integrable` over
    `Fin c.n → ℝ` (dominated by the product Gaussian `∏ k, exp(-(γ/2) (x k)²)`). -/
theorem exp_neg_half_quadFormR_integrable (c : FibreHessianDomCert)
    (hchk : c.check = true) (hγ : (0 : ℚ) < c.γ) :
    Integrable (fun x : Fin c.n → ℝ ↦ Real.exp (-(c.quadFormR x / 2)))
      (volume : Measure (Fin c.n → ℝ)) := by
  set a : ℝ := ((c.γ : ℚ) : ℝ) / 2
  have ha : 0 < a := by
    have hγR : (0 : ℝ) < (c.γ : ℝ) := by exact_mod_cast hγ
    dsimp [a]; linarith
  have hdom : Integrable (fun x : Fin c.n → ℝ ↦ ∏ k : Fin c.n, Real.exp (-a * (x k) ^ 2))
      (volume : Measure (Fin c.n → ℝ)) :=
    Integrable.fintype_prod
      (f := fun _ : Fin c.n ↦ fun t : ℝ ↦ Real.exp (-a * t ^ 2))
      (μ := fun _ : Fin c.n ↦ (volume : Measure ℝ))
      (fun _ ↦ integrable_exp_neg_mul_sq ha)
  have hcont : Continuous (fun x : Fin c.n → ℝ ↦ Real.exp (-(c.quadFormR x / 2))) :=
    Real.continuous_exp.comp ((c.continuous_quadFormR.div_const 2).neg)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  have hsum : (∑ k : Fin c.n, -a * (x k) ^ 2) = -a * (∑ k : Fin c.n, (x k) ^ 2) := by
    rw [← Finset.mul_sum]
  rw [hsum]
  have hco := c.soundR hchk x
  exact Real.exp_le_exp.mpr (by dsimp [a]; linarith)

/-- **CF1b/CF1c Genuine `Fin c.n → ℝ` Anharmonic Integrability & Strict Partition Positivity:**
    For ANY coercive `FibreHessianDomCert` (`c.check = true`, `0 < c.γ`), ANY bounded continuous
    observable `F` (`|F x| ≤ M`), and ANY continuous anharmonic potential `V` bounded below
    (`-B ≤ V x`), both `F * exp(-quadFormR/2 - V)` and `exp(-quadFormR/2 - V)` are Bochner
    `Integrable` over `Fin c.n → ℝ`, and the partition integral `∫ x, exp(-quadFormR x / 2 - V x)`
    is STRICTLY POSITIVE (`> 0`). -/
theorem anharmonic_integrable_and_partition_pos (c : FibreHessianDomCert)
    (hchk : c.check = true) (hγ : (0 : ℚ) < c.γ)
    {F V : (Fin c.n → ℝ) → ℝ} {M B : ℝ}
    (hF_cont : Continuous F) (hV_cont : Continuous V)
    (hM : 0 ≤ M) (hF_bd : ∀ x, |F x| ≤ M) (hV_lo : ∀ x, -B ≤ V x) :
    Integrable (fun x : Fin c.n → ℝ ↦ F x * Real.exp (-(c.quadFormR x / 2) - V x))
      (volume : Measure (Fin c.n → ℝ)) ∧
    Integrable (fun x : Fin c.n → ℝ ↦ Real.exp (-(c.quadFormR x / 2) - V x))
      (volume : Measure (Fin c.n → ℝ)) ∧
    0 < ∫ x : Fin c.n → ℝ, Real.exp (-(c.quadFormR x / 2) - V x) := by
  have hbase := c.exp_neg_half_quadFormR_integrable hchk hγ
  have hcont_w : Continuous (fun x : Fin c.n → ℝ ↦ Real.exp (-(c.quadFormR x / 2) - V x)) :=
    Real.continuous_exp.comp (((c.continuous_quadFormR.div_const 2).neg).sub hV_cont)
  have hw_le : ∀ x : Fin c.n → ℝ,
      Real.exp (-(c.quadFormR x / 2) - V x) ≤ Real.exp B * Real.exp (-(c.quadFormR x / 2)) := by
    intro x
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hV_lo x])
  have hint_w : Integrable (fun x : Fin c.n → ℝ ↦ Real.exp (-(c.quadFormR x / 2) - V x))
      (volume : Measure (Fin c.n → ℝ)) := by
    refine (hbase.const_mul (Real.exp B)).mono' hcont_w.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hw_le x
  have hint_Fw : Integrable (fun x : Fin c.n → ℝ ↦ F x * Real.exp (-(c.quadFormR x / 2) - V x))
      (volume : Measure (Fin c.n → ℝ)) := by
    refine (hbase.const_mul (M * Real.exp B)).mono' (hF_cont.mul hcont_w).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |F x| * Real.exp (-(c.quadFormR x / 2) - V x)
        ≤ M * (Real.exp B * Real.exp (-(c.quadFormR x / 2))) :=
          mul_le_mul (hF_bd x) (hw_le x) (Real.exp_pos _).le hM
      _ = (M * Real.exp B) * Real.exp (-(c.quadFormR x / 2)) := by ring
  have hpos : 0 < ∫ x : Fin c.n → ℝ, Real.exp (-(c.quadFormR x / 2) - V x) := by
    refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := (0 : Fin c.n → ℝ))
      hcont_w hint_w (fun x ↦ (Real.exp_pos _).le) (Real.exp_pos _).ne'
  exact ⟨hint_Fw, hint_w, hpos⟩

/-- **CF1b Genuine `Fin c.n → ℝ` Bochner-Integral Normalization & Coordinate-Rescaling Cancellation:**
    On the ACTUAL `Fin c.n → ℝ` Lebesgue Bochner integral (including `d_f = 14,880` for `E₈^{60}`),
    BOTH any additive action normalization shift `c₀ : ℝ` (such as `(d_f/2) log(2π) - (1/2) log det H`)
    AND any positive coordinate rescaling `x ↦ s • x` (`s > 0`, e.g. weak-coupling rescaling `φ = g χ`
    with Jacobian `s^{-d_f} = g^{-14880}`) cancel IDENTICALLY in the Bochner expectation ratio! -/
theorem bochner_expectation_norm_and_rescaling_cancel (c : FibreHessianDomCert)
    (F V : (Fin c.n → ℝ) → ℝ) (c₀ : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x : Fin c.n → ℝ, F (s • x) * Real.exp (c₀ - c.quadFormR (s • x) / 2 - V (s • x))) /
        (∫ x : Fin c.n → ℝ, Real.exp (c₀ - c.quadFormR (s • x) / 2 - V (s • x))) =
      (∫ x : Fin c.n → ℝ, F x * Real.exp (-(c.quadFormR x / 2) - V x)) /
        (∫ x : Fin c.n → ℝ, Real.exp (-(c.quadFormR x / 2) - V x)) := by
  have hnum_rew :
      (fun x : Fin c.n → ℝ ↦ F (s • x) * Real.exp (c₀ - c.quadFormR (s • x) / 2 - V (s • x))) =
      fun x : Fin c.n → ℝ ↦
        Real.exp c₀ * (fun y : Fin c.n → ℝ ↦ F y * Real.exp (-(c.quadFormR y / 2) - V y)) (s • x) := by
    funext x
    have hexp : Real.exp (c₀ - c.quadFormR (s • x) / 2 - V (s • x)) =
        Real.exp c₀ * Real.exp (-(c.quadFormR (s • x) / 2) - V (s • x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hden_rew :
      (fun x : Fin c.n → ℝ ↦ Real.exp (c₀ - c.quadFormR (s • x) / 2 - V (s • x))) =
      fun x : Fin c.n → ℝ ↦
        Real.exp c₀ * (fun y : Fin c.n → ℝ ↦ Real.exp (-(c.quadFormR y / 2) - V y)) (s • x) := by
    funext x
    rw [← Real.exp_add]; congr 1; ring
  rw [hnum_rew, hden_rew, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hsmul_num := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (Fin c.n → ℝ)))
    (fun y : Fin c.n → ℝ ↦ F y * Real.exp (-(c.quadFormR y / 2) - V y)) s (hR := hs.le)
  have hsmul_den := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (Fin c.n → ℝ)))
    (fun y : Fin c.n → ℝ ↦ Real.exp (-(c.quadFormR y / 2) - V y)) s (hR := hs.le)
  rw [hsmul_num, hsmul_den]
  simp only [smul_eq_mul, ← mul_assoc]
  have hfac_pos : 0 < Real.exp c₀ * (s ^ Module.finrank ℝ (Fin c.n → ℝ))⁻¹ :=
    mul_pos (Real.exp_pos c₀) (inv_pos.mpr (pow_pos hs _))
  exact mul_div_mul_left _ _ hfac_pos.ne'

end FibreHessianDomCert

/-- Positive coercive 4-mode Gaussian fibre Hessian KAT (`diag = 4`, 4-cycle couplings `-1/2`, `γ = 2`). -/
def katFibreHessianCoercive4 : FibreHessianDomCert :=
  { n := 4
    γ := 2
    diag := [4, 4, 4, 4]
    pairs := [(0, 1, -1/2), (1, 2, -1/2), (2, 3, -1/2), (3, 0, -1/2)] }

/-- Positive massive 4-site tridiagonal Dirichlet Laplacian KAT (`dirichletLap1D 4 + 1 • 1`, `γ = 1`). -/
def katDirichletMassive4 : FibreHessianDomCert :=
  { n := 4
    γ := 1
    diag := [3, 3, 3, 3]
    pairs := [(0, 1, -1), (1, 2, -1), (2, 3, -1)] }

/-- Negative indefinite control (`diag = 1`, 4-cycle couplings `-1`: constant mode gives `4 - 8 = -4 < 0`). -/
def katFibreHessianIndefinite4 : FibreHessianDomCert :=
  { n := 4
    γ := 0
    diag := [1, 1, 1, 1]
    pairs := [(0, 1, -1), (1, 2, -1), (2, 3, -1), (3, 0, -1)] }

/-- Negative out-of-bounds edge control (`j = 5 ≥ n = 4`). -/
def katFibreHessianOutOfBounds : FibreHessianDomCert :=
  { n := 4
    γ := 0
    diag := [10, 10, 10, 10]
    pairs := [(0, 5, 1)] }

/-- **CF1c Kernel-Checked KATs, Negative Controls, & Concrete Bochner Partition Positivity:**
    `katFibreHessianCoercive4` (`γ = 2`) and `katDirichletMassive4` (`γ = 1`) are certified
    coercive & PSD by `decide`, their genuine `Fin 4 → ℝ` Gaussian Bochner partition integrals are
    strictly positive, while `katFibreHessianIndefinite4` (`quadFormR 1 = -4 < 0`) and
    `katFibreHessianOutOfBounds` are refused (`check = false`). -/
theorem kat_fibreHessian_coercive_and_controls :
    katFibreHessianCoercive4.check = true ∧
    katFibreHessianCoercive4.checkPSD = true ∧
    katDirichletMassive4.check = true ∧
    0 < (∫ x : Fin 4 → ℝ, Real.exp (-(katFibreHessianCoercive4.quadFormR x / 2))) ∧
    katFibreHessianIndefinite4.check = false ∧
    katFibreHessianIndefinite4.quadFormR (fun _ ↦ 1) = -4 ∧
    katFibreHessianOutOfBounds.check = false := by
  have hchk : katFibreHessianCoercive4.check = true := by decide +kernel
  have hpos : 0 < ∫ x : Fin 4 → ℝ, Real.exp (-(katFibreHessianCoercive4.quadFormR x / 2)) := by
    have h := (katFibreHessianCoercive4.anharmonic_integrable_and_partition_pos hchk (by decide +kernel)
      (F := fun _ ↦ (1 : ℝ)) (V := fun _ ↦ (0 : ℝ)) (M := 1) (B := 0)
      continuous_const continuous_const zero_le_one (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)).2.2
    change 0 < ∫ x : Fin 4 → ℝ, Real.exp (-(katFibreHessianCoercive4.quadFormR x / 2) - 0) at h
    simpa only [sub_zero] using h
  refine ⟨hchk, by decide +kernel, by decide +kernel, hpos, by decide +kernel, ?_, by decide +kernel⟩
  unfold katFibreHessianIndefinite4 FibreHessianDomCert.quadFormR
  simp only [Fin.sum_univ_four, FibreHessianDomCert.pairQuadR, List.getD]
  norm_num

/-! ## Section 1c (CF1b): Uniform Adjoint-Casimir Quartic Remainder Scaling Across All 20 Groups -/

noncomputable section QuarticAndPeierls

/-- **CF1b (Uniform `O(c₄ * g² * h^∨ * d_f)` Casimir-Contracted Quartic Ratio Perturbation):**
    Once the adjoint-Casimir-contracted loop parameter `u = c₄ * g² * h^∨ * d_f` satisfies
    `u ≤ η < 1`, the anharmonic expectation ratio perturbation `|N / D - N₀ / D₀|` is bounded by
    `(2 η / (1 - η)) * (|N₀| / D₀)`, completely uniform in `(h^∨, d_f)`! -/
theorem quartic_remainder_uniform_in_casimir_dim
    (R : CompactSimpleRootType) {g2 c4 η N0 D0 N D : ℝ}
    (hg2 : 0 ≤ g2) (hc4 : 0 ≤ c4) (hD0 : 0 < D0)
    (hη : c4 * g2 * (casimirFibreLoopDim R : ℝ) ≤ η) (hη_lt : η < 1)
    (hN : |N - N0| ≤ c4 * g2 * (casimirFibreLoopDim R : ℝ) * |N0|)
    (hD : |D - D0| ≤ c4 * g2 * (casimirFibreLoopDim R : ℝ) * D0) :
    0 < D ∧ |N / D - N0 / D0| ≤ (2 * η / (1 - η)) * (|N0| / D0) := by
  set u : ℝ := c4 * g2 * (casimirFibreLoopDim R : ℝ)
  have hu_nn : 0 ≤ u := mul_nonneg (mul_nonneg hc4 hg2) (Nat.cast_nonneg _)
  have hη_nn : 0 ≤ η := hu_nn.trans hη
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη_lt
  have hD_lo : (1 - η) * D0 ≤ D := by
    have habs := neg_abs_le (D - D0)
    have h1 : D0 - u * D0 ≤ D := by linarith
    have h2 : (1 - η) * D0 ≤ (1 - u) * D0 := mul_le_mul_of_nonneg_right (by linarith) hD0.le
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos h1mη_pos hD0) hD_lo
  refine ⟨hD_pos, ?_⟩
  have hsub : N / D - N0 / D0 = ((N - N0) * D0 - N0 * (D - D0)) / (D * D0) := by
    rw [div_sub_div _ _ hD_pos.ne' hD0.ne']
    congr 1
    ring
  rw [hsub, abs_div, abs_of_pos (mul_pos hD_pos hD0)]
  have hnum_le : |(N - N0) * D0 - N0 * (D - D0)| ≤ 2 * η * |N0| * D0 := by
    have htri : |(N - N0) * D0 - N0 * (D - D0)| ≤
        |(N - N0) * D0| + |N0 * (D - D0)| := abs_sub _ _
    rw [abs_mul, abs_mul, abs_of_pos hD0] at htri
    have h1 : |N - N0| * D0 ≤ η * |N0| * D0 := by
      calc |N - N0| * D0 ≤ (u * |N0|) * D0 := mul_le_mul_of_nonneg_right hN hD0.le
        _ ≤ (η * |N0|) * D0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη (abs_nonneg N0)) hD0.le
        _ = η * |N0| * D0 := by ring
    have h2 : |N0| * |D - D0| ≤ η * |N0| * D0 := by
      calc |N0| * |D - D0| ≤ |N0| * (u * D0) := mul_le_mul_of_nonneg_left hD (abs_nonneg N0)
        _ ≤ |N0| * (η * D0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη hD0.le) (abs_nonneg N0)
        _ = η * |N0| * D0 := by ring
    linarith
  have hden_ge : (1 - η) * D0 * D0 ≤ D * D0 := by
    nlinarith [mul_le_mul_of_nonneg_right hD_lo hD0.le]
  have hden_pos : 0 < (1 - η) * D0 * D0 := mul_pos (mul_pos h1mη_pos hD0) hD0
  calc |(N - N0) * D0 - N0 * (D - D0)| / (D * D0)
      ≤ (2 * η * |N0| * D0) / (D * D0) := div_le_div_of_nonneg_right hnum_le (mul_pos hD_pos hD0).le
    _ ≤ (2 * η * |N0| * D0) / ((1 - η) * D0 * D0) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ = (2 * η / (1 - η)) * (|N0| / D0) := by
        rw [div_mul_div_comm, div_eq_div_iff hden_pos.ne' (mul_pos h1mη_pos hD0).ne']
        ring

/-- **CF1b (`E₈^{60}` Uniform Adjoint-Casimir Threshold Across All Rank-`≤ 8` Simple Groups):**
    If `g² ≤ η / (446400 * c₄)` (`0 < c₄, 0 ≤ g²`), then `c₄ * g² * R.dualCoxeter * fibreDim60 R ≤ η`
    holds simultaneously for EVERY compact simple root type `R` of rank `≤ 8` (including all
    20 benchmark groups up to `E₈^{60}`, where `30 * 14,880 = 446,400`). -/
theorem quartic_remainder_E8_casimir_uniform_across_20_groups
    (R : CompactSimpleRootType) (hr : R.rank ≤ 8)
    {g2 c4 η : ℝ} (hg2 : 0 ≤ g2) (hc4 : 0 < c4)
    (hE8 : g2 ≤ η / (446400 * c4)) :
    c4 * g2 * (casimirFibreLoopDim R : ℝ) ≤ η := by
  have hdim : (casimirFibreLoopDim R : ℝ) ≤ 446400 := by
    exact_mod_cast (fibreDim60_and_casimir_le_E8_of_rank_le_eight R hr).2
  have h446400_pos : (0 : ℝ) < 446400 * c4 := by positivity
  have hprod : c4 * g2 * 446400 ≤ η := by
    have hmul := (le_div_iff₀ h446400_pos).mp hE8
    linarith
  calc c4 * g2 * (casimirFibreLoopDim R : ℝ)
      ≤ c4 * g2 * 446400 := mul_le_mul_of_nonneg_left hdim (mul_nonneg hc4.le hg2)
    _ ≤ η := hprod

/-! ## Section 2 (CF2): Peierls Hot-Collar Suppression Inside the Exact `3 / 1600` Slack -/

/-- Exact Peierls cold-box budget decomposition (`SwapDefectSpine.first_doubling_margin`):
    `17 / 1600 + 3 / 1600 = 1 / 80`. -/
theorem peierls_3_1600_slack_exact :
    (17 / 1600 : ℝ) + 3 / 1600 = 1 / 80 := by
  norm_num

/-- **CF2a (Unconditional Peierls Hot-Collar Closure):**
    Whenever the cold core satisfies `A_core ≤ 17 / 1600` (one doubling from `1 / 80`) and the
    Peierls hot-collar remainder stays inside `ε_collar ≤ 3 / 1600`, `A_core + ε_collar ≤ 1 / 80`. -/
theorem peierls_hotCollar_closes_coldBox {A_core ε_collar : ℝ}
    (hcore : A_core ≤ 17 / 1600) (hcol : ε_collar ≤ 3 / 1600) :
    A_core + ε_collar ≤ 1 / 80 := by
  linarith [peierls_3_1600_slack_exact]

/-- **CF2a (Explicit Exponential Peierls Coupling Threshold):**
    For any prefactor `C_col > 0` and surface tension `σ > 0`, `C_col * exp(-σ * β) ≤ 3 / 1600`
    holds unconditionally for every `β ≥ Real.log (1600 * C_col / 3) / σ`. -/
theorem peierls_exp_collar_inside_slack {C_col σ β : ℝ}
    (hC : 0 < C_col) (hσ : 0 < σ)
    (hβ : Real.log (1600 * C_col / 3) / σ ≤ β) :
    C_col * Real.exp (-σ * β) ≤ 3 / 1600 := by
  have harg : 0 < 1600 * C_col / 3 := by positivity
  have h1 : Real.log (1600 * C_col / 3) ≤ σ * β := by
    have h := (div_le_iff₀ hσ).mp hβ
    linarith
  have h2 : Real.exp (-σ * β) ≤ Real.exp (-Real.log (1600 * C_col / 3)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg, Real.exp_log harg] at h2
  have h3 : C_col * (1600 * C_col / 3)⁻¹ = 3 / 1600 := by
    rw [inv_div, ← mul_div_assoc, div_eq_div_iff (by positivity) (by norm_num)]
    ring
  calc C_col * Real.exp (-σ * β)
      ≤ C_col * (1600 * C_col / 3)⁻¹ := mul_le_mul_of_nonneg_left h2 hC.le
    _ = 3 / 1600 := h3

/-- **CF2a (Weighted Cold-Box Closure via Impure-Flux Peierls Budget on Kernel `swapDefect4D`):**
    Composing `ColdBoxOptionEvaluation4D.swapDefect4D_le_of_weightedCold_of_impure` and
    `interfaceICrit_swapDefect4D_char` directly on kernel `swapDefect4D`. -/
theorem weighted_coldBox_peierls_closure
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [AddCommGroup A] [Fintype A]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (T : SignTwists G R A) {ε pbar ε_collar : ℝ}
    (hW : WeightedCold (secH G R β L T.τ) (secF G R β L T.τ) ε) (hp : pbar < 1)
    (himp : ∀ ψ : AddChar A ℂ, ψ ≠ 0 →
      secPurity (secH G R β L T.τ) (secF G R β L T.τ) ψ ≤ pbar)
    (hθ : ε / (1 - pbar) ≤ 1)
    (hprod_ge : Real.exp (-(1 / 80 : ℝ)) ≤ (1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε))
    (hcol : ε_collar ≤ 3 / 1600) :
    swapDefect4D G (charPlaq G R) β L ≤ 1 / 80 ∧
    swapDefect4D G (charPlaq G R) β (2 * L) ≤ 17 / 1600 ∧
    swapDefect4D G (charPlaq G R) β (2 * L) + ε_collar ≤ 1 / 80 := by
  have hpos : 0 < (1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε) :=
    lt_of_lt_of_le (Real.exp_pos _) hprod_ge
  have hdef := swapDefect4D_le_of_weightedCold_of_impure G R hβ L T hW hp himp hθ hpos
  have hlog_le : -Real.log ((1 - ε / (1 - pbar)) * (1 - ε / (1 - pbar) - ε)) ≤ 1 / 80 := by
    have h1 := Real.log_le_log (Real.exp_pos _) hprod_ge
    rw [Real.log_exp] at h1
    linarith
  have hcold : swapDefect4D G (charPlaq G R) β L ≤ 1 / 80 := hdef.trans hlog_le
  have IC := interfaceICrit_swapDefect4D_char G R
  have hd := IC.hdoub β L hcold
  have hsq : (swapDefect4D G (charPlaq G R) β L) ^ 2 ≤ (1 / 80 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (IC.hA_nonneg β L) hcold 2
  have h17 : swapDefect4D G (charPlaq G R) β (2 * L) ≤ 17 / 1600 := by
    have h6400 : (1 / 80 : ℝ) ^ 2 = 1 / 6400 := by norm_num
    linarith
  exact ⟨hcold, h17, peierls_hotCollar_closes_coldBox h17 hcol⟩

/-- **CF2b Two-Sided Refutation:**
    Any hot-collar remainder strictly exceeding `3 / 1600` breaks `17 / 1600 + ε_collar ≤ 1 / 80`. -/
theorem hotCollar_budget_exceeding_3_1600_breaks_bar {ε_collar : ℝ}
    (hgt : 3 / 1600 < ε_collar) :
    ¬ ((17 / 1600 : ℝ) + ε_collar ≤ 1 / 80) := by
  linarith

/-- Concrete rational refutation witness: `1 / 500 = 16 / 8000 > 15 / 8000 = 3 / 1600` breaks the bar. -/
theorem hotCollar_one_div_500_refuted :
    ¬ ((17 / 1600 : ℝ) + 1 / 500 ≤ 1 / 80) :=
  hotCollar_budget_exceeding_3_1600_breaks_bar (by norm_num)

/-- **CF2b Two-Sided Refutation Composing `SeamResolventControl4D`:**
    The uncancelled single-mode Dirichlet resolvent seam exceeds `4 / 9 > 3 / 1600` at every `L ≥ 1`,
    hence strictly breaks the `17 / 1600 + seam ≤ 1 / 80` Peierls cold-box bar! -/
theorem seam_resolvent_4_9_exceeds_peierls_slack (L : ℕ) (hL : 1 ≤ L) :
    ¬ ((17 / 1600 : ℝ) +
        ((13 / 80 : ℝ) / (L : ℝ)) ^ 2 * seamHyperbolic L ((13 / 80 : ℝ) / (L : ℝ)) ≤ 1 / 80) :=
  hotCollar_budget_exceeding_3_1600_breaks_bar (rescaled_seam_exceeds_3_1600_budget L hL).2

/-! ## Section 3 (CF3): Exact 2-Loop Asymptotic-Scaling Lattice Spacing `a(β)` -/

/-- Exact 2-loop asymptotic-scaling lattice spacing relation:
    `a(g²) = Λ_lat⁻¹ * (b₀ g²)^{-b₁ / (2 b₀²)} * exp(-1 / (2 b₀ g²))`. -/
def twoLoopLatticeSpacing (Λ_lat b0 b1 g2 : ℝ) : ℝ :=
  Λ_lat⁻¹ * (b0 * g2) ^ (-(b1 / (2 * b0 ^ 2))) * Real.exp (-(1 / (2 * b0 * g2)))

/-- `twoLoopLatticeSpacing` is strictly positive whenever `Λ_lat > 0`, `b₀ > 0`, `g² > 0`. -/
theorem twoLoopLatticeSpacing_pos {Λ_lat b0 b1 g2 : ℝ}
    (hΛ : 0 < Λ_lat) (hb0 : 0 < b0) (hg2 : 0 < g2) :
    0 < twoLoopLatticeSpacing Λ_lat b0 b1 g2 := by
  unfold twoLoopLatticeSpacing
  exact mul_pos (mul_pos (inv_pos.mpr hΛ) (Real.rpow_pos_of_pos (mul_pos hb0 hg2) _))
    (Real.exp_pos _)

/-- **CF3 (Universal `-51 / 121` Two-Loop Power-Law Exponent Across Every Simple Group):**
    Composing `TraceAmplitude.twoLoop_exponent`, for every valid `CompactSimpleRootType R`,
    the 2-loop lattice spacing exponent `-b₁ / (2 b₀²)` equals `-51 / 121` identically. -/
theorem twoLoopLatticeSpacing_universal_exponent (R : CompactSimpleRootType) (hR : R.isValid)
    (Λ_lat g2 : ℝ) :
    twoLoopLatticeSpacing Λ_lat (beta0Coeff R.dualCoxeter) (beta1Coeff R.dualCoxeter) g2 =
      Λ_lat⁻¹ * (beta0Coeff R.dualCoxeter * g2) ^ (-(51 / 121 : ℝ)) *
        Real.exp (-(1 / (2 * beta0Coeff R.dualCoxeter * g2))) := by
  unfold twoLoopLatticeSpacing
  have hexp := twoLoop_exponent R hR
  unfold betaZero at hexp
  rw [hexp]

/-- **CF3 (Exact Logarithmic Derivative of 2-Loop Lattice Spacing `a(g²)`):**
    For `Λ_lat > 0`, `b₀ > 0`, `g² > 0`,
    `(d / d(g²)) log a(g²) = 1 / (2 b₀ g⁴) - b₁ / (2 b₀² g²)`. -/
theorem twoLoopLatticeSpacing_log_hasDerivAt {Λ_lat b0 b1 g2 : ℝ}
    (hΛ : 0 < Λ_lat) (hb0 : 0 < b0) (hg2 : 0 < g2) :
    HasDerivAt (fun x ↦ Real.log (twoLoopLatticeSpacing Λ_lat b0 b1 x))
      (1 / (2 * b0 * g2 ^ 2) - b1 / (2 * b0 ^ 2 * g2)) g2 := by
  have hlog_eq :
      (fun x ↦ Real.log (twoLoopLatticeSpacing Λ_lat b0 b1 x)) =ᶠ[nhds g2]
        (fun x ↦ -Real.log Λ_lat + (-(b1 / (2 * b0 ^ 2))) * Real.log (b0 * x) +
          (-(1 / (2 * b0 * x)))) := by
    filter_upwards [lt_mem_nhds hg2] with x hx
    unfold twoLoopLatticeSpacing
    have h1 : 0 < Λ_lat⁻¹ := inv_pos.mpr hΛ
    have h2 : 0 < (b0 * x) ^ (-(b1 / (2 * b0 ^ 2))) := Real.rpow_pos_of_pos (mul_pos hb0 hx) _
    have h3 : 0 < Real.exp (-(1 / (2 * b0 * x))) := Real.exp_pos _
    rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
      Real.log_inv, Real.log_rpow (mul_pos hb0 hx), Real.log_exp]
  have hd_const : HasDerivAt (fun _ : ℝ ↦ -Real.log Λ_lat) 0 g2 := hasDerivAt_const g2 _
  have hd_log : HasDerivAt (fun x ↦ Real.log (b0 * x)) ((b0 * 1) / (b0 * g2)) g2 := by
    have hmul : HasDerivAt (fun x ↦ b0 * x) (b0 * 1) g2 := (hasDerivAt_id g2).const_mul b0
    exact hmul.log (mul_pos hb0 hg2).ne'
  have hd_p : HasDerivAt (fun x ↦ (-(b1 / (2 * b0 ^ 2))) * Real.log (b0 * x))
      ((-(b1 / (2 * b0 ^ 2))) * ((b0 * 1) / (b0 * g2))) g2 :=
    hd_log.const_mul _
  have hd_inv : HasDerivAt (fun x ↦ -(1 / (2 * b0 * x)))
      (1 / (2 * b0 * g2 ^ 2)) g2 := by
    have hfn : (fun x : ℝ ↦ -(1 / (2 * b0 * x))) = fun x ↦ (-(1 / (2 * b0))) * x⁻¹ := by
      funext x
      by_cases hx : x = 0
      · subst hx; simp
      · rw [neg_mul, one_div, one_div, mul_inv]
    rw [hfn]
    have h := (hasDerivAt_inv hg2.ne').const_mul (-(1 / (2 * b0)))
    convert h using 1
    rw [neg_mul_neg, one_div, one_div, mul_inv]
  have hd_sum := (hd_const.add hd_p).add hd_inv
  have hval : 0 + -(b1 / (2 * b0 ^ 2)) * (b0 * 1 / (b0 * g2)) + 1 / (2 * b0 * g2 ^ 2) =
      1 / (2 * b0 * g2 ^ 2) - b1 / (2 * b0 ^ 2 * g2) := by
    have hcancel : (b0 * 1) / (b0 * g2) = 1 / g2 := mul_div_mul_left 1 g2 hb0.ne'
    rw [hcancel, zero_add, neg_mul, div_mul_div_comm, mul_one]
    ring
  rw [hval] at hd_sum
  exact hd_sum.congr_of_eventuallyEq hlog_eq

/-- **CF3 (Continuum Limit `a(g²) → 0` as `g² → 0⁺`):**
    The exponential factor `exp(-1 / (2 b₀ g²))` dominates any power-law prefactor
    `(b₀ g²)^{-b₁ / (2 b₀²)}`, so `twoLoopLatticeSpacing Λ_lat b0 b1 g2 → 0` as `g² → 0⁺`. -/
theorem twoLoopLatticeSpacing_tendsto_zero {Λ_lat b0 b1 : ℝ}
    (hΛ : 0 < Λ_lat) (hb0 : 0 < b0) :
    Tendsto (fun g2 ↦ twoLoopLatticeSpacing Λ_lat b0 b1 g2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set p : ℝ := b1 / (2 * b0 ^ 2)
  obtain ⟨m, hm⟩ := exists_nat_ge p
  have ht_atTop : Tendsto (fun g2 : ℝ ↦ 1 / (2 * b0 * g2)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have h2b0 : Tendsto (fun g2 : ℝ ↦ 2 * b0 * g2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun g2 : ℝ ↦ 2 * b0 * g2) (nhds 0) (nhds (2 * b0 * 0)) :=
          (continuous_const.mul continuous_id).continuousAt
        rw [mul_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact mul_pos (mul_pos two_pos hb0) hx
    have hinv := tendsto_inv_nhdsGT_zero.comp h2b0
    simpa [Function.comp_def, one_div] using hinv
  have hexp_zero : Tendsto (fun g2 : ℝ ↦ (Λ_lat⁻¹ * (2 : ℝ) ^ p) *
      ((1 / (2 * b0 * g2)) ^ m * Real.exp (-(1 / (2 * b0 * g2)))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp ht_atTop
    simpa [Function.comp_def, mul_zero] using hbase.const_mul (Λ_lat⁻¹ * (2 : ℝ) ^ p)
  have hge1 : ∀ᶠ g2 in nhdsWithin 0 (Set.Ioi 0), 1 ≤ 1 / (2 * b0 * g2) :=
    ht_atTop.eventually (eventually_ge_atTop 1)
  refine squeeze_zero' ?_ ?_ hexp_zero
  · filter_upwards [self_mem_nhdsWithin] with g2 hg2
    exact (twoLoopLatticeSpacing_pos hΛ hb0 hg2).le
  · filter_upwards [self_mem_nhdsWithin, hge1] with g2 hg2 ht1
    set t : ℝ := 1 / (2 * b0 * g2)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hb0g2 : b0 * g2 = (2 * t)⁻¹ := by
      dsimp [t]
      rw [mul_one_div, inv_div, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have hrpow_eq : (b0 * g2) ^ (-p) = (2 : ℝ) ^ p * t ^ p := by
      rw [hb0g2, Real.inv_rpow (mul_pos two_pos ht_pos).le, Real.rpow_neg (mul_pos two_pos ht_pos).le,
        inv_inv, Real.mul_rpow two_pos.le ht_pos.le]
    have htp_le : t ^ p ≤ t ^ m := by
      rw [← Real.rpow_natCast t m]
      exact Real.rpow_le_rpow_of_exponent_le ht1 hm
    unfold twoLoopLatticeSpacing
    change Λ_lat⁻¹ * (b0 * g2) ^ (-p) * Real.exp (-t) ≤
      (Λ_lat⁻¹ * (2 : ℝ) ^ p) * (t ^ m * Real.exp (-t))
    rw [hrpow_eq]
    have hcoeff : 0 ≤ Λ_lat⁻¹ * (2 : ℝ) ^ p :=
      mul_nonneg (inv_pos.mpr hΛ).le (Real.rpow_pos_of_pos two_pos p).le
    have hstep : (Λ_lat⁻¹ * (2 : ℝ) ^ p) * (t ^ p * Real.exp (-t)) ≤
        (Λ_lat⁻¹ * (2 : ℝ) ^ p) * (t ^ m * Real.exp (-t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htp_le (Real.exp_pos _).le) hcoeff
    linarith

/-! ## Section 4 (CF4): Sharp Cubic-vs-Linear Sublevel Slope Gain Threshold, Analytic-Sieve
    Divergent-Gain Refutation, & Raw Transfer Feynman–Hellmann Composition -/

/-- **CF4a Sharp Negative Threshold (`cubic_log_slope_doubling_gains_bounded`):**
    Formalizes Section 6 item 5 (`9cd78f3329`): if the slope of kernel `swapDefect4D` at dyadic
    side `2^k M` grows like `K_k = c * 8^k * (k + 1)` (the defect slope induced by a per-volume
    density bound `|∂_β density| ≤ C ln(2N)` after multiplying by `(2N)³`), then the cumulative
    doubling gains `∑_{k < n} 1 / (1200 * K_k)` from `Klitys.lastColdOf_double_of_sublevel_slope`
    are UNIFORMLY BOUNDED above by `1 / (1050 * c)` for EVERY `n : ℕ` (never diverging to `+∞`),
    sharply contrasting with `Klitys.lastColdOf_dyadic_tendsto_of_linear_slopes` where linear-in-`k`
    defect slope `c * (k + 1)` diverges harmonically! -/
theorem cubic_log_slope_doubling_gains_bounded {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (∑ k ∈ Finset.range n, 1 / (1200 * (c * (8 : ℝ) ^ k * ((k : ℝ) + 1)))) ≤ 1 / (1050 * c) := by
  have hterm : ∀ k ∈ Finset.range n,
      1 / (1200 * (c * (8 : ℝ) ^ k * ((k : ℝ) + 1))) ≤ (1 / (1200 * c)) * (1 / 8 : ℝ) ^ k := by
    intro k _
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h8k : (0 : ℝ) < (8 : ℝ) ^ k := by positivity
    have hden1 : 0 < 1200 * (c * (8 : ℝ) ^ k) := by positivity
    have hden2 : 1200 * (c * (8 : ℝ) ^ k) ≤ 1200 * (c * (8 : ℝ) ^ k * ((k : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hk1 (mul_pos hc h8k).le
      linarith
    have hdiv := one_div_le_one_div_of_le hden1 hden2
    have hrew : 1 / (1200 * (c * (8 : ℝ) ^ k)) = (1 / (1200 * c)) * (1 / 8 : ℝ) ^ k := by
      rw [one_div_pow, div_mul_div_comm, one_mul, mul_assoc]
    rwa [hrew] at hdiv
  have hgeom : (∑ k ∈ Finset.range n, (1 / 8 : ℝ) ^ k) ≤ 8 / 7 := by
    rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
    have hpow : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ n := by positivity
    have hrew : ((1 / 8 : ℝ) ^ n - 1) / ((1 / 8 : ℝ) - 1) = (1 - (1 / 8 : ℝ) ^ n) * (8 / 7) := by
      ring
    rw [hrew]
    nlinarith
  calc (∑ k ∈ Finset.range n, 1 / (1200 * (c * (8 : ℝ) ^ k * ((k : ℝ) + 1))))
      ≤ ∑ k ∈ Finset.range n, (1 / (1200 * c)) * (1 / 8 : ℝ) ^ k := Finset.sum_le_sum hterm
    _ = (1 / (1200 * c)) * ∑ k ∈ Finset.range n, (1 / 8 : ℝ) ^ k := by rw [← Finset.mul_sum]
    _ ≤ (1 / (1200 * c)) * (8 / 7) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 1 / (1050 * c) := by
        rw [div_mul_div_comm, one_mul, div_eq_div_iff (by positivity) (by positivity)]
        ring

/-- **CF4a Positive Side — `C_slope * Real.log (2 * N)` Sublevel Slope on Kernel `swapDefect4D`
    Composing Directly onto `RungOrbitUnboundedCold4D.unboundedCold_of_linear_slopes` (`UR6b`):**
    Shows that the literal `O(ln(2N))` slope bound on kernel `swapDefect4D` at dyadic sides
    `N = 2^k * M` (`defectSlope ≤ C_slope * Real.log (2 * (2^k * M))`) reduces directly to
    `UR6b` with constant `c = C_slope * (Real.log 2 + Real.log M) > 0`, yielding `UnboundedCold`
    unconditionally with zero duplication of `UR6`. -/
theorem unboundedCold_of_log_2N_sublevel_slope
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 0 < M) {C_slope : ℝ} (hC : 0 < C_slope)
    (hslope : ∀ (k : ℕ) (β : ℝ), lastColdOf G L (2 ^ k * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
      defectSlope L.carrier.wilsonPlaq β (2 ^ k * M) ≤
        C_slope * Real.log (2 * ((2 ^ k * M : ℕ) : ℝ))) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg hM1
  have hc_pos : 0 < C_slope * (Real.log 2 + Real.log (M : ℝ)) := by positivity
  refine unboundedCold_of_linear_slopes G L hM hc_pos fun k β hβ hdef ↦ ?_
  have h1 := hslope k β hβ hdef
  have hlog_eq : Real.log (2 * ((2 ^ k * M : ℕ) : ℝ)) =
      ((k : ℝ) + 1) * Real.log 2 + Real.log (M : ℝ) := by
    have hprod : 2 * ((2 ^ k * M : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) * (M : ℝ) := by
      push_cast; rw [pow_succ]; ring
    rw [hprod, Real.log_mul (pow_pos two_pos (k + 1)).ne' hMpos.ne', Real.log_pow]
    push_cast; ring
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog_le : Real.log (2 * ((2 ^ k * M : ℕ) : ℝ)) ≤
      (Real.log 2 + Real.log (M : ℝ)) * ((k : ℝ) + 1) := by
    rw [hlog_eq]
    nlinarith [mul_le_mul_of_nonneg_left hk1 hlogM]
  calc defectSlope L.carrier.wilsonPlaq β (2 ^ k * M)
      ≤ C_slope * Real.log (2 * ((2 ^ k * M : ℕ) : ℝ)) := h1
    _ ≤ C_slope * ((Real.log 2 + Real.log (M : ℝ)) * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hlog_le hC.le
    _ = C_slope * (Real.log 2 + Real.log (M : ℝ)) * ((k : ℝ) + 1) := by ring

/-- **CF4a Analytic-Sieve Contrast (`analyticControl_refutes_divergent_dyadic_cold_schedule`):**
    Contrasts directly with `analyticControl` (`Q14–Q20`): `analyticControl` obeys all 12 soft
    laws + real analyticity on `(0, ∞)` YET admits NO sequence of cold dyadic couplings `b_k → +∞`. -/
theorem analyticControl_refutes_divergent_dyadic_cold_schedule {M : ℕ} (hM : 0 < M) :
    ¬ ∃ b : ℕ → ℝ,
        Tendsto b atTop atTop ∧
        ∀ k : ℕ, analyticControl (b k) (2 ^ k * M) ≤ 1 / 80 := by
  rintro ⟨b, htend, hcold⟩
  apply analyticControl_not_unboundedCold
  intro B
  obtain ⟨k, hk⟩ := (htend.eventually (eventually_ge_atTop B)).exists
  exact ⟨b k, hk, 2 ^ k * M, Nat.mul_pos (pow_pos two_pos k) hM, hcold k⟩

/-- **CF4a Raw Transfer-Matrix Feynman–Hellmann + Periodic Zero-Seam Composition:**
    Operates directly on raw partition traces `2 * Real.log (Tr(T^N)) - Real.log (Tr(T^{2N}))`
    (never divided by `(2N)³`), composing `TempleKatoFeynmanHellmann4D.transfer_feynman_hellmann_logSlope_of_aggregate`,
    `SeamResolventControl4D.periodic_temporal_block_zero_seam`, and
    `SeamResolventControl4D.slice_gap_seam_diverges_quadratically`. -/
theorem raw_transfer_feynman_hellmann_and_periodic_zero_seam
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ → Matrix ι ι ℝ) (T' : Matrix ι ι ℝ)
    (lam0 R_N R_2N : ℝ → ℝ) {lam0' W C c₁ β : ℝ} {N : ℕ}
    (hN : 1 ≤ N)
    (hT : HasMatrixDerivAt T T' β)
    (hlam0 : HasDerivAt lam0 lam0' β) (hlam0_pos : 0 < lam0 β)
    (hlam0_nhds : ∀ᶠ b in nhds β, 0 < lam0 b)
    (hZN : ∀ᶠ b in nhds β, Matrix.trace (T b ^ N) = (lam0 b) ^ N * (1 + R_N b))
    (hZ2N : ∀ᶠ b in nhds β, Matrix.trace (T b ^ (2 * N)) = (lam0 b) ^ (2 * N) * (1 + R_2N b))
    (hRN0 : 0 ≤ R_N β) (hR2N0 : 0 ≤ R_2N β)
    (hc₁ : 0 ≤ c₁) (hW : 0 ≤ W)
    (hS_bound :
      ((N : ℝ) * Matrix.trace (T β ^ (N - 1) * T') * lam0 β -
          (N : ℝ) * Matrix.trace (T β ^ N) * lam0') / (lam0 β) ^ (N + 1) ≤ c₁ * W)
    (hQ_bound :
      0 ≤ (((2 * N : ℕ) : ℝ) * Matrix.trace (T β ^ (2 * N - 1) * T') * lam0 β -
          ((2 * N : ℕ) : ℝ) * Matrix.trace (T β ^ (2 * N)) * lam0') / (lam0 β) ^ (2 * N + 1))
    (hstatic :
      2 * W ≤ C * ((2 * Real.log (1 + R_N β) - Real.log (1 + R_2N β)) *
        Real.log (1 / (2 * Real.log (1 + R_N β) - Real.log (1 + R_2N β))))) :
    (∃ A' : ℝ,
      HasDerivAt (fun b ↦ 2 * Real.log (Matrix.trace (T b ^ N)) -
        Real.log (Matrix.trace (T b ^ (2 * N)))) A' β ∧
      A' ≤ c₁ * C * ((2 * Real.log (1 + R_N β) - Real.log (1 + R_2N β)) *
        Real.log (1 / (2 * Real.log (1 + R_N β) - Real.log (1 + R_2N β))))) ∧
    (∀ M L' : ℕ,
      2 * Real.log ((T β ^ (M * L')).trace) - Real.log ((T β ^ (2 * (M * L'))).trace) =
        2 * Real.log (((T β ^ M) ^ L').trace) - Real.log (((T β ^ M) ^ (2 * L')).trace)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, 1 ≤ L →
      K * (L : ℝ) ^ 2 ≤ seamHyperbolic L ((13 / 80 : ℝ) / (L : ℝ))) := by
  obtain ⟨A', _, hA'_raw, hA'_le⟩ :=
    transfer_feynman_hellmann_logSlope_of_aggregate T T' lam0 R_N R_2N hN hT hlam0 hlam0_pos
      hlam0_nhds hZN hZ2N hRN0 hR2N0 hc₁ hW hS_bound hQ_bound hstatic
  exact ⟨⟨A', hA'_raw, hA'_le⟩,
    fun M L' ↦ periodic_temporal_block_zero_seam (T β) M L',
    slice_gap_seam_diverges_quadratically (c := 13 / 80) (by norm_num)⟩

end QuarticAndPeierls

end Aperanton.ColdBoxHighDimFibreAndSlope4D

#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.fibreDim60
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.casimirFibreLoopDim
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.fibreDim60_exceptional_and_low_rank_census
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.casimirFibreLoopDim_census
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.fibreDim60_and_casimir_ge_su2
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.fibreDim60_and_casimir_le_E8_of_rank_le_eight
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.compactSimple20Types
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.compactSimple20Types_verified
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.absQ
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.getFibreLoad_addFibreLoad
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.flattenFibreLoadsAux_spec
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.le_two_pow_fibreTreeDepth
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.accumPairs_spec
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.checkDiagLoads_spec
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.check
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.checkPSD
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.continuous_quadFormR
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.soundR
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.soundR_psd
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.exp_neg_half_quadFormR_integrable
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.anharmonic_integrable_and_partition_pos
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.FibreHessianDomCert.bochner_expectation_norm_and_rescaling_cancel
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.kat_fibreHessian_coercive_and_controls
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.quartic_remainder_uniform_in_casimir_dim
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.quartic_remainder_E8_casimir_uniform_across_20_groups
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.peierls_3_1600_slack_exact
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.peierls_hotCollar_closes_coldBox
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.peierls_exp_collar_inside_slack
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.weighted_coldBox_peierls_closure
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.hotCollar_budget_exceeding_3_1600_breaks_bar
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.hotCollar_one_div_500_refuted
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.seam_resolvent_4_9_exceeds_peierls_slack
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.twoLoopLatticeSpacing
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.twoLoopLatticeSpacing_pos
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.twoLoopLatticeSpacing_universal_exponent
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.twoLoopLatticeSpacing_log_hasDerivAt
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.twoLoopLatticeSpacing_tendsto_zero
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.cubic_log_slope_doubling_gains_bounded
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.unboundedCold_of_log_2N_sublevel_slope
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.analyticControl_refutes_divergent_dyadic_cold_schedule
#print axioms Aperanton.ColdBoxHighDimFibreAndSlope4D.raw_transfer_feynman_hellmann_and_periodic_zero_seam
