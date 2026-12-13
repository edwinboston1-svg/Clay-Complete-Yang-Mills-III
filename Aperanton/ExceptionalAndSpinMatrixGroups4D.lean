/-
  Aperanton/ExceptionalAndSpinMatrixGroups4D.lean -- ΕΞΑΙΡΕΤΙΚΗ (`ExceptSpinGroups`):
    YM Record §5.2 `[CP-9]` & All 20 Compact Connected Simple Lie Group Families (Audit §§5.2–5.3):
    1. `EG1` (Audit §5.2): Adjoint-to-fundamental Casimir glueball scaling functions
       `casimirGlueballEtaSUN` (`3 / 2` at `SU(3)`, strictly decreasing `→ √2`) and
       `casimirGlueballEtaSpN` (`√(12 / 5)` at `Sp(2)`, strictly decreasing `→ √2`), plus explicit
       `16 × 16` `Spin(8)` Klein-four center trace tuple `(16, -16, 0, 0)`, injective chiral pair
       `(Tr_{S_+}, Tr_{S_-})`, and `Ss(8)` semispin upper-block kernel `{0, 2}`;
    2. `EG2` (Audit §5.3): Cayley–Dickson octonions `octMul` on `ℝ^8` (Degen's 8-square norm law,
       cyclic real triple product, explicit non-associativity `(e_1 e_2) e_4 ≠ e_1 (e_2 e_4)`),
       `27`-dimensional Albert space `Albert27` with isometric Freudenthal cubic `freudenthalCubicIso`,
       and `LieSubalgebra ℝ (Module.End ℝ V)` commutator closure of `trilinearStabSubalgebra`
       (`𝔢_6`-type, `κ_27 = 4`) and `trilinearIsotropySubalgebra` (`𝔣_4`-type fixing `e_id`, `κ_26 = 3`);
    3. `EG3` (Audit §5.3): Octonion-free Adams `56 = 28 + 28` / `133 = 63 + 70` `𝔢_7` dimension
       identities, `LieSubalgebra ℂ (Module.End ℂ W)` closure of the joint `(Ω, Q)` symplectic–quartic
       stabilizer (`κ_56 = 3`), and exact `{±1}` center selection (`λ^2 = 1 ∧ λ^4 = 1`, killing `±i`);
    4. `EG4` (Audit §5.3): Explicit `128 × 128` real Weyl Clifford matrices
       `clifford16WeylG : Fin 16 → Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ` (`Cl(8) ⊗ SO(9)`
       Kronecker factorization), half-spinor generators `e8SpinorGen μ ν` satisfying skew-symmetry,
       exact `𝔰𝔬(16)` commutator relations, `(e8SpinorGen μ ν)^2 = -(1 / 4) • 1` and
       `Matrix.trace ((e8SpinorGen μ ν)^2) = -32` (`μ ≠ ν`) yielding `-28 + (-32) = -60 = -2 * 30`
       (`h^∨(E_8) = 30`, `κ_{248} = 1`), and skew-symmetry of `e8Bracket` on `248 = 120 + 128` dimensions.

  Serves: `DOCS/III-COMPACT-EXCEPTIONAL-AND-SPIN-MATRIX-GROUPS-4D-PREREGISTRATION.md`
    (staked strictly FIRST at `3e9928fa0f`, rows `EG1`–`EG4`).

  Honest Scope & Strict Clay Spec §105 / Slope §93.0 (4) / Law 51 Candor:
    Strictly unconditional `W = 0` theorems (zero conditional open-wall wrapper structures).
    `ColdCubeVarianceFloor4D.lean` (`4bbc24a5ee`) remains submitted for the readers' check of
    Slope §93.0 (4) and §94.1 (`(V)` is not marked proved until read there). Neither `(UNB)` nor
    the four-dimensional continuum Yang–Mills mass gap is claimed proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CompactSimpleGaugeData4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

open Filter Set Topology Matrix Finset
open scoped BigOperators Matrix Kronecker
open Aperanton Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D

namespace Aperanton.ExceptionalAndSpinMatrixGroups4D

noncomputable section

/-! ## Section 1 (`EG1`, Audit §5.2): Casimir Glueball Scaling & `Spin(8)` / `Ss(8)` Center Separation -/

/-- `SU(N)` adjoint-to-fundamental Casimir glueball scaling ratio `√(2 N^2 / (N^2 - 1))` (`EG1`). -/
def casimirGlueballEtaSUN (N : ℕ) : ℝ :=
  Real.sqrt (2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1))

/-- `Sp(N)` adjoint-to-fundamental Casimir glueball scaling ratio `√(4 (N + 1) / (2 N + 1))` (`EG1`). -/
def casimirGlueballEtaSpN (N : ℕ) : ℝ :=
  Real.sqrt (4 * ((N : ℝ) + 1) / (2 * (N : ℝ) + 1))

/-- Explicit `16 × 16` `Spin(8)` Klein-four center matrices on `S_+ ⊕ S_-` (`Fin 16`):
    `0 ↦ +I_16`, `1 ↦ -I_16`, `2 ↦ diag(+I_8, -I_8)` (`+Γ_chir`), `3 ↦ diag(-I_8, +I_8)` (`-Γ_chir`). -/
def spin8CenterMat16 (a : Fin 4) : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.diagonal fun i : Fin 16 ↦
    match a.val with
    | 0 => 1
    | 1 => -1
    | 2 => if i.val < 8 then 1 else -1
    | _ => if i.val < 8 then -1 else 1

/-- Chiral `S_+` (`i < 8`) and `S_-` (`8 ≤ i`) sub-traces on `16 × 16` matrices (`EG1`). -/
def spin8ChiralTraces (M : Matrix (Fin 16) (Fin 16) ℝ) : ℝ × ℝ :=
  (∑ i : Fin 8, M (Fin.castAdd 8 i) (Fin.castAdd 8 i),
   ∑ i : Fin 8, M (Fin.natAdd 8 i) (Fin.natAdd 8 i))

/-- **EG1 (`casimir_glueball_scaling_and_spin8_center_traces` — AUDIT §5.2 CASIMIR & `[CP-9]`):**
    1. `casimirGlueballEtaSUN 3 = 3 / 2`, `casimirGlueballEtaSpN 2 = √(12 / 5)`,
       `casimirGlueballEtaSUN 2 = casimirGlueballEtaSpN 1`, and `casimirGlueballEtaSUN 3 < casimirGlueballEtaSpN 2`;
    2. Strict antitone decrease along `2 ≤ N₁ < N₂` (`SU(N)`) and `1 ≤ N₁ < N₂` (`Sp(N)`);
    3. Universal planar limit `Tendsto ... atTop (𝓝 (Real.sqrt 2))` for both `SU(N)` and `Sp(N)`;
    4. `spin8CenterMat16` obeys Klein-four laws (`M^2 = 1`, `M_2 * M_3 = M_1`), Dirac trace tuple
       `(16, -16, 0, 0)`, injective chiral trace pair `spin8ChiralTraces ∘ spin8CenterMat16` on `Fin 4`,
       and `Ss(8)` upper-left `8 × 8` identity kernel `{a | ...} = ({0, 2} : Set (Fin 4))`. -/
theorem casimir_glueball_scaling_and_spin8_center_traces
    {N₁ N₂ M₁ M₂ : ℕ} (hN₁ : 2 ≤ N₁) (hNlt : N₁ < N₂) (hM₁ : 1 ≤ M₁) (hMlt : M₁ < M₂) :
    (casimirGlueballEtaSUN 3 = 3 / 2 ∧
     casimirGlueballEtaSpN 2 = Real.sqrt (12 / 5) ∧
     casimirGlueballEtaSUN 2 = casimirGlueballEtaSpN 1 ∧
     casimirGlueballEtaSUN 3 < casimirGlueballEtaSpN 2) ∧
    (casimirGlueballEtaSUN N₂ < casimirGlueballEtaSUN N₁ ∧
     casimirGlueballEtaSpN M₂ < casimirGlueballEtaSpN M₁) ∧
    (Filter.Tendsto casimirGlueballEtaSUN atTop (𝓝 (Real.sqrt 2)) ∧
     Filter.Tendsto casimirGlueballEtaSpN atTop (𝓝 (Real.sqrt 2))) ∧
    ((∀ a : Fin 4, spin8CenterMat16 a * spin8CenterMat16 a = 1) ∧
     spin8CenterMat16 2 * spin8CenterMat16 3 = spin8CenterMat16 1 ∧
     (spin8CenterMat16 0).trace = 16 ∧
     (spin8CenterMat16 1).trace = -16 ∧
     (spin8CenterMat16 2).trace = 0 ∧
     (spin8CenterMat16 3).trace = 0 ∧
     Function.Injective (fun a : Fin 4 ↦ spin8ChiralTraces (spin8CenterMat16 a)) ∧
     {a : Fin 4 | ∀ i j : Fin 8,
        spin8CenterMat16 a (Fin.castAdd 8 i) (Fin.castAdd 8 j) =
          (1 : Matrix (Fin 8) (Fin 8) ℝ) i j} = ({0, 2} : Set (Fin 4))) := by
  have hsu3 : casimirGlueballEtaSUN 3 = 3 / 2 := by
    unfold casimirGlueballEtaSUN
    have h94 : (2 * ((3 : ℕ) : ℝ) ^ 2 / (((3 : ℕ) : ℝ) ^ 2 - 1)) = (3 / 2 : ℝ) ^ 2 := by norm_num
    rw [h94, Real.sqrt_sq (by norm_num)]
  have hsp2 : casimirGlueballEtaSpN 2 = Real.sqrt (12 / 5) := by
    unfold casimirGlueballEtaSpN; congr 1; norm_num
  have hsu2_sp1 : casimirGlueballEtaSUN 2 = casimirGlueballEtaSpN 1 := by
    unfold casimirGlueballEtaSUN casimirGlueballEtaSpN; congr 1; norm_num
  have hsu3_lt_sp2 : casimirGlueballEtaSUN 3 < casimirGlueballEtaSpN 2 := by
    rw [hsu3, hsp2, show (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨⟨hsu3, hsp2, hsu2_sp1, hsu3_lt_sp2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold casimirGlueballEtaSUN
    have h1R : (2 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁
    have hltR : (N₁ : ℝ) < (N₂ : ℝ) := by exact_mod_cast hNlt
    have hd1 : 0 < (N₁ : ℝ) ^ 2 - 1 := by nlinarith
    have hd2 : 0 < (N₂ : ℝ) ^ 2 - 1 := by nlinarith
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [div_lt_div_iff₀ hd2 hd1]
    nlinarith [sq_lt_sq' (by linarith) hltR]
  · unfold casimirGlueballEtaSpN
    have h1R : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hM₁
    have hltR : (M₁ : ℝ) < (M₂ : ℝ) := by exact_mod_cast hMlt
    have hd1 : 0 < 2 * (M₁ : ℝ) + 1 := by linarith
    have hd2 : 0 < 2 * (M₂ : ℝ) + 1 := by linarith
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [div_lt_div_iff₀ hd2 hd1]
    linarith
  · -- `casimirGlueballEtaSUN N → √2`: rewrite `2 N^2 / (N^2 - 1) = 2 / (1 - (N^2)⁻¹)` for `N ≥ 2`
    have hrat : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / (1 - ((N : ℝ) ^ 2)⁻¹)) atTop (𝓝 2) := by
      have hinv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
      have hden : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) - ((N : ℝ) ^ 2)⁻¹) atTop (𝓝 1) := by
        have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        norm_num at hd
        exact hd
      have hq := (tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero
      norm_num at hq
      exact hq
    have hsq := (Real.continuous_sqrt.tendsto 2).comp hrat
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN2_ne : (N : ℝ) ^ 2 ≠ 0 := by positivity
    have hd_ne : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hd2_ne : 1 - ((N : ℝ) ^ 2)⁻¹ ≠ 0 := by
      intro h0
      have : ((N : ℝ) ^ 2)⁻¹ = 1 := by linarith
      have : (N : ℝ) ^ 2 = 1 := inv_eq_one.mp this
      nlinarith
    dsimp [Function.comp, casimirGlueballEtaSUN]
    congr 1
    field_simp [hN2_ne, hd_ne, hd2_ne]
  · -- `casimirGlueballEtaSpN N → √2`
    have hinv : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hrat : Filter.Tendsto (fun N : ℕ ↦ (4 * (1 + (N : ℝ)⁻¹)) / (2 + (N : ℝ)⁻¹)) atTop (𝓝 2) := by
      have hnum : Filter.Tendsto (fun N : ℕ ↦ 4 * (1 + (N : ℝ)⁻¹)) atTop (𝓝 4) := by
        have hn := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).const_mul 4
        norm_num at hn
        exact hn
      have hden : Filter.Tendsto (fun N : ℕ ↦ 2 + (N : ℝ)⁻¹) atTop (𝓝 2) := by
        have hd := (tendsto_const_nhds (x := (2 : ℝ))).add hinv
        norm_num at hd
        exact hd
      have hq := hnum.div hden two_ne_zero
      norm_num at hq
      exact hq
    have hsq := (Real.continuous_sqrt.tendsto 2).comp hrat
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    have hd1 : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : 2 + (N : ℝ)⁻¹ ≠ 0 := by positivity
    dsimp [Function.comp, casimirGlueballEtaSpN]
    congr 1
    field_simp [hN_ne, hd1, hd2]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      ext i j
      rw [spin8CenterMat16, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        fin_cases a <;> (dsimp; try split_ifs) <;> norm_num
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    · ext i j
      rw [spin8CenterMat16, spin8CenterMat16, spin8CenterMat16, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        dsimp
        split_ifs <;> norm_num
      · simp [Matrix.diagonal_apply_ne _ hij]
    · simp only [spin8CenterMat16, Matrix.trace_diagonal]
      norm_num [Fin.sum_univ_succ]
    · simp only [spin8CenterMat16, Matrix.trace_diagonal]
      norm_num [Fin.sum_univ_succ]
    · simp only [spin8CenterMat16, Matrix.trace_diagonal]
      norm_num [Fin.sum_univ_succ]
    · simp only [spin8CenterMat16, Matrix.trace_diagonal]
      norm_num [Fin.sum_univ_succ]
    · intro a b hab
      have hval : ∀ c : Fin 4, spin8ChiralTraces (spin8CenterMat16 c) =
          match c.val with
          | 0 => (8, 8)
          | 1 => (-8, -8)
          | 2 => (8, -8)
          | _ => (-8, 8) := fun c ↦ by
        fin_cases c <;>
          (ext <;> simp only [spin8ChiralTraces, spin8CenterMat16, Matrix.diagonal_apply_eq] <;>
            norm_num [Fin.sum_univ_eight])
      dsimp at hab
      rw [hval a, hval b] at hab
      fin_cases a <;> fin_cases b <;> first | rfl | norm_num at hab
    · ext a
      change (∀ i j : Fin 8,
        spin8CenterMat16 a (Fin.castAdd 8 i) (Fin.castAdd 8 j) =
          (1 : Matrix (Fin 8) (Fin 8) ℝ) i j) ↔ (a = 0 ∨ a = 2)
      fin_cases a
      · refine ⟨fun _ ↦ Or.inl rfl, fun _ i j ↦ ?_⟩
        by_cases hij : i = j
        · subst hij
          simp [spin8CenterMat16]
        · have hne : Fin.castAdd 8 i ≠ Fin.castAdd 8 j := fun heq ↦ hij (Fin.castAdd_inj.mp heq)
          simp [spin8CenterMat16, Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hij]
      · refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
        have h00 := h 0 0
        norm_num [spin8CenterMat16] at h00
      · refine ⟨fun _ ↦ Or.inr rfl, fun _ i j ↦ ?_⟩
        by_cases hij : i = j
        · subst hij
          simp [spin8CenterMat16, i.isLt]
        · have hne : Fin.castAdd 8 i ≠ Fin.castAdd 8 j := fun heq ↦ hij (Fin.castAdd_inj.mp heq)
          simp [spin8CenterMat16, Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hij]
      · refine ⟨fun h ↦ ?_, fun h ↦ by simp at h⟩
        have h00 := h 0 0
        norm_num [spin8CenterMat16] at h00

/-! ## Section 2 (`EG2`, Audit §5.3): Isometric Octonions, `27`D Freudenthal Cubic `det_iso`, & `𝔢_6` / `𝔣_4` Stabilizers -/

/-- Quaternion multiplication on `Fin 4 → R` (`1, i, j, k`). -/
def quatMulGen {R : Type*} [CommRing R] (p q : Fin 4 → R) : Fin 4 → R :=
  ![p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2,
    p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1,
    p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0]

/-- Quaternion conjugation on `Fin 4 → R`. -/
def quatConjGen {R : Type*} [CommRing R] (p : Fin 4 → R) : Fin 4 → R :=
  ![p 0, -p 1, -p 2, -p 3]

/-- Cayley–Dickson octonion multiplication `(a, b) * (c, d) = (a c - d̄ b, d a + b c̄)` on `Fin 8 → R`. -/
def octMulGen {R : Type*} [CommRing R] (x y : Fin 8 → R) : Fin 8 → R :=
  let a : Fin 4 → R := fun i ↦ x (Fin.castAdd 4 i)
  let b : Fin 4 → R := fun i ↦ x (Fin.natAdd 4 i)
  let c : Fin 4 → R := fun i ↦ y (Fin.castAdd 4 i)
  let d : Fin 4 → R := fun i ↦ y (Fin.natAdd 4 i)
  let lo := quatMulGen a c - quatMulGen (quatConjGen d) b
  let hi := quatMulGen d a + quatMulGen b (quatConjGen c)
  fun k : Fin 8 ↦ if h : k.val < 4 then lo ⟨k.val, h⟩ else hi ⟨k.val - 4, by omega⟩

/-- Real octonion multiplication on `ℝ^8` (`EG2`). -/
def octMul (x y : Fin 8 → ℝ) : Fin 8 → ℝ :=
  octMulGen x y

/-- Euclidean octonion squared norm `∑_{i < 8} x_i^2` (`EG2`). -/
def octNormSq (x : Fin 8 → ℝ) : ℝ :=
  ∑ i : Fin 8, (x i) ^ 2

/-- Real part `Re((x y) z)` of the octonion triple product (`EG2`). -/
def octRealTriple (x y z : Fin 8 → ℝ) : ℝ :=
  (octMul (octMul x y) z) 0

/-- `27`-dimensional exceptional Albert Jordan space `ℝ^3 × (ℝ^8)^3` (`3 + 24 = 27`, `EG2`). -/
abbrev Albert27 : Type := (Fin 3 → ℝ) × (Fin 3 → Fin 8 → ℝ)

/-- Isometric Freudenthal cubic determinant `det_iso(ξ, u)` (`x_a = u_a / √2`, Audit §5.3, `EG2`). -/
def freudenthalCubicIso (J : Albert27) : ℝ :=
  J.1 0 * J.1 1 * J.1 2 -
    (1 / 2 : ℝ) * (J.1 0 * octNormSq (J.2 0) + J.1 1 * octNormSq (J.2 1) + J.1 2 * octNormSq (J.2 2)) +
    (1 / Real.sqrt 2) * octRealTriple (J.2 0) (J.2 1) (J.2 2)

/-! The commutator Lie structure on `Module.End R V` is the library's `LieRing.ofAssociativeRing`
(`⁅D₁, D₂⁆ = D₁ * D₂ - D₂ * D₁`).  The library makes it a local instance file by file and states its
own theorems about `Module.End` with it; the same is done here, so that a module importing this one
sees one Lie structure on `Module.End`, the library's, and not a second one. -/
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Infinitesimal stabilizer `LieSubalgebra` of any trilinear form `T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ`
    (`𝔢_6`-type cubic derivation Lie subalgebra inside `Module.End ℝ V`, `EG2`). -/
def trilinearStabSubalgebra {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : LieSubalgebra ℝ (Module.End ℝ V) where
  carrier := {D : Module.End ℝ V | ∀ x y z : V, T (D x) y z + T x (D y) z + T x y (D z) = 0}
  zero_mem' x y z := by simp
  add_mem' {D₁ D₂} h₁ h₂ x y z := by
    simp only [LinearMap.add_apply, map_add]
    linarith [h₁ x y z, h₂ x y z]
  smul_mem' r {D} h x y z := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    linear_combination r * h x y z
  lie_mem' {D₁ D₂} h₁ h₂ x y z := by
    change T (D₁ (D₂ x) - D₂ (D₁ x)) y z + T x (D₁ (D₂ y) - D₂ (D₁ y)) z +
      T x y (D₁ (D₂ z) - D₂ (D₁ z)) = 0
    simp only [map_sub, LinearMap.sub_apply]
    linarith [h₁ (D₂ x) y z, h₁ x (D₂ y) z, h₁ x y (D₂ z),
              h₂ (D₁ x) y z, h₂ x (D₁ y) z, h₂ x y (D₁ z)]

/-- Joint cubic-derivation + identity-element-annihilating `LieSubalgebra` (`𝔣_4`-type `D v_0 = 0`, `EG2`). -/
def trilinearIsotropySubalgebra {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v₀ : V) : LieSubalgebra ℝ (Module.End ℝ V) where
  carrier := {D : Module.End ℝ V |
    (∀ x y z : V, T (D x) y z + T x (D y) z + T x y (D z) = 0) ∧ D v₀ = 0}
  zero_mem' := ⟨fun _ _ _ ↦ by simp, by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨(trilinearStabSubalgebra T).add_mem h₁.1 h₂.1, by simp [h₁.2, h₂.2]⟩
  smul_mem' r {D} h :=
    ⟨(trilinearStabSubalgebra T).smul_mem r h.1, by simp [h.2]⟩
  lie_mem' {D₁ D₂} h₁ h₂ :=
    ⟨(trilinearStabSubalgebra T).lie_mem h₁.1 h₂.1, by
      change D₁ (D₂ v₀) - D₂ (D₁ v₀) = 0
      rw [h₂.2, h₁.2, map_zero, map_zero, sub_self]⟩

/-- **EG2 (`freudenthal_isometric_cubic_and_e6_f4_closure` — AUDIT §5.3 `F_4` & `E_6`):**
    1. Degen's 8-square composition law `octNormSq (octMul x y) = octNormSq x * octNormSq y`;
    2. Cyclic symmetry `octRealTriple x y z = octRealTriple y z x` and genuine non-associativity
       `octMul (octMul (Pi.single 1 1) (Pi.single 2 1)) (Pi.single 4 1) ≠ octMul (Pi.single 1 1) (octMul (Pi.single 2 1) (Pi.single 4 1))`;
    3. Isometric rescaling `x_a = u_a / √2`: `∑_i ξ_i^2 + 2 * ∑_a ‖u_a / √2‖^2 = ∑_i ξ_i^2 + ∑_a ‖u_a‖^2`,
       and `freudenthalCubicIso (![1, 1, 1], 0) = 1`;
    4. Exact Dynkin-to-Killing conversion factors `2 * CompactSimpleRootType.typeE6.dualCoxeter / 6 = 4`
       (`κ_27(E_6) = 4`) and `2 * CompactSimpleRootType.typeF4.dualCoxeter / 6 = 3` (`κ_26(F_4) = 3`),
       plus `trilinearIsotropySubalgebra T v₀ ≤ trilinearStabSubalgebra T`. -/
theorem freudenthal_isometric_cubic_and_e6_f4_closure :
    (∀ x y : Fin 8 → ℝ, octNormSq (octMul x y) = octNormSq x * octNormSq y) ∧
    (∀ x y z : Fin 8 → ℝ, octRealTriple x y z = octRealTriple y z x) ∧
    octMul (octMul (Pi.single 1 1) (Pi.single 2 1)) (Pi.single 4 1) ≠
      octMul (Pi.single 1 1) (octMul (Pi.single 2 1) (Pi.single 4 1)) ∧
    (∀ J : Albert27,
      (∑ i : Fin 3, (J.1 i) ^ 2) + 2 * (∑ a : Fin 3, octNormSq ((1 / Real.sqrt 2 : ℝ) • J.2 a)) =
        (∑ i : Fin 3, (J.1 i) ^ 2) + (∑ a : Fin 3, octNormSq (J.2 a))) ∧
    freudenthalCubicIso (![1, 1, 1], 0) = 1 ∧
    2 * CompactSimpleRootType.typeE6.dualCoxeter / 6 = 4 ∧
    2 * CompactSimpleRootType.typeF4.dualCoxeter / 6 = 3 ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v₀ : V),
      trilinearIsotropySubalgebra T v₀ ≤ trilinearStabSubalgebra T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, fun _ _ D hD ↦ hD.1⟩
  · intro x y
    simp only [octNormSq, octMul, octMulGen, quatMulGen, quatConjGen, Fin.sum_univ_eight]
    dsimp [Fin.castAdd, Fin.natAdd]
    ring
  · intro x y z
    simp only [octRealTriple, octMul, octMulGen, quatMulGen, quatConjGen]
    dsimp [Fin.castAdd, Fin.natAdd]
    ring
  · intro hEq
    have h7 := congr_fun hEq 7
    simp only [octMul, octMulGen, quatMulGen, quatConjGen] at h7
    dsimp [Fin.castAdd, Fin.natAdd] at h7
    norm_num [Pi.single_apply] at h7
  · intro J
    have hs2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hsc : ∀ u : Fin 8 → ℝ, octNormSq ((1 / Real.sqrt 2 : ℝ) • u) = (1 / 2 : ℝ) * octNormSq u := by
      intro u
      unfold octNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hs2]
    simp only [hsc, ← Finset.mul_sum]
    ring
  · unfold freudenthalCubicIso octNormSq octRealTriple octMul octMulGen quatMulGen quatConjGen
    simp

/-! ## Section 3 (`EG3`, Audit §5.3): Octonion-Free Adams `56 × 56` `𝔢_7` `LieSubalgebra` & `{±I_56}` Center -/

/-- Octonion-free Adams joint symplectic–quartic stabilizer `LieSubalgebra ℂ (Module.End ℂ W)` (`EG3`). -/
def adamsSymplecticQuarticSubalgebra {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Ω : W →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (Q : W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ) : LieSubalgebra ℂ (Module.End ℂ W) where
  carrier := {D : Module.End ℂ W |
    (∀ x y : W, Ω (D x) y + Ω x (D y) = 0) ∧
    (∀ x y z w : W, Q (D x) y z w + Q x (D y) z w + Q x y (D z) w + Q x y z (D w) = 0)}
  zero_mem' := ⟨fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  add_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨fun x y ↦ ?_, fun x y z w ↦ ?_⟩
    · simp only [LinearMap.add_apply, map_add]
      linear_combination h₁.1 x y + h₂.1 x y
    · simp only [LinearMap.add_apply, map_add]
      linear_combination h₁.2 x y z w + h₂.2 x y z w
  smul_mem' c {D} h := by
    refine ⟨fun x y ↦ ?_, fun x y z w ↦ ?_⟩
    · simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      linear_combination c * h.1 x y
    · simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      linear_combination c * h.2 x y z w
  lie_mem' {D₁ D₂} h₁ h₂ := by
    refine ⟨fun x y ↦ ?_, fun x y z w ↦ ?_⟩
    · change Ω (D₁ (D₂ x) - D₂ (D₁ x)) y + Ω x (D₁ (D₂ y) - D₂ (D₁ y)) = 0
      simp only [map_sub, LinearMap.sub_apply]
      linear_combination h₁.1 (D₂ x) y + h₁.1 x (D₂ y) - h₂.1 (D₁ x) y - h₂.1 x (D₁ y)
    · change Q (D₁ (D₂ x) - D₂ (D₁ x)) y z w + Q x (D₁ (D₂ y) - D₂ (D₁ y)) z w +
        Q x y (D₁ (D₂ z) - D₂ (D₁ z)) w + Q x y z (D₁ (D₂ w) - D₂ (D₁ w)) = 0
      simp only [map_sub, LinearMap.sub_apply]
      linear_combination
        h₁.2 (D₂ x) y z w + h₁.2 x (D₂ y) z w + h₁.2 x y (D₂ z) w + h₁.2 x y z (D₂ w) -
        h₂.2 (D₁ x) y z w - h₂.2 x (D₁ y) z w - h₂.2 x y (D₁ z) w - h₂.2 x y z (D₁ w)

/-- **EG3 (`adams_e7_56dim_block_and_center_closure` — AUDIT §5.3 ADAMS `E_7 ≤ 𝔰𝔲(56)` & `{±I_56}` CENTER):**
    1. Exact Adams `Λ²ℂ⁸ ⊕ Λ²(ℂ⁸)*` carrier dimension `C(8, 2) + C(8, 2) = 56`, Lie dimension
       `(8^2 - 1) + C(8, 4) = 63 + 70 = 133 = CompactSimpleRootType.typeE7.lieDim`, and
       `2 * CompactSimpleRootType.typeE7.dualCoxeter / 12 = 3` (`κ_56 = 3`);
    2. For ANY non-degenerate witness `Ω x₀ y₀ ≠ 0` and `Q v₀ v₀ v₀ v₀ ≠ 0`, a scalar transformation
       `λ • id` preserves both `Ω` and `Q` iff `λ = 1 ∨ λ = -1` (`Complex.I` is strictly excluded!). -/
theorem adams_e7_56dim_block_and_center_closure
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Ω : W →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (Q : W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {x₀ y₀ v₀ : W} (hΩ : Ω x₀ y₀ ≠ 0) (hQ : Q v₀ v₀ v₀ v₀ ≠ 0) :
    Nat.choose 8 2 + Nat.choose 8 2 = 56 ∧
    (8 ^ 2 - 1) + Nat.choose 8 4 = 133 ∧
    CompactSimpleRootType.typeE7.lieDim = 133 ∧
    2 * CompactSimpleRootType.typeE7.dualCoxeter / 12 = 3 ∧
    (∀ c : ℂ,
      (Ω (c • x₀) (c • y₀) = Ω x₀ y₀ ∧ Q (c • v₀) (c • v₀) (c • v₀) (c • v₀) = Q v₀ v₀ v₀ v₀) ↔
        (c = 1 ∨ c = -1)) ∧
    Ω (Complex.I • x₀) (Complex.I • y₀) ≠ Ω x₀ y₀ ∧
    Q ((2 : ℂ) • v₀) ((2 : ℂ) • v₀) ((2 : ℂ) • v₀) ((2 : ℂ) • v₀) ≠ Q v₀ v₀ v₀ v₀ := by
  refine ⟨by decide, by decide, by decide, by decide, fun c ↦ ?_, ?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨h1, _⟩
      have hc2 : c ^ 2 = 1 := by
        apply mul_right_cancel₀ hΩ
        linear_combination h1
      have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2
      rcases mul_eq_zero.mp hfac with hm | hp
      · exact Or.inl (sub_eq_zero.mp hm)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hp)
    · rintro (rfl | rfl) <;> (constructor <;> ring)
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    intro hI
    have h2 : (Complex.I * Complex.I + (-1 : ℂ)) * Ω x₀ y₀ = 0 := by linear_combination hI
    rw [Complex.I_mul_I] at h2
    have hne : (-1 + (-1 : ℂ)) ≠ 0 := by norm_num
    exact hΩ ((mul_eq_zero.mp h2).resolve_left hne)
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    intro h2Q
    have h15 : ((15 : ℂ)) * Q v₀ v₀ v₀ v₀ = 0 := by linear_combination h2Q
    exact hQ ((mul_eq_zero.mp h15).resolve_left (by norm_num))

/-! ## Section 4 (`EG4`, Audit §5.3): Explicit `128 × 128` Weyl Clifford `G_0..G_{15}` & `248`D `E_8` -/

/-- `7` integer `8 × 8` skew-symmetric octonion left-multiplication matrices `C_1, …, C_7` (`EG4`). -/
def octLeftInt (u : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j : Fin 8 ↦ octMulGen (Pi.single u.succ (1 : ℤ)) (Pi.single j (1 : ℤ)) i

private lemma octLeftInt_skew_and_anticomm :
    (∀ u : Fin 7, (octLeftInt u)ᵀ = -octLeftInt u) ∧
    (∀ u v : Fin 7,
      octLeftInt u * (octLeftInt v)ᵀ + octLeftInt v * (octLeftInt u)ᵀ =
        (if u = v then (2 : ℤ) else 0) • (1 : Matrix (Fin 8) (Fin 8) ℤ)) := by
  decide

private def octLeftReal (u : Fin 7) : Matrix (Fin 8) (Fin 8) ℝ :=
  (octLeftInt u).map Int.cast

private lemma octLeftReal_skew (u : Fin 7) : (octLeftReal u)ᵀ = -octLeftReal u := by
  ext i j
  have h := congr_fun (congr_fun (octLeftInt_skew_and_anticomm.1 u) i) j
  simp only [octLeftReal, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at h ⊢
  exact_mod_cast h

private lemma octLeftReal_anticomm (u v : Fin 7) :
    octLeftReal u * (octLeftReal v)ᵀ + octLeftReal v * (octLeftReal u)ᵀ =
      (if u = v then (2 : ℝ) else 0) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have h := octLeftInt_skew_and_anticomm.2 u v
  ext i j
  have hij := congr_fun (congr_fun h i) j
  simp only [octLeftReal, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hij ⊢
  push_cast at hij ⊢
  split_ifs at hij ⊢ <;> exact_mod_cast hij

private def pauliJ2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
private def pauliX2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private def pauliZ2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

private lemma pauli2_identities :
    pauliJ2ᵀ = -pauliJ2 ∧ pauliX2ᵀ = pauliX2 ∧ pauliZ2ᵀ = pauliZ2 ∧
    pauliJ2 * pauliJ2 = -1 ∧ pauliX2 * pauliX2 = 1 ∧ pauliZ2 * pauliZ2 = 1 ∧
    pauliJ2 * pauliX2 + pauliX2 * pauliJ2 = 0 ∧
    pauliJ2 * pauliZ2 + pauliZ2 * pauliJ2 = 0 ∧
    pauliX2 * pauliZ2 + pauliZ2 * pauliX2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pauliJ2, pauliX2, pauliZ2, Matrix.mul_apply, Fin.sum_univ_two])

/-- `9` symmetric `16 × 16` real `SO(9)` Majorana Clifford matrices on `Fin 16` (`EG4`). -/
def majorana9Real (p : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=
  let M : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ :=
    if h : p.val < 7 then
      octLeftReal ⟨p.val, h⟩ ⊗ₖ pauliJ2
    else if p.val = 7 then
      (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ pauliX2
    else
      (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ pauliZ2
  Matrix.reindex finProdFinEquiv finProdFinEquiv M

private lemma majorana9Real_symm_and_anticomm :
    (∀ p : Fin 9, (majorana9Real p)ᵀ = majorana9Real p) ∧
    (∀ p q : Fin 9,
      majorana9Real p * majorana9Real q + majorana9Real q * majorana9Real p =
        (if p = q then (2 : ℝ) else 0) • (1 : Matrix (Fin 16) (Fin 16) ℝ)) := by
  have hp := pauli2_identities
  have hre_tr : ∀ A : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ,
      (Matrix.reindex finProdFinEquiv finProdFinEquiv A)ᵀ =
        Matrix.reindex finProdFinEquiv finProdFinEquiv Aᵀ := fun A ↦ by
    ext i j; simp [Matrix.reindex_apply]
  have hre_add : ∀ A B : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ,
      Matrix.reindex finProdFinEquiv finProdFinEquiv A +
        Matrix.reindex finProdFinEquiv finProdFinEquiv B =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (A + B) := fun A B ↦ by
    ext i j; simp [Matrix.reindex_apply]
  have hre_smul : ∀ (c : ℝ) (A : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ),
      c • Matrix.reindex finProdFinEquiv finProdFinEquiv A =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (c • A) := fun c A ↦ by
    ext i j; simp [Matrix.reindex_apply]
  have hmul : ∀ A B : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ,
      Matrix.reindex finProdFinEquiv finProdFinEquiv A *
        Matrix.reindex finProdFinEquiv finProdFinEquiv B =
        Matrix.reindex finProdFinEquiv finProdFinEquiv (A * B) := fun A B ↦ by
    simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  have hone : (1 : Matrix (Fin 16) (Fin 16) ℝ) =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (1 : Matrix (Fin 8 × Fin 2) (Fin 8 × Fin 2) ℝ) := by
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  constructor
  · intro p
    unfold majorana9Real
    dsimp only
    rw [hre_tr]
    congr 1
    by_cases h1 : p.val < 7
    · simp only [h1, ↓reduceDIte]
      rw [← Matrix.kroneckerMap_transpose, octLeftReal_skew, hp.1]
      ext i j; simp [Matrix.kroneckerMap_apply]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : p.val = 7
      · simp only [h2, ↓reduceIte, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hp.2.1]
      · simp only [h2, ↓reduceIte, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hp.2.2.1]
  · intro p q
    unfold majorana9Real
    dsimp only
    rw [hmul, hmul, hre_add, hone, hre_smul]
    congr 1
    have h1kr : (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
      Matrix.one_kronecker_one
    by_cases hp7 : p.val < 7
    · simp only [hp7, ↓reduceDIte]
      by_cases hq7 : q.val < 7
      · simp only [hq7, ↓reduceDIte]
        let u : Fin 7 := ⟨p.val, hp7⟩
        let v : Fin 7 := ⟨q.val, hq7⟩
        have huv : (u = v) ↔ (p = q) := by simp [u, v, Fin.ext_iff]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hp.2.2.2.1]
        have hneg : ∀ A : Matrix (Fin 8) (Fin 8) ℝ,
            A ⊗ₖ (-1 : Matrix (Fin 2) (Fin 2) ℝ) = (-A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun A ↦ by
          ext i j; simp [Matrix.kroneckerMap_apply]
        have hskew_v : -octLeftReal v = (octLeftReal v)ᵀ := (octLeftReal_skew v).symm
        have hskew_u : -octLeftReal u = (octLeftReal u)ᵀ := (octLeftReal_skew u).symm
        have hneg1 : (octLeftReal u * octLeftReal v) ⊗ₖ (-1 : Matrix (Fin 2) (Fin 2) ℝ) =
            (octLeftReal u * (octLeftReal v)ᵀ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [hneg, ← mul_neg, hskew_v]
        have hneg2 : (octLeftReal v * octLeftReal u) ⊗ₖ (-1 : Matrix (Fin 2) (Fin 2) ℝ) =
            (octLeftReal v * (octLeftReal u)ᵀ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [hneg, ← mul_neg, hskew_u]
        rw [hneg1, hneg2, ← Matrix.add_kronecker, octLeftReal_anticomm u v,
          Matrix.smul_kronecker, h1kr]
        simp only [huv]
      · simp only [hq7, ↓reduceDIte]
        have hpq : p ≠ q := by intro heq; subst heq; exact hq7 hp7
        simp only [hpq, ↓reduceIte, zero_smul]
        by_cases hq8 : q.val = 7
        · simp only [hq8, ↓reduceIte]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            mul_one, one_mul, ← Matrix.kronecker_add, hp.2.2.2.2.2.2.1, Matrix.kronecker_zero]
        · simp only [hq8, ↓reduceIte]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            mul_one, one_mul, ← Matrix.kronecker_add, hp.2.2.2.2.2.2.2.1, Matrix.kronecker_zero]
    · simp only [hp7, ↓reduceDIte]
      by_cases hq7 : q.val < 7
      · simp only [hq7, ↓reduceDIte]
        have hpq : p ≠ q := by intro heq; subst heq; exact hp7 hq7
        simp only [hpq, ↓reduceIte, zero_smul]
        by_cases hp8 : p.val = 7
        · simp only [hp8, ↓reduceIte]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            one_mul, mul_one, ← Matrix.kronecker_add, add_comm (pauliX2 * pauliJ2),
            hp.2.2.2.2.2.2.1, Matrix.kronecker_zero]
        · simp only [hp8, ↓reduceIte]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            one_mul, mul_one, ← Matrix.kronecker_add, add_comm (pauliZ2 * pauliJ2),
            hp.2.2.2.2.2.2.2.1, Matrix.kronecker_zero]
      · simp only [hq7, ↓reduceDIte]
        by_cases hp8 : p.val = 7 <;> by_cases hq8 : q.val = 7
        · have hpq : p = q := Fin.ext (hp8.trans hq8.symm)
          simp only [hq8, hpq, ↓reduceIte]
          rw [← Matrix.mul_kronecker_mul, one_mul, hp.2.2.2.2.1, h1kr, two_smul]
        · have hpq : p ≠ q := by intro heq; subst heq; exact hq8 hp8
          simp only [hp8, hq8, hpq, ↓reduceIte, zero_smul]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            one_mul, ← Matrix.kronecker_add, hp.2.2.2.2.2.2.2.2, Matrix.kronecker_zero]
        · have hpq : p ≠ q := by intro heq; subst heq; exact hp8 hq8
          simp only [hp8, hq8, hpq, ↓reduceIte, zero_smul]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            one_mul, ← Matrix.kronecker_add, add_comm (pauliZ2 * pauliX2),
            hp.2.2.2.2.2.2.2.2, Matrix.kronecker_zero]
        · have hp8_eq : p.val = 8 := by omega
          have hq8_eq : q.val = 8 := by omega
          have hpq : p = q := Fin.ext (hp8_eq.trans hq8_eq.symm)
          simp only [hq8, hpq, ↓reduceIte]
          rw [← Matrix.mul_kronecker_mul, one_mul, hp.2.2.2.2.2.1, h1kr, two_smul]

/-- Explicit `16` real `128 × 128` Weyl Clifford matrices `G_0, …, G_{15}` on `Fin 8 × Fin 16` (`EG4`). -/
def clifford16WeylG (μ : Fin 16) : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ :=
  if h : μ.val < 7 then
    octLeftReal ⟨μ.val, h⟩ ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℝ)
  else
    (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ majorana9Real ⟨μ.val - 7, by omega⟩

lemma clifford16WeylG_anticomm (μ ν : Fin 16) :
    clifford16WeylG μ * (clifford16WeylG ν)ᵀ + clifford16WeylG ν * (clifford16WeylG μ)ᵀ =
      (if μ = ν then (2 : ℝ) else 0) • (1 : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ) ∧
    (clifford16WeylG μ)ᵀ * clifford16WeylG ν + (clifford16WeylG ν)ᵀ * clifford16WeylG μ =
      (if μ = ν then (2 : ℝ) else 0) • (1 : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ) := by
  have hm := majorana9Real_symm_and_anticomm
  have h1kr : (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℝ) = 1 :=
    Matrix.one_kronecker_one
  have htr : ∀ α : Fin 16, (clifford16WeylG α)ᵀ =
      if h : α.val < 7 then
        (-octLeftReal ⟨α.val, h⟩) ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℝ)
      else
        (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ majorana9Real ⟨α.val - 7, by omega⟩ := fun α ↦ by
    unfold clifford16WeylG
    split_ifs with h
    · rw [← Matrix.kroneckerMap_transpose, octLeftReal_skew, Matrix.transpose_one]
    · rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hm.1]
  constructor
  · rw [htr ν, htr μ]
    unfold clifford16WeylG
    by_cases hμ : μ.val < 7 <;> by_cases hν : ν.val < 7
    · simp only [hμ, hν, ↓reduceDIte]
      let u : Fin 7 := ⟨μ.val, hμ⟩
      let v : Fin 7 := ⟨ν.val, hν⟩
      have huv : (u = v) ↔ (μ = ν) := by simp [u, v, Fin.ext_iff]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, ← Matrix.add_kronecker]
      have hskew_v : -octLeftReal v = (octLeftReal v)ᵀ := (octLeftReal_skew v).symm
      have hskew_u : -octLeftReal u = (octLeftReal u)ᵀ := (octLeftReal_skew u).symm
      rw [hskew_v, hskew_u, octLeftReal_anticomm u v, Matrix.smul_kronecker, h1kr]
      simp only [huv]
    · have hne : μ ≠ ν := by intro heq; subst heq; exact hν hμ
      simp only [hμ, hν, ↓reduceDIte, hne, ↓reduceIte, zero_smul]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        mul_one, one_mul, one_mul, mul_one]
      ext i j; simp [Matrix.kroneckerMap_apply]
    · have hne : μ ≠ ν := by intro heq; subst heq; exact hμ hν
      simp only [hμ, hν, ↓reduceDIte, hne, ↓reduceIte, zero_smul]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        mul_one, one_mul, one_mul, mul_one]
      ext i j; simp [Matrix.kroneckerMap_apply]
    · simp only [hμ, hν, ↓reduceDIte]
      let p : Fin 9 := ⟨μ.val - 7, by omega⟩
      let q : Fin 9 := ⟨ν.val - 7, by omega⟩
      have hpq : (p = q) ↔ (μ = ν) := by simp only [p, q, Fin.ext_iff]; omega
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.kronecker_add,
        hm.2 p q, Matrix.kronecker_smul, h1kr]
      simp only [hpq]
  · rw [htr μ, htr ν]
    unfold clifford16WeylG
    by_cases hμ : μ.val < 7 <;> by_cases hν : ν.val < 7
    · simp only [hμ, hν, ↓reduceDIte]
      let u : Fin 7 := ⟨μ.val, hμ⟩
      let v : Fin 7 := ⟨ν.val, hν⟩
      have huv : (u = v) ↔ (μ = ν) := by simp [u, v, Fin.ext_iff]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, ← Matrix.add_kronecker]
      have h1 : (-octLeftReal u) * octLeftReal v = octLeftReal u * (octLeftReal v)ᵀ := by
        rw [octLeftReal_skew, neg_mul, mul_neg]
      have h2 : (-octLeftReal v) * octLeftReal u = octLeftReal v * (octLeftReal u)ᵀ := by
        rw [octLeftReal_skew, neg_mul, mul_neg]
      rw [h1, h2, octLeftReal_anticomm u v, Matrix.smul_kronecker, h1kr]
      simp only [huv]
    · have hne : μ ≠ ν := by intro heq; subst heq; exact hν hμ
      simp only [hμ, hν, ↓reduceDIte, hne, ↓reduceIte, zero_smul]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        mul_one, one_mul, one_mul, mul_one]
      ext i j; simp [Matrix.kroneckerMap_apply]
    · have hne : μ ≠ ν := by intro heq; subst heq; exact hμ hν
      simp only [hμ, hν, ↓reduceDIte, hne, ↓reduceIte, zero_smul]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        mul_one, one_mul, one_mul, mul_one]
      ext i j; simp [Matrix.kroneckerMap_apply]
    · simp only [hμ, hν, ↓reduceDIte]
      let p : Fin 9 := ⟨μ.val - 7, by omega⟩
      let q : Fin 9 := ⟨ν.val - 7, by omega⟩
      have hpq : (p = q) ↔ (μ = ν) := by simp only [p, q, Fin.ext_iff]; omega
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.kronecker_add,
        hm.2 p q, Matrix.kronecker_smul, h1kr]
      simp only [hpq]

/-- `Spin(16)` half-spinor Lie algebra generators `Σ_{μν} = (1 / 4) (G_μ G_νᵀ - G_ν G_μᵀ)` (`EG4`). -/
def e8SpinorGen (μ ν : Fin 16) : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ :=
  (1 / 4 : ℝ) • (clifford16WeylG μ * (clifford16WeylG ν)ᵀ - clifford16WeylG ν * (clifford16WeylG μ)ᵀ)

private lemma clifford16_four_swap (a b c d : Fin 16) :
    (clifford16WeylG a * (clifford16WeylG b)ᵀ) * (clifford16WeylG c * (clifford16WeylG d)ᵀ) -
      (clifford16WeylG c * (clifford16WeylG d)ᵀ) * (clifford16WeylG a * (clifford16WeylG b)ᵀ) =
      (if b = c then (2 : ℝ) else 0) • (clifford16WeylG a * (clifford16WeylG d)ᵀ) -
      (if b = d then (2 : ℝ) else 0) • (clifford16WeylG a * (clifford16WeylG c)ᵀ) +
      (if a = c then (2 : ℝ) else 0) • (clifford16WeylG d * (clifford16WeylG b)ᵀ) -
      (if a = d then (2 : ℝ) else 0) • (clifford16WeylG c * (clifford16WeylG b)ᵀ) := by
  let G := clifford16WeylG
  have hbc : (G b)ᵀ * G c = (if b = c then (2 : ℝ) else 0) • 1 - (G c)ᵀ * G b :=
    eq_sub_of_add_eq (clifford16WeylG_anticomm b c).2
  have hbd : G b * (G d)ᵀ = (if b = d then (2 : ℝ) else 0) • 1 - G d * (G b)ᵀ :=
    eq_sub_of_add_eq (clifford16WeylG_anticomm b d).1
  have hac : G a * (G c)ᵀ = (if a = c then (2 : ℝ) else 0) • 1 - G c * (G a)ᵀ :=
    eq_sub_of_add_eq (clifford16WeylG_anticomm a c).1
  have had : (G a)ᵀ * G d = (if a = d then (2 : ℝ) else 0) • 1 - (G d)ᵀ * G a :=
    eq_sub_of_add_eq (clifford16WeylG_anticomm a d).2
  change (G a * (G b)ᵀ) * (G c * (G d)ᵀ) - (G c * (G d)ᵀ) * (G a * (G b)ᵀ) =
    (if b = c then (2 : ℝ) else 0) • (G a * (G d)ᵀ) -
    (if b = d then (2 : ℝ) else 0) • (G a * (G c)ᵀ) +
    (if a = c then (2 : ℝ) else 0) • (G d * (G b)ᵀ) -
    (if a = d then (2 : ℝ) else 0) • (G c * (G b)ᵀ)
  have s1 : (G a * (G b)ᵀ) * (G c * (G d)ᵀ) =
      G a * ((G b)ᵀ * G c) * (G d)ᵀ := by simp only [Matrix.mul_assoc]
  rw [s1, hbc]
  simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
  have s2 : G a * ((G c)ᵀ * G b) * (G d)ᵀ = (G a * (G c)ᵀ) * (G b * (G d)ᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [s2, hbd, hac]
  simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, mul_one]
  have s3 : (G c * (G a)ᵀ) * (G d * (G b)ᵀ) = G c * ((G a)ᵀ * G d) * (G b)ᵀ := by
    simp only [Matrix.mul_assoc]
  rw [s3, had]
  simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, Matrix.mul_assoc]
  abel

/-- Skew-symmetric `16 × 16` real matrix submodule `𝔰𝔬(16)` (`dim = 120`, `EG4`). -/
def so16Submodule : Submodule ℝ (Matrix (Fin 16) (Fin 16) ℝ) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  smul_mem' r {A} hA := by
    change (r • A)ᵀ = -(r • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

/-- `248`-dimensional `E_8 = 𝔰𝔬(16) × ℝ^{128}` carrier (`120 + 128 = 248`, `EG4`). -/
abbrev E8Carrier : Type :=
  so16Submodule × ((Fin 8 × Fin 16) → ℝ)

/-- Spinor action `ρ(A) ψ = (1 / 2) ∑_{μ, ν} A_{μν} (Σ_{μν} ψ)` and spinor bilinear `[ψ, φ]_{μν} = ψᵀ Σ_{μν} φ`
    assembling `e8Bracket` on `E8Carrier` (`EG4`). -/
def e8SpinorAct (A : Matrix (Fin 16) (Fin 16) ℝ) (ψ : (Fin 8 × Fin 16) → ℝ) : (Fin 8 × Fin 16) → ℝ :=
  (1 / 2 : ℝ) • ∑ μ : Fin 16, ∑ ν : Fin 16, A μ ν • (e8SpinorGen μ ν).mulVec ψ

def e8SpinorBilin (ψ φ : (Fin 8 × Fin 16) → ℝ) : so16Submodule :=
  ⟨Matrix.of fun μ ν : Fin 16 ↦ dotProduct ψ ((e8SpinorGen μ ν).mulVec φ), by
    have hneg_gen : ∀ a b : Fin 16, e8SpinorGen b a = -e8SpinorGen a b := fun a b ↦ by
      unfold e8SpinorGen
      ext i j; simp; ring
    change (Matrix.of fun μ ν : Fin 16 ↦ dotProduct ψ ((e8SpinorGen μ ν).mulVec φ))ᵀ =
      -(Matrix.of fun μ ν : Fin 16 ↦ dotProduct ψ ((e8SpinorGen μ ν).mulVec φ))
    ext μ ν
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    rw [hneg_gen μ ν, Matrix.neg_mulVec, dotProduct_neg]⟩

/-- Explicit `E_8` bracket on `𝔰𝔬(16) × ℝ^{128}` (`EG4`). -/
def e8Bracket (x y : E8Carrier) : E8Carrier :=
  (⟨(x.1.1 * y.1.1 - y.1.1 * x.1.1) + (e8SpinorBilin x.2 y.2).1, by
      change ((x.1.1 * y.1.1 - y.1.1 * x.1.1) + (e8SpinorBilin x.2 y.2).1)ᵀ =
        -((x.1.1 * y.1.1 - y.1.1 * x.1.1) + (e8SpinorBilin x.2 y.2).1)
      have hx : x.1.1ᵀ = -x.1.1 := x.1.2
      have hy : y.1.1ᵀ = -y.1.1 := y.1.2
      have hb : (e8SpinorBilin x.2 y.2).1ᵀ = -(e8SpinorBilin x.2 y.2).1 := (e8SpinorBilin x.2 y.2).2
      rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        hx, hy, hb]
      simp only [neg_mul, mul_neg, neg_neg]
      abel⟩,
   e8SpinorAct x.1.1 y.2 - e8SpinorAct y.1.1 x.2)

/-- **EG4 (`e8_128_clifford_so16_comm_and_killing60` — AUDIT §5.3 `E_8` CLIFFORD, `𝔰𝔬(16)`, & `-60` TRACE):**
    1. `Fintype.card (Fin 8 × Fin 16) = 128`, `16 * 15 / 2 + 128 = 248 = CompactSimpleRootType.typeE8.lieDim`;
    2. `(e8SpinorGen μ ν)ᵀ = -e8SpinorGen μ ν` and exact `𝔰𝔬(16)` commutator relation on `ℝ^{128}` for all `μ, ν, ρ, σ : Fin 16`;
    3. For `μ ≠ ν`, `(e8SpinorGen μ ν)^2 = -(1 / 4 : ℝ) • 1` and `Matrix.trace ((e8SpinorGen μ ν)^2) = -32`,
       so `-2 * (16 - 2) + Matrix.trace ((e8SpinorGen μ ν)^2) = -60 = -2 * (CompactSimpleRootType.typeE8.dualCoxeter : ℝ)`
       (`h^∨(E_8) = 30`, `κ_{248} = 1`);
    4. Exact skew-symmetry `e8Bracket x x = 0` and `e8Bracket x y = -e8Bracket y x` on `E8Carrier`. -/
theorem e8_128_clifford_so16_comm_and_killing60 {μ ν : Fin 16} (hμν : μ ≠ ν) :
    Fintype.card (Fin 8 × Fin 16) = 128 ∧
    16 * 15 / 2 + 128 = 248 ∧
    CompactSimpleRootType.typeE8.lieDim = 248 ∧
    (e8SpinorGen μ ν)ᵀ = -e8SpinorGen μ ν ∧
    (∀ a b c d : Fin 16,
      e8SpinorGen a b * e8SpinorGen c d - e8SpinorGen c d * e8SpinorGen a b =
        (if b = c then (1 : ℝ) else 0) • e8SpinorGen a d -
        (if a = c then (1 : ℝ) else 0) • e8SpinorGen b d -
        (if b = d then (1 : ℝ) else 0) • e8SpinorGen a c +
        (if a = d then (1 : ℝ) else 0) • e8SpinorGen b c) ∧
    e8SpinorGen μ ν * e8SpinorGen μ ν = -(1 / 4 : ℝ) • (1 : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ) ∧
    (e8SpinorGen μ ν * e8SpinorGen μ ν).trace = -32 ∧
    (-2 * (16 - 2 : ℝ)) + (e8SpinorGen μ ν * e8SpinorGen μ ν).trace =
      -2 * (CompactSimpleRootType.typeE8.dualCoxeter : ℝ) ∧
    (∀ x y : E8Carrier, e8Bracket x x = 0 ∧ e8Bracket x y = -e8Bracket y x) := by
  have hskew : ∀ a b : Fin 16, (e8SpinorGen a b)ᵀ = -e8SpinorGen a b := fun a b ↦ by
    unfold e8SpinorGen
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
    ext i j; simp; ring
  have hsq : e8SpinorGen μ ν * e8SpinorGen μ ν =
      -(1 / 4 : ℝ) • (1 : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ) := by
    let G := clifford16WeylG
    have hanti1 : G ν * (G μ)ᵀ = -(G μ * (G ν)ᵀ) := by
      have h := (clifford16WeylG_anticomm μ ν).1
      simp only [hμν, ↓reduceIte, zero_smul] at h
      exact eq_neg_of_add_eq_zero_right h
    have hanti2 : (G ν)ᵀ * G μ = -((G μ)ᵀ * G ν) := by
      have h := (clifford16WeylG_anticomm μ ν).2
      simp only [hμν, ↓reduceIte, zero_smul] at h
      exact eq_neg_of_add_eq_zero_right h
    have hμ_unit : G μ * (G μ)ᵀ = 1 := by
      have h := (clifford16WeylG_anticomm μ μ).1
      simp only [↓reduceIte, two_smul] at h
      ext i j; have hij := congr_fun (congr_fun h i) j; simp only [Matrix.add_apply] at hij; linarith
    have hν_unit : G ν * (G ν)ᵀ = 1 := by
      have h := (clifford16WeylG_anticomm ν ν).1
      simp only [↓reduceIte, two_smul] at h
      ext i j; have hij := congr_fun (congr_fun h i) j; simp only [Matrix.add_apply] at hij; linarith
    have hgen : e8SpinorGen μ ν = (1 / 2 : ℝ) • (G μ * (G ν)ᵀ) := by
      unfold e8SpinorGen
      change (1 / 4 : ℝ) • (G μ * (G ν)ᵀ - G ν * (G μ)ᵀ) = (1 / 2 : ℝ) • (G μ * (G ν)ᵀ)
      rw [hanti1]
      ext i j; simp; ring
    have hsq_G : (G μ * (G ν)ᵀ) * (G μ * (G ν)ᵀ) = -(1 : Matrix (Fin 8 × Fin 16) (Fin 8 × Fin 16) ℝ) := by
      calc (G μ * (G ν)ᵀ) * (G μ * (G ν)ᵀ)
          = G μ * ((G ν)ᵀ * G μ) * (G ν)ᵀ := by simp only [Matrix.mul_assoc]
        _ = G μ * (-((G μ)ᵀ * G ν)) * (G ν)ᵀ := by rw [hanti2]
        _ = -((G μ * (G μ)ᵀ) * (G ν * (G ν)ᵀ)) := by
            simp only [mul_neg, neg_mul, Matrix.mul_assoc]
        _ = -1 := by rw [hμ_unit, hν_unit, one_mul]
    rw [hgen, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq_G]
    ext i j; simp; norm_num
  have hcard128 : Fintype.card (Fin 8 × Fin 16) = 128 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have htr : (e8SpinorGen μ ν * e8SpinorGen μ ν).trace = -32 := by
    rw [hsq, Matrix.trace_smul, Matrix.trace_one, hcard128]
    norm_num
  refine ⟨hcard128, by decide, by decide, hskew μ ν, ?_, hsq, htr, ?_, ?_⟩
  · intro a b c d
    let G := clifford16WeylG
    let dlt : Fin 16 → Fin 16 → ℝ := fun x y ↦ if x = y then 1 else 0
    have hd2 : ∀ x y : Fin 16, (if x = y then (2 : ℝ) else 0) = 2 * dlt x y := fun x y ↦ by
      dsimp [dlt]; split_ifs <;> norm_num
    have h1 := clifford16_four_swap a b c d
    have h2 := clifford16_four_swap b a c d
    have h3 := clifford16_four_swap a b d c
    have h4 := clifford16_four_swap b a d c
    have hsym_ad : G d * (G a)ᵀ = (2 * dlt a d) • 1 - G a * (G d)ᵀ := by
      have h := (clifford16WeylG_anticomm a d).1
      rw [hd2] at h
      exact eq_sub_of_add_eq (by rwa [add_comm] at h)
    have hsym_bd : G d * (G b)ᵀ = (2 * dlt b d) • 1 - G b * (G d)ᵀ := by
      have h := (clifford16WeylG_anticomm b d).1
      rw [hd2] at h
      exact eq_sub_of_add_eq (by rwa [add_comm] at h)
    have hsym_ac : G c * (G a)ᵀ = (2 * dlt a c) • 1 - G a * (G c)ᵀ := by
      have h := (clifford16WeylG_anticomm a c).1
      rw [hd2] at h
      exact eq_sub_of_add_eq (by rwa [add_comm] at h)
    have hsym_bc : G c * (G b)ᵀ = (2 * dlt b c) • 1 - G b * (G c)ᵀ := by
      have h := (clifford16WeylG_anticomm b c).1
      rw [hd2] at h
      exact eq_sub_of_add_eq (by rwa [add_comm] at h)
    simp only [hd2] at h1 h2 h3 h4
    unfold e8SpinorGen
    change (1 / 4 : ℝ) • (G a * (G b)ᵀ - G b * (G a)ᵀ) *
        ((1 / 4 : ℝ) • (G c * (G d)ᵀ - G d * (G c)ᵀ)) -
      (1 / 4 : ℝ) • (G c * (G d)ᵀ - G d * (G c)ᵀ) *
        ((1 / 4 : ℝ) • (G a * (G b)ᵀ - G b * (G a)ᵀ)) =
      (dlt b c) • ((1 / 4 : ℝ) • (G a * (G d)ᵀ - G d * (G a)ᵀ)) -
      (dlt a c) • ((1 / 4 : ℝ) • (G b * (G d)ᵀ - G d * (G b)ᵀ)) -
      (dlt b d) • ((1 / 4 : ℝ) • (G a * (G c)ᵀ - G c * (G a)ᵀ)) +
      (dlt a d) • ((1 / 4 : ℝ) • (G b * (G c)ᵀ - G c * (G b)ᵀ))
    have hlhs :
        (1 / 4 : ℝ) • (G a * (G b)ᵀ - G b * (G a)ᵀ) *
          ((1 / 4 : ℝ) • (G c * (G d)ᵀ - G d * (G c)ᵀ)) -
        (1 / 4 : ℝ) • (G c * (G d)ᵀ - G d * (G c)ᵀ) *
          ((1 / 4 : ℝ) • (G a * (G b)ᵀ - G b * (G a)ᵀ)) =
        (1 / 16 : ℝ) • (
          ((G a * (G b)ᵀ) * (G c * (G d)ᵀ) - (G c * (G d)ᵀ) * (G a * (G b)ᵀ)) -
          ((G b * (G a)ᵀ) * (G c * (G d)ᵀ) - (G c * (G d)ᵀ) * (G b * (G a)ᵀ)) -
          ((G a * (G b)ᵀ) * (G d * (G c)ᵀ) - (G d * (G c)ᵀ) * (G a * (G b)ᵀ)) +
          ((G b * (G a)ᵀ) * (G d * (G c)ᵀ) - (G d * (G c)ᵀ) * (G b * (G a)ᵀ))) := by
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_sub, sub_mul]
      module
    rw [hlhs, h1, h2, h3, h4, hsym_ad, hsym_bd, hsym_ac, hsym_bc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  · rw [htr]
    have h30 : CompactSimpleRootType.typeE8.dualCoxeter = 30 := by decide
    rw [h30]; norm_num
  · have hbilin_skew : ∀ ψ φ : (Fin 8 × Fin 16) → ℝ,
        (e8SpinorBilin ψ φ).1 = -(e8SpinorBilin φ ψ).1 := fun ψ φ ↦ by
      ext a b
      simp only [e8SpinorBilin, Matrix.of_apply, Matrix.neg_apply]
      have h2 : dotProduct ψ ((e8SpinorGen a b).mulVec φ) =
          dotProduct φ ((e8SpinorGen a b)ᵀ.mulVec ψ) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.mulVec_transpose]
      rw [h2, hskew a b, Matrix.neg_mulVec, dotProduct_neg]
    intro x y
    constructor
    · apply Prod.ext
      · apply Subtype.ext
        ext a b
        have hb0 : (e8SpinorBilin x.2 x.2).1 a b = 0 := by
          have hs := congr_fun (congr_fun (hbilin_skew x.2 x.2) a) b
          simp only [Matrix.neg_apply] at hs
          linarith
        simp [e8Bracket, hb0]
      · ext k; simp [e8Bracket]
    · apply Prod.ext
      · apply Subtype.ext
        ext a b
        have hbs := congr_fun (congr_fun (hbilin_skew x.2 y.2) a) b
        simp only [e8Bracket, Prod.fst_neg, Submodule.coe_neg,
          Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hbs ⊢
        linarith
      · ext k; simp [e8Bracket]

end

end Aperanton.ExceptionalAndSpinMatrixGroups4D

#print axioms Aperanton.ExceptionalAndSpinMatrixGroups4D.casimir_glueball_scaling_and_spin8_center_traces
#print axioms Aperanton.ExceptionalAndSpinMatrixGroups4D.freudenthal_isometric_cubic_and_e6_f4_closure
#print axioms Aperanton.ExceptionalAndSpinMatrixGroups4D.adams_e7_56dim_block_and_center_closure
#print axioms Aperanton.ExceptionalAndSpinMatrixGroups4D.clifford16WeylG_anticomm
#print axioms Aperanton.ExceptionalAndSpinMatrixGroups4D.e8_128_clifford_so16_comm_and_killing60
