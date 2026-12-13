/-
  Aperanton/CliffordOverlapIndex4D.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Pillar IV.1:
    1. Explicit `8 × 8` Integer Realization of 4D Euclidean Clifford Algebra `Cl(4)` (`Tr(Γ_5) = 0`);
    2. Exact `16`-Doubler Brillouin Census vs Wilson Mass Lifting (`4 r^2` floor, sum `320`);
    3. Neuberger Overlap Ginsparg–Wilson Ring & Scaled Matrix Index Identity
       (`Matrix.trace (G5 + G5Hat) = 2 * Matrix.trace G5 - a * Matrix.trace (G5 * D_ov)`,
        fixing `Smoking Gun #3` / `w67 F1`), Concrete `Q_top = 1` `8 × 8` Instanton Witness,
       and Padé `(1,1)` Zolotarev Sign Cubic Error + Massive Two-Flavor Positivity.

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.TempleKatoFeynmanHellmann4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Aperanton.CliffordOverlapIndex4D

noncomputable section
/-- Real `4 × 4` left-quaternion multiplication matrices `L_0 = I, L_1, L_2, L_3` over `ℤ`. -/
def quatLeft4 (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j ↦
    if μ = 0 then
      if i = j then 1 else 0
    else if μ = 1 then
      if i = 0 ∧ j = 1 then -1
      else if i = 1 ∧ j = 0 then 1
      else if i = 2 ∧ j = 3 then -1
      else if i = 3 ∧ j = 2 then 1
      else 0
    else if μ = 2 then
      if i = 0 ∧ j = 2 then -1
      else if i = 1 ∧ j = 3 then 1
      else if i = 2 ∧ j = 0 then 1
      else if i = 3 ∧ j = 1 then -1
      else 0
    else
      if i = 0 ∧ j = 3 then -1
      else if i = 1 ∧ j = 2 then -1
      else if i = 2 ∧ j = 1 then 1
      else if i = 3 ∧ j = 0 then 1
      else 0

/-- Symmetric `8 × 8` integer Euclidean Dirac matrices `Γ_μ = [[0, L_μᵀ], [L_μ, 0]]`. -/
def cl4Gamma (μ : Fin 4) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun a b ↦
    if ha : a.val < 4 then
      if hb : b.val < 4 then 0
      else quatLeft4 μ ⟨b.val - 4, by omega⟩ ⟨a.val, ha⟩
    else
      if hb : b.val < 4 then quatLeft4 μ ⟨a.val - 4, by omega⟩ ⟨b.val, hb⟩
      else 0

/-- Chiral grading matrix `Γ_5 = diag(+1,+1,+1,+1,-1,-1,-1,-1)` over `ℤ`. -/
def cl4Gamma5 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun a b ↦
    if a = b then (if a.val < 4 then 1 else -1) else 0

/-- **Euclidean `Cl(4)` Clifford & Chiral Algebra (`cl4Gamma_clifford_and_chiral`):**
    1. Every `Γ_μ` is symmetric (`Γ_μᵀ = Γ_μ`);
    2. `{Γ_μ, Γ_ν} = 2 δ_{μν} I_8` across all `16` pairs `(μ, ν)`;
    3. `Γ_0 Γ_1 Γ_2 Γ_3 = Γ_5`, `Γ_5ᵀ = Γ_5`, `Γ_5^2 = I_8`, `{Γ_5, Γ_μ} = 0`, and `Tr(Γ_5) = 0`. -/
theorem cl4Gamma_clifford_and_chiral :
    (∀ μ : Fin 4, Matrix.transpose (cl4Gamma μ) = cl4Gamma μ) ∧
    (∀ μ ν : Fin 4,
      cl4Gamma μ * cl4Gamma ν + cl4Gamma ν * cl4Gamma μ =
        if μ = ν then (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) else 0) ∧
    (cl4Gamma 0 * cl4Gamma 1 * cl4Gamma 2 * cl4Gamma 3 = cl4Gamma5) ∧
    (Matrix.transpose cl4Gamma5 = cl4Gamma5 ∧ cl4Gamma5 * cl4Gamma5 = 1) ∧
    (∀ μ : Fin 4, cl4Gamma5 * cl4Gamma μ + cl4Gamma μ * cl4Gamma5 = 0) ∧
    Matrix.trace cl4Gamma5 = 0 := by
  decide

/-- Number of `π`-components in a Brillouin-zone corner `c : Fin 4 → Bool`. -/
def bzPiCount (c : Fin 4 → Bool) : ℕ :=
  (Finset.univ.filter fun μ : Fin 4 ↦ c μ).card

/-- Naive massless lattice Dirac squared symbol at a corner `c ∈ {0, π}^4` (in integer units). -/
def naiveCornerSq (_c : Fin 4 → Bool) : ℕ := 0

/-- Integer Wilson squared symbol `(2 * #π)^2` at `r = 1` on a corner `c ∈ {0, π}^4`. -/
def wilsonCornerSqInt (c : Fin 4 → Bool) : ℕ :=
  (2 * bzPiCount c) ^ 2

/-- Exact `16`-doubler census vs `r = 1` Wilson corner lifting sum `320`. -/
theorem bz_corner_doubler_and_wilson_census :
    (Finset.univ.filter fun c : Fin 4 → Bool ↦ naiveCornerSq c = 0).card = 16 ∧
    (Finset.univ.filter fun c : Fin 4 → Bool ↦ wilsonCornerSqInt c = 0).card = 1 ∧
    (∑ c : Fin 4 → Bool, wilsonCornerSqInt c) = 320 := by
  decide

/-- Real Brillouin-zone corner momentum `p_μ ∈ {0, π}` associated to `c : Fin 4 → Bool`. -/
def bzCornerMom (c : Fin 4 → Bool) : Fin 4 → ℝ :=
  fun μ ↦ if c μ then Real.pi else 0

/-- Real Wilson massless Dirac squared symbol `∑ sin^2(p_μ) + (r ∑ (1 - cos p_μ))^2`. -/
def wilsonDiracSymbolSq (r : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (∑ μ : Fin 4, Real.sin (p μ) ^ 2) + (r * ∑ μ : Fin 4, (1 - Real.cos (p μ))) ^ 2

/-- **Real Brillouin-Zone Doublers & Wilson Lifting (`wilson_lifts_all_fifteen_doublers`):**
    At every corner `c ∈ {0, π}^4`:
    1. Naive kinetic weight `∑ sin^2(p_μ) = 0` on all `16` corners;
    2. `wilsonDiracSymbolSq r (bzCornerMom c) = (2 * r * bzPiCount c)^2`;
    3. Whenever `r > 0` and `c ≠ fun _ ↦ false`, `4 * r^2 ≤ wilsonDiracSymbolSq r (bzCornerMom c)`. -/
theorem wilson_lifts_all_fifteen_doublers (r : ℝ) (c : Fin 4 → Bool) :
    (∑ μ : Fin 4, Real.sin (bzCornerMom c μ) ^ 2 = 0) ∧
    wilsonDiracSymbolSq r (bzCornerMom c) = (2 * r * (bzPiCount c : ℝ)) ^ 2 ∧
    (0 < r → (∃ μ : Fin 4, c μ = true) → 4 * r ^ 2 ≤ wilsonDiracSymbolSq r (bzCornerMom c)) := by
  have hsin : ∀ μ : Fin 4, Real.sin (bzCornerMom c μ) ^ 2 = 0 := by
    intro μ
    unfold bzCornerMom
    cases c μ <;> simp [Real.sin_zero, Real.sin_pi]
  have hsin_sum : ∑ μ : Fin 4, Real.sin (bzCornerMom c μ) ^ 2 = 0 :=
    Finset.sum_eq_zero fun μ _ ↦ hsin μ
  have hcos : ∀ μ : Fin 4, 1 - Real.cos (bzCornerMom c μ) = if c μ then (2 : ℝ) else 0 := by
    intro μ
    unfold bzCornerMom
    cases c μ
    · simp [Real.cos_zero]
    · simp [Real.cos_pi]; norm_num
  have hcos_sum : (∑ μ : Fin 4, (1 - Real.cos (bzCornerMom c μ))) = 2 * (bzPiCount c : ℝ) := by
    simp_rw [hcos]
    unfold bzPiCount
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsym : wilsonDiracSymbolSq r (bzCornerMom c) = (2 * r * (bzPiCount c : ℝ)) ^ 2 := by
    unfold wilsonDiracSymbolSq
    rw [hsin_sum, hcos_sum, zero_add]
    ring
  refine ⟨hsin_sum, hsym, fun hr hex ↦ ?_⟩
  rcases hex with ⟨μ₀, hμ₀⟩
  have hcnt_pos : 1 ≤ bzPiCount c := by
    unfold bzPiCount
    exact Finset.card_pos.mpr ⟨μ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ μ₀, hμ₀⟩⟩
  have hcnt_real : (1 : ℝ) ≤ (bzPiCount c : ℝ) := by exact_mod_cast hcnt_pos
  rw [hsym]
  have h2r : 2 * r ≤ 2 * r * (bzPiCount c : ℝ) := by nlinarith
  nlinarith

/-- **Non-Commutative Ring Neuberger Overlap Identities (`neuberger_overlap_ring_identities`):**
    In ANY unital ring `R`, if `g5 * g5 = 1` and `V * V = 1`, then for
    `D := 1 + g5 * V` and `g5Hat := g5 * (1 - D)`:
    1. Exact Ginsparg–Wilson identity `D * g5 + g5 * D = D * g5 * D`;
    2. `g5Hat = -V` and `g5Hat * g5Hat = 1`;
    3. Exact Lüscher chiral symmetry `D * g5Hat + g5 * D = 0`. -/
theorem neuberger_overlap_ring_identities {R : Type*} [Ring R] (g5 V : R)
    (hg5 : g5 * g5 = 1) (hV : V * V = 1) :
    let D : R := 1 + g5 * V;
    let g5Hat : R := g5 * (1 - D);
    D * g5 + g5 * D = D * g5 * D ∧
    g5Hat = -V ∧
    g5Hat * g5Hat = 1 ∧
    D * g5Hat + g5 * D = 0 := by
  intro D g5Hat
  have hg5V : g5 * (g5 * V) = V := by rw [← mul_assoc, hg5, one_mul]
  have hhat : g5Hat = -V := by
    dsimp only [g5Hat, D]
    have h1 : (1 : R) - (1 + g5 * V) = -(g5 * V) := by abel
    rw [h1, mul_neg, hg5V]
  have hhat_sq : g5Hat * g5Hat = 1 := by
    rw [hhat, neg_mul_neg, hV]
  have hgw : D * g5 + g5 * D = D * g5 * D := by
    dsimp only [D]
    have hlhs : (1 + g5 * V) * g5 + g5 * (1 + g5 * V) = g5 + g5 * V * g5 + (g5 + V) := by
      rw [add_mul, one_mul, mul_add, mul_one, hg5V]
    have hrhs : (1 + g5 * V) * g5 * (1 + g5 * V) = g5 + g5 * V * g5 + (g5 + V) := by
      rw [add_mul, one_mul, add_mul, mul_add, mul_one, mul_add, mul_one]
      have hterm1 : g5 * (g5 * V) = V := hg5V
      have hterm2 : g5 * V * g5 * (g5 * V) = g5 := by
        calc g5 * V * g5 * (g5 * V)
            = g5 * V * (g5 * (g5 * V)) := by rw [mul_assoc]
          _ = g5 * (V * V) := by rw [hg5V, mul_assoc]
          _ = g5 := by rw [hV, mul_one]
      rw [hterm1, hterm2]
      abel
    rw [hlhs, hrhs]
  have hluscher : D * g5Hat + g5 * D = 0 := by
    rw [hhat]
    dsimp only [D]
    rw [mul_neg, add_mul, one_mul, mul_assoc, hV, mul_one, mul_add, mul_one, hg5V]
    abel
  exact ⟨hgw, hhat, hhat_sq, hluscher⟩

/-- **Scaled Matrix Overlap Ginsparg–Wilson & Atiyah–Singer Lattice Index
    (`overlap_scaled_gw_and_index`):**
    For `a ≠ 0` and `n × n` real matrices `G5, V` with `G5 * G5 = 1` and `V * V = 1`, let
    `D_ov := (1 / a) • (1 + G5 * V)` and `G5Hat := G5 * (1 - a • D_ov)`. Then:
    1. `D_ov * G5 + G5 * D_ov = a • (D_ov * G5 * D_ov)`;
    2. `G5Hat = -V`, `G5Hat * G5Hat = 1`, and `D_ov * G5Hat + G5 * D_ov = 0`;
    3. Exact chiral index trace relation `Matrix.trace (G5 + G5Hat) = 2 * Matrix.trace G5 - a * Matrix.trace (G5 * D_ov)`
       (so `Matrix.trace G5 = 0 → Matrix.trace (G5 + G5Hat) = -a * Matrix.trace (G5 * D_ov)`). -/
theorem overlap_scaled_gw_and_index {n : Type*} [Fintype n] [DecidableEq n]
    (a : ℝ) (ha : a ≠ 0) (G5 V : Matrix n n ℝ)
    (hG5 : G5 * G5 = 1) (hV : V * V = 1) :
    let D_ov : Matrix n n ℝ := (1 / a) • (1 + G5 * V);
    let G5Hat : Matrix n n ℝ := G5 * (1 - a • D_ov);
    D_ov * G5 + G5 * D_ov = a • (D_ov * G5 * D_ov) ∧
    G5Hat = -V ∧
    G5Hat * G5Hat = 1 ∧
    D_ov * G5Hat + G5 * D_ov = 0 ∧
    (Matrix.trace (G5 + G5Hat) = 2 * Matrix.trace G5 - a * Matrix.trace (G5 * D_ov) ∧
      (Matrix.trace G5 = 0 → Matrix.trace (G5 + G5Hat) = -a * Matrix.trace (G5 * D_ov))) := by
  intro D_ov G5Hat
  obtain ⟨hgw, hhat0, hhat_sq0, hlus0⟩ := neuberger_overlap_ring_identities G5 V hG5 hV
  set D : Matrix n n ℝ := 1 + G5 * V
  have haD : a • D_ov = D := by
    dsimp only [D_ov, D]
    rw [smul_smul]
    have ha1 : a * (1 / a) = 1 := by field_simp [ha]
    rw [ha1, one_smul]
  have hG5Hat_eq : G5Hat = G5 * (1 - D) := by
    dsimp only [G5Hat]
    rw [haD]
  have hgw_sc : D_ov * G5 + G5 * D_ov = a • (D_ov * G5 * D_ov) := by
    dsimp only [D_ov]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hgw]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    congr 1
    field_simp [ha]
  have hlus_sc : D_ov * G5Hat + G5 * D_ov = 0 := by
    rw [hG5Hat_eq]
    dsimp only [D_ov]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
    have hz : D * (G5 * (1 - D)) + G5 * D = 0 := hlus0
    rw [hz, smul_zero]
  have htr_gen : Matrix.trace (G5 + G5Hat) = 2 * Matrix.trace G5 - a * Matrix.trace (G5 * D_ov) := by
    have hhat_exp : G5Hat = G5 - a • (G5 * D_ov) := by
      dsimp only [G5Hat]
      rw [mul_sub, mul_one, mul_smul_comm]
    rw [hhat_exp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  exact ⟨hgw_sc, hG5Hat_eq.trans hhat0, hG5Hat_eq ▸ hhat_sq0, hlus_sc,
    ⟨htr_gen, fun h0 ↦ by rw [htr_gen, h0]; ring⟩⟩

/-- Concrete `8 × 8` `Q_top = 1` instanton sign involution `V_inst = diag(-1,-1,-1,+1,-1,-1,+1,+1)`. -/
def instantonSignV8 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun i j ↦
    if i = j then
      if i = 3 ∨ i = 6 ∨ i = 7 then 1 else -1
    else 0

/-- Concrete `8 × 8` integer overlap operator `D = 1 + Γ_5 V_inst` with topological index `Q_top = 1`. -/
def overlapInstanton8 : Matrix (Fin 8) (Fin 8) ℤ :=
  1 + cl4Gamma5 * instantonSignV8

/-- **Concrete `Q_top = 1` Lattice Atiyah–Singer Index Witness (`overlapInstanton8_index_one`):**
    `instantonSignV8^2 = I_8`, `overlapInstanton8` satisfies exact Ginsparg–Wilson, and
    `- Tr(Γ_5 * overlapInstanton8) = 2 * 1 = 2`. -/
theorem overlapInstanton8_index_one :
    instantonSignV8 * instantonSignV8 = 1 ∧
    overlapInstanton8 * cl4Gamma5 + cl4Gamma5 * overlapInstanton8 =
      overlapInstanton8 * cl4Gamma5 * overlapInstanton8 ∧
    - Matrix.trace (cl4Gamma5 * overlapInstanton8) = 2 := by
  decide

/-- **Padé `(1,1)` Zolotarev Sign Approximation & Massive Two-Flavor Overlap Positivity
    (`zolotarev_pade11_and_two_flavor_positivity`):**
    1. For every `x : ℝ`, `1 + 3 * x^2 > 0` and
       `1 - x * (3 + x^2) / (1 + 3 * x^2) = (1 - x)^3 / (1 + 3 * x^2)`;
    2. At `x = 2`, `x * (3 + x^2) / (1 + 3 * x^2) = 14 / 13` (`|1 - s_1(2)| = 1 / 13`);
    3. For every complex overlap eigenvalue `λ = λ_re + i λ_im` and bare quark mass `m_q ≠ 0`,
        the two-flavor squared factor `λ_re^2 + λ_im^2 + m_q^2 ≥ m_q^2 > 0`. -/
theorem zolotarev_pade11_and_two_flavor_positivity (x lam_re lam_im m_q : ℝ) (hm : m_q ≠ 0) :
    0 < 1 + 3 * x ^ 2 ∧
    1 - x * (3 + x ^ 2) / (1 + 3 * x ^ 2) = (1 - x) ^ 3 / (1 + 3 * x ^ 2) ∧
    (2 : ℝ) * (3 + 2 ^ 2) / (1 + 3 * (2 : ℝ) ^ 2) = 14 / 13 ∧
    (0 < m_q ^ 2 ∧ m_q ^ 2 ≤ lam_re ^ 2 + lam_im ^ 2 + m_q ^ 2) := by
  have hden : 0 < 1 + 3 * x ^ 2 := by positivity
  refine ⟨hden, ?_, by norm_num, ⟨sq_pos_of_ne_zero hm, by nlinarith [sq_nonneg lam_re, sq_nonneg lam_im]⟩⟩
  field_simp [hden.ne']
  ring


/-- Explicit lattice chiral overlap index `n_+ - n_- = (1 / 2) * Tr(Γ_5 + Γ̂_5)`. -/
def overlapChiralIndex {n : Type*} [Fintype n] [DecidableEq n]
    (a : ℝ) (G5 D_ov : Matrix n n ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (G5 + G5 * (1 - a • D_ov))

/-- **Repaired General `a`-Scaled Overlap Index Identity (`overlapChiralIndex_eq_trace_sub`):**
    `2 * overlapChiralIndex a G5 D_ov = 2 * Matrix.trace G5 - a * Matrix.trace (G5 * D_ov)`
    (retaining `2 * Matrix.trace G5` on arbitrary finite spaces before specializing to `Tr(Γ_5) = 0`). -/
theorem overlapChiralIndex_eq_trace_sub {n : Type*} [Fintype n] [DecidableEq n]
    (a : ℝ) (G5 D_ov : Matrix n n ℝ) :
    2 * overlapChiralIndex a G5 D_ov =
      2 * Matrix.trace G5 - a * Matrix.trace (G5 * D_ov) := by
  unfold overlapChiralIndex
  have h1 : G5 * (1 - a • D_ov) = G5 - a • (G5 * D_ov) := by
    rw [mul_sub, mul_one, mul_smul_comm]
  rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

end

end Aperanton.CliffordOverlapIndex4D
