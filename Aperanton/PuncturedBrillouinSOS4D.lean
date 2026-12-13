/-
  Aperanton/PuncturedBrillouinSOS4D.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Pillar II.1:
    Analytic Continuum Brillouin-Zone Fluctuation Coercivity (`kappaFluct4 = 6 - 2 * √7`),
    Categorical `MSCoch` Schur-Complement & Frozen-Shell Unification, and Direct Type-Coupled
    Weld to `Aperanton.ClaimZ.walshW` (fixing Audit Flaw `w45 F2`).

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.ClaimZFullZoneSecular

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

namespace Aperanton.PuncturedBrillouinSOS4D

noncomputable section
/-! ## Section 1. Exact Sum-of-Squares on the 7-Vertex Punctured 3-Cube `Q_3 \ {0}` -/

/-- The 7 nonzero vertices `(a1, a2, a3, b1, b2, b3, c)` of `Q_3 = {0,1}^3 \ {(0,0,0)}`:
    `a1, a2, a3` at Hamming shell `h = 1`;
    `b1, b2, b3` opposite `a1, a2, a3` at Hamming shell `h = 2` (`a_i` adjacent to `b_j` iff `i ≠ j`);
    `c` at Hamming shell `h = 3` (adjacent to `b1, b2, b3`), with `u(0,0,0) = 0`. -/
structure PuncturedCube7 where
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  b1 : ℝ
  b2 : ℝ
  b3 : ℝ
  c : ℝ

/-- Squared `ℓ^2` norm on `Q_3 \ {0}`. -/
def PuncturedCube7.normSq (u : PuncturedCube7) : ℝ :=
  u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2 + u.b1 ^ 2 + u.b2 ^ 2 + u.b3 ^ 2 + u.c ^ 2

/-- Periodic `Z_2^3` doubled edge-difference energy `E_{Q_3}(u)` from `Gate 7` Arm 3
    (`macro_fiber_strain_witness.c` lines 535–596, with `u(0,0,0) = 0`). -/
def PuncturedCube7.energy (u : PuncturedCube7) : ℝ :=
  2 * (u.a1 ^ 2 + u.a2 ^ 2 + u.a3 ^ 2 +
    (u.a1 - u.b2) ^ 2 + (u.a1 - u.b3) ^ 2 +
    (u.a2 - u.b1) ^ 2 + (u.a2 - u.b3) ^ 2 +
    (u.a3 - u.b1) ^ 2 + (u.a3 - u.b2) ^ 2 +
    (u.b1 - u.c) ^ 2 + (u.b2 - u.c) ^ 2 + (u.b3 - u.c) ^ 2)

/-- Sharp punctured-cube fluctuation constant `κ_fluct^{(4)} = 6 - 2 * √7`. -/
def kappaFluct4 : ℝ := 6 - 2 * Real.sqrt 7

/-- **Strict Rational Floor `7/10 < 6 - 2√7 < 8/10` (`kappaFluct4_strict_rational_bounds`):**
    Certifies `7 / 10 < 6 - 2√7 < 8 / 10` and `(kappaFluct4)^2 - 12 * kappaFluct4 + 8 = 0`. -/
theorem kappaFluct4_strict_rational_bounds :
    (7 / 10 : ℝ) < kappaFluct4 ∧
    kappaFluct4 < (8 / 10 : ℝ) ∧
    kappaFluct4 ^ 2 - 12 * kappaFluct4 + 8 = 0 := by
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hlo : 2 * Real.sqrt 7 < (53 / 10 : ℝ) := by
    nlinarith [hs7_sq, hs7_pos]
  have hhi : (52 / 10 : ℝ) < 2 * Real.sqrt 7 := by
    nlinarith [hs7_sq, hs7_pos]
  refine ⟨?_, ?_, ?_⟩
  · unfold kappaFluct4; linarith
  · unfold kappaFluct4; linarith
  · unfold kappaFluct4
    nlinarith [hs7_sq]

/-- **Exact Sum-of-Squares Decomposition on `Q_3 \ {0}` (`punctured_cube_q3_exact_sos`):**
    Proves analytically for EVERY `u : PuncturedCube7` (zero grid sampling) that
    `u.energy - (6 - 2√7) * u.normSq ≥ 0` via an explicit symmetric + transverse SOS identity,
    and hence `u.energy ≥ (7 / 10) * u.normSq`. -/
theorem punctured_cube_q3_exact_sos (u : PuncturedCube7) :
    kappaFluct4 * u.normSq ≤ u.energy ∧
    (7 / 10 : ℝ) * u.normSq ≤ u.energy := by
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  set s7 : ℝ := Real.sqrt 7
  set A : ℝ := (u.a1 + u.a2 + u.a3) / 3
  set B : ℝ := (u.b1 + u.b2 + u.b3) / 3
  set da1 : ℝ := u.a1 - A
  set da2 : ℝ := u.a2 - A
  set da3 : ℝ := u.a3 - A
  set db1 : ℝ := u.b1 - B
  set db2 : ℝ := u.b2 - B
  set db3 : ℝ := u.b3 - B
  have h_ident : s7 * (u.energy - (6 - 2 * s7) * u.normSq) =
      6 * (s7 * A - 2 * B) ^ 2 +
      2 * (s7 * u.c - 3 * B) ^ 2 +
      2 * s7 * ((da1 + db1) ^ 2 + (da2 + db2) ^ 2 + (da3 + db3) ^ 2) +
      (2 * s7 ^ 2 - 2 * s7) * (da1 ^ 2 + da2 ^ 2 + da3 ^ 2 + db1 ^ 2 + db2 ^ 2 + db3 ^ 2) := by
    unfold PuncturedCube7.energy PuncturedCube7.normSq
    have hB2 : 6 * s7 ^ 2 * B ^ 2 = 42 * B ^ 2 := by nlinarith [hs7_sq]
    dsimp only [A, B, da1, da2, da3, db1, db2, db3] at hB2 ⊢
    linear_combination hB2
  have hs7_gt1 : 1 < s7 := by nlinarith [hs7_sq, hs7_pos]
  have hcoef_pos : 0 ≤ 2 * s7 ^ 2 - 2 * s7 := by nlinarith [hs7_sq, hs7_gt1]
  have hterm1 : 0 ≤ 6 * (s7 * A - 2 * B) ^ 2 + 2 * (s7 * u.c - 3 * B) ^ 2 := by positivity
  have hterm2 : 0 ≤ 2 * s7 * ((da1 + db1) ^ 2 + (da2 + db2) ^ 2 + (da3 + db3) ^ 2) := by positivity
  have hterm3 : 0 ≤ (2 * s7 ^ 2 - 2 * s7) *
      (da1 ^ 2 + da2 ^ 2 + da3 ^ 2 + db1 ^ 2 + db2 ^ 2 + db3 ^ 2) :=
    mul_nonneg hcoef_pos (by positivity)
  have hrhs_nn : 0 ≤ s7 * (u.energy - (6 - 2 * s7) * u.normSq) := by
    rw [h_ident]
    linarith [hterm1, hterm2, hterm3]
  have hmain : kappaFluct4 * u.normSq ≤ u.energy := by
    unfold kappaFluct4
    have hdiff_nn : 0 ≤ u.energy - (6 - 2 * s7) * u.normSq :=
      nonneg_of_mul_nonneg_right hrhs_nn hs7_pos
    linarith
  have hnorm_nn : 0 ≤ u.normSq := by
    unfold PuncturedCube7.normSq; positivity
  have hrat := kappaFluct4_strict_rational_bounds.1
  exact ⟨hmain, by nlinarith⟩

/-- **Sharp Attainment on the Punctured Cube (`punctured_cube_q3_sharp_attained`):**
    The shell profile `u_star = (2, 2, 2, √7, √7, √7, 3)` is nonzero and achieves exact equality
    `u_star.energy = (6 - 2√7) * u_star.normSq`. -/
theorem punctured_cube_q3_sharp_attained :
    let u_star : PuncturedCube7 :=
      ⟨2, 2, 2, Real.sqrt 7, Real.sqrt 7, Real.sqrt 7, 3⟩
    0 < u_star.normSq ∧ u_star.energy = kappaFluct4 * u_star.normSq := by
  intro u_star
  have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · dsimp [u_star, PuncturedCube7.normSq]
    positivity
  · dsimp [u_star, PuncturedCube7.energy, PuncturedCube7.normSq, kappaFluct4]
    nlinarith [hs7_sq]

/-! ## Section 2. Continuum Brillouin-Zone Walsh-Subband & Wire Coercivity -/

/-- Fine Walsh-Fourier sub-band symbol `w(ε, q) = ∑_μ 4 s_μ(ε, q)^2` on `[−π, π]^d`,
    where `s_μ(false, q) = sin(q_μ / 4)` and `s_μ(true, q) = cos(q_μ / 4)`. -/
def walshSubbandSymbol {d : ℕ} (ε : Fin d → Bool) (q : Fin d → ℝ) : ℝ :=
  ∑ μ : Fin d,
    if ε μ then 4 * Real.cos (q μ / 4) ^ 2 else 4 * Real.sin (q μ / 4) ^ 2

/-- **Uniform Optical Sub-Band Gap `≥ 2` Over the Entire Continuum Brillouin Zone
    (`optical_subband_uniform_gap_ge_two`):**
    For EVERY `d ≥ 1`, EVERY nonzero optical sub-band `ε ≠ 0` (`∃ μ₀, ε μ₀ = true`),
    and UNCOUNTABLY EVERY momentum `q ∈ [−π, π]^d`, `walshSubbandSymbol ε q ≥ 2 > 6 - 2√7 > 7/10`. -/
theorem optical_subband_uniform_gap_ge_two {d : ℕ} (ε : Fin d → Bool)
    (h_opt : ∃ μ₀ : Fin d, ε μ₀ = true) (q : Fin d → ℝ)
    (hq : ∀ μ : Fin d, q μ ∈ Set.Icc (-Real.pi) Real.pi) :
    2 ≤ walshSubbandSymbol ε q ∧ kappaFluct4 < walshSubbandSymbol ε q := by
  obtain ⟨μ₀, hμ₀⟩ := h_opt
  have hq0 := hq μ₀
  have hhalf_lo : -(Real.pi / 2) ≤ q μ₀ / 2 := by linarith [hq0.1]
  have hhalf_hi : q μ₀ / 2 ≤ Real.pi / 2 := by linarith [hq0.2]
  have hcos_half_nn : 0 ≤ Real.cos (q μ₀ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨hhalf_lo, hhalf_hi⟩
  have hdouble : 4 * Real.cos (q μ₀ / 4) ^ 2 = 2 * (1 + Real.cos (q μ₀ / 2)) := by
    have hc : Real.cos (q μ₀ / 2) = 2 * Real.cos (q μ₀ / 4) ^ 2 - 1 := by
      have harg : q μ₀ / 2 = 2 * (q μ₀ / 4) := by ring
      rw [harg, Real.cos_two_mul]
    linarith
  have hterm_ge2 : 2 ≤ (if ε μ₀ then 4 * Real.cos (q μ₀ / 4) ^ 2 else 4 * Real.sin (q μ₀ / 4) ^ 2) := by
    rw [hμ₀]
    simp only [↓reduceIte]
    linarith [hdouble, hcos_half_nn]
  have hall_nn : ∀ μ : Fin d,
      0 ≤ (if ε μ then 4 * Real.cos (q μ / 4) ^ 2 else 4 * Real.sin (q μ / 4) ^ 2) := by
    intro μ
    cases ε μ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
  have hsum_ge : (if ε μ₀ then 4 * Real.cos (q μ₀ / 4) ^ 2 else 4 * Real.sin (q μ₀ / 4) ^ 2) ≤
      walshSubbandSymbol ε q := by
    unfold walshSubbandSymbol
    exact Finset.single_le_sum (fun μ _ ↦ hall_nn μ) (Finset.mem_univ μ₀)
  have hge2 : 2 ≤ walshSubbandSymbol ε q := le_trans hterm_ge2 hsum_ge
  have hk_lt : kappaFluct4 < 2 := by
    linarith [kappaFluct4_strict_rational_bounds.2.1]
  exact ⟨hge2, lt_of_lt_of_le hk_lt hge2⟩

/-- **Continuum Wire-Constrained Acoustic–Optical Coercivity (`continuum_bz_two_band_wire_coercivity`):**
    Across ALL continuum momenta `q ∈ ℝ`, whenever the acoustic amplitude `u0` and optical
    amplitude `u1` satisfy the coarse wire constraint `cos(q/4) * u0 + sin(q/4) * u1 = 0`,
    `(4 * sin(q/4)^2) * u0^2 + (4 * cos(q/4)^2) * u1^2 ≥ 2 * (u0^2 + u1^2)`. -/
theorem continuum_bz_two_band_wire_coercivity (q u0 u1 : ℝ)
    (hwire : Real.cos (q / 4) * u0 + Real.sin (q / 4) * u1 = 0) :
    2 * (u0 ^ 2 + u1 ^ 2) ≤
      4 * Real.sin (q / 4) ^ 2 * u0 ^ 2 + 4 * Real.cos (q / 4) ^ 2 * u1 ^ 2 := by
  set s : ℝ := Real.sin (q / 4)
  set c : ℝ := Real.cos (q / 4)
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (q / 4)
  have hdiff : (4 * s ^ 2 * u0 ^ 2 + 4 * c ^ 2 * u1 ^ 2) - 2 * (u0 ^ 2 + u1 ^ 2) =
      2 * ((s ^ 2 - c ^ 2) * u0) ^ 2 + 2 * ((s ^ 2 - c ^ 2) * u1) ^ 2 := by
    linear_combination
      (2 * (u0 ^ 2 + u1 ^ 2) * (s ^ 2 + c ^ 2 + 1) - 4 * s ^ 2 * u0 ^ 2 - 4 * c ^ 2 * u1 ^ 2) * hcs +
      (4 * (s ^ 2 - c ^ 2) * (c * u0 - s * u1)) * hwire
  have hnn : 0 ≤ 2 * ((s ^ 2 - c ^ 2) * u0) ^ 2 + 2 * ((s ^ 2 - c ^ 2) * u1) ^ 2 := by positivity
  linarith [hdiff, hnn]

/-- **`69.35` Lemma S Curvature Radius Floor (`lemma_S_small_field_radius_floor`):**
    Certifies `12 * δ^2 + 18 * δ < (1 / 2) * kappaFluct4` at the explicit rational radius
    `δ = 19 / 1000`, avoiding floating-point square roots. -/
theorem lemma_S_small_field_radius_floor :
    12 * (19 / 1000 : ℝ) ^ 2 + 18 * (19 / 1000 : ℝ) < (1 / 2 : ℝ) * kappaFluct4 := by
  have hlo := kappaFluct4_strict_rational_bounds.1
  linarith

/-! ## Section 3. Categorical `MSCoch` Schur-Complement & Frozen-Shell Unification -/

private lemma transpose_dotProduct_mulVec {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℝ) (v : Fin n → ℝ) (w : Fin m → ℝ) :
    dotProduct v (A.mulVec w) = dotProduct (A.transpose.mulVec v) w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Universal `MSCoch` Schur-Complement Quadratic Identity (`mscoch_schur_complement_min_eq`):**
    For any symmetric operator `M : Fin n → Fin n → ℝ` (`Mᵀ = M`) and invertible witness `Minv`
    (`M * Minv = I`), completing the square on the fast/optical shell `x_fast ∈ ℝ^n` coupled
    via `B : Fin n → Fin m → ℝ` to the coarse core `x_coarse ∈ ℝ^m` yields the exact identity
    `Q(x_fast, x_coarse) = Q_fast(x_fast + Minv B x_coarse) + Q_schur(x_coarse)`, uniting
    4D `L = 13` UV Dirichlet wavelet peeling (`U7.2`), Bruhat–Tits cusp elimination (`ΒΛΑΣΤΟΣ`),
    and Bloch optical-subband elimination (`W = 0` Schur 1917). -/
theorem mscoch_schur_complement_min_eq {n m : ℕ}
    (M Minv : Matrix (Fin n) (Fin n) ℝ) (hSym : M.IsSymm)
    (hInv : M * Minv = 1)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (xf : Fin n → ℝ) (xc : Fin m → ℝ) :
    let shift : Fin n → ℝ := xf + (Minv * B).mulVec xc
    let S_schur : Matrix (Fin m) (Fin m) ℝ := D - B.transpose * Minv * B
    dotProduct xf (M.mulVec xf) + 2 * dotProduct xf (B.mulVec xc) +
        dotProduct xc (D.mulVec xc) =
      dotProduct shift (M.mulVec shift) + dotProduct xc (S_schur.mulVec xc) := by
  intro shift S_schur
  have hMinvM : Minv.transpose * M = 1 := by
    have ht := congrArg Matrix.transpose hInv
    rw [Matrix.transpose_mul, hSym.eq, Matrix.transpose_one] at ht
    exact ht
  have hMinvSym : Minv.transpose = Minv := by
    calc Minv.transpose = Minv.transpose * 1 := (Matrix.mul_one _).symm
      _ = Minv.transpose * (M * Minv) := by rw [hInv]
      _ = (Minv.transpose * M) * Minv := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Minv := by rw [hMinvM]
      _ = Minv := Matrix.one_mul _
  have hM_shift : M.mulVec shift = M.mulVec xf + B.mulVec xc := by
    dsimp only [shift]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hInv, Matrix.one_mul]
  dsimp only [shift, S_schur]
  rw [hM_shift, dotProduct_add, add_dotProduct, add_dotProduct]
  have hcross : dotProduct ((Minv * B).mulVec xc) (M.mulVec xf) =
      dotProduct xf (B.mulVec xc) := by
    rw [transpose_dotProduct_mulVec M, hSym.eq, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, hInv, Matrix.one_mul, dotProduct_comm]
  have hquad : dotProduct ((Minv * B).mulVec xc) (B.mulVec xc) =
      dotProduct xc ((B.transpose * Minv * B).mulVec xc) := by
    calc dotProduct ((Minv * B).mulVec xc) (B.mulVec xc)
        = dotProduct (B.mulVec xc) ((Minv * B).mulVec xc) := dotProduct_comm _ _
      _ = dotProduct ((Minv * B).transpose.mulVec (B.mulVec xc)) xc :=
            transpose_dotProduct_mulVec (Minv * B) _ _
      _ = dotProduct xc ((Minv * B).transpose.mulVec (B.mulVec xc)) := dotProduct_comm _ _
      _ = dotProduct xc ((B.transpose * Minv * B).mulVec xc) := by
            rw [Matrix.transpose_mul, hMinvSym, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsub : dotProduct xc ((D - B.transpose * Minv * B).mulVec xc) =
      dotProduct xc (D.mulVec xc) - dotProduct xc ((B.transpose * Minv * B).mulVec xc) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  linarith [hcross, hquad, hsub]

/-- **Schur-Complement Coercivity Preservation (`mscoch_schur_coercive_of_block_coercive`):**
    If the joint multiscale quadratic form dominates `μ_c * ‖xc‖^2` for all `(xf, xc)`, then
    setting `xf = -(Minv * B) xc` certifies that the coarse Schur complement `S_schur`
    inherits the exact same coercivity floor `μ_c * ‖xc‖^2`. -/
theorem mscoch_schur_coercive_of_block_coercive {n m : ℕ}
    (M Minv : Matrix (Fin n) (Fin n) ℝ) (hSym : M.IsSymm) (hInv : M * Minv = 1)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    {μ_c : ℝ}
    (hJoint : ∀ (xf : Fin n → ℝ) (xc : Fin m → ℝ),
      μ_c * dotProduct xc xc ≤
        dotProduct xf (M.mulVec xf) + 2 * dotProduct xf (B.mulVec xc) +
          dotProduct xc (D.mulVec xc))
    (xc : Fin m → ℝ) :
    μ_c * dotProduct xc xc ≤
      dotProduct xc ((D - B.transpose * Minv * B).mulVec xc) := by
  set xf0 : Fin n → ℝ := -((Minv * B).mulVec xc)
  have hid := mscoch_schur_complement_min_eq M Minv hSym hInv B D xf0 xc
  have hshift0 : xf0 + (Minv * B).mulVec xc = 0 := neg_add_cancel _
  have h0 : dotProduct (xf0 + (Minv * B).mulVec xc)
      (M.mulVec (xf0 + (Minv * B).mulVec xc)) = 0 := by
    rw [hshift0, Matrix.mulVec_zero, dotProduct_zero]
  have hj := hJoint xf0 xc
  linarith [hid, h0, hj]

/-- **`MSCoch` Unipotent Intertwining `(HG)` (`mscoch_coboundary_intertwining_iter`):**
    If single-step averaging `Q s` intertwines coboundaries `d s` (`Q s ∘ d s = d (s+1) ∘ Q' s`),
    then the `k`-step multiscale composite intertwines `d 0` with `d k`. -/
theorem mscoch_coboundary_intertwining_iter {α β : ℕ → Type*}
    (Q : ∀ s, β s → β (s + 1)) (Qp : ∀ s, α s → α (s + 1))
    (d : ∀ s, α s → β s)
    (hHG : ∀ s (x : α s), Q s (d s x) = d (s + 1) (Qp s x)) :
    ∀ (k : ℕ), ∃ (Qk : β 0 → β k) (Qpk : α 0 → α k),
      ∀ x : α 0, Qk (d 0 x) = d k (Qpk x) := by
  intro k
  induction k with
  | zero => exact ⟨id, id, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨Qk, Qpk, hih⟩ := ih
    refine ⟨fun b ↦ Q k (Qk b), fun a ↦ Qp k (Qpk a), fun x ↦ ?_⟩
    dsimp only
    rw [hih x, hHG k (Qpk x)]

/-- **`MSCoch` Frozen-Shell & Cusp-Cylinder Vanishing (`mscoch_frozen_shell_cusp_vanishing`):**
    Unites `uvcoer` Theorem 1.5 (frozen Dirichlet shell peeling) and `ΒΛΑΣΤΟΣ` Theorem 1.3
    (horoball cusp harmonicity `F (m + 1) = -F m` past depth `D = deg n`): vanishing on the
    boundary collar `F D = 0` forces `F m = 0` identically on all exterior shells `m ≥ D`. -/
theorem mscoch_frozen_shell_cusp_vanishing {V : Type*} [AddCommGroup V]
    (F : ℕ → V) (D : ℕ) (hD : F D = 0)
    (hharm : ∀ m : ℕ, D ≤ m → F (m + 1) = -F m) :
    ∀ m : ℕ, D ≤ m → F m = 0 := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simpa using hD
  | succ k ih =>
    have hstep := hharm (D + k) (Nat.le_add_right D k)
    have hadd : D + (k + 1) = (D + k) + 1 := by omega
    rw [hadd, hstep, ih (Nat.le_add_right D k), neg_zero]


/-! ## Section 4. Direct Type-Coupled Weld to `ClaimZFullZoneSecular` (`w45 F2` Repair) -/

/-- **Exact Identity With `ClaimZ.walshW` (`walshSubbandSymbol_eq_claimZ_walshW`):**
    The Walsh-Fourier subband symbol `walshSubbandSymbol s q` equals `Aperanton.ClaimZ.walshW q s`
    identically for every dimension `d`, parity index `s : ClaimZ.ParityCube d`, and momentum `q`. -/
theorem walshSubbandSymbol_eq_claimZ_walshW {d : ℕ} (s : Aperanton.ClaimZ.ParityCube d)
    (q : Fin d → ℝ) :
    walshSubbandSymbol s q = Aperanton.ClaimZ.walshW q s := by
  unfold walshSubbandSymbol Aperanton.ClaimZ.walshW Aperanton.ClaimZ.walshZ
    Aperanton.ClaimZ.blochGamma Aperanton.ClaimZ.blochSigma
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  cases s μ <;> simp <;> ring

/-- **Optical Subband Coercivity on `ClaimZ.walshW` (`claimZ_walsh_optical_coercivity_weld`):**
    For every non-origin Walsh subband `s ≠ ClaimZ.zeroCube d` and every Brillouin momentum
    `q ∈ [-π, π]^d`, `2 ≤ ClaimZ.walshW q s` and `kappaFluct4 < ClaimZ.walshW q s`. -/
theorem claimZ_walsh_optical_coercivity_weld {d : ℕ} (s : Aperanton.ClaimZ.ParityCube d)
    (hs_ne_zero : s ≠ Aperanton.ClaimZ.zeroCube d) (q : Fin d → ℝ)
    (hq : ∀ μ : Fin d, q μ ∈ Set.Icc (-Real.pi) Real.pi) :
    2 ≤ Aperanton.ClaimZ.walshW q s ∧ kappaFluct4 < Aperanton.ClaimZ.walshW q s := by
  have h_opt : ∃ μ₀ : Fin d, s μ₀ = true := by
    by_contra hall
    push Not at hall
    apply hs_ne_zero
    ext μ
    cases hsm : s μ
    · rfl
    · exfalso; exact hall μ hsm
  rw [← walshSubbandSymbol_eq_claimZ_walshW s q]
  exact optical_subband_uniform_gap_ge_two s h_opt q hq

end

end Aperanton.PuncturedBrillouinSOS4D
