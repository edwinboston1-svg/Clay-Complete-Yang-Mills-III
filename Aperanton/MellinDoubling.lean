/-
  Aperanton/MellinDoubling.lean -- THE DOUBLING AND THE MELLIN INEQUALITY: THE MELLIN TRANSFORM OF
  A WORD IN EVERY GAP AT ONCE GROWS LIKE A POWER OF THE EXPONENTS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 50
  (staked alone, `b6140a026a`, before any line of this file), rows G3, G4 and G5 of 50.6.  It is
  step 2 of the node W1 of the wall W0 staked there; the statements W0 and W1 are in
  `OffDiagTimeGapWall4D`, row G1 in `MellinKernel`.  No datum, no family of a field theory and no
  lattice in this file.

  THE SYSTEM (50.6, "The objects").  `WordSystem K Gen ι`: a family `T : ℝ → K →L[ℂ] K`, the
  generators `Gen` with `vec : Gen → K`, a base, `shift : ℝ → Gen → Gen`, the letters `ι` with
  `pre : ι → Gen → Gen`, `adj`, `mul`.
  `Laws`: `T` is a contraction semigroup, continuous on every vector for `t > 0`;
  `vec (shift t P) = T t (vec P)` for `t > 0`; `vec (pre (mul a b) P) = vec (pre a (pre b P))`; the
  vector of a word is continuous in the gaps on the open orthant.
  `AdjInner`: `⟪vec (pre a P), vec Q⟫ = ⟪vec P, vec (pre (adj a) Q)⟫`.
  `Bdd`: the vector of every word is bounded over the gaps.
  `Growth ord nu c β`: `1 ≤ c`, the laws of the order and of the size of the letters, and
  `‖vec (wg r a t)‖ ≤ c · ∏ ν (a j) · ((Σ ord (a j))!)^β` at gaps `t_j > 0`.
  `wg r a t`: the generator of the word of letters `a 0, …, a r` and gaps `t 0, …, t (r − 1)`.
  `kerN r p t = ∏ mk (p j) (t j)`.  `Phi r a p = ∫ kerN r p t • vec (wg r a t) dt`.
  `doubled b k`: `b₀ = b`, `b_{k+1} = mul (adj b_k) b_k`.

  What is proved.
   G3  `doubling`: for every letter `b`,
       `‖Φ_{r+1}(b, a'; p)‖² ≤ ‖mel T (p 0) (Φ_r(a'; tail p))‖ · ‖Φ_{r+1}(mul (adj b) b, a'; p)‖`;
       `doubling_doubled` is the row as staked, with `b_k`; `doubling_iter`:
       `f₀^{2ⁿ} ≤ X^{2ⁿ − 1} f_n`.  It uses the laws, the bound over the gaps and the identity of
       the adjoint; it does not use the symmetry of the semigroup.
       The ground: `integral_fin_succ` (the first gap integrated first), `integral_tail` (the
       transform of the tail of the word, moved by the first gap, is the Mellin operator of the
       transform of the tail), `inner_integral_integral_congr` (the inner product of two integrals
       from the inner products of the integrands: no order of integration is exchanged between
       the two).
   G4  `mellin_bound`: under the growth, the identity of the adjoint and the symmetry of the
       semigroup, `‖Φ_r(a; p)‖ ≤ c · e^{πr/2} · ∏ ν (a j) · (o!)^β · (4 o (1 + |p|₁))^{β o r}`.
       `mellinBd_step` is the arithmetic of the induction, with natural powers only.
   G5  `mellin_bound_of_bdd`: with the words bounded over the gaps and no growth, for every word
       and every `ε > 0` there is `C` with `‖Φ_r(a; p)‖ ≤ C e^{ε |p|₁}`.

  Classical in its parts (the Mellin transform; the inequality `‖A x‖² ≤ ‖x‖ ‖A♯A x‖`).  `W = 0`;
  the claim is the build.  The route was derived at this desk on 2026-11-16; its place in the
  literature was not swept, and nothing is claimed new.  NOT proved here: the inversion (G2, G6),
  the continuation (G7), the known answer and the live sides (G8, G9, G1′), any statement about a
  family.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Mathlib
public import Aperanton.MellinKernel

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

@[expose] public section

open Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace Aperanton.MellinGap

noncomputable section

/-! ## Powers -/

/-- `x^i ≤ y^j` for `0 ≤ x ≤ y`, `i ≤ j`, when `1 ≤ y` or both exponents vanish. -/
lemma pow_le_pow_mixed {x y : ℝ} {i j : ℕ} (hx : 0 ≤ x) (hxy : x ≤ y) (hij : i ≤ j)
    (hy : 1 ≤ y ∨ j = 0) : x ^ i ≤ y ^ j := by
  rcases hy with hy | hj
  · exact (pow_le_pow_left₀ hx hxy i).trans (pow_le_pow_right₀ hy hij)
  · have hi : i = 0 := by omega
    rw [hi, hj, pow_zero, pow_zero]

/-- From `f₀^N ≤ X^{N−1} f_N`, `X ≤ A` and `f_N ≤ A B^N`: `f₀ ≤ A B`. -/
lemma le_of_pow_step {f₀ fN X A B : ℝ} {N : ℕ} (hN : 1 ≤ N) (hf₀ : 0 ≤ f₀) (hX : 0 ≤ X)
    (hfN0 : 0 ≤ fN) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : f₀ ^ N ≤ X ^ (N - 1) * fN) (hXA : X ≤ A)
    (hfN : fN ≤ A * B ^ N) : f₀ ≤ A * B := by
  have h1 : X ^ (N - 1) * fN ≤ A ^ (N - 1) * (A * B ^ N) :=
    mul_le_mul (pow_le_pow_left₀ hX hXA _) hfN hfN0 (pow_nonneg hA _)
  have h2 : A ^ (N - 1) * (A * B ^ N) = (A * B) ^ N := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  rw [h2] at h1
  exact (pow_le_pow_iff_left₀ hf₀ (mul_nonneg hA hB) (by omega)).mp (h.trans h1)

/-- The iteration of `g_k² ≤ X g_{k+1}`: `g₀^{2ⁿ} ≤ X^{2ⁿ − 1} g_n`. -/
lemma iter_sq_le {g : ℕ → ℝ} {X : ℝ} (hg : ∀ k, 0 ≤ g k) (hX : 0 ≤ X)
    (h : ∀ k, g k ^ 2 ≤ X * g (k + 1)) (n : ℕ) :
    g 0 ^ (2 ^ n) ≤ X ^ (2 ^ n - 1) * g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ n := ⟨_, rfl⟩
    have hm1 : 1 ≤ m := by
      rw [hm]
      exact Nat.one_le_two_pow
    have e1 : 2 ^ (n + 1) = m * 2 := by rw [pow_succ, hm]
    have e2 : m * 2 - 1 = (m - 1) * 2 + 1 := by omega
    have e3 : X ^ ((m - 1) * 2 + 1) = (X ^ (m - 1)) ^ 2 * X := by ring
    have e4 : g 0 ^ (m * 2) = (g 0 ^ m) ^ 2 := by ring
    rw [← hm] at ih
    rw [e1, e2, e3, e4]
    calc (g 0 ^ m) ^ 2 ≤ (X ^ (m - 1) * g n) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (hg 0) _) ih 2
      _ = (X ^ (m - 1)) ^ 2 * g n ^ 2 := by ring
      _ ≤ (X ^ (m - 1)) ^ 2 * (X * g (n + 1)) :=
          mul_le_mul_of_nonneg_left (h n) (by positivity)
      _ = (X ^ (m - 1)) ^ 2 * X * g (n + 1) := by ring

/-! ## The bound of the Mellin inequality, and the arithmetic of its induction -/

/-- The bound of the Mellin inequality (row G4): `c e^{πr/2} ν (o!)^β (4 o (1 + s))^{β o r}`. -/
def mellinBd (c : ℝ) (β r : ℕ) (νp : ℝ) (o : ℕ) (s : ℝ) : ℝ :=
  c * Real.exp (Real.pi * r / 2) * νp * ((o.factorial : ℕ) : ℝ) ^ β *
    (4 * (o : ℝ) * (1 + s)) ^ (β * o * r)

lemma exp_pi_half (r : ℕ) : Real.exp (Real.pi * r / 2) = Real.exp (Real.pi / 2) ^ r := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma mellinBd_zero (c : ℝ) (β : ℕ) (νp : ℝ) (o : ℕ) (s : ℝ) :
    mellinBd c β 0 νp o s = c * νp * ((o.factorial : ℕ) : ℝ) ^ β := by
  unfold mellinBd
  simp

/-- **THE ARITHMETIC OF THE INDUCTION OF G4.**  `N` is the power of two between `1 + |p|₁` and
`2 (1 + |p|₁)`; `f₀`, `X`, `f_N` are the three norms of the iterated doubling. -/
lemma mellinBd_step {c : ℝ} (hc : 1 ≤ c) {β r o₀ o' : ℕ} {ν₀ ν' s₀ s' : ℝ}
    (hν₀ : 0 ≤ ν₀) (hν' : 0 ≤ ν') (hs₀ : 0 ≤ s₀) (hs' : 0 ≤ s')
    {N : ℕ} (hN1 : 1 + (s₀ + s') ≤ (N : ℝ)) (hN2 : (N : ℝ) ≤ 2 * (1 + (s₀ + s')))
    {f₀ fN X : ℝ} (hf₀ : 0 ≤ f₀) (hX0 : 0 ≤ X) (hfN0 : 0 ≤ fN)
    (h : f₀ ^ N ≤ X ^ (N - 1) * fN)
    (hX : X ≤ mellinBd c β r ν' o' s')
    (hfN : fN ≤ Real.exp (Real.pi * (s₀ + s') / 2) *
      (c * (ν₀ ^ N * ν') * (((N * o₀ + o').factorial : ℕ) : ℝ) ^ β)) :
    f₀ ≤ mellinBd c β (r + 1) (ν₀ * ν') (o₀ + o') (s₀ + s') := by
  obtain ⟨o, ho⟩ : ∃ o : ℕ, o = o₀ + o' := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = s₀ + s' := ⟨_, rfl⟩
  rw [← ho, ← hs]
  rw [← hs] at hN1 hN2 hfN
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact add_nonneg hs₀ hs'
  have hs's : s' ≤ s := by
    rw [hs]
    linarith
  have ho'o : o' ≤ o := by omega
  have hN0 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h1
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = Real.exp (Real.pi / 2) := ⟨_, rfl⟩
  have he1 : 1 ≤ e₀ := by
    rw [he₀]
    exact Real.one_le_exp (by positivity)
  have he0 : 0 ≤ e₀ := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 4 * (o : ℝ) * (1 + s) := ⟨_, rfl⟩
  have ho0 : (0 : ℝ) ≤ (o : ℝ) := Nat.cast_nonneg o
  have ho'0 : (0 : ℝ) ≤ (o' : ℝ) := Nat.cast_nonneg o'
  have hu0 : 0 ≤ u := by
    rw [hu]
    positivity
  have hu1 : o ≠ 0 → 1 ≤ u := by
    intro h0
    have h1 : (1 : ℝ) ≤ (o : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    rw [hu]
    nlinarith [mul_nonneg ho0 hs0]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ((o.factorial : ℕ) : ℝ) ^ β := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact one_le_pow₀ (by exact_mod_cast Nat.factorial_pos o)
  have hD0 : 0 ≤ D := by linarith
  have hW : ∀ k : ℕ, 1 ≤ u ^ (β * o * k) := by
    intro k
    by_cases h0 : o = 0
    · rw [h0]
      simp
    · exact one_le_pow₀ (hu1 h0)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = e₀ ^ r * D * u ^ (β * o * r) := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by
    rw [hQ]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ he1) hD1) (hW r)
  have hQ0 : 0 ≤ Q := by linarith
  -- the bound of `X`
  have hXA : X ≤ c * ν' * Q := by
    refine hX.trans ?_
    unfold mellinBd
    rw [exp_pi_half, ← he₀]
    have h1 : ((o'.factorial : ℕ) : ℝ) ^ β ≤ D := by
      rw [hD]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le ho'o) β
    have h2 : (4 * (o' : ℝ) * (1 + s')) ^ (β * o' * r) ≤ u ^ (β * o * r) := by
      refine pow_le_pow_mixed (by positivity) ?_ ?_ ?_
      · have h3 : (o' : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho'o
        rw [hu]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by linarith)
          (by positivity) (by positivity)
      · exact Nat.mul_le_mul_right r (Nat.mul_le_mul_left β ho'o)
      · by_cases h0 : o = 0
        · right
          rw [h0]
          simp
        · left
          exact hu1 h0
    have h5 : 0 ≤ (4 * (o' : ℝ) * (1 + s')) ^ (β * o' * r) := by positivity
    calc c * e₀ ^ r * ν' * ((o'.factorial : ℕ) : ℝ) ^ β *
          (4 * (o' : ℝ) * (1 + s')) ^ (β * o' * r)
        ≤ c * e₀ ^ r * ν' * D * u ^ (β * o * r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 h5 (by positivity)
      _ = c * ν' * Q := by
          rw [hQ]
          ring
  -- the bound of the last term of the doubling
  have hB : fN ≤ c * ν' * Q * (e₀ * ν₀ * u ^ (β * o)) ^ N := by
    refine hfN.trans ?_
    have h1 : Real.exp (Real.pi * s / 2) ≤ e₀ ^ N := by
      rw [he₀, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have h3 : s ≤ (N : ℝ) := by linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h3) Real.pi_pos.le]
    have h2 : (((N * o₀ + o').factorial : ℕ) : ℝ) ^ β ≤ (u ^ (β * o)) ^ N := by
      have hle : N * o₀ + o' ≤ N * o := by
        rw [ho, Nat.mul_add]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_left o' hN0) _
      have h4 : (N * o₀ + o').factorial ≤ (N * o) ^ (N * o) :=
        (Nat.factorial_le hle).trans (Nat.factorial_le_pow _)
      have h3 : (((N * o₀ + o').factorial : ℕ) : ℝ) ≤ ((N : ℝ) * (o : ℝ)) ^ (N * o) := by
        exact_mod_cast h4
      have h5 : (N : ℝ) * (o : ℝ) ≤ u := by
        rw [hu]
        have h7 := mul_le_mul_of_nonneg_right hN2 ho0
        have h8 : 0 ≤ (o : ℝ) * (1 + s) := by positivity
        nlinarith
      calc (((N * o₀ + o').factorial : ℕ) : ℝ) ^ β
          ≤ (((N : ℝ) * (o : ℝ)) ^ (N * o)) ^ β := pow_le_pow_left₀ (by positivity) h3 β
        _ ≤ (u ^ (N * o)) ^ β :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h5 _) β
        _ = (u ^ (β * o)) ^ N := by
            rw [← pow_mul, ← pow_mul]
            congr 1
            ring
    calc Real.exp (Real.pi * s / 2) *
          (c * (ν₀ ^ N * ν') * (((N * o₀ + o').factorial : ℕ) : ℝ) ^ β)
        ≤ e₀ ^ N * (c * (ν₀ ^ N * ν') * (u ^ (β * o)) ^ N) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
            (by positivity)
      _ = c * ν' * 1 * (e₀ * ν₀ * u ^ (β * o)) ^ N := by ring
      _ ≤ c * ν' * Q * (e₀ * ν₀ * u ^ (β * o)) ^ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ1 (by positivity))
            (by positivity)
  have hfin : f₀ ≤ c * ν' * Q * (e₀ * ν₀ * u ^ (β * o)) :=
    le_of_pow_step hN0 hf₀ hX0 hfN0 (by positivity) (by positivity) h hXA hB
  refine hfin.trans (le_of_eq ?_)
  unfold mellinBd
  rw [exp_pi_half, ← he₀, ← hu, ← hD, hQ]
  ring

/-! ## The kernel in every gap -/

/-- The open orthant of the gaps. -/
def orthant (r : ℕ) : Set (Fin r → ℝ) := {t | ∀ j, 0 < t j}

lemma measurableSet_orthant (r : ℕ) : MeasurableSet (orthant r) := by
  have h : orthant r = ⋂ j : Fin r, {t : Fin r → ℝ | 0 < t j} := by
    ext t
    rw [Set.mem_iInter]
    exact Iff.rfl
  rw [h]
  exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (measurable_pi_apply j)

lemma tail_mem_orthant {r : ℕ} {t : Fin (r + 1) → ℝ} (ht : t ∈ orthant (r + 1)) :
    Fin.tail t ∈ orthant r := fun j ↦ ht j.succ

/-- The kernel in every gap: `kerN r p t = ∏ mk (p j) (t j)`. -/
def kerN (r : ℕ) (p t : Fin r → ℝ) : ℂ := ∏ j, mk (p j) (t j)

lemma kerN_cons (r : ℕ) (p : Fin (r + 1) → ℝ) (x : ℝ) (y : Fin r → ℝ) :
    kerN (r + 1) p (Fin.cons x y) = mk (p 0) x * kerN r (Fin.tail p) y := by
  unfold kerN
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]

lemma kerN_eq_zero {r : ℕ} (p : Fin r → ℝ) {t : Fin r → ℝ} (ht : t ∉ orthant r) :
    kerN r p t = 0 := by
  have h : ∃ j, t j ≤ 0 := by
    by_contra hcon
    exact ht fun j ↦ not_le.mp fun hj ↦ hcon ⟨j, hj⟩
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ j) (mk_of_nonpos (p j) hj)

lemma measurable_kerN (r : ℕ) (p : Fin r → ℝ) : Measurable (fun t : Fin r → ℝ ↦ kerN r p t) := by
  show Measurable (fun t : Fin r → ℝ ↦ ∏ j, mk (p j) (t j))
  exact Finset.measurable_prod _ fun j _ ↦ (measurable_mk (p j)).comp (measurable_pi_apply j)

lemma norm_kerN (r : ℕ) (p t : Fin r → ℝ) : ‖kerN r p t‖ = ∏ j, ‖mk (p j) (t j)‖ := by
  unfold kerN
  rw [norm_prod]

lemma integrable_norm_kerN (r : ℕ) (p : Fin r → ℝ) :
    Integrable (fun t : Fin r → ℝ ↦ ‖kerN r p t‖) := by
  have h : Integrable (fun t : Fin r → ℝ ↦ ∏ j, ‖mk (p j) (t j)‖) :=
    Integrable.fintype_prod (f := fun (j : Fin r) (x : ℝ) ↦ ‖mk (p j) x‖)
      (μ := fun _ ↦ volume) (fun j ↦ integrable_norm_mk (p j))
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  exact (norm_kerN r p t).symm

/-- The `L¹` norm of the kernel in every gap. -/
lemma integral_norm_kerN (r : ℕ) (p : Fin r → ℝ) :
    ∫ t : Fin r → ℝ, ‖kerN r p t‖ = ∏ j, ‖gam (p j)‖⁻¹ := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin r ↦ ℝ)
    (fun (j : Fin r) (x : ℝ) ↦ ‖mk (p j) x‖) (μ := fun _ ↦ volume)
  have e : (fun t : Fin r → ℝ ↦ ‖kerN r p t‖) = fun t ↦ ∏ j, ‖mk (p j) (t j)‖ :=
    funext fun t ↦ norm_kerN r p t
  rw [e]
  refine h.trans ?_
  exact Finset.prod_congr rfl fun j _ ↦ integral_norm_mk (p j)

/-- `∏ ‖Γ(1 + i p_j)‖⁻¹ ≤ e^{π |p|₁ / 2}`. -/
lemma prod_inv_norm_gam_le {r : ℕ} (p : Fin r → ℝ) :
    ∏ j, ‖gam (p j)‖⁻¹ ≤ Real.exp (Real.pi * (∑ j, |p j|) / 2) := by
  have h1 : ∏ j, ‖gam (p j)‖⁻¹ ≤ ∏ j, Real.exp (Real.pi * |p j| / 2) :=
    Finset.prod_le_prod₀ (fun j _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (fun j _ ↦ inv_norm_gam_le (p j))
  refine h1.trans (le_of_eq ?_)
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The kernel in every gap against a function continuous and bounded on the open orthant. -/
lemma integrable_kerN_smul {r : ℕ} (p : Fin r → ℝ) {g : (Fin r → ℝ) → K}
    (hc : ContinuousOn g (orthant r)) {C : ℝ} (hb : ∀ t ∈ orthant r, ‖g t‖ ≤ C) :
    Integrable (fun t : Fin r → ℝ ↦ kerN r p t • g t) := by
  have hO := measurableSet_orthant r
  have hind : (fun t : Fin r → ℝ ↦ kerN r p t • g t) =
      (orthant r).indicator (fun t : Fin r → ℝ ↦ kerN r p t • g t) := by
    funext t
    by_cases ht : t ∈ orthant r
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, kerN_eq_zero p ht, zero_smul]
  rw [hind]
  have hm : AEStronglyMeasurable (fun t : Fin r → ℝ ↦ kerN r p t • g t)
      (volume.restrict (orthant r)) :=
    ((measurable_kerN r p).aestronglyMeasurable).smul (hc.aestronglyMeasurable hO)
  have hb' : IntegrableOn (fun t : Fin r → ℝ ↦ ‖kerN r p t‖ * C) (orthant r) :=
    ((integrable_norm_kerN r p).mul_const C).integrableOn
  have hon : IntegrableOn (fun t : Fin r → ℝ ↦ kerN r p t • g t) (orthant r) := by
    refine Integrable.mono' hb' hm ?_
    refine (ae_restrict_iff' hO).mpr (Eventually.of_forall fun t ht ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
  exact hon.integrable_indicator hO

/-- The a-priori bound: the `L¹` norm of the kernel times the bound of the function. -/
lemma norm_integral_kerN_smul_le {r : ℕ} (p : Fin r → ℝ) {g : (Fin r → ℝ) → K} {C : ℝ}
    (hb : ∀ t ∈ orthant r, ‖g t‖ ≤ C) :
    ‖∫ t : Fin r → ℝ, kerN r p t • g t‖ ≤ (∏ j, ‖gam (p j)‖⁻¹) * C := by
  have h1 : ‖∫ t : Fin r → ℝ, kerN r p t • g t‖ ≤ ∫ t : Fin r → ℝ, ‖kerN r p t‖ * C := by
    refine norm_integral_le_of_norm_le ((integrable_norm_kerN r p).mul_const C)
      (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ orthant r
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
    · simp [kerN_eq_zero p ht]
  have h2 : ∫ t : Fin r → ℝ, ‖kerN r p t‖ * C = (∏ j, ‖gam (p j)‖⁻¹) * C := by
    rw [integral_mul_const, integral_norm_kerN]
  rw [h2] at h1
  exact h1

/-! ## The first gap integrated first -/

/-- An integral over `Fin (r + 1) → ℝ`, the first coordinate integrated last. -/
lemma integral_fin_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℕ)
    {F : (Fin (r + 1) → ℝ) → E} (hF : Integrable F) :
    ∫ t, F t = ∫ x : ℝ, ∫ y : Fin r → ℝ, F (Fin.cons x y) := by
  have hmp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm
  have hes : ∀ (x : ℝ) (y : Fin r → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm (x, y) =
        Fin.cons x y := by
    intro x y
    have h := congrFun
      (MeasurableEquiv.piFinSuccAbove_symm_apply (fun _ : Fin (r + 1) ↦ ℝ) 0) (x, y)
    rw [h]
    exact Fin.insertNth_zero' x y
  have h1 : ∫ t, F t = ∫ z : ℝ × (Fin r → ℝ),
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm z) :=
    (hmp.integral_comp' F).symm
  have hint : Integrable (fun z : ℝ × (Fin r → ℝ) ↦
      F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm z))
      ((volume : Measure ℝ).prod (volume : Measure (Fin r → ℝ))) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  have h2 := integral_prod _ hint
  rw [h1]
  refine h2.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  show F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0).symm (x, y)) =
    F (Fin.cons x y)
  rw [hes]

/-! ## The semigroup is continuous in the pair -/

/-- A contraction semigroup is continuous in the pair `(t, v)` on `t > 0`. -/
lemma continuousOn_semi {T : ℝ → K →L[ℂ] K} (hT : IsContrSemi T) :
    ContinuousOn (fun z : ℝ × K ↦ T z.1 z.2) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set K)) := by
  intro z hz
  have hz1 : 0 < z.1 := hz.1
  have h2 : ContinuousWithinAt (fun w : ℝ × K ↦ T w.1 z.2)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set K)) z :=
    ((hT.cont z.2).continuousWithinAt hz1).comp continuous_fst.continuousWithinAt
      fun w hw ↦ hw.1
  have h1 : ContinuousWithinAt (fun w : ℝ × K ↦ T w.1 (w.2 - z.2))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set K)) z := by
    have h0 : T z.1 (z.2 - z.2) = 0 := by rw [sub_self, map_zero]
    show Tendsto (fun w : ℝ × K ↦ T w.1 (w.2 - z.2))
      (𝓝[Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set K)] z) (𝓝 (T z.1 (z.2 - z.2)))
    rw [h0]
    refine squeeze_zero_norm' (a := fun w : ℝ × K ↦ ‖w.2 - z.2‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact hT.norm_le hw.1 _
    · have hc : Continuous fun w : ℝ × K ↦ ‖w.2 - z.2‖ :=
        (continuous_snd.sub continuous_const).norm
      have h3 : Tendsto (fun w : ℝ × K ↦ ‖w.2 - z.2‖)
          (𝓝[Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set K)] z) (𝓝 ‖z.2 - z.2‖) :=
        hc.continuousWithinAt
      rw [sub_self, norm_zero] at h3
      exact h3
  have h := h1.add h2
  refine h.congr (fun w _ ↦ ?_) ?_
  · show T w.1 w.2 = T w.1 (w.2 - z.2) + T w.1 z.2
    rw [← (T w.1).map_add, sub_add_cancel]
  · show T z.1 z.2 = T z.1 (z.2 - z.2) + T z.1 z.2
    rw [← (T z.1).map_add, sub_add_cancel]

/-! ## The inner product of two integrals -/

/-- The inner product is linear in an integral on the left, conjugately. -/
lemma inner_integral_left {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → K}
    (hf : Integrable f μ) (c : K) :
    inner ℂ (∫ t, f t ∂μ) c = ∫ t, inner ℂ (f t) c ∂μ := by
  have h := integral_inner (𝕜 := ℂ) hf c
  have h2 : inner ℂ (∫ t, f t ∂μ) c = (starRingEnd ℂ) (inner ℂ c (∫ t, f t ∂μ)) :=
    (inner_conj_symm (𝕜 := ℂ) (∫ t, f t ∂μ) c).symm
  rw [h2, ← h, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  exact inner_conj_symm (𝕜 := ℂ) (f t) c

/-- The inner product of two integrals is fixed by the inner products of the integrands.  No
order of integration is exchanged: the inner product of two integrals is the integral in the
first variable of the integral in the second. -/
lemma inner_integral_integral_congr {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g f' g' : α → K} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : Integrable f' μ) (hg' : Integrable g' μ)
    (h : ∀ t s, inner ℂ (f t) (g s) = inner ℂ (f' t) (g' s)) :
    inner ℂ (∫ t, f t ∂μ) (∫ s, g s ∂μ) = inner ℂ (∫ t, f' t ∂μ) (∫ s, g' s ∂μ) := by
  rw [inner_integral_left hf, inner_integral_left hf']
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  show inner ℂ (f t) (∫ s, g s ∂μ) = inner ℂ (f' t) (∫ s, g' s ∂μ)
  rw [← integral_inner (𝕜 := ℂ) hg (f t), ← integral_inner (𝕜 := ℂ) hg' (f' t)]
  exact integral_congr_ae (Eventually.of_forall fun s ↦ h t s)

end

end Aperanton.MellinGap

/-! ## The system of words -/

namespace Aperanton.MellinGap

/-- **THE DATA OF A SYSTEM OF WORDS** (the page's 50.6): a family of operators, the generators
with their vectors, a base, a shift, and the letters with a product and an adjoint. -/
structure WordSystem (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Gen : Type*) (ι : Type*) where
  /-- the semigroup -/
  T : ℝ → K →L[ℂ] K
  /-- the vector of a generator -/
  vec : Gen → K
  /-- the base generator -/
  base : Gen
  /-- the shift of a generator -/
  shift : ℝ → Gen → Gen
  /-- a letter before a generator -/
  pre : ι → Gen → Gen
  /-- the adjoint of a letter -/
  adj : ι → ι
  /-- the product of two letters -/
  mul : ι → ι → ι

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {Gen ι : Type*}

lemma prod_cons_apply {M : Type*} [CommMonoid M] {r : ℕ} (f : ι → M) (b : ι) (a' : Fin r → ι) :
    ∏ j, f ((Fin.cons b a' : Fin (r + 1) → ι) j) = f b * ∏ j, f (a' j) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma sum_cons_apply {M : Type*} [AddCommMonoid M] {r : ℕ} (f : ι → M) (b : ι)
    (a' : Fin r → ι) :
    ∑ j, f ((Fin.cons b a' : Fin (r + 1) → ι) j) = f b + ∑ j, f (a' j) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

namespace WordSystem

/-- The generator of a word: the letters `a 0, …, a r` and the gaps `t 0, …, t (r − 1)`. -/
def wg (S : WordSystem K Gen ι) : (r : ℕ) → (Fin (r + 1) → ι) → (Fin r → ℝ) → Gen
  | 0, a, _ => S.pre (a 0) S.base
  | r + 1, a, t => S.pre (a 0) (S.shift (t 0) (S.wg r (Fin.tail a) (Fin.tail t)))

lemma wg_succ (S : WordSystem K Gen ι) (r : ℕ) (a : Fin (r + 1 + 1) → ι)
    (t : Fin (r + 1) → ℝ) :
    S.wg (r + 1) a t = S.pre (a 0) (S.shift (t 0) (S.wg r (Fin.tail a) (Fin.tail t))) := rfl

lemma wg_cons (S : WordSystem K Gen ι) (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι)
    (t : Fin (r + 1) → ℝ) :
    S.wg (r + 1) (Fin.cons b a') t = S.pre b (S.shift (t 0) (S.wg r a' (Fin.tail t))) := by
  rw [wg_succ, Fin.cons_zero, Fin.tail_cons]

/-- The laws of a system in which no adjoint enters. -/
structure Laws (S : WordSystem K Gen ι) : Prop where
  semi : IsContrSemi S.T
  vec_shift : ∀ {t : ℝ}, 0 < t → ∀ P : Gen, S.vec (S.shift t P) = S.T t (S.vec P)
  vec_mul : ∀ (a b : ι) (P : Gen), S.vec (S.pre (S.mul a b) P) = S.vec (S.pre a (S.pre b P))
  cont : ∀ (r : ℕ) (a : Fin (r + 1) → ι),
    ContinuousOn (fun t : Fin r → ℝ ↦ S.vec (S.wg r a t)) (orthant r)

/-- The identity of the adjoint of a letter. -/
def AdjInner (S : WordSystem K Gen ι) : Prop :=
  ∀ (a : ι) (P Q : Gen),
    inner ℂ (S.vec (S.pre a P)) (S.vec Q) = inner ℂ (S.vec P) (S.vec (S.pre (S.adj a) Q))

/-- The vector of every word is bounded over the gaps. -/
def Bdd (S : WordSystem K Gen ι) : Prop :=
  ∀ (r : ℕ) (a : Fin (r + 1) → ι), ∃ C : ℝ, ∀ t ∈ orthant r, ‖S.vec (S.wg r a t)‖ ≤ C

/-- **THE GROWTH** of the page's 50.6, with the laws of the order and of the size. -/
structure Growth (S : WordSystem K Gen ι) (ord : ι → ℕ) (nu : ι → ℝ) (c : ℝ) (β : ℕ) :
    Prop where
  one_le : 1 ≤ c
  ord_mul : ∀ a b : ι, ord (S.mul a b) = ord a + ord b
  ord_adj : ∀ a : ι, ord (S.adj a) = ord a
  nu_nonneg : ∀ a : ι, 0 ≤ nu a
  nu_mul : ∀ a b : ι, nu (S.mul a b) ≤ nu a * nu b
  nu_adj : ∀ a : ι, nu (S.adj a) ≤ nu a
  bound : ∀ (r : ℕ) (a : Fin (r + 1) → ι) (t : Fin r → ℝ), t ∈ orthant r →
    ‖S.vec (S.wg r a t)‖ ≤
      c * (∏ j, nu (a j)) * (((∑ j, ord (a j)).factorial : ℕ) : ℝ) ^ β

/-- **THE MELLIN TRANSFORM OF A WORD IN EVERY GAP AT ONCE.** -/
def Phi (S : WordSystem K Gen ι) (r : ℕ) (a : Fin (r + 1) → ι) (p : Fin r → ℝ) : K :=
  ∫ t : Fin r → ℝ, kerN r p t • S.vec (S.wg r a t)

/-- The letters of the doubling: `b₀ = b`, `b_{k+1} = mul (adj b_k) b_k`. -/
def doubled (S : WordSystem K Gen ι) (b : ι) : ℕ → ι
  | 0 => b
  | k + 1 => S.mul (S.adj (S.doubled b k)) (S.doubled b k)

lemma Growth.bdd {S : WordSystem K Gen ι} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ}
    (hG : S.Growth ord nu c β) : S.Bdd :=
  fun r a ↦ ⟨_, fun t ht ↦ hG.bound r a t ht⟩

lemma Growth.ord_doubled {S : WordSystem K Gen ι} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ}
    (hG : S.Growth ord nu c β) (b : ι) (k : ℕ) : ord (S.doubled b k) = 2 ^ k * ord b := by
  induction k with
  | zero => simp [doubled]
  | succ k ih =>
    show ord (S.mul (S.adj (S.doubled b k)) (S.doubled b k)) = 2 ^ (k + 1) * ord b
    rw [hG.ord_mul, hG.ord_adj, ih, pow_succ]
    ring

lemma Growth.nu_doubled {S : WordSystem K Gen ι} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ}
    (hG : S.Growth ord nu c β) (b : ι) (k : ℕ) : nu (S.doubled b k) ≤ nu b ^ (2 ^ k) := by
  induction k with
  | zero => simp [doubled]
  | succ k ih =>
    show nu (S.mul (S.adj (S.doubled b k)) (S.doubled b k)) ≤ nu b ^ (2 ^ (k + 1))
    have h0 := hG.nu_nonneg (S.doubled b k)
    have e : nu b ^ (2 ^ (k + 1)) = nu b ^ (2 ^ k) * nu b ^ (2 ^ k) := by
      rw [← pow_add]
      congr 1
      rw [pow_succ]
      ring
    rw [e]
    calc nu (S.mul (S.adj (S.doubled b k)) (S.doubled b k))
        ≤ nu (S.adj (S.doubled b k)) * nu (S.doubled b k) := hG.nu_mul _ _
      _ ≤ nu (S.doubled b k) * nu (S.doubled b k) :=
          mul_le_mul_of_nonneg_right (hG.nu_adj _) h0
      _ ≤ nu b ^ (2 ^ k) * nu b ^ (2 ^ k) :=
          mul_le_mul ih ih h0 (pow_nonneg (hG.nu_nonneg b) _)

/-! ### The integrands -/

lemma integrable_phi (S : WordSystem K Gen ι) (hL : S.Laws) (hB : S.Bdd) (r : ℕ)
    (a : Fin (r + 1) → ι) (p : Fin r → ℝ) :
    Integrable (fun t : Fin r → ℝ ↦ kerN r p t • S.vec (S.wg r a t)) := by
  obtain ⟨C, hC⟩ := hB r a
  exact integrable_kerN_smul p (hL.cont r a) hC

/-- The a-priori bound of the transform of a word, under the growth. -/
lemma Growth.norm_phi_le_apriori {S : WordSystem K Gen ι} {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ}
    {β : ℕ} (hG : S.Growth ord nu c β) (r : ℕ) (a : Fin (r + 1) → ι) (p : Fin r → ℝ) :
    ‖S.Phi r a p‖ ≤ (∏ j, ‖gam (p j)‖⁻¹) *
      (c * (∏ j, nu (a j)) * (((∑ j, ord (a j)).factorial : ℕ) : ℝ) ^ β) :=
  norm_integral_kerN_smul_le p fun t ht ↦ hG.bound r a t ht

/-- The tail of a word, moved by the first gap, is continuous on the open orthant. -/
lemma continuousOn_tail (S : WordSystem K Gen ι) (hL : S.Laws) (r : ℕ) (a' : Fin (r + 1) → ι) :
    ContinuousOn (fun t : Fin (r + 1) → ℝ ↦ S.T (t 0) (S.vec (S.wg r a' (Fin.tail t))))
      (orthant (r + 1)) := by
  have htail : Continuous (fun t : Fin (r + 1) → ℝ ↦ (Fin.tail t : Fin r → ℝ)) :=
    continuous_pi fun j ↦ continuous_apply j.succ
  have hw : ContinuousOn (fun t : Fin (r + 1) → ℝ ↦ S.vec (S.wg r a' (Fin.tail t)))
      (orthant (r + 1)) :=
    (hL.cont r a').comp htail.continuousOn fun t ht ↦ tail_mem_orthant ht
  have hg : ContinuousOn
      (fun t : Fin (r + 1) → ℝ ↦ ((t 0, S.vec (S.wg r a' (Fin.tail t))) : ℝ × K))
      (orthant (r + 1)) :=
    ContinuousOn.prodMk (continuous_apply 0).continuousOn hw
  exact (continuousOn_semi hL.semi).comp hg fun t ht ↦ ⟨ht 0, Set.mem_univ _⟩

lemma integrable_tail (S : WordSystem K Gen ι) (hL : S.Laws) (hB : S.Bdd) (r : ℕ)
    (a' : Fin (r + 1) → ι) (p : Fin (r + 1) → ℝ) :
    Integrable (fun t : Fin (r + 1) → ℝ ↦
      kerN (r + 1) p t • S.T (t 0) (S.vec (S.wg r a' (Fin.tail t)))) := by
  obtain ⟨C, hC⟩ := hB r a'
  refine integrable_kerN_smul p (S.continuousOn_tail hL r a') (C := C) fun t ht ↦ ?_
  exact (hL.semi.norm_le (ht 0) _).trans (hC _ (tail_mem_orthant ht))

/-- **THE TRANSFORM OF THE TAIL, MOVED BY THE FIRST GAP, IS THE MELLIN OPERATOR OF THE TRANSFORM
OF THE TAIL**: the first gap is integrated last, and the operator `T x` passes the integral over
the other gaps. -/
lemma integral_tail (S : WordSystem K Gen ι) (hL : S.Laws) (hB : S.Bdd) (r : ℕ)
    (a' : Fin (r + 1) → ι) (p : Fin (r + 1) → ℝ) :
    ∫ t : Fin (r + 1) → ℝ, kerN (r + 1) p t • S.T (t 0) (S.vec (S.wg r a' (Fin.tail t))) =
      mel S.T (p 0) (S.Phi r a' (Fin.tail p)) := by
  rw [integral_fin_succ r (S.integrable_tail hL hB r a' p)]
  have hphi := S.integrable_phi hL hB r a' (Fin.tail p)
  show ∫ x : ℝ, ∫ y : Fin r → ℝ, kerN (r + 1) p (Fin.cons x y) •
      S.T ((Fin.cons x y : Fin (r + 1) → ℝ) 0)
        (S.vec (S.wg r a' (Fin.tail (Fin.cons x y : Fin (r + 1) → ℝ)))) =
    ∫ x : ℝ, MellinGap.mk (p 0) x • S.T x (S.Phi r a' (Fin.tail p))
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  show ∫ y : Fin r → ℝ, kerN (r + 1) p (Fin.cons x y) •
      S.T ((Fin.cons x y : Fin (r + 1) → ℝ) 0)
        (S.vec (S.wg r a' (Fin.tail (Fin.cons x y : Fin (r + 1) → ℝ)))) =
    MellinGap.mk (p 0) x • S.T x (∫ y : Fin r → ℝ, kerN r (Fin.tail p) y • S.vec (S.wg r a' y))
  have h1 : ∀ y : Fin r → ℝ,
      kerN (r + 1) p (Fin.cons x y) •
          S.T ((Fin.cons x y : Fin (r + 1) → ℝ) 0)
            (S.vec (S.wg r a' (Fin.tail (Fin.cons x y : Fin (r + 1) → ℝ)))) =
        MellinGap.mk (p 0) x • S.T x (kerN r (Fin.tail p) y • S.vec (S.wg r a' y)) := by
    intro y
    rw [kerN_cons, Fin.cons_zero, Fin.tail_cons, (S.T x).map_smul, mul_smul]
  have h2 : ∫ y : Fin r → ℝ, kerN (r + 1) p (Fin.cons x y) •
      S.T ((Fin.cons x y : Fin (r + 1) → ℝ) 0)
        (S.vec (S.wg r a' (Fin.tail (Fin.cons x y : Fin (r + 1) → ℝ)))) =
      ∫ y : Fin r → ℝ, MellinGap.mk (p 0) x • S.T x (kerN r (Fin.tail p) y • S.vec (S.wg r a' y)) :=
    integral_congr_ae (Eventually.of_forall h1)
  rw [h2, integral_smul, ContinuousLinearMap.integral_comp_comm (S.T x) hphi]

/-! ### G3. The doubling -/

/-- **G3, THE DOUBLING**, for every first letter `b`:
`‖Φ(b, a'; p)‖² ≤ ‖mel T (p 0) (Φ(a'; tail p))‖ · ‖Φ(mul (adj b) b, a'; p)‖`. -/
theorem doubling (S : WordSystem K Gen ι) (hL : S.Laws) (hB : S.Bdd) (hA : S.AdjInner)
    (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι) (p : Fin (r + 1) → ℝ) :
    ‖S.Phi (r + 1) (Fin.cons b a') p‖ ^ 2 ≤
      ‖mel S.T (p 0) (S.Phi r a' (Fin.tail p))‖ *
        ‖S.Phi (r + 1) (Fin.cons (S.mul (S.adj b) b) a') p‖ := by
  have hA' : ∀ (a : ι) (P Q : Gen), inner ℂ (S.vec (S.pre a P)) (S.vec Q) =
      inner ℂ (S.vec P) (S.vec (S.pre (S.adj a) Q)) := hA
  have hFb := S.integrable_phi hL hB (r + 1) (Fin.cons b a') p
  have hFc := S.integrable_phi hL hB (r + 1) (Fin.cons (S.mul (S.adj b) b) a') p
  have hF1 := S.integrable_tail hL hB r a' p
  have hpair : inner ℂ (S.Phi (r + 1) (Fin.cons b a') p) (S.Phi (r + 1) (Fin.cons b a') p) =
      inner ℂ (mel S.T (p 0) (S.Phi r a' (Fin.tail p)))
        (S.Phi (r + 1) (Fin.cons (S.mul (S.adj b) b) a') p) := by
    rw [← S.integral_tail hL hB r a' p]
    refine inner_integral_integral_congr hFb hFb hF1 hFc fun t s ↦ ?_
    show inner ℂ (kerN (r + 1) p t • S.vec (S.wg (r + 1) (Fin.cons b a') t))
        (kerN (r + 1) p s • S.vec (S.wg (r + 1) (Fin.cons b a') s)) =
      inner ℂ (kerN (r + 1) p t • S.T (t 0) (S.vec (S.wg r a' (Fin.tail t))))
        (kerN (r + 1) p s • S.vec (S.wg (r + 1) (Fin.cons (S.mul (S.adj b) b) a') s))
    by_cases ht : 0 < t 0
    · have key : inner ℂ (S.vec (S.wg (r + 1) (Fin.cons b a') t))
          (S.vec (S.wg (r + 1) (Fin.cons b a') s)) =
          inner ℂ (S.T (t 0) (S.vec (S.wg r a' (Fin.tail t))))
            (S.vec (S.wg (r + 1) (Fin.cons (S.mul (S.adj b) b) a') s)) := by
        rw [S.wg_cons, S.wg_cons, S.wg_cons, hA', ← hL.vec_mul, hL.vec_shift ht]
      rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, key]
    · have hk : kerN (r + 1) p t = 0 := kerN_eq_zero p fun h ↦ ht (h 0)
      rw [hk]
      simp
  have h1 : inner ℂ (S.Phi (r + 1) (Fin.cons b a') p) (S.Phi (r + 1) (Fin.cons b a') p) =
      ((‖S.Phi (r + 1) (Fin.cons b a') p‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (mel S.T (p 0) (S.Phi r a' (Fin.tail p)))
    (S.Phi (r + 1) (Fin.cons (S.mul (S.adj b) b) a') p)
  rw [← hpair, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
  exact h2

/-- **G3 AS STAKED**: with `b_k = doubled (a 0) k`,
`‖Φ(b_k, tail a; p)‖² ≤ ‖mel T (p 0) (Φ(tail a; tail p))‖ · ‖Φ(b_{k+1}, tail a; p)‖`. -/
theorem doubling_doubled (S : WordSystem K Gen ι) (hL : S.Laws) (hB : S.Bdd) (hA : S.AdjInner)
    (r : ℕ) (a : Fin (r + 1 + 1) → ι) (p : Fin (r + 1) → ℝ) (k : ℕ) :
    ‖S.Phi (r + 1) (Fin.cons (S.doubled (a 0) k) (Fin.tail a)) p‖ ^ 2 ≤
      ‖mel S.T (p 0) (S.Phi r (Fin.tail a) (Fin.tail p))‖ *
        ‖S.Phi (r + 1) (Fin.cons (S.doubled (a 0) (k + 1)) (Fin.tail a)) p‖ :=
  S.doubling hL hB hA r (S.doubled (a 0) k) (Fin.tail a) p

/-- The doubling, iterated: `f₀^{2ⁿ} ≤ X^{2ⁿ − 1} f_n`. -/
theorem doubling_iter (S : WordSystem K Gen ι) (hL : S.Laws) (hB : S.Bdd) (hA : S.AdjInner)
    (r : ℕ) (b : ι) (a' : Fin (r + 1) → ι) (p : Fin (r + 1) → ℝ) (n : ℕ) :
    ‖S.Phi (r + 1) (Fin.cons b a') p‖ ^ (2 ^ n) ≤
      ‖mel S.T (p 0) (S.Phi r a' (Fin.tail p))‖ ^ (2 ^ n - 1) *
        ‖S.Phi (r + 1) (Fin.cons (S.doubled b n) a') p‖ :=
  iter_sq_le (g := fun k ↦ ‖S.Phi (r + 1) (Fin.cons (S.doubled b k) a') p‖)
    (fun k ↦ norm_nonneg _) (norm_nonneg _)
    (fun k ↦ S.doubling hL hB hA r (S.doubled b k) a' p) n

/-! ### G4. The Mellin inequality -/

/-- **G4, THE MELLIN INEQUALITY**: under the growth,
`‖Φ_r(a; p)‖ ≤ c · e^{πr/2} · ∏ ν (a j) · (o!)^β · (4 o (1 + |p|₁))^{β o r}`. -/
theorem mellin_bound (S : WordSystem K Gen ι) (hL : S.Laws) (hA : S.AdjInner)
    (hsym : IsSymm S.T) {ord : ι → ℕ} {nu : ι → ℝ} {c : ℝ} {β : ℕ}
    (hG : S.Growth ord nu c β) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι) (p : Fin r → ℝ),
      ‖S.Phi r a p‖ ≤ mellinBd c β r (∏ j, nu (a j)) (∑ j, ord (a j)) (∑ j, |p j|) := by
  intro r
  induction r with
  | zero =>
    intro a p
    have h := hG.norm_phi_le_apriori 0 a p
    rw [Fin.prod_univ_zero, one_mul] at h
    rw [mellinBd_zero]
    exact h
  | succ r ih =>
    intro a p
    obtain ⟨b, a', rfl⟩ : ∃ (b : ι) (a' : Fin (r + 1) → ι), a = Fin.cons b a' :=
      ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    rw [prod_cons_apply nu b a', sum_cons_apply ord b a', Fin.sum_univ_succ (fun j ↦ |p j|)]
    have hν' : 0 ≤ ∏ j, nu (a' j) := Finset.prod_nonneg fun j _ ↦ hG.nu_nonneg _
    have hs' : 0 ≤ ∑ j : Fin r, |p j.succ| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hc0 : 0 ≤ c := by linarith [hG.one_le]
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near
      (x := 1 + (|p 0| + ∑ j : Fin r, |p j.succ|)) (y := (2 : ℝ))
      (by linarith [abs_nonneg (p 0)]) (by norm_num)
    have hN1 : 1 + (|p 0| + ∑ j : Fin r, |p j.succ|) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
      push_cast
      exact hn2.le
    have hN2 : ((2 ^ (n + 1) : ℕ) : ℝ) ≤ 2 * (1 + (|p 0| + ∑ j : Fin r, |p j.succ|)) := by
      push_cast
      rw [pow_succ]
      linarith
    have hX : ‖mel S.T (p 0) (S.Phi r a' (Fin.tail p))‖ ≤
        mellinBd c β r (∏ j, nu (a' j)) (∑ j, ord (a' j)) (∑ j : Fin r, |p j.succ|) :=
      (norm_mel_le hL.semi hsym _ _).trans (ih a' (Fin.tail p))
    have hfN : ‖S.Phi (r + 1) (Fin.cons (S.doubled b (n + 1)) a') p‖ ≤
        Real.exp (Real.pi * (|p 0| + ∑ j : Fin r, |p j.succ|) / 2) *
          (c * (nu b ^ 2 ^ (n + 1) * ∏ j, nu (a' j)) *
            (((2 ^ (n + 1) * ord b + ∑ j, ord (a' j)).factorial : ℕ) : ℝ) ^ β) := by
      have h := hG.norm_phi_le_apriori (r + 1) (Fin.cons (S.doubled b (n + 1)) a') p
      rw [prod_cons_apply nu, sum_cons_apply ord, hG.ord_doubled] at h
      refine h.trans ?_
      have hgam := prod_inv_norm_gam_le p
      rw [Fin.sum_univ_succ (fun j ↦ |p j|)] at hgam
      have hnu := hG.nu_doubled b (n + 1)
      have hnd := hG.nu_nonneg (S.doubled b (n + 1))
      exact mul_le_mul hgam
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnu hν') hc0)
          (by positivity))
        (by positivity) (Real.exp_pos _).le
    exact mellinBd_step hG.one_le (hG.nu_nonneg b) hν' (abs_nonneg _) hs' hN1 hN2
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (S.doubling_iter hL hG.bdd hA r b a' p (n + 1)) hX hfN

/-! ### G5. Without the growth -/

/-- **G5, WITHOUT THE GROWTH**: if the vector of every word is bounded over the gaps, then for
every word and every `ε > 0` the transform is at most `C e^{ε |p|₁}`. -/
theorem mellin_bound_of_bdd (S : WordSystem K Gen ι) (hL : S.Laws) (hB : S.Bdd)
    (hA : S.AdjInner) (hsym : IsSymm S.T) :
    ∀ (r : ℕ) (a : Fin (r + 1) → ι) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, ∀ p : Fin r → ℝ, ‖S.Phi r a p‖ ≤ C * Real.exp (ε * ∑ j, |p j|) := by
  intro r
  induction r with
  | zero =>
    intro a ε _
    obtain ⟨C, hC⟩ := hB 0 a
    refine ⟨C, fun p ↦ ?_⟩
    have h : ‖S.Phi 0 a p‖ ≤ (∏ j, ‖gam (p j)‖⁻¹) * C := norm_integral_kerN_smul_le p hC
    rw [Fin.prod_univ_zero, one_mul] at h
    rw [Fin.sum_univ_zero, mul_zero, Real.exp_zero, mul_one]
    exact h
  | succ r ih =>
    intro a ε hε
    obtain ⟨b, a', rfl⟩ : ∃ (b : ι) (a' : Fin (r + 1) → ι), a = Fin.cons b a' :=
      ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    obtain ⟨C', hC'⟩ := ih a' (ε / 2) (by positivity)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Real.pi / ε < (2 : ℝ) ^ n :=
      pow_unbounded_of_one_lt _ (by norm_num)
    obtain ⟨Cn, hCn⟩ := hB (r + 1) (Fin.cons (S.doubled b n) a')
    refine ⟨max 1 C' * max 1 Cn, fun p ↦ ?_⟩
    rw [Fin.sum_univ_succ (fun j ↦ |p j|)]
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = |p 0| + ∑ j : Fin r, |p j.succ| := ⟨_, rfl⟩
    have hs' : ∑ j : Fin r, |p j.succ| ≤ s := by
      rw [hs]
      linarith [abs_nonneg (p 0)]
    have hs0 : 0 ≤ s := by
      rw [hs]
      exact add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    rw [← hs]
    have hA1 : (1 : ℝ) ≤ max 1 C' := le_max_left _ _
    have hB1 : (1 : ℝ) ≤ max 1 Cn := le_max_left _ _
    have hA0 : (0 : ℝ) ≤ max 1 C' := by linarith
    have hB0 : (0 : ℝ) ≤ max 1 Cn := by linarith
    obtain ⟨e₁, he₁⟩ : ∃ e₁ : ℝ, e₁ = Real.exp (ε / 2 * s) := ⟨_, rfl⟩
    have he1 : 1 ≤ e₁ := by
      rw [he₁]
      exact Real.one_le_exp (by positivity)
    have he0 : 0 ≤ e₁ := by linarith
    -- the transform of the tail
    have hX : ‖mel S.T (p 0) (S.Phi r a' (Fin.tail p))‖ ≤ max 1 C' * e₁ := by
      refine (norm_mel_le hL.semi hsym _ _).trans ((hC' (Fin.tail p)).trans ?_)
      have h1 : Real.exp (ε / 2 * ∑ j : Fin r, |Fin.tail p j|) ≤ e₁ := by
        rw [he₁]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs' (by positivity))
      exact mul_le_mul (le_max_right _ _) h1 (Real.exp_pos _).le hA0
    -- the last term of the doubling
    have hfn : ‖S.Phi (r + 1) (Fin.cons (S.doubled b n) a') p‖ ≤
        max 1 C' * e₁ * (max 1 Cn * e₁) ^ (2 ^ n) := by
      have h : ‖S.Phi (r + 1) (Fin.cons (S.doubled b n) a') p‖ ≤
          (∏ j, ‖gam (p j)‖⁻¹) * Cn := norm_integral_kerN_smul_le p hCn
      have hgam := prod_inv_norm_gam_le p
      rw [Fin.sum_univ_succ (fun j ↦ |p j|), ← hs] at hgam
      have hprod0 : 0 ≤ ∏ j, ‖gam (p j)‖⁻¹ :=
        Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (norm_nonneg _)
      have hpi : Real.exp (Real.pi * s / 2) ≤ e₁ ^ (2 ^ n) := by
        rw [he₁, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have h1 : Real.pi ≤ (2 : ℝ) ^ n * ε := by
          have h2 := hn.le
          rwa [div_le_iff₀ hε] at h2
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) hs0]
      have hBN : max 1 Cn ≤ max 1 Cn ^ (2 ^ n) := le_self_pow₀ hB1 (by positivity)
      calc ‖S.Phi (r + 1) (Fin.cons (S.doubled b n) a') p‖
          ≤ (∏ j, ‖gam (p j)‖⁻¹) * Cn := h
        _ ≤ (∏ j, ‖gam (p j)‖⁻¹) * max 1 Cn :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hprod0
        _ ≤ Real.exp (Real.pi * s / 2) * max 1 Cn := mul_le_mul_of_nonneg_right hgam hB0
        _ ≤ e₁ ^ (2 ^ n) * max 1 Cn ^ (2 ^ n) :=
            mul_le_mul hpi hBN hB0 (by positivity)
        _ = 1 * 1 * (max 1 Cn * e₁) ^ (2 ^ n) := by ring
        _ ≤ max 1 C' * e₁ * (max 1 Cn * e₁) ^ (2 ^ n) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hA1 he1 zero_le_one hA0) (by positivity)
    have hfin := le_of_pow_step (Nat.one_le_two_pow (n := n)) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (mul_nonneg hA0 he0) (mul_nonneg hB0 he0)
      (S.doubling_iter hL hB hA r b a' p n) hX hfn
    refine hfin.trans (le_of_eq ?_)
    have hee : e₁ * e₁ = Real.exp (ε * s) := by
      rw [he₁, ← Real.exp_add]
      congr 1
      ring
    calc max 1 C' * e₁ * (max 1 Cn * e₁) = max 1 C' * max 1 Cn * (e₁ * e₁) := by ring
      _ = max 1 C' * max 1 Cn * Real.exp (ε * s) := by rw [hee]

end WordSystem

end

end Aperanton.MellinGap

#print axioms Aperanton.MellinGap.mellinBd_step
#print axioms Aperanton.MellinGap.integral_fin_succ
#print axioms Aperanton.MellinGap.continuousOn_semi
#print axioms Aperanton.MellinGap.inner_integral_integral_congr
#print axioms Aperanton.MellinGap.WordSystem.integral_tail
#print axioms Aperanton.MellinGap.WordSystem.doubling
#print axioms Aperanton.MellinGap.WordSystem.doubling_doubled
#print axioms Aperanton.MellinGap.WordSystem.doubling_iter
#print axioms Aperanton.MellinGap.WordSystem.mellin_bound
#print axioms Aperanton.MellinGap.WordSystem.mellin_bound_of_bdd
