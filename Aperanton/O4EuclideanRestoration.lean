/-
  Aperanton/O4EuclideanRestoration.lean -- ΔΙΟΡΘΩΣΙΣ (`diorthosis` / `ymlg_`), Module 1:
    Exact 4D Hyperoctahedral Symmetry Group `B_4 = S_4 ⋉ (±1)^4` (`|B_4| = 384`),
    Unique Leading Spin-4 Hypercubic Harmonic Anisotropy Polynomial
    `I_4(x) = ∑_{μ=0}^3 x_μ^4 - (1/2) (∑_{μ=0}^3 x_μ^2)^2`,
    Rung-13 Symanzik `O(a_m^2)` Rotational Defect Contraction (`169^{-m} → 0`), and
    Continuum `O(4)` Euclidean Invariance Transfer.

  Serves: `DOCS/III-DIORTHOSIS-THE-CONTINUUM-WIGHTMAN-RESTORATION-PREREGISTRATION.md`,
          `STDLIB/scripts/diorthosis_gate.sh`.
  Honest Scope Boundary (Law 51):
    Classical mathematics (Weyl hyperoctahedral group, 4D harmonic polynomials, Symanzik
    `O(a^2)` scaling) carries `W = 0`. `continuum_o4_invariance_of_vanishing_anisotropy`
    takes the pointwise continuum limit `hlim` and the `O(a_m^2)` rotational defect bound
    `hrot_decay` as explicit hypotheses.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.MassGapChain

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.O4Restoration

open Filter Topology Matrix Finset

/-- The 4D hyperoctahedral lattice symmetry group carrier `B_4 = S_4 × ({0,1,2,3} → Bool)`
    of axis permutations and coordinate reflections (`|B_4| = 24 × 16 = 384`). -/
abbrev HyperoctahedralPerm4 : Type := Equiv.Perm (Fin 4) × (Fin 4 → Bool)

/-- Signed-permutation action of `HyperoctahedralPerm4` on `ℝ^4`. -/
def actHyperoctahedral4 (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ => (if g.2 μ then (-1 : ℝ) else 1) * x (g.1 μ)

/-- Squared Euclidean norm `‖x‖^2 = ∑_{μ=0}^3 x_μ^2` on `ℝ^4`. -/
def normSq4 (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, (x μ) ^ 2

/-- Unique leading `B_4`-invariant degree-4 harmonic anisotropy polynomial in `d = 4`:
    `I_4(x) = ∑_{μ=0}^3 x_μ^4 - (1/2) (∑_{μ=0}^3 x_μ^2)^2`. -/
noncomputable def spin4Harmonic4D (x : Fin 4 → ℝ) : ℝ :=
  (∑ μ : Fin 4, (x μ) ^ 4) - (1 / 2 : ℝ) * (normSq4 x) ^ 2

/-- Rung-13 Symanzik `O(a_m^2)` rotational anisotropy envelope `C_rot * (a_UV / 13^m)^2`. -/
noncomputable def symanzikAnisotropyBound (C_rot a_UV : ℝ) (m : ℕ) : ℝ :=
  C_rot * (a_UV / (13 : ℝ) ^ m) ^ 2

/-- Exact order `|B_4| = 4! * 2^4 = 384` proved algebraically without `native_decide`. -/
theorem card_hyperoctahedralPerm4 : Fintype.card HyperoctahedralPerm4 = 384 := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num [Nat.factorial]

/-- `normSq4` is invariant under every signed axis permutation in `HyperoctahedralPerm4`. -/
theorem normSq4_actHyperoctahedral4 (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ) :
    normSq4 (actHyperoctahedral4 g x) = normSq4 x := by
  unfold normSq4 actHyperoctahedral4
  have hsign : ∀ μ : Fin 4,
      ((if g.2 μ then (-1 : ℝ) else 1) * x (g.1 μ)) ^ 2 = (x (g.1 μ)) ^ 2 := by
    intro μ
    cases g.2 μ <;> simp
  simp_rw [hsign]
  exact Equiv.sum_comp g.1 (fun μ : Fin 4 => (x μ) ^ 2)

/-- `spin4Harmonic4D` is invariant under every signed axis permutation in `HyperoctahedralPerm4`. -/
theorem spin4Harmonic4D_actHyperoctahedral4 (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ) :
    spin4Harmonic4D (actHyperoctahedral4 g x) = spin4Harmonic4D x := by
  unfold spin4Harmonic4D
  rw [normSq4_actHyperoctahedral4]
  congr 1
  unfold actHyperoctahedral4
  have hsign4 : ∀ μ : Fin 4,
      ((if g.2 μ then (-1 : ℝ) else 1) * x (g.1 μ)) ^ 4 = (x (g.1 μ)) ^ 4 := by
    intro μ
    cases g.2 μ
    · simp
    · simp; ring
  simp_rw [hsign4]
  exact Equiv.sum_comp g.1 (fun μ : Fin 4 => (x μ) ^ 4)

/-- `normSq4` is invariant under the full continuous orthogonal group `O(4)`. -/
theorem normSq4_orthogonal_mulVec (R : Matrix.orthogonalGroup (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    normSq4 (Matrix.mulVec R.1 x) = normSq4 x := by
  have hstar : star R.1 = R.1.transpose := by
    ext i j
    simp
  have horth : R.1.transpose * R.1 = 1 := by
    have hmem := (Unitary.mem_iff.mp R.2).1
    rwa [hstar] at hmem
  have hpoly : normSq4 (Matrix.mulVec R.1 x) =
      ∑ i : Fin 4, x i * (Matrix.mulVec (R.1.transpose * R.1) x i) := by
    simp only [normSq4, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four]
    ring
  rw [hpoly, horth]
  simp [normSq4, sq]

/-- Complete `B_4`-invariance, formal 4D harmonicity (`Δ I_4 = 0`), and `S^3` non-`O(4)`-invariance
    witness (`I_4(1,0,0,0) = 1/2` vs `I_4(1/2,1/2,1/2,1/2) = -1/4` at `‖x‖^2 = 1`). -/
theorem hyperoctahedral4_invariance_and_harmonic_anisotropy :
    (∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      normSq4 (actHyperoctahedral4 g x) = normSq4 x) ∧
    (∀ (g : HyperoctahedralPerm4) (x : Fin 4 → ℝ),
      spin4Harmonic4D (actHyperoctahedral4 g x) = spin4Harmonic4D x) ∧
    (∀ x : Fin 4 → ℝ,
      (∑ μ : Fin 4, (12 * (x μ) ^ 2 - (1 / 2 : ℝ) * (4 * normSq4 x + 8 * (x μ) ^ 2))) = 0) ∧
    (normSq4 (fun μ : Fin 4 => if μ = 0 then (1 : ℝ) else 0) = 1 ∧
      normSq4 (fun _ : Fin 4 => (1 / 2 : ℝ)) = 1 ∧
      spin4Harmonic4D (fun μ : Fin 4 => if μ = 0 then (1 : ℝ) else 0) = 1 / 2 ∧
      spin4Harmonic4D (fun _ : Fin 4 => (1 / 2 : ℝ)) = -(1 / 4)) := by
  refine ⟨normSq4_actHyperoctahedral4, spin4Harmonic4D_actHyperoctahedral4, ?_, ?_⟩
  · intro x
    unfold normSq4
    simp only [Fin.sum_univ_four]
    ring
  · unfold spin4Harmonic4D normSq4
    simp only [Fin.sum_univ_four]
    norm_num

/-- Rung-13 `O(a_m^2)` Symanzik contraction: each decimation divides the rotational anisotropy
    bound by `13^2 = 169`, sending `symanzikAnisotropyBound C_rot a_UV m → 0` as `m → ∞`. -/
theorem symanzik_rung13_anisotropy_contraction (C_rot a_UV : ℝ) :
    (∀ m : ℕ, symanzikAnisotropyBound C_rot a_UV (m + 1) =
      symanzikAnisotropyBound C_rot a_UV m / 169) ∧
    Filter.Tendsto (symanzikAnisotropyBound C_rot a_UV) Filter.atTop (nhds 0) := by
  refine ⟨?_, ?_⟩
  · intro m
    unfold symanzikAnisotropyBound
    have h13 : (13 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [h13]
    ring
  · have heq : symanzikAnisotropyBound C_rot a_UV =
        fun m : ℕ => (C_rot * a_UV ^ 2) * ((1 / 169 : ℝ) ^ m) := by
      ext m
      unfold symanzikAnisotropyBound
      have h169 : ((13 : ℝ) ^ m) ^ 2 = (169 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul]
        norm_num
      rw [div_pow, h169, one_div, inv_pow]
      ring
    rw [heq]
    have hpow : Filter.Tendsto (fun m : ℕ => (1 / 169 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow

/-- Continuum `O(4)` restoration from pointwise rung convergence and `O(a_m^2)` rotational defect
    decay along the `L = 13` blocking cascade. -/
theorem continuum_o4_invariance_of_vanishing_anisotropy
    (S_lat : ℕ → (Fin 4 → ℝ) → ℝ) (S_cont : (Fin 4 → ℝ) → ℝ)
    (C_rot a_UV : ℝ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (hlim : ∀ x : Fin 4 → ℝ, Filter.Tendsto (fun m : ℕ => S_lat m x) Filter.atTop (nhds (S_cont x)))
    (hrot_decay : ∀ (x : Fin 4 → ℝ) (m : ℕ),
      |S_lat m (Matrix.mulVec R.1 x) - S_lat m x| ≤
        symanzikAnisotropyBound C_rot a_UV m * (normSq4 x) ^ 2) :
    ∀ x : Fin 4 → ℝ, S_cont (Matrix.mulVec R.1 x) = S_cont x := by
  intro x
  have hdiff_lim : Filter.Tendsto
      (fun m : ℕ => S_lat m (Matrix.mulVec R.1 x) - S_lat m x)
      Filter.atTop (nhds (S_cont (Matrix.mulVec R.1 x) - S_cont x)) :=
    (hlim (Matrix.mulVec R.1 x)).sub (hlim x)
  have hzero_env : Filter.Tendsto
      (fun m : ℕ => symanzikAnisotropyBound C_rot a_UV m * (normSq4 x) ^ 2)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (symanzik_rung13_anisotropy_contraction C_rot a_UV).2.mul_const ((normSq4 x) ^ 2)
  have habs_zero : Filter.Tendsto
      (fun m : ℕ => |S_lat m (Matrix.mulVec R.1 x) - S_lat m x|)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun m => hrot_decay x m) hzero_env
  have hdiff_zero : Filter.Tendsto
      (fun m : ℕ => S_lat m (Matrix.mulVec R.1 x) - S_lat m x)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using habs_zero
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff_zero)

/-- Direct weld to `Aperanton.EuclideanDatum`: every observable expectation on a continuum
    `EuclideanDatum` is invariant under the full continuous `O(4)` rotation action `𝔇.rot R`. -/
theorem o4_datum_expectation_invariant
    (𝔇 : Aperanton.EuclideanDatum) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (a : 𝔇.Obs) :
    𝔇.ev (𝔇.rot R a) = 𝔇.ev a :=
  𝔇.ev_rot R a

#print axioms card_hyperoctahedralPerm4
#print axioms normSq4_actHyperoctahedral4
#print axioms spin4Harmonic4D_actHyperoctahedral4
#print axioms normSq4_orthogonal_mulVec
#print axioms hyperoctahedral4_invariance_and_harmonic_anisotropy
#print axioms symanzik_rung13_anisotropy_contraction
#print axioms continuum_o4_invariance_of_vanishing_anisotropy
#print axioms o4_datum_expectation_invariant

end Aperanton.O4Restoration
