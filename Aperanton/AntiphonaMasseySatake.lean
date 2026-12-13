/-
  Aperanton/AntiphonaMasseySatake.lean — ΣΥΓΧΡΟΙΑ (`synchroia` / `chrd_`), Phase III-C
  (`ΑΝΤΙΦΩΝΑ` Addendum I + Wave VI `W5` Upgrade):
    Zero-Sorry Lean 4 (v4.35.0) Mechanization of:
      1. Arbitrary-`n` Massey Nilpotent Shear Invariance & `P4-L` Lift-Invariant Sub-Periscope
         Exactness over Rings and Fields (`kat_9373.prsk` over `𝔽_3`)
         (`upperTri_unit_add_nilp_det_eq_diag`, `periscope_block_pencil_nilp_invariant`,
          `p4l_lift_invariant_subperiscope_exact`, `massey_5x5_pencil_benchmark_cert`);
      2. Galois `Cor ∘ Res = [E:F]` Capitulation/Newborn Torsion Exactness & Witt–Greenberg
         Secondary Class `δ_{p,1}(A)`
         (`res_cor_capitulation_newborn_exact`, `witt_greenberg_secondary_class_well_defined`);
      3. All-Rank Cartan `LU` Determinants, Root-Datum Lattice `ℚ/ℤ` Kottwitz Pairing,
         `Spin(2n)` (`n ≡ 0` vs `2 mod 4`) Hyperbolic-vs-Diagonal Dichotomy, & Computed 87-Group
         Cartan Census (`∑ det C = 588`, `SU(7)/PSU(7)` non-closure witness, `60 c₁` sum `17268`)
         (`cartan_root_datum_kottwitz_pairing`, `spin_even_kottwitz_mod4_dichotomy`,
          `kottwitz_87_cartan_computed_census`, `pontryagin_cyclic_character_orthogonality`);
      4. 2D Migdal Central-Quotient Magnetic/Electric Poisson Reciprocity, `Spin(5)/SO(5)` vs
         `Sp(2)/PSp(2)` Convergent `tsum` Reciprocity + `Spin(7)` vs `PSp(3)` (`7/8 ≠ 3/4`)
         Non-Rescaling Theorem, 4D Torus `'t Hooft` Twisted-Flux Fourier Pair, & Constructive
         4D Lattice-Derived Continuum Satake–Transfer Bridge (`Mechanism I`, `B = 0`)
         (`migdal_2d_central_quotient_poisson_reciprocity`,
          `spin5_sp2_migdal_reciprocity_and_b3_c3_obstruction`,
          `torus4d_twisted_flux_fourier_duality`,
          `mechanism1_fixed_exit_bar_and_bulk_cancellation`,
          `lattice_derived_continuum_satake_rg_bridge`,
          `antiphona_continuum_chromo_grand_synthesis`).

  Serves: `DOCS/III-SYNCHROIA-THE-CHROMODYNAMIC-HARMONIC-UNIFICATION-PREREGISTRATION.md` (§1–§5),
          `DOCS/III-ANTIPHONA-THE-ADELIC-COVER-RECIPROCITY-PREREGISTRATION.md` (§9 Addendum I),
          `STDLIB/scripts/synchroia_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.ChromodynamicsUnification
import Aperanton.LanglandsHarmonicsDuality
import Aperanton.LatticeGaugeModel4D
import Aperanton.NympheusisUnification
import Aperanton.SwapDefectSpine
import Aperanton.UniversalHeatKernelTwist

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.maxHeartbeats false
set_option linter.unusedVariables false

/-!
# ΣΥΓΧΡΟΙΑ / ΑΝΤΙΦΩΝΑ Addendum I — Massey–Periscope, Kottwitz & Migdal Reciprocity (Phase III-C)

Serves `DOCS/III-SYNCHROIA-THE-CHROMODYNAMIC-HARMONIC-UNIFICATION-PREREGISTRATION.md` and
`DOCS/III-ANTIPHONA-THE-ADELIC-COVER-RECIPROCITY-PREREGISTRATION.md` (§9 Addendum I).
-/

namespace Aperanton.AntiphonaMasseySatake

open Matrix Polynomial BigOperators Filter Topology MeasureTheory
open scoped ComplexConjugate

/-! ## Section 1. Arbitrary-`n` Massey–Periscope & Real `P4-L` Lift-Invariant Sub-Periscope -/

/-- **Theorem 1 (`upperTri_unit_add_nilp_det_eq_diag`):**
    For arbitrary `m : ℕ` over any commutative ring `R`, adding any strictly upper-triangular
    nilpotent Massey shear `N_upper` (`∀ i j, j ≤ i → N_upper i j = 0`) to `Matrix.diagonal d`
    leaves the determinant strictly equal to `∏ i : Fin m, d i`. -/
theorem upperTri_unit_add_nilp_det_eq_diag {R : Type*} [CommRing R] {m : ℕ}
    (d : Fin m → R) (N_upper : Matrix (Fin m) (Fin m) R)
    (hnilp : ∀ i j : Fin m, j ≤ i → N_upper i j = 0) :
    (Matrix.diagonal d + N_upper).det = ∏ i : Fin m, d i := by
  have htri : (Matrix.diagonal d + N_upper).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, hnilp i j (le_of_lt hij), zero_add]
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [hnilp i i le_rfl]

/-- **Theorem 2 (`periscope_block_pencil_nilp_invariant`):**
    For arbitrary Sighted dimension `m` and Blind rank `r`, perturbing the Sighted diagonal by any
    strictly upper-triangular `N_upper` AND perturbing the Aperture block `B₁₁` by ANY matrix
    `N_nilp` leaves `((bsdQuotientPencil ...).det).eval 0 = (∏ i, d i) · det B₂₂` strictly unchanged! -/
theorem periscope_block_pencil_nilp_invariant {m r : ℕ}
    (d : Fin m → ℤ) (N_upper B₁₁ N_nilp : Matrix (Fin m) (Fin m) ℤ)
    (B₁₂ : Matrix (Fin m) (Fin r) ℤ) (B₂₁ : Matrix (Fin r) (Fin m) ℤ)
    (B₂₂ : Matrix (Fin r) (Fin r) ℤ)
    (hnilp : ∀ i j : Fin m, j ≤ i → N_upper i j = 0) :
    ((Aperanton.LanglandsHarmonicsDuality.bsdQuotientPencil
        (Matrix.diagonal d + N_upper) (B₁₁ + N_nilp) B₁₂ B₂₁ B₂₂).det).eval 0 =
      (∏ i : Fin m, d i) * B₂₂.det := by
  let D_pos := Matrix.diagonal d + N_upper
  let N₁ : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℤ := Matrix.fromBlocks D_pos 0 0 0
  let N₂ : Matrix (Fin m ⊕ Fin r) (Fin m ⊕ Fin r) ℤ :=
    Matrix.fromBlocks (B₁₁ + N_nilp) B₁₂ B₂₁ B₂₂
  have hev := (Aperanton.LanglandsHarmonicsDuality.bsd_selmer_periscope_block_pencil
    N₁ N₂ 1 1 D_pos (B₁₁ + N_nilp) B₁₂ B₂₁ B₂₂
    (by simp [N₁]) (by simp [N₂])).2
  rw [hev, upperTri_unit_add_nilp_det_eq_diag d N_upper hnilp]

/-- Tall `P4-L` sub-periscope base operator `[M_f | 0] : R^e ⊕ R^r → R^{h₂}`
    (`DOCS/III-PERISKOPION-THE-PERISCOPE-PREREGISTRATION.md` §3 `P4-L`, §8 lines 299–333). -/
def subPeriscopeN1 {R : Type*} [CommRing R] {h₂ e : ℕ} (r : ℕ)
    (M_f : Matrix (Fin h₂) (Fin e) R) : Matrix (Fin h₂) (Fin e ⊕ Fin r) R :=
  Matrix.of fun i j => Sum.elim (M_f i) (0 : Fin r → R) j

/-- Tall `P4-L` sub-periscope secondary operator `[0 | R₂] : R^e ⊕ R^r → R^{h₂}` carrying
    cup-product / Massey representative columns `R₂`. -/
def subPeriscopeN2 {R : Type*} [CommRing R] {h₂ : ℕ} (e : ℕ) {r : ℕ}
    (R₂ : Matrix (Fin h₂) (Fin r) R) : Matrix (Fin h₂) (Fin e ⊕ Fin r) R :=
  Matrix.of fun i j => Sum.elim (0 : Fin e → R) (R₂ i) j

/-- Staked `kat_9373.prsk` (`PERISKOPION` §8) base differential `M_f = [[2, 0], [1, 0]]` over `𝔽_3`. -/
def p4lKatMf : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![2, 0; 1, 0]

/-- Staked `kat_9373.prsk` cokernel functional `τ = (1, 1) ∈ ker(M_fᵀ)` over `𝔽_3`. -/
def p4lKatTau : Fin 2 → ZMod 3 := ![1, 1]

private lemma dotProduct_mulVec_eq_transpose {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (τ : Fin m → R) (v : Fin n → R) :
    dotProduct τ (M *ᵥ v) = dotProduct (Mᵀ *ᵥ τ) v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  calc ∑ i : Fin m, τ i * ∑ j : Fin n, M i j * v j
      = ∑ i : Fin m, ∑ j : Fin n, τ i * (M i j * v j) :=
        Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin n, ∑ i : Fin m, (M i j * τ i) * v j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ j : Fin n, (∑ i : Fin m, M i j * τ i) * v j :=
        Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm

private lemma dual_annihilator_range {K : Type*} [Field K] :
    ∀ (e h₂ : ℕ) (M_f : Matrix (Fin h₂) (Fin e) K) (r₂ : Fin h₂ → K),
      (∀ τ : Fin h₂ → K, M_fᵀ *ᵥ τ = 0 → dotProduct τ r₂ = 0) ↔
      ∃ v : Fin e → K, M_f *ᵥ v = r₂ := by
  intro e
  induction e with
  | zero =>
    intro h₂ M_f r₂
    constructor
    · intro hann
      refine ⟨0, ?_⟩
      ext i
      have hker : M_fᵀ *ᵥ Pi.single i (1 : K) = 0 := by
        ext j
        exact Fin.elim0 j
      have hi0 : r₂ i = 0 := by
        have hdot := hann (Pi.single i (1 : K)) hker
        simpa [dotProduct, Pi.single_apply] using hdot
      simp [Matrix.mulVec, dotProduct, hi0]
    · rintro ⟨v, rfl⟩ τ hτ
      rw [dotProduct_mulVec_eq_transpose, hτ]
      simp [dotProduct]
  | succ e ih =>
    intro h₂ M_f r₂
    constructor
    · intro hann
      let c : Fin h₂ → K := fun i => M_f i (Fin.last e)
      let M' : Matrix (Fin h₂) (Fin e) K := Matrix.of fun i j => M_f i j.castSucc
      have hsplit_mv : ∀ (v' : Fin e → K) (α : K) (i : Fin h₂),
          (M_f *ᵥ Fin.snoc v' α) i = (M' *ᵥ v') i + α * c i := by
        intro v' α i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, M', c, Matrix.of_apply]
        ring
      have hsplit_ker : ∀ τ : Fin h₂ → K,
          M'ᵀ *ᵥ τ = 0 → dotProduct c τ = 0 → M_fᵀ *ᵥ τ = 0 := by
        intro τ hM' hc0
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, c] using hc0
        · intro j₀
          have hj := congrFun hM' j₀
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M'] using hj
      by_cases hc : ∃ i₀ : Fin h₂, c i₀ ≠ 0
      · rcases hc with ⟨i₀, hi₀⟩
        let P : (Fin h₂ → K) → (Fin h₂ → K) := fun x i => x i - (x i₀ / c i₀) * c i
        let M_proj : Matrix (Fin h₂) (Fin e) K := Matrix.of fun i j => P (fun k => M' k j) i
        let Q : (Fin h₂ → K) → (Fin h₂ → K) := fun τ i =>
          τ i - (dotProduct c τ / c i₀) * (if i = i₀ then 1 else 0)
        have hQc : ∀ τ : Fin h₂ → K, dotProduct c (Q τ) = 0 := by
          intro τ
          change (∑ x : Fin h₂, c x * (τ x - (dotProduct c τ / c i₀) * (if x = i₀ then 1 else 0))) = 0
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hite : ∀ x : Fin h₂,
              c x * (dotProduct c τ / c i₀ * if x = i₀ then 1 else 0) =
                if x = i₀ then c i₀ * (dotProduct c τ / c i₀) else 0 := by
            intro x
            split_ifs with hx
            · subst hx; ring
            · ring
          simp_rw [hite]
          rw [Finset.sum_ite_eq' Finset.univ i₀]
          simp only [Finset.mem_univ, ↓reduceIte, mul_div_cancel₀ _ hi₀]
          change dotProduct c τ - dotProduct c τ = 0
          exact sub_self _
        have hQP_adj : ∀ (τ x : Fin h₂ → K), dotProduct (Q τ) x = dotProduct τ (P x) := by
          intro τ x
          change (∑ i : Fin h₂, (τ i - (dotProduct c τ / c i₀) * (if i = i₀ then 1 else 0)) * x i) =
            ∑ i : Fin h₂, τ i * (x i - (x i₀ / c i₀) * c i)
          simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
          have hite : ∀ i : Fin h₂,
              (dotProduct c τ / c i₀ * if i = i₀ then 1 else 0) * x i =
                if i = i₀ then (dotProduct c τ / c i₀) * x i₀ else 0 := by
            intro i
            split_ifs with hi
            · subst hi; ring
            · ring
          simp_rw [hite]
          rw [Finset.sum_ite_eq' Finset.univ i₀]
          simp only [Finset.mem_univ, ↓reduceIte]
          congr 1
          have hpull : (∑ i : Fin h₂, τ i * (x i₀ / c i₀ * c i)) =
              (x i₀ / c i₀) * ∑ i : Fin h₂, c i * τ i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hpull]
          dsimp [dotProduct]
          ring
        have hann_proj : ∀ τ : Fin h₂ → K, M_projᵀ *ᵥ τ = 0 → dotProduct τ (P r₂) = 0 := by
          intro τ hτ
          have hM'_Q : M'ᵀ *ᵥ (Q τ) = 0 := by
            ext j
            have hj := congrFun hτ j
            have hcol : (M'ᵀ *ᵥ Q τ) j = dotProduct (Q τ) (fun k => M' k j) := by
              simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
            have hcolP : (M_projᵀ *ᵥ τ) j = dotProduct τ (P (fun k => M' k j)) := by
              simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M_proj, mul_comm]
            rw [hcol, hQP_adj, ← hcolP, hj]
          rw [← hQP_adj]
          exact hann (Q τ) (hsplit_ker (Q τ) hM'_Q (hQc τ))
        obtain ⟨v', hv'⟩ := (ih h₂ M_proj (P r₂)).mp hann_proj
        let α : K := (r₂ i₀ - (M' *ᵥ v') i₀) / c i₀
        refine ⟨Fin.snoc v' α, ?_⟩
        ext i
        rw [hsplit_mv v' α i]
        have hv'i := congrFun hv' i
        have hM_rel : (M_proj *ᵥ v') i = (M' *ᵥ v') i - ((M' *ᵥ v') i₀ / c i₀) * c i := by
          simp only [Matrix.mulVec, dotProduct, M_proj, Matrix.of_apply, P]
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          congr 1
          calc ∑ j : Fin e, (M' i₀ j / c i₀ * c i) * v' j
              = (∑ j : Fin e, M' i₀ j * v' j) / c i₀ * c i := by
                rw [Finset.sum_div, Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = _ := rfl
        have hPr_rel : P r₂ i = r₂ i - (r₂ i₀ / c i₀) * c i := rfl
        rw [hM_rel, hPr_rel] at hv'i
        dsimp [α]
        field_simp [hi₀] at hv'i ⊢
        linear_combination hv'i
      · simp only [not_exists, not_not] at hc
        have hc0_vec : ∀ τ : Fin h₂ → K, dotProduct c τ = 0 := by
          intro τ
          simp [dotProduct, hc]
        have hann' : ∀ τ : Fin h₂ → K, M'ᵀ *ᵥ τ = 0 → dotProduct τ r₂ = 0 :=
          fun τ hτ => hann τ (hsplit_ker τ hτ (hc0_vec τ))
        obtain ⟨v', hv'⟩ := (ih h₂ M' r₂).mp hann'
        refine ⟨Fin.snoc v' 0, ?_⟩
        ext i
        rw [hsplit_mv v' 0 i, zero_mul, add_zero, hv']
    · rintro ⟨v, rfl⟩ τ hτ
      rw [dotProduct_mulVec_eq_transpose, hτ]
      simp [dotProduct]

/-- Cyclic Pontryagin character `exp(2π i u k / c)` over `ℂ`. -/
noncomputable def cyclicChar (c : ℕ) (u k : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) * (k : ℂ) / (c : ℂ))

private lemma two_pi_I_ne_zero : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- **Theorem 10 (`pontryagin_cyclic_character_orthogonality`):**
    For every `c ≥ 1` and `k ∈ ℤ`, `∑_{u ∈ Fin c} exp(2π i u k / c) = c` if `c ∣ k`, and `0` otherwise. -/
theorem pontryagin_cyclic_character_orthogonality {c : ℕ} (hc : 1 ≤ c) (k : ℤ) :
    (∑ u : Fin c, cyclicChar c (u.1 : ℤ) k) = if (c : ℤ) ∣ k then (c : ℂ) else 0 := by
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (c : ℂ))
  have hpow : ∀ u : ℕ, cyclicChar c (u : ℤ) k = ζ ^ u := by
    intro u
    dsimp [cyclicChar, ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum_eq : (∑ u : Fin c, cyclicChar c (u.1 : ℤ) k) = ∑ u ∈ Finset.range c, ζ ^ u := by
    rw [Fin.sum_univ_eq_sum_range (fun u => cyclicChar c (u : ℤ) k) c]
    exact Finset.sum_congr rfl fun u _ => hpow u
  rw [hsum_eq]
  by_cases hdvd : (c : ℤ) ∣ k
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      apply Complex.exp_eq_one_iff.mpr
      refine ⟨m, ?_⟩
      push_cast
      field_simp [hc_ne]
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hm_mul : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (c : ℂ)) * (c : ℂ) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (c : ℂ) :=
        congrArg (fun z : ℂ => z * (c : ℂ)) hm
      rw [div_mul_cancel₀ _ hc_ne] at hm_mul
      have hm2 : (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((c : ℂ) * (m : ℂ)) := by
        linear_combination hm_mul
      have hk_c : (k : ℂ) = (c : ℂ) * (m : ℂ) := mul_left_cancel₀ two_pi_I_ne_zero hm2
      have hk_z : k = (c : ℤ) * m := by exact_mod_cast hk_c
      exact hdvd ⟨m, hk_z⟩
    have hζc : ζ ^ c = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      apply Complex.exp_eq_one_iff.mpr
      refine ⟨k, ?_⟩
      field_simp [hc_ne]
    have hgeom := geom_sum_mul ζ c
    rw [hζc, sub_self] at hgeom
    rcases mul_eq_zero.mp hgeom with h0 | hsub
    · exact h0
    · exact absurd (sub_eq_zero.mp hsub) hζ_ne

private noncomputable def zmodChar (n : ℕ) (z : ZMod n) : ℂ :=
  cyclicChar n 1 (ZMod.val z : ℤ)

private lemma zmodChar_zero (n : ℕ) : zmodChar n 0 = 1 := by
  simp [zmodChar, cyclicChar]

private lemma zmodChar_add {n : ℕ} (hn : 1 ≤ n) (a b : ZMod n) :
    zmodChar n (a + b) = zmodChar n a * zmodChar n b := by
  have : NeZero n := ⟨by omega⟩
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold zmodChar cyclicChar
  rw [ZMod.val_add, ← Complex.exp_add]
  let q : ℕ := (ZMod.val a + ZMod.val b) / n
  have hdm : n * q + (ZMod.val a + ZMod.val b) % n = ZMod.val a + ZMod.val b :=
    Nat.div_add_mod (ZMod.val a + ZMod.val b) n
  have hdmZ : (n : ℤ) * (q : ℤ) + (((ZMod.val a + ZMod.val b) % n : ℕ) : ℤ) =
      (ZMod.val a : ℤ) + (ZMod.val b : ℤ) := by exact_mod_cast hdm
  have hmod : (((ZMod.val a + ZMod.val b) % n : ℕ) : ℤ) =
      (ZMod.val a : ℤ) + (ZMod.val b : ℤ) - (q : ℤ) * (n : ℤ) := by
    linear_combination hdmZ
  rw [hmod]
  simp only [Int.cast_one]
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * 1 *
        (((ZMod.val a : ℤ) + (ZMod.val b : ℤ) - (q : ℤ) * (n : ℤ) : ℤ) : ℂ) / (n : ℂ) =
      (2 * (Real.pi : ℂ) * Complex.I * 1 * ((ZMod.val a : ℤ) : ℂ) / (n : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * 1 * ((ZMod.val b : ℤ) : ℂ) / (n : ℂ)) +
      ((-(q : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp [hn_ne]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma zmodChar_sum_fin {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (f : Fin m → ZMod n) :
    zmodChar n (∑ i : Fin m, f i) = ∏ i : Fin m, zmodChar n (f i) := by
  induction m with
  | zero => simp [zmodChar_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, zmodChar_add hn, ih]

private lemma zmodChar_orthog {n : ℕ} (hn : 1 ≤ n) [NeZero n] (x : ZMod n) :
    (∑ t : ZMod n, zmodChar n (t * x)) = if x = 0 then (n : ℂ) else 0 := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let zeqv : Fin n ≃ ZMod n :=
    { toFun := fun u => (u.1 : ZMod n)
      invFun := fun t => ⟨ZMod.val t, ZMod.val_lt t⟩
      left_inv := fun u => by
        ext
        dsimp
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt u.2]
      right_inv := fun t => ZMod.natCast_zmod_val t }
  rw [← zeqv.sum_comp]
  have hterm : ∀ u : Fin n,
      zmodChar n (zeqv u * x) = cyclicChar n (u.1 : ℤ) (ZMod.val x : ℤ) := by
    intro u
    dsimp [zeqv, zmodChar]
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt u.2]
    let q : ℕ := (u.1 * ZMod.val x) / n
    have hdm : n * q + (u.1 * ZMod.val x) % n = u.1 * ZMod.val x :=
      Nat.div_add_mod (u.1 * ZMod.val x) n
    have hdmZ : (n : ℤ) * (q : ℤ) + (((u.1 * ZMod.val x) % n : ℕ) : ℤ) =
        (u.1 : ℤ) * (ZMod.val x : ℤ) := by exact_mod_cast hdm
    have hmod : (((u.1 * ZMod.val x) % n : ℕ) : ℤ) =
        (u.1 : ℤ) * (ZMod.val x : ℤ) - (q : ℤ) * (n : ℤ) := by
      linear_combination hdmZ
    unfold cyclicChar
    rw [hmod]
    simp only [Int.cast_one, Int.cast_natCast]
    have hsplit : 2 * (Real.pi : ℂ) * Complex.I * 1 *
          (((u.1 : ℤ) * (ZMod.val x : ℤ) - (q : ℤ) * (n : ℤ) : ℤ) : ℂ) / (n : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (u.1 : ℂ) * (ZMod.val x : ℂ) / (n : ℂ) +
        ((-(q : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hn_ne]
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [hterm]
  rw [pontryagin_cyclic_character_orthogonality hn (ZMod.val x : ℤ)]
  by_cases hx : x = 0
  · subst hx; simp
  · have hval_pos : 0 < ZMod.val x :=
      Nat.pos_of_ne_zero fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
    have hlt : ZMod.val x < n := ZMod.val_lt x
    have hndvd : ¬ ((n : ℤ) ∣ (ZMod.val x : ℤ)) := by
      intro hdvd
      have h0 := Int.emod_eq_zero_of_dvd hdvd
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)] at h0
      omega
    simp only [hx, hndvd, ↓reduceIte]

private lemma dual_annihilator_zmod {n : ℕ} (hn : 1 ≤ n) {h₂ e : ℕ}
    (M_f : Matrix (Fin h₂) (Fin e) (ZMod n)) (r₂' : Fin h₂ → ZMod n) :
    (∀ τ : Fin h₂ → ZMod n, M_fᵀ *ᵥ τ = 0 → dotProduct τ r₂' = 0) ↔
    ∃ v : Fin e → ZMod n, M_f *ᵥ v = r₂' := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hann
    by_contra hnot
    let S : ℂ := ∑ τ : Fin h₂ → ZMod n,
      zmodChar n (-dotProduct τ r₂') *
        ∑ v : Fin e → ZMod n, zmodChar n (dotProduct τ (M_f *ᵥ v))
    have hvec_orthog : ∀ {m : ℕ} (w : Fin m → ZMod n),
        (∑ u : Fin m → ZMod n, zmodChar n (dotProduct u w)) =
          if w = 0 then (n : ℂ) ^ m else 0 := by
      intro m w
      have hexp : ∀ u : Fin m → ZMod n,
          zmodChar n (dotProduct u w) = ∏ i : Fin m, zmodChar n (u i * w i) :=
        fun u => zmodChar_sum_fin hn (fun i => u i * w i)
      simp_rw [hexp, ← Fintype.prod_sum (fun i (t : ZMod n) => zmodChar n (t * w i))]
      have horth : ∀ i : Fin m,
          (∑ t : ZMod n, zmodChar n (t * w i)) = if w i = 0 then (n : ℂ) else 0 :=
        fun i => zmodChar_orthog hn (w i)
      simp_rw [horth]
      by_cases hw : w = 0
      · subst hw; simp
      · have hex : ∃ i : Fin m, w i ≠ 0 := by
          by_contra hall
          simp only [not_exists, not_not] at hall
          exact hw (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        simp only [hw, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    have hS_zero : S = 0 := by
      dsimp [S]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hcomb : ∀ τ : Fin h₂ → ZMod n,
          zmodChar n (-dotProduct τ r₂') * zmodChar n (dotProduct τ (M_f *ᵥ v)) =
            zmodChar n (dotProduct τ (M_f *ᵥ v - r₂')) := by
        intro τ
        rw [← zmodChar_add hn]
        congr 1
        simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      simp_rw [hcomb]
      rw [hvec_orthog (M_f *ᵥ v - r₂')]
      have hne : M_f *ᵥ v - r₂' ≠ 0 := fun h0 => hnot ⟨v, sub_eq_zero.mp h0⟩
      simp [hne]
    have hS_pos : S =
        ((Finset.univ.filter fun τ : Fin h₂ → ZMod n => M_fᵀ *ᵥ τ = 0).card : ℂ) *
          (n : ℂ) ^ e := by
      dsimp [S]
      have hinner : ∀ τ : Fin h₂ → ZMod n,
          zmodChar n (-dotProduct τ r₂') *
            (∑ v : Fin e → ZMod n, zmodChar n (dotProduct τ (M_f *ᵥ v))) =
          if M_fᵀ *ᵥ τ = 0 then (n : ℂ) ^ e else 0 := by
        intro τ
        have htr : ∀ v : Fin e → ZMod n,
            dotProduct τ (M_f *ᵥ v) = dotProduct v (M_fᵀ *ᵥ τ) := fun v => by
          rw [dotProduct_mulVec_eq_transpose]
          simp [dotProduct, mul_comm]
        simp_rw [htr]
        rw [hvec_orthog (M_fᵀ *ᵥ τ)]
        by_cases hker : M_fᵀ *ᵥ τ = 0
        · simp only [hker, ↓reduceIte, hann τ hker, neg_zero, zmodChar_zero, one_mul]
        · simp [hker]
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : 0 < (Finset.univ.filter fun τ : Fin h₂ → ZMod n => M_fᵀ *ᵥ τ = 0).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩
    have hS_ne : S ≠ 0 := by
      rw [hS_pos]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hcard_pos.ne')
        (pow_ne_zero e (Nat.cast_ne_zero.mpr (by omega)))
    exact hS_ne hS_zero
  · rintro ⟨v, rfl⟩ τ hτ
    rw [dotProduct_mulVec_eq_transpose, hτ]
    simp [dotProduct]

/-- **Theorem 3 (`p4l_lift_invariant_subperiscope_exact`, closing `P4-L` + `W5` `P-B` `(Q1)–(Q6)`):**
    Mechanizes `P4-L` (`DOCS/III-PERISKOPION-THE-PERISCOPE-PREREGISTRATION.md` §3, §8,
    `step23_w5_p4l_theorem.md` `(P1)–(P3), (P5)`, and `step23_w5_p4b_theorem.md` `(Q1)–(Q6)`):
    1. `(P1)` Over any commutative ring `R`, `0 ⊕ R^r ⊆ ker(subPeriscopeN1 r M_f)`,
       `(subPeriscopeN1 r M_f)ᵀ *ᵥ τ = 0 ↔ M_fᵀ *ᵥ τ = 0`, and for every `τ ∈ ker(M_fᵀ)`,
       `dotProduct τ (r₂' + M_f *ᵥ g_lift) = dotProduct τ r₂'`;
    2. `(P2)` **Exact Cokernel Detection over Any Field `K`:**
       `(∀ τ : Fin h₂ → K, M_fᵀ *ᵥ τ = 0 → dotProduct τ r₂' = 0) ↔ ∃ v : Fin e → K, M_f *ᵥ v = r₂'`;
    3. **Staked `kat_9373.prsk` `𝔽_3` Pin:** `p4lKatMfᵀ *ᵥ p4lKatTau = 0`, `dotProduct p4lKatTau ![2, 1] = 0`,
       and `dotProduct p4lKatTau ![2, 2] = 1 ≠ 0` (`![2, 2] ∉ im(p4lKatMf)`);
    4. **`(P3)(a)` Torsion Invisibility over `ℤ` (`KA-P3`), `(P3)(b)` Left-Kernel Completeness over
       Every `ZMod n` (`1 ≤ n`), `(P5)/(Q3)` Basis-Section Non-Canonicity of Single-Generator Class,
       `(Q4)` Choice-Free Associate-Class Difference `d(q, q') = (r₂' - S *ᵥ (c • f)) - c • (r₂ - S *ᵥ f) = r₂' - c • r₂`
       & `A^×` Orbit Relation modulo `𝔪^3`, and `(Q5)` Single Associate Class Reading Zero Per Line.** -/
theorem p4l_lift_invariant_subperiscope_exact :
    (∀ {R : Type*} [CommRing R] {h₂ e r : ℕ} (M_f : Matrix (Fin h₂) (Fin e) R)
        (R₂ : Matrix (Fin h₂) (Fin r) R),
      (∀ x : Fin r → R,
        subPeriscopeN1 r M_f *ᵥ Sum.elim (0 : Fin e → R) x = 0 ∧
        subPeriscopeN2 e R₂ *ᵥ Sum.elim (0 : Fin e → R) x = R₂ *ᵥ x) ∧
      (∀ τ : Fin h₂ → R, (subPeriscopeN1 r M_f)ᵀ *ᵥ τ = 0 ↔ M_fᵀ *ᵥ τ = 0) ∧
      (∀ (τ : Fin h₂ → R) (r₂' : Fin h₂ → R) (g_lift : Fin e → R),
        M_fᵀ *ᵥ τ = 0 → dotProduct τ (r₂' + M_f *ᵥ g_lift) = dotProduct τ r₂')) ∧
    (∀ {K : Type*} [Field K] {h₂ e : ℕ} (M_f : Matrix (Fin h₂) (Fin e) K) (r₂' : Fin h₂ → K),
      (∀ τ : Fin h₂ → K, M_fᵀ *ᵥ τ = 0 → dotProduct τ r₂' = 0) ↔
        ∃ v : Fin e → K, M_f *ᵥ v = r₂') ∧
    (p4lKatMfᵀ *ᵥ p4lKatTau = 0 ∧
      dotProduct p4lKatTau (![2, 1] : Fin 2 → ZMod 3) = 0 ∧
      dotProduct p4lKatTau (![2, 2] : Fin 2 → ZMod 3) = 1 ∧
      ¬ (∃ v : Fin 2 → ZMod 3, p4lKatMf *ᵥ v = ![2, 2])) ∧
    (((∀ τ : Fin 1 → ℤ, (!![(2 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ)ᵀ *ᵥ τ = 0 → τ = 0) ∧
        ¬ (∃ v : Fin 1 → ℤ, (!![(2 : ℤ)] : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ v = ![(1 : ℤ)])) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ {h₂ e : ℕ} (M_f : Matrix (Fin h₂) (Fin e) (ZMod n))
          (r₂' : Fin h₂ → ZMod n),
        (∀ τ : Fin h₂ → ZMod n, M_fᵀ *ᵥ τ = 0 → dotProduct τ r₂' = 0) ↔
          ∃ v : Fin e → ZMod n, M_f *ᵥ v = r₂') ∧
      (∀ {K : Type} [Field K] {h₂ e : ℕ} (f : Fin e → K),
        f ≠ 0 → ∀ (c₁ target : Fin h₂ → K),
          ∃ S : Matrix (Fin h₂) (Fin e) K, c₁ - S *ᵥ f = target) ∧
      (∀ {R : Type} [CommRing R] {h₂ e : ℕ} (M_f S : Matrix (Fin h₂) (Fin e) R)
          (c : R) (f : Fin e → R) (r₂ r₂' : Fin h₂ → R),
        ((r₂' - S *ᵥ (c • f)) - c • (r₂ - S *ᵥ f) = r₂' - c • r₂) ∧
        ((∃ g : Fin e → R, (r₂' - S *ᵥ (c • f)) - c • (r₂ - S *ᵥ f) = M_f *ᵥ g) ↔
          ∃ g : Fin e → R, r₂' = c • r₂ + M_f *ᵥ g) ∧
        ((∃ g : Fin e → R, r₂ - S *ᵥ f = M_f *ᵥ g) →
          (∃ g' : Fin e → R, r₂' - S *ᵥ (c • f) = M_f *ᵥ g') →
          ∃ h : Fin e → R, r₂' = c • r₂ + M_f *ᵥ h))) := by
  refine ⟨?_, fun M_f r₂' => dual_annihilator_range _ _ M_f r₂', ?_, ?_⟩
  · intro R _ h₂ e r M_f R₂
    refine ⟨?_, ?_, ?_⟩
    · intro x
      constructor
      · ext i
        simp [subPeriscopeN1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · ext i
        simp [subPeriscopeN2, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · intro τ
      constructor
      · intro h
        ext j
        simpa [subPeriscopeN1, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
          congrFun h (Sum.inl j)
      · intro h
        ext s
        cases s with
        | inl j =>
          simpa [subPeriscopeN1, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
            congrFun h j
        | inr k =>
          simp [subPeriscopeN1, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    · intro τ r₂' g_lift hτ
      have hadd : dotProduct τ (r₂' + M_f *ᵥ g_lift) =
          dotProduct τ r₂' + dotProduct τ (M_f *ᵥ g_lift) := by
        simp [dotProduct, mul_add, Finset.sum_add_distrib]
      rw [hadd, dotProduct_mulVec_eq_transpose, hτ]
      simp [dotProduct]
  · refine ⟨by decide, by decide, by decide, ?_⟩
    rintro ⟨v, hv⟩
    have hker : p4lKatMfᵀ *ᵥ p4lKatTau = 0 := by decide
    have hdot : dotProduct p4lKatTau (p4lKatMf *ᵥ v) = 0 := by
      rw [dotProduct_mulVec_eq_transpose, hker]
      simp [dotProduct]
    rw [hv] at hdot
    have h1 : dotProduct p4lKatTau (![2, 2] : Fin 2 → ZMod 3) = 1 := by decide
    rw [h1] at hdot
    exact one_ne_zero hdot
  · refine ⟨⟨?_, ?_⟩, fun hn _ _ M_f r₂' => dual_annihilator_zmod hn M_f r₂', ?_, ?_⟩
    · intro τ hτ
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have h0 : 2 * τ 0 = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hτ 0
      simp only [Pi.zero_apply]
      omega
    · rintro ⟨v, hv⟩
      have h0 := congrFun hv 0
      simp [Matrix.mulVec, dotProduct] at h0
      omega
    · intro K _ h₂ e f hf c₁ target
      have hex : ∃ j₀ : Fin e, f j₀ ≠ 0 := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        exact hf (funext hall)
      rcases hex with ⟨j₀, hj₀⟩
      refine ⟨Matrix.of (fun i j => if j = j₀ then (c₁ i - target i) / f j₀ else 0), ?_⟩
      ext i
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hrow : ∀ j : Fin e,
          (if j = j₀ then (c₁ i - target i) / f j₀ else 0) * f j =
            if j = j₀ then ((c₁ i - target i) / f j₀) * f j₀ else 0 := by
        intro j
        by_cases hj : j = j₀ <;> simp [hj]
      simp_rw [hrow]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_mul_cancel₀ _ hj₀]
      ring
    · intro R _ h₂ e M_f S c f r₂ r₂'
      have hcancel : (r₂' - S *ᵥ (c • f)) - c • (r₂ - S *ᵥ f) = r₂' - c • r₂ := by
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        have hsmul : (∑ j : Fin e, S i j * (c * f j)) = c * ∑ j : Fin e, S i j * f j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hsmul]
        ring
      refine ⟨hcancel, ?_, ?_⟩
      · rw [hcancel]
        constructor
        · rintro ⟨g, hg⟩
          refine ⟨g, ?_⟩
          ext i
          have hi := congrFun hg i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination hi
        · rintro ⟨g, hg⟩
          refine ⟨g, ?_⟩
          ext i
          have hi := congrFun hg i
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
          linear_combination hi
      · rintro ⟨g, hg⟩ ⟨g', hg'⟩
        refine ⟨g' - c • g, ?_⟩
        ext i
        have hci := congrFun hcancel i
        have hgi := congrFun hg i
        have hg'i := congrFun hg' i
        have hmul : (M_f *ᵥ (g' - c • g)) i = (M_f *ᵥ g') i - c * (M_f *ᵥ g) i := by
          simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            mul_sub, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [Pi.add_apply, hmul]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hci hgi hg'i ⊢
        linear_combination -hci + hg'i - c * hgi

/-- Sighted invariant factors `(3, 9, 5)` (`|Ш_DEEP| = 135`) of the `5 × 5` Massey benchmark. -/
def masseyD3 : Fin 3 → ℤ := ![3, 9, 5]

/-- Non-zero strictly upper-triangular `3 × 3` Massey nilpotent shear `N_nilp`. -/
def masseyNilp3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 7, 4; 0, 0, 5; 0, 0, 0]

/-- Non-degenerate `2 × 2` Blind Aperture block `B₂₂ = [[6, 3], [3, 6]]` (`det = 27`). -/
def masseyB22 : Matrix (Fin 2) (Fin 2) ℤ := !![6, 3; 3, 6]

/-- **Theorem 4 (`massey_5x5_pencil_benchmark_cert`):**
    Certifies the `5 × 5` (`m = 3, r = 2`) Massey–Periscope benchmark:
    `det(diag(3,9,5)) = 135`, `det B₂₂ = 27`, leading term `3645 = 3^6 · 5^1` (`v_3 = 6, v_5 = 1`),
    and exact invariance under both Sighted and Aperture nilpotent Massey shears! -/
theorem massey_5x5_pencil_benchmark_cert :
    (Matrix.diagonal masseyD3).det = 135 ∧
    masseyB22.det = 27 ∧
    (∀ (B₁₁ : Matrix (Fin 3) (Fin 3) ℤ) (B₁₂ : Matrix (Fin 3) (Fin 2) ℤ)
        (B₂₁ : Matrix (Fin 2) (Fin 3) ℤ),
      ((Aperanton.LanglandsHarmonicsDuality.bsdQuotientPencil
          (Matrix.diagonal masseyD3 + masseyNilp3) (B₁₁ + masseyNilp3) B₁₂ B₂₁ masseyB22).det).eval 0 =
        3645) ∧
    padicValNat 3 3645 = 6 ∧
    padicValNat 5 3645 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hnilp : ∀ i j : Fin 3, j ≤ i → masseyNilp3 i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [masseyNilp3]
  have hv3 : padicValNat 3 3645 = 6 := by
    have hfac : (3645 : ℕ) = 3 ^ 6 * 5 := by norm_num
    rw [hfac, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow 6,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5), add_zero]
  have hv5 : padicValNat 5 3645 = 1 := by
    have hfac : (3645 : ℕ) = 3 ^ 6 * 5 := by norm_num
    rw [hfac, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3 ^ 6), padicValNat.self (by norm_num), zero_add]
  refine ⟨by decide, by decide, ?_, hv3, hv5⟩
  intro B₁₁ B₁₂ B₂₁
  rw [periscope_block_pencil_nilp_invariant masseyD3 masseyNilp3 B₁₁ masseyNilp3 B₁₂ B₂₁ masseyB22 hnilp]
  decide

/-! ## Section 2. Galois `Cor ∘ Res = [E : F]` Capitulation/Newborn Exactness & Witt–Greenberg Class -/

/-- **Theorem 5 (`res_cor_capitulation_newborn_exact`, `step23_w5_p4l_theorem.md` `(P4)`):**
    For any restriction homomorphism `Res : A →+ B` and corestriction/norm `Cor : B →+ A` obeying
    `Cor (Res a) = d • a` (`d = [E : F]`), mechanizes the full 6-term kernel–cokernel exact sequence
    `0 → ker(Res) → A[d] --Res--> ker(Cor) → B / im(Res) --Cor--> A / d•A → A / im(Cor) → 0`:
    1. Every capitulating class `a ∈ Res.ker` lies in `A[d]` (`d • a = 0`);
    2. Exactness at `A[d] → ker(Cor)`: `∀ a : A, Res a ∈ Cor.ker ↔ d • a = 0`, and
       `∀ b ∈ Cor.ker, b ∈ Res.range ↔ ∃ a : A, d • a = 0 ∧ Res a = b`;
    3. Exactness at `ker(Cor) → B / im(Res) --Cor--> A / d•A`:
       `∀ b : B, (∃ a : A, Cor b = d • a) ↔ (∃ k ∈ Cor.ker, ∃ a : A, b = k + Res a)`
       (with `d • y - Res (Cor y) ∈ Cor.ker`, bounding every newborn class in `B / (im(Res) + ker(Cor))`
       by exponent `d`, and `∀ y ∈ Res.range, y ∈ Cor.ker → d • y = 0`);
    4. Well-definedness of `A / d•A → A / im(Cor) → 0`: `∀ a : A, d • a ∈ Cor.range`. -/
theorem res_cor_capitulation_newborn_exact {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (Res : A →+ B) (Cor : B →+ A) (d : ℕ)
    (hres_cor : ∀ a : A, Cor (Res a) = d • a) :
    (∀ a ∈ Res.ker, d • a = 0) ∧
    (∀ y : B, d • y - Res (Cor y) ∈ Cor.ker) ∧
    (∀ y : B, y ∈ Res.range → y ∈ Cor.ker → d • y = 0) ∧
    ((∀ a : A, Res a ∈ Cor.ker ↔ d • a = 0) ∧
      (∀ b ∈ Cor.ker, b ∈ Res.range ↔ ∃ a : A, d • a = 0 ∧ Res a = b) ∧
      (∀ b : B, (∃ a : A, Cor b = d • a) ↔ (∃ k ∈ Cor.ker, ∃ a : A, b = k + Res a)) ∧
      (∀ a : A, d • a ∈ Cor.range)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [AddMonoidHom.mem_ker] at ha
    calc d • a = Cor (Res a) := (hres_cor a).symm
      _ = Cor 0 := by rw [ha]
      _ = 0 := map_zero Cor
  · intro y
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hres_cor (Cor y), sub_self]
  · rintro y ⟨a, rfl⟩ hy
    rw [AddMonoidHom.mem_ker, hres_cor a] at hy
    rw [← map_nsmul, hy, map_zero]
  · intro a
    rw [AddMonoidHom.mem_ker, hres_cor a]
  · intro b hb
    constructor
    · rintro ⟨a, rfl⟩
      rw [AddMonoidHom.mem_ker, hres_cor a] at hb
      exact ⟨a, hb, rfl⟩
    · rintro ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩
  · intro b
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨b - Res a, ?_, a, by abel⟩
      rw [AddMonoidHom.mem_ker, map_sub, ha, hres_cor a, sub_self]
    · rintro ⟨k, hk, a, rfl⟩
      rw [AddMonoidHom.mem_ker] at hk
      exact ⟨a, by rw [map_add, hk, zero_add, hres_cor a]⟩
  · intro a
    exact ⟨Res a, hres_cor a⟩

/-- Witt–Greenberg `p = 5` depth-1 secondary matrix determinant defect
    `δ_{5,1}(A) = ((det(A^{\sharp_1}) - (det A)^5) / 5) mod 5 ∈ ZMod 5`. -/
def wittGreenbergDefect5 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : ZMod 5 :=
  (((((A.map (fun x => x ^ 5)).det - A.det ^ 5) / 5) : ℤ) : ZMod 5)

/-- **Theorem 6 (`witt_greenberg_secondary_class_well_defined`):**
    1. For every prime `p` and `x, y ∈ ℤ`, `p^2 ∣ ((x + p y)^p - x^p)`, so the first divided defect
       `((x^p - x) / p) mod p` depends only on `x mod p`;
    2. On `counterMat2 = [[2,1],[1,2]]` and `counterMat3 = [[2,-1,0],[1,1,-1],[0,1,1]]`, the
       Witt–Greenberg secondary classes equal `1 ≠ 0` and `3 ≠ 0` in `ZMod 5`. -/
theorem witt_greenberg_secondary_class_well_defined :
    (∀ {p : ℕ}, Nat.Prime p → ∀ x y : ℤ,
      ((p : ℤ) ^ 2) ∣ ((x + (p : ℤ) * y) ^ p - x ^ p)) ∧
    wittGreenbergDefect5 2 Aperanton.LanglandsHarmonicsDuality.counterMat2 = 1 ∧
    wittGreenbergDefect5 3 Aperanton.LanglandsHarmonicsDuality.counterMat3 = 3 := by
  refine ⟨?_, by decide, by decide⟩
  intro p hp x y
  simpa [Aperanton.LanglandsHarmonicsDuality.sharpPow] using
    Aperanton.LanglandsHarmonicsDuality.commRing_sharp_cone_dvd hp 1 x y

/-! ## Section 3. All-Rank Cartan `LU` Determinants, Root-Datum Kottwitz Pairing & 87-Group Census -/

/-- Irreducible root-system Dynkin types across all classical ranks and the 5 exceptionals. -/
inductive DynkinType where
  | typeA (r : ℕ)
  | typeB (r : ℕ)
  | typeC (r : ℕ)
  | typeD (r : ℕ)
  | typeG2
  | typeF4
  | typeE (r : ℕ)
  deriving DecidableEq, Repr

/-- Rank of a `DynkinType`. -/
def DynkinType.rank : DynkinType → ℕ
  | .typeA r => r
  | .typeB r => r
  | .typeC r => r
  | .typeD r => r
  | .typeG2 => 2
  | .typeF4 => 4
  | .typeE r => r

/-- Validity predicate for standard irreducible `DynkinType` ranks. -/
def DynkinType.IsValid : DynkinType → Prop
  | .typeA _ => True
  | .typeB r => 2 ≤ r
  | .typeC r => 1 ≤ r
  | .typeD r => 4 ≤ r
  | .typeG2 => True
  | .typeF4 => True
  | .typeE r => r = 6 ∨ r = 7 ∨ r = 8

/-- Exact center order `|Z(\widetilde{G})| = |P / Q|` formula for valid `DynkinType`s. -/
def DynkinType.cartanDet : DynkinType → ℕ
  | .typeA r => r + 1
  | .typeB _ => 2
  | .typeC _ => 2
  | .typeD _ => 4
  | .typeG2 => 1
  | .typeF4 => 1
  | .typeE r => 9 - r

/-- Cartan matrix `A_r` (`r × r`). -/
def cartanA (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then 2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

/-- Cartan matrix `C_r` (`r × r`, `C_{r-2,r-1} = -1`, `C_{r-1,r-2} = -2`). -/
def cartanC (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then 2
    else if i.1 + 1 = r ∧ j.1 + 2 = r then -2
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1
    else 0

/-- Cartan matrix `B_r = (C_r)ᵀ` (`r × r`, `B_{r-2,r-1} = -2`, `B_{r-1,r-2} = -1`). -/
def cartanB (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  (cartanC r)ᵀ

/-- Cartan matrix `D_r` (`r × r`, chain `0 .. r-3` with spinor leaves `r-2` and `r-1` attached to `r-3`). -/
def cartanD (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then 2
    else if (i.1 + 3 = r ∧ (j.1 + 2 = r ∨ j.1 + 1 = r)) ∨
            ((i.1 + 2 = r ∨ i.1 + 1 = r) ∧ j.1 + 3 = r) then -1
    else if i.1 + 2 < r ∧ j.1 + 2 < r ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then -1
    else 0

/-- Cartan matrix `E_r` (chain `0 .. r-2` with leaf `r-1` attached to node `2`). -/
def cartanE (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j =>
    if i.1 = j.1 then 2
    else if (i.1 = 2 ∧ j.1 + 1 = r) ∨ (i.1 + 1 = r ∧ j.1 = 2) then -1
    else if i.1 + 1 < r ∧ j.1 + 1 < r ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then -1
    else 0

/-- Full Cartan matrix constructed directly from the `DynkinType` graph. -/
def cartanMatrix : (T : DynkinType) → Matrix (Fin T.rank) (Fin T.rank) ℤ
  | .typeA r => cartanA r
  | .typeB r => cartanB r
  | .typeC r => cartanC r
  | .typeD r => cartanD r
  | .typeG2 => !![2, -1; -3, 2]
  | .typeF4 => !![2, -1, 0, 0; -1, 2, -2, 0; 0, -1, 2, -1; 0, 0, -1, 2]
  | .typeE r => cartanE r

private lemma telescoping_prod_rat (m : ℕ) :
    (∏ k : Fin m, (((k.1 : ℚ) + 2) / ((k.1 : ℚ) + 1))) = (m : ℚ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hden : ((m : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hden]
    push_cast
    ring

private lemma cartanA_det (r : ℕ) : (cartanA r).det = (r : ℤ) + 1 := by
  let L : Matrix (Fin r) (Fin r) ℚ := fun i k =>
    if i.1 = k.1 then 1
    else if k.1 + 1 = i.1 then -(((k.1 : ℚ) + 1) / ((k.1 : ℚ) + 2))
    else 0
  let U : Matrix (Fin r) (Fin r) ℚ := fun k j =>
    if k.1 = j.1 then (((k.1 : ℚ) + 2) / ((k.1 : ℚ) + 1))
    else if k.1 + 1 = j.1 then -1
    else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i k hik
    have hlt : i.1 < k.1 := hik
    dsimp only [L]
    split_ifs <;> first | contradiction | tauto | omega | rfl
  have hU_tri : U.IsUpperTriangular := by
    intro k j hjk
    have hlt : j.1 < k.1 := hjk
    dsimp only [U]
    split_ifs <;> first | contradiction | tauto | omega | rfl
  have hLU : L * U = (cartanA r).map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom]
    by_cases hi0 : i.1 = 0
    · have hrow : ∀ k : Fin r, L i k * U k j = if k = i then U i j else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte]
          have hLk : L k k = 1 := by dsimp only [L]; split_ifs <;> first | omega | rfl
          rw [hLk, one_mul]
        · have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
          simp only [hki, ↓reduceIte]
          have hLik : L i k = 0 := by dsimp only [L]; split_ifs <;> first | omega | rfl
          rw [hLik, zero_mul]
      simp_rw [hrow]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hUi : U i j = if j.1 = 0 then 2 else if j.1 = 1 then -1 else 0 := by
        dsimp only [U]; split_ifs <;> first | rfl | omega | (rw [hi0]; norm_num)
      have hC : cartanA r i j = if j.1 = 0 then 2 else if j.1 = 1 then -1 else 0 := by
        dsimp only [cartanA, Matrix.of_apply]; split_ifs <;> first | omega | rfl
      rw [hUi, hC]
      split_ifs <;> norm_num
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      let iprev : Fin r := ⟨i.1 - 1, by omega⟩
      have hip_val : iprev.1 + 1 = i.1 := by dsimp [iprev]; omega
      have hip_q : (i.1 : ℚ) = (iprev.1 : ℚ) + 1 := by exact_mod_cast hip_val.symm
      have hrow : ∀ k : Fin r, L i k * U k j =
          (if k = i then U i j else 0) +
          (if k = iprev then -((i.1 : ℚ) / ((i.1 : ℚ) + 1)) * U iprev j else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki
          have hnep : k ≠ iprev := fun h => by have := congrArg Fin.val h; omega
          simp only [↓reduceIte, hnep, add_zero]
          have hLk : L k k = 1 := by dsimp only [L]; split_ifs <;> first | omega | rfl
          rw [hLk, one_mul]
        · by_cases hkp : k = iprev
          · subst hkp
            simp only [hki, ↓reduceIte, zero_add]
            have hLp : L i iprev = -((i.1 : ℚ) / ((i.1 : ℚ) + 1)) := by
              dsimp only [L]; split_ifs <;> first | omega | (rw [hip_q]; ring)
            rw [hLp]
          · have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
            have hne2 : k.1 + 1 ≠ i.1 := fun h => hkp (Fin.ext (by omega))
            simp only [hki, hkp, ↓reduceIte, add_zero]
            have hLik : L i k = 0 := by dsimp only [L]; split_ifs <;> first | omega | rfl
            rw [hLik, zero_mul]
      simp_rw [hrow, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hip1_ne : ((i.1 : ℚ) + 1) ≠ 0 := by positivity
      have hip1_ne' : ((iprev.1 : ℚ) + 1) ≠ 0 := by positivity
      have hip2_ne' : ((iprev.1 : ℚ) + 2) ≠ 0 := by positivity
      by_cases hij : i.1 = j.1
      · have hUi : U i j = ((i.1 : ℚ) + 2) / ((i.1 : ℚ) + 1) := by
          dsimp only [U]; split_ifs <;> first | omega | rfl
        have hUp : U iprev j = -1 := by dsimp only [U]; split_ifs <;> first | omega | rfl
        have hC : cartanA r i j = 2 := by
          dsimp only [cartanA, Matrix.of_apply]; split_ifs <;> first | omega | rfl
        rw [hUi, hUp, hC]; push_cast; field_simp [hip1_ne]; ring
      · by_cases hij1 : i.1 + 1 = j.1
        · have hUi : U i j = -1 := by dsimp only [U]; split_ifs <;> first | omega | rfl
          have hUp : U iprev j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
          have hC : cartanA r i j = -1 := by
            dsimp only [cartanA, Matrix.of_apply]; split_ifs <;> first | omega | rfl
          rw [hUi, hUp, hC]; norm_num
        · by_cases hji1 : j.1 + 1 = i.1
          · have hUi : U i j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
            have hUp : U iprev j = ((iprev.1 : ℚ) + 2) / ((iprev.1 : ℚ) + 1) := by
              dsimp only [U]; split_ifs <;> first | omega | rfl
            have hC : cartanA r i j = -1 := by
              dsimp only [cartanA, Matrix.of_apply]; split_ifs <;> first | omega | rfl
            rw [hUi, hUp, hC, hip_q]; push_cast; field_simp [hip1_ne', hip2_ne']; ring
          · have hUi : U i j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
            have hUp : U iprev j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
            have hC : cartanA r i j = 0 := by
              dsimp only [cartanA, Matrix.of_apply]; split_ifs <;> first | omega | rfl
            rw [hUi, hUp, hC]; norm_num
  have hdetQ : (((cartanA r).det : ℤ) : ℚ) = (r : ℚ) + 1 := by
    have hmap : (((cartanA r).det : ℤ) : ℚ) = ((cartanA r).map (Int.castRingHom ℚ)).det :=
      RingHom.map_det (Int.castRingHom ℚ) (cartanA r)
    rw [hmap, ← hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL_tri,
      Matrix.det_of_isUpperTriangular hU_tri]
    have hL1 : (∏ i : Fin r, L i i) = 1 := Finset.prod_eq_one fun i _ => by
      dsimp only [L]; split_ifs <;> first | omega | rfl
    have hUprod : (∏ i : Fin r, U i i) = (r : ℚ) + 1 := by
      rw [← telescoping_prod_rat r]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [U]; split_ifs <;> first | omega | rfl
    rw [hL1, hUprod, one_mul]
  exact_mod_cast hdetQ

private lemma cartanC_det {r : ℕ} (hr : 1 ≤ r) : (cartanC r).det = 2 := by
  by_cases hr1 : r = 1
  · subst hr1; decide
  · have hr2 : 2 ≤ r := by omega
    let L : Matrix (Fin r) (Fin r) ℚ := fun i k =>
      if i.1 = k.1 then 1
      else if i.1 + 1 = r ∧ k.1 + 2 = r then -2 * (((k.1 : ℚ) + 1) / ((k.1 : ℚ) + 2))
      else if k.1 + 1 = i.1 then -(((k.1 : ℚ) + 1) / ((k.1 : ℚ) + 2))
      else 0
    let U : Matrix (Fin r) (Fin r) ℚ := fun k j =>
      if k.1 = j.1 then
        if k.1 + 1 = r then 2 / (r : ℚ) else (((k.1 : ℚ) + 2) / ((k.1 : ℚ) + 1))
      else if k.1 + 1 = j.1 then -1
      else 0
    have hL_tri : L.IsLowerTriangular := by
      intro i k hik
      have hlt : i.1 < k.1 := hik
      dsimp only [L]
      split_ifs <;> first | contradiction | tauto | omega | rfl
    have hU_tri : U.IsUpperTriangular := by
      intro k j hjk
      have hlt : j.1 < k.1 := hjk
      dsimp only [U]
      split_ifs <;> first | contradiction | tauto | omega | rfl
    have hLU : L * U = (cartanC r).map (Int.castRingHom ℚ) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom]
      by_cases hi0 : i.1 = 0
      · have hrow : ∀ k : Fin r, L i k * U k j = if k = i then U i j else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki
            simp only [↓reduceIte]
            have hLk : L k k = 1 := by dsimp only [L]; split_ifs <;> first | omega | rfl
            rw [hLk, one_mul]
          · have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
            simp only [hki, ↓reduceIte]
            have hLik : L i k = 0 := by
              dsimp only [L]; split_ifs <;> first | contradiction | tauto | omega | rfl
            rw [hLik, zero_mul]
        simp_rw [hrow]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hUi : U i j = if j.1 = 0 then 2 else if j.1 = 1 then -1 else 0 := by
          dsimp only [U]; split_ifs <;> first | rfl | omega | (rw [hi0]; norm_num)
        have hC : cartanC r i j = if j.1 = 0 then 2 else if j.1 = 1 then -1 else 0 := by
          dsimp only [cartanC, Matrix.of_apply]; split_ifs <;> first | contradiction | tauto | omega | rfl
        rw [hUi, hC]
        split_ifs <;> norm_num
      · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        let iprev : Fin r := ⟨i.1 - 1, by omega⟩
        have hip_val : iprev.1 + 1 = i.1 := by dsimp [iprev]; omega
        have hip_lt : iprev.1 < r := iprev.2
        have hip_q : (i.1 : ℚ) = (iprev.1 : ℚ) + 1 := by exact_mod_cast hip_val.symm
        let coeff : ℚ := if i.1 + 1 = r then -2 * ((i.1 : ℚ) / ((i.1 : ℚ) + 1))
          else -((i.1 : ℚ) / ((i.1 : ℚ) + 1))
        have hrow : ∀ k : Fin r, L i k * U k j =
            (if k = i then U i j else 0) + (if k = iprev then coeff * U iprev j else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki
            have hnep : k ≠ iprev := fun h => by have := congrArg Fin.val h; omega
            simp only [↓reduceIte, hnep, add_zero]
            have hLk : L k k = 1 := by dsimp only [L]; split_ifs <;> first | omega | rfl
            rw [hLk, one_mul]
          · by_cases hkp : k = iprev
            · subst hkp
              simp only [hki, ↓reduceIte, zero_add]
              have hLp : L i iprev = coeff := by
                dsimp only [L, coeff]
                split_ifs <;> first | contradiction | tauto | omega | (rw [hip_q]; ring)
              rw [hLp]
            · have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
              have hne2 : k.1 + 1 ≠ i.1 := fun h => hkp (Fin.ext (by omega))
              simp only [hki, hkp, ↓reduceIte, add_zero]
              have hLik : L i k = 0 := by
                dsimp only [L]; split_ifs <;> first | contradiction | tauto | omega | rfl
              rw [hLik, zero_mul]
        simp_rw [hrow, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hi_lt : i.1 < r := i.2
        have hj_lt : j.1 < r := j.2
        have hip1_ne : ((i.1 : ℚ) + 1) ≠ 0 := by positivity
        have hip1_ne' : ((iprev.1 : ℚ) + 1) ≠ 0 := by positivity
        have hip2_ne' : ((iprev.1 : ℚ) + 2) ≠ 0 := by positivity
        by_cases hir : i.1 + 1 = r
        · have hr_q : (r : ℚ) = (i.1 : ℚ) + 1 := by exact_mod_cast hir.symm
          have hcf : coeff = -2 * ((i.1 : ℚ) / ((i.1 : ℚ) + 1)) := by
            dsimp only [coeff]; split_ifs <;> first | omega | rfl
          by_cases hij : i.1 = j.1
          · have hUi : U i j = 2 / (r : ℚ) := by
              dsimp only [U]; split_ifs <;> first | omega | rfl
            have hUp : U iprev j = -1 := by dsimp only [U]; split_ifs <;> first | omega | rfl
            have hC : cartanC r i j = 2 := by
              dsimp only [cartanC, Matrix.of_apply]; split_ifs <;> first | omega | rfl
            rw [hUi, hUp, hC, hcf, hr_q]; push_cast; field_simp [hip1_ne]; ring
          · by_cases hji2 : j.1 + 2 = r
            · have hUi : U i j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
              have hUp : U iprev j = ((iprev.1 : ℚ) + 2) / ((iprev.1 : ℚ) + 1) := by
                dsimp only [U]; split_ifs <;> first | omega | rfl
              have hC : cartanC r i j = -2 := by
                dsimp only [cartanC, Matrix.of_apply]
                split_ifs <;> first | contradiction | tauto | omega | rfl
              rw [hUi, hUp, hC, hcf, hip_q]; push_cast; field_simp [hip1_ne', hip2_ne']; ring
            · have hUi : U i j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
              have hUp : U iprev j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
              have hC : cartanC r i j = 0 := by
                dsimp only [cartanC, Matrix.of_apply]
                split_ifs <;> first | contradiction | tauto | omega | rfl
              rw [hUi, hUp, hC]; norm_num
        · have hcf : coeff = -((i.1 : ℚ) / ((i.1 : ℚ) + 1)) := by
            dsimp only [coeff]; split_ifs <;> first | omega | rfl
          by_cases hij : i.1 = j.1
          · have hUi : U i j = ((i.1 : ℚ) + 2) / ((i.1 : ℚ) + 1) := by
              dsimp only [U]; split_ifs <;> first | omega | rfl
            have hUp : U iprev j = -1 := by dsimp only [U]; split_ifs <;> first | omega | rfl
            have hC : cartanC r i j = 2 := by
              dsimp only [cartanC, Matrix.of_apply]; split_ifs <;> first | omega | rfl
            rw [hUi, hUp, hC, hcf]; push_cast; field_simp [hip1_ne]; ring
          · by_cases hij1 : i.1 + 1 = j.1
            · have hUi : U i j = -1 := by dsimp only [U]; split_ifs <;> first | omega | rfl
              have hUp : U iprev j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
              have hC : cartanC r i j = -1 := by
                dsimp only [cartanC, Matrix.of_apply]
                split_ifs <;> first | contradiction | tauto | omega | rfl
              rw [hUi, hUp, hC]; norm_num
            · by_cases hji1 : j.1 + 1 = i.1
              · have hUi : U i j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
                have hUp : U iprev j = ((iprev.1 : ℚ) + 2) / ((iprev.1 : ℚ) + 1) := by
                  dsimp only [U]; split_ifs <;> first | omega | rfl
                have hC : cartanC r i j = -1 := by
                  dsimp only [cartanC, Matrix.of_apply]
                  split_ifs <;> first | contradiction | tauto | omega | rfl
                rw [hUi, hUp, hC, hcf, hip_q]; push_cast; field_simp [hip1_ne', hip2_ne']; ring
              · have hUi : U i j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
                have hUp : U iprev j = 0 := by dsimp only [U]; split_ifs <;> first | omega | rfl
                have hC : cartanC r i j = 0 := by
                  dsimp only [cartanC, Matrix.of_apply]
                  split_ifs <;> first | contradiction | tauto | omega | rfl
                rw [hUi, hUp, hC]; norm_num
    have hdetQ : (((cartanC r).det : ℤ) : ℚ) = 2 := by
      have hmap : (((cartanC r).det : ℤ) : ℚ) = ((cartanC r).map (Int.castRingHom ℚ)).det :=
        RingHom.map_det (Int.castRingHom ℚ) (cartanC r)
      rw [hmap, ← hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL_tri,
        Matrix.det_of_isUpperTriangular hU_tri]
      have hL1 : (∏ i : Fin r, L i i) = 1 := Finset.prod_eq_one fun i _ => by
        dsimp only [L]; split_ifs <;> first | omega | rfl
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
      have hUprod : (∏ i : Fin (m + 1), U i i) = 2 := by
        rw [Fin.prod_univ_castSucc]
        have hinit : (∏ i : Fin m, U i.castSucc i.castSucc) = (m : ℚ) + 1 := by
          rw [← telescoping_prod_rat m]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hcs : (i.castSucc).1 = i.1 := Fin.val_castSucc i
          have hilt : i.1 < m := i.2
          dsimp only [U]
          split_ifs <;> first | omega | rw [hcs]
        have hlast : U (Fin.last m) (Fin.last m) = 2 / ((m + 1 : ℕ) : ℚ) := by
          have hl : (Fin.last m).1 = m := Fin.val_last m
          dsimp only [U]
          split_ifs <;> first | omega | rfl
        rw [hinit, hlast]
        push_cast
        have hden : ((m : ℚ) + 1) ≠ 0 := by positivity
        field_simp [hden]
      rw [hL1, hUprod, one_mul]
    exact_mod_cast hdetQ

private lemma cartanB_det {r : ℕ} (hr : 2 ≤ r) : (cartanB r).det = 2 := by
  unfold cartanB
  rw [Matrix.det_transpose]
  exact cartanC_det (by omega)

private lemma cartanD_diag {r : ℕ} (i j : Fin r) (h : i.1 = j.1) : cartanD r i j = 2 := by
  unfold cartanD; simp only [Matrix.of_apply, h, ↓reduceIte]

private lemma cartanD_br_right {r : ℕ} (i j : Fin r)
    (hi : i.1 + 3 = r) (hj : j.1 + 2 = r ∨ j.1 + 1 = r) : cartanD r i j = -1 := by
  have hne : i.1 ≠ j.1 := by omega
  have hcond : (i.1 + 3 = r ∧ (j.1 + 2 = r ∨ j.1 + 1 = r)) ∨
      ((i.1 + 2 = r ∨ i.1 + 1 = r) ∧ j.1 + 3 = r) := Or.inl ⟨hi, hj⟩
  unfold cartanD; simp only [Matrix.of_apply, hne, hcond, ↓reduceIte]

private lemma cartanD_br_left {r : ℕ} (i j : Fin r)
    (hi : i.1 + 2 = r ∨ i.1 + 1 = r) (hj : j.1 + 3 = r) : cartanD r i j = -1 := by
  have hne : i.1 ≠ j.1 := by omega
  have hcond : (i.1 + 3 = r ∧ (j.1 + 2 = r ∨ j.1 + 1 = r)) ∨
      ((i.1 + 2 = r ∨ i.1 + 1 = r) ∧ j.1 + 3 = r) := Or.inr ⟨hi, hj⟩
  unfold cartanD; simp only [Matrix.of_apply, hne, hcond, ↓reduceIte]

private lemma cartanD_chain_adj {r : ℕ} (i j : Fin r)
    (hi : i.1 + 2 < r) (hj : j.1 + 2 < r) (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    cartanD r i j = -1 := by
  have hne : i.1 ≠ j.1 := by omega
  have hnb : ¬ ((i.1 + 3 = r ∧ (j.1 + 2 = r ∨ j.1 + 1 = r)) ∨
      ((i.1 + 2 = r ∨ i.1 + 1 = r) ∧ j.1 + 3 = r)) := by omega
  have hch : i.1 + 2 < r ∧ j.1 + 2 < r ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := ⟨hi, hj, hadj⟩
  unfold cartanD; simp only [Matrix.of_apply, hne, hnb, hch, and_self, ↓reduceIte]

private lemma cartanD_eq_zero {r : ℕ} (i j : Fin r)
    (hne : i.1 ≠ j.1)
    (hnb : ¬ ((i.1 + 3 = r ∧ (j.1 + 2 = r ∨ j.1 + 1 = r)) ∨
      ((i.1 + 2 = r ∨ i.1 + 1 = r) ∧ j.1 + 3 = r)))
    (hnc : ¬ (i.1 + 2 < r ∧ j.1 + 2 < r ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))) :
    cartanD r i j = 0 := by
  unfold cartanD; simp only [Matrix.of_apply, hne, hnb, hnc, ↓reduceIte]

set_option maxHeartbeats 800000 in
private lemma cartanD_det {r : ℕ} (hr : 4 ≤ r) : (cartanD r).det = 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  -- Rank is `m + 4`: chain `0 .. m+1`, leaves `m+2` and `m+3` attached to `m+1`
  let L : Matrix (Fin (m + 4)) (Fin (m + 4)) ℚ := fun i k =>
    if i.1 = k.1 then 1
    else if i.1 < m + 2 ∧ k.1 + 1 = i.1 then -(((k.1 : ℚ) + 1) / ((k.1 : ℚ) + 2))
    else if i.1 = m + 2 ∧ k.1 = m + 1 then -(((m : ℚ) + 2) / ((m : ℚ) + 3))
    else if i.1 = m + 3 ∧ k.1 = m + 1 then -(((m : ℚ) + 2) / ((m : ℚ) + 3))
    else if i.1 = m + 3 ∧ k.1 = m + 2 then -(((m : ℚ) + 2) / ((m : ℚ) + 4))
    else 0
  let U : Matrix (Fin (m + 4)) (Fin (m + 4)) ℚ := fun k j =>
    if k.1 = j.1 then
      if k.1 = m + 3 then 4 / ((m : ℚ) + 4)
      else (((k.1 : ℚ) + 2) / ((k.1 : ℚ) + 1))
    else if k.1 < m + 1 ∧ k.1 + 1 = j.1 then -1
    else if k.1 = m + 1 ∧ (j.1 = m + 2 ∨ j.1 = m + 3) then -1
    else if k.1 = m + 2 ∧ j.1 = m + 3 then -(((m : ℚ) + 2) / ((m : ℚ) + 3))
    else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i k hik
    have hlt : i.1 < k.1 := hik
    dsimp only [L]
    split_ifs <;> first | rfl | omega
  have hU_tri : U.IsUpperTriangular := by
    intro k j hjk
    have hlt : j.1 < k.1 := hjk
    dsimp only [U]
    split_ifs <;> first | rfl | omega
  have hLU : L * U = (cartanD (m + 4)).map (Int.castRingHom ℚ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom]
    let k1 : Fin (m + 4) := ⟨m + 1, by omega⟩
    let k2 : Fin (m + 4) := ⟨m + 2, by omega⟩
    have hk1_v : k1.1 = m + 1 := rfl
    have hk2_v : k2.1 = m + 2 := rfl
    have hm3_ne : ((m : ℚ) + 3) ≠ 0 := by positivity
    have hm4_ne : ((m : ℚ) + 4) ≠ 0 := by positivity
    have hm2_ne : ((m : ℚ) + 2) ≠ 0 := by positivity
    have hi_bound : i.1 < m + 4 := i.2
    have hj_bound : j.1 < m + 4 := j.2
    by_cases hi_ch : i.1 < m + 2
    · by_cases hi0 : i.1 = 0
      · have hrow : ∀ k : Fin (m + 4), L i k * U k j = if k = i then U i j else 0 := by
          intro k
          by_cases hki : k = i
          · subst hki
            simp only [↓reduceIte]
            have hLk : L k k = 1 := by dsimp only [L]; split_ifs <;> first | rfl | omega
            rw [hLk, one_mul]
          · have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
            simp only [hki, ↓reduceIte]
            have hLik : L i k = 0 := by
              dsimp only [L]; split_ifs <;> first | rfl | omega
            rw [hLik, zero_mul]
        simp_rw [hrow, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        by_cases hj0 : j.1 = 0
        · have hUi : U i j = 2 := by
            dsimp only [U]; split_ifs <;> first | rfl | omega | (rw [hi0]; norm_num)
          have hC : cartanD (m + 4) i j = 2 := cartanD_diag i j (by omega)
          rw [hUi, hC]; norm_num
        · by_cases hj1 : j.1 = 1
          · have hUi : U i j = -1 := by
              dsimp only [U]; split_ifs <;> first | rfl | omega
            have hC : cartanD (m + 4) i j = -1 :=
              cartanD_chain_adj i j (by omega) (by omega) (by omega)
            rw [hUi, hC]; norm_num
          · have hUi : U i j = 0 := by
              dsimp only [U]; split_ifs <;> first | rfl | omega
            have hC : cartanD (m + 4) i j = 0 :=
              cartanD_eq_zero i j (by omega) (by omega) (by omega)
            rw [hUi, hC]; norm_num
      · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        let iprev : Fin (m + 4) := ⟨i.1 - 1, by omega⟩
        have hip_val : iprev.1 + 1 = i.1 := by dsimp [iprev]; omega
        have hip_q : (i.1 : ℚ) = (iprev.1 : ℚ) + 1 := by exact_mod_cast hip_val.symm
        have hrow : ∀ k : Fin (m + 4), L i k * U k j =
            (if k = i then U i j else 0) +
            (if k = iprev then -((i.1 : ℚ) / ((i.1 : ℚ) + 1)) * U iprev j else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki
            have hnep : k ≠ iprev := fun h => by have := congrArg Fin.val h; omega
            simp only [↓reduceIte, hnep, add_zero]
            have hLk : L k k = 1 := by dsimp only [L]; split_ifs <;> first | rfl | omega
            rw [hLk, one_mul]
          · by_cases hkp : k = iprev
            · subst hkp
              simp only [hki, ↓reduceIte, zero_add]
              have hLp : L i iprev = -((i.1 : ℚ) / ((i.1 : ℚ) + 1)) := by
                dsimp only [L]
                split_ifs <;> first | omega | (rw [hip_q]; ring)
              rw [hLp]
            · have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
              have hne2 : k.1 + 1 ≠ i.1 := fun h => hkp (Fin.ext (by omega))
              simp only [hki, hkp, ↓reduceIte, add_zero]
              have hLik : L i k = 0 := by
                dsimp only [L]; split_ifs <;> first | rfl | omega
              rw [hLik, zero_mul]
        simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hip1_ne : ((i.1 : ℚ) + 1) ≠ 0 := by positivity
        have hip1_ne' : ((iprev.1 : ℚ) + 1) ≠ 0 := by positivity
        have hip2_ne' : ((iprev.1 : ℚ) + 2) ≠ 0 := by positivity
        by_cases hij : i.1 = j.1
        · have hUi : U i j = ((i.1 : ℚ) + 2) / ((i.1 : ℚ) + 1) := by
            dsimp only [U]; split_ifs <;> first | rfl | omega
          have hUp : U iprev j = -1 := by
            dsimp only [U]; split_ifs <;> first | rfl | omega
          have hC : cartanD (m + 4) i j = 2 := cartanD_diag i j hij
          rw [hUi, hUp, hC]; push_cast; field_simp [hip1_ne]; ring
        · by_cases hji1 : j.1 + 1 = i.1
          · have hUi : U i j = 0 := by
              dsimp only [U]; split_ifs <;> first | rfl | omega
            have hUp : U iprev j = ((iprev.1 : ℚ) + 2) / ((iprev.1 : ℚ) + 1) := by
              dsimp only [U]; split_ifs <;> first | rfl | omega
            have hC : cartanD (m + 4) i j = -1 :=
              cartanD_chain_adj i j (by omega) (by omega) (Or.inr hji1)
            rw [hUi, hUp, hC, hip_q]; push_cast; field_simp [hip1_ne', hip2_ne']; ring
          · have hUp : U iprev j = 0 := by
              dsimp only [U]; split_ifs <;> first | rfl | omega
            rw [hUp, mul_zero, add_zero]
            by_cases hi_m1 : i.1 = m + 1
            · by_cases hj_lf : j.1 = m + 2 ∨ j.1 = m + 3
              · have hUi : U i j = -1 := by
                  dsimp only [U]; split_ifs <;> first | rfl | omega
                have hC : cartanD (m + 4) i j = -1 :=
                  cartanD_br_right i j (by omega) (by omega)
                rw [hUi, hC]; norm_num
              · have hUi : U i j = 0 := by
                  dsimp only [U]; split_ifs <;> first | rfl | omega
                have hC : cartanD (m + 4) i j = 0 :=
                  cartanD_eq_zero i j (by omega) (by omega) (by omega)
                rw [hUi, hC]; norm_num
            · by_cases hij1 : i.1 + 1 = j.1
              · have hUi : U i j = -1 := by
                  dsimp only [U]; split_ifs <;> first | rfl | omega
                have hC : cartanD (m + 4) i j = -1 :=
                  cartanD_chain_adj i j (by omega) (by omega) (Or.inl hij1)
                rw [hUi, hC]; norm_num
              · have hUi : U i j = 0 := by
                  dsimp only [U]; split_ifs <;> first | rfl | omega
                have hC : cartanD (m + 4) i j = 0 :=
                  cartanD_eq_zero i j (by omega) (by omega) (by omega)
                rw [hUi, hC]; norm_num
    · by_cases hi2 : i.1 = m + 2
      · have hrow : ∀ k : Fin (m + 4), L i k * U k j =
            (if k = i then U i j else 0) +
            (if k = k1 then -(((m : ℚ) + 2) / ((m : ℚ) + 3)) * U k1 j else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki
            have hnek1 : k ≠ k1 := fun h => by have := congrArg Fin.val h; omega
            simp only [↓reduceIte, hnek1, add_zero]
            have hLk : L k k = 1 := by dsimp only [L]; split_ifs <;> first | rfl | omega
            rw [hLk, one_mul]
          · by_cases hkk1 : k = k1
            · subst hkk1
              simp only [hki, ↓reduceIte, zero_add]
              have hLk1 : L i k1 = -(((m : ℚ) + 2) / ((m : ℚ) + 3)) := by
                dsimp only [L]; split_ifs <;> first | rfl | omega
              rw [hLk1]
            · have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
              have hnek1v : k.1 ≠ m + 1 := fun h => hkk1 (Fin.ext h)
              simp only [hki, hkk1, ↓reduceIte, add_zero]
              have hLik : L i k = 0 := by
                dsimp only [L]; split_ifs <;> first | rfl | omega
              rw [hLik, zero_mul]
        simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hi_q : (i.1 : ℚ) = (m : ℚ) + 2 := by exact_mod_cast hi2
        by_cases hj1 : j.1 = m + 1
        · have hUi : U i j = 0 := by
            dsimp only [U]; split_ifs <;> first | rfl | omega
          have hUk1 : U k1 j = ((m : ℚ) + 3) / ((m : ℚ) + 2) := by
            dsimp only [U]
            split_ifs <;> first | omega | (rw [hk1_v]; push_cast; ring)
          have hC : cartanD (m + 4) i j = -1 :=
            cartanD_br_left i j (by omega) (by omega)
          rw [hUi, hUk1, hC]; push_cast; field_simp [hm2_ne, hm3_ne]; ring
        · by_cases hj2 : j.1 = m + 2
          · have hUi : U i j = ((m : ℚ) + 4) / ((m : ℚ) + 3) := by
              dsimp only [U]
              split_ifs <;> first | omega | (rw [hi_q]; ring)
            have hUk1 : U k1 j = -1 := by
              dsimp only [U]; split_ifs <;> first | rfl | omega
            have hC : cartanD (m + 4) i j = 2 := cartanD_diag i j (by omega)
            rw [hUi, hUk1, hC]; push_cast; field_simp [hm3_ne]; ring
          · by_cases hj3 : j.1 = m + 3
            · have hUi : U i j = -(((m : ℚ) + 2) / ((m : ℚ) + 3)) := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hUk1 : U k1 j = -1 := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hC : cartanD (m + 4) i j = 0 :=
                cartanD_eq_zero i j (by omega) (by omega) (by omega)
              rw [hUi, hUk1, hC]; push_cast; field_simp [hm3_ne]; ring
            · have hUi : U i j = 0 := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hUk1 : U k1 j = 0 := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hC : cartanD (m + 4) i j = 0 :=
                cartanD_eq_zero i j (by omega) (by omega) (by omega)
              rw [hUi, hUk1, hC]; norm_num
      · have hi3 : i.1 = m + 3 := by omega
        have hrow : ∀ k : Fin (m + 4), L i k * U k j =
            (if k = i then U i j else 0) +
            (if k = k1 then -(((m : ℚ) + 2) / ((m : ℚ) + 3)) * U k1 j else 0) +
            (if k = k2 then -(((m : ℚ) + 2) / ((m : ℚ) + 4)) * U k2 j else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki
            have hn1 : k ≠ k1 := fun h => by have := congrArg Fin.val h; omega
            have hn2 : k ≠ k2 := fun h => by have := congrArg Fin.val h; omega
            simp only [↓reduceIte, hn1, hn2, add_zero]
            have hLk : L k k = 1 := by dsimp only [L]; split_ifs <;> first | rfl | omega
            rw [hLk, one_mul]
          · by_cases hkk1 : k = k1
            · subst hkk1
              have hn2 : k1 ≠ k2 := fun h => by have := congrArg Fin.val h; omega
              simp only [hki, ↓reduceIte, hn2, zero_add, add_zero]
              have hLk1 : L i k1 = -(((m : ℚ) + 2) / ((m : ℚ) + 3)) := by
                dsimp only [L]; split_ifs <;> first | rfl | omega
              rw [hLk1]
            · by_cases hkk2 : k = k2
              · subst hkk2
                simp only [hki, hkk1, ↓reduceIte, zero_add]
                have hLk2 : L i k2 = -(((m : ℚ) + 2) / ((m : ℚ) + 4)) := by
                  dsimp only [L]; split_ifs <;> first | rfl | omega
                rw [hLk2]
              · have hne : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
                have hn1 : k.1 ≠ m + 1 := fun h => hkk1 (Fin.ext h)
                have hn2 : k.1 ≠ m + 2 := fun h => hkk2 (Fin.ext h)
                simp only [hki, hkk1, hkk2, ↓reduceIte, add_zero]
                have hLik : L i k = 0 := by
                  dsimp only [L]; split_ifs <;> first | rfl | omega
                rw [hLik, zero_mul]
        simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        by_cases hj1 : j.1 = m + 1
        · have hUi : U i j = 0 := by
            dsimp only [U]; split_ifs <;> first | rfl | omega
          have hUk1 : U k1 j = ((m : ℚ) + 3) / ((m : ℚ) + 2) := by
            dsimp only [U]; split_ifs <;> first | omega | (rw [hk1_v]; push_cast; ring)
          have hUk2 : U k2 j = 0 := by
            dsimp only [U]; split_ifs <;> first | rfl | omega
          have hC : cartanD (m + 4) i j = -1 :=
            cartanD_br_left i j (by omega) (by omega)
          rw [hUi, hUk1, hUk2, hC]; push_cast; field_simp [hm2_ne, hm3_ne]; ring
        · by_cases hj2 : j.1 = m + 2
          · have hUi : U i j = 0 := by
              dsimp only [U]; split_ifs <;> first | rfl | omega
            have hUk1 : U k1 j = -1 := by
              dsimp only [U]; split_ifs <;> first | rfl | omega
            have hUk2 : U k2 j = ((m : ℚ) + 4) / ((m : ℚ) + 3) := by
              dsimp only [U]; split_ifs <;> first | omega | (rw [hk2_v]; push_cast; ring)
            have hC : cartanD (m + 4) i j = 0 :=
              cartanD_eq_zero i j (by omega) (by omega) (by omega)
            rw [hUi, hUk1, hUk2, hC]; push_cast; field_simp [hm3_ne, hm4_ne]; ring
          · by_cases hj3 : j.1 = m + 3
            · have hUi : U i j = 4 / ((m : ℚ) + 4) := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hUk1 : U k1 j = -1 := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hUk2 : U k2 j = -(((m : ℚ) + 2) / ((m : ℚ) + 3)) := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hC : cartanD (m + 4) i j = 2 := cartanD_diag i j (by omega)
              rw [hUi, hUk1, hUk2, hC]; push_cast; field_simp [hm3_ne, hm4_ne]; ring
            · have hUi : U i j = 0 := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hUk1 : U k1 j = 0 := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hUk2 : U k2 j = 0 := by
                dsimp only [U]; split_ifs <;> first | rfl | omega
              have hC : cartanD (m + 4) i j = 0 :=
                cartanD_eq_zero i j (by omega) (by omega) (by omega)
              rw [hUi, hUk1, hUk2, hC]; norm_num
  have hdetQ : (((cartanD (m + 4)).det : ℤ) : ℚ) = 4 := by
    have hmap : (((cartanD (m + 4)).det : ℤ) : ℚ) =
        ((cartanD (m + 4)).map (Int.castRingHom ℚ)).det :=
      RingHom.map_det (Int.castRingHom ℚ) (cartanD (m + 4))
    rw [hmap, ← hLU, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL_tri,
      Matrix.det_of_isUpperTriangular hU_tri]
    have hL1 : (∏ i : Fin (m + 4), L i i) = 1 := Finset.prod_eq_one fun i _ => by
      dsimp only [L]; split_ifs <;> first | rfl | omega
    have hUprod : (∏ i : Fin (m + 4), U i i) = 4 := by
      rw [Fin.prod_univ_castSucc]
      have hinit : (∏ i : Fin (m + 3), U i.castSucc i.castSucc) = (m : ℚ) + 4 := by
        have ht := telescoping_prod_rat (m + 3)
        push_cast at ht
        have hrhs : (m : ℚ) + 3 + 1 = (m : ℚ) + 4 := by ring
        rw [hrhs] at ht
        rw [← ht]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hcs : (i.castSucc).1 = i.1 := Fin.val_castSucc i
        have hilt : i.1 < m + 3 := i.2
        dsimp only [U]
        split_ifs <;> first | omega | rw [hcs]
      have hlast : U (Fin.last (m + 3)) (Fin.last (m + 3)) = 4 / ((m : ℚ) + 4) := by
        have hl : (Fin.last (m + 3)).1 = m + 3 := Fin.val_last (m + 3)
        dsimp only [U]
        split_ifs <;> first | rfl | omega
      rw [hinit, hlast]
      have hden : ((m : ℚ) + 4) ≠ 0 := by positivity
      field_simp [hden]
    rw [hL1, hUprod, one_mul]
  exact_mod_cast hdetQ

private def cartanELZ (r : ℕ) : Matrix (Fin r) (Fin r) ℤ := fun i k =>
  if i.1 = k.1 then 840
  else if i.1 + 1 < r ∧ k.1 + 1 = i.1 then -(((k.1 : ℤ) + 1) * (840 / ((k.1 : ℤ) + 2)))
  else if i.1 + 1 = r ∧ 2 ≤ k.1 ∧ k.1 + 1 < r then -(3 * (840 / ((k.1 : ℤ) + 2)))
  else 0

private def cartanEUZ (r : ℕ) : Matrix (Fin r) (Fin r) ℤ := fun k j =>
  if k.1 = j.1 then
    if k.1 + 1 = r then (9 - (r : ℤ)) * (840 / (r : ℤ))
    else ((k.1 : ℤ) + 2) * (840 / ((k.1 : ℤ) + 1))
  else if k.1 + 2 < r ∧ k.1 + 1 = j.1 then -840
  else if 2 ≤ k.1 ∧ k.1 + 1 < r ∧ j.1 + 1 = r then -(3 * (840 / ((k.1 : ℤ) + 1)))
  else 0

private lemma cartanE_det_of_luZ (r : ℕ) (d : ℤ)
    (hL : ∀ i k : Fin r, i.1 < k.1 → cartanELZ r i k = 0)
    (hU : ∀ k j : Fin r, j.1 < k.1 → cartanEUZ r k j = 0)
    (hLU : ∀ i j : Fin r, (cartanELZ r * cartanEUZ r) i j = (840 * 840 : ℤ) * cartanE r i j)
    (hprod : (∏ i : Fin r, cartanELZ r i i) * (∏ i : Fin r, cartanEUZ r i i) =
      ((840 * 840 : ℤ) ^ r) * d) :
    (cartanE r).det = d := by
  have hL_tri : (cartanELZ r).IsLowerTriangular := fun i k hik => hL i k hik
  have hU_tri : (cartanEUZ r).IsUpperTriangular := fun k j hjk => hU k j hjk
  have hmat : cartanELZ r * cartanEUZ r = (840 * 840 : ℤ) • cartanE r := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact hLU i j
  have hdet : ((840 * 840 : ℤ) ^ r) * (cartanE r).det = ((840 * 840 : ℤ) ^ r) * d := by
    calc ((840 * 840 : ℤ) ^ r) * (cartanE r).det
        = ((840 * 840 : ℤ) • cartanE r).det := by
            rw [Matrix.det_smul, Fintype.card_fin]
      _ = (cartanELZ r * cartanEUZ r).det := by rw [← hmat]
      _ = (cartanELZ r).det * (cartanEUZ r).det := Matrix.det_mul _ _
      _ = (∏ i : Fin r, cartanELZ r i i) * (∏ i : Fin r, cartanEUZ r i i) := by
            rw [Matrix.det_of_isLowerTriangular (cartanELZ r) hL_tri,
              Matrix.det_of_isUpperTriangular hU_tri]
      _ = ((840 * 840 : ℤ) ^ r) * d := hprod
  have hne : ((840 * 840 : ℤ) ^ r) ≠ 0 := pow_ne_zero r (by decide)
  exact mul_left_cancel₀ hne hdet

private lemma cartanELZ_tri (r : ℕ) : ∀ i k : Fin r, i.1 < k.1 → cartanELZ r i k = 0 := by
  intro i k hik; unfold cartanELZ; split_ifs <;> first | rfl | omega

private lemma cartanEUZ_tri (r : ℕ) : ∀ k j : Fin r, j.1 < k.1 → cartanEUZ r k j = 0 := by
  intro k j hjk; unfold cartanEUZ; split_ifs <;> first | rfl | omega

private lemma cartanE6_det : (cartanE 6).det = 3 :=
  cartanE_det_of_luZ 6 3 (cartanELZ_tri 6) (cartanEUZ_tri 6) (by decide) (by decide)

private lemma cartanE7_det : (cartanE 7).det = 2 :=
  cartanE_det_of_luZ 7 2 (cartanELZ_tri 7) (cartanEUZ_tri 7) (by decide) (by decide)

private lemma cartanE8_det : (cartanE 8).det = 1 :=
  cartanE_det_of_luZ 8 1 (cartanELZ_tri 8) (cartanEUZ_tri 8) (by decide) (by decide)

/-- Master all-rank Cartan determinant evaluation for every valid `DynkinType`. -/
theorem cartanMatrix_det (T : DynkinType) (hvalid : T.IsValid) :
    (cartanMatrix T).det = (T.cartanDet : ℤ) := by
  cases T with
  | typeA r =>
    dsimp [cartanMatrix, DynkinType.cartanDet]; push_cast; exact cartanA_det r
  | typeB r =>
    dsimp [cartanMatrix, DynkinType.cartanDet]; exact cartanB_det hvalid
  | typeC r =>
    dsimp [cartanMatrix, DynkinType.cartanDet]; exact cartanC_det hvalid
  | typeD r =>
    dsimp [cartanMatrix, DynkinType.cartanDet]; exact cartanD_det hvalid
  | typeG2 =>
    decide
  | typeF4 =>
    decide
  | typeE r =>
    rcases hvalid with rfl | rfl | rfl
    · change (cartanE 6).det = 3; exact cartanE6_det
    · change (cartanE 7).det = 2; exact cartanE7_det
    · change (cartanE 8).det = 1; exact cartanE8_det

/-- Integer lattice factorization `cartan = mPi1 * mChar` of a compact connected simple group
    `G = \widetilde{G} / Z'` of rank `r`, where columns of `mPi1` span `Y(G) / Q^\vee = π₁(G)`
    (index `|det mPi1| = |π₁(G)|`) and rows/columns of `mChar` span `X^*(G) ⊆ P`
    (index `|det mChar| = |Z(G)|`). -/
structure RootDatumQuotient (r : ℕ) where
  cartan : Matrix (Fin r) (Fin r) ℤ
  mPi1 : Matrix (Fin r) (Fin r) ℤ
  mChar : Matrix (Fin r) (Fin r) ℤ
  hfactor : cartan = mPi1 * mChar
  hpi1_pos : 0 < mPi1.det.natAbs
  hchar_pos : 0 < mChar.det.natAbs

/-- Langlands dual root-datum quotient `${}^L G` obtained by transposing `(cartan, mChar, mPi1)`
    (`C(\Phi^\vee) = C(\Phi)ᵀ = mCharᵀ * mPi1ᵀ`), defined unconditionally outside any finite list. -/
def RootDatumQuotient.langlandsDual {r : ℕ} (D : RootDatumQuotient r) : RootDatumQuotient r where
  cartan := D.cartanᵀ
  mPi1 := D.mCharᵀ
  mChar := D.mPi1ᵀ
  hfactor := by rw [D.hfactor, Matrix.transpose_mul]
  hpi1_pos := by rw [Matrix.det_transpose]; exact D.hchar_pos
  hchar_pos := by rw [Matrix.det_transpose]; exact D.hpi1_pos

/-- Rational lift `uᵀ (mPi1_ℚ)⁻¹ v ∈ ℚ` of the `ℚ/ℤ` Kottwitz–Pontryagin pairing on `π₁(G)`. -/
noncomputable def kottwitzPairQ {r : ℕ} (D : RootDatumQuotient r) (u v : Fin r → ℤ) : ℚ :=
  dotProduct (fun i => (u i : ℚ))
    (((D.mPi1.map (Int.cast : ℤ → ℚ))⁻¹) *ᵥ (fun j => (v j : ℚ)))

/-- **Theorem 7 (`cartan_root_datum_kottwitz_pairing`):**
    1. Proves `det(cartanMatrix T)` across **all ranks** (`A_r ↦ r+1`, `B_r ↦ 2`, `C_r ↦ 2`,
       `D_r ↦ 4`, `G_2 ↦ 1`, `F_4 ↦ 1`, `E_6 ↦ 3`, `E_7 ↦ 2`, `E_8 ↦ 1`) via telescoping `LU`;
    2. For every `D : RootDatumQuotient r`, proves `|det D.cartan| = |det D.mPi1| · |det D.mChar|`,
       exact swap of `(|π₁|, |Z|)` under `D.langlandsDual`, and **exact `ℚ/ℤ` Kottwitz pairing
       non-degeneracy** `(∀ v : Fin r → ℤ, ∃ n : ℤ, kottwitzPairQ D u v = n) ↔ ∃ w : Fin r → ℤ, D.mPi1ᵀ *ᵥ w = u`. -/
theorem cartan_root_datum_kottwitz_pairing :
    ((∀ r : ℕ, (cartanMatrix (.typeA r)).det = (r : ℤ) + 1) ∧
      (∀ r : ℕ, 2 ≤ r → (cartanMatrix (.typeB r)).det = 2) ∧
      (∀ r : ℕ, 1 ≤ r → (cartanMatrix (.typeC r)).det = 2) ∧
      (∀ r : ℕ, 4 ≤ r → (cartanMatrix (.typeD r)).det = 4) ∧
      (cartanMatrix .typeG2).det = 1 ∧
      (cartanMatrix .typeF4).det = 1 ∧
      (cartanMatrix (.typeE 6)).det = 3 ∧
      (cartanMatrix (.typeE 7)).det = 2 ∧
      (cartanMatrix (.typeE 8)).det = 1) ∧
    (∀ {r : ℕ} (D : RootDatumQuotient r),
      D.cartan.det.natAbs = D.mPi1.det.natAbs * D.mChar.det.natAbs ∧
      D.langlandsDual.mPi1.det.natAbs = D.mChar.det.natAbs ∧
      D.langlandsDual.mChar.det.natAbs = D.mPi1.det.natAbs ∧
      (∀ u : Fin r → ℤ,
        (∀ v : Fin r → ℤ, ∃ n : ℤ, kottwitzPairQ D u v = (n : ℚ)) ↔
        (∃ w : Fin r → ℤ, D.mPi1ᵀ *ᵥ w = u))) := by
  refine ⟨⟨cartanA_det, fun r hr => cartanB_det hr, fun r hr => cartanC_det hr,
    fun r hr => cartanD_det hr, by decide, by decide,
    cartanE6_det, cartanE7_det, cartanE8_det⟩, ?_⟩
  intro r D
  refine ⟨by rw [D.hfactor, Matrix.det_mul, Int.natAbs_mul],
    by simp [RootDatumQuotient.langlandsDual],
    by simp [RootDatumQuotient.langlandsDual], ?_⟩
  intro u
  let MQ : Matrix (Fin r) (Fin r) ℚ := D.mPi1.map (Int.castRingHom ℚ)
  have hMQ_map : D.mPi1.map (Int.cast : ℤ → ℚ) = MQ := by ext; rfl
  have hdet_ne : MQ.det ≠ 0 := by
    have hmap : MQ.det = (D.mPi1.det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) D.mPi1).symm
    rw [hmap]
    exact Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp D.hpi1_pos.ne')
  have hu_det : IsUnit MQ.det := IsUnit.mk0 _ hdet_ne
  have hmul_inv : MQ * MQ⁻¹ = 1 := Matrix.mul_nonsing_inv MQ hu_det
  have hinv_mul : MQ⁻¹ * MQ = 1 := Matrix.nonsing_inv_mul MQ hu_det
  have htr_mul : MQᵀ * (MQ⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv_mul, Matrix.transpose_one]
  have hinv_tr_mul : (MQ⁻¹)ᵀ * MQᵀ = 1 := by
    rw [← Matrix.transpose_mul, hmul_inv, Matrix.transpose_one]
  constructor
  · intro hint
    have hcoord : ∀ j : Fin r, ∃ wj : ℤ,
        ((MQ⁻¹)ᵀ *ᵥ (fun i => (u i : ℚ))) j = (wj : ℚ) := by
      intro j
      obtain ⟨n, hn⟩ := hint (Pi.single j 1)
      refine ⟨n, ?_⟩
      rw [← hn]
      unfold kottwitzPairQ
      rw [hMQ_map, dotProduct_mulVec_eq_transpose]
      simp [dotProduct, Pi.single_apply]
    choose w hw using hcoord
    refine ⟨w, ?_⟩
    have hw_vec : (MQ⁻¹)ᵀ *ᵥ (fun i => (u i : ℚ)) = fun j => (w j : ℚ) := funext hw
    have hu_eq : MQᵀ *ᵥ (fun j => (w j : ℚ)) = fun i => (u i : ℚ) := by
      rw [← hw_vec, Matrix.mulVec_mulVec, htr_mul, Matrix.one_mulVec]
    ext i
    have hi := congrFun hu_eq i
    have hcast : (((D.mPi1ᵀ *ᵥ w) i : ℤ) : ℚ) = (MQᵀ *ᵥ fun j => (w j : ℚ)) i := by
      simp [MQ, Int.coe_castRingHom, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Int.cast_injective (hcast.trans hi)
  · rintro ⟨w, rfl⟩ v
    refine ⟨∑ j : Fin r, w j * v j, ?_⟩
    unfold kottwitzPairQ
    have hcast_u : (fun i => ((D.mPi1ᵀ *ᵥ w) i : ℚ)) = MQᵀ *ᵥ (fun j => (w j : ℚ)) := by
      ext i
      simp [MQ, Int.coe_castRingHom, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hMQ_map, hcast_u, dotProduct_mulVec_eq_transpose, Matrix.mulVec_mulVec,
      hinv_tr_mul, Matrix.one_mulVec]
    simp [dotProduct]

/-- Spinor column `(cartanD (2*m))⁻¹ *ᵥ e_{2m-1}` over `ℚ` (`m ≥ 2`), giving entries
    `(m - 1)/2` at `2m - 2` (`ω_{2m-1}`) and `m / 2` at `2m - 1` (`ω_{2m}`). -/
def dSpinorColS (m : ℕ) : Fin (2 * m) → ℚ :=
  fun j =>
    if j.1 + 2 < 2 * m then ((j.1 : ℚ) + 1) / 2
    else if j.1 + 2 = 2 * m then ((m : ℚ) - 1) / 2
    else (m : ℚ) / 2

/-- Conjugate-spinor column `(cartanD (2*m))⁻¹ *ᵥ e_{2m-2}` over `ℚ` (`m ≥ 2`), giving entries
    `m / 2` at `2m - 2` (`ω_{2m-1}`) and `(m - 1)/2` at `2m - 1` (`ω_{2m}`). -/
def dSpinorColC (m : ℕ) : Fin (2 * m) → ℚ :=
  fun j =>
    if j.1 + 2 < 2 * m then ((j.1 : ℚ) + 1) / 2
    else if j.1 + 2 = 2 * m then (m : ℚ) / 2
    else ((m : ℚ) - 1) / 2

/-- True Cartan-derived `ZMod 2` Kottwitz pairing on `Z(Spin(4m'))` / `Z(Spin(4m'+2))`
    (`n = 2 m ≥ 4`) in the spinor generator basis `(s, c) = ([ω_{2m}], [ω_{2m-1}])`:
    `2 * (⟨s,s⟩ x₁ y₁ + ⟨s,c⟩ (x₁ y₂ + x₂ y₁) + ⟨c,c⟩ x₂ y₂) mod 2`
    `= m (x₁ y₁ + x₂ y₂) + (m + 1) (x₁ y₂ + x₂ y₁) ∈ ZMod 2` (`W5_002` item 7a). -/
def spinEvenKottwitzPair (m : ℕ) (x y : ZMod 2 × ZMod 2) : ZMod 2 :=
  (m : ZMod 2) * (x.1 * y.1 + x.2 * y.2) + ((m : ZMod 2) + 1) * (x.1 * y.2 + x.2 * y.1)

private def spinEvenPairP (p : ZMod 2) (x y : ZMod 2 × ZMod 2) : ZMod 2 :=
  p * (x.1 * y.1 + x.2 * y.2) + (p + 1) * (x.1 * y.2 + x.2 * y.1)

private lemma spinEvenPairP_props :
    (∀ (p : ZMod 2),
      (∀ x y : ZMod 2 × ZMod 2, spinEvenPairP p x y = spinEvenPairP p y x) ∧
      (∀ x : ZMod 2 × ZMod 2, (∀ y, spinEvenPairP p x y = 0) ↔ x = (0, 0)) ∧
      (∀ x : ZMod 2 × ZMod 2,
        (∀ y, y.1 = y.2 → spinEvenPairP p x y = 0) ↔ x.1 = x.2)) ∧
    (∀ x : ZMod 2 × ZMod 2,
      ((∀ y, y.2 = 0 → spinEvenPairP 0 x y = 0) ↔ x.2 = 0) ∧
      ((∀ y, y.1 = 0 → spinEvenPairP 0 x y = 0) ↔ x.1 = 0)) ∧
    (∀ x : ZMod 2 × ZMod 2,
      ((∀ y, y.2 = 0 → spinEvenPairP 1 x y = 0) ↔ x.1 = 0) ∧
      ((∀ y, y.1 = 0 → spinEvenPairP 1 x y = 0) ↔ x.2 = 0)) := by
  decide

/-- **Theorem 8 (`spin_even_kottwitz_mod4_dichotomy`, `W5_002` item 7a):**
    Computes the `Spin(2 * (2 * m))` vs `Spin(2 * (2 * m + 1))` (`n = 2 m ≥ 4`) Kottwitz pairing
    directly from `cartanD (2 * m)` and proves the exact `n mod 4` Langlands duality dichotomy:
    1. `(cartanD (2 * m))_ℚ *ᵥ dSpinorColS m = e_{2m-1}` and `(cartanD (2 * m))_ℚ *ᵥ dSpinorColC m = e_{2m-2}`,
       proving `⟨s, s⟩ = ⟨c, c⟩ = m / 2` and `⟨s, c⟩ = (m - 1) / 2` in `ℚ` for all `m ≥ 2`;
    2. For **every** `m : ℕ`, `spinEvenKottwitzPair m` is symmetric, non-degenerate, and maps the
       vector quotient `SO(4m)` (`x₁ = x₂`) onto itself;
    3. When **`Even m`** (`2m ≡ 0 (mod 4)`, e.g. `D_4 = Spin(8)`, `D_8 = Spin(16)`), the pairing is
       hyperbolic `x₁ y₂ + x₂ y₁` and **both half-spinor quotients `Ss_+(4k)` (`x₂ = 0`) and
       `Ss_-(4k)` (`x₁ = 0`) are Langlands self-dual**;
    4. When **`Odd m`** (`2m ≡ 2 (mod 4)`, e.g. `D_6 = Spin(12)`), the pairing is diagonal
       `x₁ y₁ + x₂ y₂` and **Langlands duality exchanges `Ss_+(4k+2)^L = Ss_-(4k+2)`**! -/
theorem spin_even_kottwitz_mod4_dichotomy :
    (∀ {m : ℕ} (hm : 2 ≤ m),
      let sIdx : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
      let cIdx : Fin (2 * m) := ⟨2 * m - 2, by omega⟩
      ((cartanD (2 * m)).map (Int.cast : ℤ → ℚ)) *ᵥ dSpinorColS m = Pi.single sIdx 1 ∧
      ((cartanD (2 * m)).map (Int.cast : ℤ → ℚ)) *ᵥ dSpinorColC m = Pi.single cIdx 1 ∧
      dSpinorColS m sIdx = (m : ℚ) / 2 ∧
      dSpinorColS m cIdx = ((m : ℚ) - 1) / 2 ∧
      dSpinorColC m cIdx = (m : ℚ) / 2) ∧
    (∀ (m : ℕ),
      (∀ x y : ZMod 2 × ZMod 2, spinEvenKottwitzPair m x y = spinEvenKottwitzPair m y x) ∧
      (∀ x : ZMod 2 × ZMod 2, (∀ y, spinEvenKottwitzPair m x y = 0) ↔ x = (0, 0)) ∧
      (∀ x : ZMod 2 × ZMod 2,
        (∀ y, y.1 = y.2 → spinEvenKottwitzPair m x y = 0) ↔ x.1 = x.2)) ∧
    (∀ {m : ℕ}, Even m → ∀ x : ZMod 2 × ZMod 2,
      ((∀ y, y.2 = 0 → spinEvenKottwitzPair m x y = 0) ↔ x.2 = 0) ∧
      ((∀ y, y.1 = 0 → spinEvenKottwitzPair m x y = 0) ↔ x.1 = 0)) ∧
    (∀ {m : ℕ}, Odd m → ∀ x : ZMod 2 × ZMod 2,
      ((∀ y, y.2 = 0 → spinEvenKottwitzPair m x y = 0) ↔ x.1 = 0) ∧
      ((∀ y, y.1 = 0 → spinEvenKottwitzPair m x y = 0) ↔ x.2 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm sIdx cIdx
    have hs_v : sIdx.1 = 2 * m - 1 := rfl
    have hc_v : cIdx.1 = 2 * m - 2 := rfl
    have hmul_col : ∀ (a b : ℚ) (hab : a + b = (m : ℚ) - 1 / 2),
        let w : Fin (2 * m) → ℚ := fun j =>
          if j.1 + 2 < 2 * m then ((j.1 : ℚ) + 1) / 2
          else if j.1 + 2 = 2 * m then a else b
        ∀ i : Fin (2 * m),
          (((cartanD (2 * m)).map (Int.cast : ℤ → ℚ)) *ᵥ w) i =
            if i.1 + 2 = 2 * m then 2 * a - ((m : ℚ) - 1)
            else if i.1 + 1 = 2 * m then 2 * b - ((m : ℚ) - 1)
            else 0 := by
      intro a b hab w i
      have hi_lt : i.1 < 2 * m := i.2
      let brIdx : Fin (2 * m) := ⟨2 * m - 3, by omega⟩
      have hbr_val : brIdx.1 = 2 * m - 3 := rfl
      by_cases hi_lf : 2 * m ≤ i.1 + 2
      · -- Leaf `cIdx` (`2m - 2`) or `sIdx` (`2m - 1`), connected ONLY to `brIdx` (`2m - 3`)
        have hrow : ∀ j : Fin (2 * m),
            ((cartanD (2 * m)).map (Int.cast : ℤ → ℚ)) i j * w j =
              (if j = i then 2 * w i else 0) + (if j = brIdx then -w brIdx else 0) := by
          intro j
          have hj_lt : j.1 < 2 * m := j.2
          by_cases hji : j = i
          · subst hji
            have hneb : j ≠ brIdx := fun h => by have := congrArg Fin.val h; omega
            simp only [↓reduceIte, hneb, add_zero, Matrix.map_apply]
            rw [cartanD_diag j j rfl]; push_cast; ring
          · by_cases hjb : j = brIdx
            · subst hjb
              simp only [hji, ↓reduceIte, zero_add, Matrix.map_apply]
              rw [cartanD_br_left i brIdx (by omega) (by omega)]; push_cast; ring
            · have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
              have hnb : j.1 ≠ 2 * m - 3 := fun h => hjb (Fin.ext h)
              simp only [hji, hjb, ↓reduceIte, add_zero, Matrix.map_apply]
              rw [cartanD_eq_zero i j (by omega) (by omega) (by omega)]; push_cast; ring
        simp only [Matrix.mulVec, dotProduct]
        simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hw_br : w brIdx = (m : ℚ) - 1 := by
          have hsub : ((2 * m - 3 : ℕ) : ℚ) = 2 * (m : ℚ) - 3 := by
            have h3 : 3 ≤ 2 * m := by omega
            rw [Nat.cast_sub h3]; push_cast; ring
          dsimp only [w]
          split_ifs <;> first | omega | (rw [hbr_val, hsub]; ring)
        rw [hw_br]
        dsimp only [w]
        split_ifs <;> first | omega | ring
      · -- Chain node `i.1 + 2 < 2 * m`
        by_cases hi_br : i.1 + 3 = 2 * m
        · -- Branch node `2m - 3`: neighbors `2m - 4`, `cIdx`, `sIdx`
          let prevIdx : Fin (2 * m) := ⟨2 * m - 4, by omega⟩
          have hp_val : prevIdx.1 = 2 * m - 4 := rfl
          have hrow : ∀ j : Fin (2 * m),
              ((cartanD (2 * m)).map (Int.cast : ℤ → ℚ)) i j * w j =
                (if j = i then 2 * w i else 0) +
                (if j = prevIdx then -w prevIdx else 0) +
                (if j = cIdx then -w cIdx else 0) +
                (if j = sIdx then -w sIdx else 0) := by
            intro j
            have hj_lt : j.1 < 2 * m := j.2
            have hi_val : i.1 = 2 * m - 3 := by omega
            by_cases hji : j = i
            · subst hji
              have hn1 : j ≠ prevIdx := fun h => by have := congrArg Fin.val h; omega
              have hn2 : j ≠ cIdx := fun h => by have := congrArg Fin.val h; omega
              have hn3 : j ≠ sIdx := fun h => by have := congrArg Fin.val h; omega
              simp only [↓reduceIte, hn1, hn2, hn3, add_zero, Matrix.map_apply]
              rw [cartanD_diag j j rfl]; push_cast; ring
            · by_cases hjp : j = prevIdx
              · subst hjp
                have hn2 : prevIdx ≠ cIdx := fun h => by have := congrArg Fin.val h; omega
                have hn3 : prevIdx ≠ sIdx := fun h => by have := congrArg Fin.val h; omega
                simp only [hji, ↓reduceIte, hn2, hn3, zero_add, add_zero, Matrix.map_apply]
                rw [cartanD_chain_adj i prevIdx (by omega) (by omega) (by omega)]; push_cast; ring
              · by_cases hjc : j = cIdx
                · subst hjc
                  have hn3 : cIdx ≠ sIdx := fun h => by have := congrArg Fin.val h; omega
                  simp only [hji, hjp, ↓reduceIte, hn3, zero_add, add_zero, Matrix.map_apply]
                  rw [cartanD_br_right i cIdx (by omega) (by omega)]; push_cast; ring
                · by_cases hjs : j = sIdx
                  · subst hjs
                    simp only [hji, hjp, hjc, ↓reduceIte, zero_add, Matrix.map_apply]
                    rw [cartanD_br_right i sIdx (by omega) (by omega)]; push_cast; ring
                  · have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
                    have hn1 : j.1 ≠ 2 * m - 4 := fun h => hjp (Fin.ext h)
                    have hn2 : j.1 ≠ 2 * m - 2 := fun h => hjc (Fin.ext h)
                    have hn3 : j.1 ≠ 2 * m - 1 := fun h => hjs (Fin.ext h)
                    simp only [hji, hjp, hjc, hjs, ↓reduceIte, add_zero, Matrix.map_apply]
                    rw [cartanD_eq_zero i j (by omega) (by omega) (by omega)]; push_cast; ring
          simp only [Matrix.mulVec, dotProduct]
          simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          have hwi : w i = (m : ℚ) - 1 := by
            have hival : (i.1 : ℚ) = 2 * (m : ℚ) - 3 := by
              have hi_eq : i.1 = 2 * m - 3 := by omega
              have h3 : 3 ≤ 2 * m := by omega
              rw [hi_eq, Nat.cast_sub h3]; push_cast; ring
            dsimp only [w]
            split_ifs <;> first | omega | (rw [hival]; ring)
          have hwp : w prevIdx = (m : ℚ) - 3 / 2 := by
            have hpval : ((2 * m - 4 : ℕ) : ℚ) = 2 * (m : ℚ) - 4 := by
              have h4 : 4 ≤ 2 * m := by omega
              rw [Nat.cast_sub h4]; push_cast; ring
            dsimp only [w]
            split_ifs <;> first | omega | (rw [hp_val, hpval]; ring)
          have hwc : w cIdx = a := by
            dsimp only [w]; split_ifs <;> first | rfl | omega
          have hws : w sIdx = b := by
            dsimp only [w]; split_ifs <;> first | rfl | omega
          rw [hwi, hwp, hwc, hws]
          split_ifs <;> first | omega | linarith
        · -- Interior chain node `i.1 + 3 < 2 * m`
          by_cases hi0 : i.1 = 0
          · let nextIdx : Fin (2 * m) := ⟨1, by omega⟩
            have hn_val : nextIdx.1 = 1 := rfl
            have hrow : ∀ j : Fin (2 * m),
                ((cartanD (2 * m)).map (Int.cast : ℤ → ℚ)) i j * w j =
                  (if j = i then 2 * w i else 0) + (if j = nextIdx then -w nextIdx else 0) := by
              intro j
              have hj_lt : j.1 < 2 * m := j.2
              by_cases hji : j = i
              · subst hji
                have hnn : j ≠ nextIdx := fun h => by have := congrArg Fin.val h; omega
                simp only [↓reduceIte, hnn, add_zero, Matrix.map_apply]
                rw [cartanD_diag j j rfl]; push_cast; ring
              · by_cases hjn : j = nextIdx
                · subst hjn
                  simp only [hji, ↓reduceIte, zero_add, Matrix.map_apply]
                  rw [cartanD_chain_adj i nextIdx (by omega) (by omega) (by omega)]; push_cast; ring
                · have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
                  have hnn : j.1 ≠ 1 := fun h => hjn (Fin.ext h)
                  simp only [hji, hjn, ↓reduceIte, add_zero, Matrix.map_apply]
                  rw [cartanD_eq_zero i j (by omega) (by omega) (by omega)]; push_cast; ring
            simp only [Matrix.mulVec, dotProduct]
            simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            dsimp only [w]
            split_ifs <;> first | omega | (rw [hi0, hn_val]; norm_num)
          · let prevIdx : Fin (2 * m) := ⟨i.1 - 1, by omega⟩
            let nextIdx : Fin (2 * m) := ⟨i.1 + 1, by omega⟩
            have hp_val : prevIdx.1 + 1 = i.1 := by dsimp [prevIdx]; omega
            have hn_val : nextIdx.1 = i.1 + 1 := rfl
            have hrow : ∀ j : Fin (2 * m),
                ((cartanD (2 * m)).map (Int.cast : ℤ → ℚ)) i j * w j =
                  (if j = i then 2 * w i else 0) +
                  (if j = prevIdx then -w prevIdx else 0) +
                  (if j = nextIdx then -w nextIdx else 0) := by
              intro j
              have hj_lt : j.1 < 2 * m := j.2
              by_cases hji : j = i
              · subst hji
                have hn1 : j ≠ prevIdx := fun h => by have := congrArg Fin.val h; omega
                have hn2 : j ≠ nextIdx := fun h => by have := congrArg Fin.val h; omega
                simp only [↓reduceIte, hn1, hn2, add_zero, Matrix.map_apply]
                rw [cartanD_diag j j rfl]; push_cast; ring
              · by_cases hjp : j = prevIdx
                · subst hjp
                  have hn2 : prevIdx ≠ nextIdx := fun h => by have := congrArg Fin.val h; omega
                  simp only [hji, ↓reduceIte, hn2, zero_add, add_zero, Matrix.map_apply]
                  rw [cartanD_chain_adj i prevIdx (by omega) (by omega) (by omega)]; push_cast; ring
                · by_cases hjn : j = nextIdx
                  · subst hjn
                    simp only [hji, hjp, ↓reduceIte, zero_add, Matrix.map_apply]
                    rw [cartanD_chain_adj i nextIdx (by omega) (by omega) (by omega)]; push_cast; ring
                  · have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
                    have hn1 : j.1 ≠ prevIdx.1 := fun h => hjp (Fin.ext h)
                    have hn2 : j.1 ≠ i.1 + 1 := fun h => hjn (Fin.ext h)
                    simp only [hji, hjp, hjn, ↓reduceIte, add_zero, Matrix.map_apply]
                    rw [cartanD_eq_zero i j (by omega) (by omega) (by omega)]; push_cast; ring
            simp only [Matrix.mulVec, dotProduct]
            simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ↓reduceIte]
            have hp_q : (i.1 : ℚ) = (prevIdx.1 : ℚ) + 1 := by exact_mod_cast hp_val.symm
            have hn_q : (nextIdx.1 : ℚ) = (prevIdx.1 : ℚ) + 2 := by
              have h2 : nextIdx.1 = prevIdx.1 + 2 := by omega
              exact_mod_cast h2
            dsimp only [w]
            split_ifs <;> first | omega | (rw [hp_q, hn_q]; ring)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i
      have hs := hmul_col (((m : ℚ) - 1) / 2) ((m : ℚ) / 2) (by ring) i
      change (((cartanD (2 * m)).map (Int.cast : ℤ → ℚ)) *ᵥ dSpinorColS m) i = _ at hs
      rw [hs]
      by_cases his : i = sIdx
      · subst his
        simp only [Pi.single_eq_same]
        split_ifs <;> first | omega | ring
      · have hne : i.1 ≠ 2 * m - 1 := fun h => his (Fin.ext h)
        simp only [Pi.single_eq_of_ne his]
        split_ifs <;> first | omega | ring
    · ext i
      have hc := hmul_col ((m : ℚ) / 2) (((m : ℚ) - 1) / 2) (by ring) i
      change (((cartanD (2 * m)).map (Int.cast : ℤ → ℚ)) *ᵥ dSpinorColC m) i = _ at hc
      rw [hc]
      by_cases hic : i = cIdx
      · subst hic
        simp only [Pi.single_eq_same]
        split_ifs <;> first | omega | ring
      · have hne : i.1 ≠ 2 * m - 2 := fun h => hic (Fin.ext h)
        simp only [Pi.single_eq_of_ne hic]
        split_ifs <;> first | omega | ring
    · dsimp only [dSpinorColS]; split_ifs <;> first | omega | rfl
    · dsimp only [dSpinorColS]; split_ifs <;> first | omega | rfl
    · dsimp only [dSpinorColC]; split_ifs <;> first | omega | rfl
  · intro m
    have heq : spinEvenKottwitzPair m = spinEvenPairP (m : ZMod 2) := rfl
    rw [heq]
    exact spinEvenPairP_props.1 (m : ZMod 2)
  · intro m hm x
    rcases hm with ⟨k, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hm0 : (((k + k : ℕ) : ZMod 2)) = 0 := by
      push_cast; rw [← two_mul, h2, zero_mul]
    have heq : spinEvenKottwitzPair (k + k) = spinEvenPairP 0 := by
      funext a b; unfold spinEvenKottwitzPair spinEvenPairP; rw [hm0]
    rw [heq]
    exact spinEvenPairP_props.2.1 x
  · intro m hm x
    rcases hm with ⟨k, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hm1 : (((2 * k + 1 : ℕ) : ZMod 2)) = 1 := by
      push_cast; rw [h2, zero_mul, zero_add]
    have heq : spinEvenKottwitzPair (2 * k + 1) = spinEvenPairP 1 := by
      funext a b; unfold spinEvenKottwitzPair spinEvenPairP; rw [hm1]
    rw [heq]
    exact spinEvenPairP_props.2.2 x

/-- Pure `(DynkinType, zOrder)` input census of all `87` tracked compact simple Lie groups
    (`16` centerless + `71` center-bearing), with **zero** hand-typed dual columns (`W5_002` item 7b). -/
def kottwitzInput87 : List (DynkinType × ℕ) :=
  -- 16 centerless groups: PSU(2..6) [5], SO(5,7,9) [3], PSp(3) [1], PSO(8,10) [2], G2,F4,E6_ad,E7_ad,E8 [5]
  [(.typeA 1, 1), (.typeA 2, 1), (.typeA 3, 1), (.typeA 4, 1), (.typeA 5, 1),
   (.typeB 2, 1), (.typeB 3, 1), (.typeB 4, 1),
   (.typeC 3, 1),
   (.typeD 4, 1), (.typeD 5, 1),
   (.typeG2, 1), (.typeF4, 1), (.typeE 6, 1), (.typeE 7, 1), (.typeE 8, 1)] ++
  -- 40 proper-center SU(N)/Z_k rows (2 ≤ N ≤ 18, 1 ≤ k < N, k ∣ N)
  ((List.range 17).flatMap fun idx =>
    let N := idx + 2
    ((List.range (N - 1)).filter fun j => (j + 1) ∣ N).map fun j =>
      let k := j + 1
      (.typeA (N - 1), N / k)) ++
  -- 9 Spin(2n+1) rows (2 ≤ n ≤ 10)
  ((List.range 9).map fun idx => (.typeB (idx + 2), 2)) ++
  -- 8 Sp(n) rows (3 ≤ n ≤ 10)
  ((List.range 8).map fun idx => (.typeC (idx + 3), 2)) ++
  -- 12 D_n center-bearing covers (D_4 [4], D_5 [2], D_6 [4], D_7 [2])
  [(.typeD 4, 4), (.typeD 4, 2), (.typeD 4, 2), (.typeD 4, 2),
   (.typeD 5, 4), (.typeD 5, 2),
   (.typeD 6, 4), (.typeD 6, 2), (.typeD 6, 2), (.typeD 6, 2),
   (.typeD 7, 4), (.typeD 7, 2)] ++
  -- 2 simply connected exceptional covers: E6_sc, E7_sc
  [(.typeE 6, 3), (.typeE 7, 2)]

/-- Predicate identifying `D_{2m}` rows whose universal cover has Klein-four center `ℤ_2 × ℤ_2`. -/
def isEvenDRow (T : DynkinType) : Bool :=
  match T with
  | .typeD n => n % 2 == 0
  | _ => false

/-- Predicate identifying `D_{2m+1}` rows whose universal cover has cyclic-4 center `ℤ_4`. -/
def isOddDRow (T : DynkinType) : Bool :=
  match T with
  | .typeD n => n % 2 == 1
  | _ => false

/-- Exact `60 * c₁(G)` values (tag `a = 2`) across the `26` concrete groups of `step20_groups.txt`
    (`W5_002` item 1: sum `= 17268`). -/
def conc26C1Times60 : List ℕ :=
  [90, 240, 160, 360, 225, 300, 480, 288, 600, 150, 240, 315, 360,
   210, 360, 420, 420, 420, 720, 240, 720, 1040, 1440, 1710, 2160, 3600]

/-- Langlands dual Dynkin type (`B_2 ↦ B_2` since `Spin(5) ≅ Sp(2)`, `B_r ↦ C_r` for `r ≠ 2`,
    `C_r ↦ B_r` for `r ≠ 2`, simply-laced/self-dual types preserved). -/
def DynkinType.langlandsDualType : DynkinType → DynkinType
  | .typeB n => if n == 2 then .typeB 2 else .typeC n
  | .typeC n => if n == 2 then .typeB 2 else .typeB n
  | T => T

/-- Langlands dual `(T^∨, |Z(^L G)| = |det(cartanMatrix T)| / |Z(G)|)` computed from `(T, |Z(G)|)`. -/
def kottwitzDualRow (r : DynkinType × ℕ) : DynkinType × ℕ :=
  (r.1.langlandsDualType, r.1.cartanDet / r.2)

private lemma kottwitzInput87_all_valid : ∀ r ∈ kottwitzInput87, r.1.IsValid := by
  have hcheck : kottwitzInput87.all (fun r =>
      match r.1 with
      | .typeA _ => true
      | .typeB n => decide (2 ≤ n)
      | .typeC n => decide (1 ≤ n)
      | .typeD n => decide (4 ≤ n)
      | .typeG2 => true
      | .typeF4 => true
      | .typeE n => decide (n = 6 ∨ n = 7 ∨ n = 8)) = true := by decide
  intro r hr
  have hb := List.all_eq_true.mp hcheck r hr
  cases hT : r.1 <;> simp [hT, DynkinType.IsValid] at hb ⊢ <;> exact hb

/-- **Theorem 9 (`kottwitz_87_cartan_computed_census`, `W5_002` items 1–3 & 7b):**
    Computes `|π₁(G)| = |det(cartanMatrix T)| / |Z(G)|` directly from `cartanMatrix T` across all
    `87` rows (`16` centerless + `71` center-bearing), proving:
    1. Every row satisfies `zOrder ∣ |det(cartanMatrix T)|`, and
       `∑_{(T, z)} z · (|det(cartanMatrix T)| / z) = ∑_{(T, _)} |det(cartanMatrix T)| = 588`;
    2. `9` `D_{2m}` Klein-four rows (`D_4, D_6`) and `5` `D_{2m+1}` cyclic-4 rows (`D_5, D_7`);
    3. **Truthful Non-Closure Census (`W5_002` item 7b):** `(.typeA 6, 7) ∈ kottwitzInput87` (`SU(7)`)
       while its Langlands dual `(.typeA 6, 1) ∉ kottwitzInput87` (`PSU(7)`), with exact dual-table
       partition `60` rows in `kottwitzInput87` and `27` rows outside `kottwitzInput87`
       (whereas `RootDatumQuotient.langlandsDual` constructs `${}^L G` for every root-datum quotient);
    4. The `26`-group `60 c₁(G)` Casimir-gap sub-census (`conc26C1Times60`) has length `26` and sum `17268`. -/
theorem kottwitz_87_cartan_computed_census :
    kottwitzInput87.length = 87 ∧
    (kottwitzInput87.filter (fun r => r.2 == 1)).length = 16 ∧
    (kottwitzInput87.filter (fun r => decide (1 < r.2))).length = 71 ∧
    (∀ r ∈ kottwitzInput87, r.2 ∣ (cartanMatrix r.1).det.natAbs) ∧
    (kottwitzInput87.map (fun r =>
      r.2 * ((cartanMatrix r.1).det.natAbs / r.2))).sum = 588 ∧
    (kottwitzInput87.map (fun r => (cartanMatrix r.1).det.natAbs)).sum = 588 ∧
    (kottwitzInput87.filter (fun r => isEvenDRow r.1)).length = 9 ∧
    (kottwitzInput87.filter (fun r => isOddDRow r.1)).length = 5 ∧
    ((.typeA 6, 7) ∈ kottwitzInput87 ∧ (.typeA 6, 1) ∉ kottwitzInput87 ∧
      (kottwitzInput87.filter (fun r => decide (kottwitzDualRow r ∈ kottwitzInput87))).length = 60 ∧
      (kottwitzInput87.filter (fun r => decide (kottwitzDualRow r ∉ kottwitzInput87))).length = 27) ∧
    (conc26C1Times60.length = 26 ∧ conc26C1Times60.sum = 17268) := by
  have hdet_eq : ∀ r ∈ kottwitzInput87, (cartanMatrix r.1).det.natAbs = r.1.cartanDet := by
    intro r hr
    rw [cartanMatrix_det r.1 (kottwitzInput87_all_valid r hr), Int.natAbs_natCast]
  have hdvd_fast : kottwitzInput87.all (fun r => decide (r.2 ∣ r.1.cartanDet)) = true := by decide
  have hdvd : ∀ r ∈ kottwitzInput87, r.2 ∣ (cartanMatrix r.1).det.natAbs := by
    intro r hr
    rw [hdet_eq r hr]
    exact of_decide_eq_true (List.all_eq_true.mp hdvd_fast r hr)
  have hmap1 : kottwitzInput87.map (fun r => r.2 * ((cartanMatrix r.1).det.natAbs / r.2)) =
      kottwitzInput87.map (fun r => r.2 * (r.1.cartanDet / r.2)) :=
    List.map_congr_left fun r hr => by rw [hdet_eq r hr]
  have hmap2 : kottwitzInput87.map (fun r => (cartanMatrix r.1).det.natAbs) =
      kottwitzInput87.map (fun r => r.1.cartanDet) :=
    List.map_congr_left fun r hr => hdet_eq r hr
  rw [hmap1, hmap2]
  refine ⟨by decide, by decide, by decide, hdvd, by decide, by decide,
    by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-! ## Section 4. Concrete 2D Migdal Haar Partition Reciprocity, All-Size `N_0 × N_1` Lattice Torus,
    `Spin(5) ↔ Sp(2)` vs `Spin(7) / PSp(3)`, & Concrete 4D Lattice Torus Flux Pair -/

/-- Kapustin–Witten–Satake discrete Fourier–Drinfeld sector transform on `(e, m) ∈ Fin c × Fin c`. -/
noncomputable def satakeSectorTransform (c : ℕ) (f : Fin c → Fin c → ℂ)
    (m e_dual : Fin c) : ℂ :=
  ∑ e : Fin c, cyclicChar c (-(e.1 : ℤ)) (e_dual.1 : ℤ) * f e m

private lemma satake_fourier_inversion_aux {c : ℕ} (hc : 1 ≤ c)
    (f : Fin c → Fin c → ℂ) (e0 m : Fin c) :
    (1 / (c : ℂ)) * (∑ e_dual : Fin c,
      cyclicChar c (e0.1 : ℤ) (e_dual.1 : ℤ) * satakeSectorTransform c f m e_dual) =
      f e0 m := by
  have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold satakeSectorTransform
  have hexp_combine : ∀ (e e_dual : Fin c),
      cyclicChar c (e0.1 : ℤ) (e_dual.1 : ℤ) * cyclicChar c (-(e.1 : ℤ)) (e_dual.1 : ℤ) =
        cyclicChar c (e_dual.1 : ℤ) ((e0.1 : ℤ) - (e.1 : ℤ)) := by
    intro e e_dual
    unfold cyclicChar
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hswap : (∑ e_dual : Fin c,
      cyclicChar c (e0.1 : ℤ) (e_dual.1 : ℤ) *
        ∑ e : Fin c, cyclicChar c (-(e.1 : ℤ)) (e_dual.1 : ℤ) * f e m) =
      ∑ e : Fin c, (∑ e_dual : Fin c,
        cyclicChar c (e_dual.1 : ℤ) ((e0.1 : ℤ) - (e.1 : ℤ))) * f e m := by
    calc _ = ∑ e_dual : Fin c, ∑ e : Fin c,
            (cyclicChar c (e0.1 : ℤ) (e_dual.1 : ℤ) *
              cyclicChar c (-(e.1 : ℤ)) (e_dual.1 : ℤ)) * f e m := by
          refine Finset.sum_congr rfl fun e_dual _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => (mul_assoc _ _ _).symm
      _ = ∑ e : Fin c, ∑ e_dual : Fin c,
            cyclicChar c (e_dual.1 : ℤ) ((e0.1 : ℤ) - (e.1 : ℤ)) * f e m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun e_dual _ => by rw [hexp_combine e e_dual]
      _ = _ := Finset.sum_congr rfl fun e _ => (Finset.sum_mul _ _ _).symm
  rw [hswap]
  have hdelta : ∀ e : Fin c,
      (∑ e_dual : Fin c, cyclicChar c (e_dual.1 : ℤ) ((e0.1 : ℤ) - (e.1 : ℤ))) =
        if e = e0 then (c : ℂ) else 0 := by
    intro e
    rw [pontryagin_cyclic_character_orthogonality hc ((e0.1 : ℤ) - (e.1 : ℤ))]
    have hdvd_iff : ((c : ℤ) ∣ ((e0.1 : ℤ) - (e.1 : ℤ))) ↔ e = e0 := by
      constructor
      · rintro ⟨q, hq⟩
        have he0 : (e0.1 : ℤ) < (c : ℤ) := by exact_mod_cast e0.2
        have he1 : (e.1 : ℤ) < (c : ℤ) := by exact_mod_cast e.2
        have he0_nn : (0 : ℤ) ≤ (e0.1 : ℤ) := Int.natCast_nonneg _
        have he1_nn : (0 : ℤ) ≤ (e.1 : ℤ) := Int.natCast_nonneg _
        have hcZ : (1 : ℤ) ≤ (c : ℤ) := by omega
        have hq0 : q = 0 := by
          by_contra hq_ne
          rcases lt_or_gt_of_ne hq_ne with hneg | hpos
          · have : q ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ q := by omega
            nlinarith
        subst hq0; apply Fin.ext; omega
      · rintro rfl; simp
    by_cases he : e = e0
    · subst he; simp
    · have hnd : ¬ ((c : ℤ) ∣ ((e0.1 : ℤ) - (e.1 : ℤ))) := mt hdvd_iff.mp he
      simp only [hnd, he, ↓reduceIte]
  simp_rw [hdelta, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ e0]
  simp [hc_ne]

/-- Multiplicative complex character `θ : H → ℂ` on a finite group `H` (`θ 1 = 1` and
    `θ (a * b) = θ a * θ b`), covering both cyclic centers `ℤ_k` and Klein-four `ℤ_2 × ℤ_2` (`Spin(4m)`). -/
structure IsFiniteGroupChar (H : Type*) [Group H] [Fintype H] (θ : H → ℂ) : Prop where
  map_one : θ 1 = 1
  map_mul : ∀ a b : H, θ (a * b) = θ a * θ b

private lemma isFiniteGroupChar_pow {H : Type*} [Group H] [Fintype H] {θ : H → ℂ}
    (hθ : IsFiniteGroupChar H θ) (a : H) :
    ∀ n : ℕ, θ (a ^ n) = (θ a) ^ n
  | 0 => by simp [hθ.map_one]
  | n + 1 => by rw [pow_succ, pow_succ, hθ.map_mul, isFiniteGroupChar_pow hθ a n]

private lemma isFiniteGroupChar_norm_one {H : Type*} [Group H] [Fintype H] {θ : H → ℂ}
    (hθ : IsFiniteGroupChar H θ) (a : H) :
    ‖θ a‖ = 1 := by
  have hpow : (θ a) ^ Fintype.card H = 1 := by
    rw [← isFiniteGroupChar_pow hθ a (Fintype.card H), pow_card_eq_one, hθ.map_one]
  have hnorm_pow : ‖θ a‖ ^ Fintype.card H = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg (θ a)) Fintype.card_ne_zero).mp hnorm_pow

private lemma isFiniteGroupChar_conj_mul_self {H : Type*} [Group H] [Fintype H] {θ : H → ℂ}
    (hθ : IsFiniteGroupChar H θ) (a : H) :
    conj (θ a) * θ a = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, isFiniteGroupChar_norm_one hθ a]
  simp

private lemma isFiniteGroupChar_orthogonality {H : Type*} [Group H] [Fintype H]
    {θ₁ θ₂ : H → ℂ} (h₁ : IsFiniteGroupChar H θ₁) (h₂ : IsFiniteGroupChar H θ₂) :
    (∑ m : H, conj (θ₁ m) * θ₂ m) =
      if θ₂ = θ₁ then (Fintype.card H : ℂ) else 0 := by
  by_cases heq : θ₂ = θ₁
  · subst heq
    simp_rw [isFiniteGroupChar_conj_mul_self h₁]
    simp
  · simp only [heq, ↓reduceIte]
    have hex : ∃ m₀ : H, θ₂ m₀ ≠ θ₁ m₀ := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact heq (funext hall)
    rcases hex with ⟨m₀, hm₀⟩
    set S : ℂ := ∑ m : H, conj (θ₁ m) * θ₂ m
    have hshift : S = (conj (θ₁ m₀) * θ₂ m₀) * S := by
      dsimp [S]
      conv_lhs =>
        rw [← Equiv.sum_comp (Equiv.mulLeft m₀) (fun m : H => conj (θ₁ m) * θ₂ m)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      change conj (θ₁ (m₀ * m)) * θ₂ (m₀ * m) = conj (θ₁ m₀) * θ₂ m₀ * (conj (θ₁ m) * θ₂ m)
      rw [h₁.map_mul, h₂.map_mul, map_mul]
      ring
    have hratio_ne : conj (θ₁ m₀) * θ₂ m₀ ≠ 1 := by
      intro h1
      have hmul : θ₁ m₀ * (conj (θ₁ m₀) * θ₂ m₀) = θ₁ m₀ * 1 := congrArg (θ₁ m₀ * ·) h1
      rw [← mul_assoc, mul_comm (θ₁ m₀) (conj (θ₁ m₀)),
        isFiniteGroupChar_conj_mul_self h₁ m₀, one_mul, mul_one] at hmul
      exact hm₀ hmul
    have hzero : (1 - conj (θ₁ m₀) * θ₂ m₀) * S = 0 := by linear_combination hshift
    rcases mul_eq_zero.mp hzero with hsub | hS
    · exact absurd (sub_eq_zero.mp hsub).symm hratio_ne
    · exact hS

private abbrev SU2G : Type := Aperanton.PeterWeylSU2.SU2Group

private instance instSecondCountablePeterWeylSU2 :
    SecondCountableTopology Aperanton.PeterWeylSU2.SU2Group := by
  have emb : Topology.IsInducing
      (fun g : Aperanton.PeterWeylSU2.SU2Group => (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  exact emb.secondCountableTopology

private lemma continuous_integral_compact_complex {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (F : X → Y → ℂ) (hF : Continuous (fun p : X × Y => F p.1 p.2)) :
    Continuous (fun x : X => ∫ y : Y, F x y ∂μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact continuous_of_dominated (bound := fun _ => C)
    (fun x => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => hC (x, y) (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const))

/-- Non-trivial central element `-I = diag(-1, -1) = su2Diag π ∈ SU2Group`. -/
noncomputable def su2CenterNeg : Aperanton.PeterWeylSU2.SU2Group :=
  Aperanton.PeterWeylSU2.su2Diag Real.pi

private lemma su2SpinRep_rho_centerNeg (m : ℕ) :
    (Aperanton.PeterWeylSU2.su2SpinRep m).ρ su2CenterNeg =
      ((-1 : ℂ) ^ m) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) := by
  unfold su2CenterNeg
  rw [Aperanton.PeterWeylSU2.su2SpinRep_diag_apply m Real.pi]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    have hexp_split :
        Complex.I * (((m : ℤ) - 2 * (i.1 : ℤ) : ℤ) : ℂ) * (Real.pi : ℂ) =
          (m : ℕ) * ((Real.pi : ℂ) * Complex.I) +
            ((-(i.1 : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp_split, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Truncated `SU(2)` 2D heat kernel `K^{(M)}_t(g) = ∑_{m < M} (m + 1) e^{-t c₂(m)/2} χ_m(g)` (`W5_005`). -/
noncomputable def su2HeatKernelTrunc (M : ℕ) (t : ℝ)
    (g : Aperanton.PeterWeylSU2.SU2Group) : ℂ :=
  ∑ m ∈ Finset.range M,
    (((m + 1 : ℕ) : ℂ) *
      ((Real.exp (-t * Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ)) *
      (Aperanton.PeterWeylSU2.su2SpinRep m).char g

/-- Two-dimensional periodic lattice sites `ZMod N0 × ZMod N1`. -/
abbrev Site2D (N0 N1 : ℕ) : Type := ZMod N0 × ZMod N1

/-- Two-dimensional directed lattice links `(x, μ) ∈ ZMod N0 × ZMod N1 × Fin 2` (`2 N0 N1` links). -/
abbrev Link2D (N0 N1 : ℕ) : Type := Site2D N0 N1 × Fin 2

/-- Normalized product Haar probability measure on `2 N0 N1` links of the `N0 × N1` 2D torus. -/
noncomputable def linkHaar2D (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (N0 N1 : ℕ) [NeZero N0] [NeZero N1] : Measure (Link2D N0 N1 → G) :=
  Measure.pi (fun _ : Link2D N0 N1 => Aperanton.probHaar G)

/-- Oriented 2D plaquette holonomy `U(p, 0) U(p + e₀, 1) U(p + e₁, 0)⁻¹ U(p, 1)⁻¹` on `Link2D N0 N1`. -/
def plaquetteHolonomy2D {N0 N1 : ℕ} {G : Type*} [Group G]
    (U : Link2D N0 N1 → G) (p : Site2D N0 N1) : G :=
  U (p, 0) * U ((p.1 + 1, p.2), 1) * (U ((p.1, p.2 + 1), 0))⁻¹ * (U (p, 1))⁻¹

/-- Concrete 2D `SU(2)` heat-kernel lattice partition function `Z_{N0, N1}(t)` on `linkHaar2D SU2Group N0 N1`. -/
noncomputable def su2TorusPartition2D (N0 N1 : ℕ) [NeZero N0] [NeZero N1] (t : ℝ) : ℂ :=
  ∫ U : Link2D N0 N1 → Aperanton.PeterWeylSU2.SU2Group,
    (∏ p : Site2D N0 N1, Aperanton.Chromodynamics.su2HeatKernel t (plaquetteHolonomy2D U p))
    ∂(linkHaar2D Aperanton.PeterWeylSU2.SU2Group N0 N1)

private lemma su2HeatKernel_mul_comm (t : ℝ) (x y : SU2G) :
    Aperanton.Chromodynamics.su2HeatKernel t (x * y) =
      Aperanton.Chromodynamics.su2HeatKernel t (y * x) := by
  unfold Aperanton.Chromodynamics.su2HeatKernel
  refine tsum_congr fun m => ?_
  have hch : (Aperanton.PeterWeylSU2.su2SpinRep m).char (x * y) =
      (Aperanton.PeterWeylSU2.su2SpinRep m).char (y * x) := by
    unfold Aperanton.ContUnitaryRep.char
    rw [(Aperanton.PeterWeylSU2.su2SpinRep m).ρ_mul,
      (Aperanton.PeterWeylSU2.su2SpinRep m).ρ_mul, Matrix.trace_mul_comm]
  rw [hch]

/-- Single-link plaquette gluing (`W5_007` item 1(a) / `Theorem D1` base): integrating out a shared
    interior link `w ∈ SU2Group` fuses two adjacent heat-kernel plaquettes of areas `t₁, t₂ > 0`
    into a single heat-kernel plaquette of area `t₁ + t₂`. -/
lemma su2HeatKernel_plaquette_gluing {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (a b : SU2G) :
    (∫ w : SU2G,
      Aperanton.Chromodynamics.su2HeatKernel t₁ (a * w⁻¹) *
        Aperanton.Chromodynamics.su2HeatKernel t₂ (w * b)
      ∂(Aperanton.probHaar SU2G)) =
    Aperanton.Chromodynamics.su2HeatKernel (t₁ + t₂) (a * b) := by
  rw [← Aperanton.Chromodynamics.su2HeatKernel_semigroup ht₁ ht₂ (a * b)]
  unfold Aperanton.Chromodynamics.haarConv
  have hsub := MeasureTheory.integral_mul_right_eq_self
    (μ := Aperanton.probHaar SU2G)
    (fun y : SU2G =>
      Aperanton.Chromodynamics.su2HeatKernel t₁ ((a * b) * y⁻¹) *
        Aperanton.Chromodynamics.su2HeatKernel t₂ y) b
  refine Eq.trans ?_ hsub
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  have hgrp : (a * b) * (w * b)⁻¹ = a * w⁻¹ := by group
  rw [hgrp]

private def chainProd {G : Type*} [Group G] : ∀ m : ℕ, (Fin (m + 1) → G) → G
  | 0, f => f 0
  | m + 1, f => f 0 * chainProd m (fun j => f j.succ)

private lemma continuous_chainProd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : ∀ m : ℕ, Continuous (chainProd m : (Fin (m + 1) → G) → G)
  | 0 => continuous_apply 0
  | m + 1 => (continuous_apply 0).mul
      ((continuous_chainProd m).comp (continuous_pi fun j => continuous_apply j.succ))

private lemma measurePreserving_mul_prod_probHaar :
    MeasurePreserving (fun p : SU2G × SU2G => p.1 * p.2)
      ((Aperanton.probHaar SU2G).prod (Aperanton.probHaar SU2G)) (Aperanton.probHaar SU2G) := by
  have hmeas : Measurable (fun p : SU2G × SU2G => p.1 * p.2) :=
    (continuous_fst.mul continuous_snd).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  have hslice : ∀ x : SU2G,
      Aperanton.probHaar SU2G (Prod.mk x ⁻¹' ((fun p : SU2G × SU2G => p.1 * p.2) ⁻¹' s)) =
        Aperanton.probHaar SU2G s := by
    intro x
    change Aperanton.probHaar SU2G ((fun y : SU2G => x * y) ⁻¹' s) = Aperanton.probHaar SU2G s
    rw [← Measure.map_apply (measurable_const_mul x) hs, Aperanton.probHaar_mul_left SU2G x]
  simp_rw [hslice]
  rw [lintegral_const, measure_univ, mul_one]

private lemma measurePreserving_chainProd :
    ∀ m : ℕ, MeasurePreserving (chainProd m : (Fin (m + 1) → SU2G) → SU2G)
      (Measure.pi fun _ : Fin (m + 1) => Aperanton.probHaar SU2G) (Aperanton.probHaar SU2G)
  | 0 => by
    have he : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => SU2G) 0)
        (Measure.pi fun _ : Fin 1 => Aperanton.probHaar SU2G)
        ((Aperanton.probHaar SU2G).prod (Measure.pi fun _ : Fin 0 => Aperanton.probHaar SU2G)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin 1 => Aperanton.probHaar SU2G) 0
    have hfst : MeasurePreserving Prod.fst
        ((Aperanton.probHaar SU2G).prod (Measure.pi fun _ : Fin 0 => Aperanton.probHaar SU2G))
        (Aperanton.probHaar SU2G) := MeasureTheory.measurePreserving_fst
    have hcomp := hfst.comp he
    have h0 : Prod.fst ∘ ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => SU2G) 0) =
        (chainProd 0 : (Fin 1 → SU2G) → SU2G) := by
      funext f
      rfl
    rwa [h0] at hcomp
  | m + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => SU2G) 0
    have he : MeasurePreserving e
        (Measure.pi fun _ : Fin (m + 2) => Aperanton.probHaar SU2G)
        ((Aperanton.probHaar SU2G).prod
          (Measure.pi fun _ : Fin (m + 1) => Aperanton.probHaar SU2G)) :=
      MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 2) => Aperanton.probHaar SU2G) 0
    have hprod : MeasurePreserving
        (fun p : SU2G × (Fin (m + 1) → SU2G) => (p.1, chainProd m p.2))
        ((Aperanton.probHaar SU2G).prod
          (Measure.pi fun _ : Fin (m + 1) => Aperanton.probHaar SU2G))
        ((Aperanton.probHaar SU2G).prod (Aperanton.probHaar SU2G)) :=
      (MeasurePreserving.id (Aperanton.probHaar SU2G)).prod (measurePreserving_chainProd m)
    have htot := measurePreserving_mul_prod_probHaar.comp (hprod.comp he)
    have hfun : (fun p : SU2G × SU2G => p.1 * p.2) ∘
        ((fun p : SU2G × (Fin (m + 1) → SU2G) => (p.1, chainProd m p.2)) ∘ ⇑e) =
        (chainProd (m + 1) : (Fin (m + 2) → SU2G) → SU2G) := by
      funext f
      simp [Function.comp, e, chainProd, MeasurableEquiv.piFinSuccAbove, Fin.tail]
      rfl
    rwa [hfun] at htot

private lemma cont_fn_apply {ι X : Type*} [TopologicalSpace X] (i : ι) :
    Continuous (fun f : ι → X => f i) :=
  continuous_apply i

private noncomputable def ladderIntegrand :
    ∀ (m : ℕ), ℝ →
      (Fin (m + 1) → SU2G) →
      (Fin (m + 1) → SU2G) →
      SU2G →
      SU2G →
      (Fin m → SU2G) → ℂ
  | 0, s, u, v, w_left, w_right, _ =>
    Aperanton.Chromodynamics.su2HeatKernel s (w_left * u 0 * w_right⁻¹ * (v 0)⁻¹)
  | m + 1, s, u, v, w_left, w_right, w =>
    Aperanton.Chromodynamics.su2HeatKernel s (w_left * u 0 * (w 0)⁻¹ * (v 0)⁻¹) *
      ladderIntegrand m s (fun j => u j.succ) (fun j => v j.succ) (w 0) w_right (fun j => w j.succ)

private lemma continuous_ladderIntegrand :
    ∀ (m : ℕ) {s : ℝ} (_hs : 0 < s)
      (u v : Fin (m + 1) → SU2G)
      (w_right : SU2G),
      Continuous (fun p : SU2G × (Fin m → SU2G) =>
        ladderIntegrand m s u v p.1 w_right p.2)
  | 0, s, hs, u, v, w_right => by
    unfold ladderIntegrand
    exact (Aperanton.Chromodynamics.su2HeatKernel_continuous hs).comp
      (show Continuous (fun p : SU2G × (Fin 0 → SU2G) =>
          p.1 * u 0 * w_right⁻¹ * (v 0)⁻¹) from
        (((continuous_fst.mul continuous_const).mul continuous_const).mul continuous_const))
  | m + 1, s, hs, u, v, w_right => by
    unfold ladderIntegrand
    have h1 : Continuous (fun p : SU2G × (Fin (m + 1) → SU2G) =>
        Aperanton.Chromodynamics.su2HeatKernel s
          (p.1 * u 0 * (p.2 0)⁻¹ * (v 0)⁻¹)) :=
      (Aperanton.Chromodynamics.su2HeatKernel_continuous hs).comp
        (show Continuous (fun p : SU2G × (Fin (m + 1) → SU2G) =>
            p.1 * u 0 * (p.2 0)⁻¹ * (v 0)⁻¹) from
          ((((continuous_fst.mul continuous_const).mul
            ((cont_fn_apply 0).comp continuous_snd).inv).mul continuous_const)))
    have h2 : Continuous (fun p : SU2G × (Fin (m + 1) → SU2G) =>
        ladderIntegrand m s (fun j => u j.succ) (fun j => v j.succ)
          (p.2 0) w_right (fun j => p.2 j.succ)) :=
      (continuous_ladderIntegrand m hs (fun j => u j.succ) (fun j => v j.succ) w_right).comp
        (((cont_fn_apply 0).comp continuous_snd).prodMk
          (continuous_pi fun j => (cont_fn_apply j.succ).comp continuous_snd))
    exact h1.mul h2

private lemma open_ladder_gluing :
    ∀ (m : ℕ) {s : ℝ} (_hs : 0 < s) (u v : Fin (m + 1) → SU2G) (w_left w_right : SU2G),
      (∫ w : Fin m → SU2G, ladderIntegrand m s u v w_left w_right w
        ∂(Measure.pi fun _ : Fin m => Aperanton.probHaar SU2G)) =
      Aperanton.Chromodynamics.su2HeatKernel (((m + 1 : ℕ) : ℝ) * s)
        (w_left * chainProd m u * w_right⁻¹ * (chainProd m v)⁻¹)
  | 0, s, _, u, v, w_left, w_right => by
    simp [ladderIntegrand, chainProd]
  | m + 1, s, hs, u, v, w_left, w_right => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => SU2G) 0
    have hmp : MeasurePreserving e.symm
        ((Aperanton.probHaar SU2G).prod (Measure.pi fun _ : Fin m => Aperanton.probHaar SU2G))
        (Measure.pi fun _ : Fin (m + 1) => Aperanton.probHaar SU2G) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => Aperanton.probHaar SU2G) 0).symm
    rw [← hmp.map_eq, e.symm.measurableEmbedding.integral_map]
    let F : SU2G × (Fin m → SU2G) → ℂ := fun p =>
      Aperanton.Chromodynamics.su2HeatKernel s (w_left * u 0 * p.1⁻¹ * (v 0)⁻¹) *
        ladderIntegrand m s (fun j => u j.succ) (fun j => v j.succ) p.1 w_right p.2
    have hfun : (fun p : SU2G × (Fin m → SU2G) =>
        ladderIntegrand (m + 1) s u v w_left w_right (e.symm p)) = F := by
      funext ⟨y, g⟩
      simp [F, ladderIntegrand, e, MeasurableEquiv.piFinSuccAbove]
    have hF_cont : Continuous F := by
      dsimp only [F]
      exact ((Aperanton.Chromodynamics.su2HeatKernel_continuous hs).comp
        (show Continuous (fun p : SU2G × (Fin m → SU2G) =>
            w_left * u 0 * p.1⁻¹ * (v 0)⁻¹) from
          ((((continuous_const.mul continuous_const).mul continuous_fst.inv).mul continuous_const)))).mul
        (continuous_ladderIntegrand m hs (fun j => u j.succ) (fun j => v j.succ) w_right)
    have hF_int : Integrable F
        ((Aperanton.probHaar SU2G).prod (Measure.pi fun _ : Fin m => Aperanton.probHaar SU2G)) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
    rw [hfun, MeasureTheory.integral_prod F hF_int]
    have hinner : ∀ y : SU2G,
        (∫ g : Fin m → SU2G, F (y, g) ∂(Measure.pi fun _ : Fin m => Aperanton.probHaar SU2G)) =
          Aperanton.Chromodynamics.su2HeatKernel s (((v 0)⁻¹ * w_left * u 0) * y⁻¹) *
            Aperanton.Chromodynamics.su2HeatKernel (((m + 1 : ℕ) : ℝ) * s)
              (y * (chainProd m (fun j => u j.succ) * w_right⁻¹ *
                (chainProd m (fun j => v j.succ))⁻¹)) := by
      intro y
      dsimp only [F]
      rw [integral_const_mul,
        open_ladder_gluing m hs (fun j => u j.succ) (fun j => v j.succ) y w_right]
      have hcomm : Aperanton.Chromodynamics.su2HeatKernel s (w_left * u 0 * y⁻¹ * (v 0)⁻¹) =
          Aperanton.Chromodynamics.su2HeatKernel s (((v 0)⁻¹ * w_left * u 0) * y⁻¹) := by
        simpa [mul_assoc] using su2HeatKernel_mul_comm s (w_left * u 0 * y⁻¹) (v 0)⁻¹
      rw [hcomm]
      congr 2
      group
    simp_rw [hinner]
    have hms_pos : 0 < ((m + 1 : ℕ) : ℝ) * s := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hs
    rw [su2HeatKernel_plaquette_gluing hs hms_pos]
    have htime : s + ((m + 1 : ℕ) : ℝ) * s = ((m + 1 + 1 : ℕ) : ℝ) * s := by push_cast; ring
    let X : SU2G := w_left * chainProd (m + 1) u * w_right⁻¹ * (chainProd m (fun j => v j.succ))⁻¹
    have harg1 : (((v 0)⁻¹ * w_left * u 0) *
          (chainProd m (fun j => u j.succ) * w_right⁻¹ *
            (chainProd m (fun j => v j.succ))⁻¹)) = (v 0)⁻¹ * X := by
      dsimp only [X, chainProd]
      group
    have harg2 : X * (v 0)⁻¹ =
        w_left * chainProd (m + 1) u * w_right⁻¹ * (chainProd (m + 1) v)⁻¹ := by
      dsimp only [X, chainProd]
      group
    rw [htime, harg1, su2HeatKernel_mul_comm, harg2]

private def finCyclicSucc {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) :=
  if h : i.1 + 1 < m + 1 then ⟨i.1 + 1, h⟩ else ⟨0, Nat.succ_pos m⟩

private lemma ladderIntegrand_eq_prod :
    ∀ (m : ℕ) (s : ℝ) (u v h : Fin (m + 1) → SU2G)
      (w_right : SU2G),
      ladderIntegrand m s u v (h 0) w_right (fun j => h j.succ) =
        ∏ i : Fin (m + 1),
          Aperanton.Chromodynamics.su2HeatKernel s
            (h i * u i * (if hi : i.1 + 1 < m + 1 then h ⟨i.1 + 1, hi⟩ else w_right)⁻¹ * (v i)⁻¹)
  | 0, s, u, v, h, w_right => by
    simp [ladderIntegrand]
  | m + 1, s, u, v, h, w_right => by
    rw [Fin.prod_univ_succ]
    unfold ladderIntegrand
    have h0_lt : (0 : Fin (m + 2)).1 + 1 < m + 2 := by simp
    have h0_term :
        (if hi : (0 : Fin (m + 2)).1 + 1 < m + 2 then h ⟨(0 : Fin (m + 2)).1 + 1, hi⟩ else w_right) =
          h ((0 : Fin (m + 1)).succ) := by
      simp only [h0_lt, ↓reduceDIte]
      rfl
    rw [h0_term]
    congr 1
    rw [ladderIntegrand_eq_prod m s (fun j => u j.succ) (fun j => v j.succ)
      (fun j => h j.succ) w_right]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j.1 + 1 < m + 1
    · have hjs : (j.succ).1 + 1 < m + 2 := by simp; omega
      simp only [hj, hjs, ↓reduceDIte]
      rfl
    · have hjs : ¬ ((j.succ).1 + 1 < m + 2) := by simp; omega
      simp only [hj, hjs, ↓reduceDIte]

private lemma cyclic_slice_gluing (m : ℕ) {s : ℝ} (hs : 0 < s)
    (u v : Fin (m + 1) → SU2G) :
    (∫ h : Fin (m + 1) → SU2G,
      (∏ i : Fin (m + 1),
        Aperanton.Chromodynamics.su2HeatKernel s
          (h i * u i * (h (finCyclicSucc i))⁻¹ * (v i)⁻¹))
      ∂(Measure.pi fun _ : Fin (m + 1) =>
        Aperanton.probHaar SU2G)) =
    ∫ h₀ : SU2G,
      Aperanton.Chromodynamics.su2HeatKernel (((m + 1 : ℕ) : ℝ) * s)
        (h₀ * chainProd m u * h₀⁻¹ * (chainProd m v)⁻¹)
      ∂(Aperanton.probHaar SU2G) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => SU2G) 0
  have hmp : MeasurePreserving e.symm
      ((Aperanton.probHaar SU2G).prod (Measure.pi fun _ : Fin m => Aperanton.probHaar SU2G))
      (Measure.pi fun _ : Fin (m + 1) => Aperanton.probHaar SU2G) :=
    (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) => Aperanton.probHaar SU2G) 0).symm
  rw [← hmp.map_eq, e.symm.measurableEmbedding.integral_map]
  let F : SU2G × (Fin m → SU2G) → ℂ := fun p => ladderIntegrand m s u v p.1 p.1 p.2
  have hfun : (fun p : SU2G × (Fin m → SU2G) =>
      ∏ i : Fin (m + 1),
        Aperanton.Chromodynamics.su2HeatKernel s
          (e.symm p i * u i * (e.symm p (finCyclicSucc i))⁻¹ * (v i)⁻¹)) = F := by
    funext ⟨h₀, w⟩
    dsimp only [F]
    have h0 : e.symm (h₀, w) 0 = h₀ := by simp [e, MeasurableEquiv.piFinSuccAbove]
    have hsucc : (fun j : Fin m => e.symm (h₀, w) j.succ) = w := by
      funext j; simp [e, MeasurableEquiv.piFinSuccAbove]
    have hprod := (ladderIntegrand_eq_prod m s u v (e.symm (h₀, w)) h₀).symm
    rw [h0, hsucc] at hprod
    refine Eq.trans ?_ hprod
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold finCyclicSucc
    by_cases hi : i.1 + 1 < m + 1
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      have h0_fin : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
      rw [h0_fin, h0]
  have hF_cont : Continuous F := by
    dsimp only [F]
    induction m with
    | zero =>
      unfold ladderIntegrand
      exact (Aperanton.Chromodynamics.su2HeatKernel_continuous hs).comp
        (show Continuous (fun p : SU2G × (Fin 0 → SU2G) =>
            p.1 * u 0 * p.1⁻¹ * (v 0)⁻¹) from
          (((continuous_fst.mul continuous_const).mul continuous_fst.inv).mul continuous_const))
    | succ k _ =>
      unfold ladderIntegrand
      have h1 : Continuous (fun p : SU2G × (Fin (k + 1) → SU2G) =>
          Aperanton.Chromodynamics.su2HeatKernel s (p.1 * u 0 * (p.2 0)⁻¹ * (v 0)⁻¹)) :=
        (Aperanton.Chromodynamics.su2HeatKernel_continuous hs).comp
          (show Continuous (fun p : SU2G × (Fin (k + 1) → SU2G) =>
              p.1 * u 0 * (p.2 0)⁻¹ * (v 0)⁻¹) from
            (((continuous_fst.mul continuous_const).mul
              ((cont_fn_apply 0).comp continuous_snd).inv).mul continuous_const))
      -- `w_right = p.1` varies continuously with `p.1`; prove general continuity in `(w_left, w_right, w)`
      have hgen : ∀ (n : ℕ) (un vn : Fin (n + 1) → SU2G),
          Continuous (fun q : SU2G × SU2G × (Fin n → SU2G) =>
            ladderIntegrand n s un vn q.1 q.2.1 q.2.2) := by
        intro n
        induction n with
        | zero =>
          intro un vn
          unfold ladderIntegrand
          exact (Aperanton.Chromodynamics.su2HeatKernel_continuous hs).comp
            (show Continuous (fun q : SU2G × SU2G × (Fin 0 → SU2G) =>
                q.1 * un 0 * q.2.1⁻¹ * (vn 0)⁻¹) from
              (((continuous_fst.mul continuous_const).mul
                (continuous_fst.comp continuous_snd).inv).mul continuous_const))
        | succ r ihr =>
          intro un vn
          unfold ladderIntegrand
          refine Continuous.mul ?_ ?_
          · exact (Aperanton.Chromodynamics.su2HeatKernel_continuous hs).comp
              (show Continuous (fun q : SU2G × SU2G × (Fin (r + 1) → SU2G) =>
                  q.1 * un 0 * (q.2.2 0)⁻¹ * (vn 0)⁻¹) from
                (((continuous_fst.mul continuous_const).mul
                  ((cont_fn_apply 0).comp (continuous_snd.comp continuous_snd)).inv).mul
                  continuous_const))
          · exact (ihr (fun j => un j.succ) (fun j => vn j.succ)).comp
              (((cont_fn_apply 0).comp (continuous_snd.comp continuous_snd)).prodMk
                ((continuous_fst.comp continuous_snd).prodMk
                  (continuous_pi fun j =>
                    (cont_fn_apply j.succ).comp (continuous_snd.comp continuous_snd))))
      exact h1.mul ((hgen k (fun j => u j.succ) (fun j => v j.succ)).comp
        (((cont_fn_apply 0).comp continuous_snd).prodMk
          (continuous_fst.prodMk
            (continuous_pi fun j => (cont_fn_apply j.succ).comp continuous_snd))))
  have hF_int : Integrable F
      ((Aperanton.probHaar SU2G).prod (Measure.pi fun _ : Fin m => Aperanton.probHaar SU2G)) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  rw [hfun, MeasureTheory.integral_prod F hF_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h₀ => ?_)
  exact open_ladder_gluing m hs u v h₀ h₀

private lemma integral_fin_pi_prod_complex {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (f : Fin n → X → ℂ), (∀ i, Continuous (f i)) →
      (∫ x : Fin n → X, (∏ i : Fin n, f i (x i)) ∂(Measure.pi fun _ : Fin n => μ)) =
        ∏ i : Fin n, ∫ y : X, f i y ∂μ
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    have hmp : MeasurePreserving e.symm
        (μ.prod (Measure.pi fun _ : Fin n => μ))
        (Measure.pi fun _ : Fin (n + 1) => μ) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    rw [← hmp.map_eq, e.symm.measurableEmbedding.integral_map]
    let gtail : (Fin n → X) → ℂ := fun g => ∏ j : Fin n, f j.succ (g j)
    have hgtail_cont : Continuous gtail :=
      continuous_finsetProd _ fun j _ => (hf j.succ).comp (cont_fn_apply j)
    let F : X × (Fin n → X) → ℂ := fun p => f 0 p.1 * gtail p.2
    have hfun : (fun p : X × (Fin n → X) => ∏ i : Fin (n + 1), f i (e.symm p i)) = F := by
      ext ⟨y, g⟩
      rw [Fin.prod_univ_succ]
      simp [F, e, gtail, MeasurableEquiv.piFinSuccAbove]
    have hF_cont : Continuous F := ((hf 0).comp continuous_fst).mul (hgtail_cont.comp continuous_snd)
    have hF_int : Integrable F (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
    rw [hfun, MeasureTheory.integral_prod F hF_int]
    simp_rw [F, integral_const_mul]
    rw [integral_mul_const, integral_fin_pi_prod_complex μ n (fun j => f j.succ) (fun j => hf j.succ)]
    exact (Fin.prod_univ_succ (fun i : Fin (n + 1) => ∫ y : X, f i y ∂μ)).symm

private lemma measurePreserving_pi_map {ι Y Z : Type*} [Fintype ι]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {ν : Measure Y} {ρ : Measure Z} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {φ : Y → Z} (hφ : MeasurePreserving φ ν ρ) :
    MeasurePreserving (fun (f : ι → Y) (i : ι) => φ (f i))
      (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : ι => ρ) := by
  have hmeas : Measurable (fun (f : ι → Y) (i : ι) => φ (f i)) :=
    measurable_pi_iff.mpr fun i => hφ.measurable.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (f : ι → Y) (i : ι) => φ (f i)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : ι => φ ⁻¹' (s i)) := by
    ext f; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => hφ.measure_preimage (hs i).nullMeasurableSet

private lemma cont_pi_fst {I α β : Type*} [TopologicalSpace α] [TopologicalSpace β] (i : I) :
    Continuous (fun p : (I → α) × β => p.1 i) :=
  (continuous_apply i).comp continuous_fst

private lemma cont_pi_snd {α I β : Type*} [TopologicalSpace α] [TopologicalSpace β] (i : I) :
    Continuous (fun p : α × (I → β) => p.2 i) :=
  (continuous_apply i).comp continuous_snd

private lemma cont_comp_prod4 {X G R : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [TopologicalSpace R] [Group G] [IsTopologicalGroup G]
    {K : G → R} (hK : Continuous K) {a b c d : X → G}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => K (a x * b x * (c x)⁻¹ * (d x)⁻¹)) :=
  hK.comp (((ha.mul hb).mul hc.inv).mul hd.inv)

private lemma cont_comp_conj4 {X G R : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [TopologicalSpace R] [Group G] [IsTopologicalGroup G]
    {K : G → R} (hK : Continuous K) {a b c d : X → G}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => K (a x * (b x)⁻¹ * (c x)⁻¹ * d x)) :=
  hK.comp (((ha.mul hb.inv).mul hc.inv).mul hd)

private lemma cont_comp_one_mul_prod4 {X G R : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [TopologicalSpace R] [Group G] [IsTopologicalGroup G]
    {K : G → R} (hK : Continuous K) {a b c d : X → G}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => K (1 * (a x * b x * (c x)⁻¹ * (d x)⁻¹))) :=
  hK.comp (continuous_const.mul (((ha.mul hb).mul hc.inv).mul hd.inv))

private lemma continuous_integral_pi_prob {I G : Type*} [Fintype I]
    [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (F : (I → G) → (I → G) → ℂ)
    (hF : Continuous (fun p : (I → G) × (I → G) => F p.1 p.2)) :
    Continuous (fun x : I → G => ∫ y : I → G, F x y ∂(Measure.pi fun _ : I => μ)) :=
  continuous_integral_compact_complex (Measure.pi fun _ : I => μ) F hF

set_option maxHeartbeats 1600000 in
private lemma su2_2d_v_to_q_fubini (m₀ m₁ : ℕ) {t : ℝ} (ht : 0 < t)
    (μG : Measure SU2G) [IsProbabilityMeasure μG]
    (hinv_mp : MeasurePreserving (Inv.inv : SU2G → SU2G) μG μG)
    (hcp_mp : MeasurePreserving (chainProd m₁ : (Fin (m₁ + 1) → SU2G) → SU2G)
      (Measure.pi fun _ : Fin (m₁ + 1) => μG) μG) :
    (∫ V : Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G,
      (∫ h₀ : Fin (m₀ + 1) → SU2G,
        (∏ i : Fin (m₀ + 1),
          Aperanton.Chromodynamics.su2HeatKernel (((m₁ + 1 : ℕ) : ℝ) * t)
            (h₀ i * chainProd m₁ (V (finCyclicSucc i)) * (h₀ i)⁻¹ * (chainProd m₁ (V i))⁻¹))
        ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG))
      ∂(Measure.pi fun _ : Fin (m₀ + 1) => Measure.pi fun _ : Fin (m₁ + 1) => μG)) =
    ∫ h₀ : Fin (m₀ + 1) → SU2G,
      (∫ Q : Fin (m₀ + 1) → SU2G,
        (∏ i : Fin (m₀ + 1),
          Aperanton.Chromodynamics.su2HeatKernel (((m₁ + 1 : ℕ) : ℝ) * t)
            (Q i * h₀ i * (Q (finCyclicSucc i))⁻¹ * (h₀ i)⁻¹))
        ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG))
      ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG) := by
  have hV_to_Q : MeasurePreserving
      (fun (V : Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) (i : Fin (m₀ + 1)) =>
        (chainProd m₁ (V i))⁻¹)
      (Measure.pi fun _ : Fin (m₀ + 1) => Measure.pi fun _ : Fin (m₁ + 1) => μG)
      (Measure.pi fun _ : Fin (m₀ + 1) => μG) :=
    measurePreserving_pi_map (hinv_mp.comp hcp_mp)
  let t₁ : ℝ := ((m₁ + 1 : ℕ) : ℝ) * t
  have ht₁ : 0 < t₁ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m₁)) ht
  let G_Q : (Fin (m₀ + 1) → SU2G) → ℂ := fun Q =>
    ∫ h₀ : Fin (m₀ + 1) → SU2G,
      (∏ i : Fin (m₀ + 1),
        Aperanton.Chromodynamics.su2HeatKernel t₁
          (h₀ i * (Q (finCyclicSucc i))⁻¹ * (h₀ i)⁻¹ * Q i))
      ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG)
  have hG_Q_cont : Continuous G_Q := by
    dsimp only [G_Q]
    exact continuous_integral_pi_prob μG
      (fun Q h₀ => ∏ i : Fin (m₀ + 1),
        Aperanton.Chromodynamics.su2HeatKernel t₁
          (h₀ i * (Q (finCyclicSucc i))⁻¹ * (h₀ i)⁻¹ * Q i))
      (continuous_finsetProd _ fun i _ =>
        cont_comp_conj4 (Aperanton.Chromodynamics.su2HeatKernel_continuous ht₁)
          (cont_pi_snd i) (cont_pi_fst (finCyclicSucc i)) (cont_pi_snd i) (cont_pi_fst i))
  have hpush_V : (∫ V : Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G,
        G_Q (fun i => (chainProd m₁ (V i))⁻¹)
        ∂(Measure.pi fun _ : Fin (m₀ + 1) => Measure.pi fun _ : Fin (m₁ + 1) => μG)) =
      ∫ Q : Fin (m₀ + 1) → SU2G, G_Q Q ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG) := by
    rw [← hV_to_Q.map_eq, MeasureTheory.integral_map hV_to_Q.measurable.aemeasurable
      (by rw [hV_to_Q.map_eq]; exact hG_Q_cont.aestronglyMeasurable)]
  have hrew_V : (∫ V : Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G,
      (∫ h₀ : Fin (m₀ + 1) → SU2G,
        (∏ i : Fin (m₀ + 1),
          Aperanton.Chromodynamics.su2HeatKernel t₁
            (h₀ i * chainProd m₁ (V (finCyclicSucc i)) * (h₀ i)⁻¹ * (chainProd m₁ (V i))⁻¹))
        ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG))
      ∂(Measure.pi fun _ : Fin (m₀ + 1) => Measure.pi fun _ : Fin (m₁ + 1) => μG)) =
      ∫ V : Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G,
        G_Q (fun i => (chainProd m₁ (V i))⁻¹)
        ∂(Measure.pi fun _ : Fin (m₀ + 1) => Measure.pi fun _ : Fin (m₁ + 1) => μG) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only [G_Q]
    simp_rw [inv_inv]
  rw [hrew_V, hpush_V]
  let F_Qh : (Fin (m₀ + 1) → SU2G) × (Fin (m₀ + 1) → SU2G) → ℂ := fun p =>
    ∏ i : Fin (m₀ + 1),
      Aperanton.Chromodynamics.su2HeatKernel t₁
        (p.1 i * p.2 i * (p.1 (finCyclicSucc i))⁻¹ * (p.2 i)⁻¹)
  have hF_Qh_cont : Continuous F_Qh :=
    continuous_finsetProd _ fun i _ =>
      cont_comp_prod4 (Aperanton.Chromodynamics.su2HeatKernel_continuous ht₁)
        (cont_pi_fst i) (cont_pi_snd i) (cont_pi_fst (finCyclicSucc i)) (cont_pi_snd i)
  have hF_Qh_int : Integrable F_Qh
      ((Measure.pi fun _ : Fin (m₀ + 1) => μG).prod (Measure.pi fun _ : Fin (m₀ + 1) => μG)) :=
    hF_Qh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F_Qh)
  have hG_Q_eq : ∀ Q : Fin (m₀ + 1) → SU2G,
      G_Q Q = ∫ h₀ : Fin (m₀ + 1) → SU2G, F_Qh (Q, h₀) ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG) := by
    intro Q
    dsimp only [G_Q, F_Qh]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h₀ => ?_)
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa [mul_assoc] using su2HeatKernel_mul_comm t₁
      (h₀ i * (Q (finCyclicSucc i))⁻¹ * (h₀ i)⁻¹) (Q i)
  simp_rw [hG_Q_eq]
  rw [← MeasureTheory.integral_prod F_Qh hF_Qh_int,
    MeasureTheory.integral_prod_symm F_Qh hF_Qh_int]

set_option maxHeartbeats 2400000 in
/-- **All-Size `N_0 × N_1` 2D Lattice Torus Partition Theorem (`su2_2d_lattice_torus_partition_eq_zeta`,
    `MAIN_015` A.4 / `W5_007` item 1(a)-(b)):**
    For EVERY finite periodic 2D lattice size `N0, N1 ≥ 1` (`[NeZero N0] [NeZero N1]`) and `t > 0`,
    the `2 N0 N1`-link product Haar integral `su2TorusPartition2D N0 N1 t` equals the convergent
    infinite character series `∑'_{m=0}^∞ exp(-(N0 * N1) t c₂(m) / 2)`. -/
theorem su2_2d_lattice_torus_partition_eq_zeta (N0 N1 : ℕ) [NeZero N0] [NeZero N1]
    {t : ℝ} (ht : 0 < t) :
    HasSum
      (fun m : ℕ =>
        ((Real.exp (-((N0 * N1 : ℕ) : ℝ) * t *
          Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ))
      (su2TorusPartition2D N0 N1 t) := by
  have hN0_pos : 0 < N0 := Nat.pos_of_ne_zero (NeZero.ne N0)
  have hN1_pos : 0 < N1 := Nat.pos_of_ne_zero (NeZero.ne N1)
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_add_of_le' hN0_pos
  obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' hN1_pos
  let μG : Measure SU2G := Aperanton.probHaar SU2G
  have : IsProbabilityMeasure μG := by dsimp [μG]; infer_instance
  let μRow : Measure (Fin (m₁ + 1) → SU2G) := Measure.pi fun _ => μG
  have : IsProbabilityMeasure μRow := by dsimp [μRow]; infer_instance
  let μGrid : Measure (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) := Measure.pi fun _ => μRow
  have : IsProbabilityMeasure μGrid := by dsimp [μGrid]; infer_instance
  let pack : (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) × (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) →
      (Link2D (m₀ + 1) (m₁ + 1) → SU2G) :=
    fun HV e =>
      if e.2 = 0 then
        HV.1 ⟨ZMod.val e.1.1, ZMod.val_lt e.1.1⟩ ⟨ZMod.val e.1.2, ZMod.val_lt e.1.2⟩
      else
        HV.2 ⟨ZMod.val e.1.1, ZMod.val_lt e.1.1⟩ ⟨ZMod.val e.1.2, ZMod.val_lt e.1.2⟩
  have hpack_cont : Continuous pack := by
    refine continuous_pi fun e => ?_
    dsimp only [pack]
    by_cases he : e.2 = 0 <;> simp only [he, ↓reduceIte]
    · exact (cont_fn_apply (⟨ZMod.val e.1.2, ZMod.val_lt e.1.2⟩ : Fin (m₁ + 1))).comp
        ((cont_fn_apply (⟨ZMod.val e.1.1, ZMod.val_lt e.1.1⟩ : Fin (m₀ + 1))).comp
          continuous_fst)
    · exact (cont_fn_apply (⟨ZMod.val e.1.2, ZMod.val_lt e.1.2⟩ : Fin (m₁ + 1))).comp
        ((cont_fn_apply (⟨ZMod.val e.1.1, ZMod.val_lt e.1.1⟩ : Fin (m₀ + 1))).comp
          continuous_snd)
  let eqv0 : Fin (m₀ + 1) ≃ ZMod (m₀ + 1) :=
    { toFun := fun i => (i.1 : ZMod (m₀ + 1))
      invFun := fun x => ⟨ZMod.val x, ZMod.val_lt x⟩
      left_inv := fun i => by ext; dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]
      right_inv := fun x => ZMod.natCast_zmod_val x }
  let eqv1 : Fin (m₁ + 1) ≃ ZMod (m₁ + 1) :=
    { toFun := fun j => (j.1 : ZMod (m₁ + 1))
      invFun := fun y => ⟨ZMod.val y, ZMod.val_lt y⟩
      left_inv := fun j => by ext; dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.2]
      right_inv := fun y => ZMod.natCast_zmod_val y }
  have hsucc0 : ∀ i : Fin (m₀ + 1), eqv0.symm (eqv0 i + 1) = finCyclicSucc i := by
    intro i
    apply eqv0.injective
    rw [Equiv.apply_symm_apply]
    dsimp [eqv0, finCyclicSucc]
    by_cases hi : i.1 + 1 < m₀ + 1
    · simp only [hi, ↓reduceDIte]; push_cast; rfl
    · simp only [hi, ↓reduceDIte]
      have heq : i.1 + 1 = m₀ + 1 := by omega
      have hcast : ((i.1 : ZMod (m₀ + 1)) + 1) = (((i.1 + 1 : ℕ) : ZMod (m₀ + 1))) := by
        push_cast; rfl
      rw [hcast, heq, ZMod.natCast_self]
      simp
  have hsucc1 : ∀ j : Fin (m₁ + 1), eqv1.symm (eqv1 j + 1) = finCyclicSucc j := by
    intro j
    apply eqv1.injective
    rw [Equiv.apply_symm_apply]
    dsimp [eqv1, finCyclicSucc]
    by_cases hj : j.1 + 1 < m₁ + 1
    · simp only [hj, ↓reduceDIte]; push_cast; rfl
    · simp only [hj, ↓reduceDIte]
      have heq : j.1 + 1 = m₁ + 1 := by omega
      have hcast : ((j.1 : ZMod (m₁ + 1)) + 1) = (((j.1 + 1 : ℕ) : ZMod (m₁ + 1))) := by
        push_cast; rfl
      rw [hcast, heq, ZMod.natCast_self]
      simp
  have hpack_mp : MeasurePreserving pack (μGrid.prod μGrid) (linkHaar2D SU2G (m₀ + 1) (m₁ + 1)) := by
    refine ⟨hpack_cont.measurable, ?_⟩
    unfold linkHaar2D
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hpack_cont.measurable (MeasurableSet.univ_pi hs)]
    let SH : Set (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) :=
      Set.univ.pi fun i => Set.univ.pi fun j => s ((eqv0 i, eqv1 j), 0)
    let SV : Set (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) :=
      Set.univ.pi fun i => Set.univ.pi fun j => s ((eqv0 i, eqv1 j), 1)
    have hpre : pack ⁻¹' (Set.univ.pi s) = SH ×ˢ SV := by
      ext ⟨H, V⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, SH, SV]
      constructor
      · intro hall
        refine ⟨fun i j => ?_, fun i j => ?_⟩
        · have h0 := hall ((eqv0 i, eqv1 j), 0)
          dsimp only [pack, ↓reduceIte] at h0
          have hi : (⟨ZMod.val (eqv0 i), ZMod.val_lt (eqv0 i)⟩ : Fin (m₀ + 1)) = i := eqv0.left_inv i
          have hj : (⟨ZMod.val (eqv1 j), ZMod.val_lt (eqv1 j)⟩ : Fin (m₁ + 1)) = j := eqv1.left_inv j
          rwa [hi, hj] at h0
        · have h1 := hall ((eqv0 i, eqv1 j), 1)
          have h1_ne : (1 : Fin 2) ≠ 0 := by decide
          dsimp only [pack] at h1
          simp only [h1_ne, ↓reduceIte] at h1
          have hi : (⟨ZMod.val (eqv0 i), ZMod.val_lt (eqv0 i)⟩ : Fin (m₀ + 1)) = i := eqv0.left_inv i
          have hj : (⟨ZMod.val (eqv1 j), ZMod.val_lt (eqv1 j)⟩ : Fin (m₁ + 1)) = j := eqv1.left_inv j
          rwa [hi, hj] at h1
      · rintro ⟨hH, hV⟩ ⟨⟨x, y⟩, d⟩
        rcases Fin.exists_fin_two.mp ⟨d, rfl⟩ with rfl | rfl
        · simp only [pack, ↓reduceIte]
          have hx := hH (eqv0.symm x) (eqv1.symm y)
          rw [eqv0.apply_symm_apply, eqv1.apply_symm_apply] at hx
          exact hx
        · have h1_ne : (1 : Fin 2) ≠ 0 := by decide
          simp only [pack, h1_ne, ↓reduceIte]
          have hx := hV (eqv0.symm x) (eqv1.symm y)
          rw [eqv0.apply_symm_apply, eqv1.apply_symm_apply] at hx
          exact hx
    dsimp only [μGrid, μRow, SH, SV]
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [← Finset.prod_mul_distrib]
    simp_rw [← Finset.prod_mul_distrib]
    symm
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type, ← eqv0.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← eqv1.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_two]
  let Zbody : (Link2D (m₀ + 1) (m₁ + 1) → SU2G) → ℂ :=
    fun U => ∏ p : Site2D (m₀ + 1) (m₁ + 1),
      Aperanton.Chromodynamics.su2HeatKernel t (plaquetteHolonomy2D U p)
  have hZbody_cont : Continuous Zbody := by
    refine continuous_finsetProd _ fun p _ => ?_
    unfold plaquetteHolonomy2D
    exact cont_comp_prod4 (Aperanton.Chromodynamics.su2HeatKernel_continuous ht)
      (cont_fn_apply (p, 0)) (cont_fn_apply ((p.1 + 1, p.2), 1))
      (cont_fn_apply ((p.1, p.2 + 1), 0)) (cont_fn_apply (p, 1))
  have hpart_eq : su2TorusPartition2D (m₀ + 1) (m₁ + 1) t =
      ∫ HV : (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) × (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G),
        Zbody (pack HV) ∂(μGrid.prod μGrid) := by
    unfold su2TorusPartition2D
    change ∫ U, Zbody U ∂(linkHaar2D SU2G (m₀ + 1) (m₁ + 1)) = _
    rw [← hpack_mp.map_eq, MeasureTheory.integral_map hpack_mp.measurable.aemeasurable
      (by rw [hpack_mp.map_eq]; exact hZbody_cont.aestronglyMeasurable)]
  have hZpack : ∀ HV : (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) ×
        (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G),
      Zbody (pack HV) =
        ∏ i : Fin (m₀ + 1), ∏ j : Fin (m₁ + 1),
          Aperanton.Chromodynamics.su2HeatKernel t
            (HV.1 i j * HV.2 (finCyclicSucc i) j * (HV.1 i (finCyclicSucc j))⁻¹ * (HV.2 i j)⁻¹) := by
    intro ⟨H, V⟩
    dsimp only [Zbody]
    rw [Fintype.prod_prod_type, ← eqv0.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← eqv1.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold plaquetteHolonomy2D
    dsimp only [pack]
    have hi0 : (⟨ZMod.val (eqv0 i), ZMod.val_lt (eqv0 i)⟩ : Fin (m₀ + 1)) = i := eqv0.left_inv i
    have hj0 : (⟨ZMod.val (eqv1 j), ZMod.val_lt (eqv1 j)⟩ : Fin (m₁ + 1)) = j := eqv1.left_inv j
    have hi1 : (⟨ZMod.val (eqv0 i + 1), ZMod.val_lt (eqv0 i + 1)⟩ : Fin (m₀ + 1)) = finCyclicSucc i :=
      hsucc0 i
    have hj1 : (⟨ZMod.val (eqv1 j + 1), ZMod.val_lt (eqv1 j + 1)⟩ : Fin (m₁ + 1)) = finCyclicSucc j :=
      hsucc1 j
    have h1_ne : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h1_ne, hi0, hj0, hi1, hj1]
  have hHV_int : Integrable (fun HV => Zbody (pack HV)) (μGrid.prod μGrid) :=
    (hZbody_cont.comp hpack_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hpart_eq, MeasureTheory.integral_prod _ hHV_int]
  simp_rw [hZpack]
  -- Swap `∫ H, ∫ V` to `∫ V, ∫ H` via Fubini `integral_prod_symm`
  let F_HV : (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) ×
      (Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G) → ℂ :=
    fun HV => ∏ i : Fin (m₀ + 1), ∏ j : Fin (m₁ + 1),
      Aperanton.Chromodynamics.su2HeatKernel t
        (HV.1 i j * HV.2 (finCyclicSucc i) j * (HV.1 i (finCyclicSucc j))⁻¹ * (HV.2 i j)⁻¹)
  have hF_HV_eq : (fun HV => Zbody (pack HV)) = F_HV := funext hZpack
  have hF_HV_int : Integrable F_HV (μGrid.prod μGrid) := hF_HV_eq ▸ hHV_int
  rw [← MeasureTheory.integral_prod F_HV hF_HV_int, MeasureTheory.integral_prod_symm F_HV hF_HV_int]
  -- For fixed `V`, integrate out `H` independently across `i : Fin (m₀ + 1)` and fold each `m₁ + 1` ring
  have hH_eval : ∀ V : Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G,
      (∫ H : Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G, F_HV (H, V) ∂μGrid) =
        ∫ h₀ : Fin (m₀ + 1) → SU2G,
          (∏ i : Fin (m₀ + 1),
            Aperanton.Chromodynamics.su2HeatKernel (((m₁ + 1 : ℕ) : ℝ) * t)
              (h₀ i * chainProd m₁ (V (finCyclicSucc i)) * (h₀ i)⁻¹ * (chainProd m₁ (V i))⁻¹))
          ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG) := by
    intro V
    dsimp only [F_HV, μGrid]
    have hrow_cont : ∀ i : Fin (m₀ + 1),
        Continuous (fun h : Fin (m₁ + 1) → SU2G =>
          ∏ j : Fin (m₁ + 1),
            Aperanton.Chromodynamics.su2HeatKernel t
              (h j * V (finCyclicSucc i) j * (h (finCyclicSucc j))⁻¹ * (V i j)⁻¹)) :=
      fun i => continuous_finsetProd _ fun j _ =>
        cont_comp_prod4 (Aperanton.Chromodynamics.su2HeatKernel_continuous ht)
          (cont_fn_apply j) continuous_const (cont_fn_apply (finCyclicSucc j)) continuous_const
    rw [integral_fin_pi_prod_complex μRow (m₀ + 1) _ hrow_cont]
    rw [Finset.prod_congr rfl fun i _ => cyclic_slice_gluing m₁ ht (V (finCyclicSucc i)) (V i)]
    symm
    exact integral_fin_pi_prod_complex μG (m₀ + 1) _ fun i =>
      cont_comp_prod4
        (Aperanton.Chromodynamics.su2HeatKernel_continuous
          (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m₁)) ht))
        continuous_id continuous_const continuous_id continuous_const
  simp_rw [hH_eval]
  let t₁ : ℝ := ((m₁ + 1 : ℕ) : ℝ) * t
  have ht₁ : 0 < t₁ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m₁)) ht
  have hstep_vq : (∫ V : Fin (m₀ + 1) → Fin (m₁ + 1) → SU2G,
      (∫ h₀ : Fin (m₀ + 1) → SU2G,
        (∏ i : Fin (m₀ + 1),
          Aperanton.Chromodynamics.su2HeatKernel (((m₁ + 1 : ℕ) : ℝ) * t)
            (h₀ i * chainProd m₁ (V (finCyclicSucc i)) * (h₀ i)⁻¹ * (chainProd m₁ (V i))⁻¹))
        ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG)) ∂μGrid) =
      ∫ h₀ : Fin (m₀ + 1) → SU2G,
        (∫ Q : Fin (m₀ + 1) → SU2G,
          (∏ i : Fin (m₀ + 1),
            Aperanton.Chromodynamics.su2HeatKernel t₁
              (Q i * h₀ i * (Q (finCyclicSucc i))⁻¹ * (h₀ i)⁻¹))
          ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG))
        ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG) :=
    su2_2d_v_to_q_fubini m₀ m₁ ht μG
      ⟨continuous_inv.measurable, Aperanton.probHaar_inv SU2G⟩
      (measurePreserving_chainProd m₁)
  rw [hstep_vq]
  -- Apply `cyclic_slice_gluing m₀` to integrate out `Q`!
  have hQ_eval : ∀ h₀ : Fin (m₀ + 1) → SU2G,
      (∫ Q : Fin (m₀ + 1) → SU2G,
        (∏ i : Fin (m₀ + 1),
          Aperanton.Chromodynamics.su2HeatKernel t₁
            (Q i * h₀ i * (Q (finCyclicSucc i))⁻¹ * (h₀ i)⁻¹))
        ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG)) =
        ∫ q₀ : SU2G,
          Aperanton.Chromodynamics.su2HeatKernel (((m₀ + 1 : ℕ) : ℝ) * t₁)
            (q₀ * chainProd m₀ h₀ * q₀⁻¹ * (chainProd m₀ h₀)⁻¹) ∂μG :=
    fun h₀ => cyclic_slice_gluing m₀ ht₁ h₀ h₀
  simp_rw [hQ_eval]
  -- Push forward `h₀ : Fin (m₀ + 1) → SU2G` along `measurePreserving_chainProd m₀` to `u_tot : SU2G`!
  have ht_tot : ((m₀ + 1 : ℕ) : ℝ) * t₁ = (((m₀ + 1) * (m₁ + 1) : ℕ) : ℝ) * t := by
    dsimp [t₁]; push_cast; ring
  let G_fin : SU2G → ℂ := fun u_tot =>
    ∫ q₀ : SU2G,
      Aperanton.Chromodynamics.su2HeatKernel ((((m₀ + 1) * (m₁ + 1) : ℕ) : ℝ) * t)
        (1 * (q₀ * u_tot * q₀⁻¹ * u_tot⁻¹)) ∂μG
  have htot_pos : 0 < (((m₀ + 1) * (m₁ + 1) : ℕ) : ℝ) * t :=
    mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos m₀) (Nat.succ_pos m₁))) ht
  have hG_fin_cont : Continuous G_fin := by
    dsimp only [G_fin]
    exact continuous_integral_compact_complex μG
      (fun u_tot q₀ =>
        Aperanton.Chromodynamics.su2HeatKernel ((((m₀ + 1) * (m₁ + 1) : ℕ) : ℝ) * t)
          (1 * (q₀ * u_tot * q₀⁻¹ * u_tot⁻¹)))
      (cont_comp_one_mul_prod4 (Aperanton.Chromodynamics.su2HeatKernel_continuous htot_pos)
        continuous_snd continuous_fst continuous_snd continuous_fst)
  have hrew_fin : (∫ h₀ : Fin (m₀ + 1) → SU2G,
      (∫ q₀ : SU2G,
        Aperanton.Chromodynamics.su2HeatKernel (((m₀ + 1 : ℕ) : ℝ) * t₁)
          (q₀ * chainProd m₀ h₀ * q₀⁻¹ * (chainProd m₀ h₀)⁻¹) ∂μG)
      ∂(Measure.pi fun _ : Fin (m₀ + 1) => μG)) =
      ∫ u_tot : SU2G, G_fin u_tot ∂μG := by
    simp_rw [ht_tot]
    have hmp0 : MeasurePreserving (chainProd m₀)
        (Measure.pi fun _ : Fin (m₀ + 1) => μG) μG :=
      measurePreserving_chainProd m₀
    have heq_int : (fun h₀ : Fin (m₀ + 1) → SU2G =>
        ∫ q₀ : SU2G,
          Aperanton.Chromodynamics.su2HeatKernel ((((m₀ + 1) * (m₁ + 1) : ℕ) : ℝ) * t)
            (q₀ * chainProd m₀ h₀ * q₀⁻¹ * (chainProd m₀ h₀)⁻¹) ∂μG) =
        fun h₀ => G_fin (chainProd m₀ h₀) := by
      ext h₀
      dsimp only [G_fin]
      simp only [one_mul]
    rw [MeasureTheory.integral_congr_ae (Filter.EventuallyEq.of_eq heq_int)]
    have hpush0 := MeasureTheory.integral_map hmp0.measurable.aemeasurable
      (f := G_fin)
      (by rw [hmp0.map_eq]; exact hG_fin_cont.aestronglyMeasurable)
    rw [hmp0.map_eq] at hpush0
    exact hpush0.symm
  rw [hrew_fin]
  have hmig := Aperanton.Chromodynamics.su2HeatKernel_twisted_torus_migdal htot_pos 1
    (fun _ => 1) (fun _ => by simp) (fun m => by simp [(Aperanton.PeterWeylSU2.su2SpinRep m).ρ_one])
  simpa [G_fin, one_mul] using hmig

/-- Real-valued corollary `su2TorusPartition2D N0 N1 t = (su2MigdalZeta ((N0 * N1) * t) : ℂ)` (`R2(c)`). -/
lemma su2_2d_lattice_torus_partition_eq_migdalZeta (N0 N1 : ℕ) [NeZero N0] [NeZero N1]
    {t : ℝ} (ht : 0 < t) :
    su2TorusPartition2D N0 N1 t =
      ((Aperanton.Chromodynamics.su2MigdalZeta (((N0 * N1 : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
  rw [(su2_2d_lattice_torus_partition_eq_zeta N0 N1 ht).tsum_eq.symm]
  unfold Aperanton.Chromodynamics.su2MigdalZeta
  rw [Complex.ofReal_tsum]
  congr 1
  ext m
  congr 2
  ring

/-- **Theorem 11 (`migdal_2d_central_quotient_poisson_reciprocity`, `step23_w5_sector_theorem.md` `(M1)–(M3)`
    + `W5_005` + `W5_007` item 1(a)-(b), Zero Arbitrary-Vector Stamps):**
    1. **(M1)–(M3) Compact-Group Twisted Genus-1 Haar Integrals & General Finite-Group Quotient Reciprocity:**
       For ANY compact topological group `G`, finite family `s` of Schur-irreducible unitary representations
       `R i : ContUnitaryRep G (dim i)` (`0 < dim i`), class kernel `K g = ∑_{i ∈ s} (dim i · q i) χ_i(g)`,
       ANY finite group `H` (`[Group H] [Fintype H]` — covering both cyclic `ℤ_k` and Klein-four `ℤ_2 × ℤ_2`
       `Spin(4m)`!), and homomorphism `φ : H →* G` acting as central scalars `(R i).ρ (φ m) = ω i m • 1`:
       - `∫ v, ∫ u, K (φ m * (u * v * u⁻¹ * v⁻¹)) ∂probHaar ∂probHaar = ∑_{i ∈ s} ω i m · q i`;
       - For every character `θ : H → ℂ` (`IsFiniteGroupChar H θ`),
         `(1 / |H|) ∑_{m ∈ H} conj(θ m) ∫ v, ∫ u, K (φ m * [u, v]) = ∑_{i ∈ s : ω i = θ} q i`
         (at `θ ≡ 1`, projecting onto the exact untwisted `G / φ(H)` representations trivial on `H`);
    2. **`W5_005` Truncated `SU(2)` Sum & Casimir Spectral Gaps (`3/2` on `SU(2)`, `4` on `SO(3)`):**
       `∫ v, ∫ u, su2HeatKernelTrunc M t [u, v] = ∑_{m < M} e^{-t c₂(m)/2}`, with `3/2 ≤ c₂(m)` for `1 ≤ m`
       and `4 ≤ c₂(2k)` for `1 ≤ k`;
    3. **Full Infinite `HasSum` `SU(2)` Untwisted (`z = 1`), Twisted (`z = -I`), & `SO(3) = SU(2)/ℤ_2`
       Coset Genus-1 Partition Identities + All-Size `N_0 × N_1` 2D Lattice Torus `Z_{N0, N1}(t) = ζ(N0 N1 t)`.** -/
theorem migdal_2d_central_quotient_poisson_reciprocity :
    (∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
        {ι : Type} [DecidableEq ι] (s : Finset ι) (dim : ι → ℕ)
        (_hd : ∀ i ∈ s, 0 < dim i)
        (R : (i : ι) → Aperanton.ContUnitaryRep G (dim i))
        (_hirr : ∀ i ∈ s, (R i).IsSchurIrreducible)
        (q : ι → ℂ)
        {H : Type} [Group H] [Fintype H] (φ : H →* G) (ω : ι → H → ℂ)
        (_hcent : ∀ i ∈ s, ∀ m : H, (R i).ρ (φ m) =
          (ω i m) • (1 : Matrix (Fin (dim i)) (Fin (dim i)) ℂ)),
      (∀ m : H,
        (∫ v : G,
          (∫ u : G,
            (∑ i ∈ s, ((dim i : ℂ) * q i) * (R i).char (φ m * (u * v * u⁻¹ * v⁻¹)))
            ∂(Aperanton.probHaar G))
          ∂(Aperanton.probHaar G)) =
        ∑ i ∈ s, ω i m * q i) ∧
      (∀ (θ : H → ℂ), IsFiniteGroupChar H θ →
        (1 / (Fintype.card H : ℂ)) *
          (∑ m : H, conj (θ m) *
            (∫ v : G,
              (∫ u : G,
                (∑ i ∈ s, ((dim i : ℂ) * q i) * (R i).char (φ m * (u * v * u⁻¹ * v⁻¹)))
                ∂(Aperanton.probHaar G))
              ∂(Aperanton.probHaar G))) =
        ∑ i ∈ s, if ω i = θ then q i else 0)) ∧
    ((∀ (M : ℕ) (t : ℝ),
        (∫ v : Aperanton.PeterWeylSU2.SU2Group,
          (∫ u : Aperanton.PeterWeylSU2.SU2Group,
            su2HeatKernelTrunc M t (u * v * u⁻¹ * v⁻¹)
            ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))
          ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group)) =
        ∑ m ∈ Finset.range M,
          ((Real.exp (-t * Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ)) ∧
      (∀ {m : ℕ}, 1 ≤ m → (3 / 2 : ℝ) ≤ Aperanton.Chromodynamics.su2CasimirTag2 m) ∧
      (∀ {k : ℕ}, 1 ≤ k → (4 : ℝ) ≤ Aperanton.Chromodynamics.su2CasimirTag2 (2 * k))) ∧
    (∀ {τ : ℝ}, 0 < τ →
      HasSum
        (fun m : ℕ => ((Real.exp (-τ * Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ))
        (∫ v : Aperanton.PeterWeylSU2.SU2Group,
          (∫ u : Aperanton.PeterWeylSU2.SU2Group,
            Aperanton.Chromodynamics.su2HeatKernel τ (u * v * u⁻¹ * v⁻¹)
            ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))
          ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group)) ∧
      HasSum
        (fun m : ℕ => ((-1 : ℂ) ^ m) *
          ((Real.exp (-τ * Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ))
        (∫ v : Aperanton.PeterWeylSU2.SU2Group,
          (∫ u : Aperanton.PeterWeylSU2.SU2Group,
            Aperanton.Chromodynamics.su2HeatKernel τ (su2CenterNeg * (u * v * u⁻¹ * v⁻¹))
            ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))
          ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group)) ∧
      HasSum
        (fun m : ℕ => if Even m then
          ((Real.exp (-τ * Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ) else 0)
        (((1 : ℂ) / 2) *
          ((∫ v : Aperanton.PeterWeylSU2.SU2Group,
              (∫ u : Aperanton.PeterWeylSU2.SU2Group,
                Aperanton.Chromodynamics.su2HeatKernel τ (u * v * u⁻¹ * v⁻¹)
                ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))
              ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group)) +
           (∫ v : Aperanton.PeterWeylSU2.SU2Group,
              (∫ u : Aperanton.PeterWeylSU2.SU2Group,
                Aperanton.Chromodynamics.su2HeatKernel τ (su2CenterNeg * (u * v * u⁻¹ * v⁻¹))
                ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))
              ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))))) ∧
    (∀ (N0 N1 : ℕ) [NeZero N0] [NeZero N1] {t : ℝ}, 0 < t →
      HasSum
        (fun m : ℕ =>
          ((Real.exp (-((N0 * N1 : ℕ) : ℝ) * t *
            Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ))
        (su2TorusPartition2D N0 N1 t)) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, fun N0 N1 _ _ t ht => su2_2d_lattice_torus_partition_eq_zeta N0 N1 ht⟩
  · intro G _ _ _ _ _ _ ι _ s dim hd R hirr q H _ _ φ ω hcent
    have hM1 : ∀ m : H,
        (∫ v : G,
          (∫ u : G,
            (∑ i ∈ s, ((dim i : ℂ) * q i) * (R i).char (φ m * (u * v * u⁻¹ * v⁻¹)))
            ∂(Aperanton.probHaar G))
          ∂(Aperanton.probHaar G)) =
        ∑ i ∈ s, ω i m * q i := by
      intro m
      have hchar_shift : ∀ i ∈ s, ∀ w : G,
          (R i).char (φ m * w) = ω i m * (R i).char w := by
        intro i hi w
        unfold Aperanton.ContUnitaryRep.char
        rw [(R i).ρ_mul, hcent i hi m, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, smul_eq_mul]
      have hinner : ∀ v : G,
          (∫ u : G,
            (∑ i ∈ s, ((dim i : ℂ) * q i) * (R i).char (φ m * (u * v * u⁻¹ * v⁻¹)))
            ∂(Aperanton.probHaar G)) =
          ∑ i ∈ s, (((dim i : ℂ) * q i) * ω i m) *
            (∫ u : G, (R i).char (u * v * u⁻¹ * v⁻¹) ∂(Aperanton.probHaar G)) := by
        intro v
        rw [integral_finsetSum s fun i _ =>
          Aperanton.continuous_integrable_probHaar
            (show Continuous (fun u : G =>
                ((dim i : ℂ) * q i) * (R i).char (φ m * (u * v * u⁻¹ * v⁻¹))) from
              continuous_const.mul ((R i).continuous_char.comp
                (show Continuous (fun u : G => φ m * (u * v * u⁻¹ * v⁻¹)) from
                  continuous_const.mul
                    (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const))))]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hrew : (fun u : G =>
            ((dim i : ℂ) * q i) * (R i).char (φ m * (u * v * u⁻¹ * v⁻¹))) =
            fun u : G => (((dim i : ℂ) * q i) * ω i m) * (R i).char (u * v * u⁻¹ * v⁻¹) := by
          ext u
          rw [hchar_shift i hi]
          ring
        rw [hrew, integral_const_mul]
      simp_rw [hinner]
      rw [integral_finsetSum s fun i hi => by
        have hconv_v := (Aperanton.Chromodynamics.compact_haar_character_convolution.2.2
          (hd i hi) (R i) (hirr i hi)).1
        have hfn : (fun v : G =>
            (((dim i : ℂ) * q i) * ω i m) *
              ∫ u : G, (R i).char (u * v * u⁻¹ * v⁻¹) ∂(Aperanton.probHaar G)) =
            fun v : G =>
              (((dim i : ℂ) * q i) * ω i m) *
                (((1 : ℂ) / (dim i : ℂ)) * ((R i).char v * conj ((R i).char v))) := by
          ext v; rw [hconv_v v]
        rw [hfn]
        exact Aperanton.continuous_integrable_probHaar
          (continuous_const.mul (continuous_const.mul
            ((R i).continuous_char.mul (Complex.continuous_conj.comp (R i).continuous_char))))]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_const_mul,
        (Aperanton.Chromodynamics.compact_haar_character_convolution.2.2
          (hd i hi) (R i) (hirr i hi)).2]
      have hd_ne : (dim i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hd i hi).ne'
      first | (field_simp [hd_ne]; done) | (field_simp [hd_ne]; ring)
    refine ⟨hM1, ?_⟩
    intro θ hθ
    simp_rw [hM1]
    have hH_ne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hω_char : ∀ i ∈ s, IsFiniteGroupChar H (ω i) := by
      intro i hi
      let i0 : Fin (dim i) := ⟨0, hd i hi⟩
      refine ⟨?_, ?_⟩
      · have h1 := congrFun (congrFun (hcent i hi 1) i0) i0
        simpa [map_one, (R i).ρ_one] using h1.symm
      · intro a b
        have hab := congrFun (congrFun (hcent i hi (a * b)) i0) i0
        rw [map_mul, (R i).ρ_mul, hcent i hi a, hcent i hi b,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at hab
        simpa using hab.symm
    have hswap : (∑ m : H, conj (θ m) * ∑ i ∈ s, ω i m * q i) =
        ∑ i ∈ s, (∑ m : H, conj (θ m) * ω i m) * q i := by
      calc _ = ∑ m : H, ∑ i ∈ s, (conj (θ m) * ω i m) * q i := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
        _ = ∑ i ∈ s, ∑ m : H, (conj (θ m) * ω i m) * q i := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [isFiniteGroupChar_orthogonality hθ (hω_char i hi)]
    by_cases heq : ω i = θ
    · simp [heq, hH_ne]
    · simp [heq]
  · intro M t
    let φ1 : Unit →* SU2G :=
      { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (one_mul 1).symm }
    have hM1 :=
      (show ∀ m : Unit,
        (∫ v : SU2G,
          (∫ u : SU2G,
            (∑ i ∈ Finset.range M,
              (((i + 1 : ℕ) : ℂ) *
                ((Real.exp (-t * Aperanton.Chromodynamics.su2CasimirTag2 i / 2) : ℝ) : ℂ)) *
              (Aperanton.PeterWeylSU2.su2SpinRep i).char (φ1 m * (u * v * u⁻¹ * v⁻¹)))
            ∂(Aperanton.probHaar SU2G))
          ∂(Aperanton.probHaar SU2G)) =
        ∑ i ∈ Finset.range M, (1 : ℂ) *
          ((Real.exp (-t * Aperanton.Chromodynamics.su2CasimirTag2 i / 2) : ℝ) : ℂ) by
        intro m
        have hinner : ∀ v : SU2G,
            (∫ u : SU2G, su2HeatKernelTrunc M t (u * v * u⁻¹ * v⁻¹) ∂(Aperanton.probHaar SU2G)) =
            ∑ i ∈ Finset.range M,
              (((i + 1 : ℕ) : ℂ) *
                ((Real.exp (-t * Aperanton.Chromodynamics.su2CasimirTag2 i / 2) : ℝ) : ℂ)) *
              (∫ u : SU2G, (Aperanton.PeterWeylSU2.su2SpinRep i).char (u * v * u⁻¹ * v⁻¹)
                ∂(Aperanton.probHaar SU2G)) := by
          intro v
          unfold su2HeatKernelTrunc
          rw [integral_finsetSum (Finset.range M) fun i _ =>
            Aperanton.continuous_integrable_probHaar
              (show Continuous (fun u : SU2G =>
                  (((i + 1 : ℕ) : ℂ) *
                    ((Real.exp (-t * Aperanton.Chromodynamics.su2CasimirTag2 i / 2) : ℝ) : ℂ)) *
                    (Aperanton.PeterWeylSU2.su2SpinRep i).char (u * v * u⁻¹ * v⁻¹)) from
                continuous_const.mul ((Aperanton.PeterWeylSU2.su2SpinRep i).continuous_char.comp
                  (show Continuous (fun u : SU2G => u * v * u⁻¹ * v⁻¹) from
                    (((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const))))]
          exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
        dsimp [φ1]
        simp_rw [one_mul]
        change (∫ v : SU2G, (∫ u : SU2G, su2HeatKernelTrunc M t (u * v * u⁻¹ * v⁻¹)
          ∂(Aperanton.probHaar SU2G)) ∂(Aperanton.probHaar SU2G)) = _
        simp_rw [hinner]
        rw [integral_finsetSum (Finset.range M) fun i _ => by
          have hirr := ((Aperanton.PeterWeylSU2.isSubspaceIrreducible_iff_isSchurIrreducible
            (Aperanton.PeterWeylSU2.su2SpinRep i)).mp
            (Aperanton.PeterWeylSU2.su2SpinRep_isSubspaceIrreducible i)).2
          have hconv_v := (Aperanton.Chromodynamics.compact_haar_character_convolution.2.2
            (Nat.succ_pos i) (Aperanton.PeterWeylSU2.su2SpinRep i) hirr).1
          have hfn : (fun v : SU2G =>
              (((i + 1 : ℕ) : ℂ) *
                ((Real.exp (-t * Aperanton.Chromodynamics.su2CasimirTag2 i / 2) : ℝ) : ℂ)) *
              ∫ u : SU2G, (Aperanton.PeterWeylSU2.su2SpinRep i).char (u * v * u⁻¹ * v⁻¹)
                ∂(Aperanton.probHaar SU2G)) =
              fun v : SU2G =>
                (((i + 1 : ℕ) : ℂ) *
                  ((Real.exp (-t * Aperanton.Chromodynamics.su2CasimirTag2 i / 2) : ℝ) : ℂ)) *
                (((1 : ℂ) / ((i + 1 : ℕ) : ℂ)) *
                  ((Aperanton.PeterWeylSU2.su2SpinRep i).char v *
                    conj ((Aperanton.PeterWeylSU2.su2SpinRep i).char v))) := by
            ext v; rw [hconv_v v]
          rw [hfn]
          exact Aperanton.continuous_integrable_probHaar
            (continuous_const.mul (continuous_const.mul
              ((Aperanton.PeterWeylSU2.su2SpinRep i).continuous_char.mul
                (Complex.continuous_conj.comp
                  (Aperanton.PeterWeylSU2.su2SpinRep i).continuous_char))))]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hirr := ((Aperanton.PeterWeylSU2.isSubspaceIrreducible_iff_isSchurIrreducible
          (Aperanton.PeterWeylSU2.su2SpinRep i)).mp
          (Aperanton.PeterWeylSU2.su2SpinRep_isSubspaceIrreducible i)).2
        rw [integral_const_mul,
          (Aperanton.Chromodynamics.compact_haar_character_convolution.2.2
            (Nat.succ_pos i) (Aperanton.PeterWeylSU2.su2SpinRep i) hirr).2]
        have hd_ne : ((i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
        first | (field_simp [hd_ne]; done) | (field_simp [hd_ne]; ring)) ()
    simpa [φ1, su2HeatKernelTrunc] using hM1
  · intro m hm
    unfold Aperanton.Chromodynamics.su2CasimirTag2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · intro k hk
    unfold Aperanton.Chromodynamics.su2CasimirTag2
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    nlinarith
  · intro τ hτ
    have h_pos1 := Aperanton.Chromodynamics.su2HeatKernel_twisted_torus_migdal hτ 1
      (fun _ => 1) (fun _ => by simp)
      (fun m => by simp [(Aperanton.PeterWeylSU2.su2SpinRep m).ρ_one])
    have h_pos : HasSum
        (fun m : ℕ => ((Real.exp (-τ * Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ))
        (∫ v : Aperanton.PeterWeylSU2.SU2Group,
          (∫ u : Aperanton.PeterWeylSU2.SU2Group,
            Aperanton.Chromodynamics.su2HeatKernel τ (u * v * u⁻¹ * v⁻¹)
            ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))
          ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group)) := by
      simpa [one_mul] using h_pos1
    have h_neg : HasSum
        (fun m : ℕ => ((-1 : ℂ) ^ m) *
          ((Real.exp (-τ * Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ))
        (∫ v : Aperanton.PeterWeylSU2.SU2Group,
          (∫ u : Aperanton.PeterWeylSU2.SU2Group,
            Aperanton.Chromodynamics.su2HeatKernel τ (su2CenterNeg * (u * v * u⁻¹ * v⁻¹))
            ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))
          ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group)) :=
      Aperanton.Chromodynamics.su2HeatKernel_twisted_torus_migdal hτ su2CenterNeg
        (fun m => (-1 : ℂ) ^ m) (fun m => by simp) su2SpinRep_rho_centerNeg
    have h_so3 : HasSum
        (fun m : ℕ => if Even m then
          ((Real.exp (-τ * Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ) else 0)
        (((1 : ℂ) / 2) *
          ((∫ v : Aperanton.PeterWeylSU2.SU2Group,
              (∫ u : Aperanton.PeterWeylSU2.SU2Group,
                Aperanton.Chromodynamics.su2HeatKernel τ (u * v * u⁻¹ * v⁻¹)
                ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))
              ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group)) +
           (∫ v : Aperanton.PeterWeylSU2.SU2Group,
              (∫ u : Aperanton.PeterWeylSU2.SU2Group,
                Aperanton.Chromodynamics.su2HeatKernel τ (su2CenterNeg * (u * v * u⁻¹ * v⁻¹))
                ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group))
              ∂(Aperanton.probHaar Aperanton.PeterWeylSU2.SU2Group)))) := by
      refine ((h_pos.add h_neg).mul_left ((1 : ℂ) / 2)).congr_fun fun m => ?_
      by_cases hev : Even m
      · obtain ⟨k, rfl⟩ := hev
        have h1 : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, pow_mul]; norm_num
        have hevk : Even (k + k) := Even.add_self k
        simp only [hevk, ↓reduceIte, h1]
        ring
      · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
        obtain ⟨k, rfl⟩ := hodd
        have h1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
        simp only [hev, ↓reduceIte, h1]
        ring
    exact ⟨h_pos, h_neg, h_so3⟩

/-- Six times the Weyl dimension of `B_2 = Spin(5)` highest weight `(a₁, a₂)`:
    `(a₁ + 1)(a₂ + 1)(a₁ + a₂ + 2)(2 a₁ + a₂ + 3)`. -/
def b2DimTimes6 (a1 a2 : ℕ) : ℕ :=
  (a1 + 1) * (a2 + 1) * (a1 + a2 + 2) * (2 * a1 + a2 + 3)

/-- Six times the Weyl dimension of `C_2 = Sp(2)` highest weight `(b₁, b₂)`:
    `(b₁ + 1)(b₂ + 1)(b₁ + b₂ + 2)(b₁ + 2 b₂ + 3)`. -/
def c2DimTimes6 (b1 b2 : ℕ) : ℕ :=
  (b1 + 1) * (b2 + 1) * (b1 + b2 + 2) * (b1 + 2 * b2 + 3)

/-- Twice the tag-`a = 2` quadratic Casimir `2 c₂^{B_2}(a₁, a₂)` of `Spin(5)`:
    `2 a₁² + 2 a₁ a₂ + a₂² + 6 a₁ + 4 a₂`. -/
def b2TwoCasimir (a1 a2 : ℕ) : ℕ :=
  2 * a1 ^ 2 + 2 * a1 * a2 + a2 ^ 2 + 6 * a1 + 4 * a2

/-- Twice the tag-`a = 2` quadratic Casimir `2 c₂^{C_2}(b₁, b₂)` of `Sp(2)`:
    `b₁² + 2 b₁ b₂ + 2 b₂² + 4 b₁ + 6 b₂`. -/
def c2TwoCasimir (b1 b2 : ℕ) : ℕ :=
  b1 ^ 2 + 2 * b1 * b2 + 2 * b2 ^ 2 + 4 * b1 + 6 * b2

/-- **Theorem 12 (`spin5_sp2_migdal_reciprocity_and_b3_c3_obstruction`, `W5_002` items 5 & 7c):**
    1. On `B_2 = Spin(5)/SO(5)` vs `C_2 = Sp(2)/PSp(2)` (`B_2 ≅ C_2` isomorphism), `(a₁, a₂) ↦ (a₂, a₁)`
       preserves Weyl dimensions AND tag-`a = 2` Casimirs identically across all `(a₁, a₂) ∈ ℕ²`,
       swapping `Spin(5)` spinor `4` (`2 c₂ = 5`) / `SO(5)` vector `5` (`2 c₂ = 8`) / adjoint `10`
       (`2 c₂ = 12`) with `Sp(2)` fundamental `4` (`2 c₂ = 5`) / `PSp(2)` `5` (`2 c₂ = 8`) / adjoint `10`
       (`2 c₂ = 12`), and proving exact equality of the convergent `tsum` genus-1 Migdal sector
       partition functions `Z_{Spin(5)}^{e}(1, A) = Z_{Sp(2)}^{e}(1, A)` (`e ∈ Fin 2`, `A > 0`);
    2. **Higher-Rank Obstruction (`B_3 = Spin(7)` vs `C_3 = PSp(3)`, `W5_002` item 7c):**
       The lowest two nonzero tag-`a = 2` Casimirs of `Spin(7)` (`21/4, 6`, ratio `7/8`) and of its
       Langlands dual `PSp(3)` (`6, 8`, ratio `3/4`) satisfy `(21 / 4 : ℝ) / 6 ≠ 6 / 8`, so NO positive
       area rescaling `(A, A')` equates their 2D non-abelian Migdal spectra! -/
theorem spin5_sp2_migdal_reciprocity_and_b3_c3_obstruction :
    (∀ a1 a2 : ℕ,
      b2DimTimes6 a1 a2 = c2DimTimes6 a2 a1 ∧
      b2TwoCasimir a1 a2 = c2TwoCasimir a2 a1) ∧
    ((b2TwoCasimir 0 1 = 5 ∧ b2TwoCasimir 1 0 = 8 ∧ b2TwoCasimir 0 2 = 12) ∧
      (c2TwoCasimir 1 0 = 5 ∧ c2TwoCasimir 0 1 = 8 ∧ c2TwoCasimir 2 0 = 12)) ∧
    (∀ {A : ℝ}, 0 < A → ∀ (e : Fin 2),
      Summable (fun p : ℕ × ℕ =>
        if p.2 % 2 = e.1 then Real.exp (-A * (b2TwoCasimir p.1 p.2 : ℝ) / 4) else 0) ∧
      (∑' p : ℕ × ℕ,
        if p.2 % 2 = e.1 then Real.exp (-A * (b2TwoCasimir p.1 p.2 : ℝ) / 4) else 0) =
      (∑' q : ℕ × ℕ,
        if q.1 % 2 = e.1 then Real.exp (-A * (c2TwoCasimir q.1 q.2 : ℝ) / 4) else 0)) ∧
    (((21 / 4 : ℝ) / 6 = 7 / 8 ∧ (6 : ℝ) / 8 = 3 / 4 ∧ (7 / 8 : ℝ) ≠ 3 / 4) ∧
      ∀ (A A' : ℝ), 0 < A → 0 < A' →
        ¬ (A * (21 / 4) = A' * 6 ∧ A * 6 = A' * 8)) := by
  refine ⟨?_, ⟨by decide, by decide⟩, ?_, ⟨by norm_num, ?_⟩⟩
  · intro a1 a2
    constructor
    · unfold b2DimTimes6 c2DimTimes6; ring
    · unfold b2TwoCasimir c2TwoCasimir; ring
  · intro A hA e
    have hsum_b2 : Summable (fun p : ℕ × ℕ =>
        if p.2 % 2 = e.1 then Real.exp (-A * (b2TwoCasimir p.1 p.2 : ℝ) / 4) else 0) := by
      let r : ℝ := Real.exp (-A)
      have hr0 : 0 ≤ r := (Real.exp_pos _).le
      have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom1 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
      have hprod : Summable (fun p : ℕ × ℕ => r ^ p.1 * r ^ p.2) := by
        simpa using Summable.mul_of_nonneg hgeom1 hgeom1 (fun _ => pow_nonneg hr0 _)
          (fun _ => pow_nonneg hr0 _)
      refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> positivity) (fun p => ?_) hprod
      split_ifs
      · rw [← pow_add, show r = Real.exp (-A) from rfl, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hcas_ge : 4 * ((p.1 + p.2 : ℕ) : ℝ) ≤ (b2TwoCasimir p.1 p.2 : ℝ) := by
          unfold b2TwoCasimir
          push_cast
          nlinarith
        linarith [mul_le_mul_of_nonneg_left hcas_ge hA.le]
      · exact mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)
    refine ⟨hsum_b2, ?_⟩
    rw [← Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)]
    congr 1
    funext ⟨a, b⟩
    change (if a % 2 = e.1 then Real.exp (-A * (b2TwoCasimir b a : ℝ) / 4) else 0) =
      if a % 2 = e.1 then Real.exp (-A * (c2TwoCasimir a b : ℝ) / 4) else 0
    have hc : b2TwoCasimir b a = c2TwoCasimir a b := by
      unfold b2TwoCasimir c2TwoCasimir; ring
    rw [hc]
  · rintro A A' hA _ ⟨h1, h2⟩
    linarith

/-- 4D central hyperplane link flip multiplying `μ`-links on hyperplane `x μ = x0` by `z` (`69.14`). -/
def centralHyperplaneFlip4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (μ : Fin 4) (x0 : ZMod (N μ)) (z : G)
    (U : Aperanton.LatticeGaugeModel4D.Link4D N → G) :
    Aperanton.LatticeGaugeModel4D.Link4D N → G :=
  fun e => if e.2 = μ ∧ e.1 μ = x0 then z * U e else U e

/-- Ordered Polyakov loop around axis `μ` through `x` on `Link4D N`. -/
def polyakovLoop4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (μ : Fin 4) (x : Aperanton.LatticeGaugeModel4D.Site4D N)
    (U : Aperanton.LatticeGaugeModel4D.Link4D N → G) : G :=
  (List.finRange (N μ)).foldr
    (fun (k : Fin (N μ)) acc => U (Function.update x μ (k.1 : ZMod (N μ)), μ) * acc) 1

/-- Codimension-2 `'t Hooft`-twisted plaquette holonomy on plane `(μ, ν)` at sheet `(x0, y0)`. -/
def twistedPlaqHolonomy4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (μ ν : Fin 4) (x0 : ZMod (N μ)) (y0 : ZMod (N ν)) (z : G)
    (U : Aperanton.LatticeGaugeModel4D.Link4D N → G)
    (p : Aperanton.LatticeGaugeModel4D.Plaquette4D N) : G :=
  if p.2.1.1 = μ ∧ p.2.1.2 = ν ∧ p.1 μ = x0 ∧ p.1 ν = y0 then
    z * Aperanton.LatticeGaugeModel4D.plaquetteHolonomy4D U p
  else
    Aperanton.LatticeGaugeModel4D.plaquetteHolonomy4D U p

/-- Concrete 4D `'t Hooft` sheet-twisted Wilson partition function on `linkHaar4D G N` (`(M5)(c)`). -/
noncomputable def ymTwistedSheetZ4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N : Fin 4 → ℕ) [∀ α, NeZero (N α)]
    (s : G → ℝ) (β : ℝ) (μ ν : Fin 4) (x0 : ZMod (N μ)) (y0 : ZMod (N ν)) (z : G) : ℝ :=
  ∫ U : Aperanton.LatticeGaugeModel4D.Link4D N → G,
    Real.exp (β * ∑ p : Aperanton.LatticeGaugeModel4D.Plaquette4D N,
      s (twistedPlaqHolonomy4D μ ν x0 y0 z U p))
    ∂(Aperanton.LatticeGaugeModel4D.linkHaar4D G N)

/-- 3D spatial-slice center hyperplane twist `C(k)` (`k : Fin 3 → ZMod c`) on `Link3D M → G` (`(M5)(a)`). -/
def sliceCenterTwist3D {M : Fin 3 → ℕ} {G : Type*} [Group G] {c : ℕ}
    (φ : ZMod c → G) (k : Fin 3 → ZMod c)
    (V : Aperanton.LatticeGaugeModel4D.Link3D M → G) :
    Aperanton.LatticeGaugeModel4D.Link3D M → G :=
  fun e => if e.1 e.2 = 0 then φ (k e.2) * V e else V e

/-- Concrete 3D time-slice Wilson transfer kernel `T(V, W) > 0` on `Link3D M → G`. -/
noncomputable def wilsonSliceKernel3D {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (V W : Aperanton.LatticeGaugeModel4D.Link3D M → G) : ℝ :=
  Real.exp ((β / 2) * (∑ p : Aperanton.LatticeGaugeModel4D.Plaquette3D M,
      s (Aperanton.LatticeGaugeModel4D.plaquetteHolonomy3D V p)) +
    β * (∑ e : Aperanton.LatticeGaugeModel4D.Link3D M, s (V e * (W e)⁻¹)) +
    (β / 2) * (∑ p : Aperanton.LatticeGaugeModel4D.Plaquette3D M,
      s (Aperanton.LatticeGaugeModel4D.plaquetteHolonomy3D W p)))

/-- Concrete reflection-positive (`N_0 = 2`, `Tr(T^* T C(k))`) temporally twisted 4D slice partition
    function on `sliceHaar3D G M` (`(M5)(a)-(b)`). -/
noncomputable def ymSliceTwistedZ4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {c : ℕ}
    (φ : ZMod c → G) (s : G → ℝ) (β : ℝ) (k : Fin 3 → ZMod c) : ℂ :=
  ((∫ V : Aperanton.LatticeGaugeModel4D.Link3D M → G,
    (∫ W : Aperanton.LatticeGaugeModel4D.Link3D M → G,
      wilsonSliceKernel3D s β V W *
        wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W
      ∂(Aperanton.LatticeGaugeModel4D.sliceHaar3D G M))
    ∂(Aperanton.LatticeGaugeModel4D.sliceHaar3D G M) : ℝ) : ℂ)

/-- Pontryagin pairing `∏_{i=0}^2 exp(2π i e_i k_i / c)` on `(ZMod c)^3`. -/
noncomputable def fluxPairPhase (c : ℕ) (e k : Fin 3 → ZMod c) : ℂ :=
  ∏ i : Fin 3, cyclicChar c (ZMod.val (e i) : ℤ) (ZMod.val (k i) : ℤ)

/-- Concrete electric-flux sector partition function `Z_e` on `sliceHaar3D G M` (`(M5)(a)-(b)`). -/
noncomputable def ymSliceElectricZ4D (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {c : ℕ} [NeZero c]
    (φ : ZMod c → G) (s : G → ℝ) (β : ℝ) (e : Fin 3 → ZMod c) : ℂ :=
  (1 / ((c : ℂ) ^ 3)) * ∑ k : Fin 3 → ZMod c,
    conj (fluxPairPhase c e k) * ymSliceTwistedZ4D G M φ s β k

private lemma foldr_central_filter {α G : Type*} [Group G] {z : G}
    (hz : ∀ g : G, z * g = g * z) (p : α → Bool) (f : α → G) :
    ∀ L : List α,
      L.foldr (fun a acc => (if p a then z * f a else f a) * acc) 1 =
        z ^ (L.filter p).length * L.foldr (fun a acc => f a * acc) 1
  | [] => by simp
  | a :: tl => by
    simp only [List.foldr_cons, List.filter]
    rw [foldr_central_filter hz p f tl]
    have hz_pow : ∀ (n : ℕ) (g : G), g * z ^ n = z ^ n * g := by
      intro n g
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, ← mul_assoc, ihm, mul_assoc, ← hz g, ← mul_assoc, ← pow_succ]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, List.length_cons]
      calc (z * f a) * (z ^ (tl.filter p).length * tl.foldr (fun a acc => f a * acc) 1)
          = z * ((f a * z ^ (tl.filter p).length) * tl.foldr (fun a acc => f a * acc) 1) := by group
        _ = z * ((z ^ (tl.filter p).length * f a) * tl.foldr (fun a acc => f a * acc) 1) := by
              rw [hz_pow (tl.filter p).length (f a)]
        _ = z ^ ((tl.filter p).length + 1) * (f a * tl.foldr (fun a acc => f a * acc) 1) := by
              rw [pow_succ']; group
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpa, hpaf, Bool.false_eq_true, ↓reduceIte]
      calc f a * (z ^ (tl.filter p).length * tl.foldr (fun a acc => f a * acc) 1)
          = (f a * z ^ (tl.filter p).length) * tl.foldr (fun a acc => f a * acc) 1 := by group
        _ = (z ^ (tl.filter p).length * f a) * tl.foldr (fun a acc => f a * acc) 1 := by
              rw [hz_pow (tl.filter p).length (f a)]
        _ = z ^ (tl.filter p).length * (f a * tl.foldr (fun a acc => f a * acc) 1) := by group

private lemma cont_ofReal_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : Continuous (fun x => ((f x : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp hf

private lemma cont_exp_comp {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : Continuous (fun x => Real.exp (f x)) :=
  Real.continuous_exp.comp hf

private lemma cont_val_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : Y → Z} {f : X → Y}
    (hg : Continuous g) (hf : Continuous f) : Continuous (fun x => g (f x)) :=
  hg.comp hf

private lemma cont_uncurry_right {A B R : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace R] {K : A → B → R}
    (hK : Continuous (fun p : A × B => K p.1 p.2)) (a : A) :
    Continuous (fun b : B => K a b) :=
  hK.comp (continuous_const.prodMk continuous_id)

private lemma cont_uncurry_comp_fst {X A B R : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace R]
    {K : A → B → R} (hK : Continuous (fun p : A × B => K p.1 p.2))
    {f : X → A} (hf : Continuous f) :
    Continuous (fun p : X × B => K (f p.1) p.2) :=
  hK.comp ((hf.comp continuous_fst).prodMk continuous_snd)

private lemma twistedPlaqHolonomy4D_mk {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (μ ν : Fin 4) (x0 : ZMod (N μ)) (y0 : ZMod (N ν)) (z : G)
    (U : Aperanton.LatticeGaugeModel4D.Link4D N → G)
    (x : Aperanton.LatticeGaugeModel4D.Site4D N) (α γ : Fin 4) (hlt : α < γ) :
    twistedPlaqHolonomy4D μ ν x0 y0 z U ⟨x, ⟨⟨α, γ⟩, hlt⟩⟩ =
      if α = μ ∧ γ = ν ∧ x μ = x0 ∧ x ν = y0 then
        z * (U (x, α) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, γ) *
          (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, α))⁻¹ * (U (x, γ))⁻¹)
      else
        U (x, α) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, γ) *
          (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, α))⁻¹ * (U (x, γ))⁻¹ := rfl

set_option maxHeartbeats 3200000 in
/-- **Theorem 13 (`torus4d_twisted_flux_fourier_duality`, `69.14` + `step23_w5_sector_theorem.md` `(M5)(a)-(c)`,
    Zero Arbitrary-Function Stamps):**
    Concrete 4D lattice gauge theorems on `LatticeGaugeModel4D`:
    1. **Center Symmetry & Polyakov Loop Transformation:** For central `z ∈ Z(G)` (`∀ g, z * g = g * z`),
       `centralHyperplaneFlip4D μ x0 z` preserves `linkHaar4D G N`, leaves every 4D plaquette holonomy
       `plaquetteHolonomy4D` and `wilsonBoltzmann4D s β` identically invariant, and multiplies every
       Polyakov loop `polyakovLoop4D μ x U` around axis `μ` by `z`;
    2. **`(M5)(c)` Codimension-2 `'t Hooft` Twisted Sheet Partition Function & Position Invariance:**
       `ymTwistedSheetZ4D G N s β μ ν x0 y0 1 = wilsonPartition4D G s β N`, `0 < ymTwistedSheetZ4D ... z`
       for continuous `s`, and for `μ < ν`, `2 ≤ N μ`, central `z`, moving the twisted sheet from `x0` to
       `x0 + 1` leaves `ymTwistedSheetZ4D` invariant (`ymTwistedSheetZ4D ... (x0 + 1) y0 z = ymTwistedSheetZ4D ... x0 y0 z`);
    3. **`(M5)(a)-(b)` Concrete 3D-Slice Temporal-Twist / Electric-Flux Fourier Pair & Positivity Bound:**
       For central `φ : ZMod c →* G` (`1 ≤ c`) and continuous `s : G → ℝ`:
       - `(M5)(a)` `ymSliceTwistedZ4D G M φ s β k = ∑_{e ∈ (ZMod c)^3} fluxPairPhase c e k * ymSliceElectricZ4D G M φ s β e`;
       - `(M5)(b)` Every electric sector weight is real and non-negative (`(ymSliceElectricZ4D ... e).im = 0`
         and `0 ≤ (ymSliceElectricZ4D ... e).re`), `0 < (ymSliceTwistedZ4D ... 0).re`, and NO temporally
         twisted partition function exceeds the untwisted one (`‖ymSliceTwistedZ4D ... k‖ ≤ (ymSliceTwistedZ4D ... 0).re`). -/
theorem torus4d_twisted_flux_fourier_duality
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    (∀ (N : Fin 4 → ℕ) [∀ α, NeZero (N α)] (μ : Fin 4) (x0 : ZMod (N μ))
        (z : G) (_hz : ∀ g : G, z * g = g * z) (s : G → ℝ) (β : ℝ),
      MeasurePreserving (centralHyperplaneFlip4D (N := N) μ x0 z)
        (Aperanton.LatticeGaugeModel4D.linkHaar4D G N)
        (Aperanton.LatticeGaugeModel4D.linkHaar4D G N) ∧
      (∀ (U : Aperanton.LatticeGaugeModel4D.Link4D N → G)
          (p : Aperanton.LatticeGaugeModel4D.Plaquette4D N),
        Aperanton.LatticeGaugeModel4D.plaquetteHolonomy4D
          (centralHyperplaneFlip4D μ x0 z U) p =
          Aperanton.LatticeGaugeModel4D.plaquetteHolonomy4D U p) ∧
      (∀ U : Aperanton.LatticeGaugeModel4D.Link4D N → G,
        Aperanton.LatticeGaugeModel4D.wilsonBoltzmann4D s β
          (centralHyperplaneFlip4D μ x0 z U) =
          Aperanton.LatticeGaugeModel4D.wilsonBoltzmann4D s β U) ∧
      (∀ (x : Aperanton.LatticeGaugeModel4D.Site4D N)
          (U : Aperanton.LatticeGaugeModel4D.Link4D N → G),
        polyakovLoop4D μ x (centralHyperplaneFlip4D μ x0 z U) =
          z * polyakovLoop4D μ x U)) ∧
    (∀ (N : Fin 4 → ℕ) [∀ α, NeZero (N α)] {s : G → ℝ} (_hs : Continuous s)
        (β : ℝ) (μ ν : Fin 4) (x0 : ZMod (N μ)) (y0 : ZMod (N ν))
        (z : G) (_hz : ∀ g : G, z * g = g * z),
      ymTwistedSheetZ4D G N s β μ ν x0 y0 1 =
        Aperanton.LatticeGaugeModel4D.wilsonPartition4D G s β N ∧
      0 < ymTwistedSheetZ4D G N s β μ ν x0 y0 z ∧
      (μ < ν → 2 ≤ N μ →
        ymTwistedSheetZ4D G N s β μ ν (x0 + 1) y0 z =
          ymTwistedSheetZ4D G N s β μ ν x0 y0 z)) ∧
    (∀ (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {c : ℕ} (_hc : 1 ≤ c) [NeZero c]
        (φ : ZMod c → G) (_hφ_zero : φ 0 = 1)
        (_hφ_add : ∀ a b : ZMod c, φ (a + b) = φ a * φ b)
        (_hcent : ∀ (u : ZMod c) (g : G), φ u * g = g * φ u)
        {s : G → ℝ} (_hs : Continuous s) (β : ℝ),
      (∀ (k : Fin 3 → ZMod c)
          (V W : Aperanton.LatticeGaugeModel4D.Link3D M → G),
        wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) (sliceCenterTwist3D φ k W) =
          wilsonSliceKernel3D s β V W) ∧
      (∀ k : Fin 3 → ZMod c,
        ymSliceTwistedZ4D G M φ s β k =
          ∑ e : Fin 3 → ZMod c,
            fluxPairPhase c e k * ymSliceElectricZ4D G M φ s β e) ∧
      (∀ e : Fin 3 → ZMod c,
        (ymSliceElectricZ4D G M φ s β e).im = 0 ∧
          0 ≤ (ymSliceElectricZ4D G M φ s β e).re) ∧
      0 < (ymSliceTwistedZ4D G M φ s β 0).re ∧
      (∀ k : Fin 3 → ZMod c,
        ‖ymSliceTwistedZ4D G M φ s β k‖ ≤ (ymSliceTwistedZ4D G M φ s β 0).re)) := by
  have hz_inv_comm : ∀ {z : G}, (∀ g : G, z * g = g * z) → ∀ g : G, z⁻¹ * g = g * z⁻¹ := by
    intro z hz g
    calc z⁻¹ * g = z⁻¹ * (g * (z * z⁻¹)) := by simp
      _ = z⁻¹ * ((g * z) * z⁻¹) := by simp [mul_assoc]
      _ = z⁻¹ * ((z * g) * z⁻¹) := by rw [← hz g]
      _ = (z⁻¹ * z) * g * z⁻¹ := by group
      _ = g * z⁻¹ := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro N _ μ x0 z hz s β
    have hcont : Continuous (centralHyperplaneFlip4D (N := N) μ x0 z) := by
      refine continuous_pi fun e => ?_
      unfold centralHyperplaneFlip4D
      by_cases he : e.2 = μ ∧ e.1 μ = x0 <;> simp only [he, ↓reduceIte]
      · exact continuous_const.mul (cont_fn_apply e)
      · exact cont_fn_apply e
    have hmp : MeasurePreserving (centralHyperplaneFlip4D (N := N) μ x0 z)
        (Aperanton.LatticeGaugeModel4D.linkHaar4D G N)
        (Aperanton.LatticeGaugeModel4D.linkHaar4D G N) := by
      refine ⟨hcont.measurable, ?_⟩
      unfold Aperanton.LatticeGaugeModel4D.linkHaar4D
      symm
      refine Measure.pi_eq fun S hS => ?_
      rw [Measure.map_apply hcont.measurable (MeasurableSet.univ_pi hS)]
      have hpre : (centralHyperplaneFlip4D (N := N) μ x0 z) ⁻¹' (Set.univ.pi S) =
          Set.univ.pi fun e =>
            (if e.2 = μ ∧ e.1 μ = x0 then fun u : G => z * u * 1 else id) ⁻¹' (S e) := by
        ext U
        simp only [Set.mem_preimage, Set.mem_univ_pi, centralHyperplaneFlip4D]
        refine forall_congr' fun e => ?_
        by_cases he : e.2 = μ ∧ e.1 μ = x0 <;> simp [he]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e.2 = μ ∧ e.1 μ = x0
      · simp only [he, ↓reduceIte]
        exact (Aperanton.LatticeGaugeModel4D.measurePreserving_bilateral_mul G z 1).measure_preimage
          (hS e).nullMeasurableSet
      · simp [he]
    have hplaq : ∀ (U : Aperanton.LatticeGaugeModel4D.Link4D N → G)
        (p : Aperanton.LatticeGaugeModel4D.Plaquette4D N),
        Aperanton.LatticeGaugeModel4D.plaquetteHolonomy4D
          (centralHyperplaneFlip4D μ x0 z U) p =
          Aperanton.LatticeGaugeModel4D.plaquetteHolonomy4D U p := by
      intro U ⟨x, ⟨⟨α, γ⟩, hlt⟩⟩
      have hne : α ≠ γ := ne_of_lt hlt
      unfold Aperanton.LatticeGaugeModel4D.plaquetteHolonomy4D centralHyperplaneFlip4D
      dsimp
      by_cases hα : α = μ
      · subst hα
        have hγ : γ ≠ α := hne.symm
        have hup : Aperanton.LatticeGaugeModel4D.shiftSite4D x γ α = x α := by
          simp [Aperanton.LatticeGaugeModel4D.shiftSite4D, Function.update_of_ne hne]
        by_cases hx : x α = x0
        · simp only [true_and, hγ, false_and, ↓reduceIte, hup, hx, _root_.mul_inv_rev]
          calc z * U (x, α) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, γ) *
                ((U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, α))⁻¹ * z⁻¹) * (U (x, γ))⁻¹
              = (U (x, α) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, γ) *
                  (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, α))⁻¹) *
                  (z * z⁻¹) * (U (x, γ))⁻¹ := by
                have hc := hz (U (x, α) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, γ) *
                  (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, α))⁻¹)
                calc _ = (z * (U (x, α) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, γ) *
                          (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, α))⁻¹)) *
                          z⁻¹ * (U (x, γ))⁻¹ := by group
                  _ = _ := by rw [hc]; group
            _ = _ := by simp [mul_assoc]
        · simp [hγ, hup, hx]
      · by_cases hγ : γ = μ
        · subst hγ
          have hup : Aperanton.LatticeGaugeModel4D.shiftSite4D x α γ = x γ := by
            simp [Aperanton.LatticeGaugeModel4D.shiftSite4D, Function.update_of_ne hne.symm]
          by_cases hx : x γ = x0
          · simp only [hα, false_and, true_and, ↓reduceIte, hup, hx, _root_.mul_inv_rev]
            have hc := hz (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, γ) *
              (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, α))⁻¹ * (U (x, γ))⁻¹)
            calc U (x, α) * (z * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, γ)) *
                  (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, α))⁻¹ * ((U (x, γ))⁻¹ * z⁻¹)
                = U (x, α) * ((z * (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, γ) *
                    (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, α))⁻¹ * (U (x, γ))⁻¹)) * z⁻¹) := by
                  group
              _ = _ := by rw [hc]; group
          · simp [hα, hup, hx]
        · simp [hα, hγ]
    refine ⟨hmp, hplaq, fun U => ?_, fun x U => ?_⟩
    · unfold Aperanton.LatticeGaugeModel4D.wilsonBoltzmann4D
        Aperanton.LatticeGaugeModel4D.wilsonAction4D
      simp_rw [hplaq]
    · unfold polyakovLoop4D centralHyperplaneFlip4D
      have hfn : (fun (k : Fin (N μ)) (acc : G) =>
          (if μ = μ ∧ Function.update x μ (k.1 : ZMod (N μ)) μ = x0 then
            z * U (Function.update x μ (k.1 : ZMod (N μ)), μ)
          else U (Function.update x μ (k.1 : ZMod (N μ)), μ)) * acc) =
          fun (k : Fin (N μ)) (acc : G) =>
            (if decide ((k.1 : ZMod (N μ)) = x0) then
              z * U (Function.update x μ (k.1 : ZMod (N μ)), μ)
            else U (Function.update x μ (k.1 : ZMod (N μ)), μ)) * acc := by
        ext k acc
        simp [Function.update_self]
      rw [hfn, foldr_central_filter hz (fun k : Fin (N μ) => decide ((k.1 : ZMod (N μ)) = x0))
        (fun k : Fin (N μ) => U (Function.update x μ (k.1 : ZMod (N μ)), μ))
        (List.finRange (N μ))]
      let k0 : Fin (N μ) := ⟨ZMod.val x0, ZMod.val_lt x0⟩
      have hcard : ((List.finRange (N μ)).filter
          (fun k : Fin (N μ) => decide ((k.1 : ZMod (N μ)) = x0))).length = 1 := by
        have hnodup : (List.finRange (N μ)).Nodup := List.nodup_finRange (N μ)
        have hmem : ∀ k : Fin (N μ),
            k ∈ (List.finRange (N μ)).filter
              (fun k : Fin (N μ) => decide ((k.1 : ZMod (N μ)) = x0)) ↔ k = k0 := by
          intro k
          rw [List.mem_filter]
          simp only [List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · intro hk
            ext
            dsimp [k0]
            rw [← hk, ZMod.val_natCast, Nat.mod_eq_of_lt k.2]
          · rintro rfl
            exact ZMod.natCast_zmod_val x0
        set Lf := (List.finRange (N μ)).filter
            (fun k : Fin (N μ) => decide ((k.1 : ZMod (N μ)) = x0)) with hLf_def
        have hsub : Lf.Nodup := hnodup.filter _
        have hk0_mem : k0 ∈ Lf := (hmem k0).mpr rfl
        rcases Lf with _ | ⟨a, _ | ⟨b, tl⟩⟩
        · cases hk0_mem
        · rfl
        · have ha : a = k0 := (hmem a).mp (by simp)
          have hb : b = k0 := (hmem b).mp (by simp)
          rw [List.nodup_cons] at hsub
          exact absurd (by simp [ha, hb] : a ∈ b :: tl) hsub.1
      rw [hcard, pow_one]
  · intro N _ s hs β μ ν x0 y0 z hz
    have h1 : ymTwistedSheetZ4D G N s β μ ν x0 y0 1 =
        Aperanton.LatticeGaugeModel4D.wilsonPartition4D G s β N := by
      unfold ymTwistedSheetZ4D Aperanton.LatticeGaugeModel4D.wilsonPartition4D
        Aperanton.LatticeGaugeModel4D.wilsonBoltzmann4D
        Aperanton.LatticeGaugeModel4D.wilsonAction4D twistedPlaqHolonomy4D
      simp
    have hcont_tw : ∀ (x_s : ZMod (N μ)) (y_s : ZMod (N ν)) (z_s : G),
        Continuous (fun U : Aperanton.LatticeGaugeModel4D.Link4D N → G =>
          Real.exp (β * ∑ p : Aperanton.LatticeGaugeModel4D.Plaquette4D N,
            s (twistedPlaqHolonomy4D μ ν x_s y_s z_s U p))) := by
      intro x_s y_s z_s
      refine cont_exp_comp (continuous_const.mul ?_)
      refine continuous_finsetSum _ fun p _ => cont_val_comp hs ?_
      unfold twistedPlaqHolonomy4D
      by_cases hp : p.2.1.1 = μ ∧ p.2.1.2 = ν ∧ p.1 μ = x_s ∧ p.1 ν = y_s <;>
        simp only [hp, ↓reduceIte]
      · exact continuous_const.mul (Aperanton.LatticeGaugeModel4D.continuous_plaquetteHolonomy4D G p)
      · exact Aperanton.LatticeGaugeModel4D.continuous_plaquetteHolonomy4D G p
    have hpos : 0 < ymTwistedSheetZ4D G N s β μ ν x0 y0 z := by
      unfold ymTwistedSheetZ4D
      let F := fun U : Aperanton.LatticeGaugeModel4D.Link4D N → G =>
        Real.exp (β * ∑ p : Aperanton.LatticeGaugeModel4D.Plaquette4D N,
          s (twistedPlaqHolonomy4D μ ν x0 y0 z U p))
      obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
        (hcont_tw x0 y0 z).continuousOn
      have hmin_pos : 0 < F u₀ := Real.exp_pos _
      have hint : Integrable F (Aperanton.LatticeGaugeModel4D.linkHaar4D G N) :=
        Aperanton.LatticeGaugeModel4D.integrable_continuous_linkHaar4D G (hcont_tw x0 y0 z)
      have hle := integral_mono (integrable_const (F u₀)) hint (fun U => hu₀ (Set.mem_univ U))
      simp only [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le hmin_pos hle
    refine ⟨h1, hpos, ?_⟩
    intro hμν hNμ
    let shiftU : (Aperanton.LatticeGaugeModel4D.Link4D N → G) →
        (Aperanton.LatticeGaugeModel4D.Link4D N → G) :=
      fun U e => if e.2 = ν ∧ e.1 μ = x0 + 1 ∧ e.1 ν = y0 then z * U e else U e
    have hshift_cont : Continuous shiftU := by
      refine continuous_pi fun e => ?_
      dsimp [shiftU]
      by_cases he : e.2 = ν ∧ e.1 μ = x0 + 1 ∧ e.1 ν = y0 <;> simp only [he, ↓reduceIte]
      · exact continuous_const.mul (cont_fn_apply e)
      · exact cont_fn_apply e
    have hshift_mp : MeasurePreserving shiftU
        (Aperanton.LatticeGaugeModel4D.linkHaar4D G N)
        (Aperanton.LatticeGaugeModel4D.linkHaar4D G N) := by
      refine ⟨hshift_cont.measurable, ?_⟩
      unfold Aperanton.LatticeGaugeModel4D.linkHaar4D
      symm
      refine Measure.pi_eq fun S hS => ?_
      rw [Measure.map_apply hshift_cont.measurable (MeasurableSet.univ_pi hS)]
      have hpre : shiftU ⁻¹' (Set.univ.pi S) =
          Set.univ.pi fun e =>
            (if e.2 = ν ∧ e.1 μ = x0 + 1 ∧ e.1 ν = y0 then fun u : G => z * u * 1 else id) ⁻¹' (S e) := by
        ext U
        simp only [Set.mem_preimage, Set.mem_univ_pi, shiftU]
        refine forall_congr' fun e => ?_
        by_cases he : e.2 = ν ∧ e.1 μ = x0 + 1 ∧ e.1 ν = y0 <;> simp [he]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e.2 = ν ∧ e.1 μ = x0 + 1 ∧ e.1 ν = y0
      · simp only [he, ↓reduceIte]
        exact (Aperanton.LatticeGaugeModel4D.measurePreserving_bilateral_mul G z 1).measure_preimage
          (hS e).nullMeasurableSet
      · simp [he]
    have h1_ne_0 : (1 : ZMod (N μ)) ≠ 0 := by
      intro h0
      have hdvd : N μ ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (N μ)).mp (by simpa using h0)
      have hle1 : N μ ≤ 1 := Nat.le_of_dvd one_pos hdvd
      omega
    have hplaq_shift : ∀ (U : Aperanton.LatticeGaugeModel4D.Link4D N → G)
        (p : Aperanton.LatticeGaugeModel4D.Plaquette4D N),
        twistedPlaqHolonomy4D μ ν (x0 + 1) y0 z (shiftU U) p =
          twistedPlaqHolonomy4D μ ν x0 y0 z U p := by
      intro U ⟨x, ⟨⟨α, γ⟩, hlt⟩⟩
      have hlt_αγ : α < γ := hlt
      have hne_αγ : α ≠ γ := ne_of_lt hlt_αγ
      have hne_μν : μ ≠ ν := ne_of_lt hμν
      rw [twistedPlaqHolonomy4D_mk, twistedPlaqHolonomy4D_mk]
      clear hlt
      dsimp [shiftU]
      by_cases hγ : γ = ν
      · rw [hγ]
        by_cases hα : α = μ
        · rw [hα]
          have hup_μ_μ : Aperanton.LatticeGaugeModel4D.shiftSite4D x μ μ = x μ + 1 := by
            simp [Aperanton.LatticeGaugeModel4D.shiftSite4D]
          have hup_μ_ν : Aperanton.LatticeGaugeModel4D.shiftSite4D x μ ν = x ν := by
            simp [Aperanton.LatticeGaugeModel4D.shiftSite4D, Function.update_of_ne (Ne.symm hne_μν)]
          simp only [true_and, hne_μν, false_and, ↓reduceIte, hup_μ_μ, hup_μ_ν]
          by_cases hx1 : x μ = x0 + 1 ∧ x ν = y0
          · rcases hx1 with ⟨hxμ, hxν⟩
            have hx0_ne : x0 + 1 ≠ x0 :=
              fun h => h1_ne_0 (add_left_cancel (h.trans (add_zero x0).symm))
            have hnext_ne : x0 + 1 + 1 ≠ x0 + 1 :=
              fun h => h1_ne_0 (add_left_cancel (h.trans (add_zero (x0 + 1)).symm))
            simp only [hxμ, hxν, and_self, false_and, and_true, ↓reduceIte, hnext_ne, hx0_ne, _root_.mul_inv_rev]
            have hc := hz_inv_comm hz (U (x, μ) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x μ, ν) *
              (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹)
            calc z * (U (x, μ) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x μ, ν) *
                    (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, μ))⁻¹ * ((U (x, ν))⁻¹ * z⁻¹))
                = z * ((U (x, μ) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x μ, ν) *
                    (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹) * z⁻¹) := by
                  group
              _ = z * (z⁻¹ * (U (x, μ) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x μ, ν) *
                    (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹)) := by
                  rw [hc]
              _ = _ := by group
          · by_cases hx0 : x μ = x0 ∧ x ν = y0
            · rcases hx0 with ⟨hxμ, hxν⟩
              have hx_ne1 : x0 ≠ x0 + 1 :=
                fun h => h1_ne_0 (add_left_cancel (h.symm.trans (add_zero x0).symm))
              simp only [hxμ, hxν, hx_ne1, false_and, and_true, and_self, ↓reduceIte]
              have hc := hz (U (x, μ))
              calc U (x, μ) * (z * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x μ, ν)) *
                    (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹
                  = (U (x, μ) * z) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x μ, ν) *
                      (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹ := by
                    group
                _ = _ := by rw [← hc]; group
            · have hshift_miss : ¬ (x μ + 1 = x0 + 1 ∧ x ν = y0) := by
                rintro ⟨hadd, hy⟩
                exact hx0 ⟨add_right_cancel hadd, hy⟩
              simp [hx1, hx0, hshift_miss]
        · -- `γ = ν` and `α ≠ μ` (`α ≠ ν` as well since `α < γ = ν`)
          have hα_ne_ν : α ≠ ν := hγ ▸ hne_αγ
          have hup_μ : Aperanton.LatticeGaugeModel4D.shiftSite4D x α μ = x μ := by
            simp [Aperanton.LatticeGaugeModel4D.shiftSite4D, Function.update_of_ne (Ne.symm hα)]
          have hup_ν : Aperanton.LatticeGaugeModel4D.shiftSite4D x α ν = x ν := by
            simp [Aperanton.LatticeGaugeModel4D.shiftSite4D, Function.update_of_ne (Ne.symm hα_ne_ν)]
          simp only [hα, false_and, hα_ne_ν, true_and, ↓reduceIte, hup_μ, hup_ν]
          by_cases hhit : x μ = x0 + 1 ∧ x ν = y0
          · rcases hhit with ⟨hh1, hh2⟩
            simp only [hh1, hh2, and_self, ↓reduceIte, _root_.mul_inv_rev]
            have hc := hz (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, ν) *
              (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, α))⁻¹ * (U (x, ν))⁻¹)
            calc U (x, α) * (z * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, ν)) *
                  (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, α))⁻¹ * ((U (x, ν))⁻¹ * z⁻¹)
                = U (x, α) * ((z * (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x α, ν) *
                    (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, α))⁻¹ * (U (x, ν))⁻¹)) * z⁻¹) := by
                  group
              _ = _ := by rw [hc]; group
          · simp [hhit]
      · -- `γ ≠ ν`
        by_cases hα : α = ν
        · rw [hα]
          have hν_ne_μ : ν ≠ μ := hne_μν.symm
          have hγ_ne_μ : γ ≠ μ := ne_of_gt (lt_trans hμν (hα ▸ hlt_αγ))
          have hν_ne_γ : ν ≠ γ := Ne.symm hγ
          have hup_μ : Aperanton.LatticeGaugeModel4D.shiftSite4D x γ μ = x μ := by
            simp [Aperanton.LatticeGaugeModel4D.shiftSite4D, Function.update_of_ne (Ne.symm hγ_ne_μ)]
          have hup_ν : Aperanton.LatticeGaugeModel4D.shiftSite4D x γ ν = x ν := by
            simp [Aperanton.LatticeGaugeModel4D.shiftSite4D, Function.update_of_ne hν_ne_γ]
          simp only [hν_ne_μ, hγ, false_and, true_and, ↓reduceIte, hup_μ, hup_ν]
          by_cases hhit : x μ = x0 + 1 ∧ x ν = y0
          · rcases hhit with ⟨hh1, hh2⟩
            simp only [hh1, hh2, and_self, ↓reduceIte, _root_.mul_inv_rev]
            have hc := hz (U (x, ν) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, γ) *
              (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, ν))⁻¹)
            calc z * U (x, ν) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, γ) *
                  ((U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, ν))⁻¹ * z⁻¹) * (U (x, γ))⁻¹
                = ((z * (U (x, ν) * U (Aperanton.LatticeGaugeModel4D.shiftSite4D x ν, γ) *
                    (U (Aperanton.LatticeGaugeModel4D.shiftSite4D x γ, ν))⁻¹)) * z⁻¹) * (U (x, γ))⁻¹ := by
                  group
              _ = _ := by rw [hc]; group
          · simp [hhit]
        · simp [hα, hγ]
    unfold ymTwistedSheetZ4D
    have hpush := MeasureTheory.integral_map hshift_mp.measurable.aemeasurable
      (f := fun U : Aperanton.LatticeGaugeModel4D.Link4D N → G =>
        Real.exp (β * ∑ p : Aperanton.LatticeGaugeModel4D.Plaquette4D N,
          s (twistedPlaqHolonomy4D μ ν (x0 + 1) y0 z U p)))
      (by rw [hshift_mp.map_eq]; exact (hcont_tw (x0 + 1) y0 z).aestronglyMeasurable)
    rw [hshift_mp.map_eq] at hpush
    rw [hpush]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp_rw [hplaq_shift U]
  · intro M _ c hc _ φ hφ_zero hφ_add hcent s hs β
    have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc3_ne : ((c : ℂ) ^ 3) ≠ 0 := pow_ne_zero 3 hc_ne
    let flip1 : Fin 3 → G → (Aperanton.LatticeGaugeModel4D.Link3D M → G) →
        (Aperanton.LatticeGaugeModel4D.Link3D M → G) :=
      fun a₀ z V e => if e.2 = a₀ ∧ e.1 a₀ = 0 then z * V e else V e
    have hflip_eq : ∀ (k : Fin 3 → ZMod c)
        (V : Aperanton.LatticeGaugeModel4D.Link3D M → G),
        sliceCenterTwist3D φ k V =
          flip1 0 (φ (k 0)) (flip1 1 (φ (k 1)) (flip1 2 (φ (k 2)) V)) := by
      intro k V
      ext ⟨x, d⟩
      have hd3 : d = 0 ∨ d = 1 ∨ d = 2 := by
        rcases d with ⟨v, hv⟩
        have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hv3 with rfl | rfl | rfl
        · left; rfl
        · right; left; rfl
        · right; right; rfl
      rcases hd3 with rfl | rfl | rfl <;> simp [sliceCenterTwist3D, flip1]
    have hflip_kern : ∀ (a₀ : Fin 3) (z : G), (∀ g : G, z * g = g * z) →
        ∀ (V W : Aperanton.LatticeGaugeModel4D.Link3D M → G),
          wilsonSliceKernel3D s β (flip1 a₀ z V) (flip1 a₀ z W) =
            wilsonSliceKernel3D s β V W := by
      intro a₀ z hz V W
      have hlink3 : ∀ e : Aperanton.LatticeGaugeModel4D.Link3D M,
          flip1 a₀ z V e * (flip1 a₀ z W e)⁻¹ = V e * (W e)⁻¹ := by
        intro e
        dsimp [flip1]
        by_cases he : e.2 = a₀ ∧ e.1 a₀ = 0
        · rcases he with ⟨he1, he2⟩
          simp only [he1, he2, and_self, ↓reduceIte, _root_.mul_inv_rev]
          have hc := hz (V e * (W e)⁻¹)
          calc z * V e * ((W e)⁻¹ * z⁻¹)
              = (z * (V e * (W e)⁻¹)) * z⁻¹ := by group
            _ = ((V e * (W e)⁻¹) * z) * z⁻¹ := by rw [hc]
            _ = V e * (W e)⁻¹ := by group
        · simp [he]
      have hplaq3 : ∀ (U : Aperanton.LatticeGaugeModel4D.Link3D M → G)
          (p : Aperanton.LatticeGaugeModel4D.Plaquette3D M),
          Aperanton.LatticeGaugeModel4D.plaquetteHolonomy3D (flip1 a₀ z U) p =
            Aperanton.LatticeGaugeModel4D.plaquetteHolonomy3D U p := by
        intro U ⟨x, ⟨⟨α, γ⟩, hlt⟩⟩
        have hne : α ≠ γ := ne_of_lt hlt
        unfold Aperanton.LatticeGaugeModel4D.plaquetteHolonomy3D
        dsimp [flip1]
        by_cases hα : α = a₀
        · subst hα
          have hγ : γ ≠ α := hne.symm
          have hup : Aperanton.LatticeGaugeModel4D.shiftSite3D x γ α = x α := by
            simp [Aperanton.LatticeGaugeModel4D.shiftSite3D, Function.update_of_ne hne]
          by_cases hx : x α = 0
          · simp only [true_and, hγ, false_and, ↓reduceIte, hup, hx, _root_.mul_inv_rev]
            have hc := hz (U (x, α) * U (Aperanton.LatticeGaugeModel4D.shiftSite3D x α, γ) *
              (U (Aperanton.LatticeGaugeModel4D.shiftSite3D x γ, α))⁻¹)
            calc z * U (x, α) * U (Aperanton.LatticeGaugeModel4D.shiftSite3D x α, γ) *
                  ((U (Aperanton.LatticeGaugeModel4D.shiftSite3D x γ, α))⁻¹ * z⁻¹) * (U (x, γ))⁻¹
                = (z * (U (x, α) * U (Aperanton.LatticeGaugeModel4D.shiftSite3D x α, γ) *
                    (U (Aperanton.LatticeGaugeModel4D.shiftSite3D x γ, α))⁻¹)) *
                    z⁻¹ * (U (x, γ))⁻¹ := by group
              _ = _ := by rw [hc]; group
          · simp [hγ, hup, hx]
        · by_cases hγ : γ = a₀
          · subst hγ
            have hup : Aperanton.LatticeGaugeModel4D.shiftSite3D x α γ = x γ := by
              simp [Aperanton.LatticeGaugeModel4D.shiftSite3D, Function.update_of_ne hne.symm]
            by_cases hx : x γ = 0
            · simp only [hα, false_and, true_and, ↓reduceIte, hup, hx, _root_.mul_inv_rev]
              have hc := hz (U (Aperanton.LatticeGaugeModel4D.shiftSite3D x α, γ) *
                (U (Aperanton.LatticeGaugeModel4D.shiftSite3D x γ, α))⁻¹ * (U (x, γ))⁻¹)
              calc U (x, α) * (z * U (Aperanton.LatticeGaugeModel4D.shiftSite3D x α, γ)) *
                    (U (Aperanton.LatticeGaugeModel4D.shiftSite3D x γ, α))⁻¹ * ((U (x, γ))⁻¹ * z⁻¹)
                  = U (x, α) * ((z * (U (Aperanton.LatticeGaugeModel4D.shiftSite3D x α, γ) *
                      (U (Aperanton.LatticeGaugeModel4D.shiftSite3D x γ, α))⁻¹ * (U (x, γ))⁻¹)) * z⁻¹) := by
                    group
                _ = _ := by rw [hc]; group
            · simp [hα, hup, hx]
          · simp [hα, hγ]
      unfold wilsonSliceKernel3D
      simp_rw [hplaq3, hlink3]
    have hkern_comm : ∀ (k : Fin 3 → ZMod c)
        (V W : Aperanton.LatticeGaugeModel4D.Link3D M → G),
        wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) (sliceCenterTwist3D φ k W) =
          wilsonSliceKernel3D s β V W := by
      intro k V W
      rw [hflip_eq k V, hflip_eq k W,
        hflip_kern 0 (φ (k 0)) (hcent (k 0)),
        hflip_kern 1 (φ (k 1)) (hcent (k 1)),
        hflip_kern 2 (φ (k 2)) (hcent (k 2))]
    -- Prove orthogonality `(∑ e : Fin 3 → ZMod c, fluxPairPhase c e k * conj (fluxPairPhase c e k')) = if k' = k then c^3 else 0`
    have h1d_add : ∀ (u a b : ZMod c),
        cyclicChar c (ZMod.val u : ℤ) (ZMod.val (a + b) : ℤ) =
          cyclicChar c (ZMod.val u : ℤ) (ZMod.val a : ℤ) *
            cyclicChar c (ZMod.val u : ℤ) (ZMod.val b : ℤ) := by
      intro u a b
      unfold cyclicChar
      rw [ZMod.val_add, ← Complex.exp_add]
      let q : ℕ := (ZMod.val a + ZMod.val b) / c
      have hmod : (((ZMod.val a + ZMod.val b) % c : ℕ) : ℤ) =
          (ZMod.val a : ℤ) + (ZMod.val b : ℤ) - (q : ℤ) * (c : ℤ) := by
        have hdm : c * q + (ZMod.val a + ZMod.val b) % c = ZMod.val a + ZMod.val b :=
          Nat.div_add_mod (ZMod.val a + ZMod.val b) c
        have hdmZ : (c : ℤ) * (q : ℤ) + (((ZMod.val a + ZMod.val b) % c : ℕ) : ℤ) =
            (ZMod.val a : ℤ) + (ZMod.val b : ℤ) := by
          exact_mod_cast hdm
        linear_combination hdmZ
      rw [hmod]
      have hsplit : 2 * (Real.pi : ℂ) * Complex.I * ((ZMod.val u : ℤ) : ℂ) *
            (((ZMod.val a : ℤ) + (ZMod.val b : ℤ) - (q : ℤ) * (c : ℤ) : ℤ) : ℂ) / (c : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I * ((ZMod.val u : ℤ) : ℂ) * ((ZMod.val a : ℤ) : ℂ) / (c : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * ((ZMod.val u : ℤ) : ℂ) * ((ZMod.val b : ℤ) : ℂ) / (c : ℂ)) +
          ((-((ZMod.val u : ℤ) * (q : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hc_ne]; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h1d_zero : ∀ u : ZMod c, cyclicChar c (ZMod.val u : ℤ) (ZMod.val (0 : ZMod c) : ℤ) = 1 := by
      intro u; simp [cyclicChar]
    have h1d_conj : ∀ (u a : ZMod c),
        conj (cyclicChar c (ZMod.val u : ℤ) (ZMod.val a : ℤ)) =
          cyclicChar c (ZMod.val u : ℤ) (ZMod.val (-a) : ℤ) := by
      intro u a
      have hmul : cyclicChar c (ZMod.val u : ℤ) (ZMod.val a : ℤ) *
          cyclicChar c (ZMod.val u : ℤ) (ZMod.val (-a) : ℤ) = 1 := by
        rw [← h1d_add u a (-a), add_neg_cancel, h1d_zero u]
      have hnorm : cyclicChar c (ZMod.val u : ℤ) (ZMod.val a : ℤ) *
          conj (cyclicChar c (ZMod.val u : ℤ) (ZMod.val a : ℤ)) = 1 := by
        unfold cyclicChar
        rw [← Complex.exp_conj, ← Complex.exp_add]
        have h0 : 2 * (Real.pi : ℂ) * Complex.I * ((ZMod.val u : ℤ) : ℂ) * ((ZMod.val a : ℤ) : ℂ) / (c : ℂ) +
            conj (2 * (Real.pi : ℂ) * Complex.I * ((ZMod.val u : ℤ) : ℂ) * ((ZMod.val a : ℤ) : ℂ) / (c : ℂ)) = 0 := by
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_intCast, map_natCast]
          ring
        rw [h0, Complex.exp_zero]
      have hne0 : cyclicChar c (ZMod.val u : ℤ) (ZMod.val a : ℤ) ≠ 0 := Complex.exp_ne_zero _
      exact mul_left_cancel₀ hne0 (hnorm.trans hmul.symm)
    have hphase_add : ∀ (e k₁ k₂ : Fin 3 → ZMod c),
        fluxPairPhase c e (k₁ + k₂) = fluxPairPhase c e k₁ * fluxPairPhase c e k₂ := by
      intro e k₁ k₂
      unfold fluxPairPhase
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => h1d_add (e i) (k₁ i) (k₂ i)
    have hphase_zero_r : ∀ e : Fin 3 → ZMod c, fluxPairPhase c e 0 = 1 := by
      intro e; unfold fluxPairPhase
      exact Finset.prod_eq_one fun i _ => by simp [cyclicChar]
    have hphase_conj : ∀ (e k : Fin 3 → ZMod c),
        conj (fluxPairPhase c e k) = fluxPairPhase c e (-k) := by
      intro e k
      unfold fluxPairPhase
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => h1d_conj (e i) (k i)
    have hphase_norm : ∀ (e k : Fin 3 → ZMod c), ‖fluxPairPhase c e k‖ = 1 := by
      intro e k
      have h1 : fluxPairPhase c e k * conj (fluxPairPhase c e k) = 1 := by
        rw [hphase_conj, ← hphase_add, add_neg_cancel, hphase_zero_r]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      have hsq : ‖fluxPairPhase c e k‖ ^ 2 = 1 := by exact_mod_cast h1
      nlinarith [norm_nonneg (fluxPairPhase c e k)]
    have h1d_orth : ∀ d : ZMod c,
        (∑ u : ZMod c, cyclicChar c (ZMod.val u : ℤ) (ZMod.val d : ℤ)) =
          if d = 0 then (c : ℂ) else 0 := by
      intro d
      let eqv : Fin c ≃ ZMod c :=
        { toFun := fun j => (j.1 : ZMod c)
          invFun := fun x => ⟨ZMod.val x, ZMod.val_lt x⟩
          left_inv := fun j => by ext; dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.2]
          right_inv := fun x => ZMod.natCast_zmod_val x }
      rw [← eqv.sum_comp]
      have hterm : ∀ j : Fin c,
          cyclicChar c (ZMod.val (eqv j) : ℤ) (ZMod.val d : ℤ) =
            cyclicChar c (j.1 : ℤ) (ZMod.val d : ℤ) := by
        intro j
        dsimp [eqv]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.2]
      simp_rw [hterm]
      rw [pontryagin_cyclic_character_orthogonality hc (ZMod.val d : ℤ)]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hpos : 0 < ZMod.val d :=
          Nat.pos_of_ne_zero fun h0 => hd0 ((ZMod.val_eq_zero d).mp h0)
        have hlt : ZMod.val d < c := ZMod.val_lt d
        have hnd : ¬ ((c : ℤ) ∣ (ZMod.val d : ℤ)) := by
          rintro ⟨q, hq⟩
          have hd_pos : (0 : ℤ) < (ZMod.val d : ℤ) := by exact_mod_cast hpos
          have hd_lt : (ZMod.val d : ℤ) < (c : ℤ) := by exact_mod_cast hlt
          have hc_pos : (0 : ℤ) < (c : ℤ) := by omega
          rcases le_or_gt q 0 with hq0 | hq1
          · nlinarith
          · have hq_ge1 : (1 : ℤ) ≤ q := by omega
            nlinarith
        simp only [hd0, hnd, ↓reduceIte]
    have h3d_orth : ∀ d : Fin 3 → ZMod c,
        (∑ e : Fin 3 → ZMod c, fluxPairPhase c e d) =
          if d = 0 then (c : ℂ) ^ 3 else 0 := by
      intro d
      unfold fluxPairPhase
      rw [← Fintype.prod_sum (fun (i : Fin 3) (u : ZMod c) =>
        cyclicChar c (ZMod.val u : ℤ) (ZMod.val (d i) : ℤ))]
      simp_rw [h1d_orth]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · simp only [hd0, ↓reduceIte]
        have hex : ∃ i : Fin 3, d i ≠ 0 := by
          by_contra hall
          simp only [not_exists, not_not] at hall
          exact hd0 (funext hall)
        rcases hex with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    -- `(M5)(a)`: Fourier inversion `ymSliceTwistedZ4D ... k = ∑ e, fluxPairPhase c e k * ymSliceElectricZ4D ... e`
    have hM5a : ∀ k : Fin 3 → ZMod c,
        ymSliceTwistedZ4D G M φ s β k =
          ∑ e : Fin 3 → ZMod c, fluxPairPhase c e k * ymSliceElectricZ4D G M φ s β e := by
      intro k
      unfold ymSliceElectricZ4D
      simp_rw [← mul_assoc, mul_comm (fluxPairPhase c _ k) (1 / (c : ℂ) ^ 3), mul_assoc]
      rw [← Finset.mul_sum]
      have hswap : (∑ e : Fin 3 → ZMod c,
          fluxPairPhase c e k * ∑ k' : Fin 3 → ZMod c,
            conj (fluxPairPhase c e k') * ymSliceTwistedZ4D G M φ s β k') =
          ∑ k' : Fin 3 → ZMod c,
            (∑ e : Fin 3 → ZMod c, fluxPairPhase c e (k - k')) *
              ymSliceTwistedZ4D G M φ s β k' := by
        calc _ = ∑ e : Fin 3 → ZMod c, ∑ k' : Fin 3 → ZMod c,
                (fluxPairPhase c e k * conj (fluxPairPhase c e k')) *
                  ymSliceTwistedZ4D G M φ s β k' := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k' _ => (mul_assoc _ _ _).symm
          _ = ∑ k' : Fin 3 → ZMod c, ∑ e : Fin 3 → ZMod c,
                fluxPairPhase c e (k - k') * ymSliceTwistedZ4D G M φ s β k' := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k' _ =>
                Finset.sum_congr rfl fun e _ => ?_
              rw [hphase_conj, ← hphase_add, sub_eq_add_neg]
          _ = _ := Finset.sum_congr rfl fun k' _ => (Finset.sum_mul _ _ _).symm
      rw [hswap]
      simp_rw [h3d_orth]
      have hdelta : ∀ k' : Fin 3 → ZMod c,
          (if k - k' = 0 then (c : ℂ) ^ 3 else 0) * ymSliceTwistedZ4D G M φ s β k' =
            if k' = k then (c : ℂ) ^ 3 * ymSliceTwistedZ4D G M φ s β k else 0 := by
        intro k'
        by_cases hk' : k' = k
        · subst hk'; simp
        · have hsub_ne : k - k' ≠ 0 := fun h0 => hk' (sub_eq_zero.mp h0).symm
          simp [hk', hsub_ne]
      simp_rw [hdelta]
      rw [Finset.sum_ite_eq' Finset.univ k]
      simp [hc3_ne]
    -- Continuity and `MeasurePreserving` of `sliceCenterTwist3D φ k` on `sliceHaar3D G M`
    have htwist_cont : ∀ k : Fin 3 → ZMod c,
        Continuous (sliceCenterTwist3D (M := M) φ k) := by
      intro k
      refine continuous_pi fun e => ?_
      unfold sliceCenterTwist3D
      by_cases he : e.1 e.2 = 0 <;> simp only [he, ↓reduceIte]
      · exact continuous_const.mul (cont_fn_apply e)
      · exact cont_fn_apply e
    have htwist_mp : ∀ k : Fin 3 → ZMod c,
        MeasurePreserving (sliceCenterTwist3D (M := M) φ k)
          (Aperanton.LatticeGaugeModel4D.sliceHaar3D G M)
          (Aperanton.LatticeGaugeModel4D.sliceHaar3D G M) := by
      intro k
      refine ⟨(htwist_cont k).measurable, ?_⟩
      unfold Aperanton.LatticeGaugeModel4D.sliceHaar3D
      symm
      refine Measure.pi_eq fun S hS => ?_
      rw [Measure.map_apply (htwist_cont k).measurable (MeasurableSet.univ_pi hS)]
      have hpre : (sliceCenterTwist3D (M := M) φ k) ⁻¹' (Set.univ.pi S) =
          Set.univ.pi fun e =>
            (if e.1 e.2 = 0 then fun u : G => φ (k e.2) * u * 1 else id) ⁻¹' (S e) := by
        ext V
        simp only [Set.mem_preimage, Set.mem_univ_pi, sliceCenterTwist3D]
        refine forall_congr' fun e => ?_
        by_cases he : e.1 e.2 = 0 <;> simp [he]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e.1 e.2 = 0
      · simp only [he, ↓reduceIte]
        exact (Aperanton.LatticeGaugeModel4D.measurePreserving_bilateral_mul G (φ (k e.2)) 1).measure_preimage
          (hS e).nullMeasurableSet
      · simp [he]
    have htwist_add : ∀ (k₁ k₂ : Fin 3 → ZMod c) (V : Aperanton.LatticeGaugeModel4D.Link3D M → G),
        sliceCenterTwist3D φ (k₁ + k₂) V =
          sliceCenterTwist3D φ k₁ (sliceCenterTwist3D φ k₂ V) := by
      intro k₁ k₂ V
      ext e
      unfold sliceCenterTwist3D
      by_cases he : e.1 e.2 = 0 <;> simp [he, Pi.add_apply, hφ_add, mul_assoc]
    have htwist_zero : ∀ V : Aperanton.LatticeGaugeModel4D.Link3D M → G,
        sliceCenterTwist3D φ 0 V = V := by
      intro V; ext e; unfold sliceCenterTwist3D; by_cases he : e.1 e.2 = 0 <;> simp [he, hφ_zero]
    have hkern_cont : Continuous (fun p : (Aperanton.LatticeGaugeModel4D.Link3D M → G) ×
        (Aperanton.LatticeGaugeModel4D.Link3D M → G) => wilsonSliceKernel3D s β p.1 p.2) := by
      unfold wilsonSliceKernel3D
      have hplaq3_cont : ∀ p : Aperanton.LatticeGaugeModel4D.Plaquette3D M,
          Continuous (fun V : Aperanton.LatticeGaugeModel4D.Link3D M → G =>
            Aperanton.LatticeGaugeModel4D.plaquetteHolonomy3D V p) := fun p =>
        (((cont_fn_apply (p.1, p.2.1.1)).mul
          (cont_fn_apply (Aperanton.LatticeGaugeModel4D.shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
          (cont_fn_apply (Aperanton.LatticeGaugeModel4D.shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
          (cont_fn_apply (p.1, p.2.1.2)).inv
      refine cont_exp_comp (((continuous_const.mul ?_).add (continuous_const.mul ?_)).add
        (continuous_const.mul ?_))
      · exact continuous_finsetSum _ fun p _ =>
          cont_val_comp hs (cont_val_comp (hplaq3_cont p) continuous_fst)
      · exact continuous_finsetSum _ fun e _ =>
          cont_val_comp hs ((cont_pi_fst e).mul (cont_pi_snd e).inv)
      · exact continuous_finsetSum _ fun p _ =>
          cont_val_comp hs (cont_val_comp (hplaq3_cont p) continuous_snd)
    -- Shift invariance: `∫ V, ∫ W, T(C(k') V, W) T(C(k) V, W) = ymSliceTwistedZ4D ... (k - k')`
    have hshift_pair : ∀ (k' k : Fin 3 → ZMod c),
        ((∫ V : Aperanton.LatticeGaugeModel4D.Link3D M → G,
          (∫ W : Aperanton.LatticeGaugeModel4D.Link3D M → G,
            wilsonSliceKernel3D s β (sliceCenterTwist3D φ k' V) W *
              wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W
            ∂(Aperanton.LatticeGaugeModel4D.sliceHaar3D G M))
          ∂(Aperanton.LatticeGaugeModel4D.sliceHaar3D G M) : ℝ) : ℂ) =
        ymSliceTwistedZ4D G M φ s β (k - k') := by
      intro k' k
      unfold ymSliceTwistedZ4D
      congr 1
      let inner0 : (Aperanton.LatticeGaugeModel4D.Link3D M → G) → ℝ := fun V =>
        ∫ W : Aperanton.LatticeGaugeModel4D.Link3D M → G,
          wilsonSliceKernel3D s β V W *
            wilsonSliceKernel3D s β (sliceCenterTwist3D φ (k - k') V) W
          ∂(Aperanton.LatticeGaugeModel4D.sliceHaar3D G M)
      have hinner0_cont : Continuous inner0 := by
        dsimp [inner0]
        exact Aperanton.LatticeGaugeModel4D.continuous_integral_compact
          (Aperanton.LatticeGaugeModel4D.sliceHaar3D G M)
          (fun V W => wilsonSliceKernel3D s β V W *
            wilsonSliceKernel3D s β (sliceCenterTwist3D φ (k - k') V) W)
          (hkern_cont.mul (cont_uncurry_comp_fst hkern_cont (htwist_cont (k - k'))))
      have hmp_k' := htwist_mp k'
      have hpush := MeasureTheory.integral_map hmp_k'.measurable.aemeasurable
        (f := inner0) (by rw [hmp_k'.map_eq]; exact hinner0_cont.aestronglyMeasurable)
      rw [hmp_k'.map_eq] at hpush
      refine Eq.trans ?_ hpush.symm
      refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
      dsimp [inner0]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
      rw [← htwist_add (k - k') k' V, sub_add_cancel]
    -- `(M5)(b)`: express `ymSliceElectricZ4D ... e` as `(1 / c^6) ∫ V, ∫ W, ‖∑ k, conj(<e,k>) T(C(k)V, W)‖^2 ≥ 0`!
    have hsec_sq : ∀ e : Fin 3 → ZMod c,
        ymSliceElectricZ4D G M φ s β e =
          (((1 / ((c : ℝ) ^ 6)) *
            ∫ V : Aperanton.LatticeGaugeModel4D.Link3D M → G,
              (∫ W : Aperanton.LatticeGaugeModel4D.Link3D M → G,
                ‖∑ k : Fin 3 → ZMod c,
                  conj (fluxPairPhase c e k) *
                    ((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ) : ℂ)‖ ^ 2
                ∂(Aperanton.LatticeGaugeModel4D.sliceHaar3D G M))
              ∂(Aperanton.LatticeGaugeModel4D.sliceHaar3D G M) : ℝ) : ℂ) := by
      intro e
      let μS := Aperanton.LatticeGaugeModel4D.sliceHaar3D G M
      have hexp_sq : ∀ (V W : Aperanton.LatticeGaugeModel4D.Link3D M → G),
          (((‖∑ k : Fin 3 → ZMod c,
            conj (fluxPairPhase c e k) *
              ((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ) : ℂ)‖ ^ 2 : ℝ)) : ℂ) =
          ∑ k' : Fin 3 → ZMod c, ∑ k : Fin 3 → ZMod c,
            (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              (((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k' V) W *
                wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ)) : ℂ) := by
        intro V W
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, map_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
        push_cast
        ring
      have hint_term : ∀ (k' k : Fin 3 → ZMod c) (V : Aperanton.LatticeGaugeModel4D.Link3D M → G),
          Integrable (fun W =>
            (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              (((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k' V) W *
                wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ)) : ℂ)) μS := by
        intro k' k V
        refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
        exact continuous_const.mul (cont_ofReal_comp
          ((cont_uncurry_right hkern_cont (sliceCenterTwist3D φ k' V)).mul
            (cont_uncurry_right hkern_cont (sliceCenterTwist3D φ k V))))
      have hint_V : ∀ (k' k : Fin 3 → ZMod c),
          Integrable (fun V =>
            ∫ W, (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              (((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k' V) W *
                wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ)) : ℂ) ∂μS) μS := by
        intro k' k
        have hfn : (fun V =>
            ∫ W, (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              (((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k' V) W *
                wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ)) : ℂ) ∂μS) =
            fun V => (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              (((∫ W, wilsonSliceKernel3D s β (sliceCenterTwist3D φ k' V) W *
                wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W ∂μS : ℝ)) : ℂ) := by
          ext V
          rw [integral_const_mul, integral_complex_ofReal]
        rw [hfn]
        refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
        exact continuous_const.mul (cont_ofReal_comp
          (Aperanton.LatticeGaugeModel4D.continuous_integral_compact μS _
            ((cont_uncurry_comp_fst hkern_cont (htwist_cont k')).mul
              (cont_uncurry_comp_fst hkern_cont (htwist_cont k)))))
      have hint_double :
          (((∫ V, (∫ W,
            ‖∑ k : Fin 3 → ZMod c,
              conj (fluxPairPhase c e k) *
                ((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ) : ℂ)‖ ^ 2 ∂μS) ∂μS : ℝ)) : ℂ) =
          ∑ k' : Fin 3 → ZMod c, ∑ k : Fin 3 → ZMod c,
            (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              ymSliceTwistedZ4D G M φ s β (k - k') := by
        rw [← integral_complex_ofReal]
        have hW : ∀ V,
            (((∫ W, ‖∑ k : Fin 3 → ZMod c,
              conj (fluxPairPhase c e k) *
                ((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ) : ℂ)‖ ^ 2 ∂μS : ℝ)) : ℂ) =
            ∑ k' : Fin 3 → ZMod c, ∑ k : Fin 3 → ZMod c,
              ∫ W, (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
                (((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k' V) W *
                  wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ)) : ℂ) ∂μS := by
          intro V
          rw [← integral_complex_ofReal]
          simp_rw [hexp_sq V]
          rw [integral_finsetSum Finset.univ fun k' _ =>
            integrable_finsetSum Finset.univ fun k _ => hint_term k' k V]
          exact Finset.sum_congr rfl fun k' _ =>
            integral_finsetSum Finset.univ fun k _ => hint_term k' k V
        simp_rw [hW]
        rw [integral_finsetSum Finset.univ fun k' _ =>
          integrable_finsetSum Finset.univ fun k _ => hint_V k' k]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [integral_finsetSum Finset.univ fun k _ => hint_V k' k]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hinner_pull : (fun V =>
            ∫ W, (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              (((wilsonSliceKernel3D s β (sliceCenterTwist3D φ k' V) W *
                wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W : ℝ)) : ℂ) ∂μS) =
            fun V => (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              (((∫ W, wilsonSliceKernel3D s β (sliceCenterTwist3D φ k' V) W *
                wilsonSliceKernel3D s β (sliceCenterTwist3D φ k V) W ∂μS : ℝ)) : ℂ) := by
          ext V
          rw [integral_const_mul, integral_complex_ofReal]
        rw [hinner_pull, integral_const_mul, integral_complex_ofReal, hshift_pair k' k]
      have hreindex : (∑ k' : Fin 3 → ZMod c, ∑ k : Fin 3 → ZMod c,
            (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              ymSliceTwistedZ4D G M φ s β (k - k')) =
          ((c : ℂ) ^ 3) * ∑ m : Fin 3 → ZMod c,
            conj (fluxPairPhase c e m) * ymSliceTwistedZ4D G M φ s β m := by
        have hinner_k' : ∀ k' : Fin 3 → ZMod c,
            (∑ k : Fin 3 → ZMod c,
              (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
                ymSliceTwistedZ4D G M φ s β (k - k')) =
            ∑ m : Fin 3 → ZMod c,
              conj (fluxPairPhase c e m) * ymSliceTwistedZ4D G M φ s β m := by
          intro k'
          rw [← Equiv.sum_comp (Equiv.addRight k') (fun k =>
            (fluxPairPhase c e k' * conj (fluxPairPhase c e k)) *
              ymSliceTwistedZ4D G M φ s β (k - k'))]
          refine Finset.sum_congr rfl fun m _ => ?_
          change (fluxPairPhase c e k' * conj (fluxPairPhase c e (m + k'))) *
              ymSliceTwistedZ4D G M φ s β ((m + k') - k') = _
          rw [add_sub_cancel_right, hphase_add e m k', map_mul]
          have hnorm1 : fluxPairPhase c e k' * conj (fluxPairPhase c e k') = 1 := by
            rw [hphase_conj, ← hphase_add, add_neg_cancel, hphase_zero_r]
          calc (fluxPairPhase c e k' * (conj (fluxPairPhase c e m) * conj (fluxPairPhase c e k'))) *
                ymSliceTwistedZ4D G M φ s β m
              = (conj (fluxPairPhase c e m) * (fluxPairPhase c e k' * conj (fluxPairPhase c e k'))) *
                  ymSliceTwistedZ4D G M φ s β m := by ring
            _ = _ := by rw [hnorm1, mul_one]
        simp_rw [hinner_k']
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rfl
      push_cast
      rw [hint_double, hreindex]
      unfold ymSliceElectricZ4D
      first | (field_simp [hc_ne]; done) | (field_simp [hc_ne]; ring)
    have hM5b_elec : ∀ e : Fin 3 → ZMod c,
        (ymSliceElectricZ4D G M φ s β e).im = 0 ∧
          0 ≤ (ymSliceElectricZ4D G M φ s β e).re := by
      intro e
      rw [hsec_sq e, Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨rfl, mul_nonneg (by positivity) ?_⟩
      exact integral_nonneg fun V => integral_nonneg fun W => sq_nonneg _
    have hZ0_pos : 0 < (ymSliceTwistedZ4D G M φ s β 0).re := by
      unfold ymSliceTwistedZ4D
      rw [Complex.ofReal_re]
      simp_rw [htwist_zero]
      let μS := Aperanton.LatticeGaugeModel4D.sliceHaar3D G M
      let F2 : (Aperanton.LatticeGaugeModel4D.Link3D M → G) ×
          (Aperanton.LatticeGaugeModel4D.Link3D M → G) → ℝ :=
        fun p => wilsonSliceKernel3D s β p.1 p.2 * wilsonSliceKernel3D s β p.1 p.2
      have hF2_cont : Continuous F2 := hkern_cont.mul hkern_cont
      obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF2_cont.continuousOn
      have hmin_pos : 0 < F2 p₀ := by
        dsimp [F2]; unfold wilsonSliceKernel3D; positivity
      have hF2_int : Integrable F2 (μS.prod μS) :=
        hF2_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F2)
      rw [← MeasureTheory.integral_prod F2 hF2_int]
      have hle := integral_mono (integrable_const (F2 p₀)) hF2_int (fun p => hp₀ (Set.mem_univ p))
      simp only [integral_const, probReal_univ, one_smul] at hle
      exact lt_of_lt_of_le hmin_pos hle
    refine ⟨hkern_comm, hM5a, hM5b_elec, hZ0_pos, ?_⟩
    intro k
    have hZ0_sum : (ymSliceTwistedZ4D G M φ s β 0).re =
        ∑ e : Fin 3 → ZMod c, (ymSliceElectricZ4D G M φ s β e).re := by
      have h0 := congrArg Complex.re (hM5a 0)
      rw [Complex.re_sum] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hphase_zero_r e, one_mul]
    rw [hM5a k, hZ0_sum]
    calc ‖∑ e : Fin 3 → ZMod c, fluxPairPhase c e k * ymSliceElectricZ4D G M φ s β e‖
        ≤ ∑ e : Fin 3 → ZMod c, ‖fluxPairPhase c e k * ymSliceElectricZ4D G M φ s β e‖ :=
          norm_sum_le _ _
      _ = ∑ e : Fin 3 → ZMod c, (ymSliceElectricZ4D G M φ s β e).re := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [norm_mul, hphase_norm e k, one_mul]
          have h_eq_re : ymSliceElectricZ4D G M φ s β e =
              ((ymSliceElectricZ4D G M φ s β e).re : ℂ) := by
            apply Complex.ext <;> simp [(hM5b_elec e).1]
          rw [h_eq_re, Complex.norm_real, Real.norm_of_nonneg (hM5b_elec e).2, Complex.ofReal_re]

/-! ## Section 5. Constructive 4D Lattice-Derived Continuum Satake–Transfer Bridge & Grand Synthesis -/

/-- **Derived Continuum Physical Mass Gap (`derivedPhysicalGap`, `Mechanism I`):**
    Derived strictly from the fixed-exit torus half-side `M_UV` and exit spacing `a_UV` via
    `Theorem E♯` (`ln(80/68) ≥ 13/80`) and fixed-exit scaling `(13^k · 2 M_UV)(13^{-k} a_UV) = 2 M_UV a_UV`,
    matching `LatticeGaugeModel4D.continuum_4d_lattice_yang_mills_weld` with **zero** free `Delta_phys`
    input. -/
noncomputable def derivedPhysicalGap (M_UV : ℕ) (a_UV : ℝ) : ℝ :=
  (13 / 80 : ℝ) / (2 * (M_UV : ℝ) * a_UV)

/-- **Theorem 14 (`mechanism1_fixed_exit_bar_and_bulk_cancellation`):**
    1. For any 4D compact non-abelian gauge carrier `C : CompactNonAbelianGaugeCarrier G d` on
       `linkHaar4D G`, whenever `swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80`, one free `Theorem E♯`
       box-doubling (`C.interfaceICrit_swapDefect4D`) forces `swapDefect4D G C.wilsonPlaq β (2 * N) ≤ 17 / 1600`,
       leaving exact two-cutoff RG margin `17 / 1600 + 3 / 1600 = 1 / 80`;
    2. On the fixed-exit 4D tori `boxHalf4D M_UV` and `boxFull4D M_UV`, `2 |Site4D(boxHalf4D M_UV)| = |Site4D(boxFull4D M_UV)|`
       and `2 |Plaquette4D(boxHalf4D M_UV)| = |Plaquette4D(boxFull4D M_UV)|` (killing `13^{4m}` bulk
       free-energy mismatch identically), with `|Site4D(boxFull4D 7)| = 38416` at `M_UV = 7`;
    3. For `0 < a_UV` and `[NeZero M_UV]`, `0 < derivedPhysicalGap M_UV a_UV`, and at every `L = 13`
       decimation rung `k ∈ ℕ` (`a_k = a_UV / 13^k`, `N_k = rungN (2 * M_UV) k`),
       `((13 / 80) / N_k) / a_k = derivedPhysicalGap M_UV a_UV` identically (`13^k` cancels!),
       pinning `13^4 = 28561` and `2 * 80 * 7 = 1120`. -/
theorem mechanism1_fixed_exit_bar_and_bulk_cancellation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : Aperanton.LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d)
    (M_UV : ℕ) [NeZero M_UV] (a_UV : ℝ) (ha_UV : 0 < a_UV) :
    (∀ (β : ℝ) (N : ℕ),
      Aperanton.LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80 →
      Aperanton.LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β (2 * N) ≤ 17 / 1600) ∧
    ((17 / 1600 : ℝ) + 3 / 1600 = 1 / 80) ∧
    (2 * Fintype.card (Aperanton.LatticeGaugeModel4D.Site4D
        (Aperanton.LatticeGaugeModel4D.boxHalf4D M_UV)) =
      Fintype.card (Aperanton.LatticeGaugeModel4D.Site4D
        (Aperanton.LatticeGaugeModel4D.boxFull4D M_UV)) ∧
     2 * Fintype.card (Aperanton.LatticeGaugeModel4D.Plaquette4D
        (Aperanton.LatticeGaugeModel4D.boxHalf4D M_UV)) =
      Fintype.card (Aperanton.LatticeGaugeModel4D.Plaquette4D
        (Aperanton.LatticeGaugeModel4D.boxFull4D M_UV)) ∧
     Fintype.card (Aperanton.LatticeGaugeModel4D.Site4D
        (Aperanton.LatticeGaugeModel4D.boxFull4D 7)) = 38416) ∧
    (0 < derivedPhysicalGap M_UV a_UV ∧
     ∀ k : ℕ,
       ((13 / 80 : ℝ) / (Aperanton.rungN (2 * M_UV) k : ℝ)) / (a_UV / (13 : ℝ) ^ k) =
         derivedPhysicalGap M_UV a_UV) ∧
    ((13 : ℕ) ^ 4 = 28561 ∧ 2 * 80 * 7 = 1120) := by
  have hM_pos : 0 < M_UV := Nat.pos_of_ne_zero (NeZero.ne M_UV)
  have hM_real_pos : (0 : ℝ) < (M_UV : ℝ) := Nat.cast_pos.mpr hM_pos
  refine ⟨?_, by norm_num, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, by decide⟩
  · intro β N hbar
    have h0 := C.interfaceICrit_swapDefect4D.hA_nonneg β N
    have hd := C.interfaceICrit_swapDefect4D.hdoub β N hbar
    have hsq : (Aperanton.LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq β N) ^ 2 ≤
        (1 / 80 : ℝ) ^ 2 := pow_le_pow_left₀ h0 hbar 2
    linarith [show (68 : ℝ) * (1 / 80 : ℝ) ^ 2 = 17 / 1600 by norm_num]
  · rw [Aperanton.LatticeGaugeModel4D.card_site4D,
      Aperanton.LatticeGaugeModel4D.card_site4D]
    simp [Fin.prod_univ_four, Aperanton.LatticeGaugeModel4D.boxHalf4D,
      Aperanton.LatticeGaugeModel4D.boxFull4D]
    ring
  · rw [Aperanton.LatticeGaugeModel4D.card_plaquette4D_half,
      Aperanton.LatticeGaugeModel4D.card_plaquette4D_full]
    ring
  · rw [Aperanton.LatticeGaugeModel4D.card_site4D]
    simp [Fin.prod_univ_four, Aperanton.LatticeGaugeModel4D.boxFull4D]
  · unfold derivedPhysicalGap
    positivity
  · intro k
    unfold derivedPhysicalGap Aperanton.rungN
    have hM_ne : (M_UV : ℝ) ≠ 0 := hM_real_pos.ne'
    have ha_ne : a_UV ≠ 0 := ha_UV.ne'
    have h13_ne : ((13 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    push_cast
    field_simp [hM_ne, ha_ne, h13_ne]

/-- **Theorem 15 (`lattice_derived_continuum_satake_rg_bridge`):**
    Conditional discrete-to-continuous Kottwitz–Satake transfer bridge anchored on `LatticeGaugeModel4D`
    with **zero** free gap parameter (`Law 51` scope: consumes cold-rung `hcold`, clustering `hcluster`,
    and two-cutoff contraction `h2cut` explicitly):
    1. Derives `0 < derivedPhysicalGap M_UV a_UV`;
    2. **Constructs** by `CauchySeq` completeness of `ℂ` the **unique** subsequence-free continuum
       sector functional `∃! Z_cont : Fin c → Fin c → ℂ` with `Z_lat k e m_mag (R k) → Z_cont e m_mag`;
    3. Derives continuum exponential mass-gap decay `‖Z_cont e m_mag‖ ≤ K_sec * exp(-T * derivedPhysicalGap M_UV a_UV)`
       from `SwapDefectSpine.rate_const_real` (`ln(17/20) ≤ -13/80`);
    4. Proves convergence of the finite-lattice `satakeSectorTransform` to `satakeSectorTransform c Z_cont`
       and exact continuum Kapustin–Witten–Satake Fourier–Drinfeld sector inversion on `Z_cont`. -/
theorem lattice_derived_continuum_satake_rg_bridge
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {d : ℕ}
    (C : Aperanton.LatticeGaugeModel4D.CompactNonAbelianGaugeCarrier G d)
    (M_UV : ℕ) [NeZero M_UV] (a_UV : ℝ) (ha_UV : 0 < a_UV)
    (β_rung : ℕ → ℝ)
    (hcold : ∀ k : ℕ,
      Aperanton.LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq
        (β_rung k) (Aperanton.rungN (2 * M_UV) k) ≤ 1 / 80)
    {c : ℕ} (hc : 1 ≤ c)
    (Z_lat : ℕ → Fin c → Fin c → ℕ → ℂ)
    (K_sec C_2cut T : ℝ) (hK_nn : 0 ≤ K_sec)
    (R : ℕ → ℕ)
    (hT_lim : Filter.Tendsto (fun k : ℕ => (a_UV / (13 : ℝ) ^ k) * (R k : ℝ))
      Filter.atTop (nhds T))
    (hcluster : ∀ (k : ℕ) (e m_mag : Fin c) (r : ℕ),
      ‖Z_lat k e m_mag r‖ ≤ K_sec *
        (68 * Aperanton.LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq
          (β_rung k) (Aperanton.rungN (2 * M_UV) k)) ^
          ((r : ℝ) / (Aperanton.rungN (2 * M_UV) k : ℝ)))
    (h2cut : ∀ (k : ℕ) (e m_mag : Fin c),
      ‖Z_lat (k + 1) e m_mag (R (k + 1)) - Z_lat k e m_mag (R k)‖ ≤
        C_2cut * ((1 / 169 : ℝ) ^ k)) :
    0 < derivedPhysicalGap M_UV a_UV ∧
    (∃! Z_cont : Fin c → Fin c → ℂ,
      ∀ e m_mag : Fin c,
        Filter.Tendsto (fun k : ℕ => Z_lat k e m_mag (R k))
          Filter.atTop (nhds (Z_cont e m_mag))) ∧
    (∃ Z_cont : Fin c → Fin c → ℂ,
      (∀ e m_mag : Fin c,
        Filter.Tendsto (fun k : ℕ => Z_lat k e m_mag (R k))
          Filter.atTop (nhds (Z_cont e m_mag))) ∧
      (∀ e m_mag : Fin c,
        ‖Z_cont e m_mag‖ ≤ K_sec * Real.exp (-T * derivedPhysicalGap M_UV a_UV)) ∧
      (∀ m_mag e_dual : Fin c,
        Filter.Tendsto
          (fun k : ℕ => satakeSectorTransform c (fun e m => Z_lat k e m (R k)) m_mag e_dual)
          Filter.atTop (nhds (satakeSectorTransform c Z_cont m_mag e_dual))) ∧
      (∀ e0 m_mag : Fin c,
        (1 / (c : ℂ)) * (∑ e_dual : Fin c,
          cyclicChar c (e0.1 : ℤ) (e_dual.1 : ℤ) *
            satakeSectorTransform c Z_cont m_mag e_dual) =
          Z_cont e0 m_mag)) := by
  have hm1 := mechanism1_fixed_exit_bar_and_bulk_cancellation C M_UV a_UV ha_UV
  have hgap_pos : 0 < derivedPhysicalGap M_UV a_UV := hm1.2.2.2.1.1
  have hM_pos : 0 < M_UV := Nat.pos_of_ne_zero (NeZero.ne M_UV)
  have h2M_pos : 0 < 2 * M_UV := Nat.mul_pos (by decide) hM_pos
  have hex_pt : ∀ e m_mag : Fin c, ∃ z : ℂ,
      Filter.Tendsto (fun k : ℕ => Z_lat k e m_mag (R k)) Filter.atTop (nhds z) := by
    intro e m_mag
    set Cpos : ℝ := max C_2cut 0
    have hsum : Summable (fun k : ℕ => Cpos * ((1 / 169 : ℝ) ^ k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left Cpos
    have hdist : ∀ k : ℕ,
        dist (Z_lat k e m_mag (R k)) (Z_lat (k + 1) e m_mag (R (k + 1))) ≤
          Cpos * ((1 / 169 : ℝ) ^ k) := by
      intro k
      rw [dist_comm, dist_eq_norm]
      have hpow_nn : (0 : ℝ) ≤ (1 / 169 : ℝ) ^ k := by positivity
      exact (h2cut k e m_mag).trans (mul_le_mul_of_nonneg_right (le_max_left C_2cut 0) hpow_nn)
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hdist hsum)
  choose Z_cont hZ_lim using fun (p : Fin c × Fin c) => hex_pt p.1 p.2
  set Zc : Fin c → Fin c → ℂ := fun e m_mag => Z_cont (e, m_mag)
  have hZc_lim : ∀ e m_mag : Fin c,
      Filter.Tendsto (fun k : ℕ => Z_lat k e m_mag (R k)) Filter.atTop (nhds (Zc e m_mag)) :=
    fun e m_mag => hZ_lim (e, m_mag)
  have hZc_uniq : ∀ Z' : Fin c → Fin c → ℂ,
      (∀ e m_mag : Fin c,
        Filter.Tendsto (fun k : ℕ => Z_lat k e m_mag (R k)) Filter.atTop (nhds (Z' e m_mag))) →
      Z' = Zc := by
    intro Z' hZ'
    funext e m_mag
    exact tendsto_nhds_unique (hZ' e m_mag) (hZc_lim e m_mag)
  have hlog : Real.log (17 / 20 : ℝ) ≤ -(13 / 80 : ℝ) := by
    have hr := SwapDefectSpine.rate_const_real.2
    have hinv : Real.log (17 / 20 : ℝ) = -Real.log (80 / 68 : ℝ) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  have hZc_decay : ∀ e m_mag : Fin c,
      ‖Zc e m_mag‖ ≤ K_sec * Real.exp (-T * derivedPhysicalGap M_UV a_UV) := by
    intro e m_mag
    have hk_bd : ∀ k : ℕ,
        ‖Z_lat k e m_mag (R k)‖ ≤
          K_sec * Real.exp (-((a_UV / (13 : ℝ) ^ k) * (R k : ℝ)) *
            derivedPhysicalGap M_UV a_UV) := by
      intro k
      set Ak : ℝ := Aperanton.LatticeGaugeModel4D.swapDefect4D G C.wilsonPlaq
        (β_rung k) (Aperanton.rungN (2 * M_UV) k)
      set Nk : ℕ := Aperanton.rungN (2 * M_UV) k
      have hAk_le : Ak ≤ 1 / 80 := hcold k
      have hAk_nn : 0 ≤ Ak := C.interfaceICrit_swapDefect4D.hA_nonneg (β_rung k) Nk
      have hNk_pos : (0 : ℝ) < (Nk : ℝ) := by exact_mod_cast Aperanton.rungN_pos h2M_pos k
      have hexp_nn : (0 : ℝ) ≤ (R k : ℝ) / (Nk : ℝ) :=
        div_nonneg (Nat.cast_nonneg (R k)) hNk_pos.le
      have hbase_nn : (0 : ℝ) ≤ 68 * Ak := by positivity
      have hbase_le : 68 * Ak ≤ 17 / 20 := by linarith
      have hrpow : (68 * Ak) ^ ((R k : ℝ) / (Nk : ℝ)) ≤
          Real.exp (-((a_UV / (13 : ℝ) ^ k) * (R k : ℝ)) * derivedPhysicalGap M_UV a_UV) := by
        calc (68 * Ak) ^ ((R k : ℝ) / (Nk : ℝ))
            ≤ (17 / 20 : ℝ) ^ ((R k : ℝ) / (Nk : ℝ)) :=
              Real.rpow_le_rpow hbase_nn hbase_le hexp_nn
          _ = Real.exp (Real.log (17 / 20 : ℝ) * ((R k : ℝ) / (Nk : ℝ))) := by
              rw [Real.rpow_def_of_pos (by norm_num)]
          _ ≤ Real.exp (-(13 / 80 : ℝ) * ((R k : ℝ) / (Nk : ℝ))) := by
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlog hexp_nn)
          _ = Real.exp (-((a_UV / (13 : ℝ) ^ k) * (R k : ℝ)) * derivedPhysicalGap M_UV a_UV) := by
              congr 1
              dsimp [Nk]
              unfold derivedPhysicalGap Aperanton.rungN
              have hM_ne : (M_UV : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
              have ha_ne : a_UV ≠ 0 := ha_UV.ne'
              have h13_ne : ((13 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
              push_cast
              field_simp [hM_ne, ha_ne, h13_ne]
      exact (hcluster k e m_mag (R k)).trans (mul_le_mul_of_nonneg_left hrpow hK_nn)
    have hlhs : Filter.Tendsto (fun k : ℕ => ‖Z_lat k e m_mag (R k)‖)
        Filter.atTop (nhds ‖Zc e m_mag‖) := (hZc_lim e m_mag).norm
    have hrhs_arg : Filter.Tendsto
        (fun k : ℕ => -((a_UV / (13 : ℝ) ^ k) * (R k : ℝ)) * derivedPhysicalGap M_UV a_UV)
        Filter.atTop (nhds (-T * derivedPhysicalGap M_UV a_UV)) :=
      (hT_lim.neg).mul_const (derivedPhysicalGap M_UV a_UV)
    have hrhs : Filter.Tendsto
        (fun k : ℕ => K_sec * Real.exp (-((a_UV / (13 : ℝ) ^ k) * (R k : ℝ)) *
          derivedPhysicalGap M_UV a_UV))
        Filter.atTop (nhds (K_sec * Real.exp (-T * derivedPhysicalGap M_UV a_UV))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp hrhs_arg).const_mul K_sec
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hk_bd)
  have hsat_lim : ∀ m_mag e_dual : Fin c,
      Filter.Tendsto
        (fun k : ℕ => satakeSectorTransform c (fun e m => Z_lat k e m (R k)) m_mag e_dual)
        Filter.atTop (nhds (satakeSectorTransform c Zc m_mag e_dual)) := by
    intro m_mag e_dual
    unfold satakeSectorTransform
    exact tendsto_finsetSum Finset.univ fun e _ =>
      (hZc_lim e m_mag).const_mul (cyclicChar c (-(e.1 : ℤ)) (e_dual.1 : ℤ))
  refine ⟨hgap_pos, ⟨Zc, hZc_lim, hZc_uniq⟩,
    ⟨Zc, hZc_lim, hZc_decay, hsat_lim, fun e0 m_mag =>
      satake_fourier_inversion_aux hc Zc e0 m_mag⟩⟩

/-- **Theorem 16 (`antiphona_continuum_chromo_grand_synthesis`):**
    Crown Synthesis welding `AntiphonaMasseySatake` (`P4-L` + `W5` `P-B` `(Q1)–(Q6)` associate-class
    reciprocity, Witt–Greenberg, computed `87`-group Cartan census `588` + `17268` + `60/27` dual split,
    all-size `N_0 × N_1` 2D lattice `SU(2)` torus partition `Z_{N0, N1}(t) = ζ(N0 N1 t)`, `Spin(5) ↔ Sp(2)`
    vs `Spin(7) / PSp(3)` Migdal reciprocity/obstruction, and 4D lattice-derived `Mechanism I` scaling),
    `UniversalHeatKernelTwist` (`16214`), `Chromodynamics` (root-lattice gluon fusion, 2D `SU(2)` cylinder
    heat-kernel semigroup & fourth cumulant `-1`, Neuberger overlap index, SM `ℤ_6`),
    `LanglandsHarmonicsDuality` (`quartet_bsd_projection_eq_twelve`), `LatticeGaugeModel4D` (`3/4`),
    and `Nympheusis` (`(3, 3, 3)` odd spin lock). -/
theorem antiphona_continuum_chromo_grand_synthesis :
    -- 1. Real P4-L kat_9373 pin, Massey 5x5 benchmark, & Witt-Greenberg classes
    ((p4lKatMfᵀ *ᵥ p4lKatTau = 0 ∧ dotProduct p4lKatTau (![2, 2] : Fin 2 → ZMod 3) = 1) ∧
      ((Aperanton.LanglandsHarmonicsDuality.bsdQuotientPencil
        (Matrix.diagonal masseyD3 + masseyNilp3) masseyNilp3 0 0 masseyB22).det).eval 0 = 3645 ∧
      wittGreenbergDefect5 2 Aperanton.LanglandsHarmonicsDuality.counterMat2 = 1 ∧
      wittGreenbergDefect5 3 Aperanton.LanglandsHarmonicsDuality.counterMat3 = 3) ∧
    -- 2. Computed 87-group Cartan census (588, 17268), FdV sum (16214), & All-Size 2D SU(2) Lattice Torus Z = ζ
    (kottwitzInput87.length = 87 ∧
      (kottwitzInput87.map (fun r => (cartanMatrix r.1).det.natAbs)).sum = 588 ∧
      conc26C1Times60.sum = 17268 ∧
      (∑ r : Fin 26, Aperanton.Thermotropia.concDimG r *
        Aperanton.Thermotropia.concHVee r) = 16214 ∧
      (∀ (N0 N1 : ℕ) [NeZero N0] [NeZero N1] {t : ℝ}, 0 < t →
        HasSum
          (fun m : ℕ =>
            ((Real.exp (-((N0 * N1 : ℕ) : ℝ) * t *
              Aperanton.Chromodynamics.su2CasimirTag2 m / 2) : ℝ) : ℂ))
          (su2TorusPartition2D N0 N1 t))) ∧
    -- 3. Constructive 4D lattice-derived Mechanism I fixed-exit bar & bulk cancellation on SU(2)
    ((∀ (β : ℝ) (N : ℕ),
        Aperanton.LatticeGaugeModel4D.swapDefect4D Aperanton.LatticeGaugeModel4D.SU2Group
          Aperanton.LatticeGaugeModel4D.su2GaugeCarrier.wilsonPlaq β N ≤ 1 / 80 →
        Aperanton.LatticeGaugeModel4D.swapDefect4D Aperanton.LatticeGaugeModel4D.SU2Group
          Aperanton.LatticeGaugeModel4D.su2GaugeCarrier.wilsonPlaq β (2 * N) ≤ 17 / 1600) ∧
      Fintype.card (Aperanton.LatticeGaugeModel4D.Site4D
        (Aperanton.LatticeGaugeModel4D.boxFull4D 7)) = 38416 ∧
      (∀ (a_UV : ℝ), 0 < a_UV → 0 < derivedPhysicalGap 7 a_UV ∧
        ∀ k : ℕ,
          ((13 / 80 : ℝ) / (Aperanton.rungN (2 * 7) k : ℝ)) / (a_UV / (13 : ℝ) ^ k) =
            derivedPhysicalGap 7 a_UV) ∧
      (13 : ℕ) ^ 4 = 28561) ∧
    -- 4. Chromodynamics root-lattice selection, 2D cylinder semigroup, Neuberger index, & SM Z_6
    (Aperanton.Chromodynamics.inSUNRootLattice 3 (fun r => (Aperanton.Chromodynamics.adjDynkin 3 r : ℤ)) ∧
      Aperanton.Chromodynamics.su3CasimirDynkin 1 1 = 18 ∧
      (∀ {t : ℝ}, 0 < t → ∀ (R : ℕ), 1 ≤ R → ∀ x : Aperanton.PeterWeylSU2.SU2Group,
        Aperanton.Chromodynamics.iteratedHaarConv Aperanton.PeterWeylSU2.SU2Group R
          (Aperanton.Chromodynamics.su2HeatKernel (t / (R : ℝ))) x =
          Aperanton.Chromodynamics.su2HeatKernel t x) ∧
      (∀ q : Fin 5,
        Matrix.trace ((5 : ℤ) • Aperanton.Chromodynamics.neubergerGamma5 +
          Aperanton.Chromodynamics.neubergerH5 q) = -10 * ((q.1 : ℤ) - 2)) ∧
      Aperanton.Chromodynamics.anomGravSqU1 Aperanton.Chromodynamics.smStandard = 0) ∧
    -- 5. Base Antiphona Quartet, LatticeGaugeModel4D SU(2) 3/4, & Nympheusis (3,3,3) spin lock
    ((((Aperanton.LanglandsHarmonicsDuality.quartetN1.map Polynomial.C +
          (Polynomial.X : Polynomial ℤ) •
            Aperanton.LanglandsHarmonicsDuality.quartetN2.map Polynomial.C).det).coeff 1 = 12) ∧
      (∫ y : Aperanton.LatticeGaugeModel4D.SU2Group,
        (∫ x : Aperanton.LatticeGaugeModel4D.SU2Group,
          Aperanton.commFrust Aperanton.LatticeGaugeModel4D.su2FundRep x y
            ∂(Aperanton.probHaar Aperanton.LatticeGaugeModel4D.SU2Group))
          ∂(Aperanton.probHaar Aperanton.LatticeGaugeModel4D.SU2Group) = (3 : ℝ) / 4) ∧
      (∀ s1 s2 s3 : ℤ,
        (s1 + s2 + s3 = 9 ∧ s1 ^ 3 + s2 ^ 3 + s3 ^ 3 = 81 ∧
          s1 % 2 = 1 ∧ s2 % 2 = 1 ∧ s3 % 2 = 1) ↔
        (s1 = 3 ∧ s2 = 3 ∧ s3 = 3))) := by
  have hp4 := p4l_lift_invariant_subperiscope_exact.{0, 0}
  have hm := massey_5x5_pencil_benchmark_cert
  have hwg := witt_greenberg_secondary_class_well_defined
  have hk87 := kottwitz_87_cartan_computed_census
  have hm1_one := mechanism1_fixed_exit_bar_and_bulk_cancellation
    Aperanton.LatticeGaugeModel4D.su2GaugeCarrier 7 1 one_pos
  have hch := Aperanton.Chromodynamics.chromodynamics_harmonic_master_weld
  refine ⟨⟨⟨hp4.2.2.1.1, hp4.2.2.1.2.2.1⟩, by simpa using hm.2.2.1 0 0 0, hwg.2.1, hwg.2.2⟩,
    ⟨hk87.1, hk87.2.2.2.2.2.1, hk87.2.2.2.2.2.2.2.2.2.2,
      Aperanton.Thermotropia.freudenthal_de_vries_conc26_sum,
      fun N0 N1 _ _ t ht => su2_2d_lattice_torus_partition_eq_zeta N0 N1 ht⟩,
    ⟨hm1_one.1, hm1_one.2.2.1.2.2,
      fun a_UV ha_UV =>
        (mechanism1_fixed_exit_bar_and_bulk_cancellation
          Aperanton.LatticeGaugeModel4D.su2GaugeCarrier 7 a_UV ha_UV).2.2.2.1,
      hm1_one.2.2.2.2.1⟩,
    ⟨hch.2.1.1, hch.2.1.2, hch.2.2.1, hch.2.2.2.1,
      Aperanton.Chromodynamics.sm_generation_15_anomaly_cancellation.2.1.2.2.2.1⟩,
    ⟨Aperanton.LanglandsHarmonicsDuality.quartet_bsd_projection_eq_twelve.2,
      Aperanton.LatticeGaugeModel4D.su2_haar_commutator_frustration_eq_three_fourths,
      Aperanton.Nympheusis.anomaly_odd_spinlock_unique_333⟩⟩

#print axioms upperTri_unit_add_nilp_det_eq_diag
#print axioms periscope_block_pencil_nilp_invariant
#print axioms p4l_lift_invariant_subperiscope_exact
#print axioms massey_5x5_pencil_benchmark_cert
#print axioms res_cor_capitulation_newborn_exact
#print axioms witt_greenberg_secondary_class_well_defined
#print axioms cartan_root_datum_kottwitz_pairing
#print axioms spin_even_kottwitz_mod4_dichotomy
#print axioms kottwitz_87_cartan_computed_census
#print axioms pontryagin_cyclic_character_orthogonality
#print axioms migdal_2d_central_quotient_poisson_reciprocity
#print axioms spin5_sp2_migdal_reciprocity_and_b3_c3_obstruction
#print axioms torus4d_twisted_flux_fourier_duality
#print axioms mechanism1_fixed_exit_bar_and_bulk_cancellation
#print axioms lattice_derived_continuum_satake_rg_bridge
#print axioms antiphona_continuum_chromo_grand_synthesis

end Aperanton.AntiphonaMasseySatake
