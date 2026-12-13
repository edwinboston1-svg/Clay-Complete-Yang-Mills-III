/-
  Aperanton/PeterWeylCompletenessSU2.lean — ΘΕΡΜΟΤΡΟΠΙΑ (`thermotropia` / `thtr_`), Pillar IV:
    Zero-Sorry Lean 4 (v4.35.0) Mechanization of:
      1. True Subspace Schur's Lemmas I & II over `ℂ` and the Two-Way Equivalence
         `isSubspaceIrreducible_iff_isSchurIrreducible` (`IsSubspaceIrreducible R ↔ 0 < d ∧ R.IsSchurIrreducible`);
      2. Matrix-Coefficient *-Subalgebra Closure (`1`, Kronecker `*`, conjugate `star` inside the
         `ℂ`-linear span), Uniform Stone–Weierstrass Density in `C(G, ℂ)` (`peter_weyl_uniform_dense`),
         and Orthogonal Hilbert–Schmidt / `L²(G, probHaar G)` Completeness (`peter_weyl_L2_orthogonal_eq_zero`);
      3. Concrete Compact Lie Group `SU2Group`, Maximal-Torus Conjugacy (`su2_exists_conj_diag`),
         All Irreducible Unitary Spin-`m/2` Representations `su2SpinRep (m : ℕ) : ContUnitaryRep SU2Group (m + 1)`
         (`su2SpinRep_isSubspaceIrreducible`), Rescaled Chebyshev Trace Identity (`su2SpinRep_char_eq_chebyshev`),
         Point Separation (`su2Group_unitaryRepsSeparatePoints`), and Weyl's Class-Angle Integration
         Theorem (`su2_probHaar_class_integral_eq_weyl`).

  Serves: `DOCS/III-THERMOTROPIA-THE-HEAT-KERNEL-UNIVERSALITY-AND-TWIST-ISOLATION-PREREGISTRATION.md`,
          `STDLIB/build/aperanton/plan24/step22_r25_w123_second_desk_reading.md` (`8e6acbd2e`),
          `STDLIB/scripts/thermotropia_gate.sh`.
  Imports `Aperanton.CompactHaarPeterWeyl` with ZERO edits to any Wave 1–3 module.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Mathlib
import Aperanton.CompactHaarPeterWeyl

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.PeterWeylSU2

open Aperanton Filter Set Topology MeasureTheory Matrix intervalIntegral ComplexConjugate
open Polynomial BigOperators
open scoped ENNReal ComplexInnerProductSpace

noncomputable section

/-! ## Section 1. True Subspace Schur's Lemmas I & II and Two-Way Schur Equivalence -/

section SubspaceSchur

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A `ℂ`-linear subspace `W ≤ (Fin d → ℂ)` is `G`-invariant under `R` if every `R.ρ g` maps `W` into `W`. -/
def IsInvariantSubspace {d : ℕ} (R : ContUnitaryRep G d) (W : Submodule ℂ (Fin d → ℂ)) : Prop :=
  ∀ (g : G), ∀ v ∈ W, R.ρ g *ᵥ v ∈ W

/-- Standard invariant-subspace irreducibility: `0 < d` and the only `G`-invariant `ℂ`-subspaces are `⊥` and `⊤`. -/
def IsSubspaceIrreducible {d : ℕ} (R : ContUnitaryRep G d) : Prop :=
  0 < d ∧ ∀ W : Submodule ℂ (Fin d → ℂ), IsInvariantSubspace R W → W = ⊥ ∨ W = ⊤

/-- `G`-equivariant linear isomorphism between two unitary representations. -/
def IsEquivRep {d₁ d₂ : ℕ} (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂) : Prop :=
  ∃ e : (Fin d₂ → ℂ) ≃ₗ[ℂ] (Fin d₁ → ℂ), ∀ (g : G) (v : Fin d₂ → ℂ),
    e (S.ρ g *ᵥ v) = R.ρ g *ᵥ e v

lemma ker_intertwiner_invariant {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (hM : ∀ g : G, R.ρ g * M = M * S.ρ g) :
    IsInvariantSubspace S (LinearMap.ker (Matrix.toLin' M)) := by
  intro g v hv
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
  calc M *ᵥ (S.ρ g *ᵥ v)
      = (M * S.ρ g) *ᵥ v := Matrix.mulVec_mulVec v M (S.ρ g)
    _ = (R.ρ g * M) *ᵥ v := by rw [← hM g]
    _ = R.ρ g *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v (R.ρ g) M).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

lemma range_intertwiner_invariant {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (hM : ∀ g : G, R.ρ g * M = M * S.ρ g) :
    IsInvariantSubspace R (LinearMap.range (Matrix.toLin' M)) := by
  intro g w hw
  rcases LinearMap.mem_range.mp hw with ⟨v, rfl⟩
  rw [LinearMap.mem_range]
  refine ⟨S.ρ g *ᵥ v, ?_⟩
  simp only [Matrix.toLin'_apply]
  calc M *ᵥ (S.ρ g *ᵥ v)
      = (M * S.ρ g) *ᵥ v := Matrix.mulVec_mulVec v M (S.ρ g)
    _ = (R.ρ g * M) *ᵥ v := by rw [← hM g]
    _ = R.ρ g *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v (R.ρ g) M).symm

/-- **Schur's First Lemma (`schur_intertwiner_zero`, `W = 0`):**
    Any intertwining matrix between non-isomorphic subspace-irreducible representations vanishes. -/
theorem schur_intertwiner_zero {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (hR : IsSubspaceIrreducible R) (hS : IsSubspaceIrreducible S)
    (hnequiv : ¬ IsEquivRep R S)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (hM : ∀ g : G, R.ρ g * M = M * S.ρ g) :
    M = 0 := by
  by_contra hM_ne
  have hlin_ne : Matrix.toLin' M ≠ 0 := fun h0 ↦
    hM_ne (Matrix.toLin'.injective (by simpa using h0))
  have hker_bot : LinearMap.ker (Matrix.toLin' M) = ⊥ :=
    (hS.2 _ (ker_intertwiner_invariant R S M hM)).resolve_right fun htop ↦
      hlin_ne (LinearMap.ker_eq_top.mp htop)
  have hran_top : LinearMap.range (Matrix.toLin' M) = ⊤ :=
    (hR.2 _ (range_intertwiner_invariant R S M hM)).resolve_left fun hbot ↦
      hlin_ne (LinearMap.range_eq_bot.mp hbot)
  apply hnequiv
  refine ⟨LinearEquiv.ofBijective (Matrix.toLin' M)
    ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hran_top⟩, fun g v ↦ ?_⟩
  change M *ᵥ (S.ρ g *ᵥ v) = R.ρ g *ᵥ (M *ᵥ v)
  calc M *ᵥ (S.ρ g *ᵥ v)
      = (M * S.ρ g) *ᵥ v := Matrix.mulVec_mulVec v M (S.ρ g)
    _ = (R.ρ g * M) *ᵥ v := by rw [← hM g]
    _ = R.ρ g *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v (R.ρ g) M).symm

/-- Representations of distinct finite dimensions cannot be `G`-equivariantly isomorphic. -/
lemma not_isEquivRep_of_ne_dim {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂) (hne : d₁ ≠ d₂) :
    ¬ IsEquivRep R S := by
  rintro ⟨e, _⟩
  have hrank := LinearEquiv.finrank_eq e
  simp only [Module.finrank_fin_fun] at hrank
  exact hne hrank.symm

/-- Unitary adjointness on `EuclideanSpace ℂ (Fin d)` for any matrix `A : Matrix (Fin d) (Fin d) ℂ`. -/
lemma eucl_inner_mulVec_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (x y : Fin d → ℂ) :
    ⟪(WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm (A *ᵥ x),
      (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm y⟫ =
      ⟪(WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm x,
        (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm (Aᴴ *ᵥ y)⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  change (∑ i : Fin d, y i * star ((A *ᵥ x) i)) = ∑ j : Fin d, (Aᴴ *ᵥ y) j * star (x j)
  simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Matrix.conjTranspose_apply]
  calc (∑ i : Fin d, y i * ∑ j : Fin d, star (x j) * star (A i j))
      = ∑ i : Fin d, ∑ j : Fin d, y i * (star (x j) * star (A i j)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ j : Fin d, ∑ i : Fin d, (star (A i j) * y i) * star (x j) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Fin d, (∑ i : Fin d, star (A i j) * y i) * star (x j) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm

/-- **Two-Way Schur Equivalence over `ℂ` (`isSubspaceIrreducible_iff_isSchurIrreducible`, `W = 0`):**
    For a continuous finite-dimensional unitary representation `R : G → U(d)`, subspace irreducibility
    (`IsSubspaceIrreducible R`) is equivalent to `0 < d ∧ R.IsSchurIrreducible`. -/
theorem isSubspaceIrreducible_iff_isSchurIrreducible {d : ℕ} (R : ContUnitaryRep G d) :
    IsSubspaceIrreducible R ↔ 0 < d ∧ R.IsSchurIrreducible := by
  constructor
  · rintro ⟨hd, hsub⟩
    refine ⟨hd, fun M hM ↦ ?_⟩
    have : NeZero d := ⟨hd.ne'⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv₀_mem
    set W : Submodule ℂ (Fin d → ℂ) := LinearMap.ker (Matrix.toLin' (M - c • 1))
    have hv₀_W : v₀ ∈ W := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hv₀_mem, sub_self]
    have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ hv₀_ne (by rwa [hbot, Submodule.mem_bot] at hv₀_W)
    have hW_inv : IsInvariantSubspace R W := by
      refine ker_intertwiner_invariant R R (M - c • 1) fun g ↦ ?_
      rw [Matrix.mul_sub, Matrix.sub_mul, hM g, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    have hW_top : W = ⊤ := (hsub W hW_inv).resolve_left hW_ne_bot
    have hzero_mat : M - c • 1 = 0 :=
      Matrix.toLin'.injective (by simpa using LinearMap.ker_eq_top.mp hW_top)
    exact ⟨c, sub_eq_zero.mp hzero_mat⟩
  · rintro ⟨hd, hschur⟩
    refine ⟨hd, fun W hW ↦ ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      set e : (Fin d → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d) :=
        (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).symm
      set K : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := W.map e.toLinearMap
      have : FiniteDimensional ℂ K := inferInstance
      have : CompleteSpace K := FiniteDimensional.complete ℂ K
      set L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
        e.symm.toLinearMap.comp (K.starProjection.toLinearMap.comp e.toLinearMap)
      have hL_mem : ∀ u : Fin d → ℂ, L u ∈ W := by
        intro u
        have hm : K.starProjection (e u) ∈ K := K.starProjection_apply_mem (e u)
        rcases Submodule.mem_map.mp hm with ⟨w, hwW, hwe⟩
        have hwe' : e w = K.starProjection (e u) := hwe
        have heq : L u = w := by
          change e.symm (K.starProjection (e u)) = w
          rw [← hwe', LinearEquiv.symm_apply_apply]
        rwa [heq]
      have hL_id_on_W : ∀ w ∈ W, L w = w := by
        intro w hw
        have hew : e w ∈ K := Submodule.mem_map_of_mem hw
        have hproj : K.starProjection (e w) = e w :=
          K.eq_starProjection_of_mem_of_inner_eq_zero hew fun _ _ ↦ by simp
        change e.symm (K.starProjection (e w)) = w
        rw [hproj, LinearEquiv.symm_apply_apply]
      have hL_comm : ∀ (g : G) (u : Fin d → ℂ), L (R.ρ g *ᵥ u) = R.ρ g *ᵥ L u := by
        intro g u
        have hmem_rhs : e (R.ρ g *ᵥ L u) ∈ K :=
          Submodule.mem_map_of_mem (hW g (L u) (hL_mem u))
        have hproj : K.starProjection (e (R.ρ g *ᵥ u)) = e (R.ρ g *ᵥ L u) := by
          refine K.eq_starProjection_of_mem_of_inner_eq_zero hmem_rhs fun z hz ↦ ?_
          rcases Submodule.mem_map.mp hz with ⟨w, hwW, hzw⟩
          have hzw' : e w = z := hzw
          have hsub_vec : e (R.ρ g *ᵥ u) - e (R.ρ g *ᵥ L u) = e (R.ρ g *ᵥ (u - L u)) := by
            rw [← map_sub, Matrix.mulVec_sub]
          have heucl : ⟪e (R.ρ g *ᵥ (u - L u)), e w⟫ = ⟪e (u - L u), e ((R.ρ g)ᴴ *ᵥ w)⟫ :=
            eucl_inner_mulVec_eq (R.ρ g) (u - L u) w
          rw [← hzw', hsub_vec, heucl]
          have hinv_mem : e ((R.ρ g)ᴴ *ᵥ w) ∈ K := by
            rw [← R.ρ_inv g]
            exact Submodule.mem_map_of_mem (hW g⁻¹ w hwW)
          have heL : e (u - L u) = e u - K.starProjection (e u) := by
            rw [map_sub]
            change e u - e (e.symm (K.starProjection (e u))) = e u - K.starProjection (e u)
            rw [LinearEquiv.apply_symm_apply]
          rw [heL]
          exact K.starProjection_inner_eq_zero (e u) _ hinv_mem
        change e.symm (K.starProjection (e (R.ρ g *ᵥ u))) = R.ρ g *ᵥ L u
        rw [hproj, LinearEquiv.symm_apply_apply]
      set P : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix' L
      have hP_inter : ∀ g : G, R.ρ g * P = P * R.ρ g := by
        intro g
        apply Matrix.toLin'.injective
        apply LinearMap.ext
        intro u
        have hPv : ∀ v : Fin d → ℂ, P *ᵥ v = L v := fun v ↦ by simp [P]
        simp only [Matrix.toLin'_apply]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv u, hPv (R.ρ g *ᵥ u), hL_comm g u]
      obtain ⟨c, hc⟩ := hschur P hP_inter
      obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hcw₀ : c • w₀ = w₀ := by
        have h1 : P *ᵥ w₀ = L w₀ := by simp [P]
        rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec, hL_id_on_W w₀ hw₀_mem] at h1
        exact h1
      have hc1 : c = 1 := by
        have hsub0 : (c - 1) • w₀ = 0 := by rw [sub_smul, one_smul, hcw₀, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hw₀_ne)
      rw [eq_top_iff]
      intro u _
      have hu_eq : L u = u := by
        have h1 : L u = P *ᵥ u := by simp [P]
        rw [h1, hc, hc1, one_smul, Matrix.one_mulVec]
      rw [← hu_eq]
      exact hL_mem u

end SubspaceSchur

/-! ## Section 2. Matrix-Coefficient *-Subalgebra, Stone–Weierstrass Density, & `L²(G)` Completeness -/

section PeterWeylGeneral

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Trivial 1-dimensional continuous unitary representation. -/
def trivialUnitaryRep (G : Type*) [Group G] [TopologicalSpace G] : ContUnitaryRep G 1 where
  ρ _ := 1
  ρ_one := rfl
  ρ_mul _ _ := (Matrix.one_mul 1).symm
  ρ_unitary _ := by simp
  ρ_cont _ _ := continuous_const

/-- Entrywise complex-conjugate unitary representation `g ↦ conj(ρ(g))`. -/
def conjUnitaryRep {d : ℕ} (R : ContUnitaryRep G d) : ContUnitaryRep G d where
  ρ g := (R.ρ g).map star
  ρ_one := by
    ext i j
    simp [R.ρ_one, Matrix.one_apply]
  ρ_mul g h := by
    ext i j
    simp [R.ρ_mul, Matrix.mul_apply]
  ρ_unitary g := by
    have hu := R.ρ_unitary g
    ext i j
    have hij := congrArg star (congrFun (congrFun hu i) j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij
  ρ_cont i j := continuous_star.comp (R.ρ_cont i j)

/-- Kronecker / tensor-product unitary representation `R ⊗ S` of dimension `d₁ * d₂`. -/
def tensorUnitaryRep {d₁ d₂ : ℕ} (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂) :
    ContUnitaryRep G (d₁ * d₂) where
  ρ g := Matrix.of fun a b ↦
    R.ρ g (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 *
      S.ρ g (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2
  ρ_one := by
    ext a b
    simp only [Matrix.of_apply, R.ρ_one, S.ρ_one, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one]
    · simp only [hab, ↓reduceIte]
      by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 :=
          fun h2 ↦ hab (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  ρ_mul g h := by
    ext a b
    simp only [Matrix.of_apply, R.ρ_mul, S.ρ_mul, Matrix.mul_apply]
    rw [Finset.sum_mul]
    calc ∑ p₁ : Fin d₁, (R.ρ g (finProdFinEquiv.symm a).1 p₁ * R.ρ h p₁ (finProdFinEquiv.symm b).1) *
            ∑ p₂ : Fin d₂, S.ρ g (finProdFinEquiv.symm a).2 p₂ * S.ρ h p₂ (finProdFinEquiv.symm b).2
        = ∑ p : Fin d₁ × Fin d₂,
            (R.ρ g (finProdFinEquiv.symm a).1 p.1 * S.ρ g (finProdFinEquiv.symm a).2 p.2) *
              (R.ρ h p.1 (finProdFinEquiv.symm b).1 * S.ρ h p.2 (finProdFinEquiv.symm b).2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
      _ = ∑ c : Fin (d₁ * d₂),
            (R.ρ g (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm c).1 *
              S.ρ g (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm c).2) *
              (R.ρ h (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm b).1 *
                S.ρ h (finProdFinEquiv.symm c).2 (finProdFinEquiv.symm b).2) := by
          refine Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ ?_
          simp only [Equiv.symm_apply_apply]
  ρ_unitary g := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hsum :
        (∑ c : Fin (d₁ * d₂),
          R.ρ g (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm c).1 *
            S.ρ g (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm c).2 *
            star (R.ρ g (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm c).1 *
              S.ρ g (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm c).2)) =
        ((R.ρ g * (R.ρ g)ᴴ) (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1) *
          ((S.ρ g * (S.ρ g)ᴴ) (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul]
      rw [Finset.sum_mul]
      symm
      calc ∑ p₁ : Fin d₁,
            (R.ρ g (finProdFinEquiv.symm a).1 p₁ * star (R.ρ g (finProdFinEquiv.symm b).1 p₁)) *
              ∑ p₂ : Fin d₂, S.ρ g (finProdFinEquiv.symm a).2 p₂ *
                star (S.ρ g (finProdFinEquiv.symm b).2 p₂)
          = ∑ p : Fin d₁ × Fin d₂,
              R.ρ g (finProdFinEquiv.symm a).1 p.1 * S.ρ g (finProdFinEquiv.symm a).2 p.2 *
                (star (S.ρ g (finProdFinEquiv.symm b).2 p.2) *
                  star (R.ρ g (finProdFinEquiv.symm b).1 p.1)) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
        _ = _ := by
            refine Fintype.sum_equiv finProdFinEquiv _ _ fun p ↦ ?_
            simp only [Equiv.symm_apply_apply]
    rw [hsum, R.ρ_unitary g, S.ρ_unitary g]
    simp only [Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one]
    · simp only [hab, ↓reduceIte]
      by_cases h1 : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · have h2 : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 :=
          fun h2 ↦ hab (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  ρ_cont a b := by
    simp only [Matrix.of_apply]
    exact (R.ρ_cont (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1).mul
      (S.ρ_cont (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2)

/-- Continuous matrix coefficient `g ↦ ρ(g)_{ij}` bundled in `C(G, ℂ)`. -/
def matrixCoeffCMap {d : ℕ} (R : ContUnitaryRep G d) (i j : Fin d) : C(G, ℂ) :=
  ⟨fun g ↦ R.ρ g i j, R.ρ_cont i j⟩

/-- The set of all single continuous finite-dimensional unitary matrix coefficients on `G`. -/
def matrixCoeffSet (G : Type*) [Group G] [TopologicalSpace G] : Set C(G, ℂ) :=
  {f | ∃ (d : ℕ) (R : ContUnitaryRep G d) (i j : Fin d), f = matrixCoeffCMap R i j}

lemma one_mem_matrixCoeffSet : (1 : C(G, ℂ)) ∈ matrixCoeffSet G := by
  refine ⟨1, trivialUnitaryRep G, 0, 0, ?_⟩
  ext g
  rfl

lemma mul_mem_matrixCoeffSet {f₁ f₂ : C(G, ℂ)}
    (hf₁ : f₁ ∈ matrixCoeffSet G) (hf₂ : f₂ ∈ matrixCoeffSet G) :
    f₁ * f₂ ∈ matrixCoeffSet G := by
  rcases hf₁ with ⟨d₁, R₁, i₁, j₁, rfl⟩
  rcases hf₂ with ⟨d₂, R₂, i₂, j₂, rfl⟩
  refine ⟨d₁ * d₂, tensorUnitaryRep R₁ R₂, finProdFinEquiv (i₁, i₂), finProdFinEquiv (j₁, j₂), ?_⟩
  ext g
  simp only [ContinuousMap.mul_apply, matrixCoeffCMap, ContinuousMap.coe_mk,
    tensorUnitaryRep, Matrix.of_apply, Equiv.symm_apply_apply]

lemma star_mem_matrixCoeffSet {f : C(G, ℂ)} (hf : f ∈ matrixCoeffSet G) :
    star f ∈ matrixCoeffSet G := by
  rcases hf with ⟨d, R, i, j, rfl⟩
  refine ⟨d, conjUnitaryRep R, i, j, ?_⟩
  ext g
  simp [matrixCoeffCMap, conjUnitaryRep]

/-- The `ℂ`-linear span of single unitary matrix coefficients forms a `StarSubalgebra ℂ C(G, ℂ)` directly. -/
def matrixCoeffStarSubalgebra (G : Type*) [Group G] [TopologicalSpace G] :
    StarSubalgebra ℂ C(G, ℂ) where
  carrier := (Submodule.span ℂ (matrixCoeffSet G) : Set C(G, ℂ))
  add_mem' {a b} ha hb := (Submodule.span ℂ (matrixCoeffSet G)).add_mem ha hb
  one_mem' := Submodule.subset_span one_mem_matrixCoeffSet
  mul_mem' {a b} ha hb := by
    change a * b ∈ Submodule.span ℂ (matrixCoeffSet G)
    change a ∈ Submodule.span ℂ (matrixCoeffSet G) at ha
    change b ∈ Submodule.span ℂ (matrixCoeffSet G) at hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · intro y hy
        exact Submodule.subset_span (mul_mem_matrixCoeffSet hx hy)
      · simp
      · intro y₁ y₂ _ _ ih₁ ih₂
        rw [mul_add]
        exact (Submodule.span ℂ (matrixCoeffSet G)).add_mem ih₁ ih₂
      · intro c y _ ih
        rw [mul_smul_comm]
        exact (Submodule.span ℂ (matrixCoeffSet G)).smul_mem c ih
    · simp
    · intro x₁ x₂ _ _ ih₁ ih₂
      rw [add_mul]
      exact (Submodule.span ℂ (matrixCoeffSet G)).add_mem ih₁ ih₂
    · intro c x _ ih
      rw [smul_mul_assoc]
      exact (Submodule.span ℂ (matrixCoeffSet G)).smul_mem c ih
  algebraMap_mem' r := by
    change algebraMap ℂ C(G, ℂ) r ∈ Submodule.span ℂ (matrixCoeffSet G)
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Submodule.span ℂ (matrixCoeffSet G)).smul_mem r
      (Submodule.subset_span one_mem_matrixCoeffSet)
  star_mem' {a} ha := by
    change star a ∈ Submodule.span ℂ (matrixCoeffSet G)
    change a ∈ Submodule.span ℂ (matrixCoeffSet G) at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact Submodule.subset_span (star_mem_matrixCoeffSet hx)
    · simp
    · intro x₁ x₂ _ _ ih₁ ih₂
      rw [star_add]
      exact (Submodule.span ℂ (matrixCoeffSet G)).add_mem ih₁ ih₂
    · intro c x _ ih
      rw [star_smul]
      exact (Submodule.span ℂ (matrixCoeffSet G)).smul_mem (star c) ih

/-- Point-separation hypothesis for continuous finite-dimensional unitary representations of `G`. -/
def UnitaryRepsSeparatePoints (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ ⦃g₁ g₂ : G⦄, g₁ ≠ g₂ →
    ∃ (d : ℕ) (R : ContUnitaryRep G d) (i j : Fin d), R.ρ g₁ i j ≠ R.ρ g₂ i j

/-- **Peter–Weyl Uniform Stone–Weierstrass Density (`peter_weyl_uniform_dense`, `W = 0`):**
    On any compact topological group `G` whose continuous unitary representations separate points,
    the `ℂ`-linear span of matrix coefficients is uniformly dense in `C(G, ℂ)`. -/
theorem peter_weyl_uniform_dense [CompactSpace G] (hsep : UnitaryRepsSeparatePoints G) :
    (matrixCoeffStarSubalgebra G).topologicalClosure = ⊤ ∧
      ∀ (f : C(G, ℂ)) {ε : ℝ}, 0 < ε →
        ∃ p ∈ Submodule.span ℂ (matrixCoeffSet G), ‖f - p‖ < ε := by
  have hsub_sep : (matrixCoeffStarSubalgebra G).SeparatesPoints := by
    intro g₁ g₂ hne
    obtain ⟨d, R, i, j, hij⟩ := hsep hne
    have hmem : matrixCoeffCMap R i j ∈ matrixCoeffStarSubalgebra G :=
      Submodule.subset_span ⟨d, R, i, j, rfl⟩
    exact ⟨_, ⟨matrixCoeffCMap R i j, hmem, rfl⟩, hij⟩
  have htop : (matrixCoeffStarSubalgebra G).topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsub_sep
  refine ⟨htop, fun f {ε} hε ↦ ?_⟩
  have hf_mem : f ∈ closure (Submodule.span ℂ (matrixCoeffSet G) : Set C(G, ℂ)) := by
    have h1 : f ∈ (matrixCoeffStarSubalgebra G).topologicalClosure := by
      rw [htop]
      trivial
    rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at h1
    exact h1
  rcases Metric.mem_closure_iff.mp hf_mem ε hε with ⟨p, hp, hdist⟩
  exact ⟨p, hp, by simpa [dist_eq_norm] using hdist⟩

/-- **Peter–Weyl `L²(G, probHaar G)` Orthogonal Completeness (`peter_weyl_L2_orthogonal_eq_zero`, `W = 0`):**
    On any compact Hausdorff Borel topological group `G` whose continuous unitary representations
    separate points, if `f ∈ L²(G, probHaar G; ℂ)` is orthogonal to every unitary matrix coefficient
    `R.ρ(·)_{ij}`, then `f = 0` in `L²(G, probHaar G; ℂ)`. -/
theorem peter_weyl_L2_orthogonal_eq_zero [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (hsep : UnitaryRepsSeparatePoints G)
    (f : Lp ℂ 2 (probHaar G))
    (horth : ∀ (d : ℕ) (R : ContUnitaryRep G d) (i j : Fin d),
      ⟪ContinuousMap.toLp 2 (probHaar G) ℂ (matrixCoeffCMap R i j), f⟫ = 0) :
    f = 0 := by
  have : (probHaar G).Regular := by
    unfold probHaar
    infer_instance
  have : (probHaar G).WeaklyRegular := inferInstance
  -- Step 1: Orthogonality extends to `Submodule.span ℂ (matrixCoeffSet G)` by conjugate-linearity.
  have horth_span : ∀ p ∈ Submodule.span ℂ (matrixCoeffSet G),
      ⟪ContinuousMap.toLp 2 (probHaar G) ℂ p, f⟫ = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro x ⟨d, R, i, j, rfl⟩
      exact horth d R i j
    · simp
    · intro x y _ _ ihx ihy
      rw [map_add, inner_add_left, ihx, ihy, add_zero]
    · intro c x _ ihx
      rw [map_smul, inner_smul_left, ihx, mul_zero]
  -- Step 2: By uniform density `peter_weyl_uniform_dense`, orthogonality holds for all `φ ∈ C(G, ℂ)`.
  have horth_cont : ∀ φ : C(G, ℂ), ⟪ContinuousMap.toLp 2 (probHaar G) ℂ φ, f⟫ = 0 := by
    intro φ
    by_contra hne
    have hpos : 0 < ‖⟪ContinuousMap.toLp 2 (probHaar G) ℂ φ, f⟫‖ := norm_pos_iff.mpr hne
    by_cases hf0 : ‖f‖ = 0
    · apply hne
      rw [norm_eq_zero.mp hf0, inner_zero_right]
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      set ε : ℝ := ‖⟪ContinuousMap.toLp 2 (probHaar G) ℂ φ, f⟫‖ / (2 * ‖f‖)
      have hε : 0 < ε := div_pos hpos (by positivity)
      obtain ⟨p, hp, hdist⟩ := (peter_weyl_uniform_dense hsep).2 φ hε
      have heq_inner :
          ⟪ContinuousMap.toLp 2 (probHaar G) ℂ φ, f⟫ =
            ⟪ContinuousMap.toLp 2 (probHaar G) ℂ (φ - p), f⟫ := by
        rw [map_sub, inner_sub_left, horth_span p hp, sub_zero]
      have hnorm_toLp : ‖ContinuousMap.toLp 2 (probHaar G) ℂ (φ - p)‖ ≤ ‖φ - p‖ := by
        rw [Lp.norm_def]
        have hcoe :
            (ContinuousMap.toLp 2 (probHaar G) ℂ (φ - p) : G → ℂ) =ᵐ[probHaar G] (φ - p : G → ℂ) :=
          ContinuousMap.coeFn_toLp (probHaar G) (φ - p)
        have hae : ∀ᵐ g ∂(probHaar G),
            ‖(ContinuousMap.toLp 2 (probHaar G) ℂ (φ - p) : G → ℂ) g‖ ≤ ‖φ - p‖ :=
          hcoe.mono fun g hg ↦ by
            rw [hg]
            exact ContinuousMap.norm_coe_le_norm (φ - p) g
        have hbound : eLpNorm (ContinuousMap.toLp 2 (probHaar G) ℂ (φ - p)) 2 (probHaar G) ≤
            ENNReal.ofReal ‖φ - p‖ := by
          calc eLpNorm (ContinuousMap.toLp 2 (probHaar G) ℂ (φ - p)) 2 (probHaar G)
              ≤ (probHaar G) Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal ‖φ - p‖ :=
                  eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hae
            _ = ENNReal.ofReal ‖φ - p‖ := by rw [measure_univ, ENNReal.one_rpow, one_mul]
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
        rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at htoReal
      have hcs : ‖⟪ContinuousMap.toLp 2 (probHaar G) ℂ φ, f⟫‖ ≤ ‖φ - p‖ * ‖f‖ := by
        rw [heq_inner]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm_toLp (norm_nonneg f))
      have hlt : ‖φ - p‖ * ‖f‖ < ‖⟪ContinuousMap.toLp 2 (probHaar G) ℂ φ, f⟫‖ := by
        have h1 : ‖φ - p‖ * ‖f‖ < ε * ‖f‖ := mul_lt_mul_of_pos_right hdist hf_pos
        have h2 : ε * ‖f‖ = ‖⟪ContinuousMap.toLp 2 (probHaar G) ℂ φ, f⟫‖ / 2 := by
          dsimp [ε]
          field_simp [hf_pos.ne']
        linarith
      linarith
  -- Step 3: `ContinuousMap.toLp 2 (probHaar G) ℂ` has dense range in `Lp ℂ 2 (probHaar G)`.
  have hdense : DenseRange (ContinuousMap.toLp 2 (probHaar G) ℂ : C(G, ℂ) →L[ℂ] Lp ℂ 2 (probHaar G)) :=
    ContinuousMap.toLp_denseRange ℂ (probHaar G) ℂ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hinner_self : ⟪f, f⟫ = 0 := by
    by_contra hne
    have hpos : 0 < ‖⟪f, f⟫‖ := norm_pos_iff.mpr hne
    have hf_pos : 0 < ‖f‖ := by
      by_contra hle
      have hf0 : f = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg f))
      rw [hf0, inner_zero_left, norm_zero] at hpos
      exact lt_irrefl 0 hpos
    rcases Metric.mem_closure_iff.mp (hdense f) (‖⟪f, f⟫‖ / (2 * ‖f‖))
        (div_pos hpos (by positivity)) with ⟨h, ⟨φ, rfl⟩, hdist⟩
    have heq : ⟪f, f⟫ = ⟪f - ContinuousMap.toLp 2 (probHaar G) ℂ φ, f⟫ := by
      rw [inner_sub_left, horth_cont φ, sub_zero]
    have hcs : ‖⟪f, f⟫‖ ≤ dist f (ContinuousMap.toLp 2 (probHaar G) ℂ φ) * ‖f‖ := by
      rw [heq, dist_eq_norm]
      exact norm_inner_le_norm _ _
    have hlt : dist f (ContinuousMap.toLp 2 (probHaar G) ℂ φ) * ‖f‖ < ‖⟪f, f⟫‖ := by
      have h1 := mul_lt_mul_of_pos_right hdist hf_pos
      have h2 : (‖⟪f, f⟫‖ / (2 * ‖f‖)) * ‖f‖ = ‖⟪f, f⟫‖ / 2 := by
        field_simp [hf_pos.ne']
      linarith
    linarith
  exact inner_self_eq_zero.mp hinner_self

end PeterWeylGeneral

/-! ## Section 3. Concrete `SU2Group`, Spin-`m/2` Unitary Irreps, and Weyl Class-Angle Integration -/

section SU2SpinAndWeyl

lemma isCompact_unitaryGroup_fin2 :
    IsCompact (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have heq : (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {A | star A * A = 1 ∧ A * star A = 1} := by
      ext A
      exact Unitary.mem_iff
    rw [heq]
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1).matrix hclosed fun A hA i j ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hAA : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  have hdiag := congrFun (congrFun hAA i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at hdiag
  have hnorm : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hre := congrArg Complex.re hdiag
  rw [Complex.add_re, hnorm, hnorm, Complex.one_re] at hre
  have hsq_le : ‖A i j‖ ^ 2 ≤ 1 := by
    fin_cases j
    · dsimp; nlinarith [sq_nonneg ‖A i 1‖]
    · dsimp; nlinarith [sq_nonneg ‖A i 0‖]
  nlinarith [norm_nonneg (A i j)]

instance instCompactSpaceUnitaryFin2 : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup_fin2

/-- Concrete compact Lie group `SU(2)` as `{U ∈ U(2) | det U = 1}`. -/
def su2Subgroup : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) where
  carrier := {U | (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1}
  one_mem' := by simp
  mul_mem' {U V} hU hV := by
    change ((U * V : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    rw [Submonoid.coe_mul, Matrix.det_mul, hU, hV, mul_one]
  inv_mem' {U} hU := by
    change ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    have hmul : ((U : Matrix (Fin 2) (Fin 2) ℂ) *
        ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, Matrix.det_one]
    rw [Matrix.det_mul, hU, one_mul] at hmul
    exact hmul

/-- The topological group `SU(2)`. -/
abbrev SU2Group : Type := su2Subgroup

lemma isClosed_su2Subgroup : IsClosed (su2Subgroup : Set (Matrix.unitaryGroup (Fin 2) ℂ)) :=
  isClosed_eq (Continuous.matrix_det continuous_subtype_val) continuous_const

instance instCompactSpaceSU2Group : CompactSpace SU2Group :=
  isCompact_iff_compactSpace.mp isClosed_su2Subgroup.isCompact

instance instMeasurableSpaceSU2Group : MeasurableSpace SU2Group := borel SU2Group

instance instBorelSpaceSU2Group : BorelSpace SU2Group := ⟨rfl⟩

/-- Matrix coercion `SU2Group → Matrix (Fin 2) (Fin 2) ℂ`. -/
def su2Mat (g : SU2Group) : Matrix (Fin 2) (Fin 2) ℂ := g.1.1

lemma su2Mat_one : su2Mat 1 = 1 := rfl
lemma su2Mat_mul (g h : SU2Group) : su2Mat (g * h) = su2Mat g * su2Mat h := rfl
lemma su2Mat_unitary (g : SU2Group) : su2Mat g * (su2Mat g)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp g.1.2
lemma su2Mat_conjTranspose_mul (g : SU2Group) : (su2Mat g)ᴴ * su2Mat g = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp g.1.2
lemma su2Mat_det (g : SU2Group) : (su2Mat g).det = 1 := g.2

lemma su2Mat_continuous_entry (i j : Fin 2) : Continuous (fun g : SU2Group ↦ su2Mat g i j) := by
  have h1 : Continuous su2Mat := continuous_subtype_val.comp continuous_subtype_val
  exact (continuous_apply j).comp ((continuous_apply i).comp h1)

lemma su2Group_ext {g h : SU2Group} (H : ∀ i j : Fin 2, su2Mat g i j = su2Mat h i j) : g = h :=
  Subtype.ext (Subtype.ext (Matrix.ext H))

set_option linter.flexible false in
/-- Constructor building an element of `SU2Group` from `(a, b) : ℂ × ℂ` with `a * star a + b * star b = 1`. -/
def mkSU2 (a b : ℂ) (hab : a * star a + b * star b = 1) : SU2Group :=
  ⟨⟨!![a, b; -star b, star a], by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · exact hab
      · ring
      · ring
      · simp only [Complex.star_def] at hab ⊢
        linear_combination hab⟩,
    by
      change (!![a, b; -star b, star a] : Matrix (Fin 2) (Fin 2) ℂ).det = 1
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      linear_combination hab⟩

@[simp] lemma su2Mat_mkSU2 (a b : ℂ) (hab : a * star a + b * star b = 1) :
    su2Mat (mkSU2 a b hab) = !![a, b; -star b, star a] := rfl

/-- Diagonal maximal-torus element `diag(e^{i θ}, e^{-i θ}) ∈ SU2Group`. -/
def su2Diag (θ : ℝ) : SU2Group :=
  mkSU2 (Complex.exp (Complex.I * θ)) 0 (by
    simp only [star_zero, mul_zero, add_zero, Complex.star_def, ← Complex.exp_conj]
    rw [← Complex.exp_add]
    have h0 : Complex.I * (θ : ℂ) + conj (Complex.I * (θ : ℂ)) = 0 := by
      simp [Complex.conj_ofReal]
    rw [h0, Complex.exp_zero])

/-- Standard Cayley–Klein entry relations for every `g ∈ SU2Group`:
    `U_{11} = star U_{00}`, `U_{10} = - star U_{01}`, and `U_{00} * star U_{00} + U_{01} * star U_{01} = 1`. -/
lemma su2Mat_entries (g : SU2Group) :
    su2Mat g 1 1 = star (su2Mat g 0 0) ∧
      su2Mat g 1 0 = -star (su2Mat g 0 1) ∧
      su2Mat g 0 0 * star (su2Mat g 0 0) + su2Mat g 0 1 * star (su2Mat g 0 1) = 1 := by
  set U := su2Mat g
  set adjU : Matrix (Fin 2) (Fin 2) ℂ := !![U 1 1, -U 0 1; -U 1 0, U 0 0]
  have hdet : U 0 0 * U 1 1 - U 0 1 * U 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using su2Mat_det g
  have hadj_mul : adjU * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adjU, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have heq : adjU = Uᴴ := by
    calc adjU = adjU * (U * Uᴴ) := by rw [su2Mat_unitary g, Matrix.mul_one]
      _ = (adjU * U) * Uᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = Uᴴ := by rw [hadj_mul, Matrix.one_mul]
  have h00 : U 1 1 = star (U 0 0) := by
    simpa [adjU, Matrix.conjTranspose_apply] using congrFun (congrFun heq 0) 0
  have h10 : -U 1 0 = star (U 0 1) := by
    simpa [adjU, Matrix.conjTranspose_apply] using congrFun (congrFun heq 1) 0
  have h10' : U 1 0 = -star (U 0 1) := by linear_combination -h10
  have hunit : U 0 0 * star (U 0 0) + U 0 1 * star (U 0 1) = 1 := by
    simpa [h00, h10'] using hdet
  exact ⟨h00, h10', hunit⟩

/-- **Maximal-Torus Conjugacy on `SU(2)` (`su2_exists_conj_diag`, `W = 0`):**
    Every `g ∈ SU2Group` has `|(su2Mat g 0 0).re| ≤ 1`, `(su2Mat g).trace = 2 * (su2Mat g 0 0).re`,
    and is conjugate in `SU2Group` to `su2Diag (Real.arccos (su2Mat g 0 0).re)`. -/
theorem su2_exists_conj_diag (g : SU2Group) :
    let x : ℝ := (su2Mat g 0 0).re;
    let θ : ℝ := Real.arccos x;
    -1 ≤ x ∧ x ≤ 1 ∧
      (su2Mat g).trace = ((2 * x : ℝ) : ℂ) ∧
      ∃ v : SU2Group, v⁻¹ * g * v = su2Diag θ := by
  intro x θ
  obtain ⟨h11, h10, hunit⟩ := su2Mat_entries g
  set a : ℂ := su2Mat g 0 0
  set b : ℂ := su2Mat g 0 1
  have hnorm_ab : a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2) = 1 := by
    have hre := congrArg Complex.re hunit
    simp only [Complex.star_def, Complex.mul_conj, Complex.add_re, Complex.ofReal_re,
      Complex.one_re, Complex.normSq_apply] at hre
    linarith
  have hx2 : x ^ 2 ≤ 1 := by
    dsimp [x]
    nlinarith [sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]
  have hx_lo : -1 ≤ x := by nlinarith
  have hx_hi : x ≤ 1 := by nlinarith
  have htr : (su2Mat g).trace = ((2 * x : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two, h11]
    (apply Complex.ext <;> simp [x, a]); ring
  set s : ℝ := Real.sin θ
  have hcos : Real.cos θ = x := Real.cos_arccos hx_lo hx_hi
  have hsin_eq : s = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hs_nonneg : 0 ≤ s := by rw [hsin_eq]; exact Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = a.im ^ 2 + (b.re ^ 2 + b.im ^ 2) := by
    rw [hsin_eq, Real.sq_sqrt (by linarith)]
    dsimp [x]
    linarith
  have hexp_θ : Complex.exp (Complex.I * (θ : ℂ)) = (x : ℂ) + Complex.I * (s : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos]
    ring
  -- Construct `v ∈ SU2Group` such that `g * v = v * su2Diag θ`
  suffices hex : ∃ v : SU2Group, g * v = v * su2Diag θ by
    rcases hex with ⟨v, hv⟩
    refine ⟨hx_lo, hx_hi, htr, v, ?_⟩
    calc v⁻¹ * g * v = v⁻¹ * (g * v) := by rw [mul_assoc]
      _ = v⁻¹ * (v * su2Diag θ) := by rw [hv]
      _ = su2Diag θ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  by_cases hb0 : b = 0
  · have hb_sq : b.re ^ 2 + b.im ^ 2 = 0 := by simp [hb0]
    have haim_sq : s ^ 2 = a.im ^ 2 := by linarith
    rcases le_or_gt 0 a.im with haim_nn | haim_neg
    · -- `a.im = s`, `g = su2Diag θ`, `v = 1`
      have haim : a.im = s := by nlinarith [hs_nonneg]
      have ha_eq : a = Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [hexp_θ]
        apply Complex.ext <;> simp [x, a, haim]
      refine ⟨1, ?_⟩
      rw [mul_one, one_mul]
      apply su2Group_ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, su2Diag, su2Mat_mkSU2, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
          Matrix.cons_val_fin_one]
      · exact ha_eq
      · exact hb0
      · simp [h10, hb0]
      · rw [h11, ha_eq]
    · -- `a.im = -s`, conjugate by `su2Swap = mkSU2 0 (-1)`
      have haim : a.im = -s := by nlinarith [hs_nonneg]
      have ha_eq : star a = Complex.exp (Complex.I * (θ : ℂ)) := by
        rw [hexp_θ]
        apply Complex.ext <;> simp [x, a, haim]
      set wSwap : SU2Group := mkSU2 0 (-1) (by simp)
      refine ⟨wSwap, ?_⟩
      apply su2Group_ext
      intro i j
      rw [su2Mat_mul, su2Mat_mul]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
          wSwap, su2Diag, su2Mat_mkSU2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
      · change a * 0 + b * -star (-1 : ℂ) = 0 * Complex.exp (Complex.I * (θ : ℂ)) + (-1) * -star 0
        simp [hb0]
      · change a * (-1) + b * star 0 = 0 * 0 + (-1) * star (Complex.exp (Complex.I * (θ : ℂ)))
        rw [← ha_eq]
        simp [hb0]
      · rw [h10, h11]
        simp [hb0, ha_eq]
      · rw [h10, h11]
        simp [hb0]
  · -- `b ≠ 0`, so `|b|² > 0` and `a.im < s`; normalize `(u, w) = (b, i * (s - a.im))`
    have hbsq_pos : 0 < b.re ^ 2 + b.im ^ 2 := by
      by_contra hle
      apply hb0
      apply Complex.ext
      · dsimp; nlinarith [sq_nonneg b.re, sq_nonneg b.im]
      · dsimp; nlinarith [sq_nonneg b.re, sq_nonneg b.im]
    have hs_gt_y : a.im < s := by
      by_contra hle
      have : s ^ 2 ≤ a.im ^ 2 := by nlinarith [hs_nonneg]
      linarith
    have hs_pos : 0 < s := by
      by_contra hle
      have hs0 : s = 0 := le_antisymm (not_lt.mp hle) hs_nonneg
      rw [hs0] at hs_sq
      nlinarith [sq_nonneg a.im]
    set Nsq : ℝ := 2 * s * (s - a.im)
    have hNsq_pos : 0 < Nsq := by dsimp [Nsq]; nlinarith
    set N : ℝ := Real.sqrt Nsq
    have hN_pos : 0 < N := Real.sqrt_pos.mpr hNsq_pos
    have hN_neC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
    set p : ℂ := b / (N : ℂ)
    set q : ℂ := (Complex.I * ((s - a.im : ℝ) : ℂ)) / (N : ℂ)
    have hpq_unit : p * star p + q * star q = 1 := by
      dsimp [p, q]
      have hbb : b * star b = ((b.re ^ 2 + b.im ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
        push_cast
        ring
      have hqq : (Complex.I * ((s - a.im : ℝ) : ℂ)) * star (Complex.I * ((s - a.im : ℝ) : ℂ)) =
          (((s - a.im) ^ 2 : ℝ) : ℂ) := by
        simp only [map_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
        calc Complex.I * ((s - a.im : ℝ) : ℂ) * (-Complex.I * ((s - a.im : ℝ) : ℂ))
            = -(Complex.I * Complex.I) * ((s - a.im : ℝ) : ℂ) ^ 2 := by ring
          _ = (((s - a.im) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
      have hNN : (N : ℂ) * star (N : ℂ) = ((Nsq : ℝ) : ℂ) := by
        simp only [Complex.star_def, Complex.conj_ofReal]
        exact_mod_cast Real.mul_self_sqrt hNsq_pos.le
      simp only [Complex.star_def, map_div₀] at hbb hqq hNN ⊢
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div, hbb, hqq, hNN]
      rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hNsq_pos.ne'), one_mul]
      exact_mod_cast (by dsimp [Nsq]; nlinarith [hs_sq] :
        (b.re ^ 2 + b.im ^ 2) + (s - a.im) ^ 2 = Nsq)
    refine ⟨mkSU2 p (-star q) (by
      rw [star_neg, star_star, neg_mul_neg, mul_comm (star q) q]
      exact hpq_unit), ?_⟩
    set lam : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    set y : ℝ := a.im
    have ha_def : a = (x : ℂ) + Complex.I * (y : ℂ) := by
      apply Complex.ext <;> simp [a, x, y]
    have hstar_a : star a = (x : ℂ) - Complex.I * (y : ℂ) := by
      rw [ha_def]
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hp_def : p = b / (N : ℂ) := rfl
    have hq_def : q = Complex.I * ((s - y : ℝ) : ℂ) / (N : ℂ) := rfl
    have hcol0_0 : a * p + b * q = lam * p := by
      rw [hp_def, hq_def, hexp_θ, ha_def]
      field_simp [hN_neC]
      push_cast
      ring
    have hcol0_1 : (-star b) * p + star a * q = lam * q := by
      have hbb : star b * b = ((b.re ^ 2 + b.im ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
        push_cast
        ring
      have hsub_b : -(star b * b) = -(((s ^ 2 - y ^ 2) : ℝ) : ℂ) := by
        rw [hbb]
        exact_mod_cast (by linarith [hs_sq] : -(b.re ^ 2 + b.im ^ 2) = -(s ^ 2 - y ^ 2))
      have lhs_eq : -(star b * b) + star a * (Complex.I * ((s - y : ℝ) : ℂ)) =
          lam * (Complex.I * ((s - y : ℝ) : ℂ)) := by
        rw [hsub_b, hstar_a, hexp_θ]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      calc (-star b) * p + star a * q
          = (-(star b * b) + star a * (Complex.I * ((s - y : ℝ) : ℂ))) / (N : ℂ) := by
              rw [hp_def, hq_def]; ring
        _ = (lam * (Complex.I * ((s - y : ℝ) : ℂ))) / (N : ℂ) := by rw [lhs_eq]
        _ = lam * q := by rw [hq_def]; ring
    apply su2Group_ext
    intro i j
    rw [su2Mat_mul, su2Mat_mul]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two,
        su2Diag, su2Mat_mkSU2, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · simp only [star_neg, star_star, star_zero, neg_zero, neg_neg, mul_zero, add_zero]
      change a * p + b * q = p * lam
      rw [mul_comm p lam]
      exact hcol0_0
    · simp only [mul_zero, zero_add]
      change a * (-star q) + b * star p = (-star q) * star lam
      have hc := congrArg star hcol0_1
      simp only [Complex.star_def, map_add, map_mul, map_neg, RingHomCompTriple.comp_apply,
        RingHom.id_apply] at hc ⊢
      linear_combination -hc
    · simp only [star_neg, star_star, star_zero, neg_zero, neg_neg, mul_zero, add_zero]
      rw [h10, h11]
      change (-star b) * p + star a * q = q * lam
      rw [mul_comm q lam]
      exact hcol0_1
    · simp only [mul_zero, zero_add]
      rw [h10, h11]
      change (-star b) * (-star q) + star a * star p = star p * star lam
      have hc := congrArg star hcol0_0
      simp only [Complex.star_def, map_add, map_mul] at hc ⊢
      linear_combination hc

lemma fin2_eq_zero_of_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 := by
  apply Fin.ext
  have hx := x.2
  have h1 : x.1 ≠ 1 := fun hv ↦ h (Fin.ext hv)
  omega

/-- Hamming weight `wt(σ) ∈ Fin (m + 1)` of a bit-tuple `σ : Fin m → Fin 2`. -/
def bitWeight {m : ℕ} (σ : Fin m → Fin 2) : Fin (m + 1) :=
  ⟨(Finset.univ.filter fun r : Fin m ↦ σ r = 1).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))⟩

lemma card_bitWeight_eq_choose (m : ℕ) (k : Fin (m + 1)) :
    (Finset.univ.filter fun σ : Fin m → Fin 2 ↦ bitWeight σ = k).card = Nat.choose m k.1 := by
  have heq : (Finset.univ.filter fun σ : Fin m → Fin 2 ↦ bitWeight σ = k).card =
      (Finset.powersetCard k.1 (Finset.univ : Finset (Fin m))).card := by
    refine Finset.card_bij
      (fun σ _ ↦ Finset.univ.filter fun r : Fin m ↦ σ r = 1)
      (fun σ hσ ↦ ?_)
      (fun σ₁ _ σ₂ _ hset ↦ ?_)
      (fun S hS ↦ ?_)
    · rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hk := (Finset.mem_filter.mp hσ).2
      simpa [bitWeight] using congrArg Fin.val hk
    · ext r
      have hmem : (r ∈ Finset.univ.filter fun x ↦ σ₁ x = 1) ↔
          (r ∈ Finset.univ.filter fun x ↦ σ₂ x = 1) := by rw [hset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_one] at hmem
      have h1 := (σ₁ r).2
      have h2 := (σ₂ r).2
      omega
    · rw [Finset.mem_powersetCard] at hS
      refine ⟨fun r ↦ if r ∈ S then 1 else 0, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
        dsimp [bitWeight]
        have hS_eq : (Finset.univ.filter fun r : Fin m ↦ (if r ∈ S then (1 : Fin 2) else 0) = 1) = S := by
          ext r
          by_cases hr : r ∈ S <;> simp [hr]
        rw [hS_eq, hS.2]
      · ext r
        by_cases hr : r ∈ S <;> simp [hr]
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma exists_perm_of_bitWeight_eq {m : ℕ} {σ₁ σ₂ : Fin m → Fin 2}
    (hw : bitWeight σ₁ = bitWeight σ₂) :
    ∃ π : Equiv.Perm (Fin m), ∀ r : Fin m, σ₁ (π r) = σ₂ r := by
  set p₁ : Fin m → Prop := fun r ↦ σ₁ r = 1
  set p₂ : Fin m → Prop := fun r ↦ σ₂ r = 1
  have hcard1 : Fintype.card {r : Fin m // p₂ r} = Fintype.card {r : Fin m // p₁ r} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [bitWeight, p₁, p₂] using (congrArg Fin.val hw).symm
  have hcard0 : Fintype.card {r : Fin m // ¬ p₂ r} = Fintype.card {r : Fin m // ¬ p₁ r} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard1]
  let e1 := Fintype.equivOfCardEq hcard1
  let e0 := Fintype.equivOfCardEq hcard0
  let π : Equiv.Perm (Fin m) :=
    ((Equiv.sumCompl p₂).symm.trans (e1.sumCongr e0)).trans (Equiv.sumCompl p₁)
  refine ⟨π, fun r ↦ ?_⟩
  by_cases hr : p₂ r
  · have hπ : p₁ (π r) := by
      dsimp [π]
      rw [Equiv.sumCompl_symm_apply_of_pos hr]
      exact (e1 ⟨r, hr⟩).2
    have h1 : σ₁ (π r) = 1 := hπ
    have h2 : σ₂ r = 1 := hr
    rw [h1, h2]
  · have hπ : ¬ p₁ (π r) := by
      dsimp [π]
      rw [Equiv.sumCompl_symm_apply_of_neg hr]
      exact (e0 ⟨r, hr⟩).2
    rw [fin2_eq_zero_of_ne_one hπ, fin2_eq_zero_of_ne_one hr]

/-- `m`-fold tensor power `U^{⊗ m}` on `(Fin m → Fin 2) → ℂ`. -/
def tensorPow2 (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  fun σ τ ↦ ∏ r : Fin m, U (σ r) (τ r)

lemma tensorPow2_one (m : ℕ) : tensorPow2 m 1 = 1 := by
  ext σ τ
  simp only [tensorPow2, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · have hex : ∃ r : Fin m, σ r ≠ τ r := by
      by_contra hall
      simp only [not_exists, Decidable.not_not] at hall
      exact h (funext hall)
    rcases hex with ⟨r₀, hr₀⟩
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])

lemma tensorPow2_mul (m : ℕ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPow2 m (U * V) = tensorPow2 m U * tensorPow2 m V := by
  ext σ τ
  simp only [tensorPow2, Matrix.mul_apply]
  calc ∏ r : Fin m, ∑ b : Fin 2, U (σ r) b * V b (τ r)
      = ∑ ρ : Fin m → Fin 2, ∏ r : Fin m, (U (σ r) (ρ r) * V (ρ r) (τ r)) :=
          Fintype.prod_sum fun r b ↦ U (σ r) b * V b (τ r)
    _ = ∑ ρ : Fin m → Fin 2, (∏ r : Fin m, U (σ r) (ρ r)) * (∏ r : Fin m, V (ρ r) (τ r)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib

lemma tensorPow2_conjTranspose (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorPow2 m U)ᴴ = tensorPow2 m (Uᴴ) := by
  ext σ τ
  simp [tensorPow2, Matrix.conjTranspose_apply]

/-- Orthonormal symmetric subspace embedding `B_m : Matrix (Fin (m + 1)) (Fin m → Fin 2) ℂ`. -/
def symBasisMat (m : ℕ) : Matrix (Fin (m + 1)) (Fin m → Fin 2) ℂ :=
  fun k σ ↦ if bitWeight σ = k then (1 : ℂ) / (Real.sqrt (Nat.choose m k.1) : ℂ) else 0

lemma symBasisMat_mul_conjTranspose (m : ℕ) :
    symBasisMat m * (symBasisMat m)ᴴ = 1 := by
  ext k l
  simp only [symBasisMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  by_cases hkl : k = l
  · subst hkl
    have hchoose_pos : (0 : ℝ) < (Nat.choose m k.1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.2))
    have hterm : ∀ σ : Fin m → Fin 2,
        (if bitWeight σ = k then (1 : ℂ) / (Real.sqrt (Nat.choose m k.1) : ℂ) else 0) *
          star (if bitWeight σ = k then (1 : ℂ) / (Real.sqrt (Nat.choose m k.1) : ℂ) else 0) =
        if bitWeight σ = k then (1 : ℂ) / (Nat.choose m k.1 : ℂ) else 0 := by
      intro σ
      by_cases hw : bitWeight σ = k
      · simp only [hw, ↓reduceIte, map_div₀, map_one, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_div_comm, one_mul]
        congr 1
        exact_mod_cast Real.mul_self_sqrt hchoose_pos.le
      · simp [hw]
    simp_rw [hterm]
    simp only [↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, card_bitWeight_eq_choose]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ k.2)).ne')
  · simp only [hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases hwk : bitWeight σ = k
    · simp only [hwk, hkl, ↓reduceIte, star_zero, mul_zero]
    · simp only [hwk, ↓reduceIte, zero_mul]

/-- Key invariance lemma: `(symBasisMat m)ᴴ * symBasisMat m` fixes `tensorPow2 m U * (symBasisMat m)ᴴ`
    because `tensorPow2 m U` preserves `Perm (Fin m)`-invariant vectors. -/
lemma symProj_mul_tensorPow2_conj (m : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (symBasisMat m)ᴴ * symBasisMat m * (tensorPow2 m U * (symBasisMat m)ᴴ) =
      tensorPow2 m U * (symBasisMat m)ᴴ := by
  -- First show `(tensorPow2 m U * (symBasisMat m)ᴴ) σ l` depends only on `bitWeight σ`.
  have hconst_on_wt : ∀ (σ₁ σ₂ : Fin m → Fin 2) (l : Fin (m + 1)),
      bitWeight σ₁ = bitWeight σ₂ →
        (tensorPow2 m U * (symBasisMat m)ᴴ) σ₁ l =
          (tensorPow2 m U * (symBasisMat m)ᴴ) σ₂ l := by
    intro σ₁ σ₂ l hw
    obtain ⟨π, hπ⟩ := exists_perm_of_bitWeight_eq hw.symm
    let eτ : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
      { toFun := fun τ r ↦ τ (π.symm r)
        invFun := fun τ r ↦ τ (π r)
        left_inv := fun τ ↦ funext fun r ↦ by simp
        right_inv := fun τ ↦ funext fun r ↦ by simp }
    simp only [Matrix.mul_apply, tensorPow2, symBasisMat, Matrix.conjTranspose_apply]
    refine Fintype.sum_equiv eτ _ _ fun τ ↦ ?_
    have hwt_τ : bitWeight (eτ τ) = bitWeight τ := by
      apply Fin.ext
      dsimp [bitWeight, eτ]
      refine Finset.card_bij (fun r _ ↦ π.symm r)
        (fun r hr ↦ ?_)
        (fun r₁ _ r₂ _ h ↦ π.symm.injective h)
        (fun r hr ↦ ⟨π r, ?_, π.symm_apply_apply r⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact hr
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        simpa using hr
    rw [hwt_τ]
    congr 1
    refine Fintype.prod_equiv π _ _ fun r ↦ ?_
    simp only [eτ, Equiv.coe_fn_mk, Equiv.symm_apply_apply, hπ r]
  ext σ₀ l
  change (∑ σ : Fin m → Fin 2,
      ((symBasisMat m)ᴴ * symBasisMat m) σ₀ σ * (tensorPow2 m U * (symBasisMat m)ᴴ) σ l) =
    (tensorPow2 m U * (symBasisMat m)ᴴ) σ₀ l
  set k₀ : Fin (m + 1) := bitWeight σ₀
  have hproj_entry : ∀ σ : Fin m → Fin 2,
      ((symBasisMat m)ᴴ * symBasisMat m) σ₀ σ =
        if bitWeight σ = k₀ then (1 : ℂ) / (Nat.choose m k₀.1 : ℂ) else 0 := by
    intro σ
    simp only [Matrix.mul_apply, symBasisMat, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single k₀]
    · by_cases hw : bitWeight σ = k₀
      · have hchoose_pos : (0 : ℝ) < (Nat.choose m k₀.1 : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ k₀.2))
        simp only [k₀, ↓reduceIte, hw, map_div₀, map_one, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_div_comm, one_mul]
        congr 1
        exact_mod_cast Real.mul_self_sqrt hchoose_pos.le
      · simp [k₀, hw]
    · intro k _ hk_ne
      have hk0 : bitWeight σ₀ ≠ k := hk_ne.symm
      simp [hk0]
    · intro hk₀
      exact absurd (Finset.mem_univ k₀) hk₀
  simp_rw [hproj_entry]
  have hterm_eq : ∀ σ : Fin m → Fin 2,
      (if bitWeight σ = k₀ then (1 : ℂ) / (Nat.choose m k₀.1 : ℂ) else 0) *
        (tensorPow2 m U * (symBasisMat m)ᴴ) σ l =
      if bitWeight σ = k₀ then
        ((1 : ℂ) / (Nat.choose m k₀.1 : ℂ)) * (tensorPow2 m U * (symBasisMat m)ᴴ) σ₀ l
      else 0 := by
    intro σ
    by_cases hw : bitWeight σ = k₀
    · simp only [hw, ↓reduceIte]
      rw [hconst_on_wt σ σ₀ l hw]
    · simp [hw]
  simp_rw [hterm_eq]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_bitWeight_eq_choose]
  rw [← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ k₀.2)).ne'),
    one_mul]

/-- **Spin-`m/2` Continuous Unitary Representation of `SU(2)` (`su2SpinRep m`, dimension `m + 1`):**
    Realized as `B_m U^{⊗ m} B_mᴴ` on the symmetric subspace of `(ℂ²)^{⊗ m}`. -/
def su2SpinRep (m : ℕ) : ContUnitaryRep SU2Group (m + 1) where
  ρ g := symBasisMat m * tensorPow2 m (su2Mat g) * (symBasisMat m)ᴴ
  ρ_one := by
    rw [su2Mat_one, tensorPow2_one, Matrix.mul_one, symBasisMat_mul_conjTranspose]
  ρ_mul g h := by
    rw [su2Mat_mul, tensorPow2_mul]
    calc symBasisMat m * (tensorPow2 m (su2Mat g) * tensorPow2 m (su2Mat h)) * (symBasisMat m)ᴴ
        = symBasisMat m * tensorPow2 m (su2Mat g) *
            (tensorPow2 m (su2Mat h) * (symBasisMat m)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = symBasisMat m * tensorPow2 m (su2Mat g) *
            ((symBasisMat m)ᴴ * symBasisMat m * (tensorPow2 m (su2Mat h) * (symBasisMat m)ᴴ)) := by
            rw [symProj_mul_tensorPow2_conj]
      _ = (symBasisMat m * tensorPow2 m (su2Mat g) * (symBasisMat m)ᴴ) *
            (symBasisMat m * tensorPow2 m (su2Mat h) * (symBasisMat m)ᴴ) := by
            simp only [Matrix.mul_assoc]
  ρ_unitary g := by
    have hconj : (symBasisMat m * tensorPow2 m (su2Mat g) * (symBasisMat m)ᴴ)ᴴ =
        symBasisMat m * tensorPow2 m ((su2Mat g)ᴴ) * (symBasisMat m)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, tensorPow2_conjTranspose,
        Matrix.mul_assoc]
    rw [hconj]
    calc (symBasisMat m * tensorPow2 m (su2Mat g) * (symBasisMat m)ᴴ) *
          (symBasisMat m * tensorPow2 m ((su2Mat g)ᴴ) * (symBasisMat m)ᴴ)
        = symBasisMat m * tensorPow2 m (su2Mat g) *
            ((symBasisMat m)ᴴ * symBasisMat m * (tensorPow2 m ((su2Mat g)ᴴ) * (symBasisMat m)ᴴ)) := by
            simp only [Matrix.mul_assoc]
      _ = symBasisMat m * (tensorPow2 m (su2Mat g) * tensorPow2 m ((su2Mat g)ᴴ)) *
            (symBasisMat m)ᴴ := by
            rw [symProj_mul_tensorPow2_conj]
            simp only [Matrix.mul_assoc]
      _ = symBasisMat m * tensorPow2 m 1 * (symBasisMat m)ᴴ := by
            rw [← tensorPow2_mul, su2Mat_unitary]
      _ = 1 := by rw [tensorPow2_one, Matrix.mul_one, symBasisMat_mul_conjTranspose]
  ρ_cont i j := by
    simp only [Matrix.mul_apply]
    refine continuous_finsetSum _ fun σ _ ↦ ?_
    refine Continuous.mul ?_ continuous_const
    refine continuous_finsetSum _ fun τ _ ↦ ?_
    refine continuous_const.mul ?_
    simp only [tensorPow2]
    exact continuous_finsetProd _ fun r _ ↦ su2Mat_continuous_entry (τ r) (σ r)

/-- Diagonal action of `su2Diag θ` in `su2SpinRep m`: diagonal matrix with `(k, k)`-entry
    `exp(i (m - 2 k) θ)`. -/
lemma su2SpinRep_diag_apply (m : ℕ) (θ : ℝ) :
    (su2SpinRep m).ρ (su2Diag θ) =
      Matrix.diagonal fun k : Fin (m + 1) ↦
        Complex.exp (Complex.I * (((m : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
  have hten_diag : ∀ σ τ : Fin m → Fin 2,
      tensorPow2 m (su2Mat (su2Diag θ)) σ τ =
        if σ = τ then
          Complex.exp (Complex.I * (((m : ℤ) - 2 * ((bitWeight σ).1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))
        else 0 := by
    intro σ τ
    by_cases hστ : σ = τ
    · subst hστ
      simp only [↓reduceIte, tensorPow2]
      have hentry : ∀ r : Fin m,
          su2Mat (su2Diag θ) (σ r) (σ r) =
            Complex.exp (if σ r = 1 then -(Complex.I * (θ : ℂ)) else Complex.I * (θ : ℂ)) := by
        intro r
        generalize hx : σ r = x
        fin_cases x
        · simp [su2Diag, mkSU2, su2Mat]
        · simp [su2Diag, mkSU2, su2Mat, ← Complex.exp_conj, Complex.conj_ofReal]
      simp_rw [hentry]
      rw [← Complex.exp_sum]
      congr 1
      set S₁ := Finset.univ.filter fun r : Fin m ↦ σ r = 1
      set S₀ := Finset.univ.filter fun r : Fin m ↦ ¬ σ r = 1
      have hcard₁ : S₁.card = (bitWeight σ).1 := rfl
      have hcard₀ : S₀.card = m - (bitWeight σ).1 := by
        have htot : S₁.card + S₀.card = m := by
          have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
            (fun r : Fin m ↦ σ r = 1)
          simpa [S₁, S₀] using hc
        omega
      have hsum_split :
          (∑ r : Fin m, if σ r = 1 then -(Complex.I * (θ : ℂ)) else Complex.I * (θ : ℂ)) =
            (S₁.card : ℂ) * (-(Complex.I * (θ : ℂ))) + (S₀.card : ℂ) * (Complex.I * (θ : ℂ)) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      rw [hsum_split, hcard₁, hcard₀]
      have hle : (bitWeight σ).1 ≤ m := Nat.le_of_lt_succ (bitWeight σ).2
      rw [Nat.cast_sub hle]
      push_cast
      ring
    · simp only [hστ, ↓reduceIte, tensorPow2]
      have hex : ∃ r : Fin m, σ r ≠ τ r := by
        by_contra hall
        simp only [not_exists, Decidable.not_not] at hall
        exact hστ (funext hall)
      rcases hex with ⟨r₀, hr₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
      generalize hx : σ r₀ = x
      generalize hy : τ r₀ = y
      rw [hx, hy] at hr₀
      fin_cases x <;> fin_cases y
      · exact absurd rfl hr₀
      · simp [su2Diag, mkSU2, su2Mat]
      · simp [su2Diag, mkSU2, su2Mat]
      · exact absurd rfl hr₀
  ext k l
  change (symBasisMat m * tensorPow2 m (su2Mat (su2Diag θ)) * (symBasisMat m)ᴴ) k l =
    (Matrix.diagonal fun p : Fin (m + 1) ↦
      Complex.exp (Complex.I * (((m : ℤ) - 2 * (p.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) k l
  have hmid : (symBasisMat m * tensorPow2 m (su2Mat (su2Diag θ))) k =
      fun τ ↦ Complex.exp (Complex.I * (((m : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        symBasisMat m k τ := by
    ext τ
    simp only [Matrix.mul_apply, hten_diag]
    rw [Finset.sum_eq_single τ]
    · simp only [↓reduceIte]
      by_cases hw : bitWeight τ = k
      · rw [hw, mul_comm]
      · simp [symBasisMat, hw]
    · intro σ _ hστ
      simp [hστ]
    · intro hτ
      exact absurd (Finset.mem_univ τ) hτ
  have hprod : (symBasisMat m * tensorPow2 m (su2Mat (su2Diag θ)) * (symBasisMat m)ᴴ) k l =
      Complex.exp (Complex.I * (((m : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
        (symBasisMat m * (symBasisMat m)ᴴ) k l := by
    simp only [Matrix.mul_apply]
    have hcongr : ∀ σ : Fin m → Fin 2,
        (∑ τ : Fin m → Fin 2, symBasisMat m k τ * tensorPow2 m (su2Mat (su2Diag θ)) τ σ) *
          (symBasisMat m)ᴴ σ l =
        Complex.exp (Complex.I * (((m : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          (symBasisMat m k σ * (symBasisMat m)ᴴ σ l) := by
      intro σ
      have hm := congrFun hmid σ
      simp only [Matrix.mul_apply] at hm
      rw [hm, mul_assoc]
    simp_rw [hcongr, ← Finset.mul_sum]
  rw [hprod, symBasisMat_mul_conjTranspose, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hkl : k = l <;> simp [hkl]

/-- Coordinate isolation under a diagonal operator with distinct eigenvalues. -/
lemma single_mem_of_diagonal_invariant {n : ℕ} (W : Submodule ℂ (Fin n → ℂ))
    (lam : Fin n → ℂ) (hinj : Function.Injective lam)
    (hinv : ∀ v ∈ W, Matrix.diagonal lam *ᵥ v ∈ W)
    {k₀ : Fin n} {v : Fin n → ℂ} (hvW : v ∈ W) (hvk₀ : v k₀ ≠ 0) :
    Pi.single k₀ (1 : ℂ) ∈ W := by
  suffices hrec : ∀ (S : Finset (Fin n)), k₀ ∉ S →
      ∀ (w : Fin n → ℂ), w ∈ W → w k₀ ≠ 0 → (∀ j : Fin n, j ≠ k₀ → j ∉ S → w j = 0) →
        Pi.single k₀ (1 : ℂ) ∈ W by
    refine hrec (Finset.univ.erase k₀) (Finset.notMem_erase k₀ _) v hvW hvk₀ fun j hj hnot ↦ ?_
    exfalso
    exact hnot (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ w hwW hwk₀ hsupp
    have hscale := W.smul_mem (w k₀)⁻¹ hwW
    have heq : (w k₀)⁻¹ • w = Pi.single k₀ (1 : ℂ) := by
      ext j
      by_cases hjk : j = k₀
      · subst hjk
        simp [inv_mul_cancel₀ hwk₀]
      · simp [hjk, hsupp j hjk (by simp)]
    rwa [heq] at hscale
  | @insert j₀ S' hj₀_not ih =>
    intro hk₀_not w hwW hwk₀ hsupp
    have hk₀_ne_j₀ : k₀ ≠ j₀ := fun h ↦ hk₀_not (h ▸ Finset.mem_insert_self j₀ S')
    have hk₀_not_S' : k₀ ∉ S' := fun h ↦ hk₀_not (Finset.mem_insert_of_mem h)
    set w' : Fin n → ℂ := Matrix.diagonal lam *ᵥ w - lam j₀ • w
    have hw'W : w' ∈ W := W.sub_mem (hinv w hwW) (W.smul_mem (lam j₀) hwW)
    have hw'k₀ : w' k₀ ≠ 0 := by
      dsimp [w']
      simp only [Matrix.mulVec_diagonal]
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr fun heq ↦ hk₀_ne_j₀ (hinj heq)) hwk₀
    refine ih hk₀_not_S' w' hw'W hw'k₀ fun j hj_ne hj_not_S' ↦ ?_
    dsimp [w']
    simp only [Matrix.mulVec_diagonal]
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      ring
    · have hj_not_ins : j ∉ insert j₀ S' := by simp [hjj₀, hj_not_S']
      rw [hsupp j hj_ne hj_not_ins]
      ring

/-- **Every Spin-`m/2` Representation `su2SpinRep m` is Subspace-Irreducible (`W = 0`):**
    Combines diagonal weight separation at `θ₀ = 1 / (2 (m + 1))` with the Hadamard rotation
    `H = (1 / √2) !![1, -1; 1, 1] ∈ SU2Group`, whose `0`-th column `(1/√2, 1/√2)` mixes `e_0`
    with every weight vector `e_l` (`l ∈ Fin (m + 1)`). -/
theorem su2SpinRep_isSubspaceIrreducible (m : ℕ) : IsSubspaceIrreducible (su2SpinRep m) := by
  refine ⟨Nat.succ_pos m, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    -- Step 1: Distinct diagonal eigenvalues at `θ₀ = 1 / (2 * (m + 1))`
    set θ₀ : ℝ := 1 / ((2 * (m + 1) : ℕ) : ℝ)
    set lam : Fin (m + 1) → ℂ := fun k ↦
      Complex.exp (Complex.I * (((m : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ₀ : ℂ))
    have hlam_inj : Function.Injective lam := by
      intro k₁ k₂ heq
      set α₁ : ℝ := (((m : ℤ) - 2 * (k₁.1 : ℤ) : ℤ) : ℝ) * θ₀
      set α₂ : ℝ := (((m : ℤ) - 2 * (k₂.1 : ℤ) : ℤ) : ℝ) * θ₀
      have hexp1 : lam k₁ = Complex.exp ((α₁ : ℂ) * Complex.I) := by
        dsimp [lam, α₁]
        congr 1
        push_cast
        ring
      have hexp2 : lam k₂ = Complex.exp ((α₂ : ℂ) * Complex.I) := by
        dsimp [lam, α₂]
        congr 1
        push_cast
        ring
      have him : Real.sin α₁ = Real.sin α₂ := by
        rw [hexp1, hexp2] at heq
        have hi := congrArg Complex.im heq
        simpa [Complex.exp_ofReal_mul_I_im] using hi
      have hbound : ∀ k : Fin (m + 1),
          (((m : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℝ) * θ₀ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        intro k
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hk : k.1 ≤ m := Nat.le_of_lt_succ k.2
        have hden_pos : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) := by positivity
        dsimp [θ₀]
        constructor
        · rw [mul_one_div, le_div_iff₀ hden_pos]
          push_cast
          have hkR : (k.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
          nlinarith
        · rw [mul_one_div, div_le_iff₀ hden_pos]
          push_cast
          have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg _
          nlinarith
      have hα_eq : α₁ = α₂ := Real.strictMonoOn_sin.injOn (hbound k₁) (hbound k₂) him
      have hθ₀_ne : θ₀ ≠ 0 := by dsimp [θ₀]; positivity
      have hint_eq : (((m : ℤ) - 2 * (k₁.1 : ℤ) : ℤ) : ℝ) = (((m : ℤ) - 2 * (k₂.1 : ℤ) : ℤ) : ℝ) :=
        mul_right_cancel₀ hθ₀_ne hα_eq
      have hz_eq : (m : ℤ) - 2 * (k₁.1 : ℤ) = (m : ℤ) - 2 * (k₂.1 : ℤ) :=
        Int.cast_injective hint_eq
      exact Fin.ext (by omega)
    have hdiag_inv : ∀ v ∈ W, Matrix.diagonal lam *ᵥ v ∈ W := by
      intro v hv
      have hm := hW (su2Diag θ₀) v hv
      rwa [su2SpinRep_diag_apply m θ₀] at hm
    -- Step 2: Hadamard matrix `H = mkSU2 (1/√2) (-1/√2) ∈ SU2Group` has nonzero `(l, 0)` entries
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr h2_pos).ne'
    set r2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hr2_ne : r2 ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero hsqrt2_ne)
    set H : SU2Group := mkSU2 r2 (-r2) (by
      simp only [r2, Complex.star_def, map_neg, Complex.conj_ofReal]
      push_cast
      field_simp [hsqrt2_ne]
      rw [← Complex.ofReal_pow, Real.sq_sqrt h2_pos.le]
      norm_num)
    have hH_col0 : ∀ l : Fin (m + 1), (su2SpinRep m).ρ H l 0 ≠ 0 := by
      intro l
      set τ₀ : Fin m → Fin 2 := fun _ ↦ 0
      have hwt0_iff : ∀ τ : Fin m → Fin 2, bitWeight τ = 0 ↔ τ = τ₀ := by
        intro τ
        constructor
        · intro h
          have hc : (Finset.univ.filter fun r : Fin m ↦ τ r = 1).card = 0 := by
            simpa [bitWeight] using congrArg Fin.val h
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
          funext r
          exact fin2_eq_zero_of_ne_one (hc (Finset.mem_univ r))
        · rintro rfl
          apply Fin.ext
          simp [bitWeight, τ₀]
      have hten_τ₀ : ∀ σ : Fin m → Fin 2, tensorPow2 m (su2Mat H) σ τ₀ = r2 ^ m := by
        intro σ
        simp only [tensorPow2, τ₀]
        have hentry : ∀ r : Fin m, su2Mat H (σ r) 0 = r2 := by
          intro r
          generalize hx : σ r = x
          fin_cases x <;> simp [H, mkSU2, su2Mat, r2, Complex.conj_ofReal]
        simp_rw [hentry]
        simp
      change (symBasisMat m * tensorPow2 m (su2Mat H) * (symBasisMat m)ᴴ) l 0 ≠ 0
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single τ₀]
      · have hbm0 : (symBasisMat m)ᴴ τ₀ 0 = 1 := by
          simp [Matrix.conjTranspose_apply, symBasisMat, (hwt0_iff τ₀).mpr rfl]
        rw [hbm0, mul_one]
        simp_rw [hten_τ₀, symBasisMat]
        simp only [ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, card_bitWeight_eq_choose]
        have hchoose_ne : (Nat.choose m l.1 : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ l.2)).ne'
        have hsqrt_ne : (Real.sqrt (Nat.choose m l.1) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ l.2)))).ne'
        exact mul_ne_zero hchoose_ne (mul_ne_zero (one_div_ne_zero hsqrt_ne) (pow_ne_zero m hr2_ne))
      · intro τ _ hτ_ne
        have hnw : ¬ bitWeight τ = 0 := fun hw ↦ hτ_ne ((hwt0_iff τ).mp hw)
        simp only [Matrix.conjTranspose_apply, symBasisMat, hnw, ↓reduceIte, star_zero, mul_zero]
      · intro hτ₀
        exact absurd (Finset.mem_univ τ₀) hτ₀
    -- Step 3: Pick `v ∈ W`, `v ≠ 0` -> `e_{k₀} ∈ W` -> `e_0 ∈ W` -> `∀ l, e_l ∈ W` -> `W = ⊤`
    have hmul_single : ∀ (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (a b : Fin (m + 1)),
        (A *ᵥ Pi.single b (1 : ℂ)) a = A a b := by
      intro A a b
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex_k₀ : ∃ k₀ : Fin (m + 1), v k₀ ≠ 0 := by
      by_contra hall
      simp only [not_exists, Decidable.not_not] at hall
      exact hv_ne (funext hall)
    rcases hex_k₀ with ⟨k₀, hvk₀⟩
    have he_k₀ : Pi.single k₀ (1 : ℂ) ∈ W :=
      single_mem_of_diagonal_invariant W lam hlam_inj hdiag_inv hvW hvk₀
    have hw₀_mem : (su2SpinRep m).ρ H⁻¹ *ᵥ Pi.single k₀ (1 : ℂ) ∈ W :=
      hW H⁻¹ _ he_k₀
    have hw₀_0 : ((su2SpinRep m).ρ H⁻¹ *ᵥ Pi.single k₀ (1 : ℂ)) 0 ≠ 0 := by
      rw [(su2SpinRep m).ρ_inv H, hmul_single, Matrix.conjTranspose_apply]
      exact star_ne_zero.mpr (hH_col0 k₀)
    have he_0 : Pi.single (0 : Fin (m + 1)) (1 : ℂ) ∈ W :=
      single_mem_of_diagonal_invariant W lam hlam_inj hdiag_inv hw₀_mem hw₀_0
    have hw_all_mem : (su2SpinRep m).ρ H *ᵥ Pi.single (0 : Fin (m + 1)) (1 : ℂ) ∈ W :=
      hW H _ he_0
    have he_all : ∀ l : Fin (m + 1), Pi.single l (1 : ℂ) ∈ W := by
      intro l
      refine single_mem_of_diagonal_invariant W lam hlam_inj hdiag_inv hw_all_mem ?_
      rw [hmul_single]
      exact hH_col0 l
    rw [eq_top_iff]
    intro u _
    have hu_sum : u = ∑ l : Fin (m + 1), u l • Pi.single l (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hu_sum]
    exact Submodule.sum_mem W fun l _ ↦ W.smul_mem (u l) (he_all l)

/-- **Chebyshev Trace Formula for `su2SpinRep m` (`su2SpinRep_char_eq_chebyshev`, `W = 0`):**
    For every `g ∈ SU2Group` and every `m : ℕ`, `(su2SpinRep m).char g` equals the `m`-th rescaled
    Chebyshev polynomial of the second kind `(Polynomial.Chebyshev.S ℝ m).eval (2 * (su2Mat g 0 0).re)`. -/
theorem su2SpinRep_char_eq_chebyshev (m : ℕ) (g : SU2Group) :
    (su2SpinRep m).char g =
      (((Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * (su2Mat g 0 0).re) : ℝ) : ℂ) := by
  -- Step 1: On `su2Diag θ`, `∑_{k=0}^m exp(i (m - 2k) θ) = (S ℝ m).eval (2 cos θ)`
  have hdiag_cheb : ∀ (n : ℕ) (θ : ℝ),
      (∑ k : Fin (n + 1),
        Complex.exp (Complex.I * (((n : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
      (((Polynomial.Chebyshev.S ℝ (n : ℤ)).eval (2 * Real.cos θ) : ℝ) : ℂ) := by
    intro n
    refine Nat.strong_induction_on n fun M ihM θ ↦ ?_
    match M with
    | 0 => simp
    | 1 =>
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      have h0 : Complex.exp (Complex.I * ((((1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      have h1 : Complex.exp (Complex.I * ((((1 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [h0, h1, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Nat.cast_one, Polynomial.Chebyshev.S_one, eval_X]
      push_cast
      ring
    | M' + 2 =>
      have ih0 := ihM M' (by omega) θ
      have ih1 := ihM (M' + 1) (by omega) θ
      have hrec_exp :
          (((2 * Real.cos θ : ℝ) : ℂ)) *
            (∑ k : Fin (M' + 2),
              Complex.exp (Complex.I * ((((M' + 1 : ℕ) : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) -
          (∑ j : Fin (M' + 1),
            Complex.exp (Complex.I * (((M' : ℤ) - 2 * (j.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
          ∑ k : Fin (M' + 3),
            Complex.exp (Complex.I * ((((M' + 2 : ℕ) : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
        have h2cos : (((2 * Real.cos θ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) := by
          have hc1 : Complex.exp (Complex.I * (θ : ℂ)) =
              (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
            rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          have hc2 : Complex.exp (-(Complex.I * (θ : ℂ))) =
              (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
            have hneg : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Real.cos_neg, Real.sin_neg]
            push_cast
            ring
          rw [hc1, hc2]
          push_cast
          ring
        rw [h2cos, add_mul, Finset.mul_sum, Finset.mul_sum]
        have hshift_up :
            (∑ k : Fin (M' + 2), Complex.exp (Complex.I * (θ : ℂ)) *
              Complex.exp (Complex.I * ((((M' + 1 : ℕ) : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
            ∑ k : Fin (M' + 2),
              Complex.exp (Complex.I * ((((M' + 2 : ℕ) : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hshift_dn :
            (∑ k : Fin (M' + 2), Complex.exp (-(Complex.I * (θ : ℂ))) *
              Complex.exp (Complex.I * ((((M' + 1 : ℕ) : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
            ∑ k : Fin (M' + 2),
              Complex.exp (Complex.I * (((M' : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [hshift_up, hshift_dn]
        have hrhs :
            (∑ k : Fin (M' + 3),
              Complex.exp (Complex.I * ((((M' + 2 : ℕ) : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
            (∑ k : Fin (M' + 2),
              Complex.exp (Complex.I * ((((M' + 2 : ℕ) : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) +
            Complex.exp (Complex.I * ((((M' + 2 : ℕ) : ℤ) - 2 * ((M' + 2 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
        have hdn_split :
            (∑ k : Fin (M' + 2),
              Complex.exp (Complex.I * (((M' : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) =
            (∑ j : Fin (M' + 1),
              Complex.exp (Complex.I * (((M' : ℤ) - 2 * (j.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) +
            Complex.exp (Complex.I * (((M' : ℤ) - 2 * ((M' + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
        have hlast_eq :
            Complex.exp (Complex.I * (((M' : ℤ) - 2 * ((M' + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * ((((M' + 2 : ℕ) : ℤ) - 2 * ((M' + 2 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          congr 1
          push_cast
          ring
        rw [hdn_split, hrhs, hlast_eq]
        ring
      rw [← hrec_exp, ih1, ih0]
      have hcheb_rec :
          (Polynomial.Chebyshev.S ℝ (((M' + 2 : ℕ) : ℤ))).eval (2 * Real.cos θ) =
            (2 * Real.cos θ) * (Polynomial.Chebyshev.S ℝ (((M' + 1 : ℕ) : ℤ))).eval (2 * Real.cos θ) -
              (Polynomial.Chebyshev.S ℝ (M' : ℤ)).eval (2 * Real.cos θ) := by
        have hs := Polynomial.Chebyshev.S_add_two ℝ (M' : ℤ)
        have hcast : ((M' : ℤ) + 2) = ((M' + 2 : ℕ) : ℤ) := by omega
        have hcast1 : ((M' : ℤ) + 1) = ((M' + 1 : ℕ) : ℤ) := by omega
        rw [hcast, hcast1] at hs
        have hev := congrArg (Polynomial.eval (2 * Real.cos θ)) hs
        simpa only [eval_sub, eval_mul, eval_X] using hev
      rw [hcheb_rec]
      push_cast
      ring
  -- Step 2: Conjugate arbitrary `g ∈ SU2Group` to `su2Diag θ` via `su2_exists_conj_diag`
  obtain ⟨hx_lo, hx_hi, _, v, hv⟩ := su2_exists_conj_diag g
  have hchar_conj : (su2SpinRep m).char (v⁻¹ * g * v) = (su2SpinRep m).char g := by
    unfold ContUnitaryRep.char
    rw [(su2SpinRep m).ρ_mul, (su2SpinRep m).ρ_mul, Matrix.trace_mul_comm]
    rw [← Matrix.mul_assoc, ← (su2SpinRep m).ρ_mul, mul_inv_cancel, (su2SpinRep m).ρ_one,
      Matrix.one_mul]
  rw [← hchar_conj, hv]
  unfold ContUnitaryRep.char
  rw [su2SpinRep_diag_apply, Matrix.trace_diagonal, hdiag_cheb m (Real.arccos (su2Mat g 0 0).re),
    Real.cos_arccos hx_lo hx_hi]

/-- Continuous unitary representations separate points on `SU2Group` (already at `m = 1`). -/
theorem su2Group_unitaryRepsSeparatePoints : UnitaryRepsSeparatePoints SU2Group := by
  let Rfund : ContUnitaryRep SU2Group 2 :=
    { ρ := su2Mat
      ρ_one := su2Mat_one
      ρ_mul := su2Mat_mul
      ρ_unitary := su2Mat_unitary
      ρ_cont := su2Mat_continuous_entry }
  intro g₁ g₂ hne
  have hmat_ne : su2Mat g₁ ≠ su2Mat g₂ := fun h ↦
    hne (Subtype.ext (Subtype.ext h))
  by_contra hall
  simp only [not_exists] at hall
  apply hmat_ne
  ext i j
  exact Decidable.not_not.mp (hall 2 Rfund i j)

/-- Monicity and degree `m` of `Polynomial.Chebyshev.S ℝ m` (`m : ℕ`), showing `{S ℝ m | m : ℕ}`
    spans all of `Polynomial ℝ`. -/
lemma chebyshev_S_natDegree_and_monic :
    ∀ m : ℕ, (Polynomial.Chebyshev.S ℝ (m : ℤ)).Monic ∧
      (Polynomial.Chebyshev.S ℝ (m : ℤ)).natDegree = m := by
  intro m
  refine Nat.strong_induction_on m fun m ih ↦ ?_
  match m with
  | 0 =>
    simp [monic_one]
  | 1 =>
    simp [monic_X]
  | k + 2 =>
    obtain ⟨_, hd0⟩ := ih k (by omega)
    obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
    have hs : Polynomial.Chebyshev.S ℝ (((k + 2 : ℕ) : ℤ)) =
        X * Polynomial.Chebyshev.S ℝ (((k + 1 : ℕ) : ℤ)) - Polynomial.Chebyshev.S ℝ (k : ℤ) := by
      have h0 := Polynomial.Chebyshev.S_add_two ℝ (k : ℤ)
      have hc2 : ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) := by omega
      have hc1 : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by omega
      rwa [hc2, hc1] at h0
    rw [hs]
    have hmonX : (X * Polynomial.Chebyshev.S ℝ (((k + 1 : ℕ) : ℤ))).Monic :=
      monic_X.mul hm1
    have hdegX : (X * Polynomial.Chebyshev.S ℝ (((k + 1 : ℕ) : ℤ))).natDegree = k + 2 := by
      rw [natDegree_mul monic_X.ne_zero hm1.ne_zero, natDegree_X, hd1]
      omega
    have hlt : (Polynomial.Chebyshev.S ℝ (k : ℤ)).natDegree <
        (X * Polynomial.Chebyshev.S ℝ (((k + 1 : ℕ) : ℤ))).natDegree := by
      omega
    exact ⟨hmonX.sub_of_left (Polynomial.degree_lt_degree hlt),
      by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hdegX]⟩

lemma polynomial_mem_span_chebyshev_S (P : ℝ[X]) :
    P ∈ Submodule.span ℝ (Set.range fun m : ℕ ↦ Polynomial.Chebyshev.S ℝ (m : ℤ)) := by
  suffices hdeg : ∀ N : ℕ, ∀ Q : ℝ[X], Q.natDegree ≤ N →
      Q ∈ Submodule.span ℝ (Set.range fun m : ℕ ↦ Polynomial.Chebyshev.S ℝ (m : ℤ)) from
    hdeg P.natDegree P le_rfl
  intro N
  induction N with
  | zero =>
    intro Q hQ
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)]
    have h1 : (1 : ℝ[X]) ∈ Submodule.span ℝ (Set.range fun m : ℕ ↦ Polynomial.Chebyshev.S ℝ (m : ℤ)) :=
      Submodule.subset_span ⟨0, by simp⟩
    have hsm : Q.coeff 0 • (1 : ℝ[X]) = Polynomial.C (Q.coeff 0) := by simp [Algebra.smul_def]
    rw [← hsm]
    exact Submodule.smul_mem _ _ h1
  | succ N ih =>
    intro Q hQ
    by_cases hle : Q.natDegree ≤ N
    · exact ih Q hle
    · have hdegQ : Q.natDegree = N + 1 := by omega
      obtain ⟨hmonS, hdegS⟩ := chebyshev_S_natDegree_and_monic (N + 1)
      set c : ℝ := Q.leadingCoeff
      set S₁ : ℝ[X] := Polynomial.Chebyshev.S ℝ (((N + 1 : ℕ) : ℤ))
      set R : ℝ[X] := Q - c • S₁
      have hR_deg : R.natDegree ≤ N := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        dsimp [R]
        rw [coeff_sub, coeff_smul, smul_eq_mul]
        by_cases hk_eq : k = N + 1
        · subst hk_eq
          have hQ_lead : Q.coeff (N + 1) = c := by
            rw [← hdegQ]
            exact Polynomial.coeff_natDegree
          have hS_lead : S₁.coeff (N + 1) = 1 := by
            rw [← hdegS, Polynomial.coeff_natDegree]
            exact hmonS.leadingCoeff
          rw [hQ_lead, hS_lead, mul_one, sub_self]
        · have hk_gt : N + 1 < k := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : S₁.natDegree < k),
            mul_zero, sub_zero]
      have hR_mem : R ∈ Submodule.span ℝ (Set.range fun m : ℕ ↦ Polynomial.Chebyshev.S ℝ (m : ℤ)) :=
        ih R hR_deg
      have hS_mem : c • S₁ ∈
          Submodule.span ℝ (Set.range fun m : ℕ ↦ Polynomial.Chebyshev.S ℝ (m : ℤ)) :=
        Submodule.smul_mem _ c (Submodule.subset_span ⟨N + 1, rfl⟩)
      have hQ_eq : Q = R + c • S₁ := by
        dsimp [R]; abel
      rw [hQ_eq]
      exact Submodule.add_mem _ hR_mem hS_mem

/-- **Weyl Class-Angle Integration Theorem on `SU2Group` (`su2_probHaar_class_integral_eq_weyl`, `W = 0`):**
    For every continuous function `f : ℝ → ℂ`, integrating `g ↦ f((su2Mat g).trace.re)` with respect
    to normalized Haar measure `probHaar SU2Group` equals the Weyl integral
    `(2 / π) ∫_0^π f(2 cos θ) sin² θ dθ`. -/
theorem su2_probHaar_class_integral_eq_weyl (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ g : SU2Group, f (su2Mat g).trace.re ∂(probHaar SU2Group)) =
      ((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
  -- Step 1: Prove the real version first for every `S ℝ m`, hence for every `P : ℝ[X]`, hence for every `h : C(Icc (-2) 2, ℝ)`.
  have htr_eq : ∀ g : SU2Group, (su2Mat g).trace.re = 2 * (su2Mat g 0 0).re := by
    intro g
    obtain ⟨_, _, htr, _⟩ := su2_exists_conj_diag g
    rw [htr, Complex.ofReal_re]
  have htr_mem : ∀ g : SU2Group, (su2Mat g).trace.re ∈ Set.Icc (-2 : ℝ) 2 := by
    intro g
    obtain ⟨hlo, hhi, _, _⟩ := su2_exists_conj_diag g
    rw [htr_eq g]
    exact ⟨by linarith, by linarith⟩
  have htr_cont : Continuous (fun g : SU2Group ↦ (su2Mat g).trace.re) := by
    simp_rw [htr_eq]
    exact continuous_const.mul (Complex.continuous_re.comp (su2Mat_continuous_entry 0 0))
  have hcheb_int : ∀ m : ℕ,
      (∫ g : SU2Group, (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (su2Mat g).trace.re ∂(probHaar SU2Group)) =
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
          (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ) * Real.sin θ ^ 2 := by
    intro m
    -- Haar side via `su2SpinRep_char_eq_chebyshev` and Schur orthogonality against `su2SpinRep 0`!
    have hhaar :
        (∫ g : SU2Group, (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (su2Mat g).trace.re ∂(probHaar SU2Group)) =
          if m = 0 then 1 else 0 := by
      have hchar_re : ∀ g : SU2Group,
          (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (su2Mat g).trace.re = ((su2SpinRep m).char g).re := by
        intro g
        rw [htr_eq g, su2SpinRep_char_eq_chebyshev m g, Complex.ofReal_re]
      simp_rw [hchar_re]
      by_cases hm0 : m = 0
      · subst hm0
        have hc0 : ∀ g : SU2Group, ((su2SpinRep 0).char g).re = 1 := by
          intro g
          rw [su2SpinRep_char_eq_chebyshev 0 g]
          simp
        simp_rw [hc0]
        simp
      · have hno_inter : ∀ M : Matrix (Fin (m + 1)) (Fin 1) ℂ,
            (∀ h : SU2Group, (su2SpinRep m).ρ h * M = M * (su2SpinRep 0).ρ h) → M = 0 :=
          schur_intertwiner_zero (su2SpinRep m) (su2SpinRep 0)
            (su2SpinRep_isSubspaceIrreducible m) (su2SpinRep_isSubspaceIrreducible 0)
            (not_isEquivRep_of_ne_dim _ _ (by omega))
        have horth := schur_character_orthog (su2SpinRep m) (su2SpinRep 0) hno_inter
        have hchar0 : ∀ g : SU2Group, (su2SpinRep 0).char g = 1 := by
          intro g
          rw [su2SpinRep_char_eq_chebyshev 0 g]
          simp
        simp_rw [hchar0, map_one, mul_one] at horth
        have hre_int :
            (∫ g : SU2Group, ((su2SpinRep m).char g).re ∂(probHaar SU2Group)) =
              (∫ g : SU2Group, (su2SpinRep m).char g ∂(probHaar SU2Group)).re := by
          have hint : Integrable (su2SpinRep m).char (probHaar SU2Group) :=
            ((su2SpinRep m).continuous_char).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          exact Complex.reCLM.integral_comp_comm hint
        simp only [hm0, ↓reduceIte]
        rw [hre_int, horth, Complex.zero_re]
    -- Weyl side via `Polynomial.Chebyshev.S_two_mul_real_cos` and `su2_weyl_char_orthonormal m 0`!
    have hweyl :
        (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi,
          (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ) * Real.sin θ ^ 2) =
          if m = 0 then 1 else 0 := by
      have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
          (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ) * Real.sin θ ^ 2) =
          ∫ θ in (0 : ℝ)..Real.pi, su2ReducedChar m θ * su2ReducedChar 0 θ := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        unfold su2ReducedChar
        calc (Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ) * Real.sin θ ^ 2
            = ((Polynomial.Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ) * Real.sin θ) * Real.sin θ := by ring
          _ = Real.sin (((m : ℤ) + 1) * θ) * Real.sin (((0 + 1 : ℕ) : ℝ) * θ) := by
                rw [Polynomial.Chebyshev.S_two_mul_real_cos]
                simp
          _ = Real.sin (((m + 1 : ℕ) : ℝ) * θ) * Real.sin (((0 + 1 : ℕ) : ℝ) * θ) := by
                congr 2; push_cast; ring
      rw [hcongr]
      exact su2_weyl_char_orthonormal m 0
    rw [hhaar, hweyl]
  have hpoly_int : ∀ P : ℝ[X],
      (∫ g : SU2Group, P.eval (su2Mat g).trace.re ∂(probHaar SU2Group)) =
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, P.eval (2 * Real.cos θ) * Real.sin θ ^ 2 := by
    intro P
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (polynomial_mem_span_chebyshev_S P)
    · rintro Q ⟨m, rfl⟩
      exact hcheb_int m
    · simp
    · intro Q₁ Q₂ _ _ ih₁ ih₂
      simp only [Polynomial.eval_add, add_mul]
      have hi1 : Integrable (fun g : SU2Group ↦ Q₁.eval (su2Mat g).trace.re) (probHaar SU2Group) :=
        ((Q₁.continuous.comp htr_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hi2 : Integrable (fun g : SU2Group ↦ Q₂.eval (su2Mat g).trace.re) (probHaar SU2Group) :=
        ((Q₂.continuous.comp htr_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hw1 : IntervalIntegrable (fun θ : ℝ ↦ Q₁.eval (2 * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
      have hw2 : IntervalIntegrable (fun θ : ℝ ↦ Q₂.eval (2 * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
      rw [MeasureTheory.integral_add hi1 hi2, intervalIntegral.integral_add hw1 hw2, mul_add, ih₁, ih₂]
    · intro c Q _ ih
      simp only [Polynomial.eval_smul, smul_eq_mul, mul_assoc]
      rw [MeasureTheory.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_assoc,
        mul_comm (2 / Real.pi) c, mul_assoc, ih]
  -- Step 2: Uniform Stone–Weierstrass closure on `[-2, 2]` extends `hpoly_int` to every `h : ℝ → ℝ` continuous!
  have hreal_int : ∀ (h : ℝ → ℝ), Continuous h →
      (∫ g : SU2Group, h (su2Mat g).trace.re ∂(probHaar SU2Group)) =
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, h (2 * Real.cos θ) * Real.sin θ ^ 2 := by
    intro h hh
    set I2 : Set ℝ := Set.Icc (-2 : ℝ) 2
    let hRestr : C(I2, ℝ) := (ContinuousMap.mk h hh).restrict I2
    have hclos : (polynomialFunctions I2).topologicalClosure = ⊤ :=
      polynomialFunctions.topologicalClosure I2
    have hmem : hRestr ∈ (polynomialFunctions I2).topologicalClosure := by
      rw [hclos]; trivial
    by_contra hne
    set diff : ℝ := |(∫ g : SU2Group, h (su2Mat g).trace.re ∂(probHaar SU2Group)) -
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, h (2 * Real.cos θ) * Real.sin θ ^ 2|
    have hdiff_pos : 0 < diff := abs_pos.mpr (sub_ne_zero.mpr hne)
    rcases Metric.mem_closure_iff.mp hmem (diff / 3) (by linarith) with ⟨q, ⟨P, _, hP⟩, hdist⟩
    rw [dist_eq_norm] at hdist
    have hpt : ∀ x : ℝ, (hx : x ∈ I2) → |h x - P.eval x| ≤ ‖hRestr - q‖ := by
      intro x hx
      have hval : (hRestr - q) ⟨x, hx⟩ = h x - P.eval x := by
        have hq : q ⟨x, hx⟩ = P.eval x := by
          rw [← hP]
          rfl
        simp [hRestr, hq]
      rw [← hval]
      exact ContinuousMap.norm_coe_le_norm (hRestr - q) ⟨x, hx⟩
    have hhaar_diff :
        |(∫ g : SU2Group, h (su2Mat g).trace.re ∂(probHaar SU2Group)) -
          (∫ g : SU2Group, P.eval (su2Mat g).trace.re ∂(probHaar SU2Group))| ≤ ‖hRestr - q‖ := by
      have hi1 : Integrable (fun g : SU2Group ↦ h (su2Mat g).trace.re) (probHaar SU2Group) :=
        (hh.comp htr_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun g : SU2Group ↦ P.eval (su2Mat g).trace.re) (probHaar SU2Group) :=
        (P.continuous.comp htr_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← MeasureTheory.integral_sub hi1 hi2, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hle_const : (∫ g : SU2Group, ‖h (su2Mat g).trace.re - P.eval (su2Mat g).trace.re‖ ∂(probHaar SU2Group)) ≤
          ∫ _g : SU2Group, ‖hRestr - q‖ ∂(probHaar SU2Group) := by
        refine MeasureTheory.integral_mono ((hi1.sub hi2).norm) (integrable_const _) fun g ↦ ?_
        simpa [Real.norm_eq_abs] using hpt _ (htr_mem g)
      simpa using hle_const
    have hweyl_diff :
        |(2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, h (2 * Real.cos θ) * Real.sin θ ^ 2) -
          (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, P.eval (2 * Real.cos θ) * Real.sin θ ^ 2)| ≤
          ‖hRestr - q‖ := by
      rw [← mul_sub]
      have hw1 : IntervalIntegrable (fun θ : ℝ ↦ h (2 * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
      have hw2 : IntervalIntegrable (fun θ : ℝ ↦ P.eval (2 * Real.cos θ) * Real.sin θ ^ 2) volume 0 Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
      rw [← intervalIntegral.integral_sub hw1 hw2, abs_mul,
        abs_of_pos (div_pos (by norm_num) Real.pi_pos)]
      have hcos_mem : ∀ θ : ℝ, 2 * Real.cos θ ∈ I2 := fun θ ↦
        ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
      have hint_le :
          |∫ θ in (0 : ℝ)..Real.pi,
            (h (2 * Real.cos θ) * Real.sin θ ^ 2 - P.eval (2 * Real.cos θ) * Real.sin θ ^ 2)| ≤
            ∫ θ in (0 : ℝ)..Real.pi, ‖hRestr - q‖ * Real.sin θ ^ 2 := by
        refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
        refine intervalIntegral.integral_mono_on Real.pi_pos.le
          ((hw1.sub hw2).abs) (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi) fun θ _ ↦ ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin θ))]
        exact mul_le_mul_of_nonneg_right (hpt _ (hcos_mem θ)) (sq_nonneg (Real.sin θ))
      have hmul_le := mul_le_mul_of_nonneg_left hint_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)
      rw [intervalIntegral.integral_const_mul, ← mul_assoc,
        mul_comm (2 / Real.pi) ‖hRestr - q‖, mul_assoc, su2_weyl_measure_normalized, mul_one] at hmul_le
      exact hmul_le
    rw [hpoly_int P] at hhaar_diff
    have htri : diff ≤ |(∫ g : SU2Group, h (su2Mat g).trace.re ∂(probHaar SU2Group)) -
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, P.eval (2 * Real.cos θ) * Real.sin θ ^ 2| +
      |(2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, h (2 * Real.cos θ) * Real.sin θ ^ 2) -
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, P.eval (2 * Real.cos θ) * Real.sin θ ^ 2| := by
      dsimp [diff]
      have := abs_sub_le
        (∫ g : SU2Group, h (su2Mat g).trace.re ∂(probHaar SU2Group))
        ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, P.eval (2 * Real.cos θ) * Real.sin θ ^ 2)
        ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, h (2 * Real.cos θ) * Real.sin θ ^ 2)
      rwa [abs_sub_comm ((2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, P.eval (2 * Real.cos θ) * Real.sin θ ^ 2)] at this
    linarith
  -- Step 3: Combine `Re f` and `Im f` to obtain `f : ℝ → ℂ`.
  have hre := hreal_int (fun x ↦ (f x).re) (Complex.continuous_re.comp hf)
  have him := hreal_int (fun x ↦ (f x).im) (Complex.continuous_im.comp hf)
  have hintG : Integrable (fun g : SU2Group ↦ f (su2Mat g).trace.re) (probHaar SU2Group) :=
    (hf.comp htr_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintW : IntervalIntegrable (fun θ : ℝ ↦ f (2 * Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ))
      volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi
  apply Complex.ext
  · have h1 : (∫ g : SU2Group, f (su2Mat g).trace.re ∂(probHaar SU2Group)).re =
        ∫ g : SU2Group, (f (su2Mat g).trace.re).re ∂(probHaar SU2Group) :=
      (Complex.reCLM.integral_comp_comm hintG).symm
    have h2 : (((2 / Real.pi : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)).re =
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (f (2 * Real.cos θ)).re * Real.sin θ ^ 2 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      have hcomm : (∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)).re =
          ∫ θ in (0 : ℝ)..Real.pi, (f (2 * Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)).re :=
        (Complex.reCLM.intervalIntegral_comp_comm hintW).symm
      rw [hcomm]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [h1, h2, hre]
  · have h1 : (∫ g : SU2Group, f (su2Mat g).trace.re ∂(probHaar SU2Group)).im =
        ∫ g : SU2Group, (f (su2Mat g).trace.re).im ∂(probHaar SU2Group) :=
      (Complex.imCLM.integral_comp_comm hintG).symm
    have h2 : (((2 / Real.pi : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)).im =
        (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, (f (2 * Real.cos θ)).im * Real.sin θ ^ 2 := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      congr 1
      have hcomm : (∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)).im =
          ∫ θ in (0 : ℝ)..Real.pi, (f (2 * Real.cos θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)).im :=
        (Complex.imCLM.intervalIntegral_comp_comm hintW).symm
      rw [hcomm]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [h1, h2, him]

#print axioms schur_intertwiner_zero
#print axioms isSubspaceIrreducible_iff_isSchurIrreducible
#print axioms peter_weyl_uniform_dense
#print axioms peter_weyl_L2_orthogonal_eq_zero
#print axioms su2_exists_conj_diag
#print axioms su2SpinRep_isSubspaceIrreducible
#print axioms su2SpinRep_char_eq_chebyshev
#print axioms su2Group_unitaryRepsSeparatePoints
#print axioms su2_probHaar_class_integral_eq_weyl

end SU2SpinAndWeyl

end

end Aperanton.PeterWeylSU2
