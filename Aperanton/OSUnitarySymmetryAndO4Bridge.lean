/-
  Aperanton/OSUnitarySymmetryAndO4Bridge.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Pillar I.3:
    Zero-Sorry Lean 4 Mechanization of:
      1. Non-Asymptotic Log-Dressed Symanzik Anisotropy Decay Along `decimationScaling13`,
         Unitary Symmetry Lifting `osUnitary` Through `osNullSubmodule` and `UniformSpace.Completion`
         Commuting Identically With `osSemigroup`, and Faithful `SpatialO3` Action on `vec3MassiveOSData`;
      2. Repaired Type-Coupled Bridge (`continuum_o4_of_symanzik_rot35_decay` and
         `lattice_schwinger_o4_of_symanzik_rot35_bound`) Welding Symanzik Rotation Decay Directly
         to `ContinuumO4Restoration4D.continuum_o4_of_perm_and_rot01` and `latticeSchwinger` on
         `OffDiagSchwartzSubmodule n` (fixing Audit Flaw `w45 F1`).

  Serves: `DOCS/III-TETRASTYLON-THE-REPAIRED-PILLAR-SUITES-CONTINUUM-SYNTHESIS-AND-DEURING-CLOSURE-PREREGISTRATION.md`
          (staked strictly before this file at commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.CentrelessCrossoverWeld
import Aperanton.SymanzikImprovedPropagator4D
import Aperanton.ContinuumO4Restoration4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

open Filter Set Topology Finset Matrix
open scoped RealInnerProductSpace
open Aperanton Aperanton.Hurwitz24CellSphericalDesign Aperanton.SymanzikImprovedPropagator4D

namespace Aperanton.OSUnitarySymmetryAndO4Bridge

noncomputable section
/-! ## Section 1. Symanzik Anisotropy Decay and Continuum `O(4)` Restoration -/

/-- **Log-Dressed Symanzik Anisotropy Decay Along `decimationScaling13`
    (`symanzik_log_anisotropy_tendsto_zero_decimation13`):**
    Along `a_m = a_UV / 13^m` (`a_UV > 0`), for ANY perturbative logarithm power `p : ℕ`
    and `C ≥ 0`, `δ_m = C * a_m^2 * ((m + 1) * log 13)^p` obeys the explicit non-asymptotic
    geometric bound `13 * C * a_UV^2 * (max(p, 1) / e)^p * (1 / 13)^m` and tends to `0`. -/
theorem symanzik_log_anisotropy_tendsto_zero_decimation13
    (a_UV : ℝ) (ha : 0 < a_UV) (β : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (p : ℕ) :
    let δ : ℕ → ℝ := fun m ↦
      C * ((SwapDefectSpine.decimationScaling13 a_UV ha β).a m) ^ 2 *
        (((m + 1 : ℕ) : ℝ) * Real.log 13) ^ p
    let K_p : ℝ := 13 * C * a_UV ^ 2 * (((max p 1 : ℕ) : ℝ) / Real.exp 1) ^ p
    (∀ m : ℕ, 0 ≤ δ m) ∧
    (∀ m : ℕ, δ m ≤ K_p * (1 / 13 : ℝ) ^ m) ∧
    Tendsto δ atTop (𝓝 0) := by
  intro δ K_p
  have hlog13 : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hnn : ∀ m : ℕ, 0 ≤ δ m := by
    intro m
    dsimp only [δ]
    have hm1 : 0 ≤ ((m + 1 : ℕ) : ℝ) * Real.log 13 :=
      mul_nonneg (Nat.cast_nonneg _) hlog13.le
    positivity
  have hbd : ∀ m : ℕ, δ m ≤ K_p * (1 / 13 : ℝ) ^ m := by
    intro m
    have ha_eq : (SwapDefectSpine.decimationScaling13 a_UV ha β).a m =
        a_UV / (13 : ℝ) ^ m := rfl
    rcases Nat.eq_zero_or_pos p with rfl | hp_pos
    · dsimp only [δ, K_p]
      rw [ha_eq, pow_zero, mul_one, pow_zero, mul_one]
      have h13_ge : ((13 : ℝ) ^ m) ≤ ((13 : ℝ) ^ m) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (13 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      have h13_pos : 0 < (13 : ℝ) ^ m := pow_pos (by norm_num) m
      have hdiv_le : a_UV ^ 2 / ((13 : ℝ) ^ m) ^ 2 ≤ a_UV ^ 2 / (13 : ℝ) ^ m :=
        div_le_div_of_nonneg_left (sq_nonneg a_UV) h13_pos h13_ge
      have h1_le_13 : a_UV ^ 2 / (13 : ℝ) ^ m ≤ 13 * a_UV ^ 2 * (1 / 13 : ℝ) ^ m := by
        have hpos : 0 ≤ a_UV ^ 2 * ((13 : ℝ) ^ m)⁻¹ := by positivity
        rw [div_eq_mul_inv, one_div, inv_pow, mul_assoc]
        linarith [hpos]
      calc C * (a_UV / (13 : ℝ) ^ m) ^ 2
          = C * (a_UV ^ 2 / ((13 : ℝ) ^ m) ^ 2) := by rw [div_pow]
        _ ≤ C * (13 * a_UV ^ 2 * (1 / 13 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left (le_trans hdiv_le h1_le_13) hC
        _ = 13 * C * a_UV ^ 2 * (1 / 13 : ℝ) ^ m := by ring
    · have hmax : max p 1 = p := max_eq_left (Nat.succ_le_of_lt hp_pos)
      have hp_real : 0 < (p : ℝ) := Nat.cast_pos.mpr hp_pos
      set x : ℝ := (13 : ℝ) ^ (m + 1)
      have hx1 : 1 < x := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero m)
      have hlog_x : Real.log x = ((m + 1 : ℕ) : ℝ) * Real.log 13 := by
        dsimp only [x]
        rw [Real.log_pow]
      have hkill := log_pow_div_self_le hp_real hx1
      rw [Real.rpow_natCast, Real.rpow_natCast, hlog_x] at hkill
      have hx_pos : 0 < x := lt_trans zero_lt_one hx1
      have hlog_le : (((m + 1 : ℕ) : ℝ) * Real.log 13) ^ p ≤
          ((p : ℝ) / Real.exp 1) ^ p * x := (div_le_iff₀ hx_pos).mp hkill
      dsimp only [δ, K_p]
      rw [ha_eq, hmax]
      have h13m_ne : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
      calc C * (a_UV / (13 : ℝ) ^ m) ^ 2 * (((m + 1 : ℕ) : ℝ) * Real.log 13) ^ p
          ≤ C * (a_UV / (13 : ℝ) ^ m) ^ 2 * (((p : ℝ) / Real.exp 1) ^ p * x) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 13 * C * a_UV ^ 2 * ((p : ℝ) / Real.exp 1) ^ p * (1 / 13 : ℝ) ^ m := by
            dsimp only [x]
            rw [pow_succ, one_div, inv_pow]
            field_simp [h13m_ne]
            ring
  have htend0 : Tendsto (fun m : ℕ ↦ K_p * (1 / 13 : ℝ) ^ m) atTop (𝓝 0) := by
    have hg : Tendsto (fun m : ℕ ↦ (1 / 13 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.mul hg
  exact ⟨hnn, hbd, squeeze_zero hnn hbd htend0⟩

/-- **Continuum `O(4)` Invariance Restoration (`continuum_o4_invariance_of_symanzik_decay`):**
    If `n`-point lattice correlators `S_lat m` converge pointwise to `S_cont` and satisfy
    `|S_lat m (R · X) - S_lat m X| ≤ C_X * δ_m` with `δ_m → 0` for every `4 × 4` orthogonal
    matrix `R` (`Rᵀ * R = 1`), then `S_cont` is exactly `O(4)`-invariant. -/
theorem continuum_o4_invariance_of_symanzik_decay {n : ℕ}
    (S_lat : ℕ → (Fin n → Euclid4) → ℝ) (S_cont : (Fin n → Euclid4) → ℝ)
    (C_X : (Fin n → Euclid4) → ℝ) (δ : ℕ → ℝ)
    (hlim : ∀ X : Fin n → Euclid4, Tendsto (fun m : ℕ ↦ S_lat m X) atTop (𝓝 (S_cont X)))
    (hδ0 : Tendsto δ atTop (𝓝 0))
    (haniso : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 →
      ∀ (X : Fin n → Euclid4) (m : ℕ),
        |S_lat m (fun j ↦ R.mulVec (X j)) - S_lat m X| ≤ C_X X * δ m) :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 →
      ∀ X : Fin n → Euclid4, S_cont (fun j ↦ R.mulVec (X j)) = S_cont X := by
  intro R hR X
  set RX : Fin n → Euclid4 := fun j ↦ R.mulVec (X j)
  have ht_diff : Tendsto (fun m : ℕ ↦ S_lat m RX - S_lat m X) atTop
      (𝓝 (S_cont RX - S_cont X)) := (hlim RX).sub (hlim X)
  have ht_abs : Tendsto (fun m : ℕ ↦ |S_lat m RX - S_lat m X|) atTop
      (𝓝 |S_cont RX - S_cont X|) := ht_diff.abs
  have ht_up : Tendsto (fun m : ℕ ↦ C_X X * δ m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hδ0
  have ht_zero : Tendsto (fun m : ℕ ↦ |S_lat m RX - S_lat m X|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (haniso R hR X) ht_up
  have heq0 : |S_cont RX - S_cont X| = 0 := tendsto_nhds_unique ht_abs ht_zero
  exact sub_eq_zero.mp (abs_eq_zero.mp heq0)

/-- **Dense-Subgroup Topological Symmetry Restoration (`continuum_invariance_of_dense_subgroup`):**
    If a continuous observable `Φ : G → Y` (`T2Space Y`) is constant on a dense subset `H ⊆ G`
    (such as a dense Hurwitz rotation subgroup in `SO(4)`), then `Φ` is constant on all of `G`. -/
theorem continuum_invariance_of_dense_subgroup {G Y : Type*}
    [TopologicalSpace G] [TopologicalSpace Y] [T2Space Y]
    {H : Set G} (hH : Dense H) {Φ : G → Y} (hcont : Continuous Φ) {y0 : Y}
    (hinv : ∀ h ∈ H, Φ h = y0) :
    ∀ g : G, Φ g = y0 := by
  set S_eq : Set G := {g : G | Φ g = y0}
  have hclosed : IsClosed S_eq := isClosed_eq hcont continuous_const
  have hsub : H ⊆ S_eq := fun h hh ↦ hinv h hh
  have huniv : closure H ⊆ S_eq := closure_minimal hsub hclosed
  rw [hH.closure_eq] at huniv
  intro g
  exact huniv (mem_univ g)

/-! ## Section 2. Unitary Symmetry Lifting onto `OSHilbert D` -/

/-- Symmetry action of a group `K` on `OSData E` preserving `S`, fixing `u0`, and commuting
    with Euclidean `x_0`-shifts `shift t` (`t ≥ 0`). -/
structure OSSymmetryAction (K : Type*) [Group K]
    {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E) where
  act : K → (E →ₗ[ℝ] E)
  act_one : ∀ x : E, act 1 x = x
  act_mul : ∀ (k₁ k₂ : K) (x : E), act (k₁ * k₂) x = act k₁ (act k₂ x)
  act_S : ∀ (k : K) (x y : E), D.S (act k x) (act k y) = D.S x y
  act_u0 : ∀ k : K, act k D.u0 = D.u0
  act_shift : ∀ (k : K) {t : ℝ}, 0 ≤ t → ∀ x : E,
    act k (D.shift t x) = D.shift t (act k x)

section OSUnitarySymmetry

variable {K : Type*} [Group K] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Quotient-level isometric continuous linear map induced by `A.act k` on `OSQuot D`. -/
def osSymQuotCLM (D : OSData E) (A : OSSymmetryAction K D) (k : K) :
    OSQuot D →L[ℝ] OSQuot D :=
  LinearMap.mkContinuous
    (Submodule.mapQ (osNullSubmodule D) (osNullSubmodule D) (A.act k) (by
      intro x hx
      change D.S (A.act k x) (A.act k x) = 0
      change D.S x x = 0 at hx
      rw [A.act_S k x x, hx]))
    1
    (fun q ↦ by
      refine Quotient.inductionOn' q fun x ↦ ?_
      rw [one_mul]
      change ‖(Submodule.Quotient.mk (A.act k x) : OSQuot D)‖ ≤
        ‖(Submodule.Quotient.mk x : OSQuot D)‖
      have hsq : ‖(Submodule.Quotient.mk (A.act k x) : OSQuot D)‖ ^ 2 =
          ‖(Submodule.Quotient.mk x : OSQuot D)‖ ^ 2 := by
        rw [osQuot_norm_sq_mk, osQuot_norm_sq_mk, A.act_S k x x]
      nlinarith [norm_nonneg (Submodule.Quotient.mk (A.act k x) : OSQuot D),
        norm_nonneg (Submodule.Quotient.mk x : OSQuot D)])

/-- Completed continuous linear operator `U_k : OSHilbert D →L[ℝ] OSHilbert D`. -/
def osUnitaryCLM (D : OSData E) (A : OSSymmetryAction K D) (k : K) :
    OSHilbert D →L[ℝ] OSHilbert D :=
  (osSymQuotCLM D A k).completion

private lemma osUnitaryCLM_embed (D : OSData E) (A : OSSymmetryAction K D) (k : K) (x : E) :
    osUnitaryCLM D A k (osEmbed D x) = osEmbed D (A.act k x) := by
  simp only [osUnitaryCLM, osEmbed, Function.comp_apply, LinearMap.coe_comp,
    ContinuousLinearMap.coe_coe, UniformSpace.Completion.coe_toComplL,
    ContinuousLinearMap.completion_apply_coe]
  rfl

private lemma osUnitaryCLM_mul (D : OSData E) (A : OSSymmetryAction K D)
    (k₁ k₂ : K) (ψ : OSHilbert D) :
    osUnitaryCLM D A (k₁ * k₂) ψ = osUnitaryCLM D A k₁ (osUnitaryCLM D A k₂ ψ) := by
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change osUnitaryCLM D A (k₁ * k₂) (osEmbed D x) =
      osUnitaryCLM D A k₁ (osUnitaryCLM D A k₂ (osEmbed D x))
    rw [osUnitaryCLM_embed, osUnitaryCLM_embed, osUnitaryCLM_embed, A.act_mul]

private lemma osUnitaryCLM_one (D : OSData E) (A : OSSymmetryAction K D) (ψ : OSHilbert D) :
    osUnitaryCLM D A 1 ψ = ψ := by
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_id
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change osUnitaryCLM D A 1 (osEmbed D x) = osEmbed D x
    rw [osUnitaryCLM_embed, A.act_one]

private lemma osUnitaryCLM_norm (D : OSData E) (A : OSSymmetryAction K D)
    (k : K) (ψ : OSHilbert D) :
    ‖osUnitaryCLM D A k ψ‖ = ‖ψ‖ := by
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) continuous_norm
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change ‖osUnitaryCLM D A k (osEmbed D x)‖ = ‖osEmbed D x‖
    rw [osUnitaryCLM_embed]
    have hsq : ‖osEmbed D (A.act k x)‖ ^ 2 = ‖osEmbed D x‖ ^ 2 := by
      rw [osEmbed_norm_sq, osEmbed_norm_sq, A.act_S k x x]
    have h1 : 0 ≤ ‖osEmbed D (A.act k x)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖osEmbed D x‖ := norm_nonneg _
    nlinarith

/-- Unitary Hilbert-space linear isometry equivalence
    `U_k : OSHilbert D ≃ₗᵢ[ℝ] OSHilbert D`. -/
def osUnitary (D : OSData E) (A : OSSymmetryAction K D) (k : K) :
    OSHilbert D ≃ₗᵢ[ℝ] OSHilbert D where
  toFun := osUnitaryCLM D A k
  invFun := osUnitaryCLM D A k⁻¹
  map_add' := (osUnitaryCLM D A k).map_add
  map_smul' := (osUnitaryCLM D A k).map_smul
  left_inv ψ := by
    rw [← osUnitaryCLM_mul, inv_mul_cancel, osUnitaryCLM_one]
  right_inv ψ := by
    rw [← osUnitaryCLM_mul, mul_inv_cancel, osUnitaryCLM_one]
  norm_map' ψ := osUnitaryCLM_norm D A k ψ

/-- **Unitary Representation Laws on `OSHilbert D` (`osUnitary_embed_and_group_laws`):**
    `osUnitary` intertwines `osEmbed`, obeys `U_1 = id` and `U_{k₁ k₂} = U_{k₁} ∘ U_{k₂}`,
    and preserves norms and inner products on `OSHilbert D`. -/
theorem osUnitary_embed_and_group_laws (D : OSData E) (A : OSSymmetryAction K D) :
    (∀ (k : K) (x : E), osUnitary D A k (osEmbed D x) = osEmbed D (A.act k x)) ∧
    (∀ ψ : OSHilbert D, osUnitary D A 1 ψ = ψ) ∧
    (∀ (k₁ k₂ : K) (ψ : OSHilbert D),
      osUnitary D A (k₁ * k₂) ψ = osUnitary D A k₁ (osUnitary D A k₂ ψ)) ∧
    (∀ (k : K) (φ ψ : OSHilbert D),
      ⟪osUnitary D A k φ, osUnitary D A k ψ⟫ = ⟪φ, ψ⟫) := by
  refine ⟨fun k x ↦ osUnitaryCLM_embed D A k x,
    fun ψ ↦ osUnitaryCLM_one D A ψ,
    fun k₁ k₂ ψ ↦ osUnitaryCLM_mul D A k₁ k₂ ψ,
    fun k φ ψ ↦ (osUnitary D A k).inner_map_map φ ψ⟩

/-- **Vacuum Invariance and `Ω^⊥` Preservation (`osUnitary_vacuum_and_orthocomplement`):**
    Every `osUnitary D A k` fixes `osVacuum D` and preserves orthogonality to `osVacuum D`. -/
theorem osUnitary_vacuum_and_orthocomplement (D : OSData E) (A : OSSymmetryAction K D)
    (k : K) :
    osUnitary D A k (osVacuum D) = osVacuum D ∧
    (∀ ψ : OSHilbert D,
      ⟪osVacuum D, ψ⟫ = 0 ↔ ⟪osVacuum D, osUnitary D A k ψ⟫ = 0) := by
  have hvac : osUnitary D A k (osVacuum D) = osVacuum D := by
    change osUnitaryCLM D A k (osEmbed D D.u0) = osEmbed D D.u0
    rw [osUnitaryCLM_embed, A.act_u0]
  refine ⟨hvac, fun ψ ↦ ?_⟩
  have hinn := (osUnitary D A k).inner_map_map (osVacuum D) ψ
  rw [hvac] at hinn
  rw [hinn]

/-- **Exact Commutation With `osSemigroup` (`osUnitary_commutes_osSemigroup`):**
    `osUnitary D A k` commutes identically with the contraction semigroup `osSemigroup D t`
    for ALL `t : ℝ` and ALL `ψ ∈ OSHilbert D`. -/
theorem osUnitary_commutes_osSemigroup (D : OSData E) (A : OSSymmetryAction K D)
    (k : K) (t : ℝ) (ψ : OSHilbert D) :
    osUnitary D A k (osSemigroup D t ψ) = osSemigroup D t (osUnitary D A k ψ) := by
  by_cases ht : 0 ≤ t
  · change osUnitaryCLM D A k (osSemigroup D t ψ) =
      osSemigroup D t (osUnitaryCLM D A k ψ)
    induction ψ using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih q =>
      refine Quotient.inductionOn' q fun x ↦ ?_
      change osUnitaryCLM D A k (osSemigroup D t (osEmbed D x)) =
        osSemigroup D t (osUnitaryCLM D A k (osEmbed D x))
      rw [osSemigroup_embed D ht x, osUnitaryCLM_embed, osUnitaryCLM_embed,
        osSemigroup_embed D ht (A.act k x), A.act_shift k ht x]
  · simp [osSemigroup, ht]

/-- **Multiplet Mass-Gap Contraction (`osUnitary_preserves_mass_gap_sector`):**
    Under cluster decay with gap `Δ > 0`, every symmetry partner `osUnitary D A k ψ` of an
    excited state `ψ ∈ Ω^⊥` lies in `Ω^⊥` and obeys the exact same semigroup norm equality
    and `exp(-Δ * t)` contraction. -/
theorem osUnitary_preserves_mass_gap_sector (D : OSData E) (A : OSSymmetryAction K D)
    {Δ : ℝ} (hΔ : 0 < Δ) (K_pre : E → ℝ)
    (hcluster : ∀ (x : E) {t : ℝ}, 0 ≤ t →
      |D.S x (D.shift t x) - (D.S x D.u0) ^ 2| ≤ K_pre x * Real.exp (-Δ * t))
    (k : K) {t : ℝ} (ht : 0 ≤ t) (ψ : OSHilbert D) (hψ : ⟪osVacuum D, ψ⟫ = 0) :
    ⟪osVacuum D, osUnitary D A k ψ⟫ = 0 ∧
    ‖osSemigroup D t (osUnitary D A k ψ)‖ = ‖osSemigroup D t ψ‖ ∧
    ‖osSemigroup D t (osUnitary D A k ψ)‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ := by
  have hperp : ⟪osVacuum D, osUnitary D A k ψ⟫ = 0 :=
    (osUnitary_vacuum_and_orthocomplement D A k).2 ψ |>.mp hψ
  have hnorm_eq : ‖osSemigroup D t (osUnitary D A k ψ)‖ = ‖osSemigroup D t ψ‖ := by
    rw [← osUnitary_commutes_osSemigroup D A k t ψ, (osUnitary D A k).norm_map]
  have hgap := (os_semigroup_mass_gap D hΔ K_pre hcluster ht ψ hψ).1
  exact ⟨hperp, hnorm_eq, hnorm_eq.trans_le hgap⟩

end OSUnitarySymmetry

/-! ## Section 3. Grand Synthesis `O(4)` Continuum Weld & Constructive `O(3)` Witness -/

/-- Complete hypothesis bundle welding `CentrelessCrossoverHypotheses` (`Diaperasis`) with
    Symanzik continuum `O(4)` restoration and unitary symmetry action `K_sym` on `OSHilbert`. -/
structure OSUnitaryO4CompleteHypotheses
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (a_UV : ℝ) (ha : 0 < a_UV) (M_base : ℝ) (hM_base : 0 < M_base) where
  base : CentrelessCrossoverHypotheses G a_UV ha M_base hM_base
  K_sym : Type
  [groupK : Group K_sym]
  symAct : OSSymmetryAction K_sym base.H_holo.D
  S_lat : ℕ → Euclid4 → ℝ
  S_cont : Euclid4 → ℝ
  C_aniso : Euclid4 → ℝ
  p_log : ℕ
  hC_aniso_nn : ∀ p : Euclid4, 0 ≤ C_aniso p
  hS_lim : ∀ p : Euclid4, Tendsto (fun m : ℕ ↦ S_lat m p) atTop (𝓝 (S_cont p))
  hS_aniso : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 →
    ∀ (p : Euclid4) (m : ℕ),
      |S_lat m (R.mulVec p) - S_lat m p| ≤
        C_aniso p *
          ((SwapDefectSpine.decimationScaling13 a_UV ha base.H_holo.β).a m) ^ 2 *
          (((m + 1 : ℕ) : ℝ) * Real.log 13) ^ p_log

attribute [instance] OSUnitaryO4CompleteHypotheses.groupK

/-- **Grand Synthesis `O(4)`-Restored Centreless Continuum Gap Weld
    (`grand_synthesis_o4_centreless_continuum_gap`):**
    Unites `Anasystasis` + `Diabathmos` + `Diaperasis` + `OSUnitaryO4Bridge`:
    1. Exact 24-cell spherical 5-design (`1 / 24 * sum <u, v>^4 = 1 / 8 * ||v||^4`);
    2. Exact 4D Brillouin-zone coercivity `(4 / pi^2) ||p||^2 <= Delta_hat(p) <= ||p||^2`
       and Symanzik `O(a_UV^4)` quartic cancellation;
    3. Exact continuum `O(4)` rotational invariance `S_cont (R *ᵥ p) = S_cont p`;
    4. Unitary `K_sym` action `osUnitary` fixing `osVacuum` and commuting with `osSemigroup`;
    5. Centre-blind non-abelian frustration, measure-weighted coarse-window contraction,
       Remedy-`R_2` quadratic basin entry, uniform continuum gap `Δ > 0`, subsequence-free
       source-derivative limits, infinite-dimensional `OSHilbert`, Wightman RHP holomorphy,
       and Källén–Lehmann / Wick exclusion. -/
theorem grand_synthesis_o4_centreless_continuum_gap
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (a_UV : ℝ) (ha : 0 < a_UV) (M_base : ℝ) (hM_base : 0 < M_base)
    (W : OSUnitaryO4CompleteHypotheses G a_UV ha M_base hM_base) :
    let Δ : ℝ := (13 : ℝ) / (80 * (2 : ℝ) ^ W.base.r_star * M_base * a_UV)
    (∀ v : Euclid4,
      (1 / 24 : ℝ) * (∑ u : Hurwitz24Idx, (dot4 (hurwitz24Unit u) v) ^ 4) =
        (1 / 8 : ℝ) * (normSq4 v) ^ 2) ∧
    (∀ p : Euclid4, (∀ μ : Fin 4, |p μ| ≤ Real.pi / a_UV) →
      (4 / Real.pi ^ 2) * normSq4 p ≤ latLaplacian4 a_UV p ∧
      latLaplacian4 a_UV p ≤ normSq4 p) ∧
    (∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 → ∀ p : Euclid4,
      |latLaplacian4Imp a_UV (R.mulVec p) - latLaplacian4Imp a_UV p| ≤
        (a_UV ^ 4 / 36) * (normSq4 p) ^ 3) ∧
    (∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 →
      ∀ p : Euclid4, W.S_cont (R.mulVec p) = W.S_cont p) ∧
    (∀ (k : W.K_sym) (t : ℝ) (ψ : OSHilbert W.base.H_holo.D),
      osUnitary W.base.H_holo.D W.symAct k (osVacuum W.base.H_holo.D) =
        osVacuum W.base.H_holo.D ∧
      osUnitary W.base.H_holo.D W.symAct k (osSemigroup W.base.H_holo.D t ψ) =
        osSemigroup W.base.H_holo.D t (osUnitary W.base.H_holo.D W.symAct k ψ)) ∧
    0 < Δ ∧
    PhysicalGapAlong (SwapDefectSpine.decimationScaling13 a_UV ha W.base.H_holo.β)
      W.base.H_holo.Δlat Δ ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert W.base.H_holo.D,
      ⟪osVacuum W.base.H_holo.D, ψ⟫ = 0 →
      ‖osSemigroup W.base.H_holo.D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖) ∧
    ¬ FiniteDimensional ℝ (OSHilbert W.base.H_holo.D) ∧
    DifferentiableOn ℂ (wightmanTwoPoint W.base.H_holo.specWeight W.base.H_holo.specEnergy)
      {z : ℂ | 0 < z.re} := by
  intro Δ
  have h24 : ∀ v : Euclid4,
      (1 / 24 : ℝ) * (∑ u : Hurwitz24Idx, (dot4 (hurwitz24Unit u) v) ^ 4) =
        (1 / 8 : ℝ) * (normSq4 v) ^ 2 :=
    fun v ↦ (hurwitz24Cell_spherical_design v).2.2.1
  have hbz : ∀ p : Euclid4, (∀ μ : Fin 4, |p μ| ≤ Real.pi / a_UV) →
      (4 / Real.pi ^ 2) * normSq4 p ≤ latLaplacian4 a_UV p ∧
      latLaplacian4 a_UV p ≤ normSq4 p :=
    fun p hp ↦ latLaplacian4_brillouin_coercive ha p hp
  have himp : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 → ∀ p : Euclid4,
      |latLaplacian4Imp a_UV (R.mulVec p) - latLaplacian4Imp a_UV p| ≤
        (a_UV ^ 4 / 36) * (normSq4 p) ^ 3 :=
    fun R hR p ↦ (latLaplacian4Imp_o4_quartic_cancel ha.ne' hR p).2
  have ho4 : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 →
      ∀ p : Euclid4, W.S_cont (R.mulVec p) = W.S_cont p := by
    intro R hR p
    have hδ0 := (symanzik_log_anisotropy_tendsto_zero_decimation13 a_UV ha
      W.base.H_holo.β zero_le_one W.p_log).2.2
    have han : ∀ (R' : Matrix (Fin 4) (Fin 4) ℝ), R'ᵀ * R' = 1 →
        ∀ (X : Fin 1 → Euclid4) (m : ℕ),
          |W.S_lat m (R'.mulVec (X 0)) - W.S_lat m (X 0)| ≤
            W.C_aniso (X 0) *
              (1 * ((SwapDefectSpine.decimationScaling13 a_UV ha W.base.H_holo.β).a m) ^ 2 *
                (((m + 1 : ℕ) : ℝ) * Real.log 13) ^ W.p_log) := by
      intro R' hR' X m
      have hb := W.hS_aniso R' hR' (X 0) m
      linarith
    exact continuum_o4_invariance_of_symanzik_decay
      (fun m X ↦ W.S_lat m (X 0)) (fun X ↦ W.S_cont (X 0))
      (fun X ↦ W.C_aniso (X 0)) _ (fun X ↦ W.hS_lim (X 0)) hδ0 han R hR (fun _ ↦ p)
  have hunit : ∀ (k : W.K_sym) (t : ℝ) (ψ : OSHilbert W.base.H_holo.D),
      osUnitary W.base.H_holo.D W.symAct k (osVacuum W.base.H_holo.D) =
        osVacuum W.base.H_holo.D ∧
      osUnitary W.base.H_holo.D W.symAct k (osSemigroup W.base.H_holo.D t ψ) =
        osSemigroup W.base.H_holo.D t (osUnitary W.base.H_holo.D W.symAct k ψ) :=
    fun k t ψ ↦ ⟨(osUnitary_vacuum_and_orthocomplement W.base.H_holo.D W.symAct k).1,
      osUnitary_commutes_osSemigroup W.base.H_holo.D W.symAct k t ψ⟩
  have hgrand := grand_synthesis_centreless_continuum_gap G a_UV ha M_base hM_base W.base
  exact ⟨h24, hbz, himp, ho4, hunit, hgrand.2.2.2.2.1, hgrand.2.2.2.2.2.1,
    fun {t} ht ψ hψ ↦ (hgrand.2.2.2.2.2.2.2.1 ht ψ hψ).1,
    hgrand.2.2.2.2.2.2.2.2.2.1, hgrand.2.2.2.2.2.2.2.2.2.2.1⟩

/-- The 3D spatial orthogonal group `O(3) = {R ∈ M_3(ℝ) | Rᵀ * R = 1 ∧ R * Rᵀ = 1}`. -/
@[ext]
structure SpatialO3 where
  mat : Matrix (Fin 3) (Fin 3) ℝ
  transpose_mul : matᵀ * mat = 1
  mul_transpose : mat * matᵀ = 1

private lemma spatialO3_eq {A B : SpatialO3} (h : A.mat = B.mat) : A = B := by
  cases A; cases B; simp at h; subst h; rfl

instance instGroupSpatialO3 : Group SpatialO3 where
  one := ⟨1, by simp, by simp⟩
  mul A B :=
    { mat := A.mat * B.mat
      transpose_mul := by
        calc (A.mat * B.mat)ᵀ * (A.mat * B.mat)
            = B.matᵀ * (A.matᵀ * A.mat) * B.mat := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [A.transpose_mul, Matrix.mul_one, B.transpose_mul]
      mul_transpose := by
        calc (A.mat * B.mat) * (A.mat * B.mat)ᵀ
            = A.mat * (B.mat * B.matᵀ) * A.matᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [B.mul_transpose, Matrix.mul_one, A.mul_transpose] }
  inv A := ⟨A.matᵀ, A.mul_transpose, A.transpose_mul⟩
  one_mul A := spatialO3_eq (Matrix.one_mul A.mat)
  mul_one A := spatialO3_eq (Matrix.mul_one A.mat)
  mul_assoc A B C := spatialO3_eq (Matrix.mul_assoc A.mat B.mat C.mat)
  inv_mul_cancel A := spatialO3_eq A.transpose_mul

/-- Cyclic 3D spatial rotation `e_0 ↦ e_1 ↦ e_2 ↦ e_0` in `SO(3) ⊂ O(3)`. -/
def spatialO3Cycle : SpatialO3 where
  mat := Matrix.of fun i j ↦
    if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 0 then 1
    else if i = 2 ∧ j = 1 then 1
    else 0
  transpose_mul := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply,
        Fin.reduceEq]
  mul_transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply,
        Fin.reduceEq]

private lemma abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have hwlog : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      |Real.exp (-a) - Real.exp (-b)| ≤ b - a := by
    intro a b ha hab
    have hexp_le : Real.exp (-b) ≤ Real.exp (-a) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_le)]
    have hfactor : Real.exp (-a) - Real.exp (-b) =
        Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have hab_eq : -a + -(b - a) = -b := by ring
      rw [hab_eq]
    rw [hfactor]
    have h1_sub_nn : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have hle1 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hab])
      linarith [hle1]
    have h1_sub_le : 1 - Real.exp (-(b - a)) ≤ b - a := by
      linarith [Real.add_one_le_exp (-(b - a))]
    have hexp_a_le1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ha])
    calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
        ≤ 1 * (1 - Real.exp (-(b - a))) :=
          mul_le_mul_of_nonneg_right hexp_a_le1 h1_sub_nn
      _ ≤ b - a := by linarith [h1_sub_le]
  rcases le_total x y with hxy | hyx
  · have h := hwlog hx hxy
    rwa [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  · have h := hwlog hy hyx
    rw [abs_sub_comm]
    rwa [abs_of_nonneg (sub_nonneg.mpr hyx)]

/-- Bilinear `l^2` form on `(Fin 3 -> R) x (N ->_0 R)` combining the 3D spin-1 multiplet
    with `(finsuppMassiveOSData μ hμ).S`. -/
def vec3FinsuppBilin :
    ((Fin 3 → ℝ) × (ℕ →₀ ℝ)) →ₗ[ℝ]
      ((Fin 3 → ℝ) × (ℕ →₀ ℝ)) →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ (∑ i : Fin 3, p.1 i * q.1 i) + finsuppL2Bilin p.2 q.2
      map_add' := fun q₁ q₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Fin.sum_univ_three]
        ring
      map_smul' := fun c q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_smul,
          RingHom.id_apply, Fin.sum_univ_three]
        ring }
  map_add' p₁ p₂ := by
    refine LinearMap.ext fun q ↦ ?_
    change (∑ i : Fin 3, (p₁.1 i + p₂.1 i) * q.1 i) + finsuppL2Bilin (p₁.2 + p₂.2) q.2 =
      ((∑ i : Fin 3, p₁.1 i * q.1 i) + finsuppL2Bilin p₁.2 q.2) +
        ((∑ i : Fin 3, p₂.1 i * q.1 i) + finsuppL2Bilin p₂.2 q.2)
    simp only [map_add, LinearMap.add_apply, Fin.sum_univ_three]
    ring
  map_smul' c p := by
    refine LinearMap.ext fun q ↦ ?_
    change (∑ i : Fin 3, (c * p.1 i) * q.1 i) + finsuppL2Bilin (c • p.2) q.2 =
      c * ((∑ i : Fin 3, p.1 i * q.1 i) + finsuppL2Bilin p.2 q.2)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring

/-- Massive `OSData` on `(Fin 3 -> R) x (N ->_0 R)` carrying a degenerate 3D `O(3)` multiplet
    at mass `μ` alongside the infinite radial tower. -/
def vec3MassiveOSData (μ : ℝ) (hμ : 0 ≤ μ) :
    OSData ((Fin 3 → ℝ) × (ℕ →₀ ℝ)) where
  S := vec3FinsuppBilin
  S_symm p q := by
    change (∑ i : Fin 3, p.1 i * q.1 i) + (finsuppMassiveOSData μ hμ).S p.2 q.2 =
      (∑ i : Fin 3, q.1 i * p.1 i) + (finsuppMassiveOSData μ hμ).S q.2 p.2
    rw [(finsuppMassiveOSData μ hμ).S_symm p.2 q.2]
    simp only [Fin.sum_univ_three]
    ring
  S_nonneg p := by
    change 0 ≤ (∑ i : Fin 3, p.1 i * p.1 i) + (finsuppMassiveOSData μ hμ).S p.2 p.2
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (p.1 i))
      ((finsuppMassiveOSData μ hμ).S_nonneg p.2)
  u0 := (0, Finsupp.single 0 1)
  S_u0 := by
    change (∑ i : Fin 3, (0 : ℝ) * 0) +
      (finsuppMassiveOSData μ hμ).S (finsuppMassiveOSData μ hμ).u0
        (finsuppMassiveOSData μ hμ).u0 = 1
    rw [(finsuppMassiveOSData μ hμ).S_u0]
    simp
  shift t :=
    { toFun := fun p ↦ (Real.exp (-t * μ) • p.1, finsuppDiagShift μ t p.2)
      map_add' := fun p₁ p₂ ↦ by simp [smul_add]
      map_smul' := fun c p ↦ by
        ext i
        · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring
        · exact congrFun (congrArg DFunLike.coe ((finsuppDiagShift μ t).map_smul c p.2)) i }
  shift_zero p := by
    ext i
    · simp
    · exact congrFun (congrArg DFunLike.coe ((finsuppMassiveOSData μ hμ).shift_zero p.2)) i
  shift_add {s t} hs ht p := by
    ext i
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    · exact congrFun (congrArg DFunLike.coe
        ((finsuppMassiveOSData μ hμ).shift_add hs ht p.2)) i
  shift_u0 {t} ht := by
    ext i
    · simp
    · exact congrFun (congrArg DFunLike.coe ((finsuppMassiveOSData μ hμ).shift_u0 ht)) i
  shift_symm {t} ht p q := by
    change (∑ i : Fin 3, (Real.exp (-t * μ) * p.1 i) * q.1 i) +
        (finsuppMassiveOSData μ hμ).S ((finsuppMassiveOSData μ hμ).shift t p.2) q.2 =
      (∑ i : Fin 3, p.1 i * (Real.exp (-t * μ) * q.1 i)) +
        (finsuppMassiveOSData μ hμ).S p.2 ((finsuppMassiveOSData μ hμ).shift t q.2)
    rw [(finsuppMassiveOSData μ hμ).shift_symm ht p.2 q.2]
    simp only [Fin.sum_univ_three]
    ring
  shift_bdd p := by
    obtain ⟨M₂, hM₂_nn, hM₂_bd⟩ := (finsuppMassiveOSData μ hμ).shift_bdd p.2
    refine ⟨(∑ i : Fin 3, p.1 i * p.1 i) + M₂,
      add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (p.1 i)) hM₂_nn,
      fun {t} ht ↦ ?_⟩
    change (∑ i : Fin 3, (Real.exp (-t * μ) * p.1 i) * (Real.exp (-t * μ) * p.1 i)) +
        (finsuppMassiveOSData μ hμ).S
          ((finsuppMassiveOSData μ hμ).shift t p.2)
          ((finsuppMassiveOSData μ hμ).shift t p.2) ≤
      (∑ i : Fin 3, p.1 i * p.1 i) + M₂
    have hexp_le1 : Real.exp (-t * μ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht, hμ])
    have hexp_sq : Real.exp (-t * μ) * Real.exp (-t * μ) ≤ 1 := by
      nlinarith [hexp_le1, Real.exp_pos (-t * μ)]
    have hv_le : (∑ i : Fin 3, (Real.exp (-t * μ) * p.1 i) * (Real.exp (-t * μ) * p.1 i)) ≤
        ∑ i : Fin 3, p.1 i * p.1 i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : 0 ≤ p.1 i * p.1 i := mul_self_nonneg (p.1 i)
      nlinarith [hexp_sq, hsq]
    exact add_le_add hv_le (hM₂_bd ht)

/-- Natural action of `SpatialO3` (`O(3)`) on `vec3MassiveOSData μ hμ`. -/
def vec3SpatialO3Action (μ : ℝ) (hμ : 0 ≤ μ) :
    OSSymmetryAction SpatialO3 (vec3MassiveOSData μ hμ) where
  act R :=
    { toFun := fun p ↦ (R.mat.mulVec p.1, p.2)
      map_add' := fun p₁ p₂ ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c p ↦ by simp [Matrix.mulVec_smul] }
  act_one p := by
    ext i
    · change ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec p.1) i = p.1 i
      rw [Matrix.one_mulVec]
    · rfl
  act_mul R₁ R₂ p := by
    ext i
    · change ((R₁.mat * R₂.mat).mulVec p.1) i = (R₁.mat.mulVec (R₂.mat.mulVec p.1)) i
      rw [Matrix.mulVec_mulVec]
    · rfl
  act_S R p q := by
    change (∑ i : Fin 3, (R.mat.mulVec p.1) i * (R.mat.mulVec q.1) i) +
        finsuppL2Bilin p.2 q.2 =
      (∑ i : Fin 3, p.1 i * q.1 i) + finsuppL2Bilin p.2 q.2
    congr 1
    change dotProduct (R.mat.mulVec p.1) (R.mat.mulVec q.1) = dotProduct p.1 q.1
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, R.transpose_mul, Matrix.vecMul_one]
  act_u0 R := by
    ext i
    · change (R.mat.mulVec 0) i = 0
      rw [Matrix.mulVec_zero]
      rfl
    · rfl
  act_shift R {t} _ht p := by
    ext i
    · change (R.mat.mulVec (Real.exp (-t * μ) • p.1)) i =
        (Real.exp (-t * μ) • R.mat.mulVec p.1) i
      rw [Matrix.mulVec_smul]
    · rfl

section OSUnitaryO4Witness

local instance instTopS3Sphr : TopologicalSpace CentrelessS3 := ⊥
local instance instDiscS3Sphr : DiscreteTopology CentrelessS3 := ⟨rfl⟩
local instance instTopGrpS3Sphr : IsTopologicalGroup CentrelessS3 where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
local instance instCompS3Sphr : CompactSpace CentrelessS3 := Finite.compactSpace
local instance instMeasS3Sphr : MeasurableSpace CentrelessS3 := borel CentrelessS3
local instance instBorelS3Sphr : BorelSpace CentrelessS3 := ⟨rfl⟩

/-- **Constructive Infinite-Dimensional `O(4)`-Restored & `O(3)`-Symmetric Witness
    (`infinite_dim_o4_os_unitary_witness`):**
    Instantiates `OSUnitaryO4CompleteHypotheses` unconditionally on `CentrelessS3` with:
    1. Above-bar entry `A_0 = 9 / 680 > 1 / 80`, `r_* = 3`, continuum gap
       `Δ = 13 / (640 * M_base * a_UV) > 0`, and infinite-dimensional `OSHilbert`;
    2. Genuinely anisotropic finite-spacing correlators `S_lat m p = exp(-Delta_hat(p))`
       (`S_lat 0 (hurwitzRot24 *v p_bz) != S_lat 0 p_bz`) converging to the `O(4)`-invariant
       limit `S_cont p = exp(-‖p‖^2)`;
    3. Non-trivial unitary `SpatialO3` (`O(3)`) action commuting with `osSemigroup` and rotating
       excited spin-1 states `ψ_0 ↦ ψ_1 ≠ ψ_0` inside `Ω^⊥`. -/
theorem infinite_dim_o4_os_unitary_witness
    (a_UV : ℝ) (ha : 0 < a_UV) (M_base : ℝ) (hM_base : 0 < M_base) :
    ∃ W : OSUnitaryO4CompleteHypotheses CentrelessS3 a_UV ha M_base hM_base,
      ((1 : ℝ) / 80 < W.base.A_dbl 0) ∧
      (let p_bz : Euclid4 := fun μ ↦ (Real.pi / a_UV) * axisVec4 0 μ;
        W.S_lat 0 (hurwitzRot24.mulVec p_bz) ≠ W.S_lat 0 p_bz) ∧
      (∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 →
        ∀ p : Euclid4, W.S_cont (R.mulVec p) = W.S_cont p) ∧
      (∃ (k : W.K_sym) (ψ : OSHilbert W.base.H_holo.D),
        ⟪osVacuum W.base.H_holo.D, ψ⟫ = 0 ∧
        osUnitary W.base.H_holo.D W.symAct k ψ ≠ ψ) ∧
      ¬ FiniteDimensional ℝ (OSHilbert W.base.H_holo.D) := by
  obtain ⟨C0, _, habove80, _, _, _, _⟩ :=
    infinite_dim_centreless_crossover_witness a_UV ha M_base hM_base
  set M_UV : ℝ := (2 : ℝ) ^ C0.r_star * M_base / 4
  have hM_UV : 0 < M_UV :=
    div_pos (mul_pos (pow_pos zero_lt_two C0.r_star) hM_base) (by norm_num)
  set c_top : ℝ := Real.log (1 / (68 * ((4913 : ℝ) / 640000)))
  have hc_top_ge : (13 / 80 : ℝ) ≤ c_top := by
    have hge : (80 / 68 : ℝ) ≤ 1 / (68 * ((4913 : ℝ) / 640000)) := by norm_num
    exact le_trans SwapDefectSpine.rate_const_real.2 (Real.log_le_log (by norm_num) hge)
  have hc_top_pos : 0 < c_top := lt_of_lt_of_le (by norm_num) hc_top_ge
  set μ : ℝ := c_top / (4 * M_UV * a_UV)
  have hμ_pos : 0 < μ := div_pos hc_top_pos (by positivity)
  set D3 : OSData ((Fin 3 → ℝ) × (ℕ →₀ ℝ)) := vec3MassiveOSData μ hμ_pos.le
  set ε0 : ℕ → ℝ := fun j ↦ ((33 : ℝ) / 10000) * (1 / 2 : ℝ) ^ (j + 1)
  set A0 : ℕ → ℝ := fun m ↦ ((4913 : ℝ) / 640000) + ∑ j ∈ Finset.range m, ε0 j
  have hε0_nn : ∀ j : ℕ, 0 ≤ ε0 j := fun j ↦ by dsimp only [ε0]; positivity
  have hε0_R2 : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε0 j) ≤ (3087 : ℝ) / 640000 := by
    intro m
    have hgeom : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) * (1 - 1 / 2) =
        1 - (1 / 2 : ℝ) ^ m := by
      have hgs := geom_sum_mul_neg (1 / 2 : ℝ) m
      linarith [hgs]
    have hsum2 : (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) ≤ 2 := by
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
      linarith [hgeom, hnn]
    have hrew : (∑ j ∈ Finset.range m, ε0 j) =
        ((33 : ℝ) / 20000) * (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) := by
      dsimp only [ε0]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
    rw [hrew]
    linarith [hsum2]
  have hA0_lo : ∀ m : ℕ, ((4913 : ℝ) / 640000) ≤ A0 m := fun m ↦ by
    dsimp only [A0]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) ↦ hε0_nn j]
  set Δlat0 : ℕ → ℝ := fun m ↦ Real.log (1 / (68 * A0 m)) / (4 * (13 : ℝ) ^ m * M_UV)
  have hconn3_eq : ∀ (x : (Fin 3 → ℝ) × (ℕ →₀ ℝ)) (s : ℝ),
      D3.S x (D3.shift s x) - (D3.S x D3.u0) ^ 2 =
        (∑ i : Fin 3, (x.1 i) ^ 2) * Real.exp (-s * μ) +
          ∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) := by
    intro x s
    have hSu0 : D3.S x D3.u0 = x.2 0 := by
      change (∑ i : Fin 3, x.1 i * 0) + finsuppL2Bilin x.2 (Finsupp.single 0 1) = x.2 0
      rw [finsuppL2Bilin_apply]
      have hite : (∑ k ∈ x.2.support, x.2 k * (Finsupp.single 0 (1 : ℝ)) k) =
          ∑ k ∈ x.2.support, if k = 0 then x.2 0 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = 0
        · subst hk; simp
        · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, mul_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      rw [hite, Finset.sum_ite_eq']
      by_cases h0 : 0 ∈ x.2.support
      · simp [h0]
      · simp [h0, Finsupp.notMem_support_iff.mp h0]
    change (∑ i : Fin 3, x.1 i * (Real.exp (-s * μ) * x.1 i)) +
        finsuppL2Bilin x.2 (finsuppDiagShift μ s x.2) - (D3.S x D3.u0) ^ 2 = _
    rw [hSu0, finsuppL2Bilin_apply]
    have hv : (∑ i : Fin 3, x.1 i * (Real.exp (-s * μ) * x.1 i)) =
        (∑ i : Fin 3, (x.1 i) ^ 2) * Real.exp (-s * μ) := by
      simp only [Fin.sum_univ_three]
      ring
    have hterms : (∑ k ∈ x.2.support, x.2 k * finsuppDiagShift μ s x.2 k) =
        ∑ k ∈ x.2.support, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [finsuppDiagShift_eval]
      ring
    rw [hv, hterms]
    by_cases h0 : 0 ∈ x.2.support
    · rw [← Finset.add_sum_erase _ _ h0]
      simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, sq]
      ring
    · rw [Finset.erase_eq_of_notMem h0]
      have hx0 : x.2 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp only [hx0, sq, mul_zero, sub_zero]
  have hconn3_bd : ∀ (x : (Fin 3 → ℝ) × (ℕ →₀ ℝ)) {s : ℝ}, 0 ≤ s →
      |D3.S x (D3.shift s x) - (D3.S x D3.u0) ^ 2| ≤ (D3.S x x) * Real.exp (-μ * s) := by
    intro x s hs
    rw [hconn3_eq]
    have hnn1 : 0 ≤ (∑ i : Fin 3, (x.1 i) ^ 2) * Real.exp (-s * μ) := by positivity
    have hnn2 :
        0 ≤ ∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [abs_of_nonneg (add_nonneg hnn1 hnn2)]
    have hf_le :
        (∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ))) ≤
          (finsuppL2Bilin x.2 x.2) * Real.exp (-μ * s) := by
      calc ∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ))
          ≤ ∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-μ * s) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
              have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
              exact_mod_cast this
            have hexp : Real.exp (-s * ((k : ℝ) * μ)) ≤ Real.exp (-μ * s) := by
              rw [Real.exp_le_exp]
              have hkμ : μ ≤ (k : ℝ) * μ := by nlinarith [hμ_pos.le, hk1]
              have hsmul : s * μ ≤ s * ((k : ℝ) * μ) := mul_le_mul_of_nonneg_left hkμ hs
              linarith
            exact mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
        _ ≤ ∑ k ∈ x.2.support, (x.2 k) ^ 2 * Real.exp (-μ * s) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 x.2.support)
              (fun k _ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        _ = (finsuppL2Bilin x.2 x.2) * Real.exp (-μ * s) := by
            rw [← Finset.sum_mul, finsuppL2Bilin_apply]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ sq (x.2 k)
    have hv_eq : (∑ i : Fin 3, (x.1 i) ^ 2) * Real.exp (-s * μ) =
        (∑ i : Fin 3, x.1 i * x.1 i) * Real.exp (-μ * s) := by
      have hsμ : -s * μ = -μ * s := by ring
      rw [hsμ]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ sq (x.1 i)
    change _ ≤ ((∑ i : Fin 3, x.1 i * x.1 i) + finsuppL2Bilin x.2 x.2) * Real.exp (-μ * s)
    linarith
  let H3 : RemedyR2HolomorphicHypotheses a_UV ha M_UV hM_UV :=
    { E := (Fin 3 → ℝ) × (ℕ →₀ ℝ)
      D := D3
      β := C0.H_holo.β
      Δlat := Δlat0
      A := A0
      ε := ε0
      hA_pos := fun m ↦ lt_of_lt_of_le (by norm_num) (hA0_lo m)
      hA0 := by dsimp only [A0]; simp
      hε_sum := hε0_R2
      hR3 := fun m _ ↦ by dsimp only [A0]; rw [Finset.sum_range_succ]; linarith
      hGap_lat := fun _ ↦ le_rfl
      ρ_src := C0.H_holo.ρ_src
      hρ_src := C0.H_holo.hρ_src
      Φ_src := C0.H_holo.Φ_src
      ε_src := C0.H_holo.ε_src
      hΦ_src := C0.H_holo.hΦ_src
      hsphere_src := C0.H_holo.hsphere_src
      hε_src_sum := C0.H_holo.hε_src_sum
      Clat := fun x m R ↦
        D3.S x (D3.shift ((SwapDefectSpine.decimationScaling13 a_UV ha C0.H_holo.β).a m *
          (R : ℝ)) x) - (D3.S x D3.u0) ^ 2
      K := fun x ↦ D3.S x x
      hK_nonneg := fun x ↦ D3.S_nonneg x
      hClat_bound := fun x m R ↦ by
        set am : ℝ := a_UV / (13 : ℝ) ^ m
        have hs : 0 ≤ am * (R : ℝ) := by positivity
        have hb := hconn3_bd x hs
        have hA_ge : 68 * ((4913 : ℝ) / 640000) ≤ 68 * A0 m :=
          mul_le_mul_of_nonneg_left (hA0_lo m) (by norm_num)
        have hA_pos : 0 < 68 * A0 m := lt_of_lt_of_le (by norm_num) hA_ge
        have hinv_le : 1 / (68 * A0 m) ≤ 1 / (68 * ((4913 : ℝ) / 640000)) :=
          one_div_le_one_div_of_le (by norm_num) hA_ge
        have hlog_le : Real.log (1 / (68 * A0 m)) ≤ c_top :=
          Real.log_le_log (div_pos zero_lt_one hA_pos) hinv_le
        have hΔ_le : Δlat0 m ≤ μ * am := by
          have hrhs : μ * am = c_top / (4 * (13 : ℝ) ^ m * M_UV) := by
            dsimp only [μ, am]
            have h13 : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
            field_simp [ha.ne', hM_UV.ne', h13]
          rw [hrhs]
          exact div_le_div_of_nonneg_right hlog_le (by positivity)
        have hexp_le : Real.exp (-μ * (am * (R : ℝ))) ≤ Real.exp (-Δlat0 m * (R : ℝ)) := by
          rw [Real.exp_le_exp]
          have hmul := mul_le_mul_of_nonneg_right hΔ_le (Nat.cast_nonneg R)
          linarith
        exact le_trans hb (mul_le_mul_of_nonneg_left hexp_le (D3.S_nonneg x))
      hClat_limit := fun x {t} _ht R hR_tend ↦ by
        have hcont : Continuous (fun s : ℝ ↦ D3.S x (D3.shift s x) - (D3.S x D3.u0) ^ 2) := by
          simp_rw [hconn3_eq]
          refine Continuous.add (by fun_prop) ?_
          exact continuous_finsetSum _ fun k _ ↦ by fun_prop
        exact (hcont.tendsto t).comp hR_tend
      basisVec := fun k ↦ (0, Finsupp.single k 1)
      hbasis_orthonormal := fun j k ↦ by
        change (∑ i : Fin 3, (0 : ℝ) * 0) +
          finsuppL2Bilin (Finsupp.single j 1) (Finsupp.single k 1) = if j = k then 1 else 0
        simp [finsuppL2Bilin_single]
      specWeight := C0.H_holo.specWeight
      specEnergy := C0.H_holo.specEnergy
      hspec_nonneg := C0.H_holo.hspec_nonneg
      hspec_sum := C0.H_holo.hspec_sum
      hspec_E0 := C0.H_holo.hspec_E0
      hspec_gap := C0.H_holo.hspec_gap
      G_uv := C0.H_holo.G_uv
      c0_uv := C0.H_holo.c0_uv
      hc0_pos := C0.H_holo.hc0_pos
      huv_asymp := C0.H_holo.huv_asymp }
  let C3 : CentrelessCrossoverHypotheses CentrelessS3 a_UV ha M_base hM_base :=
    { C0 with H_holo := H3 }
  set S_lat0 : ℕ → Euclid4 → ℝ := fun m p ↦
    Real.exp (-latLaplacian4 ((SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a m) p)
  set S_cont0 : Euclid4 → ℝ := fun p ↦ Real.exp (-normSq4 p)
  have hlap_nn : ∀ (a : ℝ) (p : Euclid4), 0 ≤ latLaplacian4 a p := fun a p ↦ by
    unfold latLaplacian4
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnorm_nn : ∀ p : Euclid4, 0 ≤ normSq4 p := fun p ↦ by
    unfold normSq4
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_diff : ∀ (m : ℕ) (p : Euclid4),
      |S_lat0 m p - S_cont0 p| ≤
        ((1 / 12 : ℝ) * (normSq4 p) ^ 2) *
          ((SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a m) ^ 2 := by
    intro m p
    set am : ℝ := (SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a m
    have ham_pos : 0 < am := (SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a_pos m
    have hexp_bd := abs_exp_neg_sub_le (hlap_nn am p) (hnorm_nn p)
    have hdef := (latLaplacian4_continuum_defect ham_pos.ne' p).2.2
    calc |S_lat0 m p - S_cont0 p|
        ≤ |latLaplacian4 am p - normSq4 p| := hexp_bd
      _ ≤ (am ^ 2 / 12) * (normSq4 p) ^ 2 := hdef
      _ = ((1 / 12 : ℝ) * (normSq4 p) ^ 2) * am ^ 2 := by ring
  let W0 : OSUnitaryO4CompleteHypotheses CentrelessS3 a_UV ha M_base hM_base :=
    { base := C3
      K_sym := SpatialO3
      symAct := vec3SpatialO3Action μ hμ_pos.le
      S_lat := S_lat0
      S_cont := S_cont0
      C_aniso := fun p ↦ (1 / 6 : ℝ) * (normSq4 p) ^ 2
      p_log := 0
      hC_aniso_nn := fun _ ↦ by positivity
      hS_lim := fun p ↦ by
        have hδ0 := (symanzik_log_anisotropy_tendsto_zero_decimation13 a_UV ha H3.β
          (by positivity : 0 ≤ (1 / 12 : ℝ) * (normSq4 p) ^ 2) 0).2.2
        have hzero : Tendsto (fun m : ℕ ↦ S_lat0 m p - S_cont0 p) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hδ0
          rw [Real.norm_eq_abs]
          simpa [pow_zero, mul_one] using hS_diff m p
        simpa using hzero.add_const (S_cont0 p)
      hS_aniso := fun R hR p m ↦ by
        rw [pow_zero, mul_one]
        have hsc_eq : S_cont0 (R.mulVec p) = S_cont0 p := by
          dsimp only [S_cont0]
          rw [normSq4_orthogonal_invariant hR p]
        have hd1 := hS_diff m (R.mulVec p)
        rw [normSq4_orthogonal_invariant hR p] at hd1
        have hd2 := hS_diff m p
        have hsplit : S_lat0 m (R.mulVec p) - S_lat0 m p =
            (S_lat0 m (R.mulVec p) - S_cont0 (R.mulVec p)) -
              (S_lat0 m p - S_cont0 p) := by
          rw [hsc_eq]
          ring
        rw [hsplit]
        calc |(S_lat0 m (R.mulVec p) - S_cont0 (R.mulVec p)) - (S_lat0 m p - S_cont0 p)|
            ≤ |S_lat0 m (R.mulVec p) - S_cont0 (R.mulVec p)| +
                |S_lat0 m p - S_cont0 p| := abs_sub _ _
          _ ≤ ((1 / 12 : ℝ) * (normSq4 p) ^ 2) *
                ((SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a m) ^ 2 +
              ((1 / 12 : ℝ) * (normSq4 p) ^ 2) *
                ((SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a m) ^ 2 :=
                  add_le_add hd1 hd2
          _ = ((1 / 6 : ℝ) * (normSq4 p) ^ 2) *
                ((SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a m) ^ 2 := by ring }
  have hgrand := grand_synthesis_o4_centreless_continuum_gap
    CentrelessS3 a_UV ha M_base hM_base W0
  have haniso0 :
      let p_bz : Euclid4 := fun μ ↦ (Real.pi / a_UV) * axisVec4 0 μ;
      W0.S_lat 0 (hurwitzRot24.mulVec p_bz) ≠ W0.S_lat 0 p_bz := by
    intro p_bz
    have ha0 : (SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a 0 = a_UV := by
      change a_UV / (13 : ℝ) ^ 0 = a_UV
      simp
    set p1 : Euclid4 := fun μ ↦ Real.pi * axisVec4 0 μ
    have hp_scale : ∀ q : Euclid4,
        latLaplacian4 a_UV (fun μ ↦ (1 / a_UV) * q μ) =
          (1 / a_UV ^ 2) * latLaplacian4 1 q := by
      intro q
      unfold latLaplacian4
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have harg : a_UV * ((1 / a_UV) * q μ) / 2 = 1 * q μ / 2 := by
        field_simp [ha.ne']
      rw [harg]
      field_simp [ha.ne']
    have hp_bz_eq : p_bz = fun μ ↦ (1 / a_UV) * p1 μ := by
      ext μ
      dsimp only [p_bz, p1]
      ring
    have hr_bz_eq : hurwitzRot24.mulVec p_bz =
        fun μ ↦ (1 / a_UV) * (hurwitzRot24.mulVec p1) μ := by
      rw [hp_bz_eq]
      change hurwitzRot24.mulVec ((1 / a_UV) • p1) = (1 / a_UV) • (hurwitzRot24.mulVec p1)
      rw [Matrix.mulVec_smul]
    obtain ⟨hl1, hl2, _⟩ := latLaplacian4_hurwitz_genuine_anisotropy
    have hv1 : latLaplacian4 a_UV p_bz = 4 / a_UV ^ 2 := by
      rw [hp_bz_eq, hp_scale p1, hl1]
      ring
    have hv2 : latLaplacian4 a_UV (hurwitzRot24.mulVec p_bz) = 8 / a_UV ^ 2 := by
      rw [hr_bz_eq, hp_scale (hurwitzRot24.mulVec p1), hl2]
      ring
    change Real.exp (-latLaplacian4 ((SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a 0)
        (hurwitzRot24.mulVec p_bz)) ≠
      Real.exp (-latLaplacian4 ((SwapDefectSpine.decimationScaling13 a_UV ha H3.β).a 0) p_bz)
    rw [ha0, hv1, hv2]
    intro heq
    have hinj := Real.exp_injective heq
    have hpos : 0 < 4 / a_UV ^ 2 := by positivity
    have h8 : (8 : ℝ) / a_UV ^ 2 = 2 * (4 / a_UV ^ 2) := by ring
    rw [h8] at hinj
    linarith [hinj, hpos]
  have ho3_nontriv : ∃ (k : SpatialO3) (ψ : OSHilbert D3),
      ⟪osVacuum D3, ψ⟫ = 0 ∧
      osUnitary D3 (vec3SpatialO3Action μ hμ_pos.le) k ψ ≠ ψ := by
    set e0 : (Fin 3 → ℝ) × (ℕ →₀ ℝ) := (fun i ↦ if i = (0 : Fin 3) then 1 else 0, 0)
    set ψ0 : OSHilbert D3 := osEmbed D3 e0
    refine ⟨spatialO3Cycle, ψ0, ?_, ?_⟩
    · change ⟪osEmbed D3 D3.u0, osEmbed D3 e0⟫ = 0
      rw [osEmbed_inner]
      change (∑ i : Fin 3, (0 : ℝ) * e0.1 i) + finsuppL2Bilin (Finsupp.single 0 1) 0 = 0
      simp
    · intro heq
      have hrot : osUnitary D3 (vec3SpatialO3Action μ hμ_pos.le) spatialO3Cycle ψ0 =
          osEmbed D3 ((vec3SpatialO3Action μ hμ_pos.le).act spatialO3Cycle e0) :=
        (osUnitary_embed_and_group_laws D3 (vec3SpatialO3Action μ hμ_pos.le)).1
          spatialO3Cycle e0
      have hinn1 : ⟪osEmbed D3 e0,
          osUnitary D3 (vec3SpatialO3Action μ hμ_pos.le) spatialO3Cycle ψ0⟫ = 0 := by
        rw [hrot, osEmbed_inner]
        change (∑ i : Fin 3, e0.1 i * (spatialO3Cycle.mat.mulVec e0.1) i) +
          finsuppL2Bilin 0 0 = 0
        simp [e0, spatialO3Cycle, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.reduceEq]
      have hinn2 : ⟪osEmbed D3 e0, ψ0⟫ = 1 := by
        change ⟪osEmbed D3 e0, osEmbed D3 e0⟫ = 1
        rw [osEmbed_inner]
        change (∑ i : Fin 3, e0.1 i * e0.1 i) + finsuppL2Bilin 0 0 = 1
        simp [e0, Fin.sum_univ_three, Fin.reduceEq]
      rw [heq] at hinn1
      linarith
  exact ⟨W0, habove80, haniso0, hgrand.2.2.2.1, ho3_nontriv, hgrand.2.2.2.2.2.2.2.2.1⟩

end OSUnitaryO4Witness

/-! ## Section 4. Direct Type-Coupled Bridge to `ContinuumO4Restoration4D` (`w45 F1` Repair) -/

section OffDiagContinuumO4Bridge

open Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D Aperanton.Peristrophe Aperanton.ContinuumRungBridge4D Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.LatticeGaugeModel4D Aperanton.LatticeGroup4D Aperanton.ContinuumO4Restoration4D
open SignedPerm4

/-- **Repaired Symanzik-to-`OffDiagSchwartzSubmodule` Full `O(4)` Bridge
    (`continuum_o4_of_symanzik_rot35_decay`):**
    If a sequence of `n`-point linear functionals `S_seq k n : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ`
    converges pointwise to `S n`, is invariant under the 24 coordinate-axis permutations at every
    rung `k`, satisfies the off-diagonal shell `L¹` bound `hL1` in the limit, and obeys a Symanzik
    `O(a_k^2)` defect bound at the single Pythagorean rotation `rot01Orthogonal (3 / 5) (4 / 5) _`
    with `a_seq k → 0`, then `S` satisfies full continuum `O(4)` invariance at all orders `n`
    (including improper reflections `O(4) \ SO(4)`). -/
theorem continuum_o4_of_symanzik_rot35_decay
    (S_seq : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (a_seq : ℕ → ℝ) (ha_lim : Tendsto a_seq atTop (𝓝 0))
    (C_rot : ∀ n : ℕ, OffDiagSchwartzSubmodule n → ℝ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ S_seq k n F) atTop (𝓝 (S n F)))
    (hL1 : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ G : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, G.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S n G‖ ≤ B * ∫ x : SpacetimeN n, ‖G.1 x‖)
    (hperm : ∀ (k n : ℕ) (σ : Equiv.Perm (Fin 4)) (F : OffDiagSchwartzSubmodule n),
      S_seq k n (offDiagO4N n (toOrthogonal (ofPerm σ)) F) = S_seq k n F)
    (hrot35_symanzik : ∀ (k n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ‖S_seq k n (offDiagO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) - S_seq k n F‖ ≤
        C_rot n F * (a_seq k) ^ 2) :
    ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F := by
  refine continuum_o4_of_perm_and_rot01 S hL1 ?_ ?_
  · intro n σ F
    refine tendsto_nhds_unique (hconv n (offDiagO4N n (toOrthogonal (ofPerm σ)) F))
      ((hconv n F).congr fun k ↦ (hperm k n σ F).symm)
  · intro n F
    set R35 := rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)
    have ha2 : Tendsto (fun k : ℕ ↦ (a_seq k) ^ 2) atTop (𝓝 0) := by
      simpa using ha_lim.pow 2
    have hCa2 : Tendsto (fun k : ℕ ↦ C_rot n F * (a_seq k) ^ 2) atTop (𝓝 0) := by
      simpa using ha2.const_mul (C_rot n F)
    have hnorm0 : Tendsto
        (fun k : ℕ ↦ ‖S_seq k n (offDiagO4N n R35 F) - S_seq k n F‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hrot35_symanzik k n F) hCa2
    have hdiff0 : Tendsto
        (fun k : ℕ ↦ S_seq k n (offDiagO4N n R35 F) - S_seq k n F) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hdiff_lim := (hconv n (offDiagO4N n R35 F)).sub (hconv n F)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff0)

/-- **Direct `latticeSchwinger` Symanzik `(3/5, 4/5)` Bridge (`lattice_schwinger_o4_of_symanzik_rot35_bound`):**
    Couples a quantitative `C_rot n F * (a_lat (ν k))^2` Symanzik bound on `latticeSchwinger`
    at the single rotation `rot01Orthogonal (3 / 5) (4 / 5) _` directly to
    `ContinuumO4Restoration4D.continuum_o4_of_lattice_perm_and_asymptotic_rot01`. -/
theorem lattice_schwinger_o4_of_symanzik_rot35_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hφ_perm : ∀ (m : ℕ) (σ : Equiv.Perm (Fin 4))
      (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (actSite (ofPerm σ) (isoCompat (N_lat m) (ofPerm σ)) x)
        (actConfIso G (ofPerm σ) U) = φ_lat m x U)
    (ν : ℕ → ℕ)
    (ha_lim : Tendsto (fun k : ℕ ↦ a_lat (ν k)) atTop (𝓝 0))
    (C_rot : ∀ n : ℕ, OffDiagSchwartzSubmodule n → ℝ)
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F)))
    (hL1 : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S n F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖)
    (hrot35_bd : ∀ (k n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ‖latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
          (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
        latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n F.1‖ ≤
          C_rot n F * (a_lat (ν k)) ^ 2) :
    ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F := by
  refine continuum_o4_of_lattice_perm_and_asymptotic_rot01 N_lat a_lat β_lat hs_conj hs_inv
    φ_lat hφ_perm ν S hconv hL1 ?_
  intro n F
  have ha2 : Tendsto (fun k : ℕ ↦ (a_lat (ν k)) ^ 2) atTop (𝓝 0) := by
    simpa using ha_lim.pow 2
  have hCa2 : Tendsto (fun k : ℕ ↦ C_rot n F * (a_lat (ν k)) ^ 2) atTop (𝓝 0) := by
    simpa using ha2.const_mul (C_rot n F)
  have hnorm0 := squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hrot35_bd k n F) hCa2
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0

end OffDiagContinuumO4Bridge

end

end Aperanton.OSUnitarySymmetryAndO4Bridge
