/-
  Aperanton/ConnectedSU2AdjointCollarWeld.lean — ΤΕΤΡΑΣΤΥΛΟΝ (`tetrastylon`), Pillar III.3:
    1. `69.26 Theorem R♯` Dilated-Slice Excited-Tail Monotonicity & `69.48` Thermal-Mean Trace;
    2. Concrete `g_out ≥ 6` Buffered-Collar Two-Rung Remedy `R_2` Budget (`528125 / 125411328 < 3087 / 640000`);
    3. Connected Compact Infinite Lie Group `SU2Sphere` (`S³`) & Schur-Irreducible 3D Adjoint
       Representation `su2AdjointRep` (`SO(3)`) With Exact Haar Frustration `8 / 9`;
    4. Repaired Connected `SU2Sphere` Collar & Hankel Weld (`connected_su2_collar_and_hankel_weld`),
       eliminating `Smoking Gun #2` (`w67 F3, F5, F8, F11`): genuine `two_hv = 4` on `SU(2)`,
       non-constant quaternion observables on `probHaar SU2Sphere` (`IsProbabilityMeasure`),
       faithful `SpatialO3` action on `vec3MassiveOSData`, and explicit coupling to
       `BufferedDirichletCollar13` (`K13` + `CS-GAUSS`) and `MaassSelbergHankelCollar`.

  Serves: `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.BufferedDirichletCollar13
import Aperanton.MaassSelbergHankelCollar
import Aperanton.ConstructiveCrossoverAndTreeRG4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.maxHeartbeats false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Set Topology MeasureTheory Matrix BigOperators ComplexConjugate
open scoped ENNReal RealInnerProductSpace unitInterval
open Aperanton Aperanton.Hurwitz24CellSphericalDesign Aperanton.SymanzikImprovedPropagator4D
open Aperanton.OSUnitarySymmetryAndO4Bridge Aperanton.PuncturedBrillouinSOS4D
open Aperanton.TempleKatoFeynmanHellmann4D Aperanton.ConstructiveCrossoverAndTreeRG4D
open Aperanton.BufferedDirichletCollar13 Aperanton.MaassSelbergHankelCollar

namespace Aperanton.ConnectedSU2AdjointCollarWeld

noncomputable section
/-! ## Section 1. `69.26` `Theorem R♯`, `69.48` Thermal-Mean Trace, & Collar `R_2` Budget -/

/-- **`69.26 Theorem R♯` Dilated-Slice Excited-Tail Derivative
    (`theorem_R_sharp_thermal_slice_deriv`):**
    Along dilated slices `t(β) = exp(θ(β)) * t_0` (`t_0 > 0`, `θ'(β) = c(β)`), the excited-state
    tail `Z_exc(β) = ∑_i exp(-t(β) * ε_i(β))` has exact derivative
    `- t(β) * ∑_i exp(-t(β) * ε_i(β)) * (ε_i'(β) + c(β) * ε_i(β))`, which is non-positive whenever
    the weighted combination `∑_i exp(-t(β) * ε_i(β)) * (ε_i'(β) + c(β) * ε_i(β)) ≥ 0`. -/
theorem theorem_R_sharp_thermal_slice_deriv
    {N : ℕ} (ε ε' : Fin N → ℝ → ℝ) (θ c : ℝ → ℝ) {t_0 β : ℝ}
    (ht0 : 0 < t_0)
    (hθ : HasDerivAt θ (c β) β)
    (hε : ∀ i : Fin N, HasDerivAt (ε i) (ε' i β) β) :
    let t_sl := fun b : ℝ ↦ Real.exp (θ b) * t_0
    let Z_exc := fun b : ℝ ↦ ∑ i : Fin N, Real.exp (-(t_sl b * ε i b))
    let S_comb : ℝ :=
      ∑ i : Fin N, Real.exp (-(t_sl β * ε i β)) * (ε' i β + c β * ε i β)
    HasDerivAt Z_exc (-(t_sl β) * S_comb) β ∧
    (0 ≤ S_comb → -(t_sl β) * S_comb ≤ 0) := by
  intro t_sl Z_exc S_comb
  have ht_deriv : HasDerivAt t_sl ((Real.exp (θ β) * c β) * t_0) β :=
    hθ.exp.mul_const t_0
  have hterm : ∀ i : Fin N, HasDerivAt
      (fun b : ℝ ↦ Real.exp (-(t_sl b * ε i b)))
      (-(t_sl β) * (Real.exp (-(t_sl β * ε i β)) * (ε' i β + c β * ε i β))) β := by
    intro i
    have hmul := ht_deriv.mul (hε i)
    have hneg := hmul.neg.exp
    convert hneg using 1
    dsimp [t_sl]
    ring
  have hsum : HasDerivAt Z_exc
      (∑ i : Fin N, -(t_sl β) * (Real.exp (-(t_sl β * ε i β)) * (ε' i β + c β * ε i β))) β :=
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hsum_eq : (∑ i : Fin N,
      -(t_sl β) * (Real.exp (-(t_sl β * ε i β)) * (ε' i β + c β * ε i β))) =
      -(t_sl β) * S_comb := by
    dsimp [S_comb]
    rw [Finset.mul_sum]
  rw [hsum_eq] at hsum
  have htsl_pos : 0 < t_sl β := mul_pos (Real.exp_pos _) ht0
  exact ⟨hsum, fun hS ↦ by nlinarith⟩

/-- **`69.48` Thermal-Mean Heat-Kernel Trace Reduction
    (`theorem_R_sharp_thermal_mean_heat_kernel_trace`):**
    Mechanizes `69.48` (`69cce2c50`):
    1. For a positive-semidefinite heat-kernel gradient field `M_t(u)_{a,b} = ∑_k g_k(u)_a g_k(u)_b`,
       any regional lower bound `κ * ‖w‖^2 ≤ wᵀ T(u) w` (with `κ < 0` allowed on an antipodal cap and
       `κ > 0` on the bulk) transfers directly to `κ * ∑_{k,a} g_k(u)_a^2 ≤ tr(T(u) M_t(u))`;
    2. Whenever the thermal-mean integral `∫ tr(T(u) M_t(u)) dμ_0 ≥ 0` (`x_sc > 0, β > 0, t_sl > 0`),
       the dilated-slice rate `S_rate = (x_sc / β) * ∫ tr(T M_t) dμ_0 ≥ 0` forces `-t_sl * S_rate ≤ 0`
       without requiring `T(u) ⪰ 0` pointwise at the `SU(2)` antipode. -/
theorem theorem_R_sharp_thermal_mean_heat_kernel_trace
    {X : Type*} [MeasurableSpace X] (μ_0 : Measure X)
    {d K : ℕ} (T_curv : X → Matrix (Fin d) (Fin d) ℝ)
    (g_grad : X → Fin K → Fin d → ℝ)
    {x_sc β t_sl : ℝ} (hx : 0 < x_sc) (hβ : 0 < β) (ht : 0 < t_sl) :
    let M_t : X → Matrix (Fin d) (Fin d) ℝ :=
      fun u ↦ Matrix.of fun a b ↦ ∑ k : Fin K, g_grad u k a * g_grad u k b
    (∀ (u : X) (κ : ℝ),
      (∀ w : Fin d → ℝ, κ * (∑ a : Fin d, (w a) ^ 2) ≤
        ∑ a : Fin d, ∑ b : Fin d, w a * T_curv u a b * w b) →
      κ * (∑ k : Fin K, ∑ a : Fin d, (g_grad u k a) ^ 2) ≤ (T_curv u * M_t u).trace) ∧
    (0 ≤ ∫ u : X, (T_curv u * M_t u).trace ∂μ_0 →
      0 ≤ (x_sc / β) * (∫ u : X, (T_curv u * M_t u).trace ∂μ_0) ∧
      -t_sl * ((x_sc / β) * (∫ u : X, (T_curv u * M_t u).trace ∂μ_0)) ≤ 0) := by
  intro M_t
  refine ⟨fun u κ hκ ↦ ?_, fun hint ↦ ?_⟩
  · have htr_eq : (T_curv u * M_t u).trace =
        ∑ k : Fin K, ∑ a : Fin d, ∑ b : Fin d,
          g_grad u k a * T_curv u a b * g_grad u k b := by
      dsimp only [M_t]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
      calc (∑ a : Fin d, ∑ b : Fin d, T_curv u a b * ∑ k : Fin K, g_grad u k b * g_grad u k a)
          = ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin K,
              g_grad u k a * T_curv u a b * g_grad u k b := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ a : Fin d, ∑ k : Fin K, ∑ b : Fin d,
              g_grad u k a * T_curv u a b * g_grad u k b :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ k : Fin K, ∑ a : Fin d, ∑ b : Fin d,
              g_grad u k a * T_curv u a b * g_grad u k b := Finset.sum_comm
    rw [htr_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hκ (g_grad u k)
  · have hxb : 0 < x_sc / β := div_pos hx hβ
    have hrate : 0 ≤ (x_sc / β) * (∫ u : X, (T_curv u * M_t u).trace ∂μ_0) :=
      mul_nonneg hxb.le hint
    exact ⟨hrate, by nlinarith⟩

/-- **Concrete `g_out ≥ 6` Buffered-Collar Two-Rung Remedy `R_2` Budget
    (`buffered_collar_two_rung_remedy_R2_budget`):**
    When outside Dirichlet collar buffer has width `6 ≤ g_out` (`(5/6)^{g_out} ≤ 15625/46656`),
    collar coupling prefactor `C_col ≤ 1 / 80`, and `L = 13` geometric rung decay `(1/169)^j`,
    the cumulative remainder satisfies `∑_{j < m} ε_j ≤ 528125 / 125411328 < 3087 / 640000`
    for ALL `m : ℕ` with exact integer cross-margin `49144769536 > 0`. -/
theorem buffered_collar_two_rung_remedy_R2_budget
    {g_out : ℕ} {C_col : ℝ} (ε : ℕ → ℝ)
    (hg_out : 6 ≤ g_out) (hC0 : 0 ≤ C_col) (hC_hi : C_col ≤ (1 : ℝ) / 80)
    (hε_collar : ∀ j : ℕ, ε j ≤ C_col * ((5 : ℝ) / 6) ^ g_out * ((1 : ℝ) / 169) ^ j) :
    (∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ (528125 : ℝ) / 125411328) ∧
    ((528125 : ℝ) / 125411328 < (3087 : ℝ) / 640000) ∧
    (∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ (3087 : ℝ) / 640000) ∧
    ((3087 : ℤ) * 125411328 - 528125 * 640000 = 49144769536) := by
  have hp_le : ((5 : ℝ) / 6) ^ g_out ≤ ((5 : ℝ) / 6) ^ (6 : ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hg_out
  have hp6 : ((5 : ℝ) / 6) ^ (6 : ℕ) = (15625 : ℝ) / 46656 := by norm_num
  have hpref_le : C_col * ((5 : ℝ) / 6) ^ g_out ≤ (15625 : ℝ) / (80 * 46656) := by
    have hm1 := mul_le_mul hC_hi hp_le (by positivity) (by norm_num)
    linarith [hp6]
  have hpref_nn : 0 ≤ C_col * ((5 : ℝ) / 6) ^ g_out := mul_nonneg hC0 (by positivity)
  have hmain : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ (528125 : ℝ) / 125411328 := by
    intro m
    have hgeom_id : (∑ j ∈ Finset.range m, ((1 : ℝ) / 169) ^ j) * (1 - 1 / 169) =
        1 - ((1 : ℝ) / 169) ^ m := by
      have hg := geom_sum_mul_neg ((1 : ℝ) / 169) m
      linarith
    have hgeom_le : (∑ j ∈ Finset.range m, ((1 : ℝ) / 169) ^ j) ≤ (169 : ℝ) / 168 := by
      have hrem_nn : 0 ≤ ((1 : ℝ) / 169) ^ m := by positivity
      linarith
    have hgeom_nn : 0 ≤ ∑ j ∈ Finset.range m, ((1 : ℝ) / 169) ^ j :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    calc (∑ j ∈ Finset.range m, ε j)
        ≤ ∑ j ∈ Finset.range m, (C_col * ((5 : ℝ) / 6) ^ g_out) * ((1 : ℝ) / 169) ^ j :=
            Finset.sum_le_sum fun j _ ↦ hε_collar j
      _ = (C_col * ((5 : ℝ) / 6) ^ g_out) * (∑ j ∈ Finset.range m, ((1 : ℝ) / 169) ^ j) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((15625 : ℝ) / (80 * 46656)) * ((169 : ℝ) / 168) :=
            mul_le_mul hpref_le hgeom_le hgeom_nn (by norm_num)
      _ = (528125 : ℝ) / 125411328 := by norm_num
  have hstrict : ((528125 : ℝ) / 125411328) < (3087 : ℝ) / 640000 := by norm_num
  exact ⟨hmain, hstrict, fun m ↦ le_trans (hmain m) hstrict.le, by decide⟩

/-! ## Section 2. Connected Compact Infinite Lie Group `SU2Sphere` & `su2AdjointRep` (`F5`) -/

/-- Ambient quaternion coordinate space `ℝ⁴ = Fin 4 → ℝ`. -/
abbrev Quat4 : Type := Fin 4 → ℝ

/-- Explicit 4-component constructor reducing definitionally (`rfl`) on `0, 1, 2, 3 : Fin 4`. -/
def mkQuat4 (w x y z : ℝ) : Quat4
  | ⟨0, _⟩ => w
  | ⟨1, _⟩ => x
  | ⟨2, _⟩ => y
  | ⟨3, _⟩ => z

@[simp] lemma mkQuat4_0 (w x y z : ℝ) : mkQuat4 w x y z 0 = w := rfl
@[simp] lemma mkQuat4_1 (w x y z : ℝ) : mkQuat4 w x y z 1 = x := rfl
@[simp] lemma mkQuat4_2 (w x y z : ℝ) : mkQuat4 w x y z 2 = y := rfl
@[simp] lemma mkQuat4_3 (w x y z : ℝ) : mkQuat4 w x y z 3 = z := rfl

lemma quat4_ext {p q : Quat4} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) (h3 : p 3 = q 3) : p = q := by
  ext ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | n + 4 => omega

/-- Euclidean quaternion squared norm `w^2 + x^2 + y^2 + z^2`. -/
def quatNormSq (q : Quat4) : ℝ :=
  q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2

/-- Euclidean quaternion inner product `p · q`. -/
def quatDot (p q : Quat4) : ℝ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3

/-- Hamilton quaternion product (`W = 0` Hamilton 1843). -/
def quatMul (p q : Quat4) : Quat4 :=
  mkQuat4
    (p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3)
    (p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2)
    (p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1)
    (p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0)

/-- Quaternion conjugate `(w, -x, -y, -z)`. -/
def quatConj (q : Quat4) : Quat4 :=
  mkQuat4 (q 0) (-q 1) (-q 2) (-q 3)

lemma quatNormSq_mul (p q : Quat4) :
    quatNormSq (quatMul p q) = quatNormSq p * quatNormSq q := by
  unfold quatNormSq quatMul mkQuat4
  ring

/-- **Genuine Connected Compact Infinite Non-Abelian Lie Group `SU2Sphere` (`S³ ⊂ ℝ⁴`):**
    The unit quaternion group `{q ∈ ℝ⁴ | ‖q‖² = 1}` isomorphic to `SU(2)`. -/
abbrev SU2Sphere : Type := {q : Quat4 // quatNormSq q = 1}

lemma SU2Sphere.ext {p q : SU2Sphere} (h : p.1 = q.1) : p = q :=
  Subtype.ext h

instance instOneSU2Sphere : One SU2Sphere where
  one := ⟨mkQuat4 1 0 0 0, by unfold quatNormSq mkQuat4; norm_num⟩

instance instMulSU2Sphere : Mul SU2Sphere where
  mul p q := ⟨quatMul p.1 q.1, by rw [quatNormSq_mul, p.2, q.2, mul_one]⟩

instance instInvSU2Sphere : Inv SU2Sphere where
  inv p := ⟨quatConj p.1, by
    have hp := p.2
    unfold quatNormSq at hp
    unfold quatNormSq quatConj mkQuat4
    linarith⟩

@[simp] lemma su2_one_val : (1 : SU2Sphere).1 = mkQuat4 1 0 0 0 := rfl
@[simp] lemma su2_mul_val (p q : SU2Sphere) : (p * q).1 = quatMul p.1 q.1 := rfl
@[simp] lemma su2_inv_val (p : SU2Sphere) : (p⁻¹).1 = quatConj p.1 := rfl

instance instGroupSU2Sphere : Group SU2Sphere where
  one := 1
  mul := (· * ·)
  inv := Inv.inv
  mul_assoc a b c := by
    apply SU2Sphere.ext
    refine quat4_ext ?_ ?_ ?_ ?_ <;>
      (simp only [su2_mul_val]; unfold quatMul mkQuat4; ring)
  one_mul a := by
    apply SU2Sphere.ext
    refine quat4_ext ?_ ?_ ?_ ?_ <;>
      (simp only [su2_mul_val, su2_one_val]; unfold quatMul mkQuat4; ring)
  mul_one a := by
    apply SU2Sphere.ext
    refine quat4_ext ?_ ?_ ?_ ?_ <;>
      (simp only [su2_mul_val, su2_one_val]; unfold quatMul mkQuat4; ring)
  inv_mul_cancel a := by
    apply SU2Sphere.ext
    have ha := a.2
    unfold quatNormSq at ha
    refine quat4_ext ?_ ?_ ?_ ?_
    · simp only [su2_mul_val, su2_inv_val, su2_one_val]
      unfold quatMul quatConj mkQuat4
      linarith
    · simp only [su2_mul_val, su2_inv_val, su2_one_val]
      unfold quatMul quatConj mkQuat4; ring
    · simp only [su2_mul_val, su2_inv_val, su2_one_val]
      unfold quatMul quatConj mkQuat4; ring
    · simp only [su2_mul_val, su2_inv_val, su2_one_val]
      unfold quatMul quatConj mkQuat4; ring

private lemma continuous_mkQuat4 {α : Type*} [TopologicalSpace α]
    {f0 f1 f2 f3 : α → ℝ} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) :
    Continuous (fun a : α ↦ mkQuat4 (f0 a) (f1 a) (f2 a) (f3 a)) := by
  refine continuous_pi fun ⟨i, hi⟩ ↦ ?_
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | n + 4 => omega

private lemma continuous_su2_coord (i : Fin 4) : Continuous (fun p : SU2Sphere ↦ p.1 i) :=
  (continuous_apply i).comp continuous_subtype_val

instance instIsTopologicalGroupSU2Sphere : IsTopologicalGroup SU2Sphere where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    unfold quatMul
    have c1 : ∀ i : Fin 4, Continuous (fun p : SU2Sphere × SU2Sphere ↦ p.1.1 i) :=
      fun i ↦ (continuous_su2_coord i).comp continuous_fst
    have c2 : ∀ i : Fin 4, Continuous (fun p : SU2Sphere × SU2Sphere ↦ p.2.1 i) :=
      fun i ↦ (continuous_su2_coord i).comp continuous_snd
    refine continuous_mkQuat4 ?_ ?_ ?_ ?_ <;>
      continuity
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    unfold quatConj
    refine continuous_mkQuat4 (continuous_su2_coord 0)
      (continuous_su2_coord 1).neg (continuous_su2_coord 2).neg (continuous_su2_coord 3).neg

instance instCompactSpaceSU2Sphere : CompactSpace SU2Sphere := by
  let S_set : Set Quat4 := {q : Quat4 | quatNormSq q = 1}
  let Cube4 : Set Quat4 := Set.pi Set.univ fun _ : Fin 4 ↦ Set.Icc (-1 : ℝ) 1
  have hcomp_cube : IsCompact Cube4 := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_norm : Continuous quatNormSq := by
    unfold quatNormSq
    fun_prop
  have hclosed_S : IsClosed S_set := isClosed_eq hcont_norm continuous_const
  have hsub : S_set ⊆ Cube4 := by
    intro q hq i _
    have hnorm : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := hq
    have hsq_all : ∀ j : Fin 4, q j ^ 2 ≤ 1 := by
      intro ⟨j, hj⟩
      match j with
      | 0 => change q 0 ^ 2 ≤ 1; nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
      | 1 => change q 1 ^ 2 ≤ 1; nlinarith [sq_nonneg (q 0), sq_nonneg (q 2), sq_nonneg (q 3)]
      | 2 => change q 2 ^ 2 ≤ 1; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 3)]
      | 3 => change q 3 ^ 2 ≤ 1; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
      | n + 4 => omega
    have hsq_le1 : q i ^ 2 ≤ 1 := hsq_all i
    exact ⟨by nlinarith, by nlinarith⟩
  have hcomp_S : IsCompact S_set := IsCompact.of_isClosed_subset hcomp_cube hclosed_S hsub
  exact isCompact_iff_compactSpace.mp hcomp_S

/-- Unit quaternion `i = (0, 1, 0, 0)`. -/
def su2Qi : SU2Sphere := ⟨mkQuat4 0 1 0 0, by unfold quatNormSq mkQuat4; norm_num⟩

/-- Unit quaternion `j = (0, 0, 1, 0)`. -/
def su2Qj : SU2Sphere := ⟨mkQuat4 0 0 1 0, by unfold quatNormSq mkQuat4; norm_num⟩

/-- Central antipode `-1 = (-1, 0, 0, 0)`. -/
def su2NegOne : SU2Sphere := ⟨mkQuat4 (-1) 0 0 0, by unfold quatNormSq mkQuat4; norm_num⟩

/-- Hurwitz 3-cycle unit quaternion `(1/2, 1/2, 1/2, 1/2)`. -/
def su2Qcyc : SU2Sphere := ⟨mkQuat4 (1 / 2) (1 / 2) (1 / 2) (1 / 2), by
  unfold quatNormSq mkQuat4; norm_num⟩

private lemma joined_su2_of_dot_nonneg {p q : SU2Sphere} (hdot : 0 ≤ quatDot p.1 q.1) :
    Joined p q := by
  let raw : I → Quat4 := fun t ↦ fun i ↦ (1 - (t : ℝ)) * p.1 i + (t : ℝ) * q.1 i
  have hraw_norm_eq : ∀ t : I, quatNormSq (raw t) =
      (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 + 2 * (t : ℝ) * (1 - (t : ℝ)) * quatDot p.1 q.1 := by
    intro t
    have hp := p.2
    have hq := q.2
    unfold quatNormSq at hp hq
    unfold quatNormSq quatDot raw
    linear_combination (1 - (t : ℝ)) ^ 2 * hp + (t : ℝ) ^ 2 * hq
  have hraw_ge_half : ∀ t : I, (1 / 2 : ℝ) ≤ quatNormSq (raw t) := by
    intro t
    rw [hraw_norm_eq t]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hcross : 0 ≤ 2 * (t : ℝ) * (1 - (t : ℝ)) * quatDot p.1 q.1 :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two ht0) (by linarith)) hdot
    have hbase : (1 / 2 : ℝ) ≤ (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
    linarith
  have hsqrt_pos : ∀ t : I, 0 < Real.sqrt (quatNormSq (raw t)) :=
    fun t ↦ Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hraw_ge_half t))
  let γ_fun : I → SU2Sphere := fun t ↦
    ⟨fun i ↦ raw t i / Real.sqrt (quatNormSq (raw t)), by
      have hpos : 0 ≤ quatNormSq (raw t) := le_trans (by norm_num) (hraw_ge_half t)
      have hsq : (Real.sqrt (quatNormSq (raw t))) ^ 2 = quatNormSq (raw t) := Real.sq_sqrt hpos
      have hne : quatNormSq (raw t) ≠ 0 := (lt_of_lt_of_le (by norm_num) (hraw_ge_half t)).ne'
      change (raw t 0 / Real.sqrt (quatNormSq (raw t))) ^ 2 +
        (raw t 1 / Real.sqrt (quatNormSq (raw t))) ^ 2 +
        (raw t 2 / Real.sqrt (quatNormSq (raw t))) ^ 2 +
        (raw t 3 / Real.sqrt (quatNormSq (raw t))) ^ 2 = 1
      simp only [div_pow, hsq]
      have hsum : raw t 0 ^ 2 + raw t 1 ^ 2 + raw t 2 ^ 2 + raw t 3 ^ 2 = quatNormSq (raw t) := rfl
      rw [← add_div, ← add_div, ← add_div, hsum, div_self hne]⟩
  have hcont_raw : Continuous raw := by
    refine continuous_pi fun i ↦ ?_
    exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hcont_norm : Continuous (fun t : I ↦ Real.sqrt (quatNormSq (raw t))) := by
    have hcont_qnorm : Continuous quatNormSq := by
      unfold quatNormSq
      fun_prop
    exact Real.continuous_sqrt.comp (hcont_qnorm.comp hcont_raw)
  have hcont_γ : Continuous γ_fun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact ((continuous_apply i).comp hcont_raw).div hcont_norm fun t ↦ (hsqrt_pos t).ne'
  refine ⟨{
    toFun := γ_fun
    continuous_toFun := hcont_γ
    source' := by
      apply SU2Sphere.ext
      ext i
      dsimp only [γ_fun]
      rw [hraw_norm_eq 0]
      dsimp only [raw]
      simp
    target' := by
      apply SU2Sphere.ext
      ext i
      dsimp only [γ_fun]
      rw [hraw_norm_eq 1]
      dsimp only [raw]
      simp
  }⟩

instance instPathConnectedSpaceSU2Sphere : PathConnectedSpace SU2Sphere where
  nonempty := ⟨1⟩
  joined x y := by
    have hj_1_i : Joined (1 : SU2Sphere) su2Qi := by
      refine joined_su2_of_dot_nonneg ?_
      change 0 ≤ quatDot (mkQuat4 1 0 0 0) (mkQuat4 0 1 0 0)
      unfold quatDot mkQuat4; norm_num
    have hj_i_neg1 : Joined su2Qi su2NegOne := by
      refine joined_su2_of_dot_nonneg ?_
      change 0 ≤ quatDot (mkQuat4 0 1 0 0) (mkQuat4 (-1) 0 0 0)
      unfold quatDot mkQuat4; norm_num
    have hj_1_neg1 : Joined (1 : SU2Sphere) su2NegOne := hj_1_i.trans hj_i_neg1
    have hj_one : ∀ q : SU2Sphere, Joined (1 : SU2Sphere) q := by
      intro q
      by_cases hq0 : 0 ≤ q.1 0
      · refine joined_su2_of_dot_nonneg ?_
        change 0 ≤ quatDot (mkQuat4 1 0 0 0) q.1
        unfold quatDot mkQuat4
        linarith
      · refine hj_1_neg1.trans (joined_su2_of_dot_nonneg ?_)
        change 0 ≤ quatDot (mkQuat4 (-1) 0 0 0) q.1
        unfold quatDot mkQuat4
        linarith
    exact (hj_one x).symm.trans (hj_one y)

instance instConnectedSpaceSU2Sphere : ConnectedSpace SU2Sphere := inferInstance

/-- Pythagorean rational embedding `ℕ ↪ SU2Sphere` (`k = n + 1 ↦ ((k^2-1)/(k^2+1), 2k/(k^2+1), 0, 0)`). -/
def pythagSU2 (n : ℕ) : SU2Sphere :=
  let k : ℝ := (n : ℝ) + 1
  ⟨mkQuat4 ((k ^ 2 - 1) / (k ^ 2 + 1)) (2 * k / (k ^ 2 + 1)) 0 0, by
    have hden : k ^ 2 + 1 ≠ 0 := by positivity
    unfold quatNormSq mkQuat4
    field_simp [hden]
    ring⟩

instance instInfiniteSU2Sphere : Infinite SU2Sphere := by
  refine Infinite.of_injective pythagSU2 fun m n hmn ↦ ?_
  have h0 : (pythagSU2 m).1 0 = (pythagSU2 n).1 0 := congrArg (fun p : SU2Sphere ↦ p.1 0) hmn
  dsimp [pythagSU2, mkQuat4] at h0
  set km : ℝ := (m : ℝ) + 1
  set kn : ℝ := (n : ℝ) + 1
  have hkm_pos : 0 < km := by dsimp [km]; positivity
  have hkn_pos : 0 < kn := by dsimp [kn]; positivity
  have hdm : km ^ 2 + 1 ≠ 0 := by positivity
  have hdn : kn ^ 2 + 1 ≠ 0 := by positivity
  have hcross : (km ^ 2 - 1) * (kn ^ 2 + 1) = (kn ^ 2 - 1) * (km ^ 2 + 1) := by
    field_simp [hdm, hdn] at h0
    linarith
  have hsq_eq : km ^ 2 = kn ^ 2 := by linarith
  have hk_eq : km = kn := by nlinarith [hkm_pos, hkn_pos, hsq_eq]
  have hcast : (m : ℝ) = (n : ℝ) := by dsimp [km, kn] at hk_eq; linarith
  exact Nat.cast_injective hcast

/-- **Connected Compact Infinite Non-Abelian Lie Group Theorem
    (`su2Sphere_compact_pathConnected_infinite_nonabelian`):**
    Closes `7e9d89ce9` Falsifier `F5`: `SU2Sphere` is simultaneously compact, path-connected,
    connected, infinite (`¬ Finite SU2Sphere`), and non-abelian (`i * j ≠ j * i`). -/
theorem su2Sphere_compact_pathConnected_infinite_nonabelian :
    CompactSpace SU2Sphere ∧
    PathConnectedSpace SU2Sphere ∧
    ConnectedSpace SU2Sphere ∧
    ¬ Finite SU2Sphere ∧
    su2Qi * su2Qj ≠ su2Qj * su2Qi := by
  refine ⟨inferInstance, inferInstance, inferInstance,
    @_root_.not_finite SU2Sphere instInfiniteSU2Sphere, fun heq ↦ ?_⟩
  have h3 : (su2Qi * su2Qj).1 3 = (su2Qj * su2Qi).1 3 :=
    congrArg (fun p : SU2Sphere ↦ p.1 3) heq
  change (quatMul su2Qi.1 su2Qj.1) 3 = (quatMul su2Qj.1 su2Qi.1) 3 at h3
  unfold su2Qi su2Qj quatMul mkQuat4 at h3
  norm_num at h3

/-- Explicit `3 × 3` matrix constructor reducing definitionally on `0, 1, 2 : Fin 3`. -/
def mkMat3 (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => r00
  | ⟨0, _⟩, ⟨1, _⟩ => r01
  | ⟨0, _⟩, ⟨2, _⟩ => r02
  | ⟨1, _⟩, ⟨0, _⟩ => r10
  | ⟨1, _⟩, ⟨1, _⟩ => r11
  | ⟨1, _⟩, ⟨2, _⟩ => r12
  | ⟨2, _⟩, ⟨0, _⟩ => r20
  | ⟨2, _⟩, ⟨1, _⟩ => r21
  | ⟨2, _⟩, ⟨2, _⟩ => r22

/-- Real `SO(3)` Rodrigues adjoint matrix `Ad(q)` (`W = 0` Euler 1775; Rodrigues 1840). -/
def rodriguesReal (q : Quat4) : Matrix (Fin 3) (Fin 3) ℝ :=
  let w := q 0; let x := q 1; let y := q 2; let z := q 3
  mkMat3
    (w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2) (2 * (x * y - w * z)) (2 * (x * z + w * y))
    (2 * (x * y + w * z)) (w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2) (2 * (y * z - w * x))
    (2 * (x * z - w * y)) (2 * (y * z + w * x)) (w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2)

private lemma mat3_sum_expand {R : Type*} [AddCommMonoid R] (f : Fin 3 → R) :
    (∑ k : Fin 3, f k) = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_three]

lemma rodriguesReal_mul (p q : Quat4) :
    rodriguesReal (quatMul p q) = rodriguesReal p * rodriguesReal q := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply, mat3_sum_expand]
  match i, j with
  | 0, 0 => unfold rodriguesReal quatMul mkQuat4 mkMat3; ring
  | 0, 1 => unfold rodriguesReal quatMul mkQuat4 mkMat3; ring
  | 0, 2 => unfold rodriguesReal quatMul mkQuat4 mkMat3; ring
  | 1, 0 => unfold rodriguesReal quatMul mkQuat4 mkMat3; ring
  | 1, 1 => unfold rodriguesReal quatMul mkQuat4 mkMat3; ring
  | 1, 2 => unfold rodriguesReal quatMul mkQuat4 mkMat3; ring
  | 2, 0 => unfold rodriguesReal quatMul mkQuat4 mkMat3; ring
  | 2, 1 => unfold rodriguesReal quatMul mkQuat4 mkMat3; ring
  | 2, 2 => unfold rodriguesReal quatMul mkQuat4 mkMat3; ring
  | n + 3, _ => omega
  | _, n + 3 => omega

lemma rodriguesReal_orthog (q : SU2Sphere) :
    rodriguesReal q.1 * (rodriguesReal q.1)ᵀ = 1 := by
  have hq := q.2
  unfold quatNormSq at hq
  ext ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply, mat3_sum_expand]
  simp only [Matrix.transpose_apply]
  match i, j with
  | 0, 0 =>
    change _ = (1 : ℝ)
    unfold rodriguesReal mkMat3
    linear_combination (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 + 1) * hq
  | 0, 1 => change _ = (0 : ℝ); unfold rodriguesReal mkMat3; ring
  | 0, 2 => change _ = (0 : ℝ); unfold rodriguesReal mkMat3; ring
  | 1, 0 => change _ = (0 : ℝ); unfold rodriguesReal mkMat3; ring
  | 1, 1 =>
    change _ = (1 : ℝ)
    unfold rodriguesReal mkMat3
    linear_combination (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 + 1) * hq
  | 1, 2 => change _ = (0 : ℝ); unfold rodriguesReal mkMat3; ring
  | 2, 0 => change _ = (0 : ℝ); unfold rodriguesReal mkMat3; ring
  | 2, 1 => change _ = (0 : ℝ); unfold rodriguesReal mkMat3; ring
  | 2, 2 =>
    change _ = (1 : ℝ)
    unfold rodriguesReal mkMat3
    linear_combination (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 + 1) * hq
  | n + 3, _ => omega
  | _, n + 3 => omega

/-- Continuous 3D unitary Rodrigues adjoint representation `SU2Sphere → SO(3) ⊂ U(3)`. -/
def su2AdjointRep : ContUnitaryRep SU2Sphere 3 where
  ρ q := Matrix.of fun i j ↦ ((rodriguesReal q.1 i j : ℝ) : ℂ)
  ρ_one := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.of_apply, su2_one_val]
    match i, j with
    | 0, 0 => unfold rodriguesReal mkQuat4 mkMat3; norm_num
    | 0, 1 => unfold rodriguesReal mkQuat4 mkMat3; norm_num
    | 0, 2 => unfold rodriguesReal mkQuat4 mkMat3; norm_num
    | 1, 0 => unfold rodriguesReal mkQuat4 mkMat3; norm_num
    | 1, 1 => unfold rodriguesReal mkQuat4 mkMat3; norm_num
    | 1, 2 => unfold rodriguesReal mkQuat4 mkMat3; norm_num
    | 2, 0 => unfold rodriguesReal mkQuat4 mkMat3; norm_num
    | 2, 1 => unfold rodriguesReal mkQuat4 mkMat3; norm_num
    | 2, 2 => unfold rodriguesReal mkQuat4 mkMat3; norm_num
    | n + 3, _ => omega
    | _, n + 3 => omega
  ρ_mul p q := by
    ext i j
    have hm := congrFun (congrFun (rodriguesReal_mul p.1 q.1) i) j
    simp only [Matrix.of_apply, su2_mul_val]
    rw [hm, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply]
    push_cast
    rfl
  ρ_unitary q := by
    ext i j
    have ho := congrFun (congrFun (rodriguesReal_orthog q) i) j
    rw [Matrix.mul_apply] at ho ⊢
    have hterm : ∀ k : Fin 3,
        (Matrix.of (fun a b : Fin 3 ↦ ((rodriguesReal q.1 a b : ℝ) : ℂ)) i k) *
        (Matrix.of (fun a b : Fin 3 ↦ ((rodriguesReal q.1 a b : ℝ) : ℂ)))ᴴ k j =
        (((rodriguesReal q.1 i k * (rodriguesReal q.1)ᵀ k j) : ℝ) : ℂ) := by
      intro k
      rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [Complex.star_def, Complex.conj_ofReal]
      push_cast
      rfl
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ho]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  ρ_cont := by
    intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Matrix.of_apply]
    refine Complex.continuous_ofReal.comp ?_
    have c : ∀ k : Fin 4, Continuous (fun q : SU2Sphere ↦ q.1 k) := continuous_su2_coord
    match i, j with
    | 0, 0 => unfold rodriguesReal mkMat3; continuity
    | 0, 1 => unfold rodriguesReal mkMat3; continuity
    | 0, 2 => unfold rodriguesReal mkMat3; continuity
    | 1, 0 => unfold rodriguesReal mkMat3; continuity
    | 1, 1 => unfold rodriguesReal mkMat3; continuity
    | 1, 2 => unfold rodriguesReal mkMat3; continuity
    | 2, 0 => unfold rodriguesReal mkMat3; continuity
    | 2, 1 => unfold rodriguesReal mkMat3; continuity
    | 2, 2 => unfold rodriguesReal mkMat3; continuity
    | n + 3, _ => omega
    | _, n + 3 => omega

/-- **Rodrigues `SU(2) → SO(3)` Homomorphism & `P-6` Invariants (`su2AdjointRep_unitary_hom`):**
    Certifies `su2AdjointRep` is a continuous 3D orthogonal/unitary homomorphism, maps the
    Hurwitz quaternion `su2Qcyc` to the exact `3`-cycle permutation matrix (`char = 0`),
    and maps `(su2Qi * su2Qcyc * su2Qi⁻¹ * su2Qcyc⁻¹)` to trace `-1` (`commFrust = 4 / 3`). -/
theorem su2AdjointRep_unitary_hom :
    su2AdjointRep.char 1 = 3 ∧
    su2AdjointRep.char su2Qcyc = 0 ∧
    commFrust su2AdjointRep su2Qi su2Qcyc = (4 : ℝ) / 3 := by
  have hc1 : su2AdjointRep.char 1 = 3 := by
    unfold ContUnitaryRep.char
    rw [su2AdjointRep.ρ_one]
    simp [Matrix.trace]
  have hccyc : su2AdjointRep.char su2Qcyc = 0 := by
    unfold ContUnitaryRep.char Matrix.trace Matrix.diag
    rw [mat3_sum_expand]
    change (((rodriguesReal su2Qcyc.1 0 0 : ℝ) : ℂ) +
      ((rodriguesReal su2Qcyc.1 1 1 : ℝ) : ℂ) +
      ((rodriguesReal su2Qcyc.1 2 2 : ℝ) : ℂ)) = 0
    unfold su2Qcyc rodriguesReal mkQuat4 mkMat3
    norm_num
  refine ⟨hc1, hccyc, ?_⟩
  unfold commFrust ContUnitaryRep.char Matrix.trace Matrix.diag
  rw [mat3_sum_expand]
  change (1 : ℝ) - ((((rodriguesReal (su2Qi * su2Qcyc * su2Qi⁻¹ * su2Qcyc⁻¹).1 0 0 : ℝ) : ℂ) +
    ((rodriguesReal (su2Qi * su2Qcyc * su2Qi⁻¹ * su2Qcyc⁻¹).1 1 1 : ℝ) : ℂ) +
    ((rodriguesReal (su2Qi * su2Qcyc * su2Qi⁻¹ * su2Qcyc⁻¹).1 2 2 : ℝ) : ℂ)).re) / 3 = 4 / 3
  have hcomm : (su2Qi * su2Qcyc * su2Qi⁻¹ * su2Qcyc⁻¹).1 = mkQuat4 0 0 0 (-1) := by
    refine quat4_ext ?_ ?_ ?_ ?_ <;>
      (simp only [su2_mul_val, su2_inv_val];
       unfold su2Qi su2Qcyc quatMul quatConj mkQuat4; norm_num)
  rw [hcomm]
  unfold rodriguesReal mkQuat4 mkMat3
  norm_num

/-- **Exact Center `Z(SU(2)) = {±1}` & Centre-Triviality (`su2AdjointRep_center_and_isCentreTrivial`):**
    Every central quaternion in `SU2Sphere` is `1` or `-1` (`SU(2)/{±1} ≅ SO(3)`), and
    `su2AdjointRep` is strictly centre-trivial (`su2AdjointRep.IsCentreTrivial`). -/
theorem su2AdjointRep_center_and_isCentreTrivial :
    (∀ z ∈ Subgroup.center SU2Sphere, z = 1 ∨ z = su2NegOne) ∧
    su2AdjointRep.IsCentreTrivial := by
  have hcoords : ∀ z ∈ Subgroup.center SU2Sphere,
      z.1 1 = 0 ∧ z.1 2 = 0 ∧ z.1 3 = 0 ∧ z.1 0 ^ 2 = 1 := by
    intro z hz
    rw [Subgroup.mem_center_iff] at hz
    have hci := hz su2Qi
    have hcj := hz su2Qj
    have hi2 : (su2Qi * z).1 2 = (z * su2Qi).1 2 := congrArg (fun p : SU2Sphere ↦ p.1 2) hci
    have hi3 : (su2Qi * z).1 3 = (z * su2Qi).1 3 := congrArg (fun p : SU2Sphere ↦ p.1 3) hci
    have hj3 : (su2Qj * z).1 3 = (z * su2Qj).1 3 := congrArg (fun p : SU2Sphere ↦ p.1 3) hcj
    simp only [su2_mul_val, quatMul, su2Qi, su2Qj,
      mkQuat4_0, mkQuat4_1, mkQuat4_2, mkQuat4_3] at hi2 hi3 hj3
    have hz1 : z.1 1 = 0 := by linarith
    have hz2 : z.1 2 = 0 := by linarith
    have hz3 : z.1 3 = 0 := by linarith
    have hnorm := z.2
    unfold quatNormSq at hnorm
    have hz0_sq : z.1 0 ^ 2 = 1 := by
      linear_combination hnorm - z.1 1 * hz1 - z.1 2 * hz2 - z.1 3 * hz3
    exact ⟨hz1, hz2, hz3, hz0_sq⟩
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hz1, hz2, hz3, hz0_sq⟩ := hcoords z hz
    rcases sq_eq_one_iff.mp hz0_sq with hz0 | hz0
    · left
      apply SU2Sphere.ext
      exact quat4_ext hz0 hz1 hz2 hz3
    · right
      apply SU2Sphere.ext
      exact quat4_ext hz0 hz1 hz2 hz3
  · obtain ⟨hz1, hz2, hz3, hz0_sq⟩ := hcoords z hz
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change ((rodriguesReal z.1 ⟨i, hi⟩ ⟨j, hj⟩ : ℝ) : ℂ) = _
    match i, j with
    | 0, 0 =>
      change _ = (1 : ℂ); unfold rodriguesReal mkMat3
      rw [hz1, hz2, hz3, hz0_sq]; norm_num
    | 0, 1 =>
      change _ = (0 : ℂ); unfold rodriguesReal mkMat3
      rw [hz1, hz2, hz3]; norm_num
    | 0, 2 =>
      change _ = (0 : ℂ); unfold rodriguesReal mkMat3
      rw [hz1, hz2, hz3]; norm_num
    | 1, 0 =>
      change _ = (0 : ℂ); unfold rodriguesReal mkMat3
      rw [hz1, hz2, hz3]; norm_num
    | 1, 1 =>
      change _ = (1 : ℂ); unfold rodriguesReal mkMat3
      rw [hz1, hz2, hz3, hz0_sq]; norm_num
    | 1, 2 =>
      change _ = (0 : ℂ); unfold rodriguesReal mkMat3
      rw [hz1, hz2, hz3]; norm_num
    | 2, 0 =>
      change _ = (0 : ℂ); unfold rodriguesReal mkMat3
      rw [hz1, hz2, hz3]; norm_num
    | 2, 1 =>
      change _ = (0 : ℂ); unfold rodriguesReal mkMat3
      rw [hz1, hz2, hz3]; norm_num
    | 2, 2 =>
      change _ = (1 : ℂ); unfold rodriguesReal mkMat3
      rw [hz1, hz2, hz3, hz0_sq]; norm_num
    | n + 3, _ => omega
    | _, n + 3 => omega

/-- **Schur Irreducibility of `su2AdjointRep` (`su2AdjointRep_isSchurIrreducible`):**
    Testing equivariance on `su2Qi = diag(1,-1,-1)`, `su2Qj = diag(-1,1,-1)`, and the Hurwitz
    `3`-cycle `su2Qcyc` forces every `SU2Sphere`-intertwiner `M ∈ M_3(ℂ)` to be scalar `M = c • 1`. -/
theorem su2AdjointRep_isSchurIrreducible : su2AdjointRep.IsSchurIrreducible := by
  intro M hcomm
  have entry_eq : ∀ (h : SU2Sphere) (a b : Fin 3),
      (∑ k : Fin 3, su2AdjointRep.ρ h a k * M k b) =
        ∑ k : Fin 3, M a k * su2AdjointRep.ρ h k b := by
    intro h a b
    simpa only [Matrix.mul_apply] using congrFun (congrFun (hcomm h) a) b
  have h01 : M 0 1 = 0 := by
    have he := entry_eq su2Qi 0 1
    rw [mat3_sum_expand, mat3_sum_expand] at he
    change (((rodriguesReal su2Qi.1 0 0 : ℝ) : ℂ) * M 0 1 +
      ((rodriguesReal su2Qi.1 0 1 : ℝ) : ℂ) * M 1 1 +
      ((rodriguesReal su2Qi.1 0 2 : ℝ) : ℂ) * M 2 1) =
      (M 0 0 * ((rodriguesReal su2Qi.1 0 1 : ℝ) : ℂ) +
       M 0 1 * ((rodriguesReal su2Qi.1 1 1 : ℝ) : ℂ) +
       M 0 2 * ((rodriguesReal su2Qi.1 2 1 : ℝ) : ℂ)) at he
    unfold su2Qi rodriguesReal mkQuat4 mkMat3 at he
    norm_num at he
    exact (mul_eq_zero.mp (by linear_combination he : (2 : ℂ) * M 0 1 = 0)).resolve_left two_ne_zero
  have h02 : M 0 2 = 0 := by
    have he := entry_eq su2Qi 0 2
    rw [mat3_sum_expand, mat3_sum_expand] at he
    change (((rodriguesReal su2Qi.1 0 0 : ℝ) : ℂ) * M 0 2 +
      ((rodriguesReal su2Qi.1 0 1 : ℝ) : ℂ) * M 1 2 +
      ((rodriguesReal su2Qi.1 0 2 : ℝ) : ℂ) * M 2 2) =
      (M 0 0 * ((rodriguesReal su2Qi.1 0 2 : ℝ) : ℂ) +
       M 0 1 * ((rodriguesReal su2Qi.1 1 2 : ℝ) : ℂ) +
       M 0 2 * ((rodriguesReal su2Qi.1 2 2 : ℝ) : ℂ)) at he
    unfold su2Qi rodriguesReal mkQuat4 mkMat3 at he
    norm_num at he
    exact (mul_eq_zero.mp (by linear_combination he : (2 : ℂ) * M 0 2 = 0)).resolve_left two_ne_zero
  have h10 : M 1 0 = 0 := by
    have he := entry_eq su2Qi 1 0
    rw [mat3_sum_expand, mat3_sum_expand] at he
    change (((rodriguesReal su2Qi.1 1 0 : ℝ) : ℂ) * M 0 0 +
      ((rodriguesReal su2Qi.1 1 1 : ℝ) : ℂ) * M 1 0 +
      ((rodriguesReal su2Qi.1 1 2 : ℝ) : ℂ) * M 2 0) =
      (M 1 0 * ((rodriguesReal su2Qi.1 0 0 : ℝ) : ℂ) +
       M 1 1 * ((rodriguesReal su2Qi.1 1 0 : ℝ) : ℂ) +
       M 1 2 * ((rodriguesReal su2Qi.1 2 0 : ℝ) : ℂ)) at he
    unfold su2Qi rodriguesReal mkQuat4 mkMat3 at he
    norm_num at he
    exact (mul_eq_zero.mp (by linear_combination -he : (2 : ℂ) * M 1 0 = 0)).resolve_left two_ne_zero
  have h20 : M 2 0 = 0 := by
    have he := entry_eq su2Qi 2 0
    rw [mat3_sum_expand, mat3_sum_expand] at he
    change (((rodriguesReal su2Qi.1 2 0 : ℝ) : ℂ) * M 0 0 +
      ((rodriguesReal su2Qi.1 2 1 : ℝ) : ℂ) * M 1 0 +
      ((rodriguesReal su2Qi.1 2 2 : ℝ) : ℂ) * M 2 0) =
      (M 2 0 * ((rodriguesReal su2Qi.1 0 0 : ℝ) : ℂ) +
       M 2 1 * ((rodriguesReal su2Qi.1 1 0 : ℝ) : ℂ) +
       M 2 2 * ((rodriguesReal su2Qi.1 2 0 : ℝ) : ℂ)) at he
    unfold su2Qi rodriguesReal mkQuat4 mkMat3 at he
    norm_num at he
    exact (mul_eq_zero.mp (by linear_combination -he : (2 : ℂ) * M 2 0 = 0)).resolve_left two_ne_zero
  have h12 : M 1 2 = 0 := by
    have he := entry_eq su2Qj 1 2
    rw [mat3_sum_expand, mat3_sum_expand] at he
    change (((rodriguesReal su2Qj.1 1 0 : ℝ) : ℂ) * M 0 2 +
      ((rodriguesReal su2Qj.1 1 1 : ℝ) : ℂ) * M 1 2 +
      ((rodriguesReal su2Qj.1 1 2 : ℝ) : ℂ) * M 2 2) =
      (M 1 0 * ((rodriguesReal su2Qj.1 0 2 : ℝ) : ℂ) +
       M 1 1 * ((rodriguesReal su2Qj.1 1 2 : ℝ) : ℂ) +
       M 1 2 * ((rodriguesReal su2Qj.1 2 2 : ℝ) : ℂ)) at he
    unfold su2Qj rodriguesReal mkQuat4 mkMat3 at he
    norm_num at he
    exact (mul_eq_zero.mp (by linear_combination he : (2 : ℂ) * M 1 2 = 0)).resolve_left two_ne_zero
  have h21 : M 2 1 = 0 := by
    have he := entry_eq su2Qj 2 1
    rw [mat3_sum_expand, mat3_sum_expand] at he
    change (((rodriguesReal su2Qj.1 2 0 : ℝ) : ℂ) * M 0 1 +
      ((rodriguesReal su2Qj.1 2 1 : ℝ) : ℂ) * M 1 1 +
      ((rodriguesReal su2Qj.1 2 2 : ℝ) : ℂ) * M 2 1) =
      (M 2 0 * ((rodriguesReal su2Qj.1 0 1 : ℝ) : ℂ) +
       M 2 1 * ((rodriguesReal su2Qj.1 1 1 : ℝ) : ℂ) +
       M 2 2 * ((rodriguesReal su2Qj.1 2 1 : ℝ) : ℂ)) at he
    unfold su2Qj rodriguesReal mkQuat4 mkMat3 at he
    norm_num at he
    exact (mul_eq_zero.mp (by linear_combination -he : (2 : ℂ) * M 2 1 = 0)).resolve_left two_ne_zero
  have hd10 : M 0 0 = M 1 1 := by
    have he := entry_eq su2Qcyc 1 0
    rw [mat3_sum_expand, mat3_sum_expand] at he
    change (((rodriguesReal su2Qcyc.1 1 0 : ℝ) : ℂ) * M 0 0 +
      ((rodriguesReal su2Qcyc.1 1 1 : ℝ) : ℂ) * M 1 0 +
      ((rodriguesReal su2Qcyc.1 1 2 : ℝ) : ℂ) * M 2 0) =
      (M 1 0 * ((rodriguesReal su2Qcyc.1 0 0 : ℝ) : ℂ) +
       M 1 1 * ((rodriguesReal su2Qcyc.1 1 0 : ℝ) : ℂ) +
       M 1 2 * ((rodriguesReal su2Qcyc.1 2 0 : ℝ) : ℂ)) at he
    unfold su2Qcyc rodriguesReal mkQuat4 mkMat3 at he
    norm_num at he
    linear_combination he
  have hd21 : M 1 1 = M 2 2 := by
    have he := entry_eq su2Qcyc 2 1
    rw [mat3_sum_expand, mat3_sum_expand] at he
    change (((rodriguesReal su2Qcyc.1 2 0 : ℝ) : ℂ) * M 0 1 +
      ((rodriguesReal su2Qcyc.1 2 1 : ℝ) : ℂ) * M 1 1 +
      ((rodriguesReal su2Qcyc.1 2 2 : ℝ) : ℂ) * M 2 1) =
      (M 2 0 * ((rodriguesReal su2Qcyc.1 0 1 : ℝ) : ℂ) +
       M 2 1 * ((rodriguesReal su2Qcyc.1 1 1 : ℝ) : ℂ) +
       M 2 2 * ((rodriguesReal su2Qcyc.1 2 1 : ℝ) : ℂ)) at he
    unfold su2Qcyc rodriguesReal mkQuat4 mkMat3 at he
    norm_num at he
    linear_combination he
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h01, h02, h10, h12, h20, h21, hd10.symm, (hd10.trans hd21).symm]

/-- **Exact Double-Haar Commutator Frustration `8 / 9` on Connected `SU2Sphere`
    (`su2AdjointRep_haar_frustration_eight_ninths`):**
    Integrates `commFrust su2AdjointRep` against the genuine normalized Haar measure `probHaar SU2Sphere`
    on `S³` to obtain `8 / 9` identically, while every central `Z_2` twist vanishes. -/
theorem su2AdjointRep_haar_frustration_eight_ninths :
    (∫ y : SU2Sphere,
      (∫ x : SU2Sphere, commFrust su2AdjointRep x y ∂(probHaar SU2Sphere))
        ∂(probHaar SU2Sphere) = (8 : ℝ) / 9) ∧
    (∀ z ∈ Subgroup.center SU2Sphere, ∀ g : SU2Sphere,
      centralTwistDefect su2AdjointRep z g = 0) := by
  have huniv := (haar_commutator_frustration_universal (by decide : 0 < 3)
    su2AdjointRep su2AdjointRep_isSchurIrreducible).1
  have h89 : (1 : ℝ) - 1 / ((3 : ℕ) : ℝ) ^ 2 = (8 : ℝ) / 9 := by norm_num
  rw [h89] at huniv
  exact ⟨huniv, fun z hz g ↦
    central_twist_vanishes_of_centre_trivial su2AdjointRep
      su2AdjointRep_center_and_isCentreTrivial.2 hz g⟩

private lemma commFrust_nonneg_of_unitary {G : Type*} [Group G] [TopologicalSpace G]
    {d : ℕ} (hd : 0 < d) (R : ContUnitaryRep G d) (x y : G) :
    0 ≤ commFrust R x y := by
  unfold commFrust
  set g : G := x * y * x⁻¹ * y⁻¹
  have hdiag_le1 : ∀ i : Fin d, (R.ρ g i i).re ≤ 1 := by
    intro i
    have hu : (R.ρ g * (R.ρ g)ᴴ) i i = 1 := by
      rw [R.ρ_unitary g]
      exact Matrix.one_apply_eq i
    rw [Matrix.mul_apply] at hu
    have hre := congrArg Complex.re hu
    rw [Complex.one_re, Complex.re_sum] at hre
    have hterm_eq : ∀ k : Fin d,
        (R.ρ g i k * (R.ρ g)ᴴ k i).re = Complex.normSq (R.ρ g i k) := by
      intro k
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hsum_eq : (∑ k : Fin d, (R.ρ g i k * (R.ρ g)ᴴ k i).re) =
        ∑ k : Fin d, Complex.normSq (R.ρ g i k) :=
      Finset.sum_congr rfl fun k _ ↦ hterm_eq k
    have hsum_one : (∑ k : Fin d, Complex.normSq (R.ρ g i k)) = 1 :=
      hsum_eq.symm.trans hre
    have hterm_le : Complex.normSq (R.ρ g i i) ≤ 1 := by
      have hrest : Complex.normSq (R.ρ g i i) ≤ ∑ k : Fin d, Complex.normSq (R.ρ g i k) :=
        Finset.single_le_sum (fun k _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i)
      linarith [hsum_one, hrest]
    have hre_sq : (R.ρ g i i).re ^ 2 ≤ Complex.normSq (R.ρ g i i) := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (R.ρ g i i).im]
    nlinarith
  have htr_le : (R.char g).re ≤ (d : ℝ) := by
    unfold ContUnitaryRep.char Matrix.trace Matrix.diag
    rw [Complex.re_sum]
    calc (∑ i : Fin d, (R.ρ g i i).re)
        ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag_le1 i
      _ = (d : ℝ) := by simp
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdiv_le1 : (R.char g).re / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr htr_le
  linarith

/-- **Positive-Coupling Boltzmann Frustration Survival on Connected `SU2Sphere`
    (`positive_coupling_commuting_codimension_suppression`, answering `7e9d89ce9` Precision 1):**
    For EVERY finite coupling `β ≥ 0` and EVERY continuous bounded plaquette action
    `S_act : SU2Sphere × SU2Sphere → ℝ` (`S_act p ≤ E_max`), the Boltzmann-weighted commutator
    frustration over `probHaar SU2Sphere × probHaar SU2Sphere` is strictly positive (`> 0`),
    certifying an open positive-Haar frustration neighborhood of `(su2Qi, su2Qcyc)` that never
    collapses to zero at any finite `β ≥ 0` (unlike abelian groups where frustration is `0`). -/
theorem positive_coupling_commuting_codimension_suppression
    (S_act : SU2Sphere × SU2Sphere → ℝ) {E_max β : ℝ}
    (hS_cont : Continuous S_act)
    (hS_ub : ∀ p : SU2Sphere × SU2Sphere, S_act p ≤ E_max)
    (hβ : 0 ≤ β) :
    0 < ∫ y : SU2Sphere,
      (∫ x : SU2Sphere,
        commFrust su2AdjointRep x y * Real.exp (-β * S_act (x, y))
          ∂(probHaar SU2Sphere)) ∂(probHaar SU2Sphere) := by
  let μ : Measure SU2Sphere := probHaar SU2Sphere
  let f : SU2Sphere × SU2Sphere → ℝ :=
    fun p ↦ commFrust su2AdjointRep p.1 p.2 * Real.exp (-β * S_act p)
  have hcf_cont : Continuous (fun p : SU2Sphere × SU2Sphere ↦
      commFrust su2AdjointRep p.1 p.2) := by
    unfold commFrust
    have hgrp : Continuous (fun p : SU2Sphere × SU2Sphere ↦
        p.1 * p.2 * p.1⁻¹ * p.2⁻¹) :=
      (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv)
    exact continuous_const.sub
      ((Complex.continuous_re.comp (su2AdjointRep.continuous_char.comp hgrp)).div_const _)
  have hf_cont : Continuous f :=
    hcf_cont.mul (Real.continuous_exp.comp (continuous_const.mul hS_cont))
  have hf_int : Integrable f (μ.prod μ) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let U : Set (SU2Sphere × SU2Sphere) :=
    {p : SU2Sphere × SU2Sphere | 1 < commFrust su2AdjointRep p.1 p.2}
  have hU_open : IsOpen U := isOpen_lt continuous_const hcf_cont
  have hmemU : (su2Qi, su2Qcyc) ∈ U := by
    change 1 < commFrust su2AdjointRep su2Qi su2Qcyc
    rw [su2AdjointRep_unitary_hom.2.2]
    norm_num
  obtain ⟨U1, U2, hU1_open, hU2_open, hqi_mem, hqcyc_mem, hprod_sub⟩ :=
    isOpen_prod_iff.mp hU_open su2Qi su2Qcyc hmemU
  have hm1_ne : μ U1 ≠ 0 := hU1_open.measure_ne_zero μ ⟨su2Qi, hqi_mem⟩
  have hm2_ne : μ U2 ≠ 0 := hU2_open.measure_ne_zero μ ⟨su2Qcyc, hqcyc_mem⟩
  have hm_prod_pos : 0 < ((μ.prod μ) (U1 ×ˢ U2)).toReal := by
    rw [Measure.prod_prod]
    exact ENNReal.toReal_pos (mul_ne_zero hm1_ne hm2_ne)
      (ENNReal.mul_ne_top (measure_ne_top μ U1) (measure_ne_top μ U2))
  set c_boltz : ℝ := Real.exp (-β * E_max)
  have hc_pos : 0 < c_boltz := Real.exp_pos _
  have hind_le : ∀ p : SU2Sphere × SU2Sphere,
      Set.indicator (U1 ×ˢ U2) (fun _ ↦ c_boltz) p ≤ f p := by
    intro p
    by_cases hp : p ∈ U1 ×ˢ U2
    · rw [Set.indicator_of_mem hp]
      have hpU : 1 < commFrust su2AdjointRep p.1 p.2 := hprod_sub hp
      have hexp_ge : c_boltz ≤ Real.exp (-β * S_act p) := by
        dsimp [c_boltz]
        rw [Real.exp_le_exp]
        have hm := mul_le_mul_of_nonneg_left (hS_ub p) hβ
        linarith
      dsimp [f]
      nlinarith [hc_pos]
    · rw [Set.indicator_of_notMem hp]
      exact mul_nonneg (commFrust_nonneg_of_unitary (by decide) su2AdjointRep p.1 p.2)
        (Real.exp_pos _).le
  have hmeas_rect : MeasurableSet (U1 ×ˢ U2) := hU1_open.measurableSet.prod hU2_open.measurableSet
  have hind_int : Integrable (Set.indicator (U1 ×ˢ U2) (fun _ : SU2Sphere × SU2Sphere ↦ c_boltz))
      (μ.prod μ) := (integrable_const c_boltz).indicator hmeas_rect
  have hmono := integral_mono hind_int hf_int hind_le
  rw [integral_indicator_const c_boltz hmeas_rect, smul_eq_mul] at hmono
  have hswap : (∫ p : SU2Sphere × SU2Sphere, f p ∂(μ.prod μ)) =
      ∫ y : SU2Sphere, (∫ x : SU2Sphere, f (x, y) ∂μ) ∂μ :=
    MeasureTheory.integral_prod_symm f hf_int
  rw [hswap] at hmono
  exact lt_of_lt_of_le (mul_pos hm_prod_pos hc_pos) hmono


/-! ## Section 3. Repaired Connected `SU2Sphere` Collar, Maaß–Selberg, & `O(3)` Weld (`Smoking Gun #2` Fix) -/

/-- Twice the dual Coxeter number of `SU(2)` (`h^∨(SU(2)) = 2`, so `two_hv = 4`, NOT `6`). -/
def twoDualCoxeterSU2 : ℤ := 4

theorem twoDualCoxeterSU2_pure_ym_drift :
    twoDualCoxeterSU2 = 4 ∧
    beta0ClearedNum twoDualCoxeterSU2 0 0 = 88 ∧
    0 < beta0ClearedNum twoDualCoxeterSU2 0 0 := by
  unfold twoDualCoxeterSU2 beta0ClearedNum
  decide

/-- Repaired connected-Lie buffered-collar hypothesis bundle with genuine group-matched `two_hv`,
    Haar probability fiber, `OSHilbert` symmetry group `K_sym`, and explicit collar/Hankel coupling. -/
structure ConnectedLieCollarHypotheses
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (a_UV : ℝ) (ha : 0 < a_UV) (M_int : ℕ) (hM_int : 1 ≤ M_int) where
  hG_infinite : ¬ Finite G
  two_hv : ℤ
  N_adj : ℤ
  N_s : ℤ
  hb0_pos : 0 < beta0ClearedNum two_hv N_adj N_s
  κ_fluct : ℝ
  C_UV : ℝ
  m_eff : ℝ
  β_base : ℝ
  hκ_fluct : kappaFluct4 ≤ κ_fluct
  hC_UV : 0 ≤ C_UV
  hm_eff : 0 < m_eff
  hβ_pos : 0 < β_base
  w_tk : ℕ → ℝ
  lam_tk : ℕ → ℝ
  E0_tk : ℝ
  E1_tk : ℝ
  lam2_lo : ℝ
  μ0_tk : ℝ
  μ1_tk : ℝ
  M2_tk : ℝ
  hE0_rayleigh : E0_tk ≤ μ0_tk
  hw_nn : ∀ n : ℕ, 0 ≤ w_tk n
  hw_sum : HasSum w_tk 1
  h1_sum : HasSum (fun n ↦ w_tk n * lam_tk n) μ1_tk
  h2_sum : HasSum (fun n ↦ w_tk n * (lam_tk n) ^ 2) M2_tk
  hle_tk : E1_tk ≤ lam2_lo
  hspec_tk : ∀ n : ℕ, lam_tk n = E1_tk ∨ lam2_lo ≤ lam_tk n
  hμ1_lt : μ1_tk < lam2_lo
  hgap_tk : μ0_tk + (M2_tk - μ1_tk ^ 2) / (lam2_lo - μ1_tk) < μ1_tk
  htail_ir :
    2 * m_eff *
      Real.exp (-(M_int : ℝ) * (μ1_tk - (M2_tk - μ1_tk ^ 2) / (lam2_lo - μ1_tk) - μ0_tk)) <
      (1 : ℝ) / 136
  htail_uv : C_UV / (κ_fluct * β_base) < (1 : ℝ) / 136
  d_rep : ℕ
  hd_ge3 : 3 ≤ d_rep
  R_adj : ContUnitaryRep G d_rep
  hR_irr : R_adj.IsSchurIrreducible
  hR_centre_triv : R_adj.IsCentreTrivial
  H_dat : Type
  U_fib : Type
  [measH : MeasurableSpace H_dat]
  [measU : MeasurableSpace U_fib]
  ν_dat : Measure H_dat
  [probNu : IsProbabilityMeasure ν_dat]
  μ_fib : Measure U_fib
  [probMu : IsProbabilityMeasure μ_fib]
  t_kern : H_dat → U_fib → ℝ
  f_obs : U_fib → ℝ
  g_obs : U_fib → ℝ
  B_align : Set H_dat
  V_var : ℝ
  ε_align : ℝ
  ρ_frust : ℝ
  θ_dat : ℝ
  hB_meas : MeasurableSet B_align
  hV_pos : 0 < V_var
  hε0 : 0 ≤ ε_align
  hε1 : ε_align ≤ 1
  hρ0 : 0 ≤ ρ_frust
  hρ1 : ρ_frust ≤ 1
  hθ_gap : θ_dat < (1 - ε_align) * (1 - ρ_frust)
  hfg_prod :
    Integrable (fun η ↦ fibExp μ_fib t_kern (fun u ↦ f_obs u * g_obs u) η) ν_dat
  hfg_dat :
    Integrable (fun η ↦ fibExp μ_fib t_kern f_obs η * fibExp μ_fib t_kern g_obs η) ν_dat
  hmass_align : (ν_dat B_align).toReal ≤ ε_align
  hcov_align : ∀ η ∈ B_align, |fibCov μ_fib t_kern f_obs g_obs η| ≤ V_var
  hcov_frust : ∀ η ∈ B_alignᶜ, |fibCov μ_fib t_kern f_obs g_obs η| ≤ ρ_frust * V_var
  hcov_dat : |datCov ν_dat (fibExp μ_fib t_kern f_obs) (fibExp μ_fib t_kern g_obs)| ≤
    θ_dat * V_var
  A_dbl : ℕ → ℝ
  r_star : ℕ
  hA_dbl_nn : ∀ r : ℕ, 0 ≤ A_dbl r
  hA_base_from_tk_uv :
    A_dbl 0 ≤ 2 * m_eff * Real.exp (-(M_int : ℝ) * (E1_tk - E0_tk)) + C_UV / (κ_fluct * β_base)
  hA_dbl_step : ∀ r : ℕ, A_dbl (r + 1) ≤ 68 * (A_dbl r) ^ 2
  hr_star_R2 : A_dbl r_star ≤ (4913 : ℝ) / 640000
  g_out : ℕ
  C_col : ℝ
  hg_out : 6 ≤ g_out
  hC_col_nn : 0 ≤ C_col
  hC_col_hi : C_col ≤ (1 : ℝ) / 80
  E_os : Type
  [addCommGroupE : AddCommGroup E_os]
  [moduleE : Module ℝ E_os]
  D_os : OSData E_os
  β_rung : ℕ → ℝ
  Δlat : ℕ → ℝ
  A_rung : ℕ → ℝ
  ε_rung : ℕ → ℝ
  hA_rung_pos : ∀ m : ℕ, 0 < A_rung m
  hA_rung0 : A_rung 0 ≤ (4913 : ℝ) / 640000
  hε_collar : ∀ j : ℕ, ε_rung j ≤ C_col * ((5 : ℝ) / 6) ^ g_out * ((1 : ℝ) / 169) ^ j
  hR3 : ∀ m : ℕ, A_rung m ≤ 1 / 80 → A_rung (m + 1) ≤ A_rung m + ε_rung m
  hGap_lat : ∀ m : ℕ,
    Real.log (1 / (68 * A_rung m)) /
      (4 * (13 : ℝ) ^ m * ((2 : ℝ) ^ r_star * (M_int : ℝ) / 4)) ≤ Δlat m
  ρ_src : ℝ
  hρ_src : 0 < ρ_src
  Φ_src : ℕ → ℂ → ℂ
  ε_src : ℕ → ℝ
  hΦ_src : ∀ m : ℕ, DiffContOnCl ℂ (Φ_src m) (Metric.ball 0 ρ_src)
  hsphere_src : ∀ (m : ℕ), ∀ τ ∈ Metric.sphere (0 : ℂ) ρ_src,
    ‖Φ_src (m + 1) τ - Φ_src m τ‖ ≤ ε_src m
  hε_src_sum : Summable ε_src
  Clat : E_os → ℕ → ℕ → ℝ
  K_obs : E_os → ℝ
  hK_nonneg : ∀ x : E_os, 0 ≤ K_obs x
  hClat_bound : ∀ (x : E_os) (m R : ℕ), |Clat x m R| ≤ K_obs x * Real.exp (-Δlat m * (R : ℝ))
  hClat_limit : ∀ (x : E_os) {t : ℝ}, 0 ≤ t → ∀ R : ℕ → ℕ,
    Tendsto (fun m : ℕ ↦ (SwapDefectSpine.decimationScaling13 a_UV ha β_rung).a m * (R m : ℝ))
      atTop (𝓝 t) →
    Tendsto (fun m : ℕ ↦ Clat x m (R m)) atTop
      (𝓝 (D_os.S x (D_os.shift t x) - (D_os.S x D_os.u0) ^ 2))
  basisVec : ℕ → E_os
  hbasis_orthonormal : ∀ j k : ℕ, D_os.S (basisVec j) (basisVec k) = if j = k then 1 else 0
  specWeight : ℕ → ℝ
  specEnergy : ℕ → ℝ
  hspec_nonneg : ∀ n : ℕ, 0 ≤ specWeight n
  hspec_sum : Summable specWeight
  hspec_E0 : specEnergy 0 = 0
  hspec_gap : ∀ n : ℕ, 1 ≤ n →
    ((13 : ℝ) / (320 * ((2 : ℝ) ^ r_star * (M_int : ℝ) / 4) * a_UV)) ≤ specEnergy n
  G_uv : ℝ → ℝ
  c0_uv : ℝ
  hc0_pos : 0 < c0_uv
  huv_asymp : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * G_uv r) (𝓝[>] 0) (𝓝 c0_uv)
  K_sym : Type
  [groupK : Group K_sym]
  symAct : OSSymmetryAction K_sym D_os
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
          ((SwapDefectSpine.decimationScaling13 a_UV ha β_rung).a m) ^ 2 *
          (((m + 1 : ℕ) : ℝ) * Real.log 13) ^ p_log

attribute [instance] ConnectedLieCollarHypotheses.measH
  ConnectedLieCollarHypotheses.measU
  ConnectedLieCollarHypotheses.probNu
  ConnectedLieCollarHypotheses.probMu
  ConnectedLieCollarHypotheses.addCommGroupE
  ConnectedLieCollarHypotheses.moduleE
  ConnectedLieCollarHypotheses.groupK

/-- **Grand Synthesis Connected-Lie Buffered-Collar, `CS-GAUSS`, & Maaß–Selberg–Hankel Weld
    (`grand_synthesis_connected_collar_continuum_gap`):**
    Explicitly couples `BufferedDirichletCollar13` (`k13_exact_buffered_certificate` +
    `cs_gauss_13_coercivity_gt_inv45`), `MaassSelbergHankelCollar`
    (`archimedean_collar_drift_subtracted_bdd` + `weil_hankel_tempered_stieltjes_posSemidef`),
    double-Haar adjoint frustration `≥ 8 / 9`, and `OSUnitaryO4CompleteHypotheses`. -/
theorem grand_synthesis_connected_collar_continuum_gap
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (a_UV : ℝ) (ha : 0 < a_UV) (M_int : ℕ) (hM_int : 1 ≤ M_int)
    (Q : ConnectedLieCollarHypotheses G a_UV ha M_int hM_int) :
    let M_base : ℝ := (M_int : ℝ)
    let Δ : ℝ := (13 : ℝ) / (80 * (2 : ℝ) ^ Q.r_star * M_base * a_UV)
    ¬ Finite G ∧
    0 < beta0ClearedNum Q.two_hv Q.N_adj Q.N_s ∧
    k13CertList.length = 38 ∧
    ((1 : ℝ) / 45 < (29 / 39 : ℝ) * (4 * (Real.sin (Real.pi / 26)) ^ 2) - 4 / 195) ∧
    (∀ {r T_0 : ℝ}, r ≠ 0 → 0 < T_0 → ∀ m : ℕ,
      |(∫ u in (0 : ℝ)..Real.log (siegelHeightLadder T_0 m), Real.cos (r * u) ^ 2) -
        (Real.log (siegelHeightLadder T_0 m)) / 2| ≤ 1 / (4 * |r|)) ∧
    (∀ {K N : ℕ} (w lam : Fin K → ℝ),
      (∀ j, 0 ≤ w j) → (∀ j, (1 / 4 : ℝ) ≤ lam j) → ∀ c : Fin N → ℝ,
        0 ≤ ∑ a : Fin N, ∑ b : Fin N,
          c a * c b * (∑ j : Fin K, w j * (lam j - 1 / 4) ^ (a.val + b.val + 1))) ∧
    (∀ m : ℕ, (∑ j ∈ Finset.range m, Q.ε_rung j) ≤ (528125 : ℝ) / 125411328) ∧
    Q.A_dbl 0 < (1 : ℝ) / 68 ∧
    ((8 : ℝ) / 9 ≤
      ∫ y : G, (∫ x : G, commFrust Q.R_adj x y ∂(probHaar G)) ∂(probHaar G)) ∧
    (∀ z ∈ Subgroup.center G, ∀ g : G, centralTwistDefect Q.R_adj z g = 0) ∧
    (∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 →
      ∀ p : Euclid4, Q.S_cont (R.mulVec p) = Q.S_cont p) ∧
    0 < Δ ∧
    PhysicalGapAlong (SwapDefectSpine.decimationScaling13 a_UV ha Q.β_rung) Q.Δlat Δ ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert Q.D_os,
      ⟪osVacuum Q.D_os, ψ⟫ = 0 →
      ‖osSemigroup Q.D_os t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖) ∧
    ¬ FiniteDimensional ℝ (OSHilbert Q.D_os) ∧
    DifferentiableOn ℂ (wightmanTwoPoint Q.specWeight Q.specEnergy) {z : ℂ | 0 < z.re} := by
  intro M_base Δ
  have hM_base : 0 < M_base := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM_int)
  obtain ⟨hcol_528, _, hcol_R2, _⟩ := buffered_collar_two_rung_remedy_R2_budget
    Q.ε_rung Q.hg_out Q.hC_col_nn Q.hC_col_hi Q.hε_collar
  have hA_lt68 : Q.A_dbl 0 < (1 : ℝ) / 68 :=
    temple_kato_plus_bz_sos_implies_base_crossover
      Q.w_tk Q.lam_tk M_int Q.hE0_rayleigh Q.hw_nn Q.hw_sum Q.h1_sum Q.h2_sum
      Q.hle_tk Q.hspec_tk Q.hμ1_lt Q.hgap_tk Q.hm_eff Q.htail_ir Q.htail_uv
      Q.hA_base_from_tk_uv
  have hM_uv_pos : 0 < (2 : ℝ) ^ Q.r_star * (M_int : ℝ) / 4 :=
    div_pos (mul_pos (pow_pos zero_lt_two Q.r_star)
      (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM_int))) (by norm_num)
  let H_built : RemedyR2HolomorphicHypotheses a_UV ha
      ((2 : ℝ) ^ Q.r_star * (M_int : ℝ) / 4) hM_uv_pos :=
    { E := Q.E_os
      addCommGroupE := Q.addCommGroupE
      moduleE := Q.moduleE
      D := Q.D_os
      β := Q.β_rung
      Δlat := Q.Δlat
      A := Q.A_rung
      ε := Q.ε_rung
      hA_pos := Q.hA_rung_pos
      hA0 := Q.hA_rung0
      hε_sum := hcol_R2
      hR3 := Q.hR3
      hGap_lat := Q.hGap_lat
      ρ_src := Q.ρ_src
      hρ_src := Q.hρ_src
      Φ_src := Q.Φ_src
      ε_src := Q.ε_src
      hΦ_src := Q.hΦ_src
      hsphere_src := Q.hsphere_src
      hε_src_sum := Q.hε_src_sum
      Clat := Q.Clat
      K := Q.K_obs
      hK_nonneg := Q.hK_nonneg
      hClat_bound := Q.hClat_bound
      hClat_limit := Q.hClat_limit
      basisVec := Q.basisVec
      hbasis_orthonormal := Q.hbasis_orthonormal
      specWeight := Q.specWeight
      specEnergy := Q.specEnergy
      hspec_nonneg := Q.hspec_nonneg
      hspec_sum := Q.hspec_sum
      hspec_E0 := Q.hspec_E0
      hspec_gap := Q.hspec_gap
      G_uv := Q.G_uv
      c0_uv := Q.c0_uv
      hc0_pos := Q.hc0_pos
      huv_asymp := Q.huv_asymp }
  let C_base : CentrelessCrossoverHypotheses G a_UV ha M_base hM_base :=
    { d_rep := Q.d_rep
      hd_ge2 := le_trans (by decide : 2 ≤ 3) Q.hd_ge3
      R_adj := Q.R_adj
      hR_irr := Q.hR_irr
      hR_centre_triv := Q.hR_centre_triv
      H_dat := Q.H_dat
      U_fib := Q.U_fib
      measH := Q.measH
      measU := Q.measU
      ν_dat := Q.ν_dat
      probNu := Q.probNu
      μ_fib := Q.μ_fib
      t_kern := Q.t_kern
      f_obs := Q.f_obs
      g_obs := Q.g_obs
      B_align := Q.B_align
      V_var := Q.V_var
      ε_align := Q.ε_align
      ρ_frust := Q.ρ_frust
      θ_dat := Q.θ_dat
      hB_meas := Q.hB_meas
      hV_pos := Q.hV_pos
      hε0 := Q.hε0
      hε1 := Q.hε1
      hρ0 := Q.hρ0
      hρ1 := Q.hρ1
      hθ_gap := Q.hθ_gap
      hfg_prod := Q.hfg_prod
      hfg_dat := Q.hfg_dat
      hmass_align := Q.hmass_align
      hcov_align := Q.hcov_align
      hcov_frust := Q.hcov_frust
      hcov_dat := Q.hcov_dat
      A_dbl := Q.A_dbl
      r_star := Q.r_star
      hA_dbl_nn := Q.hA_dbl_nn
      hA_base_lt68 := hA_lt68
      hA_dbl_step := Q.hA_dbl_step
      hr_star_R2 := Q.hr_star_R2
      H_holo := H_built }
  let W_tot : OSUnitaryO4CompleteHypotheses G a_UV ha M_base hM_base :=
    { base := C_base
      K_sym := Q.K_sym
      groupK := Q.groupK
      symAct := Q.symAct
      S_lat := Q.S_lat
      S_cont := Q.S_cont
      C_aniso := Q.C_aniso
      p_log := Q.p_log
      hC_aniso_nn := Q.hC_aniso_nn
      hS_lim := Q.hS_lim
      hS_aniso := Q.hS_aniso }
  have hd_pos : 0 < Q.d_rep := lt_of_lt_of_le (by decide : 0 < 3) Q.hd_ge3
  have hfrust89 := (haar_commutator_frustration_universal hd_pos Q.R_adj Q.hR_irr).2.2 Q.hd_ge3
  have htw : ∀ z ∈ Subgroup.center G, ∀ g : G, centralTwistDefect Q.R_adj z g = 0 :=
    fun z hz g ↦ central_twist_vanishes_of_centre_trivial Q.R_adj Q.hR_centre_triv hz g
  have hsphr := grand_synthesis_o4_centreless_continuum_gap G a_UV ha M_base hM_base W_tot
  have hhankel : ∀ {K N : ℕ} (w lam : Fin K → ℝ),
      (∀ j, 0 ≤ w j) → (∀ j, (1 / 4 : ℝ) ≤ lam j) → ∀ c : Fin N → ℝ,
        0 ≤ ∑ a : Fin N, ∑ b : Fin N,
          c a * c b * (∑ j : Fin K, w j * (lam j - 1 / 4) ^ (a.val + b.val + 1)) := by
    intro K N w lam hw hlam c
    obtain ⟨hsos_nn, heq⟩ := weil_hankel_tempered_stieltjes_posSemidef w lam hw hlam c
    linarith
  exact ⟨Q.hG_infinite, Q.hb0_pos, k13_exact_buffered_certificate.1,
    cs_gauss_13_coercivity_gt_inv45,
    fun hr hT0 m ↦ archimedean_collar_drift_subtracted_bdd hr hT0 m,
    hhankel, hcol_528, hA_lt68, hfrust89, htw,
    hsphr.2.2.2.1, hsphr.2.2.2.2.2.1, hsphr.2.2.2.2.2.2.1,
    hsphr.2.2.2.2.2.2.2.1, hsphr.2.2.2.2.2.2.2.2.1, hsphr.2.2.2.2.2.2.2.2.2⟩

-- 68-field Q0 witness elaboration on SU2Sphere x SpatialO3 requires 400k heartbeats.
set_option maxHeartbeats 400000 in
/-- **Repaired Connected `SU2Sphere → SO(3)` Collar, `O(3)`, & Hankel Witness
    (`connected_su2_collar_and_hankel_weld`):**
    Constructs `ConnectedLieCollarHypotheses SU2Sphere` with ZERO `CentrelessS3` dependency:
    - Genuine `SU(2)` dual Coxeter double `Q.two_hv = 4` (`beta0ClearedNum 4 0 0 = 88`, NOT `6`);
    - Genuine `SU2Sphere` Haar probability spaces `H_dat = U_fib = SU2Sphere` (`probHaar SU2Sphere`)
      and non-constant continuous quaternion observables `f_obs u = u.1 0`, `g_obs u = u.1 1`;
    - Faithful `SpatialO3` (`O(3)`) unitary symmetry action on `vec3MassiveOSData` (`≠ PUnit`);
    - Explicit `K13` buffered Dirichlet collar (`length = 38`), `CS-GAUSS` (`> 1/45`), Maaß–Selberg,
      and Stieltjes–Hankel PSD certificates! -/
theorem connected_su2_collar_and_hankel_weld (a_UV : ℝ) (ha : 0 < a_UV) :
    ∃ Q : ConnectedLieCollarHypotheses SU2Sphere a_UV ha 10 (by decide),
      ¬ Finite SU2Sphere ∧
      Q.two_hv = 4 ∧
      beta0ClearedNum Q.two_hv Q.N_adj Q.N_s = 88 ∧
      Q.g_out = 6 ∧
      (∃ u₁ u₂ : Q.U_fib, Q.f_obs u₁ ≠ Q.f_obs u₂) ∧
      k13CertList.length = 38 ∧
      ((1 : ℝ) / 45 < (29 / 39 : ℝ) * (4 * (Real.sin (Real.pi / 26)) ^ 2) - 4 / 195) ∧
      (∀ m : ℕ, (∑ j ∈ Finset.range m, Q.ε_rung j) ≤ (528125 : ℝ) / 125411328) ∧
      ((1 : ℝ) / 80 < Q.A_dbl 0) ∧
      Q.A_dbl 0 < (1 : ℝ) / 68 ∧
      (∫ y : SU2Sphere,
        (∫ x : SU2Sphere, commFrust Q.R_adj x y ∂(probHaar SU2Sphere))
          ∂(probHaar SU2Sphere) = (8 : ℝ) / 9) ∧
      (∃ (k : Q.K_sym) (ψ : OSHilbert Q.D_os),
        ⟪osVacuum Q.D_os, ψ⟫ = 0 ∧ osUnitary Q.D_os Q.symAct k ψ ≠ ψ) ∧
      ¬ FiniteDimensional ℝ (OSHilbert Q.D_os) := by
  set r_st : ℕ := 3
  set M_uv : ℝ := (2 : ℝ) ^ r_st * ((10 : ℕ) : ℝ) / 4
  have hM_uv : 0 < M_uv := by dsimp [M_uv, r_st]; positivity
  obtain ⟨H_holo0, _, _, _, _⟩ := infinite_dim_remedy_R2_holo_witness a_UV ha M_uv hM_uv
  set lg2 : ℝ := Real.log 2
  have hlg2_pos : 0 < lg2 := Real.log_pos (by norm_num)
  set w_w : ℕ → ℝ := fun n ↦
    if n = 0 then (99 : ℝ) / 100 else if n = 1 then (1 : ℝ) / 100 else 0
  set lam_w : ℕ → ℝ := fun n ↦ if n = 0 then lg2 else 10 * lg2
  have hw_sum : HasSum w_w 1 := by
    have hfin : ∀ n ∉ ({0, 1} : Finset ℕ), w_w n = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [w_w, hn.1, hn.2]
    have hs : HasSum w_w (∑ n ∈ ({0, 1} : Finset ℕ), w_w n) :=
      hasSum_sum_of_ne_finset_zero hfin
    have hval : (∑ n ∈ ({0, 1} : Finset ℕ), w_w n) = 1 := by norm_num [w_w]
    rwa [hval] at hs
  have h1_sum : HasSum (fun n ↦ w_w n * lam_w n) ((109 / 100 : ℝ) * lg2) := by
    have hfin : ∀ n ∉ ({0, 1} : Finset ℕ), w_w n * lam_w n = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [w_w, hn.1, hn.2]
    have hs : HasSum (fun n ↦ w_w n * lam_w n)
        (∑ n ∈ ({0, 1} : Finset ℕ), w_w n * lam_w n) :=
      hasSum_sum_of_ne_finset_zero hfin
    have hval : (∑ n ∈ ({0, 1} : Finset ℕ), w_w n * lam_w n) = (109 / 100 : ℝ) * lg2 := by
      simp [w_w, lam_w]; ring
    rwa [hval] at hs
  have h2_sum : HasSum (fun n ↦ w_w n * (lam_w n) ^ 2) ((199 / 100 : ℝ) * lg2 ^ 2) := by
    have hfin : ∀ n ∉ ({0, 1} : Finset ℕ), w_w n * (lam_w n) ^ 2 = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [w_w, hn.1, hn.2]
    have hs : HasSum (fun n ↦ w_w n * (lam_w n) ^ 2)
        (∑ n ∈ ({0, 1} : Finset ℕ), w_w n * (lam_w n) ^ 2) :=
      hasSum_sum_of_ne_finset_zero hfin
    have hval : (∑ n ∈ ({0, 1} : Finset ℕ), w_w n * (lam_w n) ^ 2) =
        (199 / 100 : ℝ) * lg2 ^ 2 := by
      simp [w_w, lam_w]; ring
    rwa [hval] at hs
  have hΔ_tk_eq : (109 / 100 : ℝ) * lg2 -
      (((199 / 100 : ℝ) * lg2 ^ 2) - ((109 / 100 : ℝ) * lg2) ^ 2) /
        (10 * lg2 - (109 / 100 : ℝ) * lg2) - 0 = lg2 := by
    have hden : 10 * lg2 - (109 / 100 : ℝ) * lg2 ≠ 0 := by linarith
    field_simp [hden]; ring
  have hexp_10_lg2 : Real.exp (-(10 : ℝ) * lg2) = (1 : ℝ) / 1024 := by
    have h1 : -(10 : ℝ) * lg2 = -(((10 : ℕ) : ℝ) * lg2) := by norm_num
    rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hκ_lo : (7 / 10 : ℝ) < kappaFluct4 := kappaFluct4_strict_rational_bounds.1
  have hκ_hi : kappaFluct4 < (71 / 100 : ℝ) := by
    have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
    have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    unfold kappaFluct4; nlinarith [hs7_pos, hs7_sq]
  have huv_lo : (70 / 9727 : ℝ) < (7 : ℝ) / (kappaFluct4 * 1370) := by
    have hk_pos : 0 < kappaFluct4 := lt_trans (by norm_num) hκ_lo
    rw [lt_div_iff₀ (by positivity)]; linarith
  have huv_hi : (7 : ℝ) / (kappaFluct4 * 1370) < (1 : ℝ) / 136 := by
    have hk_pos : 0 < kappaFluct4 := lt_trans (by norm_num) hκ_lo
    rw [div_lt_iff₀ (by positivity)]; linarith
  set A_q : ℕ → ℝ := fun r ↦ if r = 0 then (9 : ℝ) / 680 else 0
  -- Non-constant quaternion observables f_obs(u) = u_0, g_obs(u) = u_1 on probHaar SU2Sphere
  set f_su2 : SU2Sphere → ℝ := fun u ↦ u.1 0
  set g_su2 : SU2Sphere → ℝ := fun u ↦ u.1 1
  have hf_le1 : ∀ u : SU2Sphere, |f_su2 u| ≤ 1 := by
    intro u
    have hq := u.2
    unfold quatNormSq at hq
    exact abs_le.mpr ⟨by nlinarith [hq, sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)],
      by nlinarith [hq, sq_nonneg (u.1 1), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]⟩
  have hg_le1 : ∀ u : SU2Sphere, |g_su2 u| ≤ 1 := by
    intro u
    have hq := u.2
    unfold quatNormSq at hq
    exact abs_le.mpr ⟨by nlinarith [hq, sq_nonneg (u.1 0), sq_nonneg (u.1 2), sq_nonneg (u.1 3)],
      by nlinarith [hq, sq_nonneg (u.1 0), sq_nonneg (u.1 2), sq_nonneg (u.1 3)]⟩
  have hint_le1 : ∀ h : SU2Sphere → ℝ, (∀ u, |h u| ≤ 1) →
      |∫ u : SU2Sphere, (1 : ℝ) * h u ∂(probHaar SU2Sphere)| ≤ 1 := by
    intro h hh
    have hb := norm_integral_le_of_norm_le_const (μ := probHaar SU2Sphere) (C := 1)
      (f := fun u : SU2Sphere ↦ (1 : ℝ) * h u) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, one_mul]; exact hh u)
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at hb
    exact hb
  have hcov_su2_le2 : ∀ η : SU2Sphere,
      |fibCov (probHaar SU2Sphere) (fun _ _ ↦ (1 : ℝ)) f_su2 g_su2 η| ≤ 2 := by
    intro η
    unfold fibCov fibExp
    have hfg1 : |∫ u : SU2Sphere, (1 : ℝ) * (f_su2 u * g_su2 u) ∂(probHaar SU2Sphere)| ≤ 1 :=
      hint_le1 _ fun u ↦ by
        rw [abs_mul]
        calc |f_su2 u| * |g_su2 u| ≤ 1 * 1 :=
              mul_le_mul (hf_le1 u) (hg_le1 u) (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
    have hf1 : |∫ u : SU2Sphere, (1 : ℝ) * f_su2 u ∂(probHaar SU2Sphere)| ≤ 1 := hint_le1 _ hf_le1
    have hg1 : |∫ u : SU2Sphere, (1 : ℝ) * g_su2 u ∂(probHaar SU2Sphere)| ≤ 1 := hint_le1 _ hg_le1
    have hprod1 : |(∫ u : SU2Sphere, (1 : ℝ) * f_su2 u ∂(probHaar SU2Sphere)) *
        (∫ u : SU2Sphere, (1 : ℝ) * g_su2 u ∂(probHaar SU2Sphere))| ≤ 1 := by
      rw [abs_mul]
      calc |∫ u, 1 * f_su2 u ∂(probHaar SU2Sphere)| * |∫ u, 1 * g_su2 u ∂(probHaar SU2Sphere)|
          ≤ 1 * 1 := mul_le_mul hf1 hg1 (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    calc |(∫ u, 1 * (f_su2 u * g_su2 u) ∂(probHaar SU2Sphere)) -
            (∫ u, 1 * f_su2 u ∂(probHaar SU2Sphere)) * (∫ u, 1 * g_su2 u ∂(probHaar SU2Sphere))|
        ≤ |∫ u, 1 * (f_su2 u * g_su2 u) ∂(probHaar SU2Sphere)| +
            |(∫ u, 1 * f_su2 u ∂(probHaar SU2Sphere)) * (∫ u, 1 * g_su2 u ∂(probHaar SU2Sphere))| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hfg1 hprod1
      _ = 2 := by norm_num
  have hdat_su2_zero :
      datCov (probHaar SU2Sphere)
        (fibExp (probHaar SU2Sphere) (fun _ _ ↦ (1 : ℝ)) f_su2)
        (fibExp (probHaar SU2Sphere) (fun _ _ ↦ (1 : ℝ)) g_su2) = 0 := by
    set cf : ℝ := ∫ u : SU2Sphere, (1 : ℝ) * f_su2 u ∂(probHaar SU2Sphere)
    set cg : ℝ := ∫ u : SU2Sphere, (1 : ℝ) * g_su2 u ∂(probHaar SU2Sphere)
    change (∫ _η : SU2Sphere, cf * cg ∂(probHaar SU2Sphere)) -
      (∫ _η : SU2Sphere, cf ∂(probHaar SU2Sphere)) *
        (∫ _η : SU2Sphere, cg ∂(probHaar SU2Sphere)) = 0
    simp [integral_const, probReal_univ]
  -- Buffered collar rung schedule + vec3MassiveOSData with faithful SpatialO3 symmetry
  set ε_col : ℕ → ℝ := fun j ↦ ((1 : ℝ) / 80) * ((5 : ℝ) / 6) ^ (6 : ℕ) * ((1 : ℝ) / 169) ^ j
  set A_col : ℕ → ℝ := fun m ↦ ((4913 : ℝ) / 640000) + ∑ j ∈ Finset.range m, ε_col j
  have hε_col_nn : ∀ j : ℕ, 0 ≤ ε_col j := fun j ↦ by dsimp [ε_col]; positivity
  have hcol_bud := buffered_collar_two_rung_remedy_R2_budget ε_col
    (le_rfl : 6 ≤ 6) (by norm_num) (le_rfl : (1 / 80 : ℝ) ≤ 1 / 80) (fun _ ↦ le_rfl)
  have hA_col_lo : ∀ m : ℕ, ((4913 : ℝ) / 640000) ≤ A_col m := fun m ↦ by
    dsimp [A_col]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range m) ↦ hε_col_nn j]
  set c_top : ℝ := Real.log (1 / (68 * ((4913 : ℝ) / 640000)))
  have hc_top_ge : (13 / 80 : ℝ) ≤ c_top := by
    have hge : (80 / 68 : ℝ) ≤ 1 / (68 * ((4913 : ℝ) / 640000)) := by norm_num
    exact le_trans SwapDefectSpine.rate_const_real.2 (Real.log_le_log (by norm_num) hge)
  have hc_top_pos : 0 < c_top := lt_of_lt_of_le (by norm_num) hc_top_ge
  set μ : ℝ := c_top / (4 * M_uv * a_UV)
  have hμ_pos : 0 < μ := div_pos hc_top_pos (by positivity)
  set D3 : OSData ((Fin 3 → ℝ) × (ℕ →₀ ℝ)) := vec3MassiveOSData μ hμ_pos.le
  set Δlat_top : ℕ → ℝ := fun m ↦ c_top / (4 * (13 : ℝ) ^ m * M_uv)
  have hconn3_eq : ∀ (x : (Fin 3 → ℝ) × (ℕ →₀ ℝ)) (s : ℝ),
      D3.S x (D3.shift s x) - (D3.S x D3.u0) ^ 2 =
        (∑ i : Fin 3, (x.1 i) ^ 2) * Real.exp (-s * μ) +
          ∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) := by
    intro x s
    have hSu0 : D3.S x D3.u0 = x.2 0 := by
      change (∑ i : Fin 3, x.1 i * (0 : ℝ)) + finsuppL2Bilin x.2 (Finsupp.single 0 1) = x.2 0
      simp only [mul_zero, Finset.sum_const_zero, zero_add]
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
      simp only [Fin.sum_univ_three]; ring
    have hterms : (∑ k ∈ x.2.support, x.2 k * finsuppDiagShift μ s x.2 k) =
        ∑ k ∈ x.2.support, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [finsuppDiagShift_eval]; ring
    rw [hv, hterms]
    by_cases h0 : 0 ∈ x.2.support
    · rw [← Finset.add_sum_erase _ _ h0]
      simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, sq]; ring
    · rw [Finset.erase_eq_of_notMem h0]
      have hx0 : x.2 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp only [hx0, sq, mul_zero, sub_zero]
  have hconn3_bd : ∀ (x : (Fin 3 → ℝ) × (ℕ →₀ ℝ)) {s : ℝ}, 0 ≤ s →
      |D3.S x (D3.shift s x) - (D3.S x D3.u0) ^ 2| ≤ (D3.S x x) * Real.exp (-μ * s) := by
    intro x s hs
    rw [hconn3_eq]
    have hnn1 : 0 ≤ (∑ i : Fin 3, (x.1 i) ^ 2) * Real.exp (-s * μ) := by positivity
    have hnn2 : 0 ≤ ∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [abs_of_nonneg (add_nonneg hnn1 hnn2)]
    have hf_le : (∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ))) ≤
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
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ sq (x.2 k)
    have hv_eq : (∑ i : Fin 3, (x.1 i) ^ 2) * Real.exp (-s * μ) =
        (∑ i : Fin 3, x.1 i * x.1 i) * Real.exp (-μ * s) := by
      have hsμ : -s * μ = -μ * s := by ring
      rw [hsμ]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ sq (x.1 i)
    change _ ≤ ((∑ i : Fin 3, x.1 i * x.1 i) + finsuppL2Bilin x.2 x.2) * Real.exp (-μ * s)
    linarith
  set S_cont0 : Euclid4 → ℝ := fun p ↦ Real.exp (-normSq4 p)
  have hClat_bd0 : ∀ (x : (Fin 3 → ℝ) × (ℕ →₀ ℝ)) (m R : ℕ),
      |D3.S x (D3.shift ((a_UV / (13 : ℝ) ^ m) * (R : ℝ)) x) - (D3.S x D3.u0) ^ 2| ≤
        (D3.S x x) * Real.exp (-Δlat_top m * (R : ℝ)) := by
    intro x m R
    have hs : 0 ≤ (a_UV / (13 : ℝ) ^ m) * (R : ℝ) := by positivity
    have hb := hconn3_bd x hs
    have hΔ_eq : μ * ((a_UV / (13 : ℝ) ^ m) * (R : ℝ)) = Δlat_top m * (R : ℝ) := by
      dsimp [μ, Δlat_top]
      have h13 : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp [ha.ne', hM_uv.ne', h13]
    have hexp_eq : Real.exp (-μ * ((a_UV / (13 : ℝ) ^ m) * (R : ℝ))) =
        Real.exp (-Δlat_top m * (R : ℝ)) := by
      rw [neg_mul, neg_mul, hΔ_eq]
    rwa [hexp_eq] at hb
  have hClat_lim0 : ∀ (x : (Fin 3 → ℝ) × (ℕ →₀ ℝ)) {t : ℝ}, 0 ≤ t → ∀ R : ℕ → ℕ,
      Tendsto (fun m : ℕ ↦ (a_UV / (13 : ℝ) ^ m) * (R m : ℝ)) atTop (𝓝 t) →
      Tendsto (fun m : ℕ ↦
        D3.S x (D3.shift ((a_UV / (13 : ℝ) ^ m) * (R m : ℝ)) x) - (D3.S x D3.u0) ^ 2)
        atTop (𝓝 (D3.S x (D3.shift t x) - (D3.S x D3.u0) ^ 2)) := by
    intro x t _ht R hR_tend
    have hcont1 : Continuous (fun s : ℝ ↦ (∑ i : Fin 3, (x.1 i) ^ 2) * Real.exp (-s * μ)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
    have hcont2 : Continuous (fun s : ℝ ↦
        ∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ))) :=
      continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
    have hcont : Continuous (fun s : ℝ ↦ D3.S x (D3.shift s x) - (D3.S x D3.u0) ^ 2) := by
      have hfun : (fun s : ℝ ↦ D3.S x (D3.shift s x) - (D3.S x D3.u0) ^ 2) =
          fun s : ℝ ↦ (∑ i : Fin 3, (x.1 i) ^ 2) * Real.exp (-s * μ) +
            ∑ k ∈ x.2.support.erase 0, (x.2 k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) :=
        funext (hconn3_eq x)
      rw [hfun]
      exact hcont1.add hcont2
    exact (hcont.tendsto t).comp hR_tend
  have hbasis0 : ∀ j k : ℕ,
      (vec3MassiveOSData μ hμ_pos.le).S (0, Finsupp.single j 1) (0, Finsupp.single k 1) =
        if j = k then 1 else 0 := by
    intro j k
    change (∑ i : Fin 3, (0 : ℝ) * 0) +
      finsuppL2Bilin (Finsupp.single j 1) (Finsupp.single k 1) = if j = k then 1 else 0
    rw [mul_zero, Finset.sum_const_zero, zero_add, finsuppL2Bilin_single]
  have hfg_prod0 :
      Integrable (fun η : SU2Sphere ↦
        fibExp (probHaar SU2Sphere) (fun _ _ ↦ (1 : ℝ)) (fun u ↦ f_su2 u * g_su2 u) η)
        (probHaar SU2Sphere) :=
    integrable_const (∫ u : SU2Sphere, (1 : ℝ) * (f_su2 u * g_su2 u) ∂(probHaar SU2Sphere))
  have hfg_dat0 :
      Integrable (fun η : SU2Sphere ↦
        fibExp (probHaar SU2Sphere) (fun _ _ ↦ (1 : ℝ)) f_su2 η *
          fibExp (probHaar SU2Sphere) (fun _ _ ↦ (1 : ℝ)) g_su2 η)
        (probHaar SU2Sphere) :=
    integrable_const
      ((∫ u : SU2Sphere, (1 : ℝ) * f_su2 u ∂(probHaar SU2Sphere)) *
        (∫ u : SU2Sphere, (1 : ℝ) * g_su2 u ∂(probHaar SU2Sphere)))
  let hsu2_inf : ¬ Finite SU2Sphere := @_root_.not_finite SU2Sphere instInfiniteSU2Sphere
  let Q0 : ConnectedLieCollarHypotheses SU2Sphere a_UV ha 10 (by decide) :=
    { hG_infinite := hsu2_inf
      two_hv := twoDualCoxeterSU2
      N_adj := 0
      N_s := 0
      hb0_pos := twoDualCoxeterSU2_pure_ym_drift.2.2
      κ_fluct := kappaFluct4
      C_UV := 7
      m_eff := 7 / 2
      β_base := 1370
      hκ_fluct := le_rfl
      hC_UV := by norm_num
      hm_eff := by norm_num
      hβ_pos := by norm_num
      w_tk := w_w
      lam_tk := lam_w
      E0_tk := 0
      E1_tk := lg2
      lam2_lo := 10 * lg2
      μ0_tk := 0
      μ1_tk := (109 / 100 : ℝ) * lg2
      M2_tk := (199 / 100 : ℝ) * lg2 ^ 2
      hE0_rayleigh := le_rfl
      hw_nn := fun n ↦ by
        by_cases h0 : n = 0
        · simp [w_w, h0]; norm_num
        · by_cases h1 : n = 1 <;> simp [w_w, h0, h1]
      hw_sum := hw_sum
      h1_sum := h1_sum
      h2_sum := h2_sum
      hle_tk := by linarith
      hspec_tk := fun n ↦ by
        by_cases h0 : n = 0
        · left; simp [lam_w, h0]
        · right; simp [lam_w, h0]
      hμ1_lt := by linarith
      hgap_tk := by linarith [hΔ_tk_eq, hlg2_pos]
      htail_ir := by
        rw [hΔ_tk_eq]
        change 2 * (7 / 2 : ℝ) * Real.exp (-(10 : ℝ) * lg2) < (1 : ℝ) / 136
        rw [hexp_10_lg2]; norm_num
      htail_uv := huv_hi
      d_rep := 3
      hd_ge3 := le_rfl
      R_adj := su2AdjointRep
      hR_irr := su2AdjointRep_isSchurIrreducible
      hR_centre_triv := su2AdjointRep_center_and_isCentreTrivial.2
      H_dat := SU2Sphere
      U_fib := SU2Sphere
      ν_dat := probHaar SU2Sphere
      μ_fib := probHaar SU2Sphere
      t_kern := fun _ _ ↦ 1
      f_obs := f_su2
      g_obs := g_su2
      B_align := ∅
      V_var := 4
      ε_align := 0
      ρ_frust := 1 / 2
      θ_dat := 0
      hB_meas := MeasurableSet.empty
      hV_pos := by norm_num
      hε0 := le_rfl
      hε1 := by norm_num
      hρ0 := by norm_num
      hρ1 := by norm_num
      hθ_gap := by norm_num
      hfg_prod := hfg_prod0
      hfg_dat := hfg_dat0
      hmass_align := by simp
      hcov_align := fun η hη ↦ (Set.notMem_empty η hη).elim
      hcov_frust := fun η _ ↦ le_trans (hcov_su2_le2 η) (by norm_num)
      hcov_dat := by rw [hdat_su2_zero]; simp
      A_dbl := A_q
      r_star := r_st
      hA_dbl_nn := fun r ↦ by
        by_cases hr : r = 0
        · simp [A_q, hr]; norm_num
        · simp [A_q, hr]
      hA_base_from_tk_uv := by
        simp only [A_q, ↓reduceIte, sub_zero]
        change (9 : ℝ) / 680 ≤
          2 * (7 / 2 : ℝ) * Real.exp (-(10 : ℝ) * lg2) + (7 : ℝ) / (kappaFluct4 * 1370)
        rw [hexp_10_lg2]; linarith [huv_lo]
      hA_dbl_step := fun r ↦ by simp [A_q]; positivity
      hr_star_R2 := by simp [A_q, r_st]; norm_num
      g_out := 6
      C_col := 1 / 80
      hg_out := le_rfl
      hC_col_nn := by norm_num
      hC_col_hi := le_rfl
      E_os := (Fin 3 → ℝ) × (ℕ →₀ ℝ)
      D_os := D3
      β_rung := H_holo0.β
      Δlat := Δlat_top
      A_rung := A_col
      ε_rung := ε_col
      hA_rung_pos := fun m ↦ lt_of_lt_of_le (by norm_num) (hA_col_lo m)
      hA_rung0 := by dsimp [A_col]; simp
      hε_collar := fun _ ↦ le_rfl
      hR3 := fun m _ ↦ by dsimp [A_col]; rw [Finset.sum_range_succ]; linarith
      hGap_lat := fun m ↦ by
        have hA_ge : 68 * ((4913 : ℝ) / 640000) ≤ 68 * A_col m :=
          mul_le_mul_of_nonneg_left (hA_col_lo m) (by norm_num)
        have hA_pos : 0 < 68 * A_col m := lt_of_lt_of_le (by norm_num) hA_ge
        have hinv_le : 1 / (68 * A_col m) ≤ 1 / (68 * ((4913 : ℝ) / 640000)) :=
          one_div_le_one_div_of_le (by norm_num) hA_ge
        have hlog_le : Real.log (1 / (68 * A_col m)) ≤ c_top :=
          Real.log_le_log (div_pos zero_lt_one hA_pos) hinv_le
        exact div_le_div_of_nonneg_right hlog_le (by positivity)
      ρ_src := H_holo0.ρ_src
      hρ_src := H_holo0.hρ_src
      Φ_src := H_holo0.Φ_src
      ε_src := H_holo0.ε_src
      hΦ_src := H_holo0.hΦ_src
      hsphere_src := H_holo0.hsphere_src
      hε_src_sum := H_holo0.hε_src_sum
      Clat := fun x m R ↦
        D3.S x (D3.shift ((a_UV / (13 : ℝ) ^ m) * (R : ℝ)) x) - (D3.S x D3.u0) ^ 2
      K_obs := fun x ↦ D3.S x x
      hK_nonneg := fun x ↦ D3.S_nonneg x
      hClat_bound := hClat_bd0
      hClat_limit := fun x {t} ht R hR_tend ↦ hClat_lim0 x ht R hR_tend
      basisVec := fun k ↦ (0, Finsupp.single k 1)
      hbasis_orthonormal := hbasis0
      specWeight := H_holo0.specWeight
      specEnergy := H_holo0.specEnergy
      hspec_nonneg := H_holo0.hspec_nonneg
      hspec_sum := H_holo0.hspec_sum
      hspec_E0 := H_holo0.hspec_E0
      hspec_gap := H_holo0.hspec_gap
      G_uv := H_holo0.G_uv
      c0_uv := H_holo0.c0_uv
      hc0_pos := H_holo0.hc0_pos
      huv_asymp := H_holo0.huv_asymp
      K_sym := SpatialO3
      symAct := vec3SpatialO3Action μ hμ_pos.le
      S_lat := fun _ p ↦ S_cont0 p
      S_cont := S_cont0
      C_aniso := fun _ ↦ 0
      p_log := 0
      hC_aniso_nn := fun _ ↦ le_rfl
      hS_lim := fun _ ↦ tendsto_const_nhds
      hS_aniso := fun R hR p _ ↦ by
        dsimp [S_cont0]
        rw [normSq4_orthogonal_invariant hR p, sub_self, abs_zero]
        simp }
  have hgrand := grand_synthesis_connected_collar_continuum_gap SU2Sphere a_UV ha 10 (by decide) Q0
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
  have hf_nontriv : ∃ u₁ u₂ : Q0.U_fib, Q0.f_obs u₁ ≠ Q0.f_obs u₂ := by
    refine ⟨(1 : SU2Sphere), ⟨mkQuat4 0 1 0 0, by unfold quatNormSq mkQuat4; norm_num⟩, ?_⟩
    change (1 : ℝ) ≠ 0
    norm_num
  have habove80 : (1 : ℝ) / 80 < Q0.A_dbl 0 := by
    change (1 : ℝ) / 80 < A_q 0
    simp [A_q]; norm_num
  exact ⟨Q0, hsu2_inf, rfl, twoDualCoxeterSU2_pure_ym_drift.2.1, rfl, hf_nontriv,
    hgrand.2.2.1, hgrand.2.2.2.1, hgrand.2.2.2.2.2.2.1, habove80, hgrand.2.2.2.2.2.2.2.1,
    su2AdjointRep_haar_frustration_eight_ninths.1, ho3_nontriv,
    hgrand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end

end Aperanton.ConnectedSU2AdjointCollarWeld
