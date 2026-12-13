module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# 4D Hypercubic Anisotropy, Hurwitz 24-Cell Spherical 5-Design, and Falsifier `F3`

Serves Pillar I.1 of `DOCS/III-TETRASTYLON-...-PREREGISTRATION.md` (commit `bb5988087a`).
Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false

open Finset Matrix

namespace Aperanton.Hurwitz24CellSphericalDesign

@[expose] public noncomputable section
/-! ## Section 1. 4D Spin-4 Hypercubic Harmonic `Q_4` and Exact 4D Harmonicity -/

/-- Four-dimensional Euclidean momentum / position space `ℝ^4`. -/
abbrev Euclid4 : Type := Fin 4 → ℝ

/-- Standard Euclidean dot product on `ℝ^4`. -/
def dot4 (u v : Euclid4) : ℝ := ∑ μ : Fin 4, u μ * v μ

/-- Squared Euclidean norm `∑_{μ=0}^3 v_μ^2` on `ℝ^4`. -/
def normSq4 (v : Euclid4) : ℝ := ∑ μ : Fin 4, (v μ) ^ 2

/-- Unique 4D spin-4 `W(B_4)`-invariant traceless quartic harmonic polynomial:
    `Q_4(v) = ∑_{μ=0}^3 v_μ^4 - (1 / 2) * (∑_{μ=0}^3 v_μ^2)^2`. -/
def quarticHarmonic4 (v : Euclid4) : ℝ :=
  (∑ μ : Fin 4, (v μ) ^ 4) - (1 / 2 : ℝ) * (normSq4 v) ^ 2

/-- Coordinate slice `t ↦ Q_4(v[ν := t])` along axis `ν : Fin 4`. -/
def sliceQuartic4 (v : Euclid4) (ν : Fin 4) (t : ℝ) : ℝ :=
  quarticHarmonic4 (Function.update v ν t)

/-- 4D Euclidean Laplacian `(Δ_{ℝ^4} Q_4)(v) = ∑_{ν=0}^3 ∂_ν^2 Q_4(v)`. -/
def laplacianQuartic4 (v : Euclid4) : ℝ :=
  ∑ ν : Fin 4, deriv (deriv (sliceQuartic4 v ν)) (v ν)

/-- **Degree-4 Homogeneity (`quarticHarmonic4_homog_four`):**
    `Q_4(c • v) = c^4 * Q_4(v)` for all `c : ℝ` and `v : Euclid4`. -/
theorem quarticHarmonic4_homog_four (c : ℝ) (v : Euclid4) :
    quarticHarmonic4 (fun μ ↦ c * v μ) = c ^ 4 * quarticHarmonic4 v := by
  simp only [quarticHarmonic4, normSq4, Fin.sum_univ_four]
  ring

/-- **Full 384-Element Hypercubic `W(B_4)` Invariance (`quarticHarmonic4_wb4_invariant`):**
    `Q_4` is invariant under every signed coordinate permutation `(ε, σ) ∈ {±1}^4 ⋊ S_4`. -/
theorem quarticHarmonic4_wb4_invariant (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool)
    (v : Euclid4) :
    quarticHarmonic4 (fun μ ↦ (if ε μ then (-1 : ℝ) else 1) * v (σ μ)) =
      quarticHarmonic4 v := by
  have hsq : ∀ b : Bool, ((if b then (-1 : ℝ) else 1) ^ 2) = 1 := by
    intro b; cases b <;> norm_num
  have hp4 : ∀ b : Bool, ((if b then (-1 : ℝ) else 1) ^ 4) = 1 := by
    intro b; cases b <;> norm_num
  have hsum2 : (∑ μ : Fin 4, ((if ε μ then (-1 : ℝ) else 1) * v (σ μ)) ^ 2) =
      ∑ μ : Fin 4, (v μ) ^ 2 := by
    have h1 : (∑ μ : Fin 4, ((if ε μ then (-1 : ℝ) else 1) * v (σ μ)) ^ 2) =
        ∑ μ : Fin 4, (v (σ μ)) ^ 2 := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [mul_pow, hsq (ε μ), one_mul]
    rw [h1, Equiv.sum_comp σ (fun μ ↦ (v μ) ^ 2)]
  have hsum4 : (∑ μ : Fin 4, ((if ε μ then (-1 : ℝ) else 1) * v (σ μ)) ^ 4) =
      ∑ μ : Fin 4, (v μ) ^ 4 := by
    have h1 : (∑ μ : Fin 4, ((if ε μ then (-1 : ℝ) else 1) * v (σ μ)) ^ 4) =
        ∑ μ : Fin 4, (v (σ μ)) ^ 4 := by
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [mul_pow, hp4 (ε μ), one_mul]
    rw [h1, Equiv.sum_comp σ (fun μ ↦ (v μ) ^ 4)]
  unfold quarticHarmonic4 normSq4
  rw [hsum4, hsum2]

lemma sliceQuartic4_poly (v : Euclid4) (ν : Fin 4) (t : ℝ) :
    sliceQuartic4 v ν t =
      (1 / 2 : ℝ) * t ^ 4 - (∑ μ ∈ Finset.univ.erase ν, (v μ) ^ 2) * t ^ 2 +
        ((∑ μ ∈ Finset.univ.erase ν, (v μ) ^ 4) -
          (1 / 2 : ℝ) * (∑ μ ∈ Finset.univ.erase ν, (v μ) ^ 2) ^ 2) := by
  unfold sliceQuartic4 quarticHarmonic4 normSq4
  have h4 : (∑ μ : Fin 4, (Function.update v ν t μ) ^ 4) =
      t ^ 4 + ∑ μ ∈ Finset.univ.erase ν, (v μ) ^ 4 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]
  have h2 : (∑ μ : Fin 4, (Function.update v ν t μ) ^ 2) =
      t ^ 2 + ∑ μ ∈ Finset.univ.erase ν, (v μ) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hμ)]
  rw [h4, h2]
  ring

lemma second_deriv_sliceQuartic4 (v : Euclid4) (ν : Fin 4) :
    deriv (deriv (sliceQuartic4 v ν)) (v ν) = 8 * (v ν) ^ 2 - 2 * normSq4 v := by
  set R2 : ℝ := ∑ μ ∈ Finset.univ.erase ν, (v μ) ^ 2
  set C0 : ℝ := (∑ μ ∈ Finset.univ.erase ν, (v μ) ^ 4) - (1 / 2 : ℝ) * R2 ^ 2
  have hfun : sliceQuartic4 v ν = fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 4 - R2 * t ^ 2 + C0 := by
    ext t
    exact sliceQuartic4_poly v ν t
  have hd1 : ∀ t : ℝ, deriv (sliceQuartic4 v ν) t = 2 * t ^ 3 - 2 * R2 * t := by
    intro t
    have hp4 :
        HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 4) ((1 / 2 : ℝ) * (4 * t ^ 3)) t :=
      (hasDerivAt_pow 4 t).const_mul (1 / 2 : ℝ)
    have hp2 : HasDerivAt (fun s : ℝ ↦ R2 * s ^ 2) (R2 * (2 * t ^ 1)) t :=
      (hasDerivAt_pow 2 t).const_mul R2
    have hfn1 : (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 4 - R2 * s ^ 2 + C0) =
        fun x : ℝ ↦ (((fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 4) - (fun s : ℝ ↦ R2 * s ^ 2)) x + C0) := by
      ext x; rfl
    rw [hfun, hfn1, ((hp4.sub hp2).add_const C0).deriv]
    ring
  have hd1_eq : deriv (sliceQuartic4 v ν) = fun t : ℝ ↦ 2 * t ^ 3 - 2 * R2 * t :=
    funext hd1
  have hq3 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3) (2 * (3 * (v ν) ^ 2)) (v ν) :=
    (hasDerivAt_pow 3 (v ν)).const_mul 2
  have hq1 : HasDerivAt (fun s : ℝ ↦ (2 * R2) * s) ((2 * R2) * 1) (v ν) :=
    (hasDerivAt_id (v ν)).const_mul (2 * R2)
  have hfn2 : (fun s : ℝ ↦ 2 * s ^ 3 - 2 * R2 * s) =
      ((fun s : ℝ ↦ 2 * s ^ 3) - (fun s : ℝ ↦ (2 * R2) * s)) := by
    ext s; simp [Pi.sub_apply, mul_assoc]
  rw [hd1_eq, hfn2, (hq3.sub hq1).deriv]
  have hnorm : normSq4 v = (v ν) ^ 2 + R2 := by
    unfold normSq4
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν)]
  linarith

/-- **Exact 4D Harmonicity (`laplacianQuartic4_eq_zero`):**
    `Δ_{ℝ^4} Q_4(v) = 0` identically for every `v ∈ ℝ^4` (relying crucially on `d = 4` so
    `4 * (d + 2) = 24 = 2 * 12`). -/
theorem laplacianQuartic4_eq_zero (v : Euclid4) : laplacianQuartic4 v = 0 := by
  unfold laplacianQuartic4
  simp_rw [second_deriv_sliceQuartic4]
  simp only [normSq4, Fin.sum_univ_four]
  ring

/-! ## Section 2. Cross-Polytope `C_8`, Hypercube `C_{16}`, and Hurwitz 24-Cell `C_{24}` -/

/-- Unit coordinate axis vector `e_μ ∈ ℝ^4`. -/
def axisVec4 (μ : Fin 4) : Euclid4 := fun ν ↦ if ν = μ then 1 else 0

/-- Signed cross-polytope unit vectors `C_8 = {± e_μ : μ ∈ Fin 4}` (`|C_8| = 8`). -/
def cross8Unit (p : Fin 4 × Bool) : Euclid4 :=
  fun ν ↦ if ν = p.1 then (if p.2 then 1 else -1) else 0

/-- Index type for the 16 unit hypercube corners `(±1/2, ±1/2, ±1/2, ±1/2)`. -/
abbrev Cube16Idx : Type := Bool × Bool × Bool × Bool

/-- Unit hypercube corner vectors `C_{16}` (`|C_{16}| = 16`, `‖u‖ = 1`). -/
def cube16Unit (s : Cube16Idx) : Euclid4 :=
  fun μ ↦
    if μ = 0 then (if s.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    else if μ = 1 then (if s.2.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    else if μ = 2 then (if s.2.2.1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    else (if s.2.2.2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))

/-- Index type for the 24 unit Hurwitz quaternions `C_{24} = C_8 ⊔ C_{16}`. -/
abbrev Hurwitz24Idx : Type := (Fin 4 × Bool) ⊕ Cube16Idx

/-- Unit vertices of the regular 4D 24-cell `C_{24}` (`|C_{24}| = 24`). -/
def hurwitz24Unit : Hurwitz24Idx → Euclid4 := Sum.elim cross8Unit cube16Unit

/-- **Axis vs Corner Anisotropy (`quarticHarmonic4_axis_and_corner`):**
    Unit axes carry `Q_4(e_μ) = +1 / 2` while unit hypercube corners carry `Q_4 = -1 / 4`. -/
theorem quarticHarmonic4_axis_and_corner (μ : Fin 4) (s : Cube16Idx) :
    normSq4 (axisVec4 μ) = 1 ∧
    quarticHarmonic4 (axisVec4 μ) = (1 : ℝ) / 2 ∧
    normSq4 (cube16Unit s) = 1 ∧
    quarticHarmonic4 (cube16Unit s) = -(1 : ℝ) / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases μ <;>
      simp [axisVec4, normSq4, Fin.sum_univ_four]
  · fin_cases μ <;>
      simp [axisVec4, quarticHarmonic4, normSq4, Fin.sum_univ_four] <;>
      norm_num
  · rcases s with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [cube16Unit, normSq4, Fin.sum_univ_four] <;>
      norm_num
  · rcases s with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [cube16Unit, quarticHarmonic4, normSq4, Fin.sum_univ_four] <;>
      norm_num

/-- **Cross-Polytope Rank-2 Isotropy (`crossPolytope8_rank2_isotropic`):**
    The 8 hypercubic axes form an exact spherical 2-design on `S^3`:
    `(1 / 8) * ∑_{u ∈ C_8} ⟨u, v⟩ ⟨u, w⟩ = (1 / 4) * ⟨v, w⟩`
    (zero spin-2 lattice artifact). -/
theorem crossPolytope8_rank2_isotropic (v w : Euclid4) :
    (1 / 8 : ℝ) * (∑ p : Fin 4 × Bool, dot4 (cross8Unit p) v * dot4 (cross8Unit p) w) =
      (1 / 4 : ℝ) * dot4 v w := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
    dot4, cross8Unit, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
  ring

/-- **Cross-Polytope Rank-4 Anisotropy Negative Control (`crossPolytope8_not_rank4_design`):**
    `C_8` fails the spherical 4-design identity along `e_0` (`1 / 4 ≠ 1 / 8`) and has nonzero
    `Q_4` average `+1 / 2`. -/
theorem crossPolytope8_not_rank4_design :
    ((1 / 8 : ℝ) * (∑ p : Fin 4 × Bool, (dot4 (cross8Unit p) (axisVec4 0)) ^ 4) =
      (1 : ℝ) / 4) ∧
    ((1 / 8 : ℝ) * (∑ p : Fin 4 × Bool, (dot4 (cross8Unit p) (axisVec4 0)) ^ 4) ≠
      (1 / 8 : ℝ) * (normSq4 (axisVec4 0)) ^ 2) ∧
    ((1 / 8 : ℝ) * (∑ p : Fin 4 × Bool, quarticHarmonic4 (cross8Unit p)) =
      (1 : ℝ) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      dot4, cross8Unit, axisVec4, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      dot4, cross8Unit, axisVec4, normSq4, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      quarticHarmonic4, normSq4, cross8Unit, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    norm_num

/-- **Hypercube Rank-4 Anisotropy Negative Control (`hypercube16_not_rank4_design`):**
    `C_{16}` fails the spherical 4-design identity along `e_0` (`1 / 16 ≠ 1 / 8`) and has
    opposite `Q_4` average `-1 / 4`. -/
theorem hypercube16_not_rank4_design :
    ((1 / 16 : ℝ) * (∑ s : Cube16Idx, (dot4 (cube16Unit s) (axisVec4 0)) ^ 4) =
      (1 : ℝ) / 16) ∧
    ((1 / 16 : ℝ) * (∑ s : Cube16Idx, (dot4 (cube16Unit s) (axisVec4 0)) ^ 4) ≠
      (1 / 8 : ℝ) * (normSq4 (axisVec4 0)) ^ 2) ∧
    ((1 / 16 : ℝ) * (∑ s : Cube16Idx, quarticHarmonic4 (cube16Unit s)) =
      -(1 : ℝ) / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      dot4, cube16Unit, axisVec4, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      dot4, cube16Unit, axisVec4, normSq4, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four,
      quarticHarmonic4, normSq4, cube16Unit, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    norm_num

/-- **Exact 4D Hurwitz 24-Cell Spherical 5-Design (`hurwitz24Cell_spherical_design`):**
    Over the 24 unit Hurwitz quaternions `C_{24} = C_8 ⊔ C_{16}`, the opposite `Q_4` defects
    `8 * (+1 / 2) + 16 * (-1 / 4) = 0` cancel identically and reproduce the exact `O(4)` Haar
    moments through degree `5` for EVERY `v ∈ ℝ^4`. -/
theorem hurwitz24Cell_spherical_design (v : Euclid4) :
    (∀ u : Hurwitz24Idx, normSq4 (hurwitz24Unit u) = 1) ∧
    ((1 / 24 : ℝ) * (∑ u : Hurwitz24Idx, (dot4 (hurwitz24Unit u) v) ^ 2) =
      (1 / 4 : ℝ) * normSq4 v) ∧
    ((1 / 24 : ℝ) * (∑ u : Hurwitz24Idx, (dot4 (hurwitz24Unit u) v) ^ 4) =
      (1 / 8 : ℝ) * (normSq4 v) ^ 2) ∧
    ((1 / 24 : ℝ) * (∑ u : Hurwitz24Idx, (dot4 (hurwitz24Unit u) v) ^ 5) = 0) ∧
    ((1 / 24 : ℝ) * (∑ u : Hurwitz24Idx, quarticHarmonic4 (hurwitz24Unit u)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rcases u with ⟨μ, b⟩ | ⟨b0, b1, b2, b3⟩
    · fin_cases μ <;> cases b <;>
        simp [hurwitz24Unit, cross8Unit, normSq4, Fin.sum_univ_four]
    · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        simp [hurwitz24Unit, cube16Unit, normSq4, Fin.sum_univ_four] <;>
        norm_num
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_four, hurwitz24Unit, Sum.elim_inl, Sum.elim_inr,
      dot4, cross8Unit, cube16Unit, normSq4, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    ring
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_four, hurwitz24Unit, Sum.elim_inl, Sum.elim_inr,
      dot4, cross8Unit, cube16Unit, normSq4, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    ring
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_four, hurwitz24Unit, Sum.elim_inl, Sum.elim_inr,
      dot4, cross8Unit, cube16Unit, Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    ring
  · simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_four, hurwitz24Unit, Sum.elim_inl, Sum.elim_inr,
      quarticHarmonic4, normSq4, cross8Unit, cube16Unit,
      Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]
    norm_num

/-! ## Section 3. Explicit Hurwitz `SO(4)` Matrix and Falsifier `F3` Rejection -/

/-- Explicit `SO(4)` Hurwitz rotation matrix induced by left multiplication by the unit
    Hurwitz quaternion `(1 + i + j + k) / 2`, mapping `(1, 0, 0, 0) ↦ (1/2, 1/2, 1/2, 1/2)`. -/
def hurwitzRot24 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then
      if j = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    else if i = 1 then
      if j = 2 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
    else if i = 2 then
      if j = 3 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)
    else
      if j = 1 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)

/-- **Hurwitz `SO(4)` Certification (`hurwitzRot24_so4`):**
    `hurwitzRot24` is orthogonal (`Rᵀ * R = 1`, `R * Rᵀ = 1`), unimodular (`det R = 1`),
    and rotates `e_0 = (1, 0, 0, 0)` onto the hypercube corner `(1/2, 1/2, 1/2, 1/2)` with
    `Q_4(R *ᵥ e_0) - Q_4(e_0) = -3 / 4`. -/
theorem hurwitzRot24_so4 :
    hurwitzRot24ᵀ * hurwitzRot24 = 1 ∧
    hurwitzRot24 * hurwitzRot24ᵀ = 1 ∧
    hurwitzRot24.det = 1 ∧
    hurwitzRot24.mulVec (axisVec4 0) = cube16Unit (true, true, true, true) ∧
    quarticHarmonic4 (hurwitzRot24.mulVec (axisVec4 0)) -
      quarticHarmonic4 (axisVec4 0) = -(3 : ℝ) / 4 := by
  have htr_mul : hurwitzRot24ᵀ * hurwitzRot24 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        hurwitzRot24, Matrix.of_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      norm_num
  have hmul_tr : hurwitzRot24 * hurwitzRot24ᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        hurwitzRot24, Matrix.of_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      norm_num
  have hdet : hurwitzRot24.det = 1 := by
    simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, Matrix.submatrix_apply, hurwitzRot24, Matrix.of_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue, Fin.lt_def,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceEq, ↓reduceIte]
    norm_num
  have hvec : hurwitzRot24.mulVec (axisVec4 0) = cube16Unit (true, true, true, true) := by
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        hurwitzRot24, Matrix.of_apply, axisVec4, cube16Unit,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      norm_num
  refine ⟨htr_mul, hmul_tr, hdet, hvec, ?_⟩
  rw [hvec, (quarticHarmonic4_axis_and_corner 0 (true, true, true, true)).2.2.2,
    (quarticHarmonic4_axis_and_corner 0 (true, true, true, true)).2.1]
  norm_num

lemma normSq4_orthogonal_invariant {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : Rᵀ * R = 1) (v : Euclid4) :
    normSq4 (R.mulVec v) = normSq4 v := by
  have hdot : ∀ w : Euclid4, normSq4 w = dotProduct w w := by
    intro w
    simp [normSq4, dotProduct, sq]
  rw [hdot, hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hR, Matrix.vecMul_one]

/-- **Machine-Checked Falsifier `F3` Rejection (`falsifier_F3_marginal_anisotropy_rejected`):**
    Any `W(B_4)`-invariant continuum functional `F(v) = F_iso(‖v‖^2) + c_4 * Q_4(v)` is
    `SO(4)`-invariant **if and only if** its marginal hypercubic coupling vanishes (`c_4 = 0`),
    with explicit `SO(4)` violation `|F(hurwitzRot24 *ᵥ e_0) - F(e_0)| = (3 / 4) * |c_4|`. -/
theorem falsifier_F3_marginal_anisotropy_rejected (F_iso : ℝ → ℝ) (c4 : ℝ) :
    let F : Euclid4 → ℝ := fun v ↦ F_iso (normSq4 v) + c4 * quarticHarmonic4 v
    |F (hurwitzRot24.mulVec (axisVec4 0)) - F (axisVec4 0)| = (3 / 4 : ℝ) * |c4| ∧
    ((∀ (R : Matrix (Fin 4) (Fin 4) ℝ), Rᵀ * R = 1 → R.det = 1 →
        ∀ v : Euclid4, F (R.mulVec v) = F v) ↔ c4 = 0) := by
  intro F
  obtain ⟨hR_orth, _, hR_det, _, hq_diff⟩ := hurwitzRot24_so4
  have hnorm_eq : normSq4 (hurwitzRot24.mulVec (axisVec4 0)) = normSq4 (axisVec4 0) :=
    normSq4_orthogonal_invariant hR_orth (axisVec4 0)
  have hf_diff : F (hurwitzRot24.mulVec (axisVec4 0)) - F (axisVec4 0) =
      -(3 / 4 : ℝ) * c4 := by
    dsimp only [F]
    rw [hnorm_eq]
    linear_combination c4 * hq_diff
  have habs :
      |F (hurwitzRot24.mulVec (axisVec4 0)) - F (axisVec4 0)| = (3 / 4 : ℝ) * |c4| := by
    rw [hf_diff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  refine ⟨habs, ⟨?_, ?_⟩⟩
  · intro hso4
    have heq := hso4 hurwitzRot24 hR_orth hR_det (axisVec4 0)
    linarith [hf_diff, heq]
  · intro hc4 R hR _hdet v
    simp [F, hc4, normSq4_orthogonal_invariant hR v]


end

end Aperanton.Hurwitz24CellSphericalDesign
