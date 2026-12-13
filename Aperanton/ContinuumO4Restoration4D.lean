/-
  Aperanton/ContinuumO4Restoration4D.lean -- ΕΥΚΥΚΛΙΑ (`continuum_o4_restoration`):
  One-Rotation & Hyperoctahedral Closure in O(4), the 24-Face Hypercube Boundary Cell Field,
  and Full Continuum O(4) Restoration.

  Serves: `DOCS/III-CONTINUUM-O4-RESTORATION-4D-THE-ONE-ROTATION-AND-HYPEROCTAHEDRAL-CLOSURE-PREREGISTRATION.md`
          (staked strictly before this module, commit `74438a4dbd`).

  What is proved in the Lean 4.35.0 kernel:
    - `P1` (`rot01Orthogonal`, `givensOrthogonal`, `closedSubmonoid_perm_and_rot01_eq_top`):
      Any topologically closed submonoid of `Matrix.orthogonalGroup (Fin 4) ℝ` containing the 24
      coordinate-axis permutations `SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)` and the single
      Pythagorean rotation `rot01Orthogonal (3 / 5) (4 / 5) _` equals `⊤` (all of `O(4)`, including
      improper reflections `O(4) \ SO(4)`).
    - `P2` (`plaqCubeCellField`, `latticeFieldBlock_plaqCubeCell`, `plaqCubeCellField_cellRefl0`):
      The 24-face hypercube boundary plaquette cell observable satisfies `LatticeFieldBlock` with
      locality radius `r_loc = 1`, `|plaqCubeCellField| ≤ 1`, and exact `cellRefl0` reflection
      covariance.
    - `P3` (`plaqCubeCellField_ofPerm`, `aff_ofPerm_invariant`, `latticeSchwinger_ofPerm_eq`):
      On every isotropic 4-torus `cube4 L`, `plaqCubeCellField` and every scalar affine image
      `aff c d` (hence `selfNorm`) satisfy exact finite-rung invariance of `latticeSchwinger` under
      all 24 coordinate-axis permutations `SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)`.
    - `P4` (`continuous_offDiagO4_eval`):
      For any off-diagonal linear functional `S : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` satisfying
      off-diagonal shell `L¹` bounds, `Q ↦ S (offDiagO4N n Q F)` is continuous on
      `Matrix.orthogonalGroup (Fin 4) ℝ`.
    - `P5` (`continuum_o4_of_perm_and_rot01`, `continuum_o4_of_lattice_perm_and_asymptotic_rot01`):
      Off-diagonal shell `L¹` bounds + 24-axis-permutation invariance + invariance under the single
      rotation `rot01Orthogonal (3 / 5) (4 / 5) _` (or vanishing lattice defect at that single
      rotation along `ν`) imply full `O(4)` invariance `∀ n Q F, S n (offDiagO4N n Q F) = S n F`.
    - `P6` (`taxicabOffDiagTwoPoint_ofPerm_eq`, `taxicabOffDiagTwoPoint_not_o4`):
      Two-sided anisotropic control showing that `taxicabOffDiagTwoPoint` satisfies shell `L¹`
      bounds and all 24 axis-permutation symmetries, yet fails invariance under
      `rot01Orthogonal (3 / 5) (4 / 5) _` and fails `O(4)` invariance.

  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
  No sorry, no axiom, no native_decide. -/
import Aperanton.OffDiagSchwingerCompactness4D
import Aperanton.WilsonLatticeGroup4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.flexible false
set_option linter.hashCommand false

namespace Aperanton.ContinuumO4Restoration4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.OffDiagSchwingerCompactness4D
open Aperanton.LatticeGroup4D
open SignedPerm4

noncomputable section

/-! ## Part 1. One-rotation and 24-axis-permutation closure in `O(4)` (`P1`) -/

/-- The `4 × 4` matrix of a plane rotation with cosine `c` and sine `s` in axes `(0, 1)`. -/
def rot01Matrix (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![c, -s, 0, 0;
     s,  c, 0, 0;
     0,  0, 1, 0;
     0,  0, 0, 1]

lemma rot01Matrix_mem_orthogonalGroup {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rot01Matrix c s ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith [hcs]

/-- **Plane rotation in `(0, 1)` with cosine `c` and sine `s` as an element of `O(4)`.** -/
def rot01Orthogonal (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨rot01Matrix c s, rot01Matrix_mem_orthogonalGroup hcs⟩

/-- Angle-parametrised plane rotation in `(0, 1)`. -/
def rot01Angle (φ : ℝ) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  rot01Orthogonal (Real.cos φ) (Real.sin φ) (Real.cos_sq_add_sin_sq φ)

lemma rot01Angle_val_eq_peristrophe (φ : ℝ) :
    (rot01Angle φ).1 = Aperanton.Peristrophe.rot01 φ := rfl

private lemma fin4_cases (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
  fin_cases μ <;> decide

private lemma zero_of_sq_sum3 {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c],
   by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]⟩

lemma rot01Matrix_mulVec (c s : ℝ) (x : Fin 4 → ℝ) :
    (rot01Matrix c s).mulVec x = Aperanton.OneRotationRadial.rot01 c s x := by
  funext i
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    simp [rot01Matrix, Aperanton.OneRotationRadial.rot01, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring

lemma rot01Angle_zero : rot01Angle 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot01Angle, rot01Orthogonal, rot01Matrix]

lemma rot01Orthogonal_mul (c₁ s₁ c₂ s₂ : ℝ)
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) :
    rot01Orthogonal c₁ s₁ h₁ * rot01Orthogonal c₂ s₂ h₂ =
      rot01Orthogonal (c₁ * c₂ - s₁ * s₂) (s₁ * c₂ + c₁ * s₂) (by nlinarith [h₁, h₂]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot01Orthogonal, rot01Matrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

lemma rot01Angle_add (φ ψ : ℝ) :
    rot01Angle (φ + ψ) = rot01Angle φ * rot01Angle ψ := by
  ext i j
  have hmul := congrArg (fun M : Matrix.orthogonalGroup (Fin 4) ℝ ↦ M.1 i j)
    (rot01Orthogonal_mul (Real.cos φ) (Real.sin φ) (Real.cos ψ) (Real.sin ψ)
      (Real.cos_sq_add_sin_sq φ) (Real.cos_sq_add_sin_sq ψ))
  dsimp [rot01Angle, rot01Orthogonal] at hmul ⊢
  rw [hmul, Real.cos_add, Real.sin_add]

lemma rot01Angle_neg_mul_self (φ : ℝ) :
    rot01Angle (-φ) * rot01Angle φ = 1 := by
  rw [← rot01Angle_add, neg_add_cancel, rot01Angle_zero]

lemma rot01Angle_nat_mul (θ : ℝ) (m : ℕ) :
    rot01Angle ((m : ℝ) * θ) = rot01Angle θ ^ m := by
  induction m with
  | zero =>
    simp [rot01Angle_zero]
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ := by
      push_cast
      ring
    rw [e, rot01Angle_add, ih, pow_succ]

private lemma swap01_apply_zero : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
private lemma swap01_apply_one : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
private lemma swap01_apply_two : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
private lemma swap01_apply_three : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide

lemma swap01_conj_rot01Orthogonal (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    toOrthogonal (ofPerm (Equiv.swap 0 1)) * rot01Orthogonal c s hcs *
        toOrthogonal (ofPerm (Equiv.swap 0 1)) =
      rot01Orthogonal c (-s) (by nlinarith [hcs]) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toOrthogonal, toMatrix, ofPerm, rot01Orthogonal, rot01Matrix,
      Matrix.mul_apply, Fin.sum_univ_four, swap01_apply_zero, swap01_apply_one,
      swap01_apply_two, swap01_apply_three]

lemma swap01_conj_rot01Angle (φ : ℝ) :
    toOrthogonal (ofPerm (Equiv.swap 0 1)) * rot01Angle φ *
        toOrthogonal (ofPerm (Equiv.swap 0 1)) =
      rot01Angle (-φ) := by
  ext i j
  have h := congrArg (fun M : Matrix.orthogonalGroup (Fin 4) ℝ ↦ M.1 i j)
    (swap01_conj_rot01Orthogonal (Real.cos φ) (Real.sin φ) (Real.cos_sq_add_sin_sq φ))
  dsimp [rot01Angle, rot01Orthogonal] at h ⊢
  rw [h, Real.cos_neg, Real.sin_neg]

lemma continuous_rot01Angle : Continuous rot01Angle := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [rot01Matrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;>
    fun_prop

lemma rot01Angle_mem_of_closedSubmonoid
    (M : Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ))
    (hclosed : IsClosed (M : Set (Matrix.orthogonalGroup (Fin 4) ℝ)))
    (hswap01 : toOrthogonal (ofPerm (Equiv.swap 0 1)) ∈ M)
    (hrot35 : rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∈ M)
    (φ : ℝ) : rot01Angle φ ∈ M := by
  let θ₀ : ℝ := Real.arccos (3 / 5)
  have hc : Real.cos θ₀ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin θ₀ = 4 / 5 := by
    dsimp [θ₀]
    rw [Real.sin_arccos]
    have e : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [e]
    exact Real.sqrt_sq (by norm_num)
  have hθ₀ : rot01Angle θ₀ ∈ M := by
    have heq : rot01Angle θ₀ = rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) := by
      ext i j
      simp [rot01Angle, rot01Orthogonal, hc, hs]
    rw [heq]
    exact hrot35
  have hnat : ∀ m : ℕ, rot01Angle ((m : ℝ) * θ₀) ∈ M := fun m ↦ by
    rw [rot01Angle_nat_mul]
    exact M.pow_mem hθ₀ m
  have hint : ∀ n : ℤ, rot01Angle ((n : ℝ) * θ₀) ∈ M := fun n ↦ by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · simpa using hnat m
    · have e : (((-(m : ℤ) : ℤ)) : ℝ) * θ₀ = -((m : ℝ) * θ₀) := by
        push_cast
        ring
      rw [e, ← swap01_conj_rot01Angle]
      exact M.mul_mem (M.mul_mem hswap01 (hnat m)) hswap01
  have hset : Aperanton.OneRotationRadial.angleSet θ₀ ⊆ rot01Angle ⁻¹' (M : Set _) := by
    rintro ψ ⟨n, k, rfl⟩
    show rot01Angle ((n : ℝ) * θ₀ + (k : ℝ) * (2 * Real.pi)) ∈ M
    have hper : rot01Angle ((n : ℝ) * θ₀ + (k : ℝ) * (2 * Real.pi)) =
        rot01Angle ((n : ℝ) * θ₀) := by
      ext i j
      simp [rot01Angle, rot01Orthogonal, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    rw [hper]
    exact hint n
  have hpre_closed : IsClosed (rot01Angle ⁻¹' (M : Set _)) :=
    hclosed.preimage continuous_rot01Angle
  have hdense := Aperanton.OneRotationRadial.dense_angles hc hs
  have huniv : Set.univ ⊆ rot01Angle ⁻¹' (M : Set _) := by
    calc Set.univ = closure (Aperanton.OneRotationRadial.angleSet θ₀) :=
          (hdense.closure_eq).symm
      _ ⊆ closure (rot01Angle ⁻¹' (M : Set _)) := closure_mono hset
      _ = rot01Angle ⁻¹' (M : Set _) := hpre_closed.closure_eq
  exact huniv (Set.mem_univ φ)

lemma swap01_mul_rot01_pi_div_two :
    toOrthogonal (ofPerm (Equiv.swap 0 1)) * rot01Angle (Real.pi / 2) =
      toOrthogonal (reflAxis 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toOrthogonal, toMatrix, ofPerm, reflAxis, rot01Angle, rot01Orthogonal, rot01Matrix,
      Matrix.mul_apply, Fin.sum_univ_four, swap01_apply_zero, swap01_apply_one,
      swap01_apply_two, swap01_apply_three]

lemma swap_conj_reflAxis1 (μ : Fin 4) :
    toOrthogonal (ofPerm (Equiv.swap 1 μ)) * toOrthogonal (reflAxis 1) *
        toOrthogonal (ofPerm (Equiv.swap 1 μ)) =
      toOrthogonal (reflAxis μ) := by
  rw [← map_mul, ← map_mul]
  congr 1
  have h := ofPerm_conj_reflAxis (Equiv.swap 1 μ) 1
  rw [← ofPerm_inv, Equiv.swap_inv, Equiv.swap_apply_left] at h
  exact h

lemma signedPerm4_mem_of_closedSubmonoid
    (M : Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ))
    (hclosed : IsClosed (M : Set (Matrix.orthogonalGroup (Fin 4) ℝ)))
    (hperm : ∀ σ : Equiv.Perm (Fin 4), toOrthogonal (ofPerm σ) ∈ M)
    (hrot35 : rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∈ M)
    (g : SignedPerm4) : toOrthogonal g ∈ M := by
  have hrot_all := rot01Angle_mem_of_closedSubmonoid M hclosed (hperm (Equiv.swap 0 1)) hrot35
  have hrefl1 : toOrthogonal (reflAxis 1) ∈ M := by
    rw [← swap01_mul_rot01_pi_div_two]
    exact M.mul_mem (hperm (Equiv.swap 0 1)) (hrot_all (Real.pi / 2))
  have hrefl : ∀ μ : Fin 4, toOrthogonal (reflAxis μ) ∈ M := fun μ ↦ by
    rw [← swap_conj_reflAxis1 μ]
    exact M.mul_mem (M.mul_mem (hperm (Equiv.swap 1 μ)) hrefl1) (hperm (Equiv.swap 1 μ))
  have hfac : ∀ μ : Fin 4, toOrthogonal (if g.neg μ then reflAxis μ else 1) ∈ M := fun μ ↦ by
    by_cases hneg : g.neg μ
    · simp only [hneg, ↓reduceIte]
      exact hrefl μ
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte, map_one]
      exact M.one_mem
  rw [signedPerm4_eq_signElem_mul_ofPerm g, map_mul]
  refine M.mul_mem ?_ (hperm g.perm)
  rw [signElem_eq_prod_reflAxis g.neg, map_mul, map_mul, map_mul]
  exact M.mul_mem (M.mul_mem (M.mul_mem (hfac 0) (hfac 1)) (hfac 2)) (hfac 3)

/-- Explicit axis permutation carrying `0 ↦ i` and `1 ↦ j` for `i ≠ j` in `Fin 4`. -/
def perm01To (i j : Fin 4) : Equiv.Perm (Fin 4) :=
  if i = 0 then Equiv.swap 1 j
  else if j = 0 then Equiv.swap 1 i * Equiv.swap 0 1
  else if i = 1 then Equiv.swap 0 1 * Equiv.swap 1 j
  else if j = 1 then Equiv.swap 0 i
  else Equiv.swap 0 i * Equiv.swap 1 j

lemma perm01To_zero {i j : Fin 4} (hij : i ≠ j) : perm01To i j 0 = i := by
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

lemma perm01To_one {i j : Fin 4} (hij : i ≠ j) : perm01To i j 1 = j := by
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

/-- **Givens rotation in coordinate plane `(i, j)` (`i ≠ j`) by angle `φ` as an element of `O(4)`.** -/
def givensOrthogonal (i j : Fin 4) (_hij : i ≠ j) (φ : ℝ) :
    Matrix.orthogonalGroup (Fin 4) ℝ :=
  toOrthogonal (ofPerm (perm01To i j)⁻¹) *
    rot01Angle φ *
    toOrthogonal (ofPerm (perm01To i j))

lemma givensOrthogonal_mem_of_closedSubmonoid
    (M : Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ))
    (hclosed : IsClosed (M : Set (Matrix.orthogonalGroup (Fin 4) ℝ)))
    (hperm : ∀ σ : Equiv.Perm (Fin 4), toOrthogonal (ofPerm σ) ∈ M)
    (hrot35 : rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∈ M)
    (i j : Fin 4) (hij : i ≠ j) (φ : ℝ) :
    givensOrthogonal i j hij φ ∈ M := by
  unfold givensOrthogonal
  exact M.mul_mem
    (M.mul_mem (hperm (perm01To i j)⁻¹)
      (rot01Angle_mem_of_closedSubmonoid M hclosed (hperm (Equiv.swap 0 1)) hrot35 φ))
    (hperm (perm01To i j))

lemma toOrthogonal_ofPerm_mul_inv (σ : Equiv.Perm (Fin 4)) :
    toOrthogonal (ofPerm σ) * toOrthogonal (ofPerm σ⁻¹) = 1 := by
  rw [← map_mul, ← ofPerm_mul, inv_mul_cancel, ofPerm_one, map_one]

lemma toOrthogonal_ofPerm_inv_mul (σ : Equiv.Perm (Fin 4)) :
    toOrthogonal (ofPerm σ⁻¹) * toOrthogonal (ofPerm σ) = 1 := by
  rw [← map_mul, ← ofPerm_mul, mul_inv_cancel, ofPerm_one, map_one]

lemma givensOrthogonal_neg_mul_cancel (i j : Fin 4) (hij : i ≠ j) (φ : ℝ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) :
    givensOrthogonal i j hij (-φ) * (givensOrthogonal i j hij φ * Q) = Q := by
  have h1 : givensOrthogonal i j hij (-φ) * givensOrthogonal i j hij φ = 1 := by
    unfold givensOrthogonal
    calc
      (toOrthogonal (ofPerm (perm01To i j)⁻¹) * rot01Angle (-φ) *
            toOrthogonal (ofPerm (perm01To i j))) *
          (toOrthogonal (ofPerm (perm01To i j)⁻¹) * rot01Angle φ *
            toOrthogonal (ofPerm (perm01To i j)))
        = toOrthogonal (ofPerm (perm01To i j)⁻¹) *
            (rot01Angle (-φ) *
              ((toOrthogonal (ofPerm (perm01To i j)) *
                  toOrthogonal (ofPerm (perm01To i j)⁻¹)) *
                rot01Angle φ)) *
            toOrthogonal (ofPerm (perm01To i j)) := by group
      _ = toOrthogonal (ofPerm (perm01To i j)⁻¹) *
            (rot01Angle (-φ) * rot01Angle φ) *
            toOrthogonal (ofPerm (perm01To i j)) := by
          rw [toOrthogonal_ofPerm_mul_inv, one_mul]
      _ = 1 := by
          rw [rot01Angle_neg_mul_self, mul_one, toOrthogonal_ofPerm_inv_mul]
  rw [← mul_assoc, h1, one_mul]

lemma givensOrthogonal_mulVec (i j : Fin 4) (hij : i ≠ j) (φ : ℝ) (x : Fin 4 → ℝ) :
    (givensOrthogonal i j hij φ).1.mulVec x = fun r ↦
      if r = i then Real.cos φ * x i - Real.sin φ * x j
      else if r = j then Real.sin φ * x i + Real.cos φ * x j
      else x r := by
  set σ := perm01To i j
  have h0 : σ 0 = i := perm01To_zero hij
  have h1 : σ 1 = j := perm01To_one hij
  have hinv_l : ∀ a : Fin 4, σ⁻¹ (σ a) = a := fun a ↦ by
    rw [Equiv.Perm.inv_def]
    exact σ.symm_apply_apply a
  have hinv_r : ∀ a : Fin 4, σ (σ⁻¹ a) = a := fun a ↦ by
    rw [Equiv.Perm.inv_def]
    exact σ.apply_symm_apply a
  have hmul : (givensOrthogonal i j hij φ).1.mulVec x =
      (toOrthogonal (ofPerm σ⁻¹)).1.mulVec
        ((rot01Angle φ).1.mulVec ((toOrthogonal (ofPerm σ)).1.mulVec x)) := by
    unfold givensOrthogonal
    change (((toOrthogonal (ofPerm σ⁻¹)).1 * (rot01Angle φ).1) *
      (toOrthogonal (ofPerm σ)).1).mulVec x = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hmul, toOrthogonal_mulVec, toOrthogonal_mulVec]
  funext r
  rw [ofPerm_smul]
  have hy0 : (ofPerm σ • x) 0 = x i := by rw [ofPerm_smul, h0]
  have hy1 : (ofPerm σ • x) 1 = x j := by rw [ofPerm_smul, h1]
  have hrot : (rot01Angle φ).1.mulVec (ofPerm σ • x) =
      Aperanton.OneRotationRadial.rot01 (Real.cos φ) (Real.sin φ) (ofPerm σ • x) :=
    rot01Matrix_mulVec _ _ _
  rw [hrot]
  by_cases hri : r = i
  · subst hri
    rw [← h0, hinv_l 0, ite_eq_left rfl]
    simp [Aperanton.OneRotationRadial.rot01, hy0, hy1, h0]
  · by_cases hrj : r = j
    · subst hrj
      rw [ite_eq_right hri, ite_eq_left rfl, ← h1, hinv_l 1]
      simp [Aperanton.OneRotationRadial.rot01, hy0, hy1, h1]
    · rw [ite_eq_right hri, ite_eq_right hrj]
      have hs0 : σ⁻¹ r ≠ 0 := fun e ↦ hri (by rw [← h0, ← e, hinv_r])
      have hs1 : σ⁻¹ r ≠ 1 := fun e ↦ hrj (by rw [← h1, ← e, hinv_r])
      rcases fin4_cases (σ⁻¹ r) with hu | hu | hu | hu
      · exact (hs0 hu).elim
      · exact (hs1 hu).elim
      · rw [hu]
        have happ : σ 2 = r := by rw [← hu, hinv_r]
        simp [Aperanton.OneRotationRadial.rot01, ofPerm_smul, happ]
      · rw [hu]
        have happ : σ 3 = r := by rw [← hu, hinv_r]
        simp [Aperanton.OneRotationRadial.rot01, ofPerm_smul, happ]

lemma givensOrthogonal_mul_apply (i j : Fin 4) (hij : i ≠ j) (φ : ℝ)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (r c : Fin 4) :
    (givensOrthogonal i j hij φ * Q).1 r c =
      if r = i then Real.cos φ * Q.1 i c - Real.sin φ * Q.1 j c
      else if r = j then Real.sin φ * Q.1 i c + Real.cos φ * Q.1 j c
      else Q.1 r c := by
  have hcol : (givensOrthogonal i j hij φ * Q).1 r c =
      ((givensOrthogonal i j hij φ).1.mulVec (fun k ↦ Q.1 k c)) r := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, givensOrthogonal_mulVec]

private lemma orthogonal_row_norm_sq (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (r : Fin 4) :
    Q.1 r 0 ^ 2 + Q.1 r 1 ^ 2 + Q.1 r 2 ^ 2 + Q.1 r 3 ^ 2 = 1 := by
  have hQ : Q.1 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := Q.2
  rw [Matrix.mem_orthogonalGroup_iff] at hQ
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M r r) hQ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply_eq] at h
  nlinarith [h]

private lemma orthogonal_col_norm_sq (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (c : Fin 4) :
    Q.1 0 c ^ 2 + Q.1 1 c ^ 2 + Q.1 2 c ^ 2 + Q.1 3 c ^ 2 = 1 := by
  have hQt : Q.1 ∈ Matrix.orthogonalGroup (Fin 4) ℝ := Q.2
  rw [Matrix.mem_orthogonalGroup_iff'] at hQt
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M c c) hQt
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply_eq] at h
  nlinarith [h]

private lemma diagonal_orthogonal_eq_signElem (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (hoff : ∀ r c : Fin 4, r ≠ c → Q.1 r c = 0) :
    ∃ f : Fin 4 → Bool, Q = toOrthogonal (signElem f) := by
  refine ⟨fun r ↦ decide (Q.1 r r < 0), ?_⟩
  ext r c
  have hdiag : ∀ μ : Fin 4, Q.1 μ μ = 1 ∨ Q.1 μ μ = -1 := fun μ ↦ by
    have hrow := orthogonal_row_norm_sq Q μ
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · rw [hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 0 3 (by decide)] at hrow
      exact sq_eq_one_iff.mp (by linarith)
    · rw [hoff 1 0 (by decide), hoff 1 2 (by decide), hoff 1 3 (by decide)] at hrow
      exact sq_eq_one_iff.mp (by linarith)
    · rw [hoff 2 0 (by decide), hoff 2 1 (by decide), hoff 2 3 (by decide)] at hrow
      exact sq_eq_one_iff.mp (by linarith)
    · rw [hoff 3 0 (by decide), hoff 3 1 (by decide), hoff 3 2 (by decide)] at hrow
      exact sq_eq_one_iff.mp (by linarith)
  by_cases hrc : r = c
  · subst hrc
    rcases hdiag r with h1 | hm1
    · simp [toOrthogonal, toMatrix, signElem, h1]
    · simp [toOrthogonal, toMatrix, signElem, hm1]
  · rw [hoff r c hrc]
    simp [toOrthogonal, toMatrix, signElem, hrc, Ne.symm hrc]

/-- **ONE-ROTATION & 24-AXIS-PERMUTATION CLOSURE IN `O(4)` (`closedSubmonoid_perm_and_rot01_eq_top`):**
    Every topologically closed submonoid of `Matrix.orthogonalGroup (Fin 4) ℝ` containing the
    24 coordinate-axis permutations `SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)` and the
    single Pythagorean rotation `rot01Orthogonal (3 / 5) (4 / 5) _` equals `⊤` (all of `O(4)`,
    spanning both `SO(4)` and `O(4) \ SO(4)`). -/
theorem closedSubmonoid_perm_and_rot01_eq_top
    (M : Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ))
    (hclosed : IsClosed (M : Set (Matrix.orthogonalGroup (Fin 4) ℝ)))
    (hperm : ∀ σ : Equiv.Perm (Fin 4), toOrthogonal (ofPerm σ) ∈ M)
    (hrot35 : rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∈ M) :
    M = ⊤ := by
  rw [eq_top_iff]
  intro Q _
  have hgiv : ∀ (i j : Fin 4) (hij : i ≠ j) (φ : ℝ), givensOrthogonal i j hij φ ∈ M :=
    givensOrthogonal_mem_of_closedSubmonoid M hclosed hperm hrot35
  have hsgn : ∀ g : SignedPerm4, toOrthogonal g ∈ M :=
    signedPerm4_mem_of_closedSubmonoid M hclosed hperm hrot35
  -- Column 0 Givens eliminations
  obtain ⟨φ₁, _, hφ₁⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q.1 0 0) (Q.1 1 0)
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = givensOrthogonal 0 1 (by decide) φ₁ * Q := ⟨_, rfl⟩
  have hQ₁_10 : Q₁.1 1 0 = 0 := by
    rw [hQ₁, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl]
    exact hφ₁
  obtain ⟨φ₂, _, hφ₂⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₁.1 0 0) (Q₁.1 2 0)
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂, Q₂ = givensOrthogonal 0 2 (by decide) φ₂ * Q₁ := ⟨_, rfl⟩
  have hQ₂_10 : Q₂.1 1 0 = 0 := by
    rw [hQ₂, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ₁_10
  have hQ₂_20 : Q₂.1 2 0 = 0 := by
    rw [hQ₂, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl]
    exact hφ₂
  obtain ⟨φ₃, _, hφ₃⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₂.1 0 0) (Q₂.1 3 0)
  obtain ⟨Q₃, hQ₃⟩ : ∃ Q₃, Q₃ = givensOrthogonal 0 3 (by decide) φ₃ * Q₂ := ⟨_, rfl⟩
  have hQ₃_10 : Q₃.1 1 0 = 0 := by
    rw [hQ₃, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ₂_10
  have hQ₃_20 : Q₃.1 2 0 = 0 := by
    rw [hQ₃, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ₂_20
  have hQ₃_30 : Q₃.1 3 0 = 0 := by
    rw [hQ₃, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl]
    exact hφ₃
  have hQ₃_00_sq : Q₃.1 0 0 ^ 2 = 1 := by
    have hc := orthogonal_col_norm_sq Q₃ 0
    rw [hQ₃_10, hQ₃_20, hQ₃_30] at hc
    linarith
  have hQ₃_row0 : Q₃.1 0 1 = 0 ∧ Q₃.1 0 2 = 0 ∧ Q₃.1 0 3 = 0 := by
    have hr := orthogonal_row_norm_sq Q₃ 0
    rw [hQ₃_00_sq] at hr
    exact zero_of_sq_sum3 (by linarith)
  -- Column 1 Givens eliminations (leaving row 0 and col 0 untouched)
  obtain ⟨φ₄, _, hφ₄⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₃.1 1 1) (Q₃.1 2 1)
  obtain ⟨Q₄, hQ₄⟩ : ∃ Q₄, Q₄ = givensOrthogonal 1 2 (by decide) φ₄ * Q₃ := ⟨_, rfl⟩
  have hQ₄_row0 : ∀ c : Fin 4, Q₄.1 0 c = Q₃.1 0 c := fun c ↦ by
    rw [hQ₄, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
  have hQ₄_10 : Q₄.1 1 0 = 0 := by
    rw [hQ₄, givensOrthogonal_mul_apply, ite_eq_left rfl, hQ₃_10, hQ₃_20]
    ring
  have hQ₄_20 : Q₄.1 2 0 = 0 := by
    rw [hQ₄, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl, hQ₃_10, hQ₃_20]
    ring
  have hQ₄_30 : Q₄.1 3 0 = 0 := by
    rw [hQ₄, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ₃_30
  have hQ₄_21 : Q₄.1 2 1 = 0 := by
    rw [hQ₄, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl]
    exact hφ₄
  obtain ⟨φ₅, _, hφ₅⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₄.1 1 1) (Q₄.1 3 1)
  obtain ⟨Q₅, hQ₅⟩ : ∃ Q₅, Q₅ = givensOrthogonal 1 3 (by decide) φ₅ * Q₄ := ⟨_, rfl⟩
  have hQ₅_row0 : ∀ c : Fin 4, Q₅.1 0 c = Q₃.1 0 c := fun c ↦ by
    rw [hQ₅, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide), hQ₄_row0 c]
  have hQ₅_10 : Q₅.1 1 0 = 0 := by
    rw [hQ₅, givensOrthogonal_mul_apply, ite_eq_left rfl, hQ₄_10, hQ₄_30]
    ring
  have hQ₅_20 : Q₅.1 2 0 = 0 := by
    rw [hQ₅, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ₄_20
  have hQ₅_30 : Q₅.1 3 0 = 0 := by
    rw [hQ₅, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl, hQ₄_10, hQ₄_30]
    ring
  have hQ₅_21 : Q₅.1 2 1 = 0 := by
    rw [hQ₅, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ₄_21
  have hQ₅_31 : Q₅.1 3 1 = 0 := by
    rw [hQ₅, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl]
    exact hφ₅
  have hQ₅_01 : Q₅.1 0 1 = 0 := by rw [hQ₅_row0 1, hQ₃_row0.1]
  have hQ₅_11_sq : Q₅.1 1 1 ^ 2 = 1 := by
    have hc := orthogonal_col_norm_sq Q₅ 1
    rw [hQ₅_01, hQ₅_21, hQ₅_31] at hc
    linarith
  have hQ₅_row1 : Q₅.1 1 2 = 0 ∧ Q₅.1 1 3 = 0 := by
    have hr := orthogonal_row_norm_sq Q₅ 1
    rw [hQ₅_10, hQ₅_11_sq] at hr
    have hz := zero_of_sq_sum3 (a := Q₅.1 1 2) (b := Q₅.1 1 3) (c := 0) (by linarith)
    exact ⟨hz.1, hz.2.1⟩
  -- Column 2 Givens elimination (leaving rows 0, 1 and cols 0, 1 untouched)
  obtain ⟨φ₆, _, hφ₆⟩ := Aperanton.OneRotationRadial.exists_angle_kill (Q₅.1 2 2) (Q₅.1 3 2)
  obtain ⟨Q₆, hQ₆⟩ : ∃ Q₆, Q₆ = givensOrthogonal 2 3 (by decide) φ₆ * Q₅ := ⟨_, rfl⟩
  have hQ₆_row0 : ∀ c : Fin 4, Q₆.1 0 c = Q₃.1 0 c := fun c ↦ by
    rw [hQ₆, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide), hQ₅_row0 c]
  have hQ₆_row1 : ∀ c : Fin 4, Q₆.1 1 c = Q₅.1 1 c := fun c ↦ by
    rw [hQ₆, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_right (by decide)]
  have hQ₆_20 : Q₆.1 2 0 = 0 := by
    rw [hQ₆, givensOrthogonal_mul_apply, ite_eq_left rfl, hQ₅_20, hQ₅_30]
    ring
  have hQ₆_30 : Q₆.1 3 0 = 0 := by
    rw [hQ₆, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl, hQ₅_20, hQ₅_30]
    ring
  have hQ₆_21 : Q₆.1 2 1 = 0 := by
    rw [hQ₆, givensOrthogonal_mul_apply, ite_eq_left rfl, hQ₅_21, hQ₅_31]
    ring
  have hQ₆_31 : Q₆.1 3 1 = 0 := by
    rw [hQ₆, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl, hQ₅_21, hQ₅_31]
    ring
  have hQ₆_32 : Q₆.1 3 2 = 0 := by
    rw [hQ₆, givensOrthogonal_mul_apply, ite_eq_right (by decide), ite_eq_left rfl]
    exact hφ₆
  have hQ₆_02 : Q₆.1 0 2 = 0 := by rw [hQ₆_row0 2, hQ₃_row0.2.1]
  have hQ₆_12 : Q₆.1 1 2 = 0 := by rw [hQ₆_row1 2, hQ₅_row1.1]
  have hQ₆_22_sq : Q₆.1 2 2 ^ 2 = 1 := by
    have hc := orthogonal_col_norm_sq Q₆ 2
    rw [hQ₆_02, hQ₆_12, hQ₆_32] at hc
    linarith
  have hQ₆_23 : Q₆.1 2 3 = 0 := by
    have hr := orthogonal_row_norm_sq Q₆ 2
    rw [hQ₆_20, hQ₆_21, hQ₆_22_sq] at hr
    exact (zero_of_sq_sum3 (a := Q₆.1 2 3) (b := 0) (c := 0) (by linarith)).1
  have hoff : ∀ r c : Fin 4, r ≠ c → Q₆.1 r c = 0 := by
    intro r c hrc
    rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases c with rfl | rfl | rfl | rfl
    · exact (hrc rfl).elim
    · rw [hQ₆_row0 1, hQ₃_row0.1]
    · exact hQ₆_02
    · rw [hQ₆_row0 3, hQ₃_row0.2.2]
    · rw [hQ₆_row1 0, hQ₅_10]
    · exact (hrc rfl).elim
    · exact hQ₆_12
    · rw [hQ₆_row1 3, hQ₅_row1.2]
    · exact hQ₆_20
    · exact hQ₆_21
    · exact (hrc rfl).elim
    · exact hQ₆_23
    · exact hQ₆_30
    · exact hQ₆_31
    · exact hQ₆_32
    · exact (hrc rfl).elim
  obtain ⟨f, hf⟩ := diagonal_orthogonal_eq_signElem Q₆ hoff
  have hQ₆_mem : Q₆ ∈ M := by
    rw [hf]
    exact hsgn (signElem f)
  have hQ₅_mem : Q₅ ∈ M := by
    rw [← givensOrthogonal_neg_mul_cancel 2 3 (by decide) φ₆ Q₅, ← hQ₆]
    exact M.mul_mem (hgiv 2 3 (by decide) (-φ₆)) hQ₆_mem
  have hQ₄_mem : Q₄ ∈ M := by
    rw [← givensOrthogonal_neg_mul_cancel 1 3 (by decide) φ₅ Q₄, ← hQ₅]
    exact M.mul_mem (hgiv 1 3 (by decide) (-φ₅)) hQ₅_mem
  have hQ₃_mem : Q₃ ∈ M := by
    rw [← givensOrthogonal_neg_mul_cancel 1 2 (by decide) φ₄ Q₃, ← hQ₄]
    exact M.mul_mem (hgiv 1 2 (by decide) (-φ₄)) hQ₄_mem
  have hQ₂_mem : Q₂ ∈ M := by
    rw [← givensOrthogonal_neg_mul_cancel 0 3 (by decide) φ₃ Q₂, ← hQ₃]
    exact M.mul_mem (hgiv 0 3 (by decide) (-φ₃)) hQ₃_mem
  have hQ₁_mem : Q₁ ∈ M := by
    rw [← givensOrthogonal_neg_mul_cancel 0 2 (by decide) φ₂ Q₁, ← hQ₂]
    exact M.mul_mem (hgiv 0 2 (by decide) (-φ₂)) hQ₂_mem
  rw [← givensOrthogonal_neg_mul_cancel 0 1 (by decide) φ₁ Q, ← hQ₁]
  exact M.mul_mem (hgiv 0 1 (by decide) (-φ₁)) hQ₁_mem

/-! ## Part 2. The 24-face hypercube boundary cell field (`P2`) -/

/-- Binary hypercube corner shift `x + ε` with `ε : Fin 4 → Bool` (`ε ν ∈ {0, 1}`). -/
def cubeShiftSite {N : Fin 4 → ℕ} (x : Site4D N) (ε : Fin 4 → Bool) : Site4D N :=
  fun ν ↦ x ν + if ε ν then 1 else 0

@[simp] lemma cubeShiftSite_apply {N : Fin 4 → ℕ} (x : Site4D N) (ε : Fin 4 → Bool) (ν : Fin 4) :
    cubeShiftSite x ε ν = x ν + if ε ν then 1 else 0 := rfl

lemma cubeShiftSite_add {N : Fin 4 → ℕ} (x v : Site4D N) (ε : Fin 4 → Bool) :
    cubeShiftSite (x + v) ε = cubeShiftSite x ε + v := by
  funext ν
  simp only [cubeShiftSite_apply, Pi.add_apply]
  ring

/-- The 24 boundary 2-faces of the unit hypercube `[0, 1]⁴`: six oriented coordinate planes
    `pq = (a < b)` paired with the four transverse binary shifts `ε` having `ε a = ε b = false`. -/
abbrev CubeFace4D : Type :=
  { p : (Fin 4 → Bool) × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } //
      p.1 p.2.1.1 = false ∧ p.1 p.2.1.2 = false }

lemma card_cubeFace4D : Fintype.card CubeFace4D = 24 := by decide

section CubeCellField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE 24-FACE HYPERCUBE BOUNDARY CELL FIELD (`plaqCubeCellField`):**
    Normalised average of `s(U_p) / s(1)` over all 24 boundary 2-faces of the unit hypercube
    `[x, x + 1]⁴`. -/
def plaqCubeCellField (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (∑ f : CubeFace4D, s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))) / (24 * s 1)

lemma abs_plaqCubeCellField_le (s : G → ℝ) (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    |plaqCubeCellField s x U| ≤ 1 := by
  unfold plaqCubeCellField
  have hpos : 0 < 24 * s 1 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  calc
    |∑ f : CubeFace4D, s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))|
      ≤ ∑ f : CubeFace4D, |s (plaquetteHolonomy4D U (cubeShiftSite x f.1.1, f.1.2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f : CubeFace4D, s 1 :=
        Finset.sum_le_sum fun f _ ↦ habs _
    _ = 24 * s 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_cubeFace4D]
        ring

lemma continuous_plaqCubeCellField {s : G → ℝ} (hs : Continuous s)
    {N : Fin 4 → ℕ} (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ plaqCubeCellField s x U) := by
  unfold plaqCubeCellField
  exact (continuous_finsetSum _ fun f _ ↦
    hs.comp (continuous_plaquetteHolonomy4D G _)).div_const _

lemma plaqCubeCellField_shift (s : G → ℝ) {N : Fin 4 → ℕ} (x v : Site4D N) (U : Link4D N → G) :
    plaqCubeCellField s (x + v) (shiftConfig v U) = plaqCubeCellField s x U := by
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [cubeShiftSite_add, plaquetteHolonomy4D_shiftConfig]

theorem plaqCubeCellField_gauge_inv {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {N : Fin 4 → ℕ} (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqCubeCellField C.wilsonPlaq x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      plaqCubeCellField C.wilsonPlaq x U := by
  have hfun : (fun e : Link4D N ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      gaugeTransform4D g U := by
    funext e
    simp only [gaugeTransform4D, shiftSite4D_eq_add_single]
  rw [hfun]
  unfold plaqCubeCellField
  simp only [plaquetteHolonomy4D_gaugeTransform, C.wilsonPlaq_conj]

private lemma siteNear4D_cubeShiftSite (N : Fin 4 → ℕ) (x : Site4D N) (ε : Fin 4 → Bool) :
    SiteNear4D N 1 x (cubeShiftSite x ε) := by
  refine ⟨fun ν ↦ if ε ν then 1 else 0, fun ν ↦ ?_, fun ν ↦ ?_⟩
  · by_cases h : ε ν = true <;> simp [h]
  · by_cases h : ε ν = true <;> simp [cubeShiftSite, h]

private lemma siteNear4D_shift_cubeShiftSite (N : Fin 4 → ℕ) (x : Site4D N)
    (ε : Fin 4 → Bool) {μ : Fin 4} (hε : ε μ = false) :
    SiteNear4D N 1 x (shiftSite4D (cubeShiftSite x ε) μ) := by
  refine ⟨fun ν ↦ if ν = μ then 1 else if ε ν then 1 else 0, fun ν ↦ ?_, fun ν ↦ ?_⟩
  · by_cases hν : ν = μ
    · subst hν; simp
    · simp only [hν, ↓reduceIte]
      by_cases h : ε ν = true <;> simp [h]
  · by_cases hν : ν = μ
    · subst hν
      simp [shiftSite4D, cubeShiftSite, hε]
    · simp only [shiftSite4D, Function.update_of_ne hν, hν, ↓reduceIte]
      by_cases h : ε ν = true <;> simp [cubeShiftSite, h]

theorem plaqCubeCellField_local (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N)
    (U V : Link4D N → G) (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V := by
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1
  rcases f with ⟨⟨ε, ⟨⟨a, b⟩, hab⟩⟩, ha, hb⟩
  simp only [plaquetteHolonomy4D]
  rw [h (cubeShiftSite x ε, a) (siteNear4D_cubeShiftSite N x ε),
    h (shiftSite4D (cubeShiftSite x ε) a, b) (siteNear4D_shift_cubeShiftSite N x ε ha),
    h (shiftSite4D (cubeShiftSite x ε) b, a) (siteNear4D_shift_cubeShiftSite N x ε hb),
    h (cubeShiftSite x ε, b) (siteNear4D_cubeShiftSite N x ε)]

/-- **THE 24-FACE HYPERCUBE CELL FIELD SATISFIES `LatticeFieldBlock` WITH `r_loc = 1`.** -/
theorem latticeFieldBlock_plaqCubeCell
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ) (ha : Tendsto a_lat atTop (𝓝 0)) :
    LatticeFieldBlock (G := G) N_lat a_lat
      (fun m x U ↦ plaqCubeCellField L.carrier.wilsonPlaq x U) (fun _ ↦ 1) := by
  refine ⟨fun m x g U ↦ plaqCubeCellField_gauge_inv L.carrier x g U,
    fun m x v U ↦ plaqCubeCellField_shift _ x v U, ?_,
    fun m x U V h ↦ plaqCubeCellField_local _ x U V h,
    fun m x ↦ continuous_plaqCubeCellField L.carrier.continuous_wilsonPlaq x⟩
  simpa using ha

/-- Reflection involution on `CubeFace4D` paired with `cellRefl0`. -/
def reflCubeFace0 (f : CubeFace4D) : CubeFace4D :=
  if h0 : f.1.2.1.1 = 0 then f
  else
    ⟨(Function.update f.1.1 0 (!f.1.1 0), f.1.2), by
      have hb0 : f.1.2.1.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) f.1.2.2)
      exact ⟨by simp [Function.update_of_ne h0, f.2.1],
        by simp [Function.update_of_ne hb0, f.2.2]⟩⟩

lemma reflCubeFace0_involutive : Function.Involutive reflCubeFace0 := by
  intro f
  unfold reflCubeFace0
  by_cases h0 : f.1.2.1.1 = 0
  · simp [h0]
  · simp only [h0, ↓reduceDIte]
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    funext ν
    by_cases hν : ν = 0
    · subst hν; simp
    · simp [hν]

def reflCubeFace0Equiv : CubeFace4D ≃ CubeFace4D where
  toFun := reflCubeFace0
  invFun := reflCubeFace0
  left_inv := reflCubeFace0_involutive
  right_inv := reflCubeFace0_involutive

lemma reflPlaq0_cubeShiftSite_cellRefl0 {N : Fin 4 → ℕ} (x : Site4D N) (f : CubeFace4D) :
    reflPlaq0 (cubeShiftSite (cellRefl0 x) f.1.1, f.1.2) =
      (cubeShiftSite x (reflCubeFace0 f).1.1, (reflCubeFace0 f).1.2) := by
  rw [reflPlaq0_apply]
  unfold reflCubeFace0
  by_cases h0 : f.1.2.1.1 = 0
  · simp only [h0, ↓reduceIte, ↓reduceDIte]
    congr 1
    have hε0 : f.1.1 0 = false := by
      have h := f.2.1
      rwa [h0] at h
    funext ν
    by_cases hν : ν = 0
    · subst hν
      simp only [Function.update_self, cubeShiftSite_apply, cellRefl0, hε0, Bool.false_eq_true,
        ↓reduceIte]
      ring
    · simp [Function.update_of_ne hν, cubeShiftSite_apply, cellRefl0, hν]
  · simp only [h0, ↓reduceIte, ↓reduceDIte]
    congr 1
    funext ν
    by_cases hν : ν = 0
    · subst hν
      by_cases hb : f.1.1 0 = true <;>
        simp [reflSite0, Function.update_self, cubeShiftSite_apply, cellRefl0, hb] <;> ring
    · simp [reflSite0, Function.update_of_ne hν, cubeShiftSite_apply, cellRefl0, hν]

/-- **THE 24-FACE HYPERCUBE CELL FIELD READS THE CELL (`plaqCubeCellField_cellRefl0`).** -/
theorem plaqCubeCellField_cellRefl0 (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    plaqCubeCellField s (cellRefl0 x) U = plaqCubeCellField s x (reflLinkConfig0 U) := by
  unfold plaqCubeCellField
  congr 1
  have h1 : ∑ f : CubeFace4D,
      s (plaquetteHolonomy4D U (cubeShiftSite (cellRefl0 x) f.1.1, f.1.2)) =
      ∑ f : CubeFace4D,
        s (plaquetteHolonomy4D (reflLinkConfig0 U)
          (cubeShiftSite x (reflCubeFace0 f).1.1, (reflCubeFace0 f).1.2)) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← s_plaquetteHolonomy4D_reflPlaq0 s hs_conj hs_inv U
      (cubeShiftSite (cellRefl0 x) f.1.1, f.1.2), reflPlaq0_cubeShiftSite_cellRefl0]
  rw [h1]
  exact Equiv.sum_comp reflCubeFace0Equiv
    (fun g : CubeFace4D ↦ s (plaquetteHolonomy4D (reflLinkConfig0 U) (cubeShiftSite x g.1.1, g.1.2)))

/-! ## Part 3. Exact finite-rung 24-axis-permutation invariance (`P3`) -/

/-- Oriented coordinate-plane action of `σ : Equiv.Perm (Fin 4)`. -/
def permPlane (σ : Equiv.Perm (Fin 4))
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
  if h : σ pq.1.1 < σ pq.1.2 then ⟨(σ pq.1.1, σ pq.1.2), h⟩
  else ⟨(σ pq.1.2, σ pq.1.1), lt_of_le_of_ne (not_lt.mp h)
    (fun heq ↦ (ne_of_lt pq.2) (σ.injective heq.symm))⟩

lemma permPlane_inv_left (σ : Equiv.Perm (Fin 4))
    (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    permPlane σ.symm (permPlane σ pq) = pq := by
  rcases pq with ⟨⟨a, b⟩, hab⟩
  unfold permPlane
  by_cases h : σ a < σ b
  · simp [h, hab]
  · have hba : ¬ b < a := not_lt.mpr (le_of_lt hab)
    simp [h, hba]

/-- Induced permutation of the 24 hypercube boundary faces. -/
def permCubeFace (σ : Equiv.Perm (Fin 4)) (f : CubeFace4D) : CubeFace4D :=
  ⟨(fun ν ↦ f.1.1 (σ.symm ν), permPlane σ f.1.2), by
    rcases f with ⟨⟨ε, ⟨⟨a, b⟩, hab⟩⟩, ha, hb⟩
    dsimp only at ha hb ⊢
    unfold permPlane
    by_cases h : σ a < σ b
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      exact ⟨ha, hb⟩
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      exact ⟨hb, ha⟩⟩

def permCubeFaceEquiv (σ : Equiv.Perm (Fin 4)) : CubeFace4D ≃ CubeFace4D where
  toFun := permCubeFace σ
  invFun := permCubeFace σ.symm
  left_inv f := by
    apply Subtype.ext
    refine Prod.ext ?_ (permPlane_inv_left σ f.1.2)
    funext ν
    simp [permCubeFace]
  right_inv f := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext ν
      simp [permCubeFace]
    · dsimp only [permCubeFace]
      exact permPlane_inv_left σ.symm f.1.2

lemma s_plaquetteHolonomy4D_actConfIso_ofPerm
    {L : ℕ} (σ : Equiv.Perm (Fin 4)) (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (w : Site4D (cube4 L)) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
    (U : Link4D (cube4 L) → G) :
    s (plaquetteHolonomy4D (actConfIso G (ofPerm σ) U)
        (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) w, pq)) =
      s (plaquetteHolonomy4D U (w, permPlane σ pq)) := by
  unfold cube4 at w U ⊢
  let hσ := isoCompat L (ofPerm σ)
  rcases pq with ⟨⟨a, b⟩, hab⟩
  set y : Site4D (fun _ ↦ L) := actSite (ofPerm σ) hσ w
  have hpull_shift : ∀ c : Fin 4,
      actSite (ofPerm σ)⁻¹ (invCompat hσ) (shiftSite4D y c) =
        shiftSite4D w (σ c) := fun c ↦ by
    have hfw : actSite (ofPerm σ) hσ (shiftSite4D w (σ c)) = shiftSite4D y c := by
      have hupd := actSite_update_add (ofPerm σ) hσ w c 1
      have hz1 : zmodCast (hσ c) (1 : ZMod L) = 1 := rfl
      rw [hz1] at hupd
      simp only [ofPerm_perm, ofPerm_neg_apply, Bool.false_eq_true, ↓reduceIte] at hupd
      exact hupd
    rw [← hfw, actSite_inv_left (ofPerm σ) hσ]
  have hlink : ∀ (z : Site4D (fun _ ↦ L)) (c : Fin 4),
      actConfIso G (ofPerm σ) U (z, c) =
        U (actSite (ofPerm σ)⁻¹ (invCompat hσ) z, σ c) := fun z c ↦ by
    simp [actConfIso, actConf, pullLink]
  have hwy : actSite (ofPerm σ)⁻¹ (invCompat hσ) y = w :=
    actSite_inv_left (ofPerm σ) hσ w
  unfold permPlane plaquetteHolonomy4D
  by_cases hlt : σ a < σ b
  · simp only [hlt, ↓reduceDIte, hlink, hpull_shift, hwy]
  · simp only [hlt, ↓reduceDIte, hlink, hpull_shift, hwy]
    have hinv_hol : U (w, σ a) * U (shiftSite4D w (σ a), σ b) *
          (U (shiftSite4D w (σ b), σ a))⁻¹ * (U (w, σ b))⁻¹ =
        (U (w, σ b) * U (shiftSite4D w (σ b), σ a) *
          (U (shiftSite4D w (σ a), σ b))⁻¹ * (U (w, σ a))⁻¹)⁻¹ := by
      group
    rw [hinv_hol, hs_inv]

/-- **EXACT 24-AXIS-PERMUTATION INVARIANCE OF `plaqCubeCellField` ON `cube4 L` (`plaqCubeCellField_ofPerm`).** -/
theorem plaqCubeCellField_ofPerm {L : ℕ} (σ : Equiv.Perm (Fin 4))
    (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqCubeCellField s (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x)
        (actConfIso G (ofPerm σ) U) =
      plaqCubeCellField s x U := by
  unfold plaqCubeCellField
  congr 1
  have h1 : ∑ f : CubeFace4D,
      s (plaquetteHolonomy4D (actConfIso G (ofPerm σ) U)
        (cubeShiftSite (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) f.1.1, f.1.2)) =
      ∑ f : CubeFace4D,
        s (plaquetteHolonomy4D U
          (cubeShiftSite x (permCubeFace σ f).1.1, (permCubeFace σ f).1.2)) := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hshift : cubeShiftSite (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) f.1.1 =
        actSite (ofPerm σ) (isoCompat L (ofPerm σ)) (cubeShiftSite x (permCubeFace σ f).1.1) := by
      funext μ
      change x (σ μ) + (if f.1.1 μ then 1 else 0) =
        x (σ μ) + (if f.1.1 (σ.symm (σ μ)) then 1 else 0)
      rw [Equiv.symm_apply_apply]
    rw [hshift, s_plaquetteHolonomy4D_actConfIso_ofPerm σ s hs_inv _ _ U]
    rfl
  rw [h1]
  exact Equiv.sum_comp (permCubeFaceEquiv σ)
    (fun g : CubeFace4D ↦ s (plaquetteHolonomy4D U (cubeShiftSite x g.1.1, g.1.2)))

/-- **AFFINE RENORMALISATION PRESERVES 24-AXIS-PERMUTATION INVARIANCE (`aff_ofPerm_invariant`).** -/
theorem aff_ofPerm_invariant {L : ℕ} (σ : Equiv.Perm (Fin 4)) (c d : ℝ)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) (actConfIso G (ofPerm σ) U) = φ x U)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    aff c d φ (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) (actConfIso G (ofPerm σ) U) =
      aff c d φ x U := by
  unfold aff
  rw [hφ]

/-- **`selfNorm` PRESERVES 24-AXIS-PERMUTATION INVARIANCE.** -/
theorem selfNorm_ofPerm_invariant {L : ℕ} [NeZero L] (σ : Equiv.Perm (Fin 4))
    (s : G → ℝ) (β a : ℝ)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) (actConfIso G (ofPerm σ) U) = φ x U)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    selfNorm s β (cube4 L) a φ R hR t₀ ht₀ f hf_bdd hf_pos
        (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) (actConfIso G (ofPerm σ) U) =
      selfNorm s β (cube4 L) a φ R hR t₀ ht₀ f hf_bdd hf_pos x U :=
  aff_ofPerm_invariant σ _ _ φ hφ x U

private lemma idxSite_cellIdx_o4EquivN_ofPerm {L : ℕ} (σ : Equiv.Perm (Fin 4))
    (a : ℝ) (n : ℕ) (x : SpacetimeN n) (i : Fin n) :
    idxSite (cube4 L) (cellIdx a n (o4EquivN n (toOrthogonal (ofPerm σ)) x) i) =
      actSite (ofPerm σ) (isoCompat L (ofPerm σ)) (idxSite (cube4 L) (cellIdx a n x i)) := by
  funext μ
  have ho4 : o4EquivN n (toOrthogonal (ofPerm σ)) x i μ = x i (σ μ) := by
    change (o4Equiv4 (toOrthogonal (ofPerm σ)) (x i)) μ = x i (σ μ)
    change (toOrthogonal (ofPerm σ)).1.mulVec (x i) μ = x i (σ μ)
    rw [toOrthogonal_mulVec, ofPerm_smul]
  change ((⌊o4EquivN n (toOrthogonal (ofPerm σ)) x i μ / a⌋ : ℤ) : ZMod L) =
    ((⌊x i (σ μ) / a⌋ : ℤ) : ZMod L)
  rw [ho4]

lemma siteCorr_ofPerm_eq {L : ℕ} [NeZero L] (σ : Equiv.Perm (Fin 4))
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β a : ℝ) (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) (actConfIso G (ofPerm σ) U) = φ x U)
    (n : ℕ) (x : SpacetimeN n) :
    siteCorr s β (cube4 L) a φ n (o4EquivN n (toOrthogonal (ofPerm σ)) x) =
      siteCorr s β (cube4 L) a φ n x := by
  have hidx := fun i : Fin n ↦ idxSite_cellIdx_o4EquivN_ofPerm (L := L) σ a n x i
  unfold siteCorr siteCorrSites
  simp only [hidx]
  unfold cube4 at φ hφ ⊢
  rw [← ymExpect4D_actConfIso (G := G) (L := L) (ofPerm σ) hs_conj hs_inv β
    (fun U ↦ ∏ i : Fin n,
      φ (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) (idxSite (fun _ ↦ L) (cellIdx a n x i))) U)]
  congr 1
  funext U
  exact Finset.prod_congr rfl fun i _ ↦ hφ _ U

/-- **EXACT FINITE-RUNG 24-AXIS-PERMUTATION INVARIANCE OF `latticeSchwinger` (`latticeSchwinger_ofPerm_eq`).**
    On any isotropic 4-torus `cube4 L`, every site field invariant under `(actSite (ofPerm σ), actConfIso (ofPerm σ))`
    (in particular `plaqCubeCellField` and every scalar affine image `aff c d` / `selfNorm`)
    has `latticeSchwinger` identically invariant under `SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)`
    at every order `n` and every spacing `a`. -/
theorem latticeSchwinger_ofPerm_eq {L : ℕ} [NeZero L] (σ : Equiv.Perm (Fin 4))
    {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β a : ℝ) (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (actSite (ofPerm σ) (isoCompat L (ofPerm σ)) x) (actConfIso G (ofPerm σ) U) = φ x U)
    (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β (cube4 L) a φ n (schwartzO4N n (toOrthogonal (ofPerm σ)) F) =
      latticeSchwinger s β (cube4 L) a φ n F := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  set Q := toOrthogonal (ofPerm σ)
  have hpoint : ∀ x : SpacetimeN n,
      schwartzO4N n Q F x * ((siteCorr s β (cube4 L) a φ n x : ℝ) : ℂ) =
        F (o4EquivN n Q x) * ((siteCorr s β (cube4 L) a φ n (o4EquivN n Q x) : ℝ) : ℂ) := by
    intro x
    rw [siteCorr_ofPerm_eq σ hs_conj hs_inv β a φ hφ n x]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  exact MeasurePreserving.integral_comp'
    (f := (o4EquivN n Q).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_o4EquivN n Q)
    (fun y : SpacetimeN n ↦ F y * ((siteCorr s β (cube4 L) a φ n y : ℝ) : ℂ))

end CubeCellField

/-! ## Part 4. Off-diagonal `O(4)` continuity (`P4`) -/

private lemma o4EquivN_mul (n : ℕ) (Q₁ Q₂ : Matrix.orthogonalGroup (Fin 4) ℝ)
    (x : SpacetimeN n) :
    o4EquivN n (Q₁ * Q₂) x = o4EquivN n Q₁ (o4EquivN n Q₂ x) := by
  funext i μ
  change ((Q₁.1 * Q₂.1).mulVec (x i)) μ = (Q₁.1.mulVec (Q₂.1.mulVec (x i))) μ
  rw [Matrix.mulVec_mulVec]

lemma offDiagO4N_mul (n : ℕ) (Q₁ Q₂ : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : OffDiagSchwartzSubmodule n) :
    offDiagO4N n (Q₁ * Q₂) F = offDiagO4N n Q₂ (offDiagO4N n Q₁ F) := by
  ext x
  exact congrArg F.1 (o4EquivN_mul n Q₁ Q₂ x)

lemma offDiagO4N_one (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    offDiagO4N n 1 F = F := by
  ext x
  have h1 : o4EquivN n 1 x = x := by
    funext i μ
    change ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec (x i)) μ = x i μ
    rw [Matrix.one_mulVec]
  exact congrArg F.1 h1

private lemma mem_closedBall_of_o4_support {n : ℕ} {R : ℝ} (hR : 0 < R)
    {F : SchwartzMap (SpacetimeN n) ℂ}
    (hbdd : ∀ x : SpacetimeN n, F x ≠ 0 → ∀ i : Fin n, euclidNormSq4 (x i) ≤ R ^ 2)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN n}
    (hne : F (o4EquivN n Q x) ≠ 0) :
    x ∈ Metric.closedBall (0 : SpacetimeN n) R := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
  intro i
  rw [pi_norm_le_iff_of_nonneg hR.le]
  intro μ
  rw [Real.norm_eq_abs]
  have hi : euclidNormSq4 (x i) ≤ R ^ 2 := by
    rw [← euclidNormSq4_o4Equiv4 Q (x i)]
    exact hbdd (o4EquivN n Q x) hne i
  have hμ : (x i μ) ^ 2 ≤ R ^ 2 := by
    rw [euclidNormSq4_eq] at hi
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
      nlinarith [sq_nonneg (x i 0), sq_nonneg (x i 1), sq_nonneg (x i 2), sq_nonneg (x i 3)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hμ hR.le)

private lemma coord_abs_le_of_mem_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {x : SpacetimeN n} (hx : x ∈ Metric.closedBall (0 : SpacetimeN n) R)
    (i : Fin n) (ν : Fin 4) : |x i ν| ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR] at hx
  have hi := (pi_norm_le_iff_of_nonneg hR).mp (hx i) ν
  rwa [Real.norm_eq_abs] at hi

private lemma o4EquivN_mem_closedBall_two_mul {n : ℕ} {R : ℝ} (hR : 0 < R)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN n}
    (hx : x ∈ Metric.closedBall (0 : SpacetimeN n) R) :
    o4EquivN n Q x ∈ Metric.closedBall (0 : SpacetimeN n) (2 * R) := by
  have h2R : (0 : ℝ) ≤ 2 * R := by positivity
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg h2R]
  intro i
  rw [pi_norm_le_iff_of_nonneg h2R]
  intro μ
  rw [Real.norm_eq_abs]
  have hsq : ∀ ν : Fin 4, (x i ν) ^ 2 ≤ R ^ 2 := fun ν ↦ by
    have ha := coord_abs_le_of_mem_closedBall hR.le hx i ν
    have hRR : |x i ν| ≤ |R| := by rwa [abs_of_pos hR]
    exact sq_le_sq.mpr hRR
  have hnorm_xi : euclidNormSq4 (x i) ≤ (2 * R) ^ 2 := by
    rw [euclidNormSq4_eq]
    nlinarith [hsq 0, hsq 1, hsq 2, hsq 3]
  have hnorm_Qx : euclidNormSq4 (o4EquivN n Q x i) ≤ (2 * R) ^ 2 := by
    change euclidNormSq4 (o4Equiv4 Q (x i)) ≤ (2 * R) ^ 2
    rw [euclidNormSq4_o4Equiv4]
    exact hnorm_xi
  have hμ : (o4EquivN n Q x i μ) ^ 2 ≤ (2 * R) ^ 2 := by
    rw [euclidNormSq4_eq] at hnorm_Qx
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
      nlinarith [sq_nonneg (o4EquivN n Q x i 0), sq_nonneg (o4EquivN n Q x i 1),
        sq_nonneg (o4EquivN n Q x i 2), sq_nonneg (o4EquivN n Q x i 3)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hμ h2R)

private lemma dist_o4EquivN_le_of_entry_sub_le {n : ℕ} {R η : ℝ} (hR : 0 < R) (hη : 0 < η)
    {Q Q₀ : Matrix.orthogonalGroup (Fin 4) ℝ}
    (hQ : ∀ μ ν : Fin 4, |Q.1 μ ν - Q₀.1 μ ν| ≤ η / (8 * R))
    {x : SpacetimeN n} (hx : x ∈ Metric.closedBall (0 : SpacetimeN n) R) :
    dist (o4EquivN n Q x) (o4EquivN n Q₀ x) ≤ η / 2 := by
  have hη2 : (0 : ℝ) ≤ η / 2 := by positivity
  rw [dist_pi_le_iff hη2]
  intro i
  rw [dist_pi_le_iff hη2]
  intro μ
  rw [Real.dist_eq]
  change |(∑ ν : Fin 4, Q.1 μ ν * x i ν) - (∑ ν : Fin 4, Q₀.1 μ ν * x i ν)| ≤ η / 2
  have hsum_eq : (∑ ν : Fin 4, Q.1 μ ν * x i ν) - (∑ ν : Fin 4, Q₀.1 μ ν * x i ν) =
      ∑ ν : Fin 4, (Q.1 μ ν - Q₀.1 μ ν) * x i ν := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ν _ ↦ (sub_mul _ _ _).symm
  rw [hsum_eq]
  have hterm : ∀ ν : Fin 4, |(Q.1 μ ν - Q₀.1 μ ν) * x i ν| ≤ (η / (8 * R)) * R := fun ν ↦ by
    rw [abs_mul]
    exact mul_le_mul (hQ μ ν) (coord_abs_le_of_mem_closedBall hR.le hx i ν)
      (abs_nonneg _) (by positivity)
  calc
    |∑ ν : Fin 4, (Q.1 μ ν - Q₀.1 μ ν) * x i ν|
      ≤ ∑ ν : Fin 4, |(Q.1 μ ν - Q₀.1 μ ν) * x i ν| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ν : Fin 4, (η / (8 * R)) * R := Finset.sum_le_sum fun ν _ ↦ hterm ν
    _ = η / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        field_simp [hR.ne']
        ring

/-- **OFF-DIAGONAL `O(4)` CONTINUITY (`continuous_offDiagO4_eval`):**
    For any `S : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` satisfying off-diagonal shell `L¹` bounds,
    the orbit map `Q ↦ S (offDiagO4N n Q F)` is continuous on `Matrix.orthogonalGroup (Fin 4) ℝ`. -/
theorem continuous_offDiagO4_eval (n : ℕ)
    (S : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hL1 : ∀ {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ G : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, G.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S G‖ ≤ B * ∫ x : SpacetimeN n, ‖G.1 x‖)
    (F : OffDiagSchwartzSubmodule n) :
    Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ S (offDiagO4N n Q F)) := by
  rw [continuous_iff_continuousAt]
  intro Q₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, R, hδ, hR, hF⟩ := F.2
  have hbdd : ∀ x : SpacetimeN n, F.1 x ≠ 0 → ∀ i : Fin n, euclidNormSq4 (x i) ≤ R ^ 2 :=
    fun x hx ↦ (hF x hx).1
  have hshell_F : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ :=
    fun x hx ↦ mem_offDiagShell4D_of_sep ⟨hδ, hR, hF⟩ hx
  obtain ⟨B, hB0, hB⟩ := hL1 hδ
  have hshell_pull : ∀ (R₀ : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n),
      o4EquivN n R₀ x ∈ offDiagShell4D n δ → x ∈ offDiagShell4D n δ := by
    intro R₀ x hx
    have hpull := offDiagShell4D_o4 n δ R₀⁻¹ hx
    have hinv : (fun i : Fin n ↦ o4Equiv4 R₀⁻¹ (o4EquivN n R₀ x i)) = x := by
      change o4EquivN n R₀⁻¹ (o4EquivN n R₀ x) = x
      rw [← o4EquivN_mul, inv_mul_cancel]
      funext i μ
      change ((1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec (x i)) μ = x i μ
      rw [Matrix.one_mulVec]
    rwa [hinv] at hpull
  have hdiff_le : ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ,
      ‖S (offDiagO4N n Q F) - S (offDiagO4N n Q₀ F)‖ ≤
        B * ∫ x : SpacetimeN n, ‖F.1 (o4EquivN n Q x) - F.1 (o4EquivN n Q₀ x)‖ := by
    intro Q
    rw [← map_sub]
    refine hB (offDiagO4N n Q F - offDiagO4N n Q₀ F) fun x hx ↦ ?_
    change F.1 (o4EquivN n Q x) - F.1 (o4EquivN n Q₀ x) ≠ 0 at hx
    by_cases hk : F.1 (o4EquivN n Q x) ≠ 0
    · exact hshell_pull Q x (hshell_F _ hk)
    · have hk0 : F.1 (o4EquivN n Q x) = 0 := Classical.not_not.mp hk
      rw [hk0, zero_sub, neg_ne_zero] at hx
      exact hshell_pull Q₀ x (hshell_F _ hx)
  let K : Set (SpacetimeN n) := Metric.closedBall 0 R
  let K₂ : Set (SpacetimeN n) := Metric.closedBall 0 (2 * R)
  let oneK : SpacetimeN n → ℝ := K.indicator (fun _ ↦ (1 : ℝ))
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hK_fin : volume K < ⊤ := (isCompact_closedBall (0 : SpacetimeN n) R).measure_lt_top
  have honeK_int : Integrable oneK volume :=
    (integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas
  have honeK_nn : 0 ≤ ∫ x : SpacetimeN n, oneK x :=
    integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  let C_scale : ℝ := (B + 1) * ((∫ x : SpacetimeN n, oneK x) + 1)
  have hC_pos : 0 < C_scale := by positivity
  let ε₁ : ℝ := ε / (2 * C_scale)
  have hε₁ : 0 < ε₁ := by positivity
  have huc : UniformContinuousOn F.1 K₂ :=
    (isCompact_closedBall (0 : SpacetimeN n) (2 * R)).uniformContinuousOn_of_continuous
      F.1.continuous.continuousOn
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁
  let δ_Q : ℝ := η / (8 * R)
  have hδ_Q : 0 < δ_Q := by positivity
  have hnhd : (⋂ μ : Fin 4, ⋂ ν : Fin 4,
      {Q : Matrix.orthogonalGroup (Fin 4) ℝ | |Q.1 μ ν - Q₀.1 μ ν| < δ_Q}) ∈ 𝓝 Q₀ := by
    refine Filter.iInter_mem.mpr fun μ ↦ Filter.iInter_mem.mpr fun ν ↦ ?_
    have h1 : Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦ Q.1 μ ν) :=
      (continuous_apply ν).comp ((continuous_apply μ).comp continuous_subtype_val)
    have hcont_entry : Continuous (fun Q : Matrix.orthogonalGroup (Fin 4) ℝ ↦
        |Q.1 μ ν - Q₀.1 μ ν|) :=
      (h1.sub continuous_const).abs
    exact (isOpen_lt hcont_entry continuous_const).mem_nhds (by simp [hδ_Q])
  refine Filter.mem_of_superset hnhd fun Q hQ ↦ ?_
  have hQ_le : ∀ μ ν : Fin 4, |Q.1 μ ν - Q₀.1 μ ν| ≤ η / (8 * R) := fun μ ν ↦
    le_of_lt ((Set.mem_iInter.mp (Set.mem_iInter.mp hQ μ) ν : |Q.1 μ ν - Q₀.1 μ ν| < δ_Q))
  have hpt_le : ∀ x : SpacetimeN n,
      ‖F.1 (o4EquivN n Q x) - F.1 (o4EquivN n Q₀ x)‖ ≤ ε₁ * oneK x := by
    intro x
    by_cases hxK : x ∈ K
    · simp only [oneK, Set.indicator_of_mem hxK, mul_one]
      have hd : dist (o4EquivN n Q x) (o4EquivN n Q₀ x) < η :=
        lt_of_le_of_lt (dist_o4EquivN_le_of_entry_sub_le hR hη hQ_le hxK) (by linarith)
      have hdist_F := hη_uc (o4EquivN n Q x) (o4EquivN_mem_closedBall_two_mul hR Q hxK)
        (o4EquivN n Q₀ x) (o4EquivN_mem_closedBall_two_mul hR Q₀ hxK) hd
      rw [dist_eq_norm] at hdist_F
      exact hdist_F.le
    · simp only [oneK, Set.indicator_of_notMem hxK, mul_zero]
      have hz1 : F.1 (o4EquivN n Q x) = 0 :=
        Classical.not_not.mp fun hne ↦ hxK (mem_closedBall_of_o4_support hR hbdd Q hne)
      have hz2 : F.1 (o4EquivN n Q₀ x) = 0 :=
        Classical.not_not.mp fun hne ↦ hxK (mem_closedBall_of_o4_support hR hbdd Q₀ hne)
      simp [hz1, hz2]
  have hint_diff : Integrable
      (fun x : SpacetimeN n ↦ ‖F.1 (o4EquivN n Q x) - F.1 (o4EquivN n Q₀ x)‖) volume :=
    ((schwartzO4N n Q F.1 - schwartzO4N n Q₀ F.1).integrable (μ := volume)).norm.congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hint_le : (∫ x : SpacetimeN n, ‖F.1 (o4EquivN n Q x) - F.1 (o4EquivN n Q₀ x)‖) ≤
      ε₁ * ∫ x : SpacetimeN n, oneK x := by
    rw [← integral_const_mul]
    exact integral_mono hint_diff (honeK_int.const_mul ε₁) hpt_le
  show dist (S (offDiagO4N n Q F)) (S (offDiagO4N n Q₀ F)) < ε
  rw [dist_eq_norm]
  have hB_int : B * (∫ x : SpacetimeN n, ‖F.1 (o4EquivN n Q x) - F.1 (o4EquivN n Q₀ x)‖) ≤
      B * (ε₁ * ∫ x : SpacetimeN n, oneK x) :=
    mul_le_mul_of_nonneg_left hint_le hB0
  have hBI_le : B * (∫ x : SpacetimeN n, oneK x) ≤ C_scale := by
    dsimp [C_scale]
    nlinarith [hB0, honeK_nn]
  have hC_prod : C_scale * ε₁ = ε / 2 := by
    dsimp [ε₁]
    field_simp [hC_pos.ne']
  nlinarith [hdiff_le Q, hB_int, hBI_le, hC_prod, hε₁, hε]

/-! ## Part 5. Full continuum `O(4)` restoration (`P5`) -/

/-- Single-order continuum `O(4)` restoration from shell `L¹` bounds, 24-axis-permutation invariance,
    and invariance under the single Pythagorean rotation `rot01Orthogonal (3 / 5) (4 / 5) _`. -/
theorem continuum_o4_single_order_of_perm_and_rot01 (n : ℕ)
    (S : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hL1 : ∀ {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ G : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, G.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S G‖ ≤ B * ∫ x : SpacetimeN n, ‖G.1 x‖)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (F : OffDiagSchwartzSubmodule n),
      S (offDiagO4N n (toOrthogonal (ofPerm σ)) F) = S F)
    (hrot35 : ∀ F : OffDiagSchwartzSubmodule n,
      S (offDiagO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) = S F)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n) :
    S (offDiagO4N n Q F) = S F := by
  let stab : Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ) :=
    { carrier := { R | ∀ G : OffDiagSchwartzSubmodule n, S (offDiagO4N n R G) = S G }
      one_mem' := fun G ↦ by rw [offDiagO4N_one]
      mul_mem' := fun {R₁ R₂} h₁ h₂ G ↦ by rw [offDiagO4N_mul, h₂, h₁] }
  have hclosed : IsClosed (stab : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
    have heq : (stab : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) =
        ⋂ G : OffDiagSchwartzSubmodule n,
          { R : Matrix.orthogonalGroup (Fin 4) ℝ | S (offDiagO4N n R G) = S G } := by
      ext R
      simp [stab]
    rw [heq]
    exact isClosed_iInter fun G ↦
      isClosed_eq (continuous_offDiagO4_eval n S hL1 G) continuous_const
  have htop : stab = ⊤ :=
    closedSubmonoid_perm_and_rot01_eq_top stab hclosed hperm hrot35
  have hQ : Q ∈ stab := by
    rw [htop]
    trivial
  exact hQ F

/-- **FULL ALL-ORDER CONTINUUM `O(4)` RESTORATION (`continuum_o4_of_perm_and_rot01`):**
    For any family `S : ∀ n, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` with off-diagonal shell `L¹`
    bounds, invariance under the 24 coordinate-axis permutations and under the single rotation
    `rot01Orthogonal (3 / 5) (4 / 5) _` implies full `O(4)` invariance at all orders `n`. -/
theorem continuum_o4_of_perm_and_rot01
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hL1 : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ G : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, G.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S n G‖ ≤ B * ∫ x : SpacetimeN n, ‖G.1 x‖)
    (hperm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin 4)) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n (toOrthogonal (ofPerm σ)) F) = S n F)
    (hrot35 : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) = S n F) :
    ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F :=
  fun n Q F ↦ continuum_o4_single_order_of_perm_and_rot01 n (S n) (hL1 n) (hperm n) (hrot35 n) Q F

/-- **LATTICE-TO-CONTINUUM `O(4)` RESTORATION (`continuum_o4_of_lattice_perm_and_asymptotic_rot01`):**
    If lattice Schwinger functionals on `cube4 (N_lat m)` converge along `ν` to `S` on
    `OffDiagSchwartzSubmodule`, satisfy shell `L¹` bounds in the limit, have exact finite-rung
    24-axis-permutation invariance (as holds identically for `plaqCubeCellField` and its `selfNorm`),
    and have vanishing defect under the single rotation `rot01Orthogonal (3 / 5) (4 / 5) _` along `ν`,
    then `S` satisfies full `O(4)` invariance `hSchwinger_o4`. -/
theorem continuum_o4_of_lattice_perm_and_asymptotic_rot01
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
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
        (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F)))
    (hL1 : ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧ ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S n F‖ ≤ B * ∫ x : SpacetimeN n, ‖F.1 x‖)
    (hrot35_lim : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦
        latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            (schwartzO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F.1) -
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n F.1)
        atTop (𝓝 0)) :
    ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
      S n (offDiagO4N n Q F) = S n F := by
  refine continuum_o4_of_perm_and_rot01 S hL1 ?_ ?_
  · intro n σ F
    refine tendsto_nhds_unique (hconv n (offDiagO4N n (toOrthogonal (ofPerm σ)) F))
      ((hconv n F).congr fun k ↦ ?_)
    exact (latticeSchwinger_ofPerm_eq σ hs_conj hs_inv (β_lat (ν k)) (a_lat (ν k))
      (φ_lat (ν k)) (hφ_perm (ν k) σ) n F.1).symm
  · intro n F
    have hdiff := (hconv n (offDiagO4N n (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F)).sub
      (hconv n F)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff (hrot35_lim n F))

/-! ## Part 6. Two-sided anisotropic taxicab control (`P6`) -/

private lemma taxicabKernel_integrable (F : SchwartzMap (SpacetimeN 2) ℂ) :
    Integrable (fun x : SpacetimeN 2 ↦
      F x * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ)) volume := by
  have hcont : Continuous (fun x : SpacetimeN 2 ↦
      ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp
        (Aperanton.OneRotationRadial.continuous_taxicab.comp
          ((continuous_apply 0).sub (continuous_apply 1))).neg)
  have hbdd : ∀ x : SpacetimeN 2,
      ‖((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ)‖ ≤ 1 := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hnn : 0 ≤ Aperanton.OneRotationRadial.taxicab (x 0 - x 1) :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  exact ((F.integrable (μ := volume)).bdd_mul hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hbdd)).congr
    (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

/-- The anisotropic off-diagonal 2-point `ℂ`-linear functional with kernel `exp(-‖x₀ - x₁‖₁)`. -/
def taxicabOffDiagTwoPoint : OffDiagSchwartzSubmodule 2 →ₗ[ℂ] ℂ where
  toFun := taxicabTwoPoint
  map_add' F G := by
    unfold taxicabTwoPoint
    have heq : (fun x : SpacetimeN 2 ↦
        (F + G).1 x * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ)) =
      fun x ↦
        F.1 x * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ) +
        G.1 x * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ) := by
      funext x
      change (F.1 x + G.1 x) * _ = _
      ring
    rw [heq]
    exact integral_add (taxicabKernel_integrable F.1) (taxicabKernel_integrable G.1)
  map_smul' c F := by
    unfold taxicabTwoPoint
    have heq : (fun x : SpacetimeN 2 ↦
        (c • F).1 x * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ)) =
      fun x ↦ c * (F.1 x * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ)) := by
      funext x
      change (c * F.1 x) * _ = _
      ring
    rw [heq, integral_const_mul, RingHom.id_apply, smul_eq_mul]

lemma norm_taxicabOffDiagTwoPoint_le (F : OffDiagSchwartzSubmodule 2) :
    ‖taxicabOffDiagTwoPoint F‖ ≤ 1 * ∫ x : SpacetimeN 2, ‖F.1 x‖ := by
  rw [one_mul]
  change ‖∫ x : SpacetimeN 2,
    F.1 x * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (F.1.integrable (μ := volume)).norm (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ Aperanton.OneRotationRadial.taxicab (x 0 - x 1) :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  exact mul_le_of_le_one_right (norm_nonneg _) hexp

/-- **POSITIVE SIDE OF CONTROL (`taxicabOffDiagTwoPoint_ofPerm_eq`):**
    `taxicabOffDiagTwoPoint` is invariant under all 24 coordinate-axis permutations
    `SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)`. -/
theorem taxicabOffDiagTwoPoint_ofPerm_eq (σ : Equiv.Perm (Fin 4))
    (F : OffDiagSchwartzSubmodule 2) :
    taxicabOffDiagTwoPoint (offDiagO4N 2 (toOrthogonal (ofPerm σ)) F) =
      taxicabOffDiagTwoPoint F := by
  change taxicabTwoPoint (offDiagO4N 2 (toOrthogonal (ofPerm σ)) F) = taxicabTwoPoint F
  unfold taxicabTwoPoint
  set Q := toOrthogonal (ofPerm σ)
  have hker : ∀ x : SpacetimeN 2,
      Aperanton.OneRotationRadial.taxicab (o4EquivN 2 Q x 0 - o4EquivN 2 Q x 1) =
        Aperanton.OneRotationRadial.taxicab (x 0 - x 1) := by
    intro x
    have hsub : o4EquivN 2 Q x 0 - o4EquivN 2 Q x 1 = (x 0 - x 1) ∘ ⇑σ := by
      funext μ
      change o4Equiv4 Q (x 0) μ - o4Equiv4 Q (x 1) μ = x 0 (σ μ) - x 1 (σ μ)
      change Q.1.mulVec (x 0) μ - Q.1.mulVec (x 1) μ = _
      rw [toOrthogonal_mulVec, toOrthogonal_mulVec, ofPerm_smul, ofPerm_smul]
    rw [hsub, Aperanton.OneRotationRadial.taxicab_perm]
  have hpoint : ∀ x : SpacetimeN 2,
      (offDiagO4N 2 Q F).1 x *
          ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ) =
        F.1 (o4EquivN 2 Q x) *
          ((Real.exp (-Aperanton.OneRotationRadial.taxicab
            (o4EquivN 2 Q x 0 - o4EquivN 2 Q x 1)) : ℝ) : ℂ) := by
    intro x
    rw [hker x]
    rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  exact MeasurePreserving.integral_comp'
    (f := (o4EquivN 2 Q).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_o4EquivN 2 Q)
    (fun y : SpacetimeN 2 ↦
      F.1 y * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (y 0 - y 1)) : ℝ) : ℂ))

/-- **NEGATIVE SIDE OF CONTROL (`taxicabOffDiagTwoPoint_not_o4`):**
    Despite satisfying shell `L¹` bounds (`B = 1`) and all 24 coordinate-axis permutation
    symmetries, `taxicabOffDiagTwoPoint` fails continuous `O(4)` invariance, and also fails
    invariance under the single Pythagorean rotation `rot01Orthogonal (3 / 5) (4 / 5) _`. -/
theorem taxicabOffDiagTwoPoint_not_o4 :
    (¬ ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 2),
        taxicabOffDiagTwoPoint (offDiagO4N 2 Q F) = taxicabOffDiagTwoPoint F) ∧
      (∃ F : OffDiagSchwartzSubmodule 2,
        taxicabOffDiagTwoPoint
          (offDiagO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) ≠
            taxicabOffDiagTwoPoint F) := by
  have hnot_all : ¬ ∀ (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule 2),
      taxicabOffDiagTwoPoint (offDiagO4N 2 Q F) = taxicabOffDiagTwoPoint F := by
    intro hall
    let θ₀ : ℝ := Real.arccos (3 / 5)
    have hc : Real.cos θ₀ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
    have hs : Real.sin θ₀ = 4 / 5 := by
      dsimp [θ₀]
      rw [Real.sin_arccos]
      have e : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
      rw [e, Real.sqrt_sq (by norm_num)]
    let R₃₅ : Matrix.orthogonalGroup (Fin 4) ℝ :=
      ⟨Aperanton.Peristrophe.rot01 θ₀, Aperanton.Peristrophe.rot01_mem θ₀⟩
    let p : Spacetime4 := ![5, 0, 0, 0]
    let q : Spacetime4 := ![0, 0, 0, 0]
    have hr : (0 : ℝ) < 1 / 10 := by norm_num
    let fp := cubeBump4D (1 / 10) hr p
    let fq := cubeBump4D (1 / 10) hr q
    have hR : (0 : ℝ) < 6 := by norm_num
    have hpair_bdd : ∀ k : Fin 2, ∀ v : Spacetime4,
        (![fp, fq] k) v ≠ 0 → euclidNormSq4 v ≤ 6 ^ 2 := by
      intro k v hv
      fin_cases k
      · have hc0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
        have hc1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 1)
        have hc2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 2)
        have hc3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 3)
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2 hc3
        rw [euclidNormSq4_eq]
        nlinarith
      · have hc0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
        have hc1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 1)
        have hc2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 2)
        have hc3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 3)
        simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2 hc3
        rw [euclidNormSq4_eq]
        nlinarith
    have hpair_sep : ∀ i j : Fin 2, i ≠ j → ∀ u v : Spacetime4,
        (![fp, fq] i) u ≠ 0 → (![fp, fq] j) v ≠ 0 → (4 : ℝ) ^ 2 ≤ euclidNormSq4 (u - v) := by
      intro i j hij u v hu hv
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · have hu0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hu 0)
        have hv0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
        simp only [p, q, Matrix.cons_val_zero] at hu0 hv0
        rw [euclidNormSq4_eq]
        simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
      · have hv0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
        have hu0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hu 0)
        simp only [p, q, Matrix.cons_val_zero] at hu0 hv0
        rw [euclidNormSq4_eq]
        simp only [Pi.sub_apply]
        nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
      · exact (hij rfl).elim
    let F : OffDiagSchwartzSubmodule 2 :=
      ⟨schwartzProdOfCpt 2 6 ![fp, fq] hR hpair_bdd,
        ⟨4, 6, schwartzProdOfCpt_isOffDiagWithSep 2 ![fp, fq] (by norm_num) hR hpair_bdd hpair_sep⟩⟩
    have ho4 := hall (star R₃₅) F
    have hre_eq := congrArg Complex.re ho4
    let w : SpacetimeN 2 → ℝ := fun x ↦ (fp (x 0)).re * (fq (x 1)).re
    have hF_eq : ∀ x : SpacetimeN 2, F.1 x = ((w x : ℝ) : ℂ) := by
      intro x
      change schwartzProdOfCpt 2 6 ![fp, fq] hR hpair_bdd x =
        (((fp (x 0)).re * (fq (x 1)).re : ℝ) : ℂ)
      rw [schwartzProdOfCpt_apply, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hp_eq : fp (x 0) = ((fp (x 0)).re : ℂ) :=
        Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 10) hr p (x 0))
      have hq_eq : fq (x 1) = ((fq (x 1)).re : ℂ) :=
        Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 10) hr q (x 1))
      rw [hp_eq, hq_eq]
      push_cast
      rfl
    let K : SpacetimeN 2 → ℝ := fun x ↦ Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1))
    have hK_bdd : ∀ x : SpacetimeN 2, |K x| ≤ 1 := by
      intro x
      dsimp [K]
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have hnn : 0 ≤ Aperanton.OneRotationRadial.taxicab (x 0 - x 1) :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      linarith
    have hK_cont : Continuous K :=
      Real.continuous_exp.comp
        (Aperanton.OneRotationRadial.continuous_taxicab.comp
          ((continuous_apply 0).sub (continuous_apply 1))).neg
    have hw_int : Integrable w volume := by
      have h := Complex.reCLM.integrable_comp (F.1.integrable (μ := volume))
      refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [hF_eq]
    have hwK_int : Integrable (fun y : SpacetimeN 2 ↦ w y * K y) volume :=
      (hw_int.bdd_mul hK_cont.aestronglyMeasurable (Filter.Eventually.of_forall hK_bdd)).congr
        (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    have hwKR_int : Integrable (fun y : SpacetimeN 2 ↦ w y * K (o4EquivN 2 R₃₅ y)) volume :=
      (hw_int.bdd_mul
        ((hK_cont.comp (o4EquivN 2 R₃₅).continuous).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ hK_bdd _)).congr
        (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
    have hrhs_re : (taxicabOffDiagTwoPoint F).re = ∫ y : SpacetimeN 2, w y * K y := by
      change (taxicabTwoPoint F).re = _
      unfold taxicabTwoPoint
      have hfun : (fun x : SpacetimeN 2 ↦ F.1 x * ((K x : ℝ) : ℂ)) =
          fun x ↦ ((w x * K x : ℝ) : ℂ) := by
        funext x
        rw [hF_eq]
        push_cast
        rfl
      change (∫ x : SpacetimeN 2, F.1 x * ((K x : ℝ) : ℂ)).re = _
      rw [hfun]
      have h := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hwK_int)
      simpa using h.symm
    have hlhs_re : (taxicabOffDiagTwoPoint (offDiagO4N 2 (star R₃₅) F)).re =
        ∫ y : SpacetimeN 2, w y * K (o4EquivN 2 R₃₅ y) := by
      change (taxicabTwoPoint (offDiagO4N 2 (star R₃₅) F)).re = _
      unfold taxicabTwoPoint offDiagO4N
      have hmp := Aperanton.Peristrophe.measurePreserving_o4EquivN 2 (star R₃₅)
      have hchg := MeasurePreserving.integral_comp'
        (f := (o4EquivN 2 (star R₃₅)).toHomeomorph.toMeasurableEquiv)
        hmp (fun x : SpacetimeN 2 ↦ ((w x * K (o4EquivN 2 R₃₅ x) : ℝ) : ℂ))
      have hpoint : ∀ x : SpacetimeN 2,
          schwartzO4N 2 (star R₃₅) F.1 x * ((K x : ℝ) : ℂ) =
            ((w (o4EquivN 2 (star R₃₅) x) *
              K (o4EquivN 2 R₃₅ (o4EquivN 2 (star R₃₅) x)) : ℝ) : ℂ) := by
        intro x
        rw [Aperanton.Peristrophe.o4EquivN_star_cancel]
        change F.1 (o4EquivN 2 (star R₃₅) x) * ((K x : ℝ) : ℂ) = _
        rw [hF_eq]
        push_cast
        rfl
      change (∫ x : SpacetimeN 2, schwartzO4N 2 (star R₃₅) F.1 x * ((K x : ℝ) : ℂ)).re = _
      have hint_eq : (∫ x : SpacetimeN 2, schwartzO4N 2 (star R₃₅) F.1 x * ((K x : ℝ) : ℂ)) =
          ∫ y : SpacetimeN 2, ((w y * K (o4EquivN 2 R₃₅ y) : ℝ) : ℂ) := by
        rw [← hchg]
        exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
      rw [hint_eq]
      have h := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hwKR_int)
      simpa using h.symm
    rw [hlhs_re, hrhs_re] at hre_eq
    have hw_nonneg : ∀ y : SpacetimeN 2, 0 ≤ w y := fun y ↦
      mul_nonneg (cubeBump4D_re_nonneg (1 / 10) hr p (y 0))
        (cubeBump4D_re_nonneg (1 / 10) hr q (y 1))
    have hw_pos : 0 < ∫ y : SpacetimeN 2, w y := by
      refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := ![p, q])
        ((Complex.continuous_re.comp fp.continuous).comp (continuous_apply 0) |>.mul
          ((Complex.continuous_re.comp fq.continuous).comp (continuous_apply 1)))
        hw_int hw_nonneg ?_
      exact (mul_pos (cubeBump4D_re_center_pos (1 / 10) hr p)
        (cubeBump4D_re_center_pos (1 / 10) hr q)).ne'
    have hupper : ∀ y : SpacetimeN 2,
        w y * K (o4EquivN 2 R₃₅ y) ≤ Real.exp (-32 / 5) * w y := by
      intro y
      by_cases hwy : w y = 0
      · rw [hwy, zero_mul, mul_zero]
      · have hfp : fp (y 0) ≠ 0 := fun h0 ↦ hwy (by simp [w, h0])
        have hfq : fq (y 1) ≠ 0 := fun h0 ↦ hwy (by simp [w, h0])
        have hp0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 0)
        have hp1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 1)
        have hq0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 0)
        have hq1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 1)
        simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1 hq0 hq1
        let d := o4EquivN 2 R₃₅ y 0 - o4EquivN 2 R₃₅ y 1
        have hd0 : d 0 = 3 / 5 * (y 0 0 - y 1 0) - 4 / 5 * (y 0 1 - y 1 1) := by
          change (o4Equiv4 R₃₅ (y 0) 0 - o4Equiv4 R₃₅ (y 1) 0) = _
          simp [o4Equiv4, R₃₅, Aperanton.Peristrophe.rot01, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four, hc, hs]
          ring
        have hd1 : d 1 = 4 / 5 * (y 0 0 - y 1 0) + 3 / 5 * (y 0 1 - y 1 1) := by
          change (o4Equiv4 R₃₅ (y 0) 1 - o4Equiv4 R₃₅ (y 1) 1) = _
          simp [o4Equiv4, R₃₅, Aperanton.Peristrophe.rot01, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four, hc, hs]
          ring
        have htax_ge : 32 / 5 ≤ Aperanton.OneRotationRadial.taxicab d := by
          unfold Aperanton.OneRotationRadial.taxicab
          rw [Fin.sum_univ_four]
          have hab0 : 68 / 25 ≤ |d 0| := by rw [abs_of_pos (by linarith)]; linarith
          have hab1 : 93 / 25 ≤ |d 1| := by rw [abs_of_pos (by linarith)]; linarith
          linarith [abs_nonneg (d 2), abs_nonneg (d 3)]
        have hexp_le : K (o4EquivN 2 R₃₅ y) ≤ Real.exp (-32 / 5) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [mul_comm (Real.exp (-32 / 5))]
        exact mul_le_mul_of_nonneg_left hexp_le (hw_nonneg y)
    have hlower : ∀ y : SpacetimeN 2,
        Real.exp (-29 / 5) * w y ≤ w y * K y := by
      intro y
      by_cases hwy : w y = 0
      · rw [hwy, zero_mul, mul_zero]
      · have hfp : fp (y 0) ≠ 0 := fun h0 ↦ hwy (by simp [w, h0])
        have hfq : fq (y 1) ≠ 0 := fun h0 ↦ hwy (by simp [w, h0])
        have hp0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 0)
        have hp1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 1)
        have hp2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 2)
        have hp3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 3)
        have hq0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 0)
        have hq1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 1)
        have hq2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 2)
        have hq3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 3)
        simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          at hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3
        have htax_le : Aperanton.OneRotationRadial.taxicab (y 0 - y 1) ≤ 29 / 5 := by
          unfold Aperanton.OneRotationRadial.taxicab
          rw [Fin.sum_univ_four]
          simp only [Pi.sub_apply]
          have b0 : |y 0 0 - y 1 0| ≤ 26 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
          have b1 : |y 0 1 - y 1 1| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
          have b2 : |y 0 2 - y 1 2| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
          have b3 : |y 0 3 - y 1 3| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        have hexp_ge : Real.exp (-29 / 5) ≤ K y :=
          Real.exp_le_exp.mpr (by linarith)
        rw [mul_comm (w y)]
        exact mul_le_mul_of_nonneg_right hexp_ge (hw_nonneg y)
    have hint_up : (∫ y : SpacetimeN 2, w y * K (o4EquivN 2 R₃₅ y)) ≤
        Real.exp (-32 / 5) * ∫ y : SpacetimeN 2, w y := by
      rw [← integral_const_mul]
      exact integral_mono hwKR_int (hw_int.const_mul _) hupper
    have hint_lo : Real.exp (-29 / 5) * (∫ y : SpacetimeN 2, w y) ≤
        ∫ y : SpacetimeN 2, w y * K y := by
      rw [← integral_const_mul]
      exact integral_mono (hw_int.const_mul _) hwK_int hlower
    have hexp_lt : Real.exp (-32 / 5) < Real.exp (-29 / 5) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hstrict : Real.exp (-32 / 5) * (∫ y : SpacetimeN 2, w y) <
        Real.exp (-29 / 5) * (∫ y : SpacetimeN 2, w y) :=
      mul_lt_mul_of_pos_right hexp_lt hw_pos
    linarith
  refine ⟨hnot_all, ?_⟩
  by_contra hno
  have hall_rot : ∀ F : OffDiagSchwartzSubmodule 2,
      taxicabOffDiagTwoPoint
        (offDiagO4N 2 (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F) =
          taxicabOffDiagTwoPoint F :=
    fun F ↦ Classical.not_not.mp fun hne ↦ hno ⟨F, hne⟩
  exact hnot_all fun Q F ↦
    continuum_o4_single_order_of_perm_and_rot01 2 taxicabOffDiagTwoPoint
      (fun {_} _ ↦ ⟨1, zero_le_one, fun G _ ↦ norm_taxicabOffDiagTwoPoint_le G⟩)
      taxicabOffDiagTwoPoint_ofPerm_eq hall_rot Q F

end

end Aperanton.ContinuumO4Restoration4D
