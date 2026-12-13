/-
  Aperanton/OneRotationRadial.lean -- THE ONE ROTATION, IN ITS RADIAL FORM: A CONTINUOUS
  FUNCTION ON `ℝ⁴` THAT IS INVARIANT UNDER THE PERMUTATIONS OF THE AXES AND UNDER THE ONE ROTATION
  WITH COSINE `3/5` AND SINE `4/5` IN THE PLANE OF THE AXES `0`, `1` IS A FUNCTION OF THE NORM.

  Lane B4 of 2026-11-15 was stopped by the model's safeguards before it landed anything.  This
  module is the main desk's, by hand, for the first statement of that lane's list and for the
  special case of its third statement that concerns a function of ONE point.

  What is proved (kernel, no hypothesis beyond those in the statements):
   1. `ab`, `ab_mod`, `cos_sin_nat_mul`, `sin_nat_mul_ne_zero`: `(3 + 4i)^n = a_n + b_n i` with
      `a_n ≡ 3`, `b_n ≡ 4 (mod 5)` for `n ≥ 1`; so for an angle `θ` with `cos θ = 3/5` and
      `sin θ = 4/5`, `sin (n θ) = b_n / 5^n ≠ 0` for every `n ≥ 1`: the rotation has INFINITE
      ORDER.
   2. `dense_angles`: the reals `φ` whose class modulo `2π` is an integer multiple of the class
      of `θ` are dense in `ℝ` (Mathlib's `AddCircle.denseRange_zsmul_iff`).
   3. `inv_rot01`: a continuous `f` that is invariant under that one rotation is invariant under
      EVERY rotation of the plane of the axes `0`, `1`.
   4. `radial_of_perm_of_one_rotation`: if `f` is also invariant under the permutations of the
      axes, then `f x = f y` whenever `x` and `y` have the same sum of squares.  No reflection
      of an axis is asked.
   5. THE CONTROL.  `taxicab_perm`, `taxicab_not_radial`: the function
      `|x₀| + |x₁| + |x₂| + |x₃|` is continuous and invariant under every permutation of the
      axes, and it is not a function of the norm.  The lattice's permutations alone do not
      give the rotations.

  What is NOT proved.  The matrix form of lane B4's second statement (a closed multiplicative
  set of matrices that contains the permutation matrices and this rotation contains the
  orthogonal group); the statement for functions of several points and for tempered
  distributions; and, above all, that ANY limit of Wilson expectations is invariant under this
  one rotation.  Nothing here is about a lattice or a measure.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SignedPermGroup4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology

namespace Aperanton.OneRotationRadial

noncomputable section

/-! ## Part 1. The rotation has infinite order -/

/-- The integers `(a_n, b_n)` with `(3 + 4i)^n = a_n + b_n i`. -/
def ab : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (ab n).1 - 4 * (ab n).2, 4 * (ab n).1 + 3 * (ab n).2)

lemma ab_succ (n : ℕ) :
    ab (n + 1) = (3 * (ab n).1 - 4 * (ab n).2, 4 * (ab n).1 + 3 * (ab n).2) := rfl

/-- `(3 + 4i)^n ≡ 3 + 4i (mod 5)` for `n ≥ 1`. -/
lemma ab_mod (n : ℕ) : (ab (n + 1)).1 % 5 = 3 ∧ (ab (n + 1)).2 % 5 = 4 := by
  induction n with
  | zero =>
    constructor <;> simp [ab]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [ab_succ (n + 1)]
    constructor
    · show (3 * (ab (n + 1)).1 - 4 * (ab (n + 1)).2) % 5 = 3
      omega
    · show (4 * (ab (n + 1)).1 + 3 * (ab (n + 1)).2) % 5 = 4
      omega

lemma cos_sin_nat_mul {θ : ℝ} (hc : Real.cos θ = 3 / 5) (hs : Real.sin θ = 4 / 5) (n : ℕ) :
    Real.cos ((n : ℝ) * θ) = ((ab n).1 : ℝ) / 5 ^ n ∧
      Real.sin ((n : ℝ) * θ) = ((ab n).2 : ℝ) / 5 ^ n := by
  induction n with
  | zero => simp [ab]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by
      push_cast
      ring
    rw [e, Real.cos_add, Real.sin_add, h1, h2, hc, hs, ab_succ]
    constructor
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring

/-- **THE ROTATION HAS INFINITE ORDER**: `sin (n θ) ≠ 0` for every `n ≥ 1`. -/
theorem sin_nat_mul_ne_zero {θ : ℝ} (hc : Real.cos θ = 3 / 5) (hs : Real.sin θ = 4 / 5) {n : ℕ}
    (hn : 0 < n) : Real.sin ((n : ℝ) * θ) ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [(cos_sin_nat_mul hc hs (m + 1)).2]
  have hb : (ab (m + 1)).2 ≠ 0 := by
    intro h0
    have h4 := (ab_mod m).2
    rw [h0] at h4
    norm_num at h4
  have hbR : ((ab (m + 1)).2 : ℝ) ≠ 0 := by exact_mod_cast hb
  exact div_ne_zero hbR (by positivity)

/-! ## Part 2. The multiples of the angle are dense -/

/-- The reals whose class modulo `2π` is an integer multiple of the class of `θ`. -/
def angleSet (θ : ℝ) : Set ℝ := {φ : ℝ | ∃ n k : ℤ, φ = (n : ℝ) * θ + (k : ℝ) * (2 * Real.pi)}

theorem dense_angles {θ : ℝ} (hc : Real.cos θ = 3 / 5) (hs : Real.sin θ = 4 / 5) :
    Dense (angleSet θ) := by
  have hfact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hord : addOrderOf ((θ : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [addOrderOf_eq_zero_iff, isOfFinAddOrder_iff_nsmul_eq_zero]
    rintro ⟨n, hn, h0⟩
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have e : (n : ℝ) * θ = ((2 * k : ℤ) : ℝ) * Real.pi := by
      have h1 : (k : ℝ) * (2 * Real.pi) = (n : ℝ) * θ := by
        rw [← zsmul_eq_mul, ← nsmul_eq_mul]
        exact hk
      push_cast
      linarith
    have hsin := Real.sin_int_mul_pi (2 * k)
    rw [← e] at hsin
    exact sin_nat_mul_ne_zero hc hs hn hsin
  have hdense : DenseRange (· • ((θ : ℝ) : AddCircle (2 * Real.pi)) : ℤ → AddCircle (2 * Real.pi)) :=
    AddCircle.denseRange_zsmul_iff.mpr hord
  have hpre : Dense (((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹'
      Set.range (· • ((θ : ℝ) : AddCircle (2 * Real.pi)) : ℤ → AddCircle (2 * Real.pi))) :=
    Dense.preimage hdense QuotientAddGroup.isOpenMap_coe
  refine hpre.mono ?_
  rintro φ ⟨n, hn⟩
  have h1 : (((φ - n • θ : ℝ)) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_zsmul]
    have hn' : n • ((θ : ℝ) : AddCircle (2 * Real.pi)) = ((φ : ℝ) : AddCircle (2 * Real.pi)) := hn
    rw [hn', sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨k, hk⟩ := h1
  refine ⟨n, k, ?_⟩
  have h2 : (k : ℝ) * (2 * Real.pi) = φ - (n : ℝ) * θ := by
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact hk
  linarith

/-! ## Part 3. The rotations of the coordinate planes through the axis `0` -/

/-- The rotation with cosine `c` and sine `s` in the plane of the axes `0`, `1`. -/
def rot01 (c s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![c * x 0 - s * x 1, s * x 0 + c * x 1, x 2, x 3]

/-- The same in the plane of the axes `0`, `2`. -/
def rot02 (c s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![c * x 0 - s * x 2, x 1, s * x 0 + c * x 2, x 3]

/-- The same in the plane of the axes `0`, `3`. -/
def rot03 (c s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![c * x 0 - s * x 3, x 1, x 2, s * x 0 + c * x 3]

lemma rot01_comp (c s c' s' : ℝ) (x : Fin 4 → ℝ) :
    rot01 c s (rot01 c' s' x) = rot01 (c * c' - s * s') (s * c' + c * s') x := by
  funext i
  fin_cases i <;> simp [rot01] <;> ring

lemma rot01_one (x : Fin 4 → ℝ) : rot01 1 0 x = x := by
  funext i
  fin_cases i <;> simp [rot01]

lemma swap12 : (Equiv.swap (1 : Fin 4) 2 0 = 0) ∧ (Equiv.swap (1 : Fin 4) 2 1 = 2) ∧
    (Equiv.swap (1 : Fin 4) 2 2 = 1) ∧ (Equiv.swap (1 : Fin 4) 2 3 = 3) := by decide

lemma swap13 : (Equiv.swap (1 : Fin 4) 3 0 = 0) ∧ (Equiv.swap (1 : Fin 4) 3 1 = 3) ∧
    (Equiv.swap (1 : Fin 4) 3 2 = 2) ∧ (Equiv.swap (1 : Fin 4) 3 3 = 1) := by decide

/-- The rotation of the plane `0`, `2` is the rotation of the plane `0`, `1` carried by the
exchange of the axes `1` and `2`. -/
lemma rot02_eq (c s : ℝ) (x : Fin 4 → ℝ) :
    rot02 c s x = (rot01 c s (x ∘ ⇑(Equiv.swap (1 : Fin 4) 2))) ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := swap12
  funext i
  fin_cases i <;> simp [rot02, rot01, Function.comp, h0, h1, h2, h3]

lemma rot03_eq (c s : ℝ) (x : Fin 4 → ℝ) :
    rot03 c s x = (rot01 c s (x ∘ ⇑(Equiv.swap (1 : Fin 4) 3))) ∘ ⇑(Equiv.swap (1 : Fin 4) 3) := by
  obtain ⟨h0, h1, h2, h3⟩ := swap13
  funext i
  fin_cases i <;> simp [rot03, rot01, Function.comp, h0, h1, h2, h3]

lemma continuous_rot01_angle (x : Fin 4 → ℝ) :
    Continuous fun φ : ℝ ↦ rot01 (Real.cos φ) (Real.sin φ) x := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp [rot01] <;> fun_prop

/-- A unit pair is the cosine and the sine of an angle that turns `(u, v)` onto the positive
first axis. -/
lemma exists_angle_kill (u v : ℝ) :
    ∃ φ : ℝ, Real.cos φ * u - Real.sin φ * v = Real.sqrt (u ^ 2 + v ^ 2) ∧
      Real.sin φ * u + Real.cos φ * v = 0 := by
  by_cases h : u = 0 ∧ v = 0
  · obtain ⟨hu, hv⟩ := h
    refine ⟨0, ?_, ?_⟩
    · rw [hu, hv]
      simp
    · rw [hu, hv]
      simp
  · have hz : (⟨u, -v⟩ : ℂ) ≠ 0 := by
      intro h0
      apply h
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp at hre him
      exact ⟨hre, him⟩
    have hr : 0 < ‖(⟨u, -v⟩ : ℂ)‖ := norm_pos_iff.mpr hz
    have hr2 : ‖(⟨u, -v⟩ : ℂ)‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hcos := Complex.cos_arg hz
    have hsin := Complex.sin_arg (⟨u, -v⟩ : ℂ)
    simp only at hcos hsin
    refine ⟨Complex.arg (⟨u, -v⟩ : ℂ), ?_, ?_⟩
    · rw [hcos, hsin, ← hr2, Real.sqrt_sq hr.le]
      field_simp
      nlinarith [hr2]
    · rw [hcos, hsin]
      field_simp
      ring

/-! ## Part 4. One rotation and the permutations give every rotation, on functions -/

section Radial

variable {f : (Fin 4 → ℝ) → ℝ}

/-- Invariance under the rotation of angle `θ` gives invariance under the rotation of angle
`n θ`, for every natural `n`. -/
lemma inv_rot01_nat {θ : ℝ} (hrot : ∀ x, f (rot01 (Real.cos θ) (Real.sin θ) x) = f x) (n : ℕ)
    (x : Fin 4 → ℝ) :
    f (rot01 (Real.cos ((n : ℝ) * θ)) (Real.sin ((n : ℝ) * θ)) x) = f x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero]
    rw [rot01_one]
  | succ n ih =>
    have e : ((n + 1 : ℕ) : ℝ) * θ = θ + (n : ℝ) * θ := by
      push_cast
      ring
    rw [e, Real.cos_add, Real.sin_add, ← rot01_comp, hrot, ih]

/-- **ONE ROTATION GIVES EVERY ROTATION OF ITS PLANE.** -/
theorem inv_rot01 (hf : Continuous f)
    (hrot : ∀ x, f (rot01 (3 / 5) (4 / 5) x) = f x) (φ : ℝ) (x : Fin 4 → ℝ) :
    f (rot01 (Real.cos φ) (Real.sin φ) x) = f x := by
  -- an angle with the cosine 3/5 and the sine 4/5
  have hc : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos]
    have e : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [e]
    exact Real.sqrt_sq (by norm_num)
  have hrotθ : ∀ y, f (rot01 (Real.cos (Real.arccos (3 / 5))) (Real.sin (Real.arccos (3 / 5))) y)
      = f y := by
    intro y
    rw [hc, hs]
    exact hrot y
  have hnat := inv_rot01_nat hrotθ
  -- the integer multiples
  have hint : ∀ (n : ℤ) (y : Fin 4 → ℝ),
      f (rot01 (Real.cos ((n : ℝ) * Real.arccos (3 / 5)))
        (Real.sin ((n : ℝ) * Real.arccos (3 / 5))) y) = f y := by
    intro n y
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · have h := hnat m y
      simpa using h
    · have h1 := hnat m (rot01 (Real.cos ((m : ℝ) * Real.arccos (3 / 5)))
        (-Real.sin ((m : ℝ) * Real.arccos (3 / 5))) y)
      rw [rot01_comp] at h1
      have e1 : Real.cos ((m : ℝ) * Real.arccos (3 / 5)) *
          Real.cos ((m : ℝ) * Real.arccos (3 / 5)) -
          Real.sin ((m : ℝ) * Real.arccos (3 / 5)) *
            -Real.sin ((m : ℝ) * Real.arccos (3 / 5)) = 1 := by
        have h := Real.sin_sq_add_cos_sq ((m : ℝ) * Real.arccos (3 / 5))
        nlinarith [h]
      have e2 : Real.sin ((m : ℝ) * Real.arccos (3 / 5)) *
          Real.cos ((m : ℝ) * Real.arccos (3 / 5)) +
          Real.cos ((m : ℝ) * Real.arccos (3 / 5)) *
            -Real.sin ((m : ℝ) * Real.arccos (3 / 5)) = 0 := by ring
      rw [e1, e2, rot01_one] at h1
      have e3 : (((-(m : ℤ) : ℤ)) : ℝ) * Real.arccos (3 / 5) =
          -((m : ℝ) * Real.arccos (3 / 5)) := by
        push_cast
        ring
      rw [e3, Real.cos_neg, Real.sin_neg]
      exact h1.symm
  -- the dense set of the angles
  have hdense := dense_angles hc hs
  have hg : Continuous fun ψ : ℝ ↦ f (rot01 (Real.cos ψ) (Real.sin ψ) x) :=
    hf.comp (continuous_rot01_angle x)
  have heq := Continuous.ext_on hdense hg (continuous_const (y := f x)) (by
    rintro ψ ⟨n, k, rfl⟩
    show f (rot01 (Real.cos ((n : ℝ) * Real.arccos (3 / 5) + (k : ℝ) * (2 * Real.pi)))
      (Real.sin ((n : ℝ) * Real.arccos (3 / 5) + (k : ℝ) * (2 * Real.pi))) x) = f x
    rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    exact hint n x)
  exact congrFun heq φ

/-- The same in the plane of the axes `0`, `2`, with the permutations of the axes. -/
theorem inv_rot02 (hf : Continuous f)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ), f (x ∘ ⇑σ) = f x)
    (hrot : ∀ x, f (rot01 (3 / 5) (4 / 5) x) = f x) (φ : ℝ) (x : Fin 4 → ℝ) :
    f (rot02 (Real.cos φ) (Real.sin φ) x) = f x := by
  rw [rot02_eq, hperm, inv_rot01 hf hrot, hperm]

/-- The same in the plane of the axes `0`, `3`. -/
theorem inv_rot03 (hf : Continuous f)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ), f (x ∘ ⇑σ) = f x)
    (hrot : ∀ x, f (rot01 (3 / 5) (4 / 5) x) = f x) (φ : ℝ) (x : Fin 4 → ℝ) :
    f (rot03 (Real.cos φ) (Real.sin φ) x) = f x := by
  rw [rot03_eq, hperm, inv_rot01 hf hrot, hperm]

/-- `f` at a point is `f` at the point of the positive first axis with the same norm. -/
theorem eq_at_axis (hf : Continuous f)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ), f (x ∘ ⇑σ) = f x)
    (hrot : ∀ x, f (rot01 (3 / 5) (4 / 5) x) = f x) (x : Fin 4 → ℝ) :
    f x = f ![Real.sqrt (∑ i, x i ^ 2), 0, 0, 0] := by
  obtain ⟨φ₁, h1a, h1b⟩ := exists_angle_kill (x 0) (x 1)
  obtain ⟨φ₂, h2a, h2b⟩ := exists_angle_kill (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) (x 2)
  obtain ⟨φ₃, h3a, h3b⟩ := exists_angle_kill
    (Real.sqrt (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + x 2 ^ 2)) (x 3)
  have s1 : f x = f ![Real.sqrt (x 0 ^ 2 + x 1 ^ 2), 0, x 2, x 3] := by
    rw [← inv_rot01 hf hrot φ₁ x]
    show f ![Real.cos φ₁ * x 0 - Real.sin φ₁ * x 1, Real.sin φ₁ * x 0 + Real.cos φ₁ * x 1,
      x 2, x 3] = _
    rw [h1a, h1b]
  have s2 : f ![Real.sqrt (x 0 ^ 2 + x 1 ^ 2), 0, x 2, x 3] =
      f ![Real.sqrt (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + x 2 ^ 2), 0, 0, x 3] := by
    rw [← inv_rot02 hf hperm hrot φ₂ ![Real.sqrt (x 0 ^ 2 + x 1 ^ 2), 0, x 2, x 3]]
    show f ![Real.cos φ₂ * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - Real.sin φ₂ * x 2, 0,
      Real.sin φ₂ * Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + Real.cos φ₂ * x 2, x 3] = _
    rw [h2a, h2b]
  have s3 : f ![Real.sqrt (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + x 2 ^ 2), 0, 0, x 3] =
      f ![Real.sqrt (Real.sqrt (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + x 2 ^ 2) ^ 2 + x 3 ^ 2),
        0, 0, 0] := by
    rw [← inv_rot03 hf hperm hrot φ₃
      ![Real.sqrt (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + x 2 ^ 2), 0, 0, x 3]]
    show f ![Real.cos φ₃ * Real.sqrt (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + x 2 ^ 2) -
        Real.sin φ₃ * x 3, 0, 0,
      Real.sin φ₃ * Real.sqrt (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + x 2 ^ 2) +
        Real.cos φ₃ * x 3] = _
    rw [h3a, h3b]
  have hsum : Real.sqrt (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 + x 2 ^ 2) ^ 2 + x 3 ^ 2 =
      ∑ i, x i ^ 2 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Fin.sum_univ_four]
  rw [s1, s2, s3, hsum]

/-- **ONE ROTATION SUFFICES**: a continuous function on `ℝ⁴` that is invariant under the
permutations of the axes and under the one rotation with cosine `3/5` and sine `4/5` in the
plane of the axes `0`, `1` is a function of the norm. -/
theorem radial_of_perm_of_one_rotation (hf : Continuous f)
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ), f (x ∘ ⇑σ) = f x)
    (hrot : ∀ x, f (rot01 (3 / 5) (4 / 5) x) = f x) {x y : Fin 4 → ℝ}
    (hxy : ∑ i, x i ^ 2 = ∑ i, y i ^ 2) : f x = f y := by
  rw [eq_at_axis hf hperm hrot x, eq_at_axis hf hperm hrot y, hxy]

end Radial

/-! ## Part 5. The control: the permutations alone do not give the rotations -/

/-- The taxicab norm. -/
def taxicab (x : Fin 4 → ℝ) : ℝ := ∑ i, |x i|

lemma continuous_taxicab : Continuous taxicab := by
  unfold taxicab
  exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).abs

/-- It is invariant under every permutation of the axes. -/
theorem taxicab_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) : taxicab (x ∘ ⇑σ) = taxicab x := by
  unfold taxicab
  exact Equiv.sum_comp σ fun i ↦ |x i|

/-- **THE CONTROL**: it is not a function of the norm. -/
theorem taxicab_not_radial :
    ∃ x y : Fin 4 → ℝ, ∑ i, x i ^ 2 = ∑ i, y i ^ 2 ∧ taxicab x ≠ taxicab y := by
  refine ⟨![5, 0, 0, 0], ![3, 4, 0, 0], ?_, ?_⟩
  · simp [Fin.sum_univ_four]
    norm_num
  · simp [taxicab, Fin.sum_univ_four]
    norm_num

/-- So it is not invariant under the one rotation. -/
theorem taxicab_not_rot01 : ∃ x : Fin 4 → ℝ, taxicab (rot01 (3 / 5) (4 / 5) x) ≠ taxicab x := by
  by_contra hno
  have hall : ∀ x : Fin 4 → ℝ, taxicab (rot01 (3 / 5) (4 / 5) x) = taxicab x := fun x ↦ by
    by_contra hx
    exact hno ⟨x, hx⟩
  obtain ⟨x, y, hxy, hne⟩ := taxicab_not_radial
  exact hne (radial_of_perm_of_one_rotation continuous_taxicab taxicab_perm hall hxy)

end

end Aperanton.OneRotationRadial

#print axioms Aperanton.OneRotationRadial.sin_nat_mul_ne_zero
#print axioms Aperanton.OneRotationRadial.dense_angles
#print axioms Aperanton.OneRotationRadial.inv_rot01
#print axioms Aperanton.OneRotationRadial.radial_of_perm_of_one_rotation
#print axioms Aperanton.OneRotationRadial.taxicab_perm
#print axioms Aperanton.OneRotationRadial.taxicab_not_radial
#print axioms Aperanton.OneRotationRadial.taxicab_not_rot01
