/-
  Aperanton/GroundProjection.lean -- THE POWERS OF A SYMMETRIC POSITIVE CONTRACTION CONVERGE, WITH NO
  GAP ASKED, TO THE PROJECTION ON ITS GROUND SPACE; A UNIQUE GROUND VECTOR GIVES CLUSTERING.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 26
  (staked before this module, commit ff2581bf25); predictions G1, G2, G3.

  G1.  `PosContraction.inner_sq_le`: `⟪x, B y⟫² ≤ ⟪x, B x⟫ · ⟪y, B y⟫`;
       `PosContraction.norm_sq_le_inner`: `‖B w‖² ≤ ⟪w, B w⟫`;
       `PosContraction.pow`: every power of a symmetric positive contraction is one.
  G2.  `PosContraction.norm_sub_sq_le`: for `n ≤ m`,
       `‖Aⁿ v − Aᵐ v‖² ≤ ‖Aⁿ v‖² − ‖Aᵐ v‖²`;
       `PosContraction.exists_tendsto`: on a complete space the powers `Aⁿ v` converge.
  G3.  `PosContraction.limit_spec`: the limit `q` is fixed by `A`, and `⟪g, q⟫ = ⟪g, v⟫` for every
       fixed `g`;
       `PosContraction.tendsto_vacuum_line`: if the fixed vectors are the line of a unit vector `Ω`,
       then `Aⁿ v → ⟪Ω, v⟫ Ω`.

  The technique is classical: the mean ergodic theorem for a positive contraction.  The module is
  the first ingredient of the decomposition of a limit state into phases: the ground space of the
  transfer operator.

  WHAT THIS IS NOT.  The decomposition (the compressed algebra and its characters are not here), and
  not a rate: no gap is proved or used.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OSRealTimeClustering

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton.GroundProjection

open Filter Topology
open scoped RealInnerProductSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- A symmetric, positive contraction of a real inner product space: the shape of a transfer
operator. -/
structure PosContraction (A : K →L[ℝ] K) : Prop where
  symm : ∀ x y : K, ⟪A x, y⟫ = ⟪x, A y⟫
  pos : ∀ x : K, 0 ≤ ⟪x, A x⟫
  contr : ∀ x : K, ‖A x‖ ≤ ‖x‖

namespace PosContraction

/-! ## G1. The inequality of a positive contraction -/

/-- The Cauchy–Schwarz inequality of the form `(x, y) ↦ ⟪x, B y⟫`. -/
theorem inner_sq_le {B : K →L[ℝ] K} (hB : PosContraction B) (x y : K) :
    ⟪x, B y⟫ ^ 2 ≤ ⟪x, B x⟫ * ⟪y, B y⟫ := by
  have hyx : ⟪y, B x⟫ = ⟪x, B y⟫ := (hB.symm y x).symm.trans (real_inner_comm x (B y))
  have hq : ∀ t : ℝ, 0 ≤ ⟪y, B y⟫ * (t * t) + 2 * ⟪x, B y⟫ * t + ⟪x, B x⟫ := by
    intro t
    have h := hB.pos (x + t • y)
    have e : ⟪x + t • y, B (x + t • y)⟫ =
        ⟪y, B y⟫ * (t * t) + 2 * ⟪x, B y⟫ * t + ⟪x, B x⟫ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hyx]
      ring
    rw [e] at h
    exact h
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

/-- **`‖B w‖² ≤ ⟪w, B w⟫`** for a symmetric positive contraction. -/
theorem norm_sq_le_inner {B : K →L[ℝ] K} (hB : PosContraction B) (w : K) :
    ‖B w‖ ^ 2 ≤ ⟪w, B w⟫ := by
  have h1 := hB.inner_sq_le (B w) w
  have hs : ⟪B w, B w⟫ = ‖B w‖ ^ 2 := real_inner_self_eq_norm_sq (B w)
  have hc : ⟪B w, B (B w)⟫ ≤ ‖B w‖ ^ 2 := by
    calc ⟪B w, B (B w)⟫ ≤ ‖B w‖ * ‖B (B w)‖ := real_inner_le_norm _ _
      _ ≤ ‖B w‖ * ‖B w‖ := mul_le_mul_of_nonneg_left (hB.contr (B w)) (norm_nonneg _)
      _ = ‖B w‖ ^ 2 := by ring
  have hp := hB.pos w
  have hs0 : 0 ≤ ‖B w‖ ^ 2 := by positivity
  rw [hs] at h1
  have h2 : (‖B w‖ ^ 2) ^ 2 ≤ ‖B w‖ ^ 2 * ⟪w, B w⟫ :=
    le_trans h1 (mul_le_mul_of_nonneg_right hc hp)
  rcases hs0.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact hp
  · have h3 : ‖B w‖ ^ 2 * ‖B w‖ ^ 2 ≤ ‖B w‖ ^ 2 * ⟪w, B w⟫ := by
      rw [← pow_two]
      exact h2
    exact le_of_mul_le_mul_left h3 hpos

lemma pow_succ_apply (A : K →L[ℝ] K) (n : ℕ) (x : K) : (A ^ (n + 1)) x = A ((A ^ n) x) := by
  rw [pow_succ']
  rfl

lemma pow_add_apply (A : K →L[ℝ] K) (i j : ℕ) (x : K) : (A ^ (i + j)) x = (A ^ i) ((A ^ j) x) := by
  rw [pow_add]
  rfl

/-- Every power of a symmetric positive contraction is one. -/
theorem pow {A : K →L[ℝ] K} (hA : PosContraction A) (n : ℕ) : PosContraction (A ^ n) := by
  have hsymm : ∀ k : ℕ, ∀ x y : K, ⟪(A ^ k) x, y⟫ = ⟪x, (A ^ k) y⟫ := by
    intro k
    induction k with
    | zero =>
      intro x y
      simp
    | succ k ih =>
      intro x y
      have e1 : (A ^ (k + 1)) x = (A ^ k) (A x) := by
        rw [pow_succ]
        rfl
      rw [e1, pow_succ_apply A k y, ih, hA.symm]
  have hcontr : ∀ k : ℕ, ∀ x : K, ‖(A ^ k) x‖ ≤ ‖x‖ := by
    intro k
    induction k with
    | zero =>
      intro x
      simp
    | succ k ih =>
      intro x
      rw [pow_succ_apply]
      exact (hA.contr _).trans (ih x)
  refine ⟨hsymm n, fun x ↦ ?_, hcontr n⟩
  obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' n
  · have e : n = i + i := by omega
    rw [e, pow_add_apply, ← hsymm i]
    exact real_inner_self_nonneg
  · have e : n = i + (i + 1) := by omega
    rw [e, pow_add_apply, pow_succ_apply, ← hsymm i]
    exact hA.pos _

/-! ## G2. The powers converge -/

/-- **For `n ≤ m` the distance of two powers is paid by the fall of the norm.** -/
theorem norm_sub_sq_le {A : K →L[ℝ] K} (hA : PosContraction A) (v : K) {n m : ℕ} (hnm : n ≤ m) :
    ‖(A ^ n) v - (A ^ m) v‖ ^ 2 ≤ ‖(A ^ n) v‖ ^ 2 - ‖(A ^ m) v‖ ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
  have e : (A ^ (n + j)) v = (A ^ j) ((A ^ n) v) := by
    rw [add_comm, pow_add_apply]
  rw [e]
  have h := (hA.pow j).norm_sq_le_inner ((A ^ n) v)
  rw [norm_sub_sq_real]
  linarith

/-- **THE POWERS CONVERGE**, with no gap asked. -/
theorem exists_tendsto [CompleteSpace K] {A : K →L[ℝ] K} (hA : PosContraction A) (v : K) :
    ∃ q : K, Tendsto (fun n : ℕ ↦ (A ^ n) v) atTop (𝓝 q) := by
  have hanti : Antitone (fun n : ℕ ↦ ‖(A ^ n) v‖ ^ 2) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h1 : ‖(A ^ (n + 1)) v‖ ≤ ‖(A ^ n) v‖ := by
      rw [pow_succ_apply]
      exact hA.contr _
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖(A ^ n) v‖ ^ 2) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact sq_nonneg _⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, Tendsto (fun n : ℕ ↦ ‖(A ^ n) v‖ ^ 2) atTop (𝓝 ℓ) :=
    ⟨_, tendsto_atTop_ciInf hanti hbdd⟩
  have hge : ∀ m : ℕ, ℓ ≤ ‖(A ^ m) v‖ ^ 2 := fun m ↦ hanti.le_of_tendsto hℓ m
  have h0 : Tendsto (fun N : ℕ ↦ ‖(A ^ N) v‖ ^ 2 - ℓ) atTop (𝓝 0) := by
    have h := hℓ.sub_const ℓ
    rwa [sub_self] at h
  have hβ : Tendsto (fun N : ℕ ↦ Real.sqrt (‖(A ^ N) v‖ ^ 2 - ℓ)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp h0
    rw [Real.sqrt_zero] at h
    exact h
  have key : ∀ n m N : ℕ, N ≤ n → n ≤ m →
      ‖(A ^ n) v - (A ^ m) v‖ ≤ Real.sqrt (‖(A ^ N) v‖ ^ 2 - ℓ) := by
    intro n m N hN hnm
    have h1 := hA.norm_sub_sq_le v hnm
    have h2 : ‖(A ^ n) v‖ ^ 2 ≤ ‖(A ^ N) v‖ ^ 2 := hanti hN
    have h3 := hge m
    have h4 : ‖(A ^ n) v - (A ^ m) v‖ ^ 2 ≤ ‖(A ^ N) v‖ ^ 2 - ℓ := by
      linarith
    have h5 := Real.abs_le_sqrt h4
    rwa [abs_norm] at h5
  have hcauchy : CauchySeq (fun n : ℕ ↦ (A ^ n) v) := by
    refine cauchySeq_of_le_tendsto_0
      (fun N : ℕ ↦ Real.sqrt (‖(A ^ N) v‖ ^ 2 - ℓ)) ?_ hβ
    intro n m N hn hm
    rcases le_total n m with hnm | hmn
    · rw [dist_eq_norm]
      exact key n m N hn hnm
    · rw [dist_eq_norm, norm_sub_rev]
      exact key m n N hm hmn
  exact cauchySeq_tendsto_of_complete hcauchy

/-! ## G3. The limit is the projection on the ground space -/

/-- **THE LIMIT IS FIXED, AND IT HAS THE INNER PRODUCTS OF `v` WITH EVERY FIXED VECTOR.** -/
theorem limit_spec [CompleteSpace K] {A : K →L[ℝ] K} (hA : PosContraction A) (v : K) :
    ∃ q : K, Tendsto (fun n : ℕ ↦ (A ^ n) v) atTop (𝓝 q) ∧ A q = q ∧
      ∀ g : K, A g = g → ⟪g, q⟫ = ⟪g, v⟫ := by
  obtain ⟨q, hq⟩ := hA.exists_tendsto v
  refine ⟨q, hq, ?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ ↦ (A ^ (n + 1)) v) atTop (𝓝 q) :=
      hq.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n : ℕ ↦ A ((A ^ n) v)) atTop (𝓝 (A q)) :=
      (A.continuous.tendsto q).comp hq
    have e : (fun n : ℕ ↦ (A ^ (n + 1)) v) = fun n : ℕ ↦ A ((A ^ n) v) := by
      funext n
      exact pow_succ_apply A n v
    rw [e] at h1
    exact tendsto_nhds_unique h2 h1
  · intro g hg
    have hpow : ∀ n : ℕ, (A ^ n) g = g := by
      intro n
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ_apply, ih, hg]
    have hconst : ∀ n : ℕ, ⟪g, (A ^ n) v⟫ = ⟪g, v⟫ := by
      intro n
      rw [← (hA.pow n).symm g v, hpow n]
    have h1 : Tendsto (fun n : ℕ ↦ ⟪g, (A ^ n) v⟫) atTop (𝓝 ⟪g, q⟫) :=
      ((continuous_const.inner continuous_id).tendsto q).comp hq
    have h2 : Tendsto (fun n : ℕ ↦ ⟪g, (A ^ n) v⟫) atTop (𝓝 ⟪g, v⟫) := by
      simp only [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2

/-- **A UNIQUE GROUND VECTOR GIVES CLUSTERING**: if the fixed vectors are the line of a unit
vector `Ω`, the powers send every vector to its component along `Ω`. -/
theorem tendsto_vacuum_line [CompleteSpace K] {A : K →L[ℝ] K} (hA : PosContraction A) {Ω : K}
    (hΩ : ‖Ω‖ = 1) (hfix : A Ω = Ω) (huniq : ∀ g : K, A g = g → ∃ z : ℝ, g = z • Ω) (v : K) :
    Tendsto (fun n : ℕ ↦ (A ^ n) v) atTop (𝓝 (⟪Ω, v⟫ • Ω)) := by
  obtain ⟨q, hq, hAq, hproj⟩ := hA.limit_spec v
  obtain ⟨z, hz⟩ := huniq q hAq
  have h1 := hproj Ω hfix
  rw [hz, real_inner_smul_right, real_inner_self_eq_norm_sq, hΩ] at h1
  have hzv : z = ⟪Ω, v⟫ := by simpa using h1
  rw [hz, hzv] at hq
  exact hq

end PosContraction

/-! ## The complex form

A complex inner product space is a real one with the inner product `Re ⟪x, y⟫`, and a complex
linear symmetric positive contraction is one of the real space.  The limit and its two properties
come back with the complex inner product: the imaginary part is the real statement at `i g`. -/

section ComplexForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A symmetric positive contraction of a complex inner product space is one of the underlying
real space. -/
theorem posContraction_restrictScalars (A : H →L[ℂ] H)
    (hsymm : ∀ x y : H, inner ℂ (A x) y = inner ℂ x (A y))
    (hpos : ∀ x : H, 0 ≤ (inner ℂ x (A x)).re)
    (hcontr : ∀ x : H, ‖A x‖ ≤ ‖x‖) :
    @PosContraction H _ (InnerProductSpace.rclikeToReal ℂ H) (A.restrictScalars ℝ) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact
    { symm := fun x y ↦ congrArg Complex.re (hsymm x y)
      pos := fun x ↦ hpos x
      contr := fun x ↦ hcontr x }

/-- **THE COMPLEX FORM OF THE GROUND PROJECTION**: the powers of a symmetric positive contraction
of a complex Hilbert space converge on every vector, with no gap asked, to a fixed vector that has
the complex inner products of the vector with every fixed vector. -/
theorem complex_limit_spec [CompleteSpace H] (A : H →L[ℂ] H)
    (hsymm : ∀ x y : H, inner ℂ (A x) y = inner ℂ x (A y))
    (hpos : ∀ x : H, 0 ≤ (inner ℂ x (A x)).re)
    (hcontr : ∀ x : H, ‖A x‖ ≤ ‖x‖) (v : H) :
    ∃ q : H, Tendsto (fun n : ℕ ↦ (A ^ n) v) atTop (𝓝 q) ∧ A q = q ∧
      ∀ g : H, A g = g → inner ℂ g q = inner ℂ g v := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hB := posContraction_restrictScalars A hsymm hpos hcontr
  have hpow : ∀ (n : ℕ) (w : H), ((A.restrictScalars ℝ) ^ n) w = (A ^ n) w := by
    intro n
    induction n with
    | zero =>
      intro w
      rw [pow_zero, pow_zero]
      rfl
    | succ k ih =>
      intro w
      rw [pow_succ, pow_succ]
      show ((A.restrictScalars ℝ) ^ k) ((A.restrictScalars ℝ) w) = (A ^ k) (A w)
      exact ih (A w)
  obtain ⟨q, hq, hfix, hproj⟩ := hB.limit_spec v
  refine ⟨q, ?_, hfix, ?_⟩
  · simpa only [hpow] using hq
  · intro g hg
    have hre : (inner ℂ g q).re = (inner ℂ g v).re := hproj g hg
    have hIg : (A.restrictScalars ℝ) (Complex.I • g) = Complex.I • g := by
      show A (Complex.I • g) = Complex.I • g
      rw [map_smul, hg]
    have him : (inner ℂ (Complex.I • g) q).re = (inner ℂ (Complex.I • g) v).re :=
      hproj (Complex.I • g) hIg
    rw [inner_smul_left, inner_smul_left] at him
    apply Complex.ext
    · exact hre
    · simpa [Complex.mul_re] using him

/-- **THE COMPLEX FORM OF THE CLUSTERING**: if the fixed vectors are the complex line of a unit
vector `Ω`, the powers send every vector to its component along `Ω`. -/
theorem complex_tendsto_vacuum_line [CompleteSpace H] (A : H →L[ℂ] H)
    (hsymm : ∀ x y : H, inner ℂ (A x) y = inner ℂ x (A y))
    (hpos : ∀ x : H, 0 ≤ (inner ℂ x (A x)).re)
    (hcontr : ∀ x : H, ‖A x‖ ≤ ‖x‖) {Ω : H} (hΩ : ‖Ω‖ = 1) (hAΩ : A Ω = Ω)
    (huniq : ∀ g : H, A g = g → ∃ z : ℂ, g = z • Ω) (v : H) :
    Tendsto (fun n : ℕ ↦ (A ^ n) v) atTop (𝓝 (inner ℂ Ω v • Ω)) := by
  obtain ⟨q, hq, hfix, hproj⟩ := complex_limit_spec A hsymm hpos hcontr v
  obtain ⟨z, hz⟩ := huniq q hfix
  have h1 : inner ℂ Ω q = inner ℂ Ω v := hproj Ω hAΩ
  have h2 : inner ℂ Ω q = z := by
    rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  rw [← h1, h2, ← hz]
  exact hq

end ComplexForm

end Aperanton.GroundProjection

#print axioms Aperanton.GroundProjection.posContraction_restrictScalars
#print axioms Aperanton.GroundProjection.complex_limit_spec
#print axioms Aperanton.GroundProjection.complex_tendsto_vacuum_line
#print axioms Aperanton.GroundProjection.PosContraction.inner_sq_le
#print axioms Aperanton.GroundProjection.PosContraction.norm_sq_le_inner
#print axioms Aperanton.GroundProjection.PosContraction.pow
#print axioms Aperanton.GroundProjection.PosContraction.norm_sub_sq_le
#print axioms Aperanton.GroundProjection.PosContraction.exists_tendsto
#print axioms Aperanton.GroundProjection.PosContraction.limit_spec
#print axioms Aperanton.GroundProjection.PosContraction.tendsto_vacuum_line
