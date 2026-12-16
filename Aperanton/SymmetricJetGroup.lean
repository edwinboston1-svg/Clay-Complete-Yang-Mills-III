/-
  Aperanton/SymmetricJetGroup.lean -- A UNITARY GROUP FROM A FAMILY OF SYMMETRIC JETS WITH
  FACTORIAL BOUNDS: THE GROUP, ITS GENERATOR, ITS UNIQUENESS, INTERTWINING, AND TWO ROWS IN `ℂ`.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 48
  (staked alone, `42ff735d86`, before any line of this file), rows J4 to J9.  No datum, no family
  of a field theory and no lattice in this file.

  `K` is a complete complex inner product space.  `JetFamily Y`: a set `Y` of jets closed under
  the shift, pairwise symmetric, each with a bound `‖y n‖ ρⁿ ≤ C n!`, whose first vectors span a
  dense subspace.  No domain, no closure and no adjoint is named.

  What is proved.
   J4  `jetGroup h : ℝ → (K →L[ℂ] K)` with `jetGroup_zero` (`U 0 = 1`), `jetGroup_add`
       (`U (s + t) = (U s).comp (U t)`), `jetGroup_norm` (`‖U t x‖ = ‖x‖`),
       `jetGroup_continuous` (`t ↦ U t x` continuous) and `jetGroup_series`
       (`U t (y 0) = jetF y (i t)` for every jet of the family, every `ρ` of a bound of that jet
       and `8|t| ≤ ρ`).  These are the four statements by which section 44 takes a unitary
       group, at `V = ℝ`.
   J5  `jetGroup_hasDerivAt`: `t ↦ U t (y 0)` has the derivative `i • U t (y 1)` at every `t`.
   J6  `jetGroup_unique`: a family of bounded operators with the group law and the series of J4
       is `jetGroup h`.
   J7  `jetGroup_intertwine`: a bounded linear map that carries the jets of one family to jets
       of a second intertwines the two groups.
   J8  `expJets_group`: in `ℂ`, the jets `n ↦ a λⁿ` (`λ` real) give the multiplication by
       `e^{itλ}`.
   J9  `rotJet_bd`, `rotJet_not_sym`, `rotJet_step`, `rotJet_gram_moves`: in `ℂ` the jet
       `n ↦ iⁿ` has the bound, is not symmetric to itself, its step is `e^{−h}`, and the Gram is
       not kept for `h ≠ 0`.

  Classical (Nelson 1959, analytic vectors).  W = 0; the claim is the build.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
module

public import Aperanton.SymmetricJet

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

open Filter Topology
open scoped ComplexConjugate

namespace Aperanton.SymmetricJet

noncomputable section

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ## The family -/

/-- **A FAMILY OF JETS**: closed under the shift, pairwise symmetric, each with a bound, the
first vectors spanning a dense subspace. -/
structure JetFamily (Y : Set (ℕ → K)) : Prop where
  shift : ∀ y ∈ Y, (fun n ↦ y (n + 1)) ∈ Y
  sym : ∀ y ∈ Y, ∀ z ∈ Y, JetSym y z
  bd : ∀ y ∈ Y, ∃ C ρ : ℝ, 0 < ρ ∧ JetBd y C ρ
  dense : Dense ((Submodule.span ℂ (Set.range fun y : Y ↦ (y : ℕ → K) 0) : Submodule ℂ K) : Set K)

namespace JetFamily

variable {Y : Set (ℕ → K)}

/-- Every shift of a jet of the family is a jet of the family. -/
lemma shift_n (h : JetFamily Y) {y : ℕ → K} (hy : y ∈ Y) : ∀ n : ℕ, (fun k ↦ y (n + k)) ∈ Y
  | 0 => by
      have e : (fun k ↦ y (0 + k)) = y := funext fun k ↦ by rw [zero_add]
      rw [e]
      exact hy
  | n + 1 => by
      have h1 := h.shift _ (shift_n h hy n)
      have e : (fun k ↦ y (n + 1 + k)) = fun m ↦ y (n + (m + 1)) := funext fun k ↦ by
        congr 1
        omega
      rw [e]
      exact h1

/-- A jet of the family has a bound at some radius and is symmetric to itself. -/
lemma good (h : JetFamily Y) {y : ℕ → K} (hy : y ∈ Y) : ∃ ρ : ℝ, 0 < ρ ∧ Good ρ y := by
  obtain ⟨C, ρ, hρ, hC⟩ := h.bd y hy
  exact ⟨ρ, hρ, ⟨C, hC⟩, h.sym y hy y hy⟩

end JetFamily

/-! ## The flow of a jet, as a function of the jet alone -/

/-- A number of steps for a time and a radius. -/
lemma exists_steps {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ c ≤ N * ρ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (c / ρ)
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), ?_⟩
  have h1 : c ≤ (N : ℝ) * ρ := (div_le_iff₀ hρ).mp hN
  push_cast
  nlinarith

open Classical in
/-- **THE FLOW OF A JET AT THE TIME `t`**: `N` steps of `t/N`, for a number of steps that a
bound of the jet admits; the jet itself where it has no bound. -/
def jflowOf (t : ℝ) (y : ℕ → K) : ℕ → K :=
  if h : ∃ ρ : ℝ, 0 < ρ ∧ Good ρ y then jflow t (Nat.ceil (8 * |t| / h.choose) + 1) y else y

/-- The flow is the flow in any admissible number of steps at any radius of a bound. -/
lemma jflowOf_eq {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ → K} (hy : Good ρ y) {t : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (ht : 8 * |t| ≤ N * ρ) : jflowOf t y = jflow t N y := by
  have h : ∃ ρ : ℝ, 0 < ρ ∧ Good ρ y := ⟨ρ, hρ, hy⟩
  have e : jflowOf t y = jflow t (Nat.ceil (8 * |t| / h.choose) + 1) y := dite_eq_left h
  rw [e]
  obtain ⟨h1, h2⟩ := h.choose_spec
  refine jflow_indep h1 hρ h2 hy (Nat.succ_le_succ (Nat.zero_le _)) hN ?_ ht
  have hc : 8 * |t| / h.choose ≤ (Nat.ceil (8 * |t| / h.choose) : ℝ) := Nat.le_ceil _
  have h3 : 8 * |t| ≤ (Nat.ceil (8 * |t| / h.choose) : ℝ) * h.choose := (div_le_iff₀ h1).mp hc
  push_cast
  nlinarith

lemma jflowOf_zero {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ → K} (hy : Good ρ y) : jflowOf 0 y = y := by
  have h0 : 8 * |(0 : ℝ)| ≤ ((1 : ℕ) : ℝ) * ρ := by
    rw [abs_zero, mul_zero, Nat.cast_one, one_mul]
    exact hρ.le
  rw [jflowOf_eq hρ hy (le_refl 1) h0, jflow_zero_time]

/-- The flow in one step, for a small time. -/
lemma jflowOf_small {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ → K} (hy : Good ρ y) {t : ℝ}
    (ht : 8 * |t| ≤ ρ) : jflowOf t y = jstep t y := by
  have h0 : 8 * |t| ≤ ((1 : ℕ) : ℝ) * ρ := by
    rw [Nat.cast_one, one_mul]
    exact ht
  rw [jflowOf_eq hρ hy (le_refl 1) h0, jflow_one]

/-- **THE GRAM IS KEPT BY THE FLOW**, for two jets with bounds at two radii. -/
lemma jflowOf_inner {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) {y z : ℕ → K} (hy : Good ρ₁ y)
    (hz : Good ρ₂ z) (hyz : JetSym y z) (t : ℝ) (n m : ℕ) :
    inner ℂ (jflowOf t y n) (jflowOf t z m) = inner ℂ (y n) (z m) := by
  have hρ : 0 < min ρ₁ ρ₂ := lt_min h₁ h₂
  have hy' : Good (min ρ₁ ρ₂) y := hy.mono hρ.le (min_le_left _ _)
  have hz' : Good (min ρ₁ ρ₂) z := hz.mono hρ.le (min_le_right _ _)
  obtain ⟨N, hN1, hN⟩ := exists_steps hρ (8 * |t|)
  rw [jflowOf_eq hρ hy' hN1 hN, jflowOf_eq hρ hz' hN1 hN]
  exact jflow_inner hρ hy' hz' hyz hN1 hN n m

/-- The flow of a shifted jet is the shifted flow. -/
lemma jflowOf_shift {ρ : ℝ} (hρ : 0 < ρ) {y : ℕ → K} (hy : Good ρ y) (t : ℝ) (n : ℕ) :
    jflowOf t (fun k ↦ y (n + k)) = fun k ↦ jflowOf t y (n + k) := by
  have hρ2 : 0 < ρ / 2 := by linarith
  obtain ⟨N, hN1, hN⟩ := exists_steps hρ2 (8 * |t|)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN' : 8 * |t| ≤ N * ρ := by nlinarith
  rw [jflowOf_eq hρ2 (hy.shift hρ n) hN1 hN, jflowOf_eq hρ hy hN1 hN']
  exact iterate_shift (t / N) n N y

/-! ## J4. The group -/

section Group

variable {Y : Set (ℕ → K)}

/-- The first vectors of the jets of the family, on the formal combinations. -/
def jetEmb (Y : Set (ℕ → K)) : (Y →₀ ℂ) →ₗ[ℂ] K :=
  Finsupp.linearCombination ℂ (fun y : Y ↦ (y : ℕ → K) 0)

/-- The first vectors of the flows of the jets of the family, on the formal combinations. -/
def jetMov (Y : Set (ℕ → K)) (t : ℝ) : (Y →₀ ℂ) →ₗ[ℂ] K :=
  Finsupp.linearCombination ℂ (fun y : Y ↦ jflowOf t (y : ℕ → K) 0)

/-- The inner product of two combinations. -/
lemma inner_linearCombination {ι : Type*} (u v : ι → K) (x x' : ι →₀ ℂ) :
    inner ℂ (Finsupp.linearCombination ℂ u x) (Finsupp.linearCombination ℂ v x') =
      ∑ i ∈ x.support, ∑ j ∈ x'.support,
        (starRingEnd ℂ) (x i) * x' j * inner ℂ (u i) (v j) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, inner_smul_right]
  ring

/-- The flows keep the norm of every combination of first vectors. -/
lemma norm_jetMov (h : JetFamily Y) (t : ℝ) (x : Y →₀ ℂ) : ‖jetMov Y t x‖ = ‖jetEmb Y x‖ := by
  have hin : inner ℂ (jetMov Y t x) (jetMov Y t x) = inner ℂ (jetEmb Y x) (jetEmb Y x) := by
    unfold jetMov jetEmb
    rw [inner_linearCombination, inner_linearCombination]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨ρ₁, h₁, g₁⟩ := h.good i.2
    obtain ⟨ρ₂, h₂, g₂⟩ := h.good j.2
    rw [jflowOf_inner h₁ h₂ g₁ g₂ (h.sym _ i.2 _ j.2) t 0 0]
  have e1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (jetMov Y t x)
  have e2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (jetEmb Y x)
  rw [e1, e2] at hin
  have h3 : ‖jetMov Y t x‖ ^ 2 = ‖jetEmb Y x‖ ^ 2 := by exact_mod_cast hin
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3

/-- The first vectors have a dense span: the embedding has a dense range. -/
lemma denseRange_jetEmb (h : JetFamily Y) : DenseRange (jetEmb Y) := by
  have e1 : LinearMap.range (jetEmb Y) =
      Submodule.span ℂ (Set.range fun y : Y ↦ (y : ℕ → K) 0) :=
    Finsupp.range_linearCombination ℂ
  have e : Set.range (jetEmb Y) =
      ((Submodule.span ℂ (Set.range fun y : Y ↦ (y : ℕ → K) 0) : Submodule ℂ K) : Set K) :=
    congrArg (fun S : Submodule ℂ K ↦ (S : Set K)) e1
  unfold DenseRange
  rw [e]
  exact h.dense

/-- The isometry of the time `t`. -/
def jetGroupIso (h : JetFamily Y) (t : ℝ) : K →ₗᵢ[ℂ] K :=
  LinearMap.extendOfIsometry (jetMov Y t) (denseRange_jetEmb h) (norm_jetMov h t)

/-- **J4: THE GROUP OF A FAMILY OF JETS.** -/
def jetGroup (h : JetFamily Y) (t : ℝ) : K →L[ℂ] K := (jetGroupIso h t).toContinuousLinearMap

lemma jetGroup_emb (h : JetFamily Y) (t : ℝ) (x : Y →₀ ℂ) :
    jetGroup h t (jetEmb Y x) = jetMov Y t x :=
  LinearMap.extendOfIsometry_eq (jetMov Y t) (denseRange_jetEmb h) (norm_jetMov h t) x

/-- **J4: THE NORM IS KEPT.** -/
theorem jetGroup_norm (h : JetFamily Y) (t : ℝ) (x : K) : ‖jetGroup h t x‖ = ‖x‖ :=
  (jetGroupIso h t).norm_map x

/-- The group on the first vector of a jet of the family is the first vector of its flow. -/
lemma jetGroup_first (h : JetFamily Y) (t : ℝ) {y : ℕ → K} (hy : y ∈ Y) :
    jetGroup h t (y 0) = jflowOf t y 0 := by
  have h1 := jetGroup_emb h t (Finsupp.single (⟨y, hy⟩ : Y) (1 : ℂ))
  unfold jetEmb jetMov at h1
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
    at h1
  exact h1

/-- The group on every vector of a jet of the family is the vector of its flow. -/
lemma jetGroup_apply (h : JetFamily Y) (t : ℝ) {y : ℕ → K} (hy : y ∈ Y) (n : ℕ) :
    jetGroup h t (y n) = jflowOf t y n := by
  obtain ⟨ρ, hρ, g⟩ := h.good hy
  have h1 := jetGroup_first h t (h.shift_n hy n)
  rw [jflowOf_shift hρ g t n] at h1
  exact h1

/-- Two bounded linear maps that agree on the first vectors of the family are equal. -/
lemma jetFamily_ext (h : JetFamily Y) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : K →L[ℂ] F} (hAB : ∀ y ∈ Y, A (y 0) = B (y 0)) : A = B := by
  refine ContinuousLinearMap.ext_on h.dense ?_
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  exact hAB y hy

/-- **J4: THE GROUP AT `0`.** -/
theorem jetGroup_zero (h : JetFamily Y) : jetGroup h 0 = 1 := by
  refine jetFamily_ext h fun y hy ↦ ?_
  obtain ⟨ρ, hρ, g⟩ := h.good hy
  rw [jetGroup_first h 0 hy, jflowOf_zero hρ g]
  rfl

/-- **J4: THE GROUP LAW.** -/
theorem jetGroup_add (h : JetFamily Y) (s t : ℝ) :
    jetGroup h (s + t) = (jetGroup h s).comp (jetGroup h t) := by
  refine jetFamily_ext h fun y hy ↦ ?_
  obtain ⟨ρ, hρ, g⟩ := h.good hy
  obtain ⟨N, hN1, hN⟩ := exists_steps hρ (16 * (|s| + |t|))
  have hs0 := abs_nonneg s
  have ht0 := abs_nonneg t
  have hs : 16 * |s| ≤ N * ρ := by linarith
  have ht : 16 * |t| ≤ N * ρ := by linarith
  have hs8 : 8 * |s| ≤ N * ρ := by linarith
  have ht8 : 8 * |t| ≤ N * ρ := by linarith
  have hst8 : 8 * |s + t| ≤ N * ρ := by
    have := abs_add_le s t
    linarith
  -- the group at `s` on the jet `y` is the flow of `y` at `s`
  have hseq : (fun n ↦ jetGroup h s (y n)) = jflow s N y := by
    funext n
    rw [jetGroup_apply h s hy n, jflowOf_eq hρ g hN1 hs8]
  -- a bounded linear map through the flow at `t`
  have hmap : (fun n ↦ jetGroup h s (jflow t N y n)) = jflow t N (fun n ↦ jetGroup h s (y n)) :=
    map_jflow hρ (jetGroup h s) g hN1 ht8
  rw [hseq, jflow_add hρ g hN1 ht hs] at hmap
  have h0 : jetGroup h s (jflow t N y 0) = jflow (t + s) N y 0 := congrFun hmap 0
  rw [ContinuousLinearMap.comp_apply, jetGroup_first h (s + t) hy, jetGroup_first h t hy,
    jflowOf_eq hρ g hN1 hst8, jflowOf_eq hρ g hN1 ht8, h0, add_comm t s]

/-- **J4: THE SERIES AT A SMALL TIME.**  For every jet of the family, every `ρ` of a bound of that
jet and `8|t| ≤ ρ`: `U t (y 0) = Σₙ ((it)ⁿ/n!) • y n`. -/
theorem jetGroup_series (h : JetFamily Y) {y : ℕ → K} (hy : y ∈ Y) {C ρ : ℝ} (hρ : 0 < ρ)
    (hC : JetBd y C ρ) {t : ℝ} (ht : 8 * |t| ≤ ρ) :
    jetGroup h t (y 0) = jetF y (Complex.I * (t : ℂ)) := by
  have g : Good ρ y := ⟨⟨C, hC⟩, h.sym y hy y hy⟩
  rw [jetGroup_first h t hy, jflowOf_small hρ g ht]
  show jetF (fun k ↦ y (0 + k)) (Complex.I * (t : ℂ)) = _
  have e : (fun k ↦ y (0 + k)) = y := funext fun k ↦ by rw [zero_add]
  rw [e]

/-- The group is continuous at `0` on the first vectors. -/
lemma tendsto_jetGroup_first (h : JetFamily Y) {y : ℕ → K} (hy : y ∈ Y) :
    Tendsto (fun t : ℝ ↦ jetGroup h t (y 0)) (𝓝 0) (𝓝 (y 0)) := by
  obtain ⟨C, ρ, hρ, hC⟩ := h.bd y hy
  have h0 : ‖(0 : ℂ)‖ < ρ := by
    rw [norm_zero]
    exact hρ
  have hcF : ContinuousAt (jetF y) 0 := (hasDerivAt_jetF hC hρ h0).continuousAt
  have hcI : Continuous fun t : ℝ ↦ Complex.I * (t : ℂ) :=
    continuous_const.mul Complex.continuous_ofReal
  have hz : Complex.I * ((0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_zero, mul_zero]
  have hcomp : ContinuousAt (fun t : ℝ ↦ jetF y (Complex.I * (t : ℂ))) 0 :=
    ContinuousAt.comp_of_eq hcF hcI.continuousAt hz
  have hlim : Tendsto (fun t : ℝ ↦ jetF y (Complex.I * (t : ℂ))) (𝓝 0) (𝓝 (y 0)) := by
    have := hcomp.tendsto
    rw [hz, jetF_zero] at this
    exact this
  refine hlim.congr' ?_
  have hρ8 : (0 : ℝ) < ρ / 8 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ8] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  exact (jetGroup_series h hy hρ hC (by linarith)).symm

/-- The group is continuous at `0` on every vector. -/
lemma tendsto_jetGroup_zero (h : JetFamily Y) (x : K) :
    Tendsto (fun t : ℝ ↦ jetGroup h t x) (𝓝 0) (𝓝 x) := by
  have hspan : ∀ e ∈ Submodule.span ℂ (Set.range fun y : Y ↦ (y : ℕ → K) 0),
      Tendsto (fun t : ℝ ↦ jetGroup h t e) (𝓝 0) (𝓝 e) := by
    intro e he
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨⟨y, hy⟩, rfl⟩ := he
      exact tendsto_jetGroup_first h hy
    | zero =>
      have e0 : (fun t : ℝ ↦ jetGroup h t (0 : K)) = fun _ ↦ (0 : K) := funext fun t ↦ map_zero _
      rw [e0]
      exact tendsto_const_nhds
    | add a b _ _ ha hb =>
      have e0 : (fun t : ℝ ↦ jetGroup h t (a + b)) =
          fun t ↦ jetGroup h t a + jetGroup h t b := funext fun t ↦ map_add _ _ _
      rw [e0]
      exact ha.add hb
    | smul c a _ ha =>
      have e0 : (fun t : ℝ ↦ jetGroup h t (c • a)) = fun t ↦ c • jetGroup h t a :=
        funext fun t ↦ map_smul _ _ _
      rw [e0]
      exact ha.const_smul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨e, he_mem, he⟩ := h.dense.exists_dist_lt x hε3
  have h1 := Metric.tendsto_nhds.mp (hspan e he_mem) (ε / 3) hε3
  filter_upwards [h1] with t ht
  have e1 : dist (jetGroup h t x) (jetGroup h t e) = dist x e := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, jetGroup_norm]
  have e2 : dist e x = dist x e := dist_comm _ _
  have htri : dist (jetGroup h t x) x ≤
      dist (jetGroup h t x) (jetGroup h t e) + dist (jetGroup h t e) e + dist e x :=
    dist_triangle4 _ _ _ _
  rw [e1, e2] at htri
  linarith

/-- **J4: THE GROUP IS STRONGLY CONTINUOUS.** -/
theorem jetGroup_continuous (h : JetFamily Y) (x : K) :
    Continuous fun t : ℝ ↦ jetGroup h t x := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  have h1 : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ t - t₀ := continuous_id.sub continuous_const
    have := hc.tendsto t₀
    rwa [sub_self] at this
  have h2 : Tendsto (fun t : ℝ ↦ jetGroup h (t - t₀) x) (𝓝 t₀) (𝓝 x) :=
    (tendsto_jetGroup_zero h x).comp h1
  have h3 : Tendsto (fun t : ℝ ↦ jetGroup h t₀ (jetGroup h (t - t₀) x)) (𝓝 t₀)
      (𝓝 (jetGroup h t₀ x)) := ((jetGroup h t₀).continuous.tendsto x).comp h2
  have e : (fun t : ℝ ↦ jetGroup h t₀ (jetGroup h (t - t₀) x)) = fun t ↦ jetGroup h t x := by
    funext t
    have h4 := jetGroup_add h t₀ (t - t₀)
    rw [add_sub_cancel] at h4
    rw [h4]
    rfl
  rw [e] at h3
  exact h3

/-! ## J5. The generator -/

/-- The derivative at `0` on the first vector of a jet of the family. -/
lemma jetGroup_hasDerivAt_zero (h : JetFamily Y) {y : ℕ → K} (hy : y ∈ Y) :
    HasDerivAt (fun s : ℝ ↦ jetGroup h s (y 0)) (Complex.I • y 1) 0 := by
  obtain ⟨C, ρ, hρ, hC⟩ := h.bd y hy
  have hz : Complex.I * ((0 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_zero, mul_zero]
  have hF : HasDerivAt (jetF y) (y 1) (Complex.I * ((0 : ℝ) : ℂ)) := by
    have h0 : ‖(0 : ℂ)‖ < ρ := by
      rw [norm_zero]
      exact hρ
    have h1 := hasDerivAt_jetF hC hρ h0
    rw [jetF_zero] at h1
    rw [hz]
    exact h1
  have hI : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I (0 : ℝ) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    simpa using h1.const_mul Complex.I
  have hcomp : HasDerivAt (jetF y ∘ fun s : ℝ ↦ Complex.I * (s : ℂ)) (Complex.I • y 1)
      (0 : ℝ) :=
    HasDerivAt.scomp (h := fun s : ℝ ↦ Complex.I * (s : ℂ)) (0 : ℝ) hF hI
  refine hcomp.congr_of_eventuallyEq ?_
  have hρ8 : (0 : ℝ) < ρ / 8 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ8] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  exact jetGroup_series h hy hρ hC (by linarith)

/-- **J5: THE GENERATOR.**  `t ↦ U t (y 0)` has the derivative `i • U t (y 1)` at every `t`. -/
theorem jetGroup_hasDerivAt (h : JetFamily Y) {y : ℕ → K} (hy : y ∈ Y) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ jetGroup h s (y 0)) (Complex.I • jetGroup h t (y 1)) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ jetGroup h s (y 0)) (Complex.I • y 1) (t - t) := by
    rw [sub_self]
    exact jetGroup_hasDerivAt_zero h hy
  have h1 : HasDerivAt (fun s : ℝ ↦ jetGroup h (s - t) (y 0)) (Complex.I • y 1) t :=
    h0.comp_sub_const t t
  have h2 := ((jetGroup h t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1
  have e : (fun s : ℝ ↦ jetGroup h s (y 0)) =
      (⇑((jetGroup h t).restrictScalars ℝ) ∘ fun s : ℝ ↦ jetGroup h (s - t) (y 0)) := by
    funext s
    have h4 := jetGroup_add h t (s - t)
    rw [add_sub_cancel] at h4
    rw [h4]
    rfl
  have e2 : ((jetGroup h t).restrictScalars ℝ) (Complex.I • y 1) =
      Complex.I • jetGroup h t (y 1) := by
    show jetGroup h t (Complex.I • y 1) = _
    rw [map_smul]
  rw [e, ← e2]
  exact h2

/-! ## J6. Uniqueness -/

/-- **THE SERIES OF J4**, as a property of a family of operators: on the first vector of every
jet of the family, at every `ρ` of a bound of that jet, for `8|t| ≤ ρ`. -/
def HasJetSeries (Y : Set (ℕ → K)) (V : ℝ → (K →L[ℂ] K)) : Prop :=
  ∀ y ∈ Y, ∀ C ρ : ℝ, 0 < ρ → JetBd y C ρ → ∀ t : ℝ, 8 * |t| ≤ ρ →
    V t (y 0) = jetF y (Complex.I * (t : ℂ))

/-- The group of the family has the series. -/
theorem jetGroup_hasJetSeries (h : JetFamily Y) : HasJetSeries Y (jetGroup h) :=
  fun _ hy _ _ hρ hC _ ht ↦ jetGroup_series h hy hρ hC ht

/-- A family of operators with the series carries a jet of the family to its step, for a step
small against a radius of the jet. -/
lemma series_step (h : JetFamily Y) {V : ℝ → (K →L[ℂ] K)} (hV : HasJetSeries Y V)
    {y : ℕ → K} (hy : y ∈ Y) {ρ : ℝ} (hρ : 0 < ρ) (g : Good ρ y) {s : ℝ}
    (hs : 16 * |s| ≤ ρ) : (fun n ↦ V s (y n)) = jstep s y := by
  obtain ⟨⟨C, hC⟩, -⟩ := g
  funext n
  have hρ2 : 0 < ρ / 2 := by linarith
  exact hV _ (h.shift_n hy n) _ (ρ / 2) hρ2 (jetBd_shift hC hρ n) s (by linarith)

/-- With the group law it carries the jet to the iterated step. -/
lemma series_iterate (h : JetFamily Y) {V : ℝ → (K →L[ℂ] K)}
    (hadd : ∀ s t : ℝ, V (s + t) = (V s).comp (V t)) (hV : HasJetSeries Y V)
    {y : ℕ → K} (hy : y ∈ Y) {ρ : ℝ} (hρ : 0 < ρ) (g : Good ρ y) {s : ℝ}
    (hs : 16 * |s| ≤ ρ) : ∀ j : ℕ, (fun n ↦ V ((j : ℝ) * s) (y n)) = (jstep s)^[j] y
  | 0 => by
      have h0 : 16 * |(0 : ℝ)| ≤ ρ := by
        rw [abs_zero, mul_zero]
        exact hρ.le
      have h1 := series_step h hV hy hρ g h0
      rw [jstep_zero] at h1
      rw [Nat.cast_zero, zero_mul]
      exact h1
  | j + 1 => by
      have ih := series_iterate h hadd hV hy hρ g hs j
      have hs8 : 8 * |s| ≤ ρ := by linarith [abs_nonneg s]
      have hmap : (fun n ↦ V s ((jstep s)^[j] y n)) = (jstep s)^[j] (fun n ↦ V s (y n)) :=
        map_iterate hρ (V s) hs8 j g
      rw [series_step h hV hy hρ g hs] at hmap
      rw [Function.iterate_succ_apply, ← hmap]
      funext n
      have ihn : V ((j : ℝ) * s) (y n) = (jstep s)^[j] y n := congrFun ih n
      have e : ((j + 1 : ℕ) : ℝ) * s = s + (j : ℝ) * s := by
        push_cast
        ring
      rw [e, hadd, ContinuousLinearMap.comp_apply, ihn]

/-- With the group law it carries the jet to its flow. -/
lemma series_flow (h : JetFamily Y) {V : ℝ → (K →L[ℂ] K)}
    (hadd : ∀ s t : ℝ, V (s + t) = (V s).comp (V t)) (hV : HasJetSeries Y V)
    {y : ℕ → K} (hy : y ∈ Y) {ρ : ℝ} (hρ : 0 < ρ) (g : Good ρ y) {t : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (ht : 16 * |t| ≤ N * ρ) : (fun n ↦ V t (y n)) = jflow t N y := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN0' : (N : ℝ) ≠ 0 := hN0.ne'
  have hs : 16 * |t / (N : ℝ)| ≤ ρ := by
    rw [abs_div, abs_of_pos hN0, ← mul_div_assoc, div_le_iff₀ hN0]
    linarith
  have h1 := series_iterate h hadd hV hy hρ g hs N
  have e : (N : ℝ) * (t / (N : ℝ)) = t := by field_simp
  rw [e] at h1
  exact h1

/-- **J6: UNIQUENESS.**  A family of bounded operators with the group law and the series of J4 is
the group of the family of jets. -/
theorem jetGroup_unique (h : JetFamily Y) {V : ℝ → (K →L[ℂ] K)}
    (hadd : ∀ s t : ℝ, V (s + t) = (V s).comp (V t)) (hV : HasJetSeries Y V) (t : ℝ) :
    V t = jetGroup h t := by
  refine jetFamily_ext h fun y hy ↦ ?_
  obtain ⟨ρ, hρ, g⟩ := h.good hy
  obtain ⟨N, hN1, hN⟩ := exists_steps hρ (16 * |t|)
  have h1 : V t (y 0) = jflow t N y 0 := congrFun (series_flow h hadd hV hy hρ g hN1 hN) 0
  have hN8 : 8 * |t| ≤ N * ρ := by linarith [abs_nonneg t]
  rw [jetGroup_first h t hy, jflowOf_eq hρ g hN1 hN8]
  exact h1

end Group

/-! ## J7. Intertwining -/

section Intertwine

variable {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- **J7: INTERTWINING.**  A bounded linear map that carries every jet of one family to a jet of a
second intertwines the two groups. -/
theorem jetGroup_intertwine {Y : Set (ℕ → K)} {Y' : Set (ℕ → K')} (h : JetFamily Y)
    (h' : JetFamily Y') (T : K →L[ℂ] K') (hT : ∀ y ∈ Y, (fun n ↦ T (y n)) ∈ Y') (t : ℝ) :
    T.comp (jetGroup h t) = (jetGroup h' t).comp T := by
  refine jetFamily_ext h fun y hy ↦ ?_
  obtain ⟨ρ₁, h₁, g₁⟩ := h.good hy
  obtain ⟨ρ₂, h₂, g₂⟩ := h'.good (hT y hy)
  have hρ : 0 < min ρ₁ ρ₂ := lt_min h₁ h₂
  have g₁' : Good (min ρ₁ ρ₂) y := g₁.mono hρ.le (min_le_left _ _)
  have g₂' : Good (min ρ₁ ρ₂) (fun n ↦ T (y n)) := g₂.mono hρ.le (min_le_right _ _)
  obtain ⟨N, hN1, hN⟩ := exists_steps hρ (8 * |t|)
  have hmap : T (jflow t N y 0) = jflow t N (fun n ↦ T (y n)) 0 :=
    congrFun (map_jflow hρ T g₁' hN1 hN) 0
  have hfirst : jetGroup h' t (T (y 0)) = jflowOf t (fun n ↦ T (y n)) 0 :=
    jetGroup_first h' t (hT y hy)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, jetGroup_first h t hy,
    hfirst, jflowOf_eq hρ g₁' hN1 hN, jflowOf_eq hρ g₂' hN1 hN]
  exact hmap

end Intertwine

/-! ## J8. A known answer in `ℂ`: the jets `n ↦ a λⁿ` -/

/-- The jets `n ↦ a λⁿ`, `a ∈ ℂ`. -/
def expJets (lam : ℝ) : Set (ℕ → ℂ) := {y | ∃ a : ℂ, y = fun n ↦ a * (lam : ℂ) ^ n}

/-- They are a family of jets. -/
theorem expJets_family (lam : ℝ) : JetFamily (expJets lam) where
  shift := by
    rintro _ ⟨a, rfl⟩
    refine ⟨a * (lam : ℂ), funext fun n ↦ ?_⟩
    show a * (lam : ℂ) ^ (n + 1) = a * (lam : ℂ) * (lam : ℂ) ^ n
    rw [pow_succ]
    ring
  sym := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ n m
    simp only [RCLike.inner_apply, map_mul, map_pow, Complex.conj_ofReal]
    ring
  bd := by
    rintro _ ⟨a, rfl⟩
    have hl : (0 : ℝ) < |lam| + 1 := by linarith [abs_nonneg lam]
    refine ⟨‖a‖, 1 / (|lam| + 1), by positivity, fun n ↦ ?_⟩
    show ‖a * (lam : ℂ) ^ n‖ * (1 / (|lam| + 1)) ^ n ≤ ‖a‖ * (n.factorial : ℝ)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hq0 : 0 ≤ |lam| * (1 / (|lam| + 1)) := by positivity
    have hq : |lam| * (1 / (|lam| + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one hl]
      linarith
    have h1 : |lam| ^ n * (1 / (|lam| + 1)) ^ n ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ hq0 hq
    have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    calc ‖a‖ * |lam| ^ n * (1 / (|lam| + 1)) ^ n
        = ‖a‖ * (|lam| ^ n * (1 / (|lam| + 1)) ^ n) := by ring
      _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
      _ ≤ ‖a‖ * (n.factorial : ℝ) := mul_le_mul_of_nonneg_left hf (norm_nonneg a)
  dense := by
    have hr : (Set.range fun y : expJets lam ↦ (y : ℕ → ℂ) 0) = Set.univ := by
      refine Set.eq_univ_of_forall fun a ↦ ⟨⟨fun n ↦ a * (lam : ℂ) ^ n, a, rfl⟩, ?_⟩
      show a * (lam : ℂ) ^ 0 = a
      rw [pow_zero, mul_one]
    rw [hr, Submodule.span_univ, Submodule.top_coe]
    exact dense_univ

/-- The series of the jet `n ↦ a λⁿ` is `a e^{zλ}`. -/
lemma jetF_expJet (a : ℂ) (lam : ℝ) (z : ℂ) :
    jetF (fun n ↦ a * (lam : ℂ) ^ n) z = a * Complex.exp (z * (lam : ℂ)) := by
  have h1 : HasSum (fun n : ℕ ↦ (z * (lam : ℂ)) ^ n / (n.factorial : ℂ))
      (Complex.exp (z * (lam : ℂ))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (z * (lam : ℂ))
  have h2 := h1.mul_left a
  have e : (fun n : ℕ ↦ jcoef z n • (a * (lam : ℂ) ^ n)) =
      fun n : ℕ ↦ a * ((z * (lam : ℂ)) ^ n / (n.factorial : ℂ)) := by
    funext n
    unfold jcoef
    rw [smul_eq_mul, mul_pow]
    ring
  show ∑' n : ℕ, jcoef z n • (a * (lam : ℂ) ^ n) = _
  rw [e]
  exact h2.tsum_eq

/-- **J8: A KNOWN ANSWER.**  The group of the jets `n ↦ a λⁿ` is the multiplication by
`e^{itλ}`. -/
theorem expJets_group (lam : ℝ) (t : ℝ) (a : ℂ) :
    jetGroup (expJets_family lam) t a = Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) * a := by
  set V : ℝ → (ℂ →L[ℂ] ℂ) := fun s ↦
    Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ)) • (1 : ℂ →L[ℂ] ℂ) with hVdef
  have hVapp : ∀ (s : ℝ) (x : ℂ), V s x = Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ)) * x := by
    intro s x
    rw [hVdef]
    rfl
  have hadd : ∀ s u : ℝ, V (s + u) = (V s).comp (V u) := by
    intro s u
    ext
    rw [ContinuousLinearMap.comp_apply, hVapp, hVapp, hVapp, mul_one, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hV : HasJetSeries (expJets lam) V := by
    rintro _ ⟨b, rfl⟩ C ρ _ _ s _
    rw [hVapp, jetF_expJet]
    show Complex.exp (Complex.I * (s : ℂ) * (lam : ℂ)) * (b * (lam : ℂ) ^ 0) = _
    rw [pow_zero, mul_one, mul_comm]
  rw [← jetGroup_unique (expJets_family lam) hadd hV t, hVapp]

/-! ## J9. The live side in `ℂ`: the jet `n ↦ iⁿ` -/

/-- The jet `n ↦ iⁿ`. -/
def rotJet : ℕ → ℂ := fun n ↦ Complex.I ^ n

/-- **J9: IT HAS THE BOUND.** -/
theorem rotJet_bd : JetBd rotJet 1 1 := by
  intro n
  show ‖Complex.I ^ n‖ * (1 : ℝ) ^ n ≤ 1 * (n.factorial : ℝ)
  rw [norm_pow, Complex.norm_I, one_pow, one_mul, one_mul]
  exact_mod_cast n.factorial_pos

/-- **J9: IT IS NOT SYMMETRIC TO ITSELF.** -/
theorem rotJet_not_sym : ¬ JetSym rotJet rotJet := by
  intro h
  have h1 : inner ℂ (Complex.I ^ (0 + 1)) (Complex.I ^ 0) =
      inner ℂ (Complex.I ^ 0) (Complex.I ^ (0 + 1)) := h 0 0
  simp only [RCLike.inner_apply, pow_zero, zero_add, pow_one, map_one, Complex.conj_I, mul_one,
    one_mul] at h1
  have h2 := congrArg Complex.im h1
  rw [Complex.neg_im, Complex.I_im] at h2
  norm_num at h2

/-- The series of the jet `n ↦ iⁿ` is `e^{zi}`. -/
lemma jetF_rotJet (z : ℂ) : jetF rotJet z = Complex.exp (z * Complex.I) := by
  have h1 : HasSum (fun n : ℕ ↦ (z * Complex.I) ^ n / (n.factorial : ℂ))
      (Complex.exp (z * Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (z * Complex.I)
  have e : (fun n : ℕ ↦ jcoef z n • rotJet n) =
      fun n : ℕ ↦ (z * Complex.I) ^ n / (n.factorial : ℂ) := by
    funext n
    unfold jcoef rotJet
    rw [smul_eq_mul, mul_pow]
    ring
  show ∑' n : ℕ, jcoef z n • rotJet n = _
  rw [e]
  exact h1.tsum_eq

/-- **J9: ITS STEP IS `e^{−h}`.** -/
theorem rotJet_step (h : ℝ) :
    jetE (Complex.I * (h : ℂ)) rotJet 0 = Complex.exp (-(h : ℂ)) := by
  show jetF (fun k ↦ rotJet (0 + k)) (Complex.I * (h : ℂ)) = _
  have e : (fun k ↦ rotJet (0 + k)) = rotJet := funext fun k ↦ by rw [zero_add]
  rw [e, jetF_rotJet]
  congr 1
  rw [mul_right_comm, Complex.I_mul_I, neg_one_mul]

/-- **J9: THE GRAM IS NOT KEPT.**  The conclusion of J3 fails for the jet `n ↦ iⁿ` at every
`h ≠ 0`. -/
theorem rotJet_gram_moves {h : ℝ} (hh : h ≠ 0) :
    inner ℂ (jetE (Complex.I * (h : ℂ)) rotJet 0) (jetE (Complex.I * (h : ℂ)) rotJet 0) ≠
      inner ℂ (rotJet 0) (rotJet 0) := by
  intro heq
  have e1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (jetE (Complex.I * (h : ℂ)) rotJet 0)
  have e2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (rotJet 0)
  rw [e1, e2] at heq
  have h3 : ‖jetE (Complex.I * (h : ℂ)) rotJet 0‖ ^ 2 = ‖rotJet 0‖ ^ 2 := by exact_mod_cast heq
  have h4 : ‖jetE (Complex.I * (h : ℂ)) rotJet 0‖ = ‖rotJet 0‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3
  have h0 : rotJet 0 = 1 := pow_zero _
  rw [rotJet_step, h0, norm_one, ← Complex.ofReal_neg, Complex.norm_exp_ofReal,
    Real.exp_eq_one_iff] at h4
  exact hh (neg_eq_zero.mp h4)

end

end Aperanton.SymmetricJet

#print axioms Aperanton.SymmetricJet.jetGroup_zero
#print axioms Aperanton.SymmetricJet.jetGroup_add
#print axioms Aperanton.SymmetricJet.jetGroup_norm
#print axioms Aperanton.SymmetricJet.jetGroup_continuous
#print axioms Aperanton.SymmetricJet.jetGroup_series
#print axioms Aperanton.SymmetricJet.jetGroup_hasDerivAt
#print axioms Aperanton.SymmetricJet.jetGroup_unique
#print axioms Aperanton.SymmetricJet.jetGroup_intertwine
#print axioms Aperanton.SymmetricJet.expJets_family
#print axioms Aperanton.SymmetricJet.expJets_group
#print axioms Aperanton.SymmetricJet.rotJet_bd
#print axioms Aperanton.SymmetricJet.rotJet_not_sym
#print axioms Aperanton.SymmetricJet.rotJet_step
#print axioms Aperanton.SymmetricJet.rotJet_gram_moves
