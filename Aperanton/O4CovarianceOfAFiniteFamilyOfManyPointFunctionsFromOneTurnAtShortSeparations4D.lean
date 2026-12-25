/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.O4InvarianceOfAManyPointFunctionFromLimitsOfExtensionsInGeneralPosition4D

/-!
# `O(4)` covariance of a finite family of many-point functions from one turn at short separations

Namespace `Aperanton.O4CovarianceOfAFiniteFamily4D`.

The theorem before (`o4_invariant_of_limits_in_one_direction`) is on one function that is
invariant under the permutations of the axes. The components of a tensor field are not invariant:
a permutation of the axes and a turn mix them by constant matrices. Here the law is proved for a
finite family `S β` of functions of `k` points and a representation `D` of `O(4)` by matrices.

* `turn_of_small_outside_genPos`, `turn_of_general_position`: TWO FUNCTIONS. If the turn in a plane
  carries `S` to `H` at the configurations under `r₁`, both continuous at the configurations of
  distinct points and analytic along sines in the scalings of the axes, then it carries `S` to `H`
  at every configuration of distinct points in the closure of the general position.
* `window_limits_sum`: limits of bounded extensions on a window pass to finite combinations with
  constant coefficients; `AnalyticAlongSines.sum_const_mul` the same for analyticity along sines.
* `covarianceSubmonoid D S`: the elements `Q` of `O(4)` with
  `S β (Q x) = Σ γ, D Q β γ * S γ x` at every configuration of distinct points: a submonoid, closed
  if `D` is continuous and the family is (`isClosed_covarianceSubmonoid`).
* `LimitsAlongAxisZero ρ S`: the hypothesis `hE` of the theorem before, for one function;
  `analyticAlongSines_axis`, `analyticAlongSines_plane`, `turn_of_family`: the scalings of a member
  are analytic along sines, and the one turn holds at every separation.
* `o4_covariant_of_limits_in_one_direction`: THE STATEMENT. Let `D` be a continuous representation
  of `O(4)` by real matrices on a finite index type. If the family is continuous at the
  configurations of distinct points, covariant with `D` under the 24 permutations of the axes, the
  scaling of the axis `0` has limits of bounded extensions for every member (`hE`, the form that
  the words of bumps of the semigroup of one direction supply), and the ONE turn of cosine `3 / 5`
  and sine `4 / 5` in the plane of the axes `0`, `1` acts by its matrix at the configurations
  under one `r₁ > 0`, then `S β (Q x) = Σ γ, D Q β γ * S γ x` for every `Q` of `O(4)`, every `β`
  and every configuration `x` of distinct points.
* `o4_invariant_of_trivial_representation`: with `D = 1` it is the theorem on one function.

THE CONSTANT AT THE VALUES ITS HYPOTHESES FORCE: no constant enters; `r₁ > 0` is any number.

THE CONTROLS: for the index type of one element and `D = 1` the statement is the theorem before,
letter for letter in its hypotheses; a family that is zero satisfies it for every `D`.

THE FIELD IT WORKS TOWARDS: the law of the turned test functions of the tower statement
(`FreeBaseTowerClassLayer3BAtScheduleLimitHyp`, the clause with the matrices `fullDso4`), the
premise `hfb` of the end theorems, and the midpoint clause of the premise `h2A` (`D = 1`).

Entered on the fast path (the order of 2026-12-22): the probe and its forged claim are owed.
-/

set_option autoImplicit false

namespace Aperanton.O4CovarianceOfAFiniteFamily4D

open Set Filter Topology
open scoped Real BigOperators
open Aperanton.ClayYangMillsDefs (Spacetime4 SpacetimeN o4Equiv4 o4EquivN)
open Aperanton.ContinuumO4Restoration4D (rot01Matrix rot01Orthogonal
  closedSubmonoid_perm_and_rot01_eq_top)
open Aperanton.LatticeGroup4D (SignedPerm4)
open Aperanton.RotationInvarianceOfAManyPointFunctionAtEverySeparationFromShortSeparations4D
open Aperanton.RotationInvarianceOfAManyPointFunctionFromSeparateAnalyticityInEachDirection4D
open Aperanton.O4InvarianceOfAManyPointFunctionAtEverySeparationFromOneTurnAtShortSeparations4D
open Aperanton.O4InvarianceOfAManyPointFunctionFromTheWordsOfTheSemigroupOfOneDirection4D
open Aperanton.O4InvarianceOfAManyPointFunctionFromLimitsOfExtensionsInGeneralPosition4D

noncomputable section

/-! ## Section 1. Finite combinations with constant coefficients -/

theorem AnalyticAlongSines.sum_const_mul {B : Type*} [Fintype B] (c : B → ℝ) {h : B → ℝ → ℝ}
    (hh : ∀ β, AnalyticAlongSines (h β)) : AnalyticAlongSines fun t ↦ ∑ β, c β * h β t := by
  intro t₀
  have h1 : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ β,
      AnalyticOnNhd ℝ (fun φ : ℝ ↦ h β (t₀ + a * Real.sin φ)) univ :=
    eventually_all.mpr fun β ↦ hh β t₀
  filter_upwards [h1] with a ha
  exact Finset.analyticOnNhd_fun_sum Finset.univ fun β _ ↦ analyticOnNhd_const.mul (ha β)

/-- Limits of bounded extensions on a window pass to finite combinations. -/
theorem window_limits_sum {B : Type*} [Fintype B] {ρ T : ℝ} (c : B → ℝ) {g : B → ℝ → ℝ}
    {M : B → ℝ} {F : B → ℕ → ℂ → ℂ}
    (hd : ∀ β n, DifferentiableOn ℂ (F β n) (window ρ T))
    (hb : ∀ β n, ∀ z ∈ window ρ T, ‖F β n z‖ ≤ M β)
    (hl : ∀ β (s : ℝ), |s| < T → Tendsto (fun n ↦ F β n s) atTop (𝓝 ((g β s : ℝ) : ℂ))) :
    (∀ n, DifferentiableOn ℂ (fun z ↦ ∑ β, (c β : ℂ) * F β n z) (window ρ T)) ∧
      (∀ n, ∀ z ∈ window ρ T, ‖∑ β, (c β : ℂ) * F β n z‖ ≤ ∑ β, |c β| * M β) ∧
        ∀ s : ℝ, |s| < T → Tendsto (fun n ↦ ∑ β, (c β : ℂ) * F β n s) atTop
          (𝓝 ((∑ β, c β * g β s : ℝ) : ℂ)) := by
  refine ⟨fun n ↦ DifferentiableOn.fun_sum fun β _ ↦ (hd β n).const_mul _, fun n z hz ↦ ?_,
    fun s hs ↦ ?_⟩
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb β n z hz) (abs_nonneg _)
  · rw [Complex.ofReal_sum]
    refine tendsto_finsetSum _ fun β _ ↦ ?_
    rw [Complex.ofReal_mul]
    exact (hl β s hs).const_mul _

/-! ## Section 2. The turn from one function to another -/

section TwoFunctions

variable {ι : Type*} [DecidableEq ι] {κ : Type*}

/-- The coordinates outside the plane, for two functions: where every coordinate outside a finite
    set `J` of axes outside the plane is under `r₁`, the turn carries `S` to `H` at the
    configurations in general position. -/
theorem turn_of_small_outside_genPos [Finite κ] {μ ν : ι} (θ : ℝ)
    {S H : (κ → ι → ℝ) → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hS1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ,
      (Function.Injective fun i : κ ↦ x i j) →
        AnalyticAlongSines fun t : ℝ ↦ S (scaleCoord j (Real.exp t) x))
    (hH1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ,
      (Function.Injective fun i : κ ↦ x i j) →
        AnalyticAlongSines fun t : ℝ ↦ H (scaleCoord j (Real.exp t) x))
    (hR : ∀ x : κ → ι → ℝ, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane μ ν θ x) = H x)
    (J : Finset ι) :
    μ ∉ J → ν ∉ J → ∀ x : κ → ι → ℝ, GenPos x →
      (∀ i m, m ∉ J → |x i m| < r₁) → S (rotPlane μ ν θ x) = H x := by
  have hκ : Fintype κ := Fintype.ofFinite κ
  induction J using Finset.induction_on with
  | empty =>
    intro _ _ x hx hsmall
    exact hR x (injective_of_coord μ (hx μ)) fun i m ↦ hsmall i m (Finset.notMem_empty m)
  | insert j J hj ih =>
    intro hμ hν x hx hsmall
    have hjμ : j ≠ μ := fun h ↦ hμ (h ▸ Finset.mem_insert_self j J)
    have hjν : j ≠ ν := fun h ↦ hν (h ▸ Finset.mem_insert_self j J)
    have hμJ : μ ∉ J := fun h ↦ hμ (Finset.mem_insert_of_mem h)
    have hνJ : ν ∉ J := fun h ↦ hν (Finset.mem_insert_of_mem h)
    obtain ⟨B, hBpos, hle⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i, |x i j| ≤ B := by
      refine ⟨∑ i, |x i j| + 1, by positivity, fun i ↦ ?_⟩
      have h1 := Finset.single_le_sum (f := fun i ↦ |x i j|) (fun i _ ↦ abs_nonneg (x i j))
        (Finset.mem_univ i)
      linarith
    have hh₁ : AnalyticAlongSines
        fun t : ℝ ↦ S (rotPlane μ ν θ (scaleCoord j (Real.exp t) x)) := by
      have h1 := hS1 j hjμ hjν (rotPlane μ ν θ x) (coord_rotPlane_injective hjμ hjν θ (hx j))
      simpa only [rotPlane_scaleCoord hjμ hjν] using h1
    have hh₂ : AnalyticAlongSines fun t : ℝ ↦ H (scaleCoord j (Real.exp t) x) :=
      hH1 j hjμ hjν x (hx j)
    have heq : ∀ t < Real.log (r₁ / B),
        S (rotPlane μ ν θ (scaleCoord j (Real.exp t) x)) =
          H (scaleCoord j (Real.exp t) x) := by
      intro t ht
      have hc : 0 < Real.exp t := Real.exp_pos t
      have hcB : Real.exp t * B < r₁ := by
        have h1 : Real.exp t < r₁ / B := by
          have h2 := Real.exp_lt_exp.mpr ht
          rwa [Real.exp_log (div_pos hr₁ hBpos)] at h2
        exact (lt_div_iff₀ hBpos).mp h1
      refine ih hμJ hνJ (scaleCoord j (Real.exp t) x)
        (fun m ↦ coord_scaleCoord_injective hc.ne' (hx m)) fun i m hm ↦ ?_
      by_cases hmj : m = j
      · rw [hmj]
        change |scalePt j (Real.exp t) (x i) j| < r₁
        rw [scalePt_self, abs_mul, abs_of_pos hc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle i) hc.le) hcB
      · change |scalePt j (Real.exp t) (x i) m| < r₁
        rw [scalePt_of_ne hmj]
        refine hsmall i m fun hmem ↦ ?_
        rcases Finset.mem_insert.mp hmem with h | h
        · exact hmj h
        · exact hm h
    have key : S (rotPlane μ ν θ (scaleCoord j (Real.exp 0) x)) =
        H (scaleCoord j (Real.exp 0) x) :=
      eq_of_analyticAlongSines_of_eq_below hh₁ hh₂ heq 0
    simp only [Real.exp_zero, scaleCoord_one] at key
    exact key

/-- **The turn carries `S` to `H` at a configuration of distinct points**, from the configurations
    under `r₁`, the analyticity along sines of the scalings of both, the continuity of both, and
    the closure of the general position. -/
theorem turn_of_general_position [Finite κ] [Finite ι] {μ ν : ι} (hμν : μ ≠ ν)
    (θ : ℝ) {S H : (κ → ι → ℝ) → ℝ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hS1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ,
      (Function.Injective fun i : κ ↦ x i j) →
        AnalyticAlongSines fun t : ℝ ↦ S (scaleCoord j (Real.exp t) x))
    (hH1 : ∀ j : ι, j ≠ μ → j ≠ ν → ∀ x : κ → ι → ℝ,
      (Function.Injective fun i : κ ↦ x i j) →
        AnalyticAlongSines fun t : ℝ ↦ H (scaleCoord j (Real.exp t) x))
    (hS2 : ∀ x : κ → ι → ℝ, (Function.Injective fun i : κ ↦ x i μ) →
      (Function.Injective fun i : κ ↦ x i ν) → AnalyticAlongSines
        (fun t : ℝ ↦ S (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) x))))
    (hH2 : ∀ x : κ → ι → ℝ, (Function.Injective fun i : κ ↦ x i μ) →
      (Function.Injective fun i : κ ↦ x i ν) → AnalyticAlongSines
        (fun t : ℝ ↦ H (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) x))))
    (hSC : ContinuousOn S {x : κ → ι → ℝ | Function.Injective x})
    (hHC : ContinuousOn H {x : κ → ι → ℝ | Function.Injective x})
    (hR : ∀ x : κ → ι → ℝ, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane μ ν θ x) = H x)
    {x : κ → ι → ℝ} (hx : Function.Injective x)
    (hdense : x ∈ closure {y : κ → ι → ℝ | GenPos y ∧ GenPos (rotPlane μ ν θ y)}) :
    S (rotPlane μ ν θ x) = H x := by
  have hκ : Fintype κ := Fintype.ofFinite κ
  have hι : Fintype ι := Fintype.ofFinite ι
  have hJ : ∀ y : κ → ι → ℝ, GenPos y → (∀ i, |y i μ| < r₁ ∧ |y i ν| < r₁) →
      S (rotPlane μ ν θ y) = H y := by
    intro y hy hsm
    refine turn_of_small_outside_genPos θ hr₁ hS1 hH1 hR ((Finset.univ.erase μ).erase ν)
      (fun h ↦ Finset.notMem_erase μ Finset.univ (Finset.mem_of_mem_erase h))
      (Finset.notMem_erase ν _) y hy fun i m hm ↦ ?_
    by_cases hmμ : m = μ
    · rw [hmμ]
      exact (hsm i).1
    · by_cases hmν : m = ν
      · rw [hmν]
        exact (hsm i).2
      · exact absurd
          (Finset.mem_erase.mpr ⟨hmν, Finset.mem_erase.mpr ⟨hmμ, Finset.mem_univ m⟩⟩) hm
  have hD : ∀ y : κ → ι → ℝ, GenPos y → GenPos (rotPlane μ ν θ y) →
      S (rotPlane μ ν θ y) = H y := by
    intro y hy hry
    obtain ⟨B, hBpos, hle⟩ : ∃ B : ℝ, 0 < B ∧ ∀ i, |y i μ| ≤ B ∧ |y i ν| ≤ B := by
      refine ⟨∑ i, (|y i μ| + |y i ν|) + 1, by positivity, fun i ↦ ?_⟩
      have h1 := Finset.single_le_sum (f := fun i ↦ |y i μ| + |y i ν|)
        (fun i _ ↦ add_nonneg (abs_nonneg (y i μ)) (abs_nonneg (y i ν))) (Finset.mem_univ i)
      have h2 := abs_nonneg (y i μ)
      have h3 := abs_nonneg (y i ν)
      constructor <;> linarith
    have heq : ∀ t < Real.log (r₁ / B),
        S (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) (rotPlane μ ν θ y))) =
          H (scaleCoord μ (Real.exp t) (scaleCoord ν (Real.exp t) y)) := by
      intro t ht
      have hc : 0 < Real.exp t := Real.exp_pos t
      have hcB : Real.exp t * B < r₁ := by
        have h1 : Real.exp t < r₁ / B := by
          have h2 := Real.exp_lt_exp.mpr ht
          rwa [Real.exp_log (div_pos hr₁ hBpos)] at h2
        exact (lt_div_iff₀ hBpos).mp h1
      rw [← rotPlane_scalePlane hμν]
      refine hJ _ (fun m ↦ coord_scaleCoord_injective hc.ne'
        (coord_scaleCoord_injective hc.ne' (hy m))) fun i ↦ ⟨?_, ?_⟩
      · change |scalePt μ (Real.exp t) (scalePt ν (Real.exp t) (y i)) μ| < r₁
        rw [scalePt_self, scalePt_of_ne hμν, abs_mul, abs_of_pos hc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle i).1 hc.le) hcB
      · change |scalePt μ (Real.exp t) (scalePt ν (Real.exp t) (y i)) ν| < r₁
        rw [scalePt_of_ne hμν.symm, scalePt_self, abs_mul, abs_of_pos hc]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle i).2 hc.le) hcB
    have key : S (scaleCoord μ (Real.exp 0) (scaleCoord ν (Real.exp 0) (rotPlane μ ν θ y))) =
        H (scaleCoord μ (Real.exp 0) (scaleCoord ν (Real.exp 0) y)) :=
      eq_of_analyticAlongSines_of_eq_below (hS2 _ (hry μ) (hry ν)) (hH2 y (hy μ) (hy ν))
        heq 0
    simp only [Real.exp_zero, scaleCoord_one] at key
    exact key
  have hopen : IsOpen {x : κ → ι → ℝ | Function.Injective x} := isOpen_setOf_injective
  have hHx : ContinuousAt H x := hHC.continuousAt (hopen.mem_nhds hx)
  have hSr : ContinuousAt S (rotPlane μ ν θ x) :=
    hSC.continuousAt (hopen.mem_nhds (rotPlane_injective hμν θ hx))
  have hΦ : ContinuousAt (fun y : κ → ι → ℝ ↦ S (rotPlane μ ν θ y)) x :=
    hSr.comp_of_eq (continuous_rotPlane μ ν θ).continuousAt rfl
  have hfreq : ∃ᶠ y in 𝓝 x, S (rotPlane μ ν θ y) = H y :=
    (mem_closure_iff_frequently.mp hdense).mono fun y hy ↦ hD y hy.1 hy.2
  exact tendsto_nhds_unique_of_frequently_eq hΦ hHx hfreq

end TwoFunctions

/-! ## Section 3. The covariance of a family -/

section Family

variable {k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]

/-- **THE COVARIANCE SUBMONOID**: the elements of `O(4)` under which the family `S` turns by the
    matrices `D` at the configurations of distinct points. -/
def covarianceSubmonoid (D : Matrix.orthogonalGroup (Fin 4) ℝ →* Matrix B B ℝ)
    (S : B → SpacetimeN k → ℝ) : Submonoid (Matrix.orthogonalGroup (Fin 4) ℝ) where
  carrier := {Q | ∀ (β : B) (x : SpacetimeN k), Function.Injective x →
    S β (o4EquivN k Q x) = ∑ γ, D Q β γ * S γ x}
  mul_mem' := by
    intro P Q hP hQ β x hx
    rw [o4EquivN_mul_apply, hP β _ (injective_o4EquivN Q hx), map_mul]
    have e : ∀ δ : B, (D P * D Q) β δ * S δ x = ∑ γ, D P β γ * (D Q γ δ * S δ x) := fun δ ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun γ _ ↦ mul_assoc _ _ _
    rw [Finset.sum_congr rfl fun δ _ ↦ e δ, Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [hQ γ x hx, Finset.mul_sum]
  one_mem' := by
    intro β x _
    rw [o4EquivN_one_apply, map_one, Finset.sum_eq_single β]
    · rw [Matrix.one_apply_eq, one_mul]
    · intro γ _ hγ
      rw [Matrix.one_apply_ne hγ.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ β) h

theorem mem_covarianceSubmonoid {D : Matrix.orthogonalGroup (Fin 4) ℝ →* Matrix B B ℝ}
    {S : B → SpacetimeN k → ℝ} {Q : Matrix.orthogonalGroup (Fin 4) ℝ} :
    Q ∈ covarianceSubmonoid D S ↔ ∀ (β : B) (x : SpacetimeN k), Function.Injective x →
      S β (o4EquivN k Q x) = ∑ γ, D Q β γ * S γ x :=
  Iff.rfl

theorem isClosed_covarianceSubmonoid {D : Matrix.orthogonalGroup (Fin 4) ℝ →* Matrix B B ℝ}
    (hD : Continuous D) {S : B → SpacetimeN k → ℝ}
    (hC : ∀ β, ContinuousOn (S β) {x : SpacetimeN k | Function.Injective x}) :
    IsClosed (covarianceSubmonoid D S : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) := by
  have hset : (covarianceSubmonoid D S : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) =
      ⋂ (β : B) (x : SpacetimeN k) (_ : Function.Injective x),
        {Q : Matrix.orthogonalGroup (Fin 4) ℝ |
          S β (o4EquivN k Q x) = ∑ γ, D Q β γ * S γ x} := by
    ext Q
    simp only [mem_iInter]
    rfl
  rw [hset]
  refine isClosed_iInter fun β ↦ isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦
    isClosed_eq ?_ ?_
  · exact (hC β).comp_continuous (continuous_o4EquivN_left x) fun Q ↦ injective_o4EquivN Q hx
  · exact continuous_finsetSum _ fun γ _ ↦ (hD.matrix_elem β γ).mul continuous_const

theorem permConf_swap_permConf_swap (j : Fin 4) (x : SpacetimeN k) :
    permConf (Equiv.swap (0 : Fin 4) j) (permConf (Equiv.swap (0 : Fin 4) j) x) = x := by
  funext i m
  change x i ((Equiv.swap (0 : Fin 4) j) ((Equiv.swap (0 : Fin 4) j) m)) = x i m
  rw [← Equiv.Perm.mul_apply, Equiv.swap_mul_self, Equiv.Perm.one_apply]

/-- **LIMITS OF BOUNDED EXTENSIONS ALONG THE AXIS `0`**: at every configuration whose coordinates
    `0` are pairwise distinct, on every window, the scaling of the axis `0` is the limit at the real
    points of functions differentiable and bounded by one constant on the window, the constant
    uniform on the bounded sets of the scale of the axis `1`. -/
def LimitsAlongAxisZero (ρ : ℝ) (S : SpacetimeN k → ℝ) : Prop :=
  ∀ x : SpacetimeN k, (Function.Injective fun i : Fin k ↦ x i 0) → ∀ T : ℝ,
    ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T → ∃ F : ℕ → ℂ → ℂ,
      (∀ n, DifferentiableOn ℂ (F n) (window ρ T)) ∧
        (∀ n, ∀ z ∈ window ρ T, ‖F n z‖ ≤ M) ∧ ∀ s : ℝ, |s| < T →
          Tendsto (fun n ↦ F n s) atTop (𝓝 ((S (scaleCoord (0 : Fin 4) (Real.exp s)
            (scaleCoord (1 : Fin 4) (Real.exp w) x)) : ℝ) : ℂ))

theorem continuous_scalings {S : SpacetimeN k → ℝ}
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x}) {y : SpacetimeN k}
    (hy : Function.Injective y) : Continuous fun p : ℝ × ℝ ↦
      S (scaleCoord (0 : Fin 4) (Real.exp p.1) (scaleCoord (1 : Fin 4) (Real.exp p.2) y)) :=
  hC.comp_continuous (continuous_scaleCoord_exp_exp 0 1 y) fun _ ↦
    scaleCoord_injective (Real.exp_ne_zero _) (scaleCoord_injective (Real.exp_ne_zero _) hy)

/-- The scaling of the axis `0` is analytic along sines. -/
theorem analyticAlongSines_axis_zero {S : SpacetimeN k → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x})
    (hE : LimitsAlongAxisZero ρ S) {y : SpacetimeN k}
    (hy0 : Function.Injective fun i : Fin k ↦ y i 0) :
    AnalyticAlongSines fun t : ℝ ↦ S (scaleCoord (0 : Fin 4) (Real.exp t) y) := by
  have hy : Function.Injective y := injective_of_coord 0 hy0
  have hval : ∀ s : ℝ, S (scaleCoord (0 : Fin 4) (Real.exp s)
      (scaleCoord (1 : Fin 4) (Real.exp 0) y)) =
        S (scaleCoord (0 : Fin 4) (Real.exp s) y) := fun s ↦ by
    rw [Real.exp_zero, scaleCoord_one]
  refine analyticAlongSines_of_limits hρ ?_ fun T hT ↦ ?_
  · have h1 : Continuous fun s : ℝ ↦ S (scaleCoord (0 : Fin 4) (Real.exp s)
        (scaleCoord (1 : Fin 4) (Real.exp 0) y)) :=
      (continuous_scalings hC hy).comp (Continuous.prodMk continuous_id continuous_const)
    exact h1.congr hval
  · obtain ⟨M, hM⟩ := hE y hy0 T
    obtain ⟨F, hFd, hFb, hFl⟩ := hM 0 (by rwa [abs_zero])
    refine ⟨M, F, hFd, hFb, fun s hs ↦ ?_⟩
    have h1 := hFl s hs
    rwa [hval s] at h1

theorem coord_permConf_swap_injective {j : Fin 4} {y : SpacetimeN k}
    (hyj : Function.Injective fun i : Fin k ↦ y i j) :
    Function.Injective fun i : Fin k ↦ permConf (Equiv.swap (0 : Fin 4) j) y i 0 := by
  change Function.Injective fun i : Fin k ↦ y i ((Equiv.swap (0 : Fin 4) j) 0)
  rw [Equiv.swap_apply_left]
  exact hyj

omit [DecidableEq B] in
/-- The scaling of the axis `j` of a member is analytic along sines: it is a combination with
    constant coefficients `P` of the scalings of the axis `0` at the exchanged configuration. -/
theorem analyticAlongSines_axis {S : B → SpacetimeN k → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hC : ∀ β, ContinuousOn (S β) {x : SpacetimeN k | Function.Injective x})
    (hE : ∀ β, LimitsAlongAxisZero ρ (S β)) {j : Fin 4} {P : B → ℝ} {β : B}
    (hP : ∀ y : SpacetimeN k, Function.Injective y →
      S β y = ∑ γ, P γ * S γ (permConf (Equiv.swap (0 : Fin 4) j) y))
    {y : SpacetimeN k} (hyj : Function.Injective fun i : Fin k ↦ y i j) :
    AnalyticAlongSines fun t : ℝ ↦ S β (scaleCoord j (Real.exp t) y) := by
  have hy : Function.Injective y := injective_of_coord j hyj
  have e : (fun t : ℝ ↦ S β (scaleCoord j (Real.exp t) y)) = fun t : ℝ ↦
      ∑ γ, P γ * S γ (scaleCoord (0 : Fin 4) (Real.exp t)
        (permConf (Equiv.swap (0 : Fin 4) j) y)) := by
    funext t
    rw [hP _ (scaleCoord_injective (Real.exp_ne_zero t) hy), permConf_scaleCoord,
      Equiv.symm_swap, Equiv.swap_apply_right]
  rw [e]
  exact AnalyticAlongSines.sum_const_mul P fun γ ↦
    analyticAlongSines_axis_zero hρ (hC γ) (hE γ) (coord_permConf_swap_injective hyj)

omit [DecidableEq B] in
/-- The scaling of the plane of the axes `0`, `1` of a member is analytic along sines. -/
theorem analyticAlongSines_plane {S : B → SpacetimeN k → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hC : ∀ β, ContinuousOn (S β) {x : SpacetimeN k | Function.Injective x})
    (hE : ∀ β, LimitsAlongAxisZero ρ (S β)) {P : B → ℝ} {β : B}
    (hP : ∀ y : SpacetimeN k, Function.Injective y →
      S β y = ∑ γ, P γ * S γ (permConf (Equiv.swap (0 : Fin 4) 1) y))
    {y : SpacetimeN k} (hy0 : Function.Injective fun i : Fin k ↦ y i 0)
    (hy1 : Function.Injective fun i : Fin k ↦ y i 1) :
    AnalyticAlongSines fun t : ℝ ↦ S β (scaleCoord (0 : Fin 4) (Real.exp t)
      (scaleCoord (1 : Fin 4) (Real.exp t) y)) := by
  have hy : Function.Injective y := injective_of_coord 0 hy0
  refine analyticAlongSines_diag_of_limits
    (h := fun s w ↦ S β (scaleCoord (0 : Fin 4) (Real.exp s)
      (scaleCoord (1 : Fin 4) (Real.exp w) y))) hρ (continuous_scalings (hC β) hy)
    (hE β y hy0) fun T ↦ ?_
  choose M hM using fun γ ↦ hE γ (permConf (Equiv.swap (0 : Fin 4) 1) y)
    (coord_permConf_swap_injective hy1) T
  refine ⟨∑ γ, |P γ| * M γ, fun s hs ↦ ?_⟩
  choose F hFd hFb hFl using fun γ ↦ hM γ s hs
  obtain ⟨e1, e2, e3⟩ := window_limits_sum P hFd hFb hFl
  refine ⟨_, e1, e2, fun w hw ↦ ?_⟩
  have h1 := e3 w hw
  have e : S β (scaleCoord (0 : Fin 4) (Real.exp s) (scaleCoord (1 : Fin 4) (Real.exp w) y)) =
      ∑ γ, P γ * S γ (scaleCoord (0 : Fin 4) (Real.exp w) (scaleCoord (1 : Fin 4) (Real.exp s)
        (permConf (Equiv.swap (0 : Fin 4) 1) y))) := by
    rw [hP _ (scaleCoord_injective (Real.exp_ne_zero s)
      (scaleCoord_injective (Real.exp_ne_zero w) hy))]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [permConf_scaleCoord, permConf_scaleCoord, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right, scaleCoord_comm]
  rwa [← e] at h1

omit [DecidableEq B] in
/-- **THE ONE TURN AT EVERY SEPARATION**: for a member `β` with coefficients `P` of the exchanges
    of the axes and `c` of the turn, from the turn at the configurations under `r₁`. -/
theorem turn_of_family {S : B → SpacetimeN k → ℝ} {r₁ ρ θ : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ∀ β, ContinuousOn (S β) {x : SpacetimeN k | Function.Injective x})
    (hE : ∀ β, LimitsAlongAxisZero ρ (S β)) {P : Fin 4 → B → B → ℝ}
    (hP : ∀ (j : Fin 4) (β : B) (y : SpacetimeN k), Function.Injective y →
      S β y = ∑ γ, P j β γ * S γ (permConf (Equiv.swap (0 : Fin 4) j) y))
    {β : B} {c : B → ℝ}
    (hR : ∀ x : SpacetimeN k, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S β (rotPlane (0 : Fin 4) 1 θ x) = ∑ γ, c γ * S γ x)
    {y : SpacetimeN k} (hy : Function.Injective y) :
    S β (rotPlane (0 : Fin 4) 1 θ y) = ∑ γ, c γ * S γ y :=
  turn_of_general_position (H := fun y ↦ ∑ γ, c γ * S γ y) (by decide : (0 : Fin 4) ≠ 1) θ hr₁
    (fun j _ _ _ hyj ↦ analyticAlongSines_axis hρ hC hE (hP j β) hyj)
    (fun j _ _ _ hyj ↦ AnalyticAlongSines.sum_const_mul c fun γ ↦
      analyticAlongSines_axis hρ hC hE (hP j γ) hyj)
    (fun _ hy0 hy1 ↦ analyticAlongSines_plane hρ hC hE (hP 1 β) hy0 hy1)
    (fun _ hy0 hy1 ↦ AnalyticAlongSines.sum_const_mul c fun γ ↦
      analyticAlongSines_plane hρ hC hE (hP 1 γ) hy0 hy1)
    (hC β) (continuousOn_finsetSum _ fun γ _ ↦ continuousOn_const.mul (hC γ)) hR hy
    (mem_closure_genPos hcos hsin y)

/-- **`O(4)` COVARIANCE OF A FINITE FAMILY FROM ONE TURN AT SHORT SEPARATIONS.** `D` is a
    continuous representation of `O(4)` by real matrices on the finite type `B`. Under `hC`
    (continuity), `hperm` (the permutations of the axes act by `D`), `hE` (the scaling of the axis
    `0` of every member has limits of bounded extensions) and `hR` (the one turn of cosine `3 / 5`
    acts by its matrix at the configurations under `r₁`): every `Q` of `O(4)` acts by `D Q` at
    every configuration of distinct points. -/
theorem o4_covariant_of_limits_in_one_direction
    (D : Matrix.orthogonalGroup (Fin 4) ℝ →* Matrix B B ℝ) (hD : Continuous D)
    {S : B → SpacetimeN k → ℝ} {r₁ ρ θ : ℝ} (hr₁ : 0 < r₁) (hρ : 0 < ρ)
    (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ∀ β, ContinuousOn (S β) {x : SpacetimeN k | Function.Injective x})
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (β : B) (x : SpacetimeN k), Function.Injective x →
      S β (o4EquivN k (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x) =
        ∑ γ, D (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) β γ * S γ x)
    (hE : ∀ β, LimitsAlongAxisZero ρ (S β))
    (hR : ∀ (β : B) (x : SpacetimeN k), Function.Injective x → (∀ i m, |x i m| < r₁) →
      S β (rotPlane (0 : Fin 4) 1 θ x) =
        ∑ γ, D (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) β γ * S γ x)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (β : B) {x : SpacetimeN k}
    (hx : Function.Injective x) :
    S β (o4EquivN k Q x) = ∑ γ, D Q β γ * S γ x := by
  have hP : ∀ (j : Fin 4) (β : B) (y : SpacetimeN k), Function.Injective y →
      S β y = ∑ γ, D (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm
        (Equiv.swap (0 : Fin 4) j))) β γ * S γ (permConf (Equiv.swap (0 : Fin 4) j) y) := by
    intro j β y hy
    have h := hperm (Equiv.swap (0 : Fin 4) j) β (permConf (Equiv.swap (0 : Fin 4) j) y)
      (injective_permConf _ hy)
    rwa [o4EquivN_ofPerm, permConf_swap_permConf_swap] at h
  have hrot : rot01Orthogonal (3 / 5) (4 / 5) (by norm_num) ∈ covarianceSubmonoid D S := by
    refine mem_covarianceSubmonoid.mpr fun β y hy ↦ ?_
    rw [o4EquivN_rot01Orthogonal (by norm_num) hcos hsin y]
    exact turn_of_family hr₁ hρ hcos hsin hC hE
      (P := fun j β γ ↦ D (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm
        (Equiv.swap (0 : Fin 4) j))) β γ) hP (hR β) hy
  have hM : covarianceSubmonoid D S = ⊤ :=
    closedSubmonoid_perm_and_rot01_eq_top (covarianceSubmonoid D S)
      (isClosed_covarianceSubmonoid hD hC) (fun σ ↦ mem_covarianceSubmonoid.mpr (hperm σ)) hrot
  have hQ : Q ∈ covarianceSubmonoid D S := by
    rw [hM]
    exact Submonoid.mem_top Q
  exact mem_covarianceSubmonoid.mp hQ β x hx

end Family

/-- **THE CONTROL**: one function and the trivial representation give the theorem on one
    function. -/
theorem o4_invariant_of_trivial_representation {k : ℕ} {S : SpacetimeN k → ℝ} {r₁ ρ θ : ℝ}
    (hr₁ : 0 < r₁) (hρ : 0 < ρ) (hcos : Real.cos θ = 3 / 5) (hsin : Real.sin θ = 4 / 5)
    (hC : ContinuousOn S {x : SpacetimeN k | Function.Injective x})
    (hperm : ∀ (σ : Equiv.Perm (Fin 4)) (x : SpacetimeN k), Function.Injective x →
      S (o4EquivN k (SignedPerm4.toOrthogonal (SignedPerm4.ofPerm σ)) x) = S x)
    (hE : ∀ x : SpacetimeN k, (Function.Injective fun i : Fin k ↦ x i 0) → ∀ T : ℝ,
      ∃ M : ℝ, ∀ w : ℝ, |w| ≤ T → ∃ F : ℕ → ℂ → ℂ,
        (∀ n, DifferentiableOn ℂ (F n) (window ρ T)) ∧
          (∀ n, ∀ z ∈ window ρ T, ‖F n z‖ ≤ M) ∧ ∀ s : ℝ, |s| < T →
            Tendsto (fun n ↦ F n s) atTop (𝓝 ((S (scaleCoord (0 : Fin 4) (Real.exp s)
              (scaleCoord (1 : Fin 4) (Real.exp w) x)) : ℝ) : ℂ)))
    (hR : ∀ x : SpacetimeN k, Function.Injective x → (∀ i m, |x i m| < r₁) →
      S (rotPlane (0 : Fin 4) 1 θ x) = S x)
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {x : SpacetimeN k} (hx : Function.Injective x) :
    S (o4EquivN k Q x) = S x := by
  have e : ∀ (P : Matrix.orthogonalGroup (Fin 4) ℝ) (y : SpacetimeN k),
      ∑ γ : Unit, (1 : Matrix.orthogonalGroup (Fin 4) ℝ →* Matrix Unit Unit ℝ) P () γ *
        (fun _ : Unit ↦ S) γ y = S y := fun P y ↦ by
    rw [Fintype.sum_unique, MonoidHom.one_apply]
    change (1 : Matrix Unit Unit ℝ) () () * S y = S y
    rw [Matrix.one_apply_eq, one_mul]
  have h := o4_covariant_of_limits_in_one_direction
    (1 : Matrix.orthogonalGroup (Fin 4) ℝ →* Matrix Unit Unit ℝ) continuous_const
    (S := fun _ : Unit ↦ S) hr₁ hρ hcos hsin (fun _ ↦ hC)
    (fun σ _ y hy ↦ (hperm σ y hy).trans (e _ y).symm) (fun _ ↦ hE)
    (fun _ y hy hs ↦ (hR y hy hs).trans (e _ y).symm) Q () hx
  exact h.trans (e Q x)

end

end Aperanton.O4CovarianceOfAFiniteFamily4D
