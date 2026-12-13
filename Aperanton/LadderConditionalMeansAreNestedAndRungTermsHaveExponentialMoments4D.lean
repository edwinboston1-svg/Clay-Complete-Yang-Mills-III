/-
  Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
  The conditional means of the ladder over a decreasing chain of sets of its links are a nested
  family of conditional means, so the rung terms of a function of the trajectory carry the
  exponential moment bounds of the abstract chain.
-/
import Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D
import Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# The ladder's conditional means are nested, and their rung terms have exponential moments

`LadderLinkSetConditionalMeanAndTowerRule4D` defines the conditional mean `trajCondExpect` of a
function of the trajectory over a set `P` of the ladder's links and proves its tower rule.
`ExponentialMomentsOfNestedMeansFromIncrementBounds4D` bounds exponential moments along a nested
family of conditional means with six properties. Here the six properties are proved for
`trajCondExpect` along a decreasing chain of sets of links.

* `trajCondExpect_add`, `trajCondExpect_const_mul`, `trajCondExpect_nonneg`: linearity and
  positivity on continuous functions.
* `trajCondExpect_of_patch_invariant`, `trajCondExpect_mul_of_patch_invariant`,
  `patch_invariant_of_fixed`: a function that does not read the links of `P` is fixed and pulls
  out; a fixed function does not read the links of `P`.
* `trajCondExpect_of_empty`: over the empty set the conditional mean is the function.
* `ladderMean`: the conditional mean as a linear map on continuous functions.
* `nestedCondMeans_ladderMean`: **the ladder's conditional means over a decreasing chain of sets
  of links are a nested family of conditional means.**
* `ladder_azuma_hoeffding`, `ladder_exp_moment_of_condVariances`,
  `ladder_exp_moment_of_geometric_condVariances`,
  `ladder_exp_abs_moment_of_geometric_condVariances`: the exponential moments of a function of
  the trajectory about its coarsest conditional mean, from bounds on its rung terms.
* `trajCondExpect_exp_le_of_bounded_rungTerms`: the Hoeffding form written on `trajCondExpect`
  itself, with the finest set empty.
-/

namespace Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D

open MeasureTheory Filter Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.RescaledOffDiagShellBound4D
open Aperanton.CovariantStapledBlockGauge4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVCurvedFibreAndCoarseCumulant4D
open Aperanton.ExteriorMeanJensenOntoLadderPyramid4D
open Aperanton.LadderLinkSetConditionalMeanAndTowerRule4D
open Aperanton.ExponentialMomentsOfNestedMeansFromIncrementBounds4D

noncomputable section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. One set of links -/

section OneSet

variable {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
  (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
  (P : TrajLink4D Nc r → Prop) [DecidablePred P] (V : Link4D Nc → G)

include hs in
/-- The integrand of the conditional mean is integrable over the links of the set. -/
lemma integrable_trajCond_integrand {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : Continuous Ψ)
    (ω : TrajLink4D Nc r → G) :
    Integrable (fun u_in : Subtype P → G ↦
      iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) * Ψ (patchTraj P u_in ω))
      (trajSetHaar G Nc r P) := by
  have : IsProbabilityMeasure (trajSetHaar G Nc r P) := by
    unfold trajSetHaar; infer_instance
  have hpatch : Continuous (fun u_in : Subtype P → G ↦ patchTraj P u_in ω) :=
    (continuous_patchTraj_pair G P).comp
      ((continuous_const : Continuous fun _ : Subtype P → G ↦ ω).prodMk continuous_id)
  exact (((continuous_iterTrajBoltzmann G hs aSeq β₀ Nc r V).comp hpatch).mul
    (hΨ.comp hpatch)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

include hs in
/-- The conditional mean is additive on continuous functions. -/
theorem trajCondExpect_add {Ψ₁ Ψ₂ : (TrajLink4D Nc r → G) → ℝ} (h₁ : Continuous Ψ₁)
    (h₂ : Continuous Ψ₂) (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ Ψ₁ ω' + Ψ₂ ω') V ω =
      trajCondExpect G s aSeq β₀ Nc r P Ψ₁ V ω + trajCondExpect G s aSeq β₀ Nc r P Ψ₂ V ω := by
  unfold trajCondExpect
  simp_rw [mul_add]
  rw [integral_add (integrable_trajCond_integrand G hs aSeq β₀ Nc r P V h₁ ω)
    (integrable_trajCond_integrand G hs aSeq β₀ Nc r P V h₂ ω), add_div]

omit [T2Space G] [SecondCountableTopology G] in
/-- The conditional mean commutes with a constant factor. -/
theorem trajCondExpect_const_mul (c : ℝ) (Ψ : (TrajLink4D Nc r → G) → ℝ)
    (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ c * Ψ ω') V ω =
      c * trajCondExpect G s aSeq β₀ Nc r P Ψ V ω := by
  unfold trajCondExpect
  have e : ∀ u_in : Subtype P → G,
      iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) * (c * Ψ (patchTraj P u_in ω)) =
      c * (iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) *
        Ψ (patchTraj P u_in ω)) := fun u_in ↦ by ring
  simp_rw [e]
  rw [integral_const_mul, mul_div_assoc]

include hs in
/-- The conditional mean of a non-negative function is not negative. -/
theorem trajCondExpect_nonneg {Ψ : (TrajLink4D Nc r → G) → ℝ} (hΨ : ∀ ω, 0 ≤ Ψ ω)
    (ω : TrajLink4D Nc r → G) : 0 ≤ trajCondExpect G s aSeq β₀ Nc r P Ψ V ω := by
  unfold trajCondExpect
  refine div_nonneg (integral_nonneg fun u_in ↦ mul_nonneg
    (iterTrajBoltzmann_pos G hs aSeq β₀ Nc r V _).le (hΨ _))
    (trajCondPartition_pos G hs aSeq β₀ Nc r P V ω).le

include hs in
/-- A function that does not read the links of the set is fixed by the conditional mean. -/
theorem trajCondExpect_of_patch_invariant {Ψ : (TrajLink4D Nc r → G) → ℝ}
    (hinv : ∀ (u_in : Subtype P → G) (ω : TrajLink4D Nc r → G), Ψ (patchTraj P u_in ω) = Ψ ω)
    (ω : TrajLink4D Nc r → G) : trajCondExpect G s aSeq β₀ Nc r P Ψ V ω = Ψ ω := by
  have hZ := trajCondPartition_pos G hs aSeq β₀ Nc r P V ω
  unfold trajCondExpect
  simp_rw [hinv]
  rw [integral_mul_const]
  exact mul_div_cancel_left₀ (Ψ ω) hZ.ne'

omit [T2Space G] [SecondCountableTopology G] in
/-- A factor that does not read the links of the set pulls out of the conditional mean. -/
theorem trajCondExpect_mul_of_patch_invariant {g : (TrajLink4D Nc r → G) → ℝ}
    (hinv : ∀ (u_in : Subtype P → G) (ω : TrajLink4D Nc r → G), g (patchTraj P u_in ω) = g ω)
    (f : (TrajLink4D Nc r → G) → ℝ) (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r P (fun ω' ↦ g ω' * f ω') V ω =
      g ω * trajCondExpect G s aSeq β₀ Nc r P f V ω := by
  unfold trajCondExpect
  have e : ∀ u_in : Subtype P → G,
      iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) *
        (g (patchTraj P u_in ω) * f (patchTraj P u_in ω)) =
      g ω * (iterTrajBoltzmann G s aSeq β₀ Nc r V (patchTraj P u_in ω) *
        f (patchTraj P u_in ω)) := fun u_in ↦ by rw [hinv]; ring
  simp_rw [e]
  rw [integral_const_mul, mul_div_assoc]

omit [T2Space G] [SecondCountableTopology G] in
/-- A function fixed by the conditional mean does not read the links of the set. -/
theorem patch_invariant_of_fixed {g : (TrajLink4D Nc r → G) → ℝ}
    (hfix : ∀ ω, trajCondExpect G s aSeq β₀ Nc r P g V ω = g ω)
    (u_in : Subtype P → G) (ω : TrajLink4D Nc r → G) : g (patchTraj P u_in ω) = g ω := by
  rw [← hfix (patchTraj P u_in ω), ← hfix ω]
  exact trajCondExpect_congr_off G s aSeq β₀ Nc r P g V
    (fun q hq ↦ patchTraj_of_neg P u_in ω hq)

include hs in
/-- Over the empty set of links the conditional mean is the function. -/
theorem trajCondExpect_of_empty (hP : ∀ q, ¬ P q) (Ψ : (TrajLink4D Nc r → G) → ℝ)
    (ω : TrajLink4D Nc r → G) : trajCondExpect G s aSeq β₀ Nc r P Ψ V ω = Ψ ω := by
  refine trajCondExpect_of_patch_invariant G hs aSeq β₀ Nc r P V (fun u_in ω' ↦ ?_) ω
  have : patchTraj P u_in ω' = ω' := funext fun q ↦ patchTraj_of_neg P u_in ω' (hP q)
  rw [this]

/-- The conditional mean over a set of the ladder's links, as a linear map on the continuous
functions of the trajectory. -/
def ladderMean : C(TrajLink4D Nc r → G, ℝ) →ₗ[ℝ] C(TrajLink4D Nc r → G, ℝ) where
  toFun Ψ := ⟨trajCondExpect G s aSeq β₀ Nc r P Ψ V,
    (continuous_trajCondExpect G hs aSeq β₀ Nc r P V Ψ.continuous).2⟩
  map_add' Ψ₁ Ψ₂ := by
    ext ω
    exact trajCondExpect_add G hs aSeq β₀ Nc r P V Ψ₁.continuous Ψ₂.continuous ω
  map_smul' c Ψ := by
    ext ω
    exact trajCondExpect_const_mul G aSeq β₀ Nc r P V c Ψ ω

@[simp] lemma ladderMean_apply (Ψ : C(TrajLink4D Nc r → G, ℝ)) (ω : TrajLink4D Nc r → G) :
    ladderMean G hs aSeq β₀ Nc r P V Ψ ω = trajCondExpect G s aSeq β₀ Nc r P Ψ V ω := rfl

end OneSet

/-! ## Part 2. A decreasing chain of sets of links -/

section Chain

variable {s : G → ℝ} (hs : Continuous s) (aSeq : ℕ → ℝ) (β₀ : ℝ)
  (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
  (P : ℕ → TrajLink4D Nc r → Prop) [∀ j, DecidablePred (P j)] (V : Link4D Nc → G)

/-- **THE LADDER'S CONDITIONAL MEANS ARE A NESTED FAMILY.** Over a decreasing chain of sets of
the ladder's links (the set of the level `0` the largest), the conditional means satisfy the six
properties of `NestedCondMeans`. -/
theorem nestedCondMeans_ladderMean
    (hP : ∀ i j : ℕ, i ≤ j → ∀ q : TrajLink4D Nc r, P j q → P i q) :
    NestedCondMeans (fun j : ℕ ↦ ladderMean G hs aSeq β₀ Nc r (P j) V) where
  nonneg := fun j f hf ω ↦ trajCondExpect_nonneg G hs aSeq β₀ Nc r (P j) V hf ω
  one := fun j ↦ by
    ext ω
    exact trajCondExpect_const G hs aSeq β₀ Nc r (P j) V ω 1
  pull := fun j g f hg ↦ by
    have hfix : ∀ ω, trajCondExpect G s aSeq β₀ Nc r (P j) g V ω = g ω :=
      fun ω ↦ DFunLike.congr_fun hg ω
    ext ω
    exact trajCondExpect_mul_of_patch_invariant G aSeq β₀ Nc r (P j) V
      (patch_invariant_of_fixed G aSeq β₀ Nc r (P j) V hfix) f ω
  fix_exp := fun j g t hg ↦ by
    have hfix : ∀ ω, trajCondExpect G s aSeq β₀ Nc r (P j) g V ω = g ω :=
      fun ω ↦ DFunLike.congr_fun hg ω
    ext ω
    refine trajCondExpect_of_patch_invariant G hs aSeq β₀ Nc r (P j) V (fun u_in ω' ↦ ?_) ω
    change Real.exp (t * g (patchTraj (P j) u_in ω')) = Real.exp (t * g ω')
    rw [patch_invariant_of_fixed G aSeq β₀ Nc r (P j) V hfix u_in ω']
  fix_of_le := fun {i j} hij f ↦ by
    ext ω
    refine trajCondExpect_of_patch_invariant G hs aSeq β₀ Nc r (P j) V (fun u_in ω' ↦ ?_) ω
    exact trajCondExpect_congr_off G s aSeq β₀ Nc r (P i) f V
      (fun q hq ↦ patchTraj_of_neg (P j) u_in ω' (fun hq' ↦ hq (hP i j hij q hq')))
  tower := fun {i j} hij f ↦ by
    ext ω
    exact trajCondExpect_tower G hs aSeq β₀ Nc r (P j) (P i) (hP i j hij) V f.continuous ω

variable (hP : ∀ i j : ℕ, i ≤ j → ∀ q : TrajLink4D Nc r, P j q → P i q)

include hP in
/-- **Azuma and Hoeffding on the ladder.** -/
theorem ladder_azuma_hoeffding (f : C(TrajLink4D Nc r → G, ℝ)) (c : ℕ → ℝ) (n : ℕ)
    (hc : ∀ j, j < n → ∀ ω,
      |(ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
        ladderMean G hs aSeq β₀ Nc r (P j) V f) ω| ≤ c j)
    (t : ℝ) (ω : TrajLink4D Nc r → G) :
    ladderMean G hs aSeq β₀ Nc r (P 0) V
      (expMul t (ladderMean G hs aSeq β₀ Nc r (P n) V f -
        ladderMean G hs aSeq β₀ Nc r (P 0) V f)) ω ≤
      Real.exp (t ^ 2 * (∑ j ∈ range n, c j ^ 2) / 2) :=
  azuma_hoeffding (nestedCondMeans_ladderMean G hs aSeq β₀ Nc r P V hP) f c n hc t ω

include hP in
/-- **Exponential moments on the ladder from conditional variances.** -/
theorem ladder_exp_moment_of_condVariances (f : C(TrajLink4D Nc r → G, ℝ)) {b : ℝ}
    (v : ℕ → ℝ) (n : ℕ)
    (hb : ∀ j, j < n → ∀ ω,
      |(ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
        ladderMean G hs aSeq β₀ Nc r (P j) V f) ω| ≤ b)
    (hv : ∀ j, j < n → ∀ ω,
      ladderMean G hs aSeq β₀ Nc r (P j) V
        ((ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
            ladderMean G hs aSeq β₀ Nc r (P j) V f) *
          (ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
            ladderMean G hs aSeq β₀ Nc r (P j) V f)) ω ≤ v j)
    {t : ℝ} (ht : |t| * b ≤ 1) (ω : TrajLink4D Nc r → G) :
    ladderMean G hs aSeq β₀ Nc r (P 0) V
      (expMul t (ladderMean G hs aSeq β₀ Nc r (P n) V f -
        ladderMean G hs aSeq β₀ Nc r (P 0) V f)) ω ≤
      Real.exp (t ^ 2 * ∑ j ∈ range n, v j) :=
  exp_moment_of_condVariances (nestedCondMeans_ladderMean G hs aSeq β₀ Nc r P V hP) f v n hb
    hv ht ω

include hP in
/-- **Exponential moments on the ladder from a geometric budget of conditional variances.** -/
theorem ladder_exp_moment_of_geometric_condVariances (f : C(TrajLink4D Nc r → G, ℝ))
    {b C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ)
    (hb : ∀ j, j < n → ∀ ω,
      |(ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
        ladderMean G hs aSeq β₀ Nc r (P j) V f) ω| ≤ b)
    (hv : ∀ j, j < n → ∀ ω,
      ladderMean G hs aSeq β₀ Nc r (P j) V
        ((ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
            ladderMean G hs aSeq β₀ Nc r (P j) V f) *
          (ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
            ladderMean G hs aSeq β₀ Nc r (P j) V f)) ω ≤ C * q ^ j)
    {t : ℝ} (ht : |t| * b ≤ 1) (ω : TrajLink4D Nc r → G) :
    ladderMean G hs aSeq β₀ Nc r (P 0) V
      (expMul t (ladderMean G hs aSeq β₀ Nc r (P n) V f -
        ladderMean G hs aSeq β₀ Nc r (P 0) V f)) ω ≤
      Real.exp (t ^ 2 * (C / (1 - q))) :=
  exp_moment_of_geometric_condVariances (nestedCondMeans_ladderMean G hs aSeq β₀ Nc r P V hP) f
    hC hq0 hq1 n hb hv ht ω

include hP in
/-- **The same for the absolute value on the ladder**, with the factor two. -/
theorem ladder_exp_abs_moment_of_geometric_condVariances (f : C(TrajLink4D Nc r → G, ℝ))
    {b C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ)
    (hb : ∀ j, j < n → ∀ ω,
      |(ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
        ladderMean G hs aSeq β₀ Nc r (P j) V f) ω| ≤ b)
    (hv : ∀ j, j < n → ∀ ω,
      ladderMean G hs aSeq β₀ Nc r (P j) V
        ((ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
            ladderMean G hs aSeq β₀ Nc r (P j) V f) *
          (ladderMean G hs aSeq β₀ Nc r (P (j + 1)) V f -
            ladderMean G hs aSeq β₀ Nc r (P j) V f)) ω ≤ C * q ^ j)
    {t : ℝ} (ht : |t| * b ≤ 1) (ω : TrajLink4D Nc r → G) :
    ladderMean G hs aSeq β₀ Nc r (P 0) V
      (expAbsMul t (ladderMean G hs aSeq β₀ Nc r (P n) V f -
        ladderMean G hs aSeq β₀ Nc r (P 0) V f)) ω ≤
      2 * Real.exp (t ^ 2 * (C / (1 - q))) :=
  exp_abs_moment_of_geometric_condVariances
    (nestedCondMeans_ladderMean G hs aSeq β₀ Nc r P V hP) f hC hq0 hq1 n hb hv ht ω

include hs hP in
/-- **The Hoeffding form on `trajCondExpect` itself**, with the finest set empty: for a
continuous function `Ψ` of the trajectory whose rung terms along the chain are bounded by `c j`,
the conditional mean over the largest set of `exp (t (Ψ − E₀ Ψ))` is at most
`exp (t² (∑ c j²) / 2)`. -/
theorem trajCondExpect_exp_le_of_bounded_rungTerms {Ψ : (TrajLink4D Nc r → G) → ℝ}
    (hΨ : Continuous Ψ) (c : ℕ → ℝ) (n : ℕ) (hn : ∀ q, ¬ P n q)
    (hc : ∀ j, j < n → ∀ ω,
      |trajCondExpect G s aSeq β₀ Nc r (P (j + 1)) Ψ V ω -
        trajCondExpect G s aSeq β₀ Nc r (P j) Ψ V ω| ≤ c j)
    (t : ℝ) (ω : TrajLink4D Nc r → G) :
    trajCondExpect G s aSeq β₀ Nc r (P 0)
      (fun ω' ↦ Real.exp (t * (Ψ ω' - trajCondExpect G s aSeq β₀ Nc r (P 0) Ψ V ω'))) V ω ≤
      Real.exp (t ^ 2 * (∑ j ∈ range n, c j ^ 2) / 2) := by
  have h := ladder_azuma_hoeffding G hs aSeq β₀ Nc r P V hP ⟨Ψ, hΨ⟩ c n hc t ω
  have e : (fun ω' ↦ Real.exp (t * (Ψ ω' - trajCondExpect G s aSeq β₀ Nc r (P 0) Ψ V ω'))) =
      ⇑(expMul t (ladderMean G hs aSeq β₀ Nc r (P n) V ⟨Ψ, hΨ⟩ -
        ladderMean G hs aSeq β₀ Nc r (P 0) V ⟨Ψ, hΨ⟩)) := by
    funext ω'
    rw [expMul_apply, ContinuousMap.sub_apply, ladderMean_apply, ladderMean_apply,
      ContinuousMap.coe_mk, trajCondExpect_of_empty G hs aSeq β₀ Nc r (P n) V hn Ψ ω']
  rw [e]
  exact h

end Chain

end

end Aperanton.LadderConditionalMeansAreNestedAndRungTermsHaveExponentialMoments4D
