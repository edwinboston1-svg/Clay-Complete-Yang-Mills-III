/-
  Aperanton.TestsCarriedByDistinctPointsAreLimitsOfSumsOfSeparatedTensors4D
  A smooth test of the outside statement of the continuum limit whose support is a compact set
  of configurations of distinct points is, in every seminorm of that statement, a limit of
  finite complex combinations of tensors of separated families.  A family of functionals with the
  linearity and the growth clause of that statement is therefore fixed on such tests by its
  values on the tensors of separated families, and the limit of the outside statement is there a
  limit of finite combinations of lattice moments.
-/
import Aperanton.ThePartialDerivativesOfTheOutsideStatementPassThroughSumsAndConvolutions4D

set_option linter.style.header false
set_option autoImplicit false

/-!
# Tests carried by distinct points are limits of sums of separated tensors

## What it proves
* `SepSpan n`: the complex span of the tensors `WilsonOS.tensor f` of the separated families.
* `DT0` (`exists_span_pureProd_near`, `exists_pureSpan_near`): on a compact set of
  configurations a continuous function is uniformly a limit of finite combinations of products
  of continuous functions of the single points (the Stone–Weierstrass theorem for the algebra of
  the coordinates).
* `DT1` (`exists_sepSpan_near_local`, `exists_sepSpan_near`): FOR a test `H` carried by a compact
  set of configurations of distinct points, every order `k` and every `ε > 0`: some `G` in
  `SepSpan n` has `WilsonOS.seminorm k (H - G) ≤ ε`.
* `DT2` (`eq_on_carriedInj_of_eq_on_separated`): two families with the clauses of
  `WilsonOS.EuclideanAxioms` that agree on the tensors of the separated families agree on every
  test carried by a compact set of configurations of distinct points.
* `DT3` (`lattice_origin_of_carriedInj`): FROM the clauses of the outside statement for one limit
  `S`: for every such test `F` and every `ε > 0`, one finite complex combination of the lattice
  moments of separated families is, from some cutoff on, within `ε` of `S F`.

## Its use
With the passage from the tests carried by compact sets of distinct points to all flat tests,
the limit of the outside statement is fixed on every flat test by its lattice moments.

## From which hypotheses
`DT0`, `DT1`: none beyond the ones named.  `DT2`: the clauses `normalized`, `linear` and `growth`
of the two families.  `DT3`: `OutsideLimitData`, a hypothesis in this library.
-/

namespace Aperanton.OutsideDense

open Filter Topology Set MeasureTheory
open scoped ContDiff ENNReal Convolution
open YangMills YangMills.Wilson
open Aperanton.OutsideFlat Aperanton.OutsidePairing Aperanton.OutsideGrowth
open Aperanton.OutsideNonTrivial Aperanton.OutsideDerivatives Aperanton.OutsideGap

noncomputable section

variable {n : ℕ}

/-! ## Part 1. The span of the tensors of separated families -/

/-- The complex span of the tensors of the separated families. -/
def SepSpan (n : ℕ) : Submodule ℂ (WilsonOS.Test n) :=
  Submodule.span ℂ {G | ∃ f : Fin n → Point → ℝ, Separated f ∧ G = WilsonOS.tensor f}

theorem tensor_mem_sepSpan {f : Fin n → Point → ℝ} (hf : Separated f) :
    WilsonOS.tensor f ∈ SepSpan n :=
  Submodule.subset_span ⟨f, hf, rfl⟩

theorem carriedInj_of_mem_sepSpan {G : WilsonOS.Test n} (hG : G ∈ SepSpan n) : CarriedInj G := by
  refine Submodule.span_induction (p := fun G _ => CarriedInj G) ?_ ?_ ?_ ?_ hG
  · rintro G ⟨f, hf, rfl⟩
    exact carriedInj_tensor hf
  · exact carriedIn_zero _
  · intro A B _ _ hA hB
    exact hA.add hB
  · intro c A _ hA
    exact hA.smul c

/-! ## Part 2. The seminorm of sums, and its growth with the order -/

theorem seminorm_zero (k : ℕ) : WilsonOS.seminorm k (0 : WilsonOS.Test n) = 0 := by
  refine le_antisymm ?_ zero_le
  have h := seminorm_le_of_forall (k := k) (A := (0 : WilsonOS.Test n)) (B := 0) fun x α _ => by
    rw [partialDeriv_zero]
    simp
  simpa using h

theorem contDiff_sum_fn {ι : Type*} (s : Finset ι) (A : ι → WilsonOS.Test n)
    (hA : ∀ a ∈ s, ContDiff ℝ ∞ (A a)) : ContDiff ℝ ∞ (∑ a ∈ s, A a) := by
  have h : (∑ a ∈ s, A a) = fun x => ∑ a ∈ s, A a x := by
    funext x
    exact Finset.sum_apply x s A
  rw [h]
  exact ContDiff.sum fun a ha => hA a ha

theorem seminorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → WilsonOS.Test n) {k : ℕ}
    (hA : ∀ a ∈ s, ContDiff ℝ ∞ (A a)) :
    WilsonOS.seminorm k (∑ a ∈ s, A a) ≤ ∑ a ∈ s, WilsonOS.seminorm k (A a) := by
  classical
  revert hA
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty, Finset.sum_empty, seminorm_zero]
  · intro a s ha ih hA
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (seminorm_add_le (hA a (Finset.mem_insert_self a s))
      (contDiff_sum_fn s A fun b hb => hA b (Finset.mem_insert_of_mem hb))).trans ?_
    exact add_le_add le_rfl (ih fun b hb => hA b (Finset.mem_insert_of_mem hb))

/-- The seminorm grows with the order. -/
theorem seminorm_mono {k k' : ℕ} (hkk : k ≤ k') (A : WilsonOS.Test n) :
    WilsonOS.seminorm k A ≤ WilsonOS.seminorm k' A := by
  have hdef : WilsonOS.seminorm k A =
      ⨆ (x : WilsonOS.Config n) (α : WilsonOS.Index n) (_ : (∑ i, ∑ μ, α i μ) ≤ k),
        ENNReal.ofReal ((1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) *
          ‖WilsonOS.partialDeriv α A x‖) := rfl
  rw [hdef]
  refine iSup_le fun x => iSup_le fun α => iSup_le fun hα => ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_seminorm k' A x α (hα.trans hkk))
  have hbase : (1 : ℝ) ≤ 1 + ∑ i, ∑ μ, x i μ ^ 2 :=
    le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun μ _ => sq_nonneg _)
  have hexp : (k : ℝ) / 2 ≤ (k' : ℝ) / 2 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hkk) (by norm_num)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hbase hexp) (norm_nonneg _)

/-! ## Part 3. Products of functions of the single points, and the Stone–Weierstrass theorem -/

/-- The real functions of a configuration that are products of continuous functions of the
single points. -/
def PureProd (n : ℕ) : Set (WilsonOS.Config n → ℝ) :=
  {T | ∃ t : Fin n → Point → ℝ, (∀ i, Continuous (t i)) ∧ T = fun x => ∏ i, t i (x i)}

theorem one_mem_pureProd : (1 : WilsonOS.Config n → ℝ) ∈ PureProd n :=
  ⟨fun _ _ => 1, fun _ => continuous_const, by
    funext x
    simp⟩

theorem mul_mem_pureProd {T T' : WilsonOS.Config n → ℝ} (hT : T ∈ PureProd n)
    (hT' : T' ∈ PureProd n) : T * T' ∈ PureProd n := by
  obtain ⟨t, ht, rfl⟩ := hT
  obtain ⟨t', ht', rfl⟩ := hT'
  refine ⟨fun i p => t i p * t' i p, fun i => (ht i).mul (ht' i), ?_⟩
  funext x
  exact Finset.prod_mul_distrib.symm

theorem coord_mem_pureProd (i₀ : Fin n) (μ : Fin 4) :
    (fun x : WilsonOS.Config n => x i₀ μ) ∈ PureProd n := by
  classical
  refine ⟨fun i => if i = i₀ then fun p => p μ else fun _ => 1, fun i => ?_, ?_⟩
  · change Continuous (if i = i₀ then fun p : Point => p μ else fun _ => (1 : ℝ))
    split_ifs
    · exact continuous_apply μ
    · exact continuous_const
  · funext x
    rw [Finset.prod_eq_single i₀]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem mul_mem_span_pureProd {T T' : WilsonOS.Config n → ℝ}
    (hT : T ∈ Submodule.span ℝ (PureProd n)) (hT' : T' ∈ Submodule.span ℝ (PureProd n)) :
    T * T' ∈ Submodule.span ℝ (PureProd n) := by
  have h := Submodule.mul_mem_mul hT hT'
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem_pureProd ha hb

/-- **`DT0`, real form.** On a compact set of configurations a continuous real function is
uniformly a limit of finite combinations of products of continuous functions of the single
points. -/
theorem exists_span_pureProd_near {K : Set (WilsonOS.Config n)} (hK : IsCompact K)
    (h : WilsonOS.Config n → ℝ) (hh : Continuous h) {η : ℝ} (hη : 0 < η) :
    ∃ T ∈ Submodule.span ℝ (PureProd n), ∀ x ∈ K, |h x - T x| < η := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let coord : Fin n × Fin 4 → C(K, ℝ) := fun c =>
    ⟨fun x => (x : WilsonOS.Config n) c.1 c.2,
      (continuous_apply c.2).comp ((continuous_apply c.1).comp continuous_subtype_val)⟩
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ (Set.range coord)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : WilsonOS.Config n) ≠ y := fun e => hxy (Subtype.ext e)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    obtain ⟨μ, hμ⟩ := Function.ne_iff.mp hi
    exact ⟨_, ⟨coord (i, μ), Algebra.subset_adjoin ⟨(i, μ), rfl⟩, rfl⟩, hμ⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
    (fun x : K => h x) (hh.comp continuous_subtype_val) η hη
  have hrep : ∀ f ∈ A, ∃ T ∈ Submodule.span ℝ (PureProd n), ∀ x : K, f x = T x := by
    intro f hf
    refine Algebra.adjoin_induction
      (p := fun f _ => ∃ T ∈ Submodule.span ℝ (PureProd n), ∀ x : K, f x = T x)
      ?_ ?_ ?_ ?_ hf
    · rintro f ⟨c, rfl⟩
      exact ⟨fun x => x c.1 c.2, Submodule.subset_span (coord_mem_pureProd c.1 c.2),
        fun x => rfl⟩
    · intro r
      refine ⟨r • (1 : WilsonOS.Config n → ℝ),
        Submodule.smul_mem _ r (Submodule.subset_span one_mem_pureProd), fun x => ?_⟩
      simp
    · rintro f g _ _ ⟨T, hT, hfT⟩ ⟨T', hT', hgT⟩
      exact ⟨T + T', Submodule.add_mem _ hT hT', fun x => by
        rw [ContinuousMap.add_apply, Pi.add_apply, hfT x, hgT x]⟩
    · rintro f g _ _ ⟨T, hT, hfT⟩ ⟨T', hT', hgT⟩
      exact ⟨T * T', mul_mem_span_pureProd hT hT', fun x => by
        rw [ContinuousMap.mul_apply, Pi.mul_apply, hfT x, hgT x]⟩
  obtain ⟨T, hT, hgT⟩ := hrep g g.2
  refine ⟨T, hT, fun x hx => ?_⟩
  have h1 := hg ⟨x, hx⟩
  rw [Real.norm_eq_abs, hgT ⟨x, hx⟩] at h1
  rw [abs_sub_comm]
  exact h1

/-- The complex span of the products of continuous real functions of the single points. -/
def PureSpan (n : ℕ) : Submodule ℂ (WilsonOS.Test n) :=
  Submodule.span ℂ {W | ∃ t : Fin n → Point → ℝ, (∀ i, Continuous (t i)) ∧
    W = fun x => ((∏ i, t i (x i) : ℝ) : ℂ)}

theorem continuous_of_mem_pureSpan {W : WilsonOS.Test n} (hW : W ∈ PureSpan n) :
    Continuous W := by
  refine Submodule.span_induction (p := fun W _ => Continuous W) ?_ ?_ ?_ ?_ hW
  · rintro W ⟨t, ht, rfl⟩
    exact Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ =>
      (ht i).comp (continuous_apply i))
  · exact continuous_zero
  · intro A B _ _ hA hB
    exact hA.add hB
  · intro c A _ hA
    exact hA.const_smul c

theorem ofReal_mem_pureSpan {T : WilsonOS.Config n → ℝ}
    (hT : T ∈ Submodule.span ℝ (PureProd n)) : (fun x => (T x : ℂ)) ∈ PureSpan n := by
  refine Submodule.span_induction
    (p := fun T _ => (fun x => (T x : ℂ)) ∈ PureSpan n) ?_ ?_ ?_ ?_ hT
  · rintro T ⟨t, ht, rfl⟩
    exact Submodule.subset_span ⟨t, ht, rfl⟩
  · have h0 : (fun x : WilsonOS.Config n => (((0 : WilsonOS.Config n → ℝ) x : ℝ) : ℂ)) = 0 := by
      funext x
      simp
    rw [h0]
    exact Submodule.zero_mem _
  · intro A B _ _ hA hB
    have h0 : (fun x => (((A + B) x : ℝ) : ℂ)) = (fun x => (A x : ℂ)) + fun x => (B x : ℂ) := by
      funext x
      simp
    rw [h0]
    exact Submodule.add_mem _ hA hB
  · intro c A _ hA
    have h0 : (fun x => (((c • A) x : ℝ) : ℂ)) = (c : ℂ) • fun x => (A x : ℂ) := by
      funext x
      simp
    rw [h0]
    exact Submodule.smul_mem _ _ hA

/-- **`DT0`, complex form.** -/
theorem exists_pureSpan_near {K : Set (WilsonOS.Config n)} (hK : IsCompact K)
    {H : WilsonOS.Test n} (hH : Continuous H) {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ PureSpan n, ∀ x ∈ K, ‖H x - W x‖ < η := by
  obtain ⟨T₁, hT₁, h₁⟩ := exists_span_pureProd_near hK (fun x => (H x).re)
    (Complex.continuous_re.comp hH) (half_pos hη)
  obtain ⟨T₂, hT₂, h₂⟩ := exists_span_pureProd_near hK (fun x => (H x).im)
    (Complex.continuous_im.comp hH) (half_pos hη)
  refine ⟨(fun x => (T₁ x : ℂ)) + Complex.I • fun x => (T₂ x : ℂ),
    Submodule.add_mem _ (ofReal_mem_pureSpan hT₁)
      (Submodule.smul_mem _ _ (ofReal_mem_pureSpan hT₂)), fun x hx => ?_⟩
  have hre : (H x - ((fun x => (T₁ x : ℂ)) + Complex.I • fun x => (T₂ x : ℂ)) x).re =
      (H x).re - T₁ x := by
    simp
  have him : (H x - ((fun x => (T₁ x : ℂ)) + Complex.I • fun x => (T₂ x : ℂ)) x).im =
      (H x).im - T₂ x := by
    simp
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [hre, him, ← add_halves η]
  exact add_lt_add (h₁ x hx) (h₂ x hx)

/-! ## Part 4. The mollified products are tensors of separated families -/

theorem cv_add_left {u₁ u₂ k : WilsonOS.Test n} (h₁ : Continuous u₁) (h₂ : Continuous u₂)
    (hk : Continuous k) (hck : HasCompactSupport k) : cv (u₁ + u₂) k = cv u₁ k + cv u₂ k := by
  funext x
  rw [Pi.add_apply, cv_apply, cv_apply, cv_apply,
    ← integral_add (integrable_cv_term h₁ hk hck x) (integrable_cv_term h₂ hk hck x)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change (u₁ t + u₂ t) * k (x - t) = u₁ t * k (x - t) + u₂ t * k (x - t)
  ring

theorem cv_smul_left (c : ℂ) (u k : WilsonOS.Test n) : cv (c • u) k = c • cv u k := by
  funext x
  rw [Pi.smul_apply, cv_apply, cv_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change c • u t * k (x - t) = c * (u t * k (x - t))
  rw [smul_eq_mul, mul_assoc]

/-- The data of the local construction: bumps `θ i` around the points of one configuration
`x₀` whose points are `6 r` apart, and one bump `ψ` of radius `δ ≤ r` at the origin. -/
structure LocalData (x₀ : WilsonOS.Config n) (r δ : ℝ) (θ : Fin n → Point → ℝ)
    (ψ : Point → ℝ) : Prop where
  hr : 0 < r
  hδ : 0 < δ
  hδr : δ ≤ r
  hsep : ∀ i j, i ≠ j → 6 * r < dist (x₀ i) (x₀ j)
  hθc : ∀ i, Continuous (θ i)
  hθs : ∀ i p, θ i p ≠ 0 → dist p (x₀ i) < 2 * r
  hψ : ContDiff ℝ ∞ ψ
  hψs : ∀ p, ψ p ≠ 0 → ‖p‖ < δ

theorem LocalData.hasCompactSupport_ψ {x₀ : WilsonOS.Config n} {r δ : ℝ}
    {θ : Fin n → Point → ℝ} {ψ : Point → ℝ} (D : LocalData x₀ r δ θ ψ) :
    HasCompactSupport ψ :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Point) δ) (isClosed_tsupport _)
    (closure_minimal (fun p hp => mem_closedBall_zero_iff.mpr (D.hψs p hp).le)
      Metric.isClosed_closedBall)

theorem LocalData.continuous_Ψ {x₀ : WilsonOS.Config n} {r δ : ℝ}
    {θ : Fin n → Point → ℝ} {ψ : Point → ℝ} (D : LocalData x₀ r δ θ ψ) :
    Continuous fun z : WilsonOS.Config n => ((prodBump ψ z : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (contDiff_prodBump D.hψ).continuous

theorem LocalData.hasCompactSupport_Ψ {x₀ : WilsonOS.Config n} {r δ : ℝ}
    {θ : Fin n → Point → ℝ} {ψ : Point → ℝ} (D : LocalData x₀ r δ θ ψ) :
    HasCompactSupport fun z : WilsonOS.Config n => ((prodBump ψ z : ℝ) : ℂ) :=
  hasCompactSupport_of_zero (hasCompactSupport_prodBump D.hδ D.hψs) fun z hz => by
    rw [hz, Complex.ofReal_zero]

theorem LocalData.continuous_Θ {x₀ : WilsonOS.Config n} {r δ : ℝ}
    {θ : Fin n → Point → ℝ} {ψ : Point → ℝ} (D : LocalData x₀ r δ θ ψ) :
    Continuous fun x : WilsonOS.Config n => ((∏ i, θ i (x i) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_finsetProd _ fun i _ =>
    (D.hθc i).comp (continuous_apply i))

/-- The mollified product of bumps times a product of continuous functions of the single points
is the tensor of a separated family. -/
theorem LocalData.mol_pure_mem {x₀ : WilsonOS.Config n} {r δ : ℝ}
    {θ : Fin n → Point → ℝ} {ψ : Point → ℝ} (D : LocalData x₀ r δ θ ψ)
    {t : Fin n → Point → ℝ} (ht : ∀ i, Continuous (t i)) :
    cv (fun x => ((∏ i, θ i (x i) : ℝ) : ℂ) * ((∏ i, t i (x i) : ℝ) : ℂ))
      (fun z => ((prodBump ψ z : ℝ) : ℂ)) ∈ SepSpan n := by
  set a : Fin n → Point → ℝ := fun i p => θ i p * t i p with ha
  set f : Fin n → Point → ℝ := fun i p => ∫ s, a i s * ψ (p - s) with hf
  have hfun : (fun x : WilsonOS.Config n =>
      ((∏ i, θ i (x i) : ℝ) : ℂ) * ((∏ i, t i (x i) : ℝ) : ℂ)) =
      fun x => ((∏ i, a i (x i) : ℝ) : ℂ) := by
    funext x
    rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  have hten : cv (fun x : WilsonOS.Config n => ((∏ i, a i (x i) : ℝ) : ℂ))
      (fun z => ((prodBump ψ z : ℝ) : ℂ)) = WilsonOS.tensor f := by
    funext x
    rw [cv_prod]
    unfold WilsonOS.tensor
    rw [Complex.ofReal_prod]
  rw [hfun, hten]
  refine tensor_mem_sepSpan ⟨fun i => ?_, fun i j hij => ?_⟩
  · have hac : Continuous (a i) := (D.hθc i).mul (ht i)
    have has : HasCompactSupport (a i) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (x₀ i) (2 * r)) (isClosed_tsupport _)
        (closure_minimal (fun p hp => Metric.mem_closedBall.mpr
          (D.hθs i p fun h0 => hp (by
            change θ i p * t i p = 0
            rw [h0, zero_mul])).le) Metric.isClosed_closedBall)
    have hfi : f i = (a i ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure Point)] ψ) := rfl
    rw [hfi]
    exact ⟨D.hasCompactSupport_ψ.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
        hac.locallyIntegrable D.hψ,
      has.convolution (ContinuousLinearMap.mul ℝ ℝ) D.hasCompactSupport_ψ⟩
  · have hts : ∀ l : Fin n, tsupport (f l) ⊆ Metric.closedBall (x₀ l) (3 * r) := by
      intro l
      refine closure_minimal (fun p hp => ?_) Metric.isClosed_closedBall
      have hfl : f l = (a l ⋆[ContinuousLinearMap.mul ℝ ℝ, (volume : Measure Point)] ψ) := rfl
      rw [hfl] at hp
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ :=
        Set.mem_add.mp (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hp)
      have h1 : dist p₁ (x₀ l) < 2 * r := D.hθs l p₁ fun h0 => hp₁ (by
        change θ l p₁ * t l p₁ = 0
        rw [h0, zero_mul])
      have h2 : ‖p₂‖ < δ := D.hψs p₂ hp₂
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h3 : p₁ + p₂ - x₀ l = (p₁ - x₀ l) + p₂ := by abel
      rw [h3]
      rw [dist_eq_norm] at h1
      have := norm_add_le (p₁ - x₀ l) p₂
      have := D.hδr
      linarith
    exact (Metric.closedBall_disjoint_closedBall (by linarith [D.hsep i j hij])).mono (hts i)
      (hts j)

/-- The mollified product of bumps times a member of `PureSpan` is in `SepSpan`. -/
theorem LocalData.mol_mem {x₀ : WilsonOS.Config n} {r δ : ℝ}
    {θ : Fin n → Point → ℝ} {ψ : Point → ℝ} (D : LocalData x₀ r δ θ ψ)
    {W : WilsonOS.Test n} (hW : W ∈ PureSpan n) :
    cv (fun x => ((∏ i, θ i (x i) : ℝ) : ℂ) * W x)
      (fun z => ((prodBump ψ z : ℝ) : ℂ)) ∈ SepSpan n := by
  refine Submodule.span_induction
    (p := fun W _ => cv (fun x => ((∏ i, θ i (x i) : ℝ) : ℂ) * W x)
      (fun z => ((prodBump ψ z : ℝ) : ℂ)) ∈ SepSpan n) ?_ ?_ ?_ ?_ hW
  · rintro W ⟨t, ht, rfl⟩
    exact D.mol_pure_mem ht
  · have h0 : cv (fun x : WilsonOS.Config n =>
        ((∏ i, θ i (x i) : ℝ) : ℂ) * (0 : WilsonOS.Test n) x)
        (fun z => ((prodBump ψ z : ℝ) : ℂ)) = 0 := by
      funext x
      rw [cv_apply]
      simp
    rw [h0]
    exact Submodule.zero_mem _
  · intro A B hA hB ihA ihB
    have h0 : (fun x : WilsonOS.Config n => ((∏ i, θ i (x i) : ℝ) : ℂ) * (A + B) x) =
        (fun x => ((∏ i, θ i (x i) : ℝ) : ℂ) * A x) +
          fun x => ((∏ i, θ i (x i) : ℝ) : ℂ) * B x := by
      funext x
      change ((∏ i, θ i (x i) : ℝ) : ℂ) * (A x + B x) = _
      rw [mul_add]
      rfl
    rw [h0, cv_add_left (u₁ := fun x : WilsonOS.Config n => ((∏ i, θ i (x i) : ℝ) : ℂ) * A x)
      (u₂ := fun x : WilsonOS.Config n => ((∏ i, θ i (x i) : ℝ) : ℂ) * B x)
      (D.continuous_Θ.mul (continuous_of_mem_pureSpan hA))
      (D.continuous_Θ.mul (continuous_of_mem_pureSpan hB)) D.continuous_Ψ D.hasCompactSupport_Ψ]
    exact Submodule.add_mem _ ihA ihB
  · intro c A _ ihA
    have h0 : (fun x : WilsonOS.Config n => ((∏ i, θ i (x i) : ℝ) : ℂ) * (c • A) x) =
        c • fun x => ((∏ i, θ i (x i) : ℝ) : ℂ) * A x := by
      funext x
      change ((∏ i, θ i (x i) : ℝ) : ℂ) * (c * A x) = c * (((∏ i, θ i (x i) : ℝ) : ℂ) * A x)
      ring
    rw [h0, cv_smul_left]
    exact Submodule.smul_mem _ _ ihA

/-! ## Part 5. The estimate -/

/-- The seminorm of the difference between a smooth test of compact support and the convolution
of a continuous function `u` with a nonnegative smooth function of integral one. -/
theorem seminorm_sub_cv_le {H u : WilsonOS.Test n} (hH : ContDiff ℝ ∞ H)
    (hHc : HasCompactSupport H) (hu : Continuous u) {Ψ : WilsonOS.Config n → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hΨs : HasCompactSupport Ψ) (hΨ0 : ∀ z, 0 ≤ Ψ z)
    (hΨ1 : ∫ z, Ψ z = 1) {δ : ℝ} (hsupp : ∀ z, Ψ z ≠ 0 → ‖z‖ < δ) {k : ℕ}
    {W0 e₁ η I : ℝ} (hW0 : 0 ≤ W0) (he₁ : 0 ≤ e₁) (hI : 0 ≤ I)
    (hosc : ∀ α : WilsonOS.Index n, (∑ i, ∑ μ, α i μ) ≤ k → ∀ x t : WilsonOS.Config n,
      ‖x - t‖ < δ → ‖WilsonOS.partialDeriv α H x - WilsonOS.partialDeriv α H t‖ ≤ e₁)
    (hη : ∀ t, ‖H t - u t‖ ≤ η)
    (hIb : ∀ α : WilsonOS.Index n, (∑ i, ∑ μ, α i μ) ≤ k →
      ∫ t, ‖WilsonOS.partialDeriv α (fun z => (Ψ z : ℂ)) t‖ ≤ I)
    {B : Set (WilsonOS.Config n)}
    (hB : ∀ x, x ∉ B → ∀ α : WilsonOS.Index n,
      WilsonOS.partialDeriv α (H - cv u (fun z => (Ψ z : ℂ))) x = 0)
    (hwB : ∀ x ∈ B, (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) ≤ W0) :
    WilsonOS.seminorm k (H - cv u (fun z => (Ψ z : ℂ))) ≤
      ENNReal.ofReal (W0 * (e₁ + η * I)) := by
  have hΨc : ContDiff ℝ ∞ fun z : WilsonOS.Config n => (Ψ z : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hΨ
  have hΨcs : HasCompactSupport fun z : WilsonOS.Config n => (Ψ z : ℂ) :=
    hasCompactSupport_of_zero hΨs fun z hz => by rw [hz, Complex.ofReal_zero]
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0)
  have hG : ContDiff ℝ ∞ (cv u (fun z => (Ψ z : ℂ))) :=
    hΨcs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hu.locallyIntegrable hΨc
  refine seminorm_le_of_forall fun x α hα => ?_
  have hw0 : 0 ≤ (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) := by positivity
  have hrhs : 0 ≤ W0 * (e₁ + η * I) :=
    mul_nonneg hW0 (add_nonneg he₁ (mul_nonneg hη0 hI))
  by_cases hx : x ∈ B
  · have hdΨ : ContDiff ℝ ∞ (WilsonOS.partialDeriv α fun z => (Ψ z : ℂ)) :=
      contDiff_partialDeriv α hΨc
    have hdΨs : HasCompactSupport (WilsonOS.partialDeriv α fun z => (Ψ z : ℂ)) :=
      IsCompact.of_isClosed_subset hΨcs.isCompact (isClosed_tsupport _)
        (tsupport_partialDeriv_subset α hΨc)
    have hdH : ContDiff ℝ ∞ (WilsonOS.partialDeriv α H) := contDiff_partialDeriv α hH
    have key : cv (WilsonOS.partialDeriv α H) (fun z => (Ψ z : ℂ)) =
        cv H (WilsonOS.partialDeriv α fun z => (Ψ z : ℂ)) := by
      rw [cv_comm (WilsonOS.partialDeriv α H) (fun z => (Ψ z : ℂ)),
        ← partialDeriv_cv hΨc.continuous hH hHc α, cv_comm (fun z => (Ψ z : ℂ)) H,
        partialDeriv_cv hH.continuous hΨc hΨcs α]
    have hsplit : WilsonOS.partialDeriv α (H - cv u (fun z => (Ψ z : ℂ))) x =
        (WilsonOS.partialDeriv α H x -
            cv (WilsonOS.partialDeriv α H) (fun z => (Ψ z : ℂ)) x) +
          cv (H - u) (WilsonOS.partialDeriv α fun z => (Ψ z : ℂ)) x := by
      rw [partialDeriv_sub α hH hG, partialDeriv_cv hu hΨc hΨcs α, key,
        cv_sub hH.continuous hu hdΨ.continuous hdΨs]
      simp only [Pi.sub_apply]
      ring
    have hb1 : ‖WilsonOS.partialDeriv α H x -
        cv (WilsonOS.partialDeriv α H) (fun z => (Ψ z : ℂ)) x‖ ≤ e₁ :=
      norm_sub_cv_le hdH.continuous hΨ.continuous hΨs hΨ0 hΨ1 hsupp x
        fun t ht => hosc α hα x t ht
    have hb2 : ‖cv (H - u) (WilsonOS.partialDeriv α fun z => (Ψ z : ℂ)) x‖ ≤ η * I :=
      (norm_cv_le (fun t => hη t) hdΨ.continuous hdΨs x).trans
        (mul_le_mul_of_nonneg_left (hIb α hα) hη0)
    have hnorm : ‖WilsonOS.partialDeriv α (H - cv u (fun z => (Ψ z : ℂ))) x‖ ≤ e₁ + η * I := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
    exact mul_le_mul (hwB x hx) hnorm (norm_nonneg _) hW0
  · rw [hB x hx α, norm_zero, mul_zero]
    exact hrhs

/-- The smallest of finitely many positive radii. -/
theorem exists_pos_forall_finset {ι : Type*} (t : Finset ι) {P : ι → ℝ → Prop}
    (hmono : ∀ i (d d' : ℝ), 0 < d' → d' ≤ d → P i d → P i d')
    (h : ∀ i ∈ t, ∃ d, 0 < d ∧ P i d) {r : ℝ} (hr : 0 < r) :
    ∃ d, 0 < d ∧ d ≤ r ∧ ∀ i ∈ t, P i d := by
  classical
  revert h
  refine Finset.induction_on t ?_ ?_
  · intro _
    exact ⟨r, hr, le_rfl, fun i hi => by simp at hi⟩
  · intro a s _ ih h
    obtain ⟨d, hd, hdr, hP⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨da, hda, hPa⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨min d da, lt_min hd hda, (min_le_left _ _).trans hdr, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with hia | his
    · rw [hia]
      exact hmono a da _ (lt_min hd hda) (min_le_right _ _) hPa
    · exact hmono i d _ (lt_min hd hda) (min_le_left _ _) (hP i his)

/-- **`DT1`, local form.** A smooth test carried by a ball of radius `r` around a configuration
whose points are `6 r` apart is a limit of members of `SepSpan`. -/
theorem exists_sepSpan_near_local {x₀ : WilsonOS.Config n} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j, i ≠ j → 6 * r < dist (x₀ i) (x₀ j)) {H : WilsonOS.Test n}
    (hH : ContDiff ℝ ∞ H) (hHs : tsupport H ⊆ Metric.closedBall x₀ r) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ G ∈ SepSpan n, WilsonOS.seminorm k (H - G) ≤ ENNReal.ofReal ε := by
  classical
  have hHc : HasCompactSupport H :=
    IsCompact.of_isClosed_subset (isCompact_closedBall x₀ r) (isClosed_tsupport H) hHs
  -- the weight on the ball of radius `3 r`
  have hwcont : Continuous fun x : WilsonOS.Config n =>
      (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) := by
    refine Continuous.rpow_const ?_ fun x => Or.inr (by positivity)
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun μ _ => ((continuous_apply μ).comp (continuous_apply i)).pow 2)
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall x₀ (3 * r)).exists_bound_of_continuousOn
    hwcont.continuousOn
  have hW0 : (0 : ℝ) < max C0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hW0b : ∀ x ∈ Metric.closedBall x₀ (3 * r),
      (1 + ∑ i, ∑ μ, x i μ ^ 2) ^ ((k : ℝ) / 2) ≤ max C0 1 := by
    intro x hx
    have h := hC0 x hx
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  -- the indices of order at most `k`
  have hfin := finite_index_le n k
  have hmem : ∀ α : WilsonOS.Index n, (∑ i, ∑ μ, α i μ) ≤ k → α ∈ hfin.toFinset := fun α hα =>
    hfin.mem_toFinset.mpr hα
  -- one radius of uniform continuity for the derivatives of `H`
  have he1 : 0 < ε / (2 * max C0 1) := by positivity
  obtain ⟨δ, hδ, hδr, hosc⟩ := exists_pos_forall_finset hfin.toFinset
    (P := fun α d => ∀ x t : WilsonOS.Config n, ‖x - t‖ < d →
      ‖WilsonOS.partialDeriv α H x - WilsonOS.partialDeriv α H t‖ ≤ ε / (2 * max C0 1))
    (fun α d d' _ hd' hP x t hxt => hP x t (hxt.trans_le hd'))
    (fun α _ => by
      have hcs : HasCompactSupport (WilsonOS.partialDeriv α H) :=
        IsCompact.of_isClosed_subset hHc.isCompact (isClosed_tsupport _)
          (tsupport_partialDeriv_subset α hH)
      have huc := hcs.uniformContinuous_of_continuous (contDiff_partialDeriv α hH).continuous
      obtain ⟨d, hd, hdP⟩ := Metric.uniformContinuous_iff.mp huc _ he1
      refine ⟨d, hd, fun x t hxt => ?_⟩
      have h := hdP (a := x) (b := t) (by rwa [dist_eq_norm])
      rw [dist_eq_norm] at h
      exact h.le) hr
  -- the bumps
  let φ : ContDiffBump (0 : Point) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let θb : ∀ i : Fin n, ContDiffBump (x₀ i) := fun i => ⟨r, 2 * r, hr, by linarith⟩
  have hψs : ∀ p, φ.normed volume p ≠ 0 → ‖p‖ < δ := by
    intro p hp
    have hmemp : p ∈ Function.support (φ.normed volume) := hp
    rw [φ.support_normed_eq] at hmemp
    exact mem_ball_zero_iff.mp hmemp
  have hθs : ∀ i p, (θb i : Point → ℝ) p ≠ 0 → dist p (x₀ i) < 2 * r := by
    intro i p hp
    have hmemp : p ∈ Function.support (θb i : Point → ℝ) := hp
    rw [(θb i).support_eq] at hmemp
    exact Metric.mem_ball.mp hmemp
  have D : LocalData x₀ r δ (fun i => (θb i : Point → ℝ)) (φ.normed volume) :=
    ⟨hr, hδ, hδr, hsep, fun i => (θb i).continuous, hθs, φ.contDiff_normed, hψs⟩
  have hΨ : ContDiff ℝ ∞ (prodBump (n := n) (φ.normed volume)) := contDiff_prodBump D.hψ
  have hΨs : HasCompactSupport (prodBump (n := n) (φ.normed volume)) :=
    hasCompactSupport_prodBump hδ hψs
  have hΨ0 : ∀ z : WilsonOS.Config n, 0 ≤ prodBump (φ.normed volume) z :=
    prodBump_nonneg fun p => φ.nonneg_normed p
  have hΨ1 : ∫ z : WilsonOS.Config n, prodBump (φ.normed volume) z = 1 :=
    integral_prodBump φ.integral_normed
  have hΨsupp : ∀ z : WilsonOS.Config n, prodBump (φ.normed volume) z ≠ 0 → ‖z‖ < δ :=
    fun z hz => norm_lt_of_prodBump_ne_zero hδ hψs hz
  -- the integrals of the derivatives of the bump
  have hI0 : 0 ≤ ∑ α ∈ hfin.toFinset,
      ∫ t, ‖WilsonOS.partialDeriv α
        (fun z : WilsonOS.Config n => ((prodBump (φ.normed volume) z : ℝ) : ℂ)) t‖ :=
    Finset.sum_nonneg fun α _ => integral_nonneg fun t => norm_nonneg _
  have hIpos : 0 < 1 + ∑ α ∈ hfin.toFinset,
      ∫ t, ‖WilsonOS.partialDeriv α
        (fun z : WilsonOS.Config n => ((prodBump (φ.normed volume) z : ℝ) : ℂ)) t‖ := by
    linarith
  -- the uniform approximation
  have hηpos : 0 < ε / (2 * max C0 1 * (1 + ∑ α ∈ hfin.toFinset,
      ∫ t, ‖WilsonOS.partialDeriv α
        (fun z : WilsonOS.Config n => ((prodBump (φ.normed volume) z : ℝ) : ℂ)) t‖)) := by
    positivity
  obtain ⟨W, hW, hWn⟩ := exists_pureSpan_near (isCompact_closedBall x₀ (2 * r)) hH.continuous
    hηpos
  have hWc : Continuous W := continuous_of_mem_pureSpan hW
  -- the product of the bumps around the points
  have hΘ0 : ∀ x : WilsonOS.Config n, 0 ≤ ∏ i, (θb i : Point → ℝ) (x i) := fun x =>
    Finset.prod_nonneg fun i _ => (θb i).nonneg
  have hΘ1 : ∀ x : WilsonOS.Config n, ∏ i, (θb i : Point → ℝ) (x i) ≤ 1 := fun x =>
    Finset.prod_le_one₀ (fun i _ => (θb i).nonneg) fun i _ => (θb i).le_one
  have hΘone : ∀ x ∈ Metric.closedBall x₀ r, ∏ i, (θb i : Point → ℝ) (x i) = 1 := by
    intro x hx
    refine Finset.prod_eq_one fun i _ => (θb i).one_of_mem_closedBall ?_
    exact Metric.mem_closedBall.mpr ((dist_le_pi_dist x x₀ i).trans (Metric.mem_closedBall.mp hx))
  have hΘball : ∀ x : WilsonOS.Config n, ∏ i, (θb i : Point → ℝ) (x i) ≠ 0 →
      x ∈ Metric.ball x₀ (2 * r) := by
    intro x h0
    rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)]
    intro i
    refine hθs i (x i) fun hz => h0 ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  have hu : Continuous fun x : WilsonOS.Config n =>
      ((∏ i, (θb i : Point → ℝ) (x i) : ℝ) : ℂ) * W x := D.continuous_Θ.mul hWc
  -- the bound of `H - Θ W`
  have hη : ∀ t : WilsonOS.Config n,
      ‖H t - ((∏ i, (θb i : Point → ℝ) (t i) : ℝ) : ℂ) * W t‖ ≤
        ε / (2 * max C0 1 * (1 + ∑ α ∈ hfin.toFinset,
          ∫ t, ‖WilsonOS.partialDeriv α
            (fun z : WilsonOS.Config n => ((prodBump (φ.normed volume) z : ℝ) : ℂ)) t‖)) := by
    intro t
    by_cases ht : t ∈ Metric.closedBall x₀ r
    · rw [hΘone t ht, Complex.ofReal_one, one_mul]
      exact (hWn t (Metric.closedBall_subset_closedBall (by linarith) ht)).le
    · have hH0 : H t = 0 := image_eq_zero_of_notMem_tsupport fun hmemt => ht (hHs hmemt)
      rw [hH0, zero_sub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hΘ0 t)]
      by_cases hz : ∏ i, (θb i : Point → ℝ) (t i) = 0
      · rw [hz, zero_mul]
        exact hηpos.le
      · have hWt := hWn t (Metric.ball_subset_closedBall (hΘball t hz))
        rw [hH0, zero_sub, norm_neg] at hWt
        calc (∏ i, (θb i : Point → ℝ) (t i)) * ‖W t‖ ≤ 1 * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (hΘ1 t) (norm_nonneg _)
          _ = ‖W t‖ := one_mul _
          _ ≤ _ := hWt.le
  -- the support of the difference
  have hsuppG : ∀ y : WilsonOS.Config n,
      cv (fun x : WilsonOS.Config n => ((∏ i, (θb i : Point → ℝ) (x i) : ℝ) : ℂ) * W x)
        (fun z => ((prodBump (φ.normed volume) z : ℝ) : ℂ)) y ≠ 0 →
      y ∈ Metric.closedBall x₀ (3 * r) := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp
      (support_convolution_subset (ContinuousLinearMap.mul ℝ ℂ) hy)
    have ha' : ∏ i, (θb i : Point → ℝ) (a i) ≠ 0 := fun h0 => ha (by
      change ((∏ i, (θb i : Point → ℝ) (a i) : ℝ) : ℂ) * W a = 0
      rw [h0, Complex.ofReal_zero, zero_mul])
    have hb' : prodBump (φ.normed volume) b ≠ 0 := fun h0 => hb (by
      change ((prodBump (φ.normed volume) b : ℝ) : ℂ) = 0
      rw [h0, Complex.ofReal_zero])
    have h1 := Metric.mem_ball.mp (hΘball a ha')
    have h2 := hΨsupp b hb'
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h3 : a + b - x₀ = (a - x₀) + b := by abel
    rw [h3]
    rw [dist_eq_norm] at h1
    have := norm_add_le (a - x₀) b
    linarith
  have hB : ∀ x, x ∉ Metric.closedBall x₀ (3 * r) → ∀ α : WilsonOS.Index n,
      WilsonOS.partialDeriv α (H - cv (fun x : WilsonOS.Config n =>
        ((∏ i, (θb i : Point → ℝ) (x i) : ℝ) : ℂ) * W x)
        (fun z => ((prodBump (φ.normed volume) z : ℝ) : ℂ))) x = 0 := by
    intro x hx α
    have hGs : ContDiff ℝ ∞ (cv (fun x : WilsonOS.Config n =>
        ((∏ i, (θb i : Point → ℝ) (x i) : ℝ) : ℂ) * W x)
        (fun z => ((prodBump (φ.normed volume) z : ℝ) : ℂ))) :=
      D.hasCompactSupport_Ψ.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
        hu.locallyIntegrable (Complex.ofRealCLM.contDiff.comp hΨ)
    refine image_eq_zero_of_notMem_tsupport fun hmemx => hx ?_
    have hsub : tsupport (H - cv (fun x : WilsonOS.Config n =>
        ((∏ i, (θb i : Point → ℝ) (x i) : ℝ) : ℂ) * W x)
        (fun z => ((prodBump (φ.normed volume) z : ℝ) : ℂ))) ⊆
        Metric.closedBall x₀ (3 * r) := by
      refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
      by_contra hny
      apply hy
      have hHy : H y = 0 := image_eq_zero_of_notMem_tsupport fun hmemy =>
        hny (Metric.closedBall_subset_closedBall (by linarith) (hHs hmemy))
      have hGy : cv (fun x : WilsonOS.Config n =>
          ((∏ i, (θb i : Point → ℝ) (x i) : ℝ) : ℂ) * W x)
          (fun z => ((prodBump (φ.normed volume) z : ℝ) : ℂ)) y = 0 := by
        by_contra hne
        exact hny (hsuppG y hne)
      rw [Pi.sub_apply, hHy, hGy, sub_zero]
    exact hsub (tsupport_partialDeriv_subset α (hH.sub hGs) hmemx)
  refine ⟨_, D.mol_mem hW, ?_⟩
  have hfinal := seminorm_sub_cv_le (k := k) hH hHc hu hΨ hΨs hΨ0 hΨ1 hΨsupp hW0.le he1.le
    hIpos.le (fun α hα x t hxt => hosc α (hmem α hα) x t hxt) hη
    (fun α hα => (Finset.single_le_sum (f := fun β => ∫ t, ‖WilsonOS.partialDeriv β
        (fun z : WilsonOS.Config n => ((prodBump (φ.normed volume) z : ℝ) : ℂ)) t‖)
      (fun β _ => integral_nonneg fun t => norm_nonneg _) (hmem α hα)).trans
      (le_add_of_nonneg_left zero_le_one)) hB hW0b
  refine hfinal.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  field_simp
  ring

/-- Around a configuration of distinct points the points stay `6 r` apart for some `r > 0`. -/
theorem exists_radius {c : WilsonOS.Config n} (hc : Function.Injective c) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → 6 * r < dist (c i) (c j) := by
  obtain ⟨d, hd, -, hP⟩ := exists_pos_forall_finset (Finset.univ : Finset (Fin n × Fin n))
    (P := fun p d => p.1 ≠ p.2 → 6 * d < dist (c p.1) (c p.2))
    (fun p d d' _ hd' hP hne => lt_of_le_of_lt (by linarith) (hP hne))
    (fun p _ => by
      by_cases hne : p.1 = p.2
      · exact ⟨1, one_pos, fun h => absurd hne h⟩
      · have hpos : 0 < dist (c p.1) (c p.2) := dist_pos.mpr fun h => hne (hc h)
        exact ⟨dist (c p.1) (c p.2) / 7, by positivity, fun _ => by linarith⟩) one_pos
  exact ⟨d, hd, fun i j hij => hP (i, j) (Finset.mem_univ _) hij⟩

/-- **`DT1`.** A test carried by a compact set of configurations of distinct points is, in every
seminorm of the outside statement, a limit of members of `SepSpan`. -/
theorem exists_sepSpan_near {H : WilsonOS.Test n} (hH : CarriedInj H) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ G ∈ SepSpan n, WilsonOS.seminorm k (H - G) ≤ ENNReal.ofReal ε := by
  classical
  obtain ⟨K, hK, hsK, hKU⟩ := hH.2
  choose rad hrad0 hradsep using fun c : K =>
    exists_radius (show Function.Injective (c : WilsonOS.Config n) from hKU c.2)
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover' (fun c hc => Metric.ball c (rad ⟨c, hc⟩))
    (fun c hc => Metric.ball_mem_nhds c (hrad0 ⟨c, hc⟩))
  have hU : K ⊆ ⋃ c : t, Metric.ball ((c : K) : WilsonOS.Config n) (rad c) := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hxc⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (WilsonOS.Config n)) hK.isClosed
    (fun c : t => Metric.ball ((c : K) : WilsonOS.Config n) (rad c))
    (fun _ => Metric.isOpen_ball) hU
  have hsm : ∀ c : t, ContDiff ℝ ∞ fun x : WilsonOS.Config n => ((ρ c x : ℝ) : ℂ) * H x := by
    intro c
    have h1 : ContDiff ℝ ∞ (ρ c) := contMDiff_iff_contDiff.mp (ρ c).contMDiff
    exact (Complex.ofRealCLM.contDiff.comp h1).mul hH.1
  have hcard : (0 : ℝ) < (t.card : ℝ) + 1 := by positivity
  have hpiece : ∀ c : t, ∃ G ∈ SepSpan n,
      WilsonOS.seminorm k ((fun x : WilsonOS.Config n => ((ρ c x : ℝ) : ℂ) * H x) - G) ≤
        ENNReal.ofReal (ε / ((t.card : ℝ) + 1)) := by
    intro c
    refine exists_sepSpan_near_local (hrad0 c) (hradsep c) (hsm c) ?_ k (div_pos hε hcard)
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have hρx : ρ c x ≠ 0 := fun h0 => hx (by
      change ((ρ c x : ℝ) : ℂ) * H x = 0
      rw [h0, Complex.ofReal_zero, zero_mul])
    exact Metric.ball_subset_closedBall (hρ c (subset_tsupport _ hρx))
  choose G hG hGb using hpiece
  refine ⟨∑ c : t, G c, Submodule.sum_mem _ fun c _ => hG c, ?_⟩
  have hsum : H - ∑ c : t, G c =
      ∑ c : t, ((fun x : WilsonOS.Config n => ((ρ c x : ℝ) : ℂ) * H x) - G c) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    funext x
    rw [Finset.sum_apply]
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ K
    · have h1 := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Complex.ofReal_sum, h1, Complex.ofReal_one, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun hmemx => hx (hsK hmemx), mul_zero]
  rw [hsum]
  refine (seminorm_sum_le Finset.univ _ fun c _ =>
    (hsm c).sub (carriedInj_of_mem_sepSpan (hG c)).1).trans ?_
  refine (Finset.sum_le_sum fun c _ => hGb c).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (div_pos hε hcard).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have h1 : (t.card : ℝ) * (ε / ((t.card : ℝ) + 1)) = ε * ((t.card : ℝ) / ((t.card : ℝ) + 1)) := by
    ring
  rw [h1]
  have h2 : (t.card : ℝ) / ((t.card : ℝ) + 1) ≤ 1 := (div_le_one hcard).mpr (by linarith)
  calc ε * ((t.card : ℝ) / ((t.card : ℝ) + 1)) ≤ ε * 1 := mul_le_mul_of_nonneg_left h2 hε.le
    _ = ε := mul_one ε

/-! ## Part 6. A family is fixed on the carried tests by its values on separated tensors -/

variable {S S' : WilsonOS.Family}

theorem S_eq_on_sepSpan (hS : WilsonOS.EuclideanAxioms S) (hS' : WilsonOS.EuclideanAxioms S')
    (h : ∀ f : Fin n → Point → ℝ, Separated f →
      S n (WilsonOS.tensor f) = S' n (WilsonOS.tensor f))
    {G : WilsonOS.Test n} (hG : G ∈ SepSpan n) : S n G = S' n G := by
  refine Submodule.span_induction (p := fun G _ => S n G = S' n G) ?_ ?_ ?_ ?_ hG
  · rintro G ⟨f, hf, rfl⟩
    exact h f hf
  · rw [S_zero hS, S_zero hS']
  · intro A B hA hB ihA ihB
    have fA := flat_of_carriedInj (carriedInj_of_mem_sepSpan hA)
    have fB := flat_of_carriedInj (carriedInj_of_mem_sepSpan hB)
    rw [S_add hS n fA fB, S_add hS' n fA fB, ihA, ihB]
  · intro c A hA ihA
    have fA := flat_of_carriedInj (carriedInj_of_mem_sepSpan hA)
    rw [S_smul hS n c fA, S_smul hS' n c fA, ihA]

theorem carriedInj_sub {A B : WilsonOS.Test n} (hA : CarriedInj A) (hB : CarriedInj B) :
    CarriedInj (A - B) := by
  have h : A - B = A + (-1 : ℂ) • B := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h]
  exact hA.add (hB.smul (-1))

theorem S_sub (hS : WilsonOS.EuclideanAxioms S) {A B : WilsonOS.Test n} (hA : CarriedInj A)
    (hB : CarriedInj B) : S n (A - B) = S n A - S n B := by
  have h : A - B = A + (-1 : ℂ) • B := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [h, S_add hS n (flat_of_carriedInj hA) (flat_of_carriedInj (hB.smul (-1))),
    S_smul hS n (-1) (flat_of_carriedInj hB)]
  ring

/-- The growth clause in the form used here: one order per number of points and one constant. -/
theorem growth_form (hS : WilsonOS.EuclideanAxioms S) (m : ℕ) :
    ∃ (k : ℕ) (Cm : ℝ), 0 ≤ Cm ∧ ∀ A : WilsonOS.Test (m + 1), WilsonOS.Flat A → ∀ e : ℝ,
      0 ≤ e → WilsonOS.seminorm k A ≤ ENNReal.ofReal e → ‖S (m + 1) A‖ ≤ Cm * e := by
  obtain ⟨k, c, C, s, _, hc, hC, _, hgr⟩ := hS.growth
  refine ⟨k * (m + 1), c * C ^ (m + 1) * ((m + 1).factorial : ℝ) ^ s, by positivity,
    fun A hA e he hAe => ?_⟩
  exact (hgr m A hA).trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_le_of_le_ofReal he hAe) (by positivity))

/-- **`DT2`.** Two families with the clauses of the outside statement that agree on the tensors
of the separated families agree on every test carried by a compact set of configurations of
distinct points. -/
theorem eq_on_carriedInj_of_eq_on_separated (hS : WilsonOS.EuclideanAxioms S)
    (hS' : WilsonOS.EuclideanAxioms S')
    (h : ∀ (N : ℕ) (f : Fin N → Point → ℝ), Separated f →
      S N (WilsonOS.tensor f) = S' N (WilsonOS.tensor f))
    {N : ℕ} {F : WilsonOS.Test N} (hF : CarriedInj F) : S N F = S' N F := by
  cases N with
  | zero => rw [hS.normalized, hS'.normalized]
  | succ m =>
    obtain ⟨k, Cm, hCm, hb⟩ := growth_form hS m
    obtain ⟨k', Cm', hCm', hb'⟩ := growth_form hS' m
    have key : ∀ e : ℝ, 0 < e → ‖S (m + 1) F - S' (m + 1) F‖ ≤ (Cm + Cm') * e := by
      intro e he
      obtain ⟨G, hG, hGb⟩ := exists_sepSpan_near hF (max k k') he
      have hGc := carriedInj_of_mem_sepSpan hG
      have hFG := flat_of_carriedInj (carriedInj_sub hF hGc)
      have e1 : ‖S (m + 1) (F - G)‖ ≤ Cm * e :=
        hb _ hFG e he.le ((seminorm_mono (le_max_left k k') _).trans hGb)
      have e2 : ‖S' (m + 1) (F - G)‖ ≤ Cm' * e :=
        hb' _ hFG e he.le ((seminorm_mono (le_max_right k k') _).trans hGb)
      have hSG : S (m + 1) G = S' (m + 1) G := S_eq_on_sepSpan hS hS' (h (m + 1)) hG
      have hrew : S (m + 1) F - S' (m + 1) F = S (m + 1) (F - G) - S' (m + 1) (F - G) := by
        rw [S_sub hS hF hGc, S_sub hS' hF hGc, hSG]
        ring
      rw [hrew, add_mul]
      exact (norm_sub_le _ _).trans (add_le_add e1 e2)
    have hzero : ‖S (m + 1) F - S' (m + 1) F‖ ≤ 0 := by
      refine le_of_forall_pos_le_add fun e he => ?_
      rw [zero_add]
      have hpos : 0 < Cm + Cm' + 1 := by positivity
      refine (key (e / (Cm + Cm' + 1)) (div_pos he hpos)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      nlinarith [mul_nonneg (add_nonneg hCm hCm') he.le]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- **`DT3`.** FROM the clauses of the outside statement for one limit `S`: for every test `F`
carried by a compact set of configurations of distinct points and every `ε > 0`, one finite
complex combination of the lattice moments of separated families is, from some cutoff on, within
`ε` of `S F`. -/
theorem lattice_origin_of_carriedInj {L M : ℕ+} {g₀ : ℝ} {K m : ℕ → ℕ+} {v : ℕ → ℕ → ℕ+}
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) {N : ℕ}
    {F : WilsonOS.Test (N + 1)} (hF : CarriedInj F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (a : Fin p → ℂ) (f : Fin p → Fin (N + 1) → Point → ℝ),
      (∀ c, Separated (f c)) ∧ ∀ᶠ j in atTop,
        ‖S (N + 1) F - ∑ c, a c * (centeredMoment (specialUnitary 2) L (m j) (K j)
          ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ (f c) : ℂ)‖ < ε := by
  have hD' := hD
  obtain ⟨-, -, -, -, -, hconv, hS, -⟩ := hD'
  obtain ⟨k, Cm, hCm, hb⟩ := growth_form hS N
  have hpos : 0 < 2 * (Cm + 1) := by positivity
  obtain ⟨G, hG, hGb⟩ := exists_sepSpan_near hF k (div_pos hε hpos)
  have hGc := carriedInj_of_mem_sepSpan hG
  have e1 : ‖S (N + 1) (F - G)‖ ≤ Cm * (ε / (2 * (Cm + 1))) :=
    hb _ (flat_of_carriedInj (carriedInj_sub hF hGc)) _ (div_pos hε hpos).le hGb
  have e1' : ‖S (N + 1) F - S (N + 1) G‖ < ε / 2 := by
    rw [← S_sub hS hF hGc]
    refine e1.trans_lt ?_
    rw [← mul_div_assoc, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  obtain ⟨p, a, g, rfl⟩ := Submodule.mem_span_set'.mp hG
  choose f hfsep hfeq using fun c : Fin p => (g c).2
  refine ⟨p, a, f, hfsep, ?_⟩
  have hSG : S (N + 1) (∑ c, a c • ((g c : WilsonOS.Test (N + 1)))) =
      ∑ c, a c * S (N + 1) (WilsonOS.tensor (f c)) := by
    rw [S_sum hS (N + 1) Finset.univ (fun c => a c • ((g c : WilsonOS.Test (N + 1))))
      fun c _ => by
        rw [hfeq c]
        exact (carriedInj_tensor (hfsep c)).smul (a c)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hfeq c, S_smul hS (N + 1) (a c) (flat_of_carriedInj (carriedInj_tensor (hfsep c)))]
  have hlim : Tendsto (fun j => ∑ c, a c * (centeredMoment (specialUnitary 2) L (m j) (K j)
      ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ (f c) : ℂ)) atTop
      (𝓝 (∑ c, a c * S (N + 1) (WilsonOS.tensor (f c)))) := by
    refine tendsto_finsetSum _ fun c _ => Tendsto.const_mul (a c) ?_
    obtain ⟨z, -, -, hz3⟩ := hconv (N + 1) (f c) (hfsep c)
    exact hz3
  have hev := (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)
  refine hev.mono fun j hj => ?_
  rw [dist_eq_norm] at hj
  rw [hSG] at e1'
  have htri : S (N + 1) F - ∑ c, a c * (centeredMoment (specialUnitary 2) L (m j) (K j)
      ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ (f c) : ℂ) =
      (S (N + 1) F - ∑ c, a c * S (N + 1) (WilsonOS.tensor (f c))) -
        (∑ c, a c * (centeredMoment (specialUnitary 2) L (m j) (K j)
          ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ (f c) : ℂ) -
          ∑ c, a c * S (N + 1) (WilsonOS.tensor (f c))) := by
    ring
  rw [htri]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith

end

end Aperanton.OutsideDense
