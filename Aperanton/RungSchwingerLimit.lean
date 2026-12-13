/-
  Aperanton/RungSchwingerLimit.lean -- lane B3 of 2026-11-15: THE SCHWINGER DISTRIBUTIONS OF THE
  RUNGS. The limit along the hyperfilter of lane A6's lattice Schwinger distributions
  (`Peristrophe.rungSchwinger`: the Wilson measure on the torus of side `13^m M`, the spacing
  `a_UV / 13^m`, the coupling `β m`) for every family of site fields that is bounded uniformly
  in the torus, as a tempered distribution, and its symmetries.

  Serves: `DOCS/III-RUNG-SCHWINGER-LIMIT-THE-SCHWINGER-DISTRIBUTIONS-OF-THE-RUNGS.md`.

  The class, stated once: `SiteFieldFamily G` -- a site field on EVERY torus (indexed by the four
  sides), bounded by one constant `B` on all of them, covariant under the site translations of
  each torus. `Φ.rung M` is the family read on the tori of the rungs of the base side `M`; the
  base side is a variable of every definition and every theorem. `plaqFamily` (lane A6's
  `plaqSiteField`) is a term of the class.

  What is proved here, for every compact group `G` with the tree's instances, every continuous
  single-plaquette weight `s` (for a `CompactNonAbelianGaugeCarrier` the weight `wilsonPlaq`:
  `carrier_rungLimit`, `su2_rungLimit`), every schedule `β`, every base side `M > 0`, every
  spacing `a_UV` and every family `Φ` of the class:
    1. `SiteFieldFamily.tendsto_rungSchwinger_rungLimit`: for every `n` the rung distributions
       converge along the hyperfilter, in the topology of `TemperedDistribution`, to
       `rungLimit s β M hM a_UV (Φ.rung M) n`. `SiteFieldFamily.norm_rungLimit_le`:
       `‖rungLimit n F‖ ≤ B ^ n * ∫ ‖F‖`.
    2. `SiteFieldFamily.rungLimit_shift_invariant`: `rungLimit n` is invariant under the
       translation of all the points by one vector, for EVERY vector of `ℝ^4`. The lattice
       gives the lattice vectors (`latticeSchwinger_shift_lattice`, from lane A6's
       `ymExpect4D_shiftConfig`); the other vectors follow from the bound of 1 and the `L¹`
       continuity of the translations on Schwartz functions
       (`tendsto_integral_norm_comp_sub_sub`).
    3. `SiteFieldFamily.rungLimit_slotShift_period`: periodic in each point with the period
       `M · a_UV` of the torus of the rungs. `SiteFieldFamily.rungLimit_perm_invariant`:
       invariant under the permutations of the points. `SiteFieldFamily.rungLimit_im_eq_zero`:
       real on real test functions. `SiteFieldFamily.rungLimit_zero_apply`: at `n = 0` it is
       the evaluation.
    4. THE CONTROL. `oscFamily`: the constant site field `(-1) ^ v₁₃(N 0)` (the parity of the
       13-adic valuation of the side). `not_tendsto_rungSchwinger_oscFamily`: for every odd `n`
       (in particular `n = 1`) its rung distributions have NO limit along `atTop`, at every
       base side. The other side: `tendsto_rungSchwinger_oscFamily_even` (for even `n` they are
       Lebesgue measure at every rung). `rungLimit_oscFamily_odd`: for odd `n` the limit along
       the hyperfilter is Lebesgue measure or minus Lebesgue measure, according to the
       ultrafilter.
    5. `rungLimit_plaqFamily`: for lane A6's plaquette family and a schedule tending to
       infinity, `rungLimit` is lane A6's limit `lebesgueTD`. `rungLimit_eq_of_tendsto_atTop`:
       whenever the rung distributions converge along the whole sequence, `rungLimit` is that
       limit.
  Beside the list, a conditional statement: `SiteFieldFamily.rungLimit_slot_invariant_of_o4`
  (lane A6's rigidity applied to `rungLimit` through the period of 3): IF `rungLimit n` is
  `O(4)`-invariant THEN it does not depend on the points. No `O(4)` invariance is proved.
  The statements 1 and 3 do not use covariance; they are proved for every family of site fields
  on the rungs of one base that is bounded uniformly in the rung (`tendsto_rungSchwinger_rungLimit`,
  `norm_rungLimit_le`, `rungLimit_slotShift_period`, `rungLimit_perm_invariant`,
  `rungLimit_im_eq_zero`, `rungLimit_zero_apply`); statement 2 for such a family that is
  covariant at every rung (`rungLimit_shift_invariant`).

  Scope, stated flat:
    - The limit is taken along the hyperfilter; by 4 it cannot be taken along `atTop` on the
      class. `rungLimit` is a limit of the theories on tori of ONE physical side `M · a_UV`
      (statement 3): it is not a theory on `ℝ^4`. No limit over the base sides is taken here.
    - NOT in this module: the signed permutations of the axes and reflection positivity for
      `rungLimit`; the rotations; a limit that depends on the points (by lane A6's rigidity an
      O(4)-invariant limit read off these tori has none); any statement about a mass gap.
  No proof hole, no added postulate, no compiled-evaluation shortcut; every `#print axioms` line
  below reads `[propext, Classical.choice, Quot.sound]`.
-/
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.setOption false
set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.flexible false
set_option linter.hashCommand false

namespace Aperanton.RungSchwingerLimit

open Filter Set Topology MeasureTheory Finset
open scoped ContDiff
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs Aperanton.Peristrophe

noncomputable section

/-! ## 0. Limits along the hyperfilter -/

/-- A bounded sequence of complex numbers converges along the hyperfilter. -/
lemma exists_tendsto_hyperfilter_of_norm_le (z : ℕ → ℂ) (R : ℝ) (hz : ∀ m : ℕ, ‖z m‖ ≤ R) :
    ∃ y : ℂ, Tendsto z ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 y) := by
  have hmem : z ⁻¹' Metric.closedBall (0 : ℂ) R ∈
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) :=
    Filter.Eventually.of_forall fun m ↦ by
      show z m ∈ Metric.closedBall (0 : ℂ) R
      rw [mem_closedBall_zero_iff]
      exact hz m
  have hmap_le : Filter.map z ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤
      Filter.principal (Metric.closedBall (0 : ℂ) R) := Filter.le_principal_iff.mpr hmem
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall (0 : ℂ) R).ultrafilter_le_nhds'
    ((Filter.hyperfilter ℕ : Ultrafilter ℕ).map z) (Filter.le_principal_iff.mp hmap_le)
  exact ⟨y, hy⟩

/-- **THE HYPERFILTER LIMIT OF AN `L¹`-BOUNDED SEQUENCE OF TEMPERED DISTRIBUTIONS.** A sequence
    of tempered distributions on `(ℝ^4)^n` that is bounded by one multiple of the `L¹` norm
    converges along the hyperfilter, in the topology of `TemperedDistribution`: the pointwise
    limit is linear, and it is continuous on the Schwartz space because the `L¹` norm is. -/
theorem exists_tendsto_hyperfilter_of_L1_bound (n : ℕ)
    (T : ℕ → TemperedDistribution (SpacetimeN n) ℂ) (C : ℝ)
    (hT : ∀ (m : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      ‖T m F‖ ≤ C * ∫ x : SpacetimeN n, ‖F x‖) :
    ∃ L : TemperedDistribution (SpacetimeN n) ℂ,
      Tendsto T ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 L) := by
  have hex : ∀ F : SchwartzMap (SpacetimeN n) ℂ, ∃ y : ℂ,
      Tendsto (fun m : ℕ ↦ T m F) ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 y) :=
    fun F ↦ exists_tendsto_hyperfilter_of_norm_le (fun m : ℕ ↦ T m F) _ (fun m ↦ hT m F)
  choose f hf using hex
  have hbound : ∀ F : SchwartzMap (SpacetimeN n) ℂ, ‖f F‖ ≤ C * ∫ x : SpacetimeN n, ‖F x‖ :=
    fun F ↦ le_of_tendsto (hf F).norm (Filter.Eventually.of_forall fun m ↦ hT m F)
  let Lin : SchwartzMap (SpacetimeN n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun F H ↦ tendsto_nhds_unique (hf (F + H)) (by
        simpa only [map_add] using (hf F).add (hf H))
      map_smul' := fun c F ↦ by
        simp only [RingHom.id_apply]
        exact tendsto_nhds_unique (hf (c • F)) (by
          simpa only [map_smul] using (hf F).const_smul c) }
  have hLin : ∀ F : SchwartzMap (SpacetimeN n) ℂ, Lin F = f F := fun _ ↦ rfl
  have hcont : Continuous Lin := by
    have hc : Continuous (fun F : SchwartzMap (SpacetimeN n) ℂ ↦
        C * ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN n)) F‖) :=
      continuous_const.mul
        (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN n))).continuous.norm
    have hlim : Tendsto (fun F : SchwartzMap (SpacetimeN n) ℂ ↦
        C * ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN n)) F‖) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun F : SchwartzMap (SpacetimeN n) ℂ ↦
          C * ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN n)) F‖) (𝓝 0)
          (𝓝 (C * ‖SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN n)) 0‖)) :=
        hc.tendsto 0
      rw [map_zero, norm_zero, mul_zero] at h
      exact h
    have h0 : ContinuousAt Lin 0 := by
      unfold ContinuousAt
      rw [map_zero]
      refine squeeze_zero_norm (fun F ↦ ?_) hlim
      rw [SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp_one, hLin]
      exact hbound F
    exact continuous_of_continuousAt_zero Lin h0
  refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (SchwartzMap (SpacetimeN n) ℂ) ℂ ⟨Lin, hcont⟩, ?_⟩
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  exact hf

/-! ## 1. `L¹` continuity of the translations on Schwartz functions -/

/-- **`L¹` CONTINUITY OF THE TRANSLATIONS.** For a Schwartz function `F` on `(ℝ^4)^n`,
    `∫ ‖F (x - v) - F x‖ dx → 0` as `v → 0`. Dominated convergence, with the bound
    `(2^k C + C) (1 + ‖x‖)^{-k}` for `‖v‖ ≤ 1`, `k` the dimension plus one. -/
theorem tendsto_integral_norm_comp_sub_sub (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    Tendsto (fun v : SpacetimeN n ↦ ∫ x : SpacetimeN n, ‖F (x - v) - F x‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = Module.finrank ℝ (SpacetimeN n) + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 ^ k * ((Finset.Iic ((k, 0) : ℕ × ℕ)).sup
      (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2)) F := ⟨_, rfl⟩
  have hdecay : ∀ y : SpacetimeN n, (1 + ‖y‖) ^ k * ‖F y‖ ≤ C := by
    intro y
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((k, 0) : ℕ × ℕ))
      (k := k) (n := 0) le_rfl le_rfl F y
    rw [norm_iteratedFDeriv_zero] at h
    rw [hC]
    exact h
  have hC0 : 0 ≤ C :=
    le_trans (mul_nonneg (by positivity) (norm_nonneg (F 0))) (hdecay 0)
  have hFle : ∀ y : SpacetimeN n, ‖F y‖ ≤ C * ((1 + ‖y‖) ^ k)⁻¹ := by
    intro y
    have hpos : (0 : ℝ) < (1 + ‖y‖) ^ k := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hdecay y
  obtain ⟨g, hg⟩ : ∃ g : SpacetimeN n → ℝ,
      g = fun x : SpacetimeN n ↦ (2 ^ k * C + C) * (1 + ‖x‖) ^ (-(k : ℝ)) := ⟨_, rfl⟩
  have hg_int : Integrable g (volume : Measure (SpacetimeN n)) := by
    rw [hg]
    refine (integrable_one_add_norm (E := SpacetimeN n)
      (μ := (volume : Measure (SpacetimeN n))) (r := (k : ℝ)) ?_).const_mul _
    rw [hk]
    push_cast
    linarith
  have hrpow : ∀ x : SpacetimeN n, (1 + ‖x‖) ^ (-(k : ℝ)) = ((1 + ‖x‖) ^ k)⁻¹ := by
    intro x
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hbound : ∀ᶠ v : SpacetimeN n in 𝓝 0, ∀ᵐ x : SpacetimeN n ∂volume,
      ‖‖F (x - v) - F x‖‖ ≤ g x := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : SpacetimeN n) one_pos] with v hv
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_norm, hg]
    show ‖F (x - v) - F x‖ ≤ (2 ^ k * C + C) * (1 + ‖x‖) ^ (-(k : ℝ))
    rw [hrpow]
    have hx1 : (0 : ℝ) < (1 + ‖x‖) ^ k := by positivity
    have hxv1 : (0 : ℝ) < (1 + ‖x - v‖) ^ k := by positivity
    have hnorm : 1 + ‖x‖ ≤ 2 * (1 + ‖x - v‖) := by
      have h1 : ‖x‖ ≤ ‖x - v‖ + ‖v‖ := by
        have h := norm_add_le (x - v) v
        rwa [sub_add_cancel] at h
      linarith [norm_nonneg (x - v)]
    have hpow : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x - v‖) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hnorm k
    have h1 : ‖F (x - v)‖ ≤ 2 ^ k * C * ((1 + ‖x‖) ^ k)⁻¹ := by
      refine (hFle (x - v)).trans ?_
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hxv1 hx1]
      calc C * (1 + ‖x‖) ^ k ≤ C * (2 ^ k * (1 + ‖x - v‖) ^ k) :=
            mul_le_mul_of_nonneg_left hpow hC0
        _ = 2 ^ k * C * (1 + ‖x - v‖) ^ k := by ring
    have h2 := hFle x
    calc ‖F (x - v) - F x‖ ≤ ‖F (x - v)‖ + ‖F x‖ := norm_sub_le _ _
      _ ≤ 2 ^ k * C * ((1 + ‖x‖) ^ k)⁻¹ + C * ((1 + ‖x‖) ^ k)⁻¹ := add_le_add h1 h2
      _ = (2 ^ k * C + C) * ((1 + ‖x‖) ^ k)⁻¹ := by ring
  have hmeas : ∀ᶠ v : SpacetimeN n in 𝓝 0,
      AEStronglyMeasurable (fun x : SpacetimeN n ↦ ‖F (x - v) - F x‖) volume :=
    Filter.Eventually.of_forall fun v ↦
      (((F.continuous.comp (continuous_id.sub continuous_const)).sub
        F.continuous).norm).aestronglyMeasurable
  have hlim : ∀ᵐ x : SpacetimeN n ∂volume,
      Tendsto (fun v : SpacetimeN n ↦ ‖F (x - v) - F x‖) (𝓝 0) (𝓝 ((fun _ ↦ (0 : ℝ)) x)) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hc : Continuous (fun v : SpacetimeN n ↦ ‖F (x - v) - F x‖) :=
      ((F.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).norm
    have h : Tendsto (fun v : SpacetimeN n ↦ ‖F (x - v) - F x‖) (𝓝 0)
        (𝓝 ‖F (x - 0) - F x‖) := hc.tendsto 0
    rw [sub_zero, sub_self, norm_zero] at h
    exact h
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (SpacetimeN n)))
    (F := fun (v : SpacetimeN n) (x : SpacetimeN n) ↦ ‖F (x - v) - F x‖)
    (f := fun _ : SpacetimeN n ↦ (0 : ℝ)) g hmeas hbound hg_int hlim
  rw [integral_zero] at h
  exact h

/-! ## 2. The cells under a lattice translation of all the points -/

lemma idxSite_add (N : Fin 4 → ℕ) (k l : Fin 4 → ℤ) :
    idxSite N (k + l) = idxSite N k + idxSite N l := by
  funext μ
  simp [idxSite]

lemma cellIdx_add_diag {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : SpacetimeN n) (k : Fin 4 → ℤ)
    (i : Fin n) :
    cellIdx a n (x + fun _ : Fin n ↦ fun μ : Fin 4 ↦ a * (k μ : ℝ)) i = cellIdx a n x i + k := by
  funext μ
  simp only [cellIdx, Pi.add_apply]
  rw [add_div, mul_div_cancel_left₀ _ ha, Int.floor_add_intCast]

lemma cellIdx_zero_spacing (n : ℕ) (y : SpacetimeN n) : cellIdx 0 n y = 0 := by
  funext i μ
  simp [cellIdx]

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## 3. The bound of a lattice Schwinger distribution of a bounded site field -/

/-- The lattice `n`-point function of a site field bounded by `B` is bounded by `B ^ n`. -/
lemma abs_siteCorr_le_pow {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) {B : ℝ}
    (hB : ∀ (x : Site4D N) (U : Link4D N → G), |φ x U| ≤ B) (n : ℕ) (x : SpacetimeN n) :
    |siteCorr s β N a φ n x| ≤ B ^ n := by
  unfold siteCorr siteCorrSites
  have h := abs_ymExpect4D_le (G := G) hs β
    (fun U : Link4D N → G ↦ ∏ i : Fin n, φ (idxSite N (cellIdx a n x i)) U)
    (H := fun _ : Link4D N → G ↦ B ^ n) continuous_const (fun U ↦ by
      rw [Finset.abs_prod]
      calc ∏ i : Fin n, |φ (idxSite N (cellIdx a n x i)) U|
          ≤ ∏ _i : Fin n, B :=
            Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hB _ _)
        _ = B ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  rwa [ymExpect4D_const hs β (B ^ n)] at h

/-- **THE BOUND OF A LATTICE SCHWINGER DISTRIBUTION.** For a site field bounded by `B`, on every
    torus, at every spacing and coupling: `‖S_n F‖ ≤ B ^ n ‖F‖_{L¹}`. -/
theorem norm_latticeSchwinger_le {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) {B : ℝ}
    (hB : ∀ (x : Site4D N) (U : Link4D N → G), |φ x U| ≤ B) (n : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    ‖latticeSchwinger s β N a φ n F‖ ≤ B ^ n * ∫ x : SpacetimeN n, ‖F x‖ := by
  rw [latticeSchwinger_apply_siteCorr, ← integral_const_mul]
  have hFint : Integrable (fun x : SpacetimeN n ↦ F x) volume := F.integrable
  refine norm_integral_le_of_norm_le (hFint.norm.const_mul (B ^ n))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_siteCorr_le_pow hs β N a φ hB n x) (norm_nonneg _)

/-! ## 4. The lattice translations of all the points -/

/-- A covariant site field: the `n`-point function at the sites `σ i + v` is the one at the
    sites `σ i` (lane A6's `ymExpect4D_shiftConfig`). -/
lemma siteCorrSites_add (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (n : ℕ) (σ : Fin n → Site4D N) (v : Site4D N) :
    siteCorrSites s β N φ n (fun i ↦ σ i + v) = siteCorrSites s β N φ n σ := by
  unfold siteCorrSites
  have h := ymExpect4D_shiftConfig (G := G) s β v
    (fun U : Link4D N → G ↦ ∏ i : Fin n, φ (σ i + v) U)
  refine h.symm.trans ?_
  congr 1
  funext U
  exact Finset.prod_congr rfl fun i _ ↦ hφ (σ i) v U

/-- The lattice `n`-point function of a covariant site field is invariant under the translation
    of all the points by a lattice vector `a · k`, `k ∈ ℤ^4`. -/
lemma siteCorr_add_lattice (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {a : ℝ}
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (n : ℕ) (k : Fin 4 → ℤ) (x : SpacetimeN n) :
    siteCorr s β N a φ n (x + fun _ : Fin n ↦ fun μ : Fin 4 ↦ a * (k μ : ℝ)) =
      siteCorr s β N a φ n x := by
  by_cases ha : a = 0
  · subst ha
    have h0 : (fun _ : Fin n ↦ fun μ : Fin 4 ↦ (0 : ℝ) * (k μ : ℝ)) = (0 : SpacetimeN n) := by
      funext i μ
      simp
    rw [h0, add_zero]
  · unfold siteCorr
    have hcell : (fun i : Fin n ↦ idxSite N
        (cellIdx a n (x + fun _ : Fin n ↦ fun μ : Fin 4 ↦ a * (k μ : ℝ)) i)) =
        fun i : Fin n ↦ idxSite N (cellIdx a n x i) + idxSite N k := by
      funext i
      rw [cellIdx_add_diag ha n x k i, idxSite_add]
    rw [hcell]
    exact siteCorrSites_add s β N φ hφ n _ (idxSite N k)

/-- **THE LATTICE VECTORS.** The lattice Schwinger distribution of a covariant site field is
    invariant under the translation of all the points by a lattice vector `a · k`. -/
theorem latticeSchwinger_shift_lattice (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {a : ℝ} (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (n : ℕ) (k : Fin 4 → ℤ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β N a φ n (schwartzShiftN n (fun μ : Fin 4 ↦ a * (k μ : ℝ)) F) =
      latticeSchwinger s β N a φ n F := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  exact integral_shift_mul_periodic n F (siteCorr s β N a φ n)
    (fun _ : Fin n ↦ fun μ : Fin 4 ↦ a * (k μ : ℝ)) (siteCorr_add_lattice s β N φ hφ n k)

/-- At the spacing `0` every point lies in the cell `0`: the `n`-point function is constant. -/
lemma siteCorr_zero_spacing_add (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (x v : SpacetimeN n) :
    siteCorr s β N 0 φ n (x + v) = siteCorr s β N 0 φ n x := by
  unfold siteCorr
  rw [cellIdx_zero_spacing n (x + v), cellIdx_zero_spacing n x]

/-- Every vector `c` of `ℝ^4` is within `|a|`, in each coordinate, of a vector `c'` under whose
    translation of all the points the lattice Schwinger distribution of a covariant site field
    is invariant (`c' = a ⌊c / a⌋`; at `a = 0` every vector is one). -/
theorem exists_near_shift_invariant (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (n : ℕ) (c : Spacetime4) :
    ∃ c' : Spacetime4, (∀ μ : Fin 4, |c μ - c' μ| ≤ |a|) ∧
      ∀ F : SchwartzMap (SpacetimeN n) ℂ,
        latticeSchwinger s β N a φ n (schwartzShiftN n c' F) =
          latticeSchwinger s β N a φ n F := by
  by_cases ha : a = 0
  · subst ha
    refine ⟨c, fun μ ↦ by simp, fun F ↦ ?_⟩
    rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
    exact integral_shift_mul_periodic n F (siteCorr s β N 0 φ n) (fun _ : Fin n ↦ c)
      (fun x ↦ siteCorr_zero_spacing_add s β N φ n x _)
  · refine ⟨fun μ : Fin 4 ↦ a * ((⌊c μ / a⌋ : ℤ) : ℝ), fun μ ↦ ?_, fun F ↦
      latticeSchwinger_shift_lattice s β N φ hφ n (fun μ : Fin 4 ↦ ⌊c μ / a⌋) F⟩
    have hca : a * (c μ / a) = c μ := by field_simp
    have h1 : c μ - a * ((⌊c μ / a⌋ : ℤ) : ℝ) = a * (c μ / a - ((⌊c μ / a⌋ : ℤ) : ℝ)) := by
      rw [mul_sub, hca]
    have h2 : |c μ / a - ((⌊c μ / a⌋ : ℤ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith [Int.floor_le (c μ / a)]
      · linarith [Int.lt_floor_add_one (c μ / a)]
    show |c μ - a * ((⌊c μ / a⌋ : ℤ) : ℝ)| ≤ |a|
    rw [h1, abs_mul]
    calc |a| * |c μ / a - ((⌊c μ / a⌋ : ℤ) : ℝ)| ≤ |a| * 1 :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg a)
      _ = |a| := mul_one _

/-! ## 5. Permutations of the points, real test functions, no point, a constant field -/

/-- The lattice `n`-point function of ANY site field is symmetric in its `n` points. -/
lemma siteCorr_perm (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (perm : Equiv.Perm (Fin n))
    (x : SpacetimeN n) :
    siteCorr s β N a φ n (permEquivN n perm x) = siteCorr s β N a φ n x := by
  unfold siteCorr siteCorrSites
  congr 1
  funext U
  exact Equiv.prod_comp perm (fun i : Fin n ↦ φ (idxSite N (cellIdx a n x i)) U)

/-- **PERMUTATIONS.** The lattice Schwinger distribution of ANY site field is invariant under
    the permutations of the points. -/
theorem latticeSchwinger_perm (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (perm : Equiv.Perm (Fin n))
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β N a φ n (schwartzPermN n perm F) = latticeSchwinger s β N a φ n F := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) perm.symm)
      (volume : Measure (SpacetimeN n)) volume :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ (volume : Measure Spacetime4)) perm.symm
  have hfun : ∀ x : SpacetimeN n,
      MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ Spacetime4) perm.symm x =
        permEquivN n perm x := by
    intro x
    funext k
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ Spacetime4) perm.symm x (perm k)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have h := MeasurePreserving.integral_comp' hmp
    (fun y : SpacetimeN n ↦ F y * ((siteCorr s β N a φ n y : ℝ) : ℂ))
  simp only [hfun] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show F (permEquivN n perm x) * ((siteCorr s β N a φ n x : ℝ) : ℂ) =
    F (permEquivN n perm x) * ((siteCorr s β N a φ n (permEquivN n perm x) : ℝ) : ℂ)
  rw [siteCorr_perm]

/-- **REAL ON REAL TEST FUNCTIONS.** The lattice Schwinger distribution of ANY site field takes
    a real value on a real test function. -/
theorem latticeSchwinger_im_eq_zero (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ)
    (hF : ∀ x : SpacetimeN n, (F x).im = 0) :
    (latticeSchwinger s β N a φ n F).im = 0 := by
  rw [latticeSchwinger_apply_siteCorr]
  have h : (fun x : SpacetimeN n ↦ F x * ((siteCorr s β N a φ n x : ℝ) : ℂ)) =
      fun x : SpacetimeN n ↦ (((F x).re * siteCorr s β N a φ n x : ℝ) : ℂ) := by
    funext x
    apply Complex.ext
    · simp
    · simp [hF x]
  rw [h, integral_complex_ofReal]
  exact Complex.ofReal_im _

/-- **NO POINT.** At `n = 0` the lattice Schwinger distribution of ANY site field is the
    evaluation. -/
theorem latticeSchwinger_zero_apply {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (F : SchwartzMap (SpacetimeN 0) ℂ) :
    latticeSchwinger s β N a φ 0 F = F 0 := by
  rw [latticeSchwinger_apply_siteCorr]
  have hc : ∀ x : SpacetimeN 0, siteCorr s β N a φ 0 x = 1 := by
    intro x
    unfold siteCorr siteCorrSites
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact ymExpect4D_const hs β 1
  have h : (fun x : SpacetimeN 0 ↦ F x * ((siteCorr s β N a φ 0 x : ℝ) : ℂ)) =
      fun x : SpacetimeN 0 ↦ F x := by
    funext x
    rw [hc x]
    simp
  rw [h]
  have h0 := lebesgue_zero_apply F
  rwa [lebesgueTD_apply] at h0

/-- The lattice Schwinger distribution of a constant site field `c` is `c ^ n` times Lebesgue
    measure. -/
theorem latticeSchwinger_const {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (c : ℝ) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β N a (fun (_ : Site4D N) (_ : Link4D N → G) ↦ c) n F =
      (∫ x : SpacetimeN n, F x) * ((c ^ n : ℝ) : ℂ) := by
  rw [latticeSchwinger_apply_siteCorr, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc : siteCorr s β N a (fun (_ : Site4D N) (_ : Link4D N → G) ↦ c) n x = c ^ n := by
    unfold siteCorr siteCorrSites
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ymExpect4D_const hs β (c ^ n)
  show F x * ((siteCorr s β N a (fun (_ : Site4D N) (_ : Link4D N → G) ↦ c) n x : ℝ) : ℂ) =
    F x * ((c ^ n : ℝ) : ℂ)
  rw [hc]

/-! ## 6. `rungLimit`: the limit along the hyperfilter of the rung distributions -/

/-- **THE LIMIT ALONG THE HYPERFILTER OF THE RUNG DISTRIBUTIONS**: of lane A6's
    `rungSchwinger s β M hM a_UV φ m n` (the lattice Schwinger distribution of the site field
    `φ m` in the Wilson measure on the torus of side `13^m M`, at the spacing `a_UV / 13^m` and
    the coupling `β m`), as `m` runs along the hyperfilter. For a family bounded uniformly in
    the rung the limit exists (`tendsto_rungSchwinger_rungLimit`). -/
def rungLimit (s : G → ℝ) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) (n : ℕ) :
    TemperedDistribution (SpacetimeN n) ℂ :=
  limUnder ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
    (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n)

/-- The bound of the rung distributions: `‖S_{m,n} F‖ ≤ B ^ n ‖F‖_{L¹}` at every rung. -/
theorem norm_rungSchwinger_le {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (m n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    ‖rungSchwinger s β M hM a_UV φ m n F‖ ≤ B ^ n * ∫ x : SpacetimeN n, ‖F x‖ := by
  unfold rungSchwinger
  have hNZ : NeZero (rungN M m) := ⟨(rungN_pos hM m).ne'⟩
  exact norm_latticeSchwinger_le hs (β m) (cube4 (rungN M m)) (a_UV / (13 : ℝ) ^ m) (φ m)
    (hB m) n F

/-- **THE LIMIT EXISTS** (raw form: a family of site fields on the rungs of one base, bounded
    uniformly in the rung). The rung distributions converge along the hyperfilter to
    `rungLimit`, in the topology of `TemperedDistribution`. -/
theorem tendsto_rungSchwinger_rungLimit {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (n : ℕ) :
    Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n)
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (rungLimit s β M hM a_UV φ n)) :=
  tendsto_nhds_limUnder (exists_tendsto_hyperfilter_of_L1_bound n
    (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n) (B ^ n)
    (fun m F ↦ norm_rungSchwinger_le hs β M hM a_UV φ hB m n F))

/-- The same on one test function. -/
theorem tendsto_rungSchwinger_apply {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n F)
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (rungLimit s β M hM a_UV φ n F)) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp
    (tendsto_rungSchwinger_rungLimit hs β M hM a_UV φ hB n) F

/-- **THE BOUND OF THE LIMIT** (raw form): `‖rungLimit n F‖ ≤ B ^ n ‖F‖_{L¹}`. -/
theorem norm_rungLimit_le {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    ‖rungLimit s β M hM a_UV φ n F‖ ≤ B ^ n * ∫ x : SpacetimeN n, ‖F x‖ :=
  le_of_tendsto (tendsto_rungSchwinger_apply hs β M hM a_UV φ hB n F).norm
    (Filter.Eventually.of_forall fun m ↦ norm_rungSchwinger_le hs β M hM a_UV φ hB m n F)

/-- Two test functions on which the rung distributions agree at every rung have the same
    limit. -/
lemma rungLimit_congr {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (n : ℕ) {F H : SchwartzMap (SpacetimeN n) ℂ}
    (h : ∀ m : ℕ, rungSchwinger s β M hM a_UV φ m n F = rungSchwinger s β M hM a_UV φ m n H) :
    rungLimit s β M hM a_UV φ n F = rungLimit s β M hM a_UV φ n H := by
  have h1 := tendsto_rungSchwinger_apply hs β M hM a_UV φ hB n F
  have h2 := tendsto_rungSchwinger_apply hs β M hM a_UV φ hB n H
  have e : (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n F) =
      fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n H := funext h
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

/-- Two test functions on which the rung distributions differ by a sequence that tends to `0`
    have the same limit. -/
lemma rungLimit_eq_of_tendsto_sub {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (n : ℕ) {F H : SchwartzMap (SpacetimeN n) ℂ}
    (h : Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n F -
      rungSchwinger s β M hM a_UV φ m n H) atTop (𝓝 0)) :
    rungLimit s β M hM a_UV φ n F = rungLimit s β M hM a_UV φ n H := by
  have h1 := (tendsto_rungSchwinger_apply hs β M hM a_UV φ hB n F).sub
    (tendsto_rungSchwinger_apply hs β M hM a_UV φ hB n H)
  have h2 := h.mono_left Nat.hyperfilter_le_atTop
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

/-- If the rung distributions converge along the WHOLE sequence of the rungs, `rungLimit` is
    that limit (the hyperfilter is finer than `atTop`). No hypothesis on the family. -/
theorem rungLimit_eq_of_tendsto_atTop (s : G → ℝ) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) (n : ℕ)
    {T : TemperedDistribution (SpacetimeN n) ℂ}
    (h : Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n) atTop (𝓝 T)) :
    rungLimit s β M hM a_UV φ n = T :=
  (h.mono_left Nat.hyperfilter_le_atTop).limUnder_eq

/-! ## 7. Translation of all the points by every vector of `ℝ^4` -/

/-- **TRANSLATION INVARIANCE, EVERY VECTOR** (raw form: a family on the rungs of one base,
    bounded uniformly in the rung and covariant at every rung). The lattice gives the vectors
    of the lattice of the rung `m`; a vector `c` is within `|a_UV| / 13^m` of one of them, and
    the bound of the rung distributions by the `L¹` norm turns the `L¹` continuity of the
    translations into the invariance of the limit. -/
theorem rungLimit_shift_invariant {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      φ m (x + v) (shiftConfig v U) = φ m x U)
    (n : ℕ) (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ) :
    rungLimit s β M hM a_UV φ n (schwartzShiftN n c F) = rungLimit s β M hM a_UV φ n F := by
  have hex : ∀ m : ℕ, ∃ c' : Spacetime4, (∀ μ : Fin 4, |c μ - c' μ| ≤ |a_UV / (13 : ℝ) ^ m|) ∧
      ∀ H : SchwartzMap (SpacetimeN n) ℂ,
        rungSchwinger s β M hM a_UV φ m n (schwartzShiftN n c' H) =
          rungSchwinger s β M hM a_UV φ m n H := by
    intro m
    unfold rungSchwinger
    have hNZ : NeZero (rungN M m) := ⟨(rungN_pos hM m).ne'⟩
    exact exists_near_shift_invariant s (β m) (cube4 (rungN M m)) (a_UV / (13 : ℝ) ^ m) (φ m)
      (hcov m) n c
  choose c' hc' hinv using hex
  refine rungLimit_eq_of_tendsto_sub hs β M hM a_UV φ hB n ?_
  have hdiff : ∀ m : ℕ,
      ‖rungSchwinger s β M hM a_UV φ m n (schwartzShiftN n c F) -
        rungSchwinger s β M hM a_UV φ m n F‖ ≤
      B ^ n * ∫ x : SpacetimeN n, ‖F (x - fun _ : Fin n ↦ c - c' m) - F x‖ := by
    intro m
    have e1 : rungSchwinger s β M hM a_UV φ m n (schwartzShiftN n c F) -
        rungSchwinger s β M hM a_UV φ m n F =
        rungSchwinger s β M hM a_UV φ m n
          (schwartzShiftN n c F - schwartzShiftN n (c' m) F) := by
      rw [map_sub, hinv m F]
    rw [e1]
    refine (norm_rungSchwinger_le hs β M hM a_UV φ hB m n _).trans (le_of_eq ?_)
    congr 1
    have h := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
      (fun y : SpacetimeN n ↦ ‖F (y - fun _ : Fin n ↦ c - c' m) - F y‖)
      (fun _ : Fin n ↦ c' m)
    refine Eq.trans ?_ h
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    show ‖F (x - fun _ : Fin n ↦ c) - F (x - fun _ : Fin n ↦ c' m)‖ =
      ‖F (x - (fun _ : Fin n ↦ c' m) - fun _ : Fin n ↦ c - c' m) -
        F (x - fun _ : Fin n ↦ c' m)‖
    have e2 : x - (fun _ : Fin n ↦ c' m) - (fun _ : Fin n ↦ c - c' m) =
        x - fun _ : Fin n ↦ c := by
      funext i μ
      simp only [Pi.sub_apply]
      ring
    rw [e2]
  have hspacing : Tendsto (fun m : ℕ ↦ |a_UV / (13 : ℝ) ^ m|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ a_UV / (13 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have h2 := h1.abs
    rw [abs_zero] at h2
    exact h2
  have hδ : Tendsto (fun m : ℕ ↦ (fun _ : Fin n ↦ c - c' m : SpacetimeN n)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro μ
    show Tendsto (fun m : ℕ ↦ c μ - c' m μ) atTop (𝓝 0)
    refine squeeze_zero_norm (fun m ↦ ?_) hspacing
    rw [Real.norm_eq_abs]
    exact hc' m μ
  have hL1 : Tendsto (fun m : ℕ ↦ ∫ x : SpacetimeN n, ‖F (x - fun _ : Fin n ↦ c - c' m) - F x‖)
      atTop (𝓝 0) := (tendsto_integral_norm_comp_sub_sub n F).comp hδ
  have hlim : Tendsto (fun m : ℕ ↦
      B ^ n * ∫ x : SpacetimeN n, ‖F (x - fun _ : Fin n ↦ c - c' m) - F x‖) atTop (𝓝 0) := by
    have h := hL1.const_mul (B ^ n)
    rw [mul_zero] at h
    exact h
  exact squeeze_zero_norm hdiff hlim

/-! ## 8. The period of the torus, the permutations, reality, no point -/

/-- **THE PERIOD OF THE TORUS** (raw form): `rungLimit` is invariant under the translation of
    any one point by the period `M · a_UV` along any axis (lane A6's
    `rungSchwinger_slotShift_period`; at `a_UV = 0` the period is `0`). -/
theorem rungLimit_slotShift_period {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (n : ℕ) (i : Fin n) (μ : Fin 4) (F : SchwartzMap (SpacetimeN n) ℂ) :
    rungLimit s β M hM a_UV φ n (slotShift n i (Pi.single μ ((M : ℝ) * a_UV)) F) =
      rungLimit s β M hM a_UV φ n F := by
  by_cases ha : a_UV = 0
  · subst ha
    have h0 : slotShift n i (Pi.single μ ((M : ℝ) * 0)) F = F := by
      rw [mul_zero, Pi.single_zero]
      ext x
      simp [slotShift]
    rw [h0]
  · exact rungLimit_congr hs β M hM a_UV φ hB n
      (fun m ↦ rungSchwinger_slotShift_period s β M hM ha φ m n i μ F)

/-- **PERMUTATIONS** (raw form): `rungLimit` is invariant under the permutations of the
    points. -/
theorem rungLimit_perm_invariant {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (n : ℕ) (perm : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ) :
    rungLimit s β M hM a_UV φ n (schwartzPermN n perm F) = rungLimit s β M hM a_UV φ n F :=
  rungLimit_congr hs β M hM a_UV φ hB n (fun m ↦ by
    unfold rungSchwinger
    have hNZ : NeZero (rungN M m) := ⟨(rungN_pos hM m).ne'⟩
    exact latticeSchwinger_perm s (β m) (cube4 (rungN M m)) (a_UV / (13 : ℝ) ^ m) (φ m) n
      perm F)

/-- **REAL ON REAL TEST FUNCTIONS** (raw form). -/
theorem rungLimit_im_eq_zero {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) (hF : ∀ x : SpacetimeN n, (F x).im = 0) :
    (rungLimit s β M hM a_UV φ n F).im = 0 := by
  have h1 := (Complex.continuous_im.tendsto (rungLimit s β M hM a_UV φ n F)).comp
    (tendsto_rungSchwinger_apply hs β M hM a_UV φ hB n F)
  have e : (Complex.im ∘ fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n F) =
      fun _ : ℕ ↦ (0 : ℝ) := by
    funext m
    show (rungSchwinger s β M hM a_UV φ m n F).im = 0
    unfold rungSchwinger
    have hNZ : NeZero (rungN M m) := ⟨(rungN_pos hM m).ne'⟩
    exact latticeSchwinger_im_eq_zero s (β m) (cube4 (rungN M m)) (a_UV / (13 : ℝ) ^ m) (φ m)
      n F hF
  rw [e] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **NO POINT** (raw form): at `n = 0`, `rungLimit` is the evaluation. -/
theorem rungLimit_zero_apply {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (F : SchwartzMap (SpacetimeN 0) ℂ) :
    rungLimit s β M hM a_UV φ 0 F = F 0 := by
  have h1 := tendsto_rungSchwinger_apply hs β M hM a_UV φ hB 0 F
  have e : (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m 0 F) = fun _ : ℕ ↦ F 0 := by
    funext m
    unfold rungSchwinger
    have hNZ : NeZero (rungN M m) := ⟨(rungN_pos hM m).ne'⟩
    exact latticeSchwinger_zero_apply hs (β m) (cube4 (rungN M m)) (a_UV / (13 : ℝ) ^ m) (φ m) F
  rw [e] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **THE RIGIDITY, FOR THE HYPERFILTER LIMIT** (raw form; lane A6's
    `slot_translation_invariant_of_periodic_of_o4` applied to `rungLimit` through the period of
    the torus). IF `rungLimit n` is invariant under the diagonal action of `O(4)`, THEN it is
    invariant under the translation of each point alone by every vector: it does not depend on
    the points. No `O(4)` invariance is proved in this module. -/
theorem rungLimit_slot_invariant_of_o4 {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) {a_UV : ℝ} (ha : 0 < a_UV)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) {B : ℝ}
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G),
      |φ m x U| ≤ B)
    (n : ℕ)
    (hrot : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit s β M hM a_UV φ n (schwartzO4N n R F) = rungLimit s β M hM a_UV φ n F) :
    ∀ (i : Fin n) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit s β M hM a_UV φ n (slotShift n i w F) = rungLimit s β M hM a_UV φ n F :=
  slot_translation_invariant_of_periodic_of_o4 n (fun F ↦ rungLimit s β M hM a_UV φ n F)
    ((M : ℝ) * a_UV) (mul_pos (Nat.cast_pos.mpr hM) ha)
    (fun i μ F ↦ rungLimit_slotShift_period hs β M hM a_UV φ hB n i μ F) hrot

end Lattice

/-! ## 9. The class: a site field on every torus, bounded uniformly, covariant -/

/-- **THE CLASS.** A family of site fields given on EVERY torus at once (indexed by the four
    sides `N`), bounded by one constant on all the tori and covariant under the site
    translations of each torus. It does not depend on a base side. Lane A6's `plaqSiteField` is
    a term (`plaqFamily`). -/
structure SiteFieldFamily (G : Type*) [MeasurableSpace G] where
  /-- the site field on the torus of sides `N` -/
  φ : ∀ N : Fin 4 → ℕ, Site4D N → (Link4D N → G) → ℝ
  /-- the bound, uniform in the torus -/
  B : ℝ
  bound : ∀ (N : Fin 4 → ℕ) (x : Site4D N) (U : Link4D N → G), |φ N x U| ≤ B
  covariant : ∀ (N : Fin 4 → ℕ) (x v : Site4D N) (U : Link4D N → G),
    φ N (x + v) (shiftConfig v U) = φ N x U

section TheClass

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

namespace SiteFieldFamily

/-- The family read on the tori of the rungs of the base side `M`: the torus of the rung `m`
    is the cube of side `13^m M`. -/
def rung (Φ : SiteFieldFamily G) (M : ℕ) :
    ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ :=
  fun m ↦ Φ.φ (cube4 (rungN M m))

lemma rung_bound (Φ : SiteFieldFamily G) (M : ℕ) (m : ℕ) (x : Site4D (cube4 (rungN M m)))
    (U : Link4D (cube4 (rungN M m)) → G) : |Φ.rung M m x U| ≤ Φ.B :=
  Φ.bound (cube4 (rungN M m)) x U

lemma rung_covariant (Φ : SiteFieldFamily G) (M : ℕ) (m : ℕ)
    (x v : Site4D (cube4 (rungN M m))) (U : Link4D (cube4 (rungN M m)) → G) :
    Φ.rung M m (x + v) (shiftConfig v U) = Φ.rung M m x U :=
  Φ.covariant (cube4 (rungN M m)) x v U

/-- **STATEMENT 1, THE LIMIT.** For every family of the class, every base side and every `n`,
    the rung distributions converge along the hyperfilter to `rungLimit`, in the topology of
    `TemperedDistribution (SpacetimeN n) ℂ`. -/
theorem tendsto_rungSchwinger_rungLimit (Φ : SiteFieldFamily G) {s : G → ℝ}
    (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (n : ℕ) :
    Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV (Φ.rung M) m n)
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (rungLimit s β M hM a_UV (Φ.rung M) n)) :=
  RungSchwingerLimit.tendsto_rungSchwinger_rungLimit hs β M hM a_UV (Φ.rung M)
    (Φ.rung_bound M) n

/-- **STATEMENT 1, THE BOUND.** `‖rungLimit n F‖ ≤ B ^ n ‖F‖_{L¹}`. -/
theorem norm_rungLimit_le (Φ : SiteFieldFamily G) {s : G → ℝ}
    (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (n : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    ‖rungLimit s β M hM a_UV (Φ.rung M) n F‖ ≤ Φ.B ^ n * ∫ x : SpacetimeN n, ‖F x‖ :=
  RungSchwingerLimit.norm_rungLimit_le hs β M hM a_UV (Φ.rung M) (Φ.rung_bound M) n F

/-- **STATEMENT 2.** `rungLimit n` is invariant under the translation of all the points by one
    vector, for EVERY vector of `ℝ^4`. -/
theorem rungLimit_shift_invariant (Φ : SiteFieldFamily G) {s : G → ℝ}
    (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (n : ℕ)
    (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ) :
    rungLimit s β M hM a_UV (Φ.rung M) n (schwartzShiftN n c F) =
      rungLimit s β M hM a_UV (Φ.rung M) n F :=
  RungSchwingerLimit.rungLimit_shift_invariant hs β M hM a_UV (Φ.rung M) (Φ.rung_bound M)
    (Φ.rung_covariant M) n c F

/-- **STATEMENT 3, THE PERIOD.** `rungLimit n` is periodic in each point, along each axis,
    with the period `M · a_UV` of the torus of the rungs. -/
theorem rungLimit_slotShift_period (Φ : SiteFieldFamily G) {s : G → ℝ}
    (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (n : ℕ)
    (i : Fin n) (μ : Fin 4) (F : SchwartzMap (SpacetimeN n) ℂ) :
    rungLimit s β M hM a_UV (Φ.rung M) n (slotShift n i (Pi.single μ ((M : ℝ) * a_UV)) F) =
      rungLimit s β M hM a_UV (Φ.rung M) n F :=
  RungSchwingerLimit.rungLimit_slotShift_period hs β M hM a_UV (Φ.rung M) (Φ.rung_bound M)
    n i μ F

/-- **STATEMENT 3, THE PERMUTATIONS.** `rungLimit n` is invariant under the permutations of
    the points. -/
theorem rungLimit_perm_invariant (Φ : SiteFieldFamily G) {s : G → ℝ}
    (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (n : ℕ)
    (perm : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ) :
    rungLimit s β M hM a_UV (Φ.rung M) n (schwartzPermN n perm F) =
      rungLimit s β M hM a_UV (Φ.rung M) n F :=
  RungSchwingerLimit.rungLimit_perm_invariant hs β M hM a_UV (Φ.rung M) (Φ.rung_bound M)
    n perm F

/-- **STATEMENT 3, REALITY.** `rungLimit n` takes a real value on a real test function. -/
theorem rungLimit_im_eq_zero (Φ : SiteFieldFamily G) {s : G → ℝ}
    (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (n : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) (hF : ∀ x : SpacetimeN n, (F x).im = 0) :
    (rungLimit s β M hM a_UV (Φ.rung M) n F).im = 0 :=
  RungSchwingerLimit.rungLimit_im_eq_zero hs β M hM a_UV (Φ.rung M) (Φ.rung_bound M) n F hF

/-- **STATEMENT 3, NO POINT.** At `n = 0`, `rungLimit` is the evaluation. -/
theorem rungLimit_zero_apply (Φ : SiteFieldFamily G) {s : G → ℝ}
    (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ)
    (F : SchwartzMap (SpacetimeN 0) ℂ) :
    rungLimit s β M hM a_UV (Φ.rung M) 0 F = F 0 :=
  RungSchwingerLimit.rungLimit_zero_apply hs β M hM a_UV (Φ.rung M) (Φ.rung_bound M) F

/-- **THE RIGIDITY ON THE CLASS.** IF `rungLimit n` of a family of the class is invariant under
    the diagonal action of `O(4)`, THEN it is invariant under the translation of each point
    alone by every vector. No `O(4)` invariance is proved in this module. -/
theorem rungLimit_slot_invariant_of_o4 (Φ : SiteFieldFamily G) {s : G → ℝ}
    (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) {a_UV : ℝ} (ha : 0 < a_UV) (n : ℕ)
    (hrot : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit s β M hM a_UV (Φ.rung M) n (schwartzO4N n R F) =
        rungLimit s β M hM a_UV (Φ.rung M) n F) :
    ∀ (i : Fin n) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit s β M hM a_UV (Φ.rung M) n (slotShift n i w F) =
        rungLimit s β M hM a_UV (Φ.rung M) n F :=
  RungSchwingerLimit.rungLimit_slot_invariant_of_o4 hs β M hM ha (Φ.rung M) (Φ.rung_bound M)
    n hrot

end SiteFieldFamily

/-! ## 10. The plaquette family: `rungLimit` is lane A6's Lebesgue limit -/

/-- Lane A6's plaquette field (`plaqSiteField s`: the mean over the six planes at the site of
    `s (U_p) / s 1`) is a family of the class, with the bound `1`. -/
def plaqFamily (s : G → ℝ) (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1) :
    SiteFieldFamily G where
  φ := fun _ ↦ plaqSiteField s
  B := 1
  bound := fun _ x U ↦ abs_plaqSiteField_le_one habs hs1 x U
  covariant := fun _ x v U ↦ plaqSiteField_shift s x v U

/-- The rung distributions of `plaqFamily` are lane A6's `plaqRungSchwinger`. -/
lemma rungSchwinger_plaqFamily (s : G → ℝ) (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (m n : ℕ) :
    rungSchwinger s β M hM a_UV ((plaqFamily s habs hs1).rung M) m n =
      plaqRungSchwinger s β M hM a_UV m n := rfl

/-- **STATEMENT 5.** For lane A6's plaquette family and a schedule tending to infinity,
    `rungLimit` is lane A6's limit: Lebesgue measure on `(ℝ^4)^n`. -/
theorem rungLimit_plaqFamily {s : G → ℝ} (hs : Continuous s) (habs : ∀ g : G, |s g| ≤ s 1)
    (hs1 : 0 < s 1) {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (M : ℕ) (hM : 0 < M) (a_UV : ℝ)
    (n : ℕ) :
    rungLimit s β M hM a_UV ((plaqFamily s habs hs1).rung M) n = lebesgueTD n :=
  ((tendsto_plaqRungSchwinger hs habs hs1 hβ M hM a_UV n).mono_left
    Nat.hyperfilter_le_atTop).limUnder_eq

/-! ## 11. The control: a family of the class with no limit along `atTop` -/

/-- **THE OSCILLATING FAMILY.** On the torus of sides `N` the constant site field
    `(-1) ^ v₁₃(N 0)`, the parity of the 13-adic valuation of the first side. It is bounded by
    `1` and covariant. On the rung `m` of the base `M` it is the constant `(-1) ^ (m + v₁₃(M))`. -/
def oscFamily (G : Type*) [MeasurableSpace G] : SiteFieldFamily G where
  φ := fun N _ _ ↦ (-1 : ℝ) ^ padicValNat 13 (N 0)
  B := 1
  bound := fun N _ _ ↦ by simp
  covariant := fun _ _ _ _ ↦ rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma padicValNat_rungN {M : ℕ} (hM : 0 < M) (m : ℕ) :
    padicValNat 13 (rungN M m) = m + padicValNat 13 M := by
  have h13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  unfold rungN
  rw [padicValNat.mul (pow_ne_zero m (by norm_num)) hM.ne', padicValNat.prime_pow]

/-- The rung distributions of the oscillating family: `((-1) ^ (m + v₁₃(M))) ^ n` times
    Lebesgue measure. -/
theorem rungSchwinger_oscFamily {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ) (m n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n F =
      (∫ x : SpacetimeN n, F x) * ((((-1 : ℝ) ^ (m + padicValNat 13 M)) ^ n : ℝ) : ℂ) := by
  unfold rungSchwinger
  have hNZ : NeZero (rungN M m) := ⟨(rungN_pos hM m).ne'⟩
  have hφ : (oscFamily G).rung M m =
      fun (_ : Site4D (cube4 (rungN M m))) (_ : Link4D (cube4 (rungN M m)) → G) ↦
        (-1 : ℝ) ^ (m + padicValNat 13 M) := by
    funext x U
    show (-1 : ℝ) ^ padicValNat 13 (rungN M m) = (-1 : ℝ) ^ (m + padicValNat 13 M)
    rw [padicValNat_rungN hM m]
  rw [hφ]
  exact latticeSchwinger_const hs (β m) (cube4 (rungN M m)) (a_UV / (13 : ℝ) ^ m)
    ((-1 : ℝ) ^ (m + padicValNat 13 M)) n F

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A Schwartz function on `(ℝ^4)^n` with a nonzero integral (a bump function). -/
lemma exists_schwartz_integral_ne_zero (n : ℕ) :
    ∃ F : SchwartzMap (SpacetimeN n) ℂ, ∫ x : SpacetimeN n, F x ≠ 0 := by
  obtain ⟨f⟩ : Nonempty (ContDiffBump (0 : SpacetimeN n)) := ⟨default⟩
  have hcs : HasCompactSupport (Complex.ofRealCLM ∘ (f : SpacetimeN n → ℝ)) :=
    f.hasCompactSupport.comp_left rfl
  have hsm : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ (f : SpacetimeN n → ℝ)) :=
    Complex.ofRealCLM.contDiff.comp f.contDiff
  refine ⟨hcs.toSchwartzMap hsm, ?_⟩
  have h : ∫ x : SpacetimeN n, (hcs.toSchwartzMap hsm) x =
      Complex.ofRealCLM (∫ x : SpacetimeN n, f x) :=
    Complex.ofRealCLM.integral_comp_comm
      (f.integrable (μ := (volume : Measure (SpacetimeN n))))
  rw [h, Complex.ofRealCLM_apply]
  exact Complex.ofReal_ne_zero.mpr
    (f.integral_pos (μ := (volume : Measure (SpacetimeN n)))).ne'

/-- **STATEMENT 4, THE CONTROL.** For the oscillating family, at every base side and every
    schedule, the rung distributions of every odd number of points (in particular `n = 1`) have
    NO limit along `atTop`: they are `± Lebesgue` with the sign alternating in the rung. The
    limit along the hyperfilter exists (statement 1); the limit along the whole sequence of the
    rungs does not, on the class. -/
theorem not_tendsto_rungSchwinger_oscFamily {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ)
    (M : ℕ) (hM : 0 < M) (a_UV : ℝ) {n : ℕ} (hn : Odd n) :
    ¬ ∃ T : TemperedDistribution (SpacetimeN n) ℂ,
      Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n) atTop
        (𝓝 T) := by
  rintro ⟨T, hT⟩
  obtain ⟨F, hF⟩ := exists_schwartz_integral_ne_zero n
  have hpt := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hT F
  obtain ⟨I, hI⟩ : ∃ I : ℂ, I = ∫ x : SpacetimeN n, F x := ⟨_, rfl⟩
  have hval : ∀ m : ℕ, rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n F =
      I * (((-1 : ℝ) ^ (m + padicValNat 13 M) : ℝ) : ℂ) := by
    intro m
    rw [rungSchwinger_oscFamily hs β M hM a_UV m n F, hI]
    have hpow : ((-1 : ℝ) ^ (m + padicValNat 13 M)) ^ n = (-1 : ℝ) ^ (m + padicValNat 13 M) := by
      rw [← pow_mul, mul_comm, pow_mul, hn.neg_one_pow]
    rw [hpow]
  have hfun : (fun m : ℕ ↦ rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n F) =
      fun m : ℕ ↦ I * (((-1 : ℝ) ^ (m + padicValNat 13 M) : ℝ) : ℂ) := funext hval
  rw [hfun] at hpt
  -- the shifted sequence is the negative of the sequence
  have hshift := hpt.comp (tendsto_add_atTop_nat 1)
  have hneg : ((fun m : ℕ ↦ I * (((-1 : ℝ) ^ (m + padicValNat 13 M) : ℝ) : ℂ)) ∘
      fun m : ℕ ↦ m + 1) = fun m : ℕ ↦ -(I * (((-1 : ℝ) ^ (m + padicValNat 13 M) : ℝ) : ℂ)) := by
    funext m
    show I * (((-1 : ℝ) ^ (m + 1 + padicValNat 13 M) : ℝ) : ℂ) =
      -(I * (((-1 : ℝ) ^ (m + padicValNat 13 M) : ℝ) : ℂ))
    have e : (-1 : ℝ) ^ (m + 1 + padicValNat 13 M) = -((-1 : ℝ) ^ (m + padicValNat 13 M)) := by
      rw [show m + 1 + padicValNat 13 M = (m + padicValNat 13 M) + 1 by ring, pow_succ]
      ring
    rw [e]
    push_cast
    ring
  rw [hneg] at hshift
  have hTF : T F = -(T F) := tendsto_nhds_unique hshift hpt.neg
  have hTF0 : T F = 0 := by
    have h2 : (2 : ℂ) * T F = 0 := by linear_combination hTF
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h (by norm_num)
    · exact h
  -- the norms are constant
  have hnorm := hpt.norm
  have hnfun : (fun m : ℕ ↦ ‖I * (((-1 : ℝ) ^ (m + padicValNat 13 M) : ℝ) : ℂ)‖) =
      fun _ : ℕ ↦ ‖I‖ := by
    funext m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
      mul_one]
  rw [hnfun, hTF0, norm_zero] at hnorm
  have hI0 : ‖I‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
  rw [hI] at hI0
  exact hF (norm_eq_zero.mp hI0)

/-- The other side of the control: for an EVEN number of points the rung distributions of the
    oscillating family are Lebesgue measure at every rung, so they converge along `atTop`. -/
theorem tendsto_rungSchwinger_oscFamily_even {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ)
    (M : ℕ) (hM : 0 < M) (a_UV : ℝ) {n : ℕ} (hn : Even n) :
    Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n) atTop
      (𝓝 (lebesgueTD n)) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro F
  have hfun : (fun m : ℕ ↦ rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n F) =
      fun _ : ℕ ↦ lebesgueTD n F := by
    funext m
    rw [rungSchwinger_oscFamily hs β M hM a_UV m n F, lebesgueTD_apply]
    have hpow : ((-1 : ℝ) ^ (m + padicValNat 13 M)) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hn.neg_one_pow, one_pow]
    rw [hpow]
    simp
  rw [hfun]
  exact tendsto_const_nhds

/-- For an even number of points `rungLimit` of the oscillating family is Lebesgue measure. -/
theorem rungLimit_oscFamily_even {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ)
    (M : ℕ) (hM : 0 < M) (a_UV : ℝ) {n : ℕ} (hn : Even n) :
    rungLimit s β M hM a_UV ((oscFamily G).rung M) n = lebesgueTD n :=
  rungLimit_eq_of_tendsto_atTop s β M hM a_UV ((oscFamily G).rung M) n
    (tendsto_rungSchwinger_oscFamily_even hs β M hM a_UV hn)

/-- **THE LIMIT OF THE CONTROL DEPENDS ON THE ULTRAFILTER.** For an odd number of points,
    `rungLimit` of the oscillating family is Lebesgue measure or MINUS Lebesgue measure:
    the first if the rungs with `m + v₁₃(M)` even belong to the hyperfilter, the second if
    not. The limit along the hyperfilter is a choice among the limit points. -/
theorem rungLimit_oscFamily_odd {s : G → ℝ} (hs : Continuous s) (β : ℕ → ℝ)
    (M : ℕ) (hM : 0 < M) (a_UV : ℝ) {n : ℕ} (hn : Odd n) :
    (∀ F : SchwartzMap (SpacetimeN n) ℂ,
      rungLimit s β M hM a_UV ((oscFamily G).rung M) n F = ∫ x : SpacetimeN n, F x) ∨
    (∀ F : SchwartzMap (SpacetimeN n) ℂ,
      rungLimit s β M hM a_UV ((oscFamily G).rung M) n F = -∫ x : SpacetimeN n, F x) := by
  have hB := (oscFamily G).rung_bound M
  rcases Ultrafilter.mem_or_compl_mem (Filter.hyperfilter ℕ)
    {m : ℕ | Even (m + padicValNat 13 M)} with h | h
  · left
    intro F
    have h1 := tendsto_rungSchwinger_apply hs β M hM a_UV ((oscFamily G).rung M) hB n F
    have h2 : Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n F)
        ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
        (𝓝 (∫ x : SpacetimeN n, F x)) := by
      refine tendsto_const_nhds.congr' ?_
      have h' : {m : ℕ | Even (m + padicValNat 13 M)} ∈
          ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) := h
      filter_upwards [h'] with m hm
      have he : Even (m + padicValNat 13 M) := hm
      show (∫ x : SpacetimeN n, F x) =
        rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n F
      rw [rungSchwinger_oscFamily hs β M hM a_UV m n F, he.neg_one_pow, one_pow]
      simp
    exact tendsto_nhds_unique h1 h2
  · right
    intro F
    have h1 := tendsto_rungSchwinger_apply hs β M hM a_UV ((oscFamily G).rung M) hB n F
    have h2 : Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n F)
        ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
        (𝓝 (-∫ x : SpacetimeN n, F x)) := by
      refine tendsto_const_nhds.congr' ?_
      have h' : {m : ℕ | Even (m + padicValNat 13 M)}ᶜ ∈
          ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) := h
      filter_upwards [h'] with m hm
      have ho : Odd (m + padicValNat 13 M) := Nat.not_even_iff_odd.mp hm
      show (-∫ x : SpacetimeN n, F x) =
        rungSchwinger s β M hM a_UV ((oscFamily G).rung M) m n F
      rw [rungSchwinger_oscFamily hs β M hM a_UV m n F, ho.neg_one_pow, hn.neg_one_pow]
      push_cast
      ring
    exact tendsto_nhds_unique h1 h2

/-! ## 12. Gauge carriers -/

/-- **THE FIVE STATEMENTS FOR A GAUGE CARRIER.** For every compact gauge carrier `C` (the
    weight `C.wilsonPlaq = Re χ`), every schedule, every base side, every spacing and every
    family of the class: the limit along the hyperfilter of the rung distributions exists for
    every `n`, with the bound `B ^ n ‖F‖_{L¹}`; it is invariant under the translation of all
    the points by every vector of `ℝ^4`, periodic in each point with the period `M · a_UV`,
    invariant under the permutations of the points, real on real test functions, and the
    evaluation at `n = 0`. -/
theorem carrier_rungLimit {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℕ → ℝ) (M : ℕ)
    (hM : 0 < M) (a_UV : ℝ) (Φ : SiteFieldFamily G) :
    (∀ n : ℕ, Tendsto (fun m : ℕ ↦ rungSchwinger C.wilsonPlaq β M hM a_UV (Φ.rung M) m n)
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) n))) ∧
    (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      ‖rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) n F‖ ≤
        Φ.B ^ n * ∫ x : SpacetimeN n, ‖F x‖) ∧
    (∀ (n : ℕ) (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) n (schwartzShiftN n c F) =
        rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) n F) ∧
    (∀ (n : ℕ) (i : Fin n) (μ : Fin 4) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) n
          (slotShift n i (Pi.single μ ((M : ℝ) * a_UV)) F) =
        rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) n F) ∧
    (∀ (n : ℕ) (perm : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) n (schwartzPermN n perm F) =
        rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) n F) ∧
    (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ), (∀ x : SpacetimeN n, (F x).im = 0) →
      (rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) n F).im = 0) ∧
    (∀ F : SchwartzMap (SpacetimeN 0) ℂ,
      rungLimit C.wilsonPlaq β M hM a_UV (Φ.rung M) 0 F = F 0) :=
  ⟨fun n ↦ Φ.tendsto_rungSchwinger_rungLimit C.continuous_wilsonPlaq β M hM a_UV n,
    fun n F ↦ Φ.norm_rungLimit_le C.continuous_wilsonPlaq β M hM a_UV n F,
    fun n c F ↦ Φ.rungLimit_shift_invariant C.continuous_wilsonPlaq β M hM a_UV n c F,
    fun n i μ F ↦ Φ.rungLimit_slotShift_period C.continuous_wilsonPlaq β M hM a_UV n i μ F,
    fun n perm F ↦ Φ.rungLimit_perm_invariant C.continuous_wilsonPlaq β M hM a_UV n perm F,
    fun n F hF ↦ Φ.rungLimit_im_eq_zero C.continuous_wilsonPlaq β M hM a_UV n F hF,
    fun F ↦ Φ.rungLimit_zero_apply C.continuous_wilsonPlaq β M hM a_UV F⟩

/-- The plaquette family of a gauge carrier. -/
def carrierPlaqFamily {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) : SiteFieldFamily G :=
  plaqFamily C.wilsonPlaq (abs_wilsonPlaq_le C) (wilsonPlaq_one_pos C)

/-- **STATEMENT 5 FOR A GAUGE CARRIER.** -/
theorem carrier_rungLimit_plaqFamily {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (n : ℕ) :
    rungLimit C.wilsonPlaq β M hM a_UV ((carrierPlaqFamily C).rung M) n = lebesgueTD n :=
  rungLimit_plaqFamily C.continuous_wilsonPlaq (abs_wilsonPlaq_le C) (wilsonPlaq_one_pos C) hβ
    M hM a_UV n

/-- **STATEMENT 4 FOR A GAUGE CARRIER.** -/
theorem carrier_not_tendsto_rungSchwinger_oscFamily {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ)
    {n : ℕ} (hn : Odd n) :
    ¬ ∃ T : TemperedDistribution (SpacetimeN n) ℂ,
      Tendsto (fun m : ℕ ↦ rungSchwinger C.wilsonPlaq β M hM a_UV ((oscFamily G).rung M) m n)
        atTop (𝓝 T) :=
  not_tendsto_rungSchwinger_oscFamily C.continuous_wilsonPlaq β M hM a_UV hn

end TheClass

/-! ## 13. `SU(2)` -/

/-- **`SU(2)`, THE WILSON MEASURE.** The seven clauses of `carrier_rungLimit` for the
    fundamental Wilson action of `SU(2)`, every schedule, every base side, every family of the
    class. -/
theorem su2_rungLimit (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ)
    (Φ : SiteFieldFamily SU2Group) :
    (∀ n : ℕ, Tendsto
      (fun m : ℕ ↦ rungSchwinger su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) m n)
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 (rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) n))) ∧
    (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
      ‖rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) n F‖ ≤
        Φ.B ^ n * ∫ x : SpacetimeN n, ‖F x‖) ∧
    (∀ (n : ℕ) (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) n (schwartzShiftN n c F) =
        rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) n F) ∧
    (∀ (n : ℕ) (i : Fin n) (μ : Fin 4) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) n
          (slotShift n i (Pi.single μ ((M : ℝ) * a_UV)) F) =
        rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) n F) ∧
    (∀ (n : ℕ) (perm : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ),
      rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) n (schwartzPermN n perm F) =
        rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) n F) ∧
    (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ), (∀ x : SpacetimeN n, (F x).im = 0) →
      (rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) n F).im = 0) ∧
    (∀ F : SchwartzMap (SpacetimeN 0) ℂ,
      rungLimit su2GaugeCarrier.wilsonPlaq β M hM a_UV (Φ.rung M) 0 F = F 0) :=
  carrier_rungLimit su2GaugeCarrier β M hM a_UV Φ

end

end Aperanton.RungSchwingerLimit

#print axioms Aperanton.RungSchwingerLimit.exists_tendsto_hyperfilter_of_L1_bound
#print axioms Aperanton.RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub
#print axioms Aperanton.RungSchwingerLimit.latticeSchwinger_shift_lattice
#print axioms Aperanton.RungSchwingerLimit.tendsto_rungSchwinger_rungLimit
#print axioms Aperanton.RungSchwingerLimit.rungLimit_shift_invariant
#print axioms Aperanton.RungSchwingerLimit.SiteFieldFamily.tendsto_rungSchwinger_rungLimit
#print axioms Aperanton.RungSchwingerLimit.SiteFieldFamily.norm_rungLimit_le
#print axioms Aperanton.RungSchwingerLimit.SiteFieldFamily.rungLimit_shift_invariant
#print axioms Aperanton.RungSchwingerLimit.SiteFieldFamily.rungLimit_slotShift_period
#print axioms Aperanton.RungSchwingerLimit.SiteFieldFamily.rungLimit_perm_invariant
#print axioms Aperanton.RungSchwingerLimit.SiteFieldFamily.rungLimit_im_eq_zero
#print axioms Aperanton.RungSchwingerLimit.SiteFieldFamily.rungLimit_zero_apply
#print axioms Aperanton.RungSchwingerLimit.not_tendsto_rungSchwinger_oscFamily
#print axioms Aperanton.RungSchwingerLimit.tendsto_rungSchwinger_oscFamily_even
#print axioms Aperanton.RungSchwingerLimit.rungLimit_plaqFamily
#print axioms Aperanton.RungSchwingerLimit.rungLimit_eq_of_tendsto_atTop
#print axioms Aperanton.RungSchwingerLimit.rungLimit_oscFamily_even
#print axioms Aperanton.RungSchwingerLimit.rungLimit_oscFamily_odd
#print axioms Aperanton.RungSchwingerLimit.SiteFieldFamily.rungLimit_slot_invariant_of_o4
#print axioms Aperanton.RungSchwingerLimit.carrier_rungLimit
#print axioms Aperanton.RungSchwingerLimit.carrier_rungLimit_plaqFamily
#print axioms Aperanton.RungSchwingerLimit.carrier_not_tendsto_rungSchwinger_oscFamily
#print axioms Aperanton.RungSchwingerLimit.su2_rungLimit
