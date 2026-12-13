/-
  Aperanton/LatticeSchwingerO4.lean -- ΠΕΡΙΣΤΡΟΦΗ (`peristrophe`), lane A6 of 2026-11-15:
  lattice Schwinger distributions of the Wilson measure as tempered distributions, the limit of
  the plaquette field along the rungs and its O(4) invariance WITHOUT a bound on the rotation
  defect, and the rigidity of the torus reading of the rungs.

  Serves: `DOCS/III-PERISTROPHE-THE-TURNING-OF-THE-RUNGS.md`.

  What is proved here (kernel, no hypothesis on correlations, no rotation bound):
    1. `ymExpect4D_shiftConfig`: the Wilson expectation `ymExpect4D` on the torus is invariant
       under the site translations.
    2. `ymExpect4D_energy_le`: for a continuous single-plaquette weight `s` with maximum at the
       identity, the expected mean plaquette deficit `s 1 - s (U_p)` tends to zero as `β → ∞`,
       UNIFORMLY IN THE BOX (lower bound of the partition function on a product neighbourhood
       of the identity).
    3. `latticeSchwinger`: for ANY site field `φ`, the lattice Schwinger distribution
       `F ↦ ∫ F(x) ⟨φ(x₁) ⋯ φ(xₙ)⟩ dx` (the field constant on the cells of side `a`, the
       expectation the Wilson one on `linkHaar4D`: `latticeSchwinger_apply`), a
       `TemperedDistribution (SpacetimeN n) ℂ`.
    4. `tendsto_latticeSchwinger_plaq`, `tendsto_plaqRungSchwinger`: for the plaquette field
       `plaqSiteField` (mean over the six planes of `s (U_p) / s 1`) along any tori, any spacings
       and couplings `β m → ∞`, in particular along the rungs (side `13^m M`, spacing
       `a_UV / 13^m`), the lattice Schwinger distributions converge to Lebesgue measure.
       `plaq_latticeSchwinger_sub_lebesgue_le`: the distance to Lebesgue measure is at most
       `ε ‖F‖_{L¹}` for `β ≥ β₀(ε, n)`, for every box.
    5. `plaqRung_continuum_o4`: the statement of `continuum_schwartz_o4_of_tendsto_and_symanzik`
       for this family without its hypothesis `hrot`. `directRung0Weld_plaq_schwinger_limit`,
       `carrier_plaq_schwinger_limit`, `su2_plaq_schwinger_limit`: the limit exists along the
       rungs of every `DirectRung0Weld` and has the shapes of `hSchwinger_lim`, the O(4)
       conclusion, `hSchwinger_shift`, `hSchwinger_perm`, `hSchwinger_zero`.
    6. `slot_translation_invariant_of_periodic_of_o4` (THE RIGIDITY): a functional on the
       Schwartz functions of `n` points that is periodic in each argument and invariant under
       the diagonal O(4) is invariant under EVERY translation of each argument alone.
       `latticeSchwinger_slotShift_period`, `rung_limit_slot_invariant_of_o4`,
       `blockedWitness_rung_schwinger_slot_invariant`: the torus of the rungs has the same
       physical side `M · a_UV` at every rung, so a limit of lattice Schwinger distributions of
       ANY site fields read off these tori is O(4)-invariant only if its Schwinger functions do
       not depend on the points.
    7. `interfaceIState_time_period_forces_zero_connected`: at a cold rung, an expectation
       `evLat m` with a finite time period on the pair `(refl x, x)` has, by the cluster bound of
       `InterfaceIState`, `evLat m (refl x · x) = (evLat m x)²`.

  Scope, stated flat:
    - The limit in 4 and 5 is Lebesgue measure: the limit field is the constant `1`. The
      argument uses neither the group, nor non-commutativity, nor the dimension four; it holds
      for every compact group and is the statement that the bare plaquette tends to `1`.
    - `hSchwinger_rot` in its own shape (the rate `169^{-m}`, the seminorm `(4, 2)`) is NOT
      proved for this family at `n ≥ 2`; `plaq_rotation_defect_le` gives the defect with the
      rate of the energy bound and the `L¹` norm; `latticeSchwinger_one_o4` gives defect zero at
      `n = 1`.
    - NOT proved: O(4) invariance of the limit of any field whose limit is not constant. By 6
      that cannot be read off tori of a fixed physical side.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.ClayYangMillsDefs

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

namespace Aperanton.Peristrophe

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs

noncomputable section

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## 1. Site translations of the torus preserve the Wilson expectation -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma shiftSite4D_add {N : Fin 4 → ℕ} (x v : Site4D N) (μ : Fin 4) :
    shiftSite4D (x + v) μ = shiftSite4D x μ + v := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp only [shiftSite4D, Function.update_self, Pi.add_apply]
    ring
  · simp only [shiftSite4D, Function.update_of_ne h, Pi.add_apply]

/-- The translation `(x, μ) ↦ (x + v, μ)` of the links of the torus. -/
def linkShiftEquiv {N : Fin 4 → ℕ} (v : Site4D N) : Link4D N ≃ Link4D N :=
  (Equiv.addRight v).prodCongr (Equiv.refl (Fin 4))

/-- The translation `(x, pq) ↦ (x + v, pq)` of the plaquettes of the torus. -/
def plaqShiftEquiv {N : Fin 4 → ℕ} (v : Site4D N) : Plaquette4D N ≃ Plaquette4D N :=
  (Equiv.addRight v).prodCongr (Equiv.refl _)

/-- The translated configuration: `(shiftConfig v U) (x + v, μ) = U (x, μ)`. -/
def shiftConfig {N : Fin 4 → ℕ} (v : Site4D N) : (Link4D N → G) ≃ᵐ (Link4D N → G) :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D N ↦ G) (linkShiftEquiv v)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
lemma shiftConfig_apply {N : Fin 4 → ℕ} (v : Site4D N) (U : Link4D N → G)
    (x : Site4D N) (μ : Fin 4) :
    shiftConfig v U (x + v, μ) = U (x, μ) := by
  unfold shiftConfig
  have he : ((x + v, μ) : Link4D N) = linkShiftEquiv v (x, μ) := rfl
  rw [he]
  change Equiv.piCongrLeft (fun _ : Link4D N ↦ G) (linkShiftEquiv v) U
    (linkShiftEquiv v (x, μ)) = _
  exact Equiv.piCongrLeft_apply_apply (fun _ : Link4D N ↦ G) (linkShiftEquiv v) U (x, μ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
lemma plaquetteHolonomy4D_shiftConfig {N : Fin 4 → ℕ} (v : Site4D N) (U : Link4D N → G)
    (x : Site4D N) (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) :
    plaquetteHolonomy4D (shiftConfig v U) (x + v, pq) = plaquetteHolonomy4D U (x, pq) := by
  simp only [plaquetteHolonomy4D, shiftSite4D_add, shiftConfig_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [BorelSpace G] in
lemma wilsonBoltzmann4D_shiftConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (v : Site4D N) (U : Link4D N → G) :
    wilsonBoltzmann4D s β (shiftConfig v U) = wilsonBoltzmann4D s β U := by
  unfold wilsonBoltzmann4D wilsonAction4D
  congr 2
  rw [← Equiv.sum_comp (plaqShiftEquiv v)
    (fun p : Plaquette4D N ↦ s (plaquetteHolonomy4D (shiftConfig v U) p))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨x, pq⟩
  change s (plaquetteHolonomy4D (shiftConfig v U) (x + v, pq)) = _
  rw [plaquetteHolonomy4D_shiftConfig]

omit [T2Space G] [SecondCountableTopology G] in
lemma measurePreserving_shiftConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (v : Site4D N) :
    MeasurePreserving (shiftConfig (G := G) v) (linkHaar4D G N) (linkHaar4D G N) := by
  unfold linkHaar4D shiftConfig
  exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
    (linkShiftEquiv v)

omit [T2Space G] [SecondCountableTopology G] in
/-- **Translation invariance of the Wilson expectation on the torus.** -/
theorem ymExpect4D_shiftConfig {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (v : Site4D N) (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ F (shiftConfig v U)) = ymExpect4D G s β N F := by
  unfold ymExpect4D
  congr 1
  have hmp := measurePreserving_shiftConfig (G := G) (N := N) v
  conv_rhs => rw [← hmp.map_eq, (shiftConfig (G := G) v).measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D s β U * F (shiftConfig v U) =
    wilsonBoltzmann4D s β (shiftConfig v U) * F (shiftConfig v U)
  rw [wilsonBoltzmann4D_shiftConfig]

omit [T2Space G] [SecondCountableTopology G] in
/-- A site-indexed observable that is covariant under translations has the same expectation at
    every site. -/
theorem ymExpect4D_site_const {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (β : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (x : Site4D N) :
    ymExpect4D G s β N (φ x) = ymExpect4D G s β N (φ 0) := by
  have h := ymExpect4D_shiftConfig (G := G) s β x (φ (0 + x))
  have hfun : (fun U : Link4D N → G ↦ φ (0 + x) (shiftConfig x U)) = φ 0 := by
    funext U
    exact hφ 0 x U
  rw [hfun, zero_add] at h
  exact h.symm

/-! ## 2. Linear and order properties of the Wilson expectation on continuous observables -/

lemma integrable_wB_mul {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F) :
    Integrable (fun U ↦ wilsonBoltzmann4D s β U * F U) (linkHaar4D G N) :=
  integrable_continuous_linkHaar4D G ((continuous_wilsonBoltzmann4D G hs β).mul hF)

theorem ymExpect4D_const {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) (c : ℝ) :
    ymExpect4D G s β N (fun _ ↦ c) = c := by
  unfold ymExpect4D
  rw [integral_mul_const]
  change wilsonPartition4D G s β N * c / wilsonPartition4D G s β N = c
  field_simp [(wilsonPartition4D_pos G hs β N).ne']

theorem ymExpect4D_sum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {ι : Type*} (t : Finset ι) (F : ι → (Link4D N → G) → ℝ)
    (hF : ∀ i ∈ t, Continuous (F i)) :
    ymExpect4D G s β N (fun U ↦ ∑ i ∈ t, F i U) = ∑ i ∈ t, ymExpect4D G s β N (F i) := by
  unfold ymExpect4D
  rw [← Finset.sum_div]
  congr 1
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum t fun i hi ↦ integrable_wB_mul hs β (hF i hi)

theorem ymExpect4D_sub {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H) :
    ymExpect4D G s β N (fun U ↦ F U - H U) =
      ymExpect4D G s β N F - ymExpect4D G s β N H := by
  unfold ymExpect4D
  rw [← sub_div]
  congr 1
  simp_rw [mul_sub]
  exact integral_sub (integrable_wB_mul hs β hF) (integrable_wB_mul hs β hH)

theorem ymExpect4D_div_const {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ)
    (β : ℝ) (F : (Link4D N → G) → ℝ) (c : ℝ) :
    ymExpect4D G s β N (fun U ↦ F U / c) = ymExpect4D G s β N F / c := by
  unfold ymExpect4D
  rw [div_right_comm]
  congr 1
  simp_rw [← mul_div_assoc]
  exact integral_div c _

/-- `|F| ≤ H` pointwise with `H` continuous gives `|⟨F⟩| ≤ ⟨H⟩`. No hypothesis on `F`. -/
theorem abs_ymExpect4D_le {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (β : ℝ) (F : (Link4D N → G) → ℝ) {H : (Link4D N → G) → ℝ} (hH : Continuous H)
    (hFH : ∀ U, |F U| ≤ H U) :
    |ymExpect4D G s β N F| ≤ ymExpect4D G s β N H := by
  unfold ymExpect4D
  have hZ := wilsonPartition4D_pos G hs β N
  rw [abs_div, abs_of_pos hZ]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  have h := norm_integral_le_of_norm_le (μ := linkHaar4D G N)
    (f := fun U ↦ wilsonBoltzmann4D s β U * F U)
    (integrable_wB_mul hs β hH) (Filter.Eventually.of_forall fun U ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wilsonBoltzmann4D_pos s β U)]
      exact mul_le_mul_of_nonneg_left (hFH U) (wilsonBoltzmann4D_pos s β U).le)
  rwa [Real.norm_eq_abs] at h

/-! ## 3. The energy bound: the mean plaquette deficit tends to zero, uniformly in the box -/

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] in
lemma exists_nhd_plaq {s : G → ℝ} (hs : Continuous s) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W, s 1 - s (a * b * c⁻¹ * d⁻¹) < ε := by
  have hcont : Continuous (fun q : G × G × G × G ↦
      s 1 - s (q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹)) := by
    refine continuous_const.sub (hs.comp ?_)
    exact ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).inv)).mul
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).inv)
  have hmem : {q : G × G × G × G | s 1 - s (q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹) < ε} ∈
      𝓝 (((1 : G), (1 : G), (1 : G), (1 : G)) : G × G × G × G) := by
    refine (hcont.isOpen_preimage _ isOpen_Iio).mem_nhds ?_
    simp [hε]
  rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq] at hmem
  obtain ⟨t₁, ht₁, r₁, hr₁, h₁⟩ := Filter.mem_prod_iff.mp hmem
  obtain ⟨t₂, ht₂, r₂, hr₂, h₂⟩ := Filter.mem_prod_iff.mp hr₁
  obtain ⟨t₃, ht₃, t₄, ht₄, h₃⟩ := Filter.mem_prod_iff.mp hr₂
  obtain ⟨W, hWsub, hWopen, h1W⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem ht₁ ht₂) (Filter.inter_mem ht₃ ht₄))
  refine ⟨W, hWopen, h1W, fun a ha b hb c hc d hd ↦ ?_⟩
  have hq : ((a, b, c, d) : G × G × G × G) ∈
      {q : G × G × G × G | s 1 - s (q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹) < ε} :=
    h₁ (Set.mk_mem_prod (hWsub ha).1.1 (h₂ (Set.mk_mem_prod (hWsub hb).1.2
      (h₃ (Set.mk_mem_prod (hWsub hc).2.1 (hWsub hd).2.2)))))
  exact hq

/-- **THE ENERGY BOUND.** For a continuous single-plaquette weight `s` with maximum at the
    identity: for every `η > 0` there is `β₀` such that for every `β ≥ β₀` and EVERY box `N` the
    Wilson expectation of the total plaquette deficit `∑_p (s 1 - s (U_p))` is at most
    `η` times the number of plaquettes. -/
theorem ymExpect4D_energy_le {s : G → ℝ} (hs : Continuous s) (hmax : ∀ g : G, s g ≤ s 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)],
      ymExpect4D G s β N (fun U ↦ ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p)))
        ≤ η * (Fintype.card (Plaquette4D N) : ℝ) := by
  classical
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := G))
    hs.continuousOn
  obtain ⟨δmax, hδmax⟩ : ∃ δmax : ℝ, δmax = s 1 - s g₀ + 1 := ⟨_, rfl⟩
  have hδ_le : ∀ g : G, s 1 - s g ≤ δmax := fun g ↦ by
    have h : s g₀ ≤ s g := hg₀ (Set.mem_univ g)
    rw [hδmax]
    linarith
  have hδmax_pos : 0 < δmax := by
    have h := hmax g₀
    rw [hδmax]
    linarith
  obtain ⟨W, hWo, h1W, hW⟩ := exists_nhd_plaq hs (ε := η / 4) (by positivity)
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (probHaar G W).toReal := ⟨_, rfl⟩
  have hv_pos : 0 < v := by
    rw [hv]
    exact ENNReal.toReal_pos (hWo.measure_pos (probHaar G) ⟨1, h1W⟩).ne' (measure_ne_top _ _)
  have hv_le : v ≤ 1 := by
    rw [hv]
    have h1 : probHaar G W ≤ 1 := prob_le_one
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    simpa using h2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -Real.log v := ⟨_, rfl⟩
  have hc_nonneg : 0 ≤ c := by
    rw [hc]
    linarith [Real.log_nonpos hv_pos.le hv_le]
  have hexpc : Real.exp (-c) = v := by
    rw [hc, neg_neg]
    exact Real.exp_log hv_pos
  refine ⟨(2 / (3 * η)) * (4 * c + 2 * δmax / η), fun β hβ N _ ↦ ?_⟩
  have hβ₀_nonneg : 0 ≤ (2 / (3 * η)) * (4 * c + 2 * δmax / η) := by positivity
  have hβ_nonneg : 0 ≤ β := le_trans hβ₀_nonneg hβ
  have hβ_key : 4 * c + 2 * δmax / η ≤ 3 * η / 2 * β := by
    have h := mul_le_mul_of_nonneg_left hβ (show (0 : ℝ) ≤ 3 * η / 2 by positivity)
    have e : 3 * η / 2 * ((2 / (3 * η)) * (4 * c + 2 * δmax / η)) = 4 * c + 2 * δmax / η := by
      field_simp
    linarith
  -- cardinalities
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∏ μ : Fin 4, N μ := ⟨_, rfl⟩
  have hS_pos : 0 < S := by
    rw [hS]
    exact Finset.prod_pos fun μ _ ↦ Nat.pos_of_ne_zero (NeZero.ne (N μ))
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (Fintype.card (Plaquette4D N) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Lk, hLkdef⟩ : ∃ Lk : ℕ, Lk = Fintype.card (Link4D N) := ⟨_, rfl⟩
  have hP : P = 6 * (S : ℝ) := by
    rw [hPdef, card_plaquette4D, hS]
    push_cast
    rfl
  have hLk : (Lk : ℝ) = 4 * (S : ℝ) := by
    rw [hLkdef, card_link4D, hS]
    push_cast
    rfl
  have hP_nonneg : 0 ≤ P := by
    rw [hP]
    positivity
  rw [← hPdef]
  obtain ⟨D, hD⟩ : ∃ D : (Link4D N → G) → ℝ,
      D = fun U ↦ ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p)) := ⟨_, rfl⟩
  rw [← hD]
  have hD_nonneg : ∀ U, 0 ≤ D U := fun U ↦ by
    rw [hD]
    exact Finset.sum_nonneg fun p _ ↦ sub_nonneg.mpr (hmax _)
  have hD_le : ∀ U, D U ≤ P * δmax := fun U ↦ by
    rw [hD, hPdef]
    calc ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p))
        ≤ ∑ _p : Plaquette4D N, δmax := Finset.sum_le_sum fun p _ ↦ hδ_le _
      _ = (Fintype.card (Plaquette4D N) : ℝ) * δmax := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hD_cont : Continuous D := by
    rw [hD]
    exact continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hwB : ∀ U, wilsonBoltzmann4D s β U = Real.exp (β * (P * s 1 - D U)) := fun U ↦ by
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    rw [hD, hPdef]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hwB_cont : Continuous (wilsonBoltzmann4D (N := N) s β) :=
    continuous_wilsonBoltzmann4D G (N := N) hs β
  have hZpos := wilsonPartition4D_pos G hs β N
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ = Real.exp (β * (P * s 1 - η / 2 * P)) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : ℝ, E₂ = Real.exp (β * (P * s 1 - η / 4 * P)) := ⟨_, rfl⟩
  have hE₁pos : 0 < E₁ := by rw [hE₁]; exact Real.exp_pos _
  -- the pointwise bound of the numerator
  have hpt : ∀ U, wilsonBoltzmann4D s β U * D U ≤
      η / 2 * P * wilsonBoltzmann4D s β U + P * δmax * E₁ := by
    intro U
    have hw_pos := wilsonBoltzmann4D_pos (N := N) s β U
    by_cases hcase : D U ≤ η / 2 * P
    · have h1 : wilsonBoltzmann4D s β U * D U ≤ wilsonBoltzmann4D s β U * (η / 2 * P) :=
        mul_le_mul_of_nonneg_left hcase hw_pos.le
      have h2 : 0 ≤ P * δmax * E₁ :=
        mul_nonneg (mul_nonneg hP_nonneg hδmax_pos.le) hE₁pos.le
      linarith
    · rw [not_le] at hcase
      have h1 : wilsonBoltzmann4D s β U ≤ E₁ := by
        rw [hwB U, hE₁]
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hβ_nonneg
        linarith
      have h2 : wilsonBoltzmann4D s β U * D U ≤ E₁ * (P * δmax) :=
        mul_le_mul h1 (hD_le U) (hD_nonneg U) hE₁pos.le
      have h3 : 0 ≤ η / 2 * P * wilsonBoltzmann4D s β U :=
        mul_nonneg (mul_nonneg (by positivity) hP_nonneg) hw_pos.le
      linarith
  have hint1 : Integrable (fun U ↦ wilsonBoltzmann4D s β U * D U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (hwB_cont.mul hD_cont)
  have hint2a : Integrable (fun U ↦ η / 2 * P * wilsonBoltzmann4D s β U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hwB_cont)
  have hnum : ∫ U, wilsonBoltzmann4D s β U * D U ∂(linkHaar4D G N) ≤
      η / 2 * P * wilsonPartition4D G s β N + P * δmax * E₁ := by
    have hint2 : Integrable (fun U ↦ η / 2 * P * wilsonBoltzmann4D s β U + P * δmax * E₁)
        (linkHaar4D G N) := hint2a.add (integrable_const (P * δmax * E₁))
    have h := integral_mono hint1 hint2 hpt
    rw [integral_add hint2a (integrable_const (P * δmax * E₁)), integral_const_mul,
      integral_const] at h
    simpa [wilsonPartition4D] using h
  -- the lower bound of the partition function
  have hZ_low : v ^ Lk * E₂ ≤ wilsonPartition4D G s β N := by
    obtain ⟨B, hB⟩ : ∃ B : Set (Link4D N → G), B = Set.univ.pi (fun _ : Link4D N ↦ W) :=
      ⟨_, rfl⟩
    have hBmeas : MeasurableSet B := by
      rw [hB]
      exact MeasurableSet.univ_pi fun _ ↦ hWo.measurableSet
    have hBmeasure : (linkHaar4D G N).real B = v ^ Lk := by
      rw [hB, hv, hLkdef]
      unfold linkHaar4D Measure.real
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
    have hptB : ∀ U, B.indicator (fun _ ↦ E₂) U ≤ wilsonBoltzmann4D s β U := by
      intro U
      by_cases hU : U ∈ B
      · rw [Set.indicator_of_mem hU, hwB U, hE₂]
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hβ_nonneg
        have hUe : ∀ e, U e ∈ W := fun e ↦ by
          rw [hB] at hU
          exact hU e (Set.mem_univ e)
        have hDU : D U ≤ η / 4 * P := by
          rw [hD, hPdef]
          calc ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p))
              ≤ ∑ _p : Plaquette4D N, η / 4 := Finset.sum_le_sum fun p _ ↦
                (hW _ (hUe _) _ (hUe _) _ (hUe _) _ (hUe _)).le
            _ = η / 4 * (Fintype.card (Plaquette4D N) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                ring
        linarith
      · rw [Set.indicator_of_notMem hU]
        exact (wilsonBoltzmann4D_pos s β U).le
    have hintB : Integrable (B.indicator (fun _ : Link4D N → G ↦ E₂)) (linkHaar4D G N) :=
      (integrable_const E₂).indicator hBmeas
    have h := integral_mono hintB (integrable_continuous_linkHaar4D G hwB_cont) hptB
    rw [integral_indicator_const _ hBmeas, hBmeasure, smul_eq_mul] at h
    exact h
  -- the comparison of the two exponentials
  have hX : 2 * δmax / η ≤ β * η * P / 4 - c * (Lk : ℝ) := by
    rw [hP, hLk]
    have h0 : (0 : ℝ) ≤ 2 * δmax / η := by positivity
    have h1 : (0 : ℝ) ≤ 3 * η / 2 * β - 4 * c := by linarith
    have h2 := mul_le_mul_of_nonneg_right hS1 h1
    linarith
  have hexpX : 2 * δmax / η ≤ Real.exp (β * η * P / 4 - c * (Lk : ℝ)) := by
    have h := Real.add_one_le_exp (β * η * P / 4 - c * (Lk : ℝ))
    linarith
  have hvE : v ^ Lk * E₂ = E₁ * Real.exp (β * η * P / 4 - c * (Lk : ℝ)) := by
    rw [← hexpc, ← Real.exp_nat_mul, hE₁, hE₂, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hδexp : δmax ≤ η / 2 * Real.exp (β * η * P / 4 - c * (Lk : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hexpX (show (0 : ℝ) ≤ η / 2 by positivity)
    have e : η / 2 * (2 * δmax / η) = δmax := by field_simp
    linarith
  have hkey : P * δmax * E₁ ≤ η / 2 * P * (v ^ Lk * E₂) := by
    rw [hvE]
    calc P * δmax * E₁ = P * E₁ * δmax := by ring
      _ ≤ P * E₁ * (η / 2 * Real.exp (β * η * P / 4 - c * (Lk : ℝ))) :=
          mul_le_mul_of_nonneg_left hδexp (mul_nonneg hP_nonneg hE₁pos.le)
      _ = η / 2 * P * (E₁ * Real.exp (β * η * P / 4 - c * (Lk : ℝ))) := by ring
  unfold ymExpect4D
  rw [div_le_iff₀ hZpos]
  have hηP : 0 ≤ η / 2 * P := mul_nonneg (by positivity) hP_nonneg
  calc ∫ U, wilsonBoltzmann4D s β U * D U ∂(linkHaar4D G N)
      ≤ η / 2 * P * wilsonPartition4D G s β N + P * δmax * E₁ := hnum
    _ ≤ η / 2 * P * wilsonPartition4D G s β N + η / 2 * P * (v ^ Lk * E₂) := by linarith
    _ ≤ η / 2 * P * wilsonPartition4D G s β N + η / 2 * P * wilsonPartition4D G s β N := by
        have h := mul_le_mul_of_nonneg_left hZ_low hηP
        linarith
    _ = η * P * wilsonPartition4D G s β N := by ring

/-! ## 4. The plaquette site field -/

/-- The normalized plaquette field at the site `x`: the mean over the six planes through `x` of
    `s (U_p) / s 1`. For `SU(2)` with `s = Re tr` this is the mean of `(1/2) Re tr U_p`. -/
def plaqSiteField (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq))) / (6 * s 1)

lemma continuous_plaqSiteField {s : G → ℝ} (hs : Continuous s) {N : Fin 4 → ℕ} (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ plaqSiteField s x U) := by
  unfold plaqSiteField
  exact (continuous_finsetSum _ fun pq _ ↦
    hs.comp (continuous_plaquetteHolonomy4D G (x, pq))).div_const _

lemma plaqSiteField_shift (s : G → ℝ) {N : Fin 4 → ℕ} (x v : Site4D N) (U : Link4D N → G) :
    plaqSiteField s (x + v) (shiftConfig v U) = plaqSiteField s x U := by
  simp only [plaqSiteField, plaquetteHolonomy4D_shiftConfig]

lemma abs_plaqSiteField_le_one {s : G → ℝ} (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    |plaqSiteField s x U| ≤ 1 := by
  unfold plaqSiteField
  have h6 : (0 : ℝ) < 6 * s 1 := by positivity
  rw [abs_div, abs_of_pos h6, div_le_one h6]
  calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s (plaquetteHolonomy4D U (x, pq))|
      ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, |s (plaquetteHolonomy4D U (x, pq))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s 1 :=
        Finset.sum_le_sum fun pq _ ↦ habs _
    _ = 6 * s 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_orientedPlanes4D, nsmul_eq_mul]
        norm_num

lemma one_sub_plaqSiteField {s : G → ℝ} (hs1 : 0 < s 1) {N : Fin 4 → ℕ} (x : Site4D N)
    (U : Link4D N → G) :
    1 - plaqSiteField s x U =
      (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (s 1 - s (plaquetteHolonomy4D U (x, pq)))) / (6 * s 1) := by
  unfold plaqSiteField
  have h6 : (6 : ℝ) * s 1 ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_orientedPlanes4D,
    nsmul_eq_mul, sub_div]
  congr 1
  rw [eq_div_iff h6]
  norm_num

lemma sum_one_sub_plaqSiteField {s : G → ℝ} (hs1 : 0 < s 1) {N : Fin 4 → ℕ}
    [∀ μ, NeZero (N μ)] (U : Link4D N → G) :
    ∑ x : Site4D N, (1 - plaqSiteField s x U) =
      (∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p))) / (6 * s 1) := by
  simp_rw [one_sub_plaqSiteField hs1]
  rw [← Finset.sum_div, Fintype.sum_prod_type]

/-- **THE SITE FORM OF THE ENERGY BOUND.** For every `η > 0` there is `β₀` such that for every
    `β ≥ β₀`, every box and every site, the expectation of `1 - plaqSiteField` is at most `η`. -/
theorem plaqSiteField_deficit_le {s : G → ℝ} (hs : Continuous s) (hmax : ∀ g : G, s g ≤ s 1)
    (hs1 : 0 < s 1) {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N),
      ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) ≤ η := by
  obtain ⟨β₀, hβ₀⟩ := ymExpect4D_energy_le hs hmax (η := η * s 1) (by positivity)
  refine ⟨β₀, fun β hβ N _ x ↦ ?_⟩
  have hE := hβ₀ β hβ N
  have hcov : ∀ (z v : Site4D N) (U : Link4D N → G),
      (fun (y : Site4D N) (U : Link4D N → G) ↦ 1 - plaqSiteField s y U) (z + v)
          (shiftConfig v U) =
        (fun (y : Site4D N) (U : Link4D N → G) ↦ 1 - plaqSiteField s y U) z U := by
    intro z v U
    simp only [plaqSiteField_shift]
  have hconst : ∀ y : Site4D N, ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s y U) =
      ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) := by
    intro y
    have h1 := ymExpect4D_site_const (G := G) s β
      (fun (y : Site4D N) (U : Link4D N → G) ↦ 1 - plaqSiteField s y U) hcov y
    have h2 := ymExpect4D_site_const (G := G) s β
      (fun (y : Site4D N) (U : Link4D N → G) ↦ 1 - plaqSiteField s y U) hcov x
    exact h1.trans h2.symm
  have hsum : ∑ y : Site4D N, ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s y U) =
      ymExpect4D G s β N
        (fun U ↦ ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p))) / (6 * s 1) := by
    rw [← ymExpect4D_sum hs β Finset.univ
      (fun (y : Site4D N) (U : Link4D N → G) ↦ 1 - plaqSiteField s y U)
      (fun y _ ↦ continuous_const.sub (continuous_plaqSiteField hs y)),
      ← ymExpect4D_div_const]
    congr 1
    funext U
    exact sum_one_sub_plaqSiteField hs1 U
  rw [Finset.sum_congr rfl (fun y _ ↦ hconst y), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hcardP : (Fintype.card (Plaquette4D N) : ℝ) = 6 * (Fintype.card (Site4D N) : ℝ) := by
    rw [card_plaquette4D, card_site4D]
    push_cast
    ring
  have hcardS : (0 : ℝ) < (Fintype.card (Site4D N) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Site4D N))
  have h6 : (0 : ℝ) < 6 * s 1 := by positivity
  have hmul : (Fintype.card (Site4D N) : ℝ) *
      ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) ≤
      (Fintype.card (Site4D N) : ℝ) * η := by
    rw [hsum, div_le_iff₀ h6]
    calc ymExpect4D G s β N
          (fun U ↦ ∑ p : Plaquette4D N, (s 1 - s (plaquetteHolonomy4D U p)))
        ≤ η * s 1 * (Fintype.card (Plaquette4D N) : ℝ) := hE
      _ = (Fintype.card (Site4D N) : ℝ) * η * (6 * s 1) := by
          rw [hcardP]
          ring
  exact le_of_mul_le_mul_left hmul hcardS

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma abs_prod_sub_one_le {ι : Type*} (t : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ t, |f i| ≤ 1) :
    |∏ i ∈ t, f i - 1| ≤ ∑ i ∈ t, |f i - 1| := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : |f a| ≤ 1 := hf a (Finset.mem_insert_self a t)
    have ih' := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hdecomp : f a * ∏ i ∈ t, f i - 1 = f a * (∏ i ∈ t, f i - 1) + (f a - 1) := by ring
    rw [hdecomp]
    have h1 : |f a * (∏ i ∈ t, f i - 1) + (f a - 1)| ≤
        |f a * (∏ i ∈ t, f i - 1)| + |f a - 1| := abs_add_le _ _
    have h2 : |f a * (∏ i ∈ t, f i - 1)| ≤ |∏ i ∈ t, f i - 1| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hfa
    linarith

/-- The `n`-point function of the plaquette field at any `n` sites differs from `1` by at most
    `n` times the one-site deficit. -/
theorem abs_ymExpect4D_prod_plaqSiteField_sub_one_le {s : G → ℝ} (hs : Continuous s)
    (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (n : ℕ) (σ : Fin n → Site4D N) {η : ℝ}
    (hη : ∀ x : Site4D N, ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) ≤ η) :
    |ymExpect4D G s β N (fun U ↦ ∏ i : Fin n, plaqSiteField s (σ i) U) - 1| ≤ (n : ℝ) * η := by
  have hprod_cont : Continuous (fun U : Link4D N → G ↦ ∏ i : Fin n, plaqSiteField s (σ i) U) :=
    continuous_finsetProd _ fun i _ ↦ continuous_plaqSiteField hs (σ i)
  have h1 : ymExpect4D G s β N (fun U ↦ ∏ i : Fin n, plaqSiteField s (σ i) U) - 1 =
      ymExpect4D G s β N (fun U ↦ ∏ i : Fin n, plaqSiteField s (σ i) U - 1) := by
    rw [ymExpect4D_sub hs β hprod_cont continuous_const, ymExpect4D_const hs β 1]
  rw [h1]
  have hH_cont : Continuous
      (fun U : Link4D N → G ↦ ∑ i : Fin n, (1 - plaqSiteField s (σ i) U)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.sub (continuous_plaqSiteField hs (σ i))
  have hpt : ∀ U : Link4D N → G, |∏ i : Fin n, plaqSiteField s (σ i) U - 1| ≤
      ∑ i : Fin n, (1 - plaqSiteField s (σ i) U) := by
    intro U
    have h := abs_prod_sub_one_le Finset.univ (fun i : Fin n ↦ plaqSiteField s (σ i) U)
      (fun i _ ↦ abs_plaqSiteField_le_one habs hs1 (σ i) U)
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    have hle := (abs_le.mp (abs_plaqSiteField_le_one habs hs1 (σ i) U)).2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  calc |ymExpect4D G s β N (fun U ↦ ∏ i : Fin n, plaqSiteField s (σ i) U - 1)|
      ≤ ymExpect4D G s β N (fun U ↦ ∑ i : Fin n, (1 - plaqSiteField s (σ i) U)) :=
        abs_ymExpect4D_le hs β _ hH_cont hpt
    _ = ∑ i : Fin n, ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s (σ i) U) :=
        ymExpect4D_sum hs β Finset.univ
          (fun (i : Fin n) (U : Link4D N → G) ↦ 1 - plaqSiteField s (σ i) U)
          (fun i _ ↦ continuous_const.sub (continuous_plaqSiteField hs (σ i)))
    _ ≤ ∑ _i : Fin n, η := Finset.sum_le_sum fun i _ ↦ hη (σ i)
    _ = (n : ℝ) * η := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## 5. Lattice Schwinger distributions of a site field, as tempered distributions -/

/-- Lebesgue measure on `(ℝ^4)^n` is an additive Haar measure. -/
instance instIsAddHaarMeasureSpacetimeN (n : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (SpacetimeN n)) :=
  Measure.pi.isAddHaarMeasure (fun _ : Fin n ↦ (volume : Measure Spacetime4))

instance instHasTemperateGrowthSpacetimeN (n : ℕ) :
    (volume : Measure (SpacetimeN n)).HasTemperateGrowth :=
  Measure.IsAddHaarMeasure.instHasTemperateGrowth

/-- Lebesgue measure on `(ℝ^4)^n` as a tempered distribution: `F ↦ ∫ F`. -/
def lebesgueTD (n : ℕ) : TemperedDistribution (SpacetimeN n) ℂ :=
  Measure.toTemperedDistribution (volume : Measure (SpacetimeN n))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma lebesgueTD_apply (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    lebesgueTD n F = ∫ x : SpacetimeN n, F x := rfl

/-- The lattice cell of a point of `(ℝ^4)^n` at spacing `a`: the integer parts `⌊x i μ / a⌋`. -/
def cellIdx (a : ℝ) (n : ℕ) (x : SpacetimeN n) : Fin n → Fin 4 → ℤ := fun i μ ↦ ⌊x i μ / a⌋

lemma measurable_cellIdx (a : ℝ) (n : ℕ) : Measurable (cellIdx a n) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun μ ↦ ?_
  have h1 : Measurable (fun x : SpacetimeN n ↦ x i μ) :=
    (measurable_pi_apply μ).comp (measurable_pi_apply i)
  exact Int.measurable_floor.comp (h1.div_const a)

/-- The site of the torus under an integer cell index. -/
def idxSite (N : Fin 4 → ℕ) (k : Fin 4 → ℤ) : Site4D N := fun μ ↦ ((k μ : ℤ) : ZMod (N μ))

/-- The lattice `n`-point function of a site field `φ` at `n` sites: the Wilson expectation of
    the product. -/
def siteCorrSites (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (σ : Fin n → Site4D N) : ℝ :=
  ymExpect4D G s β N (fun U ↦ ∏ i : Fin n, φ (σ i) U)

/-- The lattice `n`-point function as a function on `(ℝ^4)^n`, constant on the cells of side `a`
    and periodic with the torus. -/
def siteCorr (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (x : SpacetimeN n) : ℝ :=
  siteCorrSites s β N φ n (fun i ↦ idxSite N (cellIdx a n x i))

/-- A bound of the lattice `n`-point function: it takes finitely many values. -/
def siteCorrBound (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) : ℝ :=
  ∑ σ : Fin n → Site4D N, |siteCorrSites s β N φ n σ|

lemma abs_siteCorr_le (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (x : SpacetimeN n) :
    |siteCorr s β N a φ n x| ≤ siteCorrBound s β N φ n := by
  unfold siteCorr siteCorrBound
  exact Finset.single_le_sum
    (f := fun σ : Fin n → Site4D N ↦ |siteCorrSites s β N φ n σ|)
    (fun σ _ ↦ abs_nonneg _) (Finset.mem_univ (fun i ↦ idxSite N (cellIdx a n x i)))

lemma measurable_siteCorr (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) :
    Measurable (siteCorr s β N a φ n) := by
  have h : Measurable (fun k : Fin n → Fin 4 → ℤ ↦
      siteCorrSites s β N φ n (fun i ↦ idxSite N (k i))) := measurable_of_countable _
  exact h.comp (measurable_cellIdx a n)

lemma memLp_siteCorr (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) :
    MemLp (fun x : SpacetimeN n ↦ ((siteCorr s β N a φ n x : ℝ) : ℂ)) ⊤ volume := by
  refine memLp_top_of_bound ?_ (siteCorrBound s β N φ n)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (Complex.measurable_ofReal.comp
      (measurable_siteCorr s β N a φ n)).aestronglyMeasurable
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_siteCorr_le s β N a φ n x

/-- **THE LATTICE SCHWINGER DISTRIBUTION** of the site field `φ` in the Wilson measure at the
    coupling `β` on the torus `N`, at the spacing `a`: the tempered distribution
    `F ↦ ∫ F(x) ⟨φ(x₁) ⋯ φ(xₙ)⟩ dx`, the field read constant on the lattice cells. -/
def latticeSchwinger (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) : TemperedDistribution (SpacetimeN n) ℂ :=
  MeasureTheory.Lp.toTemperedDistribution (MemLp.toLp _ (memLp_siteCorr s β N a φ n))

theorem latticeSchwinger_apply_siteCorr (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β N a φ n F =
      ∫ x : SpacetimeN n, F x * ((siteCorr s β N a φ n x : ℝ) : ℂ) := by
  unfold latticeSchwinger
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_siteCorr s β N a φ n)] with x hx
  rw [hx, smul_eq_mul]

/-- The lattice Schwinger distribution is the integral of the test function against the
    expectation, in the Wilson measure `wilsonBoltzmann4D · linkHaar4D`, of the product of the
    field at the sites of the cells. -/
theorem latticeSchwinger_apply (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β N a φ n F =
      ∫ x : SpacetimeN n, F x *
        (((∫ U : Link4D N → G, wilsonBoltzmann4D s β U *
            ∏ i : Fin n, φ (fun μ ↦ ((⌊x i μ / a⌋ : ℤ) : ZMod (N μ))) U ∂(linkHaar4D G N)) /
          wilsonPartition4D G s β N : ℝ) : ℂ) :=
  latticeSchwinger_apply_siteCorr s β N a φ n F

theorem norm_latticeSchwinger_sub_integral_le (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) {ε : ℝ}
    (hG : ∀ x : SpacetimeN n, |siteCorr s β N a φ n x - 1| ≤ ε)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    ‖latticeSchwinger s β N a φ n F - ∫ x : SpacetimeN n, F x‖ ≤
      ε * ∫ x : SpacetimeN n, ‖F x‖ := by
  rw [latticeSchwinger_apply_siteCorr]
  have hFint : Integrable (fun x : SpacetimeN n ↦ F x) volume := F.integrable
  have hGmeas : AEStronglyMeasurable
      (fun x : SpacetimeN n ↦ ((siteCorr s β N a φ n x : ℝ) : ℂ)) volume :=
    (memLp_siteCorr s β N a φ n).aestronglyMeasurable
  have hGF : Integrable
      (fun x : SpacetimeN n ↦ ((siteCorr s β N a φ n x : ℝ) : ℂ) * F x) volume :=
    hFint.bdd_mul (c := siteCorrBound s β N φ n) hGmeas (Filter.Eventually.of_forall fun x ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_siteCorr_le s β N a φ n x)
  have hFG : Integrable
      (fun x : SpacetimeN n ↦ F x * ((siteCorr s β N a φ n x : ℝ) : ℂ)) volume := by
    have e : (fun x : SpacetimeN n ↦ F x * ((siteCorr s β N a φ n x : ℝ) : ℂ)) =
        fun x ↦ ((siteCorr s β N a φ n x : ℝ) : ℂ) * F x := by
      funext x
      ring
    rw [e]
    exact hGF
  have hsub : (∫ x : SpacetimeN n, F x * ((siteCorr s β N a φ n x : ℝ) : ℂ)) -
      ∫ x : SpacetimeN n, F x =
      ∫ x : SpacetimeN n, F x * (((siteCorr s β N a φ n x - 1 : ℝ)) : ℂ) := by
    rw [← integral_sub hFG hFint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    push_cast
    ring
  rw [hsub, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hFint.norm.const_mul ε)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG x) (norm_nonneg _)

/-! ## 6. The limit of the plaquette field: Lebesgue measure -/

/-- **THE LIMIT.** For a continuous weight `s` with `|s g| ≤ s 1`, `0 < s 1`: along ANY sequence
    of tori `N m`, ANY spacings `a m` and couplings `β m → ∞`, the lattice Schwinger distributions
    of the plaquette field converge, for every `n`, to Lebesgue measure on `(ℝ^4)^n`. -/
theorem tendsto_latticeSchwinger_plaq {s : G → ℝ} (hs : Continuous s)
    (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1) {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (N : ℕ → Fin 4 → ℕ) [hN : ∀ m μ, NeZero (N m μ)] (a : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun m : ℕ ↦ latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n) atTop
      (𝓝 (lebesgueTD n)) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  intro F
  rw [lebesgueTD_apply, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x : SpacetimeN n, ‖F x‖ := ⟨_, rfl⟩
  have hI_nonneg : 0 ≤ I := by
    rw [hI]
    exact integral_nonneg fun x ↦ norm_nonneg _
  have hnI : 0 ≤ (n : ℝ) * I := mul_nonneg (Nat.cast_nonneg n) hI_nonneg
  have hden : 0 < 2 * ((n : ℝ) * I + 1) := by linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (2 * ((n : ℝ) * I + 1)) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by
    rw [hη]
    exact div_pos hε hden
  have hmax : ∀ g : G, s g ≤ s 1 := fun g ↦ (le_abs_self _).trans (habs g)
  obtain ⟨β₀, hβ₀⟩ := plaqSiteField_deficit_le hs hmax hs1 hη_pos
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hβ.eventually_ge_atTop β₀)
  refine ⟨m₀, fun m hm ↦ ?_⟩
  rw [dist_eq_norm]
  have hG : ∀ x : SpacetimeN n,
      |siteCorr s (β m) (N m) (a m) (plaqSiteField s) n x - 1| ≤ (n : ℝ) * η := fun x ↦
    abs_ymExpect4D_prod_plaqSiteField_sub_one_le hs habs hs1 (β m) (N m) n _
      (hβ₀ (β m) (hm₀ m hm) (N m))
  have h := norm_latticeSchwinger_sub_integral_le s (β m) (N m) (a m) (plaqSiteField s) n hG F
  rw [← hI] at h
  have hle : (n : ℝ) * η * I ≤ ε / 2 := by
    have e : (n : ℝ) * η * I = (n : ℝ) * I * ε / (2 * ((n : ℝ) * I + 1)) := by
      rw [hη]
      field_simp
    rw [e, div_le_iff₀ hden]
    nlinarith [mul_nonneg hnI hε.le]
  linarith

/-! ## 7. Lebesgue measure on `(ℝ^4)^n` is invariant under `O(4)`, translations and
permutations -/

theorem measurePreserving_o4Equiv4 (R : Matrix.orthogonalGroup (Fin 4) ℝ) :
    MeasurePreserving (o4Equiv4 R) (volume : Measure Spacetime4) volume := by
  have hstar : star R.1 * R.1 = 1 := (Unitary.mem_iff.mp R.2).1
  have hdet : R.1.det * R.1.det = 1 := by
    have h := congrArg Matrix.det hstar
    rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose] at h
    simpa using h
  have hdet_ne : R.1.det ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have habs1 : |R.1.det| = 1 := by
    have h1 : |R.1.det| * |R.1.det| = 1 := by rw [← abs_mul, hdet, abs_one]
    nlinarith [abs_nonneg R.1.det]
  have habs : |R.1.det⁻¹| = 1 := by rw [abs_inv, habs1, inv_one]
  refine ⟨(o4Equiv4 R).continuous.measurable, ?_⟩
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
  rw [habs, ENNReal.ofReal_one, one_smul] at hmap
  have hfun : (⇑(o4Equiv4 R) : Spacetime4 → Spacetime4) = ⇑(Matrix.toLin' R.1) := by
    funext v
    rw [Matrix.toLin'_apply]
    rfl
  rw [hfun]
  exact hmap

theorem measurePreserving_o4EquivN (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) :
    MeasurePreserving (o4EquivN n R) (volume : Measure (SpacetimeN n)) volume :=
  measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure Spacetime4))
    (fun _ : Fin n ↦ (volume : Measure Spacetime4))
    (f := fun _ : Fin n ↦ ⇑(o4Equiv4 R)) (fun _ ↦ measurePreserving_o4Equiv4 R)

/-- Lebesgue measure on `(ℝ^4)^n`, as a tempered distribution, is `O(4)`-invariant. -/
theorem lebesgue_o4_invariant (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    lebesgueTD n (schwartzO4N n R F) =
      lebesgueTD n F := by
  rw [lebesgueTD_apply, lebesgueTD_apply]
  exact MeasurePreserving.integral_comp'
    (f := (o4EquivN n R).toHomeomorph.toMeasurableEquiv) (measurePreserving_o4EquivN n R)
    (fun x ↦ F x)

/-- Lebesgue measure on `(ℝ^4)^n` is invariant under the diagonal translations. -/
theorem lebesgue_shift_invariant (n : ℕ) (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ) :
    lebesgueTD n (schwartzShiftN n c F) =
      lebesgueTD n F := by
  rw [lebesgueTD_apply, lebesgueTD_apply]
  exact integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
    (fun x : SpacetimeN n ↦ F x) (fun _ : Fin n ↦ c)

/-- Lebesgue measure on `(ℝ^4)^n` is invariant under the permutations of the `n` arguments. -/
theorem lebesgue_perm_invariant (n : ℕ) (perm : Equiv.Perm (Fin n))
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    lebesgueTD n (schwartzPermN n perm F) =
      lebesgueTD n F := by
  rw [lebesgueTD_apply, lebesgueTD_apply]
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
  have h := MeasurePreserving.integral_comp' hmp (fun x : SpacetimeN n ↦ F x)
  simp only [hfun] at h
  exact h

/-- On the one-point space `(ℝ^4)^0` Lebesgue measure is the evaluation. -/
theorem lebesgue_zero_apply (F : SchwartzMap (SpacetimeN 0) ℂ) :
    lebesgueTD 0 F = F 0 := by
  rw [lebesgueTD_apply]
  have hvol : (volume : Measure (SpacetimeN 0)) = Measure.dirac 0 :=
    Measure.pi_of_empty (fun _ : Fin 0 ↦ (volume : Measure Spacetime4)) 0
  rw [hvol, integral_dirac' _ _ F.continuous.stronglyMeasurable]

/-! ## 8. The rungs: side `13^m M`, spacing `a_UV / 13^m` -/

/-- The cubic torus of side `L`. -/
def cube4 (L : ℕ) : Fin 4 → ℕ := fun _ ↦ L

instance instNeZeroCube4 (L : ℕ) [NeZero L] (μ : Fin 4) : NeZero (cube4 L μ) := ‹NeZero L›

/-- The lattice Schwinger distributions of a family `φ m` of site fields at the rungs: the
    torus of side `rungN M m = 13^m M`, the spacing `a_UV / 13^m`, the coupling `β m`. -/
def rungSchwinger (s : G → ℝ) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ)
    (m n : ℕ) : TemperedDistribution (SpacetimeN n) ℂ :=
  haveI : NeZero (rungN M m) := ⟨(rungN_pos hM m).ne'⟩
  latticeSchwinger s (β m) (cube4 (rungN M m)) (a_UV / (13 : ℝ) ^ m) (φ m) n

/-- The lattice Schwinger distributions of the plaquette field at the rungs. -/
def plaqRungSchwinger (s : G → ℝ) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (m n : ℕ) :
    TemperedDistribution (SpacetimeN n) ℂ :=
  rungSchwinger s β M hM a_UV (fun _ ↦ plaqSiteField s) m n

/-- **THE LIMIT ALONG THE RUNGS.** -/
theorem tendsto_plaqRungSchwinger {s : G → ℝ} (hs : Continuous s)
    (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1) {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (M : ℕ) (hM : 0 < M) (a_UV : ℝ) (n : ℕ) :
    Tendsto (fun m : ℕ ↦ plaqRungSchwinger s β M hM a_UV m n) atTop
      (𝓝 (lebesgueTD n)) := by
  have hN : ∀ (m : ℕ) (μ : Fin 4), NeZero ((fun m : ℕ ↦ cube4 (rungN M m)) m μ) :=
    fun m _ ↦ ⟨(rungN_pos hM m).ne'⟩
  exact tendsto_latticeSchwinger_plaq hs habs hs1 hβ (fun m : ℕ ↦ cube4 (rungN M m))
    (fun m : ℕ ↦ a_UV / (13 : ℝ) ^ m) n

/-- **UNIFORM IN THE BOX.** For every `ε > 0` and `n` there is `β₀` such that for every
    `β ≥ β₀`, EVERY torus `N`, every spacing `a` and every test function, the lattice Schwinger
    distribution of the plaquette field is within `ε ‖F‖_{L¹}` of Lebesgue measure. The bound
    does not see the box, so it passes to every thermodynamic limit of the tori. -/
theorem plaq_latticeSchwinger_sub_lebesgue_le {s : G → ℝ} (hs : Continuous s)
    (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
        (F : SchwartzMap (SpacetimeN n) ℂ),
      ‖latticeSchwinger s β N a (plaqSiteField s) n F - lebesgueTD n F‖ ≤
        ε * ∫ x : SpacetimeN n, ‖F x‖ := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by
    rw [hη]
    exact div_pos hε hn1
  have hnη : (n : ℝ) * η ≤ ε := by
    have e : (n : ℝ) * η = ε * ((n : ℝ) / ((n : ℝ) + 1)) := by
      rw [hη]
      field_simp
    rw [e]
    have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hn1]
      linarith
    nlinarith
  have hmax : ∀ g : G, s g ≤ s 1 := fun g ↦ (le_abs_self _).trans (habs g)
  obtain ⟨β₀, hβ₀⟩ := plaqSiteField_deficit_le hs hmax hs1 hη_pos
  refine ⟨β₀, fun β hβ N _ a F ↦ ?_⟩
  have hG : ∀ x : SpacetimeN n,
      |siteCorr s β N a (plaqSiteField s) n x - 1| ≤ (n : ℝ) * η := fun x ↦
    abs_ymExpect4D_prod_plaqSiteField_sub_one_le hs habs hs1 β N n _ (hβ₀ β hβ N)
  have h := norm_latticeSchwinger_sub_integral_le s β N a (plaqSiteField s) n hG F
  have hI_nonneg : 0 ≤ ∫ x : SpacetimeN n, ‖F x‖ := integral_nonneg fun x ↦ norm_nonneg _
  rw [lebesgueTD_apply]
  exact h.trans (mul_le_mul_of_nonneg_right hnη hI_nonneg)

/-! ## 9. O(4) invariance of the limit, in the shape of the bundle's Schwinger fields -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma tendsto_atTop_of_linear_lower {β : ℕ → ℝ} {β_lo δ : ℝ} (hδ : 0 < δ)
    (h : ∀ m : ℕ, β_lo + (m : ℝ) * δ ≤ β m) : Tendsto β atTop atTop :=
  tendsto_atTop_mono h (tendsto_atTop_add_const_left _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδ))

/-- **O(4) INVARIANCE OF THE LIMIT, NO ROTATION BOUND ASSUMED.** The statement of
    `continuum_schwartz_o4_of_tendsto_and_symanzik` for the lattice Schwinger distributions of the
    plaquette field at the rungs, WITHOUT its hypothesis `hrot`: any limit `T_cont` of these
    distributions is invariant under the full orthogonal group. -/
theorem plaqRung_continuum_o4 {s : G → ℝ} (hs : Continuous s) (habs : ∀ g : G, |s g| ≤ s 1)
    (hs1 : 0 < s 1) {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop) (M : ℕ) (hM : 0 < M) (a_UV : ℝ)
    (n : ℕ) (T_cont : TemperedDistribution (SpacetimeN n) ℂ)
    (hlim : Tendsto (fun m : ℕ ↦ plaqRungSchwinger s β M hM a_UV m n) atTop (𝓝 T_cont))
    (R : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∀ F : SchwartzMap (SpacetimeN n) ℂ, T_cont (schwartzO4N n R F) = T_cont F := by
  have hT : ∀ F : SchwartzMap (SpacetimeN n) ℂ, T_cont F = lebesgueTD n F := by
    intro F
    have h1 := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hlim F
    have h2 := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp
      (tendsto_plaqRungSchwinger hs habs hs1 hβ M hM a_UV n) F
    exact tendsto_nhds_unique h1 h2
  intro F
  rw [hT, hT, lebesgue_o4_invariant]

/-- **THE SCHWINGER FIELDS OF THE BUNDLE FOR THE PLAQUETTE FIELD.** Along the rungs of any
    bar-hitting orbit `D` (any defect function `A`; the couplings tend to infinity by
    `D.hβ_tendsto`), the lattice Schwinger distributions of the plaquette field converge
    (`hSchwinger_lim`), and the limit is invariant under `O(4)` (the conclusion the crown theorem
    draws from `hSchwinger_rot`), under translations (`hSchwinger_shift`), under permutations
    (`hSchwinger_perm`), and is the evaluation at `n = 0` (`hSchwinger_zero` with `ev 1 = 1`). -/
theorem directRung0Weld_plaq_schwinger_limit {s : G → ℝ} (hs : Continuous s)
    (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1) {A : ℝ → ℕ → ℝ}
    (D : Aperanton.W4Bridge.DirectRung0Weld A) (a_UV : ℝ) :
    ∃ schwinger : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ,
      (∀ n : ℕ, Tendsto (fun m : ℕ ↦ plaqRungSchwinger s D.β D.M D.hM a_UV m n) atTop
        (𝓝 (schwinger n))) ∧
      (∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
        schwinger n (schwartzO4N n R F) = schwinger n F) ∧
      (∀ (n : ℕ) (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
        schwinger n (schwartzShiftN n c F) = schwinger n F) ∧
      (∀ (n : ℕ) (perm : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ),
        schwinger n (schwartzPermN n perm F) = schwinger n F) ∧
      (∀ F : SchwartzMap (SpacetimeN 0) ℂ, schwinger 0 F = F 0) :=
  ⟨lebesgueTD, fun n ↦ tendsto_plaqRungSchwinger hs habs hs1
      D.hβ_tendsto D.M D.hM a_UV n,
    lebesgue_o4_invariant, lebesgue_shift_invariant, lebesgue_perm_invariant,
    lebesgue_zero_apply⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma wilsonPlaq_one {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    C.wilsonPlaq 1 = (d : ℝ) := by
  unfold CompactNonAbelianGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [C.rep.ρ_one, Matrix.trace_one]
  simp

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma abs_wilsonPlaq_le {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (g : G) :
    |C.wilsonPlaq g| ≤ C.wilsonPlaq 1 := by
  rw [wilsonPlaq_one]
  exact abs_charPlaq_le_dim G C.rep g

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma wilsonPlaq_one_pos {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) :
    0 < C.wilsonPlaq 1 := by
  rw [wilsonPlaq_one]
  have h2 : 2 ≤ d := C.two_le_dim
  exact_mod_cast (lt_of_lt_of_le two_pos h2)

/-- The same for the Wilson weight `Re χ` of any compact non-abelian gauge carrier. -/
theorem carrier_plaq_schwinger_limit {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {A : ℝ → ℕ → ℝ} (D : Aperanton.W4Bridge.DirectRung0Weld A) (a_UV : ℝ) :
    ∃ schwinger : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ,
      (∀ n : ℕ, Tendsto (fun m : ℕ ↦ plaqRungSchwinger C.wilsonPlaq D.β D.M D.hM a_UV m n) atTop
        (𝓝 (schwinger n))) ∧
      (∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
        schwinger n (schwartzO4N n R F) = schwinger n F) ∧
      (∀ (n : ℕ) (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
        schwinger n (schwartzShiftN n c F) = schwinger n F) ∧
      (∀ (n : ℕ) (perm : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ),
        schwinger n (schwartzPermN n perm F) = schwinger n F) ∧
      (∀ F : SchwartzMap (SpacetimeN 0) ℂ, schwinger 0 F = F 0) :=
  directRung0Weld_plaq_schwinger_limit C.continuous_wilsonPlaq (abs_wilsonPlaq_le C)
    (wilsonPlaq_one_pos C) D a_UV

/-! ## 10. Slot translations, and the periodicity of the lattice Schwinger distributions -/

/-- Translation of the `i`-th argument alone by `w`: `(slotShift n i w F) x = F (x - w eᵢ)`. -/
def slotShift (n : ℕ) (i : Fin n) (w : Spacetime4) :
    SchwartzMap (SpacetimeN n) ℂ →L[ℂ] SchwartzMap (SpacetimeN n) ℂ :=
  SchwartzMap.compSubConstCLM ℂ (Pi.single i w)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma slotShift_apply (n : ℕ) (i : Fin n) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ)
    (x : SpacetimeN n) : slotShift n i w F x = F (x - Pi.single i w) := rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma idxSite_add_period (N : Fin 4 → ℕ) (k : Fin 4 → ℤ) (μ : Fin 4) :
    idxSite N (k + Pi.single μ ((N μ : ℕ) : ℤ)) = idxSite N k := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [idxSite, Pi.add_apply, Pi.single_eq_same]
    push_cast
    rw [ZMod.natCast_self, add_zero]
  · simp only [idxSite, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma cellIdx_add_period_same {a : ℝ} (ha : a ≠ 0) (n : ℕ) (x : SpacetimeN n) (i : Fin n)
    (μ : Fin 4) (p : ℕ) :
    cellIdx a n (x + Pi.single i (Pi.single μ ((p : ℝ) * a))) i =
      cellIdx a n x i + Pi.single μ ((p : ℕ) : ℤ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [cellIdx, Pi.add_apply, Pi.single_eq_same]
    rw [add_div, mul_div_assoc, div_self ha, mul_one, Int.floor_add_natCast]
  · simp only [cellIdx, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hν, add_zero]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma cellIdx_add_period_ne (a : ℝ) (n : ℕ) (x : SpacetimeN n) (i : Fin n)
    (μ : Fin 4) (c : ℝ) {j : Fin n} (hj : j ≠ i) :
    cellIdx a n (x + Pi.single i (Pi.single μ c)) j = cellIdx a n x j := by
  funext ν
  simp only [cellIdx, Pi.add_apply, Pi.single_eq_of_ne hj, Pi.zero_apply, add_zero]

/-- The lattice `n`-point function is periodic, in every argument and every direction, with the
    period `N μ · a` of the torus. -/
lemma siteCorr_add_period (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {a : ℝ}
    (ha : a ≠ 0) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (i : Fin n) (μ : Fin 4)
    (x : SpacetimeN n) :
    siteCorr s β N a φ n (x + Pi.single i (Pi.single μ ((N μ : ℝ) * a))) =
      siteCorr s β N a φ n x := by
  unfold siteCorr
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    rw [cellIdx_add_period_same ha n x j μ (N μ)]
    exact idxSite_add_period N _ μ
  · rw [cellIdx_add_period_ne a n x i μ _ hj]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma integral_shift_mul_periodic (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ)
    (g : SpacetimeN n → ℝ) (v : SpacetimeN n) (hg : ∀ x, g (x + v) = g x) :
    ∫ x : SpacetimeN n, F (x - v) * ((g x : ℝ) : ℂ) =
      ∫ x : SpacetimeN n, F x * ((g x : ℝ) : ℂ) := by
  have h := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
    (fun y : SpacetimeN n ↦ F y * ((g y : ℝ) : ℂ)) v
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx := hg (x - v)
  rw [sub_add_cancel] at hx
  show F (x - v) * ((g x : ℝ) : ℂ) = F (x - v) * ((g (x - v) : ℝ) : ℂ)
  rw [hx]

/-- **PERIODICITY.** The lattice Schwinger distribution of ANY site field is invariant under the
    translation of any one argument by a period `N μ · a` of the torus. -/
theorem latticeSchwinger_slotShift_period (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {a : ℝ} (ha : a ≠ 0) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ)
    (i : Fin n) (μ : Fin 4) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β N a φ n (slotShift n i (Pi.single μ ((N μ : ℝ) * a)) F) =
      latticeSchwinger s β N a φ n F := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  exact integral_shift_mul_periodic n F (siteCorr s β N a φ n) _
    (siteCorr_add_period s β N ha φ n i μ)

/-- At every rung the period is the same: `rungN M m · (a_UV / 13^m) = M · a_UV`. -/
theorem rungSchwinger_slotShift_period (s : G → ℝ) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    {a_UV : ℝ} (ha : a_UV ≠ 0)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ)
    (m n : ℕ) (i : Fin n) (μ : Fin 4) (F : SchwartzMap (SpacetimeN n) ℂ) :
    rungSchwinger s β M hM a_UV φ m n (slotShift n i (Pi.single μ ((M : ℝ) * a_UV)) F) =
      rungSchwinger s β M hM a_UV φ m n F := by
  unfold rungSchwinger
  have hNZ : NeZero (rungN M m) := ⟨(rungN_pos hM m).ne'⟩
  have h13 : (13 : ℝ) ^ m ≠ 0 := by positivity
  have hne : a_UV / (13 : ℝ) ^ m ≠ 0 := div_ne_zero ha h13
  have hL : ((cube4 (rungN M m) μ : ℕ) : ℝ) * (a_UV / (13 : ℝ) ^ m) = (M : ℝ) * a_UV := by
    simp only [cube4, rungN]
    push_cast
    field_simp
  have h := latticeSchwinger_slotShift_period s (β m) (cube4 (rungN M m)) hne (φ m) n i μ F
  rw [hL] at h
  exact h

/-! ## 11. The rigidity: periodic and O(4)-invariant forces invariance under every translation
of every argument alone -/

/-- The rotation by `θ` in the plane of the axes `0, 1`. -/
def rot01 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0, 0;
     Real.sin θ, Real.cos θ, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

/-- The rotation by `θ` in the plane of the axes `2, 3`. -/
def rot23 (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, Real.cos θ, -Real.sin θ;
     0, 0, Real.sin θ, Real.cos θ]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma rot01_mem (θ : ℝ) : rot01 θ ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have h := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot01, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith [h]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma rot23_mem (θ : ℝ) : rot23 θ ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have h := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot23, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith [h]

/-- A rotation by `θ` in a coordinate plane that contains the axis `μ`. -/
def planeRot (μ : Fin 4) (θ : ℝ) : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ![⟨rot01 θ, rot01_mem θ⟩, ⟨rot01 θ, rot01_mem θ⟩,
    ⟨rot23 θ, rot23_mem θ⟩, ⟨rot23 θ, rot23_mem θ⟩] μ

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- `R_θ (L e_μ) + R_{-θ} (L e_μ) = (2 L cos θ) e_μ`. -/
lemma planeRot_mulVec_add (μ : Fin 4) (θ L : ℝ) :
    (planeRot μ θ).1.mulVec (Pi.single μ L) + (planeRot μ (-θ)).1.mulVec (Pi.single μ L) =
      Pi.single μ (2 * L * Real.cos θ) := by
  funext j
  fin_cases μ <;> fin_cases j <;>
    simp [planeRot, rot01, rot23] <;>
    ring

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma o4EquivN_single (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (i : Fin n)
    (w : Spacetime4) :
    o4EquivN n R (Pi.single i w) = Pi.single i (R.1.mulVec w) := by
  funext k
  change Matrix.mulVec R.1 ((Pi.single i w : SpacetimeN n) k) = _
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, Matrix.mulVec_zero]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma o4EquivN_star_cancel (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (x : SpacetimeN n) :
    o4EquivN n R (o4EquivN n (star R) x) = x := by
  funext k
  have h2 : R.1 * (star R).1 = 1 := (Unitary.mem_iff.mp R.2).2
  change Matrix.mulVec R.1 (Matrix.mulVec (star R).1 (x k)) = x k
  rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Conjugation: invariance under the translation of the `i`-th argument by `w` and under the
    diagonal rotations gives invariance under its translation by `R w`. -/
lemma slotShift_rot_invariant {n : ℕ} (T : SchwartzMap (SpacetimeN n) ℂ → ℂ)
    (hrot : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (schwartzO4N n R F) = T F)
    (i : Fin n) (w : Spacetime4)
    (hw : ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i w F) = T F)
    (R : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i (R.1.mulVec w) F) = T F := by
  intro F
  have hconj : slotShift n i (R.1.mulVec w) F =
      schwartzO4N n (star R) (slotShift n i w (schwartzO4N n R F)) := by
    ext x
    simp only [slotShift, schwartzO4N, SchwartzMap.compSubConstCLM_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    rw [(o4EquivN n R).map_sub, o4EquivN_star_cancel, o4EquivN_single]
  rw [hconj, hrot, hw, hrot]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma slotShift_add_invariant {n : ℕ} (T : SchwartzMap (SpacetimeN n) ℂ → ℂ) (i : Fin n)
    (u w : Spacetime4)
    (hu : ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i u F) = T F)
    (hw : ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i w F) = T F) :
    ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i (u + w) F) = T F := by
  intro F
  have h : slotShift n i (u + w) F = slotShift n i w (slotShift n i u F) := by
    simp only [slotShift]
    rw [SchwartzMap.compSubConstCLM_comp, ← Pi.single_add]
  rw [h, hw, hu]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma slotShift_zero_invariant {n : ℕ} (T : SchwartzMap (SpacetimeN n) ℂ → ℂ) (i : Fin n) :
    ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i 0 F) = T F := by
  intro F
  have h : slotShift n i 0 F = F := by
    ext x
    simp [slotShift]
  rw [h]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma slotShift_nsmul_invariant {n : ℕ} (T : SchwartzMap (SpacetimeN n) ℂ → ℂ) (i : Fin n)
    (u : Spacetime4)
    (hu : ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i u F) = T F) (k : ℕ) :
    ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i (k • u) F) = T F := by
  induction k with
  | zero =>
    rw [zero_smul]
    exact slotShift_zero_invariant T i
  | succ k ih =>
    rw [succ_nsmul]
    exact slotShift_add_invariant T i _ _ ih hu

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- **THE RIGIDITY THEOREM.** Let `T` be any functional on the Schwartz functions of `n` points
    of `ℝ^4` (no linearity, no continuity asked). If `T` is invariant under the translation of
    each argument alone by the period `L > 0` along each axis, and under the diagonal action of
    `O(4)`, then `T` is invariant under the translation of each argument alone by EVERY vector.
    (Rotate the period: `R_θ (L e_μ) + R_{-θ} (L e_μ) = 2 L cos θ · e_μ`.) -/
theorem slot_translation_invariant_of_periodic_of_o4 (n : ℕ)
    (T : SchwartzMap (SpacetimeN n) ℂ → ℂ) (L : ℝ) (hL : 0 < L)
    (hper : ∀ (i : Fin n) (μ : Fin 4) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (slotShift n i (Pi.single μ L) F) = T F)
    (hrot : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (schwartzO4N n R F) = T F) :
    ∀ (i : Fin n) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (slotShift n i w F) = T F := by
  have h2L : (0 : ℝ) < 2 * L := by linarith
  -- Step 1: every `t e_μ` with `|t| ≤ 2 L`
  have step1 : ∀ (i : Fin n) (μ : Fin 4) (t : ℝ), |t| ≤ 2 * L →
      ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i (Pi.single μ t) F) = T F := by
    intro i μ t ht
    have ht' := abs_le.mp ht
    have hcos : 2 * L * Real.cos (Real.arccos (t / (2 * L))) = t := by
      rw [Real.cos_arccos (by rw [le_div_iff₀ h2L]; linarith) (by rw [div_le_one h2L]; linarith)]
      field_simp
    have h1 := slotShift_rot_invariant T hrot i (Pi.single μ L) (hper i μ)
      (planeRot μ (Real.arccos (t / (2 * L))))
    have h2 := slotShift_rot_invariant T hrot i (Pi.single μ L) (hper i μ)
      (planeRot μ (-Real.arccos (t / (2 * L))))
    have h3 := slotShift_add_invariant T i _ _ h1 h2
    rw [planeRot_mulVec_add, hcos] at h3
    exact h3
  -- Step 2: every `t e_μ`
  have step2 : ∀ (i : Fin n) (μ : Fin 4) (t : ℝ),
      ∀ F : SchwartzMap (SpacetimeN n) ℂ, T (slotShift n i (Pi.single μ t) F) = T F := by
    intro i μ t
    obtain ⟨k, hk⟩ := exists_nat_gt (|t| / (2 * L))
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
    have hk' : |t| < (k : ℝ) * (2 * L) := (div_lt_iff₀ h2L).mp hk
    have ht' : |t / (k : ℝ)| ≤ 2 * L := by
      rw [abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos]
      linarith
    have h := slotShift_nsmul_invariant T i (Pi.single μ (t / (k : ℝ)))
      (step1 i μ (t / (k : ℝ)) ht') k
    have hk_smul : (k • (Pi.single μ (t / (k : ℝ)) : Spacetime4)) = Pi.single μ t := by
      funext j
      by_cases hj : j = μ
      · subst hj
        simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul]
        field_simp
      · simp only [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
    rw [hk_smul] at h
    exact h
  -- Step 3: every vector
  intro i w
  have hsum : ∀ t : Finset (Fin 4), ∀ F : SchwartzMap (SpacetimeN n) ℂ,
      T (slotShift n i (∑ μ ∈ t, Pi.single μ (w μ)) F) = T F := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact slotShift_zero_invariant T i
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact slotShift_add_invariant T i _ _ (step2 i a (w a)) ih
  have hw : (∑ μ : Fin 4, Pi.single μ (w μ) : Spacetime4) = w := Finset.univ_sum_single w
  have h := hsum Finset.univ
  rw [hw] at h
  exact h

/-- **THE RIGIDITY OF THE RUNGS.** For ANY family of site fields at the rungs (any
    normalisation, any dependence on `m`) and any couplings: if the lattice Schwinger
    distributions converge and the limit is invariant under `O(4)`, then the limit is invariant
    under the translation of each argument alone by every vector. The physical side
    `M · a_UV` of the torus is the same at every rung. -/
theorem rung_limit_slot_invariant_of_o4 (s : G → ℝ) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    {a_UV : ℝ} (ha : 0 < a_UV)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ)
    (n : ℕ) (T : TemperedDistribution (SpacetimeN n) ℂ)
    (hlim : Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n) atTop (𝓝 T))
    (hrot : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (schwartzO4N n R F) = T F) :
    ∀ (i : Fin n) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (slotShift n i w F) = T F := by
  have hpt := PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hlim
  have hper : ∀ (i : Fin n) (μ : Fin 4) (F : SchwartzMap (SpacetimeN n) ℂ),
      T (slotShift n i (Pi.single μ ((M : ℝ) * a_UV)) F) = T F := by
    intro i μ F
    have h1 := hpt (slotShift n i (Pi.single μ ((M : ℝ) * a_UV)) F)
    have h2 := hpt F
    have heq : (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n
        (slotShift n i (Pi.single μ ((M : ℝ) * a_UV)) F)) =
        fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n F := by
      funext m
      exact rungSchwinger_slotShift_period s β M hM ha.ne' φ m n i μ F
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  exact slot_translation_invariant_of_periodic_of_o4 n (fun F ↦ T F) ((M : ℝ) * a_UV)
    (mul_pos (Nat.cast_pos.mpr hM) ha) hper hrot

/-! ## 12. The rotation defect of the plaquette family: it tends to zero, at the rate of the
energy bound -/

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma integral_norm_schwartzO4N (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    ∫ x : SpacetimeN n, ‖schwartzO4N n R F x‖ = ∫ x : SpacetimeN n, ‖F x‖ :=
  MeasurePreserving.integral_comp'
    (f := (o4EquivN n R).toHomeomorph.toMeasurableEquiv) (measurePreserving_o4EquivN n R)
    (fun x ↦ ‖F x‖)

/-- **THE ROTATION DEFECT OF THE PLAQUETTE FAMILY.** In the shape of `hSchwinger_rot`, with the
    `L¹` norm of the test function in the place of the seminorm and an envelope `ε` that the
    energy bound makes arbitrarily small along the sequence; the rate `169^{-m}` of
    `symanzikAnisotropyBound` is NOT reached by this estimate. -/
theorem plaq_rotation_defect_le {s : G → ℝ} (hs : Continuous s)
    (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1) {β : ℕ → ℝ} (hβ : Tendsto β atTop atTop)
    (N : ℕ → Fin 4 → ℕ) [hN : ∀ m μ, NeZero (N m μ)] (a : ℕ → ℝ) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ)
        (F : SchwartzMap (SpacetimeN n) ℂ),
      ‖latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n (schwartzO4N n R F) -
          latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n F‖ ≤
        ε * ∫ x : SpacetimeN n, ‖F x‖ := by
  have hn1 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (2 * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by
    rw [hη]
    exact div_pos hε hn1
  have hnη : 2 * ((n : ℝ) * η) ≤ ε := by
    have e : 2 * ((n : ℝ) * η) = ε * ((n : ℝ) / ((n : ℝ) + 1)) := by
      rw [hη]
      field_simp
    rw [e]
    have h1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  have hmax : ∀ g : G, s g ≤ s 1 := fun g ↦ (le_abs_self _).trans (habs g)
  obtain ⟨β₀, hβ₀⟩ := plaqSiteField_deficit_le hs hmax hs1 hη_pos
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hβ.eventually_ge_atTop β₀)
  refine ⟨m₀, fun m hm R F ↦ ?_⟩
  have hG : ∀ x : SpacetimeN n,
      |siteCorr s (β m) (N m) (a m) (plaqSiteField s) n x - 1| ≤ (n : ℝ) * η := fun x ↦
    abs_ymExpect4D_prod_plaqSiteField_sub_one_le hs habs hs1 (β m) (N m) n _
      (hβ₀ (β m) (hm₀ m hm) (N m))
  have h1 := norm_latticeSchwinger_sub_integral_le s (β m) (N m) (a m) (plaqSiteField s) n hG
    (schwartzO4N n R F)
  have h2 := norm_latticeSchwinger_sub_integral_le s (β m) (N m) (a m) (plaqSiteField s) n hG F
  rw [integral_norm_schwartzO4N] at h1
  have hinv : ∫ x : SpacetimeN n, schwartzO4N n R F x = ∫ x : SpacetimeN n, F x := by
    have h := lebesgue_o4_invariant n R F
    rwa [lebesgueTD_apply, lebesgueTD_apply] at h
  rw [hinv] at h1
  have hI_nonneg : 0 ≤ ∫ x : SpacetimeN n, ‖F x‖ := integral_nonneg fun x ↦ norm_nonneg _
  have htri : ‖latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n (schwartzO4N n R F) -
      latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n F‖ ≤
      ‖latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n (schwartzO4N n R F) -
        ∫ x : SpacetimeN n, F x‖ +
      ‖latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n F - ∫ x : SpacetimeN n, F x‖ := by
    have e : latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n (schwartzO4N n R F) -
        latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n F =
        (latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n (schwartzO4N n R F) -
          ∫ x : SpacetimeN n, F x) -
        (latticeSchwinger s (β m) (N m) (a m) (plaqSiteField s) n F -
          ∫ x : SpacetimeN n, F x) := by ring
    rw [e]
    exact norm_sub_le _ _
  have hfin : 2 * ((n : ℝ) * η) * ∫ x : SpacetimeN n, ‖F x‖ ≤ ε * ∫ x : SpacetimeN n, ‖F x‖ :=
    mul_le_mul_of_nonneg_right hnη hI_nonneg
  linarith

/-! ## 13. One point: the lattice distribution of a translation-covariant site field is a
multiple of Lebesgue measure, exactly, at every lattice -/

/-- For `n = 1` and a site field covariant under the translations of the torus, the lattice
    Schwinger distribution is `⟨φ 0⟩ · ∫ F` exactly: the rotation defect of `hSchwinger_rot`
    is zero at `n = 1` at every rung. -/
theorem latticeSchwinger_one_apply (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (F : SchwartzMap (SpacetimeN 1) ℂ) :
    latticeSchwinger s β N a φ 1 F =
      (∫ x : SpacetimeN 1, F x) * ((ymExpect4D G s β N (φ 0) : ℝ) : ℂ) := by
  rw [latticeSchwinger_apply_siteCorr, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hc : siteCorr s β N a φ 1 x = ymExpect4D G s β N (φ 0) := by
    unfold siteCorr siteCorrSites
    simp only [Fin.prod_univ_one]
    exact ymExpect4D_site_const (G := G) s β φ hφ _
  show F x * ((siteCorr s β N a φ 1 x : ℝ) : ℂ) = F x * ((ymExpect4D G s β N (φ 0) : ℝ) : ℂ)
  rw [hc]

theorem latticeSchwinger_one_o4 (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN 1) ℂ) :
    latticeSchwinger s β N a φ 1 (schwartzO4N 1 R F) = latticeSchwinger s β N a φ 1 F := by
  rw [latticeSchwinger_one_apply s β N a φ hφ, latticeSchwinger_one_apply s β N a φ hφ]
  have h := lebesgue_o4_invariant 1 R F
  rw [lebesgueTD_apply, lebesgueTD_apply] at h
  rw [h]

/-! ## 14. A blocked witness whose lattice Schwinger family is read off the rungs -/

/-- **THE RIGIDITY, ON THE BUNDLE'S OWN STRUCTURE.** Let `W` be a
    `BlockedContinuumLimitWitness` (so `W.hSchwinger_lim` and `W.hSchwinger_rot` hold). If for
    some `n` its lattice Schwinger family `W.schwingerLat · n` is the family of lattice Schwinger
    distributions of ANY site fields at the rungs (torus of side `13^m M`, spacing
    `a_UV / 13^m`), then `W.schwinger n` is invariant under the translation of each argument
    alone by every vector: its Schwinger function of order `n` does not depend on the points. -/
theorem blockedWitness_rung_schwinger_slot_invariant {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (M_UV : ℕ) {a_UV : ℝ} (ha : 0 < a_UV)
    (β_seq : ℕ → ℝ) (W : BlockedContinuumLimitWitness G C M_UV a_UV β_seq)
    (s : G → ℝ) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (φ : ∀ m : ℕ, Site4D (cube4 (rungN M m)) → (Link4D (cube4 (rungN M m)) → G) → ℝ) (n : ℕ)
    (hgen : ∀ m : ℕ, W.schwingerLat m n = rungSchwinger s β M hM a_UV φ m n) :
    ∀ (i : Fin n) (w : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
      W.schwinger n (slotShift n i w F) = W.schwinger n F := by
  have hlim : Tendsto (fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n) atTop
      (𝓝 (W.schwinger n)) := by
    have h := W.hSchwinger_lim n
    have e : (fun m : ℕ ↦ W.schwingerLat m n) =
        fun m : ℕ ↦ rungSchwinger s β M hM a_UV φ m n := funext hgen
    rwa [e] at h
  have hrot : ∀ (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
      W.schwinger n (schwartzO4N n R F) = W.schwinger n F := fun R ↦
    continuum_schwartz_o4_of_tendsto_and_symanzik n (fun m ↦ W.schwingerLat m n)
      (W.schwinger n) W.C_rot a_UV R (W.hSchwinger_lim n) (W.hSchwinger_rot n R)
  exact rung_limit_slot_invariant_of_o4 s β M hM ha φ n (W.schwinger n) hlim hrot

end Lattice

/-! ## 15. `SU(2)` -/

/-- **`SU(2)`, THE WILSON MEASURE, THE RUNGS OF ANY BAR-HITTING ORBIT.** The lattice Schwinger
    distributions of the plaquette field `(1/2) Re tr U_p` (mean over the six planes), in the
    Wilson measure `exp(β ∑_p Re tr U_p) · linkHaar4D` on the torus of side `13^m M`, at the
    spacing `a_UV / 13^m` and the couplings `D.β m` of ANY `DirectRung0Weld` of the swap defect:
    they converge for every `n`; the limit is invariant under `O(4)`, under translations and
    under permutations. No bound on the rotation defect is assumed. The limit is Lebesgue
    measure: the limit field is the constant `1`. -/
theorem su2_plaq_schwinger_limit
    (D : Aperanton.W4Bridge.DirectRung0Weld
      (swapDefect4D SU2Group su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq))
    (a_UV : ℝ) :
    ∃ schwinger : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ,
      (∀ n : ℕ, Tendsto (fun m : ℕ ↦ plaqRungSchwinger
          su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq D.β D.M D.hM a_UV m n) atTop
        (𝓝 (schwinger n))) ∧
      (∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : SchwartzMap (SpacetimeN n) ℂ),
        schwinger n (schwartzO4N n R F) = schwinger n F) ∧
      (∀ (n : ℕ) (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
        schwinger n (schwartzShiftN n c F) = schwinger n F) ∧
      (∀ (n : ℕ) (perm : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ),
        schwinger n (schwartzPermN n perm F) = schwinger n F) ∧
      (∀ F : SchwartzMap (SpacetimeN 0) ℂ, schwinger 0 F = F 0) :=
  carrier_plaq_schwinger_limit su2IsCompactConnectedSimpleLieGroup.carrier D a_UV


/-! ## 16. The rung torus is not the volume of the state: `InterfaceIState` on a state with a
finite time period -/

/-- **A FINITE TIME PERIOD AND `InterfaceIState`.** If the lattice expectation `evLat m` at a
    cold rung has a time period of `P > 0` lattice steps on the pair `(refl x, x)` (as every
    expectation on a torus has), then the cluster bound of `InterfaceIState` forces the connected
    function to vanish: `evLat m (refl x · x) = (evLat m x)²`. So the expectations `evLat` of the
    bundle cannot be read off the rung torus unless every observable of positive time has zero
    reflected variance there: the rung torus is the control box, not the volume of the state. -/
theorem interfaceIState_time_period_forces_zero_connected
    {A : ℝ → ℕ → ℝ} {a_UV : ℝ} {β : ℕ → ℝ} {M : ℕ} {𝔇 : Aperanton.EuclideanDatum}
    {evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ} {Ksup : 𝔇.Obs → ℕ → ℝ}
    (I : Aperanton.InterfaceIState A a_UV β M 𝔇 evLat Ksup)
    (m : ℕ) (hA0 : 0 ≤ A (β m) (rungN M m)) (hcold : A (β m) (rungN M m) ≤ 1 / 80)
    (hN : 0 < rungN M m) (P : ℕ) (hP : 0 < P) (x : 𝔇.Obs) (hx : x ∈ 𝔇.Pos)
    (hper : ∀ k : ℕ,
      evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * ((k * P : ℕ) : ℝ)) x) =
        evLat m (𝔇.refl x * x)) :
    evLat m (𝔇.refl x * x) = (evLat m x) ^ 2 := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 68 * A (β m) (rungN M m) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    exact mul_nonneg (by norm_num) hA0
  have hρ1 : ρ < 1 := by
    rw [hρ]
    linarith
  have hNpos : (0 : ℝ) < (rungN M m : ℝ) := by exact_mod_cast hN
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hexp_pos : 0 < (P : ℝ) / (rungN M m : ℝ) := div_pos hPpos hNpos
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ρ ^ ((P : ℝ) / (rungN M m : ℝ)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact Real.rpow_nonneg hρ0 _
  have hq1 : q < 1 := by
    rw [hq]
    exact Real.rpow_lt_one hρ0 hρ1 hexp_pos
  have hbound : ∀ k : ℕ,
      |evLat m (𝔇.refl x * x) - (evLat m x) ^ 2| ≤ Ksup x m * q ^ k := by
    intro k
    have h := I.hcluster x hx m (k * P) hcold
    rw [hper k, ← hρ] at h
    have he : ρ ^ (((k * P : ℕ) : ℝ) / (rungN M m : ℝ)) = q ^ k := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hρ0]
      congr 1
      push_cast
      ring
    rwa [he] at h
  have hlim : Tendsto (fun k : ℕ ↦ Ksup x m * q ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (Ksup x m)
  have h0 : |evLat m (𝔇.refl x * x) - (evLat m x) ^ 2| ≤ 0 := ge_of_tendsto' hlim hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)

end

end Aperanton.Peristrophe

#print axioms Aperanton.Peristrophe.ymExpect4D_shiftConfig
#print axioms Aperanton.Peristrophe.ymExpect4D_energy_le
#print axioms Aperanton.Peristrophe.plaqSiteField_deficit_le
#print axioms Aperanton.Peristrophe.latticeSchwinger_apply
#print axioms Aperanton.Peristrophe.tendsto_latticeSchwinger_plaq
#print axioms Aperanton.Peristrophe.lebesgue_o4_invariant
#print axioms Aperanton.Peristrophe.tendsto_plaqRungSchwinger
#print axioms Aperanton.Peristrophe.plaqRung_continuum_o4
#print axioms Aperanton.Peristrophe.directRung0Weld_plaq_schwinger_limit
#print axioms Aperanton.Peristrophe.carrier_plaq_schwinger_limit
#print axioms Aperanton.Peristrophe.latticeSchwinger_slotShift_period
#print axioms Aperanton.Peristrophe.slot_translation_invariant_of_periodic_of_o4
#print axioms Aperanton.Peristrophe.rung_limit_slot_invariant_of_o4
#print axioms Aperanton.Peristrophe.plaq_rotation_defect_le
#print axioms Aperanton.Peristrophe.latticeSchwinger_one_o4
#print axioms Aperanton.Peristrophe.blockedWitness_rung_schwinger_slot_invariant
#print axioms Aperanton.Peristrophe.su2_plaq_schwinger_limit
#print axioms Aperanton.Peristrophe.plaq_latticeSchwinger_sub_lebesgue_le
#print axioms Aperanton.Peristrophe.interfaceIState_time_period_forces_zero_connected
