/-
  Aperanton/PolymerClusterWeld.lean — ΑΝΑΣΥΣΤΑΣΙΣ (`anasystasis` / `ansy_`), Pillar III:
    Zero-Sorry Lean 4 Mechanization of Pinned Kotecký–Preiss Tree-Graph Polymer Convergence,
    Complex Disk Holomorphy of Polymer Cluster Series, `Proposition P` (`69.12`)
    Liftable-Polymer Swap-Defect Cancellation, the End-to-End Conditional Continuum-Gap Weld
    (`SwapDefectSpine` + `Aperanton.Scaling` + `OSWightmanHilbert`), and a Constructive
    Infinite-Dimensional (`¬ FiniteDimensional`) Massive OS Witness on `ℕ →₀ ℝ`.

  Serves: `DOCS/III-ANASYSTASIS-THE-RECONSTITUTION-PREREGISTRATION.md`,
          `STDLIB/scripts/anasystasis_gate.sh`.
  Zero `sorry`, zero custom `axiom`, zero `native_decide`.
-/
import Aperanton.Scaling
import Aperanton.SwapDefectSpine
import Aperanton.OSWightmanHilbert

/-!
# Kotecký–Preiss Polymer Convergence, Swap-Defect Cancellation, and Continuum Weld

Mechanizes Pillar III of `DOCS/III-ANASYSTASIS-THE-RECONSTITUTION-PREREGISTRATION.md`.
-/

open Filter Set Topology Finset
open scoped RealInnerProductSpace

namespace Aperanton

noncomputable section

/-! ## Section 1. Pinned Kotecký–Preiss Tree-Graph Convergence & Complex Disk Holomorphy -/

/-- A polymer system on carrier `Γ` with finite incompatibility neighborhoods `incompat γ₀`
    and nonnegative Kotecký–Preiss size weights `a γ ≥ 0`. -/
structure PolymerSystem (Γ : Type*) where
  incompat : Γ → Finset Γ
  a : Γ → ℝ
  a_nonneg : ∀ γ : Γ, 0 ≤ a γ

/-- Depth-`k` Kotecký–Preiss recursive tree-graph majorant `M_k(Φ, γ₀)`. -/
def kpMajorant {Γ : Type*} (P : PolymerSystem Γ) (Φ : Γ → ℂ) : ℕ → Γ → ℝ
  | 0, γ₀ => ‖Φ γ₀‖
  | k + 1, γ₀ => ‖Φ γ₀‖ * Real.exp (∑ γ ∈ P.incompat γ₀, kpMajorant P Φ k γ)

theorem kpMajorant_nonneg {Γ : Type*} (P : PolymerSystem Γ) (Φ : Γ → ℂ) :
    ∀ (k : ℕ) (γ₀ : Γ), 0 ≤ kpMajorant P Φ k γ₀
  | 0, γ₀ => norm_nonneg (Φ γ₀)
  | _k + 1, γ₀ => mul_nonneg (norm_nonneg (Φ γ₀)) (Real.exp_pos _).le

theorem kpMajorant_mono_step {Γ : Type*} (P : PolymerSystem Γ) (Φ : Γ → ℂ) :
    ∀ (k : ℕ) (γ₀ : Γ), kpMajorant P Φ k γ₀ ≤ kpMajorant P Φ (k + 1) γ₀
  | 0, γ₀ => by
    simp only [kpMajorant]
    have hsum : 0 ≤ ∑ γ ∈ P.incompat γ₀, ‖Φ γ‖ :=
      Finset.sum_nonneg fun γ _ ↦ norm_nonneg (Φ γ)
    have hexp : 1 ≤ Real.exp (∑ γ ∈ P.incompat γ₀, ‖Φ γ‖) :=
      Real.one_le_exp hsum
    calc ‖Φ γ₀‖ = ‖Φ γ₀‖ * 1 := (mul_one _).symm
      _ ≤ ‖Φ γ₀‖ * Real.exp (∑ γ ∈ P.incompat γ₀, ‖Φ γ‖) :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
  | k + 1, γ₀ => by
    simp only [kpMajorant]
    have hsum : (∑ γ ∈ P.incompat γ₀, kpMajorant P Φ k γ) ≤
        ∑ γ ∈ P.incompat γ₀, kpMajorant P Φ (k + 1) γ :=
      Finset.sum_le_sum fun γ _ ↦ kpMajorant_mono_step P Φ k γ
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (norm_nonneg _)

/-- **Kotecký–Preiss Pinned Tree-Graph Bound (`kp_pinned_depth_bound`):**
    Under the Kotecký–Preiss condition `∑_{γ ∈ incompat γ₀} ‖Φ γ‖ exp(a γ) ≤ a γ₀`,
    every tree-graph depth `k : ℕ` satisfies `kpMajorant P Φ k γ₀ ≤ ‖Φ γ₀‖ exp(a γ₀)`. -/
theorem kp_pinned_depth_bound {Γ : Type*} (P : PolymerSystem Γ) (Φ : Γ → ℂ)
    (hKP : ∀ γ₀ : Γ, (∑ γ ∈ P.incompat γ₀, ‖Φ γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀) :
    ∀ (k : ℕ) (γ₀ : Γ), kpMajorant P Φ k γ₀ ≤ ‖Φ γ₀‖ * Real.exp (P.a γ₀)
  | 0, γ₀ => by
    simp only [kpMajorant]
    have hexp : 1 ≤ Real.exp (P.a γ₀) := Real.one_le_exp (P.a_nonneg γ₀)
    calc ‖Φ γ₀‖ = ‖Φ γ₀‖ * 1 := (mul_one _).symm
      _ ≤ ‖Φ γ₀‖ * Real.exp (P.a γ₀) :=
          mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
  | k + 1, γ₀ => by
    simp only [kpMajorant]
    have hsum : (∑ γ ∈ P.incompat γ₀, kpMajorant P Φ k γ) ≤ P.a γ₀ := by
      calc (∑ γ ∈ P.incompat γ₀, kpMajorant P Φ k γ)
          ≤ ∑ γ ∈ P.incompat γ₀, ‖Φ γ‖ * Real.exp (P.a γ) :=
            Finset.sum_le_sum fun γ _ ↦ kp_pinned_depth_bound P Φ hKP k γ
        _ ≤ P.a γ₀ := hKP γ₀
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (norm_nonneg _)

/-- Monotone convergence of the Kotecký–Preiss tree-graph majorants `k ↦ kpMajorant P Φ k γ₀`
    to a finite limit `M_inf γ₀ ≤ ‖Φ γ₀‖ exp(a γ₀)`. -/
theorem kp_pinned_limit_exists {Γ : Type*} (P : PolymerSystem Γ) (Φ : Γ → ℂ)
    (hKP : ∀ γ₀ : Γ, (∑ γ ∈ P.incompat γ₀, ‖Φ γ‖ * Real.exp (P.a γ)) ≤ P.a γ₀) :
    ∃ M_inf : Γ → ℝ,
      (∀ γ₀ : Γ, Tendsto (fun k : ℕ ↦ kpMajorant P Φ k γ₀) atTop (𝓝 (M_inf γ₀))) ∧
      (∀ γ₀ : Γ, M_inf γ₀ ≤ ‖Φ γ₀‖ * Real.exp (P.a γ₀)) := by
  refine ⟨fun γ₀ ↦ ⨆ k : ℕ, kpMajorant P Φ k γ₀, ?_, ?_⟩
  · intro γ₀
    have hmono : Monotone (fun k : ℕ ↦ kpMajorant P Φ k γ₀) :=
      monotone_nat_of_le_succ fun k ↦ kpMajorant_mono_step P Φ k γ₀
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ kpMajorant P Φ k γ₀) :=
      ⟨‖Φ γ₀‖ * Real.exp (P.a γ₀), by
        rintro _ ⟨k, rfl⟩
        exact kp_pinned_depth_bound P Φ hKP k γ₀⟩
    exact tendsto_atTop_ciSup hmono hbdd
  · intro γ₀
    exact ciSup_le fun k ↦ kp_pinned_depth_bound P Φ hKP k γ₀

/-- **Complex Disk Holomorphy of Polymer Cluster Series (`cluster_holomorphic_on_disk`):**
    Any complex polymer cluster series `z ↦ ∑' i, F i z` holomorphic on `{‖z‖ < R}`
    and uniformly bounded by a KP-summable majorant `u` is holomorphic (`DifferentiableOn ℂ`)
    on `{‖z‖ < R}` and bounded in norm by `∑' i, u i`. -/
theorem cluster_holomorphic_on_disk {ι : Type*} {F : ι → ℂ → ℂ} {u : ι → ℝ} {R : ℝ}
    (hu : Summable u)
    (hF_holo : ∀ i : ι, DifferentiableOn ℂ (F i) {z : ℂ | ‖z‖ < R})
    (hF_bdd : ∀ (i : ι) (z : ℂ), ‖z‖ < R → ‖F i z‖ ≤ u i) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∑' i : ι, F i z) {z : ℂ | ‖z‖ < R} ∧
      ∀ z : ℂ, ‖z‖ < R → ‖∑' i : ι, F i z‖ ≤ ∑' i : ι, u i := by
  have hU : IsOpen {z : ℂ | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm hu hF_holo hU hF_bdd, ?_⟩
  intro z hz
  have hnorm_sum : Summable (fun i : ι ↦ ‖F i z‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ hF_bdd i z hz) hu
  exact le_trans (norm_tsum_le_tsum_norm hnorm_sum)
    (hnorm_sum.tsum_le_tsum (fun i ↦ hF_bdd i z hz) hu)

/-! ## Section 2. `Proposition P` (`69.12`) Liftable-Polymer Swap-Defect Cancellation -/

/-- **`Proposition P` (`69.12`) Swap-Defect Bound (`prop_P_swap_defect_bound`):**
    When short liftable clusters (`|γ| < L`) satisfy the 2-to-1 torus lifting identity
    `2 * short1 = short2` and long wrapping clusters (`|γ| ≥ L`) obey KP decay
    `|long_i| ≤ vol_i * C0 * exp(-δ * L)`, the swap defect obeys
    `|2 * logZ1 - logZ2| ≤ (2 * vol1 + vol2) * C0 * exp(-δ * L)`. -/
theorem prop_P_swap_defect_bound
    {logZ1 logZ2 short1 short2 long1 long2 vol1 vol2 C0 δ L : ℝ}
    (hsplit1 : logZ1 = short1 + long1)
    (hsplit2 : logZ2 = short2 + long2)
    (hlift : 2 * short1 = short2)
    (hlong1 : |long1| ≤ vol1 * C0 * Real.exp (-δ * L))
    (hlong2 : |long2| ≤ vol2 * C0 * Real.exp (-δ * L)) :
    |2 * logZ1 - logZ2| ≤ (2 * vol1 + vol2) * C0 * Real.exp (-δ * L) := by
  have hcancel : 2 * logZ1 - logZ2 = 2 * long1 - long2 := by
    rw [hsplit1, hsplit2, ← hlift]
    ring
  rw [hcancel]
  have htri : |2 * long1 - long2| ≤ 2 * |long1| + |long2| := by
    calc |2 * long1 - long2|
        ≤ |2 * long1| + |long2| := abs_sub _ _
      _ = 2 * |long1| + |long2| := by rw [abs_mul, abs_of_pos two_pos]
  calc |2 * long1 - long2|
      ≤ 2 * |long1| + |long2| := htri
    _ ≤ 2 * (vol1 * C0 * Real.exp (-δ * L)) + vol2 * C0 * Real.exp (-δ * L) := by
        linarith
    _ = (2 * vol1 + vol2) * C0 * Real.exp (-δ * L) := by ring

/-- Lattice site-pinned specialization of `Proposition P` (`69.12`) over finite tori `Λ₁, Λ₂`. -/
theorem prop_P_swap_defect_lattice_sites {Λ₁ Λ₂ : Type*} [Fintype Λ₁] [Fintype Λ₂]
    {short1 short2 C0 δ L : ℝ} (rem1 : Λ₁ → ℝ) (rem2 : Λ₂ → ℝ)
    (hlift : 2 * short1 = short2)
    (_hC0 : 0 ≤ C0)
    (hrem1 : ∀ x : Λ₁, |rem1 x| ≤ C0 * Real.exp (-δ * L))
    (hrem2 : ∀ y : Λ₂, |rem2 y| ≤ C0 * Real.exp (-δ * L)) :
    |2 * (short1 + ∑ x : Λ₁, rem1 x) - (short2 + ∑ y : Λ₂, rem2 y)| ≤
      (2 * (Fintype.card Λ₁ : ℝ) + (Fintype.card Λ₂ : ℝ)) * C0 * Real.exp (-δ * L) := by
  have hb1 : |∑ x : Λ₁, rem1 x| ≤ (Fintype.card Λ₁ : ℝ) * C0 * Real.exp (-δ * L) := by
    calc |∑ x : Λ₁, rem1 x|
        ≤ ∑ x : Λ₁, |rem1 x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : Λ₁, C0 * Real.exp (-δ * L) := Finset.sum_le_sum fun x _ ↦ hrem1 x
      _ = (Fintype.card Λ₁ : ℝ) * C0 * Real.exp (-δ * L) := by
          simp [mul_assoc]
  have hb2 : |∑ y : Λ₂, rem2 y| ≤ (Fintype.card Λ₂ : ℝ) * C0 * Real.exp (-δ * L) := by
    calc |∑ y : Λ₂, rem2 y|
        ≤ ∑ y : Λ₂, |rem2 y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y : Λ₂, C0 * Real.exp (-δ * L) := Finset.sum_le_sum fun y _ ↦ hrem2 y
      _ = (Fintype.card Λ₂ : ℝ) * C0 * Real.exp (-δ * L) := by
          simp [mul_assoc]
  exact prop_P_swap_defect_bound rfl rfl hlift hb1 hb2

/-! ## Section 3. End-to-End Continuum-Gap Weld & Infinite-Dimensional Witness -/

/-- Explicitly typed hypotheses packaging the open crossover (`I-BASE`), RG remainder (`I-RUNG3`),
    and continuum Schwinger (`S-E1`, `S-OS0`, `S-NT`) inputs for the end-to-end continuum weld.
    2026-11-13 (the road's box R25.5, the reading `997d062f6`): the fields `A`, `Δlat`,
    `specWeight`, `specEnergy`, `G_uv` and `basisVec` are symbols tied to nothing else in this
    structure, so it does not carry the plan's I-RUNG3, I-OS or I-NT. The weld of
    `MassGapChain.lean` no longer composes it: there the rungs are statements about the defect
    itself and the limit is a `EuclideanDatum`. The theorems of this file stand as stated. -/
structure CrossoverContinuumHypotheses
    (a_UV : ℝ) (ha : 0 < a_UV) (M_UV : ℝ) (_hM : 0 < M_UV) where
  E : Type
  [instAdd : AddCommGroup E]
  [instMod : Module ℝ E]
  D : @OSData E instAdd instMod
  β : ℕ → ℝ
  Δlat : ℕ → ℝ
  A : ℕ → ℝ
  ε : ℕ → ℝ
  hA_pos : ∀ m : ℕ, 0 < A m
  hA0 : A 0 ≤ 17 / 1600
  hε_sum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ε j) ≤ 3 / 1600
  hR3 : ∀ m : ℕ, A m ≤ 1 / 80 → A (m + 1) ≤ A m + ε m
  hGap_lat : ∀ m : ℕ, Real.log (1 / (68 * A m)) / (2 * (13 : ℝ) ^ m * M_UV) ≤ Δlat m
  Clat : E → ℕ → ℕ → ℝ
  K : E → ℝ
  hK_nonneg : ∀ x : E, 0 ≤ K x
  hClat_bound : ∀ (x : E) (m R : ℕ), |Clat x m R| ≤ K x * Real.exp (-Δlat m * (R : ℝ))
  hClat_limit : ∀ (x : E) {t : ℝ}, 0 ≤ t → ∀ R : ℕ → ℕ,
    Tendsto (fun m : ℕ ↦ (SwapDefectSpine.decimationScaling13 a_UV ha β).a m * (R m : ℝ))
      atTop (𝓝 t) →
    Tendsto (fun m : ℕ ↦ Clat x m (R m)) atTop (𝓝 (D.S x (D.shift t x) - (D.S x D.u0) ^ 2))
  basisVec : ℕ → E
  hbasis_orthonormal : ∀ j k : ℕ, D.S (basisVec j) (basisVec k) = if j = k then 1 else 0
  specWeight : ℕ → ℝ
  specEnergy : ℕ → ℝ
  hspec_nonneg : ∀ n : ℕ, 0 ≤ specWeight n
  hspec_sum : Summable specWeight
  hspec_E0 : specEnergy 0 = 0
  hspec_gap : ∀ n : ℕ, 1 ≤ n → ((13 / 80 : ℝ) / (2 * M_UV * a_UV)) ≤ specEnergy n
  G_uv : ℝ → ℝ
  c0_uv : ℝ
  hc0_pos : 0 < c0_uv
  huv_asymp : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * G_uv r) (𝓝[>] 0) (𝓝 c0_uv)

attribute [instance] CrossoverContinuumHypotheses.instAdd CrossoverContinuumHypotheses.instMod

/-- **End-to-End Conditional Continuum-Gap Weld (`continuum_wightman_weld_of_crossover`):**
    Joins `SwapDefectSpine.continuum_gap_along_decimation13`, `Aperanton.clustersUniformly_of_gap`,
    `Aperanton.cluster_of_limit`, and `OSWightmanHilbert` to establish:
    1. Strictly positive continuum mass gap `Δ = 13 / (160 M_UV a_UV) > 0`;
    2. Prefactor-free contraction `‖T_t ψ‖ ≤ exp(-Δ t) ‖ψ‖` on `Ω^⊥ ⊂ OSHilbert H.D`;
    3. 1D vacuum uniqueness in `OSHilbert H.D`;
    4. Infinite-dimensionality `¬ FiniteDimensional ℝ (OSHilbert H.D)`;
    5. Holomorphic forward-tube Wightman 2-point continuation on `{z : ℂ | 0 < z.re}`;
    6. Källén–Lehmann finite-mass refutation & canonical Wick exclusion on `H.G_uv`. -/
theorem continuum_wightman_weld_of_crossover
    (a_UV : ℝ) (ha : 0 < a_UV) (M_UV : ℝ) (hM : 0 < M_UV)
    (H : CrossoverContinuumHypotheses a_UV ha M_UV hM) :
    let Δ : ℝ := ((13 / 80 : ℝ)) / (2 * M_UV * a_UV)
    0 < Δ ∧
    PhysicalGapAlong (SwapDefectSpine.decimationScaling13 a_UV ha H.β) H.Δlat Δ ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert H.D, ⟪osVacuum H.D, ψ⟫ = 0 →
      ‖osSemigroup H.D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ ∧
      ⟪ψ, osSemigroup H.D t ψ⟫ ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2) ∧
    (∀ ψ : OSHilbert H.D,
      (∀ {t : ℝ}, 0 < t → osSemigroup H.D t ψ = ψ) ↔
        ψ = ⟪osVacuum H.D, ψ⟫ • osVacuum H.D) ∧
    ¬ FiniteDimensional ℝ (OSHilbert H.D) ∧
    DifferentiableOn ℂ (wightmanTwoPoint H.specWeight H.specEnergy) {z : ℂ | 0 < z.re} ∧
    (¬ ∃ (M_tot r0 : ℝ), 0 < r0 ∧ 0 ≤ M_tot ∧
      ∀ r : ℝ, 0 < r → r < r0 → H.G_uv r ≤ M_tot / (4 * Real.pi ^ 2 * r ^ 2)) ∧
    (¬ ∃ (C r0 : ℝ) (D0 : ℤ) (P0 : ℕ), 0 < r0 ∧
      ∀ r : ℝ, 0 < r → r < r0 → H.G_uv r = C * r ^ (-D0) * (Real.log (1 / r)) ^ P0) := by
  intro Δ
  obtain ⟨hΔ_pos, hphys⟩ := SwapDefectSpine.continuum_gap_along_decimation13
    a_UV M_UV ha hM H.β H.Δlat H.A H.ε
    H.hA_pos H.hA0 H.hε_sum H.hR3 H.hGap_lat
  have hcluster_E : ∀ (x : H.E) {t : ℝ}, 0 ≤ t →
      |H.D.S x (H.D.shift t x) - (H.D.S x H.D.u0) ^ 2| ≤ H.K x * Real.exp (-Δ * t) := by
    intro x t ht
    have hcl_unif : ClustersUniformly
        (SwapDefectSpine.decimationScaling13 a_UV ha H.β) (H.Clat x) Δ (H.K x) :=
      clustersUniformly_of_gap (SwapDefectSpine.decimationScaling13 a_UV ha H.β)
        H.Δlat Δ hphys (H.Clat x) (H.K x) (H.hK_nonneg x) (H.hClat_bound x)
    exact cluster_of_limit
      (SwapDefectSpine.decimationScaling13 a_UV ha H.β)
      (H.Clat x) Δ (H.K x) hcl_unif
      (fun s ↦ H.D.S x (H.D.shift s x) - (H.D.S x H.D.u0) ^ 2)
      t ht (H.hClat_limit x ht)
  have hgap_hilb : ∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert H.D, ⟪osVacuum H.D, ψ⟫ = 0 →
      ‖osSemigroup H.D t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ ∧
      ⟪ψ, osSemigroup H.D t ψ⟫ ≤ Real.exp (-Δ * t) * ‖ψ‖ ^ 2 :=
    fun {_t} ht ↦ os_semigroup_mass_gap H.D hΔ_pos H.K hcluster_E ht
  have hvac_uniq := fun ψ ↦ os_vacuum_unique H.D hΔ_pos H.K hcluster_E ψ
  have hinf_dim : ¬ FiniteDimensional ℝ (OSHilbert H.D) := by
    set e : ℕ → OSHilbert H.D := fun k ↦ osEmbed H.D (H.basisVec k)
    have horth : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]
      intro j k
      simp only [e, osEmbed_inner]
      exact H.hbasis_orthonormal j k
    have he_li : LinearIndependent ℝ e := horth.linearIndependent
    intro hfin
    have h1 : Cardinal.mk ℕ ≤ Module.rank ℝ (OSHilbert H.D) := he_li.cardinal_le_rank
    have h2 : Module.rank ℝ (OSHilbert H.D) < Cardinal.aleph0 :=
      Module.rank_lt_aleph0 ℝ (OSHilbert H.D)
    rw [Cardinal.mk_nat] at h1
    exact not_lt_of_ge h1 h2
  have hholo := wightman_differentiableOn_open_rhp
    H.hspec_nonneg H.hspec_sum H.hspec_E0 hΔ_pos H.hspec_gap
  have hkl := kallen_lehmann_infinite_mass H.hc0_pos H.huv_asymp
  have hwick := free_wick_log_exclusion H.hc0_pos H.huv_asymp
  exact ⟨hΔ_pos, hphys, hgap_hilb, hvac_uniq, hinf_dim, hholo, hkl, hwick⟩

/-! ### Constructive Infinite-Dimensional Massive OS Witness on `ℕ →₀ ℝ` Completed to `ℓ²(ℕ)` -/

/-- Coordinate evaluation `y ↦ y k` as an `ℝ`-linear functional on `ℕ →₀ ℝ`. -/
def finsuppCoord (k : ℕ) : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun y := y k
  map_add' y₁ y₂ := Finsupp.add_apply y₁ y₂ k
  map_smul' c y := by simp

@[simp]
lemma finsuppCoord_apply (k : ℕ) (y : ℕ →₀ ℝ) : finsuppCoord k y = y k := rfl

/-- Canonical `ℓ²` bilinear form on `ℕ →₀ ℝ`: `S(x, y) = ∑ k ∈ x.support, x k * y k`. -/
def finsuppL2Bilin : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun k : ℕ ↦
    LinearMap.toSpanSingleton ℝ ((ℕ →₀ ℝ) →ₗ[ℝ] ℝ) (finsuppCoord k)

lemma finsuppL2Bilin_apply (x y : ℕ →₀ ℝ) :
    finsuppL2Bilin x y = ∑ k ∈ x.support, x k * y k := by
  simp only [finsuppL2Bilin, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, finsuppCoord_apply, smul_eq_mul]

lemma finsuppL2Bilin_single (j k : ℕ) :
    finsuppL2Bilin (Finsupp.single j 1) (Finsupp.single k 1) = if j = k then 1 else 0 := by
  rw [finsuppL2Bilin_apply, Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same, one_mul, Finsupp.single_apply]
    by_cases hjk : j = k
    · subst hjk; rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  · intro i _ hij
    rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij, zero_mul]
  · intro hj
    exfalso
    exact hj (Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact one_ne_zero))

/-- Diagonal semigroup shift `(τ_t x)_k = exp(-t * k * μ) * x_k` on `ℕ →₀ ℝ`. -/
def finsuppDiagShift (μ t : ℝ) : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) :=
  Finsupp.lsum ℝ fun k : ℕ ↦
    LinearMap.toSpanSingleton ℝ (ℕ →₀ ℝ)
      (Real.exp (-t * ((k : ℝ) * μ)) • Finsupp.single k (1 : ℝ))

lemma finsuppDiagShift_eval (μ t : ℝ) (x : ℕ →₀ ℝ) (k : ℕ) :
    finsuppDiagShift μ t x k = Real.exp (-t * ((k : ℝ) * μ)) * x k := by
  simp only [finsuppDiagShift, Finsupp.lsum_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    LinearMap.toSpanSingleton_apply]
  have hite : (∑ i ∈ x.support,
        ((x i • (Real.exp (-t * ((i : ℝ) * μ)) • Finsupp.single i (1 : ℝ))) k)) =
      ∑ i ∈ x.support, if i = k then Real.exp (-t * ((k : ℝ) * μ)) * x k else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte, mul_one]
      ring
    · simp only [hik, ↓reduceIte, mul_zero]
  rw [hite, Finset.sum_ite_eq']
  by_cases hk : k ∈ x.support
  · simp only [hk, ↓reduceIte]
  · have hx0 : x k = 0 := Finsupp.notMem_support_iff.mp hk
    simp only [hk, ↓reduceIte, hx0, mul_zero]

/-- Concrete `OSData (ℕ →₀ ℝ)` for mass parameter `μ > 0`. -/
def finsuppMassiveOSData (μ : ℝ) (hμ : 0 ≤ μ) : OSData (ℕ →₀ ℝ) where
  S := finsuppL2Bilin
  S_symm x y := by
    rw [finsuppL2Bilin_apply, finsuppL2Bilin_apply]
    have hsub1 : ∑ k ∈ x.support, x k * y k =
        ∑ k ∈ x.support ∪ y.support, x k * y k := by
      refine Finset.sum_subset Finset.subset_union_left fun k _ hk ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
    have hsub2 : ∑ k ∈ y.support, y k * x k =
        ∑ k ∈ x.support ∪ y.support, y k * x k := by
      refine Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
    rw [hsub1, hsub2]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  S_nonneg x := by
    rw [finsuppL2Bilin_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k)
  u0 := Finsupp.single 0 1
  S_u0 := by simp [finsuppL2Bilin_single]
  shift t := finsuppDiagShift μ t
  shift_zero x := by
    ext k
    simp [finsuppDiagShift_eval]
  shift_add {_s _t} _hs _ht x := by
    ext k
    simp only [finsuppDiagShift_eval]
    have hexp : Real.exp (-(_s + _t) * ((k : ℝ) * μ)) =
        Real.exp (-_s * ((k : ℝ) * μ)) * Real.exp (-_t * ((k : ℝ) * μ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp, mul_assoc]
  shift_u0 {t} _ht := by
    ext k
    rw [finsuppDiagShift_eval, Finsupp.single_apply]
    by_cases hk : k = 0
    · subst hk
      simp
    · have h0k : ¬ (0 = k) := Ne.symm hk
      simp [h0k]
  shift_symm {_t} _ht x y := by
    rw [finsuppL2Bilin_apply, finsuppL2Bilin_apply]
    have h1 : ∑ k ∈ (finsuppDiagShift μ _t x).support,
          finsuppDiagShift μ _t x k * y k =
        ∑ k ∈ x.support, finsuppDiagShift μ _t x k * y k := by
      refine Finset.sum_subset ?_ ?_
      · intro k hk
        rw [Finsupp.mem_support_iff, finsuppDiagShift_eval] at hk
        exact Finsupp.mem_support_iff.mpr fun hx0 ↦ hk (by simp [hx0])
      · intro k _ hk
        rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [finsuppDiagShift_eval, finsuppDiagShift_eval]
    ring
  shift_bdd x := by
    refine ⟨finsuppL2Bilin x x, ?_, fun {t} ht ↦ ?_⟩
    · rw [finsuppL2Bilin_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k)
    · rw [finsuppL2Bilin_apply, finsuppL2Bilin_apply]
      have hsub : ∑ k ∈ (finsuppDiagShift μ t x).support,
            finsuppDiagShift μ t x k * finsuppDiagShift μ t x k =
          ∑ k ∈ x.support,
            finsuppDiagShift μ t x k * finsuppDiagShift μ t x k := by
        refine Finset.sum_subset ?_ ?_
        · intro k hk
          rw [Finsupp.mem_support_iff, finsuppDiagShift_eval] at hk
          exact Finsupp.mem_support_iff.mpr fun hx0 ↦ hk (by simp [hx0])
        · intro k _ hk
          rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
      rw [hsub]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [finsuppDiagShift_eval]
      have hexp : Real.exp (-t * ((k : ℝ) * μ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hprod : 0 ≤ t * ((k : ℝ) * μ) := mul_nonneg ht (mul_nonneg (Nat.cast_nonneg k) hμ)
        linarith
      have hexp_nn : 0 ≤ Real.exp (-t * ((k : ℝ) * μ)) := (Real.exp_pos _).le
      have hsq1 : (Real.exp (-t * ((k : ℝ) * μ))) ^ 2 ≤ 1 := by nlinarith
      calc (Real.exp (-t * ((k : ℝ) * μ)) * x k) * (Real.exp (-t * ((k : ℝ) * μ)) * x k)
          = (Real.exp (-t * ((k : ℝ) * μ))) ^ 2 * (x k * x k) := by ring
        _ ≤ 1 * (x k * x k) := mul_le_mul_of_nonneg_right hsq1 (mul_self_nonneg (x k))
        _ = x k * x k := one_mul _

/-- **Constructive Infinite-Dimensional Massive OS Witness (`infinite_dim_massive_os_witness`):**
    Certifies unconditionally that `CrossoverContinuumHypotheses a_UV ha M_UV hM` is non-vacuous
    by exhibiting a model on `E = ℕ →₀ ℝ` whose completed Hilbert space `OSHilbert H.D`
    is infinite-dimensional (`¬ FiniteDimensional ℝ (OSHilbert H.D)`) and carries physical gap
    `Δ = 13 / (160 M_UV a_UV) > 0`. -/
theorem infinite_dim_massive_os_witness
    (a_UV : ℝ) (ha : 0 < a_UV) (M_UV : ℝ) (hM : 0 < M_UV) :
    ∃ H : CrossoverContinuumHypotheses a_UV ha M_UV hM,
      ¬ FiniteDimensional ℝ (OSHilbert H.D) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert H.D, ⟪osVacuum H.D, ψ⟫ = 0 →
        ‖osSemigroup H.D t ψ‖ ≤
          Real.exp (-(((13 / 80 : ℝ)) / (2 * M_UV * a_UV)) * t) * ‖ψ‖) := by
  set c_log : ℝ := Real.log (1 / (68 * (1 / 1600 : ℝ)))
  have hc_log_ge : (13 / 80 : ℝ) ≤ c_log := by
    have hge : (80 / 68 : ℝ) ≤ 1 / (68 * (1 / 1600 : ℝ)) := by norm_num
    exact le_trans SwapDefectSpine.rate_const_real.2 (Real.log_le_log (by norm_num) hge)
  have hc_log_pos : 0 < c_log := lt_of_lt_of_le (by norm_num) hc_log_ge
  set μ : ℝ := c_log / (2 * M_UV * a_UV)
  have hμ_pos : 0 < μ := div_pos hc_log_pos (by positivity)
  set D0 : OSData (ℕ →₀ ℝ) := finsuppMassiveOSData μ hμ_pos.le
  set Δlat0 : ℕ → ℝ := fun m ↦ c_log / (2 * (13 : ℝ) ^ m * M_UV)
  have hconn_eq : ∀ (x : ℕ →₀ ℝ) (s : ℝ),
      D0.S x (D0.shift s x) - (D0.S x D0.u0) ^ 2 =
        ∑ k ∈ x.support.erase 0, (x k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) := by
    intro x s
    have hSu0 : D0.S x D0.u0 = x 0 := by
      change finsuppL2Bilin x (Finsupp.single 0 1) = x 0
      rw [finsuppL2Bilin_apply]
      have hite : (∑ k ∈ x.support, x k * (Finsupp.single 0 (1 : ℝ)) k) =
          ∑ k ∈ x.support, if k = 0 then x 0 else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = 0
        · subst hk; simp
        · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk, mul_zero,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      rw [hite, Finset.sum_ite_eq']
      by_cases h0 : 0 ∈ x.support
      · simp [h0]
      · simp [h0, Finsupp.notMem_support_iff.mp h0]
    change finsuppL2Bilin x (finsuppDiagShift μ s x) - (D0.S x D0.u0) ^ 2 = _
    rw [hSu0, finsuppL2Bilin_apply]
    have hterms : (∑ k ∈ x.support, x k * finsuppDiagShift μ s x k) =
        ∑ k ∈ x.support, (x k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [finsuppDiagShift_eval]
      ring
    rw [hterms]
    by_cases h0 : 0 ∈ x.support
    · rw [← Finset.add_sum_erase _ _ h0]
      simp [sq]
    · rw [Finset.erase_eq_of_notMem h0]
      have hx0 : x 0 = 0 := Finsupp.notMem_support_iff.mp h0
      simp [hx0]
  have hconn_bound : ∀ (x : ℕ →₀ ℝ) {s : ℝ}, 0 ≤ s →
      |D0.S x (D0.shift s x) - (D0.S x D0.u0) ^ 2| ≤ (D0.S x x) * Real.exp (-μ * s) := by
    intro x s hs
    rw [hconn_eq]
    have hnn : 0 ≤ ∑ k ∈ x.support.erase 0, (x k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ)) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [abs_of_nonneg hnn]
    calc ∑ k ∈ x.support.erase 0, (x k) ^ 2 * Real.exp (-s * ((k : ℝ) * μ))
        ≤ ∑ k ∈ x.support.erase 0, (x k) ^ 2 * Real.exp (-μ * s) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
            have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
            exact_mod_cast this
          have hexp : Real.exp (-s * ((k : ℝ) * μ)) ≤ Real.exp (-μ * s) := by
            rw [Real.exp_le_exp]
            have hkμ : μ ≤ (k : ℝ) * μ := by nlinarith [hμ_pos.le, hk1]
            have hsmul : s * μ ≤ s * ((k : ℝ) * μ) := mul_le_mul_of_nonneg_left hkμ hs
            linarith
          exact mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ ≤ ∑ k ∈ x.support, (x k) ^ 2 * Real.exp (-μ * s) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 x.support) ?_
          intro k _ _
          exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      _ = (D0.S x x) * Real.exp (-μ * s) := by
          rw [← Finset.sum_mul]
          congr 1
          change (∑ k ∈ x.support, (x k) ^ 2) = finsuppL2Bilin x x
          rw [finsuppL2Bilin_apply]
          exact Finset.sum_congr rfl fun k _ ↦ sq (x k)
  let H : CrossoverContinuumHypotheses a_UV ha M_UV hM :=
    { E := ℕ →₀ ℝ
      D := D0
      β := fun _ ↦ 0
      Δlat := Δlat0
      A := fun _ ↦ (1 / 1600 : ℝ)
      ε := fun _ ↦ 0
      hA_pos := fun _ ↦ by norm_num
      hA0 := by norm_num
      hε_sum := fun _ ↦ by simp only [Finset.sum_const_zero]; norm_num
      hR3 := fun _ _ ↦ by norm_num
      hGap_lat := fun m ↦ le_rfl
      Clat := fun x m R ↦
        D0.S x (D0.shift ((a_UV / (13 : ℝ) ^ m) * (R : ℝ)) x) - (D0.S x D0.u0) ^ 2
      K := fun x ↦ D0.S x x
      hK_nonneg := fun x ↦ D0.S_nonneg x
      hClat_bound := fun x m R ↦ by
        have hs : 0 ≤ (a_UV / (13 : ℝ) ^ m) * (R : ℝ) := by positivity
        have hb := hconn_bound x hs
        have hrate : -μ * ((a_UV / (13 : ℝ) ^ m) * (R : ℝ)) = -Δlat0 m * (R : ℝ) := by
          simp only [μ, Δlat0]
          have h13 : ((13 : ℝ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
          field_simp
        rwa [hrate] at hb
      hClat_limit := fun x {t} _ht R hR_tend ↦ by
        have hcont : Continuous (fun s : ℝ ↦ D0.S x (D0.shift s x) - (D0.S x D0.u0) ^ 2) := by
          simp_rw [hconn_eq]
          exact continuous_finsetSum _ fun k _ ↦ by fun_prop
        exact (hcont.tendsto t).comp hR_tend
      basisVec := fun k ↦ Finsupp.single k 1
      hbasis_orthonormal := finsuppL2Bilin_single
      specWeight := fun n ↦ (1 / 2 : ℝ) ^ n
      specEnergy := fun n ↦ if n = 0 then 0 else ((n : ℝ) * μ)
      hspec_nonneg := fun n ↦ by positivity
      hspec_sum := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      hspec_E0 := by simp
      hspec_gap := fun n hn ↦ by
        have hne : n ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hΔ_le_μ : ((13 / 80 : ℝ) / (2 * M_UV * a_UV)) ≤ μ :=
          div_le_div_of_nonneg_right hc_log_ge (by positivity)
        calc ((13 / 80 : ℝ) / (2 * M_UV * a_UV))
            ≤ μ := hΔ_le_μ
          _ = 1 * μ := (one_mul μ).symm
          _ ≤ (n : ℝ) * μ := mul_le_mul_of_nonneg_right hn1 hμ_pos.le
      G_uv := fun r ↦ if r ≤ 0 then 0 else r ^ (-8 : ℤ) * (Real.log (1 / r)) ^ (-2 : ℤ)
      c0_uv := 1
      hc0_pos := zero_lt_one
      huv_asymp := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
          with r (hr0 : 0 < r) (hr1 : r < 1)
        have hnot_le : ¬ r ≤ 0 := not_le.mpr hr0
        have h1r : 1 < 1 / r := (one_lt_div hr0).mpr hr1
        have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos h1r
        simp only [hnot_le, ↓reduceIte, zpow_neg, zpow_ofNat]
        field_simp }
  have hweld := continuum_wightman_weld_of_crossover a_UV ha M_UV hM H
  exact ⟨H, hweld.2.2.2.2.1, fun {t} ht ψ hψ ↦ (hweld.2.2.1 ht ψ hψ).1⟩

#print axioms kp_pinned_depth_bound
#print axioms kp_pinned_limit_exists
#print axioms cluster_holomorphic_on_disk
#print axioms prop_P_swap_defect_bound
#print axioms prop_P_swap_defect_lattice_sites
#print axioms continuum_wightman_weld_of_crossover
#print axioms infinite_dim_massive_os_witness

end

end Aperanton
