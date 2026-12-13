/-
  Aperanton/ClaySpecCompactness4D.lean -- LIMITS OF THE LATTICE SCHWINGER DISTRIBUTIONS EXIST
  ALONG A SUBSEQUENCE ONCE THE SITE FUNCTIONS ARE BOUNDED UNIFORMLY IN THE RUNG.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 12
  (staked before this module, commit f602b7d61d).

  The field `hLattice_origin` of the specification `GroundedYangMills4D` asks that the lattice
  Schwinger distributions of every order converge at every test function along the schedule.

  Part 1.  The pairing.
    `pairCLM K`: for a measurable kernel `K` on `(ℝ⁴)ⁿ` with `|K| ≤ C`, the continuous linear
       functional `g ↦ ∫ g · K` on `L¹((ℝ⁴)ⁿ)`; `norm_pairCLM_le`: its norm is at most `C`.
    `latticeSchwinger_eq_pairCLM`: the lattice Schwinger distribution at a Schwartz function `F`
       is the pairing of the site function with the class of `F` in `L¹`.

  Part 2.  Compactness.
    `exists_subseq_tendsto_latticeSchwinger`: for a schedule and fields with
       `|siteCorr_m n x| ≤ C n` at every rung `m` and every `x`, there are a strictly increasing
       `ν` and tempered distributions `S n` such that for every order `n` and every Schwartz `F` the lattice
       Schwinger distributions along `ν` converge at `F` to `S n F`, and
       `‖S n F‖ ≤ C n ∫‖F‖`.  ONE subsequence serves every order.
       The proof: `L¹` is separable; a closed ball of its dual is weak-* compact and metrizable
       (`WeakDual.isCompact_closedBall`, `WeakDual.metrizable_of_isCompact`); the countable
       product of the balls is compact and metrizable, so sequentially compact.

  Part 3.  Bounded fields.
    `exists_subseq_tendsto_of_bounded_field`: for fields bounded by one `B` at every rung the
       limits exist along a subsequence of any schedule (the bound of the site functions is
       lane B3's `RungSchwingerLimit.abs_siteCorr_le_pow`).

  Part 4.  The control.
    `unbounded_const_no_subseq`: for the constant fields `φ_m ≡ m` and a test function of the
       order one with `∫F ≠ 0`, no subsequence of the lattice Schwinger distributions converges.

  Part 5.  The Euclidean fields of a limit, except the rotations and the variance.
    `exists_subseq_euclidean_limit`: for even sides with `a_lat m → 0`, `N_lat m · a_lat m → ∞`,
       any couplings, and continuous, covariant, local fields that read the cell with site
       functions bounded by `Bⁿ`: ONE subsequence, tempered limits `S n`, and the texts of
       `hSchwinger_zero`, `hSchwinger_tempered` (`C_OS = B · 2¹⁶ π⁴`, `q_OS = 8`),
       `hSchwinger_shift` (every vector of `ℝ⁴`), `hSchwinger_perm`, `hSchwinger_rp2`.
    `plaqCell_exists_euclidean_limit`: the cell field of the plaquettes of a compact simple
       group, every hypothesis discharged, `B = 1`.

  What is NOT in this module.  A bound of the site functions of any family that the structure
  admits; uniqueness of the limit; its invariance under the rotations; a positive variance.
  No term of the structure.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecLatticeVariance4D
import Aperanton.ClaySpecEuclideanModel4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped ENNReal

namespace Aperanton.ClaySpecCompactness4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D

noncomputable section

/-! ## Part 1. The pairing of a bounded kernel with `L¹` -/

section Pairing

variable {n : ℕ}

lemma integrable_mul_kernel (K : SpacetimeN n → ℝ) (hK : Measurable K) (C : ℝ)
    (hC : ∀ x, |K x| ≤ C) (g : Lp ℂ 1 (volume : Measure (SpacetimeN n))) :
    Integrable (fun x : SpacetimeN n ↦ g x * ((K x : ℝ) : ℂ)) volume := by
  have hg : Integrable (fun x : SpacetimeN n ↦ g x) volume := L1.integrable_coeFn g
  have hKm : AEStronglyMeasurable (fun x : SpacetimeN n ↦ ((K x : ℝ) : ℂ)) volume :=
    (Complex.measurable_ofReal.comp hK).aestronglyMeasurable
  have h := hg.bdd_mul (c := C) hKm (Filter.Eventually.of_forall fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hC x)
  have e : (fun x : SpacetimeN n ↦ g x * ((K x : ℝ) : ℂ)) =
      fun x ↦ ((K x : ℝ) : ℂ) * g x := by
    funext x
    ring
  rw [e]
  exact h

/-- The linear map `g ↦ ∫ g · K` on `L¹`. -/
def pairLin (K : SpacetimeN n → ℝ) (hK : Measurable K) (C : ℝ) (hC : ∀ x, |K x| ≤ C) :
    Lp ℂ 1 (volume : Measure (SpacetimeN n)) →ₗ[ℂ] ℂ where
  toFun g := ∫ x : SpacetimeN n, g x * ((K x : ℝ) : ℂ)
  map_add' g₁ g₂ := by
    rw [← integral_add (integrable_mul_kernel K hK C hC g₁) (integrable_mul_kernel K hK C hC g₂)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
    rw [hx, Pi.add_apply, add_mul]
  map_smul' c g := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c g] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **THE PAIRING** `g ↦ ∫ g · K`, a continuous linear functional on `L¹`. -/
def pairCLM (K : SpacetimeN n → ℝ) (hK : Measurable K) (C : ℝ) (hC : ∀ x, |K x| ≤ C) :
    StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN n))) :=
  (pairLin K hK C hC).mkContinuous C (fun g ↦ by
    show ‖∫ x : SpacetimeN n, g x * ((K x : ℝ) : ℂ)‖ ≤ C * ‖g‖
    rw [L1.norm_eq_integral_norm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((L1.integrable_coeFn g).norm.const_mul C)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

lemma pairCLM_apply (K : SpacetimeN n → ℝ) (hK : Measurable K) (C : ℝ) (hC : ∀ x, |K x| ≤ C)
    (g : Lp ℂ 1 (volume : Measure (SpacetimeN n))) :
    pairCLM K hK C hC g = ∫ x : SpacetimeN n, g x * ((K x : ℝ) : ℂ) := rfl

lemma norm_pairCLM_le (K : SpacetimeN n → ℝ) (hK : Measurable K) (C : ℝ)
    (hC : ∀ x, |K x| ≤ C) (hC0 : 0 ≤ C) : ‖pairCLM K hK C hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC0 _

end Pairing

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE LATTICE SCHWINGER DISTRIBUTION IS THE PAIRING** of the site function with the class of
the test function in `L¹`. -/
theorem latticeSchwinger_eq_pairCLM (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (C : ℝ)
    (hC : ∀ x : SpacetimeN n, |siteCorr s β N a φ n x| ≤ C)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β N a φ n F =
      pairCLM (siteCorr s β N a φ n) (measurable_siteCorr s β N a φ n) C hC
        (F.toLp 1 volume) := by
  rw [latticeSchwinger_apply_siteCorr, pairCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [F.coeFn_toLp 1 volume] with x hx
  rw [hx]

/-! ## Part 2. Compactness -/

/-- **LIMITS EXIST ALONG A SUBSEQUENCE.**  For a schedule and fields whose `n`-site functions are
bounded by `C n` at every rung, there are a strictly increasing `ν` and functionals `S n` such
that, for every order `n` and every Schwartz `F`, the lattice Schwinger distributions along `ν`
converge at `F` to `S n F`; and `‖S n F‖ ≤ C n ∫‖F‖`. -/
theorem exists_subseq_tendsto_latticeSchwinger
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ) (s : G → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (C : ℕ → ℝ)
    (hC : ∀ (n m : ℕ) (x : SpacetimeN n),
      |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤ C n) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ S : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] ℂ,
      (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
        Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) (φ_lat (ν k)) n F) atTop (𝓝 (S n F))) ∧
      (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
        ‖S n F‖ ≤ C n * ∫ x : SpacetimeN n, ‖F x‖) := by
  classical
  have hC0 : ∀ n : ℕ, 0 ≤ C n := fun n ↦ (abs_nonneg _).trans (hC n 0 0)
  have : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  -- the functionals of the rungs
  let Λ : ∀ n m : ℕ, StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN n))) := fun n m ↦
    pairCLM (siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n)
      (measurable_siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n) (C n) (hC n m)
  -- the balls of the weak duals
  let B : ∀ n : ℕ, Set (WeakDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN n)))) := fun n ↦
    WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN n)))) (C n)
  have hBc : ∀ n : ℕ, IsCompact (B n) := fun n ↦
    WeakDual.isCompact_closedBall
      (0 : StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN n)))) (C n)
  have : ∀ n : ℕ, CompactSpace (B n) := fun n ↦ isCompact_iff_compactSpace.mp (hBc n)
  have : ∀ n : ℕ, TopologicalSpace.MetrizableSpace (B n) := fun n ↦
    WeakDual.metrizable_of_isCompact ℂ _ (B n) (hBc n)
  have : ∀ n : ℕ, FirstCountableTopology (B n) := fun n ↦
    TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology
  have : FirstCountableTopology (∀ n : ℕ, B n) := inferInstance
  -- the sequence of the rungs in the product of the balls
  let x : ℕ → ∀ n : ℕ, B n := fun m n ↦
    ⟨StrongDual.toWeakDual (Λ n m), by
      show WeakDual.toStrongDual (StrongDual.toWeakDual (Λ n m)) ∈ Metric.closedBall 0 (C n)
      rw [mem_closedBall_zero_iff]
      exact norm_pairCLM_le _ _ _ _ (hC0 n)⟩
  obtain ⟨lim, ν, hν, hlim⟩ := CompactSpace.tendsto_subseq x
  refine ⟨ν, hν, fun n ↦ (WeakDual.toStrongDual (lim n).1).comp
    (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (SpacetimeN n))), fun n F ↦ ?_, fun n F ↦ ?_⟩
  · show Tendsto _ atTop (𝓝 ((lim n).1 (F.toLp 1 volume)))
    have h1 : Tendsto (fun k : ℕ ↦ x (ν k) n) atTop (𝓝 (lim n)) :=
      ((continuous_apply n).tendsto lim).comp hlim
    have h2 : Tendsto (fun k : ℕ ↦ ((x (ν k) n : B n) :
        WeakDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN n))))) atTop (𝓝 (lim n).1) :=
      (continuous_subtype_val.tendsto (lim n)).comp h1
    have h3 := ((WeakDual.eval_continuous (F.toLp 1 volume)).tendsto (lim n).1).comp h2
    refine h3.congr fun k ↦ ?_
    show Λ n (ν k) (F.toLp 1 volume) = _
    exact (latticeSchwinger_eq_pairCLM s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
      (φ_lat (ν k)) n (C n) (hC n (ν k)) F).symm
  · show ‖(lim n).1 (F.toLp 1 volume)‖ ≤ C n * ∫ x : SpacetimeN n, ‖F x‖
    have hmem : WeakDual.toStrongDual (lim n).1 ∈
        Metric.closedBall (0 : StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN n)))) (C n) :=
      (lim n).2
    rw [mem_closedBall_zero_iff] at hmem
    have hle := (WeakDual.toStrongDual (lim n).1).le_opNorm (F.toLp 1 volume)
    have hnorm : ‖F.toLp 1 volume‖ = ∫ x : SpacetimeN n, ‖F x‖ := SchwartzMap.norm_toLp_one
    rw [hnorm] at hle
    calc ‖(lim n).1 (F.toLp 1 volume)‖
        ≤ ‖WeakDual.toStrongDual (lim n).1‖ * ∫ x : SpacetimeN n, ‖F x‖ := hle
      _ ≤ C n * ∫ x : SpacetimeN n, ‖F x‖ :=
          mul_le_mul_of_nonneg_right hmem (integral_nonneg fun x ↦ norm_nonneg _)

/-! ## Part 3. Bounded fields -/

/-- **BOUNDED FIELDS HAVE LIMITS ALONG A SUBSEQUENCE** of any schedule. -/
theorem exists_subseq_tendsto_of_bounded_field
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (B : ℝ)
    (hB : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      |φ_lat m x U| ≤ B) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ S : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] ℂ,
      (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
        Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) (φ_lat (ν k)) n F) atTop (𝓝 (S n F))) ∧
      (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
        ‖S n F‖ ≤ B ^ n * ∫ x : SpacetimeN n, ‖F x‖) :=
  exists_subseq_tendsto_latticeSchwinger N_lat a_lat β_lat s φ_lat (fun n ↦ B ^ n)
    (fun n m x ↦ Aperanton.RungSchwingerLimit.abs_siteCorr_le_pow hs (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
      (hB m) n x)

/-! ## Part 4. The control -/

/-- **THE BOUND IS NOT REMOVABLE**: for the constant fields `φ_m ≡ m` and a test function of the
order one with `∫F ≠ 0`, no subsequence of the lattice Schwinger distributions converges. -/
theorem unbounded_const_no_subseq {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (F : SchwartzMap (SpacetimeN 1) ℂ) (hF : (∫ x : SpacetimeN 1, F x) ≠ 0) :
    ¬ ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ S : ℂ,
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k))
        (fun (_ : Site4D (cube4 (N_lat (ν k)))) (_ : Link4D (cube4 (N_lat (ν k))) → G) ↦
          ((ν k : ℕ) : ℝ)) 1 F) atTop (𝓝 S) := by
  rintro ⟨ν, hν, S, hS⟩
  have hfun : (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
      (a_lat (ν k))
      (fun (_ : Site4D (cube4 (N_lat (ν k)))) (_ : Link4D (cube4 (N_lat (ν k))) → G) ↦
        ((ν k : ℕ) : ℝ)) 1 F) =
      fun k : ℕ ↦ (((ν k : ℕ) : ℝ) : ℂ) ^ 1 * ∫ x : SpacetimeN 1, F x :=
    funext fun k ↦ latticeSchwinger_eq_of_const s hs (β_lat (ν k)) (cube4 (N_lat (ν k)))
      (a_lat (ν k)) _ ((ν k : ℕ) : ℝ) (fun _ _ ↦ rfl) 1 F
  rw [hfun] at hS
  have hnorm : Tendsto (fun k : ℕ ↦ ‖(((ν k : ℕ) : ℝ) : ℂ) ^ 1 * ∫ x : SpacetimeN 1, F x‖)
      atTop (𝓝 ‖S‖) := (continuous_norm.tendsto S).comp hS
  have hI : 0 < ‖∫ x : SpacetimeN 1, F x‖ := norm_pos_iff.mpr hF
  have htop : Tendsto (fun k : ℕ ↦ ‖(((ν k : ℕ) : ℝ) : ℂ) ^ 1 * ∫ x : SpacetimeN 1, F x‖)
      atTop atTop := by
    have h1 : Tendsto (fun k : ℕ ↦ ((ν k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hν.tendsto_atTop
    have h2 := h1.atTop_mul_const hI
    refine h2.congr fun k ↦ ?_
    rw [pow_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact not_tendsto_nhds_of_tendsto_atTop htop _ hnorm


/-! ## Part 5. The Euclidean fields of a limit, except the rotations and the variance -/

/-- The bound of a lattice Schwinger distribution by a bound of its site function. -/
lemma norm_latticeSchwinger_le_of_bound (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) {C : ℝ}
    (hC : ∀ x : SpacetimeN n, |siteCorr s β N a φ n x| ≤ C)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    ‖latticeSchwinger s β N a φ n F‖ ≤ C * ∫ x : SpacetimeN n, ‖F x‖ := by
  have h := Aperanton.ClaySpecFrozenFields4D.norm_latticeSchwinger_sub_const_le s β N a φ n
    (C := 0) (ε := C) (fun x ↦ by rw [sub_zero]; exact hC x) F
  rw [Complex.ofReal_zero, zero_mul, sub_zero] at h
  exact h

/-- The `L¹` norm of a Schwartz function on `(ℝ^4)^n` by its Schwartz norm of the order
`8 (n + 1)`. -/
lemma integral_norm_le_schwartzNorm8 (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    ∫ x : SpacetimeN n, ‖F x‖ ≤
      2 ^ (8 * (n + 1)) * schwartzNorm8 n F * (Real.pi ^ 4) ^ n := by
  have hg : Integrable (fun x : SpacetimeN n ↦
      2 ^ (8 * (n + 1)) * schwartzNorm8 n F * majorant n x) volume :=
    (integrable_majorant n).const_mul _
  have h := integral_mono (F.integrable (μ := volume)).norm hg (fun x ↦ norm_le_majorant n F x)
  rw [integral_const_mul, integral_majorant] at h
  exact h

/-- The bound of the field `hSchwinger_tempered` from a bound by the `L¹` norm with the constant
`Bⁿ`, at an order `n ≥ 1`. -/
lemma tempered_of_L1_bound {B : ℝ} (hB : 1 ≤ B) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (F : SchwartzMap (SpacetimeN n) ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ B ^ n * ∫ x : SpacetimeN n, ‖F x‖) :
    ‖z‖ ≤ (B * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
      (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F := by
  have hN : 0 ≤ schwartzNorm8 n F := schwartzNorm8_nonneg n F
  have hB0 : 0 ≤ B ^ n := pow_nonneg (le_trans zero_le_one hB) n
  have hzp : 0 < δ ^ (-(4 * (n : ℤ) + 3)) := zpow_pos hδ _
  have hfac : (1 : ℝ) ≤ (Nat.factorial n : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast Nat.factorial_pos n)
  have hlast : (1 : ℝ) ≤ 1 + δ ^ (-(4 * (n : ℤ) + 3)) := by linarith
  have hpow : (2 : ℝ) ^ (8 * (n + 1)) ≤ (2 ^ 16) ^ n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpi4 : (0 : ℝ) ≤ (Real.pi ^ 4) ^ n := by positivity
  have hI := integral_norm_le_schwartzNorm8 n F
  have hK : B ^ n * (2 ^ (8 * (n + 1)) * (Real.pi ^ 4) ^ n) ≤
      (B * (2 ^ 16 * Real.pi ^ 4)) ^ n := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hpi4) hB0
  have hKpos : 0 ≤ (B * (2 ^ 16 * Real.pi ^ 4)) ^ n := by
    have hb : 0 ≤ B := le_trans zero_le_one hB
    positivity
  have h1 : (B * (2 ^ 16 * Real.pi ^ 4)) ^ n ≤
      (B * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 :=
    le_mul_of_one_le_right hKpos hfac
  have h2 : (B * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 ≤
      (B * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(4 * (n : ℤ) + 3))) :=
    le_mul_of_one_le_right (le_trans hKpos h1) hlast
  calc ‖z‖ ≤ B ^ n * ∫ x : SpacetimeN n, ‖F x‖ := hz
    _ ≤ B ^ n * (2 ^ (8 * (n + 1)) * schwartzNorm8 n F * (Real.pi ^ 4) ^ n) :=
        mul_le_mul_of_nonneg_left hI hB0
    _ = B ^ n * (2 ^ (8 * (n + 1)) * (Real.pi ^ 4) ^ n) * schwartzNorm8 n F := by ring
    _ ≤ (B * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
          (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F :=
        mul_le_mul_of_nonneg_right (hK.trans (h1.trans h2)) hN

/-- **THE EUCLIDEAN FIELDS OF A LIMIT, EXCEPT THE ROTATIONS AND THE VARIANCE.**  For a schedule of
even sides with `a_lat m → 0` and `N_lat m · a_lat m → ∞`, at any couplings, and continuous,
translation-covariant, local fields that read the cell and whose `n`-site functions are bounded
by `Bⁿ` at every rung: there are a strictly increasing `ν` and tempered distributions `S n` such
that the lattice Schwinger distributions along `ν` converge to them at every Schwartz test
function, and the `S n` carry the texts of the fields `hSchwinger_zero`, `hSchwinger_tempered`
(with `C_OS = B · 2¹⁶ π⁴`, `q_OS = 8`), `hSchwinger_shift`, `hSchwinger_perm` and
`hSchwinger_rp2`. -/
theorem exists_subseq_euclidean_limit
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ)
    (hr : Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) atTop (𝓝 0))
    (hloc : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U V : Link4D (cube4 (N_lat m)) → G),
      (∀ e : Link4D (cube4 (N_lat m)),
        SiteNear4D (cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
      φ_lat m x U = φ_lat m x V)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (hcell : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (Aperanton.ClaySpecCellReflection4D.cellRefl0 x) U =
        φ_lat m x (Aperanton.ContinuumRungBridge4D.reflLinkConfig0 U))
    (B : ℝ) (hB : 1 ≤ B)
    (hC : ∀ (n m : ℕ) (x : SpacetimeN n),
      |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤ B ^ n) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ S : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] ℂ,
      (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
        Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) (φ_lat (ν k)) n F) atTop (𝓝 (S n F))) ∧
      (∀ F : SchwartzMap (SpacetimeN 0) ℂ, S 0 F = F 0) ∧
      (∀ (n : ℕ) (δ : ℝ), 0 < δ → ∀ F : SchwartzMap (SpacetimeN n) ℂ,
        ‖S n F‖ ≤ (B * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
          (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F) ∧
      (∀ (n : ℕ) (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
        S n (schwartzShiftN n c F) = S n F) ∧
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ),
        S n (schwartzPermN n σ F) = S n F) ∧
      (∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
        (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
        (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
        0 ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re) := by
  obtain ⟨ν, hν, S, hconv, hbound⟩ :=
    exists_subseq_tendsto_latticeSchwinger N_lat a_lat β_lat s φ_lat (fun n ↦ B ^ n) hC
  have hzero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, S 0 F = F 0 := by
    intro F
    have hconst : (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_lat (ν k)) 0 F) = fun _ ↦ F 0 :=
      funext fun k ↦ Aperanton.RungSchwingerLimit.latticeSchwinger_zero_apply hs (β_lat (ν k))
        (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) F
    have h := hconv 0 F
    rw [hconst] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  refine ⟨ν, hν, S, hconv, hzero, ?_, ?_, ?_, ?_⟩
  · -- the tempered bound
    intro n δ hδ F
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hN : 0 ≤ schwartzNorm8 0 F := schwartzNorm8_nonneg 0 F
      have hzp : 0 < δ ^ (-(4 * ((0 : ℕ) : ℤ) + 3)) := zpow_pos hδ _
      have hval : ‖S 0 F‖ ≤ schwartzNorm8 0 F := by
        rw [hzero F]
        have h := SchwartzMap.le_seminorm ℂ 0 0 F 0
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        exact h.trans (seminorm00_le_schwartzNorm8 0 F)
      have hcoef : (1 : ℝ) ≤ (B * (2 ^ 16 * Real.pi ^ 4)) ^ 0 * (Nat.factorial 0 : ℝ) ^ 2 *
          (1 + δ ^ (-(4 * ((0 : ℕ) : ℤ) + 3))) := by
        rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, one_mul]
        linarith
      exact hval.trans (le_mul_of_one_le_left hN hcoef)
    · exact tempered_of_L1_bound hB hpos hδ F (hbound n F)
  · -- the translations
    intro n c F
    have hex : ∀ k : ℕ, ∃ c' : Spacetime4, (∀ μ : Fin 4, |c μ - c' μ| ≤ |a_lat (ν k)|) ∧
        ∀ H : SchwartzMap (SpacetimeN n) ℂ,
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            (schwartzShiftN n c' H) =
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            H :=
      fun k ↦ Aperanton.RungSchwingerLimit.exists_near_shift_invariant s (β_lat (ν k))
        (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) (hcov (ν k)) n c
    choose c' hc' hinv using hex
    have hdiff : ∀ k : ℕ,
        ‖latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            (schwartzShiftN n c F) -
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n
            F‖ ≤
        B ^ n * ∫ x : SpacetimeN n, ‖F (x - fun _ : Fin n ↦ c - c' k) - F x‖ := by
      intro k
      have e1 : latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (φ_lat (ν k)) n (schwartzShiftN n c F) -
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (φ_lat (ν k)) n F =
          latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k))
            (φ_lat (ν k)) n (schwartzShiftN n c F - schwartzShiftN n (c' k) F) := by
        rw [map_sub, hinv k F]
      rw [e1]
      refine (norm_latticeSchwinger_le_of_bound s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_lat (ν k)) n (hC n (ν k)) _).trans (le_of_eq ?_)
      congr 1
      have h := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
        (fun y : SpacetimeN n ↦ ‖F (y - fun _ : Fin n ↦ c - c' k) - F y‖)
        (fun _ : Fin n ↦ c' k)
      refine Eq.trans ?_ h
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      show ‖F (x - fun _ : Fin n ↦ c) - F (x - fun _ : Fin n ↦ c' k)‖ =
        ‖F (x - (fun _ : Fin n ↦ c' k) - fun _ : Fin n ↦ c - c' k) -
          F (x - fun _ : Fin n ↦ c' k)‖
      have e2 : x - (fun _ : Fin n ↦ c' k) - (fun _ : Fin n ↦ c - c' k) =
          x - fun _ : Fin n ↦ c := by
        funext i μ
        simp only [Pi.sub_apply]
        ring
      rw [e2]
    have hspacing : Tendsto (fun k : ℕ ↦ |a_lat (ν k)|) atTop (𝓝 0) := by
      have h2 := (ha_zero.comp hν.tendsto_atTop).abs
      rw [abs_zero] at h2
      exact h2
    have hδ : Tendsto (fun k : ℕ ↦ (fun _ : Fin n ↦ c - c' k : SpacetimeN n)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro μ
      show Tendsto (fun k : ℕ ↦ c μ - c' k μ) atTop (𝓝 0)
      refine squeeze_zero_norm (fun k ↦ ?_) hspacing
      rw [Real.norm_eq_abs]
      exact hc' k μ
    have hL1 : Tendsto (fun k : ℕ ↦
        ∫ x : SpacetimeN n, ‖F (x - fun _ : Fin n ↦ c - c' k) - F x‖) atTop (𝓝 0) :=
      (Aperanton.RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub n F).comp hδ
    have hlim : Tendsto (fun k : ℕ ↦
        B ^ n * ∫ x : SpacetimeN n, ‖F (x - fun _ : Fin n ↦ c - c' k) - F x‖) atTop (𝓝 0) := by
      have h := hL1.const_mul (B ^ n)
      rw [mul_zero] at h
      exact h
    have hlim0 := squeeze_zero_norm hdiff hlim
    have hlim1 := (hconv n (schwartzShiftN n c F)).sub (hconv n F)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)
  · -- the permutations of the points
    intro n σ F
    refine tendsto_nhds_unique (hconv n (schwartzPermN n σ F)) ((hconv n F).congr fun k ↦ ?_)
    exact (Aperanton.RungSchwingerLimit.latticeSchwinger_perm s (β_lat (ν k))
      (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) n σ F).symm
  · -- the reflection positivity of the two-point distribution
    intro R hR t₀ ht₀ f hf_bdd hf_pos
    exact Aperanton.ClaySpecCellReflection4D.rp2_of_lattice_origin
      (fun k ↦ N_lat (ν k)) (fun k ↦ Nat.pos_of_ne_zero (NeZero.ne (N_lat (ν k))))
      (fun k ↦ hN_even (ν k)) (fun k ↦ a_lat (ν k)) (fun k ↦ ha_pos (ν k))
      (hIR.comp hν.tendsto_atTop) (fun k ↦ β_lat (ν k)) hs hs_conj hs_inv
      (fun k ↦ φ_lat (ν k)) (fun k ↦ r_loc (ν k)) (hr.comp hν.tendsto_atTop)
      (fun k ↦ hloc (ν k)) (fun k ↦ hcont (ν k)) (fun k ↦ hcell (ν k))
      R hR t₀ ht₀ f hf_bdd hf_pos _ (hconv 2 _)

/-- **THE CELL FIELD HAS SUCH LIMITS**, on every schedule of even sides with `a_lat m → 0` and
`N_lat m · a_lat m → ∞`, at any couplings: every hypothesis of
`exists_subseq_euclidean_limit` is discharged, with `B = 1`. -/
theorem plaqCell_exists_euclidean_limit
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ S : ∀ n : ℕ, SchwartzMap (SpacetimeN n) ℂ →L[ℂ] ℂ,
      (∀ (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ),
        Tendsto (fun k : ℕ ↦ latticeSchwinger L.carrier.wilsonPlaq (β_lat (ν k))
          (cube4 (N_lat (ν k))) (a_lat (ν k))
          (fun x U ↦ Aperanton.ClaySpecCellReflection4D.plaqCellField L.carrier.wilsonPlaq x U)
          n F) atTop (𝓝 (S n F))) ∧
      (∀ F : SchwartzMap (SpacetimeN 0) ℂ, S 0 F = F 0) ∧
      (∀ (n : ℕ) (δ : ℝ), 0 < δ → ∀ F : SchwartzMap (SpacetimeN n) ℂ,
        ‖S n F‖ ≤ (1 * (2 ^ 16 * Real.pi ^ 4)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
          (1 + δ ^ (-(4 * (n : ℤ) + 3))) * schwartzNorm8 n F) ∧
      (∀ (n : ℕ) (c : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
        S n (schwartzShiftN n c F) = S n F) ∧
      (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : SchwartzMap (SpacetimeN n) ℂ),
        S n (schwartzPermN n σ F) = S n F) ∧
      (∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
        (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
        (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
        0 ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re) := by
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have habs : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 :=
    abs_wilsonPlaq_le L.carrier
  have hs1 : 0 < L.carrier.wilsonPlaq 1 := wilsonPlaq_one_pos L.carrier
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  exact exists_subseq_euclidean_limit N_lat hN_even a_lat ha_pos ha_zero hIR β_lat hs
    L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
    (fun m x U ↦ Aperanton.ClaySpecCellReflection4D.plaqCellField L.carrier.wilsonPlaq x U)
    (fun _ ↦ 1) hr
    (fun m x U V h ↦ Aperanton.ClaySpecCellReflection4D.plaqCellField_local _ x U V h)
    (fun m x ↦ Aperanton.ClaySpecCellReflection4D.continuous_plaqCellField hs x)
    (fun m x v U ↦ Aperanton.ClaySpecCellReflection4D.plaqCellField_shift _ x v U)
    (fun m x U ↦ Aperanton.ClaySpecCellReflection4D.plaqCellField_cellRefl0 _
      L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv x U)
    1 le_rfl
    (fun n m x ↦ Aperanton.RungSchwingerLimit.abs_siteCorr_le_pow hs (β_lat m)
      (cube4 (N_lat m)) (a_lat m) _
      (fun y U ↦ Aperanton.ClaySpecLatticeVariance4D.abs_plaqCellField_le_one habs hs1 y U)
      n x)

end Lattice

end

end Aperanton.ClaySpecCompactness4D

#print axioms Aperanton.ClaySpecCompactness4D.norm_pairCLM_le
#print axioms Aperanton.ClaySpecCompactness4D.latticeSchwinger_eq_pairCLM
#print axioms Aperanton.ClaySpecCompactness4D.exists_subseq_tendsto_latticeSchwinger
#print axioms Aperanton.ClaySpecCompactness4D.exists_subseq_tendsto_of_bounded_field
#print axioms Aperanton.ClaySpecCompactness4D.unbounded_const_no_subseq
#print axioms Aperanton.ClaySpecCompactness4D.exists_subseq_euclidean_limit
#print axioms Aperanton.ClaySpecCompactness4D.plaqCell_exists_euclidean_limit
