/-
  Aperanton/ClaySpecSmearedField4D.lean -- EVERY ORDER: THE SMEARED FIELDS OF THE LATTICE, THEIR
  REFLECTION AND THEIR POSITIVITY, IN THE FLOOR CONVENTION OF THE LATTICE SCHWINGER
  DISTRIBUTIONS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 14
  (staked before this module, commit 9b7ce9ef5c).

  For a site field `φ` on a torus and a real-valued one-point test function `f`, the smeared
  field is the function of the configuration `smeared φ f U = Σ_σ c_f(σ) · φ σ U`, with
  `c_f(σ)` the integral of `f` over the cell of `σ` (`ClaySpecCellReflection4D.cellCoeff`).

  Part 1.  The cell formula at every order.
    `latticeSchwinger_prod`: at a product test function `∏_k f_k(x_k)` the lattice Schwinger
       distribution of the order `n` is `Σ_σ (∏_k c_{f_k}(σ_k)) ⟨∏_k φ_{σ_k}⟩`, the sum over the
       `n`-tuples of sites.
    `latticeSchwinger_prod_eq_expect`: for real-valued `f_k` and a continuous field it is the
       expectation `⟨∏_k smeared φ (f_k)⟩`.

  Part 2.  The reflection.
    `cellCoeff_timeRefl`: `c_{f∘θ}(σ) = c_f(ρ σ)` for `a > 0`.
    `smeared_timeRefl`: for a field that reads the cell,
       `smeared φ (f∘θ) U = smeared φ f (θ U)`.
    `latticeSchwinger_prod_timeRefl`: for a continuous field that reads the cell and real-valued
       `f_k`, the lattice Schwinger distribution at `∏_k (f_k∘θ)(x_k)` equals the one at
       `∏_k f_k(x_k)`: every order is invariant under the time reflection.

  Part 3.  The positivity.
    `smeared_os_positive`: on a torus with `N 0 = 2 n`, for a continuous local field that reads
       the cell, real-valued `f_1, …, f_K` supported in `t₀ ≤ v₀`, `|v| ≤ R` with `r a ≤ t₀` and
       `R + r a < n a`, and ANY continuous `P : ℝ^K → ℝ`:
       `0 ≤ ⟨P(smeared (f_k∘θ)) · P(smeared (f_k))⟩`, at every coupling of either sign.

  What is NOT in this module.  A limit; a Hilbert space; the rotations; the gap.  No term of the
  structure.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecCompactness4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecSmearedField4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D

noncomputable section

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. The cell formula at every order -/

/-- **THE CELL FORMULA AT EVERY ORDER.**  At a product test function the lattice Schwinger
distribution is the sum, over the `n`-tuples of sites, of the products of the cell integrals of
the factors against the expectation of the product of the field at the sites. -/
theorem latticeSchwinger_prod (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (R : ℝ) (hR : 0 < R)
    (f : Fin n → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin n, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    latticeSchwinger s β N a φ n (schwartzProdOfCpt n R f hR hf) =
      ∑ σ : Fin n → Site4D N, (∏ k : Fin n, cellCoeff N a (f k) (σ k)) *
        ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin n, φ (σ k) U) : ℝ) : ℂ) := by
  rw [latticeSchwinger_apply_siteCorr]
  have hpt : ∀ x : SpacetimeN n,
      schwartzProdOfCpt n R f hR hf x * ((siteCorr s β N a φ n x : ℝ) : ℂ) =
      ∑ σ : Fin n → Site4D N, (∏ k : Fin n, (f k (x k) * cellInd N a (σ k) (x k))) *
        ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin n, φ (σ k) U) : ℝ) : ℂ) := by
    intro x
    rw [Finset.sum_eq_single (fun k : Fin n ↦ cellSite N a (x k))]
    · rw [schwartzProdOfCpt_apply]
      have h1 : ∏ k : Fin n, (f k (x k) * cellInd N a (cellSite N a (x k)) (x k)) =
          ∏ k : Fin n, f k (x k) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [cellInd_of_eq rfl, mul_one]
      rw [h1]
      rfl
    · intro σ _ hσ
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hσ
      rw [Finset.prod_eq_zero (Finset.mem_univ k)
        (by rw [cellInd_of_ne (Ne.symm hk), mul_zero]), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hint : ∀ σ : Fin n → Site4D N, Integrable (fun x : SpacetimeN n ↦
      (∏ k : Fin n, (f k (x k) * cellInd N a (σ k) (x k))) *
        ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin n, φ (σ k) U) : ℝ) : ℂ)) volume := by
    intro σ
    have h := Integrable.fintype_prod (ι := Fin n) (E := Spacetime4) (𝕜 := ℂ)
      (f := fun (k : Fin n) (v : Spacetime4) ↦ f k v * cellInd N a (σ k) v)
      (μ := fun _ ↦ (volume : Measure Spacetime4))
      (fun k ↦ integrable_mul_cellInd N a (f k) (σ k))
    have h' : Integrable (fun x : SpacetimeN n ↦
        ∏ k : Fin n, (f k (x k) * cellInd N a (σ k) (x k)))
        (Measure.pi fun _ : Fin n ↦ (volume : Measure Spacetime4)) := h
    exact h'.mul_const _
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_finsetSum _ fun σ _ ↦ hint σ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [integral_mul_const]
  congr 1
  exact integral_fintype_prod_volume_eq_prod
    (fun (k : Fin n) (v : Spacetime4) ↦ f k v * cellInd N a (σ k) v)

/-- The real part of the cell integral. -/
def cellCoeffR (N : Fin 4 → ℕ) (a : ℝ) (f : SchwartzMap Spacetime4 ℂ) (σ : Site4D N) : ℝ :=
  (cellCoeff N a f σ).re

lemma cellInd_im (N : Fin 4 → ℕ) (a : ℝ) (σ : Site4D N) (v : Spacetime4) :
    (cellInd N a σ v).im = 0 := by
  by_cases h : cellSite N a v = σ
  · rw [cellInd_of_eq h, Complex.one_im]
  · rw [cellInd_of_ne h, Complex.zero_im]

/-- The cell integral of a real-valued test function is real. -/
lemma cellCoeff_ofReal {N : Fin 4 → ℕ} {a : ℝ} {f : SchwartzMap Spacetime4 ℂ}
    (hreal : ∀ v : Spacetime4, (f v).im = 0) (σ : Site4D N) :
    cellCoeff N a f σ = ((cellCoeffR N a f σ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    rfl
  · rw [Complex.ofReal_im]
    unfold cellCoeff
    have h := Complex.imCLM.integral_comp_comm (integrable_mul_cellInd N a f σ)
    have h0 : (fun v : Spacetime4 ↦ Complex.imCLM (f v * cellInd N a σ v)) = fun _ ↦ 0 := by
      funext v
      show (f v * cellInd N a σ v).im = 0
      rw [Complex.mul_im, hreal v, cellInd_im, mul_zero, zero_mul, add_zero]
    rw [h0, integral_zero] at h
    exact h.symm

/-- **THE SMEARED FIELD** of a site field at a one-point test function. -/
def smeared (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (f : SchwartzMap Spacetime4 ℂ)
    (U : Link4D N → G) : ℝ :=
  ∑ σ : Site4D N, cellCoeffR N a f σ * φ σ U

lemma continuous_smeared (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (f : SchwartzMap Spacetime4 ℂ) : Continuous (smeared N a φ f) :=
  continuous_finsetSum _ fun σ _ ↦ continuous_const.mul (hcont σ)

/-- **THE LATTICE SCHWINGER DISTRIBUTION AT A PRODUCT TEST FUNCTION IS THE EXPECTATION OF THE
PRODUCT OF THE SMEARED FIELDS**, for real-valued factors and a continuous field. -/
theorem latticeSchwinger_prod_eq_expect {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (n : ℕ) (R : ℝ) (hR : 0 < R) (f : Fin n → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin n, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hreal : ∀ (k : Fin n) (v : Spacetime4), (f k v).im = 0) :
    latticeSchwinger s β N a φ n (schwartzProdOfCpt n R f hR hf) =
      ((ymExpect4D G s β N (fun U ↦ ∏ k : Fin n, smeared N a φ (f k) U) : ℝ) : ℂ) := by
  classical
  rw [latticeSchwinger_prod]
  have hexp : (fun U : Link4D N → G ↦ ∏ k : Fin n, smeared N a φ (f k) U) =
      fun U ↦ ∑ σ : Fin n → Site4D N,
        (∏ k : Fin n, cellCoeffR N a (f k) (σ k)) * ∏ k : Fin n, φ (σ k) U := by
    funext U
    unfold smeared
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  have hsum : ymExpect4D G s β N (fun U ↦ ∑ σ : Fin n → Site4D N,
        (∏ k : Fin n, cellCoeffR N a (f k) (σ k)) * ∏ k : Fin n, φ (σ k) U) =
      ∑ σ : Fin n → Site4D N, ymExpect4D G s β N (fun U ↦
        (∏ k : Fin n, cellCoeffR N a (f k) (σ k)) * ∏ k : Fin n, φ (σ k) U) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs β Finset.univ _ fun σ _ ↦
      continuous_const.mul (continuous_finsetProd _ fun k _ ↦ hcont (σ k))
  rw [hexp, hsum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N, Complex.ofReal_mul,
    Complex.ofReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ cellCoeff_ofReal (hreal k) (σ k)

/-! ## Part 2. The reflection -/

/-- The reflected test function `f ∘ θ`. -/
def reflFn (f : SchwartzMap Spacetime4 ℂ) : SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ timeReflEquiv4 f

lemma reflFn_apply (f : SchwartzMap Spacetime4 ℂ) (v : Spacetime4) :
    reflFn f v = f (timeReflEquiv4 v) := rfl

lemma reflFn_bdd {f : SchwartzMap Spacetime4 ℂ} {R : ℝ}
    (hf : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ∀ v : Spacetime4, reflFn f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
  intro v hv
  have hnorm : euclidNormSq4 (timeReflEquiv4 v) = euclidNormSq4 v := by
    rw [euclidNormSq4_eq, euclidNormSq4_eq]
    simp [timeRefl_apply]
  rw [← hnorm]
  exact hf _ hv

/-- **THE CELL INTEGRALS OF THE REFLECTED TEST FUNCTION** are the cell integrals at the reflected
cells. -/
theorem cellCoeff_timeRefl {N : Fin 4 → ℕ} {a : ℝ} (ha : 0 < a)
    (f : SchwartzMap Spacetime4 ℂ) (σ : Site4D N) :
    cellCoeff N a (reflFn f) σ = cellCoeff N a f (cellRefl0 σ) := by
  unfold cellCoeff
  have h1 : ∫ v : Spacetime4, reflFn f v * cellInd N a σ v =
      ∫ v : Spacetime4, f v * cellInd N a σ (timeReflEquiv4 v) := by
    rw [← integral_timeRefl (fun v ↦ f v * cellInd N a σ (timeReflEquiv4 v))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    show reflFn f v * cellInd N a σ v =
      f (timeReflEquiv4 v) * cellInd N a σ (timeReflEquiv4 (timeReflEquiv4 v))
    rw [timeRefl_timeRefl, reflFn_apply]
  rw [h1]
  refine integral_congr_ae ?_
  filter_upwards [ae_not_lattice_time a] with v hv
  rw [cellInd_timeRefl ha σ hv]

lemma cellCoeffR_timeRefl {N : Fin 4 → ℕ} {a : ℝ} (ha : 0 < a)
    (f : SchwartzMap Spacetime4 ℂ) (σ : Site4D N) :
    cellCoeffR N a (reflFn f) σ = cellCoeffR N a f (cellRefl0 σ) := by
  unfold cellCoeffR
  rw [cellCoeff_timeRefl ha]

/-- **THE SMEARED FIELD OF THE REFLECTED TEST FUNCTION IS THE SMEARED FIELD AT THE REFLECTED
CONFIGURATION**, for a field that reads the cell. -/
theorem smeared_timeRefl {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (f : SchwartzMap Spacetime4 ℂ) (U : Link4D N → G) :
    smeared N a φ (reflFn f) U = smeared N a φ f (reflLinkConfig0 U) := by
  unfold smeared
  rw [← Equiv.sum_comp cellRefl0Equiv]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  show cellCoeffR N a (reflFn f) (cellRefl0 σ) * φ (cellRefl0 σ) U =
    cellCoeffR N a f σ * φ σ (reflLinkConfig0 U)
  rw [cellCoeffR_timeRefl ha, cellRefl0_involutive, hcell]

/-- **EVERY ORDER IS INVARIANT UNDER THE TIME REFLECTION**, on the product test functions with
real-valued factors, for a continuous field that reads the cell. -/
theorem latticeSchwinger_prod_timeRefl {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (n : ℕ) (R : ℝ) (hR : 0 < R) (f : Fin n → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin n, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hreal : ∀ (k : Fin n) (v : Spacetime4), (f k v).im = 0) :
    latticeSchwinger s β N a φ n
        (schwartzProdOfCpt n R (fun k ↦ reflFn (f k)) hR (fun k ↦ reflFn_bdd (hf k))) =
      latticeSchwinger s β N a φ n (schwartzProdOfCpt n R f hR hf) := by
  rw [latticeSchwinger_prod_eq_expect hs β N a φ hcont n R hR (fun k ↦ reflFn (f k))
      (fun k ↦ reflFn_bdd (hf k)) (fun k v ↦ hreal k _),
    latticeSchwinger_prod_eq_expect hs β N a φ hcont n R hR f hf hreal]
  congr 1
  have hfun : (fun U : Link4D N → G ↦ ∏ k : Fin n, smeared N a φ (reflFn (f k)) U) =
      fun U ↦ (fun V : Link4D N → G ↦ ∏ k : Fin n, smeared N a φ (f k) V)
        (reflLinkConfig0 U) := by
    funext U
    exact Finset.prod_congr rfl fun k _ ↦ smeared_timeRefl ha φ hcell (f k) U
  rw [hfun]
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
    (fun V : Link4D N → G ↦ ∏ k : Fin n, smeared N a φ (f k) V)

/-! ## Part 3. The positivity -/

/-- The smeared field of a test function supported in `t₀ ≤ v₀`, `|v| ≤ R` does not read the
negative half of the torus, when `r a ≤ t₀` and `R + r a < n a`. -/
lemma smeared_congr_of_posHalf {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    {a : ℝ} (ha : 0 < a) (φ : Site4D N → (Link4D N → G) → ℝ) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    {f : SchwartzMap Spacetime4 ℂ} {R t₀ : ℝ} (hR : 0 < R)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    (U V : Link4D N → G) (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    smeared N a φ f U = smeared N a φ f V := by
  unfold smeared
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hc : cellCoeffR N a f σ = 0
  · rw [hc, zero_mul, zero_mul]
  · have hne : cellCoeff N a f σ ≠ 0 := by
      intro h0
      apply hc
      unfold cellCoeffR
      rw [h0, Complex.zero_re]
    obtain ⟨k, hk_low, hk_high, hk⟩ :=
      cellCoeff_ne_zero_time ha hf_bdd hR hf_pos hlow hhigh hne
    rw [hloc σ U V fun e he ↦ hUV e (not_isNegHalfLink_of_near hN0 hk_low hk_high hk he)]

/-- **THE POSITIVITY OF EVERY ORDER.**  On a torus with `N 0 = 2 n`, for a continuous local field
that reads the cell, real test functions `f_1, …, f_K` supported in `t₀ ≤ v₀`, `|v| ≤ R` with
`r a ≤ t₀` and `R + r a < n a`, and any continuous `P`: the expectation of
`P(smeared (f_k ∘ θ)) · P(smeared (f_k))` is non-negative, at every coupling of either sign. -/
theorem smeared_os_positive {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    {K : ℕ} (f : Fin K → SchwartzMap Spacetime4 ℂ) {R t₀ : ℝ} (hR : 0 < R)
    (hf_bdd : ∀ (k : Fin K) (v : Spacetime4), f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ (k : Fin K) (v : Spacetime4), f k v ≠ 0 → t₀ ≤ v 0)
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    (P : (Fin K → ℝ) → ℝ) (hP : Continuous P) :
    0 ≤ ymExpect4D G s β N (fun U ↦
      P (fun k ↦ smeared N a φ (reflFn (f k)) U) * P (fun k ↦ smeared N a φ (f k) U)) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h0 : N 0 = 0 := by rw [hN0, h]
      exact (NeZero.ne (N 0)) h0
    · exact h
  have hF_cont : Continuous (fun U : Link4D N → G ↦ P (fun k ↦ smeared N a φ (f k) U)) :=
    hP.comp (continuous_pi fun k ↦ continuous_smeared N a φ hcont (f k))
  have hF_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      P (fun k ↦ smeared N a φ (f k) U) = P (fun k ↦ smeared N a φ (f k) V) := by
    intro U V hUV
    congr 1
    funext k
    exact smeared_congr_of_posHalf hN0 ha φ r hloc hR (hf_bdd k) (hf_pos k) hlow hhigh U V hUV
  have hpos := ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hF_cont hF_supp
  have hfun : (fun U : Link4D N → G ↦
      P (fun k ↦ smeared N a φ (reflFn (f k)) U) * P (fun k ↦ smeared N a φ (f k) U)) =
      fun U ↦ P (fun k ↦ smeared N a φ (f k) (reflLinkConfig0 U)) *
        P (fun k ↦ smeared N a φ (f k) U) := by
    funext U
    congr 2
    funext k
    exact smeared_timeRefl ha φ hcell (f k) U
  rw [hfun]
  exact hpos

end Lattice

end

end Aperanton.ClaySpecSmearedField4D

#print axioms Aperanton.ClaySpecSmearedField4D.latticeSchwinger_prod
#print axioms Aperanton.ClaySpecSmearedField4D.latticeSchwinger_prod_eq_expect
#print axioms Aperanton.ClaySpecSmearedField4D.cellCoeff_timeRefl
#print axioms Aperanton.ClaySpecSmearedField4D.smeared_timeRefl
#print axioms Aperanton.ClaySpecSmearedField4D.latticeSchwinger_prod_timeRefl
#print axioms Aperanton.ClaySpecSmearedField4D.smeared_os_positive
