/-
  Aperanton/CubeBumpLayerForm4D.lean -- THE CELL COEFFICIENTS OF THE CUBE BUMP ARE A PRODUCT OVER
  THE FOUR AXES, AND THE LATTICE VARIANCE FUNCTIONAL IS A QUADRATIC FORM OVER THE LAYERS OF TIME.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 83 (staked before this module, commit 5c6991d3b6).  It is the second half of H1, H2 at
  the lags the site reflection reaches, and the Schwarz step of H3 of the chain of section 77 for
  the record's 5.1 (ii).  Seat iii-6f, 2026-11-19.

  `bumpCell n a r c j` is the integral of the one-dimensional bump over the cells of one axis that
  lie over the residue `j`.  `layerField H φ t U = Σ_σ (if σ 0 = t then H σ else 0) · φ σ U` is the
  field of the layer of time `t` with the weight `H`.  `layerCov s β H φ i j` is the connected
  reflected pair of two layer fields, `E[L_i(θU) L_j(U)] - E[L_i] E[L_j]`, `θ = reflLinkConfig0`.

   LY1  `ymExpect4D_sum_mul_sum`: the expectation of a product of two finite combinations is the
        double sum of the expectations of the products, over any two index types.
   LY2  `cellInd_eq_prod`: the indicator of a cell is the product of the indicators of its sides.
   LY3  `cellCoeff_cubeBump4D`: `cellCoeff N a (cubeBump4D r c) σ = ∏_μ bumpCell (N μ) a r (c μ) (σ μ)`;
        `bumpCell_nonneg`; `sum_bumpCell`: the cells of one axis sum to the integral of the bump;
        `cellCoeffR_cubeBump4D`: the time factor times `bumpProfile`, which does not read the time.
   LY4  `smeared_eq_sum_layer`: for `cellCoeffR N a f σ = C (σ 0) · H σ`,
        `smeared N a φ f U = Σ_t C t · layerField H φ t U`.
   LY5  `latVar_eq_sum_layer`: `latVar = Σ_i Σ_j C i · C j · layerCov i j`; and its instance
        `latVar_cubeBump_eq_sum_layer` for the cube bump and the cube field.
   LY6  `layerCov_shift`: for a weight that does not read the time, `layerCov (i + 1) j =
        layerCov i (j + 1)`; `layerCov_shift_nat`; `layerCov_symm`.
   LY7  `layerCov_self_nonneg`, `layerCov_sq_le`: on a torus with `N 0 = 2 n`, for the cube field
        and layers of times in `[0, n)`.
   LY8  `layerCov_nonneg_of_even`: `0 ≤ layerCov p q` when `p + q = 2 m` and `m < n`.

  WHAT IS NOT PROVED.  `0 ≤ layerCov i j` at two times of opposite parity: that is the reflection
  through a layer (seat iii-5e, the Clay spec page's section 101).  So the bound
  `latVar ≥ C i ^ 2 · layerCov i i` is not here.  The mirror of the layer; the tube; any floor.
  (V), (UNB), `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional continuum gap is not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.LatVarReflectedForm4D
import Aperanton.SiteReflectionSchwarz4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Aperanton.CubeBumpLayerForm4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ContinuumO4Restoration4D Aperanton.LatVarReflectedForm4D
open Aperanton.SiteReflectionSchwarz4D

noncomputable section

/-! ## Part 0. The cells of one axis, and the cube bump -/

/-- The integral of the one-dimensional bump over the cells of one axis that lie over the residue
`j`. -/
def bumpCell (n : ℕ) (a r : ℝ) (hr : 0 < r) (c : ℝ) (j : ZMod n) : ℝ :=
  ∫ t : ℝ, bump1DRad r hr (t - c) * (if ((⌊t / a⌋ : ℤ) : ZMod n) = j then (1 : ℝ) else 0)

lemma bumpCell_nonneg (n : ℕ) (a r : ℝ) (hr : 0 < r) (c : ℝ) (j : ZMod n) :
    0 ≤ bumpCell n a r hr c j := by
  unfold bumpCell
  refine integral_nonneg fun t ↦ ?_
  show (0 : ℝ) ≤ bump1DRad r hr (t - c) * (if ((⌊t / a⌋ : ℤ) : ZMod n) = j then (1 : ℝ) else 0)
  have h1 : (0 : ℝ) ≤ bump1DRad r hr (t - c) := (bump1DRad r hr).nonneg
  by_cases h : ((⌊t / a⌋ : ℤ) : ZMod n) = j
  · rw [ite_eq_left h, mul_one]
    exact h1
  · rw [ite_eq_right h, mul_zero]

/-- The integrand of `bumpCell` is integrable. -/
lemma integrable_bumpCell (n : ℕ) (a r : ℝ) (hr : 0 < r) (c : ℝ) (j : ZMod n) :
    Integrable (fun t : ℝ ↦ bump1DRad r hr (t - c) *
      (if ((⌊t / a⌋ : ℤ) : ZMod n) = j then (1 : ℝ) else 0)) := by
  have hb0 : Integrable (bump1DRad r hr : ℝ → ℝ) (volume : Measure ℝ) :=
    (bump1DRad r hr).integrable
  have hb : Integrable (fun t : ℝ ↦ (bump1DRad r hr (t - c) : ℝ)) := hb0.comp_sub_right c
  have hfl : Measurable (fun t : ℝ ↦ ⌊t / a⌋) :=
    Int.measurable_floor.comp (measurable_id.div_const a)
  have hm : Measurable (fun t : ℝ ↦
      if ((⌊t / a⌋ : ℤ) : ZMod n) = j then (1 : ℝ) else 0) :=
    (measurable_of_countable
      (fun k : ℤ ↦ if ((k : ℤ) : ZMod n) = j then (1 : ℝ) else 0)).comp hfl
  refine hb.mono (hb.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  show ‖(bump1DRad r hr (t - c) : ℝ) *
      (if ((⌊t / a⌋ : ℤ) : ZMod n) = j then (1 : ℝ) else 0)‖ ≤ ‖(bump1DRad r hr (t - c) : ℝ)‖
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  by_cases h : ((⌊t / a⌋ : ℤ) : ZMod n) = j
  · rw [ite_eq_left h, norm_one]
  · rw [ite_eq_right h, norm_zero]
    exact zero_le_one

/-- **THE CELLS OF ONE AXIS SUM TO THE INTEGRAL OF THE BUMP.** -/
theorem sum_bumpCell (n : ℕ) [NeZero n] (a r : ℝ) (hr : 0 < r) (c : ℝ) :
    ∑ j : ZMod n, bumpCell n a r hr c j = ∫ t : ℝ, bump1DRad r hr (t - c) := by
  unfold bumpCell
  rw [← integral_finsetSum _ fun j _ ↦ integrable_bumpCell n a r hr c j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  show ∑ j : ZMod n, bump1DRad r hr (t - c) *
      (if ((⌊t / a⌋ : ℤ) : ZMod n) = j then (1 : ℝ) else 0) = bump1DRad r hr (t - c)
  rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_one]

/-- **LY2. THE INDICATOR OF A CELL IS THE PRODUCT OF THE INDICATORS OF ITS SIDES.** -/
lemma cellInd_eq_prod (N : Fin 4 → ℕ) (a : ℝ) (σ : Site4D N) (v : Spacetime4) :
    cellInd N a σ v =
      ∏ μ : Fin 4, (if ((⌊v μ / a⌋ : ℤ) : ZMod (N μ)) = σ μ then (1 : ℂ) else 0) := by
  by_cases h : cellSite N a v = σ
  · rw [cellInd_of_eq h]
    symm
    refine Finset.prod_eq_one fun μ _ ↦ ?_
    have hμ : ((⌊v μ / a⌋ : ℤ) : ZMod (N μ)) = σ μ := by
      rw [← cellSite_apply N a v μ, h]
    rw [ite_eq_left hμ]
  · rw [cellInd_of_ne h]
    symm
    obtain ⟨μ, hμ⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ μ) ?_
    have hμ' : ¬ ((⌊v μ / a⌋ : ℤ) : ZMod (N μ)) = σ μ := by
      rw [← cellSite_apply N a v μ]
      exact hμ
    rw [ite_eq_right hμ']

/-- **LY3. THE CELL COEFFICIENTS OF THE CUBE BUMP ARE A PRODUCT OVER THE FOUR AXES.** -/
theorem cellCoeff_cubeBump4D (N : Fin 4 → ℕ) (a r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (σ : Site4D N) :
    cellCoeff N a (cubeBump4D r hr c) σ =
      ((∏ μ : Fin 4, bumpCell (N μ) a r hr (c μ) (σ μ) : ℝ) : ℂ) := by
  unfold cellCoeff
  have hpt : (fun v : Spacetime4 ↦ cubeBump4D r hr c v * cellInd N a σ v) =
      fun v ↦ ∏ μ : Fin 4, ((bump1DRad r hr (v μ - c μ) *
        (if ((⌊v μ / a⌋ : ℤ) : ZMod (N μ)) = σ μ then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    funext v
    rw [cubeBump4D_apply, cellInd_eq_prod]
    unfold cubeBump4DRaw
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    by_cases h : ((⌊v μ / a⌋ : ℤ) : ZMod (N μ)) = σ μ
    · rw [ite_eq_left h, ite_eq_left h, mul_one, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero, Complex.ofReal_zero]
  rw [hpt]
  refine (integral_fintype_prod_volume_eq_prod (ι := Fin 4) (E := fun _ ↦ ℝ) (𝕜 := ℂ)
    (fun (μ : Fin 4) (t : ℝ) ↦ ((bump1DRad r hr (t - c μ) *
      (if ((⌊t / a⌋ : ℤ) : ZMod (N μ)) = σ μ then (1 : ℝ) else 0) : ℝ) : ℂ))).trans ?_
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  unfold bumpCell
  exact integral_ofReal

/-- The weight of the three axes of space in the cell coefficients of the cube bump. -/
def bumpProfile (N : Fin 4 → ℕ) (a r : ℝ) (hr : 0 < r) (c : Spacetime4) (σ : Site4D N) : ℝ :=
  ∏ i : Fin 3, bumpCell (N i.succ) a r hr (c i.succ) (σ i.succ)

lemma bumpProfile_nonneg (N : Fin 4 → ℕ) (a r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (σ : Site4D N) : 0 ≤ bumpProfile N a r hr c σ :=
  Finset.prod_nonneg fun i _ ↦ bumpCell_nonneg (N i.succ) a r hr (c i.succ) (σ i.succ)

/-- The weight of the axes of space does not read the time. -/
lemma bumpProfile_add_single (N : Fin 4 → ℕ) (a r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (σ : Site4D N) :
    bumpProfile N a r hr c (σ + (Pi.single 0 1 : Site4D N)) = bumpProfile N a r hr c σ := by
  unfold bumpProfile
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h : (σ + (Pi.single 0 1 : Site4D N)) i.succ = σ i.succ := by
    rw [Pi.add_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
  rw [h]

/-- The real cell coefficient of the cube bump: the factor of the time, times the weight of the
axes of space. -/
theorem cellCoeffR_cubeBump4D (N : Fin 4 → ℕ) (a r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (σ : Site4D N) :
    cellCoeffR N a (cubeBump4D r hr c) σ =
      bumpCell (N 0) a r hr (c 0) (σ 0) * bumpProfile N a r hr c σ := by
  unfold cellCoeffR
  rw [cellCoeff_cubeBump4D, Complex.ofReal_re, Fin.prod_univ_succ]
  rfl

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 1. The expectation of a product of two finite combinations -/

/-- **LY1. THE EXPECTATION OF A PRODUCT OF TWO FINITE COMBINATIONS** is the double sum of the
expectations of the products.  (`LatticeChainForm4D.sum_sum_expect` is its instance at chains of
test functions.) -/
theorem ymExpect4D_sum_mul_sum {s : G → ℝ} (hs : Continuous s) (β : ℝ) {ι κ : Type*}
    (A : Finset ι) (B : Finset κ) (x : ι → ℝ) (y : κ → ℝ)
    (m₁ : ι → (Link4D N → G) → ℝ) (m₂ : κ → (Link4D N → G) → ℝ)
    (h₁ : ∀ i, Continuous (m₁ i)) (h₂ : ∀ j, Continuous (m₂ j)) :
    ymExpect4D G s β N (fun U ↦ (∑ i ∈ A, x i * m₁ i U) * (∑ j ∈ B, y j * m₂ j U)) =
      ∑ i ∈ A, ∑ j ∈ B, x i * y j * ymExpect4D G s β N (fun U ↦ m₁ i U * m₂ j U) := by
  have hcont : ∀ (i : ι) (j : κ), Continuous (fun U : Link4D N → G ↦
      x i * y j * (m₁ i U * m₂ j U)) := fun i j ↦
    continuous_const.mul ((h₁ i).mul (h₂ j))
  have hfun : (fun U : Link4D N → G ↦ (∑ i ∈ A, x i * m₁ i U) * (∑ j ∈ B, y j * m₂ j U)) =
      fun U ↦ ∑ i ∈ A, ∑ j ∈ B, x i * y j * (m₁ i U * m₂ j U) := by
    funext U
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hfun, ymExpect4D_sum hs β A _ (fun i _ ↦ continuous_finsetSum _ fun j _ ↦ hcont i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ymExpect4D_sum hs β B _ (fun j _ ↦ hcont i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (x i * y j)
    (fun U ↦ m₁ i U * m₂ j U)

/-! ## Part 2. The layers of time -/

/-- The weight of the layer of time `t`: `H` on the sites of time `t`, and `0` elsewhere. -/
def layerWeight (H : Site4D N → ℝ) (t : ZMod (N 0)) (σ : Site4D N) : ℝ :=
  if σ 0 = t then H σ else 0

/-- **THE FIELD OF ONE LAYER OF TIME**, with the weight `H` on the sites. -/
def layerField (H : Site4D N → ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (t : ZMod (N 0))
    (U : Link4D N → G) : ℝ :=
  ∑ σ : Site4D N, layerWeight H t σ * φ σ U

/-- **THE CONNECTED REFLECTED PAIR OF TWO LAYER FIELDS.** -/
def layerCov (s : G → ℝ) (β : ℝ) (H : Site4D N → ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (i j : ZMod (N 0)) : ℝ :=
  ymExpect4D G s β N (fun U ↦ layerField H φ i (reflLinkConfig0 U) * layerField H φ j U) -
    ymExpect4D G s β N (layerField H φ i) * ymExpect4D G s β N (layerField H φ j)

lemma continuous_layerField (H : Site4D N → ℝ) {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x)) (t : ZMod (N 0)) :
    Continuous (fun U : Link4D N → G ↦ layerField H φ t U) := by
  unfold layerField
  exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul (hcont σ)

/-- **LY4. THE SMEARED FIELD IS THE SUM OVER THE TIMES OF THE LAYER FIELDS**, when the real cell
coefficients are a factor of the time times a weight. -/
theorem smeared_eq_sum_layer {a : ℝ} {f : SchwartzMap Spacetime4 ℂ} {C : ZMod (N 0) → ℝ}
    {H : Site4D N → ℝ} (hprod : ∀ σ : Site4D N, cellCoeffR N a f σ = C (σ 0) * H σ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (U : Link4D N → G) :
    smeared N a φ f U = ∑ t : ZMod (N 0), C t * layerField H φ t U := by
  unfold smeared layerField layerWeight
  have h : ∀ t : ZMod (N 0),
      C t * ∑ σ : Site4D N, (if σ 0 = t then H σ else 0) * φ σ U =
        ∑ σ : Site4D N, (if σ 0 = t then C t * H σ * φ σ U else 0) := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : σ 0 = t
    · rw [ite_eq_left hσ, ite_eq_left hσ]
      ring
    · rw [ite_eq_right hσ, ite_eq_right hσ, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl fun t _ ↦ h t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), hprod σ]

/-- The mean of a layer field. -/
theorem expect_layerField {s : G → ℝ} (hs : Continuous s) (β : ℝ) (H : Site4D N → ℝ)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (t : ZMod (N 0)) :
    ymExpect4D G s β N (layerField H φ t) =
      fieldMean s β N φ * ∑ σ : Site4D N, layerWeight H t σ := by
  have h1 := ymExpect4D_sum (G := G) (N := N) hs β Finset.univ
    (fun (σ : Site4D N) (U : Link4D N → G) ↦ layerWeight H t σ * φ σ U)
    (fun σ _ ↦ continuous_const.mul (hcont σ))
  refine h1.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h2 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N
    (layerWeight H t σ) (φ σ)
  have h3 : ymExpect4D G s β N (φ σ) = fieldMean s β N φ := mean_site β hcov σ
  rw [h3] at h2
  refine h2.trans ?_
  ring

/-- The reflected pair of two layer fields as a double sum over the sites. -/
theorem expect_refl_layer_mul {s : G → ℝ} (hs : Continuous s) (β : ℝ) (H : Site4D N → ℝ)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (i j : ZMod (N 0)) :
    ymExpect4D G s β N (fun U ↦ layerField H φ i (reflLinkConfig0 U) * layerField H φ j U) =
      ∑ σ : Site4D N, ∑ τ : Site4D N, layerWeight H i σ * layerWeight H j τ *
        ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) := by
  have hθ : Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
    Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G
  exact ymExpect4D_sum_mul_sum hs β Finset.univ Finset.univ (layerWeight H i) (layerWeight H j)
    (fun σ U ↦ φ σ (reflLinkConfig0 U)) (fun τ U ↦ φ τ U)
    (fun σ ↦ (hcont σ).comp hθ) hcont

/-- **LY5. THE LATTICE VARIANCE FUNCTIONAL IS A QUADRATIC FORM OVER THE LAYERS OF TIME.** -/
theorem latVar_eq_sum_layer {s : G → ℝ} (hs : Continuous s) (β : ℝ) {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hreal : ∀ σ : Site4D N, (cellCoeff N a f σ).im = 0)
    {C : ZMod (N 0) → ℝ} {H : Site4D N → ℝ}
    (hprod : ∀ σ : Site4D N, cellCoeffR N a f σ = C (σ 0) * H σ) :
    latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos =
      ∑ i : ZMod (N 0), ∑ j : ZMod (N 0), C i * C j * layerCov s β H φ i j := by
  have hθ : Continuous (reflLinkConfig0 : (Link4D N → G) → (Link4D N → G)) :=
    Aperanton.WilsonTimeSymmetries4D.continuous_reflLinkConfig0 G
  have hL : ∀ t : ZMod (N 0), Continuous (fun U : Link4D N → G ↦ layerField H φ t U) :=
    fun t ↦ continuous_layerField H hcont t
  have hfun1 : (fun U : Link4D N → G ↦
      smeared N a φ f (reflLinkConfig0 U) * smeared N a φ f U) =
      fun U ↦ (∑ i : ZMod (N 0), C i * layerField H φ i (reflLinkConfig0 U)) *
        (∑ j : ZMod (N 0), C j * layerField H φ j U) := by
    funext U
    rw [smeared_eq_sum_layer hprod φ (reflLinkConfig0 U), smeared_eq_sum_layer hprod φ U]
  have hfun2 : smeared N a φ f = fun U ↦ ∑ t : ZMod (N 0), C t * layerField H φ t U :=
    funext fun U ↦ smeared_eq_sum_layer hprod φ U
  have h1 : ymExpect4D G s β N
      (fun U ↦ smeared N a φ f (reflLinkConfig0 U) * smeared N a φ f U) =
      ∑ i : ZMod (N 0), ∑ j : ZMod (N 0), C i * C j *
        ymExpect4D G s β N
          (fun U ↦ layerField H φ i (reflLinkConfig0 U) * layerField H φ j U) := by
    rw [hfun1]
    exact ymExpect4D_sum_mul_sum hs β Finset.univ Finset.univ C C
      (fun i U ↦ layerField H φ i (reflLinkConfig0 U)) (fun j U ↦ layerField H φ j U)
      (fun i ↦ (hL i).comp hθ) hL
  have h2 : ymExpect4D G s β N (smeared N a φ f) =
      ∑ i : ZMod (N 0), C i * ymExpect4D G s β N (layerField H φ i) := by
    rw [hfun2]
    refine (ymExpect4D_sum (G := G) (N := N) hs β Finset.univ
      (fun (t : ZMod (N 0)) (U : Link4D N → G) ↦ C t * layerField H φ t U)
      (fun t _ ↦ continuous_const.mul (hL t))).trans ?_
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (C t)
      (layerField H φ t)
  have hsq : (∑ i : ZMod (N 0), C i * ymExpect4D G s β N (layerField H φ i)) ^ 2 =
      ∑ i : ZMod (N 0), ∑ j : ZMod (N 0), C i * C j *
        (ymExpect4D G s β N (layerField H φ i) * ymExpect4D G s β N (layerField H φ j)) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [latVar_eq_refl_var hs β ha hcont hcov hcell R hR t₀ ht₀ f hf_bdd hf_pos hreal, h1, h2,
    hsq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold layerCov
  ring

/-- **LY5 FOR THE CUBE BUMP AND THE CUBE FIELD.** -/
theorem latVar_cubeBump_eq_sum_layer {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {a : ℝ} (ha : 0 < a) (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    latVar s β N a (plaqCubeCellField s) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos =
      ∑ i : ZMod (N 0), ∑ j : ZMod (N 0),
        bumpCell (N 0) a r hr (c 0) i * bumpCell (N 0) a r hr (c 0) j *
          layerCov s β (bumpProfile N a r hr c) (plaqCubeCellField s) i j :=
  latVar_eq_sum_layer (φ := plaqCubeCellField s) hs β ha
    (fun x ↦ continuous_plaqCubeCellField hs x)
    (fun x v U ↦ plaqCubeCellField_shift s x v U)
    (fun x U ↦ plaqCubeCellField_cellRefl0 s hs_conj hs_inv x U)
    R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos
    (fun σ ↦ cellCoeff_im_of_real (cubeBump4D_im_eq_zero r hr c) σ)
    (C := fun t ↦ bumpCell (N 0) a r hr (c 0) t) (H := bumpProfile N a r hr c)
    (fun σ ↦ cellCoeffR_cubeBump4D N a r hr c σ)

/-! ## Part 3. The reflected pair of two layers depends on the sum of their times -/

/-- The weight of the next layer is the weight of the layer, moved one step of time, for a
weight that does not read the time. -/
lemma layerWeight_succ {H : Site4D N → ℝ}
    (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ)
    (t : ZMod (N 0)) (σ : Site4D N) :
    layerWeight H (t + 1) σ = layerWeight H t (σ - (Pi.single 0 1 : Site4D N)) := by
  unfold layerWeight
  have h0 : (σ - (Pi.single 0 1 : Site4D N)) 0 = σ 0 - 1 := by
    rw [Pi.sub_apply, Pi.single_eq_same]
  have hHσ : H (σ - (Pi.single 0 1 : Site4D N)) = H σ := by
    have h := hH (σ - (Pi.single 0 1 : Site4D N))
    rw [sub_add_cancel] at h
    exact h.symm
  by_cases h : σ 0 = t + 1
  · have h' : (σ - (Pi.single 0 1 : Site4D N)) 0 = t := by
      rw [h0, h, add_sub_cancel_right]
    rw [ite_eq_left h, ite_eq_left h', hHσ]
  · have h' : ¬ (σ - (Pi.single 0 1 : Site4D N)) 0 = t := by
      rw [h0]
      intro hc
      exact h (sub_eq_iff_eq_add.mp hc)
    rw [ite_eq_right h, ite_eq_right h']

/-- The total weight of a layer does not depend on the layer. -/
lemma sum_layerWeight_succ {H : Site4D N → ℝ}
    (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ) (t : ZMod (N 0)) :
    ∑ σ : Site4D N, layerWeight H (t + 1) σ = ∑ σ : Site4D N, layerWeight H t σ := by
  have h := Equiv.sum_comp (Equiv.subRight (Pi.single 0 1 : Site4D N))
    (fun σ : Site4D N ↦ layerWeight H t σ)
  refine Eq.trans (Finset.sum_congr rfl fun σ _ ↦ ?_) h
  exact layerWeight_succ hH t σ

/-- **A UNIT OF TIME MOVES FROM THE FIRST WEIGHT TO THE SECOND** in the reflected form of two
weighted sums of a covariant field that reads the cell. -/
theorem refl_weight_shift (s : G → ℝ) (β : ℝ) {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (w w' : Site4D N → ℝ) :
    ∑ σ : Site4D N, ∑ τ : Site4D N,
        w (σ - (Pi.single 0 1 : Site4D N)) * w' τ *
          ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) =
      ∑ σ : Site4D N, ∑ τ : Site4D N,
        w σ * w' (τ - (Pi.single 0 1 : Site4D N)) *
          ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U) := by
  have h1 := Equiv.sum_comp (Equiv.addRight (Pi.single 0 1 : Site4D N))
    (fun σ : Site4D N ↦ ∑ τ : Site4D N,
      w (σ - (Pi.single 0 1 : Site4D N)) * w' τ *
        ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U))
  refine h1.symm.trans (Finset.sum_congr rfl fun σ _ ↦ ?_)
  have h2 := Equiv.sum_comp (Equiv.addRight (Pi.single 0 1 : Site4D N))
    (fun τ : Site4D N ↦ w σ * w' (τ - (Pi.single 0 1 : Site4D N)) *
      ymExpect4D G s β N (fun U ↦ φ σ (reflLinkConfig0 U) * φ τ U))
  refine Eq.trans ?_ h2
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  change w (σ + (Pi.single 0 1 : Site4D N) - (Pi.single 0 1 : Site4D N)) * w' τ *
      ymExpect4D G s β N (fun U ↦
        φ (σ + (Pi.single 0 1 : Site4D N)) (reflLinkConfig0 U) * φ τ U) =
    w σ * w' (τ + (Pi.single 0 1 : Site4D N) - (Pi.single 0 1 : Site4D N)) *
      ymExpect4D G s β N (fun U ↦
        φ σ (reflLinkConfig0 U) * φ (τ + (Pi.single 0 1 : Site4D N)) U)
  rw [add_sub_cancel_right, add_sub_cancel_right, expect_refl_pair_shift0 s β hcov hcell σ τ]

/-- **LY6. THE CONNECTED REFLECTED PAIR OF TWO LAYERS DEPENDS ON THE SUM OF THEIR TIMES**, for a
weight that does not read the time. -/
theorem layerCov_shift {s : G → ℝ} (hs : Continuous s) (β : ℝ) {H : Site4D N → ℝ}
    (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (i j : ZMod (N 0)) :
    layerCov s β H φ (i + 1) j = layerCov s β H φ i (j + 1) := by
  have hpair : ymExpect4D G s β N
      (fun U ↦ layerField H φ (i + 1) (reflLinkConfig0 U) * layerField H φ j U) =
      ymExpect4D G s β N
        (fun U ↦ layerField H φ i (reflLinkConfig0 U) * layerField H φ (j + 1) U) := by
    rw [expect_refl_layer_mul hs β H hcont (i + 1) j,
      expect_refl_layer_mul hs β H hcont i (j + 1)]
    have h := refl_weight_shift s β hcov hcell (layerWeight H i) (layerWeight H j)
    refine Eq.trans (Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_)
      (h.trans (Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_))
    · rw [layerWeight_succ hH i σ]
    · rw [layerWeight_succ hH j τ]
  have hm : ∀ t : ZMod (N 0), ymExpect4D G s β N (layerField H φ (t + 1)) =
      ymExpect4D G s β N (layerField H φ t) := by
    intro t
    have h1 := expect_layerField hs β H hcont hcov (t + 1)
    have h2 := expect_layerField hs β H hcont hcov t
    rw [sum_layerWeight_succ hH t] at h1
    exact h1.trans h2.symm
  unfold layerCov
  rw [hpair, hm i, hm j]

/-- LY6 iterated. -/
theorem layerCov_shift_nat {s : G → ℝ} (hs : Continuous s) (β : ℝ) {H : Site4D N → ℝ}
    (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (d : ℕ) (i j : ZMod (N 0)) :
    layerCov s β H φ (i + (d : ZMod (N 0))) j = layerCov s β H φ i (j + (d : ZMod (N 0))) := by
  induction d generalizing i j with
  | zero => rw [Nat.cast_zero, add_zero, add_zero]
  | succ d ih =>
    have e1 : i + ((d + 1 : ℕ) : ZMod (N 0)) = (i + (d : ZMod (N 0))) + 1 := by
      rw [Nat.cast_add_one]
      ring
    have e2 : j + ((d + 1 : ℕ) : ZMod (N 0)) = (j + 1) + (d : ZMod (N 0)) := by
      rw [Nat.cast_add_one]
      ring
    rw [e1, e2, layerCov_shift hs β hH hcont hcov hcell (i + (d : ZMod (N 0))) j, ih i (j + 1)]

/-- The connected reflected pair of two layers is symmetric. -/
theorem layerCov_symm {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (H : Site4D N → ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (i j : ZMod (N 0)) :
    layerCov s β H φ i j = layerCov s β H φ j i := by
  unfold layerCov
  rw [site_refl_form_symm hs_conj hs_inv β (layerField H φ j) (layerField H φ i),
    mul_comm (ymExpect4D G s β N (layerField H φ i))]

/-! ## Part 4. The site reflection on the layers of the cube field -/

/-- The field of a layer of time `0 ≤ k < n` of the cube field does not read the negative
half. -/
theorem layerField_posHalf (s : G → ℝ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    (H : Site4D N → ℝ) {k : ℤ} (hk0 : 0 ≤ k) (hkn : k < n) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    layerField H (plaqCubeCellField s) ((k : ℤ) : ZMod (N 0)) U =
      layerField H (plaqCubeCellField s) ((k : ℤ) : ZMod (N 0)) V := by
  unfold layerField layerWeight
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : σ 0 = ((k : ℤ) : ZMod (N 0))
  · rw [ite_eq_left hσ, plaqCubeCellField_posHalf s hN0 hn hk0 hkn hσ U V hUV]
  · rw [ite_eq_right hσ, zero_mul, zero_mul]

/-- **LY7 (the sign).** The connected reflected pair of a layer of the cube field with itself
is not negative, at a time `0 ≤ k < n`. -/
theorem layerCov_self_nonneg {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (H : Site4D N → ℝ)
    {k : ℤ} (hk0 : 0 ≤ k) (hkn : k < n) :
    0 ≤ layerCov s β H (plaqCubeCellField s) ((k : ℤ) : ZMod (N 0))
      ((k : ℤ) : ZMod (N 0)) := by
  have h := site_refl_var_nonneg hN0 hn hs hs_conj hs_inv β
    (F := layerField H (plaqCubeCellField s) ((k : ℤ) : ZMod (N 0)))
    (continuous_layerField H (fun x ↦ continuous_plaqCubeCellField hs x) _)
    (fun U V hUV ↦ layerField_posHalf s hN0 hn H hk0 hkn U V hUV)
  have hsq := sq (ymExpect4D G s β N
    (layerField H (plaqCubeCellField s) ((k : ℤ) : ZMod (N 0))))
  unfold layerCov
  rw [← hsq]
  exact h

/-- **LY7 (Schwarz).** The Cauchy–Schwarz inequality of the site reflection for two layers of
the cube field, at times in `[0, n)`. -/
theorem layerCov_sq_le {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (H : Site4D N → ℝ)
    {k l : ℤ} (hk0 : 0 ≤ k) (hkn : k < n) (hl0 : 0 ≤ l) (hln : l < n) :
    layerCov s β H (plaqCubeCellField s) ((k : ℤ) : ZMod (N 0)) ((l : ℤ) : ZMod (N 0)) ^ 2 ≤
      layerCov s β H (plaqCubeCellField s) ((k : ℤ) : ZMod (N 0)) ((k : ℤ) : ZMod (N 0)) *
        layerCov s β H (plaqCubeCellField s) ((l : ℤ) : ZMod (N 0))
          ((l : ℤ) : ZMod (N 0)) := by
  have h := site_refl_cov_sq_le hN0 hn hs hs_conj hs_inv β
    (F := layerField H (plaqCubeCellField s) ((k : ℤ) : ZMod (N 0)))
    (H := layerField H (plaqCubeCellField s) ((l : ℤ) : ZMod (N 0)))
    (continuous_layerField H (fun x ↦ continuous_plaqCubeCellField hs x) _)
    (continuous_layerField H (fun x ↦ continuous_plaqCubeCellField hs x) _)
    (fun U V hUV ↦ layerField_posHalf s hN0 hn H hk0 hkn U V hUV)
    (fun U V hUV ↦ layerField_posHalf s hN0 hn H hl0 hln U V hUV)
  have hsqk := sq (ymExpect4D G s β N
    (layerField H (plaqCubeCellField s) ((k : ℤ) : ZMod (N 0))))
  have hsql := sq (ymExpect4D G s β N
    (layerField H (plaqCubeCellField s) ((l : ℤ) : ZMod (N 0))))
  unfold layerCov
  rw [← hsqk, ← hsql]
  exact h

/-- **LY8. THE CONNECTED REFLECTED PAIR OF TWO LAYERS OF THE CUBE FIELD IS NOT NEGATIVE WHEN THE
SUM OF THEIR TIMES IS EVEN**, for a weight that does not read the time: it is the pair of the
middle layer with itself. -/
theorem layerCov_nonneg_of_even {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {H : Site4D N → ℝ}
    (hH : ∀ σ : Site4D N, H (σ + (Pi.single 0 1 : Site4D N)) = H σ)
    {p q m : ℕ} (hpq : p + q = 2 * m) (hm : m < n) :
    0 ≤ layerCov s β H (plaqCubeCellField s) ((p : ℕ) : ZMod (N 0))
      ((q : ℕ) : ZMod (N 0)) := by
  have hcont : ∀ x : Site4D N, Continuous (plaqCubeCellField s x : (Link4D N → G) → ℝ) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov : ∀ (x v : Site4D N) (U : Link4D N → G),
      plaqCubeCellField s (x + v) (shiftConfig v U) = plaqCubeCellField s x U :=
    fun x v U ↦ plaqCubeCellField_shift s x v U
  have hcell : ∀ (x : Site4D N) (U : Link4D N → G),
      plaqCubeCellField s (cellRefl0 x) U = plaqCubeCellField s x (reflLinkConfig0 U) :=
    fun x U ↦ plaqCubeCellField_cellRefl0 s hs_conj hs_inv x U
  have hmid : 0 ≤ layerCov s β H (plaqCubeCellField s) ((m : ℕ) : ZMod (N 0))
      ((m : ℕ) : ZMod (N 0)) := by
    have h := layerCov_self_nonneg hN0 hn hs hs_conj hs_inv β H (k := (m : ℤ))
      (by exact_mod_cast Nat.zero_le m) (by exact_mod_cast hm)
    rw [Int.cast_natCast] at h
    exact h
  have key : ∀ p' q' : ℕ, p' ≤ q' → p' + q' = 2 * m →
      layerCov s β H (plaqCubeCellField s) ((p' : ℕ) : ZMod (N 0)) ((q' : ℕ) : ZMod (N 0)) =
        layerCov s β H (plaqCubeCellField s) ((m : ℕ) : ZMod (N 0))
          ((m : ℕ) : ZMod (N 0)) := by
    intro p' q' hle hsum
    obtain ⟨d, hd⟩ : ∃ d : ℕ, m = p' + d := ⟨m - p', by omega⟩
    have hq : q' = m + d := by omega
    have e1 : ((q' : ℕ) : ZMod (N 0)) = ((m : ℕ) : ZMod (N 0)) + ((d : ℕ) : ZMod (N 0)) := by
      rw [hq, Nat.cast_add]
    have e2 : ((p' : ℕ) : ZMod (N 0)) + ((d : ℕ) : ZMod (N 0)) = ((m : ℕ) : ZMod (N 0)) := by
      rw [hd, Nat.cast_add]
    have hshift := layerCov_shift_nat hs β hH hcont hcov hcell d
      ((p' : ℕ) : ZMod (N 0)) ((m : ℕ) : ZMod (N 0))
    rw [e1, ← hshift, e2]
  rcases Nat.le_total p q with hle | hle
  · rw [key p q hle hpq]
    exact hmid
  · rw [layerCov_symm hs_conj hs_inv β H (plaqCubeCellField s), key q p hle (by omega)]
    exact hmid

end

end Aperanton.CubeBumpLayerForm4D

#print axioms Aperanton.CubeBumpLayerForm4D.sum_bumpCell
#print axioms Aperanton.CubeBumpLayerForm4D.cellCoeff_cubeBump4D
#print axioms Aperanton.CubeBumpLayerForm4D.cellCoeffR_cubeBump4D
#print axioms Aperanton.CubeBumpLayerForm4D.ymExpect4D_sum_mul_sum
#print axioms Aperanton.CubeBumpLayerForm4D.smeared_eq_sum_layer
#print axioms Aperanton.CubeBumpLayerForm4D.latVar_eq_sum_layer
#print axioms Aperanton.CubeBumpLayerForm4D.latVar_cubeBump_eq_sum_layer
#print axioms Aperanton.CubeBumpLayerForm4D.refl_weight_shift
#print axioms Aperanton.CubeBumpLayerForm4D.layerCov_shift
#print axioms Aperanton.CubeBumpLayerForm4D.layerCov_shift_nat
#print axioms Aperanton.CubeBumpLayerForm4D.layerCov_symm
#print axioms Aperanton.CubeBumpLayerForm4D.layerCov_self_nonneg
#print axioms Aperanton.CubeBumpLayerForm4D.layerCov_sq_le
#print axioms Aperanton.CubeBumpLayerForm4D.layerCov_nonneg_of_even
