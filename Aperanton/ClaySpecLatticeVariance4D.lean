/-
  Aperanton/ClaySpecLatticeVariance4D.lean -- THE VARIANCE OF THE LIMIT IS THE LIMIT OF THE
  VARIANCE OF THE LATTICE: THE LEFT SIDE OF THE FIELD `hPos_variance` OF THE SPECIFICATION
  `GroundedYangMills4D` AS A LATTICE FUNCTIONAL, THE FLOOR IT FORCES ON THE SINGLE-SITE VARIANCE
  OF THE LATTICE FIELD, AND THE NORMALISATION THAT REMOVES THAT OBSTRUCTION.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 11
  (staked before this module, commit 4363bf54d3).

  On a torus, for a continuous translation-covariant site field `φ`:
    `fieldMean` `κ = ⟨φ₀⟩`, `fieldVar` `Var = ⟨(φ₀ − κ)²⟩`,
    `latVar` `V(f) = Re L₂(reflPair f) − ‖L₁(f)‖²`, `L₁`, `L₂` the lattice Schwinger
    distributions of the orders one and two.

  Part 1.  The centred kernel.
    `pair_centred`: `⟨(φ_σ − κ)(φ_τ − κ)⟩ = ⟨φ_σ φ_τ⟩ − κ²`.
    `abs_pair_centred_le`: its modulus is at most `Var`.
    `latticeSchwinger_two_centred`: the two-point distribution of `φ − κ` is `L₂(F) − κ² ∫F`.
    `norm_latticeSchwinger_two_sub_le_var`: `‖L₂(F) − κ² ∫F‖ ≤ Var ∫‖F‖`.

  Part 2.  The lattice variance functional.
    `latVar_eq_centred`: `V(f)` is the real part of the two-point distribution of the centred
       field at `reflPair f`.
    `latVar_nonneg`: `0 ≤ V(f)` for a field that reads the cell (the hypotheses of
       `ClaySpecCellReflection4D.latticeSchwinger_two_reflPair_nonneg`).
    `abs_latVar_le`: `|V(f)| ≤ Var ∫‖reflPair f‖`.
    `readsCell_aff`, `latticeFieldBlock_aff`: the field `c (φ − κ')` reads the cell and satisfies
       the lattice-field block when `φ` does.
    `latVar_aff`: the functional of `c (φ − κ')` is `c² V(f)`.

  Part 3.  The limit and the floor.
    `tendsto_coreLatVar`: for every term of the core,
       `V_m(f) → Re S₂(reflPair f) − ‖S₁(f)‖²`.
    `variance_floor`: for every term of the structure there is `v₀ > 0` with `v₀ ≤ Var_m` for
       all large `m`.

  Part 4.  The cell field is excluded.
    `plaqCellField_not_grounded`: no term of the structure has `plaqCellField` as its lattice
       field.

  Part 5.  The normalisation.
    `selfNorm`: the field `V(f₀)^{−1/2} (φ − κ)`.
    `latVar_selfNorm`: its functional at `f₀` is `1` when `0 < V(f₀)`.
    `selfNormalised_variance_eq_one`: limits `S₁`, `S₂` of the lattice Schwinger distributions
       of the self-normalised fields at `f₀` and `reflPair f₀` have `Re S₂ − ‖S₁‖² = 1`.

  Part 6.  The inheritance.
    `affPlaqCell_rp2_of_lattice_origin`: for any constants `c m`, `κ' m`, a limit of the
       lattice two-point distributions of `c m (plaqCellField − κ' m)` at a reflected pair has a
       non-negative real part (`ClaySpecCellReflection4D.rp2_of_lattice_origin`, every
       hypothesis but the convergence discharged).

  What is NOT in this module.  `0 < V_m(f₀)` at any rung for any field; the convergence of the
  lattice Schwinger distributions of any field, or a bound of them uniform in the rung; the
  fields `hExcited_nonempty` and `hUrsell4_ne_zero`; a term of the structure.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecCellReflection4D
import Aperanton.ClaySpecFrozenFields4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecLatticeVariance4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecFrozenFields4D

noncomputable section

/-- The one-point test function of `hPos_variance`, as an element of the off-diagonal space. -/
def oneOffDiag (R : ℝ) (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) : OffDiagSchwartzSubmodule 1 :=
  ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
    ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-! ## Part 1. The centred kernel -/

/-- The mean of a site field at the origin. -/
def fieldMean (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (φ 0)

/-- The single-site variance of a site field. -/
def fieldVar (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) : ℝ :=
  ymExpect4D G s β N (fun U ↦ (φ 0 U - fieldMean s β N φ) ^ 2)

variable {s : G → ℝ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
  {φ : Site4D N → (Link4D N → G) → ℝ}

lemma fieldVar_nonneg (hs : Continuous s) (β : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) :
    0 ≤ fieldVar s β N φ :=
  Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N fun U ↦ sq_nonneg _

lemma mean_site (β : ℝ)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (σ : Site4D N) : ymExpect4D G s β N (φ σ) = fieldMean s β N φ :=
  ymExpect4D_site_const (G := G) s β φ hcov σ

lemma var_site (β : ℝ)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (σ : Site4D N) :
    ymExpect4D G s β N (fun U ↦ (φ σ U - fieldMean s β N φ) ^ 2) = fieldVar s β N φ :=
  ymExpect4D_site_const (G := G) s β
    (fun (x : Site4D N) (U : Link4D N → G) ↦ (φ x U - fieldMean s β N φ) ^ 2)
    (fun x v U ↦ by simp only [hcov]) σ

/-- **THE CENTRED KERNEL**: `⟨(φ_σ − κ)(φ_τ − κ)⟩ = ⟨φ_σ φ_τ⟩ − κ²`. -/
theorem pair_centred (hs : Continuous s) (β : ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (σ τ : Site4D N) :
    ymExpect4D G s β N
        (fun U ↦ (φ σ U - fieldMean s β N φ) * (φ τ U - fieldMean s β N φ)) =
      ymExpect4D G s β N (fun U ↦ φ σ U * φ τ U) - fieldMean s β N φ ^ 2 := by
  set κ : ℝ := fieldMean s β N φ with hκ
  have hfun : (fun U : Link4D N → G ↦ (φ σ U - κ) * (φ τ U - κ)) =
      fun U ↦ (φ σ U * φ τ U - (κ * φ σ U + κ * φ τ U)) + κ ^ 2 := by
    funext U
    ring
  have c1 : Continuous (fun U : Link4D N → G ↦ φ σ U * φ τ U) := (hcont σ).mul (hcont τ)
  have c2 : Continuous (fun U : Link4D N → G ↦ κ * φ σ U) := continuous_const.mul (hcont σ)
  have c3 : Continuous (fun U : Link4D N → G ↦ κ * φ τ U) := continuous_const.mul (hcont τ)
  have h1 : ymExpect4D G s β N
      (fun U ↦ (φ σ U * φ τ U - (κ * φ σ U + κ * φ τ U)) + κ ^ 2) =
      ymExpect4D G s β N (fun U ↦ φ σ U * φ τ U - (κ * φ σ U + κ * φ τ U)) +
        ymExpect4D G s β N (fun _ ↦ κ ^ 2) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N (c1.sub (c2.add c3))
      continuous_const
  have h2 : ymExpect4D G s β N (fun U ↦ φ σ U * φ τ U - (κ * φ σ U + κ * φ τ U)) =
      ymExpect4D G s β N (fun U ↦ φ σ U * φ τ U) -
        ymExpect4D G s β N (fun U ↦ κ * φ σ U + κ * φ τ U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N c1 (c2.add c3)
  have h3 : ymExpect4D G s β N (fun U ↦ κ * φ σ U + κ * φ τ U) =
      ymExpect4D G s β N (fun U ↦ κ * φ σ U) + ymExpect4D G s β N (fun U ↦ κ * φ τ U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N c2 c3
  have h4 : ymExpect4D G s β N (fun U ↦ κ * φ σ U) = κ * κ := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N κ (φ σ),
      mean_site β hcov σ]
  have h5 : ymExpect4D G s β N (fun U ↦ κ * φ τ U) = κ * κ := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N κ (φ τ),
      mean_site β hcov τ]
  rw [hfun, h1, h2, h3, h4, h5, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N]
  ring

/-- The centred kernel is at most the single-site variance in modulus. -/
theorem abs_pair_centred_le (hs : Continuous s) (β : ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (σ τ : Site4D N) :
    |ymExpect4D G s β N
        (fun U ↦ (φ σ U - fieldMean s β N φ) * (φ τ U - fieldMean s β N φ))| ≤
      fieldVar s β N φ := by
  set κ : ℝ := fieldMean s β N φ with hκ
  have cσ : Continuous (fun U : Link4D N → G ↦ (φ σ U - κ) ^ 2) :=
    ((hcont σ).sub continuous_const).pow 2
  have cτ : Continuous (fun U : Link4D N → G ↦ (φ τ U - κ) ^ 2) :=
    ((hcont τ).sub continuous_const).pow 2
  have hH : Continuous (fun U : Link4D N → G ↦ ((φ σ U - κ) ^ 2 + (φ τ U - κ) ^ 2) / 2) :=
    (cσ.add cτ).div_const 2
  have hle := Aperanton.Peristrophe.abs_ymExpect4D_le hs β
    (fun U : Link4D N → G ↦ (φ σ U - κ) * (φ τ U - κ)) hH (fun U ↦ by
      rw [abs_mul]
      nlinarith [sq_nonneg (|φ σ U - κ| - |φ τ U - κ|), sq_abs (φ σ U - κ),
        sq_abs (φ τ U - κ)])
  have hE : ymExpect4D G s β N (fun U ↦ ((φ σ U - κ) ^ 2 + (φ τ U - κ) ^ 2) / 2) =
      fieldVar s β N φ := by
    rw [Aperanton.Peristrophe.ymExpect4D_div_const s β
        (fun U : Link4D N → G ↦ (φ σ U - κ) ^ 2 + (φ τ U - κ) ^ 2) 2,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N cσ cτ,
      var_site β hcov σ, var_site β hcov τ]
    ring
  rw [hE] at hle
  exact hle

/-- The centred field. -/
def centred (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) : Site4D N → (Link4D N → G) → ℝ :=
  fun x U ↦ φ x U - fieldMean s β N φ

lemma siteCorr_two_centred (hs : Continuous s) (β : ℝ) (a : ℝ)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (x : SpacetimeN 2) :
    siteCorr s β N a (centred s β N φ) 2 x =
      siteCorr s β N a φ 2 x - fieldMean s β N φ ^ 2 := by
  rw [siteCorr_two, siteCorr_two]
  exact pair_centred hs β hcont hcov _ _

lemma abs_siteCorr_two_sub_le (hs : Continuous s) (β : ℝ) (a : ℝ)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (x : SpacetimeN 2) :
    |siteCorr s β N a φ 2 x - fieldMean s β N φ ^ 2| ≤ fieldVar s β N φ := by
  rw [← siteCorr_two_centred hs β a hcont hcov x, siteCorr_two]
  exact abs_pair_centred_le hs β hcont hcov _ _

/-- The lattice Schwinger distribution against a constant, as an identity. -/
lemma latticeSchwinger_sub_const_eq (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (n : ℕ) (C : ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    ∫ x : SpacetimeN n, F x * (((siteCorr s β N a φ n x - C : ℝ)) : ℂ) =
      latticeSchwinger s β N a φ n F - (C : ℂ) * ∫ x : SpacetimeN n, F x := by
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
  rw [← integral_const_mul, ← integral_sub hFG (hFint.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show F x * (((siteCorr s β N a φ n x - C : ℝ)) : ℂ) =
    F x * ((siteCorr s β N a φ n x : ℝ) : ℂ) - (C : ℂ) * F x
  push_cast
  ring

/-- **THE TWO-POINT DISTRIBUTION OF THE CENTRED FIELD** is `L₂(F) − κ² ∫F`. -/
theorem latticeSchwinger_two_centred (hs : Continuous s) (β : ℝ) (a : ℝ)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (F : SchwartzMap (SpacetimeN 2) ℂ) :
    latticeSchwinger s β N a (centred s β N φ) 2 F =
      latticeSchwinger s β N a φ 2 F -
        ((fieldMean s β N φ ^ 2 : ℝ) : ℂ) * ∫ x : SpacetimeN 2, F x := by
  rw [← latticeSchwinger_sub_const_eq s β N a φ 2 (fieldMean s β N φ ^ 2) F,
    latticeSchwinger_apply_siteCorr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show F x * ((siteCorr s β N a (centred s β N φ) 2 x : ℝ) : ℂ) =
    F x * (((siteCorr s β N a φ 2 x - fieldMean s β N φ ^ 2 : ℝ)) : ℂ)
  rw [siteCorr_two_centred hs β a hcont hcov x]

/-- **THE TWO-POINT DISTRIBUTION AGAINST THE SQUARE OF THE MEAN**, by the variance. -/
theorem norm_latticeSchwinger_two_sub_le_var (hs : Continuous s) (β : ℝ) (a : ℝ)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (F : SchwartzMap (SpacetimeN 2) ℂ) :
    ‖latticeSchwinger s β N a φ 2 F -
        ((fieldMean s β N φ ^ 2 : ℝ) : ℂ) * ∫ x : SpacetimeN 2, F x‖ ≤
      fieldVar s β N φ * ∫ x : SpacetimeN 2, ‖F x‖ :=
  norm_latticeSchwinger_sub_const_le s β N a φ 2
    (fun x ↦ abs_siteCorr_two_sub_le hs β a hcont hcov x) F

/-! ## Part 2. The lattice variance functional -/

/-- **THE LATTICE VARIANCE FUNCTIONAL** `V(f) = Re L₂(reflPair f) − ‖L₁(f)‖²`. -/
def latVar (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) : ℝ :=
  (latticeSchwinger s β N a φ 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re -
    ‖latticeSchwinger s β N a φ 1 (oneOffDiag R hR f hf_bdd).1‖ ^ 2

lemma latticeSchwinger_one_eq (β : ℝ) (a : ℝ)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (R : ℝ) (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    latticeSchwinger s β N a φ 1 (oneOffDiag R hR f hf_bdd).1 =
      (∫ v : Spacetime4, f v) * ((fieldMean s β N φ : ℝ) : ℂ) := by
  rw [latticeSchwinger_one_apply s β N a φ hcov]
  congr 1
  exact integral_prodOne R hR f (fun _ ↦ hf_bdd)

lemma re_conj_mul_self (z : ℂ) : ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

/-- **THE FUNCTIONAL IS THE TWO-POINT DISTRIBUTION OF THE CENTRED FIELD** at the reflected
pair. -/
theorem latVar_eq_centred (hs : Continuous s) (β : ℝ) (a : ℝ)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos =
      (latticeSchwinger s β N a (centred s β N φ) 2
        (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re := by
  unfold latVar
  rw [latticeSchwinger_two_centred hs β a hcont hcov, latticeSchwinger_one_eq β a hcov,
    integral_reflPair, Complex.sub_re, Complex.re_ofReal_mul, re_conj_mul_self, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- `|V(f)| ≤ Var ∫‖reflPair f‖`. -/
theorem abs_latVar_le (hs : Continuous s) (β : ℝ) (a : ℝ)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    |latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos| ≤
      fieldVar s β N φ *
        ∫ x : SpacetimeN 2, ‖(reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 x‖ := by
  rw [latVar_eq_centred hs β a hcont hcov, latticeSchwinger_two_centred hs β a hcont hcov]
  exact (Complex.abs_re_le_norm _).trans
    (norm_latticeSchwinger_two_sub_le_var hs β a hcont hcov _)

/-- The centred field reads the cell when the field does. -/
lemma readsCell_centred (β : ℝ)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (x : Site4D N) (U : Link4D N → G) :
    centred s β N φ (cellRefl0 x) U = centred s β N φ x (reflLinkConfig0 U) := by
  unfold centred
  rw [hcell]

/-- **THE FUNCTIONAL IS NON-NEGATIVE** for a field that reads the cell: on a torus with
`N 0 = 2 n`, for a continuous translation-covariant field that reads the links within `r` steps,
and a test function supported in `t₀ ≤ v₀`, `|v| ≤ R` with `r a ≤ t₀` and `R + r a < n a`. -/
theorem latVar_nonneg {n : ℕ} (hN0 : N 0 = 2 * n)
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a) :
    0 ≤ latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos := by
  rw [latVar_eq_centred hs β a hcont hcov]
  exact latticeSchwinger_two_reflPair_nonneg hN0 hs hs_conj hs_inv β ha (centred s β N φ)
    (fun x ↦ (hcont x).sub continuous_const) r
    (fun x U V h ↦ by
      show φ x U - fieldMean s β N φ = φ x V - fieldMean s β N φ
      rw [hloc x U V h])
    (readsCell_centred β hcell) R hR t₀ ht₀ f hf_bdd hf_pos hlow hhigh

/-! ### The affine images of a field -/

/-- The field `c (φ − κ')`. -/
def aff (c κ' : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) : Site4D N → (Link4D N → G) → ℝ :=
  fun x U ↦ c * (φ x U - κ')

lemma readsCell_aff (c κ' : ℝ)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (x : Site4D N) (U : Link4D N → G) :
    aff c κ' φ (cellRefl0 x) U = aff c κ' φ x (reflLinkConfig0 U) := by
  unfold aff
  rw [hcell]

lemma cov_aff (c κ' : ℝ)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (x v : Site4D N) (U : Link4D N → G) :
    aff c κ' φ (x + v) (shiftConfig v U) = aff c κ' φ x U := by
  unfold aff
  rw [hcov]

lemma cont_aff (c κ' : ℝ) (hcont : ∀ x, Continuous (φ x)) (x : Site4D N) :
    Continuous (aff c κ' φ x) :=
  continuous_const.mul ((hcont x).sub continuous_const)

lemma fieldMean_aff (hs : Continuous s) (β : ℝ) (c κ' : ℝ) (hcont : ∀ x, Continuous (φ x)) :
    fieldMean s β N (aff c κ' φ) = c * (fieldMean s β N φ - κ') := by
  unfold fieldMean
  show ymExpect4D G s β N (fun U ↦ c * (φ 0 U - κ')) = _
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N c
      (fun U : Link4D N → G ↦ φ 0 U - κ'),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N (hcont 0) continuous_const,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N]

lemma centred_aff (hs : Continuous s) (β : ℝ) (c κ' : ℝ) (hcont : ∀ x, Continuous (φ x)) :
    centred s β N (aff c κ' φ) = fun x U ↦ c * centred s β N φ x U := by
  funext x U
  unfold centred
  rw [fieldMean_aff hs β c κ' hcont]
  unfold aff
  ring

lemma siteCorr_two_smul (β : ℝ) (a : ℝ) (c : ℝ) (ψ : Site4D N → (Link4D N → G) → ℝ)
    (x : SpacetimeN 2) :
    siteCorr s β N a (fun y U ↦ c * ψ y U) 2 x = c ^ 2 * siteCorr s β N a ψ 2 x := by
  rw [siteCorr_two, siteCorr_two]
  unfold pairKernel
  rw [← Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (c ^ 2)]
  congr 1
  funext U
  ring

lemma latticeSchwinger_two_smul (β : ℝ) (a : ℝ) (c : ℝ)
    (ψ : Site4D N → (Link4D N → G) → ℝ) (F : SchwartzMap (SpacetimeN 2) ℂ) :
    latticeSchwinger s β N a (fun y U ↦ c * ψ y U) 2 F =
      ((c ^ 2 : ℝ) : ℂ) * latticeSchwinger s β N a ψ 2 F := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  show F x * ((siteCorr s β N a (fun y U ↦ c * ψ y U) 2 x : ℝ) : ℂ) =
    ((c ^ 2 : ℝ) : ℂ) * (F x * ((siteCorr s β N a ψ 2 x : ℝ) : ℂ))
  rw [siteCorr_two_smul]
  push_cast
  ring

/-- **THE FUNCTIONAL OF `c (φ − κ')` IS `c² V(f)`.** -/
theorem latVar_aff (hs : Continuous s) (β : ℝ) (a : ℝ) (c κ' : ℝ)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    latVar s β N a (aff c κ' φ) R hR t₀ ht₀ f hf_bdd hf_pos =
      c ^ 2 * latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos := by
  rw [latVar_eq_centred hs β a (cont_aff c κ' hcont) (cov_aff c κ' hcov),
    latVar_eq_centred hs β a hcont hcov, centred_aff hs β c κ' hcont,
    latticeSchwinger_two_smul, Complex.re_ofReal_mul]

end Lattice

/-! ### The lattice-field block of an affine image -/

section Block

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE AFFINE IMAGE OF A FIELD OF THE BLOCK IS A FIELD OF THE BLOCK**, with the same
radius. -/
theorem latticeFieldBlock_aff (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (r_loc : ℕ → ℕ) (c κ' : ℕ → ℝ)
    (h : LatticeFieldBlock (G := G) N_lat a_lat φ_lat r_loc) :
    LatticeFieldBlock (G := G) N_lat a_lat
      (fun m x U ↦ c m * (φ_lat m x U - κ' m)) r_loc := by
  obtain ⟨hg, hcov, hr, hloc, hcont⟩ := h
  refine ⟨fun m x g U ↦ ?_, fun m x v U ↦ ?_, hr, fun m x U V hUV ↦ ?_, fun m x ↦ ?_⟩
  · show c m * (φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) - κ' m) =
      c m * (φ_lat m x U - κ' m)
    rw [hg m x g U]
  · show c m * (φ_lat m (x + v) (shiftConfig v U) - κ' m) = c m * (φ_lat m x U - κ' m)
    rw [hcov m x v U]
  · show c m * (φ_lat m x U - κ' m) = c m * (φ_lat m x V - κ' m)
    rw [hloc m x U V hUV]
  · exact continuous_const.mul ((hcont m x).sub continuous_const)

end Block

/-! ## Part 3. The limit and the floor -/

section Limit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G}

/-- The single-site variance of the lattice field of a term of the core, at the rung `m`. -/
def coreVar (Q : GroundedYangMills4DCore G L) (m : ℕ) : ℝ :=
  haveI : NeZero (Q.N_lat m) := ⟨(Q.hN_pos m).ne'⟩
  fieldVar L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m)) (Q.φ_lat m)

/-- The lattice variance functional of a term of the core, at the rung `m`. -/
def coreLatVar (Q : GroundedYangMills4DCore G L)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (m : ℕ) : ℝ :=
  haveI : NeZero (Q.N_lat m) := ⟨(Q.hN_pos m).ne'⟩
  latVar L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m)) (Q.a_lat m) (Q.φ_lat m)
    R hR t₀ ht₀ f hf_bdd hf_pos

lemma coreVar_nonneg (Q : GroundedYangMills4DCore G L) (m : ℕ) : 0 ≤ coreVar Q m := by
  have : NeZero (Q.N_lat m) := ⟨(Q.hN_pos m).ne'⟩
  exact fieldVar_nonneg L.carrier.continuous_wilsonPlaq (Q.β_lat m) (Q.φ_lat m)

/-- **THE LEFT SIDE OF `hPos_variance` IS THE LIMIT OF THE LATTICE VARIANCE FUNCTIONALS.** -/
theorem tendsto_coreLatVar (Q : GroundedYangMills4DCore G L)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    Tendsto (coreLatVar Q R hR t₀ ht₀ f hf_bdd hf_pos) atTop
      (𝓝 ((Q.schwinger 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
        ‖Q.schwinger 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2)) := by
  have h2 := Q.hLattice_origin 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)
  have h1 := Q.hLattice_origin 1 (oneOffDiag R hR f hf_bdd)
  have h2re := (Complex.continuous_re.tendsto _).comp h2
  have h1n := ((continuous_norm.tendsto _).comp h1).pow 2
  exact (h2re.sub h1n).congr fun m ↦ rfl

/-- The lattice variance functional of a term of the core is at most the single-site variance
times the integral of the modulus of the reflected pair. -/
lemma coreLatVar_le (Q : GroundedYangMills4DCore G L)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (m : ℕ) :
    coreLatVar Q R hR t₀ ht₀ f hf_bdd hf_pos m ≤
      coreVar Q m *
        ∫ x : SpacetimeN 2, ‖(reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 x‖ := by
  have : NeZero (Q.N_lat m) := ⟨(Q.hN_pos m).ne'⟩
  exact (le_abs_self _).trans
    (abs_latVar_le (s := L.carrier.wilsonPlaq) (N := cube4 (Q.N_lat m)) (φ := Q.φ_lat m)
      L.carrier.continuous_wilsonPlaq (Q.β_lat m) (Q.a_lat m) (Q.hφ_cont m)
      (Q.hφ_shift_cov m) R hR t₀ ht₀ f hf_bdd hf_pos)

/-- **THE FLOOR ON THE SINGLE-SITE VARIANCE.**  For every term of the structure the single-site
variance of the lattice field is bounded below by one positive number at all large rungs. -/
theorem variance_floor (Q : GroundedYangMills4D G L) :
    ∃ v₀ : ℝ, 0 < v₀ ∧
      ∀ᶠ m : ℕ in atTop, v₀ ≤ coreVar Q.toGroundedYangMills4DCore m := by
  obtain ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpos⟩ := Q.hPos_variance
  have hDpos : 0 < (Q.schwinger 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖Q.schwinger 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 := hpos
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (Q.schwinger 2
      (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖Q.schwinger 1 (oneOffDiag R hR f hf_bdd)‖ ^ 2 := ⟨_, rfl⟩
  rw [← hD] at hDpos
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x : SpacetimeN 2,
      ‖(reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 x‖ := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [hI]
    exact integral_nonneg fun x ↦ norm_nonneg _
  have hlim := tendsto_coreLatVar Q.toGroundedYangMills4DCore R hR t₀ ht₀ f hf_bdd hf_pos
  rw [← hD] at hlim
  have hev : ∀ᶠ m : ℕ in atTop,
      D / 2 < coreLatVar Q.toGroundedYangMills4DCore R hR t₀ ht₀ f hf_bdd hf_pos m :=
    hlim.eventually (lt_mem_nhds (by linarith))
  refine ⟨D / (2 * (I + 1)), by positivity, ?_⟩
  filter_upwards [hev] with m hm
  have hle := coreLatVar_le Q.toGroundedYangMills4DCore R hR t₀ ht₀ f hf_bdd hf_pos m
  rw [← hI] at hle
  have hv0 := coreVar_nonneg Q.toGroundedYangMills4DCore m
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Limit

/-! ## Part 4. The cell field is excluded -/

section CellField

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {s : G → ℝ} {N : Fin 4 → ℕ}

lemma one_sub_plaqUpperField (hs1 : 0 < s 1) (x : Site4D N) (U : Link4D N → G) :
    1 - plaqUpperField s x U =
      (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        (s 1 - s (plaquetteHolonomy4D U
          (if pq.1.1 = 0 then x else shiftSite4D x 0, pq)))) / (6 * s 1) := by
  unfold plaqUpperField
  have h6 : (6 : ℝ) * s 1 ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_orientedPlanes4D,
    nsmul_eq_mul, sub_div]
  congr 1
  rw [eq_div_iff h6]
  norm_num

/-- The deficit of the upper corner field is at most the sum of the deficits of the corner
fields at the site and at the site one step up the time axis. -/
lemma one_sub_plaqUpperField_le (hmax : ∀ u : G, s u ≤ s 1) (hs1 : 0 < s 1)
    (x : Site4D N) (U : Link4D N → G) :
    1 - plaqUpperField s x U ≤
      (1 - plaqSiteField s x U) + (1 - plaqSiteField s (shiftSite4D x 0) U) := by
  rw [one_sub_plaqUpperField hs1, one_sub_plaqSiteField hs1, one_sub_plaqSiteField hs1,
    ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine Finset.sum_le_sum fun pq _ ↦ ?_
  have h1 := hmax (plaquetteHolonomy4D U (x, pq))
  have h2 := hmax (plaquetteHolonomy4D U (shiftSite4D x 0, pq))
  by_cases h : pq.1.1 = 0
  · simp only [h, ↓reduceIte]
    linarith
  · simp only [h, ↓reduceIte]
    linarith

lemma abs_plaqUpperField_le_one (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    (x : Site4D N) (U : Link4D N → G) : |plaqUpperField s x U| ≤ 1 := by
  unfold plaqUpperField
  have h6 : (0 : ℝ) < 6 * s 1 := by positivity
  rw [abs_div, abs_of_pos h6, div_le_one h6]
  calc |∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          s (plaquetteHolonomy4D U (if pq.1.1 = 0 then x else shiftSite4D x 0, pq))|
      ≤ ∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
          |s (plaquetteHolonomy4D U (if pq.1.1 = 0 then x else shiftSite4D x 0, pq))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, s 1 :=
        Finset.sum_le_sum fun pq _ ↦ habs _
    _ = 6 * s 1 := by
        rw [Finset.sum_const, Finset.card_univ, card_orientedPlanes4D, nsmul_eq_mul]
        norm_num

lemma abs_plaqCellField_le_one (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    (x : Site4D N) (U : Link4D N → G) : |plaqCellField s x U| ≤ 1 := by
  unfold plaqCellField
  have h1 := abs_le.mp (abs_plaqSiteField_le_one habs hs1 x U)
  have h2 := abs_le.mp (abs_plaqUpperField_le_one habs hs1 x U)
  rw [abs_le]
  constructor <;> linarith

/-- The deficit of the cell field is at most the sum of the deficits of the corner fields at the
site and at the site one step up the time axis. -/
lemma one_sub_plaqCellField_le (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    (x : Site4D N) (U : Link4D N → G) :
    1 - plaqCellField s x U ≤
      (1 - plaqSiteField s x U) + (1 - plaqSiteField s (shiftSite4D x 0) U) := by
  have hmax : ∀ u : G, s u ≤ s 1 := fun u ↦ (le_abs_self _).trans (habs u)
  have h1 := one_sub_plaqUpperField_le hmax hs1 x U
  have h2 := abs_le.mp (abs_plaqSiteField_le_one habs hs1 x U)
  have h3 := abs_le.mp (abs_plaqSiteField_le_one habs hs1 (shiftSite4D x 0) U)
  unfold plaqCellField
  linarith

variable [∀ μ, NeZero (N μ)]

/-- The single-site variance of a field with values in `[-1, 1]`, by the expectation `δ` of its
deficit `1 − φ₀`: at most `4 δ + 2 δ²`. -/
lemma fieldVar_le_of_deficit (hs : Continuous s) (β : ℝ)
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x))
    (hbd : ∀ U : Link4D N → G, |φ 0 U| ≤ 1) :
    fieldVar s β N φ ≤ 4 * ymExpect4D G s β N (fun U ↦ 1 - φ 0 U) +
      2 * ymExpect4D G s β N (fun U ↦ 1 - φ 0 U) ^ 2 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = fieldMean s β N φ := ⟨_, rfl⟩
  have hδ : ymExpect4D G s β N (fun U ↦ 1 - φ 0 U) = 1 - κ := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N continuous_const (hcont 0),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N, hκ]
    rfl
  have c1 : Continuous (fun U : Link4D N → G ↦ (φ 0 U - κ) ^ 2) :=
    ((hcont 0).sub continuous_const).pow 2
  have c2 : Continuous (fun U : Link4D N → G ↦ 4 * (1 - φ 0 U)) :=
    continuous_const.mul (continuous_const.sub (hcont 0))
  have c3 : Continuous (fun U : Link4D N → G ↦ 4 * (1 - φ 0 U) + 2 * (1 - κ) ^ 2) :=
    c2.add continuous_const
  have hmono := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N c1 c3 (fun U ↦ by
    have hb := abs_le.mp (hbd U)
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) (by linarith : (0 : ℝ) ≤ 1 + φ 0 U),
      sq_nonneg ((1 - φ 0 U) + (1 - κ))])
  have hE : ymExpect4D G s β N (fun U ↦ 4 * (1 - φ 0 U) + 2 * (1 - κ) ^ 2) =
      4 * (1 - κ) + 2 * (1 - κ) ^ 2 := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N c2 continuous_const,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N 4
        (fun U : Link4D N → G ↦ 1 - φ 0 U),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N, hδ]
  rw [hδ]
  have hvar : fieldVar s β N φ = ymExpect4D G s β N (fun U ↦ (φ 0 U - κ) ^ 2) := by
    rw [hκ]
    rfl
  rw [hvar]
  linarith

/-- The single-site variance of the cell field, by a bound `η` of the expected deficits of the
corner field. -/
lemma fieldVar_plaqCell_le (hs : Continuous s) (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    (β : ℝ) {η : ℝ}
    (hη : ∀ x : Site4D N, ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s x U) ≤ η) :
    fieldVar s β N (fun x U ↦ plaqCellField s x U) ≤ 8 * η + 8 * η ^ 2 := by
  have hcontC : ∀ x : Site4D N, Continuous (fun U : Link4D N → G ↦ plaqCellField s x U) :=
    fun x ↦ continuous_plaqCellField hs x
  have hvar := fieldVar_le_of_deficit (N := N) hs β
    (φ := fun x U ↦ plaqCellField s x U) hcontC
    (fun U ↦ abs_plaqCellField_le_one habs hs1 0 U)
  have cD : ∀ x : Site4D N, Continuous (fun U : Link4D N → G ↦ 1 - plaqSiteField s x U) :=
    fun x ↦ continuous_const.sub (continuous_plaqSiteField hs x)
  have hδ_le : ymExpect4D G s β N (fun U ↦ 1 - plaqCellField s 0 U) ≤ 2 * η := by
    have hmono : ymExpect4D G s β N (fun U ↦ 1 - plaqCellField s 0 U) ≤
        ymExpect4D G s β N (fun U ↦ (1 - plaqSiteField s 0 U) +
          (1 - plaqSiteField s (shiftSite4D 0 0) U)) :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N
        (F := fun U : Link4D N → G ↦ 1 - plaqCellField s 0 U)
        (F' := fun U : Link4D N → G ↦ (1 - plaqSiteField s 0 U) +
          (1 - plaqSiteField s (shiftSite4D 0 0) U))
        (continuous_const.sub (hcontC 0)) ((cD 0).add (cD (shiftSite4D 0 0)))
        (fun U ↦ one_sub_plaqCellField_le habs hs1 0 U)
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N (cD 0)
      (cD (shiftSite4D 0 0))] at hmono
    have h1 := hη 0
    have h2 := hη (shiftSite4D 0 0)
    linarith
  have hδ_nonneg : 0 ≤ ymExpect4D G s β N (fun U ↦ 1 - plaqCellField s 0 U) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_nonneg G hs β N fun U ↦ by
      have hb := abs_le.mp (abs_plaqCellField_le_one habs hs1 (0 : Site4D N) U)
      linarith
  have hfun : (fun U : Link4D N → G ↦
      1 - (fun (x : Site4D N) (U : Link4D N → G) ↦ plaqCellField s x U) 0 U) =
      fun U ↦ 1 - plaqCellField s 0 U := rfl
  rw [hfun] at hvar
  nlinarith

end CellField

section CellExcluded

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE CELL FIELD IS NOT GROUNDED**: its single-site variance tends to `0` when
`β_lat → ∞`, against the floor. -/
theorem plaqCellField_not_grounded
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) :
    ¬ ∃ Q : GroundedYangMills4D G L,
      ∀ (m : ℕ) (x : Site4D (cube4 (Q.N_lat m))) (U : Link4D (cube4 (Q.N_lat m)) → G),
        Q.φ_lat m x U = plaqCellField L.carrier.wilsonPlaq x U := by
  rintro ⟨Q, hfield⟩
  have hs : Continuous L.carrier.wilsonPlaq := L.carrier.continuous_wilsonPlaq
  have habs : ∀ u : G, |L.carrier.wilsonPlaq u| ≤ L.carrier.wilsonPlaq 1 :=
    abs_wilsonPlaq_le L.carrier
  have hs1 : 0 < L.carrier.wilsonPlaq 1 := wilsonPlaq_one_pos L.carrier
  have hmax : ∀ u : G, L.carrier.wilsonPlaq u ≤ L.carrier.wilsonPlaq 1 :=
    fun u ↦ (le_abs_self _).trans (habs u)
  obtain ⟨v₀, hv₀, hfloor⟩ := variance_floor Q
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min 1 (v₀ / 32) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    exact lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := by
    rw [hηdef]
    exact min_le_left _ _
  have hη2 : η ≤ v₀ / 32 := by
    rw [hηdef]
    exact min_le_right _ _
  obtain ⟨β₀, hβ₀⟩ := plaqSiteField_deficit_le hs hmax hs1 hη
  obtain ⟨m, hm1, hm2⟩ :=
    (hfloor.and (Q.hβ_tendsto_atTop.eventually_ge_atTop β₀)).exists
  have : NeZero (Q.N_lat m) := ⟨(Q.hN_pos m).ne'⟩
  have hφ : Q.φ_lat m = fun x U ↦ plaqCellField L.carrier.wilsonPlaq x U :=
    funext fun x ↦ funext fun U ↦ hfield m x U
  have hvar : coreVar Q.toGroundedYangMills4DCore m ≤ 8 * η + 8 * η ^ 2 := by
    show fieldVar L.carrier.wilsonPlaq (Q.β_lat m) (cube4 (Q.N_lat m)) (Q.φ_lat m) ≤ _
    rw [hφ]
    exact fieldVar_plaqCell_le hs habs hs1 (Q.β_lat m)
      (fun x ↦ hβ₀ (Q.β_lat m) hm2 (cube4 (Q.N_lat m)) x)
  nlinarith

end CellExcluded

/-! ## Part 5. The normalisation -/

section SelfNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE SELF-NORMALISED FIELD** `V(f₀)^{−1/2} (φ − κ)`. -/
def selfNorm (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) : Site4D N → (Link4D N → G) → ℝ :=
  aff (1 / Real.sqrt (latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos)) (fieldMean s β N φ) φ

variable {s : G → ℝ} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
  {φ : Site4D N → (Link4D N → G) → ℝ}

/-- **THE FUNCTIONAL OF THE SELF-NORMALISED FIELD AT `f₀` IS `1`.** -/
theorem latVar_selfNorm (hs : Continuous s) (β : ℝ) (a : ℝ)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : 0 < latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos) :
    latVar s β N a (selfNorm s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos)
      R hR t₀ ht₀ f hf_bdd hf_pos = 1 := by
  unfold selfNorm
  rw [latVar_aff hs β a _ _ hcont hcov, one_div, inv_pow, Real.sq_sqrt hV.le,
    inv_mul_cancel₀ hV.ne']

/-- The self-normalised field has the mean `0`: its one-point distribution vanishes. -/
theorem latticeSchwinger_one_selfNorm (hs : Continuous s) (β : ℝ) (a : ℝ)
    (hcont : ∀ x, Continuous (φ x))
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    latticeSchwinger s β N a (selfNorm s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos) 1
      (oneOffDiag R hR f hf_bdd).1 = 0 := by
  unfold selfNorm
  rw [latticeSchwinger_one_eq β a (cov_aff _ _ hcov), fieldMean_aff hs β _ _ hcont, sub_self,
    mul_zero, Complex.ofReal_zero, mul_zero]

/-- **THE SELF-NORMALISED FAMILY HAS THE VARIANCE `1` IN THE LIMIT.**  If the lattice variance
functional of the fields at `f₀` is positive at every rung, limits `S₁`, `S₂` of the lattice
Schwinger distributions of the self-normalised fields at `f₀` and at `reflPair f₀` have
`Re S₂ − ‖S₁‖² = 1`. -/
theorem selfNormalised_variance_eq_one
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat : ℕ → ℝ) (β_lat : ℕ → ℝ)
    {s : G → ℝ} (hs : Continuous s)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hcov : ∀ (m : ℕ) (x v : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      φ_lat m (x + v) (shiftConfig v U) = φ_lat m x U)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (S₁ S₂ : ℂ)
    (h1 : Tendsto (fun m : ℕ ↦ latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos)
        1 (oneOffDiag R hR f hf_bdd).1) atTop (𝓝 S₁))
    (h2 : Tendsto (fun m : ℕ ↦ latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos)
        2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1) atTop (𝓝 S₂)) :
    S₂.re - ‖S₁‖ ^ 2 = 1 := by
  have hzero : (fun m : ℕ ↦ latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos)
      1 (oneOffDiag R hR f hf_bdd).1) = fun _ ↦ 0 :=
    funext fun m ↦ latticeSchwinger_one_selfNorm hs (β_lat m) (a_lat m) (hcont m) (hcov m)
      R hR t₀ ht₀ f hf_bdd hf_pos
  rw [hzero] at h1
  have e1 : S₁ = 0 := tendsto_nhds_unique h1 tendsto_const_nhds
  have hone : ∀ m : ℕ, (latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos)
      2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re = 1 := by
    intro m
    have hl := latVar_selfNorm hs (β_lat m) (a_lat m) (hcont m) (hcov m)
      R hR t₀ ht₀ f hf_bdd hf_pos (hV m)
    unfold latVar at hl
    rw [latticeSchwinger_one_selfNorm hs (β_lat m) (a_lat m) (hcont m) (hcov m)
      R hR t₀ ht₀ f hf_bdd hf_pos, norm_zero] at hl
    linarith
  have hre : Tendsto (fun m : ℕ ↦ (latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos)
      2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re) atTop (𝓝 S₂.re) :=
    (Complex.continuous_re.tendsto S₂).comp h2
  have hone' : (fun m : ℕ ↦ (latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos)
      2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re) = fun _ ↦ 1 := funext hone
  rw [hone'] at hre
  have e2 : S₂.re = 1 := tendsto_nhds_unique hre tendsto_const_nhds
  rw [e1, e2, norm_zero]
  norm_num

end SelfNorm

/-! ## Part 6. The renormalised images of the cell field inherit the reflection positivity -/

section Inherit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **EVERY RENORMALISED IMAGE OF THE CELL FIELD INHERITS THE REFLECTION POSITIVITY OF THE
LIMIT.**  For any constants `c m`, `κ' m`, on any schedule of even sides with `a_lat m → 0` and
`N_lat m · a_lat m → ∞`, at any couplings: a limit of the lattice two-point Schwinger
distributions of the fields `c m · (plaqCellField − κ' m)` at the reflected pair of a test
function supported at positive times has a non-negative real part. -/
theorem affPlaqCell_rp2_of_lattice_origin
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (hN_pos : ∀ m : ℕ, 0 < N_lat m) (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (c κ' : ℕ → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (S₂ : ℂ)
    (hlim : Tendsto
      (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        latticeSchwinger L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (fun x U ↦ c m * (plaqCellField L.carrier.wilsonPlaq x U - κ' m)) 2
          (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1)
      atTop (𝓝 S₂)) :
    0 ≤ S₂.re := by
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  exact rp2_of_lattice_origin N_lat hN_pos hN_even a_lat ha_pos hIR β_lat
    L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
    (fun m x U ↦ c m * (plaqCellField L.carrier.wilsonPlaq x U - κ' m)) (fun _ ↦ 1) hr
    (fun m x U V h ↦ by
      show c m * (plaqCellField L.carrier.wilsonPlaq x U - κ' m) =
        c m * (plaqCellField L.carrier.wilsonPlaq x V - κ' m)
      rw [plaqCellField_local _ x U V h])
    (fun m x ↦ continuous_const.mul
      ((continuous_plaqCellField L.carrier.continuous_wilsonPlaq x).sub continuous_const))
    (fun m x U ↦ by
      show c m * (plaqCellField L.carrier.wilsonPlaq (cellRefl0 x) U - κ' m) =
        c m * (plaqCellField L.carrier.wilsonPlaq x (reflLinkConfig0 U) - κ' m)
      rw [plaqCellField_cellRefl0 _ L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv])
    R hR t₀ ht₀ f hf_bdd hf_pos S₂ hlim

end Inherit

end

end Aperanton.ClaySpecLatticeVariance4D

#print axioms Aperanton.ClaySpecLatticeVariance4D.pair_centred
#print axioms Aperanton.ClaySpecLatticeVariance4D.abs_pair_centred_le
#print axioms Aperanton.ClaySpecLatticeVariance4D.latticeSchwinger_two_centred
#print axioms Aperanton.ClaySpecLatticeVariance4D.norm_latticeSchwinger_two_sub_le_var
#print axioms Aperanton.ClaySpecLatticeVariance4D.latVar_eq_centred
#print axioms Aperanton.ClaySpecLatticeVariance4D.latVar_nonneg
#print axioms Aperanton.ClaySpecLatticeVariance4D.abs_latVar_le
#print axioms Aperanton.ClaySpecLatticeVariance4D.latVar_aff
#print axioms Aperanton.ClaySpecLatticeVariance4D.latticeFieldBlock_aff
#print axioms Aperanton.ClaySpecLatticeVariance4D.tendsto_coreLatVar
#print axioms Aperanton.ClaySpecLatticeVariance4D.variance_floor
#print axioms Aperanton.ClaySpecLatticeVariance4D.plaqCellField_not_grounded
#print axioms Aperanton.ClaySpecLatticeVariance4D.latVar_selfNorm
#print axioms Aperanton.ClaySpecLatticeVariance4D.selfNormalised_variance_eq_one
#print axioms Aperanton.ClaySpecLatticeVariance4D.affPlaqCell_rp2_of_lattice_origin
