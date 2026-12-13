/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.CentralQuotientLocalEquiv4D
import Aperanton.ClayCompleteJaffeWittenTarget4D
import Aperanton.ClaySpecFieldAlgebra4D
import Aperanton.FaithfulRescaledCubeField4D
import Aperanton.GroundedYangMillsSimplyConnected4D
import Aperanton.IntraBlockFibreWeld4D
import Aperanton.IntraBlockHessianDecay4D
import Aperanton.LatticePlanarSquareCumulant4D
import Aperanton.NonGaussianUrsell4Bridge4D
import Aperanton.PlanarSquareUrsellAndX3Exclusion4D
import Aperanton.RescaledOffDiagShellBound4D
import Aperanton.SimpleLieSharpRateAndE8Group4D
import Aperanton.UVOctaveScales4D
import Aperanton.UVPlanarSquareCumulantDischarge4D
import Aperanton.UVPropagatorAndAnisotropySymanzik4D

/-!
# Ultraviolet Planar-Square Fourth Cumulant Weld, Multidimensional Gaussian `16`-Cycle Identity,
# OS Reflection Skewness Floor, and Turnkey Simply-Connected / Central-Quotient Synthesis in 4D

Serves `DOCS/III-COVARIANT-STAPLED-HESSIAN-AND-CONTINUUM-WALLS-4D-PREREGISTRATION.md`, §8
(`UPSW1`–`UPSW5`).

## Classical attribution (`W = 0`)

The mathematical-physics mechanisms formalized in this file are classical (`W = 0`; the
machine-checked 4D formalization in Lean 4 is what is earned here):
* K. Osterwalder & R. Schrader (1973, 1975, *Commun. Math. Phys.* 31 & 42) and J. Glimm &
  A. Jaffe (1987, *Quantum Physics*, Ch. 6 & 19): reflection positivity on polynomial field
  algebras, Cauchy–Schwarz skewness bounds, and non-Gaussian connected fourth Ursell cumulants;
* L. Isserlis (1918, *Biometrika* 12) and G. C. Wick (1950, *Phys. Rev.* 80): multidimensional
  Gaussian moment pairing and `16`-cycle connected 4-point cumulants of centered quadratic forms;
* J. C. Collins, A. Duncan & S. D. Joglekar (1977, *Phys. Rev. D* 16), D. J. Gross & F. Wilczek
  (1973), H. D. Politzer (1973), W. E. Caswell (1974), and D. R. T. Jones (1974): two-loop
  asymptotic freedom and renormalization-invariant `g^2 F^2` scaling;
* T. Bałaban (1984–1989, *Commun. Math. Phys.* 95–122): multiscale covariant block-averaging on
  compact simple Lie groups.

## What this file does not prove

* `os_refl_ursellCumulant4_lb_of_skewness_dominance` (`UPSW1b`) takes the variance floor `hv₀`,
  the reflection-diagonal comparison `h₁₃_le`, and the skewness dominance inequality `hskew`
  (`(2 + η) * c₀₂ ^ 3 ≤ s₃ ^ 2`). Those quantitative lattice correlator bounds are not proved
  here.
* `compactness_hUrsell4_lb_of_subseq_nonzero` (`UPSW1c`) takes `hoffB` and qualitative
  subsequential limit non-vanishing `hsubseq_ne` as hypotheses.
* `multidim_gauss_even_linear_moment_eq`, `multidim_gauss_pair_sq_eq`, `multidim_gauss_four_sq_eq`,
  `multidim_gauss_centred_pair_eq`, `multidim_gauss_quad_four_conn_eq`, and
  `simpleLie_gauss_quad_ursell_sixteen_cycles_and_pos` (`UPSW2`) are exact identities and lower
  bounds for multidimensional Lebesgue Gaussian integrals on `I → ℝ` with positive-definite matrix
  `Q : Matrix I I ℝ`; the curved compact Haar–Wilson measure `ymExpect4D` does not occur in them.
* `faithful_planar_square_uv_box_cumulant_asymptotic` (`UPSW3b`) takes `htrans` and `hε_jac`, and
  `iterStapled_local_transfer_to_faithful_hUrsell4_lb` (`UPSW3c`) takes `hdesc` (the `r = m - s₁`
  iterated blocking tail bound `htail`, conditional fibre cluster bounds `hfib4`, `hfib2`, and
  coarse-octave `s₁` box approximation) and `hε_jac`. Neither `hUrsell4_lb` nor `hUrsell4_lb_sc`
  is unconditionally discharged without those curved-group polymer bounds.
* `groundedYangMills4D_of_simplyConnected_twoLoopFormB` (`UPSW4c`) takes `hcold` (`swapDefect4D ≤
  1 / 80` along `twoLoopBetaSchedule`) and the bundled ultraviolet correlator hypothesis `huv`.
* `quotient_hoffB_hschw_and_hLat_af_of_cover_diff_ge2` (`UPSW4b`) and
  `unpacked_continuum_and_grounded_of_faithfulFormB_cover` (`UPSW4d`) take `hcold_faithful`
  (`swapDefect4D ≤ 1 / 80` along `faithfulTwoLoopBetaSchedule` on `[SimplyConnectedSpace G_sc]`),
  `huv_sc` (with parametric short-distance radial profile `f_af_sc : ℝ → ℝ`), and the
  amplitude-matched (`0 < ρ`, shift `Δβ_1loop : ℝ`) `2 ≤ n` quarter-box cover-to-quotient
  comparison `hsite_diff_ge2`; neither computes the numerical value of `Δβ_1loop` on curved
  backgrounds.
* Topological simple connectedness is expressed solely via `[SimplyConnectedSpace G]` /
  `[SimplyConnectedSpace G_sc]`; zero quotient-datum order-one label hypotheses appear in this
  module.
* `(UNB)` is not proved. The four-dimensional continuum mass gap is not proved.
-/

set_option autoImplicit false

namespace Aperanton.UVPlanarSquareCumulantWeld4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecEuclideanModel4D (EuclideanFields)
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.BalabanMultiscaleDescent4D
open Aperanton.SmallFieldBrascampLiebFibre4D
open Aperanton.DressedBlockedTheory4D Aperanton.IntraBlockHessianDecay4D
open Aperanton.NonGaussianUrsell4Bridge4D Aperanton.PlanarSquareUrsellAndX3Exclusion4D
open Aperanton.SuzukiEMTAndNonTrivial4D
open Aperanton.PerturbativeUVDriftCone4D
open Aperanton.TwoLoopRescaledSchedule4D Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.RescaledOffDiagShellBound4D Aperanton.ShortDistanceVarianceFloor4D
open Aperanton.FaithfulRescaledCubeField4D Aperanton.UVOctaveScales4D
open Aperanton.GroundedYangMillsSimplyConnected4D Aperanton.CentralQuotientLocalEquiv4D
open Aperanton.LatticePlanarSquareCumulant4D Aperanton.RescaledUrsell4LowerBound4D
open Aperanton.UVMultiscalePolymerDescent4D
open Aperanton.UVPropagatorAndAnisotropySymanzik4D
open Aperanton.UVPlanarSquareCumulantDischarge4D
open Aperanton.ClayCompleteJaffeWittenTarget4D

export Aperanton.FaithfulRescaledCubeField4D (faithfulRescaledCubeField faithfulRescaledCubeFam)
export Aperanton.UVOctaveScales4D (killingCouplingRatio uvOctaveScale uvCoarseSide)
export Aperanton.DressedBlockedTheory4D (multidimGaussZ integral_comp_orthogonal_mulVec)

noncomputable section

/-! ## Part 1. Division-Free Quadratic Discriminant Lemma & Reflected Test Quadruple -/

private lemma sq_le_mul_of_quad_nonneg {A B C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C) :
    B ^ 2 ≤ C * A := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · by_cases hB : B = 0
    · simp [hB]
    · have ht := hq ((A + 1) / (2 * B))
      have hmul : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
        field_simp [hB]
      linarith
  · have ht := hq (B / C)
    have hC_ne : C ≠ 0 := hC_pos.ne'
    have h1 : 0 ≤ C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) :=
      mul_nonneg hC_pos.le ht
    have h2 : C * (A - 2 * (B / C) * B + (B / C) ^ 2 * C) = C * A - B ^ 2 := by
      field_simp [hC_ne]
      ring
    linarith

private lemma euclidNormSq4_timeRefl_sub (u v : Spacetime4) :
    euclidNormSq4 (timeReflEquiv4 u - timeReflEquiv4 v) = euclidNormSq4 (u - v) := by
  rw [euclidNormSq4_eq, euclidNormSq4_eq]
  have h0 : (timeReflEquiv4 u - timeReflEquiv4 v) 0 = -(u 0 - v 0) := by
    simp [Pi.sub_apply]; ring
  have h1 : (timeReflEquiv4 u - timeReflEquiv4 v) 1 = (u - v) 1 := by
    have hne : (1 : Fin 4) ≠ 0 := by decide
    simp [Pi.sub_apply, hne]
  have h2 : (timeReflEquiv4 u - timeReflEquiv4 v) 2 = (u - v) 2 := by
    have hne : (2 : Fin 4) ≠ 0 := by decide
    simp [Pi.sub_apply, hne]
  have h3 : (timeReflEquiv4 u - timeReflEquiv4 v) 3 = (u - v) 3 := by
    have hne : (3 : Fin 4) ≠ 0 := by decide
    simp [Pi.sub_apply, hne]
  rw [h0, h1, h2, h3]
  simp only [Pi.sub_apply]
  ring

private lemma pos_refl_sep_sq {t₀ : ℝ} (ht₀ : 0 < t₀) {u v : Spacetime4}
    (hu : t₀ ≤ u 0) (hv : t₀ ≤ (timeReflEquiv4 v) 0) :
    (2 * t₀) ^ 2 ≤ euclidNormSq4 (u - v) := by
  have hv0 : v 0 ≤ -t₀ := by
    rw [timeRefl_apply] at hv
    simp only [↓reduceIte] at hv
    linarith
  have hdiff : 2 * t₀ ≤ u 0 - v 0 := by linarith
  have h0_nn : 0 ≤ 2 * t₀ := by positivity
  rw [euclidNormSq4_eq]
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]

/-- Pairwise separated four-point test quadruple `(x₀, x₁, symRefl x₀, symRefl x₁)` formed from
    any two `δ₀₁`-separated positive-time symbols `x₀, x₁ : Sym` supported in
    `{v | t₀ ≤ v 0 ∧ |v| ≤ R}`. -/
def osReflQuadruple4D (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ}
    (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v)) :
    SeparatedTestQuadruple4D where
  δ := min δ₀₁ (2 * t₀)
  R := R
  hδ := lt_min hδ₀₁ (by positivity)
  hR := hR
  f := ![x₀.1, x₁.1, (symRefl x₀).1, (symRefl x₁).1]
  hf_bdd := fun k v hv ↦ by
    fin_cases k
    · exact hbdd₀ v hv
    · exact hbdd₁ v hv
    · exact reflFn_bdd hbdd₀ v hv
    · exact reflFn_bdd hbdd₁ v hv
  hf_sep := fun i j hij u v hu hv ↦ by
    have hδ_nn : 0 ≤ min δ₀₁ (2 * t₀) := (lt_min hδ₀₁ (by positivity)).le
    have hle_d : (min δ₀₁ (2 * t₀)) ^ 2 ≤ δ₀₁ ^ 2 :=
      pow_le_pow_left₀ hδ_nn (min_le_left _ _) 2
    have hle_t : (min δ₀₁ (2 * t₀)) ^ 2 ≤ (2 * t₀) ^ 2 :=
      pow_le_pow_left₀ hδ_nn (min_le_right _ _) 2
    have hsym_norm : ∀ a b : Spacetime4, euclidNormSq4 (a - b) = euclidNormSq4 (b - a) := by
      intro a b
      rw [euclidNormSq4_eq, euclidNormSq4_eq]
      simp only [Pi.sub_apply]
      ring
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hle_d.trans (hsep₀₁ u v hu hv)
    · exact hle_t.trans (pos_refl_sep_sq ht₀ (hpos₀ u hu) (hpos₀ _ hv))
    · exact hle_t.trans (pos_refl_sep_sq ht₀ (hpos₀ u hu) (hpos₁ _ hv))
    · rw [hsym_norm]
      exact hle_d.trans (hsep₀₁ v u hv hu)
    · exact (hij rfl).elim
    · exact hle_t.trans (pos_refl_sep_sq ht₀ (hpos₁ u hu) (hpos₀ _ hv))
    · exact hle_t.trans (pos_refl_sep_sq ht₀ (hpos₁ u hu) (hpos₁ _ hv))
    · rw [hsym_norm]
      exact hle_t.trans (pos_refl_sep_sq ht₀ (hpos₀ v hv) (hpos₀ _ hu))
    · rw [hsym_norm]
      exact hle_t.trans (pos_refl_sep_sq ht₀ (hpos₁ v hv) (hpos₀ _ hu))
    · exact (hij rfl).elim
    · have h23 := hsep₀₁ (timeReflEquiv4 u) (timeReflEquiv4 v) hu hv
      rw [euclidNormSq4_timeRefl_sub] at h23
      exact hle_d.trans h23
    · rw [hsym_norm]
      exact hle_t.trans (pos_refl_sep_sq ht₀ (hpos₀ v hv) (hpos₁ _ hu))
    · rw [hsym_norm]
      exact hle_t.trans (pos_refl_sep_sq ht₀ (hpos₁ v hv) (hpos₁ _ hu))
    · have h32 := hsep₀₁ (timeReflEquiv4 v) (timeReflEquiv4 u) hv hu
      rw [euclidNormSq4_timeRefl_sub, hsym_norm] at h32
      exact hle_d.trans h32
    · exact (hij rfl).elim

/-! ## Part 2. Non-Perturbative OS Polynomial Skewness-to-`ursellCumulant4` Inequality -/

section LatticeOSSkewnessFloor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private lemma latS_one_eq_zero_of_zero_mean {s : G → ℝ} (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hzero : ∀ x, ymExpect4D G s β N (φ x) = 0)
    (F : OffDiagSchwartzSubmodule 1) :
    latS s β N a φ 1 F = 0 := by
  rw [latS_apply, latticeSchwinger_apply_siteCorr]
  have hsc : ∀ x : SpacetimeN 1, siteCorr s β N a φ 1 x = 0 := fun x ↦ by
    have hp : (fun U : Link4D N → G ↦ ∏ i : Fin 1, φ (idxSite N (cellIdx a 1 x i)) U) =
        φ (idxSite N (cellIdx a 1 x 0)) := by
      funext U; exact Fin.prod_univ_one _
    change ymExpect4D G s β N (fun U ↦ ∏ i : Fin 1, φ (idxSite N (cellIdx a 1 x i)) U) = 0
    rw [hp, hzero]
  simp only [hsc, Complex.ofReal_zero, mul_zero, integral_zero]

private lemma rungEv_X_eq_zero_of_zero_mean {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x))
    (hzero : ∀ x, ymExpect4D G s β N (φ x) = 0)
    (y : Sym) :
    rungEv N a φ s β (MvPolynomial.X y) = 0 := by
  obtain ⟨R, hR, hb⟩ := y.2.2
  have h1 := rungEv_prod_X (N := N) (a := a) (φ := φ) hs β hcont 1 (fun _ ↦ y) R hR (fun _ ↦ hb)
  have hp : (∏ _k : Fin 1, (MvPolynomial.X y : MvPolynomial Sym ℝ)) = MvPolynomial.X y :=
    Fin.prod_univ_one _
  rw [hp] at h1
  let F₁ : OffDiagSchwartzSubmodule 1 :=
    ⟨schwartzProdOfCpt 1 R (fun _ ↦ y.1) hR (fun _ ↦ hb),
     ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ y.1) one_pos hR (fun _ ↦ hb)
       (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩
  have hz : latticeSchwinger s β N a φ 1 F₁.1 = 0 := by
    rw [← latS_apply]
    exact latS_one_eq_zero_of_zero_mean β N a hzero F₁
  rw [hz] at h1
  exact Complex.ofReal_eq_zero.mp h1

private lemma rungEv_sub {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x))
    (p q : MvPolynomial Sym ℝ) :
    rungEv N a φ s β (p - q) = rungEv N a φ s β p - rungEv N a φ s β q := by
  have h : p - q = p + (-1 : ℝ) • q := by
    rw [MvPolynomial.smul_eq_C_mul]
    simp [sub_eq_add_neg]
  rw [h, rungEv_add hs β hcont, rungEv_smul]
  ring

private lemma rungEv_C_eq {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
    {φ : Site4D N → (Link4D N → G) → ℝ} (c : ℝ) :
    rungEv N a φ s β (MvPolynomial.C c) = c := by
  have h : (MvPolynomial.C c : MvPolynomial Sym ℝ) = c • (1 : MvPolynomial Sym ℝ) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [h, rungEv_smul, rungEv_one hs β, mul_one]

private lemma rungEv_C_mul {s : G → ℝ} (β : ℝ)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
    {φ : Site4D N → (Link4D N → G) → ℝ} (c : ℝ) (p : MvPolynomial Sym ℝ) :
    rungEv N a φ s β (MvPolynomial.C c * p) = c * rungEv N a φ s β p := by
  rw [← MvPolynomial.smul_eq_C_mul, rungEv_smul]

/-- Canonical three-slot embedding `Fin 3 ↪ Fin 4` selecting `(0, 1, 2)`. -/
def quadEmb012 : Fin 3 ↪ Fin 4 :=
  ⟨![0, 1, 2], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

/-- **UPSW1a (`os_refl_skewness_sq_le_ursellCumulant4`):**
    Exact non-perturbative Osterwalder-Schrader polynomial reflection-positivity bound on
    `ymExpect4D`: for any continuous zero-mean `r`-local `cellRefl0`-covariant site observable `φ`
    on an even-time torus `N 0 = 2 * n` (`(r : ℝ) * a ≤ t₀`, `R + (r : ℝ) * a < (n : ℝ) * a`),
    evaluating `rungEv_refl_mul_self_nonneg` on linear and quadratic polynomials in `(x₀, x₁)`
    establishes:
    1. `0 ≤ c₀₂`, `0 ≤ c₁₃`, and `c₀₃ ^ 2 ≤ c₀₂ * c₁₃`;
    2. `s₃ ^ 2 ≤ c₀₂ * ((ursellCumulant4 (latS s β N a φ) T_refl).re + c₀₂ * c₁₃ + c₀₃ ^ 2)`,
       where `s₃` is the 3-point smeared correlation on `(x₀, x₁, symRefl x₀)`. -/
theorem os_refl_skewness_sq_le_ursellCumulant4
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x))
    (hzero : ∀ x, ymExpect4D G s β N (φ x) = 0)
    (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ}
    (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a) :
    let T_refl := osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁
    let S_lat := latS s β N a φ
    let c₀₂ := (S_lat 2 (T_refl.subProd (quadEmb2 0 2 (by decide)))).re
    let c₁₃ := (S_lat 2 (T_refl.subProd (quadEmb2 1 3 (by decide)))).re
    let c₀₃ := (S_lat 2 (T_refl.subProd (quadEmb2 0 3 (by decide)))).re
    let s₃ := (S_lat 3 (T_refl.subProd quadEmb012)).re
    0 ≤ c₀₂ ∧
    0 ≤ c₁₃ ∧
    c₀₃ ^ 2 ≤ c₀₂ * c₁₃ ∧
    s₃ ^ 2 ≤ c₀₂ * ((ursellCumulant4 S_lat T_refl).re + c₀₂ * c₁₃ + c₀₃ ^ 2) := by
  intro T_refl S_lat c₀₂ c₁₃ c₀₃ s₃
  let xSym : Fin 2 → Sym := ![x₀, x₁]
  let ySym : Fin 4 → Sym := ![x₀, x₁, symRefl x₀, symRefl x₁]
  have hy_f : ∀ k : Fin 4, (ySym k).1 = T_refl.f k := by
    intro k; fin_cases k <;> rfl
  have hbdd_sym : ∀ (k : Fin 2) (v : Spacetime4), (xSym k).1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
    intro k; fin_cases k
    · exact hbdd₀
    · exact hbdd₁
  have hpos_sym : ∀ (k : Fin 2) (v : Spacetime4), (xSym k).1 v ≠ 0 → t₀ ≤ v 0 := by
    intro k; fin_cases k
    · exact hpos₀
    · exact hpos₁
  have hrp : ∀ q : MvPolynomial (Fin 2) ℝ,
      0 ≤ rungEv N a φ s β
        (MvPolynomial.rename symRefl (MvPolynomial.rename xSym q) * MvPolynomial.rename xSym q) :=
    rungEv_refl_mul_self_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcell
      xSym hR hbdd_sym hpos_sym hlow hhigh
  -- Connect `S_lat m (T_refl.subProd ι)` directly to `rungEv` on monomials
  have hsub_ev : ∀ {m : ℕ} (ι : Fin m ↪ Fin 4),
      S_lat m (T_refl.subProd ι) =
        ((rungEv N a φ s β (∏ k : Fin m, MvPolynomial.X (ySym (ι k))) : ℝ) : ℂ) := by
    intro m ι
    rw [rungEv_prod_X (N := N) (a := a) (φ := φ) hs β hcont m (fun k ↦ ySym (ι k)) R hR
      (fun k v hv ↦ T_refl.hf_bdd (ι k) v (by rwa [← hy_f (ι k)]))]
    dsimp only [S_lat, SeparatedTestQuadruple4D.subProd]
    rw [latS_apply]
    congr 1
    ext x
    simp only [schwartzProdOfCpt_apply, hy_f]
  let P₀ : MvPolynomial Sym ℝ := MvPolynomial.X x₀
  let P₁ : MvPolynomial Sym ℝ := MvPolynomial.X x₁
  let P₂ : MvPolynomial Sym ℝ := MvPolynomial.X (symRefl x₀)
  let P₃ : MvPolynomial Sym ℝ := MvPolynomial.X (symRefl x₁)
  set e₀₁ := rungEv N a φ s β (P₀ * P₁)
  set e₀₂ := rungEv N a φ s β (P₀ * P₂)
  set e₀₃ := rungEv N a φ s β (P₀ * P₃)
  set e₁₂ := rungEv N a φ s β (P₁ * P₂)
  set e₁₃ := rungEv N a φ s β (P₁ * P₃)
  set e₂₃ := rungEv N a φ s β (P₂ * P₃)
  set e₀₁₂ := rungEv N a φ s β (P₀ * P₁ * P₂)
  set e₀₁₂₃ := rungEv N a φ s β (P₀ * P₁ * P₂ * P₃)
  have hc₀₂_eq : c₀₂ = e₀₂ := by
    dsimp only [c₀₂, e₀₂]; rw [hsub_ev, Complex.ofReal_re, Fin.prod_univ_two]; rfl
  have hc₁₃_eq : c₁₃ = e₁₃ := by
    dsimp only [c₁₃, e₁₃]; rw [hsub_ev, Complex.ofReal_re, Fin.prod_univ_two]; rfl
  have hc₀₃_eq : c₀₃ = e₀₃ := by
    dsimp only [c₀₃, e₀₃]; rw [hsub_ev, Complex.ofReal_re, Fin.prod_univ_two]; rfl
  have hs₃_eq : s₃ = e₀₁₂ := by
    dsimp only [s₃, e₀₁₂]
    rw [hsub_ev, Complex.ofReal_re, Fin.prod_univ_three]
    congr 1
  -- Polynomial reflection identities via `rungEv_refl`
  have he₂₃_eq : e₂₃ = e₀₁ := by
    dsimp only [e₂₃, e₀₁]
    rw [← rungEv_refl hs_conj hs_inv β ha hcell (P₀ * P₁)]
    simp only [P₀, P₁, P₂, P₃, map_mul, MvPolynomial.rename_X]
  have he₁₂_eq : e₁₂ = e₀₃ := by
    dsimp only [e₁₂, e₀₃]
    rw [← rungEv_refl hs_conj hs_inv β ha hcell (P₀ * P₃)]
    have hmul : MvPolynomial.rename symRefl (P₀ * P₃) = P₁ * P₂ := by
      simp only [P₀, P₁, P₂, P₃, map_mul, MvPolynomial.rename_X, symRefl_symRefl]
      ring
    rw [hmul]
  have he₂₃₀_eq : rungEv N a φ s β (P₂ * P₃ * P₀) = e₀₁₂ := by
    dsimp only [e₀₁₂]
    rw [← rungEv_refl hs_conj hs_inv β ha hcell (P₀ * P₁ * P₂)]
    simp only [P₀, P₁, P₂, P₃, map_mul, MvPolynomial.rename_X, symRefl_symRefl]
  -- Evaluate `(ursellCumulant4 S_lat T_refl).re` via `ursellCumulant4_eq_of_one_eq_zero`
  have hurs_re : (ursellCumulant4 S_lat T_refl).re =
      e₀₁₂₃ - e₀₁ ^ 2 - e₀₂ * e₁₃ - e₀₃ ^ 2 := by
    rw [ursellCumulant4_eq_of_one_eq_zero S_lat
      (latS_one_eq_zero_of_zero_mean β N a hzero) T_refl]
    rw [hsub_ev, hsub_ev, hsub_ev, hsub_ev, hsub_ev, hsub_ev, hsub_ev]
    have p4 : (∏ k : Fin 4, MvPolynomial.X (ySym (Function.Embedding.refl (Fin 4) k))) =
        P₀ * P₁ * P₂ * P₃ := by
      simp [Fin.prod_univ_four, ySym, P₀, P₁, P₂, P₃]
    have p01 : (∏ k : Fin 2, MvPolynomial.X (ySym (quadEmb2 0 1 (by decide) k))) = P₀ * P₁ := by
      rw [Fin.prod_univ_two]; rfl
    have p23 : (∏ k : Fin 2, MvPolynomial.X (ySym (quadEmb2 2 3 (by decide) k))) = P₂ * P₃ := by
      rw [Fin.prod_univ_two]; rfl
    have p02 : (∏ k : Fin 2, MvPolynomial.X (ySym (quadEmb2 0 2 (by decide) k))) = P₀ * P₂ := by
      rw [Fin.prod_univ_two]; rfl
    have p13 : (∏ k : Fin 2, MvPolynomial.X (ySym (quadEmb2 1 3 (by decide) k))) = P₁ * P₃ := by
      rw [Fin.prod_univ_two]; rfl
    have p03 : (∏ k : Fin 2, MvPolynomial.X (ySym (quadEmb2 0 3 (by decide) k))) = P₀ * P₃ := by
      rw [Fin.prod_univ_two]; rfl
    have p12 : (∏ k : Fin 2, MvPolynomial.X (ySym (quadEmb2 1 2 (by decide) k))) = P₁ * P₂ := by
      rw [Fin.prod_univ_two]; rfl
    rw [p4, p01, p23, p02, p13, p03, p12]
    change ((e₀₁₂₃ : ℂ) - (e₀₁ : ℂ) * (e₂₃ : ℂ) -
      (e₀₂ : ℂ) * (e₁₃ : ℂ) - (e₀₃ : ℂ) * (e₁₂ : ℂ)).re = _
    rw [he₂₃_eq, he₁₂_eq]
    norm_cast
    ring
  -- Linear OS reflection positivity: `0 ≤ e₀₂`, `0 ≤ e₁₃`, and `e₀₃ ^ 2 ≤ e₀₂ * e₁₃`
  have he₀₂_nn : 0 ≤ e₀₂ := by
    have h := hrp (MvPolynomial.X 0)
    have hp : MvPolynomial.rename symRefl (MvPolynomial.rename xSym (MvPolynomial.X 0)) *
        MvPolynomial.rename xSym (MvPolynomial.X 0) = P₀ * P₂ := by
      simp [xSym, P₀, P₂]; ring
    rwa [hp] at h
  have he₁₃_nn : 0 ≤ e₁₃ := by
    have h := hrp (MvPolynomial.X 1)
    have hp : MvPolynomial.rename symRefl (MvPolynomial.rename xSym (MvPolynomial.X 1)) *
        MvPolynomial.rename xSym (MvPolynomial.X 1) = P₁ * P₃ := by
      simp [xSym, P₁, P₃]; ring
    rwa [hp] at h
  have hcs : e₀₃ ^ 2 ≤ e₀₂ * e₁₃ := by
    have h := sq_le_mul_of_quad_nonneg (A := e₀₂) (B := e₀₃) (C := e₁₃) he₁₃_nn fun t ↦ by
      have hr := hrp (MvPolynomial.X 0 - MvPolynomial.C t * MvPolynomial.X 1)
      have hp : MvPolynomial.rename symRefl
            (MvPolynomial.rename xSym (MvPolynomial.X 0 - MvPolynomial.C t * MvPolynomial.X 1)) *
          MvPolynomial.rename xSym (MvPolynomial.X 0 - MvPolynomial.C t * MvPolynomial.X 1) =
          (P₀ * P₂ - MvPolynomial.C t * (P₀ * P₃ + P₁ * P₂)) +
            MvPolynomial.C (t ^ 2) * (P₁ * P₃) := by
        simp [xSym, P₀, P₁, P₂, P₃, map_pow]
        ring
      rw [hp, rungEv_add hs β hcont, rungEv_sub hs β hcont,
        rungEv_C_mul β t, rungEv_add hs β hcont, rungEv_C_mul β (t ^ 2)] at hr
      change 0 ≤ (e₀₂ - t * (e₀₃ + e₁₂)) + t ^ 2 * e₁₃ at hr
      rw [he₁₂_eq] at hr
      linarith
    linarith
  -- Quadratic OS reflection positivity: `e₀₁₂ ^ 2 ≤ e₀₂ * (e₀₁₂₃ - e₀₁ ^ 2)`
  have hskew : e₀₁₂ ^ 2 ≤ e₀₂ * (e₀₁₂₃ - e₀₁ ^ 2) := by
    refine sq_le_mul_of_quad_nonneg (A := e₀₁₂₃ - e₀₁ ^ 2) (B := e₀₁₂) (C := e₀₂) he₀₂_nn fun t ↦ ?_
    let q : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C e₀₁ - MvPolynomial.C t * MvPolynomial.X 0
    have hr := hrp q
    have hp : MvPolynomial.rename symRefl (MvPolynomial.rename xSym q) *
          MvPolynomial.rename xSym q =
        ((((P₀ * P₁ * P₂ * P₃ - MvPolynomial.C e₀₁ * (P₀ * P₁ + P₂ * P₃)) +
              MvPolynomial.C (e₀₁ ^ 2)) -
            MvPolynomial.C t * (P₂ * P₃ * P₀ + P₀ * P₁ * P₂)) +
          MvPolynomial.C (e₀₁ * t) * (P₀ + P₂)) +
        MvPolynomial.C (t ^ 2) * (P₀ * P₂) := by
      simp [q, xSym, P₀, P₁, P₂, P₃, map_mul, map_pow]
      ring
    rw [hp,
      rungEv_add hs β hcont, rungEv_add hs β hcont, rungEv_sub hs β hcont,
      rungEv_add hs β hcont, rungEv_sub hs β hcont,
      rungEv_C_mul β e₀₁, rungEv_add hs β hcont,
      rungEv_C_eq hs β (e₀₁ ^ 2),
      rungEv_C_mul β t, rungEv_add hs β hcont,
      rungEv_C_mul β (e₀₁ * t), rungEv_add hs β hcont,
      rungEv_C_mul β (t ^ 2),
      rungEv_X_eq_zero_of_zero_mean hs β N a hcont hzero x₀,
      rungEv_X_eq_zero_of_zero_mean hs β N a hcont hzero (symRefl x₀),
      he₂₃₀_eq] at hr
    change 0 ≤ ((((e₀₁₂₃ - e₀₁ * (e₀₁ + e₂₃)) + e₀₁ ^ 2) - t * (e₀₁₂ + e₀₁₂)) +
        e₀₁ * t * (0 + 0)) + t ^ 2 * e₀₂ at hr
    rw [he₂₃_eq] at hr
    linarith
  rw [hc₀₂_eq, hc₁₃_eq, hc₀₃_eq, hs₃_eq, hurs_re]
  refine ⟨he₀₂_nn, he₁₃_nn, hcs, ?_⟩
  have hid : (e₀₁₂₃ - e₀₁ ^ 2 - e₀₂ * e₁₃ - e₀₃ ^ 2) + e₀₂ * e₁₃ + e₀₃ ^ 2 =
      e₀₁₂₃ - e₀₁ ^ 2 := by ring
  rwa [hid]

/-- **UPSW1b (`os_refl_ursellCumulant4_lb_of_skewness_dominance`):**
    Immediate lower-bound corollary of `os_refl_skewness_sq_le_ursellCumulant4`: whenever
    `0 < v₀ ≤ c₀₂`, `c₁₃ ≤ c₀₂`, and `(2 + η) * c₀₂ ^ 3 ≤ s₃ ^ 2` (`0 < η`), the connected 4-point
    cumulant satisfies `η * v₀ ^ 2 ≤ (ursellCumulant4 S_lat T_refl).re ≤ ‖ursellCumulant4 ...‖`
    with zero 4-point disconnected subtraction estimates. -/
theorem os_refl_ursellCumulant4_lb_of_skewness_dominance
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ} (hN0 : N 0 = 2 * n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    {φ : Site4D N → (Link4D N → G) → ℝ}
    (hcont : ∀ x, Continuous (φ x))
    (hzero : ∀ x, ymExpect4D G s β N (φ x) = 0)
    (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (x₀ x₁ : Sym) {R t₀ δ₀₁ : ℝ}
    (hR : 0 < R) (ht₀ : 0 < t₀) (hδ₀₁ : 0 < δ₀₁)
    (hbdd₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hbdd₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos₀ : ∀ v : Spacetime4, x₀.1 v ≠ 0 → t₀ ≤ v 0)
    (hpos₁ : ∀ v : Spacetime4, x₁.1 v ≠ 0 → t₀ ≤ v 0)
    (hsep₀₁ : ∀ u v : Spacetime4, x₀.1 u ≠ 0 → x₁.1 v ≠ 0 →
      δ₀₁ ^ 2 ≤ euclidNormSq4 (u - v))
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a)
    {v₀ η : ℝ} (hv₀ : 0 < v₀) (hη : 0 < η)
    (hc_lo : v₀ ≤ ((latS s β N a φ) 2
      ((osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁).subProd
        (quadEmb2 0 2 (by decide)))).re)
    (hc_sym : ((latS s β N a φ) 2
      ((osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁).subProd
        (quadEmb2 1 3 (by decide)))).re ≤
      ((latS s β N a φ) 2
        ((osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁).subProd
          (quadEmb2 0 2 (by decide)))).re)
    (hskew_dom : (2 + η) *
        (((latS s β N a φ) 2
          ((osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁).subProd
            (quadEmb2 0 2 (by decide)))).re) ^ 3 ≤
      (((latS s β N a φ) 3
        ((osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁).subProd
          quadEmb012)).re) ^ 2) :
    let T_refl := osReflQuadruple4D x₀ x₁ hR ht₀ hδ₀₁ hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁
    let S_lat := latS s β N a φ
    0 < η * v₀ ^ 2 ∧
    η * v₀ ^ 2 ≤ (ursellCumulant4 S_lat T_refl).re ∧
    η * v₀ ^ 2 ≤ ‖ursellCumulant4 S_lat T_refl‖ := by
  intro T_refl S_lat
  obtain ⟨hc₀₂_nn, _, hcs, hmain⟩ := os_refl_skewness_sq_le_ursellCumulant4
    hN0 hs hs_conj hs_inv β ha hcont hzero r hloc hcell x₀ x₁ hR ht₀ hδ₀₁
    hbdd₀ hbdd₁ hpos₀ hpos₁ hsep₀₁ hlow hhigh
  set c₀₂ := (S_lat 2 (T_refl.subProd (quadEmb2 0 2 (by decide)))).re
  set c₁₃ := (S_lat 2 (T_refl.subProd (quadEmb2 1 3 (by decide)))).re
  set c₀₃ := (S_lat 2 (T_refl.subProd (quadEmb2 0 3 (by decide)))).re
  set u4 := (ursellCumulant4 S_lat T_refl).re
  have hc₀₂_pos : 0 < c₀₂ := lt_of_lt_of_le hv₀ hc_lo
  have hprod_le : c₀₂ * c₁₃ ≤ c₀₂ ^ 2 := by nlinarith
  have hc₀₃_le : c₀₃ ^ 2 ≤ c₀₂ ^ 2 := hcs.trans hprod_le
  have hmul_u4 : η * c₀₂ ^ 3 ≤ c₀₂ * u4 := by
    have h1 : (2 + η) * c₀₂ ^ 3 ≤ c₀₂ * (u4 + 2 * c₀₂ ^ 2) := by
      calc (2 + η) * c₀₂ ^ 3
          ≤ c₀₂ * (u4 + c₀₂ * c₁₃ + c₀₃ ^ 2) := hskew_dom.trans hmain
        _ ≤ c₀₂ * (u4 + 2 * c₀₂ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hc₀₂_nn
    linarith
  have hu4_ge_c : η * c₀₂ ^ 2 ≤ u4 := by
    have hrew : η * c₀₂ ^ 3 = c₀₂ * (η * c₀₂ ^ 2) := by ring
    rw [hrew] at hmul_u4
    exact le_of_mul_le_mul_left hmul_u4 hc₀₂_pos
  have hv_sq : v₀ ^ 2 ≤ c₀₂ ^ 2 := pow_le_pow_left₀ hv₀.le hc_lo 2
  have hu4_ge : η * v₀ ^ 2 ≤ u4 := by
    calc η * v₀ ^ 2 ≤ η * c₀₂ ^ 2 := mul_le_mul_of_nonneg_left hv_sq hη.le
      _ ≤ u4 := hu4_ge_c
  refine ⟨by positivity, hu4_ge, ?_⟩
  exact hu4_ge.trans ((le_abs_self u4).trans (Complex.abs_re_le_norm _))

/-- **UPSW1c (`compactness_hUrsell4_lb_of_subseq_nonzero`):**
    Quantitative-from-qualitative compactness upgrade on balls: under quarter-box off-diagonal
    shell bounds `hoffB`, if for a separated test quadruple `T₀` every subsequential Euclidean
    limit `S` of `latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)` satisfies
    `ursellCumulant4 S T₀ ≠ 0`, then there exists `δ4 > 0` such that
    `∀ᶠ m in atTop, δ4 ≤ ‖ursellCumulant4 (latS ...) T₀‖`. -/
theorem compactness_hUrsell4_lb_of_subseq_nonzero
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
      φ_lat m (cellRefl0 x) U = φ_lat m x (reflLinkConfig0 U))
    (ρ_lat : ℕ → ℝ) (hρ : Tendsto ρ_lat atTop atTop)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoffB : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ, x ∈ ballN n (ρ_lat m) →
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))))
    (T₀ : SeparatedTestQuadruple4D)
    (hsubseq_ne : ∀ (ν : ℕ → ℕ), StrictMono ν →
      ∀ (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ),
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦
            latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
              (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F))) →
        ursellCumulant4 S T₀ ≠ 0) :
    ∃ δ4 : ℝ, 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)) T₀‖ := by
  by_contra hnot
  push Not at hnot
  have hex_step : ∀ (j bound : ℕ), ∃ m : ℕ, bound < m ∧
      ‖ursellCumulant4 (latS s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)) T₀‖ <
        1 / ((j : ℝ) + 1) := by
    intro j bound
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨m, hm_ge, hm_lt⟩ := Filter.frequently_atTop.mp (hnot _ hpos) (bound + 1)
    exact ⟨m, Nat.lt_of_succ_le hm_ge, hm_lt⟩
  choose nextM hnextM_gt hnextM_lt using hex_step
  let m_bad : ℕ → ℕ := Nat.rec (nextM 0 0) (fun j prev ↦ nextM (j + 1) prev)
  have hm_bad_strict : StrictMono m_bad :=
    strictMono_nat_of_lt_succ fun j ↦ hnextM_gt (j + 1) (m_bad j)
  have hm_bad_small : ∀ j : ℕ,
      ‖ursellCumulant4
        (latS s (β_lat (m_bad j)) (cube4 (N_lat (m_bad j)))
          (a_lat (m_bad j)) (φ_lat (m_bad j))) T₀‖ < 1 / ((j : ℝ) + 1) := by
    intro j
    cases j with
    | zero => exact hnextM_lt 0 0
    | succ j' => exact hnextM_lt (j' + 1) (m_bad j')
  obtain ⟨μ, hμ, S, hconv, -⟩ := exists_subseq_offDiag_euclidean_limit_ball
    (fun j ↦ N_lat (m_bad j)) (fun j ↦ hN_even (m_bad j))
    (fun j ↦ a_lat (m_bad j)) (fun j ↦ ha_pos (m_bad j))
    (ha_zero.comp hm_bad_strict.tendsto_atTop)
    (hIR.comp hm_bad_strict.tendsto_atTop)
    (fun j ↦ β_lat (m_bad j)) hs hs_conj hs_inv
    (fun j ↦ φ_lat (m_bad j)) (fun j ↦ r_loc (m_bad j))
    (hr.comp hm_bad_strict.tendsto_atTop)
    (fun j ↦ hloc (m_bad j)) (fun j ↦ hcont (m_bad j))
    (fun j ↦ hcov (m_bad j)) (fun j ↦ hcell (m_bad j))
    (fun j ↦ ρ_lat (m_bad j)) (hρ.comp hm_bad_strict.tendsto_atTop)
    C₀ hC₀ (fun n {_} hδ ↦ hm_bad_strict.tendsto_atTop.eventually (hoffB n hδ))
  let ν : ℕ → ℕ := fun k ↦ m_bad (μ k)
  have hν : StrictMono ν := hm_bad_strict.comp hμ
  have hS_ne : ursellCumulant4 S T₀ ≠ 0 := hsubseq_ne ν hν S hconv
  let S_sub : ℕ → ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ :=
    fun k ↦ latS s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k))
  have hlim_u : Tendsto (fun k : ℕ ↦ ursellCumulant4 (S_sub k) T₀)
      atTop (𝓝 (ursellCumulant4 S T₀)) := by
    unfold ursellCumulant4 ursellPoly4
    have c1 : ∀ a : Fin 1 ↪ Fin 4,
        Tendsto (fun k : ℕ ↦ S_sub k 1 (T₀.subProd a)) atTop (𝓝 (S 1 (T₀.subProd a))) :=
      fun a ↦ hconv 1 (T₀.subProd a)
    have c2 : ∀ a : Fin 2 ↪ Fin 4,
        Tendsto (fun k : ℕ ↦ S_sub k 2 (T₀.subProd a)) atTop (𝓝 (S 2 (T₀.subProd a))) :=
      fun a ↦ hconv 2 (T₀.subProd a)
    have c3 : ∀ a : Fin 3 ↪ Fin 4,
        Tendsto (fun k : ℕ ↦ S_sub k 3 (T₀.subProd a)) atTop (𝓝 (S 3 (T₀.subProd a))) :=
      fun a ↦ hconv 3 (T₀.subProd a)
    have c4 : Tendsto (fun k : ℕ ↦ S_sub k 4 (T₀.subProd (Function.Embedding.refl (Fin 4))))
        atTop (𝓝 (S 4 (T₀.subProd (Function.Embedding.refl (Fin 4))))) :=
      hconv 4 (T₀.subProd (Function.Embedding.refl (Fin 4)))
    refine (((c4.sub (((c2 _).mul (c2 _)).add ((c2 _).mul (c2 _)) |>.add ((c2 _).mul (c2 _)))).sub
      ((((c1 _).mul (c3 _)).add ((c1 _).mul (c3 _))).add ((c1 _).mul (c3 _)) |>.add
        ((c1 _).mul (c3 _)))).add
      (tendsto_const_nhds.mul
        ((((((c1 _).mul (c1 _)).mul (c2 _)).add (((c1 _).mul (c1 _)).mul (c2 _))).add
          (((c1 _).mul (c1 _)).mul (c2 _)) |>.add (((c1 _).mul (c1 _)).mul (c2 _)) |>.add
          (((c1 _).mul (c1 _)).mul (c2 _))).add (((c1 _).mul (c1 _)).mul (c2 _))))).sub
      (tendsto_const_nhds.mul ((((c1 _).mul (c1 _)).mul (c1 _)).mul (c1 _)))
  have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖ursellCumulant4 (S_sub k) T₀‖)
      atTop (𝓝 ‖ursellCumulant4 S T₀‖) := hlim_u.norm
  have hinv_zero : Tendsto (fun k : ℕ ↦ 1 / ((μ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hμ.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hnorm_zero : Tendsto (fun k : ℕ ↦ ‖ursellCumulant4 (S_sub k) T₀‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hm_bad_small (μ k)).le) hinv_zero
  have heq0 : ‖ursellCumulant4 S T₀‖ = 0 := tendsto_nhds_unique hnorm_lim hnorm_zero
  exact hS_ne (norm_eq_zero.mp heq0)

end LatticeOSSkewnessFloor

/-! ## Part 1. 1D Standard Gaussian Even Moments via Integration by Parts -/

private lemma integrable_pow_mul_std_gauss (m : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ m * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume := by
  have hdom : Integrable (fun t : ℝ ↦
      ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m + 1) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hcont : Continuous (fun t : ℝ ↦ t ^ m * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
    (continuous_pow m).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  by_cases ht : |t| ≤ 2
  · have hpow : |t| ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (abs_nonneg t) ht m
    have hfac : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hcoef : |t| ^ m ≤ (Nat.factorial m : ℝ) * (2 : ℝ) ^ m + 1 := by
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    have hexp : Real.exp (-(1 / 2 : ℝ) * t ^ 2) ≤ Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg t])
    calc |t| ^ m * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
        ≤ ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m + 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      _ ≤ ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m + 1) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  · push Not at ht
    have hdiv : |t| / 2 ≤ (1 / 4 : ℝ) * t ^ 2 := by nlinarith [sq_abs t]
    have hexp_term : (|t| / 2) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (|t| / 2) :=
      Real.pow_div_factorial_le_exp (|t| / 2) (by positivity) m
    have hexp_le : Real.exp (|t| / 2) ≤ Real.exp ((1 / 4 : ℝ) * t ^ 2) :=
      Real.exp_le_exp.mpr hdiv
    have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hpow_le : |t| ^ m ≤
        (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * Real.exp ((1 / 4 : ℝ) * t ^ 2) := by
      have h1 : (|t| / 2) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp ((1 / 4 : ℝ) * t ^ 2) := by
        rw [mul_comm]
        exact (div_le_iff₀ hfac_pos).mp (hexp_term.trans hexp_le)
      have h2 : |t| ^ m = (2 : ℝ) ^ m * (|t| / 2) ^ m := by
        rw [← mul_pow]; congr 1; ring
      rw [h2]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
    calc |t| ^ m * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
        ≤ ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m * Real.exp ((1 / 4 : ℝ) * t ^ 2)) *
            Real.exp (-(1 / 2 : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = (Nat.factorial m : ℝ) * (2 : ℝ) ^ m *
            (Real.exp ((1 / 4 : ℝ) * t ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by ring
      _ = (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m + 1) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma tendsto_pow_mul_std_gauss_zero (m : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ m * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ t ^ m * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atBot (𝓝 0) := by
  have htop : Tendsto (fun t : ℝ ↦ t ^ m * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ t ^ m * Real.exp (-t)) ?_
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by linarith) m),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (pow_nonneg (by linarith) m)
  refine ⟨htop, ?_⟩
  have hcomp : Tendsto (fun t : ℝ ↦ (-t) ^ m * Real.exp (-(1 / 2 : ℝ) * (-t) ^ 2))
      atBot (𝓝 0) := htop.comp tendsto_neg_atBot_atTop
  have hneg : Tendsto
      (fun t : ℝ ↦ (-1 : ℝ) ^ m * ((-t) ^ m * Real.exp (-(1 / 2 : ℝ) * (-t) ^ 2)))
      atBot (𝓝 ((-1 : ℝ) ^ m * 0)) := hcomp.const_mul ((-1 : ℝ) ^ m)
  rw [mul_zero] at hneg
  refine hneg.congr fun t ↦ ?_
  rw [neg_sq, ← mul_assoc, ← mul_pow]
  ring_nf

private lemma std_gauss_even_moment_step (k : ℕ) :
    (∫ t : ℝ, t ^ (2 * (k + 1)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
      (2 * (k : ℝ) + 1) * ∫ t : ℝ, t ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ t ^ (2 * k + 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  let F' : ℝ → ℝ := fun t ↦
    ((2 * (k : ℝ) + 1) * t ^ (2 * k) - t ^ (2 * (k + 1))) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by
      simpa using hasDerivAt_pow (2 * k + 1) t
    have hq : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x ^ 2) (-t) t := by
      have h2 := (hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))
      convert h2 using 1; ring
    have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2))
        (Real.exp (-(1 / 2 : ℝ) * t ^ 2) * (-t)) t := hq.exp
    convert hp.mul he using 1
    dsimp only [F']
    push_cast
    have hpow : t ^ (2 * k + 1) * t = t ^ (2 * (k + 1)) := by
      rw [← pow_succ]; ring
    calc ((2 * (k : ℝ) + 1) * t ^ (2 * k) - t ^ (2 * (k + 1))) *
            Real.exp (-(1 / 2 : ℝ) * t ^ 2)
        = (2 * (k : ℝ) + 1) * t ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) -
            (t ^ (2 * k + 1) * t) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          rw [hpow]; ring
      _ = (2 * (k : ℝ) + 1) * t ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) +
            t ^ (2 * k + 1) * (Real.exp (-(1 / 2 : ℝ) * t ^ 2) * -t) := by ring
  have hlim := tendsto_pow_mul_std_gauss_zero (2 * k + 1)
  have hint_sub : Integrable F' volume := by
    have h1 := (integrable_pow_mul_std_gauss (2 * k)).const_mul (2 * (k : ℝ) + 1)
    have h2 := integrable_pow_mul_std_gauss (2 * (k + 1))
    refine (h1.sub h2).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [F', Pi.sub_apply]; ring
  have hzero : (∫ t : ℝ, F' t) = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv hint_sub hlim.2 hlim.1
    linarith
  have hsplit : (∫ t : ℝ, F' t) =
      (2 * (k : ℝ) + 1) * (∫ t : ℝ, t ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) -
        ∫ t : ℝ, t ^ (2 * (k + 1)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    have hfn : F' = fun t : ℝ ↦
        (2 * (k : ℝ) + 1) * (t ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) -
          t ^ (2 * (k + 1)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      funext t; dsimp only [F']; ring
    rw [hfn, integral_sub
      ((integrable_pow_mul_std_gauss (2 * k)).const_mul _)
      (integrable_pow_mul_std_gauss (2 * (k + 1))),
      integral_const_mul]
  linarith

/-- Odd double factorial `(2k - 1)!!` (`1, 1, 3, 15, 105, ...`). -/
def oddDoubleFact : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 * (k : ℝ) + 1) * oddDoubleFact k

private lemma std_gauss_even_moment_eq (k : ℕ) :
    (∫ t : ℝ, t ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
      oddDoubleFact k * ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  induction k with
  | zero => simp [oddDoubleFact]
  | succ m ih =>
    rw [std_gauss_even_moment_step m, ih, oddDoubleFact, mul_assoc]

/-! ## Part 2. Householder Reflection & Multidimensional Even Linear Moments (`I → ℝ`) -/

private lemma householder_symm_invol_and_target {I : Type*} [Fintype I] [DecidableEq I]
    (i₀ : I) (a : I → ℝ) :
    let r := Real.sqrt (∑ i : I, (a i) ^ 2)
    ∃ H : Matrix I I ℝ,
      Hᵀ = H ∧
      H * H = 1 ∧
      H.mulVec a = r • Pi.single i₀ 1 := by
  intro r
  let e₀ : I → ℝ := Pi.single i₀ 1
  let y : I → ℝ := a - r • e₀
  by_cases hy : dotProduct y y = 0
  · have hy_zero : y = 0 := by
      funext j
      have hsum : ∑ i : I, (y i) ^ 2 = 0 := by simpa [dotProduct, sq] using hy
      have hj : (y j) ^ 2 ≤ ∑ i : I, (y i) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i)) (Finset.mem_univ j)
      rw [Pi.zero_apply]
      nlinarith [sq_nonneg (y j)]
    have ha_eq : a = r • e₀ := sub_eq_zero.mp hy_zero
    exact ⟨1, Matrix.transpose_one, Matrix.one_mul 1, by rw [Matrix.one_mulVec, ha_eq]⟩
  · have hr_sq : r ^ 2 = dotProduct a a := by
      dsimp only [r, dotProduct]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))]
      exact Finset.sum_congr rfl fun i _ ↦ sq (a i)
    have he₀_sq : dotProduct e₀ e₀ = 1 := by
      dsimp only [e₀]; rw [single_dotProduct, Pi.single_eq_same, one_mul]
    have he₀_a : dotProduct e₀ a = a i₀ := by
      dsimp only [e₀]; rw [single_dotProduct, one_mul]
    have hyy : dotProduct y y = 2 * (dotProduct a a - r * a i₀) := by
      simp only [y, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_comm a e₀, he₀_a, he₀_sq, smul_eq_mul, ← hr_sq]
      ring
    have hya : dotProduct y a = dotProduct a a - r * a i₀ := by
      dsimp only [y]; rw [sub_dotProduct, smul_dotProduct, he₀_a]; simp only [smul_eq_mul]
    let c : ℝ := 2 / dotProduct y y
    let H : Matrix I I ℝ := 1 - c • Matrix.vecMulVec y y
    have hvmv_t : (Matrix.vecMulVec y y)ᵀ = Matrix.vecMulVec y y := by
      ext j k; simp [Matrix.vecMulVec_apply, mul_comm]
    have hHt : Hᵀ = H := by
      dsimp only [H]
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hvmv_t]
    have hHH : H * H = 1 := by
      have hsq_c : (c • Matrix.vecMulVec y y) * (c • Matrix.vecMulVec y y) =
          (c * c * dotProduct y y) • Matrix.vecMulVec y y := by
        ext j k
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
          dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hc1 : c * c * dotProduct y y = 2 * c := by
        dsimp only [c]; field_simp [hy]
      dsimp only [H]
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hsq_c, hc1]
      ext j k
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hHa : H.mulVec a = r • e₀ := by
      dsimp only [H]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      have hvmv_a : (Matrix.vecMulVec y y).mulVec a = (dotProduct y a) • y := by
        funext j
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hvmv_a, smul_smul]
      have hcy : c * dotProduct y a = 1 := by
        dsimp only [c]; rw [hyy, hya]
        have hne : dotProduct a a - r * a i₀ ≠ 0 := fun h0 ↦ hy (by rw [hyy, h0, mul_zero])
        field_simp [hne]
      rw [hcy, one_smul]
      dsimp only [y]; abel
    exact ⟨H, hHt, hHH, hHa⟩

private lemma integral_comp_invertible_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {M M_inv : Matrix I I ℝ} (hL : M_inv * M = 1) (hR : M * M_inv = 1)
    (g : (I → ℝ) → ℝ) :
    (∫ v : I → ℝ, g v) = |M.det| * ∫ u : I → ℝ, g (M.mulVec u) := by
  let f : (I → ℝ) →L[ℝ] (I → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' M)
  have hf_apply : ∀ u : I → ℝ, f u = M.mulVec u := fun u ↦ Matrix.toLin'_apply M u
  have hinj : Set.InjOn f Set.univ := by
    intro x _ y _ hxy
    have hmul : M_inv.mulVec (M.mulVec x) = M_inv.mulVec (M.mulVec y) :=
      congrArg M_inv.mulVec (by simpa [hf_apply] using hxy)
    simp only [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec] at hmul
    exact hmul
  have himg : f '' Set.univ = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ⟨M_inv.mulVec y, Set.mem_univ _, ?_⟩
    rw [hf_apply, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have hdet_f : LinearMap.det (f : (I → ℝ) →ₗ[ℝ] (I → ℝ)) = M.det := LinearMap.det_toLin' M
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    (s := Set.univ) (f := f) (f' := fun _ ↦ f)
    MeasurableSet.univ (fun _ _ ↦ f.hasFDerivAt.hasFDerivWithinAt) hinj g
  rw [himg, Measure.restrict_univ] at hcov
  rw [hcov, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  change |LinearMap.det (f : (I → ℝ) →ₗ[ℝ] (I → ℝ))| • g (f u) = |M.det| * g (M.mulVec u)
  rw [hdet_f, hf_apply, smul_eq_mul]

private lemma quadFormMat_eq_dotProduct_mulVec_local {I : Type*} [Fintype I]
    (A : Matrix I I ℝ) (v : I → ℝ) :
    quadFormMat A v = dotProduct v (A.mulVec v) := by
  simp only [quadFormMat, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_quadFormMat {I : Type*} [Fintype I] (Q : Matrix I I ℝ) :
    Continuous (fun v : I → ℝ ↦ quadFormMat Q v) :=
  continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply i).mul continuous_const).mul (continuous_apply j)

private lemma quadFormMat_inv_spectral_eq_symm {I : Type*} [Fintype I] [DecidableEq I]
    {Q U : Matrix I I ℝ} {lam : I → ℝ}
    (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hQ_diag : Q = U * Matrix.diagonal lam * Uᵀ)
    (hlam_pos : ∀ i : I, 0 < lam i) :
    (Q⁻¹)ᵀ = Q⁻¹ ∧
    ∀ w : I → ℝ, quadFormMat Q⁻¹ w = ∑ i : I, ((Uᵀ.mulVec w) i / Real.sqrt (lam i)) ^ 2 := by
  let D_inv : Matrix I I ℝ := Matrix.diagonal (fun i ↦ (lam i)⁻¹)
  have hDD : Matrix.diagonal lam * D_inv = 1 := by
    dsimp only [D_inv]; rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hlam_pos i).ne']
    · simp [hij]
  have hQ_mul : Q * (U * D_inv * Uᵀ) = 1 := by
    calc Q * (U * D_inv * Uᵀ)
        = U * Matrix.diagonal lam * (Uᵀ * U) * D_inv * Uᵀ := by
          rw [hQ_diag]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * D_inv) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDD, Matrix.mul_one, hUUt]
  have hdet_pos : 0 < Q.det := by
    rw [hQ_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    have hU2 : U.det * U.det = 1 := by
      have h := congrArg Matrix.det hUtU
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    have hp : 0 < ∏ i : I, lam i := Finset.prod_pos fun i _ ↦ hlam_pos i
    nlinarith
  have hQinv_eq : Q⁻¹ = U * D_inv * Uᵀ := by
    have hunit : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    calc Q⁻¹ = Q⁻¹ * (Q * (U * D_inv * Uᵀ)) := by rw [hQ_mul, Matrix.mul_one]
      _ = (Q⁻¹ * Q) * (U * D_inv * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = U * D_inv * Uᵀ := by rw [Matrix.nonsing_inv_mul Q hunit, Matrix.one_mul]
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [hQinv_eq]
    simp only [D_inv, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  · rw [hQinv_eq, quadFormMat_eq_dotProduct_mulVec_local]
    have hmv : (U * D_inv * Uᵀ).mulVec w = U.mulVec (D_inv.mulVec (Uᵀ.mulVec w)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hw_u : w = U.mulVec (Uᵀ.mulVec w) := by
      rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    conv_lhs => rw [hmv, hw_u]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
      Matrix.one_mulVec]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [D_inv]
    rw [Matrix.mulVec_diagonal, div_pow, Real.sq_sqrt (hlam_pos i).le]
    ring

private lemma integrable_even_linear_pow_mul_gauss {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (w : I → ℝ) (k : ℕ) :
    Integrable (fun v : I → ℝ ↦
      (dotProduct w v) ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  classical
  have hQ_half : ((1 / 2 : ℝ) • Q).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial, smul_eq_mul]
    have h := congrFun (congrFun hQ i) j
    simp only [Matrix.conjTranspose_apply, star_trivial] at h
    rw [h]
  have hcoerc_half : ∀ v : I → ℝ,
      (c_min / 2) * (∑ i : I, (v i) ^ 2) ≤ quadFormMat ((1 / 2 : ℝ) • Q) v := fun v ↦ by
    have hsm : quadFormMat ((1 / 2 : ℝ) • Q) v = (1 / 2 : ℝ) * quadFormMat Q v := by
      unfold quadFormMat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]; ring
    rw [hsm]
    linarith [hcoerc v]
  obtain ⟨-, hint_half, -⟩ :=
    gaussian_multidim_integral_eq_det ((1 / 2 : ℝ) • Q) hQ_half (half_pos hc) hcoerc_half
  have hint_dom : Integrable
      (fun v : I → ℝ ↦ Real.exp (-(1 / 4 : ℝ) * quadFormMat Q v)) volume := by
    refine hint_half.congr (Eventually.of_forall fun v ↦ ?_)
    have hsm : quadFormMat ((1 / 2 : ℝ) • Q) v = (1 / 2 : ℝ) * quadFormMat Q v := by
      unfold quadFormMat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]; ring
    change Real.exp (-(1 / 2 : ℝ) * quadFormMat ((1 / 2 : ℝ) • Q) v) = _
    rw [hsm]; congr 1; ring
  let W : ℝ := ∑ i : I, (w i) ^ 2
  let K : ℝ := 4 * (W / c_min)
  have hK_nn : 0 ≤ K := by
    dsimp only [K, W]
    exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hc.le)
  let C_dom : ℝ := K ^ k * (Nat.factorial k : ℝ)
  have hcont : Continuous (fun v : I → ℝ ↦
      (dotProduct w v) ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
    have hc_dp : Continuous (fun v : I → ℝ ↦ dotProduct w v) :=
      continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
    exact (hc_dp.pow (2 * k)).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_quadFormMat Q)))
  refine (hint_dom.const_mul C_dom).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have hq_nn : 0 ≤ quadFormMat Q v :=
    le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hcoerc v)
  have hcs : (dotProduct w v) ^ 2 ≤ W * ∑ i : I, (v i) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
  have hdp_sq : (dotProduct w v) ^ 2 ≤ K * (quadFormMat Q v / 4) := by
    have hv_le : ∑ i : I, (v i) ^ 2 ≤ quadFormMat Q v / c_min :=
      (le_div_iff₀ hc).mpr (by linarith [hcoerc v])
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (dotProduct w v) ^ 2 ≤ W * (quadFormMat Q v / c_min) :=
          hcs.trans (mul_le_mul_of_nonneg_left hv_le hW_nn)
      _ = K * (quadFormMat Q v / 4) := by dsimp only [K]; ring
  have hpow_le : (dotProduct w v) ^ (2 * k) ≤ C_dom * Real.exp (quadFormMat Q v / 4) := by
    have h2k : (dotProduct w v) ^ (2 * k) = ((dotProduct w v) ^ 2) ^ k := pow_mul _ 2 k
    rw [h2k]
    have h1 : ((dotProduct w v) ^ 2) ^ k ≤ K ^ k * (quadFormMat Q v / 4) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sq_nonneg _) hdp_sq k
    have hexp := Real.pow_div_factorial_le_exp (quadFormMat Q v / 4) (by positivity) k
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h2 : (quadFormMat Q v / 4) ^ k ≤
        (Nat.factorial k : ℝ) * Real.exp (quadFormMat Q v / 4) := by
      linarith [(div_le_iff₀ hfac_pos).mp hexp]
    calc ((dotProduct w v) ^ 2) ^ k
        ≤ K ^ k * ((Nat.factorial k : ℝ) * Real.exp (quadFormMat Q v / 4)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hK_nn k))
      _ = C_dom * Real.exp (quadFormMat Q v / 4) := by dsimp only [C_dom]; ring
  have hnn : 0 ≤ (dotProduct w v) ^ (2 * k) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
  calc (dotProduct w v) ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
      ≤ (C_dom * Real.exp (quadFormMat Q v / 4)) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = C_dom * (Real.exp (quadFormMat Q v / 4) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by ring
    _ = C_dom * Real.exp (-(1 / 4 : ℝ) * quadFormMat Q v) := by
        rw [← Real.exp_add]; congr 2; ring

/-- Exact multidimensional Gaussian `2k`-th linear-form moment identity on `I → ℝ`. -/
theorem multidim_gauss_even_linear_moment_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (w : I → ℝ) (k : ℕ) :
    (∫ v : I → ℝ, (dotProduct w v) ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      oddDoubleFact k * (quadFormMat Q⁻¹ w) ^ k * multidimGaussZ Q := by
  by_cases hI : IsEmpty I
  · have : IsEmpty I := hI
    have hdp0 : ∀ v : I → ℝ, dotProduct w v = 0 := fun _ ↦ by simp [dotProduct]
    have hq0 : quadFormMat Q⁻¹ w = 0 := by unfold quadFormMat; simp
    cases k with
    | zero => simp only [Nat.mul_zero, pow_zero, one_mul, oddDoubleFact]; rfl
    | succ m =>
      have hp1 : (0 : ℝ) ^ (2 * (m + 1)) = 0 := zero_pow (by omega)
      have hp2 : (0 : ℝ) ^ (m + 1) = 0 := zero_pow (by omega)
      simp_rw [hdp0, hp1, zero_mul]
      rw [integral_zero, hq0, hp2, mul_zero, zero_mul]
  · rw [not_isEmpty_iff] at hI
    obtain ⟨i₀⟩ := hI
    obtain ⟨U, hUhU, hUUh, hspec⟩ := Aperanton.ClusterTrace.spectral_data Q hQ
    have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
    have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
    have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
    set lam : I → ℝ := hQ.eigenvalues
    have hQ_diag : Q = U * Matrix.diagonal lam * Uᵀ := hUt_eq ▸ hspec
    have hlam_pos : ∀ i : I, 0 < lam i := by
      intro i
      let ei : I → ℝ := Pi.single i 1
      have h1 := hcoerc (U.mulVec ei)
      have hnorm : (∑ j : I, (U.mulVec ei j) ^ 2) = 1 := by
        have hdp : (∑ j : I, (U.mulVec ei j) ^ 2) = dotProduct (U.mulVec ei) (U.mulVec ei) :=
          Finset.sum_congr rfl fun _ _ ↦ sq _
        rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
          Matrix.one_mulVec]
        dsimp only [ei]
        rw [single_dotProduct, Pi.single_eq_same, mul_one]
      have hspec_ei : quadFormMat Q (U.mulVec ei) = lam i := by
        rw [hQ_diag, quadFormMat_eq_dotProduct_mulVec_local]
        have hmv : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec ei) =
            U.mulVec ((Matrix.diagonal lam).mulVec ei) := by
          calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec ei)
              = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec ei := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = U.mulVec ((Matrix.diagonal lam).mulVec ei) := by
                rw [hUtU, Matrix.mul_one, Matrix.mulVec_mulVec]
        rw [hmv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
          Matrix.one_mulVec]
        dsimp only [ei]
        rw [single_dotProduct, one_mul, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one]
      rw [hnorm, mul_one, hspec_ei] at h1
      exact lt_of_lt_of_le hc h1
    obtain ⟨hdet_pos, -, hZ_eq⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
    let D_s : Matrix I I ℝ := Matrix.diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹)
    let D_si : Matrix I I ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (lam i))
    have hDs_mul : D_si * D_s = 1 := by
      dsimp only [D_s, D_si]; rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne']
      · simp [hij]
    have hDs_mul' : D_s * D_si = 1 := by
      dsimp only [D_s, D_si]; rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne']
      · simp [hij]
    let M : Matrix I I ℝ := U * D_s
    let M_inv : Matrix I I ℝ := D_si * Uᵀ
    have hML : M_inv * M = 1 := by
      calc D_si * Uᵀ * (U * D_s) = D_si * (Uᵀ * U) * D_s := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUtU, Matrix.mul_one, hDs_mul]
    have hMR : M * M_inv = 1 := by
      calc U * D_s * (D_si * Uᵀ) = U * (D_s * D_si) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDs_mul', Matrix.mul_one, hUUt]
    have hM_det : |M.det| = 1 / Real.sqrt Q.det := by
      have hdet_eq : Q.det = ∏ i : I, lam i := by
        rw [hQ_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
        have hU2 : U.det * U.det = 1 := by
          have h := congrArg Matrix.det hUtU
          rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
        calc U.det * (∏ i : I, lam i) * U.det
            = (U.det * U.det) * ∏ i : I, lam i := by ring
          _ = ∏ i : I, lam i := by rw [hU2, one_mul]
      have hU_abs : |U.det| = 1 := by
        have hU2 : U.det ^ 2 = 1 := by
          have h := congrArg Matrix.det hUtU
          rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
          linarith [sq U.det]
        exact (sq_eq_one_iff.mp hU2).elim
          (fun h ↦ by rw [h, abs_one]) (fun h ↦ by rw [h, abs_neg, abs_one])
      dsimp only [M, D_s]
      rw [Matrix.det_mul, abs_mul, hU_abs, one_mul, Matrix.det_diagonal, Finset.prod_inv_distrib,
        abs_inv, abs_of_pos (Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (hlam_pos i)),
        hdet_eq, Real.sqrt_prod _ fun i _ ↦ (hlam_pos i).le, one_div]
    let a : I → ℝ := fun i ↦ (Uᵀ.mulVec w) i / Real.sqrt (lam i)
    have ha_sq : ∑ i : I, (a i) ^ 2 = quadFormMat Q⁻¹ w :=
      ((quadFormMat_inv_spectral_eq_symm hUtU hUUt hQ_diag hlam_pos).2 w).symm
    have hQ_M : ∀ x : I → ℝ, quadFormMat Q (M.mulVec x) = ∑ i : I, (x i) ^ 2 := fun x ↦ by
      rw [hQ_diag, quadFormMat_eq_dotProduct_mulVec_local]
      have hmv1 : M.mulVec x = U.mulVec (D_s.mulVec x) := (Matrix.mulVec_mulVec _ _ _).symm
      rw [hmv1]
      have hmv2 : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec (D_s.mulVec x)) =
          U.mulVec ((Matrix.diagonal lam).mulVec (D_s.mulVec x)) := by
        calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec (D_s.mulVec x))
            = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec (D_s.mulVec x) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = U.mulVec ((Matrix.diagonal lam).mulVec (D_s.mulVec x)) := by
              rw [hUtU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      rw [hmv2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
        Matrix.one_mulVec]
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [D_s, Matrix.mulVec_diagonal]
      set s := Real.sqrt (lam i)
      have hsq : s * s = lam i := Real.mul_self_sqrt (hlam_pos i).le
      have hne : s ≠ 0 := (Real.sqrt_pos.mpr (hlam_pos i)).ne'
      have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hne
      calc s⁻¹ * x i * (lam i * (s⁻¹ * x i))
          = (s * s⁻¹) * (s * s⁻¹) * (x i) ^ 2 := by rw [← hsq]; ring
        _ = (x i) ^ 2 := by rw [hinv]; ring
    have hdp_M : ∀ x : I → ℝ, dotProduct w (M.mulVec x) = dotProduct a x := fun x ↦ by
      dsimp only [M]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [D_s, a]; rw [Matrix.mulVec_diagonal, div_eq_mul_inv]; ring
    obtain ⟨H, hHt, hHH, hHa⟩ := householder_symm_invol_and_target i₀ a
    have hHtH : Hᵀ * H = 1 := by rw [hHt, hHH]
    have hHHt : H * Hᵀ = 1 := by rw [hHt, hHH]
    let r := Real.sqrt (∑ i : I, (a i) ^ 2)
    have hnorm_H : ∀ y : I → ℝ, ∑ i : I, (H.mulVec y i) ^ 2 = ∑ i : I, (y i) ^ 2 := fun y ↦ by
      have h1 : ∑ i : I, (H.mulVec y i) ^ 2 = dotProduct (H.mulVec y) (H.mulVec y) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hHtH,
        Matrix.one_mulVec]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    have hdp_H : ∀ y : I → ℝ, dotProduct a (H.mulVec y) = r * y i₀ := fun y ↦ by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hHt, hHa, smul_dotProduct,
        single_dotProduct, smul_eq_mul, one_mul]
    rw [integral_comp_invertible_mulVec hML hMR]
    have hstep1 : (∫ x : I → ℝ,
          (dotProduct w (M.mulVec x)) ^ (2 * k) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q (M.mulVec x))) =
        ∫ x : I → ℝ, (dotProduct a x) ^ (2 * k) *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : I, (x i) ^ 2) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hdp_M, hQ_M]
    rw [hstep1, integral_comp_orthogonal_mulVec hHtH hHHt]
    have hstep2 : (∫ y : I → ℝ,
          (dotProduct a (H.mulVec y)) ^ (2 * k) *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : I, (H.mulVec y i) ^ 2)) =
        r ^ (2 * k) * ∫ y : I → ℝ, ∏ i : I,
          ((if i = i₀ then (y i) ^ (2 * k) else 1) * Real.exp (-(1 / 2 : ℝ) * (y i) ^ 2)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hdp_H, hnorm_H, mul_pow, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
      have hpr : (∏ i : I, if i = i₀ then (y i) ^ (2 * k) else (1 : ℝ)) = (y i₀) ^ (2 * k) := by
        rw [Finset.prod_eq_single i₀]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      rw [hpr]; ring
    rw [hstep2, MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun (i : I) (t : ℝ) ↦ (if i = i₀ then t ^ (2 * k) else 1) *
        Real.exp (-(1 / 2 : ℝ) * t ^ 2))]
    have hprod_eval : (∏ i : I, ∫ t : ℝ,
          (if i = i₀ then t ^ (2 * k) else 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
        oddDoubleFact k * (Real.sqrt (2 * Real.pi)) ^ (Fintype.card I) := by
      have h1d : (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2)) = Real.sqrt (2 * Real.pi) := by
        have hg := integral_gaussian (1 / 2 : ℝ)
        have hfn : (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
            fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := rfl
        have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
        rw [hpi] at hg
        exact hg
      have hfac : ∀ i : I,
          (∫ t : ℝ, (if i = i₀ then t ^ (2 * k) else 1) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
          (if i = i₀ then oddDoubleFact k else 1) * Real.sqrt (2 * Real.pi) := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp only [↓reduceIte]; rw [std_gauss_even_moment_eq k, h1d]
        · simp only [hi, ↓reduceIte, one_mul, h1d]
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1
      rw [Finset.prod_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hr_pow : r ^ (2 * k) = (quadFormMat Q⁻¹ w) ^ k := by
      rw [pow_mul]
      have hr2 : r ^ 2 = quadFormMat Q⁻¹ w := by
        dsimp only [r]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)), ha_sq]
      rw [hr2]
    rw [hprod_eval, hr_pow, hM_det, hZ_eq]
    ring

/-! ## Part 3. Sequential Finite-Difference Polarization & Exact `16`-Cycle Quadratic Cumulant -/

private def sten3 : Fin 3 → ℝ := ![-1, 0, 1]
private def wt3 : Fin 3 → ℝ := ![1, -2, 1]

private def diff2 (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin 3, wt3 i * f (sten3 i)

private lemma diff2_congr {f g : ℝ → ℝ} (h : ∀ i : Fin 3, f (sten3 i) = g (sten3 i)) :
    diff2 f = diff2 g :=
  Finset.sum_congr rfl fun i _ ↦ congrArg (wt3 i * ·) (h i)

private lemma diff2_eq (f : ℝ → ℝ) :
    diff2 f = f (-1) - 2 * f 0 + f 1 := by
  simp [diff2, Fin.sum_univ_three, wt3, sten3]
  ring

private lemma diff2_mul_const (f : ℝ → ℝ) (c : ℝ) :
    diff2 (fun t ↦ f t * c) = diff2 f * c := by
  simp only [diff2_eq]; ring

private lemma pol2_monomial_eq (x₀ x₁ : ℝ) :
    diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ (t₀ * x₀ + t₁ * x₁) ^ 4)) =
      24 * (x₀ ^ 2 * x₁ ^ 2) := by
  simp only [diff2_eq]
  ring

private lemma pol2_cov_eq (g₀₀ g₁₁ g₀₁ : ℝ) :
    diff2 (fun t₀ ↦ diff2 (fun t₁ ↦
      3 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + 2 * t₀ * t₁ * g₀₁) ^ 2)) =
      24 * (g₀₀ * g₁₁ + 2 * g₀₁ ^ 2) := by
  simp only [diff2_eq]
  ring

private lemma pol4_monomial_step3 (A x₃ : ℝ) :
    diff2 (fun t₃ ↦ (A + t₃ * x₃) ^ 8) =
      56 * A ^ 6 * x₃ ^ 2 + 140 * A ^ 4 * x₃ ^ 4 + 56 * A ^ 2 * x₃ ^ 6 + 2 * x₃ ^ 8 := by
  rw [diff2_eq]; ring

private lemma pol4_monomial_step2 (B x₂ x₃ : ℝ) :
    diff2 (fun t₂ ↦
      let A := B + t₂ * x₂
      56 * A ^ 6 * x₃ ^ 2 + 140 * A ^ 4 * x₃ ^ 4 + 56 * A ^ 2 * x₃ ^ 6 + 2 * x₃ ^ 8) =
      (1680 * B ^ 4 * x₂ ^ 2 + 1680 * B ^ 2 * x₂ ^ 4 + 112 * x₂ ^ 6) * x₃ ^ 2 +
        (1680 * B ^ 2 * x₂ ^ 2 + 280 * x₂ ^ 4) * x₃ ^ 4 +
        112 * x₂ ^ 2 * x₃ ^ 6 := by
  rw [diff2_eq]; dsimp only; ring

private lemma pol4_monomial_eq (x₀ x₁ x₂ x₃ : ℝ) :
    diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
      (t₀ * x₀ + t₁ * x₁ + t₂ * x₂ + t₃ * x₃) ^ 8)))) =
      40320 * (x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2 * x₃ ^ 2) := by
  have h1 : ∀ t₀ t₁ : ℝ,
      diff2 (fun t₂ ↦ diff2 (fun t₃ ↦ (t₀ * x₀ + t₁ * x₁ + t₂ * x₂ + t₃ * x₃) ^ 8)) =
        (1680 * (t₀ * x₀ + t₁ * x₁) ^ 4 * x₂ ^ 2 +
          1680 * (t₀ * x₀ + t₁ * x₁) ^ 2 * x₂ ^ 4 + 112 * x₂ ^ 6) * x₃ ^ 2 +
        (1680 * (t₀ * x₀ + t₁ * x₁) ^ 2 * x₂ ^ 2 + 280 * x₂ ^ 4) * x₃ ^ 4 +
        112 * x₂ ^ 2 * x₃ ^ 6 := fun t₀ t₁ ↦ by
    simp_rw [pol4_monomial_step3 (t₀ * x₀ + t₁ * x₁ + _ * x₂) x₃]
    exact pol4_monomial_step2 (t₀ * x₀ + t₁ * x₁) x₂ x₃
  simp_rw [h1, diff2_eq]
  ring

/-- Real-valued raw 4-site Gaussian Wick square polynomial `E[X₀² X₁² X₂² X₃²]`. -/
def rawWickSq4Real (c0 c1 c2 c3 g01 g02 g03 g12 g13 g23 : ℝ) : ℝ :=
  c0 * c1 * c2 * c3
  + 2 * (c0 * c1 * g23 ^ 2 + c0 * c2 * g13 ^ 2 + c0 * c3 * g12 ^ 2 +
         c1 * c2 * g03 ^ 2 + c1 * c3 * g02 ^ 2 + c2 * c3 * g01 ^ 2)
  + 8 * (c0 * g12 * g23 * g13 + c1 * g02 * g23 * g03 +
         c2 * g01 * g13 * g03 + c3 * g01 * g12 * g02)
  + 4 * (g01 ^ 2 * g23 ^ 2 + g02 ^ 2 * g13 ^ 2 + g03 ^ 2 * g12 ^ 2)
  + 16 * (g01 * g12 * g23 * g03 + g01 * g13 * g23 * g02 + g02 * g12 * g13 * g03)

private lemma pol4_cov_eq (g₀₀ g₁₁ g₂₂ g₃₃ g₀₁ g₀₂ g₀₃ g₁₂ g₁₃ g₂₃ : ℝ) :
    diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
      105 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + t₂ ^ 2 * g₂₂ + t₃ ^ 2 * g₃₃ +
        2 * t₀ * t₁ * g₀₁ + 2 * t₀ * t₂ * g₀₂ + 2 * t₀ * t₃ * g₀₃ +
        2 * t₁ * t₂ * g₁₂ + 2 * t₁ * t₃ * g₁₃ + 2 * t₂ * t₃ * g₂₃) ^ 4)))) =
      40320 * rawWickSq4Real g₀₀ g₁₁ g₂₂ g₃₃ g₀₁ g₀₂ g₀₃ g₁₂ g₁₃ g₂₃ := by
  have hs3 : ∀ t₀ t₁ t₂ : ℝ,
      diff2 (fun t₃ ↦
        105 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + t₂ ^ 2 * g₂₂ + t₃ ^ 2 * g₃₃ +
          2 * t₀ * t₁ * g₀₁ + 2 * t₀ * t₂ * g₀₂ + 2 * t₀ * t₃ * g₀₃ +
          2 * t₁ * t₂ * g₁₂ + 2 * t₁ * t₃ * g₁₃ + 2 * t₂ * t₃ * g₂₃) ^ 4) =
      let Q₂ := (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + 2 * t₀ * t₁ * g₀₁) +
        2 * t₂ * (t₀ * g₀₂ + t₁ * g₁₂) + t₂ ^ 2 * g₂₂
      let L₃ := (t₀ * g₀₃ + t₁ * g₁₃) + t₂ * g₂₃
      840 * g₃₃ * Q₂ ^ 3 + 5040 * L₃ ^ 2 * Q₂ ^ 2 +
        1260 * g₃₃ ^ 2 * Q₂ ^ 2 + 10080 * g₃₃ * L₃ ^ 2 * Q₂ + 3360 * L₃ ^ 4 +
        840 * g₃₃ ^ 3 * Q₂ + 5040 * g₃₃ ^ 2 * L₃ ^ 2 + 210 * g₃₃ ^ 4 := fun _ _ _ ↦ by
    rw [diff2_eq]; dsimp only; ring
  have hs2 : ∀ t₀ t₁ : ℝ,
      diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
        105 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + t₂ ^ 2 * g₂₂ + t₃ ^ 2 * g₃₃ +
          2 * t₀ * t₁ * g₀₁ + 2 * t₀ * t₂ * g₀₂ + 2 * t₀ * t₃ * g₀₃ +
          2 * t₁ * t₂ * g₁₂ + 2 * t₁ * t₃ * g₁₃ + 2 * t₂ * t₃ * g₂₃) ^ 4)) =
      let Q₁ := t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + 2 * t₀ * t₁ * g₀₁
      let L₂ := t₀ * g₀₂ + t₁ * g₁₂
      let M₃ := t₀ * g₀₃ + t₁ * g₁₃
      (5040 * g₃₃ * g₂₂ * Q₁ ^ 2 + 20160 * g₃₃ * L₂ ^ 2 * Q₁ +
        20160 * g₂₂ * M₃ ^ 2 * Q₁ + 40320 * M₃ ^ 2 * L₂ ^ 2 +
        80640 * g₂₃ * M₃ * L₂ * Q₁ + 10080 * g₂₃ ^ 2 * Q₁ ^ 2) +
      (5040 * g₃₃ * g₂₂ ^ 2 * Q₁ + 20160 * g₃₃ * g₂₂ * L₂ ^ 2 +
        1680 * g₃₃ * g₂₂ ^ 3 + 10080 * g₂₂ ^ 2 * M₃ ^ 2 +
        80640 * g₂₃ * g₂₂ * M₃ * L₂ + 20160 * g₂₃ ^ 2 * g₂₂ * Q₁ +
        40320 * g₂₃ ^ 2 * L₂ ^ 2 + 10080 * g₂₃ ^ 2 * g₂₂ ^ 2) +
      1260 * g₃₃ ^ 2 * (4 * g₂₂ * Q₁ + 8 * L₂ ^ 2 + 2 * g₂₂ ^ 2) +
      10080 * g₃₃ * (2 * g₂₂ * M₃ ^ 2 + 8 * g₂₃ * M₃ * L₂ + 2 * g₂₃ ^ 2 * Q₁ +
        2 * g₂₃ ^ 2 * g₂₂) +
      3360 * (12 * g₂₃ ^ 2 * M₃ ^ 2 + 2 * g₂₃ ^ 4) +
      840 * g₃₃ ^ 3 * (2 * g₂₂) + 5040 * g₃₃ ^ 2 * (2 * g₂₃ ^ 2) := fun t₀ t₁ ↦ by
    simp_rw [hs3 t₀ t₁]; rw [diff2_eq]; ring
  simp_rw [hs2]
  simp only [diff2_eq, rawWickSq4Real]
  ring

private lemma quadFormMat_symm_pair {I : Type*} [Fintype I]
    {S : Matrix I I ℝ} (hSt : Sᵀ = S) (ℓ₀ ℓ₁ : I → ℝ) (t₀ t₁ : ℝ) :
    quadFormMat S (t₀ • ℓ₀ + t₁ • ℓ₁) =
      t₀ ^ 2 * dotProduct ℓ₀ (S.mulVec ℓ₀) +
        t₁ ^ 2 * dotProduct ℓ₁ (S.mulVec ℓ₁) +
        2 * t₀ * t₁ * dotProduct ℓ₀ (S.mulVec ℓ₁) := by
  rw [quadFormMat_eq_dotProduct_mulVec_local]
  have h10 : dotProduct ℓ₁ (S.mulVec ℓ₀) = dotProduct ℓ₀ (S.mulVec ℓ₁) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, h10]
  ring

private lemma quadFormMat_symm_four {I : Type*} [Fintype I]
    {S : Matrix I I ℝ} (hSt : Sᵀ = S) (ℓ : Fin 4 → I → ℝ) (t₀ t₁ t₂ t₃ : ℝ) :
    quadFormMat S (t₀ • ℓ 0 + t₁ • ℓ 1 + t₂ • ℓ 2 + t₃ • ℓ 3) =
      let g := fun r s : Fin 4 ↦ dotProduct (ℓ r) (S.mulVec (ℓ s))
      t₀ ^ 2 * g 0 0 + t₁ ^ 2 * g 1 1 + t₂ ^ 2 * g 2 2 + t₃ ^ 2 * g 3 3 +
        2 * t₀ * t₁ * g 0 1 + 2 * t₀ * t₂ * g 0 2 + 2 * t₀ * t₃ * g 0 3 +
        2 * t₁ * t₂ * g 1 2 + 2 * t₁ * t₃ * g 1 3 + 2 * t₂ * t₃ * g 2 3 := by
  dsimp only
  rw [quadFormMat_eq_dotProduct_mulVec_local]
  have hsym : ∀ r s : Fin 4, dotProduct (ℓ s) (S.mulVec (ℓ r)) =
      dotProduct (ℓ r) (S.mulVec (ℓ s)) := fun r s ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3]
  ring

private lemma diff2_integral_eq {I : Type*} [Fintype I]
    (F : ℝ → (I → ℝ) → ℝ)
    (hint : ∀ i : Fin 3, Integrable (F (sten3 i)) volume) :
    (∫ v : I → ℝ, diff2 (fun t ↦ F t v)) = diff2 (fun t ↦ ∫ v : I → ℝ, F t v) := by
  unfold diff2
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hint i).const_mul (wt3 i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (wt3 i) (F (sten3 i))

private lemma integrable_diff2_step {I : Type*} [Fintype I]
    {F : ℝ → (I → ℝ) → ℝ}
    (hint : ∀ i : Fin 3, Integrable (F (sten3 i)) volume) :
    Integrable (fun v : I → ℝ ↦ diff2 (fun t ↦ F t v)) volume := by
  unfold diff2
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hint i).const_mul (wt3 i)

private lemma Q_inv_transpose_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v) :
    (Q⁻¹)ᵀ = Q⁻¹ := by
  obtain ⟨U, hUhU, hUUh, hspec⟩ := Aperanton.ClusterTrace.spectral_data Q hQ
  have hUt_eq : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUtU : Uᵀ * U = 1 := hUt_eq ▸ hUhU
  have hUUt : U * Uᵀ = 1 := hUt_eq ▸ hUUh
  set lam : I → ℝ := hQ.eigenvalues
  have hQ_diag : Q = U * Matrix.diagonal lam * Uᵀ := hUt_eq ▸ hspec
  have hlam_pos : ∀ i : I, 0 < lam i := by
    intro i
    let ei : I → ℝ := Pi.single i 1
    have h1 := hcoerc (U.mulVec ei)
    have hnorm : (∑ j : I, (U.mulVec ei j) ^ 2) = 1 := by
      have hdp : (∑ j : I, (U.mulVec ei j) ^ 2) = dotProduct (U.mulVec ei) (U.mulVec ei) :=
        Finset.sum_congr rfl fun _ _ ↦ sq _
      rw [hdp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
        Matrix.one_mulVec]
      dsimp only [ei]
      rw [single_dotProduct, Pi.single_eq_same, mul_one]
    have hspec_ei : quadFormMat Q (U.mulVec ei) = lam i := by
      rw [hQ_diag, quadFormMat_eq_dotProduct_mulVec_local]
      have hmv : (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec ei) =
          U.mulVec ((Matrix.diagonal lam).mulVec ei) := by
        calc (U * Matrix.diagonal lam * Uᵀ).mulVec (U.mulVec ei)
            = (U * Matrix.diagonal lam * (Uᵀ * U)).mulVec ei := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = U.mulVec ((Matrix.diagonal lam).mulVec ei) := by
              rw [hUtU, Matrix.mul_one, Matrix.mulVec_mulVec]
      rw [hmv, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
        Matrix.one_mulVec]
      dsimp only [ei]
      rw [single_dotProduct, one_mul, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one]
    rw [hnorm, mul_one, hspec_ei] at h1
    exact lt_of_lt_of_le hc h1
  exact (quadFormMat_inv_spectral_eq_symm hUtU hUUt hQ_diag hlam_pos).1

/-- Exact 2-site uncentered Gaussian Wick-square expectation `E[(ℓ₀ · v)² (ℓ₁ · v)²]`. -/
theorem multidim_gauss_pair_sq_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ₀ ℓ₁ : I → ℝ) :
    let g₀₀ := dotProduct ℓ₀ (Q⁻¹.mulVec ℓ₀)
    let g₁₁ := dotProduct ℓ₁ (Q⁻¹.mulVec ℓ₁)
    let g₀₁ := dotProduct ℓ₀ (Q⁻¹.mulVec ℓ₁)
    (∫ v : I → ℝ,
        (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      (g₀₀ * g₁₁ + 2 * g₀₁ ^ 2) * multidimGaussZ Q := by
  intro g₀₀ g₁₁ g₀₁
  have hQt := Q_inv_transpose_eq Q hQ hc hcoerc
  let G : ℝ → ℝ → (I → ℝ) → ℝ := fun t₀ t₁ v ↦
    (dotProduct (t₀ • ℓ₀ + t₁ • ℓ₁) v) ^ 4 * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
  have hint_G : ∀ t₀ t₁ : ℝ, Integrable (G t₀ t₁) volume :=
    fun t₀ t₁ ↦ integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc (t₀ • ℓ₀ + t₁ • ℓ₁) 2
  have hlhs : 24 * (∫ v : I → ℝ,
        (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ ∫ v : I → ℝ, G t₀ t₁ v)) := by
    rw [← integral_const_mul]
    have hpt : (fun v : I → ℝ ↦ 24 * ((dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))) =
        fun v ↦ diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ G t₀ t₁ v)) := by
      funext v
      dsimp only [G]
      have hdp : ∀ t₀ t₁ : ℝ, dotProduct (t₀ • ℓ₀ + t₁ • ℓ₁) v =
          t₀ * dotProduct ℓ₀ v + t₁ * dotProduct ℓ₁ v := fun t₀ t₁ ↦ by
        simp [add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp_rw [hdp]
      have hpull : diff2 (fun t₀ ↦ diff2 (fun t₁ ↦
            (t₀ * dotProduct ℓ₀ v + t₁ * dotProduct ℓ₁ v) ^ 4 *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))) =
          diff2 (fun t₀ ↦ diff2 (fun t₁ ↦
            (t₀ * dotProduct ℓ₀ v + t₁ * dotProduct ℓ₁ v) ^ 4)) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := by
        simp only [diff2_eq]; ring
      rw [hpull, pol2_monomial_eq]; ring
    rw [hpt, diff2_integral_eq _ (fun i₀ ↦ integrable_diff2_step (fun i₁ ↦ hint_G _ _))]
    unfold diff2
    exact Finset.sum_congr rfl fun i₀ _ ↦ congrArg (wt3 i₀ * ·)
      (diff2_integral_eq _ (fun i₁ ↦ hint_G _ _))
  have hrhs : diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ ∫ v : I → ℝ, G t₀ t₁ v)) =
      24 * ((g₀₀ * g₁₁ + 2 * g₀₁ ^ 2) * multidimGaussZ Q) := by
    have hev : ∀ t₀ t₁ : ℝ, (∫ v : I → ℝ, G t₀ t₁ v) =
        (3 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + 2 * t₀ * t₁ * g₀₁) ^ 2) * multidimGaussZ Q := by
      intro t₀ t₁
      have hm := multidim_gauss_even_linear_moment_eq Q hQ hc hcoerc (t₀ • ℓ₀ + t₁ • ℓ₁) 2
      have hod : oddDoubleFact 2 = 3 := by simp [oddDoubleFact]; norm_num
      rw [hod, quadFormMat_symm_pair hQt ℓ₀ ℓ₁ t₀ t₁] at hm
      exact hm
    simp_rw [hev]
    have hpull : diff2 (fun t₀ ↦ diff2 (fun t₁ ↦
          (3 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + 2 * t₀ * t₁ * g₀₁) ^ 2) * multidimGaussZ Q)) =
        diff2 (fun t₀ ↦ diff2 (fun t₁ ↦
          3 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + 2 * t₀ * t₁ * g₀₁) ^ 2)) * multidimGaussZ Q := by
      simp only [diff2_eq]; ring
    rw [hpull, pol2_cov_eq]; ring
  linarith

/-- Exact 4-site uncentered Gaussian Wick-square expectation `E[∏_{r < 4} (ℓ_r · v)²]`. -/
theorem multidim_gauss_four_sq_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → I → ℝ) :
    let g := fun r s : Fin 4 ↦ dotProduct (ℓ r) (Q⁻¹.mulVec (ℓ s))
    (∫ v : I → ℝ,
        (∏ r : Fin 4, (dotProduct (ℓ r) v) ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      rawWickSq4Real (g 0 0) (g 1 1) (g 2 2) (g 3 3)
        (g 0 1) (g 0 2) (g 0 3) (g 1 2) (g 1 3) (g 2 3) * multidimGaussZ Q := by
  intro g
  have hQt := Q_inv_transpose_eq Q hQ hc hcoerc
  let G : ℝ → ℝ → ℝ → ℝ → (I → ℝ) → ℝ := fun t₀ t₁ t₂ t₃ v ↦
    (dotProduct (t₀ • ℓ 0 + t₁ • ℓ 1 + t₂ • ℓ 2 + t₃ • ℓ 3) v) ^ 8 *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
  have hint_G : ∀ t₀ t₁ t₂ t₃ : ℝ, Integrable (G t₀ t₁ t₂ t₃) volume :=
    fun t₀ t₁ t₂ t₃ ↦ integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc _ 4
  have hlhs : 40320 * (∫ v : I → ℝ,
        (∏ r : Fin 4, (dotProduct (ℓ r) v) ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
        ∫ v : I → ℝ, G t₀ t₁ t₂ t₃ v)))) := by
    rw [← integral_const_mul]
    have hpt : (fun v : I → ℝ ↦ 40320 * ((∏ r : Fin 4, (dotProduct (ℓ r) v) ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))) =
        fun v ↦ diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
          G t₀ t₁ t₂ t₃ v)))) := by
      funext v
      dsimp only [G]
      have hdp : ∀ t₀ t₁ t₂ t₃ : ℝ,
          dotProduct (t₀ • ℓ 0 + t₁ • ℓ 1 + t₂ • ℓ 2 + t₃ • ℓ 3) v =
          t₀ * dotProduct (ℓ 0) v + t₁ * dotProduct (ℓ 1) v +
            t₂ * dotProduct (ℓ 2) v + t₃ * dotProduct (ℓ 3) v := fun t₀ t₁ t₂ t₃ ↦ by
        simp [add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp_rw [hdp]
      have hpull : diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
            (t₀ * dotProduct (ℓ 0) v + t₁ * dotProduct (ℓ 1) v +
              t₂ * dotProduct (ℓ 2) v + t₃ * dotProduct (ℓ 3) v) ^ 8 *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))))) =
          diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
            (t₀ * dotProduct (ℓ 0) v + t₁ * dotProduct (ℓ 1) v +
              t₂ * dotProduct (ℓ 2) v + t₃ * dotProduct (ℓ 3) v) ^ 8)))) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := by
        simp_rw [diff2_mul_const]
      rw [hpull, pol4_monomial_eq, Fin.prod_univ_four]; ring
    rw [hpt,
      diff2_integral_eq _ (fun i₀ ↦ integrable_diff2_step (fun i₁ ↦
        integrable_diff2_step (fun i₂ ↦ integrable_diff2_step (fun i₃ ↦
          hint_G (sten3 i₀) (sten3 i₁) (sten3 i₂) (sten3 i₃)))))]
    refine diff2_congr fun i₀ ↦ ?_
    rw [diff2_integral_eq _ (fun i₁ ↦ integrable_diff2_step (fun i₂ ↦
        integrable_diff2_step (fun i₃ ↦ hint_G (sten3 i₀) (sten3 i₁) (sten3 i₂) (sten3 i₃))))]
    refine diff2_congr fun i₁ ↦ ?_
    rw [diff2_integral_eq _ (fun i₂ ↦ integrable_diff2_step (fun i₃ ↦
        hint_G (sten3 i₀) (sten3 i₁) (sten3 i₂) (sten3 i₃)))]
    exact diff2_congr fun i₂ ↦
      diff2_integral_eq _ (fun i₃ ↦ hint_G (sten3 i₀) (sten3 i₁) (sten3 i₂) (sten3 i₃))
  have hrhs : diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
        ∫ v : I → ℝ, G t₀ t₁ t₂ t₃ v)))) =
      40320 * (rawWickSq4Real (g 0 0) (g 1 1) (g 2 2) (g 3 3)
        (g 0 1) (g 0 2) (g 0 3) (g 1 2) (g 1 3) (g 2 3) * multidimGaussZ Q) := by
    have hev : ∀ t₀ t₁ t₂ t₃ : ℝ, (∫ v : I → ℝ, G t₀ t₁ t₂ t₃ v) =
        (105 * (t₀ ^ 2 * g 0 0 + t₁ ^ 2 * g 1 1 + t₂ ^ 2 * g 2 2 + t₃ ^ 2 * g 3 3 +
          2 * t₀ * t₁ * g 0 1 + 2 * t₀ * t₂ * g 0 2 + 2 * t₀ * t₃ * g 0 3 +
          2 * t₁ * t₂ * g 1 2 + 2 * t₁ * t₃ * g 1 3 + 2 * t₂ * t₃ * g 2 3) ^ 4) *
        multidimGaussZ Q := by
      intro t₀ t₁ t₂ t₃
      have hm := multidim_gauss_even_linear_moment_eq Q hQ hc hcoerc
        (t₀ • ℓ 0 + t₁ • ℓ 1 + t₂ • ℓ 2 + t₃ • ℓ 3) 4
      have hod : oddDoubleFact 4 = 105 := by simp [oddDoubleFact]; norm_num
      rw [hod, quadFormMat_symm_four hQt ℓ t₀ t₁ t₂ t₃] at hm
      exact hm
    simp_rw [hev]
    have hpull : diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
          (105 * (t₀ ^ 2 * g 0 0 + t₁ ^ 2 * g 1 1 + t₂ ^ 2 * g 2 2 + t₃ ^ 2 * g 3 3 +
            2 * t₀ * t₁ * g 0 1 + 2 * t₀ * t₂ * g 0 2 + 2 * t₀ * t₃ * g 0 3 +
            2 * t₁ * t₂ * g 1 2 + 2 * t₁ * t₃ * g 1 3 + 2 * t₂ * t₃ * g 2 3) ^ 4) *
          multidimGaussZ Q)))) =
        diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ diff2 (fun t₃ ↦
          105 * (t₀ ^ 2 * g 0 0 + t₁ ^ 2 * g 1 1 + t₂ ^ 2 * g 2 2 + t₃ ^ 2 * g 3 3 +
            2 * t₀ * t₁ * g 0 1 + 2 * t₀ * t₂ * g 0 2 + 2 * t₀ * t₃ * g 0 3 +
            2 * t₁ * t₂ * g 1 2 + 2 * t₁ * t₃ * g 1 3 + 2 * t₂ * t₃ * g 2 3) ^ 4)))) *
        multidimGaussZ Q := by
      simp_rw [diff2_mul_const]
    rw [hpull, pol4_cov_eq]; ring
  linarith

/-- Centered single-channel quadratic form `(ℓ · v)² - ℓ · Q⁻¹ ℓ`. -/
def gaussCentredSq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (ℓ v : I → ℝ) : ℝ :=
  (dotProduct ℓ v) ^ 2 - dotProduct ℓ (Q⁻¹.mulVec ℓ)

private lemma int_add2 {I : Type*} [Fintype I] {f g : (I → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ v, f v + g v) = (∫ v, f v) + ∫ v, g v :=
  integral_add hf hg

private lemma int_sub2 {I : Type*} [Fintype I] {f g : (I → ℝ) → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ v, f v - g v) = (∫ v, f v) - ∫ v, g v :=
  integral_sub hf hg

private lemma int_sub_sub_add {I : Type*} [Fintype I]
    {f₀ f₁ f₂ f₃ : (I → ℝ) → ℝ} (c₁ c₂ c₃ : ℝ)
    (h₀ : Integrable f₀) (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (h₃ : Integrable f₃) :
    (∫ v, f₀ v - c₁ * f₁ v - c₂ * f₂ v + c₃ * f₃ v) =
      (∫ v, f₀ v) - c₁ * (∫ v, f₁ v) - c₂ * (∫ v, f₂ v) + c₃ * (∫ v, f₃ v) := by
  have i1 := h₁.const_mul c₁
  have i2 := h₂.const_mul c₂
  have i3 := h₃.const_mul c₃
  rw [int_add2 (f := fun v ↦ f₀ v - c₁ * f₁ v - c₂ * f₂ v) (g := fun v ↦ c₃ * f₃ v)
        ((h₀.sub i1).sub i2) i3,
      int_sub2 (f := fun v ↦ f₀ v - c₁ * f₁ v) (g := fun v ↦ c₂ * f₂ v) (h₀.sub i1) i2,
      int_sub2 (f := f₀) (g := fun v ↦ c₁ * f₁ v) h₀ i1,
      integral_const_mul, integral_const_mul, integral_const_mul]

private lemma integrable_centred_sq_prod2 {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ₀ ℓ₁ : I → ℝ) :
    Integrable (fun v : I → ℝ ↦
      gaussCentredSq Q ℓ₀ v * gaussCentredSq Q ℓ₁ v *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  let g₀₀ := dotProduct ℓ₀ (Q⁻¹.mulVec ℓ₀)
  let g₁₁ := dotProduct ℓ₁ (Q⁻¹.mulVec ℓ₁)
  obtain ⟨-, hint0, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hint_pair : Integrable (fun v : I → ℝ ↦
      (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
    have h4₀ := integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc ℓ₀ 2
    have h4₁ := integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc ℓ₁ 2
    have hcont : Continuous (fun v : I → ℝ ↦
        (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
      have hc₀ : Continuous (fun v : I → ℝ ↦ dotProduct ℓ₀ v) :=
        continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
      have hc₁ : Continuous (fun v : I → ℝ ↦ dotProduct ℓ₁ v) :=
        continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
      exact ((hc₀.pow 2).mul (hc₁.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_quadFormMat Q)))
    refine (h4₀.add h4₁).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    have hnn : 0 ≤ (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
    have hamgm : (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 ≤
        (dotProduct ℓ₀ v) ^ 4 + (dotProduct ℓ₁ v) ^ 4 := by
      nlinarith [sq_nonneg ((dotProduct ℓ₀ v) ^ 2 - (dotProduct ℓ₁ v) ^ 2)]
    have hm := mul_le_mul_of_nonneg_right hamgm (Real.exp_pos (-(1 / 2 : ℝ) * quadFormMat Q v)).le
    simp only [Pi.add_apply]
    linarith
  have h1₀ := (integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc ℓ₀ 1).const_mul g₁₁
  have h1₁ := (integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc ℓ₁ 1).const_mul g₀₀
  have h00 := hint0.const_mul (g₀₀ * g₁₁)
  refine (((hint_pair.sub h1₀).sub h1₁).add h00).congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply, gaussCentredSq, g₀₀, g₁₁]
  ring

/-- Exact 2-site centered Gaussian quadratic expectation `E[Ψ₀ Ψ₁] = 2 (ℓ₀ · Q⁻¹ ℓ₁)²`. -/
theorem multidim_gauss_centred_pair_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ₀ ℓ₁ : I → ℝ) :
    (∫ v : I → ℝ,
        gaussCentredSq Q ℓ₀ v * gaussCentredSq Q ℓ₁ v *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      2 * (dotProduct ℓ₀ (Q⁻¹.mulVec ℓ₁)) ^ 2 * multidimGaussZ Q := by
  let g₀₀ := dotProduct ℓ₀ (Q⁻¹.mulVec ℓ₀)
  let g₁₁ := dotProduct ℓ₁ (Q⁻¹.mulVec ℓ₁)
  let g₀₁ := dotProduct ℓ₀ (Q⁻¹.mulVec ℓ₁)
  obtain ⟨-, hint0, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hp2 := multidim_gauss_pair_sq_eq Q hQ hc hcoerc ℓ₀ ℓ₁
  have hm₀ := multidim_gauss_even_linear_moment_eq Q hQ hc hcoerc ℓ₀ 1
  have hm₁ := multidim_gauss_even_linear_moment_eq Q hQ hc hcoerc ℓ₁ 1
  have hod1 : oddDoubleFact 1 = 1 := by simp [oddDoubleFact]
  rw [hod1, one_mul, quadFormMat_eq_dotProduct_mulVec_local, pow_one] at hm₀ hm₁
  have hint_pair : Integrable (fun v : I → ℝ ↦
      (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
    have h4₀ := integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc ℓ₀ 2
    have h4₁ := integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc ℓ₁ 2
    have hcont : Continuous (fun v : I → ℝ ↦
        (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
      have hc₀ : Continuous (fun v : I → ℝ ↦ dotProduct ℓ₀ v) :=
        continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
      have hc₁ : Continuous (fun v : I → ℝ ↦ dotProduct ℓ₁ v) :=
        continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
      exact ((hc₀.pow 2).mul (hc₁.pow 2)).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_quadFormMat Q)))
    refine (h4₀.add h4₁).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    have hnn : 0 ≤ (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
    have hamgm : (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 ≤
        (dotProduct ℓ₀ v) ^ 4 + (dotProduct ℓ₁ v) ^ 4 := by
      nlinarith [sq_nonneg ((dotProduct ℓ₀ v) ^ 2 - (dotProduct ℓ₁ v) ^ 2)]
    have hm := mul_le_mul_of_nonneg_right hamgm (Real.exp_pos (-(1 / 2 : ℝ) * quadFormMat Q v)).le
    simp only [Pi.add_apply]; linarith
  have h1₀ := integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc ℓ₀ 1
  have h1₁ := integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc ℓ₁ 1
  have hexp : (fun v : I → ℝ ↦ gaussCentredSq Q ℓ₀ v * gaussCentredSq Q ℓ₁ v *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      fun v ↦ (((dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) -
          g₁₁ * ((dotProduct ℓ₀ v) ^ 2 * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))) -
        g₀₀ * ((dotProduct ℓ₁ v) ^ 2 * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))) +
      (g₀₀ * g₁₁) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := by
    funext v; dsimp only [gaussCentredSq, g₀₀, g₁₁]; ring
  rw [hexp, int_sub_sub_add g₁₁ g₀₀ (g₀₀ * g₁₁) hint_pair h1₀ h1₁ hint0, hp2, hm₀, hm₁]
  change (g₀₀ * g₁₁ + 2 * g₀₁ ^ 2) * multidimGaussZ Q -
        g₁₁ * (g₀₀ * multidimGaussZ Q) -
      g₀₀ * (g₁₁ * multidimGaussZ Q) +
    g₀₀ * g₁₁ * multidimGaussZ Q = 2 * g₀₁ ^ 2 * multidimGaussZ Q
  ring

private lemma pol3_monomial_eq (x₀ x₁ x₂ : ℝ) :
    diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦
      (t₀ * x₀ + t₁ * x₁ + t₂ * x₂) ^ 6))) =
      720 * (x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2) := by
  simp only [diff2_eq]; ring

private lemma pol3_cov_eq (g₀₀ g₁₁ g₂₂ g₀₁ g₀₂ g₁₂ : ℝ) :
    diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦
      15 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + t₂ ^ 2 * g₂₂ +
        2 * t₀ * t₁ * g₀₁ + 2 * t₀ * t₂ * g₀₂ + 2 * t₁ * t₂ * g₁₂) ^ 3))) =
      720 * (g₀₀ * g₁₁ * g₂₂ +
        2 * (g₀₀ * g₁₂ ^ 2 + g₁₁ * g₀₂ ^ 2 + g₂₂ * g₀₁ ^ 2) +
        8 * g₀₁ * g₁₂ * g₀₂) := by
  simp only [diff2_eq]; ring

private lemma quadFormMat_symm_three {I : Type*} [Fintype I]
    {S : Matrix I I ℝ} (hSt : Sᵀ = S) (ℓ₀ ℓ₁ ℓ₂ : I → ℝ) (t₀ t₁ t₂ : ℝ) :
    quadFormMat S (t₀ • ℓ₀ + t₁ • ℓ₁ + t₂ • ℓ₂) =
      t₀ ^ 2 * dotProduct ℓ₀ (S.mulVec ℓ₀) +
        t₁ ^ 2 * dotProduct ℓ₁ (S.mulVec ℓ₁) +
        t₂ ^ 2 * dotProduct ℓ₂ (S.mulVec ℓ₂) +
        2 * t₀ * t₁ * dotProduct ℓ₀ (S.mulVec ℓ₁) +
        2 * t₀ * t₂ * dotProduct ℓ₀ (S.mulVec ℓ₂) +
        2 * t₁ * t₂ * dotProduct ℓ₁ (S.mulVec ℓ₂) := by
  rw [quadFormMat_eq_dotProduct_mulVec_local]
  have h10 : dotProduct ℓ₁ (S.mulVec ℓ₀) = dotProduct ℓ₀ (S.mulVec ℓ₁) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt, dotProduct_comm]
  have h20 : dotProduct ℓ₂ (S.mulVec ℓ₀) = dotProduct ℓ₀ (S.mulVec ℓ₂) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt, dotProduct_comm]
  have h21 : dotProduct ℓ₂ (S.mulVec ℓ₁) = dotProduct ℓ₁ (S.mulVec ℓ₂) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSt, dotProduct_comm]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, h10, h20, h21]
  ring

private lemma multidim_gauss_three_sq_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ₀ ℓ₁ ℓ₂ : I → ℝ) :
    let g₀₀ := dotProduct ℓ₀ (Q⁻¹.mulVec ℓ₀)
    let g₁₁ := dotProduct ℓ₁ (Q⁻¹.mulVec ℓ₁)
    let g₂₂ := dotProduct ℓ₂ (Q⁻¹.mulVec ℓ₂)
    let g₀₁ := dotProduct ℓ₀ (Q⁻¹.mulVec ℓ₁)
    let g₀₂ := dotProduct ℓ₀ (Q⁻¹.mulVec ℓ₂)
    let g₁₂ := dotProduct ℓ₁ (Q⁻¹.mulVec ℓ₂)
    (∫ v : I → ℝ,
        (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 * (dotProduct ℓ₂ v) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      (g₀₀ * g₁₁ * g₂₂ +
        2 * (g₀₀ * g₁₂ ^ 2 + g₁₁ * g₀₂ ^ 2 + g₂₂ * g₀₁ ^ 2) +
        8 * g₀₁ * g₁₂ * g₀₂) * multidimGaussZ Q := by
  intro g₀₀ g₁₁ g₂₂ g₀₁ g₀₂ g₁₂
  have hQt := Q_inv_transpose_eq Q hQ hc hcoerc
  let G : ℝ → ℝ → ℝ → (I → ℝ) → ℝ := fun t₀ t₁ t₂ v ↦
    (dotProduct (t₀ • ℓ₀ + t₁ • ℓ₁ + t₂ • ℓ₂) v) ^ 6 *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
  have hint_G : ∀ t₀ t₁ t₂ : ℝ, Integrable (G t₀ t₁ t₂) volume :=
    fun t₀ t₁ t₂ ↦ integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc _ 3
  have hlhs : 720 * (∫ v : I → ℝ,
        (dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 * (dotProduct ℓ₂ v) ^ 2 *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) =
      diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ ∫ v : I → ℝ, G t₀ t₁ t₂ v))) := by
    rw [← integral_const_mul]
    have hpt : (fun v : I → ℝ ↦ 720 *
          ((dotProduct ℓ₀ v) ^ 2 * (dotProduct ℓ₁ v) ^ 2 * (dotProduct ℓ₂ v) ^ 2 *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))) =
        fun v ↦ diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ G t₀ t₁ t₂ v))) := by
      funext v; dsimp only [G]
      have hdp : ∀ t₀ t₁ t₂ : ℝ, dotProduct (t₀ • ℓ₀ + t₁ • ℓ₁ + t₂ • ℓ₂) v =
          t₀ * dotProduct ℓ₀ v + t₁ * dotProduct ℓ₁ v + t₂ * dotProduct ℓ₂ v := fun _ _ _ ↦ by
        simp [add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp_rw [hdp]
      have hpull : diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦
            (t₀ * dotProduct ℓ₀ v + t₁ * dotProduct ℓ₁ v + t₂ * dotProduct ℓ₂ v) ^ 6 *
              Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)))) =
          diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦
            (t₀ * dotProduct ℓ₀ v + t₁ * dotProduct ℓ₁ v + t₂ * dotProduct ℓ₂ v) ^ 6))) *
            Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) := by
        simp only [diff2_eq]; ring
      rw [hpull, pol3_monomial_eq]; ring
    rw [hpt,
      diff2_integral_eq _ (fun i₀ ↦ integrable_diff2_step (fun i₁ ↦
        integrable_diff2_step (fun i₂ ↦ hint_G (sten3 i₀) (sten3 i₁) (sten3 i₂))))]
    refine diff2_congr fun i₀ ↦ ?_
    rw [diff2_integral_eq _ (fun i₁ ↦ integrable_diff2_step (fun i₂ ↦
        hint_G (sten3 i₀) (sten3 i₁) (sten3 i₂)))]
    exact diff2_congr fun i₁ ↦
      diff2_integral_eq _ (fun i₂ ↦ hint_G (sten3 i₀) (sten3 i₁) (sten3 i₂))
  have hrhs : diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦ ∫ v : I → ℝ, G t₀ t₁ t₂ v))) =
      720 * ((g₀₀ * g₁₁ * g₂₂ +
        2 * (g₀₀ * g₁₂ ^ 2 + g₁₁ * g₀₂ ^ 2 + g₂₂ * g₀₁ ^ 2) +
        8 * g₀₁ * g₁₂ * g₀₂) * multidimGaussZ Q) := by
    have hev : ∀ t₀ t₁ t₂ : ℝ, (∫ v : I → ℝ, G t₀ t₁ t₂ v) =
        (15 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + t₂ ^ 2 * g₂₂ +
          2 * t₀ * t₁ * g₀₁ + 2 * t₀ * t₂ * g₀₂ + 2 * t₁ * t₂ * g₁₂) ^ 3) *
        multidimGaussZ Q := by
      intro t₀ t₁ t₂
      have hm := multidim_gauss_even_linear_moment_eq Q hQ hc hcoerc
        (t₀ • ℓ₀ + t₁ • ℓ₁ + t₂ • ℓ₂) 3
      have hod : oddDoubleFact 3 = 15 := by simp [oddDoubleFact]; norm_num
      rw [hod, quadFormMat_symm_three hQt ℓ₀ ℓ₁ ℓ₂ t₀ t₁ t₂] at hm
      exact hm
    simp_rw [hev]
    have hpull : diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦
          (15 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + t₂ ^ 2 * g₂₂ +
            2 * t₀ * t₁ * g₀₁ + 2 * t₀ * t₂ * g₀₂ + 2 * t₁ * t₂ * g₁₂) ^ 3) *
          multidimGaussZ Q))) =
        diff2 (fun t₀ ↦ diff2 (fun t₁ ↦ diff2 (fun t₂ ↦
          15 * (t₀ ^ 2 * g₀₀ + t₁ ^ 2 * g₁₁ + t₂ ^ 2 * g₂₂ +
            2 * t₀ * t₁ * g₀₁ + 2 * t₀ * t₂ * g₀₂ + 2 * t₁ * t₂ * g₁₂) ^ 3))) *
        multidimGaussZ Q := by
      simp only [diff2_eq]; ring
    rw [hpull, pol3_cov_eq]; ring
  linarith

private lemma integrable_prod_linear_sq {I : Type*} [Fintype I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    {m : ℕ} (L : Fin m → I → ℝ) :
    Integrable (fun v : I → ℝ ↦
      (∏ r : Fin m, (dotProduct (L r) v) ^ 2) *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨-, hint0, -⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
    refine hint0.congr (Eventually.of_forall fun v ↦ ?_)
    simp
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hsum_int : Integrable (fun v : I → ℝ ↦ ∑ r : Fin m,
        (dotProduct (L r) v) ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) volume :=
      integrable_finsetSum Finset.univ fun r _ ↦
        integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc (L r) m
    have hcont : Continuous (fun v : I → ℝ ↦
        (∏ r : Fin m, (dotProduct (L r) v) ^ 2) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) := by
      have hcp : Continuous (fun v : I → ℝ ↦ ∏ r : Fin m, (dotProduct (L r) v) ^ 2) :=
        continuous_finsetProd _ fun r _ ↦
          (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)).pow 2
      exact hcp.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_quadFormMat Q)))
    refine hsum_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    have hnn : 0 ≤ ∏ r : Fin m, (dotProduct (L r) v) ^ 2 :=
      Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_pos (Real.exp_pos _)]
    -- Bound `∏_{r < m} a_r ≤ (max_r a_r)^m ≤ ∑_r a_r^m` for `a_r = (dotProduct (L r) v)^2 ≥ 0`!
    have hex_max : ∃ r₀ ∈ (Finset.univ : Finset (Fin m)),
        ∀ r ∈ (Finset.univ : Finset (Fin m)),
          (dotProduct (L r) v) ^ 2 ≤ (dotProduct (L r₀) v) ^ 2 :=
      Finset.exists_max_image Finset.univ (fun r ↦ (dotProduct (L r) v) ^ 2)
        ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    obtain ⟨r₀, _, hr₀⟩ := hex_max
    have hprod_le : (∏ r : Fin m, (dotProduct (L r) v) ^ 2) ≤ (dotProduct (L r₀) v) ^ (2 * m) := by
      have hind : ∀ S : Finset (Fin m),
          (∏ r ∈ S, (dotProduct (L r) v) ^ 2) ≤ ((dotProduct (L r₀) v) ^ 2) ^ S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
            pow_succ' ((dotProduct (L r₀) v) ^ 2) S.card]
          exact mul_le_mul (hr₀ a (Finset.mem_univ a)) ih
            (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
      calc (∏ r : Fin m, (dotProduct (L r) v) ^ 2)
          ≤ ((dotProduct (L r₀) v) ^ 2) ^ (Finset.univ : Finset (Fin m)).card := hind Finset.univ
        _ = ((dotProduct (L r₀) v) ^ 2) ^ m := by rw [Finset.card_univ, Fintype.card_fin]
        _ = (dotProduct (L r₀) v) ^ (2 * m) := (pow_mul _ 2 m).symm
    have hsingle_le : (dotProduct (L r₀) v) ^ (2 * m) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) ≤
        ∑ r : Fin m, (dotProduct (L r) v) ^ (2 * m) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v) :=
      Finset.single_le_sum
        (f := fun r : Fin m ↦ (dotProduct (L r) v) ^ (2 * m) *
          Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v))
        (fun r _ ↦ mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)
          (Real.exp_pos _).le)
        (Finset.mem_univ r₀)
    exact (mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le).trans hsingle_le

/-- Exact 4-site centered Gaussian quadratic connected cumulant (`16`-cycle / `48`-contraction
    identity on `I → ℝ`): all diagonal self-contractions `g_{rr}` and disconnected `(2, 2)`
    pairings cancel identically, leaving `16` times the sum of the three 4-cycles. -/
theorem multidim_gauss_quad_four_conn_eq {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → I → ℝ) :
    let g := fun r s : Fin 4 ↦ dotProduct (ℓ r) (Q⁻¹.mulVec (ℓ s))
    let Z := multidimGaussZ Q
    let E4 := (∫ v : I → ℝ, (∏ r : Fin 4, gaussCentredSq Q (ℓ r) v) *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z
    let E2 := fun r s : Fin 4 ↦ (∫ v : I → ℝ,
      gaussCentredSq Q (ℓ r) v * gaussCentredSq Q (ℓ s) v *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z
    E4 - E2 0 1 * E2 2 3 - E2 0 2 * E2 1 3 - E2 0 3 * E2 1 2 =
      16 * (g 0 1 * g 1 2 * g 2 3 * g 0 3 +
            g 0 1 * g 1 3 * g 2 3 * g 0 2 +
            g 0 2 * g 1 2 * g 1 3 * g 0 3) := by
  intro g Z E4 E2
  obtain ⟨hdet_pos, hint0, hZ_formula⟩ := gaussian_multidim_integral_eq_det Q hQ hc hcoerc
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    rw [hZ_formula]
    exact div_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _) (Real.sqrt_pos.mpr hdet_pos)
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  have hE2 : ∀ r s : Fin 4, E2 r s = 2 * (g r s) ^ 2 := fun r s ↦ by
    dsimp only [E2, Z, g]
    rw [multidim_gauss_centred_pair_eq Q hQ hc hcoerc (ℓ r) (ℓ s), mul_div_cancel_right₀ _ hZ_ne]
  -- Evaluate `E4` by expanding `∏_{r < 4} (a_r - c_r)` into the 16 subsets `S ⊆ Fin 4`!
  -- Each subset `S` is a product of `|S|` squares `(ℓ_r · v)^2`:
  -- `|S| = 4` (1), `|S| = 3` (4), `|S| = 2` (6), `|S| = 1` (4), `|S| = 0` (1)!
  let W := fun v : I → ℝ ↦ Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)
  let A₀ := fun v : I → ℝ ↦ (dotProduct (ℓ 0) v) ^ 2
  let A₁ := fun v : I → ℝ ↦ (dotProduct (ℓ 1) v) ^ 2
  let A₂ := fun v : I → ℝ ↦ (dotProduct (ℓ 2) v) ^ 2
  let A₃ := fun v : I → ℝ ↦ (dotProduct (ℓ 3) v) ^ 2
  -- Use `integrable_prod_linear_sq` to get `Integrable` of all 16 monomials in 1 line each!
  have hi4 : Integrable (fun v ↦ (A₀ v * A₁ v * A₂ v * A₃ v) * W v) := by
    refine (integrable_prod_linear_sq Q hQ hc hcoerc ℓ).congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only [A₀, A₁, A₂, A₃, W]; rw [Fin.prod_univ_four]
  have hi3 : ∀ r₀ r₁ r₂ : Fin 4,
      Integrable (fun v ↦ ((dotProduct (ℓ r₀) v) ^ 2 * (dotProduct (ℓ r₁) v) ^ 2 *
        (dotProduct (ℓ r₂) v) ^ 2) * W v) := fun r₀ r₁ r₂ ↦ by
    refine (integrable_prod_linear_sq Q hQ hc hcoerc ![ℓ r₀, ℓ r₁, ℓ r₂]).congr
      (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [Fin.prod_univ_three]; rfl
  have hi2 : ∀ r₀ r₁ : Fin 4,
      Integrable (fun v ↦ ((dotProduct (ℓ r₀) v) ^ 2 * (dotProduct (ℓ r₁) v) ^ 2) * W v) :=
    fun r₀ r₁ ↦ by
      refine (integrable_prod_linear_sq Q hQ hc hcoerc ![ℓ r₀, ℓ r₁]).congr
        (Eventually.of_forall fun v ↦ ?_)
      dsimp only; rw [Fin.prod_univ_two]; rfl
  have hi1 : ∀ r₀ : Fin 4,
      Integrable (fun v ↦ (dotProduct (ℓ r₀) v) ^ 2 * W v) :=
    fun r₀ ↦ integrable_even_linear_pow_mul_gauss Q hQ hc hcoerc (ℓ r₀) 1
  -- Integral evaluations for `|S| = 4, 3, 2, 1, 0`:
  have hev4 : (∫ v, (A₀ v * A₁ v * A₂ v * A₃ v) * W v) =
      rawWickSq4Real (g 0 0) (g 1 1) (g 2 2) (g 3 3)
        (g 0 1) (g 0 2) (g 0 3) (g 1 2) (g 1 3) (g 2 3) * Z := by
    have h := multidim_gauss_four_sq_eq Q hQ hc hcoerc ℓ
    have hfn : (fun v ↦ (∏ r : Fin 4, (dotProduct (ℓ r) v) ^ 2) * W v) =
        fun v ↦ (A₀ v * A₁ v * A₂ v * A₃ v) * W v := by
      funext v; rw [Fin.prod_univ_four]
    rwa [hfn] at h
  have hev3 := fun r₀ r₁ r₂ : Fin 4 ↦
    multidim_gauss_three_sq_eq Q hQ hc hcoerc (ℓ r₀) (ℓ r₁) (ℓ r₂)
  have hev2 := fun r₀ r₁ : Fin 4 ↦ multidim_gauss_pair_sq_eq Q hQ hc hcoerc (ℓ r₀) (ℓ r₁)
  have hev1 : ∀ r₀ : Fin 4, (∫ v, (dotProduct (ℓ r₀) v) ^ 2 * W v) = g r₀ r₀ * Z := fun r₀ ↦ by
    have hm := multidim_gauss_even_linear_moment_eq Q hQ hc hcoerc (ℓ r₀) 1
    have hod1 : oddDoubleFact 1 = 1 := by simp [oddDoubleFact]
    rw [hod1, one_mul, quadFormMat_eq_dotProduct_mulVec_local, pow_one] at hm
    exact hm
  let T16 : (I → ℝ) → ℝ := fun v ↦
    (A₀ v * A₁ v * A₂ v * A₃ v) * W v
    - g 3 3 * ((A₀ v * A₁ v * A₂ v) * W v)
    - g 2 2 * ((A₀ v * A₁ v * A₃ v) * W v)
    - g 1 1 * ((A₀ v * A₂ v * A₃ v) * W v)
    - g 0 0 * ((A₁ v * A₂ v * A₃ v) * W v)
    + (g 2 2 * g 3 3) * ((A₀ v * A₁ v) * W v)
    + (g 1 1 * g 3 3) * ((A₀ v * A₂ v) * W v)
    + (g 1 1 * g 2 2) * ((A₀ v * A₃ v) * W v)
    + (g 0 0 * g 3 3) * ((A₁ v * A₂ v) * W v)
    + (g 0 0 * g 2 2) * ((A₁ v * A₃ v) * W v)
    + (g 0 0 * g 1 1) * ((A₂ v * A₃ v) * W v)
    - (g 1 1 * g 2 2 * g 3 3) * (A₀ v * W v)
    - (g 0 0 * g 2 2 * g 3 3) * (A₁ v * W v)
    - (g 0 0 * g 1 1 * g 3 3) * (A₂ v * W v)
    - (g 0 0 * g 1 1 * g 2 2) * (A₃ v * W v)
    + (g 0 0 * g 1 1 * g 2 2 * g 3 3) * W v
  have hpt16 : (fun v ↦ (∏ r : Fin 4, gaussCentredSq Q (ℓ r) v) * W v) = T16 := by
    funext v
    rw [Fin.prod_univ_four]
    dsimp only [T16, gaussCentredSq, A₀, A₁, A₂, A₃, g]
    ring
  -- Evaluate `∫ T16` in 3 clean group chunks (`G_a`, `G_b`, `G_c`)!
  let G_a : (I → ℝ) → ℝ := fun v ↦
    (A₀ v * A₁ v * A₂ v * A₃ v) * W v
    - g 3 3 * ((A₀ v * A₁ v * A₂ v) * W v)
    - g 2 2 * ((A₀ v * A₁ v * A₃ v) * W v)
    - g 1 1 * ((A₀ v * A₂ v * A₃ v) * W v)
    - g 0 0 * ((A₁ v * A₂ v * A₃ v) * W v)
  let G_b : (I → ℝ) → ℝ := fun v ↦
    (g 2 2 * g 3 3) * ((A₀ v * A₁ v) * W v)
    + (g 1 1 * g 3 3) * ((A₀ v * A₂ v) * W v)
    + (g 1 1 * g 2 2) * ((A₀ v * A₃ v) * W v)
    + (g 0 0 * g 3 3) * ((A₁ v * A₂ v) * W v)
    + (g 0 0 * g 2 2) * ((A₁ v * A₃ v) * W v)
    + (g 0 0 * g 1 1) * ((A₂ v * A₃ v) * W v)
  let G_c : (I → ℝ) → ℝ := fun v ↦
    -(g 1 1 * g 2 2 * g 3 3) * (A₀ v * W v)
    - (g 0 0 * g 2 2 * g 3 3) * (A₁ v * W v)
    - (g 0 0 * g 1 1 * g 3 3) * (A₂ v * W v)
    - (g 0 0 * g 1 1 * g 2 2) * (A₃ v * W v)
    + (g 0 0 * g 1 1 * g 2 2 * g 3 3) * W v
  have hT_split : T16 = fun v ↦ G_a v + G_b v + G_c v := by
    funext v; dsimp only [T16, G_a, G_b, G_c]; ring
  have hi_Ga : Integrable G_a :=
    (((hi4.sub ((hi3 0 1 2).const_mul _)).sub ((hi3 0 1 3).const_mul _)).sub
      ((hi3 0 2 3).const_mul _)).sub ((hi3 1 2 3).const_mul _)
  have hi_Gb : Integrable G_b :=
    ((((((hi2 0 1).const_mul _).add ((hi2 0 2).const_mul _)).add ((hi2 0 3).const_mul _)).add
      ((hi2 1 2).const_mul _)).add ((hi2 1 3).const_mul _)).add ((hi2 2 3).const_mul _)
  have hi_Gc : Integrable G_c :=
    ((((hi1 0).const_mul _).sub ((hi1 1).const_mul _)).sub ((hi1 2).const_mul _)).sub
      ((hi1 3).const_mul _) |>.add (hint0.const_mul _)
  have hint_Ga : (∫ v, G_a v) =
      (rawWickSq4Real (g 0 0) (g 1 1) (g 2 2) (g 3 3)
          (g 0 1) (g 0 2) (g 0 3) (g 1 2) (g 1 3) (g 2 3)
        - g 3 3 * (g 0 0 * g 1 1 * g 2 2 +
            2 * (g 0 0 * g 1 2 ^ 2 + g 1 1 * g 0 2 ^ 2 + g 2 2 * g 0 1 ^ 2) +
            8 * g 0 1 * g 1 2 * g 0 2)
        - g 2 2 * (g 0 0 * g 1 1 * g 3 3 +
            2 * (g 0 0 * g 1 3 ^ 2 + g 1 1 * g 0 3 ^ 2 + g 3 3 * g 0 1 ^ 2) +
            8 * g 0 1 * g 1 3 * g 0 3)
        - g 1 1 * (g 0 0 * g 2 2 * g 3 3 +
            2 * (g 0 0 * g 2 3 ^ 2 + g 2 2 * g 0 3 ^ 2 + g 3 3 * g 0 2 ^ 2) +
            8 * g 0 2 * g 2 3 * g 0 3)
        - g 0 0 * (g 1 1 * g 2 2 * g 3 3 +
            2 * (g 1 1 * g 2 3 ^ 2 + g 2 2 * g 1 3 ^ 2 + g 3 3 * g 1 2 ^ 2) +
            8 * g 1 2 * g 2 3 * g 1 3)) * Z := by
    let p₀ : (I → ℝ) → ℝ := fun v ↦ (A₀ v * A₁ v * A₂ v * A₃ v) * W v
    let p₁ : (I → ℝ) → ℝ := fun v ↦ g 3 3 * ((A₀ v * A₁ v * A₂ v) * W v)
    let p₂ : (I → ℝ) → ℝ := fun v ↦ g 2 2 * ((A₀ v * A₁ v * A₃ v) * W v)
    let p₃ : (I → ℝ) → ℝ := fun v ↦ g 1 1 * ((A₀ v * A₂ v * A₃ v) * W v)
    let p₄ : (I → ℝ) → ℝ := fun v ↦ g 0 0 * ((A₁ v * A₂ v * A₃ v) * W v)
    have i₁ : Integrable p₁ := (hi3 0 1 2).const_mul _
    have i₂ : Integrable p₂ := (hi3 0 1 3).const_mul _
    have i₃ : Integrable p₃ := (hi3 0 2 3).const_mul _
    have i₄ : Integrable p₄ := (hi3 1 2 3).const_mul _
    change (∫ v, p₀ v - p₁ v - p₂ v - p₃ v - p₄ v) = _
    rw [int_sub2 (f := fun v ↦ p₀ v - p₁ v - p₂ v - p₃ v) (g := p₄)
          (((hi4.sub i₁).sub i₂).sub i₃) i₄,
        int_sub2 (f := fun v ↦ p₀ v - p₁ v - p₂ v) (g := p₃) ((hi4.sub i₁).sub i₂) i₃,
        int_sub2 (f := fun v ↦ p₀ v - p₁ v) (g := p₂) (hi4.sub i₁) i₂,
        int_sub2 (f := p₀) (g := p₁) hi4 i₁]
    dsimp only [p₀, p₁, p₂, p₃, p₄]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    change (∫ v, (A₀ v * A₁ v * A₂ v * A₃ v) * W v)
        - g 3 3 * (∫ v, A₀ v * A₁ v * A₂ v * W v)
        - g 2 2 * (∫ v, A₀ v * A₁ v * A₃ v * W v)
        - g 1 1 * (∫ v, A₀ v * A₂ v * A₃ v * W v)
        - g 0 0 * (∫ v, A₁ v * A₂ v * A₃ v * W v) = _
    rw [hev4, hev3 0 1 2, hev3 0 1 3, hev3 0 2 3, hev3 1 2 3]
    dsimp only [Z, g]; ring
  have hint_Gb : (∫ v, G_b v) =
      ((g 2 2 * g 3 3) * (g 0 0 * g 1 1 + 2 * g 0 1 ^ 2) +
       (g 1 1 * g 3 3) * (g 0 0 * g 2 2 + 2 * g 0 2 ^ 2) +
       (g 1 1 * g 2 2) * (g 0 0 * g 3 3 + 2 * g 0 3 ^ 2) +
       (g 0 0 * g 3 3) * (g 1 1 * g 2 2 + 2 * g 1 2 ^ 2) +
       (g 0 0 * g 2 2) * (g 1 1 * g 3 3 + 2 * g 1 3 ^ 2) +
       (g 0 0 * g 1 1) * (g 2 2 * g 3 3 + 2 * g 2 3 ^ 2)) * Z := by
    let q₁ : (I → ℝ) → ℝ := fun v ↦ (g 2 2 * g 3 3) * ((A₀ v * A₁ v) * W v)
    let q₂ : (I → ℝ) → ℝ := fun v ↦ (g 1 1 * g 3 3) * ((A₀ v * A₂ v) * W v)
    let q₃ : (I → ℝ) → ℝ := fun v ↦ (g 1 1 * g 2 2) * ((A₀ v * A₃ v) * W v)
    let q₄ : (I → ℝ) → ℝ := fun v ↦ (g 0 0 * g 3 3) * ((A₁ v * A₂ v) * W v)
    let q₅ : (I → ℝ) → ℝ := fun v ↦ (g 0 0 * g 2 2) * ((A₁ v * A₃ v) * W v)
    let q₆ : (I → ℝ) → ℝ := fun v ↦ (g 0 0 * g 1 1) * ((A₂ v * A₃ v) * W v)
    have j₁ : Integrable q₁ := (hi2 0 1).const_mul _
    have j₂ : Integrable q₂ := (hi2 0 2).const_mul _
    have j₃ : Integrable q₃ := (hi2 0 3).const_mul _
    have j₄ : Integrable q₄ := (hi2 1 2).const_mul _
    have j₅ : Integrable q₅ := (hi2 1 3).const_mul _
    have j₆ : Integrable q₆ := (hi2 2 3).const_mul _
    change (∫ v, q₁ v + q₂ v + q₃ v + q₄ v + q₅ v + q₆ v) = _
    rw [int_add2 (f := fun v ↦ q₁ v + q₂ v + q₃ v + q₄ v + q₅ v) (g := q₆)
          ((((j₁.add j₂).add j₃).add j₄).add j₅) j₆,
        int_add2 (f := fun v ↦ q₁ v + q₂ v + q₃ v + q₄ v) (g := q₅)
          (((j₁.add j₂).add j₃).add j₄) j₅,
        int_add2 (f := fun v ↦ q₁ v + q₂ v + q₃ v) (g := q₄) ((j₁.add j₂).add j₃) j₄,
        int_add2 (f := fun v ↦ q₁ v + q₂ v) (g := q₃) (j₁.add j₂) j₃,
        int_add2 (f := q₁) (g := q₂) j₁ j₂]
    dsimp only [q₁, q₂, q₃, q₄, q₅, q₆]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul, integral_const_mul]
    change (g 2 2 * g 3 3) * (∫ v, A₀ v * A₁ v * W v) +
        (g 1 1 * g 3 3) * (∫ v, A₀ v * A₂ v * W v) +
        (g 1 1 * g 2 2) * (∫ v, A₀ v * A₃ v * W v) +
        (g 0 0 * g 3 3) * (∫ v, A₁ v * A₂ v * W v) +
        (g 0 0 * g 2 2) * (∫ v, A₁ v * A₃ v * W v) +
        (g 0 0 * g 1 1) * (∫ v, A₂ v * A₃ v * W v) = _
    rw [hev2 0 1, hev2 0 2, hev2 0 3, hev2 1 2, hev2 1 3, hev2 2 3]
    dsimp only [Z, g]; ring
  have hint_Gc : (∫ v, G_c v) = -3 * (g 0 0 * g 1 1 * g 2 2 * g 3 3) * Z := by
    let r₀ : (I → ℝ) → ℝ := fun v ↦ -(g 1 1 * g 2 2 * g 3 3) * (A₀ v * W v)
    let r₁ : (I → ℝ) → ℝ := fun v ↦ (g 0 0 * g 2 2 * g 3 3) * (A₁ v * W v)
    let r₂ : (I → ℝ) → ℝ := fun v ↦ (g 0 0 * g 1 1 * g 3 3) * (A₂ v * W v)
    let r₃ : (I → ℝ) → ℝ := fun v ↦ (g 0 0 * g 1 1 * g 2 2) * (A₃ v * W v)
    let r₄ : (I → ℝ) → ℝ := fun v ↦ (g 0 0 * g 1 1 * g 2 2 * g 3 3) * W v
    have k₀ : Integrable r₀ := (hi1 0).const_mul _
    have k₁ : Integrable r₁ := (hi1 1).const_mul _
    have k₂ : Integrable r₂ := (hi1 2).const_mul _
    have k₃ : Integrable r₃ := (hi1 3).const_mul _
    have k₄ : Integrable r₄ := hint0.const_mul _
    change (∫ v, r₀ v - r₁ v - r₂ v - r₃ v + r₄ v) = _
    rw [int_add2 (f := fun v ↦ r₀ v - r₁ v - r₂ v - r₃ v) (g := r₄)
          (((k₀.sub k₁).sub k₂).sub k₃) k₄,
        int_sub2 (f := fun v ↦ r₀ v - r₁ v - r₂ v) (g := r₃) ((k₀.sub k₁).sub k₂) k₃,
        int_sub2 (f := fun v ↦ r₀ v - r₁ v) (g := r₂) (k₀.sub k₁) k₂,
        int_sub2 (f := r₀) (g := r₁) k₀ k₁]
    dsimp only [r₀, r₁, r₂, r₃, r₄]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul,
        hev1 0, hev1 1, hev1 2, hev1 3]
    change -(g 1 1 * g 2 2 * g 3 3) * (g 0 0 * Z)
        - (g 0 0 * g 2 2 * g 3 3) * (g 1 1 * Z)
        - (g 0 0 * g 1 1 * g 3 3) * (g 2 2 * Z)
        - (g 0 0 * g 1 1 * g 2 2) * (g 3 3 * Z)
        + (g 0 0 * g 1 1 * g 2 2 * g 3 3) * Z = _
    ring
  have hE4_eq : E4 =
      4 * (g 0 1 ^ 2 * g 2 3 ^ 2 + g 0 2 ^ 2 * g 1 3 ^ 2 + g 0 3 ^ 2 * g 1 2 ^ 2) +
      16 * (g 0 1 * g 1 2 * g 2 3 * g 0 3 +
            g 0 1 * g 1 3 * g 2 3 * g 0 2 +
            g 0 2 * g 1 2 * g 1 3 * g 0 3) := by
    dsimp only [E4]
    change (∫ v, (∏ r : Fin 4, gaussCentredSq Q (ℓ r) v) * W v) / Z = _
    rw [hpt16, hT_split,
        int_add2 (f := fun v ↦ G_a v + G_b v) (g := G_c) (hi_Ga.add hi_Gb) hi_Gc,
        int_add2 (f := G_a) (g := G_b) hi_Ga hi_Gb,
        hint_Ga, hint_Gb, hint_Gc]
    have hsum : (rawWickSq4Real (g 0 0) (g 1 1) (g 2 2) (g 3 3)
            (g 0 1) (g 0 2) (g 0 3) (g 1 2) (g 1 3) (g 2 3)
          - g 3 3 * (g 0 0 * g 1 1 * g 2 2 +
              2 * (g 0 0 * g 1 2 ^ 2 + g 1 1 * g 0 2 ^ 2 + g 2 2 * g 0 1 ^ 2) +
              8 * g 0 1 * g 1 2 * g 0 2)
          - g 2 2 * (g 0 0 * g 1 1 * g 3 3 +
              2 * (g 0 0 * g 1 3 ^ 2 + g 1 1 * g 0 3 ^ 2 + g 3 3 * g 0 1 ^ 2) +
              8 * g 0 1 * g 1 3 * g 0 3)
          - g 1 1 * (g 0 0 * g 2 2 * g 3 3 +
              2 * (g 0 0 * g 2 3 ^ 2 + g 2 2 * g 0 3 ^ 2 + g 3 3 * g 0 2 ^ 2) +
              8 * g 0 2 * g 2 3 * g 0 3)
          - g 0 0 * (g 1 1 * g 2 2 * g 3 3 +
              2 * (g 1 1 * g 2 3 ^ 2 + g 2 2 * g 1 3 ^ 2 + g 3 3 * g 1 2 ^ 2) +
              8 * g 1 2 * g 2 3 * g 1 3)) * Z +
        ((g 2 2 * g 3 3) * (g 0 0 * g 1 1 + 2 * g 0 1 ^ 2) +
         (g 1 1 * g 3 3) * (g 0 0 * g 2 2 + 2 * g 0 2 ^ 2) +
         (g 1 1 * g 2 2) * (g 0 0 * g 3 3 + 2 * g 0 3 ^ 2) +
         (g 0 0 * g 3 3) * (g 1 1 * g 2 2 + 2 * g 1 2 ^ 2) +
         (g 0 0 * g 2 2) * (g 1 1 * g 3 3 + 2 * g 1 3 ^ 2) +
         (g 0 0 * g 1 1) * (g 2 2 * g 3 3 + 2 * g 2 3 ^ 2)) * Z +
        -3 * (g 0 0 * g 1 1 * g 2 2 * g 3 3) * Z =
        (4 * (g 0 1 ^ 2 * g 2 3 ^ 2 + g 0 2 ^ 2 * g 1 3 ^ 2 + g 0 3 ^ 2 * g 1 2 ^ 2) +
         16 * (g 0 1 * g 1 2 * g 2 3 * g 0 3 +
               g 0 1 * g 1 3 * g 2 3 * g 0 2 +
               g 0 2 * g 1 2 * g 1 3 * g 0 3)) * Z := by
      dsimp only [rawWickSq4Real]; ring
    rw [hsum, mul_div_cancel_right₀ _ hZ_ne]
  rw [hE4_eq, hE2 0 1, hE2 2 3, hE2 0 2, hE2 1 3, hE2 0 3, hE2 1 2]
  ring

/-- **UPSW2 (`simpleLie_gauss_quad_ursell_sixteen_cycles_and_pos`):**
    Welds the multidimensional Lebesgue Gaussian 4-point connected cumulant identity
    (`multidim_gauss_quad_four_conn_eq`) with `simpleLieDim L ≥ 3` and `PU1`'s `48 = 16 + 32`
    planar-square Wick budget:
    1. Across `(simpleLieDim L)` independent Lie-algebra copies, the connected 4-point cumulant
       scales by `(simpleLieDim L : ℝ) ≥ 3` and equals `16 * simpleLieDim L` times the sum of
       the three 4-cycles;
    2. Whenever all six off-diagonal pair covariances `g_{rs}` (`r < s`) are strictly positive,
       the connected 4-point cumulant is strictly bounded below by `48 * g_min ^ 4 > 0`
       (`16 * 3 = 48`, matching `wickSquareAdjCount + wickSquareCrossCount = 48`). -/
theorem simpleLie_gauss_quad_ursell_sixteen_cycles_and_pos
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℝ) (hQ : Q.IsHermitian) {c_min : ℝ} (hc : 0 < c_min)
    (hcoerc : ∀ v : I → ℝ, c_min * (∑ i : I, (v i) ^ 2) ≤ quadFormMat Q v)
    (ℓ : Fin 4 → I → ℝ)
    {g_min : ℝ} (hg_min : 0 < g_min)
    (hg_pos : ∀ r s : Fin 4, r < s → g_min ≤ dotProduct (ℓ r) (Q⁻¹.mulVec (ℓ s))) :
    let g := fun r s : Fin 4 ↦ dotProduct (ℓ r) (Q⁻¹.mulVec (ℓ s))
    let Z := multidimGaussZ Q
    let E4 := (∫ v : I → ℝ, (∏ r : Fin 4, gaussCentredSq Q (ℓ r) v) *
      Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z
    let E2 := fun r s : Fin 4 ↦ (∫ v : I → ℝ,
      gaussCentredSq Q (ℓ r) v * gaussCentredSq Q (ℓ s) v *
        Real.exp (-(1 / 2 : ℝ) * quadFormMat Q v)) / Z
    let U4_one := E4 - E2 0 1 * E2 2 3 - E2 0 2 * E2 1 3 - E2 0 3 * E2 1 2
    3 ≤ simpleLieDim L ∧
    wickSquareAdjCount + wickSquareCrossCount = 48 ∧
    (simpleLieDim L : ℝ) * U4_one =
      16 * (simpleLieDim L : ℝ) *
        (g 0 1 * g 1 2 * g 2 3 * g 0 3 +
          g 0 1 * g 1 3 * g 2 3 * g 0 2 +
          g 0 2 * g 1 2 * g 1 3 * g 0 3) ∧
    144 * g_min ^ 4 ≤ (simpleLieDim L : ℝ) * U4_one := by
  intro g Z E4 E2 U4_one
  have h3 : 3 ≤ simpleLieDim L := three_le_finrank_lieTangent L
  have h3R : (3 : ℝ) ≤ (simpleLieDim L : ℝ) := by exact_mod_cast h3
  have hu4 := multidim_gauss_quad_four_conn_eq Q hQ hc hcoerc ℓ
  have h01 := hg_pos 0 1 (by decide)
  have h02 := hg_pos 0 2 (by decide)
  have h03 := hg_pos 0 3 (by decide)
  have h12 := hg_pos 1 2 (by decide)
  have h13 := hg_pos 1 3 (by decide)
  have h23 := hg_pos 2 3 (by decide)
  have hcyc : ∀ a b c d : ℝ, g_min ≤ a → g_min ≤ b → g_min ≤ c → g_min ≤ d →
      g_min ^ 4 ≤ a * b * c * d := fun a b c d ha hb hc' hd ↦ by
    have hnn : 0 ≤ g_min := hg_min.le
    calc g_min ^ 4 = (g_min * g_min) * (g_min * g_min) := by ring
      _ ≤ (a * b) * (c * d) :=
          mul_le_mul (mul_le_mul ha hb hnn (hnn.trans ha))
            (mul_le_mul hc' hd hnn (hnn.trans hc')) (mul_nonneg hnn hnn)
            (mul_nonneg (hnn.trans ha) (hnn.trans hb))
      _ = a * b * c * d := by ring
  have hc1 := hcyc _ _ _ _ h01 h12 h23 h03
  have hc2 := hcyc _ _ _ _ h01 h13 h23 h02
  have hc3 := hcyc _ _ _ _ h02 h12 h13 h03
  have hu4_ge : 48 * g_min ^ 4 ≤ U4_one := by
    dsimp only [U4_one]; rw [hu4]; linarith
  refine ⟨h3, by decide, ?_, ?_⟩
  · dsimp only [U4_one]; rw [hu4]; ring
  · calc 144 * g_min ^ 4 = 3 * (48 * g_min ^ 4) := by ring
      _ ≤ (simpleLieDim L : ℝ) * U4_one :=
          mul_le_mul h3R hu4_ge (by positivity) (by linarith)

/-! ## Part 1 (`UPSW3`): Faithful-Carrier Multiscale RG Cumulant Transmission & Jacobian Weld -/

/-- Exact `ζ ^ 4` scalar homogeneity of `iterCoarseCumulant4` under `iterStapledBoltzmann4D`. -/
theorem iterCoarseCumulant4_smul
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (aSeq : ℕ → ℝ) (β₀ ζ : ℝ) (Nc : Fin 4 → ℕ) [∀ μ, NeZero (Nc μ)] (r : ℕ)
    (Φ : Fin 4 → (Link4D Nc → G) → ℝ) :
    iterCoarseCumulant4 G s aSeq β₀ Nc r (fun i V ↦ ζ * Φ i V) =
      ζ ^ 4 * iterCoarseCumulant4 G s aSeq β₀ Nc r Φ := by
  have hpull : ∀ (g : (Link4D Nc → G) → ℝ) (c : ℝ),
      iterCoarseExpect G s aSeq β₀ Nc r (fun V ↦ c * g V) =
        c * iterCoarseExpect G s aSeq β₀ Nc r g := fun g c ↦ by
    unfold iterCoarseExpect
    rw [← mul_div_assoc, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun V ↦ by ring)
  have h4 : (fun V : Link4D Nc → G ↦ ∏ i : Fin 4, (ζ * Φ i V)) =
      fun V ↦ ζ ^ 4 * ∏ i : Fin 4, Φ i V := by
    funext V; rw [Fin.prod_univ_four, Fin.prod_univ_four]; ring
  have h2 : ∀ i j : Fin 4,
      (fun V : Link4D Nc → G ↦ (ζ * Φ i V) * (ζ * Φ j V)) =
        fun V ↦ ζ ^ 2 * (Φ i V * Φ j V) := fun i j ↦ by
    funext V; ring
  unfold iterCoarseCumulant4
  rw [h4, hpull _ (ζ ^ 4),
    h2 0 1, hpull _ (ζ ^ 2), h2 2 3, hpull _ (ζ ^ 2),
    h2 0 2, hpull _ (ζ ^ 2), h2 1 3, hpull _ (ζ ^ 2),
    h2 0 3, hpull _ (ζ ^ 2), h2 1 2, hpull _ (ζ ^ 2)]
  ring

/-- **UPSW3a (`faithful_uv_jacobian_prod_enclosure`):**
    Callan-Symanzik two-loop vertex Jacobian product enclosure directly on
    `faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc` for any compact connected simple Lie group
    `(G_sc, L_sc)` and faithful carrier `F_sc : FaithfulGaugeCarrier G_sc d_sc`. -/
theorem faithful_uv_jacobian_prod_enclosure
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    {β_sc : ℝ} (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    {δβ_sc : ℕ → ℝ} (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    {s₁ : ℕ} (hs₁_pos : 1 ≤ s₁)
    (hs₁_large : 1024 * C_Z ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ))
    (r : ℕ) (ε : ℕ → ℝ)
    (hε : ∀ j < r,
      |ε j| ≤ C_Z / (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc (s₁ + j)) ^ 2) :
    let ζ := ∏ j ∈ Finset.range r, (1 + ε j)
    (63 / 64 : ℝ) ≤ ζ ∧ ζ ≤ (65 / 64 : ℝ) ∧ |ζ ^ 4 - 1| ≤ 1 / 16 := by
  set r_K := killingCouplingRatio F_sc L_sc
  set β_c := β_sc / r_K
  set δβ_c : ℕ → ℝ := fun m ↦ δβ_sc m / r_K
  have hid0 := killingCouplingRatio_pos_and_schedule_eq F_sc L_sc (fun _ ↦ 1) β_c δβ_c 0
  have hr_pos : 0 < r_K := hid0.1
  have hr_ne : r_K ≠ 0 := hr_pos.ne'
  have hsl_eq : faithfulOneLoopSlope F_sc = r_K * oneLoopBetaSlope4D G_sc L_sc := hid0.2.1
  have hβc : 2 * oneLoopBetaSlope4D G_sc L_sc ≤ β_c := by
    dsimp only [β_c]; rw [le_div_iff₀ hr_pos]; linarith [hβ_sc, hsl_eq]
  have hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G_sc L_sc ≤ δβ_c m := fun m ↦ by
    dsimp only [δβ_c]; rw [le_div_iff₀ hr_pos]; linarith [hδ_sc_lo m, hsl_eq]
  have hsched_eq : ∀ k : ℕ,
      faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc k =
        r_K * twoLoopBetaSchedule G_sc L_sc β_c δβ_c k := fun k ↦ by
    have hk := (killingCouplingRatio_pos_and_schedule_eq F_sc L_sc (fun _ ↦ 1) β_c δβ_c k).2.2.2
    have hrβ : r_K * β_c = β_sc := mul_div_cancel₀ β_sc hr_ne
    have hrδ : r_K * δβ_c k = δβ_sc k := mul_div_cancel₀ (δβ_sc k) hr_ne
    rw [hrβ, hrδ] at hk
    exact hk.symm
  have hs₁_c : 1024 * (C_Z / r_K ^ 2) ≤ (oneLoopBetaSlope4D G_sc L_sc) ^ 2 * (s₁ : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hr_pos 2)]
    calc 1024 * C_Z ≤ (faithfulOneLoopSlope F_sc) ^ 2 * (s₁ : ℝ) := hs₁_large
      _ = (oneLoopBetaSlope4D G_sc L_sc) ^ 2 * (s₁ : ℝ) * r_K ^ 2 := by rw [hsl_eq]; ring
  refine uv_jacobian_prod_enclosure L_sc hβc hδ_lo (div_nonneg hC_Z (sq_nonneg r_K))
    hs₁_pos hs₁_c r ε fun j hj ↦ ?_
  calc |ε j|
      ≤ C_Z / (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc (s₁ + j)) ^ 2 := hε j hj
    _ = (C_Z / r_K ^ 2) / (twoLoopBetaSchedule G_sc L_sc β_c δβ_c (s₁ + j)) ^ 2 := by
        rw [hsched_eq (s₁ + j), mul_pow, div_div]

/-- **UPSW3b (`faithful_planar_square_uv_box_cumulant_asymptotic`):**
    Faithful-carrier (`F_sc : FaithfulGaugeCarrier G_sc d_sc`) planar-square UV box cumulant
    asymptotic on `killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ` and
    `canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)`. -/
theorem faithful_planar_square_uv_box_cumulant_asymptotic
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (K : ℕ → ℕ)
    (s₀ : ℕ) {s₁ : ℕ} (hs₁_pos : 1 ≤ s₁)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    (hs₁_large : 1024 * C_Z ≤ (oneLoopBetaSlope4D G L) ^ 2 * (s₁ : ℝ))
    (ε_jac : ℕ → ℕ → ℝ)
    (hε_jac : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ C_Z / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (U_coarse : ℕ → SpacetimeN 4 → ℝ)
    (htrans : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let r₀ := uvOctaveScale ℓ_conf s₀ / 20
        let ζ := ∏ j ∈ Finset.range (m - s₁), (1 + ε_jac m j)
        let β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
        |(canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ζ ^ 4 * U_coarse m x| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
        |U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    let T₀ := uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀
    let r₀ := uvOctaveScale ℓ_conf s₀ / 20
    let δ4 := (1 / 2 : ℝ) * ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) *
      g_floor ^ 4 * quadIntegralProd T₀
    0 < δ4 ∧
    (∀ᶠ m : ℕ in atTop,
      ∀ x : SpacetimeN 4, (∀ i : Fin 4, T₀.f i (x i) ≠ 0) →
        let β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
        |(canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4| ≤
          (1 / 2 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4)) ∧
    ∀ᶠ m : ℕ in atTop,
      δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          (fun j ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ j)
          (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ := by
  have hd_pos : 0 < lieDimOf G L :=
    lt_of_lt_of_le (by decide : 0 < 3) (three_le_finrank_lieTangent L)
  have hbox_sc : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
        |(canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 4 : ℝ) *
            (ymFreeUrsell4 (lieDimOf G L)
              (squareConfig4D (uvOctaveScale ℓ_conf s₀ / 20)) * (g_eff m) ^ 4) := by
    filter_upwards [htrans] with m ⟨hgm, hxm⟩
    refine ⟨hgm, fun x hx ↦ ?_⟩
    set r₀ := uvOctaveScale ℓ_conf s₀ / 20
    set B₀ := ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4
    set ζ := ∏ j ∈ Finset.range (m - s₁), (1 + ε_jac m j)
    have hr₀ : 0 < r₀ := by dsimp only [r₀, uvOctaveScale]; positivity
    have hU₀_pos : 0 < ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) :=
      (tetraConfig4D_vanishing_vs_squareConfig4D_pos L hr₀).2.1
    have hB₀_nn : 0 ≤ B₀ := mul_nonneg hU₀_pos.le (by positivity)
    obtain ⟨h1, h2⟩ := hxm x hx
    have hvar := ymFreeUrsell4_uvPlanarSquare_rel_variation L hℓ s₀ hx
    have hBx_le : |ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤ (5 / 4 : ℝ) * B₀ := by
      have hg4_nn : 0 ≤ (g_eff m) ^ 4 := by positivity
      have hv : |ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4 - B₀| ≤ (1 / 4 : ℝ) * B₀ := by
        dsimp only [B₀]
        rw [← sub_mul, abs_mul, abs_of_nonneg hg4_nn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hvar hg4_nn
      have ht := abs_add_le (ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4 - B₀) B₀
      rw [sub_add_cancel, abs_of_nonneg hB₀_nn] at ht
      linarith
    have hU_le : |U_coarse m x| ≤ (21 / 16 : ℝ) * B₀ := by
      have ht := abs_add_le (U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4)
        (ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4)
      rw [sub_add_cancel] at ht
      linarith
    have hζ := (uv_jacobian_prod_enclosure L hβc hδ_lo hC_Z hs₁_pos hs₁_large (m - s₁)
      (ε_jac m) (hε_jac m)).2.2
    have hζ_diff : |ζ ^ 4 * U_coarse m x - U_coarse m x| ≤ (21 / 256 : ℝ) * B₀ := by
      have hrew : ζ ^ 4 * U_coarse m x - U_coarse m x = (ζ ^ 4 - 1) * U_coarse m x := by ring
      rw [hrew, abs_mul]
      calc |ζ ^ 4 - 1| * |U_coarse m x|
          ≤ (1 / 16 : ℝ) * ((21 / 16 : ℝ) * B₀) :=
            mul_le_mul hζ hU_le (abs_nonneg _) (by norm_num)
        _ = (21 / 256 : ℝ) * B₀ := by ring
    set A := (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
      connSiteCumulant4 G_sc F_sc.wilsonPlaq
        (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
        (cube4 (twoLoopTorusSide M₀ K m)) (plaqCubeCellField F_sc.wilsonPlaq)
        (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
          (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i))
    have htri : |A - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
        |A - ζ ^ 4 * U_coarse m x| + |ζ ^ 4 * U_coarse m x - U_coarse m x| +
          |U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| := by
      have t1 := abs_add_le (A - ζ ^ 4 * U_coarse m x)
        (ζ ^ 4 * U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4)
      have t2 := abs_add_le (ζ ^ 4 * U_coarse m x - U_coarse m x)
        (U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4)
      simp only [sub_add_sub_cancel] at t1 t2
      linarith
    linarith
  exact hUrsell4_lb_of_uv_pointwise_box L (continuous_charPlaq G_sc F_sc.rep)
    (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
    (fun j ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ j)
    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀))
    hℓ s₀ hg_floor g_eff hbox_sc

private lemma connSiteCumulant4_plaqCubeCellField_congr_box
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {N₁ N₂ : Fin 4 → ℕ}
    [i₁ : ∀ μ, NeZero (N₁ μ)] [i₂ : ∀ μ, NeZero (N₂ μ)]
    (hN : N₁ = N₂) (c : Fin 4 → Fin 4 → ℤ) :
    connSiteCumulant4 G s β N₁ (plaqCubeCellField s) (fun i ↦ idxSite N₁ (c i)) =
      connSiteCumulant4 G s β N₂ (plaqCubeCellField s) (fun i ↦ idxSite N₂ (c i)) := by
  subst hN
  have hi : i₁ = i₂ := Subsingleton.elim _ _
  subst hi
  rfl

private lemma neZero_uvCoarseSide {M₀ : ℕ} [NeZero M₀] (K : ℕ → ℕ) (s₁ m : ℕ) :
    NeZero (uvCoarseSide M₀ K s₁ m) :=
  ⟨(twoLoopTorusSide_pos (Nat.pos_of_ne_zero (NeZero.ne M₀)) (fun _ ↦ K m) s₁).ne'⟩

/-- **UPSW3c (`iterStapled_local_transfer_to_faithful_hUrsell4_lb`):**
    End-to-end multiscale RG localization-and-fibre-cluster weld into `hUrsell4_lb_sc`:
    combines `uvOctave_dyadic_box_and_scale_split`,
    `connSiteCumulant4_iterStapled_local_transfer_le`, `iterCoarseCumulant4_smul`,
    `uv_jacobian_prod_enclosure`, and `faithful_planar_square_uv_box_cumulant_asymptotic`
    to discharge `hUrsell4_lb_sc` on `faithfulRescaledCubeFam F_sc` from `r = m - s₁`
    blocking localization (`htail`), conditional fibre cluster bounds (`hfib4`, `hfib2`),
    and coarse-octave `s₁` box evaluation (`hcoarse`). -/
theorem iterStapled_local_transfer_to_faithful_hUrsell4_lb
    {G_sc G : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (K : ℕ → ℕ)
    (s₀ : ℕ) {s₁ : ℕ} (hs₁_pos : 1 ≤ s₁)
    {C_Z : ℝ} (hC_Z : 0 ≤ C_Z)
    (hs₁_large : 1024 * C_Z ≤ (oneLoopBetaSlope4D G L) ^ 2 * (s₁ : ℝ))
    (ε_jac aSeq : ℕ → ℕ → ℝ)
    (hε_jac : ∀ m j : ℕ, j < m - s₁ →
      |ε_jac m j| ≤ C_Z / (twoLoopBetaSchedule G L β_cross δβ (s₁ + j)) ^ 2)
    {g_floor : ℝ} (hg_floor : 0 < g_floor) (g_eff : ℕ → ℝ)
    (Φ : ∀ m : ℕ, SpacetimeN 4 → Fin 4 →
      (Link4D (cube4 (uvCoarseSide M₀ K s₁ m)) → G_sc) → ℝ)
    (hΦ_cont : ∀ (m : ℕ) (x : SpacetimeN 4) (i : Fin 4), Continuous (Φ m x i))
    (M_loc ε_tail ε_fib2 ε_fib4 : ℕ → ℝ)
    (hdesc : ∀ᶠ m : ℕ in atTop,
      letI : NeZero (uvCoarseSide M₀ K s₁ m) := neZero_uvCoarseSide K s₁ m
      let Nc := cube4 (uvCoarseSide M₀ K s₁ m)
      let r := m - s₁
      let β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
      let Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m
      let ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
      let r₀ := uvOctaveScale ℓ_conf s₀ / 20
      let B_loc := (65 / 64 : ℝ) * M_loc m
      0 ≤ M_loc m ∧ 0 ≤ ε_tail m ∧ 0 ≤ ε_fib2 m ∧
      g_floor ≤ |g_eff m| ∧
      ε_fib4 m + 4 * (B_loc + ε_tail m) ^ 3 * ε_tail m +
          6 * (B_loc + ε_tail m) ^ 2 * (2 * B_loc * ε_tail m + (ε_tail m) ^ 2) +
          3 * (2 * (B_loc + ε_tail m) ^ 2 * ε_fib2 m + (ε_fib2 m) ^ 2) ≤
        (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let σ_x : Fin 4 → Site4D (scaleBox4D r Nc) :=
          fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc), |Φ m x i V| ≤ M_loc m) ∧
        (∀ (i : Fin 4) (V : Link4D Nc → G_sc),
          |iterCondExpect G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) V -
            ζ * Φ m x i V| ≤ ε_tail m) ∧
        (∀ V : Link4D Nc → G_sc,
          |iterCondProdDefect4 G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r
              (fun i U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U) V| ≤ ε_fib4 m) ∧
        (∀ i j : Fin 4, i ≠ j → ∀ V : Link4D Nc → G_sc,
          |iterCondCov2 G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x i) U)
              (fun U ↦ Z_m * centred F_sc.wilsonPlaq β_sc (scaleBox4D r Nc)
                (plaqCubeCellField F_sc.wilsonPlaq) (σ_x j) U) V| ≤ ε_fib2 m) ∧
        |iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m) β_sc Nc r (Φ m x) -
            ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4)) :
    ∃ (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ), 0 < δ4 ∧
      ∀ᶠ m : ℕ in atTop,
        δ4 ≤ ‖ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            (fun j ↦ killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ j)
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖ := by
  let U_coarse : ℕ → SpacetimeN 4 → ℝ := fun m x ↦
    letI : NeZero (uvCoarseSide M₀ K s₁ m) := neZero_uvCoarseSide K s₁ m
    iterCoarseCumulant4 G_sc F_sc.wilsonPlaq (aSeq m)
      (killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m)
      (cube4 (uvCoarseSide M₀ K s₁ m)) (m - s₁) (Φ m x)
  have hs_sc : Continuous F_sc.wilsonPlaq := continuous_charPlaq G_sc F_sc.rep
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₀ K m) :=
    fun m ↦ ⟨(twoLoopTorusSide_pos hM₀_pos K m).ne'⟩
  have htrans : ∀ᶠ m : ℕ in atTop,
      g_floor ≤ |g_eff m| ∧
      ∀ x : SpacetimeN 4,
        (∀ i : Fin 4, (uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀).f i (x i) ≠ 0) →
        let r₀ := uvOctaveScale ℓ_conf s₀ / 20
        let ζ := ∏ j ∈ Finset.range (m - s₁), (1 + ε_jac m j)
        let β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
        |(canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 4 *
            connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)
              (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
                (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) -
          ζ ^ 4 * U_coarse m x| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4) ∧
        |U_coarse m x - ymFreeUrsell4 (lieDimOf G L) x * (g_eff m) ^ 4| ≤
          (1 / 16 : ℝ) * (ymFreeUrsell4 (lieDimOf G L) (squareConfig4D r₀) * (g_eff m) ^ 4) := by
    filter_upwards [Filter.eventually_ge_atTop s₁, hdesc] with m hsm hm
    let _ : NeZero (uvCoarseSide M₀ K s₁ m) := neZero_uvCoarseSide K s₁ m
    obtain ⟨hM_nn, hεt_nn, hεf2_nn, hgm, herr_le, hxm⟩ := hm
    refine ⟨hgm, fun x hx ↦ ?_⟩
    obtain ⟨hloc_x, htail_x, hfib4_x, hfib2_x, hcoarse_x⟩ := hxm x hx
    set Nc := cube4 (uvCoarseSide M₀ K s₁ m)
    set r := m - s₁
    set β_sc := killingCouplingRatio F_sc L * twoLoopBetaSchedule G L β_cross δβ m
    set Z_m := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m
    set ζ := ∏ j ∈ Finset.range r, (1 + ε_jac m j)
    have hζ_enc := uv_jacobian_prod_enclosure L hβc hδ_lo hC_Z hs₁_pos hs₁_large r
      (ε_jac m) (hε_jac m)
    have hζ_nn : 0 ≤ ζ := le_trans (by norm_num) hζ_enc.1
    have hζ_hi : ζ ≤ 65 / 64 := hζ_enc.2.1
    have hbox_eq : scaleBox4D r Nc = cube4 (twoLoopTorusSide M₀ K m) :=
      (uvOctave_dyadic_box_and_scale_split L hℓ K s₀ s₁ m hsm).2.1
    have hconn_eq : connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
          (cube4 (twoLoopTorusSide M₀ K m)) (plaqCubeCellField F_sc.wilsonPlaq)
          (fun i ↦ idxSite (cube4 (twoLoopTorusSide M₀ K m))
            (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) =
        connSiteCumulant4 G_sc F_sc.wilsonPlaq β_sc
          (scaleBox4D r Nc) (plaqCubeCellField F_sc.wilsonPlaq)
          (fun i ↦ idxSite (scaleBox4D r Nc)
            (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i)) :=
      (connSiteCumulant4_plaqCubeCellField_congr_box F_sc.wilsonPlaq β_sc hbox_eq
        (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x)).symm
    have hloc_ζ : ∀ (i : Fin 4) (V : Link4D Nc → G_sc),
        |ζ * Φ m x i V| ≤ (65 / 64 : ℝ) * M_loc m := fun i V ↦ by
      rw [abs_mul, abs_of_nonneg hζ_nn]
      exact mul_le_mul hζ_hi (hloc_x i V) (abs_nonneg _) (by norm_num)
    have htr := connSiteCumulant4_iterStapled_local_transfer_le G_sc hs_sc (aSeq m) β_sc Z_m
      Nc r (fun y ↦ continuous_plaqCubeCellField hs_sc y)
      (fun i ↦ idxSite (scaleBox4D r Nc) (cellIdx (twoLoopSpacing ℓ_conf M₀ m) 4 x i))
      (Φ := fun i V ↦ ζ * Φ m x i V)
      (fun i ↦ continuous_const.mul (hΦ_cont m x i))
      (mul_nonneg (by norm_num) hM_nn) hεt_nn hεf2_nn
      hloc_ζ htail_x hfib4_x hfib2_x
    rw [iterCoarseCumulant4_smul] at htr
    refine ⟨?_, hcoarse_x⟩
    rw [hconn_eq]
    exact htr.trans herr_le
  have hasymp := faithful_planar_square_uv_box_cumulant_asymptotic F_sc L hℓ hβc hδ_lo K
    s₀ hs₁_pos hC_Z hs₁_large ε_jac hε_jac hg_floor g_eff U_coarse htrans
  exact ⟨uvPlanarSquareQuadruple4D ℓ_conf hℓ s₀, _, hasymp.1, hasymp.2.2⟩

/-! ## Part 2 (`UPSW4`): Turnkey Form-B → `GroundedYangMills4D` & `CQL3a` Continuum Welds -/

private lemma pow_add_one_le_add_one_pow {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    c ^ (m + 1) + 1 ≤ (c + 1) ^ (m + 1) := by
  induction m with
  | zero => rw [Nat.zero_add, pow_one, pow_one]
  | succ n ih =>
    calc c ^ (n + 2) + 1
        = c ^ (n + 1) * c + 1 := by rw [pow_succ]
      _ ≤ c ^ (n + 1) * (c + 1) + (c + 1) := by
          have hp : 0 ≤ c ^ (n + 1) := pow_nonneg hc _
          nlinarith
      _ = (c ^ (n + 1) + 1) * (c + 1) := by ring
      _ ≤ (c + 1) ^ (n + 1) * (c + 1) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (c + 1) ^ (n + 2) := by ring

/-- **UPSW4a (`faithfulFormB_quotientSchedule_and_doublings`):**
    Converts Form B on `(G_sc, F_sc)` (`faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc`) into the
    exact Killing-matched quotient schedule `(β_cross, δβ)` on `(G, L)` (`transmutedLambdaYM =
    faithfulTransmutedLambdaYM`) AND unconditionally constructs an infrared doubling sequence
    `K : ℕ → ℕ` (`∀ m, K_min m ≤ K m`, `Tendsto K atTop atTop`) satisfying `(1 + |Z_sc m|)^p → 0`,
    `|Z_sc m|^p → 0`, and `|Z_G m|^p → 0` for all `p : ℕ`. -/
theorem faithfulFormB_quotientSchedule_and_doublings
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_sc : ℝ} {δβ_sc : ℕ → ℝ}
    (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_faithful : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (K_min : ℕ → ℕ) :
    let r := killingCouplingRatio F_sc L
    let β_cross := β_sc / r
    let δβ := fun m : ℕ ↦ δβ_sc m / r
    0 < r ∧
    2 * oneLoopBetaSlope4D G L ≤ β_cross ∧
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) ∧
    Tendsto δβ atTop (𝓝 0) ∧
    faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ β_sc =
      transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    (∀ m : ℕ,
      r * twoLoopBetaSchedule G L β_cross δβ m =
        faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m) ∧
    (∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (r * twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80) ∧
    ∃ K : ℕ → ℕ,
      (∀ m : ℕ, K_min m ≤ K m) ∧
      Tendsto K atTop atTop ∧
      (∀ p : ℕ, Tendsto
        (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
          (1 + |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m|) ^ p)
        atTop (𝓝 0)) ∧
      (∀ p : ℕ, Tendsto
        (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
          |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m| ^ p)
        atTop (𝓝 0)) ∧
      (∀ p : ℕ, Tendsto
        (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
          |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p)
        atTop (𝓝 0)) := by
  intro r β_cross δβ
  have hid0 := killingCouplingRatio_pos_and_schedule_eq F_sc L (fun _ ↦ 1) β_cross δβ 0
  have hr_pos : 0 < r := hid0.1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hsl_eq : faithfulOneLoopSlope F_sc = r * oneLoopBetaSlope4D G L := hid0.2.1
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross := by
    dsimp only [β_cross]; rw [le_div_iff₀ hr_pos]; linarith [hβ_sc, hsl_eq]
  have hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m := fun m ↦ by
    dsimp only [δβ]; rw [le_div_iff₀ hr_pos]; linarith [hδ_sc_lo m, hsl_eq]
  have hδ_zero : Tendsto δβ atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ δβ_sc m / r) atTop (𝓝 (0 / r)) := hδ_sc_zero.div_const r
    rwa [zero_div] at h0
  have hΛ_eq : faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ β_sc =
      transmutedLambdaYM G L ℓ_conf M₀ β_cross := by
    unfold faithfulTransmutedLambdaYM transmutedLambdaYM
    have hrat : β_sc / faithfulOneLoopSlope F_sc = β_cross / oneLoopBetaSlope4D G L := by
      have hrβ : β_sc = r * β_cross := (mul_div_cancel₀ β_sc hr_ne).symm
      rw [hrβ, hsl_eq, mul_div_mul_left β_cross _ hr_ne]
    rw [hrat, neg_div]
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hΛ_pos : 0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross :=
    transmutedLambdaYM_pos G L hℓ hM₀_pos β_cross
  have hsched_eq : ∀ m : ℕ,
      r * twoLoopBetaSchedule G L β_cross δβ m =
        faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m := fun m ↦ by
    have hm := (killingCouplingRatio_pos_and_schedule_eq F_sc L (fun _ ↦ 1) β_cross δβ m).2.2.2
    have hrβ : r * β_cross = β_sc := mul_div_cancel₀ β_sc hr_ne
    have hrδ : r * δβ m = δβ_sc m := mul_div_cancel₀ (δβ_sc m) hr_ne
    rw [hrβ, hrδ] at hm
    exact hm
  have hcold_sc : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (r * twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80 := fun m ↦ by
    rw [hsched_eq m]; exact hcold_faithful m
  let Z_env : ℕ → ℝ := fun m ↦
    1 + |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m| +
      |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m|
  obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings Z_env
  let K : ℕ → ℕ := fun m ↦ max (K₀ m) (K_min m)
  obtain ⟨hK_top, hdec_env⟩ := hK₀ K (fun m ↦ le_max_left _ _)
  have hdec1 : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        (1 + |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m|) ^ p)
      atTop (𝓝 0) := fun p ↦ by
    refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) (hdec_env p)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (by positivity) ?_ p
    have hnn : 0 ≤ |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| :=
      abs_nonneg _
    have hpos : 0 < Z_env m := by dsimp [Z_env]; positivity
    rw [abs_of_pos hpos]
    dsimp [Z_env]; linarith
  have hdec_sc : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m| ^ p)
      atTop (𝓝 0) := fun p ↦ by
    refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) (hdec1 p)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith) p)
      (by positivity)
  have hdec_G : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) *
        |canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m| ^ p)
      atTop (𝓝 0) := fun p ↦ by
    refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) (hdec_env p)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ p
    have hnn : 0 ≤ |canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m| := abs_nonneg _
    have hpos : 0 < Z_env m := by dsimp [Z_env]; positivity
    rw [abs_of_pos hpos]
    dsimp [Z_env]; linarith
  exact ⟨hr_pos, hβc, hδ_lo, hδ_zero, hΛ_eq, hΛ_pos, hsched_eq, hcold_sc,
    K, fun m ↦ le_max_right _ _, hK_top, hdec1, hdec_sc, hdec_G⟩

private lemma faithfulRescaledCubeField_mul
    {G_sc : Type*} [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (ρ Z β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    faithfulRescaledCubeField F_sc (ρ * Z) β N =
      fun y U ↦ ρ * faithfulRescaledCubeField F_sc Z β N y U := by
  funext y U; unfold faithfulRescaledCubeField aff; ring

private lemma two_sq_add_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have hid : 2 * a ^ 2 + 2 * b ^ 2 - (a + b) ^ 2 = (a - b) ^ 2 := by ring
  linarith [sq_nonneg (a - b)]

private lemma pair_near_axis_in_shell_and_ball
    {r δ L_m : ℝ} (hr : 0 < r) (hδ : 0 < δ) (h4δ : 4 * δ ≤ r) (hball : 8 * r < L_m)
    {x : SpacetimeN 2}
    (hx0 : euclidNormSq4 (x 0) ≤ δ ^ 2)
    (hx1 : euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2) :
    x ∈ offDiagShell4D 2 (r / 2) ∧
    ∀ i : Fin 2, euclidNormSq4 (x i) ≤ (L_m / 4) ^ 2 := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have h0_sq : (x 0 0) ^ 2 ≤ δ ^ 2 := by
      have hx0' := hx0; rw [euclidNormSq4_eq] at hx0'
      linarith [sq_nonneg (x 0 1), sq_nonneg (x 0 2), sq_nonneg (x 0 3)]
    have h1_sq : (x 1 0 - r) ^ 2 ≤ δ ^ 2 := by
      have hx1' := hx1; rw [euclidNormSq4_eq] at hx1'
      have hs0 : (x 1 - ![r, 0, 0, 0]) 0 = x 1 0 - r := by simp
      rw [hs0] at hx1'
      linarith [sq_nonneg ((x 1 - ![r, 0, 0, 0]) 1),
        sq_nonneg ((x 1 - ![r, 0, 0, 0]) 2), sq_nonneg ((x 1 - ![r, 0, 0, 0]) 3)]
    have h0_le : x 0 0 ≤ δ := (abs_le_of_sq_le_sq' h0_sq hδ.le).2
    have h1_ge : r - δ ≤ x 1 0 := by linarith [(abs_le_of_sq_le_sq' h1_sq hδ.le).1]
    have hsep0 : r / 2 ≤ x 1 0 - x 0 0 := by linarith
    have hsep_sq : (r / 2) ^ 2 ≤ (x 1 0 - x 0 0) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsep0 2
    have h01 : (r / 2) ^ 2 ≤ euclidNormSq4 (x 0 - x 1) := by
      rw [euclidNormSq4_eq]
      have hs : ((x 0 - x 1) 0) ^ 2 = (x 1 0 - x 0 0) ^ 2 := by
        change (x 0 0 - x 1 0) ^ 2 = _; ring
      rw [hs]
      linarith [sq_nonneg ((x 0 - x 1) 1), sq_nonneg ((x 0 - x 1) 2),
        sq_nonneg ((x 0 - x 1) 3), hsep_sq]
    have h10 : (r / 2) ^ 2 ≤ euclidNormSq4 (x 1 - x 0) := by
      rw [euclidNormSq4_eq]
      have hs : ((x 1 - x 0) 0) ^ 2 = (x 1 0 - x 0 0) ^ 2 := rfl
      rw [hs]
      linarith [sq_nonneg ((x 1 - x 0) 1), sq_nonneg ((x 1 - x 0) 2),
        sq_nonneg ((x 1 - x 0) 3), hsep_sq]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact h10
    · exact (hij rfl).elim
  · have h2r_le : 2 * r ≤ L_m / 4 := by linarith
    intro i
    fin_cases i
    · calc euclidNormSq4 (x 0)
          ≤ δ ^ 2 := hx0
        _ ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hδ.le (by linarith) 2
        _ ≤ (L_m / 4) ^ 2 := pow_le_pow_left₀ (by positivity) h2r_le 2
    · have hx1_le : euclidNormSq4 (x 1) ≤ (2 * r) ^ 2 := by
        have hx1' := hx1
        rw [euclidNormSq4_eq] at hx1' ⊢
        have hpw : ∀ μ : Fin 4,
            (x 1 μ) ^ 2 ≤
              2 * ((x 1 - ![r, 0, 0, 0]) μ) ^ 2 +
                2 * ((![r, 0, 0, 0] : Spacetime4) μ) ^ 2 := fun μ ↦ by
          have hid : x 1 μ =
              (x 1 - ![r, 0, 0, 0]) μ + (![r, 0, 0, 0] : Spacetime4) μ := by
            simp [Pi.sub_apply]
          rw [hid]
          exact two_sq_add_le _ _
        have hp0 := hpw 0; have hp1 := hpw 1; have hp2 := hpw 2; have hp3 := hpw 3
        have hr0 : (![r, 0, 0, 0] : Spacetime4) 0 = r := rfl
        have hr1 : (![r, 0, 0, 0] : Spacetime4) 1 = 0 := rfl
        have hr2 : (![r, 0, 0, 0] : Spacetime4) 2 = 0 := rfl
        have hr3 : (![r, 0, 0, 0] : Spacetime4) 3 = 0 := rfl
        rw [hr0] at hp0; rw [hr1] at hp1; rw [hr2] at hp2; rw [hr3] at hp3
        have hδ2 : δ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hδ.le (by linarith) 2
        have hsum4 : (x 1 0) ^ 2 + (x 1 1) ^ 2 + (x 1 2) ^ 2 + (x 1 3) ^ 2 ≤
            2 * δ ^ 2 + 2 * r ^ 2 := by
          linarith [hx1', hp0, hp1, hp2, hp3]
        have h4r2 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
        rw [h4r2]
        linarith [hsum4, hδ2]
      exact le_trans hx1_le (pow_le_pow_left₀ (by positivity) h2r_le 2)

/-- **UPSW4b (`quotient_hoffB_hschw_and_hLat_af_of_cover_diff_ge2`):**
    Upgrades `2 ≤ n` amplitude-matched quarter-box `siteCorr` convergence (`hsite_diff_ge2`,
    `QMTD4c` / `QCUv1` with wave-function amplitude ratio `0 < ρ` and arbitrary cover schedule
    `β_sc_seq`) between `(G, L.carrier)` and `(G_sc, F_sc)` to:
    1. `hoffB` on `(G, L.carrier)` at `max 1 ρ * C₀_sc + 1 ≥ 1`;
    2. `hschw_diff` across ALL correlation orders `n : ℕ` (`n = 0, 1` via `ROB2a`/`ROB2b`);
    3. Off-diagonal (`4 * δ ≤ r`) two-point short-distance AF convergence on `(G, L.carrier)` to
       `ρ ^ 2 * f_af_sc (euclidNorm4 (x 0 - x 1))` along every `StrictMono ν`. -/
theorem quotient_hoffB_hschw_and_hLat_af_of_cover_diff_ge2
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    (β_cross : ℝ) (δβ β_sc_seq : ℕ → ℝ)
    (K : ℕ → ℕ) (hK_top : Tendsto K atTop atTop)
    {ρ : ℝ} (hρ : 0 < ρ) (f_af_sc : ℝ → ℝ)
    {C₀_sc : ℝ} (hC₀_sc : 1 ≤ C₀_sc)
    (hoffB_sc : ∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc
            (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc_seq m)
            (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3))))
    (hLat_af_sc : ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
      ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε)
    (hsite_diff_ge2 : ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          (∀ i : Fin n,
            euclidNormSq4 (y i) ≤
              ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) n y -
            siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m))) n y| ≤ ε_seq m) :
    1 ≤ max 1 ρ * C₀_sc + 1 ∧
    (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
        y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
        |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
          (max 1 ρ * C₀_sc + 1) ^ k * (Nat.factorial k : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
    (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1 -
          latticeSchwinger F_sc.wilsonPlaq (β_sc_seq m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m))) n F_s.1)
        atTop (𝓝 0)) ∧
    (∀ {ν : ℕ → ℕ}, StrictMono ν →
      ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
        ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
          euclidNormSq4 (x 0) ≤ δ ^ 2 →
          euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
          r ^ 8 * (Real.log (1 / r)) ^ 2 *
            |siteCorr L.carrier.wilsonPlaq
                (twoLoopBetaSchedule G L β_cross δβ (ν k))
                (cube4 (twoLoopTorusSide M₀ K (ν k))) (twoLoopSpacing ℓ_conf M₀ (ν k))
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν k))
                  (twoLoopBetaSchedule G L β_cross δβ (ν k))
                  (cube4 (twoLoopTorusSide M₀ K (ν k)))) 2 x -
              ρ ^ 2 * f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  have hM₀ : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hIR := (twoLoopTorusSide_physical_ir hℓ hM₀ hK_top).2
  set C₀' : ℝ := max 1 ρ * C₀_sc
  have hC₀'_ge1 : 1 ≤ C₀' := one_le_mul_of_one_le_of_one_le (le_max_left 1 ρ) hC₀_sc
  have hsite_all : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
          (∀ i : Fin n,
            euclidNormSq4 (y i) ≤
              ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) ^ 2) →
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) n y -
            siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m))) n y| ≤ ε_seq m := by
    intro n δ hδ
    rcases n with _ | _ | n₂
    · refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
      have hG := (siteCorr_rescaledCubeField_zero_and_one L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
        (twoLoopBetaSchedule G L β_cross δβ m) (twoLoopSpacing ℓ_conf M₀ m)
        (cube4 (twoLoopTorusSide M₀ K m)) y (fun _ ↦ 0)).1
      have hF := (siteCorr_faithfulRescaledCubeField_zero_and_one F_sc
        (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_sc_seq m) (twoLoopSpacing ℓ_conf M₀ m)
        (cube4 (twoLoopTorusSide M₀ K m)) y (fun _ ↦ 0)).1
      rw [hG, hF, sub_self, abs_zero]
    · refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun m y _ _ ↦ ?_⟩
      have hG := (siteCorr_rescaledCubeField_zero_and_one L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
        (twoLoopBetaSchedule G L β_cross δβ m) (twoLoopSpacing ℓ_conf M₀ m)
        (cube4 (twoLoopTorusSide M₀ K m)) (fun i ↦ i.elim0) y).2
      have hF := (siteCorr_faithfulRescaledCubeField_zero_and_one F_sc
        (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_sc_seq m) (twoLoopSpacing ℓ_conf M₀ m)
        (cube4 (twoLoopTorusSide M₀ K m)) (fun i ↦ i.elim0) y).2
      rw [hG, hF, sub_self, abs_zero]
    · exact hsite_diff_ge2 (Nat.le_add_left 2 n₂) hδ
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro k δ hδ
    rcases k with _ | k₁
    · refine Eventually.of_forall fun m y _ _ ↦ ?_
      have h0 := (siteCorr_rescaledCubeField_zero_and_one L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
        (twoLoopBetaSchedule G L β_cross δβ m) (twoLoopSpacing ℓ_conf M₀ m)
        (cube4 (twoLoopTorusSide M₀ K m)) y (fun _ ↦ 0)).1
      rw [h0, abs_one]
      have hd_pos : 0 < δ ^ (-(4 * ((0 : ℕ) : ℤ) + 3)) := zpow_pos hδ _
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, one_mul]
      linarith
    · obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hsite_all (k₁ + 1) hδ
      have hε_le1 : ∀ᶠ m : ℕ in atTop, ε_seq m ≤ 1 :=
        hε_zero.eventually (eventually_le_nhds one_pos)
      filter_upwards [hoffB_sc (k₁ + 1) hδ, hev_diff, hε_le1] with
        m hm_sc hm_diff hm_ε y hy hball
      have hd_diff := hm_diff y hy hball
      have hd_sc := hm_sc y hy hball
      have hd_sc_ρ : |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc
              (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m))) (k₁ + 1) y| ≤
          C₀' ^ (k₁ + 1) * (Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3))) := by
        rw [faithfulRescaledCubeField_mul, siteCorr_smul, abs_mul, abs_pow, abs_of_pos hρ]
        have hρ_pow : (ρ * C₀_sc) ^ (k₁ + 1) ≤ C₀' ^ (k₁ + 1) :=
          pow_le_pow_left₀ (mul_nonneg hρ.le (by linarith))
            (mul_le_mul_of_nonneg_right (le_max_right 1 ρ) (by linarith)) (k₁ + 1)
        have hfac_nn : 0 ≤ (Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
            (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3))) := by positivity
        calc ρ ^ (k₁ + 1) * |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (faithfulRescaledCubeField F_sc
                  (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                  (β_sc_seq m) (cube4 (twoLoopTorusSide M₀ K m))) (k₁ + 1) y|
            ≤ ρ ^ (k₁ + 1) * (C₀_sc ^ (k₁ + 1) * (Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
                (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3)))) :=
              mul_le_mul_of_nonneg_left hd_sc (pow_nonneg hρ.le _)
          _ = (ρ * C₀_sc) ^ (k₁ + 1) * ((Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
                (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3)))) := by rw [mul_pow]; ring
          _ ≤ C₀' ^ (k₁ + 1) * ((Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
                (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3)))) :=
              mul_le_mul_of_nonneg_right hρ_pow hfac_nn
          _ = C₀' ^ (k₁ + 1) * (Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
                (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3))) := by ring
      have hsub := abs_sub_abs_le_abs_sub
        (siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m))) (k₁ + 1) y)
        (siteCorr F_sc.wilsonPlaq (β_sc_seq m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc
            (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc_seq m)
            (cube4 (twoLoopTorusSide M₀ K m))) (k₁ + 1) y)
      have hpow_ge : C₀' ^ (k₁ + 1) + 1 ≤ (C₀' + 1) ^ (k₁ + 1) :=
        pow_add_one_le_add_one_pow (by linarith) k₁
      have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial (k₁ + 1) : ℝ) ^ 2 := by
        have hfr : (1 : ℝ) ≤ (Nat.factorial (k₁ + 1) : ℝ) := by
          exact_mod_cast Nat.factorial_pos (k₁ + 1)
        nlinarith
      have hd_ge1 : (1 : ℝ) ≤ 1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3)) := by
        have hp : 0 < δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3)) := zpow_pos hδ _
        linarith
      have h1_le : (1 : ℝ) ≤
          (Nat.factorial (k₁ + 1) : ℝ) ^ 2 * (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3))) :=
        one_le_mul_of_one_le_of_one_le hfac_ge1 hd_ge1
      calc |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) (k₁ + 1) y|
          ≤ C₀' ^ (k₁ + 1) * (Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3))) + 1 := by linarith
        _ ≤ (C₀' ^ (k₁ + 1) + 1) *
              ((Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
                (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3)))) := by nlinarith
        _ ≤ (C₀' + 1) ^ (k₁ + 1) *
              ((Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
                (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3)))) :=
            mul_le_mul_of_nonneg_right hpow_ge (by positivity)
        _ = (C₀' + 1) ^ (k₁ + 1) * (Nat.factorial (k₁ + 1) : ℝ) ^ 2 *
              (1 + δ ^ (-(4 * ((k₁ + 1 : ℕ) : ℤ) + 3))) := by ring
  · exact schwinger_diff_tendsto_zero_of_shell_siteCorr_diff
      L.carrier.wilsonPlaq F_sc.wilsonPlaq
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) hIR
      (twoLoopBetaSchedule G L β_cross δβ)
      β_sc_seq
      (fun m ↦ rescaledCubeField L.carrier
        (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
        (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m)))
      (fun m ↦ faithfulRescaledCubeField F_sc
        (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
        (β_sc_seq m)
        (cube4 (twoLoopTorusSide M₀ K m)))
      hsite_all
  · intro ν hν ε hε
    have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hLat_af_sc ((ε / 2) / ρ ^ 2) (div_pos (half_pos hε) hρ2_pos)
    refine ⟨r₀, hr₀_pos, fun r hr hr_le {δ} hδ h4δ ↦ ?_⟩
    obtain ⟨ε_seq, hε_zero, hev_diff⟩ := hsite_diff_ge2 (le_refl 2) (half_pos hr)
    let W_r : ℝ := 1 + r ^ 8 * (Real.log (1 / r)) ^ 2
    have hW_pos : 0 < W_r := by dsimp [W_r]; positivity
    have hε_small : ∀ᶠ m : ℕ in atTop, ε_seq m ≤ (ε / 2) / W_r :=
      hε_zero.eventually (eventually_le_nhds (div_pos (half_pos hε) hW_pos))
    have hball_ev : ∀ᶠ m : ℕ in atTop,
        8 * r < (twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m :=
      hIR.eventually (eventually_gt_atTop (8 * r))
    have hev_m : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
        euclidNormSq4 (x 0) ≤ δ ^ 2 →
        euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq
              (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            ρ ^ 2 * f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε := by
      filter_upwards [hr₀ r hr hr_le hδ h4δ, hev_diff, hε_small, hball_ev] with
        m hm_af hm_diff hm_ε hm_ball x hx0 hx1
      obtain ⟨hx_shell, hx_ball⟩ :=
        pair_near_axis_in_shell_and_ball hr hδ h4δ hm_ball hx0 hx1
      have hdiff_x := hm_diff x hx_shell hx_ball
      have hsc_af := hm_af x hx0 hx1
      have htri := abs_sub_le
        (siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (rescaledCubeField L.carrier
            (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
            (twoLoopBetaSchedule G L β_cross δβ m)
            (cube4 (twoLoopTorusSide M₀ K m))) 2 x)
        (siteCorr F_sc.wilsonPlaq (β_sc_seq m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (faithfulRescaledCubeField F_sc
            (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
            (β_sc_seq m)
            (cube4 (twoLoopTorusSide M₀ K m))) 2 x)
        (ρ ^ 2 * f_af_sc (euclidNorm4 (x 0 - x 1)))
      have hfac_nn : 0 ≤ r ^ 8 * (Real.log (1 / r)) ^ 2 := by positivity
      have hmul_tri := mul_le_mul_of_nonneg_left htri hfac_nn
      rw [mul_add] at hmul_tri
      have hterm1 : r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m))) 2 x| ≤ ε / 2 := by
        have hd1 := mul_le_mul_of_nonneg_left (hdiff_x.trans hm_ε) hfac_nn
        have hle_W : r ^ 8 * (Real.log (1 / r)) ^ 2 ≤ W_r := by dsimp [W_r]; linarith
        have hd2 : r ^ 8 * (Real.log (1 / r)) ^ 2 * ((ε / 2) / W_r) ≤
            W_r * ((ε / 2) / W_r) :=
          mul_le_mul_of_nonneg_right hle_W (div_nonneg (half_pos hε).le hW_pos.le)
        rw [mul_div_cancel₀ _ hW_pos.ne'] at hd2
        exact hd1.trans hd2
      have hterm2 : r ^ 8 * (Real.log (1 / r)) ^ 2 *
          |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
            ρ ^ 2 * f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε / 2 := by
        rw [faithfulRescaledCubeField_mul, siteCorr_smul, ← mul_sub, abs_mul, abs_of_pos hρ2_pos]
        calc r ^ 8 * (Real.log (1 / r)) ^ 2 *
                (ρ ^ 2 * |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                    (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                    (faithfulRescaledCubeField F_sc
                      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                      (β_sc_seq m)
                      (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                  f_af_sc (euclidNorm4 (x 0 - x 1))|)
            = ρ ^ 2 * (r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                    (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                    (faithfulRescaledCubeField F_sc
                      (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                      (β_sc_seq m)
                      (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                  f_af_sc (euclidNorm4 (x 0 - x 1))|) := by ring
          _ ≤ ρ ^ 2 * ((ε / 2) / ρ ^ 2) := mul_le_mul_of_nonneg_left hsc_af hρ2_pos.le
          _ = ε / 2 := mul_div_cancel₀ _ hρ2_pos.ne'
      exact hmul_tri.trans (by linarith [hterm1, hterm2])
    exact hν.tendsto_atTop.eventually hev_m

/-- **UPSW4c (`groundedYangMills4D_of_simplyConnected_twoLoopFormB`):**
    Turnkey `[SimplyConnectedSpace G]` → `GroundedYangMills4D G L` synthesis (`GSC4a`) from
    `hcold` on `twoLoopBetaSchedule G L β_cross δβ` and the four Layer-2 UV bounds (`hoffB`,
    `hsym_ge2`, `huv_prop`, `hUrsell4_lb`), constructing `K` (`Tendsto K atTop atTop`, `hdecay`)
    and discharging `hv_floor` and `hrot` internally with zero extra `Prop` binders. -/
theorem groundedYangMills4D_of_simplyConnected_twoLoopFormB
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [SimplyConnectedSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {β_cross : ℝ} (hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross)
    {δβ : ℕ → ℝ} (hδ_lo : ∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m)
    (hcold : ∀ m : ℕ,
      swapDefect4D G L.carrier.wilsonPlaq
        (twoLoopBetaSchedule G L β_cross δβ m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (huv : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      ∃ (C₀ : ℝ) (_ : 1 ≤ C₀)
        (s₀ : ℕ) (c_uv : ℝ) (_ : 0 < c_uv)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (rescaledCubeField L.carrier
                (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                (twoLoopBetaSchedule G L β_cross δβ m) (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
          ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
            let a_m := twoLoopSpacing ℓ_conf M₀ m
            let β_m := twoLoopBetaSchedule G L β_cross δβ m
            let φ_m := rescaledCubeField L.carrier
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
              β_m (cube4 (twoLoopTorusSide M₀ K m))
            ‖latticeSchwinger L.carrier.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
              o4HaarIsoSchwinger L.carrier.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
              C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∧
        (∀ᶠ m : ℕ in atTop,
          let B := deepUVRefBump4D ℓ_conf hℓ s₀
          ∀ x : SpacetimeN 2,
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
            c_uv ≤ (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
              siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (centred L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField L.carrier.wilsonPlaq)) 2 x) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (rescaledCubeFam L.carrier (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              (twoLoopBetaSchedule G L β_cross δβ)
              (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀)) m) T₀‖)) :
    (∀ γ : Path (1 : G) 1, Path.Homotopic γ (Path.refl 1)) ∧
    0 < transmutedLambdaYM G L ℓ_conf M₀ β_cross ∧
    9 / Real.pi ^ 4 ≤ 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4 ∧
    Nonempty (GroundedYangMills4D G L) := by
  obtain ⟨K₀, hK₀⟩ := exists_rescaled_doublings
    (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀))
  obtain ⟨hK_top, hdecay⟩ := hK₀ K₀ (fun _ ↦ le_rfl)
  obtain ⟨C₀, hC₀, s₀, c_uv, hc_uv, T₀, δ4, hδ4, hoffB, hsym_ge2, huv_prop, hUrsell4_lb⟩ :=
    huv K₀ hK_top
  have hrot := rescaled_hrot_of_simple (M₀ := M₀) L hℓ β_cross δβ K₀ hsym_ge2
  obtain ⟨v₀, hv₀, hv_floor⟩ :=
    rescaled_hv_floor_of_simple (M₀ := M₀) L hℓ β_cross δβ K₀ s₀ hc_uv huv_prop
  let B := deepUVRefBump4D ℓ_conf hℓ s₀
  exact groundedYangMills4D_of_simplyConnected_canonical_walls L hℓ hβc hδ_lo K₀ hK_top
    hcold hdecay B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos hv₀ hv_floor C₀ hC₀ hoffB hrot
    T₀ hδ4 hUrsell4_lb

/-- **UPSW4d (`unpacked_continuum_and_grounded_of_faithfulFormB_cover`):**
    Master universal-cover turnkey weld for **every** compact connected simple Lie group `(G, L)`:
    takes Form B on `[SimplyConnectedSpace G_sc]` with `(F_sc : FaithfulGaugeCarrier G_sc d_sc)`
    (`faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc`), arbitrary wave-function amplitude ratio
    `0 < ρ` (e.g. `killingAmplitudeRatio F_sc L = 32 / 3` on `SU(2) → SO(3)`, `QCUv1`), arbitrary
    Hasenfratz–Hasenfratz 1-loop shift `Δβ_1loop : ℝ`, parametric short-distance radial profile
    `f_af_sc : ℝ → ℝ` (`#113`), Layer-2 UV bounds (`huv_sc`), and amplitude-matched `2 ≤ n` shell
    transfer (`hsite_diff_ge2`), and delivers `0 < Λ_YM`, the Hasenfratz `Λ_YM` relation,
    `Nonempty (GroundedYangMills4D G L)`, the complete `CQL3-gen` unpacked continuum tuple, and
    off-diagonal (`4 * δ ≤ r`) two-point convergence to `ρ ^ 2 * f_af_sc` along `ν₀`. -/
theorem unpacked_continuum_and_grounded_of_faithfulFormB_cover
    {G_sc G : Type*}
    [Group G_sc] [TopologicalSpace G_sc] [IsTopologicalGroup G_sc]
    [CompactSpace G_sc] [T2Space G_sc] [SecondCountableTopology G_sc]
    [MeasurableSpace G_sc] [BorelSpace G_sc] [SimplyConnectedSpace G_sc]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (_L_sc : IsCompactConnectedSimpleLieGroup G_sc)
    {d_sc : ℕ} (F_sc : FaithfulGaugeCarrier G_sc d_sc)
    (L : IsCompactConnectedSimpleLieGroup G)
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) {M₀ : ℕ} [NeZero M₀]
    {ρ : ℝ} (hρ : 0 < ρ)
    (Δβ_1loop : ℝ) (f_af_sc : ℝ → ℝ)
    {β_sc : ℝ} {δβ_sc : ℕ → ℝ}
    (hβ_sc : 2 * faithfulOneLoopSlope F_sc ≤ β_sc)
    (hβ_shift : 2 * faithfulOneLoopSlope F_sc ≤ β_sc - Δβ_1loop)
    (hδ_sc_lo : ∀ m : ℕ, -faithfulOneLoopSlope F_sc ≤ δβ_sc m)
    (hδ_sc_zero : Tendsto δβ_sc atTop (𝓝 0))
    (hcold_faithful : ∀ m : ℕ,
      swapDefect4D G_sc F_sc.wilsonPlaq
        (faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m) (dyadicConfBase M₀ m) ≤ 1 / 80)
    (huv_sc : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∃ (C₀_sc : ℝ) (_ : 1 ≤ C₀_sc)
        (s₀ : ℕ) (c_uv : ℝ) (_ : 0 < c_uv)
        (T₀ : SeparatedTestQuadruple4D) (δ4 : ℝ) (_ : 0 < δ4),
        (∀ (k : ℕ) {δ : ℝ}, 0 < δ →
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
            y ∈ ballN k ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) →
            |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
              (faithfulRescaledCubeField F_sc
                (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m))) k y| ≤
              C₀_sc ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) ∧
        (∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
          ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
            let a_m := twoLoopSpacing ℓ_conf M₀ m
            let β_m := β_sc_seq m
            let φ_m := faithfulRescaledCubeField F_sc
              (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
              β_m (cube4 (twoLoopTorusSide M₀ K m))
            ‖latticeSchwinger F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
              o4HaarIsoSchwinger F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
              C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k) ∧
        (∀ᶠ m : ℕ in atTop,
          let B := deepUVRefBump4D ℓ_conf hℓ s₀
          let β_m := β_sc_seq m
          ∀ x : SpacetimeN 2,
            (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
            c_uv ≤ (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m) ^ 2 *
              siteCorr F_sc.wilsonPlaq β_m
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (centred F_sc.wilsonPlaq β_m
                  (cube4 (twoLoopTorusSide M₀ K m))
                  (plaqCubeCellField F_sc.wilsonPlaq)) 2 x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
          ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
            euclidNormSq4 (x 0) ≤ δ ^ 2 →
            euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
            r ^ 8 * (Real.log (1 / r)) ^ 2 *
              |siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                  (faithfulRescaledCubeField F_sc
                    (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                    (β_sc_seq m)
                    (cube4 (twoLoopTorusSide M₀ K m))) 2 x -
                f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) ∧
        (∀ᶠ m : ℕ in atTop,
          δ4 ≤ ‖ursellCumulant4
            (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
              β_sc_seq (canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)) m) T₀‖))
    (hsite_diff_ge2 : ∀ (K : ℕ → ℕ), Tendsto K atTop atTop →
      let β_cross := (β_sc - Δβ_1loop) / killingCouplingRatio F_sc L
      let δβ := fun m : ℕ ↦ δβ_sc m / killingCouplingRatio F_sc L
      let β_sc_seq := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ {δ : ℝ}, 0 < δ →
        ∃ ε_seq : ℕ → ℝ, Tendsto ε_seq atTop (𝓝 0) ∧
          ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
            (∀ i : Fin n,
              euclidNormSq4 (y i) ≤
                ((twoLoopTorusSide M₀ K m : ℝ) * twoLoopSpacing ℓ_conf M₀ m / 4) ^ 2) →
            |siteCorr L.carrier.wilsonPlaq (twoLoopBetaSchedule G L β_cross δβ m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) m)
                  (twoLoopBetaSchedule G L β_cross δβ m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y -
              siteCorr F_sc.wilsonPlaq (β_sc_seq m)
                (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
                (faithfulRescaledCubeField F_sc
                  (ρ * canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀) m)
                  (β_sc_seq m)
                  (cube4 (twoLoopTorusSide M₀ K m))) n y| ≤ ε_seq m) :
    let r_K := killingCouplingRatio F_sc L
    let β_cross := (β_sc - Δβ_1loop) / r_K
    let δβ := fun m : ℕ ↦ δβ_sc m / r_K
    let Λ_YM := transmutedLambdaYM G L ℓ_conf M₀ β_cross
    0 < Λ_YM ∧
    faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ β_sc =
      Real.exp (-(Δβ_1loop / faithfulOneLoopSlope F_sc)) * Λ_YM ∧
    Tendsto
      (fun m : ℕ ↦
        faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m -
          (r_K * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop))
      atTop (𝓝 0) ∧
    2 * oneLoopBetaSlope4D G L ≤ β_cross ∧
    (∀ m : ℕ, -oneLoopBetaSlope4D G L ≤ δβ m) ∧
    Tendsto δβ atTop (𝓝 0) ∧
    Nonempty (GroundedYangMills4D G L) ∧
    ∃ (K : ℕ → ℕ), Tendsto K atTop atTop ∧
      ∃ (ν₀ : ℕ → ℕ), StrictMono ν₀ ∧
        ∃ (C₀_G : ℝ) (hC₀_G : 1 ≤ C₀_G)
          (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
          (hlaws : OffDiagLimitLaws C₀_G S),
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            Tendsto (fun k : ℕ ↦
              latticeSchwinger L.carrier.wilsonPlaq
                (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                (cube4 (twoLoopTorusSide M₀ K (ν₀ k)))
                (twoLoopSpacing ℓ_conf M₀ (ν₀ k))
                (rescaledCubeField L.carrier
                  (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν₀ k))
                  (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                  (cube4 (twoLoopTorusSide M₀ K (ν₀ k)))) n F_s.1)
              atTop (𝓝 (S n F_s))) ∧
          (∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (F_s : OffDiagSchwartzSubmodule n),
            S n (offDiagO4N n Q F_s) = S n F_s) ∧
          (∀ (n : ℕ) (F_s : OffDiagSchwartzSubmodule n),
            (∀ x : SpacetimeN n, (F_s.1 x).im = 0) → (S n F_s).im = 0) ∧
          EuclideanFields S (C₀_G * (2 ^ 16 * Real.pi ^ 4)) 8 ∧
          Aperanton.W4Bridge.OSHasMassGap (osDataOfOffDiag (hlaws.osHyp hC₀_G))
            (Real.log (20 / 17) / ℓ_conf) ∧
          (∀ f₁ : OffDiagSchwartzSubmodule 1, S 1 f₁ = 0 * (∫ x : SpacetimeN 1, f₁.1 x)) ∧
          (∃ T_u : SeparatedTestQuadruple4D, ursellCumulant4 S T_u ≠ 0) ∧
          (∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
            ∀ (r : ℝ), 0 < r → r ≤ r₀ → ∀ {δ : ℝ}, 0 < δ → 4 * δ ≤ r →
            ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN 2,
              euclidNormSq4 (x 0) ≤ δ ^ 2 →
              euclidNormSq4 (x 1 - ![r, 0, 0, 0]) ≤ δ ^ 2 →
              r ^ 8 * (Real.log (1 / r)) ^ 2 *
                |siteCorr L.carrier.wilsonPlaq
                    (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                    (cube4 (twoLoopTorusSide M₀ K (ν₀ k))) (twoLoopSpacing ℓ_conf M₀ (ν₀ k))
                    (rescaledCubeField L.carrier
                      (canonicalCubeScale (killingRatio L) (twoLoopSpacing ℓ_conf M₀) (ν₀ k))
                      (twoLoopBetaSchedule G L β_cross δβ (ν₀ k))
                      (cube4 (twoLoopTorusSide M₀ K (ν₀ k)))) 2 x -
                  ρ ^ 2 * f_af_sc (euclidNorm4 (x 0 - x 1))| ≤ ε) := by
  intro r_K β_cross δβ Λ_YM
  obtain ⟨hr_pos, hβ0, hδ_lo, hδ_zero, _hΛ0_eq, _hΛ0_pos, hsched0, _hcold0,
    K, _hK_ge, hK_top, hdec1, _hdec_abs_sc, _hdec_G⟩ :=
    faithfulFormB_quotientSchedule_and_doublings F_sc L hℓ hβ_sc hδ_sc_lo hδ_sc_zero
      hcold_faithful id
  have hM₀_pos : 0 < M₀ := Nat.pos_of_ne_zero (NeZero.ne M₀)
  have hsl_eq : faithfulOneLoopSlope F_sc = r_K * oneLoopBetaSlope4D G L :=
    (killingCouplingRatio_pos_and_schedule_eq F_sc L (fun _ ↦ 1) β_cross δβ 0).2.1
  have hβc : 2 * oneLoopBetaSlope4D G L ≤ β_cross := by
    dsimp only [β_cross]; rw [le_div_iff₀ hr_pos]; linarith [hβ_shift, hsl_eq]
  have hΛ_pos : 0 < Λ_YM := transmutedLambdaYM_pos G L hℓ hM₀_pos β_cross
  have hhas := hasenfratz_shifted_lambdaYM_and_schedule F_sc L ℓ_conf M₀ β_cross Δβ_1loop δβ
  have hrβ_shift : r_K * β_cross + Δβ_1loop = β_sc := by
    dsimp only [β_cross]; rw [mul_div_cancel₀ _ hr_pos.ne']; ring
  have hrδ_eq : (fun k : ℕ ↦ r_K * δβ k) = δβ_sc := by
    funext k; dsimp only [δβ]; exact mul_div_cancel₀ _ hr_pos.ne'
  have hΛ_shift : faithfulTransmutedLambdaYM F_sc ℓ_conf M₀ β_sc =
      Real.exp (-(Δβ_1loop / faithfulOneLoopSlope F_sc)) * Λ_YM := by
    have h1 := hhas.1
    rwa [hrβ_shift] at h1
  have hsched_shift : Tendsto
      (fun m : ℕ ↦
        faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc m -
          (r_K * twoLoopBetaSchedule G L β_cross δβ m + Δβ_1loop))
      atTop (𝓝 0) := by
    have h2 := hhas.2
    rwa [hrβ_shift, hrδ_eq] at h2
  let β_sc_seq : ℕ → ℝ := faithfulTwoLoopBetaSchedule F_sc β_sc δβ_sc
  let Z_F : ℕ → ℝ := canonicalCubeScale F_sc.c_R (twoLoopSpacing ℓ_conf M₀)
  let Z_match : ℕ → ℝ := fun m ↦ ρ * Z_F m
  have hβ_sc_pos : ∀ m : ℕ, 0 < β_sc_seq m := fun m ↦ by
    dsimp only [β_sc_seq]
    rw [← hsched0 m]
    exact mul_pos hr_pos ((twoLoopBetaSchedule_pos_and_tendsto_atTop G L hβ0 hδ_lo).2.1 m)
  have hdecay_match : ∀ p : ℕ, Tendsto
      (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_match m|) ^ p)
      atTop (𝓝 0) := fun p ↦ by
    have h0 : Tendsto
        (fun m : ℕ ↦ (1 + ρ) ^ p * ((17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p))
        atTop (𝓝 0) := by
      simpa using (hdec1 p).const_mul ((1 + ρ) ^ p)
    refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) h0
    have h1 : 1 + |Z_match m| ≤ (1 + ρ) * (1 + |Z_F m|) := by
      dsimp only [Z_match]
      rw [abs_mul, abs_of_pos hρ]
      nlinarith [abs_nonneg (Z_F m)]
    have h2 : (1 + |Z_match m|) ^ p ≤ ((1 + ρ) * (1 + |Z_F m|)) ^ p :=
      pow_le_pow_left₀ (by positivity) h1 p
    calc (17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_match m|) ^ p
        ≤ (17 / 20 : ℝ) ^ (2 ^ K m) * ((1 + ρ) * (1 + |Z_F m|)) ^ p :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 + ρ) ^ p * ((17 / 20 : ℝ) ^ (2 ^ K m) * (1 + |Z_F m|) ^ p) := by
          rw [mul_pow]; ring
  obtain ⟨C₀_sc, hC₀_sc, s₀, c_uv, hc_uv, T₀, δ4, hδ4,
    hoffB_sc, hsym_ge2_sc, huv_prop_sc, hLat_af_sc, hUrsell4_lb_sc⟩ :=
    huv_sc K hK_top
  have hsym_0 : ∀ ⦃k : ℕ⦄, 2 ≤ k → ∀ (F_s : OffDiagSchwartzSubmodule k),
      ∃ (C_F : ℝ) (p_k : ℕ), ∀ᶠ m : ℕ in atTop,
        let a_m := twoLoopSpacing ℓ_conf M₀ m
        let β_m := r_K * twoLoopBetaSchedule G L (β_sc / r_K) δβ m
        let φ_m := faithfulRescaledCubeField F_sc (Z_F m) β_m (cube4 (twoLoopTorusSide M₀ K m))
        ‖latticeSchwinger F_sc.wilsonPlaq β_m
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1 -
          o4HaarIsoSchwinger F_sc.wilsonPlaq β_m
            (cube4 (twoLoopTorusSide M₀ K m)) a_m φ_m k F_s.1‖ ≤
          C_F * a_m ^ 2 * (1 + |Real.log a_m|) ^ p_k := by
    intro k hk F_s
    obtain ⟨C_F, p_k, hev⟩ := hsym_ge2_sc hk F_s
    refine ⟨C_F, p_k, ?_⟩
    filter_upwards [hev] with m hm
    dsimp only [Z_F]
    rwa [hsched0 m]
  have hrot_F := faithful_rescaled_hrot_of_simple (M₀ := M₀) F_sc L hℓ (β_sc / r_K) δβ K hsym_0
  have hrot_match : ∀ (k : ℕ) (F_s : OffDiagSchwartzSubmodule k),
      Tendsto (fun m : ℕ ↦
        latticeSchwinger F_sc.wilsonPlaq (β_sc_seq m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_match m) (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m))) k
            (schwartzO4N k (rot01Orthogonal (3 / 5) (4 / 5) (by norm_num)) F_s.1) -
          latticeSchwinger F_sc.wilsonPlaq (β_sc_seq m)
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (faithfulRescaledCubeField F_sc (Z_match m) (β_sc_seq m)
              (cube4 (twoLoopTorusSide M₀ K m))) k F_s.1)
        atTop (𝓝 0) := by
    intro k F_s
    have h := (hrot_F k F_s).const_mul ((ρ : ℂ) ^ k)
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    have : NeZero (twoLoopTorusSide M₀ K m) := ⟨(twoLoopTorusSide_pos hM₀_pos K m).ne'⟩
    dsimp only [β_sc_seq, Z_match, Z_F]
    rw [hsched0 m, faithfulRescaledCubeField_mul, latticeSchwinger_smul, latticeSchwinger_smul,
      mul_sub]
  have huv_prop_0 : ∀ᶠ m : ℕ in atTop,
      let B := deepUVRefBump4D ℓ_conf hℓ s₀
      let β_m := r_K * twoLoopBetaSchedule G L (β_sc / r_K) δβ m
      ∀ x : SpacetimeN 2,
        (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
        c_uv ≤ (Z_F m) ^ 2 *
          siteCorr F_sc.wilsonPlaq β_m
            (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
            (centred F_sc.wilsonPlaq β_m
              (cube4 (twoLoopTorusSide M₀ K m))
              (plaqCubeCellField F_sc.wilsonPlaq)) 2 x := by
    filter_upwards [huv_prop_sc] with m hm
    intro _ β_m x hx
    dsimp only [Z_F, β_m]
    rw [hsched0 m]
    exact hm x hx
  obtain ⟨v₀, hv₀, hv_floor_F⟩ :=
    faithful_rescaled_hv_floor_of_simple (M₀ := M₀) F_sc L hℓ (β_sc / r_K) δβ K s₀ hc_uv huv_prop_0
  let B_uv := deepUVRefBump4D ℓ_conf hℓ s₀
  have hv_match_pos : 0 < ρ ^ 2 * v₀ := mul_pos (sq_pos_of_pos hρ) hv₀
  have hv_floor_match : ∀ᶠ m : ℕ in atTop,
      ρ ^ 2 * v₀ ≤ (Z_match m) ^ 2 *
        latVar F_sc.wilsonPlaq (β_sc_seq m)
          (cube4 (twoLoopTorusSide M₀ K m)) (twoLoopSpacing ℓ_conf M₀ m)
          (plaqCubeCellField F_sc.wilsonPlaq) B_uv.R B_uv.hR B_uv.t₀ B_uv.ht₀
          B_uv.f B_uv.hf_bdd B_uv.hf_pos := by
    filter_upwards [hv_floor_F] with m hm
    dsimp only [Z_match, Z_F, β_sc_seq]
    rw [← hsched0 m, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (sq_pos_of_pos hρ).le
  have hδ4_match : 0 < ρ ^ 4 * δ4 := mul_pos (pow_pos hρ 4) hδ4
  have hUrs_match : ∀ᶠ m : ℕ in atTop,
      ρ ^ 4 * δ4 ≤ ‖ursellCumulant4
        (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
          β_sc_seq Z_match m) T₀‖ := by
    have : ∀ m : ℕ, NeZero (twoLoopTorusSide M₀ K m) :=
      fun m ↦ ⟨(twoLoopTorusSide_pos hM₀_pos K m).ne'⟩
    filter_upwards [hUrsell4_lb_sc] with m hm
    have h1 := (ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral F_sc
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc_seq Z_match m T₀).2.2.2.2.2.1
    have h2 := (ursellCumulant4_faithfulRescaledCubeFam_eq_four_sub_pairs_and_integral F_sc
      (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀) β_sc_seq Z_F m T₀).2.2.2.2.2.1
    have hmul : ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            β_sc_seq Z_match m) T₀ =
        ((ρ : ℝ) : ℂ) ^ 4 * ursellCumulant4
          (faithfulRescaledCubeFam F_sc (twoLoopTorusSide M₀ K) (twoLoopSpacing ℓ_conf M₀)
            β_sc_seq Z_F m) T₀ := by
      rw [h1, h2]; dsimp only [Z_match]; push_cast; ring
    rw [hmul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left hm (pow_pos hρ 4).le
  obtain ⟨hC₀_G, hoffB_G, hschw_diff, hLat_af_sub⟩ :=
    quotient_hoffB_hschw_and_hLat_af_of_cover_diff_ge2 (M₀ := M₀) F_sc L hℓ β_cross δβ β_sc_seq
      K hK_top hρ f_af_sc hC₀_sc hoffB_sc hLat_af_sc (hsite_diff_ge2 K hK_top)
  obtain ⟨_hΛ_pos', ν₀, hν₀, ⟨_hN'_pos, _ha_pos, _ha_zero, _hIR, _hβ_pos, _hβ_top,
    _hgauge, _hshift, _hloc_a, _hloc, _hcont_φ, _h2loop, _h1loop,
    S, hlaws, hconv_G, _hconv_sc, ho4, hreal, hEuclid, hgap, hS1_zero, hUrs, hgrounded⟩⟩ :=
    quotient_unpacked_continuum_tuple_of_general_cover_schedule (M₀ := M₀) F_sc L hℓ hβc hδ_lo
      hδ_zero K hK_top β_sc_seq hβ_sc_pos Z_match hcold_faithful hdecay_match
      B_uv.R B_uv.hR B_uv.t₀ B_uv.ht₀ B_uv.f B_uv.hf_bdd B_uv.hf_pos
      hv_match_pos hv_floor_match (max 1 ρ * C₀_sc + 1) hC₀_G hoffB_G hrot_match
      T₀ hδ4_match hUrs_match hschw_diff
  exact ⟨hΛ_pos, hΛ_shift, hsched_shift, hβc, hδ_lo, hδ_zero, hgrounded,
    K, hK_top, ν₀, hν₀, max 1 ρ * C₀_sc + 1, hC₀_G, S, hlaws,
    hconv_G, ho4, hreal, hEuclid, hgap, hS1_zero, hUrs, hLat_af_sub hν₀⟩

/-! ## Part 3 (`UPSW5`): Sign-Symmetry Skewness & Wick Non-Gaussianity Tightness Controls -/

/-- **UPSW5 (`sign_symmetric_skewness_and_wick_ursell4_zero_control`):**
    Two-sided non-Gaussianity tightness control on `ymExpect4D G s β N`:
    1. Whenever `φ : Site4D N → (Link4D N → G) → ℝ` is invariant in distribution under global sign
       negation (`φ ↦ -φ`), every 1-point and 3-point `siteCorr` vanishes (`= 0`) and
       `latS s β N a φ 3 F = 0` for all `F : OffDiagSchwartzSubmodule 3` — proving that the
       skewness lower bound `(2 + η) c₀₂^3 ≤ s₃^2` of `UPSW1b` strictly requires `ℤ_2`-asymmetric
       cubic curvature fluctuations;
    2. Whenever `φ` has zero mean and obeys 4-site Gaussian Wick pairing on `Site4D N`,
       `ursellCumulant4 (latS s β N a φ) T = 0` for all `T : SeparatedTestQuadruple4D`. -/
theorem sign_symmetric_skewness_and_wick_ursell4_zero_control
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β a : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ x, Continuous (φ x)) :
    ((∀ (m : ℕ) (σ : Fin m → Site4D N),
        ymExpect4D G s β N (fun U ↦ ∏ i : Fin m, (-φ (σ i) U)) =
          ymExpect4D G s β N (fun U ↦ ∏ i : Fin m, φ (σ i) U)) →
      (∀ x : Site4D N, ymExpect4D G s β N (φ x) = 0) ∧
      (∀ F₃ : OffDiagSchwartzSubmodule 3, latS s β N a φ 3 F₃ = 0)) ∧
    ((∀ x : Site4D N, ymExpect4D G s β N (φ x) = 0) →
      (∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U) →
      (∀ σ : Fin 4 → Site4D N,
        ymExpect4D G s β N (fun U ↦ ∏ i : Fin 4, φ (σ i) U) =
          ymExpect4D G s β N (fun U ↦ φ (σ 0) U * φ (σ 1) U) *
            ymExpect4D G s β N (fun U ↦ φ (σ 2) U * φ (σ 3) U) +
          ymExpect4D G s β N (fun U ↦ φ (σ 0) U * φ (σ 2) U) *
            ymExpect4D G s β N (fun U ↦ φ (σ 1) U * φ (σ 3) U) +
          ymExpect4D G s β N (fun U ↦ φ (σ 0) U * φ (σ 3) U) *
            ymExpect4D G s β N (fun U ↦ φ (σ 1) U * φ (σ 2) U)) →
      ∀ T : SeparatedTestQuadruple4D, ursellCumulant4 (latS s β N a φ) T = 0) := by
  refine ⟨fun hsym ↦ ⟨fun x ↦ ?_, fun F₃ ↦ ?_⟩, fun hzero hcov hwick T ↦ ?_⟩
  · have h1 := hsym 1 (fun _ ↦ x)
    simp only [Fin.prod_univ_one] at h1
    have hneg : ymExpect4D G s β N (fun U ↦ -φ x U) = -ymExpect4D G s β N (φ x) :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_neg G s β N (φ x)
    linarith
  · rw [latS_apply, latticeSchwinger_apply_siteCorr]
    have hsc3 : ∀ y : SpacetimeN 3, siteCorr s β N a φ 3 y = 0 := fun y ↦ by
      let σ : Fin 3 → Site4D N := fun i ↦ idxSite N (cellIdx a 3 y i)
      have h3 := hsym 3 σ
      have hp_neg : (fun U : Link4D N → G ↦ ∏ i : Fin 3, (-φ (σ i) U)) =
          fun U ↦ (-1 : ℝ) * ∏ i : Fin 3, φ (σ i) U := by
        funext U; rw [Fin.prod_univ_three, Fin.prod_univ_three]; ring
      rw [hp_neg,
        Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (-1 : ℝ)
          (fun U ↦ ∏ i : Fin 3, φ (σ i) U)] at h3
      change ymExpect4D G s β N (fun U ↦ ∏ i : Fin 3, φ (σ i) U) = 0
      linarith
    simp only [hsc3, Complex.ofReal_zero, mul_zero, integral_zero]
  · have hmean0 : fieldMean s β N φ = 0 := by
      unfold fieldMean
      exact hzero 0
    have haff : φ = aff 1 (fieldMean s β N φ) φ := by
      funext x U
      unfold aff
      rw [hmean0, sub_zero, one_mul]
    have hcent : centred s β N φ = φ := by
      funext x U
      unfold centred
      rw [hmean0, sub_zero]
    conv_lhs => rw [haff]
    rw [ursellCumulant4_latS_centred_aff_eq_integral_connSiteCumulant4 hs β N a 1 φ hcont hcov T]
    have hc0 : ∀ σ : Fin 4 → Site4D N, connSiteCumulant4 G s β N φ σ = 0 := fun σ ↦ by
      unfold connSiteCumulant4
      rw [hcent, hwick σ]
      ring
    simp only [hc0, Complex.ofReal_zero, mul_zero, integral_zero]
end

end Aperanton.UVPlanarSquareCumulantWeld4D
