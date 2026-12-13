/-
  Aperanton/ClaySpecFlatLimit4D.lean -- THE SIGHTED CONTROL OF THE FRAME: AT `β → ∞` THE LIMIT OF THE
  PLAQUETTE CELL FIELD IS THE FLAT CHARACTER, AND ITS HILBERT SPACE IS THE LINE OF THE VACUUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 17
  (staked before this module, commit c47bbecd0e).

  Write `symInt x` for the real part of the integral of a symbol `x`.  The flat character is
  `p ↦ MvPolynomial.eval symInt p`: the state of the field that is `1` at every point.

  Part 1.  Polynomials on a box are Lipschitz.
    `exists_lipschitz_eval`.

  Part 2.  The cell integrals sum to the integral.
    `sum_cellCoeff`, `sum_cellCoeffR`, `abs_symInt_le`.

  Part 3.  A frozen field has the flat limit.
    `abs_ymExpect4D_sub_const_le`: `|⟨F⟩ − c| ≤ ⟨W⟩` when `|F − c| ≤ W` pointwise.
    `abs_smeared_sub_symInt_le`: for `|φ| ≤ 1`,
       `|smeared φ x U − symInt x| ≤ ∑_σ |c_x(σ)| (1 − φ σ U)`.
    `abs_rungEv_sub_flat_le`: on a rung where the expectation of `1 − φ σ` is at most `η` at every
       site, `|rungEv p − flat p| ≤ L (∑_j ∫‖x_j‖) η`, with constants that do not see the rung.
    `tendsto_rungEv_flat_of_frozen`: a sequence of fields bounded by `1` whose deficit from `1`
       tends to `0` uniformly in the site has the flat character for the limit of its rung states.

  Part 4.  The plaquette cell field freezes.
    `plaqCellField_deficit_le`: lane A6's `plaqSiteField_deficit_le` for the corner field and the
       reflection of section 10 for the upper corner field.
    `tendsto_rungEv_plaqCell_flat`: if `β_lat m → ∞`, the rung states of the plaquette cell field
       converge to the flat character at every polynomial: the whole sequence, any tori, any
       spacings.

  Part 5.  A character has the line for its Hilbert space.
    `osEmbed_eq_smul_vacuum_of_char`, `osHilbert_eq_line_of_char`: for a time-axis datum whose
       expectation is multiplicative, every vector `ψ` is `⟨Ω, ψ⟩ Ω`.

  Part 6.  The control.
    `eq_flat_of_tendsto`: a limit of the rung states of the plaquette cell field along any
       subsequence, at `β_lat m → ∞`, is the flat character.
    `plaqCell_limit_is_flat`: the field state of `plaqCell_exists_timeAxisDatum` is the flat
       character and the Hilbert space of its datum is the line of the vacuum.

  What this module shows: the objects of sections 12 to 16 of the page, for the plaquette cell
  field on every schedule the structure admits, are those of the theory with no content.
  What is NOT in this module: a field whose limit is not a character.  No term of the structure.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecRealTime4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecFlatLimit4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecTimeAxisLimit4D Aperanton.ClaySpecRealTime4D

noncomputable section

/-! ## Part 1. Polynomials on a box are Lipschitz -/

/-- A polynomial in finitely many variables is Lipschitz on a box, for the sum of the distances
of the coordinates. -/
lemma exists_lipschitz_eval {K : ℕ} (q : MvPolynomial (Fin K) ℝ) (M : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z z' : Fin K → ℝ, (∀ k, |z k| ≤ M) → (∀ k, |z' k| ≤ M) →
      |MvPolynomial.eval z q - MvPolynomial.eval z' q| ≤ L * ∑ k : Fin K, |z k - z' k| := by
  refine MvPolynomial.induction_on
    (motive := fun q ↦ ∃ L : ℝ, 0 ≤ L ∧ ∀ z z' : Fin K → ℝ, (∀ k, |z k| ≤ M) →
      (∀ k, |z' k| ≤ M) →
      |MvPolynomial.eval z q - MvPolynomial.eval z' q| ≤ L * ∑ k : Fin K, |z k - z' k|)
    q ?_ ?_ ?_
  · intro c
    refine ⟨0, le_rfl, fun z z' _ _ ↦ ?_⟩
    rw [MvPolynomial.eval_C, MvPolynomial.eval_C, sub_self, abs_zero, zero_mul]
  · intro p r ⟨Lp, hLp0, hLp⟩ ⟨Lr, hLr0, hLr⟩
    refine ⟨Lp + Lr, add_nonneg hLp0 hLr0, fun z z' hz hz' ↦ ?_⟩
    have h1 := hLp z z' hz hz'
    have h2 := hLr z z' hz hz'
    have h3 : MvPolynomial.eval z (p + r) - MvPolynomial.eval z' (p + r) =
        (MvPolynomial.eval z p - MvPolynomial.eval z' p) +
          (MvPolynomial.eval z r - MvPolynomial.eval z' r) := by
      rw [map_add, map_add]
      ring
    rw [h3, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · intro p n ⟨Lp, hLp0, hLp⟩
    obtain ⟨Cp, hCp0, hCp⟩ := exists_bound_eval p M
    refine ⟨Cp + Lp * |M|, add_nonneg hCp0 (mul_nonneg hLp0 (abs_nonneg M)),
      fun z z' hz hz' ↦ ?_⟩
    have h1 := hLp z z' hz hz'
    have h2 := hCp z hz
    have hsum_nonneg : 0 ≤ ∑ k : Fin K, |z k - z' k| :=
      Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    have hn : |z n - z' n| ≤ ∑ k : Fin K, |z k - z' k| :=
      Finset.single_le_sum (f := fun k : Fin K ↦ |z k - z' k|) (fun i _ ↦ abs_nonneg _)
        (Finset.mem_univ n)
    have hz'n : |z' n| ≤ |M| := (hz' n).trans (le_abs_self M)
    have h3 : MvPolynomial.eval z (p * MvPolynomial.X n) -
        MvPolynomial.eval z' (p * MvPolynomial.X n) =
        MvPolynomial.eval z p * (z n - z' n) +
          (MvPolynomial.eval z p - MvPolynomial.eval z' p) * z' n := by
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X]
      ring
    rw [h3]
    calc |MvPolynomial.eval z p * (z n - z' n) +
          (MvPolynomial.eval z p - MvPolynomial.eval z' p) * z' n|
        ≤ |MvPolynomial.eval z p| * |z n - z' n| +
          |MvPolynomial.eval z p - MvPolynomial.eval z' p| * |z' n| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ Cp * (∑ k : Fin K, |z k - z' k|) + (Lp * ∑ k : Fin K, |z k - z' k|) * |M| :=
          add_le_add (mul_le_mul h2 hn (abs_nonneg _) hCp0)
            (mul_le_mul h1 hz'n (abs_nonneg _) (mul_nonneg hLp0 hsum_nonneg))
      _ = (Cp + Lp * |M|) * ∑ k : Fin K, |z k - z' k| := by ring

lemma mul_mul_div_lt {L T ε : ℝ} (hL0 : 0 ≤ L) (hT0 : 0 ≤ T) (hε : 0 < ε) :
    L * (T * (ε / (L * T + 1))) < ε := by
  have hLT : 0 ≤ L * T := mul_nonneg hL0 hT0
  have hden : 0 < L * T + 1 := by linarith
  have h : L * (T * (ε / (L * T + 1))) = L * T * ε / (L * T + 1) := by ring
  rw [h, div_lt_iff₀ hden]
  nlinarith

/-! ## Part 2. The cell integrals sum to the integral -/

/-- **THE CELL INTEGRALS OF A TEST FUNCTION SUM TO ITS INTEGRAL**, on every torus, at every
spacing. -/
theorem sum_cellCoeff (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (f : SchwartzMap Spacetime4 ℂ) :
    ∑ σ : Site4D N, cellCoeff N a f σ = ∫ v : Spacetime4, f v := by
  unfold cellCoeff
  rw [← integral_finsetSum _ fun σ _ ↦ integrable_mul_cellInd N a f σ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  show ∑ σ : Site4D N, f v * cellInd N a σ v = f v
  rw [Finset.sum_eq_single (cellSite N a v)]
  · rw [cellInd_of_eq rfl, mul_one]
  · intro σ _ hσ
    rw [cellInd_of_ne (Ne.symm hσ), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The real part of the integral of a symbol. -/
def symInt (x : Sym) : ℝ := (∫ v : Spacetime4, x.1 v).re

theorem sum_cellCoeffR (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ) (x : Sym) :
    ∑ σ : Site4D N, cellCoeffR N a x.1 σ = symInt x := by
  unfold cellCoeffR symInt
  rw [← Complex.re_sum, sum_cellCoeff]

lemma abs_symInt_le (x : Sym) : |symInt x| ≤ ∫ v : Spacetime4, ‖x.1 v‖ :=
  (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)

/-! ## Part 3. A frozen field has the flat limit -/

section Rung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- `|⟨F⟩ − c| ≤ ⟨W⟩` when `|F − c| ≤ W` at every configuration. -/
lemma abs_ymExpect4D_sub_const_le {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {F W : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hW : Continuous W) {c : ℝ} (h : ∀ U, |F U - c| ≤ W U) :
    |ymExpect4D G s β N F - c| ≤ ymExpect4D G s β N W := by
  have hcc : Continuous (fun _ : Link4D N → G ↦ c) := continuous_const
  have hcW : Continuous (fun U : Link4D N → G ↦ c + W U) := continuous_const.add hW
  have hcW' : Continuous (fun U : Link4D N → G ↦ c - W U) := continuous_const.sub hW
  have hup : ymExpect4D G s β N F ≤ c + ymExpect4D G s β N W := by
    have h1 : ymExpect4D G s β N F ≤ ymExpect4D G s β N (fun U ↦ c + W U) :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N hF hcW (fun U ↦ by
        have h2 := (abs_le.mp (h U)).2
        linarith)
    have h3 : ymExpect4D G s β N (fun U ↦ c + W U) = c + ymExpect4D G s β N W := by
      have h4 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hcc hW
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N c] at h4
      exact h4
    rwa [h3] at h1
  have hlo : c - ymExpect4D G s β N W ≤ ymExpect4D G s β N F := by
    have h1 : ymExpect4D G s β N (fun U ↦ c - W U) ≤ ymExpect4D G s β N F :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_mono G hs β N hcW' hF (fun U ↦ by
        have h2 := (abs_le.mp (h U)).1
        linarith)
    have h3 : ymExpect4D G s β N (fun U ↦ c - W U) = c - ymExpect4D G s β N W := by
      have h4 := Aperanton.WilsonTimeSymmetries4D.ymExpect4D_sub G hs β N hcc hW
      rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N c] at h4
      exact h4
    rwa [h3] at h1
  rw [abs_le]
  constructor <;> linarith

/-- For a site field with `|φ| ≤ 1`, the smeared field is within the weighted deficit of the
integral of the symbol. -/
lemma abs_smeared_sub_symInt_le (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (alat : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (hφ1 : ∀ (y : Site4D N) (U : Link4D N → G), |φ y U| ≤ 1) (x : Sym) (U : Link4D N → G) :
    |smeared N alat φ x.1 U - symInt x| ≤
      ∑ σ : Site4D N, |cellCoeffR N alat x.1 σ| * (1 - φ σ U) := by
  rw [← sum_cellCoeffR N alat x]
  unfold smeared
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  have hle : φ σ U ≤ 1 := (abs_le.mp (hφ1 σ U)).2
  have h : cellCoeffR N alat x.1 σ * φ σ U - cellCoeffR N alat x.1 σ =
      -(cellCoeffR N alat x.1 σ * (1 - φ σ U)) := by ring
  rw [h, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- **ONE RUNG.**  On a rung where the expectation of `1 − φ σ` is at most `η` at every site, the
state at a polynomial is within `L (∑_j ∫‖x_j‖) η` of the flat character; the constants do not
see the rung. -/
theorem abs_rungEv_sub_flat_le {s : G → ℝ} (hs : Continuous s)
    {J : ℕ} (x : Fin J → Sym) (q : MvPolynomial (Fin J) ℝ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ z z' : Fin J → ℝ,
      (∀ k, |z k| ≤ ∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖) →
      (∀ k, |z' k| ≤ ∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖) →
      |MvPolynomial.eval z q - MvPolynomial.eval z' q| ≤ L * ∑ k : Fin J, |z k - z' k|)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (alat β : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hφcont : ∀ y, Continuous (φ y))
    (hφ1 : ∀ (y : Site4D N) (U : Link4D N → G), |φ y U| ≤ 1) {η : ℝ} (hη : 0 ≤ η)
    (hdef : ∀ σ : Site4D N, ymExpect4D G s β N (fun U ↦ 1 - φ σ U) ≤ η) :
    |rungEv N alat φ s β (MvPolynomial.rename x q) -
        MvPolynomial.eval (fun j ↦ symInt (x j)) q| ≤
      L * ((∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖) * η) := by
  have hint_nonneg : ∀ j : Fin J, 0 ≤ ∫ v : Spacetime4, ‖(x j).1 v‖ :=
    fun j ↦ integral_nonneg fun v ↦ norm_nonneg _
  have hjT : ∀ j : Fin J,
      (∫ v : Spacetime4, ‖(x j).1 v‖) ≤ ∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖ := fun j ↦
    Finset.single_le_sum (f := fun j : Fin J ↦ ∫ v : Spacetime4, ‖(x j).1 v‖)
      (fun i _ ↦ hint_nonneg i) (Finset.mem_univ j)
  have hFU : ∀ U : Link4D N → G, rungFn N alat φ (MvPolynomial.rename x q) U =
      MvPolynomial.eval (fun j ↦ smeared N alat φ (x j).1 U) q := by
    intro U
    unfold rungFn
    rw [MvPolynomial.eval_rename]
    rfl
  have hDcont : ∀ σ : Site4D N, Continuous (fun U : Link4D N → G ↦ 1 - φ σ U) :=
    fun σ ↦ continuous_const.sub (hφcont σ)
  have hHcont : ∀ j : Fin J, Continuous (fun U : Link4D N → G ↦
      ∑ σ : Site4D N, |cellCoeffR N alat (x j).1 σ| * (1 - φ σ U)) :=
    fun j ↦ continuous_finsetSum _ fun σ _ ↦ continuous_const.mul (hDcont σ)
  have hWcont : Continuous (fun U : Link4D N → G ↦ L * ∑ j : Fin J,
      ∑ σ : Site4D N, |cellCoeffR N alat (x j).1 σ| * (1 - φ σ U)) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ ↦ hHcont j)
  have hpt : ∀ U : Link4D N → G,
      |rungFn N alat φ (MvPolynomial.rename x q) U -
        MvPolynomial.eval (fun j ↦ symInt (x j)) q| ≤
      L * ∑ j : Fin J, ∑ σ : Site4D N, |cellCoeffR N alat (x j).1 σ| * (1 - φ σ U) := by
    intro U
    rw [hFU U]
    have hz : ∀ k : Fin J, |smeared N alat φ (x k).1 U| ≤
        ∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖ := by
      intro k
      have h := abs_smeared_le N alat φ zero_le_one hφ1 (x k).1 U
      rw [one_mul] at h
      exact h.trans (hjT k)
    have hz' : ∀ k : Fin J, |symInt (x k)| ≤ ∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖ :=
      fun k ↦ (abs_symInt_le (x k)).trans (hjT k)
    refine (hL _ _ hz hz').trans (mul_le_mul_of_nonneg_left ?_ hL0)
    exact Finset.sum_le_sum fun j _ ↦ abs_smeared_sub_symInt_le N alat φ hφ1 (x j) U
  have hEH : ∀ j : Fin J, ymExpect4D G s β N (fun U ↦
      ∑ σ : Site4D N, |cellCoeffR N alat (x j).1 σ| * (1 - φ σ U)) ≤
      (∫ v : Spacetime4, ‖(x j).1 v‖) * η := by
    intro j
    rw [ymExpect4D_sum hs β Finset.univ
      (fun (σ : Site4D N) (U : Link4D N → G) ↦ |cellCoeffR N alat (x j).1 σ| * (1 - φ σ U))
      (fun σ _ ↦ continuous_const.mul (hDcont σ))]
    calc ∑ σ : Site4D N, ymExpect4D G s β N
          (fun U ↦ |cellCoeffR N alat (x j).1 σ| * (1 - φ σ U))
        = ∑ σ : Site4D N, |cellCoeffR N alat (x j).1 σ| *
            ymExpect4D G s β N (fun U ↦ 1 - φ σ U) :=
          Finset.sum_congr rfl fun σ _ ↦
            Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N _ _
      _ ≤ ∑ σ : Site4D N, |cellCoeffR N alat (x j).1 σ| * η :=
          Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hdef σ) (abs_nonneg _)
      _ = (∑ σ : Site4D N, |cellCoeffR N alat (x j).1 σ|) * η := (Finset.sum_mul _ _ _).symm
      _ ≤ (∫ v : Spacetime4, ‖(x j).1 v‖) * η :=
          mul_le_mul_of_nonneg_right (sum_abs_cellCoeffR_le N alat (x j).1) hη
  have hEW : ymExpect4D G s β N (fun U ↦ L * ∑ j : Fin J,
      ∑ σ : Site4D N, |cellCoeffR N alat (x j).1 σ| * (1 - φ σ U)) ≤
      L * ((∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖) * η) := by
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N]
    refine mul_le_mul_of_nonneg_left ?_ hL0
    rw [ymExpect4D_sum hs β Finset.univ
      (fun (j : Fin J) (U : Link4D N → G) ↦
        ∑ σ : Site4D N, |cellCoeffR N alat (x j).1 σ| * (1 - φ σ U))
      (fun j _ ↦ hHcont j), Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ hEH j
  unfold rungEv
  exact (abs_ymExpect4D_sub_const_le hs β N (continuous_rungFn N alat φ hφcont _) hWcont
    hpt).trans hEW

/-- **A FROZEN FIELD HAS THE FLAT LIMIT.**  A sequence of continuous site fields bounded by `1`
whose deficit from `1` has an expectation that tends to `0` uniformly in the site: the states of
its rungs converge to the flat character at every polynomial. -/
theorem tendsto_rungEv_flat_of_frozen {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hcont : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_lat m x))
    (hφ1 : ∀ (m : ℕ) (x : Site4D (cube4 (N_lat m))) (U : Link4D (cube4 (N_lat m)) → G),
      |φ_lat m x U| ≤ 1)
    (hfrozen : ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop, ∀ σ : Site4D (cube4 (N_lat m)),
      ymExpect4D G s (β_lat m) (cube4 (N_lat m)) (fun U ↦ 1 - φ_lat m σ U) ≤ η)
    (p : MvPolynomial Sym ℝ) :
    Tendsto (fun m : ℕ ↦ rungEv (cube4 (N_lat m)) (a_lat m) (φ_lat m) s (β_lat m) p) atTop
      (𝓝 (MvPolynomial.eval symInt p)) := by
  classical
  obtain ⟨J, x, _, q, rfl⟩ := MvPolynomial.exists_fin_rename p
  have hflat : MvPolynomial.eval symInt (MvPolynomial.rename x q) =
      MvPolynomial.eval (fun j ↦ symInt (x j)) q := by
    rw [MvPolynomial.eval_rename]
    rfl
  rw [hflat]
  have hT0 : 0 ≤ ∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖ :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun v ↦ norm_nonneg _
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_eval q (∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hden : 0 < L * (∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖) + 1 := by
    have h := mul_nonneg hL0 hT0
    linarith
  have hη : 0 < ε / (L * (∑ j : Fin J, ∫ v : Spacetime4, ‖(x j).1 v‖) + 1) := div_pos hε hden
  filter_upwards [hfrozen _ hη] with m hm
  rw [Real.dist_eq]
  exact (abs_rungEv_sub_flat_le hs x q hL0 hL (cube4 (N_lat m)) (a_lat m) (β_lat m) (φ_lat m)
    (hcont m) (hφ1 m) hη.le hm).trans_lt (mul_mul_div_lt hL0 hT0 hε)

/-! ## Part 4. The plaquette cell field freezes -/

/-- **THE CELL FIELD FREEZES.**  For every `η > 0` there is `β₀` such that for `β ≥ β₀`, every
torus and every site, the expectation of `1 − plaqCellField` is at most `η`. -/
theorem plaqCellField_deficit_le {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (hmax : ∀ g : G, s g ≤ s 1) (hs1 : 0 < s 1) {η : ℝ} (hη : 0 < η) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (x : Site4D N),
      ymExpect4D G s β N (fun U ↦ 1 - plaqCellField s x U) ≤ η := by
  obtain ⟨β₀, hβ₀⟩ := plaqSiteField_deficit_le hs hmax hs1 hη
  refine ⟨β₀, fun β hβ N _ x ↦ ?_⟩
  have hsite : ∀ y : Site4D N,
      ymExpect4D G s β N (fun U ↦ 1 - plaqSiteField s y U) ≤ η := fun y ↦ hβ₀ β hβ N y
  have hupper : ymExpect4D G s β N (fun U ↦ 1 - plaqUpperField s x U) ≤ η := by
    have hfun : (fun U : Link4D N → G ↦ 1 - plaqUpperField s x U) =
        fun U ↦ 1 - plaqSiteField s (cellRefl0 x) (reflLinkConfig0 U) := by
      funext U
      have h := plaqUpperField_cellRefl0 s hs_conj hs_inv (cellRefl0 x) U
      rw [cellRefl0_involutive] at h
      rw [h]
    have h2 : ymExpect4D G s β N
        (fun U ↦ 1 - plaqSiteField s (cellRefl0 x) (reflLinkConfig0 U)) =
        ymExpect4D G s β N (fun V ↦ 1 - plaqSiteField s (cellRefl0 x) V) :=
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
        (fun V : Link4D N → G ↦ 1 - plaqSiteField s (cellRefl0 x) V)
    rw [hfun, h2]
    exact hsite (cellRefl0 x)
  have hc1 : Continuous (fun U : Link4D N → G ↦ 1 - plaqSiteField s x U) :=
    continuous_const.sub (continuous_plaqSiteField hs x)
  have hc2 : Continuous (fun U : Link4D N → G ↦ 1 - plaqUpperField s x U) :=
    continuous_const.sub (continuous_plaqUpperField hs x)
  have hsplit : (fun U : Link4D N → G ↦ 1 - plaqCellField s x U) =
      fun U ↦ (1 / 2) * ((1 - plaqSiteField s x U) + (1 - plaqUpperField s x U)) := by
    funext U
    unfold plaqCellField
    ring
  rw [hsplit, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hc1 hc2]
  have h1 := hsite x
  linarith

/-- **AT `β → ∞` THE RUNG STATES OF THE PLAQUETTE CELL FIELD CONVERGE TO THE FLAT CHARACTER**, at
every polynomial: the whole sequence, any tori, any spacings. -/
theorem tendsto_rungEv_plaqCell_flat {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (hβ : Tendsto β_lat atTop atTop) (p : MvPolynomial Sym ℝ) :
    Tendsto (fun m : ℕ ↦ rungEv (cube4 (N_lat m)) (a_lat m)
      (fun x U ↦ plaqCellField s x U) s (β_lat m) p) atTop
      (𝓝 (MvPolynomial.eval symInt p)) := by
  refine tendsto_rungEv_flat_of_frozen hs N_lat a_lat β_lat
    (fun m x U ↦ plaqCellField s x U) (fun m x ↦ continuous_plaqCellField hs x)
    (fun m x U ↦ Aperanton.ClaySpecLatticeVariance4D.abs_plaqCellField_le_one habs hs1 x U)
    (fun η hη ↦ ?_) p
  obtain ⟨β₀, hβ₀⟩ := plaqCellField_deficit_le hs hs_conj hs_inv
    (fun g ↦ (abs_le.mp (habs g)).2) hs1 hη
  filter_upwards [hβ.eventually_ge_atTop β₀] with m hm σ
  exact hβ₀ (β_lat m) hm (cube4 (N_lat m)) σ

/-- **EVERY LIMIT OF THE RUNG STATES OF THE PLAQUETTE CELL FIELD AT `β → ∞` IS THE FLAT
CHARACTER**, along any subsequence. -/
theorem eq_flat_of_tendsto {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (habs : ∀ g : G, |s g| ≤ s 1) (hs1 : 0 < s 1)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ)
    (hβ : Tendsto β_lat atTop atTop) (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop)
    (ev : MvPolynomial Sym ℝ → ℝ)
    (hev : ∀ p : MvPolynomial Sym ℝ,
      Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k))
        (fun x U ↦ plaqCellField s x U) s (β_lat (ν k)) p) atTop (𝓝 (ev p)))
    (p : MvPolynomial Sym ℝ) : ev p = MvPolynomial.eval symInt p :=
  tendsto_nhds_unique (hev p)
    ((tendsto_rungEv_plaqCell_flat hs hs_conj hs_inv habs hs1 N_lat a_lat β_lat hβ p).comp hν)

end Rung

/-! ## Part 5. A character has the line for its Hilbert space -/

/-- For a time-axis datum whose expectation is multiplicative, the vector of an observable of
positive time is its expectation times the vacuum. -/
theorem osEmbed_eq_smul_vacuum_of_char (𝔗 : Aperanton.W4Bridge.TimeAxisDatum)
    (hmul : ∀ a b : 𝔗.Obs, 𝔗.ev (a * b) = 𝔗.ev a * 𝔗.ev b) (x : 𝔗.Pos) :
    osEmbed 𝔗.toOSData x = 𝔗.ev (x : 𝔗.Obs) • osVacuum 𝔗.toOSData := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 𝔗.ev (x : 𝔗.Obs) := ⟨_, rfl⟩
  rw [← hc]
  have hy : 𝔗.ev (((x - c • (1 : 𝔗.Pos) : 𝔗.Pos)) : 𝔗.Obs) = 0 := by
    rw [Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_one, map_sub, map_smul,
      𝔗.ev_one, ← hc, smul_eq_mul, mul_one, sub_self]
  have hS : 𝔗.toOSData.S (x - c • (1 : 𝔗.Pos)) (x - c • (1 : 𝔗.Pos)) = 0 := by
    show 𝔗.rpForm (x - c • (1 : 𝔗.Pos)) (x - c • (1 : 𝔗.Pos)) = 0
    rw [Aperanton.W4Bridge.TimeAxisDatum.rpForm_apply, hmul, hy, mul_zero]
  have hnorm : ‖osEmbed 𝔗.toOSData (x - c • (1 : 𝔗.Pos))‖ ^ 2 = 0 := by
    rw [osEmbed_norm_sq, hS]
  have h0 : osEmbed 𝔗.toOSData (x - c • (1 : 𝔗.Pos)) = 0 := by
    rw [← norm_eq_zero]
    exact (pow_eq_zero_iff two_ne_zero).mp hnorm
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- **A CHARACTER HAS THE LINE OF THE VACUUM FOR ITS HILBERT SPACE**: every vector is its
component along the vacuum. -/
theorem osHilbert_eq_line_of_char (𝔗 : Aperanton.W4Bridge.TimeAxisDatum)
    (hmul : ∀ a b : 𝔗.Obs, 𝔗.ev (a * b) = 𝔗.ev a * 𝔗.ev b) (ψ : OSHilbert 𝔗.toOSData) :
    ψ = inner ℝ (osVacuum 𝔗.toOSData) ψ • osVacuum 𝔗.toOSData := by
  have hin : Continuous (fun ψ : OSHilbert 𝔗.toOSData ↦ inner ℝ (osVacuum 𝔗.toOSData) ψ) :=
    continuous_const.inner continuous_id'
  have hline : Continuous (fun ψ : OSHilbert 𝔗.toOSData ↦
      inner ℝ (osVacuum 𝔗.toOSData) ψ • osVacuum 𝔗.toOSData) :=
    hin.smul continuous_const
  have hclosed : IsClosed {ψ : OSHilbert 𝔗.toOSData |
      ψ = inner ℝ (osVacuum 𝔗.toOSData) ψ • osVacuum 𝔗.toOSData} :=
    isClosed_eq continuous_id' hline
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact hclosed
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change osEmbed 𝔗.toOSData x =
      inner ℝ (osVacuum 𝔗.toOSData) (osEmbed 𝔗.toOSData x) • osVacuum 𝔗.toOSData
    rw [osEmbed_eq_smul_vacuum_of_char 𝔗 hmul x, inner_smul_right,
      real_inner_self_eq_norm_sq, osVacuum_norm]
    simp

/-! ## Part 6. The control -/

section Limit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE CONTROL.**  Under the structure's own requirement `β_lat m → ∞`, the field state of
`plaqCell_exists_timeAxisDatum` is the flat character, and the Hilbert space of its datum is the
line of the vacuum: every vector is its component along the vacuum. -/
theorem plaqCell_limit_is_flat
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : Tendsto β_lat atTop atTop) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev),
      (∀ p : MvPolynomial Sym ℝ,
        Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k))
          (fun x U ↦ plaqCellField L.carrier.wilsonPlaq x U) L.carrier.wilsonPlaq
          (β_lat (ν k)) p) atTop (𝓝 (ev p))) ∧
      (∀ p : MvPolynomial Sym ℝ, ev p = MvPolynomial.eval symInt p) ∧
      (∀ ψ : OSHilbert (fieldDatum ev h).toOSData,
        ψ = inner ℝ (osVacuum (fieldDatum ev h).toOSData) ψ •
          osVacuum (fieldDatum ev h).toOSData) := by
  obtain ⟨ν, hν, ev, h, hconv, -, -, -⟩ := plaqCell_exists_timeAxisDatum L N_lat hN_even a_lat
    ha_pos ha_zero hIR β_lat
  have hflat : ∀ p : MvPolynomial Sym ℝ, ev p = MvPolynomial.eval symInt p := fun p ↦
    eq_flat_of_tendsto L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj
      L.carrier.wilsonPlaq_inv (abs_wilsonPlaq_le L.carrier) (wilsonPlaq_one_pos L.carrier)
      N_lat a_lat β_lat hβ ν hν.tendsto_atTop (fun p ↦ ev p) hconv p
  refine ⟨ν, hν, ev, h, hconv, hflat, ?_⟩
  refine osHilbert_eq_line_of_char (fieldDatum ev h) (fun (a b : MvPolynomial Sym ℝ) ↦ ?_)
  show ev (a * b) = ev a * ev b
  rw [hflat, hflat, hflat, map_mul]

end Limit

end

end Aperanton.ClaySpecFlatLimit4D

#print axioms Aperanton.ClaySpecFlatLimit4D.exists_lipschitz_eval
#print axioms Aperanton.ClaySpecFlatLimit4D.sum_cellCoeffR
#print axioms Aperanton.ClaySpecFlatLimit4D.abs_rungEv_sub_flat_le
#print axioms Aperanton.ClaySpecFlatLimit4D.tendsto_rungEv_flat_of_frozen
#print axioms Aperanton.ClaySpecFlatLimit4D.plaqCellField_deficit_le
#print axioms Aperanton.ClaySpecFlatLimit4D.tendsto_rungEv_plaqCell_flat
#print axioms Aperanton.ClaySpecFlatLimit4D.eq_flat_of_tendsto
#print axioms Aperanton.ClaySpecFlatLimit4D.osEmbed_eq_smul_vacuum_of_char
#print axioms Aperanton.ClaySpecFlatLimit4D.osHilbert_eq_line_of_char
#print axioms Aperanton.ClaySpecFlatLimit4D.plaqCell_limit_is_flat
