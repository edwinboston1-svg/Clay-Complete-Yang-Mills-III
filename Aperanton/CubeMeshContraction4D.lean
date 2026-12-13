/-
  Aperanton/CubeMeshContraction4D.lean -- THE RELAXED GAP FIELD OF THE CUBE FAMILY FROM ONE COLD
  BOX AT EVERY RUNG: `MeshContraction (cubeFam …) (log(20/17)/ℓ) δ`.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 56.4 (staked at dac5542f99, before any code and before any run).  The lattice half of
  (T), ninth module.  Seat iii-6f, 2026-11-18.

   MC1  `latS_congr_sides`, `cube4_eq_cons4`: the family of the affine cube field does not depend
        on the way the sides of the torus are written; `cube4 L = cons4 L (L, L, L)`.
   MC2  `cube_rung_contraction`, ONE rung: a carrier, `β > 0`, `a > 0`, one cold box `N₀`,
        `M = 2^k N₀`, the torus `cube4 (2M)`, any reals `c`, `κ`, a combination `x` of chains with
        its pair `(R₁, t₁)`, `a ≤ t₁`, `j` steps and `2 R₁ + 4a + j a ≤ M a`:
        `|form S x (shiftLin (a j) x) − (form S x vac)²| ≤
           (17/20)^(j/N₀) (form S x x − (form S x vac)²) + 12 K² (17/20)^(2^k)`,
        and the variance `form S x x − (form S x vac)²` is not negative.
   MC3  `cube_meshContraction_of_cold`: for a schedule with one cold box of physical side at most
        `ℓ` at every rung, a mesh of whole lattice steps and
        `(17/20)^(2^(k m)) · latVar_m^(−p) → 0` for every `p`:
        `MeshContraction (cubeFam …) (log(20/17)/ℓ) δ`.

  WHAT IS NOT PROVED.  That any coupling of a schedule is cold ((UNB), B.1, B.2 of the blueprint);
  the condition on `latVar` ((V), (M)); `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CubeFieldWindow4D
import Aperanton.OffDiagGapMeshLimit4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory Matrix

namespace Aperanton.CubeMeshContraction4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.OffDiagGapMesh
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.SlabPolynomialCluster4D Aperanton.SlabPolynomialAlgebra4D
open Aperanton.LatticeChainForm4D Aperanton.CubeFieldWindow4D

noncomputable section

/-! ## Part 1. Real numbers -/

/-- If `ρ u^p → 0` for every `p` then `(1 + u)^n (ρ u^q) → 0` for every `n` and `q`. -/
lemma tendsto_one_add_pow_mul {u ρ : ℕ → ℝ}
    (h : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ ρ m * u m ^ p) atTop (𝓝 0)) :
    ∀ n q : ℕ, Tendsto (fun m : ℕ ↦ (1 + u m) ^ n * (ρ m * u m ^ q)) atTop (𝓝 0) := by
  intro n
  induction n with
  | zero =>
    intro q
    simpa using h q
  | succ n ih =>
    intro q
    have h2 := (ih q).add (ih (q + 1))
    rw [add_zero] at h2
    refine h2.congr fun m ↦ ?_
    ring

/-- The rate of a cold box of physical side at most `ℓ`, at a time of `j` lattice steps. -/
lemma rate_le_exp {N₀ : ℕ} (hN₀ : 0 < N₀) {a ℓ : ℝ} (ha : 0 < a)
    (hℓ : (N₀ : ℝ) * a ≤ ℓ) (j : ℕ) :
    (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) ≤
      Real.exp (-(Real.log (20 / 17) / ℓ) * (a * (j : ℝ))) := by
  have hN₀r : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (mul_pos hN₀r ha) hℓ
  have hL : 0 < Real.log (20 / 17) := Real.log_pos (by norm_num)
  have hlog : Real.log (17 / 20) = -Real.log (20 / 17) := by
    rw [show (17 / 20 : ℝ) = (20 / 17)⁻¹ by norm_num, Real.log_inv]
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hkey : a * (j : ℝ) / ℓ ≤ (j : ℝ) / (N₀ : ℝ) := by
    rw [div_le_div_iff₀ hℓ0 hN₀r]
    have h1 := mul_le_mul_of_nonneg_left hℓ hj
    linarith
  have h1 : Real.log (20 / 17) * (a * (j : ℝ) / ℓ) ≤
      Real.log (20 / 17) * ((j : ℝ) / (N₀ : ℝ)) := mul_le_mul_of_nonneg_left hkey hL.le
  have h2 : -(Real.log (20 / 17) / ℓ) * (a * (j : ℝ)) =
      -(Real.log (20 / 17) * (a * (j : ℝ) / ℓ)) := by ring
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 17 / 20)]
  apply Real.exp_le_exp.mpr
  rw [hlog, h2]
  linarith

/-- The last step from the inequality of one rung to the inequality of the relaxed field. -/
lemma rung_to_mesh {lhs D ρj E K ρk Kb : ℝ} (hD : 0 ≤ D)
    (hmain : lhs ≤ ρj * D + 12 * K ^ 2 * ρk) (hρj : ρj ≤ E) (hK0 : 0 ≤ K) (hK : K ≤ Kb)
    (hρk : 0 ≤ ρk) : lhs ≤ D * E + 12 * Kb ^ 2 * ρk := by
  have h1 : ρj * D ≤ D * E := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hρj hD
  have h2 : K ^ 2 ≤ Kb ^ 2 := pow_le_pow_left₀ hK0 hK 2
  have h3 : 12 * K ^ 2 * ρk ≤ 12 * Kb ^ 2 * ρk :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hρk
  linarith

/-- `1/√V ≤ 1 + 1/V` for a positive `V`. -/
lemma abs_inv_sqrt_le {V : ℝ} (hV : 0 < V) : |1 / Real.sqrt V| ≤ 1 + V⁻¹ := by
  have hr : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have ht : 0 ≤ 1 / Real.sqrt V := by positivity
  have hsq : V⁻¹ = (1 / Real.sqrt V) ^ 2 := by
    rw [one_div, inv_pow, Real.sq_sqrt hV.le]
  rw [abs_of_nonneg ht, hsq]
  nlinarith [sq_nonneg (1 / Real.sqrt V - 1), ht]

/-! ## Part 2. The constant of a combination of chains -/

/-- The constant of the polynomial of a combination of chains of the affine cube field. -/
def winConst (d : ℕ) (c κ : ℝ) (x : PChain →₀ ℝ) : ℝ :=
  ∑ P ∈ x.support, |x P| * ∏ i : Fin P.r, ((∫ v : Spacetime4, ‖P.f i v‖) *
    (|c| * ((3 * (d : ℝ) + 2) / d + |κ|)))

lemma winConst_nonneg (d : ℕ) (c κ : ℝ) (x : PChain →₀ ℝ) : 0 ≤ winConst d c κ x := by
  have hD : (0 : ℝ) ≤ (3 * (d : ℝ) + 2) / d := by positivity
  unfold winConst
  refine Finset.sum_nonneg fun P _ ↦ mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (integral_nonneg fun v ↦ norm_nonneg _)
    (mul_nonneg (abs_nonneg c) (add_nonneg hD (abs_nonneg κ)))

/-- The constant under `|c| ≤ 1 + u` and `|κ| ≤ 1`. -/
lemma winConst_le (d : ℕ) {c κ u : ℝ} (hu : 0 ≤ u) (hc : |c| ≤ 1 + u) (hκ : |κ| ≤ 1)
    (x : PChain →₀ ℝ) :
    winConst d c κ x ≤
      (∑ P ∈ x.support, |x P| * ∏ i : Fin P.r,
        ((∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1))) *
        (1 + u) ^ (∑ P ∈ x.support, P.r) := by
  have hD : (0 : ℝ) ≤ (3 * (d : ℝ) + 2) / d := by positivity
  have h1u : (1 : ℝ) ≤ 1 + u := by linarith
  unfold winConst
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun P hP ↦ ?_
  have hA : ∀ i : Fin P.r, 0 ≤ ∫ v : Spacetime4, ‖P.f i v‖ := fun i ↦
    integral_nonneg fun v ↦ norm_nonneg _
  have hfac : ∀ i : Fin P.r,
      (∫ v : Spacetime4, ‖P.f i v‖) * (|c| * ((3 * (d : ℝ) + 2) / d + |κ|)) ≤
        (∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1) * (1 + u) := by
    intro i
    have h2 : |c| * ((3 * (d : ℝ) + 2) / d + |κ|) ≤ (1 + u) * ((3 * (d : ℝ) + 2) / d + 1) :=
      mul_le_mul hc (by linarith) (add_nonneg hD (abs_nonneg κ)) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 (hA i)
    have e : (∫ v : Spacetime4, ‖P.f i v‖) * ((1 + u) * ((3 * (d : ℝ) + 2) / d + 1)) =
        (∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1) * (1 + u) := by ring
    rw [e] at h3
    exact h3
  have hprod : ∏ i : Fin P.r,
      ((∫ v : Spacetime4, ‖P.f i v‖) * (|c| * ((3 * (d : ℝ) + 2) / d + |κ|))) ≤
      (∏ i : Fin P.r, ((∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1))) *
        (1 + u) ^ P.r := by
    have e3 : ∏ i : Fin P.r,
        ((∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1) * (1 + u)) =
        (∏ i : Fin P.r, ((∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1))) *
          (1 + u) ^ P.r := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h4 := prod_le_prod_real (Finset.univ : Finset (Fin P.r))
      (fun i ↦ (∫ v : Spacetime4, ‖P.f i v‖) * (|c| * ((3 * (d : ℝ) + 2) / d + |κ|)))
      (fun i ↦ (∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1) * (1 + u))
      (fun i _ ↦ mul_nonneg (hA i) (mul_nonneg (abs_nonneg c) (add_nonneg hD (abs_nonneg κ))))
      (fun i _ ↦ hfac i)
    exact h4.trans (le_of_eq e3)
  have hpow : (1 + u) ^ P.r ≤ (1 + u) ^ (∑ Q ∈ x.support, Q.r) :=
    pow_le_pow_right₀ h1u
      (Finset.single_le_sum (f := fun Q : PChain ↦ Q.r) (fun Q _ ↦ Nat.zero_le _) hP)
  have hB0 : 0 ≤ ∏ i : Fin P.r,
      ((∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1)) :=
    Finset.prod_nonneg fun i _ ↦ mul_nonneg (hA i) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left
    (hprod.trans (mul_le_mul_of_nonneg_left hpow hB0)) (abs_nonneg (x P))
  refine h5.trans (le_of_eq ?_)
  ring

/-! ## Part 3. The sides of the torus -/

/-- **MC1.** The cubic torus is the torus of a time side and three equal space sides. -/
theorem cube4_eq_cons4 (L : ℕ) : cube4 L = cons4 L (fun _ : Fin 3 ↦ L) := by
  funext μ
  refine Fin.cases ?_ (fun b ↦ ?_) μ
  · rfl
  · rfl

/-- **MC1.** The family of the affine cube field does not depend on the way the sides of the torus
are written. -/
theorem latS_congr_sides {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) {N N' : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    [∀ μ, NeZero (N' μ)] (h : N = N') (a c κ : ℝ) :
    latS s β N a (aff c κ (plaqCubeCellField s)) =
      latS s β N' a (aff c κ (plaqCubeCellField s)) := by
  subst h
  rfl

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The affine cube field is local at the radius `1`. -/
lemma aff_local {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (c κ : ℝ) (s : G → ℝ) (x : Site4D N)
    (U V : Link4D N → G) (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    aff c κ (plaqCubeCellField s) x U = aff c κ (plaqCubeCellField s) x V := by
  unfold aff
  rw [plaqCubeCellField_local s x U V h]

/-- The mean of the cube field of a carrier is at most `1` in absolute value. -/
lemma abs_fieldMean_cube_le {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    |fieldMean C.wilsonPlaq β N (plaqCubeCellField C.wilsonPlaq)| ≤ 1 := by
  unfold fieldMean
  exact Aperanton.WilsonTimeSymmetries4D.abs_ymExpect4D_le G C.continuous_wilsonPlaq β N
    (continuous_plaqCubeCellField C.continuous_wilsonPlaq 0)
    (fun U ↦ abs_plaqCubeCellField_le C.wilsonPlaq (abs_wilsonPlaq_le C) (wilsonPlaq_one_pos C)
      0 U)

/-! ## Part 4. One rung -/

/-- The inequality of one rung for a field with the four properties whose polynomial is a
polynomial of a window, on `cons4 (2M) (2M, 2M, 2M)`. -/
theorem rung_contraction_core {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {a : ℝ} (ha : 0 < a)
    (φ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) →
      (Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G) → ℝ)
    (hcont : ∀ σ, Continuous (φ σ))
    (hloc : ∀ (σ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
      (U V : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G),
      (∀ e : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)),
        SiteNear4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) 1 σ e.1 → U e = V e) →
        φ σ U = φ σ V)
    (hcell : ∀ (σ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
      (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G),
      φ (cellRefl0 σ) U = φ σ (reflLinkConfig0 U))
    (hshift : ∀ (j : ℤ) (σ : Site4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)))
      (U : Link4D (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) → G),
      φ (shift0Site j σ) U = φ σ (shift0Conf j U))
    (x : PChain →₀ ℝ) {R₁ t₁ : ℝ} (hR₁ : 0 < R₁)
    (hbd : ∀ P ∈ x.support, ∀ (i : Fin P.r) (v : Spacetime4), P.f i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0)
    (hlow1 : a ≤ t₁) (hhigh1 : R₁ + a < (M : ℝ) * a) {k₀' w : ℕ} {K : ℝ}
    (hwin : IsWinPoly G R β (k₀' + 1) w K
      (chainPoly (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a φ x))
    (j g' : ℕ) (hL : 2 * (w + 1) + (2 * k₀' + 1) + j + g' = 2 * M) (hg' : M ≤ g' + 1) :
    0 ≤ form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a φ) x x -
        (form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a φ) x
          (Finsupp.single vac 1)) ^ 2 ∧
    |form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a φ) x
          (shiftLin (a * (j : ℝ)) x) -
        (form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a φ) x
          (Finsupp.single vac 1)) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          (form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a φ) x x -
            (form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a φ) x
              (Finsupp.single vac 1)) ^ 2) +
        12 * K ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  have hs : Continuous (charPlaq G R) := continuous_charPlaq G R
  have hsc : ∀ g u : G, charPlaq G R (g * u * g⁻¹) = charPlaq G R u := charPlaq_conj G R
  have hsi : ∀ u : G, charPlaq G R u⁻¹ = charPlaq G R u := charPlaq_inv G R
  have hN0 : cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M) 0 = 2 * M := rfl
  have h1 := form_latS_shift hs hsc hsi β ha φ hcont hcell hshift x x j
  have h2 := form_latS_vac hs hsc hsi β ha φ hcont hcell x
  have h3 := form_latS hs hsc hsi β ha φ hcont hcell x x
  have h4 := form_latS_variance_nonneg hN0 hs hsc hsi β ha φ hcont 1 hloc hcell x hR₁ hbd
    (by rw [Nat.cast_one, one_mul]; exact hlow1) (by rw [Nat.cast_one, one_mul]; exact hhigh1)
  have hcl := coldCube_winPoly_variance_cluster G R hβ hN₀ hcold k M hM hwin j g' hL hg'
  rw [← h1, ← h2, ← h3] at hcl
  rw [max_eq_left (sub_nonneg.mpr h4)] at hcl
  exact ⟨sub_nonneg.mpr h4, hcl⟩

/-- The inequality of one rung for the affine cube field, on `cons4 (2M) (2M, 2M, 2M)`: the window
is the slices `1 … ⌊R₁/a⌋ + 2`. -/
theorem cons_rung_contraction {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hcold : swapDefect4D G (charPlaq G R) β N₀ ≤ 1 / 80) (k : ℕ)
    (M : ℕ) [NeZero M] (hM : M = 2 ^ k * N₀) {a : ℝ} (ha : 0 < a) (c κ : ℝ)
    (x : PChain →₀ ℝ) {R₁ t₁ : ℝ} (hR₁ : 0 < R₁)
    (hbd : ∀ P ∈ x.support, ∀ (i : Fin P.r) (v : Spacetime4), P.f i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0)
    (j : ℕ) (ha1 : a ≤ t₁) (hroom : 2 * R₁ + 4 * a + (j : ℝ) * a ≤ (M : ℝ) * a) :
    0 ≤ form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a
          (aff c κ (plaqCubeCellField (charPlaq G R)))) x x -
        (form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a
          (aff c κ (plaqCubeCellField (charPlaq G R)))) x (Finsupp.single vac 1)) ^ 2 ∧
    |form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a
          (aff c κ (plaqCubeCellField (charPlaq G R)))) x (shiftLin (a * (j : ℝ)) x) -
        (form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a
          (aff c κ (plaqCubeCellField (charPlaq G R)))) x (Finsupp.single vac 1)) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          (form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a
              (aff c κ (plaqCubeCellField (charPlaq G R)))) x x -
            (form (latS (charPlaq G R) β (cons4 (2 * M) (fun _ : Fin 3 ↦ 2 * M)) a
              (aff c κ (plaqCubeCellField (charPlaq G R)))) x (Finsupp.single vac 1)) ^ 2) +
        12 * winConst d c κ x ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ, w' = ⌊R₁ / a⌋₊ := ⟨_, rfl⟩
  have hw'a : (w' : ℝ) * a ≤ R₁ := by
    rw [hw']
    exact (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hR₁.le ha.le))
  have hw'R : R₁ < ((w' : ℝ) + 1) * a := by
    rw [hw']
    exact (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (R₁ / a))
  have hlow : ((0 + 1 : ℕ) : ℝ) * a ≤ t₁ := by
    rw [Nat.zero_add, Nat.cast_one, one_mul]
    exact ha1
  have hhigh : R₁ < (((0 + 1 + w' : ℕ) : ℝ) + 1) * a := by
    have h3 : (w' : ℝ) + 1 ≤ ((0 + 1 + w' : ℕ) : ℝ) + 1 := by
      have h30 : w' ≤ 0 + 1 + w' := by omega
      have h4 : (w' : ℝ) ≤ ((0 + 1 + w' : ℕ) : ℝ) := Nat.cast_le.mpr h30
      linarith
    have h5 := mul_le_mul_of_nonneg_right h3 ha.le
    linarith
  have hMw : 2 * w' + 4 + j ≤ M := by
    have e : ((2 * w' + 4 + j : ℕ) : ℝ) = 2 * (w' : ℝ) + 4 + (j : ℝ) := by
      push_cast
      ring
    have h6 : ((2 * w' + 4 + j : ℕ) : ℝ) * a ≤ (M : ℝ) * a := by
      rw [e]
      nlinarith [hw'a, hroom]
    exact Nat.cast_le.mp (le_of_mul_le_mul_right h6 ha)
  have hwL : w' + 1 + 1 ≤ 2 * M := by omega
  have hwin := isWinPoly_chainPoly (G := G) (L := 2 * M) (Ms := fun _ : Fin 3 ↦ 2 * M) R hβ
    (0 + 1) hwL a c κ x (fun P hP i σ hσ ↦ by
      obtain ⟨kk, hkk, hσ0⟩ := cellCoeffR_window ha hR₁ (fun v hv ↦ (hbd P hP i v hv).1)
        (fun v hv ↦ (hbd P hP i v hv).2) hlow hhigh σ hσ
      exact ⟨kk, by omega, hσ0⟩)
  have hhigh1 : R₁ + a < (M : ℝ) * a := by
    have h70 : w' + 2 ≤ M := by omega
    have h7 : ((w' + 2 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr h70
    have h8 := mul_le_mul_of_nonneg_right h7 ha.le
    have e2 : ((w' + 2 : ℕ) : ℝ) = (w' : ℝ) + 2 := by
      push_cast
      ring
    rw [e2] at h8
    linarith
  exact rung_contraction_core R hβ.le hN₀ hcold k M hM ha
    (aff c κ (plaqCubeCellField (charPlaq G R)))
    (fun σ ↦ cont_aff c κ (fun y ↦ continuous_plaqCubeCellField (continuous_charPlaq G R) y) σ)
    (fun σ U V h ↦ aff_local c κ (charPlaq G R) σ U V h)
    (fun σ U ↦ readsCell_aff c κ
      (fun y V ↦ plaqCubeCellField_cellRefl0 (charPlaq G R) (charPlaq_conj G R)
        (charPlaq_inv G R) y V) σ U)
    (fun j' σ U ↦ aff_shift0 c κ (plaqCubeCellField (charPlaq G R))
      (fun i y V ↦ plaqCubeCellField_shift0 (charPlaq G R) i y V) j' σ U)
    x hR₁ hbd ha1 hhigh1 hwin j (2 * M - (2 * w' + 5 + j)) (by omega) (by omega)

/-- **MC2. ONE RUNG.**  A carrier, one cold box `N₀`, the cubic torus of side `2 · 2^k N₀`, the
affine cube field with any constants: the connected function of a combination of chains at `j`
lattice steps is at most `(17/20)^(j/N₀)` times its variance, plus `12 K² (17/20)^(2^k)`; and the
variance is not negative. -/
theorem cube_rung_contraction {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ}
    (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D G C.wilsonPlaq β N₀ ≤ 1 / 80) (k : ℕ) (M : ℕ) [NeZero M]
    (hM : M = 2 ^ k * N₀) {a : ℝ} (ha : 0 < a) (c κ : ℝ) (x : PChain →₀ ℝ) {R₁ t₁ : ℝ}
    (hR₁ : 0 < R₁)
    (hbd : ∀ P ∈ x.support, ∀ (i : Fin P.r) (v : Spacetime4), P.f i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0)
    (j : ℕ) (ha1 : a ≤ t₁) (hroom : 2 * R₁ + 4 * a + (j : ℝ) * a ≤ (M : ℝ) * a) :
    0 ≤ form (latS C.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField C.wilsonPlaq))) x x -
        (form (latS C.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField C.wilsonPlaq))) x (Finsupp.single vac 1)) ^ 2 ∧
    |form (latS C.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField C.wilsonPlaq))) x (shiftLin (a * (j : ℝ)) x) -
        (form (latS C.wilsonPlaq β (cube4 (2 * M)) a
          (aff c κ (plaqCubeCellField C.wilsonPlaq))) x (Finsupp.single vac 1)) ^ 2| ≤
      (17 / 20 : ℝ) ^ ((j : ℝ) / (N₀ : ℝ)) *
          (form (latS C.wilsonPlaq β (cube4 (2 * M)) a
              (aff c κ (plaqCubeCellField C.wilsonPlaq))) x x -
            (form (latS C.wilsonPlaq β (cube4 (2 * M)) a
              (aff c κ (plaqCubeCellField C.wilsonPlaq))) x (Finsupp.single vac 1)) ^ 2) +
        12 * winConst d c κ x ^ 2 * (17 / 20 : ℝ) ^ (2 ^ k) := by
  rw [latS_congr_sides C.wilsonPlaq β (cube4_eq_cons4 (2 * M)) a c κ]
  exact cons_rung_contraction C.rep hβ hN₀ hcold k M hM ha c κ x hR₁ hbd j ha1 hroom

/-! ## Part 5. The relaxed gap field of the cube family -/

/-- **MC3. THE RELAXED GAP FIELD OF THE CUBE FAMILY FROM ONE COLD BOX AT EVERY RUNG.**  A schedule
with positive spacings that tend to `0`, a physical side that tends to infinity, positive
couplings and a positive `latVar` at every rung; at every rung `m` one cold box `N₀ m`
(`swapDefect4D ≤ 1/80`) of physical side at most `ℓ`, the torus of side `2 · 2^(k m) · N₀ m`; a
mesh `δ` that is a whole number of lattice steps at every rung; and
`(17/20)^(2^(k m)) · latVar_m^(−p) → 0` for every `p`.  Then the family of the self-normalised
cube field has the relaxed gap field at the rate `log(20/17)/ℓ` and the mesh `δ`. -/
theorem cube_meshContraction_of_cold {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : ∀ m : ℕ, 0 < β_lat m)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)
    (k N₀ : ℕ → ℕ) (hN₀ : ∀ m : ℕ, 0 < N₀ m)
    (hNlat : ∀ m : ℕ, N_lat m = 2 * (2 ^ k m * N₀ m))
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β_lat m) (N₀ m) ≤ 1 / 80)
    {ℓ : ℝ} (hℓ : ∀ m : ℕ, (N₀ m : ℝ) * a_lat m ≤ ℓ)
    {δ : ℝ} (hmesh : ∀ m : ℕ, ∃ q : ℕ, δ = a_lat m * (q : ℝ))
    (hdecay : ∀ p : ℕ, Tendsto (fun m : ℕ ↦ (17 / 20 : ℝ) ^ (2 ^ k m) *
      (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ ^ p) atTop (𝓝 0)) :
    MeshContraction (cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos)
      (Real.log (20 / 17) / ℓ) δ := by
  intro x n
  obtain ⟨R₁, t₁, hR₁, ht₁, hbd⟩ := exists_chain_bounds x
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ P ∈ x.support, |x P| * ∏ i : Fin P.r,
      ((∫ v : Spacetime4, ‖P.f i v‖) * ((3 * (d : ℝ) + 2) / d + 1)) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = ∑ P ∈ x.support, P.r := ⟨_, rfl⟩
  refine ⟨fun m ↦ 12 * (B * (1 + (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹) ^ n₁) ^ 2 *
      (17 / 20 : ℝ) ^ (2 ^ k m), ?_, ?_⟩
  · have h := (tendsto_one_add_pow_mul hdecay (2 * n₁) 0).const_mul (12 * B ^ 2)
    rw [mul_zero] at h
    refine h.congr fun m ↦ ?_
    have e1 := pow_mul' (1 + (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹) 2 n₁
    rw [pow_zero, mul_one, e1]
    ring
  · have hE1 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ t₁ := ha_zero.eventually (eventually_le_nhds ht₁)
    have hE2 : ∀ᶠ m : ℕ in atTop, a_lat m ≤ 1 :=
      ha_zero.eventually (eventually_le_nhds one_pos)
    have hE3 : ∀ᶠ m : ℕ in atTop,
        2 * (2 * R₁ + 4 + (n : ℝ) * δ) < (N_lat m : ℝ) * a_lat m :=
      hIR.eventually (eventually_gt_atTop _)
    filter_upwards [hE1, hE2, hE3] with m h1 h2 h3
    obtain ⟨q, hq⟩ := hmesh m
    have ha := ha_pos m
    have : NeZero (2 ^ k m * N₀ m) := ⟨(Nat.mul_pos (Nat.two_pow_pos (k m)) (hN₀ m)).ne'⟩
    have hT : (n : ℝ) * δ = a_lat m * ((n * q : ℕ) : ℝ) := by
      rw [hq]
      push_cast
      ring
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / Real.sqrt (latVar C.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd
        hf_pos) := ⟨_, rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = fieldMean C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
        (plaqCubeCellField C.wilsonPlaq) := ⟨_, rfl⟩
    have hS : cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos m =
        latS C.wilsonPlaq (β_lat m) (cube4 (2 * (2 ^ k m * N₀ m))) (a_lat m)
          (aff c κ (plaqCubeCellField C.wilsonPlaq)) := by
      have h0 : cubeFam C N_lat a_lat β_lat R hR t₀ ht₀ f hf_bdd hf_pos m =
          latS C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (aff c κ (plaqCubeCellField C.wilsonPlaq)) := by
        rw [hc, hκ]
        rfl
      exact h0.trans (latS_congr_sides C.wilsonPlaq (β_lat m) (congrArg cube4 (hNlat m))
        (a_lat m) c κ)
    have hroom : 2 * R₁ + 4 * a_lat m + ((n * q : ℕ) : ℝ) * a_lat m ≤
        ((2 ^ k m * N₀ m : ℕ) : ℝ) * a_lat m := by
      have hNc : (N_lat m : ℝ) = 2 * ((2 ^ k m * N₀ m : ℕ) : ℝ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (hNlat m)
      rw [hNc, hT] at h3
      nlinarith [h3, h2, ha]
    obtain ⟨hD0, hmain⟩ := cube_rung_contraction C (hβ m) (hN₀ m) (hcold m) (k m)
      (2 ^ k m * N₀ m) rfl ha c κ x hR₁ hbd (n * q) h1 hroom
    have hu : 0 ≤ (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ :=
      inv_nonneg.mpr (hV m).le
    have hcabs : |c| ≤ 1 + (latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ f hf_bdd hf_pos)⁻¹ := by
      rw [hc]
      exact abs_inv_sqrt_le (hV m)
    have hκabs : |κ| ≤ 1 := by
      rw [hκ]
      exact abs_fieldMean_cube_le C (β_lat m) (cube4 (N_lat m))
    have hK := winConst_le d hu hcabs hκabs x
    rw [← hB, ← hn₁] at hK
    have hrate := rate_le_exp (hN₀ m) ha (hℓ m) (n * q)
    rw [hS, hT]
    exact rung_to_mesh hD0 hmain hrate (winConst_nonneg d c κ x) hK (by positivity)

end Lattice

end

end Aperanton.CubeMeshContraction4D
