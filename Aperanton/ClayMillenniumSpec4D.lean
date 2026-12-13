/-
  Aperanton/ClayMillenniumSpec4D.lean -- ΚΑΝΟΝΙΣΜΟΣ: THE GROUNDED 4D CLAY YANG-MILLS SPECIFICATION.

  Page (committed strictly prior to code):
    DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md

  What this module proves:
    1. Coincidence-free off-diagonal Euclidean Schwartz test submodule `OffDiagSchwartzSubmodule n`
       (`C_c^∞(ℝ^{4n} \ Δ_n, ℂ)`), closed under `0`, `+`, scalar multiplication, diagonal `O(4)`
       rotations, coordinate permutations, and diagonal spacetime translations, together with
       explicit `ContDiffBump` tensor-product bumps proving non-vacuity (`0 < (∫ x, F.1 x).re`)
       for every `n : ℕ`.
    2. `Group ProperOrthochronousLorentz4`, `PoincareProper4D = ℝ^4 ⋊ SO⁺(1, 3)` (`Group`),
       Lorentz invariance of `ForwardCone4D`, `ClosedForwardCone4D`, and `PositiveMassShell4D Δ`,
       the Minkowski proper-time reverse triangle inequality `properTime4D_add_ge` and positive
       homogeneity `properTime4D_smul`, hyperbolic boosts `boost01`, and the relativistic
       mass-hyperboloid dispersion theorem `massHyperboloid_dispersion_of_boost_bound`.
    3. Full 15-term Möbius 4-partition Ursell cumulant `ursellPoly4` / `ursellCumulant4`,
       proving exact vanishing on every non-centered Wick/Gaussian family (`ursellPoly4_wick_eq_zero`)
       and invariance under arbitrary constant field shifts (`ursellPoly4_shift_invariant`).
    4. The loophole-free target `GroundedYangMills4D G L` parameterized solely by
       `(G, L : IsCompactConnectedSimpleLieGroup G)` with zero free mass-gap parameter, zero
       cold-schedule input, mandatory growing physical IR volume `(N_lat m : ℝ) * a_lat m → +∞`
       alongside `a_lat m → 0^+`, genuine 4D Haar-Wilson `Peristrophe.latticeSchwinger` origin,
       separable complex Hilbert space, holomorphic forward-tube continuation `tubeFn`,
       distributional Fourier + forward-tube mass-gap contraction, and nonzero 4-point Ursell cumulant.
    5. Six negative-control refutation theorems (`fixedPhysicalTorus_not_grounded`,
       `spinWitness_not_grounded`, `su2Prod_not_grounded`, `taxicabTwoPoint_not_o4_grounded`,
       `wickGaussian_not_grounded`, `masslessExcited_not_grounded`, and
       `spacelikeAntisym_not_grounded`).

  What this module refuses to claim:
    It is Stage 1 (specification & negative controls); it constructs no inhabitant of
    `GroundedYangMills4D G L`.
    No sorry, no axiom, no native_decide.
-/
import Aperanton.ClayYangMillsDefs
import Aperanton.LatticeSchwingerO4
import Aperanton.RungSchwingerLimit
import Aperanton.OneRotationRadial
import Aperanton.SpinTelegraphWitness

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory Matrix
open Aperanton.ClayYangMillsDefs
open scoped InnerProductSpace ComplexConjugate

namespace Aperanton.ClayMillenniumSpec4D

noncomputable section

@[simp]
private lemma permEquivN_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : SpacetimeN n) (k : Fin n) :
    permEquivN n σ x k = x (σ k) := rfl

@[simp]
private lemma timeReflEquiv4_apply (v : Spacetime4) (μ : Fin 4) :
    timeReflEquiv4 v μ = if μ = 0 then -v 0 else v μ := rfl

private lemma sum_mul_mulVec (A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Spacetime4) :
    (∑ i : Fin 4, u i * (Matrix.mulVec A v) i) =
      ∑ j : Fin 4, (Matrix.mulVec A.transpose u) j * v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
  ring

private lemma contDiff_finset_prod_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (g : ι → E → ℂ)
    (hg : ∀ i ∈ s, ContDiff ℝ (↑(⊤ : ℕ∞)) (g i)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : E ↦ (1 : ℂ)))
  | @insert a s ha ih =>
    have heq : (fun x : E ↦ ∏ i ∈ insert a s, g i x) =
        fun x : E ↦ g a x * ∏ i ∈ s, g i x :=
      funext fun _ ↦ Finset.prod_insert ha
    rw [heq]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

/-! ## Section 1. Coincidence-Free Off-Diagonal Euclidean Test Space `OffDiagSchwartzSubmodule n` -/

/-- Squared Euclidean norm `∑_{μ=0}^3 x_μ^2` on `Spacetime4`. -/
def euclidNormSq4 (v : Spacetime4) : ℝ :=
  ∑ μ : Fin 4, (v μ) ^ 2

lemma euclidNormSq4_eq (v : Spacetime4) :
    euclidNormSq4 v = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
  simp only [euclidNormSq4, Fin.sum_univ_four]

lemma euclidNormSq4_nonneg (v : Spacetime4) : 0 ≤ euclidNormSq4 v :=
  Finset.sum_nonneg fun μ _ ↦ sq_nonneg (v μ)

lemma euclidNormSq4_zero : euclidNormSq4 0 = 0 := by
  simp [euclidNormSq4]

lemma euclidNormSq4_neg (v : Spacetime4) : euclidNormSq4 (-v) = euclidNormSq4 v := by
  simp [euclidNormSq4]

lemma euclidNormSq4_eq_zero_iff (v : Spacetime4) : euclidNormSq4 v = 0 ↔ v = 0 := by
  constructor
  · intro h
    rw [euclidNormSq4_eq] at h
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    funext μ
    fin_cases μ <;> assumption
  · rintro rfl
    exact euclidNormSq4_zero

lemma euclidNormSq4_add_le_two_mul (u w : Spacetime4) :
    euclidNormSq4 (u + w) ≤ 2 * euclidNormSq4 u + 2 * euclidNormSq4 w := by
  rw [euclidNormSq4_eq, euclidNormSq4_eq, euclidNormSq4_eq]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (u 0 - w 0), sq_nonneg (u 1 - w 1),
    sq_nonneg (u 2 - w 2), sq_nonneg (u 3 - w 3)]

lemma euclidNormSq4_o4Equiv4 (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4) :
    euclidNormSq4 (o4Equiv4 Q v) = euclidNormSq4 v := by
  have hstar : star Q.1 = Q.1.transpose := by ext i j; simp
  have horth : Q.1.transpose * Q.1 = 1 := hstar ▸ (Unitary.mem_iff.mp Q.2).1
  change (∑ i : Fin 4, (Matrix.mulVec Q.1 v i) ^ 2) = ∑ i : Fin 4, (v i) ^ 2
  calc (∑ i : Fin 4, (Matrix.mulVec Q.1 v i) ^ 2)
      = ∑ i : Fin 4, (Matrix.mulVec Q.1 v) i * (Matrix.mulVec Q.1 v) i := by
        simp only [sq]
    _ = ∑ j : Fin 4, (Matrix.mulVec Q.1.transpose (Matrix.mulVec Q.1 v)) j * v j :=
        sum_mul_mulVec Q.1 (Matrix.mulVec Q.1 v) v
    _ = ∑ j : Fin 4, (Matrix.mulVec (Q.1.transpose * Q.1) v) j * v j := by
        rw [Matrix.mulVec_mulVec]
    _ = ∑ j : Fin 4, (v j) ^ 2 := by
        simp only [horth, Matrix.one_mulVec, sq]

lemma euclidNormSq4_o4Equiv4_symm (Q : Matrix.orthogonalGroup (Fin 4) ℝ) (v : Spacetime4) :
    euclidNormSq4 ((o4Equiv4 Q).symm v) = euclidNormSq4 v := by
  have h := euclidNormSq4_o4Equiv4 Q ((o4Equiv4 Q).symm v)
  rw [(o4Equiv4 Q).apply_symm_apply] at h
  exact h.symm

/-- Coincidence-free `n`-point spacetime configuration space `ℝ^{4n} \ Δ_n`. -/
def OffDiag4D (n : ℕ) : Set (SpacetimeN n) :=
  {x : SpacetimeN n | ∀ i j : Fin n, i ≠ j → x i ≠ x j}

/-- Quantitative off-diagonal support separation: `F` is supported in the ball `‖x_i‖ ≤ R` and
    at pairwise separation `‖x_i - x_j‖ ≥ δ` (`i ≠ j`). -/
def IsOffDiagWithSep (n : ℕ) (δ R : ℝ) (F : SchwartzMap (SpacetimeN n) ℂ) : Prop :=
  0 < δ ∧ 0 < R ∧
  ∀ x : SpacetimeN n, F x ≠ 0 →
    (∀ i : Fin n, euclidNormSq4 (x i) ≤ R ^ 2) ∧
    (∀ i j : Fin n, i ≠ j → δ ^ 2 ≤ euclidNormSq4 (x i - x j))

/-- Off-diagonal compactly supported smooth test predicate on `𝓢(SpacetimeN n, ℂ)`. -/
def IsOffDiagTest (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) : Prop :=
  ∃ δ R : ℝ, IsOffDiagWithSep n δ R F

theorem isOffDiagTest_support_subset_offDiag4D {n : ℕ} {F : SchwartzMap (SpacetimeN n) ℂ}
    (hF : IsOffDiagTest n F) {x : SpacetimeN n} (hx : F x ≠ 0) :
    x ∈ OffDiag4D n := by
  rcases hF with ⟨δ, R, hδ, _, hsep⟩
  intro i j hij heq
  have hle := (hsep x hx).2 i j hij
  rw [heq, sub_self, euclidNormSq4_zero] at hle
  nlinarith [sq_pos_of_pos hδ]

/-- The off-diagonal Schwartz test submodule `𝓓_n = C_c^∞(ℝ^{4n} \ Δ_n, ℂ)`. -/
def OffDiagSchwartzSubmodule (n : ℕ) : Submodule ℂ (SchwartzMap (SpacetimeN n) ℂ) where
  carrier := {F | IsOffDiagTest n F}
  zero_mem' := ⟨1, 1, one_pos, one_pos, fun _ hx ↦ (hx rfl).elim⟩
  add_mem' := by
    rintro F₁ F₂ ⟨δ₁, R₁, hδ₁, hR₁, h₁⟩ ⟨δ₂, R₂, hδ₂, hR₂, h₂⟩
    refine ⟨min δ₁ δ₂, max R₁ R₂, lt_min hδ₁ hδ₂, lt_max_of_lt_left hR₁, ?_⟩
    intro x hx
    have hne : F₁ x ≠ 0 ∨ F₂ x ≠ 0 := by
      by_cases h1 : F₁ x = 0
      · right
        intro h2
        apply hx
        change F₁ x + F₂ x = 0
        rw [h1, h2, add_zero]
      · exact Or.inl h1
    rcases hne with hx1 | hx2
    · obtain ⟨hb, hs⟩ := h₁ x hx1
      refine ⟨fun i ↦ (hb i).trans ?_, fun i j hij ↦ ?_⟩
      · have hle : R₁ ≤ max R₁ R₂ := le_max_left R₁ R₂
        nlinarith
      · have hle : min δ₁ δ₂ ≤ δ₁ := min_le_left δ₁ δ₂
        have hpos : 0 ≤ min δ₁ δ₂ := (lt_min hδ₁ hδ₂).le
        exact ( by nlinarith : (min δ₁ δ₂) ^ 2 ≤ δ₁ ^ 2 ).trans (hs i j hij)
    · obtain ⟨hb, hs⟩ := h₂ x hx2
      refine ⟨fun i ↦ (hb i).trans ?_, fun i j hij ↦ ?_⟩
      · have hle : R₂ ≤ max R₁ R₂ := le_max_right R₁ R₂
        nlinarith
      · have hle : min δ₁ δ₂ ≤ δ₂ := min_le_right δ₁ δ₂
        have hpos : 0 ≤ min δ₁ δ₂ := (lt_min hδ₁ hδ₂).le
        exact ( by nlinarith : (min δ₁ δ₂) ^ 2 ≤ δ₂ ^ 2 ).trans (hs i j hij)
  smul_mem' := by
    rintro c F ⟨δ, R, hδ, hR, hF⟩
    refine ⟨δ, R, hδ, hR, fun x hx ↦ hF x ?_⟩
    intro h0
    apply hx
    change c • F x = 0
    rw [h0, smul_zero]

theorem isOffDiagWithSep_schwartzO4N {n : ℕ} {δ R : ℝ}
    (Q : Matrix.orthogonalGroup (Fin 4) ℝ) {F : SchwartzMap (SpacetimeN n) ℂ}
    (hF : IsOffDiagWithSep n δ R F) :
    IsOffDiagWithSep n δ R (schwartzO4N n Q F) := by
  rcases hF with ⟨hδ, hR, hsep⟩
  refine ⟨hδ, hR, fun x hx ↦ ?_⟩
  have hy : F (o4EquivN n Q x) ≠ 0 := hx
  obtain ⟨hb, hs⟩ := hsep (o4EquivN n Q x) hy
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [← euclidNormSq4_o4Equiv4 Q (x i)]
    exact hb i
  · have hsub : o4Equiv4 Q (x i - x j) = o4EquivN n Q x i - o4EquivN n Q x j :=
      map_sub (o4Equiv4 Q) (x i) (x j)
    rw [← euclidNormSq4_o4Equiv4 Q (x i - x j), hsub]
    exact hs i j hij

theorem isOffDiagWithSep_schwartzPermN {n : ℕ} {δ R : ℝ}
    (σ : Equiv.Perm (Fin n)) {F : SchwartzMap (SpacetimeN n) ℂ}
    (hF : IsOffDiagWithSep n δ R F) :
    IsOffDiagWithSep n δ R (schwartzPermN n σ F) := by
  rcases hF with ⟨hδ, hR, hsep⟩
  refine ⟨hδ, hR, fun x hx ↦ ?_⟩
  have hy : F (permEquivN n σ x) ≠ 0 := hx
  obtain ⟨hb, hs⟩ := hsep (permEquivN n σ x) hy
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa using hb (σ.symm i)
  · have hne : σ.symm i ≠ σ.symm j := σ.symm.injective.ne hij
    simpa using hs (σ.symm i) (σ.symm j) hne

theorem isOffDiagTest_schwartzShiftN {n : ℕ} (a : Spacetime4)
    {F : SchwartzMap (SpacetimeN n) ℂ} (hF : IsOffDiagTest n F) :
    IsOffDiagTest n (schwartzShiftN n a F) := by
  rcases hF with ⟨δ, R, hδ, hR, hsep⟩
  let R' : ℝ := 2 * R + euclidNormSq4 a + 1
  have ha0 : 0 ≤ euclidNormSq4 a := euclidNormSq4_nonneg a
  have hR' : 0 < R' := by positivity
  refine ⟨δ, R', hδ, hR', fun x hx ↦ ?_⟩
  have hy : F (x - fun _ : Fin n ↦ a) ≠ 0 := hx
  obtain ⟨hb, hs⟩ := hsep (x - fun _ : Fin n ↦ a) hy
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have htri : euclidNormSq4 (x i) ≤ 2 * euclidNormSq4 (x i - a) + 2 * euclidNormSq4 a := by
      calc euclidNormSq4 (x i)
          = euclidNormSq4 ((x i - a) + a) := by rw [sub_add_cancel]
        _ ≤ 2 * euclidNormSq4 (x i - a) + 2 * euclidNormSq4 a :=
            euclidNormSq4_add_le_two_mul (x i - a) a
    have hbi : euclidNormSq4 (x i - a) ≤ R ^ 2 := hb i
    have hsq : 2 * R ^ 2 + 2 * euclidNormSq4 a ≤ R' ^ 2 := by
      dsimp [R']
      nlinarith [sq_nonneg (euclidNormSq4 a - 1)]
    linarith
  · have hdiff : (x i - a) - (x j - a) = x i - x j := sub_sub_sub_cancel_right (x i) (x j) a
    have hsi := hs i j hij
    change δ ^ 2 ≤ euclidNormSq4 ((x i - a) - (x j - a)) at hsi
    rwa [hdiff] at hsi

/-- Off-diagonal submodule actions of `O(4)`, `Perm (Fin n)`, and spacetime translations. -/
def offDiagO4N (n : ℕ) (Q : Matrix.orthogonalGroup (Fin 4) ℝ)
    (F : OffDiagSchwartzSubmodule n) : OffDiagSchwartzSubmodule n :=
  ⟨schwartzO4N n Q F.1, by
    rcases F.2 with ⟨δ, R, h⟩
    exact ⟨δ, R, isOffDiagWithSep_schwartzO4N Q h⟩⟩

def offDiagPermN (n : ℕ) (σ : Equiv.Perm (Fin n))
    (F : OffDiagSchwartzSubmodule n) : OffDiagSchwartzSubmodule n :=
  ⟨schwartzPermN n σ F.1, by
    rcases F.2 with ⟨δ, R, h⟩
    exact ⟨δ, R, isOffDiagWithSep_schwartzPermN σ h⟩⟩

def offDiagShiftN (n : ℕ) (a : Spacetime4)
    (F : OffDiagSchwartzSubmodule n) : OffDiagSchwartzSubmodule n :=
  ⟨schwartzShiftN n a F.1, isOffDiagTest_schwartzShiftN a F.2⟩

/-- Explicit 1D `ContDiffBump` of outer radius `r > 0` (`rIn = r / 2, rOut = r`). -/
def bump1DRad (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) where
  rIn := r / 2
  rOut := r
  rIn_pos := half_pos hr
  rIn_lt_rOut := half_lt_self hr

/-- Explicit 4D smooth cube bump of sup-radius `r` around `c : Spacetime4`. -/
def cubeBump4DRaw (r : ℝ) (hr : 0 < r) (c : Spacetime4) (v : Spacetime4) : ℂ :=
  ∏ μ : Fin 4, ((bump1DRad r hr (v μ - c μ) : ℝ) : ℂ)

lemma cubeBump4DRaw_eq_zero_of_sup_ge {r : ℝ} (hr : 0 < r) (c v : Spacetime4)
    {μ : Fin 4} (hμ : r ≤ |v μ - c μ|) :
    cubeBump4DRaw r hr c v = 0 := by
  unfold cubeBump4DRaw
  refine Finset.prod_eq_zero (Finset.mem_univ μ) ?_
  have hd : (bump1DRad r hr).rOut ≤ dist (v μ - c μ) 0 := by
    simpa [bump1DRad, Real.dist_eq] using hμ
  rw [(bump1DRad r hr).zero_of_le_dist hd]
  simp

lemma cubeBump4DRaw_coord_lt_of_ne_zero {r : ℝ} (hr : 0 < r) {c v : Spacetime4}
    (hne : cubeBump4DRaw r hr c v ≠ 0) (μ : Fin 4) :
    |v μ - c μ| < r := by
  by_contra hge
  exact hne (cubeBump4DRaw_eq_zero_of_sup_ge hr c v (not_lt.mp hge))

lemma cubeBump4DRaw_hasCompactSupport (r : ℝ) (hr : 0 < r) (c : Spacetime4) :
    HasCompactSupport (cubeBump4DRaw r hr c) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r) ?_
  intro v hv
  rw [Function.mem_support] at hv
  rw [Metric.mem_closedBall, dist_pi_le_iff hr.le]
  intro μ
  rw [Real.dist_eq]
  exact (cubeBump4DRaw_coord_lt_of_ne_zero hr hv μ).le

lemma cubeBump4DRaw_contDiff (r : ℝ) (hr : 0 < r) (c : Spacetime4) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (cubeBump4DRaw r hr c) := by
  unfold cubeBump4DRaw
  refine contDiff_finset_prod_aux Finset.univ _ fun μ _ ↦ ?_
  exact Complex.ofRealCLM.contDiff.comp
    ((bump1DRad r hr).contDiff.comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).contDiff).sub contDiff_const))

/-- Smooth compactly supported 4D bump in `SchwartzMap Spacetime4 ℂ`. -/
def cubeBump4D (r : ℝ) (hr : 0 < r) (c : Spacetime4) : SchwartzMap Spacetime4 ℂ :=
  (cubeBump4DRaw_hasCompactSupport r hr c).toSchwartzMap (cubeBump4DRaw_contDiff r hr c)

@[simp]
lemma cubeBump4D_apply (r : ℝ) (hr : 0 < r) (c v : Spacetime4) :
    cubeBump4D r hr c v = cubeBump4DRaw r hr c v := rfl

lemma cubeBump4D_im_eq_zero (r : ℝ) (hr : 0 < r) (c v : Spacetime4) :
    (cubeBump4D r hr c v).im = 0 := by
  change (∏ μ : Fin 4, ((bump1DRad r hr (v μ - c μ) : ℝ) : ℂ)).im = 0
  rw [← Complex.ofReal_prod]
  exact Complex.ofReal_im _

lemma cubeBump4D_re_nonneg (r : ℝ) (hr : 0 < r) (c v : Spacetime4) :
    0 ≤ (cubeBump4D r hr c v).re := by
  change 0 ≤ (∏ μ : Fin 4, ((bump1DRad r hr (v μ - c μ) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_nonneg fun μ _ ↦ (bump1DRad r hr).nonneg

lemma cubeBump4D_re_center_pos (r : ℝ) (hr : 0 < r) (c : Spacetime4) :
    0 < (cubeBump4D r hr c c).re := by
  change 0 < (∏ μ : Fin 4, ((bump1DRad r hr (c μ - c μ) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  refine Finset.prod_pos fun μ _ ↦ ?_
  rw [sub_self]
  exact (bump1DRad r hr).pos_of_mem_ball (Metric.mem_ball_self hr)

/-- Compactly supported single-point Schwartz test function predicate (`‖v‖ ≤ R` on support). -/
def IsCptBounded1 (R : ℝ) (f : SchwartzMap Spacetime4 ℂ) : Prop :=
  0 < R ∧ ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2

/-- Raw tensor-product function `(f_0 ⊗ ⋯ ⊗ f_{m-1})(x) = ∏ k, f_k(x_k)`. -/
def prodOfCptRaw (m : ℕ) (f : Fin m → SchwartzMap Spacetime4 ℂ) (x : SpacetimeN m) : ℂ :=
  ∏ k : Fin m, f k (x k)

lemma prodOfCpt_hasCompactSupport (m : ℕ) (R : ℝ) (f : Fin m → SchwartzMap Spacetime4 ℂ)
    (hR : 0 < R) (hf : ∀ k : Fin m, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    HasCompactSupport (prodOfCptRaw m f) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : SpacetimeN m) R) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_pi_le_iff hR.le]
  intro k
  rw [dist_pi_le_iff hR.le]
  intro μ
  have hfk : f k (x k) ≠ 0 := fun h0 ↦
    hx (Finset.prod_eq_zero (Finset.mem_univ k) (f := fun j ↦ f j (x j)) h0)
  have hsq : (x k μ) ^ 2 ≤ R ^ 2 := by
    have h1 : (x k μ) ^ 2 ≤ euclidNormSq4 (x k) :=
      Finset.single_le_sum (fun ν _ ↦ sq_nonneg (x k ν)) (Finset.mem_univ μ)
    exact h1.trans (hf k (x k) hfk)
  have habs : |x k μ| ≤ R := by
    have h2 := sq_le_sq.mp hsq
    rwa [abs_of_pos hR] at h2
  simpa [Real.dist_eq] using habs

lemma prodOfCpt_contDiff (m : ℕ) (f : Fin m → SchwartzMap Spacetime4 ℂ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (prodOfCptRaw m f) :=
  contDiff_finset_prod_aux Finset.univ _ fun k _ ↦
    (f k).smooth'.comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Spacetime4) k).contDiff)

/-- Tensor product `(f_0 ⊗ ⋯ ⊗ f_{m-1})(x) = ∏ k, f_k(x_k)` of compactly supported 1-point
    Schwartz test functions. -/
def schwartzProdOfCpt (m : ℕ) (R : ℝ) (f : Fin m → SchwartzMap Spacetime4 ℂ)
    (hR : 0 < R) (hf : ∀ k : Fin m, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    SchwartzMap (SpacetimeN m) ℂ :=
  (prodOfCpt_hasCompactSupport m R f hR hf).toSchwartzMap (prodOfCpt_contDiff m f)

@[simp]
lemma schwartzProdOfCpt_apply (m : ℕ) (R : ℝ) (f : Fin m → SchwartzMap Spacetime4 ℂ)
    (hR : 0 < R) (hf : ∀ k : Fin m, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (x : SpacetimeN m) :
    schwartzProdOfCpt m R f hR hf x = ∏ k : Fin m, f k (x k) := rfl

lemma schwartzProdOfCpt_isOffDiagWithSep (m : ℕ) {δ R : ℝ}
    (f : Fin m → SchwartzMap Spacetime4 ℂ)
    (hδ : 0 < δ) (hR : 0 < R)
    (hf : ∀ k : Fin m, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hsep : ∀ i j : Fin m, i ≠ j → ∀ u v : Spacetime4,
      f i u ≠ 0 → f j v ≠ 0 → δ ^ 2 ≤ euclidNormSq4 (u - v)) :
    IsOffDiagWithSep m δ R (schwartzProdOfCpt m R f hR hf) := by
  refine ⟨hδ, hR, fun x hx ↦ ?_⟩
  have hfac : ∀ k : Fin m, f k (x k) ≠ 0 := by
    intro k h0
    apply hx
    rw [schwartzProdOfCpt_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (f := fun j ↦ f j (x j)) h0
  exact ⟨fun i ↦ hf i (x i) (hfac i), fun i j hij ↦ hsep i j hij (x i) (x j) (hfac i) (hfac j)⟩

/-- **NON-VACUITY OF `OffDiagSchwartzSubmodule n` AT EVERY ORDER `n`:**
    There exists an off-diagonal test function `F : OffDiagSchwartzSubmodule n` whose integral
    over `(ℝ^4)^n` has strictly positive real part (`0 < (∫ x, F.1 x).re`), hence `F ≠ 0`. -/
theorem exists_positive_integral_offDiagTest (n : ℕ) :
    ∃ F : OffDiagSchwartzSubmodule n, 0 < (∫ x : SpacetimeN n, F.1 x).re := by
  let c : Fin n → Spacetime4 := fun k ↦ Pi.single 0 (3 * (k.1 : ℝ))
  let R : ℝ := 3 * (n : ℝ) + 2
  have hR : 0 < R := by positivity
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  let f : Fin n → SchwartzMap Spacetime4 ℂ := fun k ↦ cubeBump4D (1 / 2) hr (c k)
  have hf_bdd : ∀ k : Fin n, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
    intro k v hv
    have hc : ∀ μ : Fin 4, |v μ - c k μ| < (1 / 2 : ℝ) :=
      cubeBump4DRaw_coord_lt_of_ne_zero hr hv
    have hv0 : |v 0| ≤ 3 * (n : ℝ) + 1 / 2 := by
      have h0 := abs_lt.mp (hc 0)
      have hk : (k.1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr k.2.le
      have hk0 : (0 : ℝ) ≤ (k.1 : ℝ) := Nat.cast_nonneg k.1
      simp only [c, Pi.single_eq_same] at h0
      rw [abs_le]
      constructor <;> linarith
    have hv1 : |v 1| ≤ (1 / 2 : ℝ) := by
      have h1 := abs_lt.mp (hc 1)
      simp only [c, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0)] at h1
      rw [abs_le]; constructor <;> linarith
    have hv2 : |v 2| ≤ (1 / 2 : ℝ) := by
      have h2 := abs_lt.mp (hc 2)
      simp only [c, Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0)] at h2
      rw [abs_le]; constructor <;> linarith
    have hv3 : |v 3| ≤ (1 / 2 : ℝ) := by
      have h3 := abs_lt.mp (hc 3)
      simp only [c, Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0)] at h3
      rw [abs_le]; constructor <;> linarith
    rw [euclidNormSq4_eq]
    have hpos0 : (0 : ℝ) < 3 * (n : ℝ) + 1 / 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hs0 : (v 0) ^ 2 ≤ (3 * (n : ℝ) + 1 / 2) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos hpos0])
    have hs1 : (v 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr])
    have hs2 : (v 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr])
    have hs3 : (v 3) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hr])
    dsimp [R]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hf_sep : ∀ i j : Fin n, i ≠ j → ∀ u v : Spacetime4,
      f i u ≠ 0 → f j v ≠ 0 → (1 : ℝ) ^ 2 ≤ euclidNormSq4 (u - v) := by
    intro i j hij u v hu hv
    have hu0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hu 0)
    have hv0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
    simp only [c, Pi.single_eq_same] at hu0 hv0
    have hij_val : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hgap : (1 : ℝ) ≤ |u 0 - v 0| := by
      rcases lt_or_gt_of_ne hij_val with hlt | hgt
      · have h1 : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have h1 : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hsq0 : (1 : ℝ) ^ 2 ≤ (u 0 - v 0) ^ 2 :=
      sq_le_sq.mpr (by simpa using hgap)
    rw [euclidNormSq4_eq]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
  let F0 := schwartzProdOfCpt n R f hR hf_bdd
  have hF0 : IsOffDiagTest n F0 :=
    ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep n f one_pos hR hf_bdd hf_sep⟩
  refine ⟨⟨F0, hF0⟩, ?_⟩
  have hreal : ∀ x : SpacetimeN n,
      F0 x = ((∏ k : Fin n, (f k (x k)).re : ℝ) : ℂ) := by
    intro x
    rw [schwartzProdOfCpt_apply, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 2) hr (c k) (x k))
  have hre_pt : ∀ x : SpacetimeN n, (F0 x).re = ∏ k : Fin n, (f k (x k)).re := by
    intro x
    rw [hreal x, Complex.ofReal_re]
  have hint_re : (∫ x : SpacetimeN n, F0 x).re =
      ∫ x : SpacetimeN n, (∏ k : Fin n, (f k (x k)).re) := by
    have h := (Complex.reCLM.integral_comp_comm (F0.integrable (μ := volume))).symm
    simpa only [Complex.reCLM_apply, hre_pt] using h
  rw [hint_re]
  refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero
    (x := c) ?_ ?_ ?_ ?_
  · exact continuous_finsetProd _ fun k _ ↦
      (Complex.continuous_re.comp (f k).continuous).comp (continuous_apply k)
  · have hint := Complex.reCLM.integrable_comp (F0.integrable (μ := volume))
    exact hint.congr (Filter.Eventually.of_forall fun x ↦ hre_pt x)
  · intro x
    exact Finset.prod_nonneg fun k _ ↦ cubeBump4D_re_nonneg (1 / 2) hr (c k) (x k)
  · exact (Finset.prod_pos fun k _ ↦ cubeBump4D_re_center_pos (1 / 2) hr (c k)).ne'

/-! ## Section 2. Proper Orthochronous Lorentz & Poincaré Group, Forward Cone, and Mass Hyperboloid -/

lemma minkowskiEta4_sq : minkowskiEta4 * minkowskiEta4 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiEta4, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]

lemma minkowskiEta4_transpose : minkowskiEta4.transpose = minkowskiEta4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiEta4, Matrix.transpose_apply, Matrix.diagonal_apply]

theorem lorentz_ext_mat {Λ₁ Λ₂ : ProperOrthochronousLorentz4}
    (h : Λ₁.mat = Λ₂.mat) : Λ₁ = Λ₂ := by
  have hinv : Λ₁.invMat = Λ₂.invMat := by
    calc Λ₁.invMat = Λ₁.invMat * 1 := (Matrix.mul_one _).symm
      _ = Λ₁.invMat * (Λ₂.mat * Λ₂.invMat) := by rw [Λ₂.hmul_inv]
      _ = (Λ₁.invMat * Λ₁.mat) * Λ₂.invMat := by rw [← h, Matrix.mul_assoc]
      _ = 1 * Λ₂.invMat := by rw [Λ₁.hinv_mul]
      _ = Λ₂.invMat := Matrix.one_mul _
  cases Λ₁
  cases Λ₂
  simp only at h hinv
  subst h hinv
  rfl

lemma lorentz_invMat_eq (Λ : ProperOrthochronousLorentz4) :
    Λ.invMat = minkowskiEta4 * Λ.mat.transpose * minkowskiEta4 := by
  have hleft : (minkowskiEta4 * Λ.mat.transpose * minkowskiEta4) * Λ.mat = 1 := by
    calc (minkowskiEta4 * Λ.mat.transpose * minkowskiEta4) * Λ.mat
        = minkowskiEta4 * (Λ.mat.transpose * minkowskiEta4 * Λ.mat) := by simp [Matrix.mul_assoc]
      _ = minkowskiEta4 * minkowskiEta4 := by rw [Λ.hmetric]
      _ = 1 := minkowskiEta4_sq
  calc Λ.invMat = 1 * Λ.invMat := (Matrix.one_mul _).symm
    _ = ((minkowskiEta4 * Λ.mat.transpose * minkowskiEta4) * Λ.mat) * Λ.invMat := by rw [hleft]
    _ = (minkowskiEta4 * Λ.mat.transpose * minkowskiEta4) * (Λ.mat * Λ.invMat) := by
        rw [Matrix.mul_assoc]
    _ = minkowskiEta4 * Λ.mat.transpose * minkowskiEta4 := by rw [Λ.hmul_inv, Matrix.mul_one]

lemma lorentz_row_metric (Λ : ProperOrthochronousLorentz4) :
    Λ.mat * minkowskiEta4 * Λ.mat.transpose = minkowskiEta4 := by
  have h1 : Λ.mat * (minkowskiEta4 * Λ.mat.transpose * minkowskiEta4) = 1 := by
    rw [← lorentz_invMat_eq Λ]
    exact Λ.hmul_inv
  calc Λ.mat * minkowskiEta4 * Λ.mat.transpose
      = (Λ.mat * (minkowskiEta4 * Λ.mat.transpose * minkowskiEta4)) * minkowskiEta4 := by
        simp [Matrix.mul_assoc, minkowskiEta4_sq]
    _ = 1 * minkowskiEta4 := by rw [h1]
    _ = minkowskiEta4 := Matrix.one_mul _

lemma lorentz_col0_sq (Λ : ProperOrthochronousLorentz4) :
    (Λ.mat 0 0) ^ 2 - (Λ.mat 1 0) ^ 2 - (Λ.mat 2 0) ^ 2 - (Λ.mat 3 0) ^ 2 = 1 := by
  have h00 := congrFun (congrFun Λ.hmetric 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiEta4, Matrix.diagonal_apply,
    Fin.sum_univ_four, Fin.isValue] at h00
  norm_num at h00
  linarith

lemma lorentz_row0_sq (Λ : ProperOrthochronousLorentz4) :
    (Λ.mat 0 0) ^ 2 - (Λ.mat 0 1) ^ 2 - (Λ.mat 0 2) ^ 2 - (Λ.mat 0 3) ^ 2 = 1 := by
  have h00 := congrFun (congrFun (lorentz_row_metric Λ) 0) 0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiEta4, Matrix.diagonal_apply,
    Fin.sum_univ_four, Fin.isValue] at h00
  norm_num at h00
  linarith

/-- Composition of proper orthochronous Lorentz transformations. -/
def lorentzMul (Λ₁ Λ₂ : ProperOrthochronousLorentz4) :
    ProperOrthochronousLorentz4 where
  mat := Λ₁.mat * Λ₂.mat
  invMat := Λ₂.invMat * Λ₁.invMat
  hmul_inv := by
    calc (Λ₁.mat * Λ₂.mat) * (Λ₂.invMat * Λ₁.invMat)
        = Λ₁.mat * (Λ₂.mat * Λ₂.invMat) * Λ₁.invMat := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [Λ₂.hmul_inv, Matrix.mul_one, Λ₁.hmul_inv]
  hinv_mul := by
    calc (Λ₂.invMat * Λ₁.invMat) * (Λ₁.mat * Λ₂.mat)
        = Λ₂.invMat * (Λ₁.invMat * Λ₁.mat) * Λ₂.mat := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [Λ₁.hinv_mul, Matrix.mul_one, Λ₂.hinv_mul]
  hmetric := by
    rw [Matrix.transpose_mul]
    calc (Λ₂.mat.transpose * Λ₁.mat.transpose) * minkowskiEta4 * (Λ₁.mat * Λ₂.mat)
        = Λ₂.mat.transpose * (Λ₁.mat.transpose * minkowskiEta4 * Λ₁.mat) * Λ₂.mat := by
          simp [Matrix.mul_assoc]
      _ = Λ₂.mat.transpose * minkowskiEta4 * Λ₂.mat := by rw [Λ₁.hmetric]
      _ = minkowskiEta4 := Λ₂.hmetric
  hdet := by rw [Matrix.det_mul, Λ₁.hdet, Λ₂.hdet, mul_one]
  hortho := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]
    have hr := lorentz_row0_sq Λ₁
    have hc := lorentz_col0_sq Λ₂
    have ha := Λ₁.hortho
    have hb := Λ₂.hortho
    let S : ℝ := Λ₁.mat 0 1 * Λ₂.mat 1 0 + Λ₁.mat 0 2 * Λ₂.mat 2 0 + Λ₁.mat 0 3 * Λ₂.mat 3 0
    have hcs : S ^ 2 ≤ ((Λ₁.mat 0 1) ^ 2 + (Λ₁.mat 0 2) ^ 2 + (Λ₁.mat 0 3) ^ 2) *
        ((Λ₂.mat 1 0) ^ 2 + (Λ₂.mat 2 0) ^ 2 + (Λ₂.mat 3 0) ^ 2) := by
      dsimp [S]
      nlinarith [sq_nonneg (Λ₁.mat 0 1 * Λ₂.mat 2 0 - Λ₁.mat 0 2 * Λ₂.mat 1 0),
        sq_nonneg (Λ₁.mat 0 2 * Λ₂.mat 3 0 - Λ₁.mat 0 3 * Λ₂.mat 2 0),
        sq_nonneg (Λ₁.mat 0 3 * Λ₂.mat 1 0 - Λ₁.mat 0 1 * Λ₂.mat 3 0)]
    have hab : S ^ 2 ≤ (Λ₁.mat 0 0 * Λ₂.mat 0 0 - 1) ^ 2 := by
      nlinarith [sq_nonneg (Λ₁.mat 0 0 - Λ₂.mat 0 0)]
    have hab_nonneg : 0 ≤ Λ₁.mat 0 0 * Λ₂.mat 0 0 - 1 := by nlinarith
    have hS : -(Λ₁.mat 0 0 * Λ₂.mat 0 0 - 1) ≤ S := by
      nlinarith [sq_nonneg (S + (Λ₁.mat 0 0 * Λ₂.mat 0 0 - 1))]
    dsimp [S] at hS
    linarith

/-- Inverse in `ProperOrthochronousLorentz4`. -/
def lorentzInv (Λ : ProperOrthochronousLorentz4) :
    ProperOrthochronousLorentz4 where
  mat := Λ.invMat
  invMat := Λ.mat
  hmul_inv := Λ.hinv_mul
  hinv_mul := Λ.hmul_inv
  hmetric := by
    rw [lorentz_invMat_eq Λ, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, minkowskiEta4_transpose]
    have hassoc :
        minkowskiEta4 * (Λ.mat * minkowskiEta4) * minkowskiEta4 *
            (minkowskiEta4 * Λ.mat.transpose * minkowskiEta4) =
          minkowskiEta4 * (Λ.mat * (minkowskiEta4 * minkowskiEta4) * minkowskiEta4 * Λ.mat.transpose) *
            minkowskiEta4 := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, minkowskiEta4_sq, Matrix.mul_one, lorentz_row_metric Λ,
      minkowskiEta4_sq, Matrix.one_mul]
  hdet := by
    have hd := congrArg Matrix.det Λ.hmul_inv
    rw [Matrix.det_mul, Λ.hdet, one_mul, Matrix.det_one] at hd
    exact hd
  hortho := by
    rw [lorentz_invMat_eq Λ]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiEta4, Matrix.diagonal_apply,
      Fin.sum_univ_four, Fin.isValue]
    norm_num
    exact Λ.hortho

instance instGroupProperOrthochronousLorentz4 : Group ProperOrthochronousLorentz4 where
  mul := lorentzMul
  one := idProperOrthochronousLorentz4
  inv := lorentzInv
  mul_assoc a b c := lorentz_ext_mat (Matrix.mul_assoc a.mat b.mat c.mat)
  one_mul a := lorentz_ext_mat (Matrix.one_mul a.mat)
  mul_one a := lorentz_ext_mat (Matrix.mul_one a.mat)
  inv_mul_cancel a := lorentz_ext_mat a.hinv_mul

/-- Proper orthochronous Poincaré group `ℝ^4 ⋊ SO⁺(1, 3)`. -/
structure PoincareProper4D where
  a : Spacetime4
  Λ : ProperOrthochronousLorentz4

@[ext]
theorem PoincareProper4D.ext {g₁ g₂ : PoincareProper4D}
    (ha : g₁.a = g₂.a) (hΛ : g₁.Λ = g₂.Λ) : g₁ = g₂ := by
  cases g₁; cases g₂; simp only at ha hΛ; subst ha hΛ; rfl

instance instGroupPoincareProper4D : Group PoincareProper4D where
  mul g₁ g₂ := ⟨g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a, g₁.Λ * g₂.Λ⟩
  one := ⟨0, 1⟩
  inv g := ⟨-(Matrix.mulVec g.Λ.invMat g.a), g.Λ⁻¹⟩
  mul_assoc g₁ g₂ g₃ := by
    refine PoincareProper4D.ext ?_ (mul_assoc _ _ _)
    change (g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a) + Matrix.mulVec (g₁.Λ.mat * g₂.Λ.mat) g₃.a =
      g₁.a + Matrix.mulVec g₁.Λ.mat (g₂.a + Matrix.mulVec g₂.Λ.mat g₃.a)
    rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec, add_assoc]
  one_mul g := by
    refine PoincareProper4D.ext ?_ (one_mul _)
    change (0 : Spacetime4) + Matrix.mulVec (1 : Matrix (Fin 4) (Fin 4) ℝ) g.a = g.a
    rw [Matrix.one_mulVec, zero_add]
  mul_one g := by
    refine PoincareProper4D.ext ?_ (mul_one _)
    change g.a + Matrix.mulVec g.Λ.mat 0 = g.a
    rw [Matrix.mulVec_zero, add_zero]
  inv_mul_cancel g := by
    refine PoincareProper4D.ext ?_ (inv_mul_cancel _)
    change -(Matrix.mulVec g.Λ.invMat g.a) + Matrix.mulVec g.Λ.invMat g.a = 0
    exact neg_add_cancel _

/-- Action of `PoincareProper4D` on `Spacetime4`. -/
def poincareAct (g : PoincareProper4D) (x : Spacetime4) : Spacetime4 :=
  g.a + Matrix.mulVec g.Λ.mat x

theorem poincareAct_mul (g₁ g₂ : PoincareProper4D) (x : Spacetime4) :
    poincareAct (g₁ * g₂) x = poincareAct g₁ (poincareAct g₂ x) := by
  change (g₁.a + Matrix.mulVec g₁.Λ.mat g₂.a) + Matrix.mulVec (g₁.Λ.mat * g₂.Λ.mat) x =
    g₁.a + Matrix.mulVec g₁.Λ.mat (g₂.a + Matrix.mulVec g₂.Λ.mat x)
  rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec, add_assoc]

/-- Minkowski bilinear inner product `p_0 x_0 - p_1 x_1 - p_2 x_2 - p_3 x_3`. -/
def minkowskiInner4 (p x : Spacetime4) : ℝ :=
  p 0 * x 0 - p 1 * x 1 - p 2 * x 2 - p 3 * x 3

lemma minkowskiInner4_self (v : Spacetime4) : minkowskiInner4 v v = minkowskiSq4 v := by
  simp only [minkowskiInner4, minkowskiSq4]
  ring

lemma minkowskiInner4_eq_sum_eta (p x : Spacetime4) :
    minkowskiInner4 p x = ∑ i : Fin 4, p i * (Matrix.mulVec minkowskiEta4 x) i := by
  simp only [minkowskiInner4, Matrix.mulVec, dotProduct, minkowskiEta4,
    Matrix.diagonal_apply, Fin.sum_univ_four, Fin.isValue]
  norm_num
  ring

theorem minkowskiInner4_mulVec (Λ : ProperOrthochronousLorentz4) (p x : Spacetime4) :
    minkowskiInner4 (Matrix.mulVec Λ.mat p) (Matrix.mulVec Λ.mat x) = minkowskiInner4 p x := by
  rw [minkowskiInner4_eq_sum_eta, minkowskiInner4_eq_sum_eta]
  have hstep := sum_mul_mulVec Λ.mat (Matrix.mulVec minkowskiEta4 (Matrix.mulVec Λ.mat x)) p
  have hcomm : (∑ i : Fin 4, (Matrix.mulVec Λ.mat p) i *
      (Matrix.mulVec minkowskiEta4 (Matrix.mulVec Λ.mat x)) i) =
      ∑ i : Fin 4, (Matrix.mulVec minkowskiEta4 (Matrix.mulVec Λ.mat x)) i *
        (Matrix.mulVec Λ.mat p) i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hcomm, hstep, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Λ.hmetric]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem minkowskiSq4_mulVec (Λ : ProperOrthochronousLorentz4) (v : Spacetime4) :
    minkowskiSq4 (Matrix.mulVec Λ.mat v) = minkowskiSq4 v := by
  rw [← minkowskiInner4_self, ← minkowskiInner4_self]
  exact minkowskiInner4_mulVec Λ v v

/-- Open relativistic forward light cone `V_+ = {y ∈ ℝ^4 | y_0 > 0 ∧ y^2 > 0}`. -/
def ForwardCone4D : Set Spacetime4 :=
  {y : Spacetime4 | 0 < y 0 ∧ 0 < minkowskiSq4 y}

/-- Closed relativistic forward light cone `V̄_+ = {y ∈ ℝ^4 | y_0 ≥ 0 ∧ y^2 ≥ 0}`. -/
def ClosedForwardCone4D : Set Spacetime4 :=
  {y : Spacetime4 | 0 ≤ y 0 ∧ 0 ≤ minkowskiSq4 y}

theorem mem_closedForwardCone4D_mulVec (Λ : ProperOrthochronousLorentz4)
    {y : Spacetime4} (hy : y ∈ ClosedForwardCone4D) :
    Matrix.mulVec Λ.mat y ∈ ClosedForwardCone4D := by
  rcases hy with ⟨hy0, hysq⟩
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hr := lorentz_row0_sq Λ
    have ha := Λ.hortho
    let S : ℝ := Λ.mat 0 1 * y 1 + Λ.mat 0 2 * y 2 + Λ.mat 0 3 * y 3
    have hcs : S ^ 2 ≤ ((Λ.mat 0 1) ^ 2 + (Λ.mat 0 2) ^ 2 + (Λ.mat 0 3) ^ 2) *
        ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) := by
      dsimp [S]
      nlinarith [sq_nonneg (Λ.mat 0 1 * y 2 - Λ.mat 0 2 * y 1),
        sq_nonneg (Λ.mat 0 2 * y 3 - Λ.mat 0 3 * y 2),
        sq_nonneg (Λ.mat 0 3 * y 1 - Λ.mat 0 1 * y 3)]
    have hys : (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 ≤ (y 0) ^ 2 := by
      rw [minkowskiSq4] at hysq
      linarith
    have hbound : S ^ 2 ≤ (Λ.mat 0 0 * y 0) ^ 2 := by
      have h1 : ((Λ.mat 0 1) ^ 2 + (Λ.mat 0 2) ^ 2 + (Λ.mat 0 3) ^ 2) *
          ((y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2) ≤ ((Λ.mat 0 0) ^ 2 - 1) * (y 0) ^ 2 := by
        have hrow : (Λ.mat 0 1) ^ 2 + (Λ.mat 0 2) ^ 2 + (Λ.mat 0 3) ^ 2 = (Λ.mat 0 0) ^ 2 - 1 := by
          linarith
        rw [hrow]
        exact mul_le_mul_of_nonneg_left hys (by nlinarith)
      nlinarith [sq_nonneg (y 0)]
    have hprod_nonneg : 0 ≤ Λ.mat 0 0 * y 0 := mul_nonneg (by linarith) hy0
    have hS : -(Λ.mat 0 0 * y 0) ≤ S := by
      nlinarith [sq_nonneg (S + Λ.mat 0 0 * y 0)]
    dsimp [S] at hS
    linarith
  · rw [minkowskiSq4_mulVec]
    exact hysq

theorem mem_forwardCone4D_mulVec (Λ : ProperOrthochronousLorentz4)
    {y : Spacetime4} (hy : y ∈ ForwardCone4D) :
    Matrix.mulVec Λ.mat y ∈ ForwardCone4D := by
  let q : Spacetime4 := Matrix.mulVec Λ.mat y
  have hcl : q ∈ ClosedForwardCone4D := mem_closedForwardCone4D_mulVec Λ ⟨hy.1.le, hy.2.le⟩
  have hsq : 0 < minkowskiSq4 q := by
    dsimp [q]
    rw [minkowskiSq4_mulVec]
    exact hy.2
  have h0_ne : q 0 ≠ 0 := by
    intro h0
    rw [minkowskiSq4, h0] at hsq
    nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
  exact ⟨lt_of_le_of_ne hcl.1 h0_ne.symm, hsq⟩

/-- Relativistic proper time `√(y_0^2 - y_1^2 - y_2^2 - y_3^2)`. -/
def properTime4D (y : Spacetime4) : ℝ :=
  Real.sqrt (minkowskiSq4 y)

/-- **MINKOWSKI REVERSE TRIANGLE INEQUALITY (`properTime4D_add_ge`):**
    On `ClosedForwardCone4D`, proper time is superadditive:
    `properTime4D y + properTime4D z ≤ properTime4D (y + z)`. -/
theorem properTime4D_add_ge {y z : Spacetime4}
    (hy : y ∈ ClosedForwardCone4D) (hz : z ∈ ClosedForwardCone4D) :
    properTime4D y + properTime4D z ≤ properTime4D (y + z) := by
  rw [properTime4D, properTime4D, properTime4D]
  have hy0 := hy.1
  have hz0 := hz.1
  have hmy := hy.2
  have hmz := hz.2
  let sy : ℝ := (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2
  let sz : ℝ := (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2
  let dot3 : ℝ := y 1 * z 1 + y 2 * z 2 + y 3 * z 3
  have hcs3 : dot3 ^ 2 ≤ sy * sz := by
    dsimp [dot3, sy, sz]
    nlinarith [sq_nonneg (y 1 * z 2 - y 2 * z 1),
      sq_nonneg (y 2 * z 3 - y 3 * z 2), sq_nonneg (y 3 * z 1 - y 1 * z 3)]
  have hmy_eq : minkowskiSq4 y = (y 0) ^ 2 - sy := by rw [minkowskiSq4]; dsimp [sy]; ring
  have hmz_eq : minkowskiSq4 z = (z 0) ^ 2 - sz := by rw [minkowskiSq4]; dsimp [sz]; ring
  have hprod_sq : (Real.sqrt (minkowskiSq4 y) * Real.sqrt (minkowskiSq4 z)) ^ 2 =
      minkowskiSq4 y * minkowskiSq4 z := by
    rw [mul_pow, Real.sq_sqrt hmy, Real.sq_sqrt hmz]
  have hdiff_sq : sy * sz ≤ (y 0 * z 0 - Real.sqrt (minkowskiSq4 y) * Real.sqrt (minkowskiSq4 z)) ^ 2 := by
    have hident : (y 0 * z 0 - Real.sqrt (minkowskiSq4 y) * Real.sqrt (minkowskiSq4 z)) ^ 2 - sy * sz =
        (y 0 * Real.sqrt (minkowskiSq4 z) - z 0 * Real.sqrt (minkowskiSq4 y)) ^ 2 := by
      have sqy := Real.sq_sqrt hmy
      have sqz := Real.sq_sqrt hmz
      nlinarith [hmy_eq, hmz_eq, hprod_sq]
    nlinarith [sq_nonneg (y 0 * Real.sqrt (minkowskiSq4 z) - z 0 * Real.sqrt (minkowskiSq4 y))]
  have hterm_nonneg : 0 ≤ y 0 * z 0 - Real.sqrt (minkowskiSq4 y) * Real.sqrt (minkowskiSq4 z) := by
    have hle1 : Real.sqrt (minkowskiSq4 y) ≤ y 0 := by
      rw [← Real.sqrt_sq hy0]
      exact Real.sqrt_le_sqrt (by rw [hmy_eq]; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)])
    have hle2 : Real.sqrt (minkowskiSq4 z) ≤ z 0 := by
      rw [← Real.sqrt_sq hz0]
      exact Real.sqrt_le_sqrt (by rw [hmz_eq]; nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)])
    nlinarith [Real.sqrt_nonneg (minkowskiSq4 y), Real.sqrt_nonneg (minkowskiSq4 z)]
  have hdot_le : dot3 ≤ y 0 * z 0 - Real.sqrt (minkowskiSq4 y) * Real.sqrt (minkowskiSq4 z) := by
    have h1 : dot3 ^ 2 ≤ (y 0 * z 0 - Real.sqrt (minkowskiSq4 y) * Real.sqrt (minkowskiSq4 z)) ^ 2 :=
      hcs3.trans hdiff_sq
    nlinarith [sq_nonneg (dot3 - (y 0 * z 0 - Real.sqrt (minkowskiSq4 y) * Real.sqrt (minkowskiSq4 z))),
      sq_nonneg (dot3 + (y 0 * z 0 - Real.sqrt (minkowskiSq4 y) * Real.sqrt (minkowskiSq4 z)))]
  have hadd_eq : minkowskiSq4 (y + z) =
      minkowskiSq4 y + minkowskiSq4 z + 2 * (y 0 * z 0 - dot3) := by
    rw [minkowskiSq4, minkowskiSq4, minkowskiSq4]
    dsimp [dot3]
    ring
  have hlhs_nonneg : 0 ≤ Real.sqrt (minkowskiSq4 y) + Real.sqrt (minkowskiSq4 z) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hlhs_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt hmy, Real.sq_sqrt hmz, hadd_eq]
  linarith

theorem add_mem_closedForwardCone4D {y z : Spacetime4}
    (hy : y ∈ ClosedForwardCone4D) (hz : z ∈ ClosedForwardCone4D) :
    y + z ∈ ClosedForwardCone4D := by
  refine ⟨add_nonneg hy.1 hz.1, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  have h0 : properTime4D (y + z) = 0 := Real.sqrt_eq_zero_of_nonpos hneg.le
  have hge := properTime4D_add_ge hy hz
  rw [h0] at hge
  have hpt_y : 0 ≤ properTime4D y := Real.sqrt_nonneg _
  have hpt_z : 0 ≤ properTime4D z := Real.sqrt_nonneg _
  have hy_pt : properTime4D y = 0 := le_antisymm (by linarith) hpt_y
  have hz_pt : properTime4D z = 0 := le_antisymm (by linarith) hpt_z
  have hmy0 : minkowskiSq4 y = 0 := (Real.sqrt_eq_zero hy.2).mp hy_pt
  have hmz0 : minkowskiSq4 z = 0 := (Real.sqrt_eq_zero hz.2).mp hz_pt
  have hcs : (y 1 * z 1 + y 2 * z 2 + y 3 * z 3) ^ 2 ≤ (y 0 * z 0) ^ 2 := by
    have h1 : (y 1) ^ 2 + (y 2) ^ 2 + (y 3) ^ 2 = (y 0) ^ 2 := by rw [minkowskiSq4] at hmy0; linarith
    have h2 : (z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2 = (z 0) ^ 2 := by rw [minkowskiSq4] at hmz0; linarith
    nlinarith [sq_nonneg (y 1 * z 2 - y 2 * z 1), sq_nonneg (y 2 * z 3 - y 3 * z 2),
      sq_nonneg (y 3 * z 1 - y 1 * z 3)]
  have hprod0 : 0 ≤ y 0 * z 0 := mul_nonneg hy.1 hz.1
  have hle : y 1 * z 1 + y 2 * z 2 + y 3 * z 3 ≤ y 0 * z 0 := by
    nlinarith [sq_nonneg ((y 1 * z 1 + y 2 * z 2 + y 3 * z 3) + y 0 * z 0)]
  rw [minkowskiSq4] at hneg hmy0 hmz0
  dsimp at hneg
  nlinarith

theorem properTime4D_smul {c : ℝ} (hc : 0 ≤ c) {y : Spacetime4} (hy : y ∈ ClosedForwardCone4D) :
    properTime4D (c • y) = c * properTime4D y := by
  unfold properTime4D
  have hsq : minkowskiSq4 (c • y) = c ^ 2 * minkowskiSq4 y := by
    rw [minkowskiSq4, minkowskiSq4]
    dsimp
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Hyperbolic Lorentz boost matrix in the `(0, 1)` plane with rapidity `χ : ℝ`. -/
def boost01Mat (χ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh χ, Real.sinh χ, 0, 0;
     Real.sinh χ, Real.cosh χ, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma boost01Mat_add (χ₁ χ₂ : ℝ) :
    boost01Mat (χ₁ + χ₂) = boost01Mat χ₁ * boost01Mat χ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boost01Mat, Matrix.mul_apply, Fin.sum_univ_four, Real.cosh_add, Real.sinh_add] <;>
    ring

lemma boost01Mat_zero : boost01Mat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boost01Mat]

/-- Proper orthochronous Lorentz boost `boost01 χ ∈ SO⁺(1, 3)`. -/
def boost01 (χ : ℝ) : ProperOrthochronousLorentz4 where
  mat := boost01Mat χ
  invMat := boost01Mat (-χ)
  hmul_inv := by rw [← boost01Mat_add, add_neg_cancel, boost01Mat_zero]
  hinv_mul := by rw [← boost01Mat_add, neg_add_cancel, boost01Mat_zero]
  hmetric := by
    have hcs := Real.cosh_sq_sub_sinh_sq χ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [boost01Mat, minkowskiEta4, Matrix.diagonal_apply, Matrix.mul_apply,
        Fin.sum_univ_four] <;>
      linarith [hcs]
  hdet := by
    have hhalf : boost01Mat χ = boost01Mat (χ / 2) * boost01Mat (χ / 2) := by
      rw [← boost01Mat_add, add_halves]
    have hdet_nonneg : 0 ≤ (boost01Mat χ).det := by
      rw [hhalf, Matrix.det_mul]
      exact mul_self_nonneg _
    have hneg_eq : boost01Mat (-χ) = minkowskiEta4 * boost01Mat χ * minkowskiEta4 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [boost01Mat, minkowskiEta4, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_four]
    have hη_sq : minkowskiEta4.det * minkowskiEta4.det = 1 := by
      rw [← Matrix.det_mul, minkowskiEta4_sq, Matrix.det_one]
    have hdet_neg : (boost01Mat (-χ)).det = (boost01Mat χ).det := by
      rw [hneg_eq, Matrix.det_mul, Matrix.det_mul]
      nlinarith [hη_sq]
    have hsq : (boost01Mat χ).det * (boost01Mat χ).det = 1 := by
      calc (boost01Mat χ).det * (boost01Mat χ).det
          = (boost01Mat χ).det * (boost01Mat (-χ)).det := by rw [hdet_neg]
        _ = (boost01Mat χ * boost01Mat (-χ)).det := (Matrix.det_mul _ _).symm
        _ = (1 : Matrix (Fin 4) (Fin 4) ℝ).det := by
            rw [← boost01Mat_add, add_neg_cancel, boost01Mat_zero]
        _ = 1 := Matrix.det_one
    nlinarith [hdet_nonneg, hsq]
  hortho := by
    change 1 ≤ Real.cosh χ
    exact Real.one_le_cosh χ

theorem boost01_add (χ₁ χ₂ : ℝ) : boost01 (χ₁ + χ₂) = boost01 χ₁ * boost01 χ₂ :=
  lorentz_ext_mat (boost01Mat_add χ₁ χ₂)

/-- **RELATIVISTIC MASS-HYPERBOLOID DISPERSION THEOREM (`massHyperboloid_dispersion_of_boost_bound`):**
    If `0 < Δ` and a momentum `(E, p_1)` satisfies `Δ ≤ E cosh χ - p_1 sinh χ` for all rapidities
    `χ : ℝ`, then `0 < E` and `Δ^2 ≤ E^2 - p_1^2`. -/
theorem massHyperboloid_dispersion_of_boost_bound {Δ E p₁ : ℝ}
    (hΔ : 0 < Δ) (hboost : ∀ χ : ℝ, Δ ≤ E * Real.cosh χ - p₁ * Real.sinh χ) :
    0 < E ∧ Δ ^ 2 ≤ E ^ 2 - p₁ ^ 2 := by
  have hE : 0 < E := by
    have h0 := hboost 0
    simp only [Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, sub_zero] at h0
    linarith
  refine ⟨hE, ?_⟩
  have habs_lt : |p₁| < E := by
    by_contra hge
    rw [not_lt] at hge
    let χ₀ : ℝ := Real.log (2 * E / Δ + 1)
    have harg : 1 < 2 * E / Δ + 1 := by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hE) hΔ]
    have hχ₀ : 0 < χ₀ := Real.log_pos harg
    have hexp_pos : Real.exp χ₀ = 2 * E / Δ + 1 := Real.exp_log (by linarith)
    have hexp_neg : Real.exp (-χ₀) = (2 * E / Δ + 1)⁻¹ := by rw [Real.exp_neg, hexp_pos]
    have hsmall : E * Real.exp (-χ₀) < Δ := by
      rw [hexp_neg]
      have hden : 0 < 2 * E / Δ + 1 := by linarith
      rw [← div_eq_mul_inv, div_lt_iff₀ hden]
      have hcalc : Δ * (2 * E / Δ + 1) = 2 * E + Δ := by field_simp
      linarith
    have hsinh_nonneg : 0 ≤ Real.sinh χ₀ := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-χ₀) ≤ Real.exp χ₀ := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hcs : Real.cosh χ₀ - Real.sinh χ₀ = Real.exp (-χ₀) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    rcases le_or_gt 0 p₁ with hp_nonneg | hp_neg
    · have hpE : E ≤ p₁ := by rwa [abs_of_nonneg hp_nonneg] at hge
      have hb := hboost χ₀
      have hle : E * Real.cosh χ₀ - p₁ * Real.sinh χ₀ ≤ E * Real.exp (-χ₀) := by
        rw [← hcs]
        nlinarith
      linarith
    · have hpE : E ≤ -p₁ := by rwa [abs_of_neg hp_neg] at hge
      have hb := hboost (-χ₀)
      rw [Real.cosh_neg, Real.sinh_neg] at hb
      have hle : E * Real.cosh χ₀ - p₁ * -Real.sinh χ₀ ≤ E * Real.exp (-χ₀) := by
        rw [← hcs]
        nlinarith
      linarith
  have hdiff_pos : 0 < E ^ 2 - p₁ ^ 2 := by
    have hsq : p₁ ^ 2 < E ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hE])
    linarith
  let r : ℝ := Real.sqrt (E ^ 2 - p₁ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hdiff_pos
  have hr_sq : r ^ 2 = E ^ 2 - p₁ ^ 2 := Real.sq_sqrt hdiff_pos.le
  let χ_opt : ℝ := Real.arsinh (p₁ / r)
  have hb := hboost χ_opt
  rw [Real.sinh_arsinh, Real.cosh_arsinh] at hb
  have hcosh_val : Real.sqrt (1 + (p₁ / r) ^ 2) = E / r := by
    have h1 : 1 + (p₁ / r) ^ 2 = (E / r) ^ 2 := by
      field_simp [hr_pos.ne']
      linarith [hr_sq]
    rw [h1, Real.sqrt_sq (div_pos hE hr_pos).le]
  rw [hcosh_val] at hb
  have hrhs : E * (E / r) - p₁ * (p₁ / r) = r := by
    field_simp [hr_pos.ne']
    linarith [hr_sq]
  rw [hrhs] at hb
  calc Δ ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hΔ, abs_of_pos hr_pos]; exact hb)
    _ = E ^ 2 - p₁ ^ 2 := hr_sq

/-! ## Section 3. Relativistic Mass Hyperboloid & Minkowski Distributional Fourier Transform -/

/-- Relativistic positive mass hyperboloid `M_Δ^+ = {p ∈ ℝ^4 | p_0 > 0 ∧ p^2 ≥ Δ^2}`. -/
def PositiveMassShell4D (Δ : ℝ) : Set Spacetime4 :=
  {p : Spacetime4 | 0 < p 0 ∧ Δ ^ 2 ≤ minkowskiSq4 p}

/-- Total relativistic energy-momentum spectrum `{0} ∪ M_Δ^+`. -/
def VacuumOrMassShell4D (Δ : ℝ) : Set Spacetime4 :=
  {(0 : Spacetime4)} ∪ PositiveMassShell4D Δ

theorem mem_positiveMassShell4D_mulVec {Δ : ℝ} (Λ : ProperOrthochronousLorentz4)
    {p : Spacetime4} (hp : p ∈ PositiveMassShell4D Δ) :
    Matrix.mulVec Λ.mat p ∈ PositiveMassShell4D Δ := by
  let q : Spacetime4 := Matrix.mulVec Λ.mat p
  have hsq : 0 ≤ minkowskiSq4 p := (sq_nonneg Δ).trans hp.2
  have hcl : q ∈ ClosedForwardCone4D := mem_closedForwardCone4D_mulVec Λ ⟨hp.1.le, hsq⟩
  have hmsq : Δ ^ 2 ≤ minkowskiSq4 q := by
    dsimp [q]
    rw [minkowskiSq4_mulVec]
    exact hp.2
  rcases eq_or_lt_of_le hcl.1 with h0 | hpos
  · exfalso
    have hq0 : q 0 = 0 := h0.symm
    have hneg : minkowskiSq4 q ≤ 0 := by
      rw [minkowskiSq4, hq0]
      nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq_sq0 : minkowskiSq4 q = 0 := by
      have heq : minkowskiSq4 q = minkowskiSq4 p := minkowskiSq4_mulVec Λ p
      exact le_antisymm hneg (heq ▸ hsq)
    rw [minkowskiSq4, hq0] at hq_sq0
    have hq1 : q 1 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq2 : q 2 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq3 : q 3 = 0 := by nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), sq_nonneg (q 3)]
    have hq_zero : q = 0 := by
      funext μ
      fin_cases μ
      · exact hq0
      · exact hq1
      · exact hq2
      · exact hq3
    have hp0_vec : p = 0 := by
      calc p = Matrix.mulVec 1 p := (Matrix.one_mulVec p).symm
        _ = Matrix.mulVec (Λ.invMat * Λ.mat) p := by rw [Λ.hinv_mul]
        _ = Matrix.mulVec Λ.invMat q := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hq_zero, Matrix.mulVec_zero]
    have hp0_pos := hp.1
    rw [hp0_vec] at hp0_pos
    exact lt_irrefl (0 : ℝ) hp0_pos
  · exact ⟨hpos, hmsq⟩

/-- Minkowski Fourier transform `(𝓕_M f)(p) = ∫ f(x) exp(i (p_0 x_0 - p⃗ · x⃗)) dx`. -/
def minkowskiFourier (f : SchwartzMap Spacetime4 ℂ) (p : Spacetime4) : ℂ :=
  ∫ x : Spacetime4, f x * Complex.exp (Complex.I * (minkowskiInner4 p x : ℂ))

/-! ## Section 4. Full 15-Term Möbius 4-Partition Ursell Cumulant (`ursellPoly4` / `ursellCumulant4`) -/

/-- Exact 4th Ursell cumulant polynomial over all 15 partitions of `{0, 1, 2, 3}`:
    `+1` on `(4)`, `-1` on three `(2,2)` and four `(1,3)`, `+2` on six `(1,1,2)`, `-6` on `(1,1,1,1)`. -/
def ursellPoly4 (m0 m1 m2 m3 m01 m02 m03 m12 m13 m23 m012 m013 m023 m123 m0123 : ℂ) : ℂ :=
  m0123
  - (m01 * m23 + m02 * m13 + m03 * m12)
  - (m0 * m123 + m1 * m023 + m2 * m013 + m3 * m012)
  + 2 * (m0 * m1 * m23 + m0 * m2 * m13 + m0 * m3 * m12 +
         m1 * m2 * m03 + m1 * m3 * m02 + m2 * m3 * m01)
  - 6 * (m0 * m1 * m2 * m3)

/-- **WICK / GAUSSIAN VANISHING (`ursellPoly4_wick_eq_zero`):**
    For EVERY Gaussian / Generalized Free Field with arbitrary 1-point means `m0..m3` and
    pair covariances `c01..c23`, the 4th Ursell cumulant vanishes identically (`= 0`). -/
theorem ursellPoly4_wick_eq_zero (m0 m1 m2 m3 c01 c02 c03 c12 c13 c23 : ℂ) :
    let μ01 := m0 * m1 + c01
    let μ02 := m0 * m2 + c02
    let μ03 := m0 * m3 + c03
    let μ12 := m1 * m2 + c12
    let μ13 := m1 * m3 + c13
    let μ23 := m2 * m3 + c23
    let μ012 := m0 * m1 * m2 + m0 * c12 + m1 * c02 + m2 * c01
    let μ013 := m0 * m1 * m3 + m0 * c13 + m1 * c03 + m3 * c01
    let μ023 := m0 * m2 * m3 + m0 * c23 + m2 * c03 + m3 * c02
    let μ123 := m1 * m2 * m3 + m1 * c23 + m2 * c13 + m3 * c12
    let μ0123 := m0 * m1 * m2 * m3
      + (m0 * m1 * c23 + m0 * m2 * c13 + m0 * m3 * c12 +
         m1 * m2 * c03 + m1 * m3 * c02 + m2 * m3 * c01)
      + (c01 * c23 + c02 * c13 + c03 * c12)
    ursellPoly4 m0 m1 m2 m3 μ01 μ02 μ03 μ12 μ13 μ23 μ012 μ013 μ023 μ123 μ0123 = 0 := by
  intro μ01 μ02 μ03 μ12 μ13 μ23 μ012 μ013 μ023 μ123 μ0123
  dsimp [ursellPoly4, μ01, μ02, μ03, μ12, μ13, μ23, μ012, μ013, μ023, μ123, μ0123]
  ring

/-- **VACUUM-EXPECTATION SHIFT INVARIANCE (`ursellPoly4_shift_invariant`):**
    Shifting all four fields by arbitrary constants `X_i ↦ X_i + s_i` leaves `ursellPoly4` unchanged. -/
theorem ursellPoly4_shift_invariant
    (s0 s1 s2 s3 m0 m1 m2 m3 m01 m02 m03 m12 m13 m23 m012 m013 m023 m123 m0123 : ℂ) :
    ursellPoly4
      (m0 + s0) (m1 + s1) (m2 + s2) (m3 + s3)
      (m01 + s0 * m1 + s1 * m0 + s0 * s1)
      (m02 + s0 * m2 + s2 * m0 + s0 * s2)
      (m03 + s0 * m3 + s3 * m0 + s0 * s3)
      (m12 + s1 * m2 + s2 * m1 + s1 * s2)
      (m13 + s1 * m3 + s3 * m1 + s1 * s3)
      (m23 + s2 * m3 + s3 * m2 + s2 * s3)
      (m012 + s0 * m12 + s1 * m02 + s2 * m01 + s0 * s1 * m2 + s0 * s2 * m1 + s1 * s2 * m0 + s0 * s1 * s2)
      (m013 + s0 * m13 + s1 * m03 + s3 * m01 + s0 * s1 * m3 + s0 * s3 * m1 + s1 * s3 * m0 + s0 * s1 * s3)
      (m023 + s0 * m23 + s2 * m03 + s3 * m02 + s0 * s2 * m3 + s0 * s3 * m2 + s2 * s3 * m0 + s0 * s2 * s3)
      (m123 + s1 * m23 + s2 * m13 + s3 * m12 + s1 * s2 * m3 + s1 * s3 * m2 + s2 * s3 * m1 + s1 * s2 * s3)
      (m0123 + s0 * m123 + s1 * m023 + s2 * m013 + s3 * m012
        + s0 * s1 * m23 + s0 * s2 * m13 + s0 * s3 * m12 + s1 * s2 * m03 + s1 * s3 * m02 + s2 * s3 * m01
        + s0 * s1 * s2 * m3 + s0 * s1 * s3 * m2 + s0 * s2 * s3 * m1 + s1 * s2 * s3 * m0
        + s0 * s1 * s2 * s3) =
    ursellPoly4 m0 m1 m2 m3 m01 m02 m03 m12 m13 m23 m012 m013 m023 m123 m0123 := by
  dsimp [ursellPoly4]
  ring

/-- Four-tuple of pairwise `δ`-separated compactly supported single-point Schwartz test functions. -/
structure SeparatedTestQuadruple4D where
  δ : ℝ
  R : ℝ
  hδ : 0 < δ
  hR : 0 < R
  f : Fin 4 → SchwartzMap Spacetime4 ℂ
  hf_bdd : ∀ k : Fin 4, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2
  hf_sep : ∀ i j : Fin 4, i ≠ j → ∀ u v : Spacetime4,
    f i u ≠ 0 → f j v ≠ 0 → δ ^ 2 ≤ euclidNormSq4 (u - v)

/-- Sub-tuple off-diagonal test function extracted from a `SeparatedTestQuadruple4D` along an
    injective index map `ι : Fin m ↪ Fin 4`. -/
def SeparatedTestQuadruple4D.subProd (T : SeparatedTestQuadruple4D) {m : ℕ}
    (ι : Fin m ↪ Fin 4) : OffDiagSchwartzSubmodule m :=
  ⟨schwartzProdOfCpt m T.R (fun k ↦ T.f (ι k)) T.hR (fun k v hv ↦ T.hf_bdd (ι k) v hv),
   ⟨T.δ, T.R, schwartzProdOfCpt_isOffDiagWithSep m (fun k ↦ T.f (ι k)) T.hδ T.hR
      (fun k v hv ↦ T.hf_bdd (ι k) v hv)
      (fun i j hij u v hu hv ↦ T.hf_sep (ι i) (ι j) (ι.injective.ne hij) u v hu hv)⟩⟩

private def emb1 (a : Fin 4) : Fin 1 ↪ Fin 4 :=
  ⟨fun _ ↦ a, fun i j _ ↦ Subsingleton.elim i j⟩

private def emb2 (a b : Fin 4) (hab : a ≠ b) : Fin 2 ↪ Fin 4 :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · simp at hij; exact (hab hij).elim
    · simp at hij; exact (hab hij.symm).elim
    · rfl⟩

private def emb3 (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Fin 3 ↪ Fin 4 :=
  ⟨![a, b, c], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact (hab hij).elim
    · exact (hac hij).elim
    · exact (hab hij.symm).elim
    · exact (hbc hij).elim
    · exact (hac hij.symm).elim
    · exact (hbc hij.symm).elim⟩

/-- Exact 4-point connected Ursell cumulant of an off-diagonal Schwinger family `S` evaluated on
    a pairwise separated compactly supported quadruple `T`. -/
def ursellCumulant4 (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (T : SeparatedTestQuadruple4D) : ℂ :=
  ursellPoly4
    (S 1 (T.subProd (emb1 0)))
    (S 1 (T.subProd (emb1 1)))
    (S 1 (T.subProd (emb1 2)))
    (S 1 (T.subProd (emb1 3)))
    (S 2 (T.subProd (emb2 0 1 (by decide))))
    (S 2 (T.subProd (emb2 0 2 (by decide))))
    (S 2 (T.subProd (emb2 0 3 (by decide))))
    (S 2 (T.subProd (emb2 1 2 (by decide))))
    (S 2 (T.subProd (emb2 1 3 (by decide))))
    (S 2 (T.subProd (emb2 2 3 (by decide))))
    (S 3 (T.subProd (emb3 0 1 2 (by decide) (by decide) (by decide))))
    (S 3 (T.subProd (emb3 0 1 3 (by decide) (by decide) (by decide))))
    (S 3 (T.subProd (emb3 0 2 3 (by decide) (by decide) (by decide))))
    (S 3 (T.subProd (emb3 1 2 3 (by decide) (by decide) (by decide))))
    (S 4 (T.subProd (Function.Embedding.refl (Fin 4))))

/-! ## Section 5. Forward-Tube Coordinates & The Grounded 4D Clay Yang-Mills Specification -/

/-- Imaginary-time Euclidean difference coordinates in the forward tube:
    `wickDiff m x j = (i (x_{j+1,0} - x_{j,0}), x_{j+1,1} - x_{j,1}, x_{j+1,2} - x_{j,2}, x_{j+1,3} - x_{j,3})`
    Wait: in Minkowski forward tube `Im ζ_j ∈ V_+`, Wick rotation sends real Minkowski difference
    `ξ_j` with `Im ζ_j = ((x_{j+1,0} - x_{j,0}), 0, 0, 0) ∈ V_+` and `Re ζ_j = (0, x_{j+1,1} - x_{j,1}, ...)`:
    `ζ_j = (i Δx_0, Δx_1, Δx_2, Δx_3)`. -/
def wickDiff (m : ℕ) (x : SpacetimeN (m + 1)) (j : Fin m) (μ : Fin 4) : ℂ :=
  if μ = 0 then Complex.I * ((x j.succ 0 - x j.castSucc 0 : ℝ) : ℂ)
  else ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ)

/-- Real-time Minkowski difference coordinates shifted by `+ i ε η` into the forward tube `𝒯_m`. -/
def minkowskiTubeDiff (m : ℕ) (η : Spacetime4) (ε : ℝ)
    (x : SpacetimeN (m + 1)) (j : Fin m) (μ : Fin 4) : ℂ :=
  ((x j.succ μ - x j.castSucc μ : ℝ) : ℂ) + Complex.I * ((ε * η μ : ℝ) : ℂ)

/-- Imaginary part of a complex 4-vector `ζ : Fin 4 → ℂ` as a `Spacetime4`. -/
def imVec4 (ζ : Fin 4 → ℂ) : Spacetime4 :=
  fun μ ↦ (ζ μ).im

lemma imVec4_minkowskiTubeDiff {m : ℕ} {η : Spacetime4} (hη : η ∈ ForwardCone4D)
    {ε : ℝ} (hε : 0 < ε) (x : SpacetimeN (m + 1)) (j : Fin m) :
    imVec4 (minkowskiTubeDiff m η ε x j) ∈ ForwardCone4D := by
  have heq : imVec4 (minkowskiTubeDiff m η ε x j) = ε • η := by
    funext μ
    simp [imVec4, minkowskiTubeDiff]
  rw [heq]
  refine ⟨mul_pos hε hη.1, ?_⟩
  have hsq : minkowskiSq4 (ε • η) = ε ^ 2 * minkowskiSq4 η := by
    rw [minkowskiSq4, minkowskiSq4]
    dsimp
    ring
  rw [hsq]
  exact mul_pos (sq_pos_of_pos hε) hη.2

/-- Pair of positive-time reflected & original test functions `(θ f_pos) ⊗ f_pos` in `OffDiagSchwartzSubmodule 2`. -/
def reflPairOffDiag (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    OffDiagSchwartzSubmodule 2 := by
  let θf : SchwartzMap Spacetime4 ℂ :=
    SchwartzMap.postcompCLM (𝕜 := ℝ) (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ timeReflEquiv4 f)
  have hθ_bdd : ∀ v : Spacetime4, θf v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
    intro v hv
    have hv' : f (timeReflEquiv4 v) ≠ 0 := by
      intro h0
      apply hv
      change star (f (timeReflEquiv4 v)) = 0
      rw [h0, star_zero]
    have hnorm : euclidNormSq4 (timeReflEquiv4 v) = euclidNormSq4 v := by
      rw [euclidNormSq4_eq, euclidNormSq4_eq]
      simp
    rw [← hnorm]
    exact hf_bdd _ hv'
  have hpair_bdd : ∀ k : Fin 2, ∀ v : Spacetime4, (![θf, f] k) v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
    intro k v hv
    fin_cases k
    · exact hθ_bdd v hv
    · exact hf_bdd v hv
  have hpair_sep : ∀ i j : Fin 2, i ≠ j → ∀ u v : Spacetime4,
      (![θf, f] i) u ≠ 0 → (![θf, f] j) v ≠ 0 → (2 * t₀) ^ 2 ≤ euclidNormSq4 (u - v) := by
    intro i j hij u v hu hv
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · have hu' : f (timeReflEquiv4 u) ≠ 0 := fun h0 ↦ hu (by change star (f (timeReflEquiv4 u)) = 0; rw [h0, star_zero])
      have hu0 : t₀ ≤ -u 0 := by simpa using hf_pos (timeReflEquiv4 u) hu'
      have hv0 : t₀ ≤ v 0 := hf_pos v hv
      rw [euclidNormSq4_eq]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    · have hv' : f (timeReflEquiv4 v) ≠ 0 := fun h0 ↦ hv (by change star (f (timeReflEquiv4 v)) = 0; rw [h0, star_zero])
      have hv0 : t₀ ≤ -v 0 := by simpa using hf_pos (timeReflEquiv4 v) hv'
      have hu0 : t₀ ≤ u 0 := hf_pos u hu
      rw [euclidNormSq4_eq]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    · exact (hij rfl).elim
  exact ⟨schwartzProdOfCpt 2 R ![θf, f] hR hpair_bdd,
    ⟨2 * t₀, R, schwartzProdOfCpt_isOffDiagWithSep 2 ![θf, f] (by positivity) hR hpair_bdd hpair_sep⟩⟩

/-- Complex conjugate of a one-point test function. -/
def schwartzConj4 (f : SchwartzMap Spacetime4 ℂ) : SchwartzMap Spacetime4 ℂ :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap f

lemma schwartzConj4_apply (f : SchwartzMap Spacetime4 ℂ) (v : Spacetime4) :
    schwartzConj4 f v = star (f v) := rfl

/-- The one-point family of the adjoint side of the Wightman inner product: the families
    `(f₀, …, f_{r-1})` and `(g₀, …, g_{s-1})` give `(conj f_{r-1}, …, conj f₀, g₀, …, g_{s-1})`. -/
def starRevAppend {r s : ℕ} (f : Fin r → SchwartzMap Spacetime4 ℂ)
    (g : Fin s → SchwartzMap Spacetime4 ℂ) : Fin (r + s) → SchwartzMap Spacetime4 ℂ :=
  Fin.append (fun k : Fin r ↦ schwartzConj4 (f (Fin.rev k))) g

lemma starRevAppend_bdd {r s : ℕ} {R : ℝ} {f : Fin r → SchwartzMap Spacetime4 ℂ}
    {g : Fin s → SchwartzMap Spacetime4 ℂ}
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ∀ k : Fin (r + s), ∀ v : Spacetime4, starRevAppend f g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2 := by
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · intro v hv
    rw [starRevAppend, Fin.append_left] at hv
    refine hf (Fin.rev i) v fun h0 ↦ hv ?_
    rw [schwartzConj4_apply, h0, star_zero]
  · intro v hv
    rw [starRevAppend, Fin.append_right] at hv
    exact hg j v hv

/-! ### Integrals of product test functions and of reflected pairs -/

lemma integral_prodOne (R : ℝ) (hR : 0 < R) (f : SchwartzMap Spacetime4 ℂ)
    (hb : ∀ _ : Fin 1, ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ∫ x : SpacetimeN 1, schwartzProdOfCpt 1 R (fun _ ↦ f) hR hb x = ∫ v : Spacetime4, f v := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin 1) (E := fun _ ↦ Spacetime4)
    (𝕜 := ℂ) (fun _ : Fin 1 ↦ (f : Spacetime4 → ℂ))
  simp only [Fin.prod_univ_one] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [schwartzProdOfCpt_apply]
  exact Fin.prod_univ_one _

lemma integral_pair (g₀ g₁ : Spacetime4 → ℂ) :
    ∫ x : SpacetimeN 2, g₀ (x 0) * g₁ (x 1) = (∫ v, g₀ v) * ∫ v, g₁ v := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin 2) (E := fun _ ↦ Spacetime4)
    (𝕜 := ℂ) (fun i : Fin 2 ↦ if i = 0 then g₀ else g₁)
  simp only [Fin.prod_univ_two] at h
  simpa using h

lemma measurePreserving_timeRefl :
    MeasurePreserving (timeReflEquiv4 : Spacetime4 → Spacetime4) volume volume := by
  have h : MeasurePreserving
      (fun (v : Fin 4 → ℝ) (μ : Fin 4) ↦ (if μ = 0 then (fun t : ℝ ↦ -t) else id) (v μ))
      volume volume :=
    volume_preserving_pi (fun μ ↦ by
      split_ifs with hμ
      · exact Measure.measurePreserving_neg volume
      · exact MeasurePreserving.id volume)
  have heq : (timeReflEquiv4 : Spacetime4 → Spacetime4) =
      fun (v : Fin 4 → ℝ) (μ : Fin 4) ↦ (if μ = 0 then (fun t : ℝ ↦ -t) else id) (v μ) := by
    funext v μ
    show (if μ = 0 then -v 0 else v μ) = _
    by_cases hμ : μ = 0
    · subst hμ
      simp
    · simp [hμ]
  rw [heq]
  exact h

lemma integral_timeRefl (g : Spacetime4 → ℂ) :
    ∫ v : Spacetime4, g (timeReflEquiv4 v) = ∫ v : Spacetime4, g v :=
  MeasurePreserving.integral_comp' (f := timeReflEquiv4.toHomeomorph.toMeasurableEquiv)
    measurePreserving_timeRefl g

lemma reflPair_apply (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) (x : SpacetimeN 2) :
    (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 x =
      (starRingEnd ℂ) (f (timeReflEquiv4 (x 0))) * f (x 1) := by
  have h : (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 x =
      ∏ k : Fin 2, ((![SchwartzMap.postcompCLM (𝕜 := ℝ)
        (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ timeReflEquiv4 f), f] :
          Fin 2 → SchwartzMap Spacetime4 ℂ) k) (x k) := rfl
  rw [h, Fin.prod_univ_two]
  rfl

/-- The integral of a reflected pair is the squared modulus of the integral. -/
lemma integral_reflPair (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    ∫ x : SpacetimeN 2, (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 x =
      (starRingEnd ℂ) (∫ v : Spacetime4, f v) * ∫ v : Spacetime4, f v := by
  have h1 : ∫ x : SpacetimeN 2, (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1 x =
      ∫ x : SpacetimeN 2, (starRingEnd ℂ) (f (timeReflEquiv4 (x 0))) * f (x 1) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      reflPair_apply R hR t₀ ht₀ f hf_bdd hf_pos x)
  rw [h1, integral_pair (fun v ↦ (starRingEnd ℂ) (f (timeReflEquiv4 v))) (fun v ↦ f v)]
  congr 1
  rw [integral_timeRefl (fun v ↦ (starRingEnd ℂ) (f v)), integral_conj]

/-! ### Locality of the lattice field -/

/-- The site `y` of the torus lies within `r` lattice steps of the site `x`, in every
    direction. -/
def SiteNear4D (N : Fin 4 → ℕ) (r : ℕ)
    (x y : Aperanton.LatticeGaugeModel4D.Site4D N) : Prop :=
  ∃ k : Fin 4 → ℤ, (∀ μ : Fin 4, |k μ| ≤ (r : ℤ)) ∧
    ∀ μ : Fin 4, y μ = x μ + ((k μ : ℤ) : ZMod (N μ))

/-- The site at `2 r + 1` lattice steps from `x` along the axis `0`. -/
def farSite4D (N : Fin 4 → ℕ) (r : ℕ) (x : Aperanton.LatticeGaugeModel4D.Site4D N) :
    Aperanton.LatticeGaugeModel4D.Site4D N :=
  fun μ ↦ x μ + (((if μ = 0 then 2 * (r : ℤ) + 1 else 0 : ℤ)) : ZMod (N μ))

/-- Bundled separable complete complex Hilbert space. -/
structure SeparableComplexHilbert where
  carrier : Type
  [instNormed : NormedAddCommGroup carrier]
  [instInner : InnerProductSpace ℂ carrier]
  [instComplete : CompleteSpace carrier]
  [instSeparable : TopologicalSpace.SeparableSpace carrier]

attribute [instance] SeparableComplexHilbert.instNormed
  SeparableComplexHilbert.instInner
  SeparableComplexHilbert.instComplete
  SeparableComplexHilbert.instSeparable

instance : CoeSort SeparableComplexHilbert Type :=
  ⟨SeparableComplexHilbert.carrier⟩

/-- **THE CORE OF THE SPECIFICATION (`GroundedYangMills4DCore G L`):** every field of
    `GroundedYangMills4D G L` except its three non-triviality fields (`hPos_variance`,
    `hExcited_nonempty`, `hUrsell4_ne_zero`).  The theory of the lattice field that is `1` at
    every site is a term of the core for every `(G, L)` (module `ClaySpecTrivialCore4D`); the
    three fields of the extension exclude it. -/
structure GroundedYangMills4DCore
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) where
  /-- Lattice torus side sequence `N_lat m > 0`. -/
  N_lat : ℕ → ℕ
  hN_pos : ∀ m : ℕ, 0 < N_lat m
  /-- UV lattice spacing sequence `a_lat m > 0` with `a_lat m → 0`. -/
  a_lat : ℕ → ℝ
  ha_pos : ∀ m : ℕ, 0 < a_lat m
  ha_tendsto_zero : Filter.Tendsto a_lat Filter.atTop (nhds 0)
  /-- Mandatory growing physical IR box side `(N_lat m : ℝ) * a_lat m → +∞`. -/
  hIR_tendsto_atTop : Filter.Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) Filter.atTop Filter.atTop
  /-- Weak-coupling Wilson inverse coupling schedule `β_lat m > 0` with `β_lat m → +∞`. -/
  β_lat : ℕ → ℝ
  hβ_pos : ∀ m : ℕ, 0 < β_lat m
  hβ_tendsto_atTop : Filter.Tendsto β_lat Filter.atTop Filter.atTop
  /-- Gauge-invariant, torus-translation-covariant local lattice site observable `φ_lat m`. -/
  φ_lat : ∀ m : ℕ,
    Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)) →
    (Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G) → ℝ
  hφ_gauge_inv : ∀ (m : ℕ)
    (x : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)))
    (g : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G)
    (U : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G),
    φ_lat m x (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) = φ_lat m x U
  hφ_shift_cov : ∀ (m : ℕ)
    (x v : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)))
    (U : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G),
    φ_lat m (x + v) (Aperanton.Peristrophe.shiftConfig v U) = φ_lat m x U
  /-- Locality and continuity of the lattice field (added 2026-11-15, page §6): `φ_lat m x` is a
      continuous function of the links whose base site lies within `r_loc m` lattice steps of
      `x`, and the radius shrinks to a point in the physical units. -/
  r_loc : ℕ → ℕ
  hr_loc_tendsto_zero :
    Filter.Tendsto (fun m : ℕ ↦ (r_loc m : ℝ) * a_lat m) Filter.atTop (nhds 0)
  hφ_local : ∀ (m : ℕ)
    (x : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m)))
    (U V : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)) → G),
    (∀ e : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (N_lat m)),
      SiteNear4D (Aperanton.Peristrophe.cube4 (N_lat m)) (r_loc m) x e.1 → U e = V e) →
    φ_lat m x U = φ_lat m x V
  hφ_cont : ∀ (m : ℕ)
    (x : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (N_lat m))),
    Continuous (φ_lat m x)
  /-- Continuum Euclidean off-diagonal Schwinger functionals `S_n : 𝓓_n →ₗ[ℂ] ℂ`. -/
  schwinger : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ
  /-- Genuine 4D Haar-Wilson lattice origin for EVERY order `n` and off-diagonal test `F`. -/
  hLattice_origin : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
    Filter.Tendsto
      (fun m : ℕ ↦
        haveI : NeZero (N_lat m) := ⟨(hN_pos m).ne'⟩
        Aperanton.Peristrophe.latticeSchwinger L.carrier.wilsonPlaq (β_lat m)
          (Aperanton.Peristrophe.cube4 (N_lat m)) (a_lat m) (φ_lat m) n F.1)
      Filter.atTop (nhds (schwinger n F))
  /-- Normalization `S_0(F) = F(0)`. -/
  hSchwinger_zero : ∀ F : OffDiagSchwartzSubmodule 0, schwinger 0 F = F.1 0
  /-- Osterwalder-Schrader `(E0')`/`(P_3)` off-diagonal Schwartz temperedness: a bound by the
      Schwartz norm of the order `q_OS * (n + 1)`, linear in the order `n` of the functional
      (corrected 2026-11-15: one seminorm fixed in `n` admits no term, page §5). -/
  C_OS : ℝ
  q_OS : ℕ
  hC_OS_pos : 0 < C_OS
  hSchwinger_tempered : ∀ (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n),
    IsOffDiagWithSep n δ R F.1 →
    ‖schwinger n F‖ ≤
      C_OS ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))) *
        (Finset.Iic (q_OS * (n + 1), q_OS * (n + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) F.1
  /-- Full Euclidean `E(4) = ℝ^4 ⋊ O(4)` and Bose permutation invariance on `𝓓_n`. -/
  hSchwinger_shift : ∀ (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
    schwinger n (offDiagShiftN n a F) = schwinger n F
  hSchwinger_o4 : ∀ (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n),
    schwinger n (offDiagO4N n R F) = schwinger n F
  hSchwinger_perm : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n),
    schwinger n (offDiagPermN n σ F) = schwinger n F
  /-- Two-point reflection positivity. -/
  hSchwinger_rp2 : ∀ (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
    0 ≤ (schwinger 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re
  /-- Separable complete complex relativistic Hilbert space `(H, Ω, U_poincare, U_tube)`. -/
  H : SeparableComplexHilbert
  Ω : H
  hΩ_norm : ‖Ω‖ = 1
  U_poincare : PoincareProper4D → (H →L[ℂ] H)
  hU_one : U_poincare 1 = ContinuousLinearMap.id ℂ H
  hU_mul : ∀ g₁ g₂ : PoincareProper4D,
    U_poincare (g₁ * g₂) = (U_poincare g₁).comp (U_poincare g₂)
  hU_vacuum : ∀ g : PoincareProper4D, U_poincare g Ω = Ω
  hU_unitary : ∀ (g : PoincareProper4D) (φ ψ : H),
    ⟪U_poincare g φ, U_poincare g ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ
  hU_trans_cont : ∀ ψ : H, Continuous (fun a : Spacetime4 ↦ U_poincare ⟨a, 1⟩ ψ)
  /-- Global Minkowski Wightman tempered distributions `W_n ∈ 𝓢'((ℝ^4)^n, ℂ)`. -/
  wightman : ∀ n : ℕ, TemperedDistribution (SpacetimeN n) ℂ
  hWightman_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, wightman 0 F = F 0
  hWightman_shift : ∀ (n : ℕ) (a : Spacetime4) (F : SchwartzMap (SpacetimeN n) ℂ),
    wightman n (schwartzShiftN n a F) = wightman n F
  hWightman_lorentz : ∀ (n : ℕ) (Λ : ProperOrthochronousLorentz4) (F : SchwartzMap (SpacetimeN n) ℂ),
    wightman n (schwartzLorentzN n Λ F) = wightman n F
  hWightman_locality : ∀ (n : ℕ) (i : Fin n) (hi : i.1 + 1 < n) (F : SchwartzMap (SpacetimeN n) ℂ),
    (∀ x : SpacetimeN n, F x ≠ 0 → minkowskiSq4 (x i - x ⟨i.1 + 1, hi⟩) < 0) →
    wightman n (schwartzPermN n (Equiv.swap i ⟨i.1 + 1, hi⟩) F) = wightman n F
  /-- Borchers / GNS state map reconstructing `H` from `wightman`: the CONTINUOUS map
      `wightmanState r F = ∫ F(x) φ(x₀) ⋯ φ(x_{r-1}) Ω dx`, the vacuum cyclic (the linear SPAN of
      the ranges dense), the covariance `U(a, Λ) φ(F) Ω = φ(F ∘ (a, Λ)⁻¹) Ω`, and the Wightman
      inner product at EVERY pair `(r, s)` on products of one-point functions of compact support
      (corrected 2026-11-15, page §5: the state map was linear only, the union of the ranges was
      asked to be dense, the covariance composed with `Λ`, and the inner product was tied at the
      pair `(1, 1)` only, with a conjugation on the state side). -/
  wightmanState : ∀ r : ℕ, SchwartzMap (SpacetimeN r) ℂ →L[ℂ] H
  hState_zero : ∀ F : SchwartzMap (SpacetimeN 0) ℂ, wightmanState 0 F = F 0 • Ω
  hState_dense : Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (wightmanState r)) : Set H)
  hState_poincare : ∀ (r : ℕ) (a : Spacetime4) (Λ : ProperOrthochronousLorentz4)
    (F : SchwartzMap (SpacetimeN r) ℂ),
    U_poincare ⟨a, Λ⟩ (wightmanState r F) =
      wightmanState r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))
  hState_vacuum_inner : ∀ (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ),
    ⟪Ω, wightmanState r F⟫_ℂ = wightman r F
  hState_inner : ∀ (r s : ℕ) (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2),
    ⟪wightmanState r (schwartzProdOfCpt r R f hR hf),
      wightmanState s (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
      wightman (r + s)
        (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg))
  /-- Single holomorphic forward-tube function `tubeFn m` bridging `schwinger (m + 1)` and `wightman (m + 1)`. -/
  tubeFn : ∀ m : ℕ, (Fin m → Fin 4 → ℂ) → ℂ
  hTube_holo : ∀ (m : ℕ) (j₀ : Fin m) (μ₀ : Fin 4) (ζ₀ : Fin m → Fin 4 → ℂ),
    (∀ j : Fin m, imVec4 (ζ₀ j) ∈ ForwardCone4D) →
    DifferentiableAt ℂ (fun z : ℂ ↦ tubeFn m (Function.update ζ₀ j₀ (Function.update (ζ₀ j₀) μ₀ z)))
      (ζ₀ j₀ μ₀)
  hTube_schwinger_bridge : ∀ (m : ℕ) (F : OffDiagSchwartzSubmodule (m + 1)),
    (∀ x : SpacetimeN (m + 1), F.1 x ≠ 0 → ∀ j : Fin m, 0 < x j.succ 0 - x j.castSucc 0) →
    schwinger (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * tubeFn m (wickDiff m x)
  hTube_wightman_boundary : ∀ (m : ℕ) (η : Spacetime4), η ∈ ForwardCone4D →
    ∀ F : SchwartzMap (SpacetimeN (m + 1)) ℂ,
      Filter.Tendsto
        (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * tubeFn m (minkowskiTubeDiff m η ε x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (wightman (m + 1) F))
  /-- Strict physical mass gap `Δ > 0`, Streater-Wightman spectral support, & forward-tube contraction. -/
  Δ : ℝ
  hΔ_pos : 0 < Δ
  hFourier_spec_all : ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ),
    (∀ p ∈ VacuumOrMassShell4D Δ, minkowskiFourier f p = 0) →
    (∫ x : Spacetime4, f x * ⟪φ, U_poincare ⟨x, 1⟩ ψ⟫_ℂ) = 0
  hFourier_spec_perp : ∀ (φ ψ : H) (f : SchwartzMap Spacetime4 ℂ),
    ⟪Ω, ψ⟫_ℂ = 0 →
    (∀ p ∈ PositiveMassShell4D Δ, minkowskiFourier f p = 0) →
    (∫ x : Spacetime4, f x * ⟪φ, U_poincare ⟨x, 1⟩ ψ⟫_ℂ) = 0
  U_tube : Spacetime4 → Spacetime4 → (H →L[ℂ] H)
  hTube_real : ∀ x : Spacetime4, U_tube x 0 = U_poincare ⟨x, 1⟩
  hTube_semigroup : ∀ (x₁ y₁ x₂ y₂ : Spacetime4),
    y₁ ∈ ClosedForwardCone4D → y₂ ∈ ClosedForwardCone4D →
    U_tube (x₁ + x₂) (y₁ + y₂) = (U_tube x₁ y₁).comp (U_tube x₂ y₂)
  hTube_lorentz : ∀ (Λ : ProperOrthochronousLorentz4) (x y : Spacetime4),
    y ∈ ClosedForwardCone4D →
    (U_poincare ⟨0, Λ⟩).comp ((U_tube x y).comp (U_poincare ⟨0, Λ⁻¹⟩)) =
      U_tube (Matrix.mulVec Λ.mat x) (Matrix.mulVec Λ.mat y)
  hTube_massGap : ∀ (ψ : H) (x y : Spacetime4),
    ⟪Ω, ψ⟫_ℂ = 0 →
    y ∈ ClosedForwardCone4D →
    ‖U_tube x y ψ‖ ≤ Real.exp (-Δ * properTime4D y) * ‖ψ‖

/-- **THE GROUNDED 4D CLAY MILLENNIUM YANG-MILLS SPECIFICATION (`GroundedYangMills4D G L`):**
    Parameterized solely by a compact connected simple Lie group `(G, L)` with zero free mass-gap
    parameter, zero unproved cold-box hypothesis, and zero decoupled toy observable algebra. -/
structure GroundedYangMills4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    extends GroundedYangMills4DCore G L where
  /-- Strictly positive connected positive-time variance. -/
  hPos_variance : ∃ (R t₀ : ℝ) (hR : 0 < R) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
    0 < (schwinger 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
      ‖schwinger 1 ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
        ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
          (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩‖ ^ 2
  /-- A state orthogonal to the vacuum: the mass `m` of the source is finite. -/
  hExcited_nonempty : ∃ ψ : H, ⟪Ω, ψ⟫_ℂ = 0 ∧ ψ ≠ 0
  /-- Non-Gaussian interacting 4D theory: nonzero shift-invariant 4-point Ursell cumulant. -/
  hUrsell4_ne_zero : ∃ T : SeparatedTestQuadruple4D, ursellCumulant4 schwinger T ≠ 0

/-! ## Section 6. Six Kernel Negative-Control Refutation Theorems -/

/-- **NEGATIVE CONTROL 1 (`fixedPhysicalTorus_not_grounded`):**
    No `GroundedYangMills4D` can use tori of fixed physical side `(N_lat m : ℝ) * a_lat m = M * a_UV`
    (`Peristrophe.rungSchwinger` at `N_lat m = rungN M m, a_lat m = a_UV / 13^m`). -/
theorem fixedPhysicalTorus_not_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (M : ℕ) (a_UV : ℝ) :
    ¬ ∃ Q : GroundedYangMills4D G L,
      ∀ m : ℕ, (Q.N_lat m : ℝ) * Q.a_lat m = (M : ℝ) * a_UV := by
  rintro ⟨Q, hconst⟩
  have hlim := Q.hIR_tendsto_atTop
  have heq : (fun m : ℕ ↦ (Q.N_lat m : ℝ) * Q.a_lat m) = fun _ : ℕ ↦ (M : ℝ) * a_UV :=
    funext hconst
  rw [heq] at hlim
  obtain ⟨m, hm⟩ := (Filter.eventually_atTop.mp
    (hlim.eventually_ge_atTop ((M : ℝ) * a_UV + 1)))
  have h := hm m le_rfl
  linarith

/-- **NEGATIVE CONTROL 2 (`spinWitness_not_grounded`):**
    The decoupled 1D spin chain `SpinTelegraphWitness.spinWitness` (which sets `schwinger 2 = 0`
    by `spinWitness_facts`) cannot agree on `OffDiagSchwartzSubmodule 2` with any `GroundedYangMills4D`. -/
theorem spinWitness_not_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (M_UV : ℕ) (hM : 0 < M_UV) (a_UV : ℝ) (ha : 0 < a_UV) (β : ℕ → ℝ)
    (hbar : ∀ m : ℕ,
      Aperanton.LatticeGaugeModel4D.swapDefect4D G L.carrier.wilsonPlaq (β m)
        (Aperanton.rungN (2 * M_UV) m) = 1 / 80) :
    ¬ ∃ Q : GroundedYangMills4D G L,
      ∀ F : OffDiagSchwartzSubmodule 2,
        Q.schwinger 2 F =
          (Aperanton.SpinTelegraphWitness.spinWitness G L.carrier M_UV hM a_UV ha β hbar).schwinger 2 F.1 := by
  rintro ⟨Q, hagree⟩
  obtain ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hvar⟩ := Q.hPos_variance
  let F₂ := reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos
  have hzero :
      (Aperanton.SpinTelegraphWitness.spinWitness G L.carrier M_UV hM a_UV ha β hbar).schwinger 2 F₂.1 = 0 := by
    have hfacts := (Aperanton.SpinTelegraphWitness.spinWitness_facts G L.carrier M_UV hM a_UV ha β hbar).2.2.1 1
    rw [hfacts]
    rfl
  have hQ0 : Q.schwinger 2 F₂ = 0 := by rw [hagree F₂, hzero]
  rw [hQ0, Complex.zero_re] at hvar
  nlinarith [sq_nonneg ‖Q.schwinger 1 ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
    ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩‖]

/-- **NEGATIVE CONTROL 3 (`taxicabTwoPoint_not_o4_grounded`):**
    The hypercubic coordinate-permutation-invariant taxicab two-point functional
    `F ↦ ∫ F(x, y) exp(-‖x - y‖_1) dx dy` is NOT invariant under `O(4)` on `OffDiagSchwartzSubmodule 2`,
    so no `GroundedYangMills4D` can realize it as `schwinger 2`. -/
def taxicabTwoPoint (F : OffDiagSchwartzSubmodule 2) : ℂ :=
  ∫ x : SpacetimeN 2,
    F.1 x * ((Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1)) : ℝ) : ℂ)

theorem taxicabTwoPoint_not_o4_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) :
    ¬ ∃ Q : GroundedYangMills4D G L,
      ∀ F : OffDiagSchwartzSubmodule 2, Q.schwinger 2 F = taxicabTwoPoint F := by
  rintro ⟨Q, htax⟩
  let θ₀ : ℝ := Real.arccos (3 / 5)
  have hc : Real.cos θ₀ = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : Real.sin θ₀ = 4 / 5 := by
    dsimp [θ₀]
    rw [Real.sin_arccos]
    have e : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [e, Real.sqrt_sq (by norm_num)]
  let R₃₅ : Matrix.orthogonalGroup (Fin 4) ℝ :=
    ⟨Aperanton.Peristrophe.rot01 θ₀, Aperanton.Peristrophe.rot01_mem θ₀⟩
  let p : Spacetime4 := ![5, 0, 0, 0]
  let q : Spacetime4 := ![0, 0, 0, 0]
  have hr : (0 : ℝ) < 1 / 10 := by norm_num
  let fp := cubeBump4D (1 / 10) hr p
  let fq := cubeBump4D (1 / 10) hr q
  have hR : (0 : ℝ) < 6 := by norm_num
  have hpair_bdd : ∀ k : Fin 2, ∀ v : Spacetime4, (![fp, fq] k) v ≠ 0 → euclidNormSq4 v ≤ 6 ^ 2 := by
    intro k v hv
    fin_cases k
    · have hc0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
      have hc1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 1)
      have hc2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 2)
      have hc3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 3)
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2 hc3
      rw [euclidNormSq4_eq]
      nlinarith
    · have hc0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
      have hc1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 1)
      have hc2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 2)
      have hc3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 3)
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2 hc3
      rw [euclidNormSq4_eq]
      nlinarith
  have hpair_sep : ∀ i j : Fin 2, i ≠ j → ∀ u v : Spacetime4,
      (![fp, fq] i) u ≠ 0 → (![fp, fq] j) v ≠ 0 → (4 : ℝ) ^ 2 ≤ euclidNormSq4 (u - v) := by
    intro i j hij u v hu hv
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · have hu0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hu 0)
      have hv0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
      simp only [p, q, Matrix.cons_val_zero] at hu0 hv0
      rw [euclidNormSq4_eq]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    · have hv0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
      have hu0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hu 0)
      simp only [p, q, Matrix.cons_val_zero] at hu0 hv0
      rw [euclidNormSq4_eq]
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2), sq_nonneg (u 3 - v 3)]
    · exact (hij rfl).elim
  let F : OffDiagSchwartzSubmodule 2 :=
    ⟨schwartzProdOfCpt 2 6 ![fp, fq] hR hpair_bdd,
      ⟨4, 6, schwartzProdOfCpt_isOffDiagWithSep 2 ![fp, fq] (by norm_num) hR hpair_bdd hpair_sep⟩⟩
  have ho4 := Q.hSchwinger_o4 2 (star R₃₅) F
  rw [htax, htax] at ho4
  have hre_eq := congrArg Complex.re ho4
  -- Evaluate real parts and apply measure-preserving change of variables `y = o4EquivN 2 (star R₃₅) x`
  let w : SpacetimeN 2 → ℝ := fun x ↦ (fp (x 0)).re * (fq (x 1)).re
  have hF_eq : ∀ x : SpacetimeN 2, F.1 x = ((w x : ℝ) : ℂ) := by
    intro x
    change schwartzProdOfCpt 2 6 ![fp, fq] hR hpair_bdd x = (((fp (x 0)).re * (fq (x 1)).re : ℝ) : ℂ)
    rw [schwartzProdOfCpt_apply, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hp_eq : fp (x 0) = ((fp (x 0)).re : ℂ) :=
      Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 10) hr p (x 0))
    have hq_eq : fq (x 1) = ((fq (x 1)).re : ℂ) :=
      Complex.ext rfl (cubeBump4D_im_eq_zero (1 / 10) hr q (x 1))
    rw [hp_eq, hq_eq]
    push_cast
    rfl
  let K : SpacetimeN 2 → ℝ := fun x ↦ Real.exp (-Aperanton.OneRotationRadial.taxicab (x 0 - x 1))
  have hK_bdd : ∀ x : SpacetimeN 2, |K x| ≤ 1 := by
    intro x
    dsimp [K]
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ Aperanton.OneRotationRadial.taxicab (x 0 - x 1) :=
      Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hK_cont : Continuous K :=
    Real.continuous_exp.comp
      (Aperanton.OneRotationRadial.continuous_taxicab.comp
        ((continuous_apply 0).sub (continuous_apply 1))).neg
  have hw_int : Integrable w volume := by
    have h := Complex.reCLM.integrable_comp (F.1.integrable (μ := volume))
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [hF_eq]
  have hwK_int : Integrable (fun y : SpacetimeN 2 ↦ w y * K y) volume :=
    (hw_int.bdd_mul hK_cont.aestronglyMeasurable (Filter.Eventually.of_forall hK_bdd)).congr
      (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
  have hwKR_int : Integrable (fun y : SpacetimeN 2 ↦ w y * K (o4EquivN 2 R₃₅ y)) volume :=
    (hw_int.bdd_mul
      ((hK_cont.comp (o4EquivN 2 R₃₅).continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ hK_bdd _)).congr
      (Filter.Eventually.of_forall fun y ↦ mul_comm _ _)
  have hrhs_re : (taxicabTwoPoint F).re = ∫ y : SpacetimeN 2, w y * K y := by
    unfold taxicabTwoPoint
    have hfun : (fun x : SpacetimeN 2 ↦ F.1 x * ((K x : ℝ) : ℂ)) =
        fun x ↦ ((w x * K x : ℝ) : ℂ) := by
      funext x
      rw [hF_eq]
      push_cast
      rfl
    change (∫ x : SpacetimeN 2, F.1 x * ((K x : ℝ) : ℂ)).re = _
    rw [hfun]
    have h := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hwK_int)
    simpa using h.symm
  have hlhs_re : (taxicabTwoPoint (offDiagO4N 2 (star R₃₅) F)).re =
      ∫ y : SpacetimeN 2, w y * K (o4EquivN 2 R₃₅ y) := by
    unfold taxicabTwoPoint offDiagO4N
    have hmp := Aperanton.Peristrophe.measurePreserving_o4EquivN 2 (star R₃₅)
    have hchg := MeasurePreserving.integral_comp'
      (f := (o4EquivN 2 (star R₃₅)).toHomeomorph.toMeasurableEquiv)
      hmp (fun x : SpacetimeN 2 ↦ ((w x * K (o4EquivN 2 R₃₅ x) : ℝ) : ℂ))
    have hpoint : ∀ x : SpacetimeN 2,
        schwartzO4N 2 (star R₃₅) F.1 x * ((K x : ℝ) : ℂ) =
          ((w (o4EquivN 2 (star R₃₅) x) * K (o4EquivN 2 R₃₅ (o4EquivN 2 (star R₃₅) x)) : ℝ) : ℂ) := by
      intro x
      rw [Aperanton.Peristrophe.o4EquivN_star_cancel]
      change F.1 (o4EquivN 2 (star R₃₅) x) * ((K x : ℝ) : ℂ) = _
      rw [hF_eq]
      push_cast
      rfl
    change (∫ x : SpacetimeN 2, schwartzO4N 2 (star R₃₅) F.1 x * ((K x : ℝ) : ℂ)).re = _
    have hint_eq : (∫ x : SpacetimeN 2, schwartzO4N 2 (star R₃₅) F.1 x * ((K x : ℝ) : ℂ)) =
        ∫ y : SpacetimeN 2, ((w y * K (o4EquivN 2 R₃₅ y) : ℝ) : ℂ) := by
      rw [← hchg]
      exact integral_congr_ae (Filter.Eventually.of_forall hpoint)
    rw [hint_eq]
    have h := Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hwKR_int)
    simpa using h.symm
  rw [hlhs_re, hrhs_re] at hre_eq
  -- Pointwise bounds on `supp w`: `K (o4EquivN 2 R₃₅ y) ≤ exp(-32/5)` while `exp(-29/5) ≤ K y`
  have hw_nonneg : ∀ y : SpacetimeN 2, 0 ≤ w y := fun y ↦
    mul_nonneg (cubeBump4D_re_nonneg (1 / 10) hr p (y 0))
      (cubeBump4D_re_nonneg (1 / 10) hr q (y 1))
  have hw_pos : 0 < ∫ y : SpacetimeN 2, w y := by
    refine MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (x := ![p, q])
      ((Complex.continuous_re.comp fp.continuous).comp (continuous_apply 0) |>.mul
        ((Complex.continuous_re.comp fq.continuous).comp (continuous_apply 1)))
      hw_int hw_nonneg ?_
    exact (mul_pos (cubeBump4D_re_center_pos (1 / 10) hr p)
      (cubeBump4D_re_center_pos (1 / 10) hr q)).ne'
  have hupper : ∀ y : SpacetimeN 2,
      w y * K (o4EquivN 2 R₃₅ y) ≤ Real.exp (-32 / 5) * w y := by
    intro y
    by_cases hwy : w y = 0
    · rw [hwy, zero_mul, mul_zero]
    · have hfp : fp (y 0) ≠ 0 := fun h0 ↦ hwy (by simp [w, h0])
      have hfq : fq (y 1) ≠ 0 := fun h0 ↦ hwy (by simp [w, h0])
      have hp0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 0)
      have hp1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 1)
      have hq0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 0)
      have hq1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 1)
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one] at hp0 hp1 hq0 hq1
      let d := o4EquivN 2 R₃₅ y 0 - o4EquivN 2 R₃₅ y 1
      have hd0 : d 0 = 3 / 5 * (y 0 0 - y 1 0) - 4 / 5 * (y 0 1 - y 1 1) := by
        change (o4Equiv4 R₃₅ (y 0) 0 - o4Equiv4 R₃₅ (y 1) 0) = _
        simp [o4Equiv4, R₃₅, Aperanton.Peristrophe.rot01, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, hc, hs]
        ring
      have hd1 : d 1 = 4 / 5 * (y 0 0 - y 1 0) + 3 / 5 * (y 0 1 - y 1 1) := by
        change (o4Equiv4 R₃₅ (y 0) 1 - o4Equiv4 R₃₅ (y 1) 1) = _
        simp [o4Equiv4, R₃₅, Aperanton.Peristrophe.rot01, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four, hc, hs]
        ring
      have htax_ge : 32 / 5 ≤ Aperanton.OneRotationRadial.taxicab d := by
        unfold Aperanton.OneRotationRadial.taxicab
        rw [Fin.sum_univ_four]
        have hab0 : 68 / 25 ≤ |d 0| := by rw [abs_of_pos (by linarith)]; linarith
        have hab1 : 93 / 25 ≤ |d 1| := by rw [abs_of_pos (by linarith)]; linarith
        linarith [abs_nonneg (d 2), abs_nonneg (d 3)]
      have hexp_le : K (o4EquivN 2 R₃₅ y) ≤ Real.exp (-32 / 5) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [mul_comm (Real.exp (-32 / 5))]
      exact mul_le_mul_of_nonneg_left hexp_le (hw_nonneg y)
  have hlower : ∀ y : SpacetimeN 2,
      Real.exp (-29 / 5) * w y ≤ w y * K y := by
    intro y
    by_cases hwy : w y = 0
    · rw [hwy, zero_mul, mul_zero]
    · have hfp : fp (y 0) ≠ 0 := fun h0 ↦ hwy (by simp [w, h0])
      have hfq : fq (y 1) ≠ 0 := fun h0 ↦ hwy (by simp [w, h0])
      have hp0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 0)
      have hp1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 1)
      have hp2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 2)
      have hp3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfp 3)
      have hq0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 0)
      have hq1 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 1)
      have hq2 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 2)
      have hq3 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hfq 3)
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3
      have htax_le : Aperanton.OneRotationRadial.taxicab (y 0 - y 1) ≤ 29 / 5 := by
        unfold Aperanton.OneRotationRadial.taxicab
        rw [Fin.sum_univ_four]
        simp only [Pi.sub_apply]
        have b0 : |y 0 0 - y 1 0| ≤ 26 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
        have b1 : |y 0 1 - y 1 1| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
        have b2 : |y 0 2 - y 1 2| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
        have b3 : |y 0 3 - y 1 3| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hexp_ge : Real.exp (-29 / 5) ≤ K y :=
        Real.exp_le_exp.mpr (by linarith)
      rw [mul_comm (w y)]
      exact mul_le_mul_of_nonneg_right hexp_ge (hw_nonneg y)
  have hint_up : ∫ y : SpacetimeN 2, w y * K (o4EquivN 2 R₃₅ y) ≤
      Real.exp (-32 / 5) * ∫ y : SpacetimeN 2, w y := by
    rw [← integral_const_mul]
    exact integral_mono hwKR_int (hw_int.const_mul _) hupper
  have hint_lo : Real.exp (-29 / 5) * ∫ y : SpacetimeN 2, w y ≤
      ∫ y : SpacetimeN 2, w y * K y := by
    rw [← integral_const_mul]
    exact integral_mono (hw_int.const_mul _) hwK_int hlower
  have hexp_lt : Real.exp (-32 / 5) < Real.exp (-29 / 5) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have hstrict : Real.exp (-32 / 5) * ∫ y : SpacetimeN 2, w y <
      Real.exp (-29 / 5) * ∫ y : SpacetimeN 2, w y :=
    mul_lt_mul_of_pos_right hexp_lt hw_pos
  linarith

/-- **NEGATIVE CONTROL 4 (`wickGaussian_not_grounded`):**
    Any off-diagonal Schwinger family obeying Wick's theorem (even with nonzero 1-point mean `m(f)`
    and arbitrary massive 2-point covariance `C(f, g)`) cannot inhabit `GroundedYangMills4D`. -/
def SatisfiesWickFactorization
    (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (mean1 : SchwartzMap Spacetime4 ℂ → ℂ)
    (cov2 : SchwartzMap Spacetime4 ℂ → SchwartzMap Spacetime4 ℂ → ℂ) : Prop :=
  ∀ T : SeparatedTestQuadruple4D,
    let m0 := mean1 (T.f 0)
    let m1 := mean1 (T.f 1)
    let m2 := mean1 (T.f 2)
    let m3 := mean1 (T.f 3)
    let c01 := cov2 (T.f 0) (T.f 1)
    let c02 := cov2 (T.f 0) (T.f 2)
    let c03 := cov2 (T.f 0) (T.f 3)
    let c12 := cov2 (T.f 1) (T.f 2)
    let c13 := cov2 (T.f 1) (T.f 3)
    let c23 := cov2 (T.f 2) (T.f 3)
    S 1 (T.subProd (emb1 0)) = m0 ∧
    S 1 (T.subProd (emb1 1)) = m1 ∧
    S 1 (T.subProd (emb1 2)) = m2 ∧
    S 1 (T.subProd (emb1 3)) = m3 ∧
    S 2 (T.subProd (emb2 0 1 (by decide))) = m0 * m1 + c01 ∧
    S 2 (T.subProd (emb2 0 2 (by decide))) = m0 * m2 + c02 ∧
    S 2 (T.subProd (emb2 0 3 (by decide))) = m0 * m3 + c03 ∧
    S 2 (T.subProd (emb2 1 2 (by decide))) = m1 * m2 + c12 ∧
    S 2 (T.subProd (emb2 1 3 (by decide))) = m1 * m3 + c13 ∧
    S 2 (T.subProd (emb2 2 3 (by decide))) = m2 * m3 + c23 ∧
    S 3 (T.subProd (emb3 0 1 2 (by decide) (by decide) (by decide))) =
      m0 * m1 * m2 + m0 * c12 + m1 * c02 + m2 * c01 ∧
    S 3 (T.subProd (emb3 0 1 3 (by decide) (by decide) (by decide))) =
      m0 * m1 * m3 + m0 * c13 + m1 * c03 + m3 * c01 ∧
    S 3 (T.subProd (emb3 0 2 3 (by decide) (by decide) (by decide))) =
      m0 * m2 * m3 + m0 * c23 + m2 * c03 + m3 * c02 ∧
    S 3 (T.subProd (emb3 1 2 3 (by decide) (by decide) (by decide))) =
      m1 * m2 * m3 + m1 * c23 + m2 * c13 + m3 * c12 ∧
    S 4 (T.subProd (Function.Embedding.refl (Fin 4))) =
      m0 * m1 * m2 * m3
      + (m0 * m1 * c23 + m0 * m2 * c13 + m0 * m3 * c12 +
         m1 * m2 * c03 + m1 * m3 * c02 + m2 * m3 * c01)
      + (c01 * c23 + c02 * c13 + c03 * c12)

theorem ursellCumulant4_eq_zero_of_wick
    {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    {mean1 : SchwartzMap Spacetime4 ℂ → ℂ}
    {cov2 : SchwartzMap Spacetime4 ℂ → SchwartzMap Spacetime4 ℂ → ℂ}
    (hWick : SatisfiesWickFactorization S mean1 cov2)
    (T : SeparatedTestQuadruple4D) :
    ursellCumulant4 S T = 0 := by
  obtain ⟨e0, e1, e2, e3, e01, e02, e03, e12, e13, e23, e012, e013, e023, e123, e0123⟩ := hWick T
  unfold ursellCumulant4
  rw [e0, e1, e2, e3, e01, e02, e03, e12, e13, e23, e012, e013, e023, e123, e0123]
  exact ursellPoly4_wick_eq_zero _ _ _ _ _ _ _ _ _ _

theorem wickGaussian_not_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (mean1 : SchwartzMap Spacetime4 ℂ → ℂ)
    (cov2 : SchwartzMap Spacetime4 ℂ → SchwartzMap Spacetime4 ℂ → ℂ) :
    ¬ ∃ Q : GroundedYangMills4D G L, SatisfiesWickFactorization Q.schwinger mean1 cov2 := by
  rintro ⟨Q, hWick⟩
  obtain ⟨T, hne⟩ := Q.hUrsell4_ne_zero
  exact hne (ursellCumulant4_eq_zero_of_wick hWick T)

/-- **NEGATIVE CONTROL 5 (`masslessExcited_not_grounded`):**
    No `GroundedYangMills4D` can possess a nonzero orthogonal excited state `ψ ∈ Ω^⊥` with
    unitary/unattenuated forward-tube norm `‖U_tube 0 y ψ‖ = ‖ψ‖` along positive imaginary time. -/
theorem masslessExcited_not_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) :
    ¬ ∃ (Q : GroundedYangMills4D G L) (ψ : Q.H),
      ⟪Q.Ω, ψ⟫_ℂ = 0 ∧ ψ ≠ 0 ∧ ‖Q.U_tube 0 ![1, 0, 0, 0] ψ‖ = ‖ψ‖ := by
  rintro ⟨Q, ψ, hperp, hne, hnorm_eq⟩
  let y₁ : Spacetime4 := ![1, 0, 0, 0]
  have hy₁ : y₁ ∈ ClosedForwardCone4D := by
    refine ⟨by simp [y₁], ?_⟩
    rw [minkowskiSq4]
    simp [y₁]
  have hgap := Q.hTube_massGap ψ 0 y₁ hperp hy₁
  rw [hnorm_eq] at hgap
  have hpt : properTime4D y₁ = 1 := by
    rw [properTime4D, minkowskiSq4]
    simp [y₁]
  rw [hpt, mul_one] at hgap
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hne
  have hexp_lt : Real.exp (-Q.Δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Q.hΔ_pos)
  have hstrict : Real.exp (-Q.Δ) * ‖ψ‖ < 1 * ‖ψ‖ :=
    mul_lt_mul_of_pos_right hexp_lt hψ_pos
  linarith

/-- **NEGATIVE CONTROL 6A (`su2Prod_not_grounded`):**
    The non-simple semisimple product group `SU(2) × SU(2)` cannot carry a grounded simple
    Yang-Mills package. -/
theorem su2Prod_not_grounded :
    IsEmpty
      (Σ L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup
          (Aperanton.LatticeGaugeModel4D.SU2Group × Aperanton.LatticeGaugeModel4D.SU2Group),
        GroundedYangMills4D
          (Aperanton.LatticeGaugeModel4D.SU2Group × Aperanton.LatticeGaugeModel4D.SU2Group) L) :=
  ⟨fun p ↦ Aperanton.ClayYangMillsDefs.su2Prod_not_compactConnectedSimpleLieGroup.false p.1⟩

/-- **NEGATIVE CONTROL 6B (`spacelikeAntisym_not_grounded`):**
    No `GroundedYangMills4D` can violate Einstein spacelike Bose symmetry on a test function
    supported strictly at spacelike separation `(x_0 - x_1)^2 < 0`. -/
theorem spacelikeAntisym_not_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (F : SchwartzMap (SpacetimeN 2) ℂ)
    (hsp : ∀ x : SpacetimeN 2, F x ≠ 0 → minkowskiSq4 (x 0 - x 1) < 0) :
    ¬ ∃ Q : GroundedYangMills4D G L,
      Q.wightman 2 (schwartzPermN 2 (Equiv.swap 0 1) F) ≠ Q.wightman 2 F := by
  rintro ⟨Q, hne⟩
  exact hne (Q.hWightman_locality 2 0 (by decide) F hsp)

/-- If `c_m I → S₁` and `c_m² (conj I · I) → S₂` along real `c_m`, then `Re S₂ ≤ ‖S₁‖²`: a
    two-point function that is the square of the one-point function has no variance. -/
lemma re_le_normSq_of_tendsto {c : ℕ → ℝ} {I S₁ S₂ : ℂ}
    (h1 : Filter.Tendsto (fun m : ℕ ↦ ((c m : ℝ) : ℂ) * I) Filter.atTop (nhds S₁))
    (h2 : Filter.Tendsto (fun m : ℕ ↦ ((c m : ℝ) : ℂ) ^ 2 * ((starRingEnd ℂ) I * I))
      Filter.atTop (nhds S₂)) :
    S₂.re ≤ ‖S₁‖ ^ 2 := by
  by_cases hI : I = 0
  · rw [hI] at h1 h2
    simp only [mul_zero] at h1 h2
    have e1 := tendsto_nhds_unique h1 tendsto_const_nhds
    have e2 := tendsto_nhds_unique h2 tendsto_const_nhds
    rw [e1, e2]
    simp
  · have hc : Filter.Tendsto (fun m : ℕ ↦ ((c m : ℝ) : ℂ)) Filter.atTop (nhds (S₁ / I)) := by
      refine (h1.div_const I).congr fun m ↦ ?_
      exact mul_div_cancel_right₀ _ hI
    have h2' := (hc.pow 2).mul_const ((starRingEnd ℂ) I * I)
    have e2 := tendsto_nhds_unique h2 h2'
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z = S₁ / I := ⟨_, rfl⟩
    have e1 : S₁ = z * I := by rw [hz, div_mul_cancel₀ _ hI]
    rw [← hz] at e2
    rw [e1, e2, ← Complex.normSq_eq_conj_mul_self, Complex.re_mul_ofReal, norm_mul, mul_pow,
      Complex.sq_norm, Complex.sq_norm]
    have hre : (z ^ 2).re = z.re * z.re - z.im * z.im := by
      rw [sq, Complex.mul_re]
    rw [hre, Complex.normSq_apply z]
    nlinarith [mul_nonneg (mul_self_nonneg z.im) (Complex.normSq_nonneg I)]

/-- On a torus whose side along the axis `0` exceeds `4 r + 1`, the neighbourhoods of the radius
    `r` of a site and of the site at `2 r + 1` steps from it along the axis `0` are disjoint. -/
lemma siteNear4D_disjoint {N : Fin 4 → ℕ} {r : ℕ} (hN : 4 * r + 1 < N 0)
    (x z : Aperanton.LatticeGaugeModel4D.Site4D N) (hx : SiteNear4D N r x z) :
    ¬ SiteNear4D N r (farSite4D N r x) z := by
  rintro ⟨k', hk', hz'⟩
  obtain ⟨k, hk, hz⟩ := hx
  have h0 : x 0 + ((k 0 : ℤ) : ZMod (N 0)) =
      x 0 + ((2 * (r : ℤ) + 1 : ℤ) : ZMod (N 0)) + ((k' 0 : ℤ) : ZMod (N 0)) := by
    have h1 := hz 0
    have h2 := hz' 0
    rw [h1] at h2
    simpa [farSite4D] using h2
  have hcast : ((k 0 : ℤ) : ZMod (N 0)) = ((2 * (r : ℤ) + 1 + k' 0 : ℤ) : ZMod (N 0)) := by
    push_cast at h0 ⊢
    linear_combination h0
  have hdvd : (N 0 : ℤ) ∣ (2 * (r : ℤ) + 1 + k' 0) - k 0 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  have hk0 := abs_le.mp (hk 0)
  have hk0' := abs_le.mp (hk' 0)
  have hpos : (0 : ℤ) < (2 * (r : ℤ) + 1 + k' 0) - k 0 := by linarith [hk0.2, hk0'.1]
  have hle := Int.le_of_dvd hpos hdvd
  have hN' : (4 * (r : ℤ) + 1 : ℤ) < (N 0 : ℤ) := by exact_mod_cast hN
  linarith [hk0.1, hk0'.2]

/-- A field on a torus whose side along the axis `0` exceeds `4 r + 1`, that reads the links
    within `r` steps and is the same at every site, does not depend on the configuration. -/
lemma local_siteIndependent_const {G : Type*} {N : Fin 4 → ℕ} {r : ℕ} (hN : 4 * r + 1 < N 0)
    (φ : Aperanton.LatticeGaugeModel4D.Site4D N →
      (Aperanton.LatticeGaugeModel4D.Link4D N → G) → ℝ)
    (hloc : ∀ (x : Aperanton.LatticeGaugeModel4D.Site4D N)
      (U V : Aperanton.LatticeGaugeModel4D.Link4D N → G),
      (∀ e : Aperanton.LatticeGaugeModel4D.Link4D N, SiteNear4D N r x e.1 → U e = V e) →
      φ x U = φ x V)
    (hind : ∀ (x y : Aperanton.LatticeGaugeModel4D.Site4D N)
      (U : Aperanton.LatticeGaugeModel4D.Link4D N → G), φ x U = φ y U)
    (x : Aperanton.LatticeGaugeModel4D.Site4D N)
    (U V : Aperanton.LatticeGaugeModel4D.Link4D N → G) : φ x U = φ x V := by
  classical
  let W : Aperanton.LatticeGaugeModel4D.Link4D N → G :=
    fun e ↦ if SiteNear4D N r x e.1 then U e else V e
  have h1 : φ x U = φ x W := hloc x U W fun e he ↦ by simp [W, he]
  have h2 : φ x W = φ (farSite4D N r x) W := hind x _ W
  have h3 : φ (farSite4D N r x) W = φ (farSite4D N r x) V :=
    hloc (farSite4D N r x) W V fun e he ↦ by
      have hne : ¬ SiteNear4D N r x e.1 := fun hx ↦ siteNear4D_disjoint hN x e.1 hx he
      simp [W, hne]
  have h4 : φ (farSite4D N r x) V = φ x V := (hind x _ V).symm
  rw [h1, h2, h3, h4]

/-- The lattice Schwinger distribution of a field that takes one value `c` is `c^n ∫ F`: lane
    B3's `RungSchwingerLimit.latticeSchwinger_const`, for a field given with the proof that it takes
    one value. -/
lemma latticeSchwinger_eq_of_const {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Aperanton.LatticeGaugeModel4D.Site4D N →
      (Aperanton.LatticeGaugeModel4D.Link4D N → G) → ℝ)
    (c : ℝ) (hφ : ∀ x U, φ x U = c) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    Aperanton.Peristrophe.latticeSchwinger s β N a φ n F =
      (c : ℂ) ^ n * ∫ x : SpacetimeN n, F x := by
  have hfun : φ = fun _ _ ↦ c := funext fun x ↦ funext fun U ↦ hφ x U
  rw [hfun, Aperanton.RungSchwingerLimit.latticeSchwinger_const hs]
  push_cast
  ring

/-- **NEGATIVE CONTROL 8 (`siteIndependent_not_grounded`):**
    No `GroundedYangMills4D` has a lattice field that is the same at every site: by the
    locality `hφ_local` such a field does not depend on the configuration once the torus is
    wide, its lattice Schwinger functions are `c_m^n ∫ F`, and their limits have no variance. -/
theorem siteIndependent_not_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) :
    ¬ ∃ Q : GroundedYangMills4D G L,
      ∀ (m : ℕ)
        (x y : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (Q.N_lat m)))
        (U : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (Q.N_lat m)) → G),
        Q.φ_lat m x U = Q.φ_lat m y U := by
  rintro ⟨Q, hind⟩
  -- eventually the torus is wide
  have hwide : ∀ᶠ m in Filter.atTop, 4 * Q.r_loc m + 1 < Q.N_lat m := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ (Q.N_lat m : ℝ) * Q.a_lat m +
        (-(4 * ((Q.r_loc m : ℝ) * Q.a_lat m)) - Q.a_lat m)) Filter.atTop Filter.atTop :=
      Q.hIR_tendsto_atTop.atTop_add
        (((Q.hr_loc_tendsto_zero.const_mul 4).neg).sub Q.ha_tendsto_zero)
    filter_upwards [h1.eventually_gt_atTop 0] with m hm
    by_contra hle
    rw [not_lt] at hle
    have hle' : (Q.N_lat m : ℝ) ≤ 4 * (Q.r_loc m : ℝ) + 1 := by exact_mod_cast hle
    have ha := Q.ha_pos m
    nlinarith
  -- eventually the field takes one value
  have hconst : ∀ᶠ m in Filter.atTop, ∀ x U,
      Q.φ_lat m x U = Q.φ_lat m 0 (fun _ ↦ 1) := by
    filter_upwards [hwide] with m hm
    intro x U
    have h1 := local_siteIndependent_const
      (N := Aperanton.Peristrophe.cube4 (Q.N_lat m)) (r := Q.r_loc m) hm (Q.φ_lat m)
      (Q.hφ_local m) (hind m) x U (fun _ ↦ 1)
    rw [h1]
    exact hind m x 0 _
  -- the limits of the lattice Schwinger functions
  have hlim : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Filter.Tendsto (fun m : ℕ ↦ ((Q.φ_lat m 0 (fun _ ↦ 1) : ℝ) : ℂ) ^ n *
        ∫ x : SpacetimeN n, F.1 x) Filter.atTop (nhds (Q.schwinger n F)) := by
    intro n F
    refine (Q.hLattice_origin n F).congr' ?_
    filter_upwards [hconst] with m hm
    have : NeZero (Q.N_lat m) := ⟨(Q.hN_pos m).ne'⟩
    exact latticeSchwinger_eq_of_const L.carrier.wilsonPlaq L.carrier.continuous_wilsonPlaq
      (Q.β_lat m) (Aperanton.Peristrophe.cube4 (Q.N_lat m)) (Q.a_lat m) (Q.φ_lat m)
      (Q.φ_lat m 0 (fun _ ↦ 1)) hm n F.1
  obtain ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpos⟩ := Q.hPos_variance
  have h1 := hlim 1 ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
    ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩
  have h2 := hlim 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)
  rw [integral_reflPair] at h2
  simp only [integral_prodOne, pow_one] at h1
  have hle := re_le_normSq_of_tendsto h1 h2
  linarith

/-- **NEGATIVE CONTROL 9 (`barePlaquette_not_grounded`):**
    No `GroundedYangMills4D` has the unrenormalized plaquette field `Peristrophe.plaqSiteField`
    as its lattice field at every `m`: since `β_lat m → ∞`, its lattice Schwinger distributions
    converge to Lebesgue measure (`Peristrophe.tendsto_latticeSchwinger_plaq`), and the limit
    has no variance.  A grounded lattice field has to change with `m`. -/
theorem barePlaquette_not_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) :
    ¬ ∃ Q : GroundedYangMills4D G L,
      ∀ (m : ℕ)
        (x : Aperanton.LatticeGaugeModel4D.Site4D (Aperanton.Peristrophe.cube4 (Q.N_lat m)))
        (U : Aperanton.LatticeGaugeModel4D.Link4D (Aperanton.Peristrophe.cube4 (Q.N_lat m)) → G),
        Q.φ_lat m x U = Aperanton.Peristrophe.plaqSiteField L.carrier.wilsonPlaq x U := by
  rintro ⟨Q, hbare⟩
  have hNZ : ∀ (m : ℕ) (μ : Fin 4), NeZero (Aperanton.Peristrophe.cube4 (Q.N_lat m) μ) :=
    fun m μ ↦ ⟨(Q.hN_pos m).ne'⟩
  have hS : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Q.schwinger n F = ∫ x : SpacetimeN n, F.1 x := by
    intro n F
    have hT := Aperanton.Peristrophe.tendsto_latticeSchwinger_plaq
      L.carrier.continuous_wilsonPlaq (Aperanton.Peristrophe.abs_wilsonPlaq_le L.carrier)
      (Aperanton.Peristrophe.wilsonPlaq_one_pos L.carrier) Q.hβ_tendsto_atTop
      (fun m ↦ Aperanton.Peristrophe.cube4 (Q.N_lat m)) Q.a_lat n
    have hTF := (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hT) F.1
    rw [Aperanton.Peristrophe.lebesgueTD_apply] at hTF
    refine tendsto_nhds_unique (Q.hLattice_origin n F) (hTF.congr fun m ↦ ?_)
    have hfun : Q.φ_lat m =
        fun x U ↦ Aperanton.Peristrophe.plaqSiteField L.carrier.wilsonPlaq x U :=
      funext fun x ↦ funext fun U ↦ hbare m x U
    rw [hfun]
  obtain ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpos⟩ := Q.hPos_variance
  rw [hS, hS, integral_reflPair] at hpos
  simp only [integral_prodOne] at hpos
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm] at hpos
  simp at hpos

end

end Aperanton.ClayMillenniumSpec4D
