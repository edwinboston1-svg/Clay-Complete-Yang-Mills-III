/-
  Aperanton/LatticeChainForm4D.lean -- THE FORMS OF A LATTICE FAMILY AS EXPECTATIONS: THE KERNEL
  AND THE FORM OF `latS` ARE THE WILSON EXPECTATION OF A POLYNOMIAL OF THE SMEARED FIELDS AFTER THE
  SITE REFLECTION TIMES A POLYNOMIAL OF THE SMEARED FIELDS; A TIME SHIFT OF A WHOLE NUMBER OF STEPS
  IS A SHIFT OF THE CONFIGURATION; THE VARIANCE OF THE FORM IS NOT NEGATIVE.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 56.2 (staked at dac5542f99, before any code and before any run).  The lattice half of
  (T), seventh module.  Seat iii-6f, 2026-11-18.

  For a continuous `s` invariant under conjugation and under the inverse, a torus `N`, a spacing
  `a > 0`, a continuous site field `φ` that reads the cell, and `S = latS s β N a φ`:
  `chainMono N a φ P U = ∏ i, smeared N a φ (P.f i) U`,
  `chainPoly N a φ x U = ∑ P ∈ x.support, x P * chainMono N a φ P U`.

   LF1  `kern_latS`: `kern S P Q = E[chainMono P (θU) · chainMono Q U]`, `θ = reflLinkConfig0`.
   LF2  `form_latS`: `form S x y = E[chainPoly x (θU) · chainPoly y U]`.
   LF3  `form_latS_vac`: `form S x (single vac 1) = E[chainPoly x]`.
   LF4  `smeared_shiftFn`: for a field with `φ (shift0Site j σ) U = φ σ (shift0Conf j U)`,
        `smeared N a φ (shiftFn (a j) f) U = smeared N a φ f (shift0Conf j U)`.
   LF5  `form_latS_shift`: `form S x (shiftLin (a j) y) =
        E[chainPoly x (θU) · chainPoly y (shift0Conf j U)]`, `j : ℕ`.
   LF6  `form_latS_variance_nonneg`: on a torus with `N 0 = 2 n`, for a field local at the radius
        `r` and a combination all of whose test functions are supported in `t₁ ≤ v₀`, `|v| ≤ R₁`,
        with `r a ≤ t₁` and `R₁ + r a < n a`: `(form S x (single vac 1))² ≤ form S x x`.
   LF7  `exists_chain_bounds`: every combination has such a pair `0 < R₁`, `0 < t₁`.

  WHAT IS NOT PROVED.  That the polynomial of a chain of the cube field is a window polynomial, and
  `MeshContraction` (the next two modules).  That any coupling of a schedule is cold; (V), (M);
  `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagCompactnessBall4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.LatticeChainForm4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.WilsonTimeSymmetries4D Aperanton.OneStep4D

noncomputable section

/-! ## Part 1. The bounds of a combination of chains -/

/-- A chain has a radius and a positive lower time that hold for all of its test functions. -/
lemma chain_bounds (P : PChain) :
    ∃ R₂ t₂ : ℝ, 0 < R₂ ∧ 0 < t₂ ∧ ∀ (i : Fin P.r) (v : Spacetime4), P.f i v ≠ 0 →
      euclidNormSq4 v ≤ R₂ ^ 2 ∧ t₂ ≤ v 0 := by
  obtain ⟨tLow, _, R, hR, _, hbdd, hslab, hpos, _, _⟩ := P.hex
  have hsum : 0 ≤ ∑ k : Fin P.r, (tLow k)⁻¹ :=
    Finset.sum_nonneg fun k _ ↦ (inv_pos.mpr (hpos k)).le
  refine ⟨R, (1 + ∑ k : Fin P.r, (tLow k)⁻¹)⁻¹, hR, inv_pos.mpr (by linarith), ?_⟩
  intro i v hv
  refine ⟨hbdd i v hv, ?_⟩
  have hle : (tLow i)⁻¹ ≤ 1 + ∑ k : Fin P.r, (tLow k)⁻¹ := by
    have hs0 := Finset.single_le_sum (f := fun k : Fin P.r ↦ (tLow k)⁻¹)
      (fun k _ ↦ (inv_pos.mpr (hpos k)).le) (Finset.mem_univ i)
    linarith
  have hinv := inv_anti₀ (inv_pos.mpr (hpos i)) hle
  rw [inv_inv] at hinv
  exact hinv.trans (hslab i v hv).1

/-- A finite set of chains has a common radius and a common positive lower time. -/
lemma exists_bounds_finset (A : Finset PChain) :
    ∃ R₁ t₁ : ℝ, 0 < R₁ ∧ 0 < t₁ ∧ ∀ P ∈ A, ∀ (i : Fin P.r) (v : Spacetime4), P.f i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    intro P hP
    simp at hP
  | insert P A _ ih =>
    obtain ⟨R₁, t₁, hR₁, ht₁, h⟩ := ih
    obtain ⟨R₂, t₂, hR₂, ht₂, h₂⟩ := chain_bounds P
    refine ⟨max R₁ R₂, min t₁ t₂, lt_max_of_lt_left hR₁, lt_min ht₁ ht₂, ?_⟩
    intro Q hQ i v hv
    rcases Finset.mem_insert.mp hQ with rfl | hQA
    · have hb := h₂ i v hv
      exact ⟨hb.1.trans (pow_le_pow_left₀ hR₂.le (le_max_right R₁ R₂) 2),
        (min_le_right t₁ t₂).trans hb.2⟩
    · have hb := h Q hQA i v hv
      exact ⟨hb.1.trans (pow_le_pow_left₀ hR₁.le (le_max_left R₁ R₂) 2),
        (min_le_left t₁ t₂).trans hb.2⟩

/-- **LF7.** Every finite real combination of chains has a common radius and a common positive
lower time. -/
theorem exists_chain_bounds (x : PChain →₀ ℝ) :
    ∃ R₁ t₁ : ℝ, 0 < R₁ ∧ 0 < t₁ ∧ ∀ P ∈ x.support, ∀ (i : Fin P.r) (v : Spacetime4),
      P.f i v ≠ 0 → euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0 :=
  exists_bounds_finset x.support

/-! ## Part 2. The polynomial of a combination of chains -/

section Poly

variable {G : Type*}

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (N) in
/-- **THE MONOMIAL OF A CHAIN**: the product of the smeared fields at its test functions. -/
def chainMono (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (P : PChain)
    (U : Link4D N → G) : ℝ :=
  ∏ i : Fin P.r, smeared N a φ (P.f i) U

variable (N) in
/-- **THE POLYNOMIAL OF A COMBINATION OF CHAINS.** -/
def chainPoly (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (x : PChain →₀ ℝ)
    (U : Link4D N → G) : ℝ :=
  ∑ P ∈ x.support, x P * chainMono N a φ P U

/-- The monomial of the vacuum is `1`. -/
lemma chainMono_vac (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (U : Link4D N → G) :
    chainMono N a φ vac U = 1 := by
  show ∏ i : Fin 0, smeared N a φ (vac.f i) U = 1
  exact Fin.prod_univ_zero _

/-- The polynomial of one chain with a coefficient that is not `0`. -/
lemma chainPoly_single (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ) (P : PChain) {c : ℝ}
    (hc : c ≠ 0) (U : Link4D N → G) :
    chainPoly N a φ (Finsupp.single P c) U = c * chainMono N a φ P U := by
  unfold chainPoly
  rw [Finsupp.support_single P hc, Finset.sum_singleton, Finsupp.single_eq_same]

/-- **LF4. THE SMEARED FIELD OF A TEST FUNCTION MOVED BY LATTICE STEPS** is the smeared field read
on the shifted configuration, for a field that moves with the time shift. -/
theorem smeared_shiftFn {a : ℝ} (ha : 0 < a) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hshift : ∀ (j : ℤ) (σ : Site4D N) (U : Link4D N → G),
      φ (shift0Site j σ) U = φ σ (shift0Conf j U))
    (f : SchwartzMap Spacetime4 ℂ) (j : ℤ) (U : Link4D N → G) :
    smeared N a φ (shiftFn (a * (j : ℝ)) f) U = smeared N a φ f (shift0Conf j U) := by
  unfold smeared
  rw [← Equiv.sum_comp (shift0SiteEquiv j)
    (fun σ : Site4D N ↦ cellCoeffR N a (shiftFn (a * (j : ℝ)) f) σ * φ σ U)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  show cellCoeffR N a (shiftFn (a * (j : ℝ)) f) (shift0Site j σ) * φ (shift0Site j σ) U =
    cellCoeffR N a f σ * φ σ (shift0Conf j U)
  rw [cellCoeffR_shiftFn ha f j (shift0Site j σ), hshift j σ U]
  congr 2
  exact shift0Site_neg_shift0Site j σ

/-- The monomial of a chain shifted by a whole number of lattice steps. -/
lemma chainMono_shift {a : ℝ} (ha : 0 < a) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hshift : ∀ (j : ℤ) (σ : Site4D N) (U : Link4D N → G),
      φ (shift0Site j σ) U = φ σ (shift0Conf j U))
    (P : PChain) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (htj : t = a * (j : ℝ)) (U : Link4D N → G) :
    chainMono N a φ (P.shift t ht) U = chainMono N a φ P (shift0Conf (j : ℤ) U) := by
  subst htj
  show ∏ i : Fin P.r, smeared N a φ (shiftFn (a * (j : ℝ)) (P.f i)) U =
    ∏ i : Fin P.r, smeared N a φ (P.f i) (shift0Conf (j : ℤ) U)
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h := smeared_shiftFn ha φ hshift (P.f i) (j : ℤ) U
  rw [Int.cast_natCast] at h
  exact h

end Poly

/-! ## Part 3. The kernel and the form of a lattice family -/

section Form

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

lemma continuous_chainMono (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ x, Continuous (φ x)) (P : PChain) : Continuous (chainMono N a φ P) :=
  continuous_finsetProd _ fun i _ ↦ continuous_smeared N a φ hcont (P.f i)

lemma continuous_chainPoly (a : ℝ) (φ : Site4D N → (Link4D N → G) → ℝ)
    (hcont : ∀ x, Continuous (φ x)) (x : PChain →₀ ℝ) : Continuous (chainPoly N a φ x) :=
  continuous_finsetSum _ fun P _ ↦ continuous_const.mul (continuous_chainMono a φ hcont P)

/-- The double sum of the expectations of pairs is the expectation of the product of the sums. -/
lemma sum_sum_expect {s : G → ℝ} (hs : Continuous s) (β : ℝ) (A B : Finset PChain)
    (x y : PChain → ℝ) (m₁ m₂ : PChain → (Link4D N → G) → ℝ)
    (h₁ : ∀ P, Continuous (m₁ P)) (h₂ : ∀ Q, Continuous (m₂ Q)) :
    ∑ P ∈ A, ∑ Q ∈ B, x P * y Q * ymExpect4D G s β N (fun U ↦ m₁ P U * m₂ Q U) =
      ymExpect4D G s β N (fun U ↦ (∑ P ∈ A, x P * m₁ P U) * (∑ Q ∈ B, y Q * m₂ Q U)) := by
  have hcont : ∀ P Q : PChain, Continuous (fun U : Link4D N → G ↦
      x P * y Q * (m₁ P U * m₂ Q U)) := fun P Q ↦
    continuous_const.mul ((h₁ P).mul (h₂ Q))
  have hfun : (fun U : Link4D N → G ↦ (∑ P ∈ A, x P * m₁ P U) * (∑ Q ∈ B, y Q * m₂ Q U)) =
      fun U ↦ ∑ P ∈ A, ∑ Q ∈ B, x P * y Q * (m₁ P U * m₂ Q U) := by
    funext U
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
    ring
  rw [hfun, Aperanton.Peristrophe.ymExpect4D_sum hs β A _
    (fun P _ ↦ continuous_finsetSum _ fun Q _ ↦ hcont P Q)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Aperanton.Peristrophe.ymExpect4D_sum hs β B _ (fun Q _ ↦ hcont P Q)]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul]

/-- The real part of the value of the family on the reflected product of two chains. -/
theorem pairVal_latS_re {s : G → ℝ} (hs : Continuous s) (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (P Q : PChain) :
    (pairVal (latS s β N a φ) P Q).re =
      ymExpect4D G s β N (fun U ↦
        chainMono N a φ P (reflLinkConfig0 U) * chainMono N a φ Q U) := by
  have h := latticeSchwinger_timeOrderedOSPair hs β N a φ hcont P.toChain Q.toChain
  have hfun : (fun U : Link4D N → G ↦
      (∏ i : Fin P.toChain.r, smeared N a φ (reflFn (P.toChain.f i)) U) *
        (∏ j : Fin Q.toChain.r, smeared N a φ (Q.toChain.f j) U)) =
      fun U ↦ chainMono N a φ P (reflLinkConfig0 U) * chainMono N a φ Q U := by
    funext U
    show (∏ i : Fin P.r, smeared N a φ (reflFn (P.f i)) U) *
        (∏ j : Fin Q.r, smeared N a φ (Q.f j) U) =
      (∏ i : Fin P.r, smeared N a φ (P.f i) (reflLinkConfig0 U)) *
        (∏ j : Fin Q.r, smeared N a φ (Q.f j) U)
    simp only [smeared_timeRefl ha φ hcell]
  rw [hfun] at h
  show (latticeSchwinger s β N a φ (P.toChain.r + Q.toChain.r)
    (timeOrderedOSPairOffDiag P.toChain Q.toChain).1).re = _
  rw [h, Complex.ofReal_re]

/-- **LF1. THE KERNEL OF A LATTICE FAMILY IS AN EXPECTATION.** -/
theorem kern_latS {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (P Q : PChain) :
    kern (latS s β N a φ) P Q =
      ymExpect4D G s β N (fun U ↦
        chainMono N a φ P (reflLinkConfig0 U) * chainMono N a φ Q U) := by
  have h1 := pairVal_latS_re hs β ha φ hcont hcell P Q
  have h2 := pairVal_latS_re hs β ha φ hcont hcell Q P
  have h3 : ymExpect4D G s β N (fun U ↦
      chainMono N a φ Q (reflLinkConfig0 (reflLinkConfig0 U)) *
        chainMono N a φ P (reflLinkConfig0 U)) =
      ymExpect4D G s β N (fun U ↦
        chainMono N a φ Q (reflLinkConfig0 U) * chainMono N a φ P U) :=
    ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
      (fun U : Link4D N → G ↦ chainMono N a φ Q (reflLinkConfig0 U) * chainMono N a φ P U)
  have hfun : (fun U : Link4D N → G ↦
      chainMono N a φ Q (reflLinkConfig0 (reflLinkConfig0 U)) *
        chainMono N a φ P (reflLinkConfig0 U)) =
      fun U ↦ chainMono N a φ P (reflLinkConfig0 U) * chainMono N a φ Q U := by
    funext U
    rw [reflLinkConfig0_involutive, mul_comm]
  rw [hfun] at h3
  unfold kern
  rw [h1, h2, ← h3]
  ring

/-- **LF2. THE FORM OF A LATTICE FAMILY IS AN EXPECTATION.** -/
theorem form_latS {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (x y : PChain →₀ ℝ) :
    form (latS s β N a φ) x y =
      ymExpect4D G s β N (fun U ↦
        chainPoly N a φ x (reflLinkConfig0 U) * chainPoly N a φ y U) := by
  rw [form_apply]
  have h := sum_sum_expect hs β x.support y.support (fun P ↦ x P) (fun Q ↦ y Q)
    (fun P V ↦ chainMono N a φ P (reflLinkConfig0 V)) (fun Q V ↦ chainMono N a φ Q V)
    (fun P ↦ (continuous_chainMono a φ hcont P).comp (continuous_reflLinkConfig0 G))
    (fun Q ↦ continuous_chainMono a φ hcont Q)
  refine Eq.trans (Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_) h
  rw [kern_latS hs hs_conj hs_inv β ha φ hcont hcell P Q]

/-- **LF3. THE FORM AGAINST THE VACUUM IS THE MEAN.** -/
theorem form_latS_vac {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a) (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (x : PChain →₀ ℝ) :
    form (latS s β N a φ) x (Finsupp.single vac 1) =
      ymExpect4D G s β N (chainPoly N a φ x) := by
  rw [form_latS hs hs_conj hs_inv β ha φ hcont hcell x (Finsupp.single vac 1)]
  have hfun : (fun U : Link4D N → G ↦
      chainPoly N a φ x (reflLinkConfig0 U) * chainPoly N a φ (Finsupp.single vac 1) U) =
      fun U ↦ chainPoly N a φ x (reflLinkConfig0 U) := by
    funext U
    rw [chainPoly_single a φ vac one_ne_zero U, chainMono_vac, mul_one, mul_one]
  rw [hfun]
  exact ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N (chainPoly N a φ x)

/-! ## Part 4. The time shift -/

/-- **LF5. THE FORM AGAINST A SHIFTED COMBINATION.** -/
theorem form_latS_shift {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a) (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (hshift : ∀ (j : ℤ) (σ : Site4D N) (U : Link4D N → G),
      φ (shift0Site j σ) U = φ σ (shift0Conf j U))
    (x y : PChain →₀ ℝ) (j : ℕ) :
    form (latS s β N a φ) x (shiftLin (a * (j : ℝ)) y) =
      ymExpect4D G s β N (fun U ↦
        chainPoly N a φ x (reflLinkConfig0 U) *
          chainPoly N a φ y (shift0Conf (j : ℤ) U)) := by
  have ht : (0 : ℝ) ≤ a * (j : ℝ) := mul_nonneg ha.le (Nat.cast_nonneg j)
  have h := sum_sum_expect hs β x.support y.support (fun P ↦ x P) (fun Q ↦ y Q)
    (fun P V ↦ chainMono N a φ P (reflLinkConfig0 V))
    (fun Q V ↦ chainMono N a φ (Q.shift (a * (j : ℝ)) ht) V)
    (fun P ↦ (continuous_chainMono a φ hcont P).comp (continuous_reflLinkConfig0 G))
    (fun Q ↦ continuous_chainMono a φ hcont (Q.shift (a * (j : ℝ)) ht))
  have hfun : (fun U : Link4D N → G ↦
      (∑ P ∈ x.support, x P * chainMono N a φ P (reflLinkConfig0 U)) *
        (∑ Q ∈ y.support, y Q * chainMono N a φ (Q.shift (a * (j : ℝ)) ht) U)) =
      fun U ↦ chainPoly N a φ x (reflLinkConfig0 U) *
        chainPoly N a φ y (shift0Conf (j : ℤ) U) := by
    funext U
    unfold chainPoly
    congr 1
    exact Finset.sum_congr rfl fun Q _ ↦ by rw [chainMono_shift ha φ hshift Q j ht rfl U]
  rw [shiftLin_apply, form_mapDomain_right, ← hfun]
  refine Eq.trans (Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_) h
  rw [shiftT_of_nonneg ht Q,
    kern_latS hs hs_conj hs_inv β ha φ hcont hcell P (Q.shift (a * (j : ℝ)) ht)]

/-! ## Part 5. The variance of the form is not negative -/

/-- **LF6. THE VARIANCE OF THE FORM OF A LATTICE FAMILY IS NOT NEGATIVE**, on the support
conditions of the site reflection. -/
theorem form_latS_variance_nonneg {n : ℕ} (hN0 : N 0 = 2 * n) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {a : ℝ} (ha : 0 < a) (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ x, Continuous (φ x))
    (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    (x : PChain →₀ ℝ) {R₁ t₁ : ℝ} (hR₁ : 0 < R₁)
    (hbd : ∀ P ∈ x.support, ∀ (i : Fin P.r) (v : Spacetime4), P.f i v ≠ 0 →
      euclidNormSq4 v ≤ R₁ ^ 2 ∧ t₁ ≤ v 0)
    (hlow : (r : ℝ) * a ≤ t₁) (hhigh : R₁ + (r : ℝ) * a < (n : ℝ) * a) :
    (form (latS s β N a φ) x (Finsupp.single vac 1)) ^ 2 ≤ form (latS s β N a φ) x x := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have h0 : N 0 = 0 := by rw [hN0, h]
      exact (NeZero.ne (N 0)) h0
    · exact h
  have hp : Continuous (chainPoly N a φ x) := continuous_chainPoly a φ hcont x
  have hpθ : Continuous (fun U : Link4D N → G ↦ chainPoly N a φ x (reflLinkConfig0 U)) :=
    hp.comp (continuous_reflLinkConfig0 G)
  have hmean := form_latS_vac hs hs_conj hs_inv β ha φ hcont hcell x
  have hsq := form_latS hs hs_conj hs_inv β ha φ hcont hcell x x
  have hθ : ymExpect4D G s β N (fun U ↦ chainPoly N a φ x (reflLinkConfig0 U)) =
      ymExpect4D G s β N (chainPoly N a φ x) :=
    ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N (chainPoly N a φ x)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ymExpect4D G s β N (chainPoly N a φ x) = c := ⟨_, rfl⟩
  rw [hc] at hmean hθ
  have hF_cont : Continuous (fun U : Link4D N → G ↦ chainPoly N a φ x U - c) :=
    hp.sub continuous_const
  have hF_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      chainPoly N a φ x U - c = chainPoly N a φ x V - c := by
    intro U V hUV
    have h : chainPoly N a φ x U = chainPoly N a φ x V := by
      unfold chainPoly chainMono
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact smeared_congr_of_posHalf hN0 ha φ r hloc hR₁ (fun v hv ↦ (hbd P hP i v hv).1)
        (fun v hv ↦ (hbd P hP i v hv).2) hlow hhigh U V hUV
    rw [h]
  have hpos : 0 ≤ ymExpect4D G s β N (fun U ↦
      (chainPoly N a φ x (reflLinkConfig0 U) - c) * (chainPoly N a φ x U - c)) :=
    ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hF_cont hF_supp
  have hexp : (fun U : Link4D N → G ↦
      (chainPoly N a φ x (reflLinkConfig0 U) - c) * (chainPoly N a φ x U - c)) =
      fun U ↦ (chainPoly N a φ x (reflLinkConfig0 U) * chainPoly N a φ x U +
          (-c) * chainPoly N a φ x (reflLinkConfig0 U)) +
        ((-c) * chainPoly N a φ x U + c * c) := by
    funext U
    ring
  have hA1 : Continuous (fun U : Link4D N → G ↦
      chainPoly N a φ x (reflLinkConfig0 U) * chainPoly N a φ x U) := hpθ.mul hp
  have hA2 : Continuous (fun U : Link4D N → G ↦
      (-c) * chainPoly N a φ x (reflLinkConfig0 U)) := continuous_const.mul hpθ
  have hB1 : Continuous (fun U : Link4D N → G ↦ (-c) * chainPoly N a φ x U) :=
    continuous_const.mul hp
  have hB2 : Continuous (fun _ : Link4D N → G ↦ c * c) := continuous_const
  have e1 : ymExpect4D G s β N (fun U ↦
      (chainPoly N a φ x (reflLinkConfig0 U) * chainPoly N a φ x U +
          (-c) * chainPoly N a φ x (reflLinkConfig0 U)) +
        ((-c) * chainPoly N a φ x U + c * c)) =
      ymExpect4D G s β N (fun U ↦
        chainPoly N a φ x (reflLinkConfig0 U) * chainPoly N a φ x U +
          (-c) * chainPoly N a φ x (reflLinkConfig0 U)) +
      ymExpect4D G s β N (fun U ↦ (-c) * chainPoly N a φ x U + c * c) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N (hA1.add hA2) (hB1.add hB2)
  have e2 : ymExpect4D G s β N (fun U ↦
        chainPoly N a φ x (reflLinkConfig0 U) * chainPoly N a φ x U +
          (-c) * chainPoly N a φ x (reflLinkConfig0 U)) =
      ymExpect4D G s β N (fun U ↦
        chainPoly N a φ x (reflLinkConfig0 U) * chainPoly N a φ x U) +
      ymExpect4D G s β N (fun U ↦ (-c) * chainPoly N a φ x (reflLinkConfig0 U)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hA1 hA2
  have e3 : ymExpect4D G s β N (fun U ↦ (-c) * chainPoly N a φ x U + c * c) =
      ymExpect4D G s β N (fun U ↦ (-c) * chainPoly N a φ x U) +
      ymExpect4D G s β N (fun _ : Link4D N → G ↦ c * c) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G hs β N hB1 hB2
  have e4 : ymExpect4D G s β N (fun U ↦ (-c) * chainPoly N a φ x (reflLinkConfig0 U)) =
      (-c) * ymExpect4D G s β N (fun U ↦ chainPoly N a φ x (reflLinkConfig0 U)) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (-c)
      (fun U ↦ chainPoly N a φ x (reflLinkConfig0 U))
  have e5 : ymExpect4D G s β N (fun U ↦ (-c) * chainPoly N a φ x U) =
      (-c) * ymExpect4D G s β N (chainPoly N a φ x) :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul G s β N (-c) (chainPoly N a φ x)
  have e6 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ c * c) = c * c :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N (c * c)
  rw [hexp, e1, e2, e3, e4, e5, e6, hθ, hc] at hpos
  rw [hmean, hsq]
  nlinarith [hpos]

end Form

end

end Aperanton.LatticeChainForm4D
