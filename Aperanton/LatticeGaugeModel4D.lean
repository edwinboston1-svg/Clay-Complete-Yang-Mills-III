/-
  Aperanton/LatticeGaugeModel4D.lean -- ΠΛΕΚΤΙΚΟΝ (`plektikon` / `plkt_`):
    Concrete Four-Dimensional Haar Product-Measure Link Carrier, Subspace Schur's First and
    Second Lemmas over ℂ, Concrete Continuous Lie Group SU(2) Carrier, Gauge Measure-Preservation,
    Hypercubic Axis-Permutation Symmetry (H2), Unconditional 4D Transfer-Matrix `InterfaceICrit`,
    Structural Remediation of `MassGapChain` Finding `F12` (with `F6`, `F8`, `P-F12-1..3`, `K-F12-1..5`),
    and `Q₈ ↪ SU(2)` Heisenberg Twist-Eater / `SU(2) ↔ PSO(3)` Langlands Adjoint Duality.

  Serves: `DOCS/III-PLEKTIKON-THE-FOUR-DIMENSIONAL-LINK-CARRIER-PREREGISTRATION.md`,
          `STDLIB/build/aperanton/plan24/f12_remediation_stake.txt`,
          `STDLIB/scripts/plektikon_gate.sh`.
  Honest Scope Boundary:
    Classical mathematics (Schur 1905, Wilson 1974, Osterwalder-Schrader 1973/1975) carries W = 0.
    The continuum 4D Yang-Mills mass gap is NOT proved here: while `InterfaceICrit` is now discharged
    unconditionally in the kernel for every compact non-abelian gauge carrier via `gramSlice`,
    the four crossover/continuum interfaces (`InterfaceIBase (swapDefect4D G C.wilsonPlaq) β_UV`,
    `InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) β_UV`, `InterfaceIState`, `InterfaceIE1`) and
    an `O(4)`-covariant continuum `EuclideanDatum` carrying `HasPositiveTimeVariance` remain
    explicit hypotheses of `continuum_4d_lattice_yang_mills_weld`.
  Zero proof holes, zero custom postulates, zero kernel-bypass evaluators.
-/
import Aperanton.CentrelessAdjointFrustration
import Aperanton.SwapDefectChain
import Aperanton.Transfer
import Aperanton.MassGapChain
import Aperanton.YM2Q8
import Aperanton.Torus4Bridge

set_option linter.style.header false
set_option linter.style.longLine false

namespace Aperanton.LatticeGaugeModel4D

open Filter Set Topology MeasureTheory Matrix Finset ComplexConjugate MvPolynomial
open scoped RealInnerProductSpace ENNReal

noncomputable section
/-! ## Section 1. Subspace Schur's Lemmas I & II over C and Concrete Lie Group SU(2) Carrier -/

section SubspaceSchurAndSU2

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A `ℂ`-linear subspace `W ≤ (Fin d → ℂ)` is `G`-invariant under `R` if every `R.ρ g` maps
    `W` into `W`. -/
def IsGInvariantSubspace {d : ℕ} (R : ContUnitaryRep G d)
    (W : Submodule ℂ (Fin d → ℂ)) : Prop :=
  ∀ (g : G), ∀ v ∈ W, R.ρ g *ᵥ v ∈ W

/-- Standard invariant-subspace irreducibility: positive dimension `0 < d` and the only
    `G`-invariant `ℂ`-subspaces of `Fin d → ℂ` are `⊥` and `⊤`. -/
def IsSubspaceIrreducible {d : ℕ} (R : ContUnitaryRep G d) : Prop :=
  0 < d ∧ ∀ W : Submodule ℂ (Fin d → ℂ), IsGInvariantSubspace R W → W = ⊥ ∨ W = ⊤

/-- Two unitary representations `R` (`d₁`) and `S` (`d₂`) are `G`-equivariantly isomorphic if
    there exists a `ℂ`-linear equivalence intertwining `S.ρ g` and `R.ρ g`. -/
def IsEquivRep {d₁ d₂ : ℕ} (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂) : Prop :=
  ∃ e : (Fin d₂ → ℂ) ≃ₗ[ℂ] (Fin d₁ → ℂ), ∀ (g : G) (v : Fin d₂ → ℂ),
    e (S.ρ g *ᵥ v) = R.ρ g *ᵥ e v

/-- Kernel of an intertwining matrix `M` (`R.ρ g * M = M * S.ρ g`) is `S`-invariant. -/
lemma ker_intertwiner_isGInvariant {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (hM : ∀ g : G, R.ρ g * M = M * S.ρ g) :
    IsGInvariantSubspace S (LinearMap.ker (Matrix.toLin' M)) := by
  intro g v hv
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
  calc M *ᵥ (S.ρ g *ᵥ v)
      = (M * S.ρ g) *ᵥ v := Matrix.mulVec_mulVec v M (S.ρ g)
    _ = (R.ρ g * M) *ᵥ v := by rw [← hM g]
    _ = R.ρ g *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v (R.ρ g) M).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-- Range of an intertwining matrix `M` (`R.ρ g * M = M * S.ρ g`) is `R`-invariant. -/
lemma range_intertwiner_isGInvariant {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (hM : ∀ g : G, R.ρ g * M = M * S.ρ g) :
    IsGInvariantSubspace R (LinearMap.range (Matrix.toLin' M)) := by
  intro g w hw
  rcases LinearMap.mem_range.mp hw with ⟨v, rfl⟩
  rw [LinearMap.mem_range]
  refine ⟨S.ρ g *ᵥ v, ?_⟩
  simp only [Matrix.toLin'_apply]
  calc M *ᵥ (S.ρ g *ᵥ v)
      = (M * S.ρ g) *ᵥ v := Matrix.mulVec_mulVec v M (S.ρ g)
    _ = (R.ρ g * M) *ᵥ v := by rw [← hM g]
    _ = R.ρ g *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v (R.ρ g) M).symm

/-- **Schur's First Lemma (`schur_first_lemma_intertwiner_zero`, `W = 0`):**
    If `R` and `S` are subspace-irreducible representations that are not `G`-equivariantly
    isomorphic, every matrix `M` satisfying `∀ g, R.ρ g * M = M * S.ρ g` vanishes. -/
theorem schur_first_lemma_intertwiner_zero {d₁ d₂ : ℕ}
    (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (hR : IsSubspaceIrreducible R) (hS : IsSubspaceIrreducible S)
    (hnequiv : ¬ IsEquivRep R S)
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (hM : ∀ g : G, R.ρ g * M = M * S.ρ g) :
    M = 0 := by
  by_contra hM_ne
  have hlin_ne : Matrix.toLin' M ≠ 0 := by
    intro h0
    apply hM_ne
    exact Matrix.toLin'.injective (by simpa using h0)
  have hker_inv := ker_intertwiner_isGInvariant R S M hM
  have hran_inv := range_intertwiner_isGInvariant R S M hM
  have hker_bot : LinearMap.ker (Matrix.toLin' M) = ⊥ := by
    rcases hS.2 _ hker_inv with hbot | htop
    · exact hbot
    · exfalso
      apply hlin_ne
      exact LinearMap.ker_eq_top.mp htop
  have hran_top : LinearMap.range (Matrix.toLin' M) = ⊤ := by
    rcases hR.2 _ hran_inv with hbot | htop
    · exfalso
      apply hlin_ne
      exact LinearMap.range_eq_bot.mp hbot
    · exact htop
  have hinj : Function.Injective (Matrix.toLin' M) := LinearMap.ker_eq_bot.mp hker_bot
  have hsurj : Function.Surjective (Matrix.toLin' M) := LinearMap.range_eq_top.mp hran_top
  apply hnequiv
  refine ⟨LinearEquiv.ofBijective (Matrix.toLin' M) ⟨hinj, hsurj⟩, ?_⟩
  intro g v
  change M *ᵥ (S.ρ g *ᵥ v) = R.ρ g *ᵥ (M *ᵥ v)
  calc M *ᵥ (S.ρ g *ᵥ v)
      = (M * S.ρ g) *ᵥ v := Matrix.mulVec_mulVec v M (S.ρ g)
    _ = (R.ρ g * M) *ᵥ v := by rw [← hM g]
    _ = R.ρ g *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v (R.ρ g) M).symm

/-- **Subspace Character Orthogonality (`schur_subspace_character_orthog`, `W = 0`):**
    Discharges `hno_inter` in `CompactHaarPeterWeyl.schur_character_orthog` directly from
    subspace irreducibility and non-isomorphism. -/
theorem schur_subspace_character_orthog [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d₁ d₂ : ℕ} (R : ContUnitaryRep G d₁) (S : ContUnitaryRep G d₂)
    (hR : IsSubspaceIrreducible R) (hS : IsSubspaceIrreducible S)
    (hnequiv : ¬ IsEquivRep R S) :
    ∫ g : G, R.char g * conj (S.char g) ∂(probHaar G) = 0 :=
  schur_character_orthog R S (schur_first_lemma_intertwiner_zero R S hR hS hnequiv)

/-- **Schur's Second Lemma over `ℂ` (`IsSubspaceIrreducible.toIsSchurIrreducible`, `W = 0`):**
    Every subspace-irreducible representation over algebraically closed `ℂ` has scalar commutant,
    deriving `CompactHaarPeterWeyl.ContUnitaryRep.IsSchurIrreducible` as a theorem (curing `F8`). -/
theorem IsSubspaceIrreducible.toIsSchurIrreducible {d : ℕ} {R : ContUnitaryRep G d}
    (hR : IsSubspaceIrreducible R) : R.IsSchurIrreducible := by
  intro M hM
  have hd : 0 < d := hR.1
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  have hne_bot : Module.End.eigenspace (Matrix.toLin' M) c ≠ ⊥ := hc
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv₀_mem
  set W : Submodule ℂ (Fin d → ℂ) := LinearMap.ker (Matrix.toLin' (M - c • 1))
  have hv₀_W : v₀ ∈ W := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hv₀_mem, sub_self]
  have hW_ne_bot : W ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hv₀_W
    exact hv₀_ne hv₀_W
  have hW_inv : IsGInvariantSubspace R W := by
    refine ker_intertwiner_isGInvariant R R (M - c • 1) ?_
    intro g
    rw [Matrix.mul_sub, Matrix.sub_mul, hM g, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hW_top : W = ⊤ := (hR.2 W hW_inv).resolve_left hW_ne_bot
  have hzero_lin : Matrix.toLin' (M - c • 1) = 0 := LinearMap.ker_eq_top.mp hW_top
  have hzero_mat : M - c • 1 = 0 :=
    Matrix.toLin'.injective (by simpa using hzero_lin)
  exact ⟨c, sub_eq_zero.mp hzero_mat⟩

/-- **Universal Commutator Frustration from Subspace Irreducibility
    (`haar_commutator_frustration_of_subspaceIrred`):**
    Combines Schur's Second Lemma with `haar_commutator_frustration_universal`. -/
theorem haar_commutator_frustration_of_subspaceIrred [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) (hR : IsSubspaceIrreducible R) :
    ∫ y : G, (∫ x : G, commFrust R x y ∂(probHaar G)) ∂(probHaar G) =
      1 - 1 / ((d : ℝ) ^ 2) :=
  (haar_commutator_frustration_universal hR.1 R hR.toIsSchurIrreducible).1

/-- No group with a subspace-irreducible unitary representation of dimension `2 ≤ d` is
    commutative: otherwise every 1-dimensional span would be `G`-invariant. -/
theorem not_mul_comm_of_subspaceIrred_two_le {d : ℕ} (hd2 : 2 ≤ d)
    (R : ContUnitaryRep G d) (hR : IsSubspaceIrreducible R) :
    ¬ ∀ g h : G, g * h = h * g := by
  intro hcomm
  have hhirr : R.IsSchurIrreducible := hR.toIsSchurIrreducible
  have hscalar : ∀ g : G, ∃ c : ℂ, R.ρ g = c • 1 := by
    intro g
    refine hhirr (R.ρ g) ?_
    intro h
    rw [← R.ρ_mul, ← R.ρ_mul, hcomm h g]
  have : NeZero d := ⟨by omega⟩
  set e₀ : Fin d → ℂ := Pi.single ⟨0, by omega⟩ 1
  set e₁ : Fin d → ℂ := Pi.single ⟨1, by omega⟩ 1
  set W₀ : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ {e₀}
  have hW₀_inv : IsGInvariantSubspace R W₀ := by
    intro g v hv
    rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hscalar g
    rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Submodule.smul_mem W₀ c
      (Submodule.smul_mem W₀ a (Submodule.subset_span (Set.mem_singleton e₀)))
  have hW₀_ne_bot : W₀ ≠ ⊥ := by
    intro hbot
    have he₀ : e₀ ∈ W₀ := Submodule.subset_span (Set.mem_singleton e₀)
    rw [hbot, Submodule.mem_bot] at he₀
    have h10 : e₀ ⟨0, by omega⟩ = 0 := congrFun he₀ ⟨0, by omega⟩
    simp [e₀] at h10
  have hW₀_ne_top : W₀ ≠ ⊤ := by
    intro htop
    have he₁ : e₁ ∈ W₀ := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp he₁ with ⟨a, ha⟩
    have h0 : (a • e₀) ⟨1, by omega⟩ = e₁ ⟨1, by omega⟩ := congrFun ha ⟨1, by omega⟩
    simp [e₀, e₁] at h0
  rcases hR.2 W₀ hW₀_inv with hbot | htop
  · exact hW₀_ne_bot hbot
  · exact hW₀_ne_top htop

instance instSecondCountableMatrixFin2 : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))

/-- Explicit compactness of `Matrix.unitaryGroup (Fin 2) ℂ` as a closed subset of the compact
    entrywise unit-ball product `(Metric.closedBall (0 : ℂ) 1).matrix`. -/
lemma isCompact_unitaryGroup_fin2 :
    IsCompact (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    have heq : (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
        {A | star A * A = 1 ∧ A * star A = 1} := by
      ext A
      exact Unitary.mem_iff
    rw [heq]
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1).matrix hclosed fun A hA ↦ ?_
  intro i j
  rw [Metric.mem_closedBall, dist_zero_right]
  have hAA : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  have hdiag := congrFun (congrFun hAA i) i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq] at hdiag
  have hnorm : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hre := congrArg Complex.re hdiag
  rw [Complex.add_re, hnorm, hnorm, Complex.one_re] at hre
  have hsq_le : ‖A i j‖ ^ 2 ≤ 1 := by
    fin_cases j
    · dsimp; nlinarith [sq_nonneg ‖A i 1‖]
    · dsimp; nlinarith [sq_nonneg ‖A i 0‖]
  nlinarith [norm_nonneg (A i j)]

instance instCompactSpaceUnitaryFin2 : CompactSpace (Matrix.unitaryGroup (Fin 2) ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup_fin2

/-- Concrete continuous compact Lie group `SU(2)` realized as the closed subgroup of
    `Matrix.unitaryGroup (Fin 2) ℂ` of determinant `1`. -/
def su2Subgroup : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) where
  carrier := {U | (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1}
  one_mem' := by simp
  mul_mem' {U V} hU hV := by
    change ((U * V : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    rw [Submonoid.coe_mul, Matrix.det_mul, hU, hV, mul_one]
  inv_mem' {U} hU := by
    change ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    have hmul : ((U : Matrix (Fin 2) (Fin 2) ℂ) *
        ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 := by
      rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, Matrix.det_one]
    rw [Matrix.det_mul, hU, one_mul] at hmul
    exact hmul

/-- The topological group `SU(2)`. -/
abbrev SU2Group : Type := su2Subgroup

lemma isClosed_su2Subgroup : IsClosed (su2Subgroup : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := by
  change IsClosed {U : Matrix.unitaryGroup (Fin 2) ℂ | (U : Matrix (Fin 2) (Fin 2) ℂ).det = 1}
  exact isClosed_eq (Continuous.matrix_det continuous_subtype_val) continuous_const

instance instCompactSpaceSU2Group : CompactSpace SU2Group :=
  isCompact_iff_compactSpace.mp isClosed_su2Subgroup.isCompact

instance instSecondCountableSU2Group : SecondCountableTopology SU2Group := by
  have emb : Topology.IsInducing (fun g : SU2Group ↦ (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  exact emb.secondCountableTopology

instance instMeasurableSpaceSU2Group : MeasurableSpace SU2Group := borel SU2Group

instance instBorelSpaceSU2Group : BorelSpace SU2Group := ⟨rfl⟩

/-- Helper: `2 × 2` identity matrix in `!![...]` notation. -/
lemma matrix_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = !![(1 : ℂ), 0; 0, 1] := by
  have h : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1;
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0, (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1] :=
    (Matrix.etaExpand_eq _).symm
  rw [h]
  simp

/-- Helper: `2 × 2` conjugate transpose in `!![...]` notation. -/
lemma matrix_conjTranspose_fin2 (a b c d : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![star a, star c; star b, star d] := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; c, d]
  have h : Mᴴ = !![Mᴴ 0 0, Mᴴ 0 1; Mᴴ 1 0, Mᴴ 1 1] := (Matrix.etaExpand_eq _).symm
  rw [h]
  simp [M]

/-- Helper: `2 × 2` matrix product in `!![...]` notation. -/
lemma matrix_mul_fin2 (a₁₁ a₁₂ a₂₁ a₂₂ b₁₁ b₁₂ b₂₁ b₂₂ : ℂ) :
    (!![a₁₁, a₁₂; a₂₁, a₂₂] : Matrix (Fin 2) (Fin 2) ℂ) * !![b₁₁, b₁₂; b₂₁, b₂₂] =
      !![a₁₁ * b₁₁ + a₁₂ * b₂₁, a₁₁ * b₁₂ + a₁₂ * b₂₂;
        a₂₁ * b₁₁ + a₂₂ * b₂₁, a₂₁ * b₁₂ + a₂₂ * b₂₂] :=
  (Matrix.mulᵣ_eq _ _).symm

/-- Diagonal element `diag(i, -i) ∈ SU(2)`. -/
def su2DiagI : SU2Group :=
  ⟨⟨!![Complex.I, 0; 0, -Complex.I], by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        matrix_conjTranspose_fin2, matrix_mul_fin2, matrix_one_fin2]
      simp⟩,
    by
      change (!![Complex.I, (0 : ℂ); 0, -Complex.I]).det = 1
      simp⟩

/-- Off-diagonal element `[[0, -1], [1, 0]] ∈ SU(2)`. -/
def su2Swap : SU2Group :=
  ⟨⟨!![(0 : ℂ), -1; 1, 0], by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        matrix_conjTranspose_fin2, matrix_mul_fin2, matrix_one_fin2]
      simp⟩,
    by
      change (!![(0 : ℂ), -1; 1, 0]).det = 1
      simp⟩

/-- Fundamental 2-dimensional continuous unitary representation of `SU(2)`. -/
def su2FundRep : ContUnitaryRep SU2Group 2 where
  ρ g := (g.1 : Matrix (Fin 2) (Fin 2) ℂ)
  ρ_one := rfl
  ρ_mul _ _ := rfl
  ρ_unitary g := (Matrix.mem_unitaryGroup_iff.mp g.1.2)
  ρ_cont i j := by
    have h1 : Continuous (fun g : SU2Group ↦ (g.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (continuous_apply j).comp ((continuous_apply i).comp h1)

/-- `su2FundRep` is genuinely subspace-irreducible (`IsSubspaceIrreducible su2FundRep`). -/
theorem su2FundRep_isSubspaceIrreducible : IsSubspaceIrreducible su2FundRep := by
  refine ⟨by decide, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hnone
      push Not at hnone
      apply hv_ne
      ext k
      fin_cases k
      · exact hnone.1
      · exact hnone.2
    have hdiag_mem : su2FundRep.ρ su2DiagI *ᵥ v ∈ W := hW su2DiagI v hvW
    have hdiag_eval : su2FundRep.ρ su2DiagI *ᵥ v = ![(Complex.I) * v 0, (-Complex.I) * v 1] := by
      ext k
      fin_cases k <;>
        simp [su2FundRep, su2DiagI, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hdiag_eval] at hdiag_mem
    have he0_or_e1 : (![(1 : ℂ), 0] ∈ W ∧ ![(0 : ℂ), 1] ∈ W) := by
      rcases hv01 with h0 | h1
      · have hsum : (-Complex.I) • ![(Complex.I) * v 0, (-Complex.I) * v 1] + v ∈ W :=
          W.add_mem (W.smul_mem (-Complex.I) hdiag_mem) hvW
        have hsum_eq : (-Complex.I) • ![(Complex.I) * v 0, (-Complex.I) * v 1] + v =
            ![(2 : ℂ) * v 0, 0] := by
          ext k
          fin_cases k
          · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
            calc (-Complex.I) * (Complex.I * v 0) + v 0
                = -(Complex.I * Complex.I) * v 0 + v 0 := by ring
              _ = 2 * v 0 := by rw [Complex.I_mul_I]; ring
          · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            calc (-Complex.I) * ((-Complex.I) * v 1) + v 1
                = (Complex.I * Complex.I) * v 1 + v 1 := by ring
              _ = 0 := by rw [Complex.I_mul_I]; ring
        rw [hsum_eq] at hsum
        have he0 : ![(1 : ℂ), 0] ∈ W := by
          have hs := W.smul_mem ((2 * v 0)⁻¹) hsum
          have hse : ((2 * v 0)⁻¹) • ![(2 : ℂ) * v 0, 0] = ![(1 : ℂ), 0] := by
            ext k
            fin_cases k
            · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
              exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero h0)
            · simp
          rwa [hse] at hs
        have he1 : ![(0 : ℂ), 1] ∈ W := by
          have hsw := hW su2Swap ![(1 : ℂ), 0] he0
          have hswe : su2FundRep.ρ su2Swap *ᵥ ![(1 : ℂ), 0] = ![(0 : ℂ), 1] := by
            ext k
            fin_cases k <;>
              simp [su2FundRep, su2Swap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rwa [hswe] at hsw
        exact ⟨he0, he1⟩
      · have hsum : Complex.I • ![(Complex.I) * v 0, (-Complex.I) * v 1] + v ∈ W :=
          W.add_mem (W.smul_mem Complex.I hdiag_mem) hvW
        have hsum_eq : Complex.I • ![(Complex.I) * v 0, (-Complex.I) * v 1] + v =
            ![0, (2 : ℂ) * v 1] := by
          ext k
          fin_cases k
          · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
            calc Complex.I * (Complex.I * v 0) + v 0
                = (Complex.I * Complex.I) * v 0 + v 0 := by ring
              _ = 0 := by rw [Complex.I_mul_I]; ring
          · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            calc Complex.I * ((-Complex.I) * v 1) + v 1
                = -(Complex.I * Complex.I) * v 1 + v 1 := by ring
              _ = 2 * v 1 := by rw [Complex.I_mul_I]; ring
        rw [hsum_eq] at hsum
        have he1 : ![(0 : ℂ), 1] ∈ W := by
          have hs := W.smul_mem ((2 * v 1)⁻¹) hsum
          have hse : ((2 * v 1)⁻¹) • ![0, (2 * v 1 : ℂ)] = ![(0 : ℂ), 1] := by
            ext k
            fin_cases k
            · simp
            · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero h1)
          rwa [hse] at hs
        have he0 : ![(1 : ℂ), 0] ∈ W := by
          have hsw := W.smul_mem (-1 : ℂ) (hW su2Swap ![(0 : ℂ), 1] he1)
          have hswe : (-1 : ℂ) • (su2FundRep.ρ su2Swap *ᵥ ![(0 : ℂ), 1]) = ![(1 : ℂ), 0] := by
            ext k
            fin_cases k <;>
              simp [su2FundRep, su2Swap]
          rwa [hswe] at hsw
        exact ⟨he0, he1⟩
    rw [eq_top_iff]
    intro w _
    have hw : w = (w 0) • ![(1 : ℂ), 0] + (w 1) • ![(0 : ℂ), 1] := by
      ext k
      fin_cases k <;> simp
    rw [hw]
    exact W.add_mem (W.smul_mem (w 0) he0_or_e1.1) (W.smul_mem (w 1) he0_or_e1.2)

/-- `SU(2)` is non-abelian. -/
theorem su2_not_mul_comm : ¬ ∀ g h : SU2Group, g * h = h * g :=
  not_mul_comm_of_subspaceIrred_two_le (by decide) su2FundRep su2FundRep_isSubspaceIrreducible

/-- **Concrete `SU(2)` Double-Haar Commutator Frustration (`= 3 / 4`):**
    Evaluating `haar_commutator_frustration_of_subspaceIrred` on the continuous Lie group
    `SU2Group` yields `3 / 4` (curing `F8`). -/
theorem su2_haar_commutator_frustration_eq_three_fourths :
    ∫ y : SU2Group, (∫ x : SU2Group, commFrust su2FundRep x y ∂(probHaar SU2Group))
      ∂(probHaar SU2Group) = (3 : ℝ) / 4 := by
  rw [haar_commutator_frustration_of_subspaceIrred su2FundRep su2FundRep_isSubspaceIrreducible]
  norm_num

/-- Structural witness that `G` is a compact non-abelian gauge carrier admitting a continuous
    subspace-irreducible unitary representation of dimension `2 ≤ d`. -/
structure CompactNonAbelianGaugeCarrier (G : Type*) [Group G] [TopologicalSpace G] (d : ℕ) where
  rep : ContUnitaryRep G d
  two_le_dim : 2 ≤ d
  subspace_irred : IsSubspaceIrreducible rep

/-- Every `CompactNonAbelianGaugeCarrier` is non-commutative, structurally refuting `ℝ`, `U(1)`,
    and `ZMod n`. -/
theorem CompactNonAbelianGaugeCarrier.not_mul_comm {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) : ¬ ∀ g h : G, g * h = h * g :=
  not_mul_comm_of_subspaceIrred_two_le C.two_le_dim C.rep C.subspace_irred

/-- Canonical `SU(2)` compact non-abelian gauge carrier of dimension `2`. -/
def su2GaugeCarrier : CompactNonAbelianGaugeCarrier SU2Group 2 where
  rep := su2FundRep
  two_le_dim := le_rfl
  subspace_irred := su2FundRep_isSubspaceIrreducible


/-- Dot-notation alias `R.IsGInvariantSubspace` matching preregistration §1.1. -/
abbrev _root_.Aperanton.ContUnitaryRep.IsGInvariantSubspace {d : ℕ}
    (R : ContUnitaryRep G d) (W : Submodule ℂ (Fin d → ℂ)) : Prop :=
  Aperanton.LatticeGaugeModel4D.IsGInvariantSubspace R W

/-- Dot-notation alias `R.IsSubspaceIrreducible` matching preregistration §1.1. -/
abbrev _root_.Aperanton.ContUnitaryRep.IsSubspaceIrreducible {d : ℕ}
    (R : ContUnitaryRep G d) : Prop :=
  Aperanton.LatticeGaugeModel4D.IsSubspaceIrreducible R

/-- Single-plaquette real Wilson character `g ↦ Re χ_R(g)` attached to a gauge carrier `C`. -/
def CompactNonAbelianGaugeCarrier.wilsonPlaq {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (g : G) : ℝ :=
  (C.rep.char g).re

end SubspaceSchurAndSU2
/-! ## Section 2. Concrete 4D Anisotropic Torus Cell Complex and Local Gauge Action -/

section TorusAndGaugeAction4D

/-- Sites of the 4D discrete anisotropic torus `∏_{μ < 4} (ℤ / N_μ ℤ)`. -/
abbrev Site4D (N : Fin 4 → ℕ) : Type := (μ : Fin 4) → ZMod (N μ)

/-- Directed links `(x, μ)` of the 4D discrete torus (`4` forward links per site). -/
abbrev Link4D (N : Fin 4 → ℕ) : Type := Site4D N × Fin 4

/-- Unoriented elementary plaquettes `(x, μ < ν)` of the 4D discrete torus (`6` per site). -/
abbrev Plaquette4D (N : Fin 4 → ℕ) : Type :=
  Site4D N × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

/-- Half-period anisotropic 4D box `(L, 2L, 2L, 2L)` used in the 4D swap defect. -/
def boxHalf4D (L : ℕ) : Fin 4 → ℕ := ![L, 2 * L, 2 * L, 2 * L]

/-- Full-period isotropic 4D box `(2L, 2L, 2L, 2L)` used in the 4D swap defect. -/
def boxFull4D (L : ℕ) : Fin 4 → ℕ := ![2 * L, 2 * L, 2 * L, 2 * L]

instance instNeZeroBoxHalf4D (L : ℕ) [NeZero L] : ∀ μ : Fin 4, NeZero (boxHalf4D L μ) := by
  intro μ
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  fin_cases μ <;> refine ⟨?_⟩ <;> simp [boxHalf4D] <;> omega

instance instNeZeroBoxFull4D (L : ℕ) [NeZero L] : ∀ μ : Fin 4, NeZero (boxFull4D L μ) := by
  intro μ
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  fin_cases μ <;> refine ⟨?_⟩ <;> simp [boxFull4D] <;> omega

theorem card_orientedPlanes4D :
    Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide

/-- Site count of `Site4D N` equals `∏ μ : Fin 4, N μ`. -/
theorem card_site4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Fintype.card (Site4D N) = ∏ μ : Fin 4, N μ := by
  simp [Site4D, ZMod.card]

/-- Directed link count of `Link4D N` equals `4 * ∏ μ : Fin 4, N μ`. -/
theorem card_link4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Fintype.card (Link4D N) = 4 * ∏ μ : Fin 4, N μ := by
  unfold Link4D
  rw [Fintype.card_prod, card_site4D, Fintype.card_fin, mul_comm]

/-- Plaquette count of `Plaquette4D N` equals `6 * ∏ μ : Fin 4, N μ`. -/
theorem card_plaquette4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Fintype.card (Plaquette4D N) = 6 * ∏ μ : Fin 4, N μ := by
  unfold Plaquette4D
  rw [Fintype.card_prod, card_site4D, card_orientedPlanes4D, mul_comm]

/-- Plaquette count on `boxHalf4D L = (L, 2L, 2L, 2L)` equals `48 * L ^ 4`. -/
theorem card_plaquette4D_half (L : ℕ) [NeZero L] :
    Fintype.card (Plaquette4D (boxHalf4D L)) = 48 * L ^ 4 := by
  rw [card_plaquette4D]
  simp [Fin.prod_univ_four, boxHalf4D]
  ring

/-- Plaquette count on `boxFull4D L = (2L, 2L, 2L, 2L)` equals `96 * L ^ 4`. -/
theorem card_plaquette4D_full (L : ℕ) [NeZero L] :
    Fintype.card (Plaquette4D (boxFull4D L)) = 96 * L ^ 4 := by
  rw [card_plaquette4D]
  simp [Fin.prod_univ_four, boxFull4D]
  ring

/-- Forward unit lattice shift `x + e_μ` on `Site4D N`. -/
def shiftSite4D {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : Site4D N :=
  Function.update x μ (x μ + 1)

lemma shiftSite4D_comm {N : Fin 4 → ℕ} (x : Site4D N) {μ ν : Fin 4} (hne : μ ≠ ν) :
    shiftSite4D (shiftSite4D x μ) ν = shiftSite4D (shiftSite4D x ν) μ := by
  unfold shiftSite4D
  rw [Function.update_of_ne hne.symm, Function.update_of_ne hne]
  exact Function.update_comm hne (x μ + 1) (x ν + 1) x

/-- Oriented plaquette holonomy `U(x,μ) U(x+e_μ,ν) U(x+e_ν,μ)⁻¹ U(x,ν)⁻¹`. -/
def plaquetteHolonomy4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (p : Plaquette4D N) : G :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Local site gauge transformation `(g • U)(x, μ) = g(x) U(x, μ) g(x + e_μ)⁻¹`. -/
def gaugeTransform4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) : Link4D N → G :=
  fun e ↦ g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹

@[simp]
theorem gaugeTransform4D_one {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G) :
    gaugeTransform4D (1 : Site4D N → G) U = U := by
  ext e
  simp [gaugeTransform4D]

theorem gaugeTransform4D_mul {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g h : Site4D N → G) (U : Link4D N → G) :
    gaugeTransform4D (g * h) U = gaugeTransform4D g (gaugeTransform4D h U) := by
  ext e
  simp [gaugeTransform4D, mul_assoc]

/-- Under a local site gauge transformation `g`, every plaquette holonomy transforms by conjugation
    at its basepoint `x`: `U_p^g = g(x) U_p g(x)⁻¹`. -/
theorem plaquetteHolonomy4D_gaugeTransform {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) (p : Plaquette4D N) :
    plaquetteHolonomy4D (gaugeTransform4D g U) p =
      g p.1 * plaquetteHolonomy4D U p * (g p.1)⁻¹ := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hlt⟩⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  simp only [plaquetteHolonomy4D, gaugeTransform4D]
  rw [shiftSite4D_comm x hne.symm]
  group

/-- Four-dimensional Wilson lattice action `S_β(U) = β * ∑_{p} s(U_p)` for single-plaquette
    class function `s : G → ℝ`. -/
def wilsonAction4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (U : Link4D N → G) : ℝ :=
  β * ∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)

/-- Four-dimensional Wilson Boltzmann weight `exp(S_β(U))`. -/
def wilsonBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (U : Link4D N → G) : ℝ :=
  Real.exp (wilsonAction4D s β U)

/-- Exact local gauge invariance of `wilsonAction4D` (`W = 0`). -/
theorem wilsonAction4D_gauge_invariant {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) (g : Site4D N → G) (U : Link4D N → G) :
    wilsonAction4D s β (gaugeTransform4D g U) = wilsonAction4D s β U := by
  unfold wilsonAction4D
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]

/-- Exact local gauge invariance of `wilsonBoltzmann4D` (`W = 0`). -/
theorem wilsonBoltzmann4D_gauge_invariant {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (β : ℝ) (g : Site4D N → G) (U : Link4D N → G) :
    wilsonBoltzmann4D s β (gaugeTransform4D g U) = wilsonBoltzmann4D s β U := by
  unfold wilsonBoltzmann4D
  rw [wilsonAction4D_gauge_invariant s hs_conj β g U]

theorem wilsonBoltzmann4D_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (β : ℝ) (U : Link4D N → G) :
    0 < wilsonBoltzmann4D s β U :=
  Real.exp_pos _

@[simp]
theorem wilsonBoltzmann4D_beta_zero {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {G : Type*} [Group G]
    (s : G → ℝ) (U : Link4D N → G) :
    wilsonBoltzmann4D s 0 U = 1 := by
  simp [wilsonBoltzmann4D, wilsonAction4D]

end TorusAndGaugeAction4D

/-! ## Section 3. Concrete 4D Product Haar Measure, Gauge Preservation, Positivity & SymBox -/

section LinkHaarAndPartition4D

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Normalized 4D product Haar probability measure `∏_{e ∈ Link4D N} dμ_Haar(U_e)` on the space
    of lattice gauge configurations `Link4D N → G`. -/
def linkHaar4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : Measure (Link4D N → G) :=
  Measure.pi (fun _ : Link4D N ↦ probHaar G)

instance instIsProbabilityMeasureLinkHaar4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    IsProbabilityMeasure (linkHaar4D G N) := by
  unfold linkHaar4D
  infer_instance


omit [T2Space G] [SecondCountableTopology G] in
/-- Named probability-measure witness for `linkHaar4D G N` matching preregistration §1.3. -/
theorem linkHaar4D_isProbabilityMeasure (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    IsProbabilityMeasure (linkHaar4D G N) :=
  inferInstance
omit [T2Space G] [SecondCountableTopology G] in
@[simp]
theorem linkHaar4D_univ (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    linkHaar4D G N Set.univ = 1 :=
  measure_univ

omit [T2Space G] [SecondCountableTopology G] in
/-- Single-link bilateral translation `u ↦ a * u * b` preserves `probHaar G`. -/
lemma measurePreserving_bilateral_mul (a b : G) :
    MeasurePreserving (fun u : G ↦ a * u * b) (probHaar G) (probHaar G) := by
  have hm : Measurable (fun u : G ↦ a * u * b) :=
    (measurable_const_mul a).mul_const b
  refine ⟨hm, ?_⟩
  have hcomp : (fun u : G ↦ a * u * b) = (fun x : G ↦ x * b) ∘ (fun u : G ↦ a * u) := by
    ext u
    simp
  rw [hcomp, ← Measure.map_map (measurable_mul_const b) (measurable_const_mul a),
    probHaar_mul_left G a, probHaar_mul_right G b]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Homeomorphism of `Link4D N → G` induced by a local site gauge transformation `g`. -/
def gaugeHomeomorph4D {N : Fin 4 → ℕ} (g : Site4D N → G) :
    (Link4D N → G) ≃ₜ (Link4D N → G) where
  toFun := gaugeTransform4D g
  invFun := gaugeTransform4D g⁻¹
  left_inv U := by rw [← gaugeTransform4D_mul, inv_mul_cancel, gaugeTransform4D_one]
  right_inv U := by rw [← gaugeTransform4D_mul, mul_inv_cancel, gaugeTransform4D_one]
  continuous_toFun := continuous_pi fun e ↦
    ((continuous_const.mul (continuous_apply e)).mul continuous_const)
  continuous_invFun := continuous_pi fun e ↦
    ((continuous_const.mul (continuous_apply e)).mul continuous_const)

omit [T2Space G] in
/-- **4D Gauge Measure-Preservation (`measurePreserving_gaugeTransform4D`, `W = 0`):**
    Every local site gauge transformation `g : Site4D N → G` preserves the 4D product Haar
    measure `linkHaar4D G N`. -/
theorem measurePreserving_gaugeTransform4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (g : Site4D N → G) :
    MeasurePreserving (gaugeTransform4D g) (linkHaar4D G N) (linkHaar4D G N) := by
  have hmeas : Measurable (gaugeTransform4D g : (Link4D N → G) → (Link4D N → G)) :=
    (gaugeHomeomorph4D G g).continuous.measurable
  refine ⟨hmeas, ?_⟩
  unfold linkHaar4D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (gaugeTransform4D g) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link4D N ↦ (fun u : G ↦ g e.1 * u * (g (shiftSite4D e.1 e.2))⁻¹) ⁻¹' (s e)) := by
    ext U
    simp [gaugeTransform4D]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmp_e := measurePreserving_bilateral_mul G (g e.1) (g (shiftSite4D e.1 e.2))⁻¹
  exact hmp_e.measure_preimage (hs e).nullMeasurableSet

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_plaquetteHolonomy4D {N : Fin 4 → ℕ} (p : Plaquette4D N) :
    Continuous (fun U : Link4D N → G ↦ plaquetteHolonomy4D U p) := by
  unfold plaquetteHolonomy4D
  exact (((continuous_apply (p.1, p.2.1.1)).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
    (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
    (continuous_apply (p.1, p.2.1.2)).inv

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_wilsonBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) :
    Continuous (wilsonBoltzmann4D s β : (Link4D N → G) → ℝ) := by
  unfold wilsonBoltzmann4D wilsonAction4D
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun p _ ↦ hs.comp (continuous_plaquetteHolonomy4D G p)

lemma integrable_continuous_linkHaar4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {E : Type*} [NormedAddCommGroup E] {F : (Link4D N → G) → E} (hF : Continuous F) :
    Integrable F (linkHaar4D G N) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

/-- Four-dimensional Wilson lattice partition function
    `Z_N(β) = ∫_{G^{Link4D N}} exp(β ∑_p s(U_p)) dμ_Haar(U)`. -/
def wilsonPartition4D (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ∫ U : Link4D N → G, wilsonBoltzmann4D s β U ∂(linkHaar4D G N)

omit [T2Space G] [SecondCountableTopology G] in
/-- At `β = 0`, the normalized 4D Wilson partition function equals `1`. -/
@[simp]
theorem wilsonPartition4D_beta_zero (s : G → ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonPartition4D G s 0 N = 1 := by
  simp [wilsonPartition4D]

/-- **Strict Positivity of the 4D Wilson Partition Function (`wilsonPartition4D_pos`, `W = 0`):**
    For every continuous single-plaquette action `s : G → ℝ` on a compact group `G`,
    `0 < wilsonPartition4D G s β N`. -/
theorem wilsonPartition4D_pos {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    0 < wilsonPartition4D G s β N := by
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_wilsonBoltzmann4D G (N := N) hs β).continuousOn
  have hpos_min : 0 < wilsonBoltzmann4D (N := N) s β u₀ := wilsonBoltzmann4D_pos (N := N) s β u₀
  have hle : ∀ U : Link4D N → G, wilsonBoltzmann4D s β u₀ ≤ wilsonBoltzmann4D s β U :=
    fun U ↦ hu₀ (Set.mem_univ U)
  have hint : Integrable (wilsonBoltzmann4D s β) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β)
  have hint_const : Integrable (fun _ : Link4D N → G ↦ wilsonBoltzmann4D s β u₀) (linkHaar4D G N) :=
    integrable_const _
  have hint_le := integral_mono hint_const hint hle
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  exact lt_of_lt_of_le hpos_min hint_le

/-- Two-sided exponential bounds on `wilsonPartition4D` from `|s(u)| ≤ B`. -/
theorem wilsonPartition4D_bounds {s : G → ℝ} (hs : Continuous s) {B : ℝ}
    (hB : ∀ u : G, |s u| ≤ B) (_hB0 : 0 ≤ B) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Real.exp (-|β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ))) ≤ wilsonPartition4D G s β N ∧
      wilsonPartition4D G s β N ≤ Real.exp (|β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ))) := by
  set M : ℝ := |β| * B * (6 * ∏ μ : Fin 4, (N μ : ℝ))
  have hcard : (Fintype.card (Plaquette4D N) : ℝ) = 6 * ∏ μ : Fin 4, (N μ : ℝ) := by
    rw [card_plaquette4D]
    push_cast
    rfl
  have hpt : ∀ U : Link4D N → G,
      Real.exp (-M) ≤ wilsonBoltzmann4D s β U ∧ wilsonBoltzmann4D s β U ≤ Real.exp M := by
    intro U
    have hsum_abs : |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)| ≤
        (6 * ∏ μ : Fin 4, (N μ : ℝ)) * B := by
      calc |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)|
          ≤ ∑ p : Plaquette4D N, |s (plaquetteHolonomy4D U p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : Plaquette4D N, B := Finset.sum_le_sum fun p _ ↦ hB _
        _ = (6 * ∏ μ : Fin 4, (N μ : ℝ)) * B := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hact_abs : |wilsonAction4D s β U| ≤ M := by
      unfold wilsonAction4D
      rw [abs_mul]
      calc |β| * |∑ p : Plaquette4D N, s (plaquetteHolonomy4D U p)|
          ≤ |β| * ((6 * ∏ μ : Fin 4, (N μ : ℝ)) * B) :=
            mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg β)
        _ = M := by ring
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp hact_abs).1,
      Real.exp_le_exp.mpr (abs_le.mp hact_abs).2⟩
  have hint := integrable_continuous_linkHaar4D G (continuous_wilsonBoltzmann4D G (N := N) hs β)
  constructor
  · have h1 := integral_mono (integrable_const (Real.exp (-M))) hint (fun U ↦ (hpt U).1)
    simpa [wilsonPartition4D] using h1
  · have h2 := integral_mono hint (integrable_const (Real.exp M)) (fun U ↦ (hpt U).2)
    simpa [wilsonPartition4D] using h2

/-- Normalized 4D Yang-Mills lattice expectation
    `⟨F⟩_{β, N} = Z_N(β)⁻¹ ∫ wilsonBoltzmann4D s β U * F U dμ_Haar(U)`. -/
def ymExpect4D (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F : (Link4D N → G) → ℝ) : ℝ :=
  (∫ U : Link4D N → G, wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G N)) /
    wilsonPartition4D G s β N

theorem ymExpect4D_one {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ymExpect4D G s β N (fun _ ↦ 1) = 1 := by
  unfold ymExpect4D
  simp only [mul_one]
  exact div_self (wilsonPartition4D_pos G hs β N).ne'

theorem ymExpect4D_sq_nonneg {s : G → ℝ} (hs : Continuous s) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (F : (Link4D N → G) → ℝ) :
    0 ≤ ymExpect4D G s β N (fun U ↦ (F U) ^ 2) := by
  unfold ymExpect4D
  refine div_nonneg ?_ (wilsonPartition4D_pos G hs β N).le
  refine integral_nonneg fun U ↦ ?_
  exact mul_nonneg (wilsonBoltzmann4D_pos s β U).le (sq_nonneg (F U))

omit [T2Space G] in
/-- Gauge-covariant expectation identity: local gauge transformations leave `ymExpect4D` invariant
    for any observable `F`. -/
theorem ymExpect4D_gauge_invariant {s : G → ℝ}
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (F : (Link4D N → G) → ℝ) (g : Site4D N → G) :
    ymExpect4D G s β N (fun U ↦ F (gaugeTransform4D g U)) = ymExpect4D G s β N F := by
  unfold ymExpect4D
  congr 1
  set me := (gaugeHomeomorph4D G (N := N) g).toMeasurableEquiv
  have hmp : MeasurePreserving me (linkHaar4D G N) (linkHaar4D G N) :=
    measurePreserving_gaugeTransform4D G (N := N) g
  conv_rhs =>
    rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  change wilsonBoltzmann4D s β U * F (gaugeTransform4D g U) =
    wilsonBoltzmann4D s β (gaugeTransform4D g U) * F (gaugeTransform4D g U)
  rw [wilsonBoltzmann4D_gauge_invariant s hs_conj β g U]

omit [T2Space G] [SecondCountableTopology G] in
/-- Coordinate projection `(U ↦ U e)` preserves `(linkHaar4D G N, probHaar G)`. -/
lemma measurePreserving_eval_link4D (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (e : Link4D N) :
    MeasurePreserving (fun U : Link4D N → G ↦ U e) (linkHaar4D G N) (probHaar G) := by
  unfold linkHaar4D
  exact MeasureTheory.measurePreserving_eval (fun _ : Link4D N ↦ probHaar G) e

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Trivial unitary 1D representation `1 : G → U(1)`. -/
def trivialContUnitaryRep : ContUnitaryRep G 1 where
  ρ _ := 1
  ρ_one := rfl
  ρ_mul _ _ := (Matrix.mul_one 1).symm
  ρ_unitary _ := by simp
  ρ_cont _ _ := continuous_const

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma trivialContUnitaryRep_isSubspaceIrreducible :
    IsSubspaceIrreducible (trivialContUnitaryRep G) := by
  refine ⟨by decide, fun W _ ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv_ne
      ext i
      fin_cases i
      exact h0
    rw [eq_top_iff]
    intro w _
    have hw : w = (w 0 / v 0) • v := by
      ext i
      fin_cases i
      simp [div_mul_cancel₀ _ hv0]
    rw [hw]
    exact W.smul_mem _ hvW

omit [T2Space G] [SecondCountableTopology G] in
/-- At `β = 0`, any single-link character `U ↦ ‖χ_R(U e)‖^2` of a subspace-irreducible `R` has
    `ymExpect4D = 1`, while its mean `ymExpect4D (Re χ_R)` vanishes for `2 ≤ d` — demonstrating
    strictly positive character variance `1 > 0` on `linkHaar4D`. -/
theorem ymExpect4D_beta_zero_char_variance {d : ℕ} (hd2 : 2 ≤ d)
    (R : ContUnitaryRep G d) (hR : IsSubspaceIrreducible R)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (s : G → ℝ) (e : Link4D N) :
    ymExpect4D G s 0 N (fun U ↦ (R.char (U e)).re) = 0 ∧
      ymExpect4D G s 0 N (fun U ↦ ‖R.char (U e)‖ ^ 2) = 1 := by
  have hmp := measurePreserving_eval_link4D G N e
  have hnequiv : ¬ IsEquivRep R (trivialContUnitaryRep G) := by
    rintro ⟨e_lin, _⟩
    have hcard := LinearEquiv.finrank_eq e_lin
    simp only [Module.finrank_fin_fun] at hcard
    omega
  have horth := schur_subspace_character_orthog R (trivialContUnitaryRep G)
    hR (trivialContUnitaryRep_isSubspaceIrreducible G) hnequiv
  have htriv_char : ∀ g : G, (trivialContUnitaryRep G).char g = 1 := by
    intro g
    simp [ContUnitaryRep.char, trivialContUnitaryRep, Matrix.trace]
  simp_rw [htriv_char, map_one, mul_one] at horth
  constructor
  · unfold ymExpect4D
    rw [wilsonPartition4D_beta_zero, div_one]
    simp only [wilsonBoltzmann4D_beta_zero, one_mul]
    have hsm : AEStronglyMeasurable (fun g : G ↦ (R.char g).re) (probHaar G) :=
      (Complex.continuous_re.comp R.continuous_char).aestronglyMeasurable
    have hsm_map : AEStronglyMeasurable (fun g : G ↦ (R.char g).re)
        (Measure.map (fun U : Link4D N → G ↦ U e) (linkHaar4D G N)) := by
      rwa [hmp.map_eq]
    have hmap := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable hsm_map
    rw [hmp.map_eq] at hmap
    rw [← hmap]
    have hint_c : Integrable R.char (probHaar G) :=
      R.continuous_char.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hre := Complex.reCLM.integral_comp_comm hint_c
    change (∫ x : G, Complex.reCLM (R.char x) ∂probHaar G) = 0
    rw [hre, horth]
    rfl
  · unfold ymExpect4D
    rw [wilsonPartition4D_beta_zero, div_one]
    simp only [wilsonBoltzmann4D_beta_zero, one_mul]
    have hsm2 : AEStronglyMeasurable (fun g : G ↦ ‖R.char g‖ ^ 2) (probHaar G) :=
      ((continuous_norm.comp R.continuous_char).pow 2).aestronglyMeasurable
    have hsm2_map : AEStronglyMeasurable (fun g : G ↦ ‖R.char g‖ ^ 2)
        (Measure.map (fun U : Link4D N → G ↦ U e) (linkHaar4D G N)) := by
      rwa [hmp.map_eq]
    have hmap2 := integral_map (μ := linkHaar4D G N) hmp.measurable.aemeasurable hsm2_map
    rw [hmp.map_eq] at hmap2
    rw [← hmap2]
    exact schur_self_character_norm hR.1 R hR.toIsSchurIrreducible


omit [T2Space G] [SecondCountableTopology G] in
/-- Vanishing single-link character expectation at `β = 0` (`⟨Re χ_R(U_e)⟩_{β=0} = 0`). -/
theorem ymExpect4D_beta_zero_char_zero {d : ℕ} (hd2 : 2 ≤ d)
    (R : ContUnitaryRep G d) (hR : IsSubspaceIrreducible R)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (s : G → ℝ) (e : Link4D N) :
    ymExpect4D G s 0 N (fun U ↦ (R.char (U e)).re) = 0 :=
  (ymExpect4D_beta_zero_char_variance G hd2 R hR N s e).1

omit [T2Space G] [SecondCountableTopology G] in
/-- Unit squared-character expectation at `β = 0` (`⟨‖χ_R(U_e)‖^2⟩_{β=0} = 1 > 0`). -/
theorem ymExpect4D_beta_zero_char_normSq_one {d : ℕ} (hd2 : 2 ≤ d)
    (R : ContUnitaryRep G d) (hR : IsSubspaceIrreducible R)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (s : G → ℝ) (e : Link4D N) :
    ymExpect4D G s 0 N (fun U ↦ ‖R.char (U e)‖ ^ 2) = 1 :=
  (ymExpect4D_beta_zero_char_variance G hd2 R hR N s e).2
/-! ### Hypercubic Axis-Permutation Symmetry `(H2)` (`SwapDefectSpine.SymBox`) -/

/-- Permuting unordered 4D plane indices `{ pq : Fin 4 × Fin 4 // pq.1 < pq.2 }` under
    `σ : Equiv.Perm (Fin 4)`. -/
def permPlane4D (σ : Equiv.Perm (Fin 4)) :
    { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } ≃ { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } where
  toFun pq :=
    if h : σ pq.1.1 < σ pq.1.2 then
      ⟨(σ pq.1.1, σ pq.1.2), h⟩
    else
      ⟨(σ pq.1.2, σ pq.1.1), lt_of_le_of_ne (not_lt.mp h)
        (fun heq ↦ (ne_of_lt pq.2) (σ.injective heq.symm))⟩
  invFun pq :=
    if h : σ.symm pq.1.1 < σ.symm pq.1.2 then
      ⟨(σ.symm pq.1.1, σ.symm pq.1.2), h⟩
    else
      ⟨(σ.symm pq.1.2, σ.symm pq.1.1), lt_of_le_of_ne (not_lt.mp h)
        (fun heq ↦ (ne_of_lt pq.2) (σ.symm.injective heq.symm))⟩
  left_inv pq := by
    rcases pq with ⟨⟨a, b⟩, hab⟩
    by_cases h : σ a < σ b
    · simp [h, hab]
    · have hnot : ¬ (b < a) := not_lt.mpr (le_of_lt hab)
      simp [h, hnot]
  right_inv pq := by
    rcases pq with ⟨⟨a, b⟩, hab⟩
    by_cases h : σ.symm a < σ.symm b
    · simp [h, hab]
    · have hnot : ¬ (b < a) := not_lt.mpr (le_of_lt hab)
      simp [h, hnot]

/-- Pullback of sites along an axis permutation `σ : Equiv.Perm (Fin 4)` without casts. -/
def permSitePull {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) :
    Site4D N ≃ Site4D (N ∘ σ) :=
  (Equiv.piCongrLeft (fun μ ↦ ZMod (N μ)) σ).symm

lemma permSitePull_apply {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    (y : Site4D N) (a : Fin 4) :
    permSitePull σ y a = y (σ a) := rfl

lemma permSitePull_shift {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    (y : Site4D N) (a : Fin 4) :
    permSitePull σ (shiftSite4D y (σ a)) = shiftSite4D (permSitePull σ y) a := by
  ext b
  by_cases hba : b = a
  · subst hba
    simp [permSitePull_apply, shiftSite4D]
  · have hσ : σ b ≠ σ a := fun heq ↦ hba (σ.injective heq)
    simp [permSitePull_apply, shiftSite4D, hba, hσ]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
/-- Measurable equivalence of link configurations `Link4D (N ∘ σ) → G ≃ᵐ Link4D N → G`. -/
def permLinkConfig {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) :
    (Link4D (N ∘ σ) → G) ≃ᵐ (Link4D N → G) :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D N ↦ G)
    ((permSitePull (N := N) σ).symm.prodCongr σ)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [BorelSpace G] in
lemma permLinkConfig_apply {N : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4))
    (U : Link4D (N ∘ σ) → G) (y : Site4D N) (a : Fin 4) :
    permLinkConfig G σ U (y, σ a) = U (permSitePull σ y, a) := by
  unfold permLinkConfig
  set e : Link4D (N ∘ σ) ≃ Link4D N := (permSitePull (N := N) σ).symm.prodCongr σ
  have he : (y, σ a) = e (permSitePull σ y, a) := by
    simp [e]
  rw [he]
  change Equiv.piCongrLeft (fun _ : Link4D N ↦ G) e U (e (permSitePull σ y, a)) = _
  exact Equiv.piCongrLeft_apply_apply (fun _ : Link4D N ↦ G) e U (permSitePull σ y, a)

omit [T2Space G] [SecondCountableTopology G] in
/-- **Axis-Permutation Invariance of `wilsonPartition4D` (`wilsonPartition4D_perm_axes`, `W = 0`):**
    For any inversion-symmetric single-plaquette weight (`s u⁻¹ = s u`), permuting
    the four torus side lengths `N ∘ σ` leaves `wilsonPartition4D` unchanged. -/
theorem wilsonPartition4D_perm_axes {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (σ : Equiv.Perm (Fin 4)) :
    letI : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
    wilsonPartition4D G s β (N ∘ σ) = wilsonPartition4D G s β N := by
  let _ : ∀ μ, NeZero ((N ∘ σ) μ) := fun μ ↦ inferInstanceAs (NeZero (N (σ μ)))
  set me := permLinkConfig G (N := N) σ
  have hmp : MeasurePreserving me (linkHaar4D G (N ∘ σ)) (linkHaar4D G N) := by
    unfold linkHaar4D me permLinkConfig
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D N ↦ probHaar G)
      ((permSitePull (N := N) σ).symm.prodCongr σ)
  have hact_eq : ∀ U : Link4D (N ∘ σ) → G,
      wilsonBoltzmann4D s β (me U) = wilsonBoltzmann4D s β U := by
    intro U
    unfold wilsonBoltzmann4D wilsonAction4D
    congr 2
    set ePlaq : Plaquette4D (N ∘ σ) ≃ Plaquette4D N :=
      (permSitePull (N := N) σ).symm.prodCongr (permPlane4D σ)
    rw [← Equiv.sum_comp ePlaq (fun p : Plaquette4D N ↦
      s (plaquetteHolonomy4D (me U) p))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    set y : Site4D N := (permSitePull (N := N) σ).symm x
    have hyx : permSitePull σ y = x := (permSitePull (N := N) σ).apply_symm_apply x
    by_cases hlt : σ a < σ b
    · have he : ePlaq (x, ⟨(a, b), hab⟩) = (y, ⟨(σ a, σ b), hlt⟩) := by
        simp [ePlaq, permPlane4D, hlt, y]
      rw [he]
      simp only [plaquetteHolonomy4D, me]
      rw [permLinkConfig_apply G σ U y a,
        permLinkConfig_apply G σ U (shiftSite4D y (σ a)) b,
        permLinkConfig_apply G σ U (shiftSite4D y (σ b)) a,
        permLinkConfig_apply G σ U y b,
        permSitePull_shift σ y a, permSitePull_shift σ y b, hyx]
    · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
        (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
      have he : ePlaq (x, ⟨(a, b), hab⟩) = (y, ⟨(σ b, σ a), hgt⟩) := by
        simp [ePlaq, permPlane4D, hlt, y]
      rw [he]
      simp only [plaquetteHolonomy4D, me]
      rw [permLinkConfig_apply G σ U y b,
        permLinkConfig_apply G σ U (shiftSite4D y (σ b)) a,
        permLinkConfig_apply G σ U (shiftSite4D y (σ a)) b,
        permLinkConfig_apply G σ U y a,
        permSitePull_shift σ y b, permSitePull_shift σ y a, hyx]
      have hinv_hol : U (x, b) * U (shiftSite4D x b, a) *
            (U (shiftSite4D x a, b))⁻¹ * (U (x, a))⁻¹ =
          (U (x, a) * U (shiftSite4D x a, b) *
            (U (shiftSite4D x b, a))⁻¹ * (U (x, b))⁻¹)⁻¹ := by
        group
      rw [hinv_hol, hs_inv]
  unfold wilsonPartition4D
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (hact_eq U).symm)

omit [T2Space G] [SecondCountableTopology G] in
/-- **Dyadic Box Permutation Symmetry `(H2)` (`symBox_log_wilsonPartition4D`, `W = 0`):**
    Discharges `SwapDefectSpine.SymBox` directly on the 4D Haar Wilson log-partition function
    `b ↦ log Z(2^{b_0}, 2^{b_1}, 2^{b_2}, 2^{b_3})`. -/
theorem symBox_log_wilsonPartition4D {s : G → ℝ} (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) :
    letI : ∀ (b : SwapDefectSpine.Box 4) (μ : Fin 4), NeZero (2 ^ (b μ)) :=
      fun b μ ↦ ⟨pow_ne_zero (b μ) two_ne_zero⟩
    SwapDefectSpine.SymBox (fun b : SwapDefectSpine.Box 4 ↦
      Real.log (wilsonPartition4D G s β (fun μ ↦ 2 ^ (b μ)))) := by
  let _ : ∀ (b : SwapDefectSpine.Box 4) (μ : Fin 4), NeZero (2 ^ (b μ)) :=
    fun b μ ↦ ⟨pow_ne_zero (b μ) two_ne_zero⟩
  intro σ b
  refine congrArg Real.log ?_
  exact wilsonPartition4D_perm_axes G hs_inv β (fun μ ↦ 2 ^ (b μ)) σ

end LinkHaarAndPartition4D

/-! ## Section 4A. Concrete 4D Swap Defect & Unconditional Transfer-Matrix `InterfaceICrit` -/

section SwapDefect4DDef

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Concrete 4D Swap Defect (`swapDefect4D`):**
    Replaces the uninterpreted symbol `A : ℝ → ℕ → ℝ` of `MassGapChain.lean` with the concrete
    4D Haar path-integral log-partition defect
    `2 log Z_{G, s}(max β 0; L, 2L, 2L, 2L) - log Z_{G, s}(max β 0; 2L, 2L, 2L, 2L)` for `0 < L`
    (`0` at `L = 0`), coinciding with `2 log Z_half(β) - log Z_full(β)` for every `β ≥ 0`. -/
def swapDefect4D (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    2 * Real.log (wilsonPartition4D G s (max β 0) (boxHalf4D L)) -
      Real.log (wilsonPartition4D G s (max β 0) (boxFull4D L))
  else 0

omit [T2Space G] [SecondCountableTopology G] in
/-- At `β = 0`, `swapDefect4D` vanishes identically for every `L : ℕ`. -/
@[simp]
theorem swapDefect4D_beta_zero (s : G → ℝ) (L : ℕ) :
    swapDefect4D G s 0 L = 0 := by
  unfold swapDefect4D
  split_ifs with hL
  · let _ : NeZero L := ⟨hL.ne'⟩
    simp
  · rfl

omit [T2Space G] [SecondCountableTopology G] in
/-- On physical couplings `0 ≤ β`, `swapDefect4D` equals the unclamped 4D log-partition swap defect. -/
theorem swapDefect4D_of_nonneg (s : G → ℝ) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 0 < L) :
    letI : NeZero L := ⟨hL.ne'⟩
    swapDefect4D G s β L =
      2 * Real.log (wilsonPartition4D G s β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G s β (boxFull4D L)) := by
  unfold swapDefect4D
  simp [hL, max_eq_left hβ]

end SwapDefect4DDef
section FinitePiHelpers

def prodCurryEquiv (α β G : Type*) [MeasurableSpace G] :
    (α → β → G) ≃ᵐ (α × β → G) where
  toFun f p := f p.1 p.2
  invFun g a b := g (a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun (p : α × β) ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := measurable_pi_iff.mpr fun (a : α) ↦
    measurable_pi_iff.mpr fun (b : β) ↦ measurable_pi_apply (a, b)

@[simp] lemma prodCurryEquiv_apply {α β G : Type*} [MeasurableSpace G]
    (f : α → β → G) (p : α × β) :
    prodCurryEquiv α β G f p = f p.1 p.2 := rfl

lemma measurePreserving_prodCurryEquiv {α β G : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ] :
    MeasurePreserving (prodCurryEquiv α β G)
      (Measure.pi fun _ : α ↦ Measure.pi fun _ : β ↦ μ)
      (Measure.pi fun _ : α × β ↦ μ) where
  measurable := (prodCurryEquiv α β G).measurable
  map_eq := by
    let e := prodCurryEquiv α β G
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun a : α ↦ Set.univ.pi (fun b : β ↦ s (a, b))) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, e, prodCurryEquiv_apply, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : α × β ↦ μ (s p))).symm

lemma integral_fin_pi_prod {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (f : Fin n → X → ℝ), (∀ i, Continuous (f i)) →
      (∫ x : Fin n → X, (∏ i : Fin n, f i (x i)) ∂(Measure.pi fun _ : Fin n ↦ μ)) =
        ∏ i : Fin n, ∫ y : X, f i y ∂μ
  | 0, f, _ => by
    simp
  | n + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0
    have hmp : MeasurePreserving e.symm
        (μ.prod (Measure.pi fun _ : Fin n ↦ μ))
        (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
    rw [← hmp.map_eq, e.symm.measurableEmbedding.integral_map]
    let gtail : (Fin n → X) → ℝ := fun g ↦ ∏ j : Fin n, f j.succ (g j)
    have hfun : (fun p : X × (Fin n → X) ↦ ∏ i : Fin (n + 1), f i (e.symm p i)) =
        fun p : X × (Fin n → X) ↦ (f 0 p.1) * gtail p.2 := by
      ext ⟨y, g⟩
      rw [Fin.prod_univ_succ]
      simp [e, gtail, MeasurableEquiv.piFinSuccAbove]
    rw [hfun, MeasureTheory.integral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin n ↦ μ)
        (f 0) gtail,
      integral_fin_pi_prod μ n (fun j ↦ f j.succ) (fun j ↦ hf j.succ)]
    exact (Fin.prod_univ_succ (fun i : Fin (n + 1) ↦ ∫ y : X, f i y ∂μ)).symm

lemma continuous_integral_compact {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ]
    (F : X → Y → ℝ) (hF : Continuous (fun p : X × Y ↦ F p.1 p.2)) :
    Continuous (fun x : X ↦ ∫ y : Y, F x y ∂μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact continuous_of_dominated (bound := fun _ ↦ C)
    (fun x ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x ↦ Filter.Eventually.of_forall fun y ↦ hC (x, y) (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun y ↦ hF.comp (continuous_id.prodMk continuous_const))

lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (le_trans ha0 hag)

lemma integral_fintype_pi_prod {ι X : Type*} [Fintype ι] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (f : ι → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∫ x : ι → X, (∏ i : ι, f i (x i)) ∂(Measure.pi fun _ : ι ↦ μ)) =
      ∏ i : ι, ∫ y : X, f i y ∂μ := by
  classical
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let me : (Fin (Fintype.card ι) → X) ≃ᵐ (ι → X) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ X) σ.symm
  have hmp : MeasurePreserving me
      (Measure.pi fun _ : Fin (Fintype.card ι) ↦ μ)
      (Measure.pi fun _ : ι ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ μ) σ.symm
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  have hrew : (fun g : Fin (Fintype.card ι) → X ↦ ∏ i : ι, f i (me g i)) =
      fun g : Fin (Fintype.card ι) → X ↦ ∏ k : Fin (Fintype.card ι), f (σ.symm k) (g k) := by
    ext g
    rw [← σ.symm.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    change f (σ.symm k) (Equiv.piCongrLeft (fun _ : ι ↦ X) σ.symm g (σ.symm k)) = _
    rw [Equiv.piCongrLeft_apply_apply]
  rw [hrew, integral_fin_pi_prod μ (Fintype.card ι) (fun k ↦ f (σ.symm k)) (fun k ↦ hf (σ.symm k)),
    ← σ.symm.prod_comp]

end FinitePiHelpers

section MatrixTraceCycle

def consFin {m : ℕ} {I : Type*} (i₀ : I) (g : Fin m → I) : Fin (m + 1) → I :=
  @Fin.cons m (fun _ ↦ I) i₀ g

def snocFin {m : ℕ} {I : Type*} (g : Fin m → I) (x : I) : Fin (m + 1) → I :=
  @Fin.snoc m (fun _ ↦ I) g x

@[simp] lemma consFin_zero {m : ℕ} {I : Type*} (i₀ : I) (g : Fin m → I) :
    consFin i₀ g 0 = i₀ := rfl

@[simp] lemma consFin_succ {m : ℕ} {I : Type*} (i₀ : I) (g : Fin m → I) (k : Fin m) :
    consFin i₀ g k.succ = g k := rfl

@[simp] lemma snocFin_castSucc {m : ℕ} {I : Type*} (g : Fin m → I) (x : I) (k : Fin m) :
    snocFin g x k.castSucc = g k := by
  simp [snocFin]

@[simp] lemma snocFin_last {m : ℕ} {I : Type*} (g : Fin m → I) (x : I) :
    snocFin g x (Fin.last m) = x := by
  simp [snocFin]

lemma matrix_pow_apply_eq_sum_chains {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℝ) :
    ∀ (m : ℕ) (i₀ j : I),
      (T ^ (m + 1)) i₀ j =
        ∑ g : Fin m → I,
          (∏ k : Fin m, T (consFin i₀ g k.castSucc) (consFin i₀ g k.succ)) *
            T (consFin i₀ g (Fin.last m)) j
  | 0, i₀, j => by
    simp
  | m + 1, i₀, j => by
    rw [pow_succ, Matrix.mul_apply]
    have ih := fun x : I ↦ matrix_pow_apply_eq_sum_chains T m i₀ x
    simp_rw [ih, Finset.sum_mul]
    rw [Finset.sum_comm]
    let eqv : (Fin m → I) × I ≃ (Fin (m + 1) → I) :=
      { toFun := fun gx ↦ snocFin gx.1 gx.2
        invFun := fun h ↦ (Fin.init h, h (Fin.last m))
        left_inv := fun ⟨g, x⟩ ↦
          Prod.ext (by ext k; simp [snocFin, Fin.init]) (snocFin_last g x)
        right_inv := fun h ↦ Fin.snoc_init_self h }
    rw [← Fintype.sum_prod_type', ← eqv.sum_comp]
    refine Finset.sum_congr rfl fun ⟨g, x⟩ _ ↦ ?_
    have heqv_app : eqv (g, x) = snocFin g x := rfl
    simp only [heqv_app]
    have hcons : consFin i₀ (snocFin g x) = snocFin (consFin i₀ g) x := by
      ext r
      refine Fin.cases ?_ (fun s ↦ ?_) r
      · simp [consFin, snocFin]
      · refine Fin.lastCases ?_ (fun t ↦ ?_) s
        · have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl
          rw [consFin_succ, snocFin_last, hl, snocFin_last]
        · have hts : t.castSucc.succ = t.succ.castSucc := by ext; simp
          rw [consFin_succ, snocFin_castSucc, hts, snocFin_castSucc, consFin_succ]
    rw [hcons, Fin.prod_univ_castSucc]
    have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hsucc_last, snocFin_last, snocFin_castSucc]
    have hprod_eq :
        (∏ i : Fin m, T (snocFin (consFin i₀ g) x i.castSucc.castSucc)
          (snocFin (consFin i₀ g) x i.castSucc.succ)) =
        ∏ k : Fin m, T (consFin i₀ g k.castSucc) (consFin i₀ g k.succ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hc1 : snocFin (consFin i₀ g) x k.castSucc.castSucc =
          consFin i₀ g k.castSucc := snocFin_castSucc _ _ _
      have heq_succ : k.castSucc.succ = k.succ.castSucc := by
        ext; simp
      have hc2 : snocFin (consFin i₀ g) x k.castSucc.succ =
          consFin i₀ g k.succ := by
        rw [heq_succ, snocFin_castSucc]
      rw [hc1, hc2]
    rw [hprod_eq]

lemma matrix_trace_pow_succ_eq_sum_zmod_cycles {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℝ) (m : ℕ) :
    (T ^ (m + 1)).trace =
      ∑ f : ZMod (m + 1) → I, ∏ t : ZMod (m + 1), T (f t) (f (t + 1)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [matrix_pow_apply_eq_sum_chains T m]
  rw [← Fintype.sum_prod_type']
  let zeqv : Fin (m + 1) ≃ ZMod (m + 1) :=
    { toFun := fun r ↦ (r.1 : ZMod (m + 1))
      invFun := fun t ↦ ⟨ZMod.val t, ZMod.val_lt t⟩
      left_inv := fun r ↦ by
        ext
        dsimp only
        rw [ZMod.val_natCast]
        exact Nat.mod_eq_of_lt r.2
      right_inv := fun t ↦ ZMod.natCast_zmod_val t }
  let eqv : I × (Fin m → I) ≃ (ZMod (m + 1) → I) :=
    { toFun := fun ig t ↦ consFin ig.1 ig.2 (zeqv.symm t)
      invFun := fun f ↦ (f (zeqv 0), fun k ↦ f (zeqv k.succ))
      left_inv := fun ⟨i₀, g⟩ ↦
        Prod.ext (by simp) (by ext k; simp)
      right_inv := fun f ↦ by
        ext t
        obtain ⟨r, rfl⟩ := zeqv.surjective t
        simp only [Equiv.symm_apply_apply]
        exact Fin.cases (by simp) (fun k ↦ by simp) r }
  rw [← eqv.sum_comp]
  refine Finset.sum_congr rfl fun ⟨i₀, g⟩ _ ↦ ?_
  have heqv_app : ∀ t : ZMod (m + 1), eqv (i₀, g) t = consFin i₀ g (zeqv.symm t) := fun _ ↦ rfl
  have hprod_eqv : (∏ t : ZMod (m + 1), T (eqv (i₀, g) t) (eqv (i₀, g) (t + 1))) =
      ∏ t : ZMod (m + 1), T (consFin i₀ g (zeqv.symm t)) (consFin i₀ g (zeqv.symm (t + 1))) :=
    Finset.prod_congr rfl fun t _ ↦ by rw [heqv_app, heqv_app]
  dsimp only [Function.comp_apply]
  rw [hprod_eqv, ← Equiv.prod_comp zeqv, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Equiv.symm_apply_apply]
    have hk1 : zeqv.symm (zeqv k.castSucc + 1) = k.succ := by
      apply zeqv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [zeqv]
      change ((k.1 : ZMod (m + 1)) + 1) = ((k.1 + 1 : ℕ) : ZMod (m + 1))
      push_cast
      rfl
    rw [hk1]
  · rw [Equiv.symm_apply_apply]
    have hlast : zeqv.symm (zeqv (Fin.last m) + 1) = 0 := by
      apply zeqv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [zeqv]
      change ((m : ZMod (m + 1)) + 1) = ((0 : ℕ) : ZMod (m + 1))
      have hm1 : ((m : ZMod (m + 1)) + 1) = ((m + 1 : ℕ) : ZMod (m + 1)) := by
        push_cast; rfl
      rw [hm1, ZMod.natCast_self, Nat.cast_zero]
    rw [hlast, consFin_zero]

end MatrixTraceCycle

section CharTransferMatrix

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Real part of the representation character `g ↦ (R.char g).re`. -/
def charPlaq {d : ℕ} (R : ContUnitaryRep G d) (g : G) : ℝ :=
  (R.char g).re

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_charPlaq {d : ℕ} (R : ContUnitaryRep G d) :
    Continuous (charPlaq G R) :=
  Complex.continuous_re.comp R.continuous_char

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma ρ_inv_eq_conjTranspose {d : ℕ} (R : ContUnitaryRep G d) (u : G) :
    R.ρ u⁻¹ = (R.ρ u)ᴴ := by
  calc R.ρ u⁻¹ = R.ρ u⁻¹ * (R.ρ u * (R.ρ u)ᴴ) := by rw [R.ρ_unitary u, Matrix.mul_one]
    _ = (R.ρ u⁻¹ * R.ρ u) * (R.ρ u)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (R.ρ u)ᴴ := by rw [← R.ρ_mul, inv_mul_cancel, R.ρ_one, Matrix.one_mul]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma charPlaq_conj {d : ℕ} (R : ContUnitaryRep G d) (h u : G) :
    charPlaq G R (h * u * h⁻¹) = charPlaq G R u := by
  unfold charPlaq ContUnitaryRep.char
  rw [R.ρ_mul, R.ρ_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← R.ρ_mul,
    inv_mul_cancel, R.ρ_one, Matrix.one_mul]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma charPlaq_inv {d : ℕ} (R : ContUnitaryRep G d) (u : G) :
    charPlaq G R u⁻¹ = charPlaq G R u := by
  unfold charPlaq ContUnitaryRep.char
  rw [ρ_inv_eq_conjTranspose G R u, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma abs_charPlaq_le_dim {d : ℕ} (R : ContUnitaryRep G d) (g : G) :
    |charPlaq G R g| ≤ (d : ℝ) := by
  have hentry : ∀ i : Fin d, |(R.ρ g i i).re| ≤ 1 := by
    intro i
    have hdiag := congrFun (congrFun (R.ρ_unitary g) i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hre := congrArg Complex.re hdiag
    rw [Complex.re_sum, Complex.one_re] at hre
    have hnorm : ∀ k : Fin d, (R.ρ g i k * star (R.ρ g i k)).re = ‖R.ρ g i k‖ ^ 2 := fun k ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp_rw [hnorm] at hre
    have hle_sum : ‖R.ρ g i i‖ ^ 2 ≤ ∑ k : Fin d, ‖R.ρ g i k‖ ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖R.ρ g i k‖) (Finset.mem_univ i)
    have hsq1 : ‖R.ρ g i i‖ ^ 2 ≤ 1 := hle_sum.trans_eq hre
    have hnorm1 : ‖R.ρ g i i‖ ≤ 1 := by nlinarith [norm_nonneg (R.ρ g i i)]
    exact (Complex.abs_re_le_norm (R.ρ g i i)).trans hnorm1
  unfold charPlaq ContUnitaryRep.char Matrix.trace
  simp only [Matrix.diag_apply, Complex.re_sum]
  calc |∑ i : Fin d, (R.ρ g i i).re|
      ≤ ∑ i : Fin d, |(R.ρ g i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hentry i
    _ = (d : ℝ) := by simp

/-- Strictly positive shifted character weight `(d : ℝ) + 1 + charPlaq G R g ∈ [1, 2d + 1]`. -/
def shiftedChar {d : ℕ} (R : ContUnitaryRep G d) (g : G) : ℝ :=
  (d : ℝ) + 1 + charPlaq G R g

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma shiftedChar_bounds {d : ℕ} (R : ContUnitaryRep G d) (g : G) :
    1 ≤ shiftedChar G R g ∧ shiftedChar G R g ≤ 2 * (d : ℝ) + 1 := by
  have habs := abs_le.mp (abs_charPlaq_le_dim G R g)
  unfold shiftedChar
  exact ⟨by linarith, by linarith⟩

/-- Finite mode alphabet factoring `shiftedChar G R (w * u⁻¹)` into a positive sum of products. -/
def BaseMode (d : ℕ) : Type :=
  Unit ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d)

instance instFintypeBaseMode (d : ℕ) : Fintype (BaseMode d) := by
  unfold BaseMode; infer_instance

def baseModeFn {d : ℕ} (R : ContUnitaryRep G d) : BaseMode d → G → ℝ
  | Sum.inl _ => fun _ ↦ 1
  | Sum.inr (Sum.inl _) => fun _ ↦ 1
  | Sum.inr (Sum.inr (Sum.inl ij)) => fun g ↦ (R.ρ g ij.1 ij.2).re
  | Sum.inr (Sum.inr (Sum.inr ij)) => fun g ↦ (R.ρ g ij.1 ij.2).im

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_baseModeFn {d : ℕ} (R : ContUnitaryRep G d) (α : BaseMode d) :
    Continuous (baseModeFn G R α) := by
  rcases α with _ | _ | ij | ij
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_re.comp (R.ρ_cont ij.1 ij.2)
  · exact Complex.continuous_im.comp (R.ρ_cont ij.1 ij.2)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma shiftedChar_mul_inv_eq_sum {d : ℕ} (R : ContUnitaryRep G d) (w u : G) :
    shiftedChar G R (w * u⁻¹) = ∑ α : BaseMode d, baseModeFn G R α w * baseModeFn G R α u := by
  have heqv : (∑ α : BaseMode d, baseModeFn G R α w * baseModeFn G R α u) =
      ∑ α : Unit ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d),
        baseModeFn G R α w * baseModeFn G R α u := rfl
  rw [heqv]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, baseModeFn]
  have h1 : (∑ _x : Fin d, (1 : ℝ) * 1) = (d : ℝ) := by simp
  have hchar : charPlaq G R (w * u⁻¹) =
      (∑ i : Fin d, ∑ j : Fin d, (R.ρ w i j).re * (R.ρ u i j).re) +
      (∑ i : Fin d, ∑ j : Fin d, (R.ρ w i j).im * (R.ρ u i j).im) := by
    unfold charPlaq ContUnitaryRep.char Matrix.trace
    rw [R.ρ_mul, ρ_inv_eq_conjTranspose G R u]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  unfold shiftedChar
  rw [h1, hchar]
  ring

/-- Degree-`K` Taylor polynomial of `exp(β * shiftedChar G R g)`. -/
def wPoly {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (g : G) : ℝ :=
  ∑ n ∈ Finset.range (K + 1), (β * shiftedChar G R g) ^ n / (n.factorial : ℝ)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_wPoly {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) :
    Continuous (wPoly G R β K) := by
  unfold wPoly shiftedChar
  exact continuous_finsetSum (Finset.range (K + 1)) fun n _ ↦
    (((continuous_const.mul (continuous_const.add (continuous_charPlaq G R))).pow n).div_const _)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma wPoly_conj {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (h u : G) :
    wPoly G R β K (h * u * h⁻¹) = wPoly G R β K u := by
  unfold wPoly shiftedChar
  rw [charPlaq_conj G R h u]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma wPoly_bounds {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (g : G) :
    1 ≤ wPoly G R β K g ∧ wPoly G R β K g ≤ Real.exp (β * (2 * (d : ℝ) + 1)) := by
  obtain ⟨hlow, hhigh⟩ := shiftedChar_bounds G R g
  have hx0 : 0 ≤ β * shiftedChar G R g := mul_nonneg hβ (by linarith)
  have hxh : β * shiftedChar G R g ≤ β * (2 * (d : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hhigh hβ
  constructor
  · unfold wPoly
    rw [Finset.sum_range_succ']
    have htail : 0 ≤ ∑ k ∈ Finset.range K,
        (β * shiftedChar G R g) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hx0 _) (Nat.cast_nonneg _)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    linarith
  · calc wPoly G R β K g
        ≤ Real.exp (β * shiftedChar G R g) := Real.sum_le_exp_of_nonneg hx0 (K + 1)
      _ ≤ Real.exp (β * (2 * (d : ℝ) + 1)) := Real.exp_le_exp.mpr hxh

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma tendsto_wPoly {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (g : G) :
    Tendsto (fun K : ℕ ↦ wPoly G R β K g) atTop
      (𝓝 (Real.exp (β * shiftedChar G R g))) := by
  have hhas : HasSum (fun n : ℕ ↦ (β * shiftedChar G R g) ^ n / (n.factorial : ℝ))
      (Real.exp (β * shiftedChar G R g)) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_inv_mul] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (β * shiftedChar G R g)
  exact hhas.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- Finite polynomial mode alphabet of degree `≤ K`. -/
structure PolyMode (d K : ℕ) : Type where
  deg : Fin (K + 1)
  modes : Fin deg.1 → BaseMode d

def polyModeEquivSigma (d K : ℕ) :
    PolyMode d K ≃ Σ n : Fin (K + 1), (Fin n.1 → BaseMode d) where
  toFun γ := ⟨γ.deg, γ.modes⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma polyModeEquivSigma_symm_apply (d K : ℕ)
    (s : Σ n : Fin (K + 1), (Fin n.1 → BaseMode d)) :
    (polyModeEquivSigma d K).symm s = ⟨s.1, s.2⟩ := rfl

instance instFintypePolyMode (d K : ℕ) : Fintype (PolyMode d K) :=
  Fintype.ofEquiv _ (polyModeEquivSigma d K).symm

instance instInhabitedPolyMode (d K : ℕ) : Inhabited (PolyMode d K) :=
  ⟨⟨⟨0, Nat.zero_lt_succ K⟩, fun r ↦ Fin.elim0 r⟩⟩

def polyModeFn {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (γ : PolyMode d K) (g : G) : ℝ :=
  Real.sqrt (β ^ γ.deg.1 / (γ.deg.1.factorial : ℝ)) *
    ∏ r : Fin γ.deg.1, baseModeFn G R (γ.modes r) g

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_polyModeFn {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (γ : PolyMode d K) :
    Continuous (polyModeFn G R β γ) :=
  continuous_const.mul (continuous_finsetProd _ fun r _ ↦ continuous_baseModeFn G R (γ.modes r))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma wPoly_mul_inv_eq_sum {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (w u : G) :
    wPoly G R β K (w * u⁻¹) =
      ∑ γ : PolyMode d K, polyModeFn G R β γ w * polyModeFn G R β γ u := by
  rw [← (polyModeEquivSigma d K).symm.sum_comp, Fintype.sum_sigma]
  simp only [polyModeEquivSigma_symm_apply]
  have hterm : ∀ n : Fin (K + 1),
      (∑ f : Fin n.1 → BaseMode d,
        polyModeFn G R β ⟨n, f⟩ w * polyModeFn G R β ⟨n, f⟩ u) =
      (β * shiftedChar G R (w * u⁻¹)) ^ n.1 / (n.1.factorial : ℝ) := by
    intro n
    have hcoef_nn : 0 ≤ β ^ n.1 / (n.1.factorial : ℝ) :=
      div_nonneg (pow_nonneg hβ n.1) (Nat.cast_nonneg _)
    have hsq : Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) *
        Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) =
        β ^ n.1 / (n.1.factorial : ℝ) := Real.mul_self_sqrt hcoef_nn
    have hprod_rw : ∀ f : Fin n.1 → BaseMode d,
        polyModeFn G R β ⟨n, f⟩ w * polyModeFn G R β ⟨n, f⟩ u =
        (β ^ n.1 / (n.1.factorial : ℝ)) *
          ∏ r : Fin n.1, (baseModeFn G R (f r) w * baseModeFn G R (f r) u) := by
      intro f
      unfold polyModeFn
      dsimp only
      calc (Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) * ∏ r : Fin n.1, baseModeFn G R (f r) w) *
            (Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) * ∏ r : Fin n.1, baseModeFn G R (f r) u)
          = (Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ)) *
              Real.sqrt (β ^ n.1 / (n.1.factorial : ℝ))) *
            ((∏ r : Fin n.1, baseModeFn G R (f r) w) *
              (∏ r : Fin n.1, baseModeFn G R (f r) u)) := by ring
        _ = (β ^ n.1 / (n.1.factorial : ℝ)) *
            ∏ r : Fin n.1, (baseModeFn G R (f r) w * baseModeFn G R (f r) u) := by
            rw [hsq, Finset.prod_mul_distrib]
    simp_rw [hprod_rw, ← Finset.mul_sum]
    have hfub : (∑ f : Fin n.1 → BaseMode d,
        ∏ r : Fin n.1, (baseModeFn G R (f r) w * baseModeFn G R (f r) u)) =
        (shiftedChar G R (w * u⁻¹)) ^ n.1 := by
      rw [← Fintype.prod_sum (f := fun (_ : Fin n.1) (α : BaseMode d) ↦
        baseModeFn G R α w * baseModeFn G R α u)]
      simp_rw [← shiftedChar_mul_inv_eq_sum G R w u]
      simp
    rw [hfub, mul_pow]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
    (β * shiftedChar G R (w * u⁻¹)) ^ m / (m.factorial : ℝ)) (K + 1)]
  rfl

/-! ### 3D Spatial Slice Kinematics and Symmetric Finite-Rank Gram Transfer Matrix -/

abbrev Site3D (M : Fin 3 → ℕ) : Type := (a : Fin 3) → ZMod (M a)
abbrev Link3D (M : Fin 3 → ℕ) : Type := Site3D M × Fin 3
abbrev Plaquette3D (M : Fin 3 → ℕ) : Type :=
  Site3D M × { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }

def shiftSite3D {M : Fin 3 → ℕ} (x : Site3D M) (a : Fin 3) : Site3D M :=
  Function.update x a (x a + 1)

lemma shiftSite3D_comm {M : Fin 3 → ℕ} (x : Site3D M) {a b : Fin 3} (hne : a ≠ b) :
    shiftSite3D (shiftSite3D x a) b = shiftSite3D (shiftSite3D x b) a := by
  unfold shiftSite3D
  rw [Function.update_of_ne hne.symm, Function.update_of_ne hne]
  exact Function.update_comm hne (x a + 1) (x b + 1) x

def plaquetteHolonomy3D {M : Fin 3 → ℕ} {H : Type*} [Group H]
    (V : Link3D M → H) (p : Plaquette3D M) : H :=
  let x := p.1
  let a := p.2.1.1
  let b := p.2.1.2
  V (x, a) * V (shiftSite3D x a, b) * (V (shiftSite3D x b, a))⁻¹ * (V (x, b))⁻¹

def gauge3D {M : Fin 3 → ℕ} {H : Type*} [Group H]
    (g : Site3D M → H) (V : Link3D M → H) : Link3D M → H :=
  fun e ↦ g e.1 * V e * (g (shiftSite3D e.1 e.2))⁻¹

@[simp] lemma gauge3D_one {M : Fin 3 → ℕ} {H : Type*} [Group H] (V : Link3D M → H) :
    gauge3D (1 : Site3D M → H) V = V := by
  ext e; simp [gauge3D]

lemma gauge3D_mul {M : Fin 3 → ℕ} {H : Type*} [Group H]
    (g h : Site3D M → H) (V : Link3D M → H) :
    gauge3D (g * h) V = gauge3D g (gauge3D h V) := by
  ext e; simp [gauge3D, mul_assoc]

lemma plaquetteHolonomy3D_gauge3D {M : Fin 3 → ℕ} {H : Type*} [Group H]
    (g : Site3D M → H) (V : Link3D M → H) (p : Plaquette3D M) :
    plaquetteHolonomy3D (gauge3D g V) p =
      g p.1 * plaquetteHolonomy3D V p * (g p.1)⁻¹ := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  have hne : a ≠ b := ne_of_lt hab
  simp only [plaquetteHolonomy3D, gauge3D]
  rw [shiftSite3D_comm x hne.symm]
  group

def siteHaar3D (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] : Measure (Site3D M → G) :=
  Measure.pi (fun _ : Site3D M ↦ probHaar G)

def sliceHaar3D (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] : Measure (Link3D M → G) :=
  Measure.pi (fun _ : Link3D M ↦ probHaar G)

instance instProbSiteHaar3D (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    IsProbabilityMeasure (siteHaar3D G M) := by
  unfold siteHaar3D; infer_instance

instance instProbSliceHaar3D (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    IsProbabilityMeasure (sliceHaar3D G M) := by
  unfold sliceHaar3D; infer_instance

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
def gaugeHomeomorph3D {M : Fin 3 → ℕ} (g : Site3D M → G) :
    (Link3D M → G) ≃ₜ (Link3D M → G) where
  toFun := gauge3D g
  invFun := gauge3D g⁻¹
  left_inv V := by rw [← gauge3D_mul, inv_mul_cancel, gauge3D_one]
  right_inv V := by rw [← gauge3D_mul, mul_inv_cancel, gauge3D_one]
  continuous_toFun := continuous_pi fun e ↦
    ((continuous_const.mul (continuous_apply e)).mul continuous_const)
  continuous_invFun := continuous_pi fun e ↦
    ((continuous_const.mul (continuous_apply e)).mul continuous_const)

omit [T2Space G] in
lemma measurePreserving_gauge3D {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (g : Site3D M → G) :
    MeasurePreserving (gauge3D g) (sliceHaar3D G M) (sliceHaar3D G M) := by
  have hmeas : Measurable (gauge3D g : (Link3D M → G) → (Link3D M → G)) :=
    (gaugeHomeomorph3D G g).continuous.measurable
  refine ⟨hmeas, ?_⟩
  unfold sliceHaar3D
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (gauge3D g) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e : Link3D M ↦
        (fun u : G ↦ g e.1 * u * (g (shiftSite3D e.1 e.2))⁻¹) ⁻¹' (s e)) := by
    ext V; simp [gauge3D]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hm_bi : Measurable (fun u : G ↦ g e.1 * u * (g (shiftSite3D e.1 e.2))⁻¹) :=
    (measurable_const_mul (g e.1)).mul_const (g (shiftSite3D e.1 e.2))⁻¹
  have hmp_e : MeasurePreserving (fun u : G ↦ g e.1 * u * (g (shiftSite3D e.1 e.2))⁻¹)
      (probHaar G) (probHaar G) := by
    refine ⟨hm_bi, ?_⟩
    have hc : (fun u : G ↦ g e.1 * u * (g (shiftSite3D e.1 e.2))⁻¹) =
        (fun x : G ↦ x * (g (shiftSite3D e.1 e.2))⁻¹) ∘ (fun u : G ↦ g e.1 * u) := by
      ext u; simp
    rw [hc, ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      probHaar_mul_left G (g e.1), probHaar_mul_right G (g (shiftSite3D e.1 e.2))⁻¹]
  exact hmp_e.measure_preimage (hs e).nullMeasurableSet

omit [T2Space G] in
lemma measurePreserving_siteHaar3D_mul_right {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]
    (h : Site3D M → G) :
    MeasurePreserving (fun g : Site3D M → G ↦ g * h) (siteHaar3D G M) (siteHaar3D G M) := by
  have hm : Measurable (fun g : Site3D M → G ↦ g * h) := (continuous_id.mul continuous_const).measurable
  refine ⟨hm, ?_⟩
  unfold siteHaar3D
  exact map_mul_right_eq_self (Measure.pi fun _ : Site3D M ↦ probHaar G) h

omit [T2Space G] in
lemma measurePreserving_siteHaar3D_inv {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] :
    MeasurePreserving (Inv.inv : (Site3D M → G) → (Site3D M → G))
      (siteHaar3D G M) (siteHaar3D G M) := by
  refine ⟨continuous_inv.measurable, ?_⟩
  unfold siteHaar3D
  exact Measure.inv_eq_self (Measure.pi fun _ : Site3D M ↦ probHaar G)

/-- Spatial 3D plaquette product weight `∏_{p ∈ Plaquette3D M} wPoly(U_p)`. -/
def spatWeight3D {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (V : Link3D M → G) : ℝ :=
  ∏ p : Plaquette3D M, wPoly G R β K (plaquetteHolonomy3D V p)

def halfSpat3D {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (V : Link3D M → G) : ℝ :=
  Real.sqrt (spatWeight3D G R β K V)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_halfSpat3D {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) :
    Continuous (halfSpat3D G R β K : (Link3D M → G) → ℝ) := by
  unfold halfSpat3D spatWeight3D
  refine Real.continuous_sqrt.comp (continuous_finsetProd _ fun p _ ↦ ?_)
  unfold wPoly shiftedChar
  have hhol : Continuous (fun V : Link3D M → G ↦ plaquetteHolonomy3D V p) :=
    (((continuous_apply (p.1, p.2.1.1)).mul
      (continuous_apply (shiftSite3D p.1 p.2.1.1, p.2.1.2))).mul
      (continuous_apply (shiftSite3D p.1 p.2.1.2, p.2.1.1)).inv).mul
      (continuous_apply (p.1, p.2.1.2)).inv
  refine continuous_finsetSum _ fun n _ ↦ ?_
  exact (((continuous_const.mul ((continuous_const.add (continuous_charPlaq G R)).comp hhol)).pow n).div_const _)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma halfSpat3D_sq {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (V : Link3D M → G) :
    halfSpat3D G R β K V * halfSpat3D G R β K V = spatWeight3D G R β K V := by
  apply Real.mul_self_sqrt
  exact Finset.prod_nonneg fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma halfSpat3D_gauge3D {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (g : Site3D M → G) (V : Link3D M → G) :
    halfSpat3D G R β K (gauge3D g V) = halfSpat3D G R β K V := by
  unfold halfSpat3D spatWeight3D
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy3D_gauge3D, wPoly_conj]

/-- Finite mode space on a 3D spatial link slice. -/
abbrev SliceMode (M : Fin 3 → ℕ) (d K : ℕ) : Type :=
  Link3D M → PolyMode d K

def rawSliceFeat {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ : SliceMode M d K) (V : Link3D M → G) : ℝ :=
  halfSpat3D G R β K V * ∏ e : Link3D M, polyModeFn G R β (Γ e) (V e)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_rawSliceFeat {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ : SliceMode M d K) :
    Continuous (rawSliceFeat G R β Γ : (Link3D M → G) → ℝ) :=
  (continuous_halfSpat3D G R β K).mul
    (continuous_finsetProd _ fun e _ ↦ (continuous_polyModeFn G R β (Γ e)).comp (continuous_apply e))

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_gauge3D_pair {M : Fin 3 → ℕ} :
    Continuous (fun p : (Site3D M → G) × (Link3D M → G) ↦ gauge3D p.1 p.2) :=
  continuous_pi fun e ↦
    (((continuous_apply e.1).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd)).mul
      (((continuous_apply (shiftSite3D e.1 e.2)).comp continuous_fst).inv)

/-- Gauge-projected slice feature `P_0(rawSliceFeat Γ)(V) = ∫_g rawSliceFeat Γ (gauge3D g V) dg`. -/
def avgSliceFeat {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ : SliceMode M d K) (V : Link3D M → G) : ℝ :=
  ∫ g : Site3D M → G, rawSliceFeat G R β Γ (gauge3D g V) ∂(siteHaar3D G M)

omit [T2Space G] in
lemma continuous_avgSliceFeat {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ : SliceMode M d K) :
    Continuous (avgSliceFeat G R β Γ : (Link3D M → G) → ℝ) :=
  continuous_integral_compact (siteHaar3D G M)
    (fun V g ↦ rawSliceFeat G R β Γ (gauge3D g V))
    ((continuous_rawSliceFeat G R β Γ).comp
      ((continuous_gauge3D_pair G).comp (continuous_snd.prodMk continuous_fst)))

omit [T2Space G] in
lemma avgSliceFeat_gauge3D {M : Fin 3 → ℕ} [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ : SliceMode M d K)
    (h : Site3D M → G) (V : Link3D M → G) :
    avgSliceFeat G R β Γ (gauge3D h V) = avgSliceFeat G R β Γ V := by
  unfold avgSliceFeat
  simp_rw [← gauge3D_mul]
  let me : (Site3D M → G) ≃ᵐ (Site3D M → G) :=
    (Homeomorph.mulRight h).toMeasurableEquiv
  have hmp : MeasurePreserving me (siteHaar3D G M) (siteHaar3D G M) :=
    measurePreserving_siteHaar3D_mul_right G h
  conv_rhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  rfl

/-- Symmetric positive-semidefinite finite-rank transfer matrix on `SliceMode M d K`. -/
def gramSlice (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) :
    Matrix (SliceMode M d K) (SliceMode M d K) ℝ :=
  fun Γ Δ ↦ ∫ V : Link3D M → G,
    avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M)

omit [T2Space G] [SecondCountableTopology G] in
lemma gramSlice_isHermitian (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) :
    (gramSlice G M R β (K := K)).IsHermitian := by
  ext Γ Δ
  simp only [Matrix.conjTranspose_apply, star_trivial, gramSlice]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ mul_comm _ _)

lemma integral_raw_mul_avg_eq_gramSlice (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (Γ Δ : SliceMode M d K) :
    (∫ V : Link3D M → G,
      rawSliceFeat G R β Γ V * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M)) =
      gramSlice G M R β Γ Δ := by
  have hinv : ∀ h : Site3D M → G,
      (∫ V : Link3D M → G,
        rawSliceFeat G R β Γ V * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M)) =
      ∫ V : Link3D M → G,
        rawSliceFeat G R β Γ (gauge3D h V) * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M) := by
    intro h
    let me := (gaugeHomeomorph3D G (M := M) h).toMeasurableEquiv
    have hmp : MeasurePreserving me (sliceHaar3D G M) (sliceHaar3D G M) :=
      measurePreserving_gauge3D G (M := M) h
    conv_lhs => rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change rawSliceFeat G R β Γ (gauge3D h V) * avgSliceFeat G R β Δ (gauge3D h V) = _
    rw [avgSliceFeat_gauge3D G R β Δ h V]
  have hconst_int :
      (∫ V : Link3D M → G,
        rawSliceFeat G R β Γ V * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M)) =
      ∫ h : Site3D M → G,
        (∫ V : Link3D M → G,
          rawSliceFeat G R β Γ (gauge3D h V) * avgSliceFeat G R β Δ V ∂(sliceHaar3D G M))
        ∂(siteHaar3D G M) := by
    simp_rw [← hinv]
    simp
  rw [hconst_int]
  have hcont_prod : Continuous (fun p : (Site3D M → G) × (Link3D M → G) ↦
      rawSliceFeat G R β Γ (gauge3D p.1 p.2) * avgSliceFeat G R β Δ p.2) :=
    ((continuous_rawSliceFeat G R β Γ).comp (continuous_gauge3D_pair G)).mul
      ((continuous_avgSliceFeat G R β Δ).comp continuous_snd)
  have hint_prod : Integrable (fun p : (Site3D M → G) × (Link3D M → G) ↦
      rawSliceFeat G R β Γ (gauge3D p.1 p.2) * avgSliceFeat G R β Δ p.2)
      ((siteHaar3D G M).prod (sliceHaar3D G M)) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  unfold gramSlice avgSliceFeat
  refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
  dsimp only
  rw [MeasureTheory.integral_mul_const]

lemma gramSlice_eigenvalues_nonneg (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)]
    (R : ContUnitaryRep G d) (β : ℝ)
    (i : SliceMode M d K) :
    0 ≤ (gramSlice_isHermitian G M R β (K := K)).eigenvalues i := by
  set T := gramSlice G M R β (K := K)
  set hT := gramSlice_isHermitian G M R β (K := K)
  set U : Matrix (SliceMode M d K) (SliceMode M d K) ℝ := hT.eigenvectorUnitary.1
  have hspec : T = U * diagonal hT.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp] using
      hT.spectral_theorem
  have hUU : Uᴴ * U = 1 := (Unitary.mem_iff.mp hT.eigenvectorUnitary.2).1
  have hdiag : Uᴴ * T * U = diagonal hT.eigenvalues := by
    calc Uᴴ * T * U = Uᴴ * (U * diagonal hT.eigenvalues * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * diagonal hT.eigenvalues * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal hT.eigenvalues := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
  have hii : hT.eigenvalues i = (Uᴴ * T * U) i i := by
    rw [hdiag, diagonal_apply_eq]
  rw [hii]
  have hexp : (Uᴴ * T * U) i i =
      ∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K, U Γ i * T Γ Δ * U Δ i := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hexp]
  have hint_fn : ∀ Γ Δ : SliceMode M d K,
      Integrable (fun V : Link3D M → G ↦
        U Γ i * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) * U Δ i)
        (sliceHaar3D G M) := fun Γ Δ ↦
    ((continuous_const.mul ((continuous_avgSliceFeat G R β Γ).mul
      (continuous_avgSliceFeat G R β Δ))).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpull : (∑ Γ : SliceMode M d K, ∑ Δ : SliceMode M d K, U Γ i * T Γ Δ * U Δ i) =
      ∫ V : Link3D M → G,
        (∑ Γ : SliceMode M d K, U Γ i * avgSliceFeat G R β Γ V) ^ 2 ∂(sliceHaar3D G M) := by
    have hstep1 : ∀ Γ : SliceMode M d K,
        (∑ Δ : SliceMode M d K, U Γ i * T Γ Δ * U Δ i) =
        ∫ V : Link3D M → G,
          (∑ Δ : SliceMode M d K,
            U Γ i * (avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) * U Δ i)
          ∂(sliceHaar3D G M) := by
      intro Γ
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ)]
      refine Finset.sum_congr rfl fun Δ _ ↦ ?_
      dsimp only [T, gramSlice]
      rw [← integral_const_mul, ← integral_mul_const]
    simp_rw [hstep1]
    rw [← MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ (fun Δ _ ↦ hint_fn Γ Δ))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Δ _ ↦ by ring
  rw [hpull]
  exact integral_nonneg fun V ↦ sq_nonneg _

/-! ### 4D Truncated Partition Function = `((gramSlice) ^ L).trace` -/

def polyBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (U : Link4D N → G) : ℝ :=
  ∏ p : Plaquette4D N, wPoly G R β K (plaquetteHolonomy4D U p)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_polyBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) :
    Continuous (polyBoltzmann4D G R β K : (Link4D N → G) → ℝ) := by
  unfold polyBoltzmann4D
  refine continuous_finsetProd Finset.univ fun p _ ↦ ?_
  have hhol : Continuous (fun U : Link4D N → G ↦ plaquetteHolonomy4D U p) :=
    (((continuous_apply (p.1, p.2.1.1)).mul
      (continuous_apply (shiftSite4D p.1 p.2.1.1, p.2.1.2))).mul
      (continuous_apply (shiftSite4D p.1 p.2.1.2, p.2.1.1)).inv).mul
      (continuous_apply (p.1, p.2.1.2)).inv
  exact (continuous_wPoly G R β K).comp hhol

def polyPartition4D {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ∫ U : Link4D N → G, polyBoltzmann4D G R β K U ∂(linkHaar4D G N)

def cons4 (L : ℕ) (M : Fin 3 → ℕ) : Fin 4 → ℕ :=
  @Fin.cons 3 (fun _ ↦ ℕ) L M

@[simp] lemma cons4_zero (L : ℕ) (M : Fin 3 → ℕ) : cons4 L M 0 = L := rfl
@[simp] lemma cons4_succ (L : ℕ) (M : Fin 3 → ℕ) (a : Fin 3) : cons4 L M (Fin.succ a) = M a := rfl

instance instNeZeroCons4 (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (μ : Fin 4) :
    NeZero (cons4 L M μ) :=
  Fin.cases (by simpa [cons4] using (inferInstance : NeZero L))
    (fun a ↦ by simpa [cons4] using (inferInstance : NeZero (M a))) μ

def consSite4D {L : ℕ} {M : Fin 3 → ℕ} (t : ZMod L) (x : Site3D M) : Site4D (cons4 L M) :=
  @Fin.cons 3 (fun μ ↦ ZMod (cons4 L M μ)) t x

@[simp] lemma consSite4D_zero {L : ℕ} {M : Fin 3 → ℕ} (t : ZMod L) (x : Site3D M) :
    consSite4D t x 0 = t := rfl

@[simp] lemma consSite4D_succ {L : ℕ} {M : Fin 3 → ℕ} (t : ZMod L) (x : Site3D M) (a : Fin 3) :
    consSite4D t x (Fin.succ a) = x a := rfl

@[simp] lemma tail_consSite4D {L : ℕ} {M : Fin 3 → ℕ} (t : ZMod L) (x : Site3D M) :
    Fin.tail (consSite4D t x) = x := by
  ext a; rfl

lemma consSite4D_self_tail {L : ℕ} {M : Fin 3 → ℕ} (z : Site4D (cons4 L M)) :
    consSite4D (z 0) (Fin.tail z) = z :=
  Fin.cons_self_tail z

def linkSplitEquiv (L : ℕ) (M : Fin 3 → ℕ) :
    (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) ≃ Link4D (cons4 L M) where
  toFun
    | Sum.inl tx => (consSite4D tx.1 tx.2, 0)
    | Sum.inr txa => (consSite4D txa.1 txa.2.1, Fin.succ txa.2.2)
  invFun zμ :=
    Fin.cases (Sum.inl (zμ.1 0, Fin.tail zμ.1))
      (fun a ↦ Sum.inr (zμ.1 0, (Fin.tail zμ.1, a))) zμ.2
  left_inv x := by
    rcases x with ⟨t, x⟩ | ⟨t, ⟨x, a⟩⟩ <;> simp
  right_inv zμ := by
    rcases zμ with ⟨z, μ⟩
    refine Fin.cases ?_ (fun a ↦ ?_) μ
    · exact Prod.ext (consSite4D_self_tail z) rfl
    · exact Prod.ext (consSite4D_self_tail z) rfl

def planeSplitEquiv :
    Fin 3 ⊕ { ab : Fin 3 × Fin 3 // ab.1 < ab.2 } ≃
      { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } where
  toFun
    | Sum.inl a => ⟨(0, Fin.succ a), Fin.succ_pos a⟩
    | Sum.inr ab => ⟨(Fin.succ ab.1.1, Fin.succ ab.1.2), Fin.succ_lt_succ_iff.mpr ab.2⟩
  invFun pq :=
    match pq.1.1.val, pq.1.2.val with
    | 0, 1 => Sum.inl 0
    | 0, 2 => Sum.inl 1
    | 0, 3 => Sum.inl 2
    | 1, 2 => Sum.inr ⟨(0, 1), by decide⟩
    | 1, 3 => Sum.inr ⟨(0, 2), by decide⟩
    | _, _ => Sum.inr ⟨(1, 2), by decide⟩
  left_inv x := by
    rcases x with a | ⟨⟨a, b⟩, hab⟩
    · fin_cases a <;> rfl
    · fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  right_inv pq := by
    rcases pq with ⟨⟨μ, ν⟩, hlt⟩
    fin_cases μ <;> fin_cases ν <;> first | rfl | exact absurd hlt (by decide)

def plaqSplitEquiv (L : ℕ) (M : Fin 3 → ℕ) :
    (ZMod L × Link3D M) ⊕ (ZMod L × Plaquette3D M) ≃ Plaquette4D (cons4 L M) where
  toFun
    | Sum.inl (t, (x, a)) => (consSite4D t x, planeSplitEquiv (Sum.inl a))
    | Sum.inr (t, (x, ab)) => (consSite4D t x, planeSplitEquiv (Sum.inr ab))
  invFun zp :=
    match planeSplitEquiv.symm zp.2 with
    | Sum.inl a => Sum.inl (zp.1 0, (Fin.tail zp.1, a))
    | Sum.inr ab => Sum.inr (zp.1 0, (Fin.tail zp.1, ab))
  left_inv w := by
    rcases w with ⟨t, ⟨x, a⟩⟩ | ⟨t, ⟨x, ab⟩⟩ <;> simp
  right_inv zp := by
    rcases zp with ⟨z, p⟩
    dsimp only
    rcases h : planeSplitEquiv.symm p with a | ab
    · have hp : p = planeSplitEquiv (Sum.inl a) := by rw [← h, Equiv.apply_symm_apply]
      exact Prod.ext (consSite4D_self_tail z) hp.symm
    · have hp : p = planeSplitEquiv (Sum.inr ab) := by rw [← h, Equiv.apply_symm_apply]
      exact Prod.ext (consSite4D_self_tail z) hp.symm

@[simp] lemma plaqSplitEquiv_inl (L : ℕ) (M : Fin 3 → ℕ)
    (t : ZMod L) (x : Site3D M) (a : Fin 3) :
    plaqSplitEquiv L M (Sum.inl (t, (x, a))) =
      (consSite4D t x, ⟨(0, Fin.succ a), Fin.succ_pos a⟩) := rfl

@[simp] lemma plaqSplitEquiv_inr (L : ℕ) (M : Fin 3 → ℕ)
    (t : ZMod L) (x : Site3D M) (ab : { pq : Fin 3 × Fin 3 // pq.1 < pq.2 }) :
    plaqSplitEquiv L M (Sum.inr (t, (x, ab))) =
      (consSite4D t x, ⟨(Fin.succ ab.1.1, Fin.succ ab.1.2), Fin.succ_lt_succ_iff.mpr ab.2⟩) := rfl

lemma shiftSite4D_cons_zero {L : ℕ} {M : Fin 3 → ℕ} (t : ZMod L) (x : Site3D M) :
    shiftSite4D (consSite4D t x) 0 = consSite4D (t + 1) x := by
  ext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · simp only [shiftSite4D, Function.update_self]
    rfl
  · simp only [shiftSite4D, Function.update_of_ne (Fin.succ_ne_zero a), consSite4D_succ]
    rfl

lemma shiftSite4D_cons_succ {L : ℕ} {M : Fin 3 → ℕ} (t : ZMod L) (x : Site3D M) (a : Fin 3) :
    shiftSite4D (consSite4D t x) (Fin.succ a) = consSite4D t (shiftSite3D x a) := by
  ext μ
  refine Fin.cases ?_ (fun b ↦ ?_) μ
  · simp only [shiftSite4D, Function.update_of_ne (Fin.succ_ne_zero a).symm, consSite4D_zero]
    rfl
  · by_cases hba : b = a
    · subst hba
      simp only [shiftSite4D, shiftSite3D, Function.update_self]
      rw [consSite4D_succ, consSite4D_succ, Function.update_self]
      rfl
    · have hne : Fin.succ b ≠ Fin.succ a := fun h ↦ hba (Fin.succ_inj.mp h)
      simp only [shiftSite4D, shiftSite3D, Function.update_of_ne hne,
        Function.update_of_ne hba, consSite4D_succ]
      rfl

lemma polyPartition4D_eq_trace_pow {d K : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) (M : Fin 3 → ℕ) [∀ a, NeZero (M a)]
    [DecidableEq (SliceMode M d K)] :
    polyPartition4D G R β K (cons4 (m + 1) M) =
      ((gramSlice G M R β (K := K)) ^ (m + 1)).trace := by
  classical
  set L := m + 1
  have : NeZero L := ⟨Nat.succ_ne_zero m⟩
  let eT : (ZMod L → Site3D M → G) ≃ᵐ (ZMod L × Site3D M → G) :=
    prodCurryEquiv (ZMod L) (Site3D M) G
  let eS : (ZMod L → Link3D M → G) ≃ᵐ (ZMod L × Link3D M → G) :=
    prodCurryEquiv (ZMod L) (Link3D M) G
  let eSum : (ZMod L × Site3D M → G) × (ZMod L × Link3D M → G) ≃ᵐ
      ((ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ G)).symm
  let eLink : ((ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) → G) ≃ᵐ
      (Link4D (cons4 L M) → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L M)
  let eAll : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ≃ᵐ
      (Link4D (cons4 L M) → G) :=
    (eT.prodCongr eS).trans (eSum.trans eLink)
  have hmp_T : MeasurePreserving eT
      (Measure.pi fun _ : ZMod L ↦ siteHaar3D G M)
      (Measure.pi fun _ : ZMod L × Site3D M ↦ probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_S : MeasurePreserving eS
      (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)
      (Measure.pi fun _ : ZMod L × Link3D M ↦ probHaar G) :=
    measurePreserving_prodCurryEquiv (probHaar G)
  have hmp_Sum : MeasurePreserving eSum
      ((Measure.pi fun _ : ZMod L × Site3D M ↦ probHaar G).prod
        (Measure.pi fun _ : ZMod L × Link3D M ↦ probHaar G))
      (Measure.pi fun _ : (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) ↦ probHaar G) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ probHaar G)
  have hmp_Link : MeasurePreserving eLink
      (Measure.pi fun _ : (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) ↦ probHaar G)
      (linkHaar4D G (cons4 L M)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) (linkSplitEquiv L M)
  have hmp_All : MeasurePreserving eAll
      ((Measure.pi fun _ : ZMod L ↦ siteHaar3D G M).prod
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M))
      (linkHaar4D G (cons4 L M)) :=
    (hmp_Link.comp hmp_Sum).comp (hmp_T.prod hmp_S)
  have eval_zero : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G)
      (t : ZMod L) (x : Site3D M),
      eAll (T, S) (consSite4D t x, 0) = T t x := by
    intro T S t x
    have hl : (consSite4D t x, (0 : Fin 4)) = linkSplitEquiv L M (Sum.inl (t, x)) := rfl
    rw [hl]
    change Equiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L M)
      (eSum (eT T, eS S)) (linkSplitEquiv L M (Sum.inl (t, x))) = T t x
    rw [Equiv.piCongrLeft_apply_apply]
    simp [eSum, eT, prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]
  have eval_succ : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G)
      (t : ZMod L) (x : Site3D M) (a : Fin 3),
      eAll (T, S) (consSite4D t x, Fin.succ a) = S t (x, a) := by
    intro T S t x a
    have hl : (consSite4D t x, Fin.succ a) = linkSplitEquiv L M (Sum.inr (t, (x, a))) := rfl
    rw [hl]
    change Equiv.piCongrLeft (fun _ ↦ G) (linkSplitEquiv L M)
      (eSum (eT T, eS S)) (linkSplitEquiv L M (Sum.inr (t, (x, a)))) = S t (x, a)
    rw [Equiv.piCongrLeft_apply_apply]
    simp [eSum, eS, prodCurryEquiv, MeasurableEquiv.sumPiEquivProdPi]
  have hboltz : ∀ (T : ZMod L → Site3D M → G) (S : ZMod L → Link3D M → G),
      polyBoltzmann4D G R β K (eAll (T, S)) =
        ∏ t : ZMod L,
          (∑ Γ : SliceMode M d K,
            rawSliceFeat G R β Γ (S (t + 1)) *
              rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t))) := by
    intro T S
    unfold polyBoltzmann4D
    rw [← (plaqSplitEquiv L M).prod_comp]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    have htemp : ∀ t : ZMod L,
        (∏ e : Link3D M,
          wPoly G R β K (plaquetteHolonomy4D (eAll (T, S)) (plaqSplitEquiv L M (Sum.inl (t, e))))) =
        ∏ e : Link3D M, wPoly G R β K (S (t + 1) e * (gauge3D (T t)⁻¹ (S t) e)⁻¹) := by
      intro t
      refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
      rw [plaqSplitEquiv_inl]
      dsimp only [plaquetteHolonomy4D]
      rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ,
        eval_zero, eval_succ, eval_zero, eval_succ]
      have hgrp : T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ =
          (T t x) * (S (t + 1) (x, a) * (gauge3D (T t)⁻¹ (S t) (x, a))⁻¹) * (T t x)⁻¹ := by
        dsimp [gauge3D]
        group
      rw [hgrp, wPoly_conj]
    have hspat : ∀ t : ZMod L,
        (∏ p3 : Plaquette3D M,
          wPoly G R β K (plaquetteHolonomy4D (eAll (T, S)) (plaqSplitEquiv L M (Sum.inr (t, p3))))) =
        halfSpat3D G R β K (S t) * halfSpat3D G R β K (S t) := by
      intro t
      rw [halfSpat3D_sq G R hβ K (S t)]
      unfold spatWeight3D
      refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
      rw [plaqSplitEquiv_inr]
      dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D]
      rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ,
        eval_succ, eval_succ, eval_succ, eval_succ]
    simp_rw [htemp, hspat, Finset.prod_mul_distrib]
    have hshift_half : (∏ t : ZMod L, halfSpat3D G R β K (S t)) =
        ∏ t : ZMod L, halfSpat3D G R β K (S (t + 1)) := by
      rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
      rfl
    conv_lhs =>
      arg 2
      arg 1
      rw [hshift_half]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp_rw [wPoly_mul_inv_eq_sum G R hβ]
    have hinv_half : halfSpat3D G R β K (S t) =
        halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t)) :=
      (halfSpat3D_gauge3D G R β K (T t)⁻¹ (S t)).symm
    conv_lhs =>
      arg 2
      arg 2
      rw [hinv_half]
    calc (∏ e : Link3D M, ∑ γ : PolyMode d K,
            polyModeFn G R β γ (S (t + 1) e) * polyModeFn G R β γ (gauge3D (T t)⁻¹ (S t) e)) *
          (halfSpat3D G R β K (S (t + 1)) * halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t)))
        = (∑ Γ : SliceMode M d K, ∏ e : Link3D M,
            (polyModeFn G R β (Γ e) (S (t + 1) e) *
              polyModeFn G R β (Γ e) (gauge3D (T t)⁻¹ (S t) e))) *
          (halfSpat3D G R β K (S (t + 1)) * halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t))) := by
            rw [Fintype.prod_sum]
      _ = ∑ Γ : SliceMode M d K,
            rawSliceFeat G R β Γ (S (t + 1)) *
              rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun Γ _ ↦ ?_
            unfold rawSliceFeat
            rw [Finset.prod_mul_distrib]
            ring
  unfold polyPartition4D
  rw [← hmp_All.map_eq, eAll.measurableEmbedding.integral_map]
  have hcont_ts : Continuous (fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
      polyBoltzmann4D G R β K (eAll p)) := by
    have heAll_cont : Continuous eAll := by
      have hcT : Continuous eT := by
        change Continuous (fun (T : ZMod L → Site3D M → G) (tx : ZMod L × Site3D M) ↦ T tx.1 tx.2)
        exact continuous_pi fun tx ↦ (continuous_apply tx.2).comp (continuous_apply tx.1)
      have hcS : Continuous eS := by
        change Continuous (fun (S : ZMod L → Link3D M → G) (txa : ZMod L × Link3D M) ↦ S txa.1 txa.2)
        exact continuous_pi fun txa ↦ (continuous_apply txa.2).comp (continuous_apply txa.1)
      have hcSum : Continuous eSum := continuous_pi fun s ↦ by
        rcases s with a | b
        · exact (continuous_apply a).comp continuous_fst
        · exact (continuous_apply b).comp continuous_snd
      have hcLink : Continuous eLink := by
        refine continuous_pi fun e ↦ ?_
        obtain ⟨s, rfl⟩ := (linkSplitEquiv L M).surjective e
        have hev : (fun f : (ZMod L × Site3D M) ⊕ (ZMod L × Link3D M) → G ↦
            eLink f (linkSplitEquiv L M s)) = fun f ↦ f s := by
          ext f
          exact Equiv.piCongrLeft_apply_apply (fun _ ↦ G) (linkSplitEquiv L M) f s
        rw [hev]
        exact continuous_apply s
      exact hcLink.comp (hcSum.comp (hcT.prodMap hcS))
    exact (continuous_polyBoltzmann4D G R β K).comp heAll_cont
  have hint_ts : Integrable (fun p : (ZMod L → Site3D M → G) × (ZMod L → Link3D M → G) ↦
      polyBoltzmann4D G R β K (eAll p))
      ((Measure.pi fun _ : ZMod L ↦ siteHaar3D G M).prod
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)) :=
    hcont_ts.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_prod_symm _ hint_ts]
  have hinterior : ∀ S : ZMod L → Link3D M → G,
      (∫ T : ZMod L → Site3D M → G, polyBoltzmann4D G R β K (eAll (T, S))
        ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G M)) =
      ∑ Γ : ZMod L → SliceMode M d K,
        ∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t)) := by
    intro S
    simp_rw [hboltz _ S]
    have hcont_fac : ∀ t : ZMod L, Continuous (fun g : Site3D M → G ↦
        ∑ Γ : SliceMode M d K,
          rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t))) :=
      fun t ↦ continuous_finsetSum _ fun Γ _ ↦
        continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
          ((continuous_gauge3D_pair G).comp (continuous_inv.prodMk continuous_const)))
    rw [integral_fintype_pi_prod (siteHaar3D G M) _ hcont_fac]
    have hslice_int : ∀ t : ZMod L,
        (∫ g : Site3D M → G,
          (∑ Γ : SliceMode M d K,
            rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))
          ∂(siteHaar3D G M)) =
        ∑ Γ : SliceMode M d K,
          rawSliceFeat G R β Γ (S (t + 1)) * avgSliceFeat G R β Γ (S t) := by
      intro t
      have hint_g : ∀ Γ : SliceMode M d K,
          Integrable (fun g : Site3D M → G ↦
            rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))
            (siteHaar3D G M) := fun Γ ↦
        (continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
          ((continuous_gauge3D_pair G).comp (continuous_inv.prodMk continuous_const)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_g Γ)]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      let meInv : (Site3D M → G) ≃ᵐ (Site3D M → G) := (Homeomorph.inv (Site3D M → G)).toMeasurableEquiv
      have hmpInv := measurePreserving_siteHaar3D_inv G (M := M)
      have hmap_eq : Measure.map meInv (siteHaar3D G M) = siteHaar3D G M := hmpInv.map_eq
      unfold avgSliceFeat
      conv_rhs => rw [← hmap_eq, meInv.measurableEmbedding.integral_map]
      rfl
    simp_rw [hslice_int]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    have hreidx : (∏ t : ZMod L, rawSliceFeat G R β (Γ t) (S (t + 1))) =
        ∏ t : ZMod L, rawSliceFeat G R β (Γ (t - 1)) (S t) := by
      rw [← Equiv.prod_comp (Equiv.subRight (1 : ZMod L))]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      simp only [Equiv.subRight_apply, sub_add_cancel]
    rw [hreidx, ← Finset.prod_mul_distrib]
  simp_rw [hinterior]
  have hint_S_term : ∀ Γ : ZMod L → SliceMode M d K,
      Integrable (fun S : ZMod L → Link3D M → G ↦
        ∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t)))
        (Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M) := fun Γ ↦
    (continuous_finsetProd _ fun t _ ↦
      (((continuous_rawSliceFeat G R β (Γ (t - 1))).comp (continuous_apply t)).mul
        ((continuous_avgSliceFeat G R β (Γ t)).comp (continuous_apply t)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_S_term Γ)]
  have hS_eval : ∀ Γ : ZMod L → SliceMode M d K,
      (∫ S : ZMod L → Link3D M → G,
        (∏ t : ZMod L, (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t)))
        ∂(Measure.pi fun _ : ZMod L ↦ sliceHaar3D G M)) =
      ∏ t : ZMod L, gramSlice G M R β (Γ t) (Γ (t + 1)) := by
    intro Γ
    rw [integral_fintype_pi_prod (sliceHaar3D G M)
      (fun t V ↦ rawSliceFeat G R β (Γ (t - 1)) V * avgSliceFeat G R β (Γ t) V)
      (fun t ↦ (continuous_rawSliceFeat G R β (Γ (t - 1))).mul (continuous_avgSliceFeat G R β (Γ t)))]
    simp_rw [integral_raw_mul_avg_eq_gramSlice G M R β]
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp
    rw [add_sub_cancel_right]
  simp_rw [hS_eval]
  exact (matrix_trace_pow_succ_eq_sum_zmod_cycles (gramSlice G M R β (K := K)) m).symm

omit [T2Space G] in
lemma one_le_polyPartition4D {d K : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    1 ≤ polyPartition4D G R β K N := by
  have hpt : ∀ U : Link4D N → G, 1 ≤ polyBoltzmann4D G R β K U := fun U ↦ by
    calc (1 : ℝ) = ∏ _p : Plaquette4D N, (1 : ℝ) := by simp
      _ ≤ ∏ p : Plaquette4D N, wPoly G R β K (plaquetteHolonomy4D U p) :=
        prod_le_prod_real Finset.univ (fun _ ↦ 1)
          (fun p ↦ wPoly G R β K (plaquetteHolonomy4D U p))
          (fun _ _ ↦ zero_le_one)
          (fun p _ ↦ (wPoly_bounds G R hβ K (plaquetteHolonomy4D U p)).1)
  have hint : Integrable (polyBoltzmann4D G R β K) (linkHaar4D G N) :=
    (continuous_polyBoltzmann4D G R β K (N := N)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmono := integral_mono (integrable_const (1 : ℝ)) hint hpt
  simpa [polyPartition4D, integral_const] using hmono

/-- Truncated axis-0 swap defect at degree `K`. -/
def polyAxis0Defect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] : ℝ :=
  letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  2 * Real.log (polyPartition4D G R β K (cons4 L M)) -
    Real.log (polyPartition4D G R β K (cons4 (2 * L) M))

lemma polyAxis0Defect_bounds {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (K : ℕ) (L : ℕ) (hL : 0 < L)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    letI : NeZero L := ⟨hL.ne'⟩
    letI : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
    0 ≤ polyAxis0Defect G R β K L M ∧
      polyAxis0Defect G R β K (2 * L) M ≤
        SwapDefectSpine.B_map (polyAxis0Defect G R β K L M) ∧
      (polyAxis0Defect G R β K L M < Real.log 2 →
        polyAxis0Defect G R β K (2 * L) M ≤
          SwapDefectSpine.B_sharp (polyAxis0Defect G R β K L M)) := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  have : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
  have : NeZero (2 * (2 * L)) := ⟨(Nat.mul_pos two_pos (Nat.mul_pos two_pos hL)).ne'⟩
  set T := gramSlice G M R β (K := K)
  set hT := gramSlice_isHermitian G M R β (K := K)
  have htr1 : 1 ≤ (T ^ 1).trace := by
    have h1 := one_le_polyPartition4D G R (K := K) hβ (cons4 1 M)
    rwa [polyPartition4D_eq_trace_pow G R hβ 0 M] at h1
  rw [Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT 1] at htr1
  simp only [pow_one] at htr1
  have hne_univ : (Finset.univ : Finset (SliceMode M d K)).Nonempty :=
    ⟨fun _ ↦ default, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ hT.eigenvalues hne_univ
  set lam0 := hT.eigenvalues i₀
  have hlam0_pos : 0 < lam0 := by
    by_contra hle
    push Not at hle
    have hsum_le : ∑ i : SliceMode M d K, hT.eigenvalues i ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ le_trans (hi₀_max i (Finset.mem_univ i)) hle
    linarith
  set S_rest := (Finset.univ : Finset (SliceMode M d K)).erase i₀
  set q : SliceMode M d K → ℝ := fun i ↦ hT.eigenvalues i / lam0
  have hq0 : ∀ i ∈ S_rest, 0 ≤ q i := fun i _ ↦
    div_nonneg (gramSlice_eigenvalues_nonneg G M R β i) hlam0_pos.le
  have hq1 : ∀ i ∈ S_rest, q i ≤ 1 := fun i _ ↦
    (div_le_one hlam0_pos).mpr (hi₀_max i (Finset.mem_univ i))
  set rn : ℕ → ℝ := fun n ↦ ∑ i ∈ S_rest, (q i) ^ n
  have hrn_nn : ∀ n : ℕ, 0 ≤ rn n := fun n ↦
    Finset.sum_nonneg fun i hi ↦ pow_nonneg (hq0 i hi) n
  have htrace_decomp : ∀ n : ℕ, (hn : 0 < n) →
      letI : NeZero n := ⟨hn.ne'⟩
      polyPartition4D G R β K (cons4 n M) = lam0 ^ n * (1 + rn n) := by
    intro n hn
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [polyPartition4D_eq_trace_pow G R hβ m M,
      Aperanton.trace_pow_eq_sum_eigenvalues_pow T hT (m + 1),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    dsimp only [rn, S_rest]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [q]
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hlam0_pos.ne')]
  let h1 : SwapDefectSpine.H1Data :=
    { r_t := rn L
      r_2t := rn (2 * L)
      r_4t := rn (2 * (2 * L))
      hr_t := hrn_nn L
      hr_2t := hrn_nn (2 * L)
      hr_4t := hrn_nn (2 * (2 * L))
      hle_mono := by
        dsimp only [rn]
        have hpow : ∀ i ∈ S_rest, (q i) ^ (2 * L) = ((q i) ^ L) ^ 2 := fun i _ ↦ by ring
        simp_rw [Finset.sum_congr rfl hpow]
        exact SwapDefectSpine.sum_sq_le_sum_of_le_one S_rest (fun i ↦ (q i) ^ L)
          (fun i hi ↦ pow_nonneg (hq0 i hi) L)
          (fun i hi ↦ pow_le_one₀ (hq0 i hi) (hq1 i hi))
      hle_sq := by
        dsimp only [rn]
        have hpow : ∀ i ∈ S_rest, (q i) ^ (2 * L) = ((q i) ^ L) ^ 2 := fun i _ ↦ by ring
        simp_rw [Finset.sum_congr rfl hpow]
        exact SwapDefectSpine.sum_sq_le_sq_sum S_rest (fun i ↦ (q i) ^ L)
          (fun i hi ↦ pow_nonneg (hq0 i hi) L) }
  have hdef1 : polyAxis0Defect G R β K L M = SwapDefectSpine.swapDefect h1.r_t h1.r_2t := by
    unfold polyAxis0Defect
    rw [htrace_decomp L hL, htrace_decomp (2 * L) (Nat.mul_pos two_pos hL)]
    exact SwapDefectSpine.swapDefect_vacuum_cancel lam0 hlam0_pos L (rn L) (rn (2 * L))
      (hrn_nn L) (hrn_nn (2 * L))
  have hdef2 : polyAxis0Defect G R β K (2 * L) M = SwapDefectSpine.swapDefect h1.r_2t h1.r_4t := by
    unfold polyAxis0Defect
    rw [htrace_decomp (2 * L) (Nat.mul_pos two_pos hL),
      htrace_decomp (2 * (2 * L)) (Nat.mul_pos two_pos (Nat.mul_pos two_pos hL))]
    exact SwapDefectSpine.swapDefect_vacuum_cancel lam0 hlam0_pos (2 * L)
      (rn (2 * L)) (rn (2 * (2 * L))) (hrn_nn (2 * L)) (hrn_nn (2 * (2 * L)))
  rw [hdef1, hdef2]
  exact ⟨(SwapDefectSpine.theorem_A h1).1,
    SwapDefectSpine.theorem_B h1,
    fun hlt ↦ (SwapDefectSpine.theorem_B_sharp h1 hlt).2.1⟩

/-! ### Limit `K → ∞` and Exact `InterfaceICrit (swapDefect4D G (charPlaq G R))` -/

omit [T2Space G] in
lemma tendsto_polyPartition4D {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    Tendsto (fun K : ℕ ↦ polyPartition4D G R β K N) atTop
      (𝓝 (Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
        wilsonPartition4D G (charPlaq G R) β N)) := by
  set B : ℝ := (Real.exp (β * (2 * (d : ℝ) + 1))) ^ (Fintype.card (Plaquette4D N))
  have hmeas : ∀ K : ℕ, AEStronglyMeasurable (polyBoltzmann4D G R β K : (Link4D N → G) → ℝ)
      (linkHaar4D G N) := fun K ↦
    (continuous_polyBoltzmann4D G R β K).aestronglyMeasurable
  have hbound : ∀ K : ℕ, ∀ᵐ U ∂(linkHaar4D G N), ‖polyBoltzmann4D G R β K U‖ ≤ B := by
    intro K
    refine Filter.Eventually.of_forall fun U ↦ ?_
    have hnn : 0 ≤ polyBoltzmann4D G R β K U :=
      Finset.prod_nonneg fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1
    rw [Real.norm_of_nonneg hnn]
    calc polyBoltzmann4D G R β K U
        ≤ ∏ _p : Plaquette4D N, Real.exp (β * (2 * (d : ℝ) + 1)) :=
          prod_le_prod_real Finset.univ
            (fun p ↦ wPoly G R β K (plaquetteHolonomy4D U p))
            (fun _ ↦ Real.exp (β * (2 * (d : ℝ) + 1)))
            (fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1)
            (fun p _ ↦ (wPoly_bounds G R hβ K _).2)
      _ = B := by simp [B]
  have hlim_pt : ∀ᵐ U ∂(linkHaar4D G N),
      Tendsto (fun K : ℕ ↦ polyBoltzmann4D G R β K U) atTop
        (𝓝 (Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
          wilsonBoltzmann4D (charPlaq G R) β U)) := by
    refine Filter.Eventually.of_forall fun U ↦ ?_
    have hprod := tendsto_finsetProd (Finset.univ : Finset (Plaquette4D N))
      (fun p _ ↦ tendsto_wPoly G R β (plaquetteHolonomy4D U p))
    have heq : (∏ p : Plaquette4D N, Real.exp (β * shiftedChar G R (plaquetteHolonomy4D U p))) =
        Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
          wilsonBoltzmann4D (charPlaq G R) β U := by
      rw [← Real.exp_sum]
      unfold wilsonBoltzmann4D wilsonAction4D shiftedChar
      rw [← Real.exp_add]
      congr 1
      have hlin : (∑ p : Plaquette4D N, β * ((d : ℝ) + 1 + charPlaq G R (plaquetteHolonomy4D U p))) =
          (∑ _p : Plaquette4D N, β * ((d : ℝ) + 1)) +
            β * ∑ p : Plaquette4D N, charPlaq G R (plaquetteHolonomy4D U p) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hlin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rwa [heq] at hprod
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    hmeas (integrable_const B) hbound hlim_pt
  simpa [polyPartition4D, wilsonPartition4D, integral_const_mul] using hdom

def exactAxis0Defect {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] : ℝ :=
  letI : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  2 * Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 L M)) -
    Real.log (wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) M))

lemma tendsto_polyAxis0Defect {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    Tendsto (fun K : ℕ ↦ polyAxis0Defect G R β K L M) atTop
      (𝓝 (exactAxis0Defect G R β L M)) := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  set Z1 := wilsonPartition4D G (charPlaq G R) β (cons4 L M)
  set Z2 := wilsonPartition4D G (charPlaq G R) β (cons4 (2 * L) M)
  have hZ1_pos : 0 < Z1 := wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 L M)
  have hZ2_pos : 0 < Z2 := wilsonPartition4D_pos G (continuous_charPlaq G R) β (cons4 (2 * L) M)
  set c1 := (Fintype.card (Plaquette4D (cons4 L M)) : ℝ) * (β * ((d : ℝ) + 1))
  set c2 := (Fintype.card (Plaquette4D (cons4 (2 * L) M)) : ℝ) * (β * ((d : ℝ) + 1))
  have hc2 : c2 = 2 * c1 := by
    dsimp only [c1, c2]
    rw [card_plaquette4D, card_plaquette4D]
    simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
    push_cast
    ring
  have ht1 := ((Real.continuousAt_log (mul_pos (Real.exp_pos c1) hZ1_pos).ne').tendsto.comp
    (tendsto_polyPartition4D G R hβ (cons4 L M)))
  have ht2 := ((Real.continuousAt_log (mul_pos (Real.exp_pos c2) hZ2_pos).ne').tendsto.comp
    (tendsto_polyPartition4D G R hβ (cons4 (2 * L) M)))
  have hd := (ht1.const_mul 2).sub ht2
  have hcancel : 2 * Real.log (Real.exp c1 * Z1) - Real.log (Real.exp c2 * Z2) =
      exactAxis0Defect G R β L M := by
    rw [Real.log_mul (Real.exp_pos c1).ne' hZ1_pos.ne',
      Real.log_mul (Real.exp_pos c2).ne' hZ2_pos.ne',
      Real.log_exp, Real.log_exp, hc2]
    unfold exactAxis0Defect
    dsimp only [Z1, Z2]
    ring
  rwa [hcancel] at hd

lemma continuous_B_sharp : Continuous SwapDefectSpine.B_sharp := by
  unfold SwapDefectSpine.B_sharp SwapDefectSpine.psi
  have hden : ∀ x : ℝ, 1 + Real.sqrt (1 - (Real.exp x - 1) ^ 2) ≠ 0 :=
    fun x ↦ by linarith [Real.sqrt_nonneg (1 - (Real.exp x - 1) ^ 2)]
  have hpsi_cont : Continuous (fun x : ℝ ↦
      (Real.exp x - 1) / (1 + Real.sqrt (1 - (Real.exp x - 1) ^ 2))) :=
    (Real.continuous_exp.sub continuous_const).div
      (continuous_const.add (Real.continuous_sqrt.comp
        (continuous_const.sub ((Real.continuous_exp.sub continuous_const).pow 2)))) hden
  refine continuous_const.mul (Continuous.log (continuous_const.add (hpsi_cont.pow 2)) ?_)
  intro x
  positivity

lemma continuous_B_map : Continuous SwapDefectSpine.B_map := by
  unfold SwapDefectSpine.B_map
  refine continuous_const.mul
    (Continuous.log (continuous_const.add ((Real.continuous_exp.sub continuous_const).pow 2)) ?_)
  intro x
  positivity

lemma B_map_log_two_eq_B_sharp_log_two :
    SwapDefectSpine.B_map (Real.log 2) = SwapDefectSpine.B_sharp (Real.log 2) := by
  unfold SwapDefectSpine.B_map SwapDefectSpine.B_sharp SwapDefectSpine.psi
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1]
  norm_num

lemma exactAxis0Defect_bounds {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) (hL : 0 < L)
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    letI : NeZero L := ⟨hL.ne'⟩
    letI : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
    0 ≤ exactAxis0Defect G R β L M ∧
      (exactAxis0Defect G R β L M ≤ Real.log 2 →
        exactAxis0Defect G R β (2 * L) M ≤
          SwapDefectSpine.B_sharp (exactAxis0Defect G R β L M)) := by
  let _ : NeZero L := ⟨hL.ne'⟩
  let _ : NeZero (2 * L) := ⟨(Nat.mul_pos two_pos hL).ne'⟩
  have ht1 := tendsto_polyAxis0Defect G R hβ L M
  have ht2 := tendsto_polyAxis0Defect G R hβ (2 * L) M
  have hpoly := fun K : ℕ ↦ polyAxis0Defect_bounds G R hβ K L hL M
  have hnn : 0 ≤ exactAxis0Defect G R β L M :=
    ge_of_tendsto ht1 (Filter.Eventually.of_forall fun K ↦ (hpoly K).1)
  refine ⟨hnn, fun hle ↦ ?_⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hev_lt : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K L M < Real.log 2 :=
      ht1.eventually (gt_mem_nhds hlt)
    have hev_le : ∀ᶠ K : ℕ in atTop,
        polyAxis0Defect G R β K (2 * L) M ≤
          SwapDefectSpine.B_sharp (polyAxis0Defect G R β K L M) :=
      hev_lt.mono fun K hK ↦ (hpoly K).2.2 hK
    exact le_of_tendsto_of_tendsto ht2 (continuous_B_sharp.continuousAt.tendsto.comp ht1) hev_le
  · have hev_bmap : ∀ᶠ K : ℕ in atTop,
        polyAxis0Defect G R β K (2 * L) M ≤
          SwapDefectSpine.B_map (polyAxis0Defect G R β K L M) :=
      Filter.Eventually.of_forall fun K ↦ (hpoly K).2.1
    have hle_bmap : exactAxis0Defect G R β (2 * L) M ≤
        SwapDefectSpine.B_map (exactAxis0Defect G R β L M) :=
      le_of_tendsto_of_tendsto ht2 (continuous_B_map.continuousAt.tendsto.comp ht1) hev_bmap
    have hb_eq : SwapDefectSpine.B_map (exactAxis0Defect G R β L M) =
        SwapDefectSpine.B_sharp (exactAxis0Defect G R β L M) := by
      rw [heq, B_map_log_two_eq_B_sharp_log_two]
    rwa [hb_eq] at hle_bmap

omit [T2Space G] [SecondCountableTopology G] in
lemma wilsonPartition4D_congr_sides {s : G → ℝ} {β : ℝ}
    {N₁ N₂ : Fin 4 → ℕ} [h1 : ∀ μ, NeZero (N₁ μ)] [h2 : ∀ μ, NeZero (N₂ μ)]
    (h : N₁ = N₂) :
    wilsonPartition4D G s β N₁ = wilsonPartition4D G s β N₂ := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

omit [T2Space G] [SecondCountableTopology G] in
lemma exactAxis0Defect_congr {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    {L₁ L₂ : ℕ} [hL1 : NeZero L₁] [hL2 : NeZero L₂]
    {M₁ M₂ : Fin 3 → ℕ} [hM1 : ∀ a, NeZero (M₁ a)] [hM2 : ∀ a, NeZero (M₂ a)]
    (hL : L₁ = L₂) (hM : M₁ = M₂) :
    exactAxis0Defect G R β L₁ M₁ = exactAxis0Defect G R β L₂ M₂ := by
  subst hL
  subst hM
  have hhL : hL1 = hL2 := Subsingleton.elim _ _
  have hhM : hM1 = hM2 := Subsingleton.elim _ _
  subst hhL
  subst hhM
  rfl


/-- Alias `swapDefect4DClamped` coinciding definitionally with `swapDefect4D`. -/
abbrev swapDefect4DClamped (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  swapDefect4D G s β L
/-- **Unconditional `InterfaceICrit` for 4D Compact Lattice Gauge Theory (`interfaceICrit_swapDefect4D_char`):**
    Discharges `InterfaceICrit` for every compact topological group `G` and continuous unitary
    representation `R` via the finite-rank positive-semidefinite polynomial transfer matrix
    `gramSlice`, `Aperanton.trace_pow_eq_sum_eigenvalues_pow`, `SwapDefectSpine.theorem_B_sharp`,
    and `SwapDefectChain.theorem_E_sharp_4d`. -/
theorem interfaceICrit_swapDefect4D_char {d : ℕ} (R : ContUnitaryRep G d) :
    InterfaceICrit (swapDefect4DClamped G (charPlaq G R)) := by
  set s := charPlaq G R
  have hs_inv : ∀ u : G, s u⁻¹ = s u := charPlaq_inv G R
  have hβ_nn : ∀ β : ℝ, 0 ≤ max β 0 := fun β ↦ le_max_right β 0
  let sideOf (N : ℕ) (b : SwapDefectSpine.Box 4) (μ : Fin 4) : ℕ := 2 ^ (b μ) * N
  let gBox (β : ℝ) (N : ℕ) [NeZero N] (b : SwapDefectSpine.Box 4) : ℝ :=
    letI : ∀ μ : Fin 4, NeZero (sideOf N b μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero (b μ) two_ne_zero) (NeZero.ne N)⟩
    Real.log (wilsonPartition4D G s (max β 0) (sideOf N b))
  have hg_sym : ∀ (β : ℝ) (N : ℕ) [NeZero N], SwapDefectSpine.SymBox (gBox β N) := by
    intro β N _ σ b
    have : ∀ μ : Fin 4, NeZero (sideOf N b μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero (b μ) two_ne_zero) (NeZero.ne N)⟩
    dsimp only [gBox]
    refine congrArg Real.log ?_
    exact wilsonPartition4D_perm_axes G hs_inv (max β 0) (sideOf N b) σ
  have hbox_eq_axis0 : ∀ (β : ℝ) (N : ℕ) (hN : 0 < N) (i : Fin 4) (b : SwapDefectSpine.Box 4),
      letI : NeZero N := ⟨hN.ne'⟩
      let L := 2 ^ (b i) * N
      let M : Fin 3 → ℕ := fun a ↦ sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)
      letI : NeZero L := ⟨mul_ne_zero (pow_ne_zero (b i) two_ne_zero) hN.ne'⟩
      letI : ∀ a, NeZero (M a) := fun a ↦
        ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
      SwapDefectSpine.boxDefect (gBox β N) i b =
        exactAxis0Defect G R (max β 0) L M := by
    intro β N hN i b
    have : NeZero N := ⟨hN.ne'⟩
    set b' := b ∘ Equiv.swap 0 i
    have hb'_0 : b' 0 = b i := by simp [b']
    have hperm_def : SwapDefectSpine.boxDefect (gBox β N) 0 b' =
        SwapDefectSpine.boxDefect (gBox β N) i b := by
      have hp := SwapDefectSpine.boxDefect_perm (hg_sym β N) (Equiv.swap 0 i) 0 b
      simpa [b', Equiv.swap_apply_left] using hp
    rw [← hperm_def]
    unfold SwapDefectSpine.boxDefect exactAxis0Defect
    dsimp only [gBox]
    let L := 2 ^ (b i) * N
    let M : Fin 3 → ℕ := fun a ↦ sideOf N b' (Fin.succ a)
    have : NeZero L := ⟨mul_ne_zero (pow_ne_zero (b i) two_ne_zero) hN.ne'⟩
    have : ∀ a, NeZero (M a) := fun a ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N b' μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.bump b' 0 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hside1 : sideOf N b' = cons4 L M := by
      ext μ
      refine Fin.cases ?_ (fun a ↦ rfl) μ
      simp [sideOf, L, hb'_0]
    have hside2 : sideOf N (SwapDefectSpine.bump b' 0 1) = cons4 (2 * L) M := by
      ext μ
      refine Fin.cases ?_ (fun a ↦ ?_) μ
      · simp only [sideOf, SwapDefectSpine.bump, Function.update_self, cons4_zero, hb'_0,
          pow_add, pow_one, L]
        ring
      · simp [sideOf, SwapDefectSpine.bump, M]
    rw [wilsonPartition4D_congr_sides G hside1, wilsonPartition4D_congr_sides G hside2]
  have hswap_eq_box3 : ∀ (β : ℝ) (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.ne'⟩
      swapDefect4DClamped G s β N =
        SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 1 1 1 0) := by
    intro β N hN
    have : NeZero N := ⟨hN.ne'⟩
    unfold swapDefect4DClamped swapDefect4D
    simp only [hN, ↓reduceDIte]
    unfold SwapDefectSpine.boxDefect
    dsimp only [gBox]
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.box4 1 1 1 0) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (((sideOf N (SwapDefectSpine.box4 1 1 1 0)) ∘ Equiv.swap 0 3) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 1 1 1 0) 3 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hhalf : wilsonPartition4D G s (max β 0) (boxHalf4D N) =
        wilsonPartition4D G s (max β 0) (sideOf N (SwapDefectSpine.box4 1 1 1 0)) := by
      have heq_perm : (sideOf N (SwapDefectSpine.box4 1 1 1 0)) ∘ Equiv.swap 0 3 = boxHalf4D N := by
        ext μ
        fin_cases μ <;>
          simp [Function.comp_apply, sideOf, SwapDefectSpine.box4, boxHalf4D, Equiv.swap_apply_def]
      have hp := wilsonPartition4D_perm_axes G hs_inv (max β 0)
        (sideOf N (SwapDefectSpine.box4 1 1 1 0)) (Equiv.swap 0 3)
      exact (wilsonPartition4D_congr_sides G heq_perm.symm).trans hp
    have hfull_eq : boxFull4D N =
        sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 1 1 1 0) 3 1) := by
      ext μ
      fin_cases μ <;>
        simp [sideOf, SwapDefectSpine.bump, SwapDefectSpine.box4, boxFull4D, Function.update]
    rw [hhalf, wilsonPartition4D_congr_sides G hfull_eq]
  have hswap2_eq_box3 : ∀ (β : ℝ) (N : ℕ) (hN : 0 < N),
      letI : NeZero N := ⟨hN.ne'⟩
      swapDefect4DClamped G s β (2 * N) =
        SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 2 2 2 1) := by
    intro β N hN
    have : NeZero N := ⟨hN.ne'⟩
    have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
    have : NeZero (2 * N) := ⟨h2N.ne'⟩
    unfold swapDefect4DClamped swapDefect4D
    simp only [h2N, ↓reduceDIte]
    unfold SwapDefectSpine.boxDefect
    dsimp only [gBox]
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.box4 2 2 2 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (((sideOf N (SwapDefectSpine.box4 2 2 2 1)) ∘ Equiv.swap 0 3) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have : ∀ μ : Fin 4, NeZero (sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 2 2 2 1) 3 1) μ) :=
      fun μ ↦ ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hN.ne'⟩
    have hhalf2 : wilsonPartition4D G s (max β 0) (boxHalf4D (2 * N)) =
        wilsonPartition4D G s (max β 0) (sideOf N (SwapDefectSpine.box4 2 2 2 1)) := by
      have heq_perm : (sideOf N (SwapDefectSpine.box4 2 2 2 1)) ∘ Equiv.swap 0 3 =
          boxHalf4D (2 * N) := by
        ext μ
        (fin_cases μ <;>
          simp [Function.comp_apply, sideOf, SwapDefectSpine.box4, boxHalf4D,
            Equiv.swap_apply_def]); all_goals ring
      have hp := wilsonPartition4D_perm_axes G hs_inv (max β 0)
        (sideOf N (SwapDefectSpine.box4 2 2 2 1)) (Equiv.swap 0 3)
      exact (wilsonPartition4D_congr_sides G heq_perm.symm).trans hp
    have hfull2_eq : boxFull4D (2 * N) =
        sideOf N (SwapDefectSpine.bump (SwapDefectSpine.box4 2 2 2 1) 3 1) := by
      ext μ
      fin_cases μ <;>
        (simp only [sideOf, SwapDefectSpine.bump, SwapDefectSpine.box4, boxFull4D,
          Function.update]; simp; ring)
    rw [hhalf2, wilsonPartition4D_congr_sides G hfull2_eq]
  refine ⟨fun β N ↦ ?_, fun β N hbar ↦ ?_⟩
  · by_cases hN : 0 < N
    · have : NeZero N := ⟨hN.ne'⟩
      rw [hswap_eq_box3 β N hN, hbox_eq_axis0 β N hN 3 (SwapDefectSpine.box4 1 1 1 0)]
      exact (exactAxis0Defect_bounds G R (hβ_nn β) (2 ^ ((SwapDefectSpine.box4 1 1 1 0) 3) * N)
        (Nat.mul_pos (pow_pos two_pos _) hN) _).1
    · have hN0 : N = 0 := by omega
      subst hN0
      simp [swapDefect4DClamped, swapDefect4D]
  · by_cases hN : 0 < N
    · have : NeZero N := ⟨hN.ne'⟩
      have hpos : ∀ (i : Fin 4) (b : SwapDefectSpine.Box 4),
          0 ≤ SwapDefectSpine.boxDefect (gBox β N) i b := by
        intro i b
        rw [hbox_eq_axis0 β N hN i b]
        exact (exactAxis0Defect_bounds G R (hβ_nn β) (2 ^ (b i) * N)
          (Nat.mul_pos (pow_pos two_pos _) hN) _).1
      have hdoub : ∀ (i : Fin 4) (b : SwapDefectSpine.Box 4),
          SwapDefectSpine.boxDefect (gBox β N) i b ≤ Real.log 2 →
            SwapDefectSpine.boxDefect (gBox β N) i (SwapDefectSpine.bump b i 1) ≤
              SwapDefectSpine.B_sharp (SwapDefectSpine.boxDefect (gBox β N) i b) := by
        intro i b hle_log
        have hM_eq : (fun a : Fin 3 ↦ sideOf N ((SwapDefectSpine.bump b i 1) ∘ Equiv.swap 0 i) (Fin.succ a)) =
            (fun a : Fin 3 ↦ sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)) := by
          ext a
          have hne_i : (Equiv.swap (0 : Fin 4) i) (Fin.succ a) ≠ i := by
            intro heq
            have h0 : Fin.succ a = 0 := (Equiv.swap (0 : Fin 4) i).injective
              (heq.trans (Equiv.swap_apply_left (0 : Fin 4) i).symm)
            exact Fin.succ_ne_zero a h0
          simp [sideOf, SwapDefectSpine.bump, hne_i]
        have hL_eq : 2 ^ (SwapDefectSpine.bump b i 1 i) * N = 2 * (2 ^ (b i) * N) := by
          simp only [SwapDefectSpine.bump, Function.update_self, pow_add, pow_one]
          ring
        have hb1 := hbox_eq_axis0 β N hN i b
        have hb2 := hbox_eq_axis0 β N hN i (SwapDefectSpine.bump b i 1)
        dsimp only at hb1 hb2
        rw [hb1] at hle_log ⊢
        rw [hb2]
        have : NeZero (2 ^ (b i) * N) := ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
        have : NeZero (2 * (2 ^ (b i) * N)) :=
          ⟨(Nat.mul_pos two_pos (Nat.mul_pos (pow_pos two_pos _) hN)).ne'⟩
        have : NeZero (2 ^ (SwapDefectSpine.bump b i 1 i) * N) :=
          ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
        have : ∀ a : Fin 3, NeZero (sideOf N (b ∘ Equiv.swap 0 i) (Fin.succ a)) :=
          fun a ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
        have : ∀ a : Fin 3, NeZero (sideOf N ((SwapDefectSpine.bump b i 1) ∘ Equiv.swap 0 i) (Fin.succ a)) :=
          fun a ↦ ⟨(Nat.mul_pos (pow_pos two_pos _) hN).ne'⟩
        rw [exactAxis0Defect_congr G R (max β 0) hL_eq hM_eq]
        exact (exactAxis0Defect_bounds G R (hβ_nn β) (2 ^ (b i) * N)
          (Nat.mul_pos (pow_pos two_pos _) hN) _).2 hle_log
      have hA0 : SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 1 1 1 0) ≤ 1 / 80 := by
        rwa [← hswap_eq_box3 β N hN]
      have hE1 := (SwapDefectChain.theorem_E_sharp_4d (gBox β N) (hg_sym β N) hpos hdoub hA0 1).1
      rw [hswap2_eq_box3 β N hN, hswap_eq_box3 β N hN]
      calc SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 2 2 2 1)
          ≤ (68 * SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 1 1 1 0)) ^ (2 ^ 1) / 68 := hE1
        _ = 68 * (SwapDefectSpine.boxDefect (gBox β N) 3 (SwapDefectSpine.box4 1 1 1 0)) ^ 2 := by ring
    · have hN0 : N = 0 := by omega
      subst hN0
      simp [swapDefect4DClamped, swapDefect4D]

end CharTransferMatrix

section CarrierICrit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Every `CompactNonAbelianGaugeCarrier G d` unconditionally satisfies `InterfaceICrit` on its
    4D Haar product-measure Wilson swap defect `swapDefect4D G C.wilsonPlaq`. -/
theorem CompactNonAbelianGaugeCarrier.interfaceICrit_swapDefect4D {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) :
    InterfaceICrit (swapDefect4D G C.wilsonPlaq) :=
  interfaceICrit_swapDefect4D_char G C.rep

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma CompactNonAbelianGaugeCarrier.continuous_wilsonPlaq {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) :
    Continuous C.wilsonPlaq :=
  continuous_charPlaq G C.rep

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma CompactNonAbelianGaugeCarrier.wilsonPlaq_conj {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (h u : G) :
    C.wilsonPlaq (h * u * h⁻¹) = C.wilsonPlaq u :=
  charPlaq_conj G C.rep h u

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma CompactNonAbelianGaugeCarrier.wilsonPlaq_inv {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (u : G) :
    C.wilsonPlaq u⁻¹ = C.wilsonPlaq u :=
  charPlaq_inv G C.rep u

end CarrierICrit

/-! ## Section 4B. Remediated `MassGapChain` Welds (`F12` Discharged) -/

section ConcreteSwapDefectAndRemediatedWeld

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
/-- **Positive-Time Reflection-Positive Variance (`HasPositiveTimeVariance`):**
    Structural multi-state property shared by lattice gauge theories (`ymExpect4D_beta_zero_char_variance`)
    and every continuum theory with `dim ℋ_OS ≥ 2`: there exists `a₀ ∈ 𝔇.Pos` whose reflection-positive
    variance `ev(refl a₀ * a₀) - (ev a₀)^2` is strictly positive.
    Excludes the 1D `Obs = ℝ` vacuum-only model (`P-F12-1`), any datum with scalar-only `Pos = ⊥`
    (`P-F12-2`), and any ultralocal zero-propagator contact model. -/
def HasPositiveTimeVariance (𝔇 : EuclideanDatum) : Prop :=
  ∃ a₀ ∈ 𝔇.Pos, 0 < 𝔇.ev (𝔇.refl a₀ * a₀) - (𝔇.ev a₀) ^ 2

/-- **Non-Zero Excited OS Hilbert Subspace (`excited_osHilbert_state_of_positiveTimeVariance`):**
    Under `HasPositiveTimeVariance 𝔇`, the reconstructed Osterwalder-Schrader Hilbert space
    `OSHilbert 𝔇.toOSData` contains a strictly nonzero state `ψ` orthogonal to `osVacuum 𝔇.toOSData`
    (`dim ℋ_OS ≥ 2`), ensuring `HasMassGap` acts non-vacuously on `(ℝ ∙ osVacuum)ᗮ`. -/
theorem excited_osHilbert_state_of_positiveTimeVariance
    {𝔇 : EuclideanDatum} (hvar : HasPositiveTimeVariance 𝔇) :
    ∃ ψ : OSHilbert 𝔇.toOSData, ⟪osVacuum 𝔇.toOSData, ψ⟫ = 0 ∧ ψ ≠ 0 := by
  rcases hvar with ⟨a₀, ha₀_mem, hpos⟩
  set x₀ : 𝔇.Pos := ⟨a₀, ha₀_mem⟩
  set ψ : OSHilbert 𝔇.toOSData := osPerp 𝔇.toOSData (osEmbed 𝔇.toOSData x₀)
  refine ⟨ψ, ?_, ?_⟩
  · simp only [ψ, osPerp, inner_sub_right, inner_smul_right, osVacuum_inner_self, mul_one, sub_self]
  · intro hψ0
    have hnorm0 : ‖ψ‖ ^ 2 = 0 := by rw [hψ0, norm_zero, sq, mul_zero]
    have hperp_eq : ψ = osEmbed 𝔇.toOSData (x₀ - (𝔇.toOSData.S x₀ 𝔇.toOSData.u0) • 𝔇.toOSData.u0) :=
      osPerp_embed 𝔇.toOSData x₀
    rw [hperp_eq, osEmbed_norm_sq] at hnorm0
    set c : ℝ := 𝔇.toOSData.S x₀ 𝔇.toOSData.u0
    have hc : c = 𝔇.ev a₀ := by
      change 𝔇.rpForm x₀ 1 = 𝔇.ev a₀
      rw [EuclideanDatum.rpForm_apply]
      simp [x₀, 𝔇.ev_refl]
    have hxx : 𝔇.toOSData.S x₀ x₀ = 𝔇.ev (𝔇.refl a₀ * a₀) := rfl
    have hexp2 : 𝔇.toOSData.S (x₀ - c • 𝔇.toOSData.u0) (x₀ - c • 𝔇.toOSData.u0) =
        𝔇.toOSData.S x₀ x₀ - c ^ 2 := by
      have hsym : 𝔇.toOSData.S 𝔇.toOSData.u0 x₀ = c := 𝔇.toOSData.S_symm 𝔇.toOSData.u0 x₀
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hsym, 𝔇.toOSData.S_u0]
      change 𝔇.toOSData.S x₀ x₀ - c * c - c * (c - c * 1) = _
      ring
    rw [hexp2, hxx, hc] at hnorm0
    linarith

/-- **Non-Zero Connected 4-Point Field Cumulant (`HasNonZeroFourthFieldCumulant`):**
    Some smeared local field `a ∈ 𝔇.fields` has non-zero fourth cumulant
    `ev((a - ev a)^4) - 3 * (ev((a - ev a)^2))^2 ≠ 0`. Refuses every Gaussian / generalized-free
    datum (`P-F12-3`). -/
def HasNonZeroFourthFieldCumulant (𝔇 : EuclideanDatum) : Prop :=
  ∃ a ∈ 𝔇.fields,
    𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 4) -
      3 * (𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 2)) ^ 2 ≠ 0

/-- **Derivation of `NotGeneralizedFree` from Non-Zero Fourth Cumulant
    (`notGeneralizedFree_of_fourthCumulant_ne_zero`, curing `F12` clause `2(d)`):**
    Rather than passing `I_NT : 𝔇.NotGeneralizedFree` through untouched, a non-zero connected
    fourth cumulant implies `𝔇.NotGeneralizedFree` as a theorem. -/
theorem notGeneralizedFree_of_fourthCumulant_ne_zero
    {𝔇 : EuclideanDatum} (hcum : HasNonZeroFourthFieldCumulant 𝔇) :
    𝔇.NotGeneralizedFree := by
  rcases hcum with ⟨a, ha_mem, hne⟩
  refine ⟨a, ha_mem, ?_⟩
  intro hgauss
  have h2 := hgauss 2
  apply hne
  have hring : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [show (2 : ℕ) + 2 = 4 from rfl, hring] at h2
  nlinarith [h2]


omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- Zero swap defect along the rungs (`A (β m) (rungN M m) = 0`, e.g. `β = 0`) is structurally
    incompatible with `HasPositiveTimeVariance` under `(I_STATE, I_E1)`: positive-time variance
    forces strictly positive swap defect along the rungs. -/
theorem zero_swapDefect_excludes_positiveTimeVariance
    (A : ℝ → ℕ → ℝ) (a_UV : ℝ) (_ha_UV : 0 < a_UV) (β : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hA0 : ∀ m : ℕ, A (β m) (rungN M m) = 0)
    (𝔇 : EuclideanDatum) (evLat : ℕ → 𝔇.Obs →ₗ[ℝ] ℝ) (Ksup : 𝔇.Obs → ℕ → ℝ)
    (I_STATE : InterfaceIState A a_UV β M 𝔇 evLat Ksup)
    (I_E1 : InterfaceIE1 a_UV 𝔇 evLat Ksup) :
    ¬ HasPositiveTimeVariance 𝔇 := by
  rintro ⟨x, hx, hpos⟩
  have h13 : Tendsto (fun m : ℕ ↦ (13 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hR : Tendsto (fun m : ℕ ↦ a_UV / (13 : ℝ) ^ m * ((1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa [mul_one] using (tendsto_const_nhds.div_atTop h13)
  have hlim1 := I_E1.hlim_shift x hx 0 le_rfl (fun _ ↦ 1) hR
  have hlim2 := (I_E1.hlim x).pow 2
  have hlim_sub := hlim1.sub hlim2
  rw [𝔇.trans_zero] at hlim_sub
  have hzero_seq : ∀ m : ℕ,
      evLat m (𝔇.refl x * 𝔇.trans (a_UV / (13 : ℝ) ^ m * ((1 : ℕ) : ℝ)) x) -
        (evLat m x) ^ 2 = 0 := by
    intro m
    have hcold : A (β m) (rungN M m) ≤ 1 / 80 := by rw [hA0 m]; norm_num
    have hcl := I_STATE.hcluster x hx m 1 hcold
    have hNpos : (0 : ℝ) < (rungN M m : ℝ) := by exact_mod_cast rungN_pos hM m
    have hexp_ne : ((1 : ℕ) : ℝ) / (rungN M m : ℝ) ≠ 0 := by positivity
    rw [hA0 m, mul_zero, Real.zero_rpow hexp_ne, mul_zero] at hcl
    exact abs_nonpos_iff.mp hcl
  simp_rw [hzero_seq] at hlim_sub
  have heq0 : 𝔇.ev (𝔇.refl x * x) - (𝔇.ev x) ^ 2 = 0 :=
    tendsto_nhds_unique hlim_sub tendsto_const_nhds
  linarith


/-- Connected 4-point moment cumulant `U_4(a) = ⟨(a - ⟨a⟩)^4⟩ - 3 ⟨(a - ⟨a⟩)^2⟩^2`. -/
def ConnectedCumulant4 (𝔇 : EuclideanDatum) (a : 𝔇.Obs) : ℝ :=
  𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 4) -
    3 * (𝔇.ev ((a - algebraMap ℝ 𝔇.Obs (𝔇.ev a)) ^ 2)) ^ 2

/-- **Negative Connected 4-Point Field Cumulant (`HasNegativeConnectedFourCumulant`):**
    Lebowitz/Newman-type negative fourth cumulant `U_4(a) < 0` on a smeared local field `a ∈ 𝔇.fields`,
    refuting every Gaussian / generalized-free datum (`P-F12-3`). -/
def HasNegativeConnectedFourCumulant (𝔇 : EuclideanDatum) : Prop :=
  ∃ a ∈ 𝔇.fields, ConnectedCumulant4 𝔇 a < 0

/-- **Derivation of `NotGeneralizedFree` from Negative Fourth Cumulant
    (`notGeneralizedFree_of_hasNegativeConnectedFourCumulant`, curing `F12` clause `2(d)`):**
    Derives `𝔇.NotGeneralizedFree` as a theorem rather than passing `I_NT` through untouched. -/
theorem notGeneralizedFree_of_hasNegativeConnectedFourCumulant
    {𝔇 : EuclideanDatum} (hcum : HasNegativeConnectedFourCumulant 𝔇) :
    𝔇.NotGeneralizedFree := by
  rcases hcum with ⟨a, ha_mem, hlt⟩
  exact notGeneralizedFree_of_fourthCumulant_ne_zero ⟨a, ha_mem, ne_of_lt hlt⟩

/-- **Remediated Concrete 4D Lattice-to-Continuum Mass-Gap Weld
    (`continuum_4d_lattice_yang_mills_weld`, discharging `F12`):**
    Anchors `MassGapChain.continuum_yang_mills_mass_gap_weld` on:
    1. A compact non-abelian topological gauge group `G` with continuous subspace-irreducible
       unitary representation of dimension `2 ≤ d` (`CompactNonAbelianGaugeCarrier G d`,
       inhabited by `su2GaugeCarrier` on `SU2Group` and refuting every abelian group);
    2. The concrete 4D Haar product-measure swap defect `swapDefect4D G C.wilsonPlaq` on
       `linkHaar4D G N`, with `InterfaceICrit` **proved unconditionally inside the kernel** via
       `C.interfaceICrit_swapDefect4D` (`gramSlice` transfer matrix);
    3. Multi-state reflection-positive variance `hPosVar : HasPositiveTimeVariance I_OS`
       (refuting `Obs = ℝ` `P-F12-1`, scalar-only `Pos = ⊥` `P-F12-2`, ultralocal contact models,
       and `β = 0` zero-swap rungs via `zero_swapDefect_excludes_positiveTimeVariance`, and
       proving `∃ ψ, ⟪osVacuum, ψ⟫ = 0 ∧ ψ ≠ 0` so `dim ℋ_OS ≥ 2`).
    **Open-Slot Disclosure (`K-F12-3`):** No `O(4)`-covariant 4D `EuclideanDatum` term jointly
    inhabiting `(I_OS, hPosVar)` with the 4D crossover interfaces (`I_BASE`, `I_RUNG3`,
    `I_STATE`, `I_E1`) is built in the library yet; those four named slots remain explicit hypotheses. -/
theorem continuum_4d_lattice_yang_mills_weld {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (β_UV a_UV : ℝ) (ha_UV : 0 < a_UV)
    (I_BASE : InterfaceIBase (swapDefect4D G C.wilsonPlaq) β_UV)
    (I_RUNG3 : InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) β_UV)
    (I_OS : EuclideanDatum)
    (hPosVar : HasPositiveTimeVariance I_OS)
    (evLat : ℕ → I_OS.Obs →ₗ[ℝ] ℝ) (Ksup : I_OS.Obs → ℕ → ℝ)
    (I_STATE : InterfaceIState (swapDefect4D G C.wilsonPlaq) a_UV (rungβ I_RUNG3)
      (2 * I_BASE.L_ss) I_OS evLat Ksup)
    (I_E1 : InterfaceIE1 a_UV I_OS evLat Ksup) :
    letI : NeZero I_BASE.L_ss := ⟨I_BASE.hL_ss.ne'⟩
    (¬ ∀ g h : G, g * h = h * g) ∧
    (0 < wilsonPartition4D G C.wilsonPlaq β_UV (boxFull4D I_BASE.L_ss)) ∧
    (∀ m : ℕ, swapDefect4D G C.wilsonPlaq (rungβ I_RUNG3 m) (rungN (2 * I_BASE.L_ss) m) ≤ 1 / 80) ∧
    (∃ ψ : OSHilbert I_OS.toOSData, ⟪osVacuum I_OS.toOSData, ψ⟫ = 0 ∧ ψ ≠ 0) ∧
    I_OS.HasMassGap ((13 / 80 : ℝ) / (2 * (I_BASE.L_ss : ℝ) * a_UV)) := by
  let _ : NeZero I_BASE.L_ss := ⟨I_BASE.hL_ss.ne'⟩
  have hweld := continuum_yang_mills_mass_gap_weld (swapDefect4D G C.wilsonPlaq) β_UV a_UV ha_UV
    C.interfaceICrit_swapDefect4D I_BASE I_RUNG3 I_OS evLat Ksup I_STATE I_E1
  have _hgauge_inv := wilsonBoltzmann4D_gauge_invariant (N := boxFull4D I_BASE.L_ss)
    C.wilsonPlaq C.wilsonPlaq_conj β_UV
  have _hsym := symBox_log_wilsonPartition4D G C.wilsonPlaq_inv β_UV
  exact ⟨C.not_mul_comm, wilsonPartition4D_pos G C.continuous_wilsonPlaq β_UV (boxFull4D I_BASE.L_ss),
    hweld.1, excited_osHilbert_state_of_positiveTimeVariance hPosVar, hweld.2⟩

/-- **Remediated Concrete 4D Weld with Derived Non-Triviality
    (`continuum_4d_lattice_yang_mills_gap_and_nontriviality`):**
    Replaces the pass-through `I_NT` assumption of `MassGapChain` with
    `hCum4 : HasNegativeConnectedFourCumulant I_OS` (refusing Gaussian `P-F12-3`) and derives
    `I_OS.NotGeneralizedFree` inside the theorem. -/
theorem continuum_4d_lattice_yang_mills_gap_and_nontriviality {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d)
    (β_UV a_UV : ℝ) (ha_UV : 0 < a_UV)
    (I_BASE : InterfaceIBase (swapDefect4D G C.wilsonPlaq) β_UV)
    (I_RUNG3 : InterfaceIRung3 (swapDefect4D G C.wilsonPlaq) β_UV)
    (I_OS : EuclideanDatum)
    (hPosVar : HasPositiveTimeVariance I_OS)
    (hCum4 : HasNegativeConnectedFourCumulant I_OS)
    (evLat : ℕ → I_OS.Obs →ₗ[ℝ] ℝ) (Ksup : I_OS.Obs → ℕ → ℝ)
    (I_STATE : InterfaceIState (swapDefect4D G C.wilsonPlaq) a_UV (rungβ I_RUNG3)
      (2 * I_BASE.L_ss) I_OS evLat Ksup)
    (I_E1 : InterfaceIE1 a_UV I_OS evLat Ksup) :
    (∃ ψ : OSHilbert I_OS.toOSData, ⟪osVacuum I_OS.toOSData, ψ⟫ = 0 ∧ ψ ≠ 0) ∧
    I_OS.HasMassGap ((13 / 80 : ℝ) / (2 * (I_BASE.L_ss : ℝ) * a_UV)) ∧
    I_OS.NotGeneralizedFree := by
  have hw := continuum_4d_lattice_yang_mills_weld G C β_UV a_UV ha_UV
    I_BASE I_RUNG3 I_OS hPosVar evLat Ksup I_STATE I_E1
  exact ⟨hw.2.2.2.1, hw.2.2.2.2, notGeneralizedFree_of_hasNegativeConnectedFourCumulant hCum4⟩

end ConcreteSwapDefectAndRemediatedWeld
/-! ## Section 5. Constructive Kernel Settlement of `2(e)` (`K-F12-4`) & Multi-State `OSData` -/

section ConstructiveF12Witnesses

/-- Abelian exponent-2 group on `Finset (Fin 4 → ℝ)` via symmetric difference, modeling products
    `σ_S = ∏_{x ∈ S} σ_x` of i.i.d. two-valued spins `σ_x ∈ {-1, +1}` on `ℝ⁴`. -/
structure SpinSet4D where
  pts : Finset (Fin 4 → ℝ)
  deriving DecidableEq

namespace SpinSet4D

@[ext]
lemma ext {a b : SpinSet4D} (h : a.pts = b.pts) : a = b := by
  cases a; cases b; congr

instance : CommGroup SpinSet4D where
  mul a b := ⟨symmDiff a.pts b.pts⟩
  one := ⟨∅⟩
  inv a := a
  mul_assoc a b c := ext (symmDiff_assoc a.pts b.pts c.pts)
  one_mul a := ext (bot_symmDiff a.pts)
  mul_one a := ext (symmDiff_bot a.pts)
  inv_mul_cancel a := ext (symmDiff_self a.pts)
  mul_comm a b := ext (symmDiff_comm a.pts b.pts)

@[simp] lemma one_pts : (1 : SpinSet4D).pts = ∅ := rfl
@[simp] lemma mul_pts (a b : SpinSet4D) : (a * b).pts = symmDiff a.pts b.pts := rfl
@[simp] lemma mul_self_eq_one (a : SpinSet4D) : a * a = 1 := inv_mul_cancel a

lemma mul_eq_one_iff (a b : SpinSet4D) : a * b = 1 ↔ a = b := by
  constructor
  · intro h
    calc a = a * (b * b) := by rw [mul_self_eq_one, mul_one]
      _ = (a * b) * b := (mul_assoc a b b).symm
      _ = b := by rw [h, one_mul]
  · rintro rfl
    exact mul_self_eq_one a

/-- Functorial action of an injection `f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ)` as a `MonoidHom`. -/
def mapEmb (f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ)) : SpinSet4D →* SpinSet4D where
  toFun a := ⟨a.pts.map f⟩
  map_one' := ext (Finset.map_empty f)
  map_mul' a b := by
    apply ext
    ext y
    simp only [mul_pts, Finset.mem_symmDiff, Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with ⟨hxa, hxnb⟩ | ⟨hxb, hxna⟩
      · exact Or.inl ⟨⟨x, hxa, rfl⟩, fun ⟨x', hx', heq⟩ ↦ hxnb (f.injective heq ▸ hx')⟩
      · exact Or.inr ⟨⟨x, hxb, rfl⟩, fun ⟨x', hx', heq⟩ ↦ hxna (f.injective heq ▸ hx')⟩
    · rintro (⟨⟨x, hxa, rfl⟩, hnb⟩ | ⟨⟨x, hxb, rfl⟩, hna⟩)
      · exact ⟨x, Or.inl ⟨hxa, fun hxb ↦ hnb ⟨x, hxb, rfl⟩⟩, rfl⟩
      · exact ⟨x, Or.inr ⟨hxb, fun hxa ↦ hna ⟨x, hxa, rfl⟩⟩, rfl⟩

@[simp] lemma mapEmb_pts (f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ)) (s : SpinSet4D) :
    (mapEmb f s).pts = s.pts.map f := rfl

lemma mapEmb_refl : mapEmb (Function.Embedding.refl (Fin 4 → ℝ)) = MonoidHom.id SpinSet4D := by
  ext s : 1
  apply ext
  simp

lemma mapEmb_trans (f g : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ)) :
    (mapEmb g).comp (mapEmb f) = mapEmb (f.trans g) := by
  ext s : 1
  apply ext
  ext y
  simp only [mapEmb_pts, MonoidHom.coe_comp, Function.comp_apply, Finset.mem_map,
    Function.Embedding.trans_apply]
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩

lemma mapEmb_injective (f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ)) :
    Function.Injective (mapEmb f) := by
  intro a b hab
  apply ext
  have hpts : a.pts.map f = b.pts.map f := congrArg SpinSet4D.pts hab
  exact Finset.map_injective f hpts

end SpinSet4D

/-- Commutative observable algebra `MonoidAlgebra ℝ SpinSet4D` of finite linear combinations of
    spin products on `ℝ⁴`. -/
abbrev SpinObs4D : Type := MonoidAlgebra ℝ SpinSet4D

/-- Expectation functional `ev(∑ c_S σ_S) = c_∅` (`p.coeff 1`). -/
def spinEv4D : SpinObs4D →ₗ[ℝ] ℝ where
  toFun p := p.coeff 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma spinEv4D_apply (p : SpinObs4D) : spinEv4D p = p.coeff 1 := rfl

lemma spinEv4D_one : spinEv4D 1 = 1 :=
  MonoidAlgebra.coeff_one_one

lemma spinEv4D_sq_nonneg (p : SpinObs4D) : 0 ≤ spinEv4D (p * p) := by
  classical
  rw [spinEv4D_apply, MonoidAlgebra.coeff_mul]
  have hsum : (p.coeff.sum fun a₁ r₁ ↦ p.coeff.sum fun a₂ r₂ ↦ if a₁ * a₂ = 1 then r₁ * r₂ else 0) =
      ∑ a ∈ p.coeff.support, p.coeff a * p.coeff a := by
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun a₁ ha₁ ↦ ?_
    dsimp only
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro a₂ _ hne
      have hne' : a₁ * a₂ ≠ 1 := by
        rwa [ne_eq, SpinSet4D.mul_eq_one_iff, eq_comm]
      simp [hne']
    · intro hnot
      exact absurd ha₁ hnot
  rw [hsum]
  exact Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (p.coeff a)

/-- Algebra endomorphism on `SpinObs4D` induced by an injective map on `ℝ⁴`. -/
def spinMapAlgHom (f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ)) : SpinObs4D →ₐ[ℝ] SpinObs4D :=
  MonoidAlgebra.mapDomainAlgHom ℝ ℝ (SpinSet4D.mapEmb f)

lemma spinMapAlgHom_single (f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ)) (s : SpinSet4D) (r : ℝ) :
    spinMapAlgHom f (MonoidAlgebra.single s r) = MonoidAlgebra.single (SpinSet4D.mapEmb f s) r := by
  simp [spinMapAlgHom]

lemma spinEv4D_map (f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ)) (p : SpinObs4D) :
    spinEv4D (spinMapAlgHom f p) = spinEv4D p := by
  classical
  refine MonoidAlgebra.induction_linear p (by simp)
    (fun a b ha hb ↦ by simp [ha, hb]) (fun s r ↦ ?_)
  rw [spinMapAlgHom_single, spinEv4D_apply, spinEv4D_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  have hinj : SpinSet4D.mapEmb f s = 1 ↔ s = 1 := by
    constructor
    · intro h
      exact SpinSet4D.mapEmb_injective f (h.trans (map_one _).symm)
    · rintro rfl
      exact map_one _
  simp [hinj]

lemma spinMapAlgHom_support_forall (f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ))
    (Q : SpinSet4D → Prop) (p : SpinObs4D)
    (hp : ∀ a ∈ p.coeff.support, Q (SpinSet4D.mapEmb f a)) :
    ∀ s ∈ (spinMapAlgHom f p).coeff.support, Q s := by
  classical
  have hdecomp : p = ∑ a ∈ p.coeff.support, MonoidAlgebra.single a (p.coeff a) :=
    (MonoidAlgebra.sum_coeff_single p).symm
  rw [hdecomp, map_sum]
  have hstep : ∀ u : Finset SpinSet4D, (∀ a ∈ u, Q (SpinSet4D.mapEmb f a)) →
      ∀ s ∈ (∑ a ∈ u, spinMapAlgHom f (MonoidAlgebra.single a (p.coeff a))).coeff.support, Q s := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _ s hs
      simp at hs
    | @insert a u hau ih =>
      intro hu s hs
      rw [Finset.sum_insert hau, MonoidAlgebra.coeff_add] at hs
      rcases Finset.mem_union.mp (Finsupp.support_add hs) with hsa | hsu
      · rw [spinMapAlgHom_single, MonoidAlgebra.coeff_single] at hsa
        have heq : s = SpinSet4D.mapEmb f a :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hsa)
        rw [heq]
        exact hu a (Finset.mem_insert_self a u)
      · exact ih (fun b hb ↦ hu b (Finset.mem_insert_of_mem hb)) s hsu
  exact hstep p.coeff.support hp

/-- Embedding of `ℝ⁴` by an orthogonal matrix `R ∈ O(4)`. -/
def orthEmb4D (R : Matrix.orthogonalGroup (Fin 4) ℝ) : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ) where
  toFun x := R.1.mulVec x
  inj' x y hxy := by
    dsimp at hxy
    have horth : star R.1 * R.1 = 1 := (Unitary.mem_iff.mp R.2).1
    calc x = (star R.1 * R.1).mulVec x := by rw [horth, Matrix.one_mulVec]
      _ = (star R.1).mulVec (R.1.mulVec x) := (Matrix.mulVec_mulVec x (star R.1) R.1).symm
      _ = (star R.1).mulVec (R.1.mulVec y) := by rw [hxy]
      _ = (star R.1 * R.1).mulVec y := Matrix.mulVec_mulVec y (star R.1) R.1
      _ = y := by rw [horth, Matrix.one_mulVec]

@[simp] lemma orthEmb4D_apply (R : Matrix.orthogonalGroup (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    orthEmb4D R x = R.1.mulVec x := rfl

/-- Embedding of `ℝ⁴` by translation `+ v`. -/
def transEmb4D (v : Fin 4 → ℝ) : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ) where
  toFun x := x + v
  inj' := add_left_injective v

@[simp] lemma transEmb4D_apply (v x : Fin 4 → ℝ) :
    transEmb4D v x = x + v := rfl

/-- Euclidean time-reflection matrix `diag(-1, 1, 1, 1) ∈ O(4)`. -/
def thetaMat4D : Matrix.orthogonalGroup (Fin 4) ℝ :=
  ⟨Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1), by
    have hstar : star (Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1)) =
        Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    have hsq : Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1) *
        Matrix.diagonal (fun i : Fin 4 ↦ if i = 0 then (-1 : ℝ) else 1) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2
      ext i
      split_ifs <;> norm_num
    exact Unitary.mem_iff.mpr ⟨by rw [hstar, hsq], by rw [hstar, hsq]⟩⟩

/-- Positive-time subalgebra `Pos` of `SpinObs4D`: combinations of `σ_S` with `S ⊆ {x | 0 < x 0}`. -/
def spinPosSubalg : Subalgebra ℝ SpinObs4D where
  carrier := {p | ∀ s ∈ p.coeff.support, ∀ x ∈ s.pts, 0 < x 0}
  mul_mem' {p q} hp hq s hs := by
    classical
    intro x hx
    have hne : (p * q).coeff s ≠ 0 := Finsupp.mem_support_iff.mp hs
    rw [MonoidAlgebra.coeff_mul] at hne
    have hex : ∃ a ∈ p.coeff.support, ∃ b ∈ q.coeff.support, a * b = s := by
      by_contra hall
      push Not at hall
      apply hne
      unfold Finsupp.sum
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      dsimp only
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hne_ab : a * b ≠ s := hall a ha b hb
      simp [hne_ab]
    rcases hex with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_symmDiff.mp hx with ⟨hxa, _⟩ | ⟨hxb, _⟩
    · exact hp a ha x hxa
    · exact hq b hb x hxb
  one_mem' s hs x hx := by
    have hs1 : s = 1 := by
      by_contra hne
      have h0 : (1 : SpinObs4D).coeff s = 0 := Finsupp.single_eq_of_ne hne
      exact (Finsupp.mem_support_iff.mp hs) h0
    subst hs1
    simp at hx
  add_mem' {p q} hp hq s hs x hx := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with hp' | hq'
    · exact hp s hp' x hx
    · exact hq s hq' x hx
  algebraMap_mem' r s hs x hx := by
    have hs1 : s = 1 := by
      by_contra hne
      have h0 : (algebraMap ℝ SpinObs4D r).coeff s = 0 :=
        Finsupp.single_eq_of_ne hne
      exact (Finsupp.mem_support_iff.mp hs) h0
    subst hs1
    simp at hx

lemma spinEv4D_refl_mul_pos {p q : SpinObs4D}
    (hp : p ∈ spinPosSubalg) (hq : q ∈ spinPosSubalg) :
    spinEv4D (spinMapAlgHom (orthEmb4D thetaMat4D) p * q) = spinEv4D p * spinEv4D q := by
  classical
  set rp := spinMapAlgHom (orthEmb4D thetaMat4D) p
  have hrp_neg : ∀ s ∈ rp.coeff.support, ∀ y ∈ s.pts, y 0 < 0 := by
    refine spinMapAlgHom_support_forall (orthEmb4D thetaMat4D)
      (fun s ↦ ∀ y ∈ s.pts, y 0 < 0) p fun a ha y hy ↦ ?_
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    have hx0 : 0 < x 0 := hp a ha x hx
    have hth : (orthEmb4D thetaMat4D x) 0 = -x 0 := by
      simp [orthEmb4D, thetaMat4D, Matrix.mulVec_diagonal]
    linarith
  rw [spinEv4D_apply, MonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  have hterm : ∀ a ∈ rp.coeff.support,
      (∑ b ∈ q.coeff.support, if a * b = 1 then rp.coeff a * q.coeff b else 0) =
        if a = 1 then rp.coeff 1 * q.coeff 1 else 0 := by
    intro a ha
    by_cases ha1 : a = 1
    · subst ha1
      by_cases h1q : (1 : SpinSet4D) ∈ q.coeff.support
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single 1]
        · simp
        · intro b _ hb1
          simp [hb1]
        · intro hnot
          exact absurd h1q hnot
      · simp only [↓reduceIte, Finsupp.notMem_support_iff.mp h1q, mul_zero]
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        have hb1 : b ≠ 1 := fun h ↦ h1q (h ▸ hb)
        simp [hb1]
    · simp only [ha1, ↓reduceIte]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hne_ab : a * b ≠ 1 := by
        rw [ne_eq, SpinSet4D.mul_eq_one_iff]
        intro hab
        subst hab
        have hne_empty : a.pts.Nonempty := by
          refine Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ ha1 (SpinSet4D.ext hemp)
        obtain ⟨y, hy⟩ := hne_empty
        have hneg := hrp_neg a ha y hy
        have hpos := hq a hb y hy
        linarith
      simp [hne_ab]
  have hsum1 :
      (∑ a ∈ rp.coeff.support, ∑ b ∈ q.coeff.support,
        if a * b = 1 then rp.coeff a * q.coeff b else 0) =
      rp.coeff 1 * q.coeff 1 := by
    rw [Finset.sum_congr rfl hterm]
    by_cases h1rp : (1 : SpinSet4D) ∈ rp.coeff.support
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro a _ ha1
        simp [ha1]
      · intro hnot
        exact absurd h1rp hnot
    · rw [Finsupp.notMem_support_iff.mp h1rp, zero_mul]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha1 : a ≠ 1 := fun h ↦ h1rp (h ▸ ha)
      simp [ha1]
  have hrp1 : rp.coeff 1 = spinEv4D p := spinEv4D_map (orthEmb4D thetaMat4D) p
  rw [hsum1, hrp1]
  rfl

/-- Single-site spin generator `σ_x ∈ SpinObs4D`. -/
def spinGen4D (x : Fin 4 → ℝ) : SpinObs4D :=
  MonoidAlgebra.single ⟨{x}⟩ 1

/-- **Constructive 4D Ultralocal Two-Valued Spin `EuclideanDatum` (`ultralocalTwoStateDatum`):**
    Settles `f12_remediation_stake.txt` clause `2(e)` (`K-F12-4`) inside the Lean `4.35.0` kernel! -/
abbrev ultralocalTwoStateDatum : EuclideanDatum where
  Obs := SpinObs4D
  ev := spinEv4D
  ev_one := spinEv4D_one
  ev_sq_nonneg := spinEv4D_sq_nonneg
  fields := Submodule.span ℝ (Set.range spinGen4D)
  fields_gen := by
    classical
    have hpts_mem : ∀ pts : Finset (Fin 4 → ℝ),
        MonoidAlgebra.single (⟨pts⟩ : SpinSet4D) (1 : ℝ) ∈
          Algebra.adjoin ℝ (Submodule.span ℝ (Set.range spinGen4D) : Set SpinObs4D) := by
      intro pts
      induction pts using Finset.induction_on with
      | empty =>
        exact Subalgebra.one_mem _
      | @insert x t hxt ih =>
        have hmul : (⟨insert x t⟩ : SpinSet4D) = ⟨{x}⟩ * ⟨t⟩ := by
          apply SpinSet4D.ext
          ext y
          simp only [SpinSet4D.mul_pts, Finset.mem_symmDiff, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro (rfl | hyt)
            · exact Or.inl ⟨rfl, hxt⟩
            · exact Or.inr ⟨hyt, fun hyx ↦ hxt (hyx ▸ hyt)⟩
          · rintro (⟨rfl, _⟩ | ⟨hyt, _⟩)
            · exact Or.inl rfl
            · exact Or.inr hyt
        rw [hmul, ← one_mul (1 : ℝ), ← MonoidAlgebra.single_mul_single]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Submodule.subset_span ⟨x, rfl⟩)) ih
    rw [eq_top_iff]
    intro p _
    refine MonoidAlgebra.induction_linear p (Subalgebra.zero_mem _)
      (fun a b ha hb ↦ Subalgebra.add_mem _ ha hb) (fun s r ↦ ?_)
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) (hpts_mem s.pts)
  rot R := spinMapAlgHom (orthEmb4D R)
  rot_one a := by
    have hemb : orthEmb4D 1 = Function.Embedding.refl (Fin 4 → ℝ) := by
      ext x
      simp
    unfold spinMapAlgHom
    rw [hemb, SpinSet4D.mapEmb_refl]
    simp
  rot_mul R R' a := by
    have hemb : (orthEmb4D R').trans (orthEmb4D R) = orthEmb4D (R * R') := by
      ext x
      simp only [Function.Embedding.trans_apply, orthEmb4D_apply, Submonoid.coe_mul,
        Matrix.mulVec_mulVec]
    unfold spinMapAlgHom
    rw [← AlgHom.comp_apply, ← MonoidAlgebra.mapDomainAlgHom_comp, SpinSet4D.mapEmb_trans, hemb]
  rot_fields R a ha := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ r hx) ha
    rcases hy with ⟨x, rfl⟩
    unfold spinGen4D
    rw [spinMapAlgHom_single]
    have hmap : SpinSet4D.mapEmb (orthEmb4D R) ⟨{x}⟩ = ⟨{R.1.mulVec x}⟩ := by
      apply SpinSet4D.ext
      simp
    rw [hmap]
    exact Submodule.subset_span ⟨R.1.mulVec x, rfl⟩
  ev_rot R a := spinEv4D_map (orthEmb4D R) a
  tr4 v := spinMapAlgHom (transEmb4D v)
  tr4_zero a := by
    have hemb : transEmb4D 0 = Function.Embedding.refl (Fin 4 → ℝ) := by
      ext x
      simp
    unfold spinMapAlgHom
    rw [hemb, SpinSet4D.mapEmb_refl]
    simp
  tr4_add v w a := by
    have hemb : (transEmb4D w).trans (transEmb4D v) = transEmb4D (v + w) := by
      ext x i
      simp only [Function.Embedding.trans_apply, transEmb4D_apply, Pi.add_apply]
      ring
    unfold spinMapAlgHom
    rw [← AlgHom.comp_apply, ← MonoidAlgebra.mapDomainAlgHom_comp, SpinSet4D.mapEmb_trans, hemb]
  tr4_fields v a ha := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ r hx) ha
    rcases hy with ⟨x, rfl⟩
    unfold spinGen4D
    rw [spinMapAlgHom_single]
    have hmap : SpinSet4D.mapEmb (transEmb4D v) ⟨{x}⟩ = ⟨{x + v}⟩ := by
      apply SpinSet4D.ext
      simp
    rw [hmap]
    exact Submodule.subset_span ⟨x + v, rfl⟩
  ev_tr4 v a := spinEv4D_map (transEmb4D v) a
  rot_tr4 R v a := by
    have hemb : (transEmb4D v).trans (orthEmb4D R) =
        (orthEmb4D R).trans (transEmb4D (R.1.mulVec v)) := by
      ext x
      simp only [Function.Embedding.trans_apply, orthEmb4D_apply, transEmb4D_apply,
        Matrix.mulVec_add]
    unfold spinMapAlgHom
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply,
      ← MonoidAlgebra.mapDomainAlgHom_comp, ← MonoidAlgebra.mapDomainAlgHom_comp,
      SpinSet4D.mapEmb_trans, SpinSet4D.mapEmb_trans, hemb]
  θmat := thetaMat4D
  θmat_eq := rfl
  refl := spinMapAlgHom (orthEmb4D thetaMat4D)
  refl_eq _ := rfl
  refl_refl a := by
    have hemb : (orthEmb4D thetaMat4D).trans (orthEmb4D thetaMat4D) =
        Function.Embedding.refl (Fin 4 → ℝ) := by
      ext x i
      simp only [Function.Embedding.trans_apply, Function.Embedding.refl_apply, orthEmb4D_apply,
        thetaMat4D, Matrix.mulVec_diagonal]
      fin_cases i <;> simp
    unfold spinMapAlgHom
    rw [← AlgHom.comp_apply, ← MonoidAlgebra.mapDomainAlgHom_comp, SpinSet4D.mapEmb_trans,
      hemb, SpinSet4D.mapEmb_refl]
    simp
  trans t := spinMapAlgHom (transEmb4D (Pi.single 0 t))
  trans_eq _ _ := rfl
  refl_trans t a := by
    have hemb : (transEmb4D (Pi.single 0 t)).trans (orthEmb4D thetaMat4D) =
        (orthEmb4D thetaMat4D).trans (transEmb4D (Pi.single 0 (-t))) := by
      ext x i
      simp only [Function.Embedding.trans_apply, orthEmb4D_apply, transEmb4D_apply]
      rw [Matrix.mulVec_add]
      simp only [Pi.add_apply, thetaMat4D, Matrix.mulVec_diagonal, Pi.single_apply]
      fin_cases i <;> simp
    unfold spinMapAlgHom
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply,
      ← MonoidAlgebra.mapDomainAlgHom_comp, ← MonoidAlgebra.mapDomainAlgHom_comp,
      SpinSet4D.mapEmb_trans, SpinSet4D.mapEmb_trans, hemb]
  Pos := spinPosSubalg
  trans_pos t ht a ha := by
    refine spinMapAlgHom_support_forall (transEmb4D (Pi.single 0 t))
      (fun s ↦ ∀ x ∈ s.pts, 0 < x 0) a fun d hd x hx ↦ ?_
    rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
    have hz0 : 0 < z 0 := ha d hd z hz
    change 0 < z 0 + (Pi.single (0 : Fin 4) t : Fin 4 → ℝ) 0
    simp only [Pi.single_eq_same]
    linarith
  rp a ha := by
    change 0 ≤ spinEv4D (spinMapAlgHom (orthEmb4D thetaMat4D) a * a)
    rw [spinEv4D_refl_mul_pos ha ha]
    exact mul_self_nonneg (spinEv4D a)

/-- Connected fourth cumulant of `spinGen4D 0` in `ultralocalTwoStateDatum` equals `-2 ≠ 0`
    (`1 - 3 = -2`), so `HasNonZeroFourthFieldCumulant ultralocalTwoStateDatum` holds! -/
theorem ultralocalTwoStateDatum_fourthCumulant_ne_zero :
    HasNonZeroFourthFieldCumulant ultralocalTwoStateDatum := by
  set x₀ : Fin 4 → ℝ := 0
  refine ⟨spinGen4D x₀, Submodule.subset_span ⟨x₀, rfl⟩, ?_⟩
  have hne1 : (1 : SpinSet4D) ≠ ⟨{x₀}⟩ := by
    intro h
    have hpts := congrArg SpinSet4D.pts h
    simp at hpts
  have hev1 : ultralocalTwoStateDatum.ev (spinGen4D x₀) = 0 := by
    change (MonoidAlgebra.single (⟨{x₀}⟩ : SpinSet4D) (1 : ℝ)).coeff 1 = 0
    exact Finsupp.single_eq_of_ne hne1
  have hsub : spinGen4D x₀ -
      algebraMap ℝ SpinObs4D (ultralocalTwoStateDatum.ev (spinGen4D x₀)) =
      spinGen4D x₀ := by
    rw [hev1, map_zero, sub_zero]
  rw [hsub]
  have hsq1 : (spinGen4D x₀) ^ 2 = 1 := by
    rw [sq, spinGen4D, MonoidAlgebra.single_mul_single, SpinSet4D.mul_self_eq_one, mul_one]
    rfl
  have hpow4 : (spinGen4D x₀) ^ 4 = 1 := by
    calc (spinGen4D x₀) ^ 4 = ((spinGen4D x₀) ^ 2) * ((spinGen4D x₀) ^ 2) := by ring
      _ = 1 := by rw [hsq1, mul_one]
  rw [hsq1, hpow4, ultralocalTwoStateDatum.ev_one]
  norm_num

/-- **Settlement of `f12_remediation_stake.txt` Clause `2(e)` (`K-F12-4`):**
    Constructively inhabits ALL hypotheses of `MassGapChain.continuum_yang_mills_gap_and_nontriviality`
    inside the Lean `4.35.0` kernel using `swapDefect4D SU2Group` at `β_UV = 0` and
    `ultralocalTwoStateDatum`. -/
theorem f12_clause_2e_inhabited :
    ∃ Δ : ℝ, ultralocalTwoStateDatum.HasMassGap Δ ∧ ultralocalTwoStateDatum.NotGeneralizedFree := by
  set s0 : SU2Group → ℝ := fun g ↦ (su2FundRep.char g).re
  let A₀ : ℝ → ℕ → ℝ := fun _ L ↦ swapDefect4D SU2Group s0 0 L
  have hcrit : InterfaceICrit A₀ :=
    { hA_nonneg := fun _ L ↦ by simp [A₀]
      hdoub := fun _ L _ ↦ by simp [A₀] }
  let ibase : InterfaceIBase A₀ 0 :=
    { L_ss := 1
      hL_ss := by decide
      hcold := by simp [A₀] }
  let irung3 : InterfaceIRung3 A₀ 0 :=
    { step := id
      hstep_mem := fun _ h ↦ h
      hstep_mono := fun _ _ _ h ↦ h
      ε := fun _ ↦ 0
      hR3 := fun _ _ _ _ ↦ by simp [A₀]
      hε_sum := fun _ ↦ by simp; norm_num }
  have histate : InterfaceIState A₀ 1 (rungβ irung3) (2 * ibase.L_ss)
      ultralocalTwoStateDatum (fun _ ↦ spinEv4D) (fun _ _ ↦ 0) :=
    { hcluster := fun x hx m R _ ↦ by
        have htr : ultralocalTwoStateDatum.trans (1 / (13 : ℝ) ^ m * (R : ℝ)) x ∈
            ultralocalTwoStateDatum.Pos :=
          ultralocalTwoStateDatum.trans_pos _ (by positivity) x hx
        change |spinEv4D (spinMapAlgHom (orthEmb4D thetaMat4D) x *
            ultralocalTwoStateDatum.trans (1 / (13 : ℝ) ^ m * (R : ℝ)) x) -
            (spinEv4D x) ^ 2| ≤ _
        rw [spinEv4D_refl_mul_pos hx htr]
        have htrans_ev : spinEv4D
            (ultralocalTwoStateDatum.trans (1 / (13 : ℝ) ^ m * (R : ℝ)) x) =
            spinEv4D x := ultralocalTwoStateDatum.ev_trans _ x
        rw [htrans_ev, ← sq, sub_self, abs_zero, zero_mul] }
  have hie1 : InterfaceIE1 1 ultralocalTwoStateDatum
      (fun _ ↦ spinEv4D) (fun _ _ ↦ 0) :=
    { hK := fun _ _ ↦ ⟨0, fun _ ↦ le_rfl⟩
      hlim := fun _ ↦ tendsto_const_nhds
      hlim_shift := fun x hx t ht R _ ↦ by
        have hconst : ∀ m : ℕ,
            spinEv4D (ultralocalTwoStateDatum.refl x *
              ultralocalTwoStateDatum.trans (1 / (13 : ℝ) ^ m * (R m : ℝ)) x) =
            spinEv4D (ultralocalTwoStateDatum.refl x *
              ultralocalTwoStateDatum.trans t x) := by
          intro m
          have htr_m := ultralocalTwoStateDatum.trans_pos
            (1 / (13 : ℝ) ^ m * (R m : ℝ)) (by positivity) x hx
          have htr_t := ultralocalTwoStateDatum.trans_pos t ht x hx
          change spinEv4D (spinMapAlgHom (orthEmb4D thetaMat4D) x * _) =
            spinEv4D (spinMapAlgHom (orthEmb4D thetaMat4D) x * _)
          rw [spinEv4D_refl_mul_pos hx htr_m, spinEv4D_refl_mul_pos hx htr_t,
            ultralocalTwoStateDatum.ev_trans, ultralocalTwoStateDatum.ev_trans]
        simp_rw [hconst]
        exact tendsto_const_nhds }
  exact continuum_yang_mills_gap_and_nontriviality A₀ 0 1 one_pos
    hcrit ibase irung3 ultralocalTwoStateDatum (fun _ ↦ spinEv4D) (fun _ _ ↦ 0)
    histate hie1 (notGeneralizedFree_of_fourthCumulant_ne_zero
      ultralocalTwoStateDatum_fourthCumulant_ne_zero)

/-- Furthermore, `ultralocalTwoStateDatum` has ZERO positive-time variance (`¬ HasPositiveTimeVariance`),
    proving in the kernel that `HasPositiveTimeVariance` also excludes ultralocal contact models! -/
theorem ultralocalTwoStateDatum_not_hasPositiveTimeVariance :
    ¬ HasPositiveTimeVariance ultralocalTwoStateDatum := by
  rintro ⟨a₀, ha₀, hpos⟩
  have heq : ultralocalTwoStateDatum.ev (ultralocalTwoStateDatum.refl a₀ * a₀) =
      (ultralocalTwoStateDatum.ev a₀) ^ 2 := by
    change spinEv4D (spinMapAlgHom (orthEmb4D thetaMat4D) a₀ * a₀) = (spinEv4D a₀) ^ 2
    rw [spinEv4D_refl_mul_pos ha₀ ha₀, sq]
  linarith

/-- Explicit 2-dimensional multi-state `OSData` witness on `ℝ × ℝ` (`(c₀, c₁)` representing
    `c₀ Ω + c₁ |1⟩` with mass gap `m = 1 > 0`), confirming `dim ℋ_OS ≥ 2`, `os_semigroup_mass_gap`,
    and non-vacuous orthogonal complement `(ℝ ∙ osVacuum)ᗮ ≠ ⊥` on `OSHilbert`. -/
def twoStateMassiveOSData : OSData (ℝ × ℝ) where
  S := LinearMap.mk₂ ℝ (fun x y : ℝ × ℝ ↦ x.1 * y.1 + x.2 * y.2)
    (fun x₁ x₂ y ↦ by dsimp; ring)
    (fun c x y ↦ by dsimp; ring)
    (fun x y₁ y₂ ↦ by dsimp; ring)
    (fun c x y ↦ by dsimp; ring)
  S_symm x y := by change x.1 * y.1 + x.2 * y.2 = y.1 * x.1 + y.2 * x.2; ring
  S_nonneg x := add_nonneg (mul_self_nonneg x.1) (mul_self_nonneg x.2)
  u0 := (1, 0)
  S_u0 := by change (1 : ℝ) * 1 + 0 * 0 = 1; norm_num
  shift t :=
    { toFun := fun x ↦ (x.1, Real.exp (-max t 0) * x.2)
      map_add' := fun x y ↦ by ext <;> simp; ring
      map_smul' := fun r x ↦ by ext <;> simp; ring }
  shift_zero x := by ext <;> simp
  shift_add {s t} hs ht x := by
    ext
    · simp
    · simp only [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht)]
      have hexp : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
        rw [neg_add, Real.exp_add]
      change Real.exp (-(s + t)) * x.2 = Real.exp (-s) * (Real.exp (-t) * x.2)
      rw [hexp, mul_assoc]
  shift_u0 {t} _ := by ext <;> simp
  shift_symm {t} _ x y := by
    change x.1 * y.1 + (Real.exp (-max t 0) * x.2) * y.2 =
      x.1 * y.1 + x.2 * (Real.exp (-max t 0) * y.2)
    ring
  shift_bdd x := by
    refine ⟨x.1 * x.1 + x.2 * x.2, add_nonneg (mul_self_nonneg x.1) (mul_self_nonneg x.2),
      fun {t} ht ↦ ?_⟩
    change x.1 * x.1 + (Real.exp (-max t 0) * x.2) * (Real.exp (-max t 0) * x.2) ≤
      x.1 * x.1 + x.2 * x.2
    have hle1 : Real.exp (-max t 0) ≤ 1 := Real.exp_le_one_iff.mpr (by simp [ht])
    have hnn : 0 ≤ Real.exp (-max t 0) := (Real.exp_pos _).le
    have hsq : (Real.exp (-max t 0)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg x.2]

theorem twoStateMassiveOSData_nonvacuous_mass_gap :
    (∃ ψ : OSHilbert twoStateMassiveOSData,
      ⟪osVacuum twoStateMassiveOSData, ψ⟫ = 0 ∧ ψ ≠ 0) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ ψ : OSHilbert twoStateMassiveOSData,
      ⟪osVacuum twoStateMassiveOSData, ψ⟫ = 0 →
      ‖osSemigroup twoStateMassiveOSData t ψ‖ ≤ Real.exp (-t) * ‖ψ‖) := by
  constructor
  · refine ⟨osEmbed twoStateMassiveOSData (0, 1), ?_, ?_⟩
    · rw [osVacuum, osEmbed_inner]
      change (1 : ℝ) * 0 + 0 * 1 = 0
      norm_num
    · intro h0
      have hsq : ‖osEmbed twoStateMassiveOSData (0, 1)‖ ^ 2 = 0 := by rw [h0, norm_zero, sq, mul_zero]
      rw [osEmbed_norm_sq] at hsq
      change (0 : ℝ) * 0 + 1 * 1 = 0 at hsq
      norm_num at hsq
  · intro t ht ψ hψ
    have hgap := (os_semigroup_mass_gap twoStateMassiveOSData (Δ := 1) one_pos
      (fun x ↦ x.2 ^ 2) (fun x {s} hs ↦ by
        change |x.1 * x.1 + x.2 * (Real.exp (-max s 0) * x.2) - (x.1 * 1 + x.2 * 0) ^ 2| ≤
          x.2 ^ 2 * Real.exp (-1 * s)
        rw [max_eq_left hs, neg_one_mul]
        have hring : x.1 * x.1 + x.2 * (Real.exp (-s) * x.2) - (x.1 * 1 + x.2 * 0) ^ 2 =
            x.2 ^ 2 * Real.exp (-s) := by ring
        rw [hring, abs_of_nonneg (mul_nonneg (sq_nonneg x.2) (Real.exp_pos _).le)]) ht ψ hψ).1
    simpa only [neg_one_mul] using hgap


/-- Preregistered alias `nonGaussianTwoStateDatum` (`§1.4`, `K-F12-4`) for `ultralocalTwoStateDatum`. -/
abbrev nonGaussianTwoStateDatum : EuclideanDatum := ultralocalTwoStateDatum

/-- `nonGaussianTwoStateDatum` satisfies `HasNegativeConnectedFourCumulant` (`U_4(σ_0) = -2 < 0`). -/
theorem nonGaussianTwoStateDatum_hasNegativeConnectedFourCumulant :
    HasNegativeConnectedFourCumulant nonGaussianTwoStateDatum := by
  set x₀ : Fin 4 → ℝ := 0
  refine ⟨spinGen4D x₀, Submodule.subset_span ⟨x₀, rfl⟩, ?_⟩
  unfold ConnectedCumulant4
  have hne1 : (1 : SpinSet4D) ≠ ⟨{x₀}⟩ := by
    intro h
    have hpts := congrArg SpinSet4D.pts h
    simp at hpts
  have hev1 : ultralocalTwoStateDatum.ev (spinGen4D x₀) = 0 := by
    change (MonoidAlgebra.single (⟨{x₀}⟩ : SpinSet4D) (1 : ℝ)).coeff 1 = 0
    exact Finsupp.single_eq_of_ne hne1
  have hsub : spinGen4D x₀ -
      algebraMap ℝ SpinObs4D (ultralocalTwoStateDatum.ev (spinGen4D x₀)) =
      spinGen4D x₀ := by
    rw [hev1, map_zero, sub_zero]
  change nonGaussianTwoStateDatum.ev ((spinGen4D x₀ -
      algebraMap ℝ SpinObs4D (ultralocalTwoStateDatum.ev (spinGen4D x₀))) ^ 4) -
    3 * (nonGaussianTwoStateDatum.ev ((spinGen4D x₀ -
      algebraMap ℝ SpinObs4D (ultralocalTwoStateDatum.ev (spinGen4D x₀))) ^ 2)) ^ 2 < 0
  rw [hsub]
  have hsq1 : (spinGen4D x₀) ^ 2 = 1 := by
    rw [sq, spinGen4D, MonoidAlgebra.single_mul_single, SpinSet4D.mul_self_eq_one, mul_one]
    rfl
  have hpow4 : (spinGen4D x₀) ^ 4 = 1 := by
    calc (spinGen4D x₀) ^ 4 = ((spinGen4D x₀) ^ 2) * ((spinGen4D x₀) ^ 2) := by ring
      _ = 1 := by rw [hsq1, mul_one]
  rw [hsq1, hpow4, ultralocalTwoStateDatum.ev_one]
  norm_num
/-- Standard normal moment sequence `G(0) = 1, G(1) = 0, G(n + 2) = (n + 1) * G(n)` (`(2k - 1)!!`
    on even `2k` and `0` on odd `2k + 1`). -/
def gaussMomNat : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1) * gaussMomNat n

@[simp] lemma gaussMomNat_zero : gaussMomNat 0 = 1 := rfl
@[simp] lemma gaussMomNat_one : gaussMomNat 1 = 0 := rfl
lemma gaussMomNat_add_two (n : ℕ) : gaussMomNat (n + 2) = (n + 1) * gaussMomNat n := rfl

/-- Combinatorial partial pairing factor `C(i, m) * G(i - m)`. -/
def wickTerm (i m : ℕ) : ℕ :=
  i.choose m * gaussMomNat (i - m)

lemma wickTerm_zero_right (i : ℕ) : wickTerm i 0 = gaussMomNat i := by
  simp [wickTerm]

lemma wickTerm_eq_zero_of_lt {i m : ℕ} (h : i < m) : wickTerm i m = 0 := by
  simp [wickTerm, Nat.choose_eq_zero_of_lt h]

lemma wickTerm_self (i : ℕ) : wickTerm i i = 1 := by
  simp [wickTerm]

lemma wickTerm_succ_self (i : ℕ) : wickTerm (i + 1) i = 0 := by
  have hsub : i + 1 - i = 1 := by omega
  simp [wickTerm, hsub]

/-- Two-step Pascal-Wick recurrence for `wickTerm`. -/
lemma wickTerm_succ_succ (i m : ℕ) :
    wickTerm (i + 2) (m + 1) = (i + 1) * wickTerm i (m + 1) + wickTerm (i + 1) m := by
  by_cases hgt : i + 1 < m
  · have h1 : i + 2 < m + 1 := by omega
    have h2 : i < m + 1 := by omega
    rw [wickTerm_eq_zero_of_lt h1, wickTerm_eq_zero_of_lt h2, wickTerm_eq_zero_of_lt hgt]
    simp
  · by_cases heq1 : m = i + 1
    · subst heq1
      rw [wickTerm_self (i + 2), wickTerm_self (i + 1),
        wickTerm_eq_zero_of_lt (show i < i + 2 by omega)]
      simp
    · by_cases heq0 : m = i
      · cases heq0
        rw [wickTerm_succ_self (i + 1), wickTerm_succ_self i,
          wickTerm_eq_zero_of_lt (Nat.lt_succ_self i)]
        simp
      · obtain ⟨k, rfl⟩ : ∃ k, i = m + 1 + k := ⟨i - (m + 1), by omega⟩
        have hs1 : m + 1 + k + 2 - (m + 1) = k + 2 := by omega
        have hs2 : m + 1 + k - (m + 1) = k := by omega
        have hs3 : m + 1 + k + 1 - m = k + 2 := by omega
        simp only [wickTerm, hs1, hs2, hs3, gaussMomNat_add_two]
        have hch : (m + 1 + k + 2).choose (m + 1) =
            (m + 1 + k + 1).choose m + (m + 1 + k + 1).choose (m + 1) := by
          simpa [Nat.add_assoc] using Nat.choose_succ_succ (m + 1 + k + 1) m
        have habsorb : (m + 1 + k + 1).choose (m + 1) * (k + 1) =
            (m + 1 + k + 1) * (m + 1 + k).choose (m + 1) := by
          have hsym1 : (m + 1 + k + 1).choose (m + 1) = (m + 1 + k + 1).choose (k + 1) := by
            have hle1 : k + 1 ≤ m + 1 + k + 1 := by omega
            have hsub : m + 1 = m + 1 + k + 1 - (k + 1) := by omega
            conv_lhs => arg 2; rw [hsub]
            exact Nat.choose_symm hle1
          have hsym2 : (m + 1 + k).choose (m + 1) = (m + 1 + k).choose k := by
            have hle2 : k ≤ m + 1 + k := by omega
            have hsub : m + 1 = m + 1 + k - k := by omega
            conv_lhs => arg 2; rw [hsub]
            exact Nat.choose_symm hle2
          rw [hsym1, hsym2, ← Nat.add_one_mul_choose_eq (m + 1 + k) k]
        rw [hch]
        calc ((m + 1 + k + 1).choose m + (m + 1 + k + 1).choose (m + 1)) *
              ((k + 1) * gaussMomNat k)
            = ((m + 1 + k + 1).choose (m + 1) * (k + 1)) * gaussMomNat k +
              (m + 1 + k + 1).choose m * ((k + 1) * gaussMomNat k) := by ring
          _ = (m + 1 + k + 1) * ((m + 1 + k).choose (m + 1) * gaussMomNat k) +
              (m + 1 + k + 1).choose m * ((k + 1) * gaussMomNat k) := by
                rw [habsorb]
                ring

/-- Exact positive-semidefinite Gram factorization of `(i, j) ↦ gaussMomNat (i + j)`. -/
theorem gaussMomNat_add_eq_sum_wick :
    ∀ i j : ℕ, gaussMomNat (i + j) =
      ∑ m ∈ Finset.range (i + 1), m.factorial * wickTerm i m * wickTerm j m := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _ | _ | i
    · intro j
      simp [wickTerm_zero_right]
    · intro j
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hw10 : wickTerm 1 0 = 0 := by simp [wickTerm]
      have hw11 : wickTerm 1 1 = 1 := wickTerm_self 1
      rw [hw10, hw11]
      rcases j with _ | n
      · simp [wickTerm]
      · have hsub : n + 1 - 1 = n := by omega
        have hadd : 1 + (n + 1) = n + 2 := by omega
        rw [hadd, gaussMomNat_add_two]
        simp [wickTerm, hsub]
    · intro j
      rcases j with _ | n
      · rw [Nat.add_zero]
        rw [Finset.sum_range_succ']
        have htail : ∑ k ∈ Finset.range (i + 2),
            (k + 1).factorial * wickTerm (i + 2) (k + 1) * wickTerm 0 (k + 1) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [wickTerm_eq_zero_of_lt (Nat.zero_lt_succ k), mul_zero]
        rw [htail, zero_add, Nat.factorial_zero, one_mul, wickTerm_zero_right, wickTerm_self 0,
          mul_one]
      · have hstep : gaussMomNat (i + 2 + (n + 1)) =
            (i + 1) * gaussMomNat (i + (n + 1)) + (n + 1) * gaussMomNat ((i + 1) + n) := by
          have heq1 : i + 2 + (n + 1) = (i + n + 1) + 2 := by omega
          have heq2 : i + n + 1 = i + (n + 1) := by omega
          have heq3 : i + (n + 1) = (i + 1) + n := by omega
          rw [heq1, gaussMomNat_add_two, heq2]
          calc (i + n + 1 + 1) * gaussMomNat (i + (n + 1))
              = (i + 1) * gaussMomNat (i + (n + 1)) + (n + 1) * gaussMomNat (i + (n + 1)) := by ring
            _ = (i + 1) * gaussMomNat (i + (n + 1)) + (n + 1) * gaussMomNat ((i + 1) + n) := by
                  rw [heq3]
        rw [hstep, ih i (by omega) (n + 1), ih (i + 1) (by omega) n]
        have hext : ∑ m ∈ Finset.range (i + 1), m.factorial * wickTerm i m * wickTerm (n + 1) m =
            ∑ m ∈ Finset.range (i + 3), m.factorial * wickTerm i m * wickTerm (n + 1) m := by
          conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
          rw [wickTerm_eq_zero_of_lt (show i < i + 1 by omega),
            wickTerm_eq_zero_of_lt (show i < i + 2 by omega)]
          simp
        rw [hext, Finset.mul_sum, Finset.mul_sum]
        have hshift : ∑ m ∈ Finset.range (i + 2),
              (n + 1) * (m.factorial * wickTerm (i + 1) m * wickTerm n m) =
            ∑ m ∈ Finset.range (i + 2),
              (m + 1).factorial * wickTerm (i + 1) m * wickTerm (n + 1) (m + 1) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hchoose : (n + 1) * n.choose m = (n + 1).choose (m + 1) * (m + 1) := by
            have h := Nat.add_one_mul_choose_eq n m
            linarith
          have hsub : n + 1 - (m + 1) = n - m := by omega
          simp only [wickTerm, hsub, Nat.factorial_succ]
          calc (n + 1) * (m.factorial * ((i + 1).choose m * gaussMomNat (i + 1 - m)) *
                (n.choose m * gaussMomNat (n - m)))
              = m.factorial * ((n + 1) * n.choose m) * (i + 1).choose m *
                gaussMomNat (i + 1 - m) * gaussMomNat (n - m) := by ring
            _ = m.factorial * ((n + 1).choose (m + 1) * (m + 1)) * (i + 1).choose m *
                gaussMomNat (i + 1 - m) * gaussMomNat (n - m) := by rw [hchoose]
            _ = (m + 1) * m.factorial * ((i + 1).choose m * gaussMomNat (i + 1 - m)) *
                ((n + 1).choose (m + 1) * gaussMomNat (n - m)) := by ring
        rw [hshift]
        conv_rhs => rw [Finset.sum_range_succ']
        conv_lhs =>
          arg 1
          rw [Finset.sum_range_succ']
        have h0 : (i + 1) * (Nat.factorial 0 * wickTerm i 0 * wickTerm (n + 1) 0) =
            Nat.factorial 0 * wickTerm (i + 2) 0 * wickTerm (n + 1) 0 := by
          simp [wickTerm_zero_right, gaussMomNat_add_two, mul_assoc]
        have hsum_step :
            ∑ k ∈ Finset.range (i + 2),
              (i + 1) * ((k + 1).factorial * wickTerm i (k + 1) * wickTerm (n + 1) (k + 1)) +
            ∑ k ∈ Finset.range (i + 2),
              (k + 1).factorial * wickTerm (i + 1) k * wickTerm (n + 1) (k + 1) =
            ∑ k ∈ Finset.range (i + 2),
              (k + 1).factorial * wickTerm (i + 2) (k + 1) * wickTerm (n + 1) (k + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [wickTerm_succ_succ]
          ring
        linarith

theorem gaussMomNat_add_range (i j B : ℕ) (hi : i < B) :
    gaussMomNat (i + j) = ∑ m ∈ Finset.range B, m.factorial * wickTerm i m * wickTerm j m := by
  rw [gaussMomNat_add_eq_sum_wick i j]
  refine Finset.sum_subset (Finset.range_mono hi) fun m _ hm ↦ ?_
  have hlt : i < m := by
    simp only [Finset.mem_range, not_lt] at hm
    omega
  rw [wickTerm_eq_zero_of_lt hlt, mul_zero, zero_mul]

/-- Real standard Gaussian moment `gaussMom1D k`. -/
def gaussMom1D (k : ℕ) : ℝ := (gaussMomNat k : ℝ)

@[simp] lemma gaussMom1D_zero : gaussMom1D 0 = 1 := by simp [gaussMom1D]
@[simp] lemma gaussMom1D_one : gaussMom1D 1 = 0 := by simp [gaussMom1D]
lemma gaussMom1D_add_two (n : ℕ) : gaussMom1D (n + 2) = ((n : ℝ) + 1) * gaussMom1D n := by
  unfold gaussMom1D
  rw [gaussMomNat_add_two]
  push_cast
  ring

/-- Product Gaussian moment on a multi-index `d : (Fin 4 → ℝ) →₀ ℕ`. -/
def gaussMonom (d : (Fin 4 → ℝ) →₀ ℕ) : ℝ :=
  d.prod (fun _ k ↦ gaussMom1D k)

@[simp] lemma gaussMonom_zero : gaussMonom 0 = 1 := by
  simp [gaussMonom]

lemma gaussMonom_eq_prod_of_subset (d : (Fin 4 → ℝ) →₀ ℕ) (S : Finset (Fin 4 → ℝ))
    (hS : d.support ⊆ S) :
    gaussMonom d = ∏ x ∈ S, gaussMom1D (d x) := by
  unfold gaussMonom Finsupp.prod
  refine Finset.prod_subset hS fun x _ hx ↦ ?_
  dsimp only
  rw [Finsupp.notMem_support_iff.mp hx, gaussMom1D_zero]

/-- Expectation functional on `MvPolynomial (Fin 4 → ℝ) ℝ` for i.i.d. standard Gaussians at each
    point of `ℝ⁴`. -/
def gaussEv4D : MvPolynomial (Fin 4 → ℝ) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∑ d ∈ p.support, p.coeff d * gaussMonom d
  map_add' p q := by
    classical
    set U := p.support ∪ q.support
    have hp : ∑ d ∈ p.support, p.coeff d * gaussMonom d = ∑ d ∈ U, p.coeff d * gaussMonom d :=
      Finset.sum_subset Finset.subset_union_left fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    have hq : ∑ d ∈ q.support, q.coeff d * gaussMonom d = ∑ d ∈ U, q.coeff d * gaussMonom d :=
      Finset.sum_subset Finset.subset_union_right fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    have hpq : ∑ d ∈ (p + q).support, (p + q).coeff d * gaussMonom d =
        ∑ d ∈ U, (p + q).coeff d * gaussMonom d :=
      Finset.sum_subset MvPolynomial.support_add fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
  map_smul' r p := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    have hsub : (r • p).support ⊆ p.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]
    · intro d _ hd
      rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

lemma gaussEv4D_monomial (d : (Fin 4 → ℝ) →₀ ℕ) (r : ℝ) :
    gaussEv4D (MvPolynomial.monomial d r) = r * gaussMonom d := by
  classical
  change ∑ e ∈ (MvPolynomial.monomial d r).support,
    (MvPolynomial.monomial d r).coeff e * gaussMonom e = r * gaussMonom d
  by_cases hr : r = 0
  · subst hr; simp
  · simp [MvPolynomial.support_monomial, hr, MvPolynomial.coeff_monomial]

lemma gaussEv4D_one : gaussEv4D 1 = 1 := by
  have h1 : (1 : MvPolynomial (Fin 4 → ℝ) ℝ) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, gaussEv4D_monomial, gaussMonom_zero, mul_one]

lemma gaussEv4D_C (r : ℝ) : gaussEv4D (MvPolynomial.C r) = r := by
  have hc : MvPolynomial.C r = (MvPolynomial.monomial 0 r : MvPolynomial (Fin 4 → ℝ) ℝ) := rfl
  rw [hc, gaussEv4D_monomial, gaussMonom_zero, mul_one]

lemma gaussEv4D_X (x : Fin 4 → ℝ) : gaussEv4D (MvPolynomial.X x) = 0 := by
  rw [MvPolynomial.X, gaussEv4D_monomial]
  have hm : gaussMonom (Finsupp.single x 1) = 0 := by
    unfold gaussMonom
    rw [Finsupp.prod_single_index gaussMom1D_zero, gaussMom1D_one]
  rw [hm, mul_zero]

/-- Exact positivity `0 ≤ gaussEv4D (p * p)` via multivariate Wick sum-of-squares. -/
theorem gaussEv4D_sq_nonneg (p : MvPolynomial (Fin 4 → ℝ) ℝ) : 0 ≤ gaussEv4D (p * p) := by
  classical
  have hexp : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  conv_rhs => rw [hexp]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, map_sum, gaussEv4D_monomial]
  set S : Finset (Fin 4 → ℝ) := p.support.biUnion Finsupp.support
  set fSup : ((Fin 4 → ℝ) →₀ ℕ) → ℕ := fun e ↦ S.sup (fun y ↦ e y)
  set B : ℕ := p.support.sup fSup + 1
  have hsub_add : ∀ d₁ ∈ p.support, ∀ d₂ ∈ p.support, (d₁ + d₂).support ⊆ S := by
    intro d₁ hd₁ d₂ hd₂ x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
    · exact Finset.mem_biUnion.mpr ⟨d₁, hd₁, h1⟩
    · exact Finset.mem_biUnion.mpr ⟨d₂, hd₂, h2⟩
  have hbound : ∀ d ∈ p.support, ∀ x ∈ S, d x < B := by
    intro d hd x hx
    have h1 : d x ≤ fSup d := Finset.le_sup (f := fun y ↦ d y) hx
    have h2 : fSup d ≤ p.support.sup fSup := Finset.le_sup (f := fSup) hd
    omega
  have hmonom_wick : ∀ d₁ ∈ p.support, ∀ d₂ ∈ p.support,
      gaussMonom (d₁ + d₂) =
        ∑ m : S → Fin B, (∏ x : S, (((m x).1).factorial : ℝ)) *
          (∏ x : S, (wickTerm (d₁ x.1) (m x).1 : ℝ)) *
          (∏ x : S, (wickTerm (d₂ x.1) (m x).1 : ℝ)) := by
    intro d₁ hd₁ d₂ hd₂
    rw [gaussMonom_eq_prod_of_subset (d₁ + d₂) S (hsub_add d₁ hd₁ d₂ hd₂), ← Finset.prod_coe_sort]
    have h1d : ∀ x : S, gaussMom1D ((d₁ + d₂) x.1) =
        ∑ k : Fin B, ((k.1).factorial : ℝ) *
          (wickTerm (d₁ x.1) k.1 : ℝ) * (wickTerm (d₂ x.1) k.1 : ℝ) := by
      intro x
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        (k.factorial : ℝ) * (wickTerm (d₁ x.1) k : ℝ) * (wickTerm (d₂ x.1) k : ℝ)) B]
      unfold gaussMom1D
      rw [Finsupp.add_apply, gaussMomNat_add_range (d₁ x.1) (d₂ x.1) B (hbound d₁ hd₁ x.1 x.2)]
      push_cast
      rfl
    simp_rw [h1d]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hrw :
      (∑ d₁ ∈ p.support, ∑ d₂ ∈ p.support, (p.coeff d₁ * p.coeff d₂) * gaussMonom (d₁ + d₂)) =
      ∑ m : S → Fin B, (∏ x : S, (((m x).1).factorial : ℝ)) *
        (∑ d ∈ p.support, p.coeff d * ∏ x : S, (wickTerm (d x.1) (m x).1 : ℝ)) ^ 2 := by
    calc (∑ d₁ ∈ p.support, ∑ d₂ ∈ p.support, (p.coeff d₁ * p.coeff d₂) * gaussMonom (d₁ + d₂))
        = ∑ d₁ ∈ p.support, ∑ d₂ ∈ p.support, ∑ m : S → Fin B,
            (∏ x : S, (((m x).1).factorial : ℝ)) *
              ((p.coeff d₁ * ∏ x : S, (wickTerm (d₁ x.1) (m x).1 : ℝ)) *
               (p.coeff d₂ * ∏ x : S, (wickTerm (d₂ x.1) (m x).1 : ℝ))) := by
          refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
          rw [hmonom_wick d₁ hd₁ d₂ hd₂, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ = ∑ m : S → Fin B, ∑ d₁ ∈ p.support, ∑ d₂ ∈ p.support,
            (∏ x : S, (((m x).1).factorial : ℝ)) *
              ((p.coeff d₁ * ∏ x : S, (wickTerm (d₁ x.1) (m x).1 : ℝ)) *
               (p.coeff d₂ * ∏ x : S, (wickTerm (d₂ x.1) (m x).1 : ℝ))) :=
          (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ m : S → Fin B, (∏ x : S, (((m x).1).factorial : ℝ)) *
            (∑ d ∈ p.support, p.coeff d * ∏ x : S, (wickTerm (d x.1) (m x).1 : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
  rw [hrw]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  exact mul_nonneg (Finset.prod_nonneg fun x _ ↦ Nat.cast_nonneg _) (sq_nonneg _)

/-- Algebraic Stein identity on `MvPolynomial`: `gaussEv4D (X x * Q) = gaussEv4D (pderiv x Q)`. -/
theorem gaussEv4D_X_mul_pderiv (x : Fin 4 → ℝ) (Q : MvPolynomial (Fin 4 → ℝ) ℝ) :
    gaussEv4D (MvPolynomial.X x * Q) = gaussEv4D (MvPolynomial.pderiv x Q) := by
  classical
  refine MvPolynomial.induction_on' Q (fun d r ↦ ?_) (fun p q hp hq ↦ by
    rw [mul_add, map_add, map_add, map_add, hp, hq])
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.pderiv_monomial,
    gaussEv4D_monomial, gaussEv4D_monomial]
  set e_x : (Fin 4 → ℝ) →₀ ℕ := Finsupp.single x 1
  set S : Finset (Fin 4 → ℝ) := (d.support ∪ {x}).erase x
  have hxS : x ∉ S := Finset.notMem_erase x _
  have hsub1 : (e_x + d).support ⊆ insert x S := by
    intro y hy
    by_cases hyx : y = x
    · exact hyx ▸ Finset.mem_insert_self x S
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_left _ ?_⟩)
      rcases Finset.mem_union.mp (Finsupp.support_add hy) with hs | hd
      · exfalso; exact hyx (Finset.mem_singleton.mp (Finsupp.support_single_subset hs))
      · exact hd
  have hsub2 : (d - e_x).support ⊆ insert x S := by
    intro y hy
    by_cases hyx : y = x
    · exact hyx ▸ Finset.mem_insert_self x S
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyx, Finset.mem_union_left _ ?_⟩)
      have hne : (d - e_x) y ≠ 0 := Finsupp.mem_support_iff.mp hy
      rw [Finsupp.tsub_apply] at hne
      exact Finsupp.mem_support_iff.mpr (by omega)
  rw [gaussMonom_eq_prod_of_subset _ _ hsub1, gaussMonom_eq_prod_of_subset _ _ hsub2,
    Finset.prod_insert hxS, Finset.prod_insert hxS]
  have hrest1 : ∏ y ∈ S, gaussMom1D ((e_x + d) y) = ∏ y ∈ S, gaussMom1D (d y) := by
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    simp [e_x, hyx]
  have hrest2 : ∏ y ∈ S, gaussMom1D ((d - e_x) y) = ∏ y ∈ S, gaussMom1D (d y) := by
    refine Finset.prod_congr rfl fun y hy ↦ ?_
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    simp [e_x, hyx]
  rw [hrest1, hrest2]
  have hx1 : (e_x + d) x = d x + 1 := by
    simp [e_x, Nat.add_comm]
  have hx2 : (d - e_x) x = d x - 1 := by
    simp [e_x]
  rw [hx1, hx2]
  rcases hdx : d x with _ | n
  · simp
  · have hsub_n : n + 1 - 1 = n := by omega
    have hadd_n : n + 1 + 1 = n + 2 := by omega
    rw [hsub_n, hadd_n, gaussMom1D_add_two]
    push_cast
    ring

lemma gaussEv4D_rename (f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ)) (p : MvPolynomial (Fin 4 → ℝ) ℝ) :
    gaussEv4D (MvPolynomial.rename f p) = gaussEv4D p := by
  classical
  refine MvPolynomial.induction_on' p (fun d r ↦ ?_) (fun a b ha hb ↦ by
    rw [map_add, map_add, map_add, ha, hb])
  rw [MvPolynomial.rename_monomial, gaussEv4D_monomial, gaussEv4D_monomial]
  congr 1
  unfold gaussMonom
  exact Finsupp.prod_mapDomain_index_inj f.injective

lemma support_sum_forall {ι : Type*} (u : Finset ι)
    (f : ι → MvPolynomial (Fin 4 → ℝ) ℝ) (Q : ((Fin 4 → ℝ) →₀ ℕ) → Prop)
    (h : ∀ i ∈ u, ∀ d ∈ (f i).support, Q d) :
    ∀ d ∈ (∑ i ∈ u, f i).support, Q d := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    intro d hd; simp at hd
  | @insert i u hiu ih =>
    intro d hd
    rw [Finset.sum_insert hiu] at hd
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with h1 | h2
    · exact h i (Finset.mem_insert_self i u) d h1
    · exact ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) d h2

def gaussPosSubalg : Subalgebra ℝ (MvPolynomial (Fin 4 → ℝ) ℝ) where
  carrier := {p | ∀ d ∈ p.support, ∀ x ∈ d.support, 0 < x 0}
  mul_mem' {p q} hp hq := by
    classical
    change ∀ d ∈ (p * q).support, ∀ x ∈ d.support, 0 < x 0
    rw [p.as_sum, q.as_sum, Finset.sum_mul]
    refine support_sum_forall p.support _ _ (fun a ha ↦ ?_)
    rw [Finset.mul_sum]
    refine support_sum_forall q.support _ _ (fun b hb d hd x hx ↦ ?_)
    rw [MvPolynomial.monomial_mul_monomial] at hd
    by_cases h0 : p.coeff a * q.coeff b = 0
    · rw [h0] at hd; simp at hd
    · simp only [MvPolynomial.support_monomial, h0, ↓reduceIte, Finset.mem_singleton] at hd
      subst hd
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with hxa | hxb
      · exact hp a ha x hxa
      · exact hq b hb x hxb
  one_mem' d hd x hx := by
    have h1 : (1 : MvPolynomial (Fin 4 → ℝ) ℝ) = MvPolynomial.monomial 0 1 := rfl
    simp only [h1, MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte,
      Finset.mem_singleton] at hd
    subst hd
    simp at hx
  add_mem' {p q} hp hq d hd x hx := by
    classical
    rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hp' | hq'
    · exact hp d hp' x hx
    · exact hq d hq' x hx
  algebraMap_mem' r d hd x hx := by
    have hc : algebraMap ℝ (MvPolynomial (Fin 4 → ℝ) ℝ) r = MvPolynomial.monomial 0 r := rfl
    rw [hc] at hd
    by_cases hr : r = 0
    · subst hr; simp at hd
    · simp only [MvPolynomial.support_monomial, hr, ↓reduceIte, Finset.mem_singleton] at hd
      subst hd
      simp at hx

lemma gaussMonom_add_disjoint {d₁ d₂ : (Fin 4 → ℝ) →₀ ℕ}
    (hdisj : Disjoint d₁.support d₂.support) :
    gaussMonom (d₁ + d₂) = gaussMonom d₁ * gaussMonom d₂ := by
  classical
  set S₁ := d₁.support
  set S₂ := d₂.support
  have hsub : (d₁ + d₂).support ⊆ S₁ ∪ S₂ := Finsupp.support_add
  rw [gaussMonom_eq_prod_of_subset (d₁ + d₂) (S₁ ∪ S₂) hsub,
    Finset.prod_union hdisj,
    gaussMonom_eq_prod_of_subset d₁ S₁ Finset.Subset.rfl,
    gaussMonom_eq_prod_of_subset d₂ S₂ Finset.Subset.rfl]
  congr 1
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hx2 : x ∉ S₂ := Finset.disjoint_left.mp hdisj hx
    rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hx2, add_zero]
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hx1 : x ∉ S₁ := Finset.disjoint_right.mp hdisj hx
    rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp hx1, zero_add]

lemma gaussRename_support_forall (f : (Fin 4 → ℝ) ↪ (Fin 4 → ℝ))
    (Q : ((Fin 4 → ℝ) →₀ ℕ) → Prop) (p : MvPolynomial (Fin 4 → ℝ) ℝ)
    (hp : ∀ d ∈ p.support, Q (d.mapDomain f)) :
    ∀ e ∈ (MvPolynomial.rename f p).support, Q e := by
  classical
  have hexp : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
  rw [hexp, map_sum]
  have hstep : ∀ u : Finset ((Fin 4 → ℝ) →₀ ℕ), (∀ d ∈ u, Q (d.mapDomain f)) →
      ∀ e ∈ (∑ d ∈ u, MvPolynomial.rename f (MvPolynomial.monomial d (p.coeff d))).support, Q e := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _ e he
      simp at he
    | @insert d u hdu ih =>
      intro hu e he
      rw [Finset.sum_insert hdu] at he
      rcases Finset.mem_union.mp (MvPolynomial.support_add he) with hed | heu
      · rw [MvPolynomial.rename_monomial] at hed
        by_cases hc0 : p.coeff d = 0
        · rw [hc0] at hed; simp at hed
        · simp only [MvPolynomial.support_monomial, hc0, ↓reduceIte, Finset.mem_singleton] at hed
          subst hed
          exact hu d (Finset.mem_insert_self d u)
      · exact ih (fun b hb ↦ hu b (Finset.mem_insert_of_mem hb)) e heu
  exact hstep p.support hp

lemma gaussEv4D_refl_mul_pos {p q : MvPolynomial (Fin 4 → ℝ) ℝ}
    (hp : p ∈ gaussPosSubalg) (hq : q ∈ gaussPosSubalg) :
    gaussEv4D (MvPolynomial.rename (orthEmb4D thetaMat4D) p * q) =
      gaussEv4D p * gaussEv4D q := by
  classical
  set rp := MvPolynomial.rename (orthEmb4D thetaMat4D) p
  have hrp_neg : ∀ d ∈ rp.support, ∀ y ∈ d.support, y 0 < 0 := by
    refine gaussRename_support_forall (orthEmb4D thetaMat4D)
      (fun d ↦ ∀ y ∈ d.support, y 0 < 0) p
      (fun d hd y hy ↦ ?_)
    have hsub : (d.mapDomain (orthEmb4D thetaMat4D)).support ⊆
        d.support.image (orthEmb4D thetaMat4D) := Finsupp.mapDomain_support
    rcases Finset.mem_image.mp (hsub hy) with ⟨x, hx, rfl⟩
    have hx0 : 0 < x 0 := hp d hd x hx
    have hth : (orthEmb4D thetaMat4D x) 0 = -x 0 := by
      simp [orthEmb4D, thetaMat4D, Matrix.mulVec_diagonal]
    linarith
  have hexp_rp : rp = ∑ a ∈ rp.support, MvPolynomial.monomial a (rp.coeff a) := rp.as_sum
  have hexp_q : q = ∑ b ∈ q.support, MvPolynomial.monomial b (q.coeff b) := q.as_sum
  calc gaussEv4D (rp * q)
      = gaussEv4D ((∑ a ∈ rp.support, MvPolynomial.monomial a (rp.coeff a)) *
          (∑ b ∈ q.support, MvPolynomial.monomial b (q.coeff b))) := by
            rw [← hexp_rp, ← hexp_q]
    _ = ∑ a ∈ rp.support, ∑ b ∈ q.support,
          (rp.coeff a * q.coeff b) * gaussMonom (a + b) := by
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, map_sum, gaussEv4D_monomial]
    _ = (∑ a ∈ rp.support, rp.coeff a * gaussMonom a) *
          (∑ b ∈ q.support, q.coeff b * gaussMonom b) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b hb ↦ ?_
            have hdisj : Disjoint a.support b.support := by
              rw [Finset.disjoint_left]
              intro z hza hzb
              linarith [hrp_neg a ha z hza, hq b hb z hzb]
            rw [gaussMonom_add_disjoint hdisj]
            ring
    _ = gaussEv4D rp * gaussEv4D q := rfl
    _ = gaussEv4D p * gaussEv4D q := by rw [gaussEv4D_rename]

abbrev ultralocalGaussianDatum : EuclideanDatum where
  Obs := MvPolynomial (Fin 4 → ℝ) ℝ
  ev := gaussEv4D
  ev_one := gaussEv4D_one
  ev_sq_nonneg := gaussEv4D_sq_nonneg
  fields := Submodule.span ℝ (Set.range (MvPolynomial.X : (Fin 4 → ℝ) → MvPolynomial (Fin 4 → ℝ) ℝ))
  fields_gen := by
    rw [eq_top_iff]
    intro p _
    refine MvPolynomial.induction_on p
      (fun r ↦ Subalgebra.algebraMap_mem _ r)
      (fun f g hf hg ↦ Subalgebra.add_mem _ hf hg)
      (fun f x hf ↦ Subalgebra.mul_mem _ hf (Algebra.subset_adjoin (Submodule.subset_span ⟨x, rfl⟩)))
  rot R := MvPolynomial.rename (orthEmb4D R)
  rot_one a := by
    have hemb : (orthEmb4D 1 : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = id := by ext x; simp
    simp [hemb]
  rot_mul R R' a := by
    rw [MvPolynomial.rename_rename]
    congr 1
    ext x
    simp [Matrix.mulVec_mulVec]
  rot_fields R a ha := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ r hx) ha
    rcases hy with ⟨x, rfl⟩
    rw [MvPolynomial.rename_X]
    exact Submodule.subset_span ⟨orthEmb4D R x, rfl⟩
  ev_rot R a := gaussEv4D_rename (orthEmb4D R) a
  tr4 v := MvPolynomial.rename (transEmb4D v)
  tr4_zero a := by
    have hemb : (transEmb4D 0 : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = id := by ext x; simp
    simp [hemb]
  tr4_add v w a := by
    have hemb : (⇑(transEmb4D (v + w)) : (Fin 4 → ℝ) → (Fin 4 → ℝ)) =
        ⇑(transEmb4D v) ∘ ⇑(transEmb4D w) := by
      ext x i
      simp only [Function.comp_apply, transEmb4D_apply, Pi.add_apply]
      ring
    rw [MvPolynomial.rename_rename, hemb]
  tr4_fields v a ha := by
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun r x _ hx ↦ by rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ r hx) ha
    rcases hy with ⟨x, rfl⟩
    rw [MvPolynomial.rename_X]
    exact Submodule.subset_span ⟨transEmb4D v x, rfl⟩
  ev_tr4 v a := gaussEv4D_rename (transEmb4D v) a
  rot_tr4 R v a := by
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    congr 1
    ext x
    simp [Matrix.mulVec_add]
  θmat := thetaMat4D
  θmat_eq := rfl
  refl := MvPolynomial.rename (orthEmb4D thetaMat4D)
  refl_eq _ := rfl
  refl_refl a := by
    rw [MvPolynomial.rename_rename]
    have hemb : (orthEmb4D thetaMat4D ∘ orthEmb4D thetaMat4D : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = id := by
      ext x i
      simp only [Function.comp_apply, id_eq, orthEmb4D_apply, thetaMat4D, Matrix.mulVec_diagonal]
      fin_cases i <;> simp
    simp [hemb]
  trans t := MvPolynomial.rename (transEmb4D (Pi.single 0 t))
  trans_eq _ _ := rfl
  refl_trans t a := by
    have hemb : ((orthEmb4D thetaMat4D : (Fin 4 → ℝ) → (Fin 4 → ℝ)) ∘ transEmb4D (Pi.single 0 t)) =
        (transEmb4D (Pi.single 0 (-t)) ∘ orthEmb4D thetaMat4D) := by
      ext x i
      simp only [Function.comp_apply, orthEmb4D_apply, transEmb4D_apply,
        Pi.add_apply, thetaMat4D, Matrix.mulVec_diagonal, Pi.single_apply]
      (fin_cases i <;> simp); linarith
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename, hemb]
  Pos := gaussPosSubalg
  trans_pos t ht a ha := by
    refine gaussRename_support_forall (transEmb4D (Pi.single 0 t))
      (fun d ↦ ∀ x ∈ d.support, 0 < x 0) a
      (fun d hd x hx ↦ ?_)
    have hsub : (d.mapDomain (transEmb4D (Pi.single 0 t))).support ⊆
        d.support.image (transEmb4D (Pi.single 0 t)) := Finsupp.mapDomain_support
    rcases Finset.mem_image.mp (hsub hx) with ⟨z, hz, rfl⟩
    have hz0 : 0 < z 0 := ha d hd z hz
    change 0 < z 0 + (Pi.single (0 : Fin 4) t : Fin 4 → ℝ) 0
    simp only [Pi.single_eq_same]
    linarith
  rp a ha := by
    change 0 ≤ gaussEv4D (MvPolynomial.rename (orthEmb4D thetaMat4D) a * a)
    rw [gaussEv4D_refl_mul_pos ha ha]
    exact mul_self_nonneg (gaussEv4D a)

lemma pderiv_pow_succ (x : Fin 4 → ℝ) (a : MvPolynomial (Fin 4 → ℝ) ℝ) :
    ∀ k : ℕ, MvPolynomial.pderiv x (a ^ (k + 1)) =
      ((k : ℝ) + 1) • (a ^ k * MvPolynomial.pderiv x a) := by
  intro k
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hpow : a ^ (k + 2) = a * a ^ (k + 1) := by rw [pow_succ, mul_comm]
    rw [hpow, Derivation.leibniz, ih]
    change a * (((k : ℝ) + 1) • (a ^ k * MvPolynomial.pderiv x a)) +
      a ^ (k + 1) * MvPolynomial.pderiv x a =
      (((k + 1 : ℕ) : ℝ) + 1) • (a ^ (k + 1) * MvPolynomial.pderiv x a)
    have hk1 : a ^ (k + 1) = a * a ^ k := by rw [pow_succ, mul_comm]
    rw [hk1]
    simp only [MvPolynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

theorem ultralocalGaussianDatum_all_fields_isGaussian :
    ∀ a ∈ ultralocalGaussianDatum.fields, ultralocalGaussianDatum.IsGaussian a := by
  classical
  intro a ha
  have hrep : ∃ (S : Finset (Fin 4 → ℝ)) (c : (Fin 4 → ℝ) → ℝ),
      a = ∑ x ∈ S, c x • MvPolynomial.X x := by
    refine Submodule.span_induction (fun y hy ↦ ?_) ⟨∅, fun _ ↦ 0, by simp⟩
      (fun u v _ _ hu hv ↦ ?_) (fun r u _ hu ↦ ?_) ha
    · rcases hy with ⟨x, rfl⟩
      exact ⟨{x}, fun _ ↦ 1, by simp⟩
    · rcases hu with ⟨Su, cu, rfl⟩
      rcases hv with ⟨Sv, cv, rfl⟩
      refine ⟨Su ∪ Sv, fun x ↦ (if x ∈ Su then cu x else 0) + (if x ∈ Sv then cv x else 0), ?_⟩
      simp only [add_smul, Finset.sum_add_distrib]
      congr 1
      · have h1 : (∑ x ∈ Su, cu x • (MvPolynomial.X x : MvPolynomial (Fin 4 → ℝ) ℝ)) =
            ∑ x ∈ Su, (if x ∈ Su then cu x else 0) • MvPolynomial.X x :=
          Finset.sum_congr rfl fun x hx ↦ by simp [hx]
        rw [h1]
        exact Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by simp [hx]
      · have h2 : (∑ x ∈ Sv, cv x • (MvPolynomial.X x : MvPolynomial (Fin 4 → ℝ) ℝ)) =
            ∑ x ∈ Sv, (if x ∈ Sv then cv x else 0) • MvPolynomial.X x :=
          Finset.sum_congr rfl fun x hx ↦ by simp [hx]
        rw [h2]
        exact Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ by simp [hx]
    · rcases hu with ⟨Su, cu, rfl⟩
      refine ⟨Su, fun x ↦ r * cu x, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_smul]
  rcases hrep with ⟨S, c, rfl⟩
  set a := ∑ x ∈ S, c x • (MvPolynomial.X x : MvPolynomial (Fin 4 → ℝ) ℝ)
  have hev0 : gaussEv4D a = 0 := by
    simp [a, map_sum, gaussEv4D_X]
  intro n
  change gaussEv4D ((a - algebraMap ℝ (MvPolynomial (Fin 4 → ℝ) ℝ) (gaussEv4D a)) ^ (n + 2)) =
    ((n : ℝ) + 1) *
      gaussEv4D ((a - algebraMap ℝ (MvPolynomial (Fin 4 → ℝ) ℝ) (gaussEv4D a)) ^ 2) *
      gaussEv4D ((a - algebraMap ℝ (MvPolynomial (Fin 4 → ℝ) ℝ) (gaussEv4D a)) ^ n)
  rw [hev0, map_zero, sub_zero]
  have hpderiv_a : ∀ x : Fin 4 → ℝ,
      MvPolynomial.pderiv x a = MvPolynomial.C (if x ∈ S then c x else 0) := by
    intro x
    simp only [a, map_sum]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp [MvPolynomial.smul_eq_C_mul]
      · intro y _ hyx
        simp [hyx]
      · intro hnot; exact absurd hx hnot
    · simp only [hx, ↓reduceIte, map_zero]
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hyx : y ≠ x := fun h ↦ hx (h ▸ hy)
      simp [hyx]
  have hrec : ∀ m : ℕ, gaussEv4D (a ^ (m + 2)) =
      ((m : ℝ) + 1) * (∑ x ∈ S, c x * (if x ∈ S then c x else 0)) * gaussEv4D (a ^ m) := by
    intro m
    have hpow : a ^ (m + 2) = (∑ x ∈ S, c x • MvPolynomial.X x * a ^ (m + 1)) := by
      calc a ^ (m + 2) = a * a ^ (m + 1) := by rw [pow_succ, mul_comm]
        _ = (∑ x ∈ S, c x • MvPolynomial.X x) * a ^ (m + 1) := rfl
        _ = ∑ x ∈ S, c x • MvPolynomial.X x * a ^ (m + 1) := Finset.sum_mul _ _ _
    rw [hpow, map_sum]
    have hterm : ∀ x ∈ S, gaussEv4D (c x • MvPolynomial.X x * a ^ (m + 1)) =
        c x * (((m : ℝ) + 1) * (if x ∈ S then c x else 0) * gaussEv4D (a ^ m)) := by
      intro x _
      rw [smul_mul_assoc, map_smul, smul_eq_mul, gaussEv4D_X_mul_pderiv, pderiv_pow_succ,
        hpderiv_a, map_smul, smul_eq_mul]
      have hC_mul : a ^ m * MvPolynomial.C (if x ∈ S then c x else 0) =
          (if x ∈ S then c x else 0) • a ^ m := by
        rw [mul_comm, MvPolynomial.smul_eq_C_mul]
      rw [hC_mul, map_smul, smul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hterm]
    calc ∑ x ∈ S, c x * (((m : ℝ) + 1) * (if x ∈ S then c x else 0) * gaussEv4D (a ^ m))
        = ∑ x ∈ S, ((m : ℝ) + 1) * (c x * (if x ∈ S then c x else 0)) * gaussEv4D (a ^ m) :=
          Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (∑ x ∈ S, ((m : ℝ) + 1) * (c x * (if x ∈ S then c x else 0))) * gaussEv4D (a ^ m) := by
          rw [← Finset.sum_mul]
      _ = ((m : ℝ) + 1) * (∑ x ∈ S, c x * (if x ∈ S then c x else 0)) * gaussEv4D (a ^ m) := by
          rw [← Finset.mul_sum]
  have h0 : gaussEv4D (a ^ 2) = ∑ x ∈ S, c x * (if x ∈ S then c x else 0) := by
    simpa [gaussEv4D_one] using hrec 0
  rw [hrec n, ← h0]

theorem ultralocalGaussianDatum_connectedCumulant4_eq_zero
    (a : ultralocalGaussianDatum.Obs) (ha : a ∈ ultralocalGaussianDatum.fields) :
    ConnectedCumulant4 ultralocalGaussianDatum a = 0 := by
  have hg := ultralocalGaussianDatum_all_fields_isGaussian a ha 2
  have hring : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [show (2 : ℕ) + 2 = 4 from rfl, hring] at hg
  unfold ConnectedCumulant4
  linarith

theorem ultralocalGaussianDatum_not_hasNegativeConnectedFourCumulant :
    ¬ HasNegativeConnectedFourCumulant ultralocalGaussianDatum := by
  rintro ⟨a, ha, hlt⟩
  rw [ultralocalGaussianDatum_connectedCumulant4_eq_zero a ha] at hlt
  exact lt_irrefl 0 hlt


end ConstructiveF12Witnesses

/-! ## Section 6. `Q₈ ↪ SU(2)` Heisenberg Twist-Eater, `Torus4Bridge` & Langlands Adjoint Duality -/

section HeisenbergQ8AndLanglandsUnification
lemma su2_ext_iff {u v : SU2Group} :
    u = v ↔ (u.1.1 : Matrix (Fin 2) (Fin 2) ℂ) = v.1.1 :=
  Subtype.ext_iff.trans Subtype.ext_iff

@[simp] lemma su2_coe_one :
    ((1 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := rfl

@[simp] lemma su2_coe_mul (u v : SU2Group) :
    ((u * v : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = u.1.1 * v.1.1 := rfl

lemma su2DiagI_sq_mat :
    ((su2DiagI ^ 2 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = !![(-1 : ℂ), 0; 0, -1] := by
  rw [sq, su2_coe_mul]
  dsimp [su2DiagI]
  rw [matrix_mul_fin2]
  simp

lemma su2DiagI_cube_mat :
    ((su2DiagI ^ 3 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) =
      !![-Complex.I, 0; 0, Complex.I] := by
  have h3 : su2DiagI ^ 3 = su2DiagI ^ 2 * su2DiagI := by rw [pow_succ]
  rw [h3, su2_coe_mul, su2DiagI_sq_mat]
  dsimp [su2DiagI]
  rw [matrix_mul_fin2]
  simp

lemma su2DiagI_pow_four : su2DiagI ^ 4 = 1 := by
  rw [su2_ext_iff]
  have h4 : su2DiagI ^ 4 = su2DiagI ^ 2 * su2DiagI ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  rw [h4, su2_coe_mul, su2_coe_one, su2DiagI_sq_mat, matrix_mul_fin2, matrix_one_fin2]
  simp

lemma su2Swap_mul_self : su2Swap * su2Swap = su2DiagI ^ 2 := by
  rw [su2_ext_iff, su2_coe_mul, su2DiagI_sq_mat]
  dsimp [su2Swap]
  rw [matrix_mul_fin2]
  simp

lemma su2DiagI_mul_su2Swap : su2DiagI * su2Swap = su2Swap * su2DiagI ^ 3 := by
  rw [su2_ext_iff, su2_coe_mul, su2_coe_mul, su2DiagI_cube_mat]
  dsimp [su2DiagI, su2Swap]
  rw [matrix_mul_fin2, matrix_mul_fin2]
  simp

lemma su2DiagI_pow_mod4 (m : ℕ) : su2DiagI ^ m = su2DiagI ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4]
  rw [pow_add, pow_mul, su2DiagI_pow_four, one_pow, one_mul]

/-- Faithful embedding of the discrete `ℤ/2`-Heisenberg central extension `QuaternionGroup 2` (`Q₈`)
    into the continuous compact Lie group `SU2Group` (`SU(2)`). -/
def q8ToSU2Hom : QuaternionGroup 2 →* SU2Group where
  toFun
    | QuaternionGroup.a i => su2DiagI ^ (ZMod.val i)
    | QuaternionGroup.xa i => su2Swap * su2DiagI ^ (ZMod.val i)
  map_one' := by
    rw [QuaternionGroup.one_def]
    simp
  map_mul' := by
    have h2 : su2DiagI ^ 2 * su2Swap = su2Swap * su2DiagI ^ 2 := by
      calc su2DiagI ^ 2 * su2Swap
          = su2DiagI * (su2DiagI * su2Swap) := by rw [sq, mul_assoc]
        _ = su2DiagI * (su2Swap * su2DiagI ^ 3) := by rw [su2DiagI_mul_su2Swap]
        _ = (su2DiagI * su2Swap) * su2DiagI ^ 3 := by rw [mul_assoc]
        _ = (su2Swap * su2DiagI ^ 3) * su2DiagI ^ 3 := by rw [su2DiagI_mul_su2Swap]
        _ = su2Swap * (su2DiagI ^ 3 * su2DiagI ^ 3) := by rw [mul_assoc]
        _ = su2Swap * su2DiagI ^ 6 := by rw [← pow_add]
        _ = su2Swap * su2DiagI ^ 2 := by rw [su2DiagI_pow_mod4 6]
    have hcomm : ∀ r : Fin 4,
        su2DiagI ^ r.1 * su2Swap = su2Swap * su2DiagI ^ ((4 - r.1) % 4) := by
      intro r
      fin_cases r
      · simp
      · simpa using su2DiagI_mul_su2Swap
      · simpa using h2
      · calc su2DiagI ^ 3 * su2Swap
            = su2DiagI ^ 2 * (su2DiagI * su2Swap) := by rw [pow_succ, mul_assoc]
          _ = su2DiagI ^ 2 * (su2Swap * su2DiagI ^ 3) := by rw [su2DiagI_mul_su2Swap]
          _ = (su2DiagI ^ 2 * su2Swap) * su2DiagI ^ 3 := by rw [mul_assoc]
          _ = (su2Swap * su2DiagI ^ 2) * su2DiagI ^ 3 := by rw [h2]
          _ = su2Swap * (su2DiagI ^ 2 * su2DiagI ^ 3) := by rw [mul_assoc]
          _ = su2Swap * su2DiagI ^ 5 := by rw [← pow_add]
          _ = su2Swap * su2DiagI ^ 1 := by rw [su2DiagI_pow_mod4 5]
    rintro (i | i) (j | j)
    · simp only [QuaternionGroup.a_mul_a]
      rw [← pow_add, su2DiagI_pow_mod4 (ZMod.val i + ZMod.val j), ZMod.val_add]
    · simp only [QuaternionGroup.a_mul_xa]
      have hi_lt : ZMod.val i < 4 := ZMod.val_lt i
      rw [← mul_assoc, hcomm ⟨ZMod.val i, hi_lt⟩, mul_assoc, ← pow_add,
        su2DiagI_pow_mod4 ((4 - ZMod.val i) % 4 + ZMod.val j)]
      have hmod : ((4 - ZMod.val i) % 4 + ZMod.val j) % 4 = ZMod.val (j - i) := by
        fin_cases i <;> fin_cases j <;> decide
      rw [hmod]
    · simp only [QuaternionGroup.xa_mul_a]
      rw [mul_assoc, ← pow_add, su2DiagI_pow_mod4 (ZMod.val i + ZMod.val j), ZMod.val_add]
    · simp only [QuaternionGroup.xa_mul_xa]
      have hi_lt : ZMod.val i < 4 := ZMod.val_lt i
      have hcalc : (su2Swap * su2DiagI ^ ZMod.val i) * (su2Swap * su2DiagI ^ ZMod.val j) =
          su2DiagI ^ ZMod.val (((2 : ℕ) : ZMod (2 * 2)) + j - i) := by
        calc (su2Swap * su2DiagI ^ ZMod.val i) * (su2Swap * su2DiagI ^ ZMod.val j)
            = su2Swap * (su2DiagI ^ ZMod.val i * su2Swap) * su2DiagI ^ ZMod.val j := by
                simp only [mul_assoc]
          _ = su2Swap * (su2Swap * su2DiagI ^ ((4 - ZMod.val i) % 4)) *
                su2DiagI ^ ZMod.val j := by rw [hcomm ⟨ZMod.val i, hi_lt⟩]
          _ = (su2Swap * su2Swap) *
                (su2DiagI ^ ((4 - ZMod.val i) % 4) * su2DiagI ^ ZMod.val j) := by
                simp only [mul_assoc]
          _ = su2DiagI ^ 2 *
                (su2DiagI ^ ((4 - ZMod.val i) % 4) * su2DiagI ^ ZMod.val j) := by
                rw [su2Swap_mul_self]
          _ = su2DiagI ^ (2 + ((4 - ZMod.val i) % 4 + ZMod.val j)) := by
                rw [← pow_add, ← pow_add]
          _ = su2DiagI ^ ((2 + ((4 - ZMod.val i) % 4 + ZMod.val j)) % 4) :=
                su2DiagI_pow_mod4 _
          _ = su2DiagI ^ ZMod.val (((2 : ℕ) : ZMod (2 * 2)) + j - i) := by
                have hmod : (2 + ((4 - ZMod.val i) % 4 + ZMod.val j)) % 4 =
                    ZMod.val (((2 : ℕ) : ZMod (2 * 2)) + j - i) := by
                  fin_cases i <;> fin_cases j <;> decide
                rw [hmod]
      exact hcalc.symm

lemma su2DiagI_pow_entries (r : Fin 4) :
    (((su2DiagI ^ r.1 : SU2Group).1.1 1 0 = 0) ∧
     ((su2DiagI ^ r.1 : SU2Group).1.1 0 0 = Complex.I ^ r.1)) := by
  fin_cases r
  · simp
  · simp [su2DiagI]
  · dsimp only
    rw [su2DiagI_sq_mat]
    simp
  · dsimp only
    rw [su2DiagI_cube_mat]
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by simp
    simp [hI3]

lemma su2Swap_mul_diagI_pow_entries (r : Fin 4) :
    (((su2Swap * su2DiagI ^ r.1 : SU2Group).1.1 0 0 = 0) ∧
     ((su2Swap * su2DiagI ^ r.1 : SU2Group).1.1 1 0 = Complex.I ^ r.1)) := by
  fin_cases r
  · simp [su2Swap]
  · dsimp only
    rw [pow_one, su2_coe_mul]
    dsimp [su2Swap, su2DiagI]
    rw [matrix_mul_fin2]
    simp
  · dsimp only
    rw [su2_coe_mul, su2DiagI_sq_mat]
    dsimp [su2Swap]
    rw [matrix_mul_fin2]
    simp
  · dsimp only
    rw [su2_coe_mul, su2DiagI_cube_mat]
    dsimp [su2Swap]
    rw [matrix_mul_fin2]
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -Complex.I := by simp
    simp [hI3]

lemma complex_I_pow_fin4_inj {r s : Fin 4} (h : Complex.I ^ r.1 = Complex.I ^ s.1) :
    r = s := by
  fin_cases r <;> fin_cases s <;>
    first
    | rfl
    | (exfalso
       dsimp only at h
       have hpair : (Complex.I ^ _).re = (Complex.I ^ _).re ∧
           (Complex.I ^ _).im = (Complex.I ^ _).im :=
         ⟨congrArg Complex.re h, congrArg Complex.im h⟩
       norm_num [pow_three] at hpair)

theorem q8ToSU2Hom_injective : Function.Injective q8ToSU2Hom := by
  have hz_inj : ∀ i j : ZMod (2 * 2),
      Complex.I ^ (ZMod.val i) = Complex.I ^ (ZMod.val j) → i = j := by
    intro i j hij
    have hfin := complex_I_pow_fin4_inj
      (r := ⟨ZMod.val i, ZMod.val_lt i⟩) (s := ⟨ZMod.val j, ZMod.val_lt j⟩) hij
    exact ZMod.val_injective (2 * 2) (congrArg Fin.val hfin)
  rintro (i | i) (j | j) heq
  · have h00 : (q8ToSU2Hom (QuaternionGroup.a i)).1.1 0 0 =
        (q8ToSU2Hom (QuaternionGroup.a j)).1.1 0 0 := by rw [heq]
    change (su2DiagI ^ ZMod.val i).1.1 0 0 = (su2DiagI ^ ZMod.val j).1.1 0 0 at h00
    rw [(su2DiagI_pow_entries ⟨ZMod.val i, ZMod.val_lt i⟩).2,
      (su2DiagI_pow_entries ⟨ZMod.val j, ZMod.val_lt j⟩).2] at h00
    exact congrArg QuaternionGroup.a (hz_inj i j h00)
  · exfalso
    have h00 : (q8ToSU2Hom (QuaternionGroup.a i)).1.1 0 0 =
        (q8ToSU2Hom (QuaternionGroup.xa j)).1.1 0 0 := by rw [heq]
    change (su2DiagI ^ ZMod.val i).1.1 0 0 =
      (su2Swap * su2DiagI ^ ZMod.val j).1.1 0 0 at h00
    rw [(su2DiagI_pow_entries ⟨ZMod.val i, ZMod.val_lt i⟩).2,
      (su2Swap_mul_diagI_pow_entries ⟨ZMod.val j, ZMod.val_lt j⟩).1] at h00
    exact (pow_ne_zero _ Complex.I_ne_zero) h00
  · exfalso
    have h00 : (q8ToSU2Hom (QuaternionGroup.xa i)).1.1 0 0 =
        (q8ToSU2Hom (QuaternionGroup.a j)).1.1 0 0 := by rw [heq]
    change (su2Swap * su2DiagI ^ ZMod.val i).1.1 0 0 =
      (su2DiagI ^ ZMod.val j).1.1 0 0 at h00
    rw [(su2Swap_mul_diagI_pow_entries ⟨ZMod.val i, ZMod.val_lt i⟩).1,
      (su2DiagI_pow_entries ⟨ZMod.val j, ZMod.val_lt j⟩).2] at h00
    exact (pow_ne_zero _ Complex.I_ne_zero) h00.symm
  · have h10 : (q8ToSU2Hom (QuaternionGroup.xa i)).1.1 1 0 =
        (q8ToSU2Hom (QuaternionGroup.xa j)).1.1 1 0 := by rw [heq]
    change (su2Swap * su2DiagI ^ ZMod.val i).1.1 1 0 =
      (su2Swap * su2DiagI ^ ZMod.val j).1.1 1 0 at h10
    rw [(su2Swap_mul_diagI_pow_entries ⟨ZMod.val i, ZMod.val_lt i⟩).2,
      (su2Swap_mul_diagI_pow_entries ⟨ZMod.val j, ZMod.val_lt j⟩).2] at h10
    exact congrArg QuaternionGroup.xa (hz_inj i j h10)

lemma su2_trace_diagI_pow (r : Fin 4) :
    (((su2DiagI ^ r.1 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re =
      ((if r.1 = 0 then (2 : ℤ) else if r.1 = 2 then -2 else 0) : ℝ) := by
  fin_cases r
  · simp [Matrix.trace, Fin.sum_univ_two, matrix_one_fin2]
    norm_num
  · simp [su2DiagI, Matrix.trace, Fin.sum_univ_two]
  · dsimp only
    rw [su2DiagI_sq_mat]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  · dsimp only
    rw [su2DiagI_cube_mat]
    simp [Matrix.trace, Fin.sum_univ_two]

lemma su2_trace_swap_mul_diagI_pow (r : Fin 4) :
    (((su2Swap * su2DiagI ^ r.1 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re = 0 := by
  fin_cases r
  · simp [su2Swap, Matrix.trace, Fin.sum_univ_two]
  · dsimp only
    rw [pow_one, su2_coe_mul]
    dsimp [su2Swap, su2DiagI]
    rw [matrix_mul_fin2]
    simp [Matrix.trace, Fin.sum_univ_two]
  · dsimp only
    rw [su2_coe_mul, su2DiagI_sq_mat]
    dsimp [su2Swap]
    rw [matrix_mul_fin2]
    simp [Matrix.trace, Fin.sum_univ_two]
  · dsimp only
    rw [su2_coe_mul, su2DiagI_cube_mat]
    dsimp [su2Swap]
    rw [matrix_mul_fin2]
    simp [Matrix.trace, Fin.sum_univ_two]

/-- The fundamental `SU(2)` character restricted along `q8ToSU2Hom` equals the 2-dimensional
    irreducible character `Aperanton.Q8.chi 4` of `YM2Q8.lean`. -/
theorem su2_char_q8_eq_chi4 (q : QuaternionGroup 2) :
    (su2FundRep.char (q8ToSU2Hom q)).re = (Aperanton.Q8.chi 4 q : ℝ) := by
  rcases q with i | i
  · have h := su2_trace_diagI_pow ⟨ZMod.val i, ZMod.val_lt i⟩
    dsimp [q8ToSU2Hom, su2FundRep, ContUnitaryRep.char, Aperanton.Q8.chi] at h ⊢
    split_ifs at h ⊢ <;> simpa using h
  · have h := su2_trace_swap_mul_diagI_pow ⟨ZMod.val i, ZMod.val_lt i⟩
    change (((su2Swap * su2DiagI ^ ZMod.val i : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re =
      ((0 : ℤ) : ℝ)
    simpa only [Int.cast_zero] using h

/-- Unification with `Aperanton.YM2Q8` (`Q8.migdal`): under the character Fourier modes
    `![5, 0, 0, 0, 1]` corresponding to `w(u) = 5 + 2 χ_2(u)` on `Q₈ ↪ SU(2)`, the genus-1 torus
    partition sums at areas `t = 2` (`T²(1,2)`) and `t = 4` (`T²(2,2)`) have normalized values
    `26` and `626` (`Zraw = 64 * 26` and `64 * 626`) with strictly positive swap-defect numerator
    `26^2 - 626 = 50 > 0`, matching `plektikon.iii` Pair 2 (`P2_SWAP_DEFECT`). -/
theorem q8_heisenberg_torus_swap_defect_exact :
    Aperanton.Q8.data.Zraw ![5, 0, 0, 0, 1] 2 1 = 64 * 26 ∧
    Aperanton.Q8.data.Zraw ![5, 0, 0, 0, 1] 4 1 = 64 * 626 ∧
    (26 : ℤ) ^ 2 - 626 = 50 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Aperanton.Q8.migdal]
    norm_num
  · rw [Aperanton.Q8.migdal]
    norm_num

/-- Unification with `Aperanton.Torus4Bridge` (`Echelon` / `Torus4Cert` sector split on `T⁴(2,2,2,2)`):
    `boxFull4D 1` has `96` plaquettes, `F₂`-coboundary rank `finrank K = 45` (matching `plektikon.iii`
    Pair 1 `P1_FULL_RANK=15,45,4`), dual cycle dimension `51 = 45 + 6`, `64 = 2^6` 't Hooft flux
    sheets `H`, and exact sector split `Torus4Split`. -/
theorem torus4_plaquette_coboundary_finrank_and_sheets :
    Fintype.card (Plaquette4D (boxFull4D 1)) = 96 ∧
    Module.finrank (ZMod 2) Aperanton.Torus4.K = 45 ∧
    Module.finrank (ZMod 2) (Aperanton.orth Aperanton.Torus4.K) = 51 ∧
    Aperanton.Torus4.H.card = 64 ∧
    Aperanton.Torus4.Torus4Split :=
  ⟨by simpa using card_plaquette4D_full 1,
   Aperanton.Torus4.finrank_K,
   Aperanton.Torus4.finrank_orth_K,
   Aperanton.Torus4.card_H,
   Aperanton.Torus4.torus4Split⟩

/-- Universal exterior-square off-diagonal spectral sum identity (`Linkage L2.1`):
    `(∑ i, a i)^2 - ∑ i, (a i)^2 = ∑ i, ∑ j ∈ univ.erase i, a i * a j`. -/
theorem fintype_sq_sum_sub_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    (∑ i : ι, a i) ^ 2 - ∑ i : ι, (a i) ^ 2 =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, a i * a j := by
  have hexp : (∑ i : ι, a i) ^ 2 =
      ∑ i : ι, ((a i) ^ 2 + ∑ j ∈ Finset.univ.erase i, a i * a j) := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ a i * a j) (Finset.mem_univ i), sq]
  rw [hexp, Finset.sum_add_distrib, add_sub_cancel_left]

/-- Universal commutative-ring sharp-cone congruence (`Linkage L1.1`):
    for every prime `p`, depth `K`, and `x, y : R`, `p^(K+1) ∣ ((x + p * y)^(p^K) - x^(p^K))`. -/
theorem commRing_sharp_cone_dvd {R : Type*} [CommRing R] {p : ℕ} (hp : Nat.Prime p)
    (K : ℕ) (x y : R) :
    ((p : R) ^ (K + 1)) ∣ ((x + (p : R) * y) ^ (p ^ K) - x ^ (p ^ K)) := by
  induction K with
  | zero =>
    simp only [pow_zero, zero_add, pow_one]
    exact ⟨y, by ring⟩
  | succ k ih =>
    rcases ih with ⟨b, hb⟩
    have hbase : (x + (p : R) * y) ^ (p ^ k) = x ^ (p ^ k) + (p : R) ^ (k + 1) * b := by
      calc (x + (p : R) * y) ^ (p ^ k)
          = x ^ (p ^ k) + ((x + (p : R) * y) ^ (p ^ k) - x ^ (p ^ k)) := by ring
        _ = x ^ (p ^ k) + (p : R) ^ (k + 1) * b := by rw [hb]
    have hpk : p ^ (k + 1) = p ^ k * p := pow_succ p k
    rw [hpk, pow_mul (x + (p : R) * y) (p ^ k) p, pow_mul x (p ^ k) p, hbase]
    set a : R := x ^ (p ^ k)
    set u : R := (p : R) ^ (k + 1) * b
    rw [add_pow a u p]
    have hsplit : (∑ m ∈ Finset.range (p + 1), a ^ m * u ^ (p - m) * (p.choose m : R)) - a ^ p =
        ∑ m ∈ Finset.range p, a ^ m * u ^ (p - m) * (p.choose m : R) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one, add_sub_cancel_right]
    rw [hsplit]
    refine Finset.dvd_sum fun m hm ↦ ?_
    have hm_lt : m < p := Finset.mem_range.mp hm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, u]
      rw [mul_pow]
      refine dvd_mul_of_dvd_left ?_ (b ^ p)
      rw [← pow_mul]
      exact pow_dvd_pow (p : R) (by have := hp.two_le; nlinarith)
    · have hch_dvd : (p : R) ∣ (p.choose m : R) := by
        simpa using map_dvd (Nat.castRingHom R) (hp.dvd_choose_self hm_pos.ne' hm_lt)
      have hu_dvd : (p : R) ^ (k + 1) ∣ u ^ (p - m) := by
        have hpm_ne : p - m ≠ 0 := by omega
        exact dvd_trans (dvd_mul_right ((p : R) ^ (k + 1)) b) (dvd_pow_self u hpm_ne)
      have hprod : (p : R) ^ (k + 1) * (p : R) ∣ u ^ (p - m) * (p.choose m : R) :=
        mul_dvd_mul hu_dvd hch_dvd
      rw [pow_succ (p : R) (k + 1)]
      refine dvd_trans hprod ⟨a ^ m, ?_⟩
      ring

/-- Continuous `SU(2)` Heisenberg twist-eater and Pontryagin-Kottwitz Langlands `SU(2) ↔ PSO(3)`
    frustration separation (`Linkage L2.2 & L2.3`):
    1. `su2DiagI ^ 2` (`-I₂`) lies in `Subgroup.center SU2Group`, has order `2`, and is the exact
       commutator `[su2DiagI, su2Swap]` of the continuous Heisenberg lift;
    2. Fundamental `SU(2)` (`d = 2`) has non-vanishing electric center defect
       `centralTwistDefect su2FundRep (su2DiagI ^ 2) 1 = 4` and double-Haar commutator frustration
       `9000 * (3/4) = 6750`;
    3. Every 3-dimensional continuous subspace-irreducible centre-trivial representation
       `R_adj : ContUnitaryRep SU2Group 3` (factoring through Langlands-dual `PSO(3) ≅ SO(3)`) has
       identically zero `centralTwistDefect` (`Z-BLIND`) and strictly larger double-Haar commutator
       frustration `9000 * (8/9) = 8000`. -/
theorem su2_heisenberg_twist_eater_and_langlands_adjoint_duality :
    (su2DiagI ^ 2 ∈ Subgroup.center SU2Group ∧
      su2DiagI ^ 2 ≠ 1 ∧
      su2DiagI * su2Swap * su2DiagI⁻¹ * su2Swap⁻¹ = su2DiagI ^ 2) ∧
    (centralTwistDefect su2FundRep (su2DiagI ^ 2) 1 = (4 : ℂ) ∧
      9000 * (∫ y : SU2Group,
        (∫ x : SU2Group, commFrust su2FundRep x y ∂(probHaar SU2Group))
          ∂(probHaar SU2Group)) = 6750) ∧
    (∀ (R_adj : ContUnitaryRep SU2Group 3),
      R_adj.IsCentreTrivial → IsSubspaceIrreducible R_adj →
        (∀ g : SU2Group, centralTwistDefect R_adj (su2DiagI ^ 2) g = 0) ∧
        9000 * (∫ y : SU2Group,
          (∫ x : SU2Group, commFrust R_adj x y ∂(probHaar SU2Group))
            ∂(probHaar SU2Group)) = 8000) := by
  have hneg_one : ((su2DiagI ^ 2 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    rw [su2DiagI_sq_mat, matrix_one_fin2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hcenter : su2DiagI ^ 2 ∈ Subgroup.center SU2Group := by
    rw [Subgroup.mem_center_iff]
    intro g
    rw [su2_ext_iff, su2_coe_mul, su2_coe_mul, hneg_one, Matrix.mul_neg, Matrix.mul_one,
      Matrix.neg_mul, Matrix.one_mul]
  have hne1 : su2DiagI ^ 2 ≠ 1 := by
    intro heq
    have h00 : ((su2DiagI ^ 2 : SU2Group).1.1 0 0) = ((1 : SU2Group).1.1 0 0) := by rw [heq]
    rw [su2DiagI_sq_mat, su2_coe_one] at h00
    norm_num at h00
  have hcomm_eater : su2DiagI * su2Swap * su2DiagI⁻¹ * su2Swap⁻¹ = su2DiagI ^ 2 := by
    have ha1 : q8ToSU2Hom (QuaternionGroup.a 1) = su2DiagI := by
      change su2DiagI ^ ZMod.val (1 : ZMod 4) = su2DiagI
      have hv1 : ZMod.val (1 : ZMod 4) = 1 := by decide
      rw [hv1, pow_one]
    have hxa0 : q8ToSU2Hom (QuaternionGroup.xa 0) = su2Swap := by
      change su2Swap * su2DiagI ^ ZMod.val (0 : ZMod 4) = su2Swap
      simp
    rw [← ha1, ← hxa0, ← map_pow, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg q8ToSU2Hom (by decide)
  refine ⟨⟨hcenter, hne1, hcomm_eater⟩, ⟨?_, ?_⟩, fun R_adj hct hirr ↦ ⟨?_, ?_⟩⟩
  · change ((1 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace -
        (((su2DiagI ^ 2) * 1 : SU2Group).1.1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 4
    rw [mul_one, su2_coe_one, hneg_one]
    simp [Matrix.trace]
    norm_num
  · rw [su2_haar_commutator_frustration_eq_three_fourths]
    norm_num
  · intro g
    exact central_twist_vanishes_of_centre_trivial R_adj hct hcenter g
  · rw [haar_commutator_frustration_of_subspaceIrred R_adj hirr]
    norm_num

end HeisenbergQ8AndLanglandsUnification

#print axioms schur_first_lemma_intertwiner_zero
#print axioms schur_subspace_character_orthog
#print axioms IsSubspaceIrreducible.toIsSchurIrreducible
#print axioms haar_commutator_frustration_of_subspaceIrred
#print axioms not_mul_comm_of_subspaceIrred_two_le
#print axioms su2FundRep_isSubspaceIrreducible
#print axioms su2_not_mul_comm
#print axioms su2_haar_commutator_frustration_eq_three_fourths
#print axioms CompactNonAbelianGaugeCarrier.not_mul_comm
#print axioms card_site4D
#print axioms card_link4D
#print axioms card_plaquette4D
#print axioms card_plaquette4D_half
#print axioms card_plaquette4D_full
#print axioms plaquetteHolonomy4D_gaugeTransform
#print axioms wilsonAction4D_gauge_invariant
#print axioms wilsonBoltzmann4D_gauge_invariant
#print axioms linkHaar4D_isProbabilityMeasure
#print axioms measurePreserving_gaugeTransform4D
#print axioms wilsonPartition4D_pos
#print axioms wilsonPartition4D_bounds
#print axioms ymExpect4D_gauge_invariant
#print axioms ymExpect4D_beta_zero_char_variance
#print axioms ymExpect4D_beta_zero_char_zero
#print axioms ymExpect4D_beta_zero_char_normSq_one
#print axioms wilsonPartition4D_perm_axes
#print axioms symBox_log_wilsonPartition4D
#print axioms interfaceICrit_swapDefect4D_char
#print axioms CompactNonAbelianGaugeCarrier.interfaceICrit_swapDefect4D
#print axioms excited_osHilbert_state_of_positiveTimeVariance
#print axioms zero_swapDefect_excludes_positiveTimeVariance
#print axioms notGeneralizedFree_of_fourthCumulant_ne_zero
#print axioms notGeneralizedFree_of_hasNegativeConnectedFourCumulant
#print axioms continuum_4d_lattice_yang_mills_weld
#print axioms continuum_4d_lattice_yang_mills_gap_and_nontriviality
#print axioms ultralocalTwoStateDatum_fourthCumulant_ne_zero
#print axioms nonGaussianTwoStateDatum_hasNegativeConnectedFourCumulant
#print axioms f12_clause_2e_inhabited
#print axioms ultralocalTwoStateDatum_not_hasPositiveTimeVariance
#print axioms twoStateMassiveOSData_nonvacuous_mass_gap
#print axioms ultralocalGaussianDatum_all_fields_isGaussian
#print axioms ultralocalGaussianDatum_connectedCumulant4_eq_zero
#print axioms ultralocalGaussianDatum_not_hasNegativeConnectedFourCumulant
#print axioms q8ToSU2Hom_injective
#print axioms su2_char_q8_eq_chi4
#print axioms q8_heisenberg_torus_swap_defect_exact
#print axioms torus4_plaquette_coboundary_finrank_and_sheets
#print axioms fintype_sq_sum_sub_sum_sq
#print axioms commRing_sharp_cone_dvd
#print axioms su2_heisenberg_twist_eater_and_langlands_adjoint_duality

end

end Aperanton.LatticeGaugeModel4D
