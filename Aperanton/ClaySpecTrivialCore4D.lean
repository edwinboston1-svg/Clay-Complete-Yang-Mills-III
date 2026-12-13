/-
  Aperanton/ClaySpecTrivialCore4D.lean -- THE CORE OF THE SPECIFICATION HAS A TERM FOR EVERY
  GROUP: THE THEORY OF THE LATTICE FIELD THAT IS `1` AT EVERY SITE.

  `ClayMillenniumSpec4D.GroundedYangMills4D G L` extends `GroundedYangMills4DCore G L` by three
  fields: `hPos_variance`, `hExcited_nonempty`, `hUrsell4_ne_zero`.  This module builds a term of
  the core, for every `(G, L)`:

    `N_lat m = (m + 1)²`, `a_lat m = 1 / (m + 1)`, `β_lat m = m + 1`, `φ_lat m x U = 1`,
    `r_loc m = 0`; `schwinger n F = ∫ F`, `C_OS = 2¹⁶ π⁴`, `q_OS = 8`; `H = ℂ`, `Ω = 1`,
    `U_poincare g = id`; `wightman n` Lebesgue measure on `(ℝ⁴)ⁿ`; `wightmanState r F = ∫ F`;
    `tubeFn m = 1`; `Δ = 1`; `U_tube x y = id`.

   `trivialCore`: the term.
   `groundedYangMills4DCore_nonempty`: `Nonempty (GroundedYangMills4DCore G L)`.

  What it shows.  The fields of the core are satisfiable together.  Three conventions are tested
  on a theory whose correlation functions are not zero: the bridge from the Schwinger
  functionals to the Wightman distributions through the forward tube, the Wightman inner product
  at every pair `(r, s)` (`triv_state_inner`: `conj (∏ ∫ f_k) · ∏ ∫ g_j` on both sides), and the
  temperedness with constants explicit in the order.

  What it does not show.  The representation of the Poincaré group of this term is the identity:
  the covariance and the spectral fields are not tested against a theory that moves.  The term
  is the trivial theory: it has no variance, no state orthogonal to the vacuum and no connected
  four-point function, and it is no term of `GroundedYangMills4D G L`.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecEuclideanModel4D
import Aperanton.ClaySpecFirstWritten4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Aperanton.ClaySpecTrivialCore4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ClaySpecEuclideanModel4D

noncomputable section

/-! ## Part 1. Lebesgue measure and the Lorentz transformations -/

theorem measurePreserving_lorentz4 (Λ : ProperOrthochronousLorentz4) :
    MeasurePreserving (fun v : Spacetime4 ↦ Matrix.mulVec Λ.mat v) volume volume := by
  have hdet_ne : Λ.mat.det ≠ 0 := by
    rw [Λ.hdet]
    exact one_ne_zero
  have habs : |Λ.mat.det⁻¹| = 1 := by rw [Λ.hdet, inv_one, abs_one]
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
  rw [habs, ENNReal.ofReal_one, one_smul] at hmap
  have hfun : (fun v : Spacetime4 ↦ Matrix.mulVec Λ.mat v) = ⇑(Matrix.toLin' Λ.mat) := by
    funext v
    rw [Matrix.toLin'_apply]
  rw [hfun]
  exact ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, hmap⟩

theorem measurePreserving_lorentzEquivN (n : ℕ) (Λ : ProperOrthochronousLorentz4) :
    MeasurePreserving (lorentzEquivN n Λ) (volume : Measure (SpacetimeN n)) volume :=
  measurePreserving_pi (fun _ : Fin n ↦ (volume : Measure Spacetime4))
    (fun _ : Fin n ↦ (volume : Measure Spacetime4))
    (f := fun _ : Fin n ↦ fun v : Spacetime4 ↦ Matrix.mulVec Λ.mat v)
    (fun _ ↦ measurePreserving_lorentz4 Λ)

/-- Lebesgue measure on `(ℝ^4)^n` is invariant under the Lorentz transformations. -/
theorem lebesgue_lorentz_invariant (n : ℕ) (Λ : ProperOrthochronousLorentz4)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    lebesgueTD n (schwartzLorentzN n Λ F) = lebesgueTD n F := by
  rw [lebesgueTD_apply, lebesgueTD_apply]
  exact MeasurePreserving.integral_comp'
    (f := (lorentzEquivN n Λ).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_lorentzEquivN n Λ) (fun x ↦ F x)

/-! ## Part 2. The Schwinger functionals of the field `1` -/

/-- The Schwinger functional of the field `1`: the integral. -/
def trivS (n : ℕ) : OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ where
  toFun F := ∫ x : SpacetimeN n, F.1 x
  map_add' F G := by
    show ∫ x : SpacetimeN n, (F.1 x + G.1 x) = _
    exact integral_add (F.1.integrable (μ := volume)) (G.1.integrable (μ := volume))
  map_smul' c F := by
    show ∫ x : SpacetimeN n, c * F.1 x = c * ∫ x : SpacetimeN n, F.1 x
    exact integral_const_mul c _

lemma trivS_apply (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    trivS n F = ∫ x : SpacetimeN n, F.1 x := rfl

lemma trivS_zero (F : OffDiagSchwartzSubmodule 0) : trivS 0 F = F.1 0 := by
  rw [trivS_apply, ← lebesgueTD_apply, lebesgue_zero_apply]

lemma trivS_tempered (n : ℕ) (δ R : ℝ) (F : OffDiagSchwartzSubmodule n)
    (hsep : IsOffDiagWithSep n δ R F.1) :
    ‖trivS n F‖ ≤
      (2 ^ 16 * Real.pi ^ 4) ^ n * (Nat.factorial n : ℝ) ^ 2 *
        (1 + δ ^ (-(4 * (n : ℤ) + 3))) *
        (Finset.Iic (8 * (n + 1), 8 * (n + 1))).sup
          (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) F.1 := by
  have h := weight_tempered (fun _ ↦ (1 : ℂ)) rfl (fun _ ↦ by simp) n hsep.1 F.1
  rw [one_mul] at h
  exact h

lemma trivS_shift (n : ℕ) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n) :
    trivS n (offDiagShiftN n a F) = trivS n F :=
  lebesgue_shift_invariant n a F.1

lemma trivS_o4 (n : ℕ) (R : Matrix.orthogonalGroup (Fin 4) ℝ) (F : OffDiagSchwartzSubmodule n) :
    trivS n (offDiagO4N n R F) = trivS n F :=
  lebesgue_o4_invariant n R F.1

lemma trivS_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (F : OffDiagSchwartzSubmodule n) :
    trivS n (offDiagPermN n σ F) = trivS n F :=
  lebesgue_perm_invariant n σ F.1

lemma trivS_rp2 (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    0 ≤ (trivS 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re := by
  rw [trivS_apply, integral_reflPair, mul_comm, Complex.mul_conj]
  exact (Complex.ofReal_re _).symm ▸ Complex.normSq_nonneg _

/-- The lattice origin of the field `1`: every lattice Schwinger distribution is the integral. -/
lemma triv_lattice_origin {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (F : OffDiagSchwartzSubmodule n) :
    latticeSchwinger s β N a (fun (_ : Site4D N) (_ : Link4D N → G) ↦ (1 : ℝ)) n F.1 =
      trivS n F := by
  rw [Aperanton.RungSchwingerLimit.latticeSchwinger_const hs, trivS_apply]
  simp

/-! ## Part 3. The states and the Wightman inner product -/

/-- The integral of a product of one-point functions of compact support. -/
lemma integral_prodOfCpt (m : ℕ) (R : ℝ) (hR : 0 < R) (f : Fin m → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin m, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ∫ x : SpacetimeN m, schwartzProdOfCpt m R f hR hf x = ∏ k : Fin m, ∫ v : Spacetime4, f k v := by
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin m) (E := fun _ ↦ Spacetime4)
    (𝕜 := ℂ) (fun k : Fin m ↦ (f k : Spacetime4 → ℂ))
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact schwartzProdOfCpt_apply m R f hR hf x

lemma integral_schwartzConj4 (f : SchwartzMap Spacetime4 ℂ) :
    ∫ v : Spacetime4, schwartzConj4 f v = (starRingEnd ℂ) (∫ v : Spacetime4, f v) := by
  have h : ∫ v : Spacetime4, schwartzConj4 f v = ∫ v : Spacetime4, (starRingEnd ℂ) (f v) :=
    integral_congr_ae (Filter.Eventually.of_forall fun v ↦ schwartzConj4_apply f v)
  rw [h, integral_conj]

/-- **THE WIGHTMAN INNER PRODUCT OF THE FIELD `1`**, at every pair `(r, s)`. -/
lemma triv_state_inner (r s : ℕ) (R : ℝ) (hR : 0 < R)
    (f : Fin r → SchwartzMap Spacetime4 ℂ) (g : Fin s → SchwartzMap Spacetime4 ℂ)
    (hf : ∀ k : Fin r, ∀ v : Spacetime4, f k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hg : ∀ k : Fin s, ∀ v : Spacetime4, g k v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) :
    ⟪∫ x : SpacetimeN r, schwartzProdOfCpt r R f hR hf x,
      ∫ x : SpacetimeN s, schwartzProdOfCpt s R g hR hg x⟫_ℂ =
      ∫ x : SpacetimeN (r + s),
        schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg) x := by
  rw [integral_prodOfCpt, integral_prodOfCpt, integral_prodOfCpt, RCLike.inner_apply',
    Fin.prod_univ_add]
  have hleft : ∀ i : Fin r, ∫ v : Spacetime4, starRevAppend f g (Fin.castAdd s i) v =
      (starRingEnd ℂ) (∫ v : Spacetime4, f (Fin.rev i) v) := by
    intro i
    have e : starRevAppend f g (Fin.castAdd s i) = schwartzConj4 (f (Fin.rev i)) := by
      unfold starRevAppend
      rw [Fin.append_left]
    rw [e, integral_schwartzConj4]
  have hright : ∀ j : Fin s, ∫ v : Spacetime4, starRevAppend f g (Fin.natAdd r j) v =
      ∫ v : Spacetime4, g j v := by
    intro j
    have e : starRevAppend f g (Fin.natAdd r j) = g j := by
      unfold starRevAppend
      rw [Fin.append_right]
    rw [e]
  simp only [hleft, hright]
  congr 1
  rw [map_prod]
  exact (Equiv.prod_comp Fin.revPerm
    (fun i : Fin r ↦ (starRingEnd ℂ) (∫ v : Spacetime4, f i v))).symm

/-- A test function of the order zero with the value `1`. -/
def one0 : SchwartzMap (SpacetimeN 0) ℂ :=
  schwartzProdOfCpt 0 1 (fun k ↦ Fin.elim0 k) one_pos (fun k ↦ Fin.elim0 k)

lemma one0_apply (x : SpacetimeN 0) : one0 x = 1 := by
  show schwartzProdOfCpt 0 1 (fun k ↦ Fin.elim0 k) one_pos (fun k ↦ Fin.elim0 k) x = 1
  rw [schwartzProdOfCpt_apply]
  exact Fin.prod_univ_zero _

/-- The state map of the field `1`: the integral, a continuous linear functional. -/
def trivState (r : ℕ) : SchwartzMap (SpacetimeN r) ℂ →L[ℂ] ℂ :=
  SchwartzMap.integralCLM ℂ volume

lemma trivState_apply (r : ℕ) (F : SchwartzMap (SpacetimeN r) ℂ) :
    trivState r F = ∫ x : SpacetimeN r, F x := rfl

lemma trivState_dense :
    Dense (Submodule.span ℂ (⋃ r : ℕ, Set.range (trivState r)) : Set ℂ) := by
  have h1 : (1 : ℂ) ∈ Submodule.span ℂ (⋃ r : ℕ, Set.range (trivState r)) := by
    refine Submodule.subset_span (Set.mem_iUnion.mpr ⟨0, ⟨one0, ?_⟩⟩)
    rw [trivState_apply, ← lebesgueTD_apply, lebesgue_zero_apply, one0_apply]
  have htop : Submodule.span ℂ (⋃ r : ℕ, Set.range (trivState r)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h := Submodule.smul_mem _ z h1
    rwa [smul_eq_mul, mul_one] at h
  rw [htop]
  exact dense_univ

/-! ## Part 4. The term -/

section Term

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE TERM OF THE CORE**: the theory of the lattice field that is `1` at every site. -/
def trivialCore (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) :
    GroundedYangMills4DCore G L where
  N_lat := fun m ↦ (m + 1) ^ 2
  hN_pos := fun m ↦ by positivity
  a_lat := fun m ↦ 1 / ((m : ℝ) + 1)
  ha_pos := fun m ↦ by positivity
  ha_tendsto_zero := tendsto_one_div_add_atTop_nhds_zero_nat
  hIR_tendsto_atTop := by
    have h : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    refine h.congr fun m ↦ ?_
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast
    field_simp
  β_lat := fun m ↦ (m : ℝ) + 1
  hβ_pos := fun m ↦ by positivity
  hβ_tendsto_atTop :=
    Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  φ_lat := fun _ _ _ ↦ 1
  hφ_gauge_inv := fun _ _ _ _ ↦ rfl
  hφ_shift_cov := fun _ _ _ _ ↦ rfl
  r_loc := fun _ ↦ 0
  hr_loc_tendsto_zero := by
    simp only [Nat.cast_zero, zero_mul]
    exact tendsto_const_nhds
  hφ_local := fun _ _ _ _ _ ↦ rfl
  hφ_cont := fun _ _ ↦ continuous_const
  schwinger := trivS
  hLattice_origin := fun n F ↦ by
    refine tendsto_const_nhds.congr fun m ↦ ?_
    exact (triv_lattice_origin L.carrier.wilsonPlaq L.carrier.continuous_wilsonPlaq _ _ _ n
      F).symm
  hSchwinger_zero := trivS_zero
  C_OS := 2 ^ 16 * Real.pi ^ 4
  q_OS := 8
  hC_OS_pos := by positivity
  hSchwinger_tempered := trivS_tempered
  hSchwinger_shift := trivS_shift
  hSchwinger_o4 := trivS_o4
  hSchwinger_perm := trivS_perm
  hSchwinger_rp2 := trivS_rp2
  H := ⟨ℂ⟩
  Ω := (1 : ℂ)
  hΩ_norm := norm_one
  U_poincare := fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  hU_one := rfl
  hU_mul := fun _ _ ↦ rfl
  hU_vacuum := fun _ ↦ rfl
  hU_unitary := fun _ _ _ ↦ rfl
  hU_trans_cont := fun _ ↦ continuous_const
  wightman := fun n ↦ lebesgueTD n
  hWightman_zero := lebesgue_zero_apply
  hWightman_shift := fun n a F ↦ lebesgue_shift_invariant n a F
  hWightman_lorentz := fun n Λ F ↦ lebesgue_lorentz_invariant n Λ F
  hWightman_locality := fun n i hi F _ ↦ lebesgue_perm_invariant n _ F
  wightmanState := trivState
  hState_zero := fun F ↦ by
    show trivState 0 F = F 0 • (1 : ℂ)
    rw [trivState_apply, ← lebesgueTD_apply, lebesgue_zero_apply, smul_eq_mul, mul_one]
  hState_dense := trivState_dense
  hState_poincare := fun r a Λ F ↦ by
    show trivState r F = trivState r (schwartzShiftN r a (schwartzLorentzN r Λ⁻¹ F))
    rw [trivState_apply, trivState_apply, ← lebesgueTD_apply, ← lebesgueTD_apply,
      lebesgue_shift_invariant, lebesgue_lorentz_invariant]
  hState_vacuum_inner := fun r F ↦ by
    show ⟪(1 : ℂ), trivState r F⟫_ℂ = lebesgueTD r F
    rw [RCLike.inner_apply', map_one, one_mul, trivState_apply, lebesgueTD_apply]
  hState_inner := fun r s R hR f g hf hg ↦ by
    show ⟪trivState r (schwartzProdOfCpt r R f hR hf),
        trivState s (schwartzProdOfCpt s R g hR hg)⟫_ℂ =
      lebesgueTD (r + s)
        (schwartzProdOfCpt (r + s) R (starRevAppend f g) hR (starRevAppend_bdd hf hg))
    rw [trivState_apply, trivState_apply, lebesgueTD_apply]
    exact triv_state_inner r s R hR f g hf hg
  tubeFn := fun _ _ ↦ 1
  hTube_holo := fun _ _ _ _ _ ↦ differentiableAt_const _
  hTube_schwinger_bridge := fun m F _ ↦ by
    show trivS (m + 1) F = ∫ x : SpacetimeN (m + 1), F.1 x * 1
    simp only [mul_one]
    rfl
  hTube_wightman_boundary := fun m η _ F ↦ by
    show Tendsto (fun ε : ℝ ↦ ∫ x : SpacetimeN (m + 1), F x * 1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lebesgueTD (m + 1) F))
    simp only [mul_one]
    exact tendsto_const_nhds
  Δ := 1
  hΔ_pos := one_pos
  hFourier_spec_all := fun φ ψ f hf ↦ by
    show ∫ x : Spacetime4, f x * ⟪φ, ψ⟫_ℂ = 0
    have h0 := hf 0 (Or.inl rfl)
    have hint : ∫ x : Spacetime4, f x = 0 := by
      have e : minkowskiFourier f 0 = ∫ x : Spacetime4, f x := by
        unfold minkowskiFourier
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp [minkowskiInner4]
      rw [← e]
      exact h0
    rw [integral_mul_const, hint, zero_mul]
  hFourier_spec_perp := fun φ ψ f hperp _ ↦ by
    show ∫ x : Spacetime4, f x * ⟪φ, ψ⟫_ℂ = 0
    have hψ : ψ = 0 := by
      have h : ⟪(1 : ℂ), ψ⟫_ℂ = 0 := hperp
      rwa [RCLike.inner_apply', map_one, one_mul] at h
    rw [hψ, inner_zero_right]
    simp
  U_tube := fun _ _ ↦ ContinuousLinearMap.id ℂ ℂ
  hTube_real := fun _ ↦ rfl
  hTube_semigroup := fun _ _ _ _ _ _ ↦ rfl
  hTube_lorentz := fun _ _ _ _ ↦ rfl
  hTube_massGap := fun ψ x y hperp _ ↦ by
    have hψ : ψ = 0 := by
      have h : ⟪(1 : ℂ), ψ⟫_ℂ = 0 := hperp
      rwa [RCLike.inner_apply', map_one, one_mul] at h
    show ‖ψ‖ ≤ Real.exp (-1 * properTime4D y) * ‖ψ‖
    rw [hψ, norm_zero, mul_zero]

/-- **THE CORE OF THE SPECIFICATION HAS A TERM, FOR EVERY GROUP.** -/
theorem groundedYangMills4DCore_nonempty
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) :
    Nonempty (GroundedYangMills4DCore G L) :=
  ⟨trivialCore L⟩

end Term

/-! ## Part 5. Each of the three fields of the extension excludes the term -/

lemma trivS_subProd (T : SeparatedTestQuadruple4D) {m : ℕ} (ι : Fin m ↪ Fin 4) :
    trivS m (T.subProd ι) = ∏ k : Fin m, ∫ v : Spacetime4, T.f (ι k) v := by
  rw [trivS_apply]
  exact integral_prodOfCpt m T.R T.hR (fun k ↦ T.f (ι k)) (fun k v hv ↦ T.hf_bdd (ι k) v hv)

/-- The Schwinger functionals of the field `1` factorize: Wick's formula with the mean `∫ f` and
the covariance `0`. -/
theorem trivS_wick :
    SatisfiesWickFactorization trivS (fun f ↦ ∫ v : Spacetime4, f v) (fun _ _ ↦ 0) := by
  intro T
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [trivS_subProd] <;>
    simp only [Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_three, Fin.prod_univ_four,
      add_zero, mul_zero, zero_mul] <;>
    rfl

/-- The field `1` has no connected four-point function. -/
theorem trivS_ursell_eq_zero (T : SeparatedTestQuadruple4D) : ursellCumulant4 trivS T = 0 :=
  ursellCumulant4_eq_zero_of_wick trivS_wick T

/-- The field `1` has no variance: the statement of `hPos_variance` is false of it. -/
theorem trivS_no_variance :
    ¬ ∃ (R t₀ : ℝ) (hR : 0 < R) (ht₀ : 0 < t₀)
      (f : SchwartzMap Spacetime4 ℂ)
      (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
      (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0),
      0 < (trivS 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re -
        ‖trivS 1 ⟨schwartzProdOfCpt 1 R (fun _ ↦ f) hR (fun _ ↦ hf_bdd),
          ⟨1, R, schwartzProdOfCpt_isOffDiagWithSep 1 (fun _ ↦ f) one_pos hR (fun _ ↦ hf_bdd)
            (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)⟩⟩‖ ^ 2 := by
  rintro ⟨R, t₀, hR, ht₀, f, hf_bdd, hf_pos, hpos⟩
  rw [trivS_apply, trivS_apply, integral_reflPair] at hpos
  simp only [integral_prodOne] at hpos
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm] at hpos
  simp at hpos

/-- The Hilbert space `ℂ` has no state orthogonal to the vacuum `1`. -/
theorem triv_no_excited : ¬ ∃ ψ : ℂ, ⟪(1 : ℂ), ψ⟫_ℂ = 0 ∧ ψ ≠ 0 := by
  rintro ⟨ψ, h, hne⟩
  rw [RCLike.inner_apply', map_one, one_mul] at h
  exact hne h

/-- **THE TERM OF THE CORE IS NO TERM OF THE FULL STRUCTURE.** -/
theorem trivialCore_not_grounded
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G) :
    ¬ ∃ Q : GroundedYangMills4D G L, Q.toGroundedYangMills4DCore = trivialCore L := by
  rintro ⟨Q, hQ⟩
  obtain ⟨T, hne⟩ := Q.hUrsell4_ne_zero
  rw [hQ] at hne
  exact hne (trivS_ursell_eq_zero T)

/-! ## Part 6. The first-written fields are false of the term -/

/-- The temperedness field as first written is false of the field `1`, whatever the
constants: the term would have refuted it. -/
theorem trivS_not_firstWrittenTempered (C : ℝ) (hC : 0 < C) (q : ℕ) :
    ¬ Aperanton.ClaySpecFirstWritten4D.FirstWrittenTempered trivS C q := by
  intro hT
  obtain ⟨F, hF⟩ := exists_positive_integral_offDiagTest 1
  have h0 := Aperanton.ClaySpecFirstWritten4D.firstWritten_schwinger_eq_zero hC trivS_zero hT
    trivS_shift (by norm_num : 0 < 1) F
  rw [trivS_apply] at h0
  rw [h0] at hF
  simp at hF

/-- The two-point identity as first written is false of the states and of the two-point
distribution of the field `1`: the term would have refuted it. -/
theorem triv_not_firstWrittenTwoPoint :
    ¬ Aperanton.ClaySpecFirstWritten4D.FirstWrittenTwoPoint (H := ℂ)
      (trivState 1).toLinearMap (trivState 2).toLinearMap := by
  intro h2
  have h := Aperanton.ClaySpecFirstWritten4D.firstWritten_twoPoint_state_eq_zero h2 3
    (by norm_num) witnessF witnessF_bdd
  have e : (trivState 1).toLinearMap
      (schwartzProdOfCpt 1 3 (fun _ ↦ witnessF) (by norm_num) (fun _ ↦ witnessF_bdd)) =
      ∫ v : Spacetime4, witnessF v := by
    show trivState 1 (schwartzProdOfCpt 1 3 (fun _ ↦ witnessF) (by norm_num)
      (fun _ ↦ witnessF_bdd)) = _
    rw [trivState_apply, integral_prodOne]
  rw [e] at h
  exact witnessF_integral_ne_zero h

end

end Aperanton.ClaySpecTrivialCore4D

#print axioms Aperanton.ClaySpecTrivialCore4D.lebesgue_lorentz_invariant
#print axioms Aperanton.ClaySpecTrivialCore4D.triv_state_inner
#print axioms Aperanton.ClaySpecTrivialCore4D.trivialCore
#print axioms Aperanton.ClaySpecTrivialCore4D.groundedYangMills4DCore_nonempty
#print axioms Aperanton.ClaySpecTrivialCore4D.trivS_ursell_eq_zero
#print axioms Aperanton.ClaySpecTrivialCore4D.trivS_no_variance
#print axioms Aperanton.ClaySpecTrivialCore4D.triv_no_excited
#print axioms Aperanton.ClaySpecTrivialCore4D.trivialCore_not_grounded
#print axioms Aperanton.ClaySpecTrivialCore4D.trivS_not_firstWrittenTempered
#print axioms Aperanton.ClaySpecTrivialCore4D.triv_not_firstWrittenTwoPoint
