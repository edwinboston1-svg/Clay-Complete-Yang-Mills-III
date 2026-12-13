/-
  Aperanton/OffDiagExcited4D.lean -- GIVEN THE ONE BOUND, A LIMIT OF THE LATTICE HAS A HILBERT SPACE
  LARGER THAN THE LINE OF THE VACUUM.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 30
  (staked before this module, commit 992d990291); predictions E1 to E4.

  E1.  `onePoint`: the one-point generator of a real test function at positive times.
       `pair_onePoint_self`: its reflected product with itself is `reflPairOffDiag f`.
       `pair_vac_onePoint`, `pair_onePoint_vac`: with the vacuum it is the one-point function of `f`,
       of its reflection.  `offDiag_excited_of_variance`: a vanishing one-point function and a
       positive reflected two-point function at `f` give a vector of the Hilbert space of the datum
       that is orthogonal to the vacuum and is not zero.
  E2.  `exists_subseq_offDiag_excited`: for a limit of the lattice.
  E3.  `exists_subseq_selfNorm_excited`: for the self-normalised fields, whose laws, vanishing mean
       and reflected two-point function `1` are derived here from the laws of the fields.
  E4.  `carrier_exists_limit_with_excited`: for the plaquette cell field of every carrier on the
       schedule of Theorem S.  The one hypothesis is `hoff`.

  It composes `exists_subseq_offDiag_osHyp` (section 29), lane ΣΥΜΠΑΓΕΙΑ's compactness and positivity
  theorems through it, `latVar_selfNorm`, `latticeSchwinger_one_eq` and `carrier_schedule_all_rungs`.

  WHAT THIS IS NOT.  `hoff` is not proved for any schedule.  The Hilbert space is the Euclidean one of
  section 29: there is no Poincaré group here.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagOSDatum4D
import Aperanton.OneStepScheduleAll4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagOSDatum

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D

noncomputable section

/-- A point of the ball of radius `R` has time at most `R`. -/
lemma time_le_of_bdd {v : Spacetime4} {R : ℝ} (hR : 0 < R) (h : euclidNormSq4 v ≤ R ^ 2) :
    v 0 ≤ R := by
  rw [euclidNormSq4_eq] at h
  by_contra hgt
  rw [not_le] at hgt
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
    mul_pos (sub_pos.mpr hgt) (add_pos (lt_trans hR hgt) hR)]

section OnePoint

variable (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
  (hf_im : ∀ v : Spacetime4, (f v).im = 0)
  (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
  (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)

/-! ## E1. The one-point generator -/

/-- **THE ONE-POINT GENERATOR** of a real test function that is supported in a ball and at times
`≥ t₀ > 0`. -/
@[reducible] def onePoint : PChain :=
  ⟨1, fun _ ↦ f, fun _ ↦ t₀, fun _ ↦ max t₀ R, R, hR, fun _ v ↦ hf_im v,
    fun _ v hv ↦ hf_bdd v hv,
    fun _ v hv ↦ ⟨hf_pos v hv, (time_le_of_bdd hR (hf_bdd v hv)).trans (le_max_right t₀ R)⟩,
    fun _ ↦ ht₀, fun _ ↦ le_max_left t₀ R,
    fun i j hij ↦ absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl j)⟩

local notation "𝒫" => onePoint R hR t₀ ht₀ f hf_im hf_bdd hf_pos

/-- **THE REFLECTED PRODUCT OF THE ONE-POINT GENERATOR WITH ITSELF IS THE REFLECTED PAIR OF THE
SPECIFICATION**: the function is real, so the conjugate of the reflected pair does nothing. -/
theorem pair_onePoint_self :
    timeOrderedOSPairOffDiag (𝒫).toChain (𝒫).toChain =
      reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos := by
  apply Subtype.ext
  ext x
  refine (timeOrderedOSPairOffDiag_apply (𝒫).toChain (𝒫).toChain x).trans ?_
  refine Eq.trans ?_ (reflPair_apply R hR t₀ ht₀ f hf_bdd hf_pos x).symm
  refine (Fin.prod_univ_add _).trans ?_
  refine (congrArg₂ (· * ·) (Fin.prod_univ_one _) (Fin.prod_univ_one _)).trans ?_
  refine (congrArg₂ (· * ·)
    (DFunLike.congr_fun (osPairFactors_left (𝒫).toChain (𝒫).toChain (0 : Fin 1)) _)
    (DFunLike.congr_fun (osPairFactors_right (𝒫).toChain (𝒫).toChain (0 : Fin 1)) _)).trans ?_
  show f (timeReflEquiv4 (x 0)) * f (x 1) =
    (starRingEnd ℂ) (f (timeReflEquiv4 (x 0))) * f (x 1)
  rw [Complex.conj_eq_iff_im.mpr (hf_im _)]

/-- The reflected product of the vacuum with the one-point generator is the one-point function. -/
theorem pair_vac_onePoint :
    timeOrderedOSPairOffDiag vac.toChain (𝒫).toChain = oneOffDiag R hR f hf_bdd := by
  apply Subtype.ext
  ext x
  refine (timeOrderedOSPairOffDiag_apply vac.toChain (𝒫).toChain x).trans ?_
  refine (Fin.prod_univ_add _).trans ?_
  refine (congrArg₂ (· * ·) (Fin.prod_univ_zero _) (Fin.prod_univ_one _)).trans ?_
  refine (one_mul _).trans ?_
  refine (DFunLike.congr_fun (osPairFactors_right vac.toChain (𝒫).toChain (0 : Fin 1)) _).trans ?_
  exact (Fin.prod_univ_one (fun k : Fin 1 ↦ f (x k))).symm

/-- The reflected product of the one-point generator with the vacuum is the one-point function of
the reflected function. -/
theorem pair_onePoint_vac :
    timeOrderedOSPairOffDiag (𝒫).toChain vac.toChain =
      oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd) := by
  apply Subtype.ext
  ext x
  refine (timeOrderedOSPairOffDiag_apply (𝒫).toChain vac.toChain x).trans ?_
  refine (Fin.prod_univ_add _).trans ?_
  refine (congrArg₂ (· * ·) (Fin.prod_univ_one _) (Fin.prod_univ_zero _)).trans ?_
  refine (mul_one _).trans ?_
  refine (DFunLike.congr_fun (osPairFactors_left (𝒫).toChain vac.toChain (0 : Fin 1)) _).trans ?_
  exact (Fin.prod_univ_one (fun k : Fin 1 ↦ reflFn f (x k))).symm

theorem pairVal_onePoint_self (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) :
    pairVal S (𝒫) (𝒫) = S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos) :=
  congrArg (S 2) (pair_onePoint_self R hR t₀ ht₀ f hf_im hf_bdd hf_pos)

theorem pairVal_vac_onePoint (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) :
    pairVal S vac (𝒫) = S 1 (oneOffDiag R hR f hf_bdd) :=
  congrArg (S 1) (pair_vac_onePoint R hR t₀ ht₀ f hf_im hf_bdd hf_pos)

theorem pairVal_onePoint_vac (S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ) :
    pairVal S (𝒫) vac = S 1 (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)) :=
  congrArg (S 1) (pair_onePoint_vac R hR t₀ ht₀ f hf_im hf_bdd hf_pos)

include hf_im in
/-- **E1: A VANISHING ONE-POINT FUNCTION AND A POSITIVE REFLECTED TWO-POINT FUNCTION GIVE A VECTOR
OUTSIDE THE LINE OF THE VACUUM.** -/
theorem offDiag_excited_of_variance {S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ}
    (hS : OffDiagOSHyp S)
    (h1 : S 1 (oneOffDiag R hR f hf_bdd) = 0)
    (h1' : S 1 (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)) = 0)
    (hv : 0 < (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re) :
    ∃ ψ : OSHilbert (osDataOfOffDiag hS),
      inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  rw [offDiag_exists_excited_iff]
  refine ⟨Finsupp.single (𝒫) 1, ?_⟩
  have hk0 : kern S vac (𝒫) = 0 := by
    unfold kern
    rw [pairVal_vac_onePoint, pairVal_onePoint_vac, h1, h1']
    simp
  have hkk : kern S (𝒫) (𝒫) = (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re := by
    unfold kern
    rw [pairVal_onePoint_self]
    ring
  rw [form_single, form_single, hk0, hkk]
  simpa using hv

/-! ## E2 and E3. For a limit of the lattice -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

include hf_im in
/-- **E2: FOR A LIMIT OF THE LATTICE.**  Under the hypotheses of the compactness theorem of lane
ΣΥΜΠΑΓΕΙΑ, if at every rung the one-point functions of the lattice at `f` and at its reflection
vanish and the real part of the two-point function at the reflected pair of `f` is at least
`c > 0`, there are a subsequence and a limit with the four properties whose Hilbert space has a
vector outside the line of the vacuum. -/
theorem exists_subseq_offDiag_excited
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
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoff : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ,
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3))))
    (hone : ∀ m : ℕ, latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 1
      (oneOffDiag R hR f hf_bdd).1 = 0)
    (hone' : ∀ m : ℕ, latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 1
      (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)).1 = 0)
    (c : ℝ) (hc : 0 < c)
    (htwo : ∀ m : ℕ, c ≤ (latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) 2
      (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1).re) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
            (a_lat (ν k)) (φ_lat (ν k)) n F.1) atTop (𝓝 (S n F))) ∧
        ∃ hS : OffDiagOSHyp S, ∃ ψ : OSHilbert (osDataOfOffDiag hS),
          inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  obtain ⟨ν, hν, S, hconv, hS⟩ :=
    exists_subseq_offDiag_osHyp N_lat hN_even a_lat ha_pos ha_zero hIR β_lat hs hs_conj hs_inv
      φ_lat r_loc hr hloc hcont hcov hcell C₀ hC₀ hoff
  have h1 : S 1 (oneOffDiag R hR f hf_bdd) = 0 :=
    tendsto_nhds_unique (hconv 1 (oneOffDiag R hR f hf_bdd))
      (tendsto_const_nhds.congr fun k ↦ (hone (ν k)).symm)
  have h1' : S 1 (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)) = 0 :=
    tendsto_nhds_unique (hconv 1 (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)))
      (tendsto_const_nhds.congr fun k ↦ (hone' (ν k)).symm)
  have hv : c ≤ (S 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos)).re :=
    ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp
      (hconv 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos))) (fun k ↦ htwo (ν k))
  exact ⟨ν, hν, S, hconv, hS,
    offDiag_excited_of_variance R hR t₀ ht₀ f hf_im hf_bdd hf_pos hS h1 h1' (lt_of_lt_of_le hc hv)⟩

include hf_im in
/-- **E3: THE SELF-NORMALISED FIELDS.**  For fields with the four laws and a positive lattice
variance functional at `f` at every rung, the self-normalised fields have the four laws, a
vanishing one-point function and the reflected two-point function `1`: the bound `hoff` for them
gives a limit of the lattice whose Hilbert space has a vector outside the line of the vacuum. -/
theorem exists_subseq_selfNorm_excited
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
    (hV : ∀ m : ℕ, 0 < latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hoff : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ,
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos)
          n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
            (a_lat (ν k))
            (selfNorm s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k))
              R hR t₀ ht₀ f hf_bdd hf_pos) n F.1) atTop (𝓝 (S n F))) ∧
        ∃ hS : OffDiagOSHyp S, ∃ ψ : OSHilbert (osDataOfOffDiag hS),
          inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0 := by
  have hone : ∀ m : ℕ, latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos) 1
      (oneOffDiag R hR f hf_bdd).1 = 0 := fun m ↦
    latticeSchwinger_one_selfNorm hs (β_lat m) (a_lat m) (hcont m) (hcov m) R hR t₀ ht₀ f hf_bdd
      hf_pos
  refine exists_subseq_offDiag_excited R hR t₀ ht₀ f hf_im hf_bdd hf_pos N_lat hN_even a_lat ha_pos
    ha_zero hIR β_lat hs hs_conj hs_inv
    (fun m ↦ selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd
      hf_pos) r_loc hr ?_ ?_ ?_ ?_ C₀ hC₀ hoff hone ?_ 1 one_pos ?_
  · intro m x U V h
    show selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos x U =
      selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos x V
    unfold selfNorm aff
    rw [hloc m x U V h]
  · intro m x
    exact cont_aff _ _ (hcont m) x
  · intro m x v U
    exact cov_aff _ _ (hcov m) x v U
  · intro m x U
    exact readsCell_aff _ _ (hcell m) x U
  · intro m
    show latticeSchwinger s (β_lat m) (cube4 (N_lat m)) (a_lat m)
      (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos) 1
      (oneOffDiag R hR (reflFn f) (reflFn_bdd hf_bdd)).1 = 0
    unfold selfNorm
    rw [latticeSchwinger_one_eq (β_lat m) (a_lat m) (cov_aff _ _ (hcov m)) R hR (reflFn f)
      (reflFn_bdd hf_bdd), fieldMean_aff hs (β_lat m) _ _ (hcont m), sub_self, mul_zero,
      Complex.ofReal_zero, mul_zero]
  · intro m
    have h := latVar_selfNorm hs (β_lat m) (a_lat m) (hcont m) (hcov m) R hR t₀ ht₀ f hf_bdd
      hf_pos (hV m)
    unfold latVar at h
    have h0 : ‖(0 : ℂ)‖ ^ 2 = 0 := by simp
    rw [hone m, h0, sub_zero] at h
    exact le_of_eq h.symm

end Lattice

end OnePoint

/-! ## E4. The plaquette cell field of every carrier -/

section Carrier

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **E4: FOR THE PLAQUETTE CELL FIELD OF EVERY CARRIER, ON THE SCHEDULE OF THEOREM S, THE ONE
HYPOTHESIS IS `hoff`.**  For a real symbol under the conditions of that theorem and every sequence
`B` there is a schedule of couplings at least `B` such that the bound `hoff` along it, for the
self-normalised plaquette cell field, gives a subsequence and a limit of the lattice with the four
properties and a Hilbert space larger than the line of the vacuum. -/
theorem carrier_exists_limit_with_excited {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) (him : ∀ v : Spacetime4, (x.1 v).im = 0)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) (B : ℕ → ℝ)
    (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, B m ≤ β_lat m) ∧
      ((∀ (k : ℕ) {δ : ℝ}, 0 < δ →
        ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D k δ,
          |siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (selfNorm C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
              (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos) k y| ≤
            C₀ ^ k * (Nat.factorial k : ℝ) ^ 2 * (1 + δ ^ (-(4 * (k : ℤ) + 3)))) →
        ∃ ν : ℕ → ℕ, StrictMono ν ∧
          ∃ S : ∀ r : ℕ, OffDiagSchwartzSubmodule r →ₗ[ℂ] ℂ,
            (∀ (r : ℕ) (F : OffDiagSchwartzSubmodule r),
              Tendsto (fun j : ℕ ↦ latticeSchwinger C.wilsonPlaq (β_lat (ν j))
                (cube4 (N_lat (ν j))) (a_lat (ν j))
                (selfNorm C.wilsonPlaq (β_lat (ν j)) (cube4 (N_lat (ν j))) (a_lat (ν j))
                  (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos) r F.1) atTop
                (𝓝 (S r F))) ∧
            ∃ hS : OffDiagOSHyp S, ∃ ψ : OSHilbert (osDataOfOffDiag hS),
              inner ℝ (osVacuum (osDataOfOffDiag hS)) ψ = 0 ∧ ψ ≠ 0) := by
  obtain ⟨β_lat, hB, hV⟩ := Aperanton.OneStep4D.carrier_schedule_all_rungs C N_lat n hN0 hn a_lat
    ha x hR ht₀ hbdd hpos hre htight h2 hroom B
  refine ⟨β_lat, hB, fun hoff ↦ ?_⟩
  have hr : Tendsto (fun m : ℕ ↦ (((fun _ : ℕ ↦ (1 : ℕ)) m : ℕ) : ℝ) * a_lat m) atTop (𝓝 0) := by
    simpa using ha_zero
  exact exists_subseq_selfNorm_excited R hR t₀ ht₀ x.1 him hbdd hpos N_lat
    (fun m ↦ ⟨n m, by rw [hN0 m]; ring⟩) a_lat ha ha_zero hIR β_lat
    C.continuous_wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv
    (fun _ ↦ plaqCellField C.wilsonPlaq) (fun _ ↦ 1) hr
    (fun m y U V h ↦ plaqCellField_local C.wilsonPlaq y U V h)
    (fun m y ↦ continuous_plaqCellField C.continuous_wilsonPlaq y)
    (fun m y v U ↦ plaqCellField_shift C.wilsonPlaq y v U)
    (fun m y U ↦ plaqCellField_cellRefl0 C.wilsonPlaq C.wilsonPlaq_conj C.wilsonPlaq_inv y U)
    hV C₀ hC₀ hoff

end Carrier

end

end Aperanton.OffDiagOSDatum

#print axioms Aperanton.OffDiagOSDatum.pair_onePoint_self
#print axioms Aperanton.OffDiagOSDatum.pair_vac_onePoint
#print axioms Aperanton.OffDiagOSDatum.pair_onePoint_vac
#print axioms Aperanton.OffDiagOSDatum.offDiag_excited_of_variance
#print axioms Aperanton.OffDiagOSDatum.exists_subseq_offDiag_excited
#print axioms Aperanton.OffDiagOSDatum.exists_subseq_selfNorm_excited
#print axioms Aperanton.OffDiagOSDatum.carrier_exists_limit_with_excited
