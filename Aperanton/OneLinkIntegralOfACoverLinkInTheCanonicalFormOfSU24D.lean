/-
  Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D
  The one-link integral of the star of one link of the lattice, as a function of the value of
  a second link of one of its plaquettes, in the canonical form: the one-link integral of the
  tilt `t • ρ g + t • K₂ᴴ`. Its change under a move of a third link: two matrices of norm at
  most `5 t` whose difference has norm at most
  `t · d(Ω y, h₁) · (5 · triPlaq a x y + medPlaq a x y)`.
-/
import Aperanton.CrossoverColdWindowKantorovichEngine4D

set_option linter.style.header false

/-!
# The one-link integral of a cover link, in the canonical form

## What it binds
Root 482's `pr`, `qn`, `qip`, `exists_polar`, `stapleEnergy`; root 468's `QShape`; root 1293's
`su2ChordDist`; root 497's `restEnergy`, `triPlaq`, `medPlaq`; the plaquette holonomy
`plaquetteHolonomy4D` of the lattice gauge model.

## The statement it supplies
`factor_pair` is the input of `leaf_data` in
`Aperanton.KantorovichInterdependenceOfTheDecimatedWeightOfSU2FromTheOneLinkStatement4D`:
each leaf of the star of a kept link is one cover link, and its one-link integral reads the
kept link through one trace.

## What it proves
* `abs_pr_le`, `sqrt_qn_le_of_pr_le`, `pr_sub_le_dist`: for a matrix `M` of the shape,
  `|pr M g| ≤ 2 √qn M`; a bound `c` of `pr D` on the group bounds `2 √qn D`; `pr K` is
  Lipschitz for the chordal distance with the constant `2 √qn K`.
* `trace_conjTranspose_mul_re`, `qn_rho_add_eq`, `pr_conjTranspose_sub`: for matrices of the
  shape `Re tr (Bᴴ A) = 2 qip A B`; `qn (ρ v + B) = 1 + qn B + pr Bᴴ v`; with
  `D = ρ v' - ρ v`, `pr Dᴴ v' - pr Dᴴ v = 2 qn D`.
* `integral_exp_pr_congr`: the one-link integral of `exp (pr M)` reads `qn M` alone.
* `chordDist_eq_zero_of_agree`, `staple_isometry`: the staple member of a link `a` in a
  plaquette moves by at most the chordal distance when a second link of the plaquette moves.
* `card_rest_le_medPlaq`, `rest_matrix_diff`, `staple_p0_diff`: the rest matrix of `a` outside
  a plaquette `p₀` moves by at most `d(Ω y, h₁)` times the number of plaquettes through `a`
  and `y` other than `p₀`, which is at most `medPlaq a x y`; the staple member in `p₀` moves
  by at most `d(Ω y, h₁)` times the number of times `y` bounds `p₀`.
* `factor_form`: for a link `a` and a link `x` of one plaquette `p₀`, the one-link integral of
  the star of `a` as a function of the value `g` of `x` is the one-link integral of the tilt
  `t • ρ g + t • K₂ᴴ`, `K₂` the partner of the conjugate transpose of the rest matrix.
* `factor_pair`: the same for a configuration and for the configuration with a third link `y`
  moved to `h₁`, with two matrices of norm at most `5 t` whose difference has norm at most
  `t · d(Ω y, h₁) · (5 · triPlaq a x y + medPlaq a x y)`.

## From which hypotheses
A box with every side at least three (`factor_form`, `factor_pair`) or at least two; distinct
links as named; `t ≥ 0` in `factor_pair`.

## The domain of the theorems
SU(2) with its fundamental character on the periodic four-dimensional lattice of sides `N`.
-/

set_option autoImplicit false

namespace Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D

open MeasureTheory
open scoped Matrix
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Klitys
open Aperanton.LinkForceSchwingerDyson4D Aperanton.LatticeStressSliceAndWard4D
open Aperanton.KantorovichDobrushinAndS3Hessian4D
open Aperanton.OneLinkDobrushinColdWindow4D Aperanton.PerfectCoverDecimation4D
open Aperanton.Su2SharpEquipartition4D (QShape qShape_sum)
open Aperanton.Su2OneLinkSharpRow4D
open Aperanton.CrossoverColdWindowKantorovichEngine4D

local notation "χ" => charPlaq SU2Group su2FundRep

/-! ## Pairings and norms -/

lemma abs_pr_le {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) (g : SU2Group) :
    |pr M g| ≤ 2 * Real.sqrt (qn M) := by
  obtain ⟨r, u, hr0, hr2, hMu⟩ := exists_polar hM
  have hs : Real.sqrt (qn M) = r := by rw [← hr2, Real.sqrt_sq hr0]
  rw [hs, hMu, pr_smul, pr_rho, abs_mul, abs_of_nonneg hr0]
  have h := su2_abs_charPlaq_le (u * g)
  nlinarith

lemma sqrt_qn_le_of_pr_le {D : Matrix (Fin 2) (Fin 2) ℂ} (hD : QShape D) {c : ℝ}
    (h : ∀ g : SU2Group, pr D g ≤ c) : 2 * Real.sqrt (qn D) ≤ c := by
  obtain ⟨r, u, hr0, hr2, hDu⟩ := exists_polar hD
  have hs : Real.sqrt (qn D) = r := by rw [← hr2, Real.sqrt_sq hr0]
  have h1 := h u⁻¹
  rw [hDu, pr_smul, pr_rho, mul_inv_cancel, chi_one] at h1
  rw [hs]
  linarith

lemma pr_sub_le_dist {K : Matrix (Fin 2) (Fin 2) ℂ} (hK : QShape K) (v' v : SU2Group) :
    |pr K v' - pr K v| ≤ 2 * Real.sqrt (qn K) * su2ChordDist v' v := by
  obtain ⟨r, u, hr0, hr2, hKu⟩ := exists_polar hK
  have hs : Real.sqrt (qn K) = r := by rw [← hr2, Real.sqrt_sq hr0]
  have h1 := charPlaq_su2_lip_su2ChordDist (u * v') (u * v)
  rw [(su2ChordDist_biinvariant_and_inv u v' v).1] at h1
  rw [hs, hKu, pr_smul, pr_rho, pr_smul, pr_rho, ← mul_sub, abs_mul, abs_of_nonneg hr0]
  nlinarith

lemma trace_conjTranspose_mul_re {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : QShape A)
    (hB : QShape B) : (Matrix.trace (Bᴴ * A)).re = 2 * qip A B := by
  have hA1 := hA.1
  have hA2 := hA.2
  have hB1 := hB.1
  have hB2 := hB.2
  rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply, hA1, hA2, hB1, hB2]
  unfold qip
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.neg_im, map_neg, Complex.conj_conj]
  ring

lemma qn_rho_add_eq {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B) (v : SU2Group) :
    qn (su2FundRep.ρ v + B) = 1 + qn B + pr Bᴴ v := by
  rw [qn_add, qn_rho]
  unfold pr
  rw [trace_conjTranspose_mul_re (qShape_rho v) hB]

lemma pr_conjTranspose_sub (v v' : SU2Group) :
    pr (su2FundRep.ρ v' - su2FundRep.ρ v)ᴴ v' - pr (su2FundRep.ρ v' - su2FundRep.ρ v)ᴴ v =
      2 * qn (su2FundRep.ρ v' - su2FundRep.ρ v) := by
  have hD := qShape_sub (qShape_rho v') (qShape_rho v)
  unfold pr
  rw [trace_conjTranspose_mul_re (qShape_rho v') hD, trace_conjTranspose_mul_re (qShape_rho v) hD]
  unfold qip qn
  simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  ring

/-- **The one-link integral reads the norm of the tilt alone.** -/
lemma integral_exp_pr_congr {M M' : Matrix (Fin 2) (Fin 2) ℂ} (hM : QShape M) (hM' : QShape M')
    (hq : qn M = qn M') :
    ∫ g, Real.exp (pr M g) ∂(probHaar SU2Group) = ∫ g, Real.exp (pr M' g) ∂(probHaar SU2Group) := by
  obtain ⟨r, u, hr0, hr2, hMu⟩ := exists_polar hM
  obtain ⟨r', u', hr0', hr2', hMu'⟩ := exists_polar hM'
  have hrr : r = r' := by
    have h1 : r ^ 2 = r' ^ 2 := by rw [hr2, hr2', hq]
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0).symm
      _ = Real.sqrt (r' ^ 2) := by rw [h1]
      _ = r' := Real.sqrt_sq hr0'
  have key : ∀ (c : ℝ) (w : SU2Group),
      ∫ g, Real.exp (pr ((c : ℂ) • su2FundRep.ρ w) g) ∂(probHaar SU2Group) =
        ∫ g, Real.exp (c * χ g) ∂(probHaar SU2Group) := fun c w ↦ by
    have hF : Continuous fun g : SU2Group ↦ Real.exp (c * χ g) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_chi)
    have h := haar_integral_comp (φ := fun g : SU2Group ↦ w * g)
      (continuous_const.mul continuous_id) (probHaar_mul_left SU2Group w) hF
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    change Real.exp (pr ((c : ℂ) • su2FundRep.ρ w) g) = Real.exp (c * χ (w * g))
    rw [pr_smul, pr_rho]
  rw [hMu, hMu', key r u, key r' u', hrr]

lemma chordDist_eq_zero_of_agree {v v' : SU2Group} (h : ∀ g : SU2Group, χ (v' * g) = χ (v * g)) :
    su2ChordDist v' v = 0 := by
  have e : su2FundRep.ρ v' = su2FundRep.ρ v :=
    pr_injective (qShape_rho v') (qShape_rho v) fun g ↦ by rw [pr_rho, pr_rho, h g]
  unfold su2ChordDist
  rw [e, sub_self, qn_zero, Real.sqrt_zero]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## The staple member of a link, as a function of a second link -/

/-- **The staple member is an isometry in a second link.** -/
theorem staple_isometry (hN : ∀ μ : Fin 4, 2 ≤ N μ) {a y : Link4D N} (hay : a ≠ y)
    {q : Plaquette4D N} (hyq : y ∈ plaqBoundary q) (U : Link4D N → SU2Group) (h₁ : SU2Group)
    {v v' : SU2Group}
    (hv : ∀ h : SU2Group, χ (plaquetteHolonomy4D (Function.update U a h) q) = χ (v * h))
    (hv' : ∀ h : SU2Group,
      χ (plaquetteHolonomy4D (Function.update (Function.update U y h₁) a h) q) = χ (v' * h)) :
    su2ChordDist v' v ≤ su2ChordDist (U y) h₁ := by
  have hDq : QShape (su2FundRep.ρ v' - su2FundRep.ρ v) :=
    qShape_sub (qShape_rho v') (qShape_rho v)
  obtain ⟨K2, hK2, hK2q, hbil⟩ := exists_bilin hN hyq hay U (qShape_conjTranspose hDq)
  have e1 := hbil h₁ v' hv'
  have e2 := hbil (U y) v fun h ↦ by
    rw [Function.update_eq_self]
    exact hv h
  have h4 := pr_conjTranspose_sub v v'
  rw [e1, e2] at h4
  have h3 := pr_sub_le_dist hK2 h₁ (U y)
  rw [hK2q, qn_conjTranspose hDq, su2ChordDist_isBoundedPseudometric.2.1 h₁ (U y)] at h3
  have h5 := (abs_le.mp h3).2
  rw [h4] at h5
  have hs0 := Real.sqrt_nonneg (qn (su2FundRep.ρ v' - su2FundRep.ρ v))
  have hsq := Real.sq_sqrt (qn_nonneg (su2FundRep.ρ v' - su2FundRep.ρ v))
  have hd0 := su2ChordDist_isBoundedPseudometric.2.2.2.1 (U y) h₁
  change Real.sqrt (qn (su2FundRep.ρ v' - su2FundRep.ρ v)) ≤ su2ChordDist (U y) h₁
  by_contra hcon
  have hlt := not_le.mp hcon
  nlinarith

lemma card_rest_le_medPlaq {a x y : Link4D N} {p₀ : Plaquette4D N}
    (hap : a ∈ plaqBoundary p₀) (hxp : x ∈ plaqBoundary p₀) :
    (Finset.univ.filter (fun q : Plaquette4D N ↦
      (a ∈ plaqBoundary q ∧ q ≠ p₀) ∧ y ∈ plaqBoundary q)).card ≤ medPlaq a x y := by
  unfold medPlaq
  refine Finset.card_le_card_of_injOn (fun q ↦ (p₀, q)) ?_ ?_
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hq ⊢
    exact ⟨fun e ↦ hq.1.2 e.symm, hap, hq.1.1, hxp, hq.2⟩
  · intro q _ q' _ h
    exact (Prod.mk.inj h).2

/-- **The rest matrix under a move of a second link.** -/
theorem rest_matrix_diff (hN : ∀ μ : Fin 4, 2 ≤ N μ) {a y : Link4D N} (hay : a ≠ y)
    {p₀ : Plaquette4D N} (Ω : Link4D N → SU2Group) (h₁ : SU2Group)
    {B B' : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B) (hB' : QShape B')
    (hBr : ∀ h : SU2Group, restEnergy χ Ω a p₀ h = pr B h)
    (hBr' : ∀ h : SU2Group, restEnergy χ (Function.update Ω y h₁) a p₀ h = pr B' h) :
    Real.sqrt (qn (B' - B)) ≤ su2ChordDist (Ω y) h₁ *
      ((Finset.univ.filter (fun q : Plaquette4D N ↦
        (a ∈ plaqBoundary q ∧ q ≠ p₀) ∧ y ∈ plaqBoundary q)).card : ℝ) := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Plaquette4D N),
      Q = Finset.univ.filter (fun q : Plaquette4D N ↦ a ∈ plaqBoundary q ∧ q ≠ p₀) := ⟨_, rfl⟩
  have hmemQ : ∀ q ∈ Q, a ∈ plaqBoundary q := fun q hq ↦ by
    rw [hQ] at hq
    exact (Finset.mem_filter.mp hq).2.1
  have hex : ∀ q ∈ Q, ∃ v : SU2Group, ∀ h : SU2Group,
      χ (plaquetteHolonomy4D (Function.update Ω a h) q) = χ (v * h) := fun q hq ↦
    exists_staple_member hN chi_conj_all chi_inv_all (hmemQ q hq) Ω
  have hex' : ∀ q ∈ Q, ∃ v : SU2Group, ∀ h : SU2Group,
      χ (plaquetteHolonomy4D (Function.update (Function.update Ω y h₁) a h) q) = χ (v * h) :=
    fun q hq ↦ exists_staple_member hN chi_conj_all chi_inv_all (hmemQ q hq)
      (Function.update Ω y h₁)
  choose! v hv using hex
  choose! v' hv' using hex'
  have hBsum : B = ∑ q ∈ Q, su2FundRep.ρ (v q) := by
    refine pr_injective hB (qShape_sum _ _ fun q _ ↦ qShape_rho (v q)) fun h ↦ ?_
    rw [← hBr h, pr_sum]
    unfold restEnergy
    rw [← hQ]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [hv q hq h, pr_rho]
  have hBsum' : B' = ∑ q ∈ Q, su2FundRep.ρ (v' q) := by
    refine pr_injective hB' (qShape_sum _ _ fun q _ ↦ qShape_rho (v' q)) fun h ↦ ?_
    rw [← hBr' h, pr_sum]
    unfold restEnergy
    rw [← hQ]
    exact Finset.sum_congr rfl fun q hq ↦ by rw [hv' q hq h, pr_rho]
  have hd : ∀ q ∈ Q, Real.sqrt (qn (su2FundRep.ρ (v' q) - su2FundRep.ρ (v q))) ≤
      if y ∈ plaqBoundary q then su2ChordDist (Ω y) h₁ else 0 := fun q hq ↦ by
    split_ifs with hyq
    · exact staple_isometry hN hay hyq Ω h₁ (hv q hq) (hv' q hq)
    · have hagree : ∀ h : SU2Group, χ (v' q * h) = χ (v q * h) := fun h ↦ by
        rw [← hv' q hq h, ← hv q hq h, Function.update_comm hay.symm,
          plaquetteHolonomy4D_update_of_not_mem _ hyq]
      exact le_of_eq (chordDist_eq_zero_of_agree hagree)
  calc Real.sqrt (qn (B' - B))
      = Real.sqrt (qn (∑ q ∈ Q, (su2FundRep.ρ (v' q) - su2FundRep.ρ (v q)))) := by
        rw [hBsum, hBsum', Finset.sum_sub_distrib]
    _ ≤ ∑ q ∈ Q, Real.sqrt (qn (su2FundRep.ρ (v' q) - su2FundRep.ρ (v q))) :=
        sqrt_qn_sum_le _ _
    _ ≤ ∑ q ∈ Q, (if y ∈ plaqBoundary q then su2ChordDist (Ω y) h₁ else 0) :=
        Finset.sum_le_sum hd
    _ = su2ChordDist (Ω y) h₁ * ((Finset.univ.filter (fun q : Plaquette4D N ↦
          (a ∈ plaqBoundary q ∧ q ≠ p₀) ∧ y ∈ plaqBoundary q)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hQ,
          Finset.filter_filter]

/-- The staple member of `a` in the plaquette of `a` and `x`, under a move of a third link. -/
theorem staple_p0_diff (hN : ∀ μ : Fin 4, 2 ≤ N μ) {a x y : Link4D N} (hay : a ≠ y)
    (hxy : x ≠ y) {p₀ : Plaquette4D N} (hap : a ∈ plaqBoundary p₀) (hxp : x ∈ plaqBoundary p₀)
    (Ω : Link4D N → SU2Group) (h₁ g : SU2Group) {v v' : SU2Group}
    (hv : ∀ h : SU2Group,
      χ (plaquetteHolonomy4D (Function.update (Function.update Ω x g) a h) p₀) = χ (v * h))
    (hv' : ∀ h : SU2Group, χ (plaquetteHolonomy4D
      (Function.update (Function.update (Function.update Ω y h₁) x g) a h) p₀) = χ (v' * h)) :
    su2ChordDist v' v ≤ su2ChordDist (Ω y) h₁ * (triPlaq a x y : ℝ) := by
  have hd0 := su2ChordDist_isBoundedPseudometric.2.2.2.1 (Ω y) h₁
  by_cases hyp : y ∈ plaqBoundary p₀
  · have h1 : su2ChordDist v' v ≤ su2ChordDist (Function.update Ω x g y) h₁ :=
      staple_isometry hN hay hyp (Function.update Ω x g) h₁ hv fun h ↦ by
        rw [Function.update_comm hxy]
        exact hv' h
    rw [Function.update_of_ne hxy.symm] at h1
    have htri : (1 : ℝ) ≤ (triPlaq a x y : ℝ) := by
      have hpos : 0 < triPlaq a x y := Finset.card_pos.mpr
        ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap, hxp, hyp⟩⟩
      exact_mod_cast hpos
    nlinarith
  · have hagree : ∀ h : SU2Group, χ (v' * h) = χ (v * h) := fun h ↦ by
      rw [← hv' h, ← hv h, Function.update_comm hxy.symm, Function.update_comm hay.symm,
        plaquetteHolonomy4D_update_of_not_mem _ hyp]
    rw [chordDist_eq_zero_of_agree hagree]
    exact mul_nonneg hd0 (Nat.cast_nonneg _)

/-! ## The factor of a cover link -/

/-- **THE FACTOR IN THE CANONICAL FORM.** -/
theorem factor_form (h3 : ∀ μ : Fin 4, 3 ≤ N μ) {a x : Link4D N} (hax : a ≠ x)
    {p₀ : Plaquette4D N} (hap : a ∈ plaqBoundary p₀) (hxp : x ∈ plaqBoundary p₀)
    (Ω : Link4D N → SU2Group) {t : ℝ}
    {B K2 : Matrix (Fin 2) (Fin 2) ℂ} (hB : QShape B)
    (hBr : ∀ h : SU2Group, restEnergy χ Ω a p₀ h = pr B h)
    (hK2 : QShape K2) (hKq : qn K2 = qn B)
    (hbil : ∀ g v : SU2Group, (∀ h : SU2Group, χ (plaquetteHolonomy4D
        (Function.update (Function.update Ω x g) a h) p₀) = χ (v * h)) → pr Bᴴ v = pr K2 g)
    (g : SU2Group) :
    ∫ h, Real.exp (t * stapleEnergy χ (Function.update Ω x g) a h) ∂(probHaar SU2Group) =
      ∫ h, Real.exp (pr ((t : ℂ) • su2FundRep.ρ g + (t : ℂ) • K2ᴴ) h)
        ∂(probHaar SU2Group) := by
  have hN : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  obtain ⟨v, hv⟩ := exists_staple_member hN chi_conj_all chi_inv_all hap (Function.update Ω x g)
  have hu : ∀ p : Plaquette4D N, a ∈ plaqBoundary p → x ∈ plaqBoundary p → p = p₀ :=
    fun p hp hp' ↦ plaq_unique_of_two_links h3 hax hp hp' hap hxp
  have hE : ∀ h : SU2Group, t * stapleEnergy χ (Function.update Ω x g) a h =
      pr ((t : ℂ) • B + (t : ℂ) • su2FundRep.ρ v) h := fun h ↦ by
    rw [stapleEnergy_eq_rest_add χ (Function.update Ω x g) hap h,
      restEnergy_update_of_unique χ Ω hu hax.symm g h, hBr h, hv h, pr_add, pr_smul, pr_smul,
      pr_rho]
    ring
  simp_rw [hE]
  refine integral_exp_pr_congr (qShape_add (qShape_smul hB t) (qShape_smul (qShape_rho v) t))
    (qShape_add (qShape_smul (qShape_rho g) t) (qShape_smul (qShape_conjTranspose hK2) t)) ?_
  have e1 : (t : ℂ) • B + (t : ℂ) • su2FundRep.ρ v = (t : ℂ) • (su2FundRep.ρ v + B) := by
    rw [smul_add, add_comm]
  have e2 : (t : ℂ) • su2FundRep.ρ g + (t : ℂ) • K2ᴴ = (t : ℂ) • (su2FundRep.ρ g + K2ᴴ) := by
    rw [smul_add]
  rw [e1, e2, qn_smul, qn_smul, qn_rho_add_eq hB, qn_rho_add_eq (qShape_conjTranspose hK2),
    Matrix.conjTranspose_conjTranspose, qn_conjTranspose hK2, hKq, hbil g v hv]

/-- **THE FACTOR BEFORE AND AFTER A MOVE OF A THIRD LINK.** -/
theorem factor_pair (h3 : ∀ μ : Fin 4, 3 ≤ N μ) {a x y : Link4D N} (hax : a ≠ x) (hay : a ≠ y)
    (hxy : x ≠ y) {p₀ : Plaquette4D N} (hap : a ∈ plaqBoundary p₀) (hxp : x ∈ plaqBoundary p₀)
    (Ω : Link4D N → SU2Group) (h₁ : SU2Group) {t : ℝ} (ht : 0 ≤ t) :
    ∃ Nm Nm' : Matrix (Fin 2) (Fin 2) ℂ, QShape Nm ∧ QShape Nm' ∧
      Real.sqrt (qn Nm) ≤ 5 * t ∧ Real.sqrt (qn Nm') ≤ 5 * t ∧
      (∀ g : SU2Group,
        ∫ h, Real.exp (t * stapleEnergy χ (Function.update Ω x g) a h) ∂(probHaar SU2Group) =
          ∫ h, Real.exp (pr ((t : ℂ) • su2FundRep.ρ g + Nm) h) ∂(probHaar SU2Group)) ∧
      (∀ g : SU2Group,
        ∫ h, Real.exp (t * stapleEnergy χ
            (Function.update (Function.update Ω y h₁) x g) a h) ∂(probHaar SU2Group) =
          ∫ h, Real.exp (pr ((t : ℂ) • su2FundRep.ρ g + Nm') h) ∂(probHaar SU2Group)) ∧
      Real.sqrt (qn (Nm' - Nm)) ≤
        t * (su2ChordDist (Ω y) h₁ * (5 * (triPlaq a x y : ℝ) + (medPlaq a x y : ℝ))) := by
  have hN : ∀ μ : Fin 4, 2 ≤ N μ := fun μ ↦ le_trans (by norm_num) (h3 μ)
  obtain ⟨B, hB, hqB, hBr⟩ := exists_rest_matrix hN Ω a hap
  obtain ⟨B', hB', hqB', hBr'⟩ := exists_rest_matrix hN (Function.update Ω y h₁) a hap
  obtain ⟨K2, hK2, hK2q, hbil⟩ := exists_bilin hN hxp hax Ω (qShape_conjTranspose hB)
  obtain ⟨K3, hK3, hK3q, hbil'⟩ :=
    exists_bilin hN hxp hax (Function.update Ω y h₁) (qShape_conjTranspose hB')
  have hs5 : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, qn M ≤ 25 → Real.sqrt (qn M) ≤ 5 := fun hM ↦ by
    have h := Real.sqrt_le_sqrt hM
    rwa [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hnorm : ∀ {K M : Matrix (Fin 2) (Fin 2) ℂ}, QShape K → QShape M → qn K = qn Mᴴ →
      qn M ≤ 25 → Real.sqrt (qn ((t : ℂ) • Kᴴ)) ≤ 5 * t := fun hK hM hq hM25 ↦ by
    rw [qn_smul, qn_conjTranspose hK, hq, qn_conjTranspose hM, Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq ht]
    have h := hs5 hM25
    nlinarith
  refine ⟨(t : ℂ) • K2ᴴ, (t : ℂ) • K3ᴴ, qShape_smul (qShape_conjTranspose hK2) t,
    qShape_smul (qShape_conjTranspose hK3) t, hnorm hK2 hB hK2q hqB, hnorm hK3 hB' hK3q hqB',
    fun g ↦ factor_form h3 hax hap hxp Ω hB hBr hK2
      (by rw [hK2q, qn_conjTranspose hB]) hbil g,
    fun g ↦ factor_form h3 hax hap hxp (Function.update Ω y h₁) hB' hBr' hK3
      (by rw [hK3q, qn_conjTranspose hB']) hbil' g, ?_⟩
  have hδ0 := su2ChordDist_isBoundedPseudometric.2.2.2.1 (Ω y) h₁
  have hBB := rest_matrix_diff hN hay Ω h₁ hB hB' hBr hBr'
  have hmed : ((Finset.univ.filter (fun q : Plaquette4D N ↦
      (a ∈ plaqBoundary q ∧ q ≠ p₀) ∧ y ∈ plaqBoundary q)).card : ℝ) ≤ (medPlaq a x y : ℝ) := by
    exact_mod_cast card_rest_le_medPlaq (y := y) hap hxp
  have hBB' : Real.sqrt (qn (B' - B)) ≤ su2ChordDist (Ω y) h₁ * (medPlaq a x y : ℝ) :=
    le_trans hBB (mul_le_mul_of_nonneg_left hmed hδ0)
  have hB5 := hs5 hqB
  have hpt : ∀ g : SU2Group, pr (K3 - K2) g ≤
      2 * (su2ChordDist (Ω y) h₁ * (5 * (triPlaq a x y : ℝ) + (medPlaq a x y : ℝ))) :=
    fun g ↦ by
    obtain ⟨v, hv⟩ :=
      exists_staple_member hN chi_conj_all chi_inv_all hap (Function.update Ω x g)
    obtain ⟨v', hv'⟩ := exists_staple_member hN chi_conj_all chi_inv_all hap
      (Function.update (Function.update Ω y h₁) x g)
    have e1 := hbil g v hv
    have e2 := hbil' g v' hv'
    have hd := staple_p0_diff hN hay hxy hap hxp Ω h₁ g hv hv'
    have hA := abs_pr_le (qShape_sub (qShape_conjTranspose hB') (qShape_conjTranspose hB)) v'
    have hC := pr_sub_le_dist (qShape_conjTranspose hB) v' v
    have hqdiff : qn (B'ᴴ - Bᴴ) = qn (B' - B) := by
      rw [← Matrix.conjTranspose_sub, qn_conjTranspose (qShape_sub hB' hB)]
    rw [hqdiff] at hA
    rw [qn_conjTranspose hB] at hC
    have hsplit : pr (K3 - K2) g = pr (B'ᴴ - Bᴴ) v' + (pr Bᴴ v' - pr Bᴴ v) := by
      rw [pr_sub, ← e2, ← e1, pr_sub]
      ring
    rw [hsplit]
    have h1 := (abs_le.mp hA).2
    have h2 := (abs_le.mp hC).2
    have hd0 := su2ChordDist_isBoundedPseudometric.2.2.2.1 v' v
    have hprod : Real.sqrt (qn B) * su2ChordDist v' v ≤
        5 * (su2ChordDist (Ω y) h₁ * (triPlaq a x y : ℝ)) :=
      mul_le_mul hB5 hd hd0 (by norm_num)
    linarith
  have hfin := sqrt_qn_le_of_pr_le (qShape_sub hK3 hK2) hpt
  have e : (t : ℂ) • K3ᴴ - (t : ℂ) • K2ᴴ = (t : ℂ) • (K3 - K2)ᴴ := by
    rw [Matrix.conjTranspose_sub, smul_sub]
  rw [e, qn_smul, qn_conjTranspose (qShape_sub hK3 hK2), Real.sqrt_mul (sq_nonneg t),
    Real.sqrt_sq ht]
  exact mul_le_mul_of_nonneg_left (by linarith) ht


end Aperanton.OneLinkIntegralOfACoverLinkInTheCanonicalFormOfSU24D
