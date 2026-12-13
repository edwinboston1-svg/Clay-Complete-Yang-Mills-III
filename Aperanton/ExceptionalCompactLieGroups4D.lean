/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.AdjointCompactSimpleGroup4D

/-!
# Exceptional Compact Simple Lie Groups `G_2, F_4, E_6^{sc}, E_6^{ad}, E_7^{sc}, E_7^{ad}` & `E_8`

Serves `DOCS/III-CLAY-LAYER0-PETER-WEYL-EXCEPTIONAL-AND-UNIVERSAL-COVER-4D-PREREGISTRATION.md`
(§2.3, rows `EX1`–`EX5`).

## What this file holds

Four compact matrix groups built by one construction, two adjoint groups, and one statement over
the seven exceptional members of `CompactSimpleGaugeFamily`.

The construction (`SimpleRepGroup`): given a matrix representation `ρ` of a real Lie algebra and
a subgroup `H_amb` of a unitary group, take the elements of `H_amb` of determinant one that
conjugate the image of `ρ` into itself (`repNormSubgroup`), and of that subgroup the connected
component of the identity (`repNormConn`, `repSubgroup`).

1. **`EX1`.** `G2CompactGroup`, in the unitary `7 × 7` matrices with real entries. Its record
   `g2IsCompactConnectedSimpleLieGroup`, its faithful carrier `g2FaithfulGaugeCarrier`, the
   dimension `14` of its Lie algebra (`simpleLieDim_g2_eq`), a centre of one element
   (`g2CompactGroup_center_card`), and `g2_plaquette_largeField_evenBox`.
2. **`EX2`.** `F4CompactGroup`, in the unitary `26 × 26` matrices with real entries that preserve
   a cubic form (`f4CubicC`). Dimension `52` (`simpleLieDim_f4_eq`), a centre of one element
   (`f4CompactGroup_center_card`), `f4_plaquette_largeField_evenBox`.
3. **`EX3`.** `E6ScCompactGroup`, in the unitary `27 × 27` matrices that preserve a cubic form
   (`e6CubicC`). Dimension `78` (`simpleLieDim_e6Sc_eq`), a centre of three elements
   (`e6ScCompactGroup_center_card`). `E6AdCompactGroup`, the adjoint group of
   `AdjointCompactSimpleGroup4D` on the same Lie algebra, with a faithful carrier of dimension
   `78`. The homomorphism `e6Cover : E6ScCompactGroup →* E6AdCompactGroup`: continuous,
   surjective, its kernel in the centre and of three elements (`e6Cover_ker_card`), Haar measure
   mapped to Haar measure (`e6Cover_probHaar`).
4. **`EX4`.** `E7ScCompactGroup`, in the unitary `56 × 56` matrices `U` with
   `U * J = J * conj U` for a fixed matrix `J` (`e7SympJ`). Dimension `133`
   (`simpleLieDim_e7Sc_eq`), a centre of two elements (`e7ScCompactGroup_center_card`).
   `E7AdCompactGroup` with a faithful carrier of dimension `133`, and
   `e7Cover : E7ScCompactGroup →* E7AdCompactGroup` with a kernel of two elements, as for `E_6`.
5. **`EX5`** (`exceptional7_central_cover_and_plaquette_largeField`). For each of the seven
   members `.g2, .f4, .e6Sc, .e6Ad, .e7Sc, .e7Ad, .e8`: a group `G` with its record `L`, a second
   group `G_sc` with its record `L_sc`, and a continuous surjective homomorphism `π : G_sc →* G`
   whose kernel lies in the centre and has `F.pi1Order` elements and which maps Haar measure to
   Haar measure; `L.quotientDatum = F.toCentralQuotientDatum`; both Lie algebras of dimension
   `F.lieDim`; and the bound of the next paragraph. For `.e6Ad` and `.e7Ad` the map `π` is
   `e6Cover`, `e7Cover`. For the other five the second group is the first and `π` is the
   identity. The group of `.e8` is `E8CompactGroup` of `SimpleLieSharpRateAndE8Group4D`.

The bound, for each group: for `1 ≤ β`, on every box of even sides, every plaquette `p` and every
real `δ`, the probability under the lattice measure `wilsonProb4D` that the plaquette function at
`p` is at least `δ` below its maximum is at most `C_rate * β ^ (8 * dim 𝔤) * exp (-(β * δ))`. It
is `simple_lie_plaquette_largeField_evenBox` of `SimpleLieSharpRateAndE8Group4D`, a theorem about
every record `IsCompactConnectedSimpleLieGroup`, read at these groups.

## What this file does not prove

* **That any group here is simply connected.** `pi1Order` in a `CentralQuotientDatum` is a label:
  a record `IsCompactConnectedSimpleLieGroup` ties its datum to the group through the order of
  the centre and through nothing else (`QuotientDatumLabelGuard4D` shows, on `SO(3)`, that the
  group does not determine the label). The statement that a space is simply connected is
  `SimplyConnectedSpace`, and it stands in no statement of this file. The conjunct
  `L_sc.quotientDatum.pi1Order = 1` of `EX5` is a statement about that label. The compact groups
  `G_2`, `F_4` and the forms of `E_6`, `E_7` with centres of order `3`, `2` are simply connected
  by classical theorems; where the text below says so, it reports those theorems and no check
  made here.
* **That `e6Cover` and `e7Cover` are universal covers.** They are continuous surjective
  homomorphisms with a central kernel of three and of two elements.
* **That each group is the classical group of its name.** What is proved of each is listed
  above. No classification theorem is formalized here, so that `G2CompactGroup` is isomorphic to
  the compact group `G_2`, and likewise for the others, is not a theorem of this file.
* **Anything at weak coupling.** The bound is about one plaquette and carries the factor
  `β ^ (8 * dim 𝔤)`. `(UNB)` is not proved. The four-dimensional continuum mass gap is not
  proved. Nothing here shortens either.

## Attribution

The realizations of the exceptional groups inside the compact form of `𝔢_8` are classical
(Freudenthal, Tits, Adams): `W = 0`. The file has no `sorry` and no `native_decide`; twenty-eight
steps of its proofs are closed by `decide +kernel` over integer tables.
-/

set_option autoImplicit false

namespace Aperanton.ExceptionalCompactLieGroups4D

open Filter Set Topology MeasureTheory Matrix Finset
open scoped BigOperators Matrix Kronecker Nat
open Aperanton Aperanton.AllCompactSimpleLieGroups Aperanton.CompactSimpleGaugeData4D
open Aperanton.ExceptionalAndSpinMatrixGroups4D Aperanton.E8JacobiAndCompactKilling4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.SimpleLieSharpRateAndE8Group4D
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.MonopoleFreeOpenCylinder4D

noncomputable section

/-!
## Section 1: Diagonal-Star Irreducibility, Schur's Lemma, & Reusable `SimpleRepGroup` Functor
-/

section DiagonalStarAndSimpleRep
set_option maxSynthPendingDepth 3

private lemma diag_sub_mulVec {n : ℕ} (d_eig : Fin n → ℂ) (c : ℂ) (v : Fin n → ℂ) (r : Fin n) :
    ((Matrix.diagonal d_eig - c • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec v) r =
      (d_eig r - c) * v r := by
  simp [Matrix.sub_mulVec, Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec, sub_mul]

private def diagLagrangeFilter {n : ℕ} (d_eig : Fin n → ℂ) :
    List (Fin n) → (Fin n → ℂ) → (Fin n → ℂ)
  | [], v => v
  | j :: js, v =>
      (Matrix.diagonal d_eig - d_eig j • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec
        (diagLagrangeFilter d_eig js v)

private lemma diagLagrangeFilter_mem {n : ℕ} {d_eig : Fin n → ℂ}
    {W : Submodule ℂ (Fin n → ℂ)}
    (hW : ∀ v ∈ W, (Matrix.diagonal d_eig).mulVec v ∈ W) :
    ∀ (js : List (Fin n)) {v : Fin n → ℂ}, v ∈ W → diagLagrangeFilter d_eig js v ∈ W
  | [], _, hv => hv
  | j :: js, _, hv => by
      have ih := diagLagrangeFilter_mem hW js hv
      change (Matrix.diagonal d_eig - d_eig j • 1).mulVec _ ∈ W
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      exact W.sub_mem (hW _ ih) (W.smul_mem (d_eig j) ih)

private lemma diagLagrangeFilter_apply {n : ℕ} (d_eig : Fin n → ℂ) :
    ∀ (js : List (Fin n)) (v : Fin n → ℂ) (r : Fin n),
      diagLagrangeFilter d_eig js v r =
        (js.map fun j ↦ d_eig r - d_eig j).prod * v r
  | [], v, r => by simp [diagLagrangeFilter]
  | j :: js, v, r => by
      simp only [diagLagrangeFilter, diag_sub_mulVec, diagLagrangeFilter_apply d_eig js v r,
        List.map_cons, List.prod_cons]
      ring

private lemma mem_single_of_diagonal_invariant {n : ℕ} {d_eig : Fin n → ℂ}
    (hd_inj : Function.Injective d_eig)
    {W : Submodule ℂ (Fin n → ℂ)}
    (hW : ∀ v ∈ W, (Matrix.diagonal d_eig).mulVec v ∈ W)
    {v : Fin n → ℂ} (hv : v ∈ W) {k : Fin n} (hvk : v k ≠ 0) :
    Pi.single k 1 ∈ W := by
  let js : List (Fin n) := (List.finRange n).filter (· ≠ k)
  let u := diagLagrangeFilter d_eig js v
  have hu_mem : u ∈ W := diagLagrangeFilter_mem hW js hv
  let C_k : ℂ := (js.map fun j ↦ d_eig k - d_eig j).prod
  have hCk_ne : C_k ≠ 0 := by
    dsimp only [C_k]
    apply List.prod_ne_zero
    intro hz
    rcases List.mem_map.mp hz with ⟨j, hj_mem, hj0⟩
    have hjk : j ≠ k := by simpa [js, List.mem_filter] using hj_mem
    exact sub_ne_zero.mpr (hd_inj.ne hjk.symm) hj0
  have hu_eq : u = (C_k * v k) • Pi.single k 1 := by
    ext r
    change diagLagrangeFilter d_eig js v r = _
    rw [diagLagrangeFilter_apply]
    by_cases hrk : r = k
    · subst hrk; simp [C_k]
    · have hr_mem : r ∈ js := by
        simp [js, List.mem_filter, List.mem_finRange, hrk]
      have h0 : (0 : ℂ) ∈ js.map (fun j ↦ d_eig r - d_eig j) :=
        List.mem_map.mpr ⟨r, hr_mem, sub_self _⟩
      rw [List.prod_eq_zero h0, zero_mul, Pi.smul_apply, Pi.single_eq_of_ne hrk, smul_zero]
  rw [hu_eq] at hu_mem
  have hne : C_k * v k ≠ 0 := mul_ne_zero hCk_ne hvk
  have hsc := W.smul_mem (C_k * v k)⁻¹ hu_mem
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsc

/-- **Universal Diagonal-Star Irreducibility & Schur Criterion:**
Given a skew-Hermitian representation `ρ : 𝔤 →ₗ[ℝ] M_n(ℂ)` (`2 ≤ n`) admitting an injective
diagonal operator `Matrix.diagonal d_eig` in the linear-quadratic span of `ρ(𝔤)` and `≤ 2`-step
hub transitions from index `0` to every `k : Fin n`, `ρ` is `ℂ^n`-subspace-irreducible AND its
commutant in `M_n(ℂ)` consists solely of scalar matrices `c • 1`. -/
private theorem irred_and_schur_of_diag_star
    {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] {n : ℕ} (hn : 2 ≤ n)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (d_eig : Fin n → ℂ) (hd_inj : Function.Injective d_eig)
    (hW_diag : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) →
      ∀ v ∈ W, (Matrix.diagonal d_eig).mulVec v ∈ W)
    (hM_diag : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ x : 𝔤, M * ρ x = ρ x * M) →
      M * Matrix.diagonal d_eig = Matrix.diagonal d_eig * M)
    (hconn : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ →
      (∃ z : 𝔤, ρ z ⟨0, by omega⟩ k ≠ 0) ∨
      (∃ (j : Fin n) (z₁ z₂ : 𝔤), ρ z₁ ⟨0, by omega⟩ j ≠ 0 ∧ ρ z₂ j k ≠ 0)) :
    (∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ x : 𝔤, M * ρ x = ρ x * M) → M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hskew_ne : ∀ (z : 𝔤) {a b : Fin n}, ρ z a b ≠ 0 → ρ z b a ≠ 0 := by
    intro z a b hne h0
    have hsk := congrFun (congrFun (hskew z) a) b
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, h0, star_zero] at hsk
    exact hne (neg_eq_zero.mp hsk.symm)
  refine ⟨fun W hW ↦ ?_, fun M hM ↦ ?_⟩
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      have hW_d := hW_diag W hW
      have hedge : ∀ (z : 𝔤) {a b : Fin n},
          Pi.single b 1 ∈ W → ρ z a b ≠ 0 → Pi.single a 1 ∈ W := by
        intro z a b hb hne
        have hw : (ρ z).mulVec (Pi.single b 1) ∈ W := hW z _ hb
        have hval : ((ρ z).mulVec (Pi.single b 1)) a ≠ 0 := by
          rwa [Matrix.mulVec_single_one]
        exact mem_single_of_diagonal_invariant hd_inj hW_d hw hval
      obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hex_k : ∃ k : Fin n, v k ≠ 0 := by
        by_contra hall; push Not at hall; exact hv_ne (funext hall)
      obtain ⟨k₀, hvk₀⟩ := hex_k
      have hk₀W : Pi.single k₀ 1 ∈ W :=
        mem_single_of_diagonal_invariant hd_inj hW_d hvW hvk₀
      have hi₀W : Pi.single i₀ 1 ∈ W := by
        by_cases hk₀ : k₀ = i₀
        · rwa [← hk₀]
        · rcases hconn k₀ hk₀ with ⟨z, hz⟩ | ⟨j, z₁, z₂, hz₁, hz₂⟩
          · exact hedge z hk₀W hz
          · exact hedge z₁ (hedge z₂ hk₀W hz₂) hz₁
      have hall_single : ∀ k : Fin n, Pi.single k 1 ∈ W := fun k ↦ by
        by_cases hk : k = i₀
        · rwa [hk]
        · rcases hconn k hk with ⟨z, hz⟩ | ⟨j, z₁, z₂, hz₁, hz₂⟩
          · exact hedge z hi₀W (hskew_ne z hz)
          · exact hedge z₂ (hedge z₁ hi₀W (hskew_ne z₁ hz₁)) (hskew_ne z₂ hz₂)
      rw [eq_top_iff]; intro u _
      have hu_eq : u = ∑ k : Fin n, u k • Pi.single k 1 := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu_eq]
      exact W.sum_mem fun k _ ↦ W.smul_mem (u k) (hall_single k)
  · have hM_diag_comm : M * Matrix.diagonal d_eig = Matrix.diagonal d_eig * M := hM_diag M hM
    have hM_off : ∀ i j : Fin n, i ≠ j → M i j = 0 := by
      intro i j hij
      have he := congrFun (congrFun hM_diag_comm i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      have hsub : (d_eig j - d_eig i) * M i j = 0 := by linear_combination he
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hd_inj.ne hij.symm))
    have hM_eq_diag : M = Matrix.diagonal (fun k ↦ M k k) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · rw [hM_off i j hij, Matrix.diagonal_apply_ne _ hij]
    have hedge_eq : ∀ (z : 𝔤) {a b : Fin n}, ρ z a b ≠ 0 → M a a = M b b := by
      intro z a b hne
      have hc := hM z
      rw [hM_eq_diag] at hc
      have he := congrFun (congrFun hc a) b
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      have hsub : (M a a - M b b) * ρ z a b = 0 := by linear_combination he
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne)
    have hall_diag : ∀ k : Fin n, M k k = M i₀ i₀ := fun k ↦ by
      by_cases hk : k = i₀
      · rw [hk]
      · rcases hconn k hk with ⟨z, hz⟩ | ⟨j, z₁, z₂, hz₁, hz₂⟩
        · exact (hedge_eq z hz).symm
        · exact (hedge_eq z₂ hz₂).symm.trans (hedge_eq z₁ hz₁).symm
    rw [hM_eq_diag]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hall_diag i]; rfl
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
private lemma hasDerivAt_ex_matrix_exp_entry {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (t : ℝ) (i j : Fin m) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j)
      ((NormedSpace.exp (t • A) * A) i j) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun h : ℝ ↦
      frobNorm (h⁻¹ • (NormedSpace.exp ((t + h) • A) - NormedSpace.exp (t • A)) -
        NormedSpace.exp (t • A) * A)) (𝓝[≠] 0) (𝓝 0) := by
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    set C := frobNorm (NormedSpace.exp (t • A)) * (frobNorm A ^ 2 * Real.exp (frobNorm A)) + 1
    have hC_pos : 0 < C := by
      have h1 := frobNorm_nonneg (NormedSpace.exp (t • A))
      have h2 : 0 ≤ frobNorm A ^ 2 * Real.exp (frobNorm A) := by positivity
      have h3 := mul_nonneg h1 h2
      dsimp only [C]; linarith
    refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun h hh_ne hh_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hh_dist ⊢
    have hh_le1 : |h| ≤ 1 := le_of_lt (hh_dist.trans_le (min_le_left _ _))
    have hh_lt : |h| < ε / C := hh_dist.trans_le (min_le_right _ _)
    have hcomm : Commute (t • A) (h • A) := by
      change (t • A) * (h • A) = (h • A) * (t • A)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, smul_smul, mul_comm]
    have hexp_add : NormedSpace.exp ((t + h) • A) =
        NormedSpace.exp (t • A) * NormedSpace.exp (h • A) := by
      rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm]
    have hid : h⁻¹ • (NormedSpace.exp ((t + h) • A) - NormedSpace.exp (t • A)) -
        NormedSpace.exp (t • A) * A =
        h⁻¹ • (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A)) := by
      rw [hexp_add]
      ext p q
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_sub, Matrix.mul_one,
        Algebra.mul_smul_comm, smul_sub, smul_smul, inv_mul_cancel₀ hh_ne, one_smul]
    rw [abs_of_nonneg (frobNorm_nonneg _), hid, frobNorm_smul, abs_inv]
    have hrem := exp_sub_one_sub_self_bound (h • A)
    rw [frobNorm_smul] at hrem
    have hexp_mono : Real.exp (|h| * frobNorm A) ≤ Real.exp (frobNorm A) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_left (frobNorm_nonneg A) hh_le1)
    have hprod_le : frobNorm (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A)) ≤
        frobNorm (NormedSpace.exp (t • A)) * ((|h| * frobNorm A) ^ 2 *
          Real.exp (frobNorm A)) := by
      calc frobNorm (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A))
          ≤ frobNorm (NormedSpace.exp (t • A)) * frobNorm (NormedSpace.exp (h • A) - 1 - h • A) :=
            frobNorm_mul_le _ _
        _ ≤ frobNorm (NormedSpace.exp (t • A)) * ((|h| * frobNorm A) ^ 2 *
            Real.exp (|h| * frobNorm A)) :=
            mul_le_mul_of_nonneg_left hrem (frobNorm_nonneg _)
        _ ≤ frobNorm (NormedSpace.exp (t • A)) * ((|h| * frobNorm A) ^ 2 *
            Real.exp (frobNorm A)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_mono (sq_nonneg _)) (frobNorm_nonneg _)
    have habs_pos : 0 < |h| := abs_pos.mpr hh_ne
    calc |h|⁻¹ * frobNorm (NormedSpace.exp (t • A) * (NormedSpace.exp (h • A) - 1 - h • A))
        ≤ |h|⁻¹ * (frobNorm (NormedSpace.exp (t • A)) * ((|h| * frobNorm A) ^ 2 *
            Real.exp (frobNorm A))) :=
          mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr habs_pos.le)
      _ = |h| * (frobNorm (NormedSpace.exp (t • A)) * (frobNorm A ^ 2 *
            Real.exp (frobNorm A))) := by field_simp [habs_pos.ne']
      _ ≤ |h| * C := mul_le_mul_of_nonneg_left (by dsimp only [C]; linarith) habs_pos.le
      _ < (ε / C) * C := mul_lt_mul_of_pos_right hh_lt hC_pos
      _ = ε := div_mul_cancel₀ ε hC_pos.ne'
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine ⟨δ, hδ, fun h hh_ne hh_dist ↦ ?_⟩
  have hb := hball hh_ne hh_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (frobNorm_nonneg _)] at hb
  rw [dist_eq_norm]
  have hval : h⁻¹ • (NormedSpace.exp ((t + h) • A) i j - NormedSpace.exp (t • A) i j) -
      (NormedSpace.exp (t • A) * A) i j =
      (h⁻¹ • (NormedSpace.exp ((t + h) • A) - NormedSpace.exp (t • A)) -
        NormedSpace.exp (t • A) * A) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply]
  rw [hval]
  exact (matrix_entry_norm_le_frobNorm _ i j).trans_lt hb

private lemma hasDerivAt_re_ex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s).re) f'.re t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf ε hε
  refine ⟨δ, hδ, fun h hh_ne hh_dist ↦ ?_⟩
  have h1 := hb hh_ne hh_dist
  rw [dist_eq_norm] at h1; rw [Real.dist_eq]
  have hre : h⁻¹ • ((f (t + h)).re - (f t).re) - f'.re =
      (h⁻¹ • (f (t + h) - f t) - f').re := by simp [Complex.real_smul]
  rw [hre]; exact (Complex.abs_re_le_norm _).trans_lt h1

private lemma hasDerivAt_im_ex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s).im) f'.im t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf ε hε
  refine ⟨δ, hδ, fun h hh_ne hh_dist ↦ ?_⟩
  have h1 := hb hh_ne hh_dist
  rw [dist_eq_norm] at h1; rw [Real.dist_eq]
  have him : h⁻¹ • ((f (t + h)).im - (f t).im) - f'.im =
      (h⁻¹ • (f (t + h) - f t) - f').im := by simp [Complex.real_smul]
  rw [him]; exact (Complex.abs_im_le_norm _).trans_lt h1

private lemma complex_const_of_deriv_zero {f : ℝ → ℂ}
    (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t : ℝ) : f t = f 0 := by
  apply Complex.ext
  · exact is_const_of_deriv_eq_zero (fun s ↦ (hasDerivAt_re_ex (hf s)).differentiableAt)
      (fun s ↦ (hasDerivAt_re_ex (hf s)).deriv) t 0
  · exact is_const_of_deriv_eq_zero (fun s ↦ (hasDerivAt_im_ex (hf s)).differentiableAt)
      (fun s ↦ (hasDerivAt_im_ex (hf s)).deriv) t 0

private lemma exp_smul_comm_self_ex {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (s : ℝ) :
    NormedSpace.exp (s • A) * A = A * NormedSpace.exp (s • A) := by
  have hpow_comm : ∀ k : ℕ, ((k !⁻¹ : ℚ) • (s • A) ^ k) * A =
      A * ((k !⁻¹ : ℚ) • (s • A) ^ k) := by
    intro k; rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; congr 1
    induction k with
    | zero => simp
    | succ r ih =>
      have h1 : (s • A) * A = A * (s • A) := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      calc (s • A) ^ (r + 1) * A
          = (s • A) ^ r * ((s • A) * A) := by rw [pow_succ, Matrix.mul_assoc]
        _ = ((s • A) ^ r * A) * (s • A) := by rw [h1, ← Matrix.mul_assoc]
        _ = A * (s • A) ^ (r + 1) := by rw [ih, Matrix.mul_assoc, ← pow_succ]
  have hsum := (matrix_exp_hasSum (s • A)).tendsto_sum_nat
  have hcontL : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ ↦ M * A) :=
    continuous_id.matrix_mul continuous_const
  have hcontR : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ ↦ A * M) :=
    continuous_const.matrix_mul continuous_id
  have hL := (hcontL.tendsto _).comp hsum
  have hR := (hcontR.tendsto _).comp hsum
  have heq : ((fun M ↦ M * A) ∘ fun N ↦ ∑ k ∈ Finset.range N, (k !⁻¹ : ℚ) • (s • A) ^ k) =
      ((fun M ↦ A * M) ∘ fun N ↦ ∑ k ∈ Finset.range N, (k !⁻¹ : ℚ) • (s • A) ^ k) := by
    ext1 N; simp only [Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hpow_comm k
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

private lemma hasDerivAt_det_exp_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)).det) A.trace 0 := by
  have hd_entry : ∀ i j : Fin m,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) i j) (A i j) 0 := fun i j ↦ by
    simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      hasDerivAt_ex_matrix_exp_entry A 0 i j
  have hd_prod : ∀ σ : Equiv.Perm (Fin m),
      HasDerivAt (fun s : ℝ ↦ ∏ i : Fin m, NormedSpace.exp (s • A) (σ i) i)
        (if σ = 1 then A.trace else 0) 0 := fun σ ↦ by
    have hp := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin m)))
      (f := fun i s ↦ NormedSpace.exp (s • A) (σ i) i)
      (f' := fun i ↦ A (σ i) i) fun i _ ↦ hd_entry (σ i) i
    simp only [zero_smul, NormedSpace.exp_zero, smul_eq_mul] at hp
    refine hp.congr_deriv ?_
    by_cases hσ : σ = 1
    · subst hσ
      simp only [↓reduceIte, Equiv.Perm.coe_one, id_eq, Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (∏ i ∈ Finset.univ.erase j,
          (1 : Matrix (Fin m) (Fin m) ℂ) ((1 : Equiv.Perm (Fin m)) i) i) = 1 :=
        Finset.prod_eq_one fun i _ ↦ Matrix.one_apply_eq i
      rw [h1, one_mul]
    · simp only [hσ, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hex_ne : ∃ i ∈ Finset.univ.erase j, σ i ≠ i := by
        by_contra hall; push Not at hall
        apply hσ; refine Equiv.ext fun k ↦ ?_
        by_cases hkj : k = j
        · subst hkj
          by_contra hne
          have hmem : σ k ∈ Finset.univ.erase k :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
          exact hne (σ.injective (hall (σ k) hmem))
        · exact hall k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      rcases hex_ne with ⟨i₀, hi₀_mem, hi₀_ne⟩
      have hp0 : (∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin m) (Fin m) ℂ) (σ i) i) = 0 :=
        Finset.prod_eq_zero hi₀_mem (Matrix.one_apply_ne hi₀_ne)
      rw [hp0, zero_mul]
  have hd_sum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin m))))
    fun σ _ ↦ (hd_prod σ).const_smul (Equiv.Perm.sign σ : ℤ)
  refine (hd_sum.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  · rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp
    · intro σ _ hσ; simp [hσ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [Matrix.det_apply']

private lemma det_exp_smul_eq_one_of_trace_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (htr : A.trace = 0) (t : ℝ) :
    (NormedSpace.exp (t • A)).det = 1 := by
  have hd0 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • A)).det) 0 s := by
    intro s
    have h0 := (hasDerivAt_det_exp_zero A).const_mul (NormedSpace.exp (s • A)).det
    rw [htr, mul_zero] at h0
    rw [hasDerivAt_iff_tendsto_slope_zero] at h0 ⊢
    refine h0.congr fun h ↦ ?_
    have hcomm : Commute (s • A) (h • A) := by
      change (s • A) * (h • A) = (h • A) * (s • A)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, smul_smul, smul_smul, mul_comm]
    have hexp : NormedSpace.exp ((s + h) • A) =
        NormedSpace.exp (s • A) * NormedSpace.exp (h • A) := by
      rw [add_smul, Matrix.exp_add_of_commute _ _ hcomm]
    simp only [zero_add, zero_smul, NormedSpace.exp_zero, Matrix.det_one, mul_one, hexp,
      Matrix.det_mul]
  have hc := complex_const_of_deriv_zero hd0 t
  simpa [zero_smul, NormedSpace.exp_zero, Matrix.det_one] using hc

private lemma trace_eq_zero_of_det_exp_eq_one {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ}
    (hdet : ∀ s : ℝ, (NormedSpace.exp (s • X)).det = 1) :
    X.trace = 0 := by
  have hd := hasDerivAt_det_exp_zero X
  have hconst : (fun s : ℝ ↦ (NormedSpace.exp (s • X)).det) = fun _ ↦ 1 := funext hdet
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))

/-- Normalized Haar pushforward along any continuous surjective homomorphism of compact groups. -/
private lemma exProbHaar_map_of_surjective
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (π : G →* H) (hπ_cont : Continuous π) (hπ_surj : Function.Surjective π) :
    Measure.map π (probHaar G) = probHaar H := by
  set μM : Measure H := Measure.map π (probHaar G)
  have hm : Measurable π := hπ_cont.measurable
  have hprob : IsProbabilityMeasure μM :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : Measure.IsMulLeftInvariant μM := ⟨fun a ↦ by
    obtain ⟨ga, rfl⟩ := hπ_surj a
    dsimp only [μM]
    rw [Measure.map_map (measurable_const_mul (π ga)) hm]
    have hcomp : (fun x : H ↦ π ga * x) ∘ π = π ∘ (fun g : G ↦ ga * g) :=
      funext fun g ↦ (π.map_mul ga g).symm
    rw [hcomp, ← Measure.map_map hm (measurable_const_mul ga), probHaar_mul_left G ga]⟩
  exact @eq_probHaar_of_isMulLeftInvariant_prob H _ _ _ _ _ _ μM hleft hprob
section GenericSimpleRepGroup

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [LieAlgebra.IsSimple ℝ 𝔤]

private lemma simple_nonabelian {d : ℕ} (b₀ : Module.Basis (Fin d) ℝ 𝔤) (hd : 2 ≤ d) :
    ∃ x y : 𝔤, ⁅x, y⁆ ≠ 0 := by
  have _ := b₀
  have _ := hd
  by_contra hall; push Not at hall
  have hab : IsLieAbelian 𝔤 := ⟨hall⟩
  exact (LieAlgebra.IsSimple.non_abelian ℝ : ¬IsLieAbelian 𝔤) hab

private lemma rep_injective_of_irred {n : ℕ} (hn : 2 ≤ n)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    Function.Injective ρ := by
  let J : LieIdeal ℝ 𝔤 :=
    { carrier := {x : 𝔤 | ρ x = 0}
      zero_mem' := map_zero ρ
      add_mem' := fun {a b} ha hb ↦ by change ρ (a + b) = 0; rw [map_add, ha, hb, add_zero]
      smul_mem' := fun r {a} ha ↦ by change ρ (r • a) = 0; rw [map_smul, ha, smul_zero]
      lie_mem := fun {x a} ha ↦ by
        change ρ ⁅x, a⁆ = 0; rw [hlie, ha, Matrix.mul_zero, Matrix.zero_mul, sub_self] }
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have hall0 : ∀ x : 𝔤, ρ x = 0 := fun x ↦ by
      have hx : x ∈ J := by rw [htop]; trivial
      exact hx
    let e₀ : Fin n → ℂ := Pi.single ⟨0, by omega⟩ 1
    let e₁ : Fin n → ℂ := Pi.single ⟨1, by omega⟩ 1
    let W₀ : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ {e₀}
    have hinv : ∀ x : 𝔤, ∀ v ∈ W₀, (ρ x).mulVec v ∈ W₀ := fun x v _ ↦ by
      rw [hall0 x, Matrix.zero_mulVec]; exact W₀.zero_mem
    rcases hirr W₀ hinv with hb | ht
    · have hm : e₀ ∈ W₀ := Submodule.subset_span (Set.mem_singleton e₀)
      rw [hb, Submodule.mem_bot] at hm
      have h0 := congrFun hm ⟨0, by omega⟩; simp [e₀] at h0
    · have hm : e₁ ∈ W₀ := by rw [ht]; trivial
      rcases Submodule.mem_span_singleton.mp hm with ⟨c, hc⟩
      have h1 := congrFun hc ⟨1, by omega⟩
      simp [e₀, e₁, Pi.single_eq_same] at h1
  have hJ_bot : J = ⊥ := (LieAlgebra.IsSimple.eq_bot_or_eq_top J).resolve_right hJ_ne_top
  intro x y hxy
  have hm : x - y ∈ J := by change ρ (x - y) = 0; rw [map_sub, hxy, sub_self]
  rw [hJ_bot, LieSubmodule.mem_bot] at hm
  exact sub_eq_zero.mp hm

private lemma frobInner_comm_skew {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) (hC : Cᴴ = -C) :
    frobInner B (A * C - C * A) + frobInner (A * B - B * A) C = 0 := by
  have _ := hC
  unfold frobInner
  have hAB : (A * B - B * A)ᴴ = B * A - A * B := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB,
      neg_mul_neg, neg_mul_neg]
  rw [hB, hAB]
  have htr : (-B * (A * C - C * A)).trace + ((B * A - A * B) * C).trace = 0 := by
    rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_neg, Matrix.trace_sub,
      Matrix.trace_sub, ← Matrix.mul_assoc B A C, ← Matrix.mul_assoc B C A,
      Matrix.trace_mul_comm (B * C) A, ← Matrix.mul_assoc A B C]
    ring
  have hre := congrArg Complex.re htr
  simpa only [Complex.add_re, Complex.zero_re] using hre

private lemma frobInner_unitary_conj {n : ℕ} (u : Matrix.unitaryGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    frobInner (u.1 * A * u.1ᴴ) (u.1 * B * u.1ᴴ) = frobInner A B := by
  unfold frobInner
  have hu1 : u.1ᴴ * u.1 = 1 := (Unitary.mem_iff.mp u.2).1
  have hconj : (u.1 * A * u.1ᴴ)ᴴ = u.1 * Aᴴ * u.1ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hmul : (u.1 * A * u.1ᴴ)ᴴ * (u.1 * B * u.1ᴴ) = u.1 * (Aᴴ * B) * u.1ᴴ := by
    rw [hconj]
    calc (u.1 * Aᴴ * u.1ᴴ) * (u.1 * B * u.1ᴴ)
        = u.1 * Aᴴ * ((u.1ᴴ * u.1) * B) * u.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = u.1 * (Aᴴ * B) * u.1ᴴ := by rw [hu1, Matrix.one_mul, Matrix.mul_assoc u.1 Aᴴ B]
  rw [hmul, Matrix.trace_mul_comm (u.1 * (Aᴴ * B)) u.1ᴴ, ← Matrix.mul_assoc u.1ᴴ u.1,
    hu1, Matrix.one_mul]

private noncomputable def repAdBasisPkg {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) :
    {b : Module.Basis (Fin d) ℝ 𝔤 //
      (∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0) ∧
      (∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
        -AdjointCompactSimpleGroup4D.genAdMatR b x)} := by
  have : FiniteDimensional ℝ 𝔤 := Module.Finite.of_basis b₀
  have hinj := rep_injective_of_irred hn ρ hlie hirr
  let V_ρ : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) := LinearMap.range ρ
  have hfin_V : Module.finrank ℝ V_ρ = d := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  let hex := exists_frobOrthonormal_basis V_ρ
  let e₀ := Classical.choose hex
  have he₀ := Classical.choose_spec hex
  let eqv : Fin d ≃ Fin (Module.finrank ℝ V_ρ) := finCongr hfin_V.symm
  let e_ρ : 𝔤 ≃ₗ[ℝ] V_ρ := LinearEquiv.ofInjective ρ hinj
  let v : Fin d → 𝔤 := fun i ↦ e_ρ.symm (e₀ (eqv i))
  have hv_ρ : ∀ i : Fin d, ρ (v i) = (e₀ (eqv i)).1 := fun i ↦ by
    change (e_ρ (e_ρ.symm (e₀ (eqv i)))).1 = _; rw [e_ρ.apply_symm_apply]
  have hv_orth : ∀ i j : Fin d, frobInner (ρ (v i)) (ρ (v j)) = if i = j then 1 else 0 := by
    intro i j; rw [hv_ρ, hv_ρ]
    by_cases hij : i = j
    · subst hij
      have h1 : frobNorm (e₀ (eqv i)).1 = 1 := he₀.1.1 (eqv i)
      simp only [↓reduceIte, frobInner_self_eq_frobNorm_sq]
      rw [h1, one_pow]
    · simp only [hij, ↓reduceIte]; exact he₀.1.2 _ _ (eqv.injective.ne hij)
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 : frobInner (ρ (v k)) (ρ (∑ i : Fin d, c i • v i)) = 0 := by
      rw [hc, map_zero, frobInner_zero_right]
    rw [map_sum] at h0
    have hsum_eq : frobInner (ρ (v k)) (∑ i : Fin d, ρ (c i • v i)) =
        ∑ i : Fin d, c i * frobInner (ρ (v k)) (ρ (v i)) := by
      have hs : ∀ (s : Finset (Fin d)),
          frobInner (ρ (v k)) (∑ i ∈ s, ρ (c i • v i)) =
            ∑ i ∈ s, c i * frobInner (ρ (v k)) (ρ (v i)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp [frobInner_zero_right]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, map_smul, frobInner_add_right, frobInner_smul_right,
            Finset.sum_insert ha, ih]
      exact hs Finset.univ
    rw [hsum_eq] at h0
    simp only [hv_orth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at h0
    exact h0
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have htop_eq : Submodule.span ℝ (Set.range v) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_eq_card_basis b₀,
          Fintype.card_fin])
    rw [htop_eq]
  let b : Module.Basis (Fin d) ℝ 𝔤 := Module.Basis.mk hli hspan
  have hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0 := by
    intro i j; simp only [b, Module.Basis.mk_apply]; exact hv_orth i j
  have hb_repr : ∀ (z : 𝔤) (i : Fin d), b.repr z i = frobInner (ρ (b i)) (ρ z) := by
    intro z i
    conv_rhs => rw [← b.sum_repr z, map_sum]
    have hs : ∀ (s : Finset (Fin d)),
        frobInner (ρ (b i)) (∑ k ∈ s, ρ ((b.repr z k) • b k)) =
          ∑ k ∈ s, (b.repr z k) * frobInner (ρ (b i)) (ρ (b k)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [frobInner_zero_right]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, map_smul, frobInner_add_right, frobInner_smul_right,
          Finset.sum_insert ha, ih]
    rw [hs Finset.univ]
    simp [hb_orth]
  refine ⟨b, hb_orth, fun x ↦ ?_⟩
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, AdjointCompactSimpleGroup4D.genAdMatR,
    LinearMap.toMatrix_apply, LieAlgebra.ad_apply, hb_repr, hlie]
  linarith [frobInner_comm_skew (hskew x) (hskew (b i)) (hskew (b j)),
    frobInner_symm (ρ x * ρ (b i) - ρ (b i) * ρ x) (ρ (b j))]
/-- Closed normalizer-determinant subgroup inside `H_amb ≤ U(n)` for `ρ : 𝔤 →ₗ[ℝ] M_n(ℂ)`. -/
def repNormSubgroup {n : ℕ} (hn : 2 ≤ n)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    {d : ℕ} (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := {u | u ∈ H_amb ∧ u.1.det = 1 ∧ ∀ x : 𝔤, u.1 * ρ x * u.1ᴴ ∈ LinearMap.range ρ}
  one_mem' := ⟨H_amb.one_mem, Matrix.det_one, fun x ↦ by
    change 1 * ρ x * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ ∈ LinearMap.range ρ
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact ⟨x, rfl⟩⟩
  mul_mem' {u v} hu hv := ⟨H_amb.mul_mem hu.1 hv.1,
    by change (u.1 * v.1).det = 1; rw [Matrix.det_mul, hu.2.1, hv.2.1, mul_one],
    fun x ↦ by
      change (u.1 * v.1) * ρ x * (u.1 * v.1)ᴴ ∈ LinearMap.range ρ
      rcases hv.2.2 x with ⟨y, hy⟩
      have heq : (u.1 * v.1) * ρ x * (u.1 * v.1)ᴴ = u.1 * (v.1 * ρ x * v.1ᴴ) * u.1ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [heq, ← hy]
      exact hu.2.2 y⟩
  inv_mem' {u} hu := by
    have : FiniteDimensional ℝ 𝔤 := Module.Finite.of_basis b₀
    have hinj := rep_injective_of_irred hn ρ hlie hirr
    have hu_inv : (u⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 = u.1ᴴ := by
      have hl : (u⁻¹).1 * u.1 = 1 := by change (u⁻¹ * u).1 = 1; simp
      have hr : u.1 * u.1ᴴ = 1 := (Unitary.mem_iff.mp u.2).2
      calc (u⁻¹).1 = (u⁻¹).1 * (u.1 * u.1ᴴ) := by rw [hr, Matrix.mul_one]
        _ = ((u⁻¹).1 * u.1) * u.1ᴴ := by rw [← Matrix.mul_assoc]
        _ = u.1ᴴ := by rw [hl, Matrix.one_mul]
    have hdet_inv : (u⁻¹).1.det = 1 := by
      have hm : (u⁻¹).1 * u.1 = 1 := by change (u⁻¹ * u).1 = 1; simp
      have hd := congrArg Matrix.det hm
      rw [Matrix.det_mul, hu.2.1, mul_one, Matrix.det_one] at hd
      exact hd
    let e_ρ : 𝔤 ≃ₗ[ℝ] LinearMap.range ρ := LinearEquiv.ofInjective ρ hinj
    let phi : 𝔤 →ₗ[ℝ] 𝔤 :=
      { toFun := fun x ↦ e_ρ.symm ⟨u.1 * ρ x * u.1ᴴ, hu.2.2 x⟩
        map_add' := fun x y ↦ by
          apply e_ρ.injective; apply Subtype.ext
          simp [e_ρ.apply_symm_apply, map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r x ↦ by
          apply e_ρ.injective; apply Subtype.ext
          simp [e_ρ.apply_symm_apply, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
    have hφ_ρ : ∀ x : 𝔤, ρ (phi x) = u.1 * ρ x * u.1ᴴ := fun x ↦
      congrArg Subtype.val (e_ρ.apply_symm_apply ⟨u.1 * ρ x * u.1ᴴ, hu.2.2 x⟩)
    have hφ_inj : Function.Injective phi := fun x y hxy ↦ by
      have h1 := congrArg ρ hxy
      rw [hφ_ρ, hφ_ρ] at h1
      have hu1 : u.1ᴴ * u.1 = 1 := (Unitary.mem_iff.mp u.2).1
      have h2 : u.1ᴴ * (u.1 * ρ x * u.1ᴴ) * u.1 = u.1ᴴ * (u.1 * ρ y * u.1ᴴ) * u.1 := by
        rw [h1]
      have hsimp : ∀ A : Matrix (Fin n) (Fin n) ℂ, u.1ᴴ * (u.1 * A * u.1ᴴ) * u.1 = A := fun A ↦ by
        calc u.1ᴴ * (u.1 * A * u.1ᴴ) * u.1
            = (u.1ᴴ * u.1) * A * (u.1ᴴ * u.1) := by simp only [Matrix.mul_assoc]
          _ = A := by rw [hu1, Matrix.one_mul, Matrix.mul_one]
      rw [hsimp, hsimp] at h2
      exact hinj h2
    have hφ_surj : Function.Surjective phi := LinearMap.surjective_of_injective hφ_inj
    refine ⟨H_amb.inv_mem hu.1, hdet_inv, fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := hφ_surj x
    refine ⟨y, ?_⟩
    have hu1 : u.1ᴴ * u.1 = 1 := (Unitary.mem_iff.mp u.2).1
    rw [hu_inv, Matrix.conjTranspose_conjTranspose, ← hy, hφ_ρ]
    calc ρ y = (u.1ᴴ * u.1) * ρ y * (u.1ᴴ * u.1) := by rw [hu1, Matrix.one_mul, Matrix.mul_one]
      _ = u.1ᴴ * (u.1 * ρ y * u.1ᴴ) * u.1 := by simp only [Matrix.mul_assoc]

private lemma isClosed_repNormSubgroup {n : ℕ} (hn : 2 ≤ n)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    {d : ℕ} (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hH_cl : IsClosed (H_amb : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    IsClosed (repNormSubgroup hn ρ hlie hirr b₀ H_amb :
      Set (Matrix.unitaryGroup (Fin n) ℂ)) := by
  have hcl_det : IsClosed {u : Matrix.unitaryGroup (Fin n) ℂ | u.1.det = 1} :=
    isClosed_eq (Continuous.matrix_det continuous_subtype_val) continuous_const
  have hcl_rng : IsClosed (LinearMap.range ρ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
    (LinearMap.range ρ).closed_of_finiteDimensional
  have hcl_norm : IsClosed {u : Matrix.unitaryGroup (Fin n) ℂ |
      ∀ x : 𝔤, u.1 * ρ x * u.1ᴴ ∈ LinearMap.range ρ} := by
    have heq : {u : Matrix.unitaryGroup (Fin n) ℂ |
        ∀ x : 𝔤, u.1 * ρ x * u.1ᴴ ∈ LinearMap.range ρ} =
        ⋂ x : 𝔤, (fun u : Matrix.unitaryGroup (Fin n) ℂ ↦ u.1 * ρ x * u.1ᴴ) ⁻¹'
          (LinearMap.range ρ : Set (Matrix (Fin n) (Fin n) ℂ)) := by ext u; simp
    rw [heq]
    refine isClosed_iInter fun x ↦ hcl_rng.preimage ?_
    exact ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      continuous_subtype_val.matrix_conjTranspose)
  exact hH_cl.inter (hcl_det.inter hcl_norm)

private lemma exp_conj_eq_matToGenLin {d n : ℕ}
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (x y : 𝔤) (t : ℝ) :
    NormedSpace.exp (t • ρ x) * ρ y * (NormedSpace.exp (t • ρ x))ᴴ =
      ρ (AdjointCompactSimpleGroup4D.matToGenLin b
        (NormedSpace.exp (t • AdjointCompactSimpleGroup4D.genAdMatC b x)) y) := by
  have _hsimple := (inferInstance : LieAlgebra.IsSimple ℝ 𝔤)
  let yt : ℝ → 𝔤 := fun s ↦
    AdjointCompactSimpleGroup4D.matToGenLin b
      (NormedSpace.exp (s • AdjointCompactSimpleGroup4D.genAdMatC b x)) y
  let E_pos : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ NormedSpace.exp (s • ρ x)
  let E_neg : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ NormedSpace.exp (s • (-ρ x))
  let F : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ E_neg s * ρ (yt s) * E_pos s
  have hyt_sum : ∀ s : ℝ, yt s =
      ∑ i : Fin d,
        (∑ j : Fin d,
          (NormedSpace.exp (s • AdjointCompactSimpleGroup4D.genAdMatC b x) i j).re *
            b.equivFun y j) • b i := fun s ↦ by
    apply b.equivFun.injective
    rw [map_sum]
    ext i
    simp only [yt, AdjointCompactSimpleGroup4D.matToGenLin, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Matrix.toLin'_apply, b.equivFun.apply_symm_apply,
      Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hbi : ∀ k : Fin d, b.equivFun (b k) i = if k = i then 1 else 0 := fun k ↦ by
      simp [eq_comm]
    simp [hbi, Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hd_ρyt : ∀ (s : ℝ) (p q : Fin n),
      HasDerivAt (fun r : ℝ ↦ ρ (yt r) p q) ((ρ x * ρ (yt s) - ρ (yt s) * ρ x) p q) s := by
    intro s p q
    have hfn : (fun r : ℝ ↦ ρ (yt r) p q) = fun r : ℝ ↦
        ∑ i : Fin d, (∑ j : Fin d,
          (NormedSpace.exp (r • AdjointCompactSimpleGroup4D.genAdMatC b x) i j).re *
            b.equivFun y j) * (ρ (b i) p q) := by
      ext r; rw [hyt_sum r, map_sum]
      simp [Matrix.sum_apply, map_smul, Matrix.smul_apply, Complex.real_smul]
    rw [hfn]
    have hd_ij : ∀ i j : Fin d,
        HasDerivAt (fun r : ℝ ↦
          ((NormedSpace.exp (r • AdjointCompactSimpleGroup4D.genAdMatC b x) i j).re : ℂ))
          (((AdjointCompactSimpleGroup4D.genAdMatC b x *
            NormedSpace.exp (s • AdjointCompactSimpleGroup4D.genAdMatC b x)) i j).re : ℂ) s := by
      intro i j
      have hcomm := exp_smul_comm_self_ex (AdjointCompactSimpleGroup4D.genAdMatC b x) s
      have hd0 := hasDerivAt_re_ex
        (hasDerivAt_ex_matrix_exp_entry (AdjointCompactSimpleGroup4D.genAdMatC b x) s i j)
      rw [hcomm] at hd0
      exact hd0.ofReal_comp
    have hd1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun i _ ↦
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun j _ ↦
        (hd_ij i j).mul_const (b.equivFun y j : ℂ)).mul_const (ρ (b i) p q)
    refine (hd1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    swap
    · simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [← hlie x (yt s)]
    have hlie_sum : ⁅x, yt s⁆ = ∑ i : Fin d,
        (∑ j : Fin d,
          ((AdjointCompactSimpleGroup4D.genAdMatC b x *
            NormedSpace.exp (s • AdjointCompactSimpleGroup4D.genAdMatC b x)) i j).re *
              b.equivFun y j) • b i := by
      apply b.equivFun.injective
      have hmul : ∀ i j : Fin d,
          ((AdjointCompactSimpleGroup4D.genAdMatC b x *
            NormedSpace.exp (s • AdjointCompactSimpleGroup4D.genAdMatC b x)) i j).re =
          ∑ k : Fin d, AdjointCompactSimpleGroup4D.genAdMatR b x i k *
            (NormedSpace.exp (s • AdjointCompactSimpleGroup4D.genAdMatC b x) k j).re := by
        intro i j
        simp [AdjointCompactSimpleGroup4D.genAdMatC, Matrix.mul_apply, Complex.re_sum,
          Complex.mul_re]
      rw [map_sum]; ext i
      have hbi : ∀ k : Fin d, b.equivFun (b k) i = if k = i then 1 else 0 := fun k ↦ by
        simp [eq_comm]
      have hlhs : b.equivFun ⁅x, yt s⁆ i =
          ∑ k : Fin d, AdjointCompactSimpleGroup4D.genAdMatR b x i k *
            b.equivFun (yt s) k := by
        have hv := congrFun (LinearMap.toMatrix_mulVec_repr b b (LieAlgebra.ad ℝ 𝔤 x) (yt s)) i
        exact hv.symm
      rw [hlhs]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hbi, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hmul]
      simp only [yt, AdjointCompactSimpleGroup4D.matToGenLin, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Matrix.toLin'_apply, b.equivFun.apply_symm_apply,
        Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlie_sum, map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, Complex.real_smul,
      Complex.ofReal_sum, Complex.ofReal_mul]
  have hd_mat_mul : ∀ {f g : ℝ → Matrix (Fin n) (Fin n) ℂ} {f' g' : Matrix (Fin n) (Fin n) ℂ}
      (s : ℝ),
      (∀ p q, HasDerivAt (fun r ↦ f r p q) (f' p q) s) →
      (∀ p q, HasDerivAt (fun r ↦ g r p q) (g' p q) s) →
      ∀ p q, HasDerivAt (fun r ↦ (f r * g r) p q) ((f' * g s + f s * g') p q) s := by
    intro f g f' g' s hf hg p q
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun k _ ↦
      (hf p k).mul (hg k q)
    refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    · simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    · simp [Matrix.mul_apply]
  have hF_const : ∀ p q : Fin n, F t p q = F 0 p q := fun p q ↦ by
    refine complex_const_of_deriv_zero (f := fun r ↦ F r p q) (fun s ↦ ?_) t
    have hd1 : ∀ a c : Fin n,
        HasDerivAt (fun r ↦ E_neg r a c) ((E_neg s * (-ρ x)) a c) s :=
      fun a c ↦ hasDerivAt_ex_matrix_exp_entry (-ρ x) s a c
    have hd3 : ∀ a c : Fin n,
        HasDerivAt (fun r ↦ E_pos r a c) ((ρ x * E_pos s) a c) s := fun a c ↦ by
      have h := hasDerivAt_ex_matrix_exp_entry (ρ x) s a c
      rwa [exp_smul_comm_self_ex (ρ x) s] at h
    have hd12 := hd_mat_mul s hd1 (hd_ρyt s)
    have hd123 := hd_mat_mul s hd12 hd3 p q
    refine hd123.congr_deriv ?_
    have hzero : (E_neg s * (-ρ x) * ρ (yt s) + E_neg s * (ρ x * ρ (yt s) - ρ (yt s) * ρ x)) *
          E_pos s +
        E_neg s * ρ (yt s) * (ρ x * E_pos s) = 0 := by
      noncomm_ring
    rw [hzero, Matrix.zero_apply]
  have hF_eq : F t = ρ y := by
    ext p q
    rw [hF_const p q]
    have hy0 : yt 0 = y := by
      apply b.equivFun.injective
      rw [hyt_sum 0]
      simp only [zero_smul, NormedSpace.exp_zero, map_sum, map_smul]
      ext i
      simp [Matrix.one_apply, apply_ite Complex.re, Finsupp.single_apply]
    change (NormedSpace.exp ((0 : ℝ) • (-ρ x)) * ρ (yt 0) * NormedSpace.exp ((0 : ℝ) • ρ x)) p q =
      ρ y p q
    rw [hy0, zero_smul, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one]
  have hmul_id : E_pos t * E_neg t = 1 := by
    dsimp [E_pos, E_neg]
    have hc : Commute (t • ρ x) (t • (-ρ x)) := by
      change (t • ρ x) * (t • (-ρ x)) = (t • (-ρ x)) * (t • ρ x)
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [← Matrix.exp_add_of_commute _ _ hc, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  have hconj_exp : (NormedSpace.exp (t • ρ x))ᴴ = E_neg t := by
    have hunit : NormedSpace.exp (t • ρ x) * (NormedSpace.exp (t • ρ x))ᴴ = 1 :=
      (Unitary.mem_iff.mp (exp_mem_unitaryGroup_of_skew (skew_real_smul t (hskew x)))).2
    have hmul2 : E_neg t * E_pos t = 1 := by
      dsimp [E_pos, E_neg]
      have hc : Commute (t • (-ρ x)) (t • ρ x) := by
        change (t • (-ρ x)) * (t • ρ x) = (t • ρ x) * (t • (-ρ x))
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      rw [← Matrix.exp_add_of_commute _ _ hc, smul_neg, neg_add_cancel, NormedSpace.exp_zero]
    calc (NormedSpace.exp (t • ρ x))ᴴ
        = (E_neg t * E_pos t) * (NormedSpace.exp (t • ρ x))ᴴ := by rw [hmul2, Matrix.one_mul]
      _ = E_neg t * (NormedSpace.exp (t • ρ x) * (NormedSpace.exp (t • ρ x))ᴴ) := by
          dsimp [E_pos]; rw [Matrix.mul_assoc]
      _ = E_neg t := by rw [hunit, Matrix.mul_one]
  rw [hconj_exp, ← hF_eq]
  dsimp [F]
  calc E_pos t * (E_neg t * ρ (yt t) * E_pos t) * E_neg t
      = (E_pos t * E_neg t) * ρ (yt t) * (E_pos t * E_neg t) := by simp only [Matrix.mul_assoc]
    _ = ρ (yt t) := by rw [hmul_id, Matrix.one_mul, Matrix.mul_one]
private lemma exp_mem_repNormSubgroup {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb)
    (x : 𝔤) (t : ℝ) :
    expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈
      repNormSubgroup hn ρ hlie hirr b₀ H_amb := by
  refine ⟨hexp_H x t, ?_, fun y ↦ ?_⟩
  · change (NormedSpace.exp (t • ρ x)).det = 1
    exact det_exp_smul_eq_one_of_trace_zero (htr x) t
  · change NormedSpace.exp (t • ρ x) * ρ y * (NormedSpace.exp (t • ρ x))ᴴ ∈ LinearMap.range ρ
    rw [exp_conj_eq_matToGenLin b₀ ρ hskew hlie x y t]
    exact ⟨_, rfl⟩

/-- Identity component of `repNormSubgroup`. -/
def repNormConn {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    Subgroup (repNormSubgroup hn ρ hlie hirr b₀ H_amb) where
  carrier := connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b₀ H_amb)
  one_mem' := mem_connectedComponent
  mul_mem' {a c} ha hc := by
    have hmul : IsPreconnected
        ((fun z : repNormSubgroup hn ρ hlie hirr b₀ H_amb ↦ a * z) ''
          connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b₀ H_amb)) :=
      isPreconnected_connectedComponent.image _ (continuous_const.mul continuous_id).continuousOn
    have hsub := hmul.subset_connectedComponent ⟨1, mem_connectedComponent, mul_one a⟩
    have hac : a * c ∈ connectedComponent a := hsub ⟨c, hc, rfl⟩
    rwa [← connectedComponent_eq ha] at hac
  inv_mem' {a} ha := by
    have hinv : IsPreconnected
        ((fun z : repNormSubgroup hn ρ hlie hirr b₀ H_amb ↦ z⁻¹) ''
          connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b₀ H_amb)) :=
      isPreconnected_connectedComponent.image _ continuous_inv.continuousOn
    exact hinv.subset_connectedComponent ⟨1, mem_connectedComponent, inv_one⟩ ⟨a, ha, rfl⟩

/-- Connected unitary matrix subgroup `repSubgroup ≤ U(n)` generated by `ρ(𝔤)`. -/
def repSubgroup {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    Subgroup (Matrix.unitaryGroup (Fin n) ℂ) :=
  (repNormConn hn b₀ ρ hlie hirr H_amb).map
    (repNormSubgroup hn ρ hlie hirr b₀ H_amb).subtype

/-- Reusable compact connected matrix Lie group `SimpleRepGroup ≤ U(n)`. -/
abbrev SimpleRepGroup {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) : Type :=
  repSubgroup hn b₀ ρ hlie hirr H_amb

private lemma isClosed_repSubgroup {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hH_cl : IsClosed (H_amb : Set (Matrix.unitaryGroup (Fin n) ℂ))) :
    IsClosed (repSubgroup hn b₀ ρ hlie hirr H_amb :
      Set (Matrix.unitaryGroup (Fin n) ℂ)) := by
  let : CompactSpace (repNormSubgroup hn ρ hlie hirr b₀ H_amb) :=
    isCompact_iff_compactSpace.mp
      (isClosed_repNormSubgroup hn ρ hlie hirr b₀ H_amb hH_cl).isCompact
  have hcp : IsCompact
      (connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b₀ H_amb)) :=
    isClosed_connectedComponent.isCompact
  have himg : (repSubgroup hn b₀ ρ hlie hirr H_amb :
      Set (Matrix.unitaryGroup (Fin n) ℂ)) =
      Subtype.val '' connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b₀ H_amb) := by
    ext u; simp [repSubgroup, repNormConn]
  rw [himg]
  exact (hcp.image continuous_subtype_val).isClosed

private lemma connectedSpace_simpleRepGroup {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    ConnectedSpace (SimpleRepGroup hn b₀ ρ hlie hirr H_amb) := by
  have himg : (repSubgroup hn b₀ ρ hlie hirr H_amb :
      Set (Matrix.unitaryGroup (Fin n) ℂ)) =
      Subtype.val '' connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b₀ H_amb) := by
    ext u; simp [repSubgroup, repNormConn]
  have hconn : IsConnected
      (Subtype.val '' connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b₀ H_amb)) :=
    isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  rw [← himg] at hconn
  exact Subtype.connectedSpace hconn

private def repExp {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb)
    (x : 𝔤) (t : ℝ) : SimpleRepGroup hn b₀ ρ hlie hirr H_amb :=
  ⟨expUnitary (t • ρ x) (skew_real_smul t (hskew x)), by
    let γ : ℝ → repNormSubgroup hn ρ hlie hirr b₀ H_amb := fun s ↦
      ⟨expUnitary (s • ρ x) (skew_real_smul s (hskew x)),
        exp_mem_repNormSubgroup hn b₀ ρ hskew htr hlie hirr H_amb hexp_H x s⟩
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk
        (Continuous.subtype_mk (continuous_matrix_exp.comp (continuous_id.smul continuous_const))
          _) _
    have hγ0 : γ 0 = 1 := by
      apply Subtype.ext; apply Subtype.ext
      change NormedSpace.exp ((0 : ℝ) • ρ x) = 1; simp
    exact ⟨γ t,
      (isConnected_range hγ_cont).isPreconnected.subset_connectedComponent ⟨0, hγ0⟩ ⟨t, rfl⟩,
      rfl⟩⟩

private def repFundRep {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    ContUnitaryRep (SimpleRepGroup hn b₀ ρ hlie hirr H_amb) n where
  ρ g := g.1.1
  ρ_one := rfl
  ρ_mul _ _ := rfl
  ρ_unitary g := (Unitary.mem_iff.mp g.1.2).2
  ρ_cont i j := Continuous.matrix_elem (continuous_subtype_val.comp continuous_subtype_val) i j

private lemma repFundRep_isSubspaceIrreducible {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb) :
    IsSubspaceIrreducible (repFundRep hn b₀ ρ hlie hirr H_amb) := by
  refine ⟨by omega, fun W hW ↦ hirr W fun x v hv ↦ ?_⟩
  have hW_cl : IsClosed (W : Set (Fin n → ℂ)) :=
    (W.restrictScalars ℝ).closed_of_finiteDimensional
  have hseq_mem : ∀ k : ℕ,
      (((1 / (k + 1 : ℝ) : ℝ) : ℂ)⁻¹) •
        (((repFundRep hn b₀ ρ hlie hirr H_amb).ρ
          (repExp hn b₀ ρ hskew htr hlie hirr H_amb hexp_H x (1 / (k + 1 : ℝ)))).mulVec v -
            v) ∈ W := fun k ↦
    W.smul_mem _ (W.sub_mem
      (hW (repExp hn b₀ ρ hskew htr hlie hirr H_amb hexp_H x (1 / (k + 1 : ℝ))) v hv) hv)
  have hseq_lim : Tendsto (fun k : ℕ ↦
      (((1 / (k + 1 : ℝ) : ℝ) : ℂ)⁻¹) •
        (((repFundRep hn b₀ ρ hlie hirr H_amb).ρ
          (repExp hn b₀ ρ hskew htr hlie hirr H_amb hexp_H x (1 / (k + 1 : ℝ)))).mulVec v - v))
      atTop (𝓝 ((ρ x).mulVec v)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hentry : ∀ j : Fin n,
        Tendsto (fun k : ℕ ↦
          (((1 / (k + 1 : ℝ) : ℝ) : ℂ)⁻¹) *
            (NormedSpace.exp ((1 / (k + 1 : ℝ)) • ρ x) i j -
              (1 : Matrix (Fin n) (Fin n) ℂ) i j))
          atTop (𝓝 (ρ x i j)) := fun j ↦ by
      have hd0 := hasDerivAt_ex_matrix_exp_entry (ρ x) 0 i j
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd0
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, zero_add] at hd0
      have hnhds : Tendsto (fun k : ℕ ↦ (1 / (k + 1 : ℝ) : ℝ)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Filter.Eventually.of_forall fun k ↦ one_div_ne_zero (by positivity)⟩
      exact (hd0.comp hnhds).congr fun k ↦ by
        dsimp only [Function.comp]; rw [Complex.real_smul, Complex.ofReal_inv]
    have hsum_t := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ ↦
      (hentry j).mul_const (v j)
    have hgoal : ((ρ x).mulVec v) i = ∑ j : Fin n, ρ x i j * v j := rfl
    rw [hgoal]
    refine hsum_t.congr fun k ↦ ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hv_id : v i = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec v i := by simp
    rw [show (repFundRep hn b₀ ρ hlie hirr H_amb).ρ
        (repExp hn b₀ ρ hskew htr hlie hirr H_amb hexp_H x (1 / (k + 1 : ℝ))) =
        NormedSpace.exp ((1 / (k + 1 : ℝ)) • ρ x) from rfl]
    conv_rhs => rw [hv_id]
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact hW_cl.mem_of_tendsto hseq_lim (Filter.Eventually.of_forall hseq_mem)
private def repConjLin {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (u : repNormSubgroup hn ρ hlie hirr b₀ H_amb) : 𝔤 →ₗ[ℝ] 𝔤 :=
  let e_ρ := LinearEquiv.ofInjective ρ (rep_injective_of_irred hn ρ hlie hirr)
  { toFun := fun x ↦ e_ρ.symm ⟨u.1.1 * ρ x * u.1.1ᴴ, u.2.2.2 x⟩
    map_add' := fun x y ↦ by
      apply e_ρ.injective; apply Subtype.ext
      simp [e_ρ.apply_symm_apply, map_add, Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun r x ↦ by
      apply e_ρ.injective; apply Subtype.ext
      simp [e_ρ.apply_symm_apply, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }

private lemma repConjLin_ρ {d n : ℕ} (hn : 2 ≤ n)
    (b₀ : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (u : repNormSubgroup hn ρ hlie hirr b₀ H_amb) (x : 𝔤) :
    ρ (repConjLin hn b₀ ρ hlie hirr H_amb u x) = u.1.1 * ρ x * u.1.1ᴴ :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective ρ (rep_injective_of_irred hn ρ hlie hirr)).apply_symm_apply
      ⟨u.1.1 * ρ x * u.1.1ᴴ, u.2.2.2 x⟩)

private def repAdMatR {d n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (u : repNormSubgroup hn ρ hlie hirr b H_amb) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix b b (repConjLin hn b ρ hlie hirr H_amb u)

private lemma repAdMatR_entry {d n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (u : repNormSubgroup hn ρ hlie hirr b H_amb) (i j : Fin d) :
    repAdMatR hn b ρ hlie hirr H_amb u i j =
      frobInner (ρ (b i)) (u.1.1 * ρ (b j) * u.1.1ᴴ) := by
  have hb_repr : ∀ (z : 𝔤) (k : Fin d), b.repr z k = frobInner (ρ (b k)) (ρ z) := by
    intro z k
    conv_rhs => rw [← b.sum_repr z, map_sum]
    have hs : ∀ (s : Finset (Fin d)),
        frobInner (ρ (b k)) (∑ r ∈ s, ρ ((b.repr z r) • b r)) =
          ∑ r ∈ s, (b.repr z r) * frobInner (ρ (b k)) (ρ (b r)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [frobInner_zero_right]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, map_smul, frobInner_add_right, frobInner_smul_right,
          Finset.sum_insert ha, ih]
    rw [hs Finset.univ]; simp [hb_orth]
  unfold repAdMatR
  rw [LinearMap.toMatrix_apply, hb_repr, repConjLin_ρ]

private lemma map_ofReal_mul_ex {m : ℕ} (L M : Matrix (Fin m) (Fin m) ℝ) :
    (L * M).map Complex.ofReal = L.map Complex.ofReal * M.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private def repNormToAut {d n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    repNormSubgroup hn ρ hlie hirr b H_amb →* AdjointCompactSimpleGroup4D.genAutFull b where
  toFun u :=
    let M : Matrix (Fin d) (Fin d) ℝ := repAdMatR hn b ρ hlie hirr H_amb u
    let MC : Matrix (Fin d) (Fin d) ℂ := M.map Complex.ofReal
    have hMTM : Mᵀ * M = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M,
        repAdMatR_entry hn b ρ hb_orth hlie hirr H_amb u]
      have hsum : (∑ k : Fin d,
          frobInner (ρ (b k)) (u.1.1 * ρ (b i) * u.1.1ᴴ) *
            frobInner (ρ (b k)) (u.1.1 * ρ (b j) * u.1.1ᴴ)) =
          frobInner (u.1.1 * ρ (b i) * u.1.1ᴴ) (u.1.1 * ρ (b j) * u.1.1ᴴ) := by
        let zi := repConjLin hn b ρ hlie hirr H_amb u (b i)
        let zj := repConjLin hn b ρ hlie hirr H_amb u (b j)
        rw [← repConjLin_ρ hn b ρ hlie hirr H_amb u (b i),
            ← repConjLin_ρ hn b ρ hlie hirr H_amb u (b j)]
        change (∑ k : Fin d, frobInner (ρ (b k)) (ρ zi) * frobInner (ρ (b k)) (ρ zj)) =
          frobInner (ρ zi) (ρ zj)
        conv_rhs => rw [← b.sum_repr zi, ← b.sum_repr zj, map_sum, map_sum]
        have hbi : ∀ (z : 𝔤) (k : Fin d), b.repr z k = frobInner (ρ (b k)) (ρ z) := by
          intro z k; conv_rhs => rw [← b.sum_repr z, map_sum]
          have hs : ∀ s : Finset (Fin d),
              frobInner (ρ (b k)) (∑ r ∈ s, ρ ((b.repr z r) • b r)) =
                ∑ r ∈ s, b.repr z r * frobInner (ρ (b k)) (ρ (b r)) := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp [frobInner_zero_right]
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, map_smul, frobInner_add_right, frobInner_smul_right,
                Finset.sum_insert ha, ih]
          rw [hs Finset.univ]; simp [hb_orth]
        have hs2 : ∀ s : Finset (Fin d),
            frobInner (∑ p ∈ s, ρ ((b.repr zi p) • b p)) (∑ q : Fin d, ρ ((b.repr zj q) • b q)) =
              ∑ p ∈ s, b.repr zi p * frobInner (ρ (b p)) (ρ zj) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp [frobInner_zero_left]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, map_smul, frobInner_add_left, frobInner_smul_left,
              Finset.sum_insert ha, ih, ← map_sum, b.sum_repr zj]
        rw [hs2 Finset.univ]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hbi zi k]
      rw [hsum, frobInner_unitary_conj u.1, hb_orth, Matrix.one_apply]
    have hMMT : M * Mᵀ = 1 := mul_eq_one_comm.mp hMTM
    have hMC_conj : MCᴴ = Mᵀ.map Complex.ofReal := by
      ext i j; simp [MC]
    have hMC_u : MC ∈ Matrix.unitaryGroup (Fin d) ℂ := by
      rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, hMC_conj]
      simp only [MC]
      refine ⟨?_, ?_⟩
      · rw [← map_ofReal_mul_ex, hMTM]
        exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
      · rw [← map_ofReal_mul_ex, hMMT]
        exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
    have hmat_eq : AdjointCompactSimpleGroup4D.matToGenLin b MC =
        repConjLin hn b ρ hlie hirr H_amb u := by
      have hre : MC.map Complex.re = M := by ext i j; simp [MC]
      refine LinearMap.ext fun x ↦ b.equivFun.injective ?_
      simp only [AdjointCompactSimpleGroup4D.matToGenLin, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Matrix.toLin'_apply, b.equivFun.apply_symm_apply, hre]
      exact LinearMap.toMatrix_mulVec_repr b b (repConjLin hn b ρ hlie hirr H_amb u) x
    ⟨⟨MC, hMC_u⟩, fun i j ↦ by simp [MC], fun x y ↦ by
      rw [hmat_eq]
      apply rep_injective_of_irred hn ρ hlie hirr
      rw [repConjLin_ρ, hlie, hlie, repConjLin_ρ, repConjLin_ρ]
      have hu1 : u.1.1ᴴ * u.1.1 = 1 := (Unitary.mem_iff.mp u.1.2).1
      calc u.1.1 * (ρ x * ρ y - ρ y * ρ x) * u.1.1ᴴ
          = u.1.1 * ρ x * (u.1.1ᴴ * u.1.1) * ρ y * u.1.1ᴴ -
            u.1.1 * ρ y * (u.1.1ᴴ * u.1.1) * ρ x * u.1.1ᴴ := by
              rw [hu1, Matrix.mul_one, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
              simp only [Matrix.mul_assoc]
        _ = (u.1.1 * ρ x * u.1.1ᴴ) * (u.1.1 * ρ y * u.1.1ᴴ) -
            (u.1.1 * ρ y * u.1.1ᴴ) * (u.1.1 * ρ x * u.1.1ᴴ) := by
              simp only [Matrix.mul_assoc]⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    ext i j
    simp only [Matrix.map_apply, repAdMatR_entry hn b ρ hb_orth hlie hirr H_amb 1 i j]
    change (frobInner (ρ (b i)) (1 * ρ (b j) * (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ) : ℂ) =
      (1 : Matrix (Fin d) (Fin d) ℂ) i j
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hb_orth, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' u v := by
    apply Subtype.ext; apply Subtype.ext
    have hcomp : repConjLin hn b ρ hlie hirr H_amb (u * v) =
        repConjLin hn b ρ hlie hirr H_amb u ∘ₗ repConjLin hn b ρ hlie hirr H_amb v := by
      refine LinearMap.ext fun x ↦ rep_injective_of_irred hn ρ hlie hirr ?_
      rw [LinearMap.comp_apply, repConjLin_ρ, repConjLin_ρ, repConjLin_ρ]
      change (u.1.1 * v.1.1) * ρ x * (u.1.1 * v.1.1)ᴴ = _
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    change (LinearMap.toMatrix b b (repConjLin hn b ρ hlie hirr H_amb (u * v))).map
        Complex.ofReal =
      (repAdMatR hn b ρ hlie hirr H_amb u).map Complex.ofReal *
        (repAdMatR hn b ρ hlie hirr H_amb v).map Complex.ofReal
    rw [hcomp, LinearMap.toMatrix_comp b b b, map_ofReal_mul_ex]; rfl

private lemma continuous_repNormToAut {d n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    Continuous (repNormToAut hn b ρ hb_orth hlie hirr H_amb) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  refine continuous_matrix fun i j ↦ ?_
  have hfn : (fun u : repNormSubgroup hn ρ hlie hirr b H_amb ↦
      ((repAdMatR hn b ρ hlie hirr H_amb u).map Complex.ofReal) i j) =
      fun u ↦ (frobInner (ρ (b i)) (u.1.1 * ρ (b j) * u.1.1ᴴ) : ℂ) := by
    ext u; simp [repAdMatR_entry hn b ρ hb_orth hlie hirr H_amb u i j]
  rw [hfn]
  have hU : Continuous (fun u : repNormSubgroup hn ρ hlie hirr b H_amb ↦ u.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hconj : Continuous (fun u : repNormSubgroup hn ρ hlie hirr b H_amb ↦
      u.1.1 * ρ (b j) * u.1.1ᴴ) :=
    (hU.matrix_mul continuous_const).matrix_mul hU.matrix_conjTranspose
  have hfrob : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ frobInner (ρ (b i)) M) := by
    unfold frobInner
    exact Complex.continuous_re.comp
      (Continuous.matrix_trace (continuous_const.matrix_mul continuous_id))
  exact Complex.continuous_ofReal.comp (hfrob.comp hconj)

/-- Canonical central covering homomorphism `SimpleRepGroup →* AdjointCompactGroup b`. -/
def repCoverHom {d n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    SimpleRepGroup hn b ρ hlie hirr H_amb →*
      AdjointCompactSimpleGroup4D.AdjointCompactGroup b where
  toFun g :=
    let u : repNormSubgroup hn ρ hlie hirr b H_amb :=
      ⟨g.1, by rcases g.2 with ⟨w, _, hw⟩; rw [← hw]; exact w.2⟩
    ⟨(repNormToAut hn b ρ hb_orth hlie hirr H_amb u).1, by
      have hu_conn : u ∈ connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b H_amb) := by
        rcases g.2 with ⟨w, hw_conn, hw_eq⟩
        have hwu : w = u := Subtype.ext hw_eq
        rwa [← hwu]
      have himg : IsPreconnected
          ((repNormToAut hn b ρ hb_orth hlie hirr H_amb) ''
            connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b H_amb)) :=
        isPreconnected_connectedComponent.image _
          (continuous_repNormToAut hn b ρ hb_orth hlie hirr H_amb).continuousOn
      have h1 : (1 : AdjointCompactSimpleGroup4D.genAutFull b) ∈
          (repNormToAut hn b ρ hb_orth hlie hirr H_amb) ''
            connectedComponent (1 : repNormSubgroup hn ρ hlie hirr b H_amb) :=
        ⟨1, mem_connectedComponent, map_one _⟩
      exact ⟨repNormToAut hn b ρ hb_orth hlie hirr H_amb u,
        himg.subset_connectedComponent h1 ⟨u, hu_conn, rfl⟩, rfl⟩⟩
  map_one' := by
    apply AdjointCompactSimpleGroup4D.adjointCompactGroup_ext
    exact congrArg (fun z : AdjointCompactSimpleGroup4D.genAutFull b ↦ z.1.1)
      (map_one (repNormToAut hn b ρ hb_orth hlie hirr H_amb))
  map_mul' g₁ g₂ := by
    apply AdjointCompactSimpleGroup4D.adjointCompactGroup_ext
    exact congrArg (fun z : AdjointCompactSimpleGroup4D.genAutFull b ↦ z.1.1)
      ((repNormToAut hn b ρ hb_orth hlie hirr H_amb).map_mul
        ⟨g₁.1, by rcases g₁.2 with ⟨w, _, hw⟩; rw [← hw]; exact w.2⟩
        ⟨g₂.1, by rcases g₂.2 with ⟨w, _, hw⟩; rw [← hw]; exact w.2⟩)
private lemma continuous_repCoverHom {d n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)) :
    Continuous (repCoverHom hn b ρ hb_orth hlie hirr H_amb) := by
  let toNorm : SimpleRepGroup hn b ρ hlie hirr H_amb →
      repNormSubgroup hn ρ hlie hirr b H_amb :=
    fun g ↦ ⟨g.1, by rcases g.2 with ⟨w, _, hw⟩; rw [← hw]; exact w.2⟩
  have hcont_norm : Continuous toNorm := Continuous.subtype_mk continuous_subtype_val _
  exact Continuous.subtype_mk
    (continuous_subtype_val.comp
      ((continuous_repNormToAut hn b ρ hb_orth hlie hirr H_amb).comp hcont_norm)) _

omit [LieAlgebra.IsSimple ℝ 𝔤] in
private lemma genAdMatC_im_ex {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔤) (x : 𝔤) (i j : Fin d) :
    (AdjointCompactSimpleGroup4D.genAdMatC b x i j).im = 0 := by
  simp [AdjointCompactSimpleGroup4D.genAdMatC]

private lemma repCoverHom_repExp {d n : ℕ} (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (had_skew : ∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
      -AdjointCompactSimpleGroup4D.genAdMatR b x)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb)
    (x : 𝔤) (t : ℝ) :
    repCoverHom hn b ρ hb_orth hlie hirr H_amb
        (repExp hn b ρ hskew htr hlie hirr H_amb hexp_H x t) =
      AdjointCompactSimpleGroup4D.adjointExp b had_skew x t := by
  apply Subtype.ext; apply Subtype.ext
  ext i j
  change ((repAdMatR hn b ρ hlie hirr H_amb
      ⟨expUnitary (t • ρ x) (skew_real_smul t (hskew x)), _⟩).map Complex.ofReal) i j =
    NormedSpace.exp (t • AdjointCompactSimpleGroup4D.genAdMatC b x) i j
  rw [Matrix.map_apply, repAdMatR_entry hn b ρ hb_orth hlie hirr H_amb]
  change (frobInner (ρ (b i))
      (NormedSpace.exp (t • ρ x) * ρ (b j) * (NormedSpace.exp (t • ρ x))ᴴ) : ℂ) = _
  rw [exp_conj_eq_matToGenLin b ρ hskew hlie x (b j) t]
  set E := NormedSpace.exp (t • AdjointCompactSimpleGroup4D.genAdMatC b x)
  have hE_im : ∀ p q : Fin d, (E p q).im = 0 := by
    intro p q
    have hpow : ∀ (k : ℕ) (a c : Fin d),
        (((t • AdjointCompactSimpleGroup4D.genAdMatC b x) ^ k) a c).im = 0 := by
      intro k; induction k with
      | zero => intro a c; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
      | succ r ih =>
        intro a c; rw [pow_succ]
        simp only [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, ih, Matrix.smul_apply,
          Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, genAdMatC_im_ex, mul_zero,
          zero_mul, add_zero, Finset.sum_const_zero]
    have hsum := (matrix_exp_hasSum (t • AdjointCompactSimpleGroup4D.genAdMatC b x)).tendsto_sum_nat
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M p q).im) :=
      Complex.continuous_im.comp ((continuous_apply q).comp (continuous_apply p))
    have hlim := (hcont.tendsto _).comp hsum
    have hpart : ∀ N : ℕ, ((∑ k ∈ Finset.range N,
        (k !⁻¹ : ℚ) • (t • AdjointCompactSimpleGroup4D.genAdMatC b x) ^ k) p q).im = 0 := by
      intro N
      simp only [Matrix.sum_apply, Matrix.smul_apply, rat_inv_factorial_smul_eq_real,
        Complex.real_smul, Complex.im_sum, Complex.mul_im, Complex.ofReal_im, hpow,
        mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    have hconst : ((fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M p q).im) ∘
        fun N ↦ ∑ k ∈ Finset.range N,
          (k !⁻¹ : ℚ) • (t • AdjointCompactSimpleGroup4D.genAdMatC b x) ^ k) = fun _ ↦ 0 := by
      ext N; exact hpart N
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hyt : AdjointCompactSimpleGroup4D.matToGenLin b E (b j) =
      ∑ k : Fin d, (E k j).re • b k := by
    apply b.equivFun.injective; rw [map_sum]; ext k
    simp [AdjointCompactSimpleGroup4D.matToGenLin, Matrix.mulVec, dotProduct, Finsupp.single_apply]
  rw [hyt, map_sum]
  have hs : ∀ s : Finset (Fin d),
      frobInner (ρ (b i)) (∑ k ∈ s, ρ ((E k j).re • b k)) =
        ∑ k ∈ s, (E k j).re * frobInner (ρ (b i)) (ρ (b k)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [frobInner_zero_right]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, map_smul, frobInner_add_right, frobInner_smul_right,
        Finset.sum_insert ha, ih]
  rw [hs Finset.univ]
  simp only [hb_orth, mul_ite, mul_one, mul_zero]
  apply Complex.ext
  · simp
  · simp [hE_im i j]

private lemma exp_conj_unitary {m : ℕ} (u : Matrix.unitaryGroup (Fin m) ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    u.1 * NormedSpace.exp A * u.1ᴴ = NormedSpace.exp (u.1 * A * u.1ᴴ) := by
  have hu1 : u.1ᴴ * u.1 = 1 := (Unitary.mem_iff.mp u.2).1
  have hpow : ∀ k : ℕ, (u.1 * A * u.1ᴴ) ^ k = u.1 * A ^ k * u.1ᴴ := by
    intro k; induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one]
      exact ((Unitary.mem_iff.mp u.2).2).symm
    | succ r ih =>
      rw [pow_succ, ih]
      calc (u.1 * A ^ r * u.1ᴴ) * (u.1 * A * u.1ᴴ)
          = u.1 * A ^ r * ((u.1ᴴ * u.1) * A) * u.1ᴴ := by simp only [Matrix.mul_assoc]
        _ = u.1 * A ^ (r + 1) * u.1ᴴ := by
            rw [hu1, Matrix.one_mul, Matrix.mul_assoc u.1 (A ^ r) A, ← pow_succ]
  let ψ : Matrix (Fin m) (Fin m) ℂ →+ Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun M ↦ u.1 * M * u.1ᴴ
      map_zero' := by simp
      map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul] }
  have hψ_cont : Continuous ψ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hsum1 : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (u.1 * A * u.1ᴴ) ^ k)
      (u.1 * NormedSpace.exp A * u.1ᴴ) := by
    refine ((matrix_exp_hasSum A).map ψ hψ_cont).congr_fun fun k ↦ ?_
    change (k.factorial : ℚ)⁻¹ • (u.1 * A * u.1ᴴ) ^ k = u.1 * ((k.factorial : ℚ)⁻¹ • A ^ k) * u.1ᴴ
    rw [hpow k, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  exact ((matrix_exp_hasSum (u.1 * A * u.1ᴴ)).unique hsum1).symm

private lemma surjective_repCoverHom {d n : ℕ} (hd : 2 ≤ d) (hd_max : d ≤ 500) (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (had_skew : ∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
      -AdjointCompactSimpleGroup4D.genAdMatR b x)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb) :
    Function.Surjective (repCoverHom hn b ρ hb_orth hlie hirr H_amb) := by
  let S_exp : Set (AdjointCompactSimpleGroup4D.AdjointCompactGroup b) :=
    {h | ∃ (x : 𝔤) (t : ℝ), h = AdjointCompactSimpleGroup4D.adjointExp b had_skew x t}
  let K : Subgroup (AdjointCompactSimpleGroup4D.AdjointCompactGroup b) := Subgroup.closure S_exp
  have hK_le : K ≤ (repCoverHom hn b ρ hb_orth hlie hirr H_amb).range := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨x, t, rfl⟩
    exact ⟨repExp hn b ρ hskew htr hlie hirr H_amb hexp_H x t,
      repCoverHom_repExp hn b ρ hb_orth had_skew hskew htr hlie hirr H_amb hexp_H x t⟩
  have hconj_S : ∀ (g : AdjointCompactSimpleGroup4D.AdjointCompactGroup b) (x : 𝔤) (t : ℝ),
      g * AdjointCompactSimpleGroup4D.adjointExp b had_skew x t * g⁻¹ =
        AdjointCompactSimpleGroup4D.adjointExp b had_skew
          (AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 x) t := by
    intro g x t
    rcases g.2 with ⟨ag, _, hag⟩
    have hg_im : ∀ i j : Fin d, (g.1.1 i j).im = 0 := by rw [← hag]; exact ag.2.1
    have hg_aut : ∀ y z : 𝔤,
        AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 ⁅y, z⁆ =
          ⁅AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 y,
            AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 z⁆ := by
      rw [← hag]; exact ag.2.2
    have hginv_eq : (g⁻¹ : AdjointCompactSimpleGroup4D.AdjointCompactGroup b).1.1 = g.1.1ᴴ := by
      have hl : (g⁻¹).1.1 * g.1.1 = 1 := by change ((g⁻¹ * g).1.1) = 1; simp
      have hr : g.1.1 * g.1.1ᴴ = 1 := (Unitary.mem_iff.mp g.1.2).2
      calc (g⁻¹).1.1 = (g⁻¹).1.1 * (g.1.1 * g.1.1ᴴ) := by rw [hr, Matrix.mul_one]
        _ = ((g⁻¹).1.1 * g.1.1) * g.1.1ᴴ := by rw [← Matrix.mul_assoc]
        _ = g.1.1ᴴ := by rw [hl, Matrix.one_mul]
    have hmat_conj : g.1.1 * AdjointCompactSimpleGroup4D.genAdMatC b x * g.1.1ᴴ =
        AdjointCompactSimpleGroup4D.genAdMatC b
          (AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 x) := by
      have hg_re_mul : (g.1.1.map Complex.re) * (g.1.1ᴴ.map Complex.re) = 1 := by
        have hr : g.1.1 * g.1.1ᴴ = 1 := (Unitary.mem_iff.mp g.1.2).2
        ext i j
        have he := congrArg Complex.re (congrFun (congrFun hr i) j)
        simp only [Matrix.mul_apply, Complex.re_sum, Complex.mul_re, Matrix.conjTranspose_apply,
          Complex.star_def, Complex.conj_re, Complex.conj_im, hg_im, neg_zero, mul_zero, sub_zero,
          Matrix.map_apply] at he ⊢
        rw [he, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hre_eq : (g.1.1 * AdjointCompactSimpleGroup4D.genAdMatC b x * g.1.1ᴴ).map Complex.re =
          AdjointCompactSimpleGroup4D.genAdMatR b
            (AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 x) := by
        ext i j
        have hv : ∀ w : Fin d → ℝ,
            ((g.1.1 * AdjointCompactSimpleGroup4D.genAdMatC b x * g.1.1ᴴ).map Complex.re).mulVec w =
              (AdjointCompactSimpleGroup4D.genAdMatR b
                (AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 x)).mulVec w := fun w ↦ by
          have hmul3 : (g.1.1 * AdjointCompactSimpleGroup4D.genAdMatC b x * g.1.1ᴴ).map Complex.re =
              (g.1.1.map Complex.re) * AdjointCompactSimpleGroup4D.genAdMatR b x *
                (g.1.1ᴴ.map Complex.re) := by
            ext p q
            simp [AdjointCompactSimpleGroup4D.genAdMatC, Matrix.mul_apply, Complex.re_sum,
              Complex.mul_re, hg_im]
          rw [hmul3]
          set z := b.equivFun.symm w
          have hz : b.equivFun z = w := b.equivFun.apply_symm_apply w
          rw [← hz]
          have hrhs := LinearMap.toMatrix_mulVec_repr b b
            (LieAlgebra.ad ℝ 𝔤 (AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 x)) z
          change AdjointCompactSimpleGroup4D.genAdMatR b
              (AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 x) *ᵥ b.equivFun z =
            b.equivFun ⁅AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 x, z⁆ at hrhs
          rw [hrhs]
          set z' := AdjointCompactSimpleGroup4D.matToGenLin b g.1.1ᴴ z
          have hgz' : AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 z' = z := by
            apply b.equivFun.injective
            simp only [z', AdjointCompactSimpleGroup4D.matToGenLin, LinearMap.comp_apply,
              LinearEquiv.coe_coe, Matrix.toLin'_apply, b.equivFun.apply_symm_apply,
              Matrix.mulVec_mulVec, hg_re_mul, Matrix.one_mulVec]
          conv_rhs => rw [← hgz', ← hg_aut x z']
          simp only [AdjointCompactSimpleGroup4D.matToGenLin, LinearMap.comp_apply,
            LinearEquiv.coe_coe, Matrix.toLin'_apply, b.equivFun.apply_symm_apply]
          have had_z' : (AdjointCompactSimpleGroup4D.genAdMatR b x).mulVec (b.equivFun z') =
              b.equivFun ⁅x, z'⁆ :=
            LinearMap.toMatrix_mulVec_repr b b (LieAlgebra.ad ℝ 𝔤 x) z'
          rw [← had_z']
          have hz'v : b.equivFun z' = ((g.1.1)ᴴ.map Complex.re).mulVec (b.equivFun z) := by
            simp only [z', AdjointCompactSimpleGroup4D.matToGenLin, LinearMap.comp_apply,
              LinearEquiv.coe_coe, Matrix.toLin'_apply, b.equivFun.apply_symm_apply]
          rw [hz'v, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        have he := congrFun (hv (Pi.single j 1)) i
        rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he
      ext i j; apply Complex.ext
      · have h := congrFun (congrFun hre_eq i) j
        simpa [AdjointCompactSimpleGroup4D.genAdMatC] using h
      · simp [AdjointCompactSimpleGroup4D.genAdMatC, Matrix.mul_apply, Complex.im_sum,
          Complex.mul_im, hg_im]
    apply Subtype.ext; apply Subtype.ext
    change g.1.1 * NormedSpace.exp (t • AdjointCompactSimpleGroup4D.genAdMatC b x) * (g⁻¹).1.1 =
      NormedSpace.exp
        (t • AdjointCompactSimpleGroup4D.genAdMatC b
          (AdjointCompactSimpleGroup4D.matToGenLin b g.1.1 x))
    rw [hginv_eq, exp_conj_unitary g.1, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hmat_conj]
  have hK_norm : K.Normal := ⟨fun n hn g ↦ by
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨x, t, rfl⟩
      rw [hconj_S]
      exact Subgroup.subset_closure ⟨_, t, rfl⟩
    · simp
    · intro u v _ _ hu hv
      have : g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group
      rw [this]; exact K.mul_mem hu hv
    · intro u _ hu
      have : g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ := by group
      rw [this]; exact K.inv_mem hu⟩
  have hK_ne_bot : K ≠ ⊥ := by
    obtain ⟨x₀, y₀, hne⟩ := simple_nonabelian b hd
    intro hbot
    have hA_ne : AdjointCompactSimpleGroup4D.genAdMatC b x₀ ≠ 0 := by
      intro h0
      have hr : AdjointCompactSimpleGroup4D.genAdMatR b x₀ = 0 := by
        ext i j
        have h := congrArg Complex.re (congrFun (congrFun h0 i) j)
        simpa [AdjointCompactSimpleGroup4D.genAdMatC] using h
      have hv := LinearMap.toMatrix_mulVec_repr b b (LieAlgebra.ad ℝ 𝔤 x₀) y₀
      change (AdjointCompactSimpleGroup4D.genAdMatR b x₀).mulVec (b.equivFun y₀) =
        b.equivFun ⁅x₀, y₀⁆ at hv
      rw [hr, Matrix.zero_mulVec] at hv
      exact hne (b.equivFun.injective (hv.symm.trans (map_zero _).symm))
    have hall1 : ∀ s : ℝ,
        NormedSpace.exp (s • AdjointCompactSimpleGroup4D.genAdMatC b x₀) = 1 := fun s ↦ by
      have hm : AdjointCompactSimpleGroup4D.adjointExp b had_skew x₀ s ∈ K :=
        Subgroup.subset_closure ⟨x₀, s, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hm
      exact congrArg (fun z : AdjointCompactSimpleGroup4D.AdjointCompactGroup b ↦ z.1.1) hm
    apply hA_ne
    ext i j
    have hd0 := hasDerivAt_ex_matrix_exp_entry (AdjointCompactSimpleGroup4D.genAdMatC b x₀) 0 i j
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hd0
    have hconst : (fun s : ℝ ↦
        NormedSpace.exp (s • AdjointCompactSimpleGroup4D.genAdMatC b x₀) i j) =
        fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ) i j := funext fun s ↦ by rw [hall1 s]
    rw [hconst] at hd0
    exact hd0.unique (hasDerivAt_const 0 _)
  have hK_top : K = ⊤ :=
    (AdjointCompactSimpleGroup4D.adjointCompactGroup_normal_dichotomy b hd hd_max had_skew
      LieAlgebra.IsSimple.eq_bot_or_eq_top (simple_nonabelian b hd) K hK_norm).resolve_left
      hK_ne_bot
  have hrng_top : (repCoverHom hn b ρ hb_orth hlie hirr H_amb).range = ⊤ :=
    eq_top_iff.mpr (hK_top ▸ hK_le)
  exact MonoidHom.range_eq_top.mp hrng_top
private lemma nth_roots_sep_dist {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ : ℂ}
    (hc₁ : c₁ ^ n = 1) (hc₂ : c₂ ^ n = 1) (hne : c₁ ≠ c₂) :
    (1 / (2 * (n : ℝ))) ≤ ‖c₁ - c₂‖ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnorm₁ : ‖c₁‖ = 1 := by
    have h1 : ‖c₁‖ ^ n = 1 := by rw [← norm_pow, hc₁, norm_one]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg c₁) (by omega) |>.mp h1
  have hnorm₂ : ‖c₂‖ = 1 := by
    have h1 : ‖c₂‖ ^ n = 1 := by rw [← norm_pow, hc₂, norm_one]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg c₂) (by omega) |>.mp h1
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm₂; norm_num at hnorm₂
  let z : ℂ := c₁ / c₂
  have hz_pow : z ^ n = 1 := by dsimp [z]; rw [div_pow, hc₁, hc₂, div_one]
  have hz_norm : ‖z‖ = 1 := by dsimp [z]; rw [norm_div, hnorm₁, hnorm₂, div_one]
  have hz_ne1 : z ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hc₂_ne).mp h1)
  have hdiff_eq : ‖c₁ - c₂‖ = ‖z - 1‖ := by
    have hid : c₁ - c₂ = (z - 1) * c₂ := by dsimp [z]; field_simp [hc₂_ne]
    rw [hid, norm_mul, hnorm₂, mul_one]
  rw [hdiff_eq]
  by_contra hlt
  push Not at hlt
  have hgeom : (∑ k ∈ Finset.range n, z ^ k) * (z - 1) = 0 := by
    rw [geom_sum_mul, hz_pow, sub_self]
  have hsum0 : (∑ k ∈ Finset.range n, z ^ k) = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne1)
  have hre_pos : 0 < (∑ k ∈ Finset.range n, z ^ k).re := by
    rw [Complex.re_sum]
    have hterm : ∀ k ∈ Finset.range n, (1 / 2 : ℝ) < (z ^ k).re := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hk_norm : ‖z ^ k - 1‖ ≤ (k : ℝ) * ‖z - 1‖ := by
        rw [← geom_sum_mul z k, norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖∑ j ∈ Finset.range k, z ^ j‖
            ≤ ∑ j ∈ Finset.range k, ‖z ^ j‖ := norm_sum_le _ _
          _ = ∑ _j ∈ Finset.range k, (1 : ℝ) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [norm_pow, hz_norm, one_pow]
          _ = (k : ℝ) := by simp
      have hk_lt : (k : ℝ) * ‖z - 1‖ < 1 / 2 := by
        have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hk.le
        calc (k : ℝ) * ‖z - 1‖ ≤ (n : ℝ) * ‖z - 1‖ :=
              mul_le_mul_of_nonneg_right hk_le (norm_nonneg _)
          _ < (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left hlt hn_pos
          _ = 1 / 2 := by field_simp [hn_pos.ne']
      have habs : |(z ^ k).re - 1| < 1 / 2 := by
        have hre : (z ^ k).re - 1 = (z ^ k - 1).re := by simp
        rw [hre]
        exact (Complex.abs_re_le_norm _).trans_lt (hk_norm.trans_lt hk_lt)
      linarith [(abs_lt.mp habs).1]
    have hcard : ((Finset.range n).card : ℝ) = n := by simp
    calc (0 : ℝ) < ∑ _k ∈ Finset.range n, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; positivity
      _ < ∑ k ∈ Finset.range n, (z ^ k).re :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
  rw [hsum0, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

private lemma repCoverHom_ker_eq_center_and_scalar {d n : ℕ}
    (hd : 2 ≤ d) (hd_max : d ≤ 500) (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (had_skew : ∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
      -AdjointCompactSimpleGroup4D.genAdMatR b x)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hschur : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ x : 𝔤, M * ρ x = ρ x * M) → M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • 1)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb) :
    (repCoverHom hn b ρ hb_orth hlie hirr H_amb).ker =
        Subgroup.center (SimpleRepGroup hn b ρ hlie hirr H_amb) ∧
      ∀ g ∈ Subgroup.center (SimpleRepGroup hn b ρ hlie hirr H_amb),
        ∃ c : ℂ, c ^ n = 1 ∧ g.1.1 = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  have hsurj := surjective_repCoverHom hd hd_max hn b ρ hb_orth had_skew hskew htr hlie hirr
    H_amb hexp_H
  have hker_scalar : ∀ g ∈ (repCoverHom hn b ρ hb_orth hlie hirr H_amb).ker,
      ∃ c : ℂ, c ^ n = 1 ∧ g.1.1 = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    let u : repNormSubgroup hn ρ hlie hirr b H_amb :=
      ⟨g.1, by rcases g.2 with ⟨w, _, hw⟩; rw [← hw]; exact w.2⟩
    have hmat1 : repAdMatR hn b ρ hlie hirr H_amb u = 1 := by
      have hg1 : (repAdMatR hn b ρ hlie hirr H_amb u).map Complex.ofReal = 1 :=
        congrArg (fun z : AdjointCompactSimpleGroup4D.AdjointCompactGroup b ↦ z.1.1) hg
      ext i j
      have he := congrArg Complex.re (congrFun (congrFun hg1 i) j)
      rw [Matrix.map_apply, Complex.ofReal_re, Matrix.one_apply] at he
      rw [Matrix.one_apply]
      split_ifs at he ⊢ <;> simpa using he
    have hcomm : ∀ x : 𝔤, g.1.1 * ρ x = ρ x * g.1.1 := by
      intro x
      have hconj_id : repConjLin hn b ρ hlie hirr H_amb u x = x := by
        apply b.equivFun.injective
        change (b.repr (repConjLin hn b ρ hlie hirr H_amb u x) : Fin d → ℝ) = (b.repr x : Fin d → ℝ)
        rw [← LinearMap.toMatrix_mulVec_repr b b (repConjLin hn b ρ hlie hirr H_amb u) x]
        change (repAdMatR hn b ρ hlie hirr H_amb u).mulVec (b.equivFun x) = b.equivFun x
        rw [hmat1, Matrix.one_mulVec]
      have hρ := repConjLin_ρ hn b ρ hlie hirr H_amb u x
      rw [hconj_id] at hρ
      have hu_mul := congrArg (· * g.1.1) hρ
      have hhh : g.1.1ᴴ * g.1.1 = 1 := (Unitary.mem_iff.mp g.1.2).1
      dsimp [u] at hu_mul
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hhh, Matrix.mul_one] at hu_mul
      exact hu_mul.symm
    have hsc := hschur g.1.1 hcomm
    let c := g.1.1 ⟨0, by omega⟩ ⟨0, by omega⟩
    have hdet1 : g.1.1.det = 1 := u.2.2.1
    rw [hsc, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hdet1
    exact ⟨c, hdet1, hsc⟩
  have hker_le_cent : (repCoverHom hn b ρ hb_orth hlie hirr H_amb).ker ≤
      Subgroup.center (SimpleRepGroup hn b ρ hlie hirr H_amb) := by
    intro g hg
    obtain ⟨c, _, hsc⟩ := hker_scalar g hg
    rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext; apply Subtype.ext
    change h.1.1 * g.1.1 = g.1.1 * h.1.1
    rw [hsc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, Matrix.one_mul]
  have hcent_le_ker : Subgroup.center (SimpleRepGroup hn b ρ hlie hirr H_amb) ≤
      (repCoverHom hn b ρ hb_orth hlie hirr H_amb).ker := by
    intro g hg
    rw [Subgroup.mem_center_iff] at hg
    have hcent_ad : repCoverHom hn b ρ hb_orth hlie hirr H_amb g ∈
        Subgroup.center (AdjointCompactSimpleGroup4D.AdjointCompactGroup b) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨x, rfl⟩ := hsurj y
      rw [← map_mul, hg x, map_mul]
    rw [AdjointCompactSimpleGroup4D.adjointCompactGroup_center_eq_bot b had_skew
      LieAlgebra.IsSimple.eq_bot_or_eq_top (simple_nonabelian b hd), Subgroup.mem_bot] at hcent_ad
    exact hcent_ad
  have heq := le_antisymm hker_le_cent hcent_le_ker
  exact ⟨heq, fun g hg ↦ hker_scalar g (heq ▸ hg)⟩

private lemma repCenter_finite {d n : ℕ}
    (hd : 2 ≤ d) (hd_max : d ≤ 500) (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (had_skew : ∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
      -AdjointCompactSimpleGroup4D.genAdMatR b x)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hschur : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ x : 𝔤, M * ρ x = ρ x * M) → M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • 1)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hH_cl : IsClosed (H_amb : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb) :
    (Subgroup.center (SimpleRepGroup hn b ρ hlie hirr H_amb) :
      Set (SimpleRepGroup hn b ρ hlie hirr H_amb)).Finite := by
  let G := SimpleRepGroup hn b ρ hlie hirr H_amb
  let : CompactSpace G :=
    isCompact_iff_compactSpace.mp (isClosed_repSubgroup hn b ρ hlie hirr H_amb hH_cl).isCompact
  have hsc_all := (repCoverHom_ker_eq_center_and_scalar hd hd_max hn b ρ hb_orth had_skew hskew
    htr hlie hirr hschur H_amb hexp_H).2
  have hZ_cl : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hZ_comp : IsCompact (Subgroup.center G : Set G) := hZ_cl.isCompact
  let i₀ : Fin n := ⟨0, by omega⟩
  have hdisc : DiscreteTopology (Subgroup.center G) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨z, hz⟩
    obtain ⟨cz, hcz_pow, hcz_eq⟩ := hsc_all z hz
    let U : Set G := {g : G | ‖g.1.1 i₀ i₀ - cz‖ < 1 / (2 * (n : ℝ))}
    have hU_open : IsOpen U := by
      have hent : Continuous (fun g : G ↦ g.1.1 i₀ i₀) :=
        Continuous.matrix_elem (continuous_subtype_val.comp continuous_subtype_val) i₀ i₀
      have hcont : Continuous (fun g : G ↦ ‖g.1.1 i₀ i₀ - cz‖) :=
        (hent.sub continuous_const).norm
      exact isOpen_lt hcont continuous_const
    have hpre : (Subtype.val ⁻¹' U : Set (Subgroup.center G)) = {⟨z, hz⟩} := by
      ext ⟨w, hw⟩
      simp only [Set.mem_preimage, U, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
      refine ⟨fun hlt ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨cw, hcw_pow, hcw_eq⟩ := hsc_all w hw
        have hw00 : w.1.1 i₀ i₀ = cw := by simp [hcw_eq]
        rw [hw00] at hlt
        by_contra hne
        have hcw_ne : cw ≠ cz := fun hc ↦ hne (Subtype.ext (Subtype.ext (by rw [hcw_eq, hcz_eq,
          hc])))
        linarith [nth_roots_sep_dist hn hcw_pow hcz_pow hcw_ne]
      · have hz00 : w.1.1 i₀ i₀ = cz := by rw [h, hcz_eq]; simp
        rw [hz00, sub_self, norm_zero]
        positivity
    rw [← hpre]
    exact hU_open.preimage continuous_subtype_val
  let : CompactSpace (Subgroup.center G) := isCompact_iff_compactSpace.mp hZ_comp
  let : Finite (Subgroup.center G) := finite_of_compact_of_discrete
  exact Set.toFinite _
private lemma rep_closedNormal_dichotomy {d n : ℕ}
    (hd : 2 ≤ d) (hd_max : d ≤ 500) (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (had_skew : ∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
      -AdjointCompactSimpleGroup4D.genAdMatR b x)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hschur : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ x : 𝔤, M * ρ x = ρ x * M) → M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • 1)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hH_cl : IsClosed (H_amb : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb)
    (N : Subgroup (SimpleRepGroup hn b ρ hlie hirr H_amb))
    (hN : N.Normal)
    (hN_cl : IsClosed (N : Set (SimpleRepGroup hn b ρ hlie hirr H_amb))) :
    N = ⊤ ∨ N ≤ Subgroup.center (SimpleRepGroup hn b ρ hlie hirr H_amb) := by
  let G := SimpleRepGroup hn b ρ hlie hirr H_amb
  let π := repCoverHom hn b ρ hb_orth hlie hirr H_amb
  have hsurj := surjective_repCoverHom hd hd_max hn b ρ hb_orth had_skew hskew htr hlie hirr
    H_amb hexp_H
  have hker_eq := (repCoverHom_ker_eq_center_and_scalar hd hd_max hn b ρ hb_orth had_skew hskew
    htr hlie hirr hschur H_amb hexp_H).1
  have hmap_norm : (N.map π).Normal := Subgroup.Normal.map hN π hsurj
  rcases AdjointCompactSimpleGroup4D.adjointCompactGroup_normal_dichotomy b hd hd_max had_skew
      LieAlgebra.IsSimple.eq_bot_or_eq_top (simple_nonabelian b hd) (N.map π) hmap_norm with
    hbot | htop
  · right
    rw [← hker_eq]
    intro g hg
    have hm : π g ∈ N.map π := ⟨g, hg, rfl⟩
    rwa [hbot, Subgroup.mem_bot] at hm
  · left
    let : ConnectedSpace G := connectedSpace_simpleRepGroup hn b ρ hlie hirr H_amb
    have hZ_fin := repCenter_finite hd hd_max hn b ρ hb_orth had_skew hskew htr hlie hirr hschur
      H_amb hH_cl hexp_H
    let S_out : Set G := {z : G | z ∈ Subgroup.center G ∧ z ∉ N}
    have hS_fin : S_out.Finite := hZ_fin.subset fun _ hz ↦ hz.1
    have hcompl : (N : Set G)ᶜ = ⋃ z ∈ S_out, (fun g : G ↦ g * z⁻¹) ⁻¹' (N : Set G) := by
      ext g
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, Set.mem_preimage, S_out,
        Set.mem_ofPred_eq]
      refine ⟨fun hgN ↦ ?_, ?_⟩
      · have hπg : π g ∈ N.map π := by rw [htop]; trivial
        rcases hπg with ⟨n, hn, hn_eq⟩
        let z : G := n⁻¹ * g
        have hz_ker : z ∈ π.ker := by
          rw [MonoidHom.mem_ker]; dsimp [z]; rw [map_mul, map_inv, hn_eq, inv_mul_cancel]
        have hz_cent : z ∈ Subgroup.center G := hker_eq ▸ hz_ker
        have hz_notN : z ∉ N := fun hzN ↦ hgN (by
          have : g = n * z := (mul_inv_cancel_left n g).symm
          rw [this]; exact N.mul_mem hn hzN)
        refine ⟨z, ⟨hz_cent, hz_notN⟩, ?_⟩
        have hgz : g * z⁻¹ = n := by
          simp only [z, _root_.mul_inv_rev, mul_inv_cancel_left]
          exact inv_inv n
        rwa [hgz]
      · rintro ⟨z, ⟨_, hz_notN⟩, hgzN⟩ hgN
        exact hz_notN (by
          have : z = (g * z⁻¹)⁻¹ * g := by
            rw [_root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]
          rw [this]; exact N.mul_mem (N.inv_mem hgzN) hgN)
    have hcompl_cl : IsClosed (N : Set G)ᶜ := by
      rw [hcompl]
      exact hS_fin.isClosed_biUnion fun z _ ↦
        hN_cl.preimage (continuous_id.mul continuous_const)
    have hN_clopen : IsClopen (N : Set G) := ⟨hN_cl, isClosed_compl_iff.mp hcompl_cl⟩
    exact SetLike.ext' (hN_clopen.eq_univ ⟨1, N.one_mem⟩)

private lemma isSimpleGroup_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) [IsSimpleGroup B] : IsSimpleGroup A where
  exists_pair_ne := by
    obtain ⟨b₁, b₂, hne⟩ := exists_pair_ne B
    exact ⟨e.symm b₁, e.symm b₂, fun h ↦ hne (by simpa using congrArg e h)⟩
  eq_bot_or_eq_top_of_normal N hN := by
    have hmap_norm : (N.map e.toMonoidHom).Normal :=
      Subgroup.Normal.map hN e.toMonoidHom e.surjective
    rcases @IsSimpleGroup.eq_bot_or_eq_top_of_normal B _ _ (N.map e.toMonoidHom) hmap_norm with
      hb | ht
    · left; rw [eq_bot_iff]; intro x hx
      have hm : e x ∈ N.map e.toMonoidHom := ⟨x, hx, rfl⟩
      rw [hb, Subgroup.mem_bot] at hm
      exact e.injective (hm.trans (map_one e).symm)
    · right; rw [eq_top_iff]; intro x _
      have hm : e x ∈ N.map e.toMonoidHom := by rw [ht]; trivial
      rcases hm with ⟨y, hy, hy_eq⟩
      exact e.injective hy_eq ▸ hy

private lemma rep_adjointSimple {d n : ℕ}
    (hd : 2 ≤ d) (hd_max : d ≤ 500) (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (had_skew : ∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
      -AdjointCompactSimpleGroup4D.genAdMatR b x)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hschur : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ x : 𝔤, M * ρ x = ρ x * M) → M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • 1)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb) :
    IsSimpleGroup
      (SimpleRepGroup hn b ρ hlie hirr H_amb ⧸
        Subgroup.center (SimpleRepGroup hn b ρ hlie hirr H_amb)) := by
  have hsurj := surjective_repCoverHom hd hd_max hn b ρ hb_orth had_skew hskew htr hlie hirr
    H_amb hexp_H
  have hker_eq := (repCoverHom_ker_eq_center_and_scalar hd hd_max hn b ρ hb_orth had_skew hskew
    htr hlie hirr hschur H_amb hexp_H).1
  have : IsSimpleGroup (AdjointCompactSimpleGroup4D.AdjointCompactGroup b ⧸
      Subgroup.center (AdjointCompactSimpleGroup4D.AdjointCompactGroup b)) :=
    AdjointCompactSimpleGroup4D.adjoint_isSimpleGroup b hd hd_max had_skew
      LieAlgebra.IsSimple.eq_bot_or_eq_top (simple_nonabelian b hd)
  have hZ : Subgroup.center (AdjointCompactSimpleGroup4D.AdjointCompactGroup b) = ⊥ :=
    AdjointCompactSimpleGroup4D.adjointCompactGroup_center_eq_bot b had_skew
      LieAlgebra.IsSimple.eq_bot_or_eq_top (simple_nonabelian b hd)
  let e1 := QuotientGroup.quotientMulEquivOfEq hker_eq.symm
  let e2 := QuotientGroup.quotientKerEquivOfSurjective
    (repCoverHom hn b ρ hb_orth hlie hirr H_amb) hsurj
  let e3 := (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  exact isSimpleGroup_of_mulEquiv ((e1.trans e2).trans e3.symm)

private lemma hasDerivAt_exp_conj_zero {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ = -X) (p q : Fin n) :
    HasDerivAt (fun s : ℝ ↦
      (NormedSpace.exp (s • X) * Y * (NormedSpace.exp (s • X))ᴴ) p q)
      ((X * Y - Y * X) p q) 0 := by
  have hconj_eq : ∀ s : ℝ,
      (NormedSpace.exp (s • X))ᴴ = NormedSpace.exp (s • (-X)) := fun s ↦ by
    have hunit : NormedSpace.exp (s • X) * (NormedSpace.exp (s • X))ᴴ = 1 :=
      (Unitary.mem_iff.mp (exp_mem_unitaryGroup_of_skew (skew_real_smul s hX))).2
    have hm : NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • X) = 1 := by
      have hc : Commute (s • (-X)) (s • X) := by
        change (s • (-X)) * (s • X) = (s • X) * (s • (-X))
        simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      rw [← Matrix.exp_add_of_commute _ _ hc, smul_neg, neg_add_cancel, NormedSpace.exp_zero]
    calc (NormedSpace.exp (s • X))ᴴ
        = (NormedSpace.exp (s • (-X)) * NormedSpace.exp (s • X)) *
            (NormedSpace.exp (s • X))ᴴ := by rw [hm, Matrix.one_mul]
      _ = NormedSpace.exp (s • (-X)) *
            (NormedSpace.exp (s • X) * (NormedSpace.exp (s • X))ᴴ) := by rw [Matrix.mul_assoc]
      _ = NormedSpace.exp (s • (-X)) := by rw [hunit, Matrix.mul_one]
  have hfn_c : (fun s : ℝ ↦ (NormedSpace.exp (s • X) * Y * (NormedSpace.exp (s • X))ᴴ) p q) =
      fun s : ℝ ↦ (NormedSpace.exp (s • X) * Y * NormedSpace.exp (s • (-X))) p q := by
    ext s; rw [hconj_eq s]
  rw [hfn_c]
  have hdE0 : ∀ a k : Fin n,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • X) a k) (X a k) 0 := fun a k ↦ by
    simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      hasDerivAt_ex_matrix_exp_entry X 0 a k
  have hdL : ∀ a c : Fin n,
      HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • X) * Y) a c) ((X * Y) a c) 0 := fun a c ↦ by
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun k _ ↦
      (hdE0 a k).mul_const (Y k c)
    refine (hs.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply]
  have hdR : ∀ a c : Fin n,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-X)) a c) ((-X) a c) 0 := fun a c ↦ by
    simpa [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      hasDerivAt_ex_matrix_exp_entry (-X) 0 a c
  have hp2 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun k _ ↦
    (hdL p k).mul (hdR k q)
  refine (hp2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  swap
  · simp [Matrix.mul_apply]
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.neg_apply, mul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  change (∑ k : Fin n, (X * Y) p k * (1 : Matrix (Fin n) (Fin n) ℂ) k q) +
      -(∑ k : Fin n, Y p k * X k q) = (X * Y - Y * X) p q
  rw [Finset.sum_eq_single q (by intro k _ hkq; simp [Matrix.one_apply_ne hkq])
    (by intro h; exact absurd (Finset.mem_univ q) h)]
  simp [Matrix.sub_apply, Matrix.mul_apply, sub_eq_add_neg]

private lemma one_param_adjoint_exp_eq {d : ℕ}
    {b : Module.Basis (Fin d) ℝ 𝔤}
    (w : ℝ → AdjointCompactSimpleGroup4D.AdjointCompactGroup b)
    (hw0 : w 0 = 1)
    (hw_mul : ∀ s r : ℝ, w (s + r) = w s * w r)
    (AX : Matrix (Fin d) (Fin d) ℂ)
    (hd0 : ∀ i j : Fin d, HasDerivAt (fun s : ℝ ↦ (w s).1.1 i j) (AX i j) 0)
    (t : ℝ) :
    (w t).1.1 = NormedSpace.exp (t • AX) := by
  have _hsimple := (inferInstance : LieAlgebra.IsSimple ℝ 𝔤)
  have hd_s : ∀ s : ℝ, ∀ i j : Fin d,
      HasDerivAt (fun r : ℝ ↦ (w r).1.1 i j) (((w s).1.1 * AX) i j) s := fun s i j ↦ by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun k _ ↦
      (hd0 k j).const_mul ((w s).1.1 i k)
    have hshift : HasDerivAt
        (fun r : ℝ ↦ ∑ k ∈ Finset.univ, (w s).1.1 i k * (w (r - s)).1.1 k j)
        (∑ k ∈ Finset.univ, (w s).1.1 i k * AX k j) s :=
      HasDerivAt.comp_sub_const (f := fun r : ℝ ↦
        ∑ k ∈ Finset.univ, (w s).1.1 i k * (w r).1.1 k j) s s (by rw [sub_self]; exact hsum)
    refine (hshift.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    · simp [Matrix.mul_apply]
    · have h1 : w r = w s * w (r - s) := by rw [← hw_mul]; congr 1; ring
      have hr : (w r).1.1 = (w s).1.1 * (w (r - s)).1.1 := congrArg (fun z ↦ z.1.1) h1
      simp only [hr, Matrix.mul_apply]
  let Q : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ (w s).1.1 * NormedSpace.exp (s • (-AX))
  have hQ_const : ∀ i j : Fin d, Q t i j = Q 0 i j := fun i j ↦ by
    refine complex_const_of_deriv_zero (f := fun r ↦ Q r i j) (fun s ↦ ?_) t
    have hdE : ∀ a c : Fin d,
        HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-AX)) a c)
          ((-AX * NormedSpace.exp (s • (-AX))) a c) s := fun a c ↦ by
      have h := hasDerivAt_ex_matrix_exp_entry (-AX) s a c
      rwa [exp_smul_comm_self_ex (-AX) s] at h
    have hprod := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun k _ ↦
      (hd_s s i k).mul (hdE k j)
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    swap
    · simp [Q, Matrix.mul_apply]
    have hz : ((w s).1.1 * AX) * NormedSpace.exp (s • (-AX)) +
        (w s).1.1 * (-AX * NormedSpace.exp (s • (-AX))) = 0 := by noncomm_ring
    have hsum_eq : (∑ k : Fin d, (((w s).1.1 * AX) i k * NormedSpace.exp (s • (-AX)) k j +
        (w s).1.1 i k * (-AX * NormedSpace.exp (s • (-AX))) k j)) =
        (((w s).1.1 * AX) * NormedSpace.exp (s • (-AX)) +
          (w s).1.1 * (-AX * NormedSpace.exp (s • (-AX)))) i j := by
      simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    rw [hsum_eq, hz, Matrix.zero_apply]
  have hQ_one : Q t = 1 := by
    ext i j; rw [hQ_const i j]
    have hw0_m : (w 0).1.1 = 1 := by rw [hw0]; rfl
    simp [Q, hw0_m]
  have hmul_id : NormedSpace.exp (t • (-AX)) * NormedSpace.exp (t • AX) = 1 := by
    have hc : Commute (t • (-AX)) (t • AX) := by
      change (t • (-AX)) * (t • AX) = (t • AX) * (t • (-AX))
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [← Matrix.exp_add_of_commute _ _ hc, smul_neg, neg_add_cancel, NormedSpace.exp_zero]
  calc (w t).1.1 = (w t).1.1 * (NormedSpace.exp (t • (-AX)) * NormedSpace.exp (t • AX)) := by
        rw [hmul_id, Matrix.mul_one]
    _ = Q t * NormedSpace.exp (t • AX) := by dsimp [Q]; rw [Matrix.mul_assoc]
    _ = NormedSpace.exp (t • AX) := by rw [hQ_one, Matrix.one_mul]
private lemma lieTangent_repSubgroup_eq {d n : ℕ}
    (hd : 2 ≤ d) (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (had_skew : ∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
      -AdjointCompactSimpleGroup4D.genAdMatR b x)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hschur : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ x : 𝔤, M * ρ x = ρ x * M) → M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • 1)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hH_cl : IsClosed (H_amb : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb) :
    lieTangent (repSubgroup hn b ρ hlie hirr H_amb)
      (isClosed_repSubgroup hn b ρ hlie hirr H_amb hH_cl) = LinearMap.range ρ := by
  refine le_antisymm ?_ ?_
  · intro X hX
    let G := SimpleRepGroup hn b ρ hlie hirr H_amb
    let π := repCoverHom hn b ρ hb_orth hlie hirr H_amb
    let u : ℝ → G := fun s ↦ ⟨expUnitary (s • X) (skew_real_smul s hX.1), hX.2 s⟩
    have hu0 : u 0 = 1 := by
      apply Subtype.ext; apply Subtype.ext; change NormedSpace.exp ((0 : ℝ) • X) = 1; simp
    have hu_mul : ∀ s r : ℝ, u (s + r) = u s * u r := fun s r ↦ by
      apply Subtype.ext; apply Subtype.ext
      change NormedSpace.exp ((s + r) • X) = NormedSpace.exp (s • X) * NormedSpace.exp (r • X)
      have hc : Commute (s • X) (r • X) := by
        change (s • X) * (r • X) = (r • X) * (s • X)
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, smul_smul, smul_smul, mul_comm]
      rw [add_smul, Matrix.exp_add_of_commute _ _ hc]
    have hX_tr0 : X.trace = 0 := trace_eq_zero_of_det_exp_eq_one fun s ↦ by
      rcases (u s).2 with ⟨wn, _, hwn⟩
      exact (congrArg (fun z : Matrix.unitaryGroup (Fin n) ℂ ↦ z.1.det) hwn.symm).trans wn.2.2.1
    let w : ℝ → AdjointCompactSimpleGroup4D.AdjointCompactGroup b := fun s ↦ π (u s)
    let AX : Matrix (Fin d) (Fin d) ℂ :=
      (Matrix.of fun i j ↦ frobInner (ρ (b i)) (X * ρ (b j) - ρ (b j) * X)).map Complex.ofReal
    have hAX_skew : AXᴴ = -AX := by
      ext i j
      simp only [AX, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.of_apply,
        Complex.star_def, Complex.conj_ofReal, Matrix.neg_apply, ← Complex.ofReal_neg]
      congr 1
      linarith [frobInner_comm_skew hX.1 (hskew (b i)) (hskew (b j)),
        frobInner_symm (X * ρ (b i) - ρ (b i) * X) (ρ (b j))]
    have hd_w0 : ∀ i j : Fin d, HasDerivAt (fun s : ℝ ↦ (w s).1.1 i j) (AX i j) 0 := by
      intro i j
      have hfn : (fun s : ℝ ↦ (w s).1.1 i j) = fun s : ℝ ↦
          (frobInner (ρ (b i))
            (NormedSpace.exp (s • X) * ρ (b j) * (NormedSpace.exp (s • X))ᴴ) : ℂ) := by
        ext s
        change ((repAdMatR hn b ρ hlie hirr H_amb _).map Complex.ofReal) i j = _
        rw [Matrix.map_apply, repAdMatR_entry hn b ρ hb_orth hlie hirr H_amb]; rfl
      rw [hfn]
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun p _ ↦
        HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun q _ ↦
          (hasDerivAt_exp_conj_zero X (ρ (b j)) hX.1 q p).const_mul ((ρ (b i))ᴴ p q)
      have hre := (hasDerivAt_re_ex hsum).ofReal_comp
      refine (hre.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
      · simp [AX, frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      · simp [frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hw_exp := one_param_adjoint_exp_eq w (by dsimp [w]; rw [hu0, map_one])
      (fun s r ↦ by dsimp [w]; rw [hu_mul, map_mul]) AX hd_w0
    have hAX_tan : AX ∈ lieTangent (AdjointCompactSimpleGroup4D.adjointSubgroup b)
        (AdjointCompactSimpleGroup4D.isClosed_adjointSubgroup b) := by
      refine ⟨hAX_skew, fun t ↦ ?_⟩
      have heq : expUnitary (t • AX) (skew_real_smul t hAX_skew) = (w t).1 :=
        Subtype.ext (hw_exp t).symm
      rw [heq]; exact (w t).2
    rw [AdjointCompactSimpleGroup4D.lieTangent_adjointSubgroup_eq b hd had_skew
      LieAlgebra.IsSimple.eq_bot_or_eq_top (simple_nonabelian b hd)] at hAX_tan
    rcases hAX_tan with ⟨z, hz_eq⟩
    have hcomm_mem : ∀ j : Fin d, X * ρ (b j) - ρ (b j) * X ∈ LinearMap.range ρ := fun j ↦ by
      have hcl : IsClosed (LinearMap.range ρ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
        (LinearMap.range ρ).closed_of_finiteDimensional
      have hseq_mem : ∀ k : ℕ,
          ((1 / (k + 1 : ℝ) : ℝ)⁻¹) •
            ((u (1 / (k + 1 : ℝ))).1.1 * ρ (b j) * (u (1 / (k + 1 : ℝ))).1.1ᴴ - ρ (b j)) ∈
          LinearMap.range ρ := fun k ↦ by
        rcases (u (1 / (k + 1 : ℝ))).2 with ⟨wn, _, hwn⟩
        have hm : (u (1 / (k + 1 : ℝ))).1.1 * ρ (b j) * (u (1 / (k + 1 : ℝ))).1.1ᴴ ∈
            LinearMap.range ρ := by rw [← hwn]; exact wn.2.2.2 (b j)
        exact (LinearMap.range ρ).smul_mem _ ((LinearMap.range ρ).sub_mem hm ⟨b j, rfl⟩)
      have hlim : Tendsto (fun k : ℕ ↦
          ((1 / (k + 1 : ℝ) : ℝ)⁻¹) •
            ((u (1 / (k + 1 : ℝ))).1.1 * ρ (b j) * (u (1 / (k + 1 : ℝ))).1.1ᴴ - ρ (b j)))
          atTop (𝓝 (X * ρ (b j) - ρ (b j) * X)) := by
        refine tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦ ?_
        have hd_pq := hasDerivAt_exp_conj_zero X (ρ (b j)) hX.1 p q
        rw [hasDerivAt_iff_tendsto_slope_zero] at hd_pq
        simp only [zero_smul, NormedSpace.exp_zero, Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.mul_one, zero_add] at hd_pq
        have hnhds : Tendsto (fun k : ℕ ↦ (1 / (k + 1 : ℝ) : ℝ)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
            Filter.Eventually.of_forall fun k ↦ one_div_ne_zero (by positivity)⟩
        exact (hd_pq.comp hnhds).congr fun k ↦ by
          dsimp only [Function.comp, u]; simp [Matrix.smul_apply, Matrix.sub_apply]
      exact hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall hseq_mem)
    have hcomm_z : ∀ y : 𝔤, (X - ρ z) * ρ y = ρ y * (X - ρ z) := by
      have hbi : ∀ (v : 𝔤) (i : Fin d), b.repr v i = frobInner (ρ (b i)) (ρ v) := fun v i ↦ by
        conv_rhs => rw [← b.sum_repr v, map_sum]
        have hs : ∀ s : Finset (Fin d),
            frobInner (ρ (b i)) (∑ r ∈ s, ρ ((b.repr v r) • b r)) =
              ∑ r ∈ s, b.repr v r * frobInner (ρ (b i)) (ρ (b r)) := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp [frobInner_zero_right]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, map_smul, frobInner_add_right, frobInner_smul_right,
              Finset.sum_insert ha, ih]
        rw [hs Finset.univ]; simp [hb_orth]
      have hbj_eq : ∀ j : Fin d, X * ρ (b j) - ρ (b j) * X = ρ ⁅z, b j⁆ := fun j ↦ by
        rcases hcomm_mem j with ⟨wj, hwj⟩
        have hwj_eq : wj = ⁅z, b j⁆ := by
          apply b.repr.injective; ext i
          rw [hbi, hbi, hwj]
          have he := congrArg Complex.re (congrFun (congrFun hz_eq i) j)
          simp only [AdjointCompactSimpleGroup4D.genAdMatC, LinearMap.coe_mk, AddHom.coe_mk,
            Matrix.map_apply, Complex.ofReal_re, AX, Matrix.of_apply] at he
          rw [← he, AdjointCompactSimpleGroup4D.genAdMatR, LinearMap.toMatrix_apply,
            LieAlgebra.ad_apply, hbi]
        rw [← hwj, hwj_eq]
      intro y
      conv_lhs => rw [← b.sum_repr y, map_sum]
      conv_rhs => rw [← b.sum_repr y, map_sum]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
      have h1 := hbj_eq j; rw [hlie] at h1
      rw [Matrix.sub_mul, Matrix.mul_sub]; ext p q
      have hpq := congrFun (congrFun h1 p) q
      simp only [Matrix.sub_apply] at hpq ⊢; linear_combination hpq
    have hsc := hschur (X - ρ z) hcomm_z
    have htr_diff : (X - ρ z).trace = 0 := by rw [Matrix.trace_sub, hX_tr0, htr z, sub_self]
    rw [hsc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htr_diff
    have hc0 : (X - ρ z) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 :=
      (mul_eq_zero.mp htr_diff).resolve_right (by exact_mod_cast (by omega : n ≠ 0))
    exact ⟨z, (sub_eq_zero.mp (by rw [hsc, hc0, zero_smul])).symm⟩
  · rintro X ⟨x, rfl⟩
    refine ⟨hskew x, fun t ↦ (repExp hn b ρ hskew htr hlie hirr H_amb hexp_H x t).2⟩

private def simpleRepIsCompactConnectedSimpleLieGroup {d n : ℕ}
    (hd : 2 ≤ d) (hd_max : d ≤ 500) (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (had_skew : ∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
      -AdjointCompactSimpleGroup4D.genAdMatR b x)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hschur : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ x : 𝔤, M * ρ x = ρ x * M) → M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • 1)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hH_cl : IsClosed (H_amb : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb)
    [CompactSpace (SimpleRepGroup hn b ρ hlie hirr H_amb)]
    (Q : CentralQuotientDatum)
    (hcard : Nat.card (Subgroup.center (SimpleRepGroup hn b ρ hlie hirr H_amb)) = Q.centerOrder) :
    IsCompactConnectedSimpleLieGroup (SimpleRepGroup hn b ρ hlie hirr H_amb) where
  connected := connectedSpace_simpleRepGroup hn b ρ hlie hirr H_amb
  repDim := n
  hrepDim := hn
  carrier :=
    { rep := repFundRep hn b ρ hlie hirr H_amb
      two_le_dim := hn
      subspace_irred := repFundRep_isSubspaceIrreducible hn b ρ hskew htr hlie hirr H_amb hexp_H }
  quotientDatum := Q
  hCenter_finite :=
    (repCenter_finite hd hd_max hn b ρ hb_orth had_skew hskew htr hlie hirr hschur H_amb hH_cl
      hexp_H).to_subtype
  hCenter_card := hcard
  hClosedNormal_dichotomy :=
    rep_closedNormal_dichotomy hd hd_max hn b ρ hb_orth had_skew hskew htr hlie hirr hschur
      H_amb hH_cl hexp_H
  hAdjointSimple :=
    rep_adjointSimple hd hd_max hn b ρ hb_orth had_skew hskew htr hlie hirr hschur H_amb hexp_H

private lemma simpleLieDim_simpleRep_eq {d n : ℕ}
    (hd : 2 ≤ d) (hd_max : d ≤ 500) (hn : 2 ≤ n)
    (b : Module.Basis (Fin d) ℝ 𝔤)
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hb_orth : ∀ i j : Fin d, frobInner (ρ (b i)) (ρ (b j)) = if i = j then 1 else 0)
    (had_skew : ∀ x : 𝔤, (AdjointCompactSimpleGroup4D.genAdMatR b x)ᵀ =
      -AdjointCompactSimpleGroup4D.genAdMatR b x)
    (hskew : ∀ x : 𝔤, (ρ x)ᴴ = -ρ x)
    (htr : ∀ x : 𝔤, (ρ x).trace = 0)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x)
    (hirr : ∀ W : Submodule ℂ (Fin n → ℂ),
      (∀ x : 𝔤, ∀ v ∈ W, (ρ x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hschur : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (∀ x : 𝔤, M * ρ x = ρ x * M) → M = M ⟨0, by omega⟩ ⟨0, by omega⟩ • 1)
    (H_amb : Subgroup (Matrix.unitaryGroup (Fin n) ℂ))
    (hH_cl : IsClosed (H_amb : Set (Matrix.unitaryGroup (Fin n) ℂ)))
    (hexp_H : ∀ (x : 𝔤) (t : ℝ),
      expUnitary (t • ρ x) (skew_real_smul t (hskew x)) ∈ H_amb)
    [CompactSpace (SimpleRepGroup hn b ρ hlie hirr H_amb)]
    (Q : CentralQuotientDatum)
    (hcard : Nat.card (Subgroup.center (SimpleRepGroup hn b ρ hlie hirr H_amb)) = Q.centerOrder) :
    simpleLieDim
      (simpleRepIsCompactConnectedSimpleLieGroup hd hd_max hn b ρ hb_orth had_skew hskew htr hlie
        hirr hschur H_amb hH_cl hexp_H Q hcard) = d := by
  have : FiniteDimensional ℝ 𝔤 := Module.Finite.of_basis b
  let L := simpleRepIsCompactConnectedSimpleLieGroup hd hd_max hn b ρ hb_orth had_skew hskew htr
    hlie hirr hschur H_amb hH_cl hexp_H Q hcard
  have hmem_sub : ∀ u : Matrix.unitaryGroup (Fin n) ℂ,
      u ∈ carrierRange L ↔ u ∈ repSubgroup hn b ρ hlie hirr H_amb :=
    fun u ↦ ⟨by rintro ⟨g, rfl⟩; exact g.2, fun hu ↦ ⟨⟨u, hu⟩, rfl⟩⟩
  have htan : lieTangent (carrierRange L) (isClosed_carrierRange L) =
      lieTangent (repSubgroup hn b ρ hlie hirr H_amb)
        (isClosed_repSubgroup hn b ρ hlie hirr H_amb hH_cl) := by
    ext X
    exact ⟨fun ⟨hsk, hexp⟩ ↦ ⟨hsk, fun t ↦ (hmem_sub _).mp (hexp t)⟩,
      fun ⟨hsk, hexp⟩ ↦ ⟨hsk, fun t ↦ (hmem_sub _).mpr (hexp t)⟩⟩
  change Module.finrank ℝ (lieTangent (carrierRange L) (isClosed_carrierRange L)) = d
  rw [htan, lieTangent_repSubgroup_eq hd hn b ρ hb_orth had_skew hskew htr hlie hirr hschur
    H_amb hH_cl hexp_H]
  exact (LinearMap.finrank_range_of_inj (rep_injective_of_irred hn ρ hlie hirr)).trans
    ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin d))

end GenericSimpleRepGroup

end DiagonalStarAndSimpleRep
/-!
## Section 2 (`EX1`): The Compact Group `G_2 ≤ SO(7) ≤ U(7)` (`d = 7`, `dim 𝔤 = 14`)
-/

set_option maxSynthPendingDepth 6

section G2FundSection

private def realUnitarySubgroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) where
  carrier := {u | ∀ i j : Fin n, (u.1 i j).im = 0}
  one_mem' i j := by by_cases h : i = j <;> simp [h, Matrix.one_apply_ne]
  mul_mem' {a b} ha hb i j := by
    have ha' : ∀ p q : Fin n, (a.1 p q).im = 0 := ha
    have hb' : ∀ p q : Fin n, (b.1 p q).im = 0 := hb
    change ((a.1 * b.1) i j).im = 0
    simp [Matrix.mul_apply, Complex.im_sum, Complex.mul_im, ha', hb']
  inv_mem' {a} ha i j := by
    have hinv : (a⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).1 = a.1ᴴ := by
      have hl : (a⁻¹).1 * a.1 = 1 := by change (a⁻¹ * a).1 = 1; simp
      have hr : a.1 * a.1ᴴ = 1 := (Unitary.mem_iff.mp a.2).2
      calc (a⁻¹).1 = (a⁻¹).1 * (a.1 * a.1ᴴ) := by rw [hr, Matrix.mul_one]
        _ = ((a⁻¹).1 * a.1) * a.1ᴴ := by rw [← Matrix.mul_assoc]
        _ = a.1ᴴ := by rw [hl, Matrix.one_mul]
    rw [hinv, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, ha j i, neg_zero]

private lemma isClosed_realUnitarySubgroup (n : ℕ) :
    IsClosed (realUnitarySubgroup n : Set (Matrix.unitaryGroup (Fin n) ℂ)) := by
  have heq : (realUnitarySubgroup n : Set (Matrix.unitaryGroup (Fin n) ℂ)) =
      ⋂ i : Fin n, ⋂ j : Fin n, {u | (u.1 i j).im = 0} := by ext u; simp [realUnitarySubgroup]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (Complex.continuous_im.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)))
      continuous_const

private lemma exp_mem_realUnitarySubgroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hskew : Aᴴ = -A) (him : ∀ i j : Fin n, (A i j).im = 0) (t : ℝ) :
    expUnitary (t • A) (skew_real_smul t hskew) ∈ realUnitarySubgroup n := by
  intro i j
  change (NormedSpace.exp (t • A) i j).im = 0
  have hpow : ∀ (k : ℕ) (p q : Fin n), (((t • A) ^ k) p q).im = 0 := by
    intro k; induction k with
    | zero => intro p q; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ r ih =>
      intro p q; rw [pow_succ]
      simp [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Complex.im_sum,
        Complex.mul_im, ih, him]
  have hsum := (matrix_exp_hasSum (t • A)).tendsto_sum_nat
  have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i j).im) :=
    Complex.continuous_im.comp ((continuous_apply j).comp (continuous_apply i))
  have hlim := (hcont.tendsto _).comp hsum
  have hconst : ((fun M : Matrix (Fin n) (Fin n) ℂ ↦ (M i j).im) ∘
      fun N ↦ ∑ k ∈ Finset.range N, (k !⁻¹ : ℚ) • (t • A) ^ k) = fun _ ↦ 0 := by
    ext N
    simp [Matrix.sum_apply, Matrix.smul_apply, rat_inv_factorial_smul_eq_real,
      Complex.real_smul, Complex.im_sum, Complex.mul_im, hpow]
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private def g2FundRho :
    AdjointCompactSimpleGroup4D.G2RealLieAlg →ₗ[ℝ] Matrix (Fin 7) (Fin 7) ℂ where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma g2FundRho_im_zero (x : AdjointCompactSimpleGroup4D.G2RealLieAlg) (i j : Fin 7) :
    (g2FundRho x i j).im = 0 :=
  x.val.2.1.1 i j

private lemma g2FundRho_skew (x : AdjointCompactSimpleGroup4D.G2RealLieAlg) :
    (g2FundRho x)ᴴ = -g2FundRho x := by
  have htr := x.val.2.1.2
  ext i j
  have hij := congrFun (congrFun htr i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply]
  apply Complex.ext
  · simp [g2FundRho, hij]
  · simp [g2FundRho_im_zero x j i, g2FundRho_im_zero x i j]

private lemma g2FundRho_trace_zero (x : AdjointCompactSimpleGroup4D.G2RealLieAlg) :
    (g2FundRho x).trace = 0 := by
  have htr := x.val.2.1.2
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hii := congrFun (congrFun htr i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hii
  change x.val.1 i i = 0
  linear_combination (1 / 2 : ℂ) * hii

private lemma g2FundRho_lie (x y : AdjointCompactSimpleGroup4D.G2RealLieAlg) :
    g2FundRho ⁅x, y⁆ = g2FundRho x * g2FundRho y - g2FundRho y * g2FundRho x := rfl

private def g2GenElem (k : Fin 14) : AdjointCompactSimpleGroup4D.G2RealLieAlg :=
  ⟨⟨g2BasisMat k, g2BasisMat_mem k⟩⟩

private def g2DiagEigInt : Fin 7 → ℤ := ![-32, -7, -60, -39, -57, -9, -12]

private lemma g2_diag_and_edge_int_certs :
    Function.Injective g2DiagEigInt ∧
    (1 : ℤ) • (g2BasisInt 0 * g2BasisInt 0) +
      (2 : ℤ) • (g2BasisInt 0 * g2BasisInt 1) +
      (4 : ℤ) • (g2BasisInt 1 * g2BasisInt 1) +
      (8 : ℤ) • (g2BasisInt 2 * g2BasisInt 2) +
      (16 : ℤ) • (g2BasisInt 2 * g2BasisInt 3) +
      (32 : ℤ) • (g2BasisInt 3 * g2BasisInt 3) = Matrix.diagonal g2DiagEigInt ∧
    g2BasisInt 6 0 1 ≠ 0 ∧
    g2BasisInt 12 0 2 ≠ 0 ∧
    g2BasisInt 3 0 3 ≠ 0 ∧
    g2BasisInt 11 0 4 ≠ 0 ∧
    g2BasisInt 8 0 5 ≠ 0 ∧
    g2BasisInt 4 0 6 ≠ 0 := by
  decide +kernel

private theorem g2FundRho_irred_and_schur :
    (∀ W : Submodule ℂ (Fin 7 → ℂ),
      (∀ x : AdjointCompactSimpleGroup4D.G2RealLieAlg,
        ∀ v ∈ W, (g2FundRho x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ M : Matrix (Fin 7) (Fin 7) ℂ,
      (∀ x : AdjointCompactSimpleGroup4D.G2RealLieAlg, M * g2FundRho x = g2FundRho x * M) →
        M = M 0 0 • 1) := by
  let d_eig : Fin 7 → ℂ := fun i ↦ (g2DiagEigInt i : ℂ)
  have hd_inj : Function.Injective d_eig := fun i j hij ↦
    g2_diag_and_edge_int_certs.1 (Int.cast_injective hij)
  let pairs : Fin 6 → Fin 14 × Fin 14 × ℂ :=
    ![(0, 0, 1), (0, 1, 2), (1, 1, 4), (2, 2, 8), (2, 3, 16), (3, 3, 32)]
  have hdiag_C : (∑ r : Fin 6, (pairs r).2.2 •
      (g2FundRho (g2GenElem (pairs r).1) * g2FundRho (g2GenElem (pairs r).2.1))) =
      Matrix.diagonal d_eig := by
    have hcert := congrArg (Matrix.map · (Int.cast : ℤ → ℂ)) g2_diag_and_edge_int_certs.2.1
    ext i j
    have hij := congrFun (congrFun hcert i) j
    have hmul : ∀ a b : Fin 14,
        g2FundRho (g2GenElem a) * g2FundRho (g2GenElem b) =
          (g2BasisInt a * g2BasisInt b).map (Int.cast : ℤ → ℂ) := fun a b ↦ by
      ext p q; simp [g2FundRho, g2GenElem, g2BasisMat, Matrix.mul_apply]
    rw [Fin.sum_univ_six]
    simp only [pairs, Matrix.cons_val, hmul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply] at hij ⊢
    by_cases h : i = j
    · subst h; simpa [d_eig] using hij
    · simpa [Matrix.diagonal_apply_ne _ h] using hij
  refine irred_and_schur_of_diag_star (by decide : 2 ≤ 7) g2FundRho g2FundRho_skew
    d_eig hd_inj (fun W hW v hv ↦ ?_) (fun M hM ↦ ?_) (fun k hk ↦ Or.inl ?_)
  · rw [← hdiag_C, Matrix.sum_mulVec]
    refine W.sum_mem fun r _ ↦ ?_
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    exact W.smul_mem _ (hW _ _ (hW _ v hv))
  · rw [← hdiag_C, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← Matrix.mul_assoc M,
      hM _, Matrix.mul_assoc, hM _, ← Matrix.mul_assoc]
  · have hne : ∀ m : Fin 14, g2BasisInt m 0 k ≠ 0 → g2FundRho (g2GenElem m) 0 k ≠ 0 := by
      intro m hm
      simp only [g2FundRho, g2GenElem, g2BasisMat, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.map_apply]
      exact_mod_cast hm
    fin_cases k
    · exact absurd rfl hk
    · exact ⟨g2GenElem 6, hne 6 g2_diag_and_edge_int_certs.2.2.1⟩
    · exact ⟨g2GenElem 12, hne 12 g2_diag_and_edge_int_certs.2.2.2.1⟩
    · exact ⟨g2GenElem 3, hne 3 g2_diag_and_edge_int_certs.2.2.2.2.1⟩
    · exact ⟨g2GenElem 11, hne 11 g2_diag_and_edge_int_certs.2.2.2.2.2.1⟩
    · exact ⟨g2GenElem 8, hne 8 g2_diag_and_edge_int_certs.2.2.2.2.2.2.1⟩
    · exact ⟨g2GenElem 4, hne 4 g2_diag_and_edge_int_certs.2.2.2.2.2.2.2⟩

private noncomputable def g2FundBasis :
    Module.Basis (Fin 14) ℝ AdjointCompactSimpleGroup4D.G2RealLieAlg :=
  (repAdBasisPkg (by decide : 2 ≤ 7) AdjointCompactSimpleGroup4D.g2AdBasis
    g2FundRho g2FundRho_skew g2FundRho_lie g2FundRho_irred_and_schur.1).1

private lemma g2FundBasis_spec :
    (∀ i j : Fin 14, frobInner (g2FundRho (g2FundBasis i)) (g2FundRho (g2FundBasis j)) =
      if i = j then 1 else 0) ∧
    (∀ x : AdjointCompactSimpleGroup4D.G2RealLieAlg,
      (AdjointCompactSimpleGroup4D.genAdMatR g2FundBasis x)ᵀ =
        -AdjointCompactSimpleGroup4D.genAdMatR g2FundBasis x) :=
  (repAdBasisPkg (by decide : 2 ≤ 7) AdjointCompactSimpleGroup4D.g2AdBasis
    g2FundRho g2FundRho_skew g2FundRho_lie g2FundRho_irred_and_schur.1).2

/-- **EX1 (`G2FundCompactGroup`):** the compact group `G_2 ≤ SO(7) ≤ U(7)` (`d = 7`). That it is
simply connected is classical and is not proved in this file. -/
abbrev G2FundCompactGroup : Type :=
  SimpleRepGroup (by decide : 2 ≤ 7) g2FundBasis g2FundRho g2FundRho_lie
    g2FundRho_irred_and_schur.1 (realUnitarySubgroup 7)

/-- Canonical `7`-dimensional alias `G2CompactGroup := G2FundCompactGroup`. -/
abbrev G2CompactGroup : Type := G2FundCompactGroup

instance instCompactSpaceG2Fund : CompactSpace G2FundCompactGroup :=
  isCompact_iff_compactSpace.mp
    (isClosed_repSubgroup (by decide : 2 ≤ 7) g2FundBasis g2FundRho g2FundRho_lie
      g2FundRho_irred_and_schur.1 (realUnitarySubgroup 7)
      (isClosed_realUnitarySubgroup 7)).isCompact

/-- Exact center cardinality `Nat.card (Subgroup.center G2CompactGroup) = 1`. -/
theorem g2CompactGroup_center_card : Nat.card (Subgroup.center G2CompactGroup) = 1 := by
  have hbot : Subgroup.center G2CompactGroup = ⊥ := by
    rw [eq_bot_iff]; intro g hg
    obtain ⟨c, hc7, hsc⟩ := (repCoverHom_ker_eq_center_and_scalar (by decide) (by decide)
      (by decide : 2 ≤ 7) g2FundBasis g2FundRho g2FundBasis_spec.1 g2FundBasis_spec.2
      g2FundRho_skew g2FundRho_trace_zero g2FundRho_lie g2FundRho_irred_and_schur.1
      g2FundRho_irred_and_schur.2 (realUnitarySubgroup 7)
      (fun x t ↦ exp_mem_realUnitarySubgroup (g2FundRho_skew x) (g2FundRho_im_zero x) t)).2 g hg
    have him0 : c.im = 0 := by
      rcases g.2 with ⟨w, _, hw⟩
      have h00 : (g.1.1 0 0).im = 0 := by rw [← hw]; exact w.2.1 0 0
      simpa [hsc] using h00
    have hc_re : c = (c.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hre7 : c.re ^ 7 = 1 ^ 7 := by
      have h1 : ((c.re ^ 7 : ℝ) : ℂ) = (1 : ℂ) := by push_cast; rw [← hc_re]; exact hc7
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re, Complex.one_re] at h2
      rw [h2, one_pow]
    have hre1 : c.re = 1 := Odd.pow_injective (by decide : Odd 7) hre7
    apply Subtype.ext; apply Subtype.ext
    change g.1.1 = 1
    rw [hsc, hc_re, hre1]; simp
  rw [hbot]; exact Nat.card_unique

/-- `IsCompactConnectedSimpleLieGroup` witness for `G2FundCompactGroup` (`d = 7`, `dim = 14`). -/
noncomputable def g2FundIsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup G2FundCompactGroup :=
  simpleRepIsCompactConnectedSimpleLieGroup (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl : 2 ≤ 7)
    g2FundBasis g2FundRho g2FundBasis_spec.1 g2FundBasis_spec.2 g2FundRho_skew
    g2FundRho_trace_zero g2FundRho_lie g2FundRho_irred_and_schur.1 g2FundRho_irred_and_schur.2
    (realUnitarySubgroup 7) (isClosed_realUnitarySubgroup 7)
    (fun x t ↦ exp_mem_realUnitarySubgroup (g2FundRho_skew x) (g2FundRho_im_zero x) t)
    CompactSimpleGaugeFamily.g2.toCentralQuotientDatum g2CompactGroup_center_card

/-- Alias `g2IsCompactConnectedSimpleLieGroup`. -/
noncomputable abbrev g2IsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup G2CompactGroup :=
  g2FundIsCompactConnectedSimpleLieGroup

/-- Faithful `7`-dimensional gauge carrier `FaithfulGaugeCarrier G2FundCompactGroup 7`. -/
noncomputable def g2FundFaithfulGaugeCarrier : FaithfulGaugeCarrier G2FundCompactGroup 7 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup g2FundIsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- Alias `g2FaithfulGaugeCarrier`. -/
noncomputable abbrev g2FaithfulGaugeCarrier : FaithfulGaugeCarrier G2CompactGroup 7 :=
  g2FundFaithfulGaugeCarrier

/-- Exact intrinsic Lie-algebra dimension `simpleLieDim g2FundIsCompactConnectedSimpleLieGroup =
  14`. -/
theorem simpleLieDim_g2Fund_eq : simpleLieDim g2FundIsCompactConnectedSimpleLieGroup = 14 :=
  simpleLieDim_simpleRep_eq (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl : 2 ≤ 7)
    g2FundBasis g2FundRho g2FundBasis_spec.1 g2FundBasis_spec.2 g2FundRho_skew
    g2FundRho_trace_zero g2FundRho_lie g2FundRho_irred_and_schur.1 g2FundRho_irred_and_schur.2
    (realUnitarySubgroup 7) (isClosed_realUnitarySubgroup 7)
    (fun x t ↦ exp_mem_realUnitarySubgroup (g2FundRho_skew x) (g2FundRho_im_zero x) t)
    CompactSimpleGaugeFamily.g2.toCentralQuotientDatum g2CompactGroup_center_card

/-- Alias `simpleLieDim_g2_eq`. -/
theorem simpleLieDim_g2_eq : simpleLieDim g2IsCompactConnectedSimpleLieGroup = 14 :=
  simpleLieDim_g2Fund_eq

/-- Sharp `β ^ 112 * exp (-(β * δ))` four-dimensional even-box Wilson plaquette large-field bound
for `G2CompactGroup` (`8 * 14 = 112`). -/
theorem g2_plaquette_largeField_evenBox :
    8 * simpleLieDim g2IsCompactConnectedSimpleLieGroup = 112 ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D G2CompactGroup g2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ 7 - g2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 112 * Real.exp (-(β * δ)) := by
  have hdim := simpleLieDim_g2_eq
  refine ⟨by rw [hdim], ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox g2IsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb; exact hb

end G2FundSection
/-!
## Shared `E8Compact` Integer Bracket, Kronecker Spinor, & Trilinear Exponential Invariance Helpers
-/

section E8SharedHelpers

private lemma exp_preserves_trilinearC {n : ℕ}
    (T : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) → ℂ)
    (hlin1 : ∀ (a b y z : Fin n → ℂ) (c : ℂ),
      T (a + b) y z = T a y z + T b y z ∧ T (c • a) y z = c * T a y z)
    (hlin2 : ∀ (x a b z : Fin n → ℂ) (c : ℂ),
      T x (a + b) z = T x a z + T x b z ∧ T x (c • a) z = c * T x a z)
    (hlin3 : ∀ (x y a b : Fin n → ℂ) (c : ℂ),
      T x y (a + b) = T x y a + T x y b ∧ T x y (c • a) = c * T x y a)
    {A : Matrix (Fin n) (Fin n) ℂ}
    (hder : ∀ u v w : Fin n → ℂ,
      T (A.mulVec u) v w + T u (A.mulVec v) w + T u v (A.mulVec w) = 0)
    (t : ℝ) (u v w : Fin n → ℂ) :
    T ((NormedSpace.exp (t • A)).mulVec u)
      ((NormedSpace.exp (t • A)).mulVec v)
      ((NormedSpace.exp (t • A)).mulVec w) = T u v w := by
  have hsum1 : ∀ (s : Finset (Fin n)) (f : Fin n → Fin n → ℂ) (y z : Fin n → ℂ),
      T (∑ i ∈ s, f i) y z = ∑ i ∈ s, T (f i) y z := fun s f y z ↦ by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : T 0 y z = T (0 + 0) y z := by rw [add_zero]
      rw [(hlin1 0 0 y z 0).1] at h0; simp; linear_combination -h0
    | insert a s ha ih => rw [Finset.sum_insert ha, (hlin1 _ _ y z 1).1, Finset.sum_insert ha, ih]
  have hsum2 : ∀ (x : Fin n → ℂ) (s : Finset (Fin n)) (f : Fin n → Fin n → ℂ) (z : Fin n → ℂ),
      T x (∑ i ∈ s, f i) z = ∑ i ∈ s, T x (f i) z := fun x s f z ↦ by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : T x 0 z = T x (0 + 0) z := by rw [add_zero]
      rw [(hlin2 x 0 0 z 0).1] at h0; simp; linear_combination -h0
    | insert a s ha ih => rw [Finset.sum_insert ha, (hlin2 x _ _ z 1).1, Finset.sum_insert ha, ih]
  have hsum3 : ∀ (x y : Fin n → ℂ) (s : Finset (Fin n)) (f : Fin n → Fin n → ℂ),
      T x y (∑ i ∈ s, f i) = ∑ i ∈ s, T x y (f i) := fun x y s f ↦ by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : T x y 0 = T x y (0 + 0) := by rw [add_zero]
      rw [(hlin3 x y 0 0 0).1] at h0; simp; linear_combination -h0
    | insert a s ha ih => rw [Finset.sum_insert ha, (hlin3 x y _ _ 1).1, Finset.sum_insert ha, ih]
  have hexpand : ∀ x y z : Fin n → ℂ,
      T x y z = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (x i * y j * z k) * T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) := by
    intro x y z
    have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := by ext r; simp [Pi.single_apply]
    have hy : y = ∑ j : Fin n, y j • Pi.single j 1 := by ext r; simp [Pi.single_apply]
    have hz : z = ∑ k : Fin n, z k • Pi.single k 1 := by ext r; simp [Pi.single_apply]
    conv_lhs => rw [hx, hy, hz]
    rw [hsum1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [(hlin1 _ 0 _ _ (x i)).2]
    rw [hsum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [(hlin2 _ _ 0 _ (y j)).2]
    rw [hsum3, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [(hlin3 _ _ _ 0 (z k)).2]; ring
  let us : ℝ → Fin n → ℂ := fun s ↦ (NormedSpace.exp (s • A)).mulVec u
  let vs : ℝ → Fin n → ℂ := fun s ↦ (NormedSpace.exp (s • A)).mulVec v
  let ws : ℝ → Fin n → ℂ := fun s ↦ (NormedSpace.exp (s • A)).mulVec w
  have hd_vec : ∀ (x : Fin n → ℂ) (s : ℝ) (i : Fin n),
      HasDerivAt (fun r : ℝ ↦ ((NormedSpace.exp (r • A)).mulVec x) i)
        ((A.mulVec ((NormedSpace.exp (s • A)).mulVec x)) i) s := by
    intro x s i
    have hent : ∀ m : Fin n, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) i m)
        ((A * NormedSpace.exp (s • A)) i m) s := fun m ↦ by
      have h := hasDerivAt_ex_matrix_exp_entry A s i m
      rwa [exp_smul_comm_self_ex A s] at h
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun m _ ↦
      (hent m).mul_const (x m)
    refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    · rw [Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
  have hc := complex_const_of_deriv_zero (f := fun s ↦ T (us s) (vs s) (ws s)) (fun s ↦ ?_) t
  · simpa [us, vs, ws, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using hc
  · have hfn : (fun r : ℝ ↦ T (us r) (vs r) (ws r)) = fun r : ℝ ↦
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (us r i * vs r j * ws r k) * T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) :=
      funext fun r ↦ hexpand (us r) (vs r) (ws r)
    rw [hfn]
    have hd_all := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun j _ ↦
        HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun k _ ↦
          (((hd_vec u s i).mul (hd_vec v s j)).mul (hd_vec w s k)).mul_const
            (T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1))
    refine (hd_all.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    swap
    · simp only [us, vs, ws, Pi.mul_apply]
    have hd_eq : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        (((A.mulVec (us s) i * vs s j + us s i * A.mulVec (vs s) j) * ws s k +
          (us s i * vs s j) * A.mulVec (ws s) k) *
            T (Pi.single i 1) (Pi.single j 1) (Pi.single k 1))) =
        T (A.mulVec (us s)) (vs s) (ws s) + T (us s) (A.mulVec (vs s)) (ws s) +
          T (us s) (vs s) (A.mulVec (ws s)) := by
      rw [hexpand (A.mulVec (us s)) (vs s) (ws s),
          hexpand (us s) (A.mulVec (vs s)) (ws s),
          hexpand (us s) (vs s) (A.mulVec (ws s)),
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    refine Eq.trans ?_ (hd_eq.trans (hder (us s) (vs s) (ws s)))
    simp only [us, vs, ws, Pi.mul_apply]

private lemma so16_skew_ex (A : so16Submodule) (i j : Fin 16) : A.1 j i = -A.1 i j := by
  have h := congrFun (congrFun A.2 i) j; simpa using h

private lemma so16_diag_ex (A : so16Submodule) (i : Fin 16) : A.1 i i = 0 := by
  have h := so16_skew_ex A i i; linarith

private lemma e8Bos_swap (a b : Fin 16) :
    AdjointCompactSimpleGroup4D.e8BosElem b a = -AdjointCompactSimpleGroup4D.e8BosElem a b := by
  apply E8Compact.ext; apply Prod.ext
  · simp only [AdjointCompactSimpleGroup4D.e8BosElem, e8Compact_neg_val, Prod.fst_neg]
    exact so16Elem_swap a b
  · simp [AdjointCompactSimpleGroup4D.e8BosElem]

private lemma bracket_e8Bos (a b c d : Fin 16) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem a b, AdjointCompactSimpleGroup4D.e8BosElem c d⁆ =
      (if b = c then (1 : ℝ) else 0) • AdjointCompactSimpleGroup4D.e8BosElem a d -
      (if a = c then (1 : ℝ) else 0) • AdjointCompactSimpleGroup4D.e8BosElem b d -
      (if b = d then (1 : ℝ) else 0) • AdjointCompactSimpleGroup4D.e8BosElem a c +
      (if a = d then (1 : ℝ) else 0) • AdjointCompactSimpleGroup4D.e8BosElem b c := by
  have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ) 0).1 = 0 := by
    change (e8SpinorBilinLin 0 0).1 = 0; rw [map_zero]; rfl
  have ha0 : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, e8SpinorAct M 0 = 0 := fun M ↦ by
    change e8SpinorActLin M 0 = 0; rw [map_zero]
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext
    change ((so16Elem a b).1 * (so16Elem c d).1 - (so16Elem c d).1 * (so16Elem a b).1) +
        (-1 : ℝ) • (e8SpinorBilin 0 0).1 = _
    rw [hb0, smul_zero, add_zero, so16Elem_comm a b c d]; rfl
  · change e8SpinorAct (so16Elem a b).1 0 - e8SpinorAct (so16Elem c d).1 0 = _
    rw [ha0, ha0, sub_self]
    simp only [e8Compact_sub_val, e8Compact_add_val, e8Compact_smul_val, Prod.snd_sub,
      Prod.snd_add, Prod.smul_snd]
    simp [AdjointCompactSimpleGroup4D.e8BosElem]

private lemma e8Inner_bos_left {a b : Fin 16} (hab : a < b) (x : E8Compact) :
    e8Inner (AdjointCompactSimpleGroup4D.e8BosElem a b) x = x.val.1.1 a b := by
  have _ := hab
  unfold e8Inner AdjointCompactSimpleGroup4D.e8BosElem
  simp only [zero_dotProduct, add_zero, so16Elem_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have h1 : (∑ μ : Fin 16, ∑ ν : Fin 16,
      (if μ = a ∧ ν = b then (1 : ℝ) else 0) * x.val.1.1 μ ν) = x.val.1.1 a b := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b] <;> [simp; (intro ν _ hν; simp [hν]);
        (intro h; exact absurd (Finset.mem_univ _) h)]
    · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ μ : Fin 16, ∑ ν : Fin 16,
      (if μ = b ∧ ν = a then (1 : ℝ) else 0) * x.val.1.1 μ ν) = x.val.1.1 b a := by
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a] <;> [simp; (intro ν _ hν; simp [hν]);
        (intro h; exact absurd (Finset.mem_univ _) h)]
    · intro μ _ hμ; exact Finset.sum_eq_zero fun ν _ ↦ by simp [hμ]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, so16_skew_ex x.val.1 a b]; ring

private lemma e8Inner_spin_left (k : Fin 8 × Fin 16) (x : E8Compact) :
    e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem k) x = x.val.2 k := by
  unfold e8Inner AdjointCompactSimpleGroup4D.e8SpinElem; simp

private lemma bracket_e8Bos_spin {a b : Fin 16} (hab : a ≠ b) (k : Fin 8 × Fin 16) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem a b, AdjointCompactSimpleGroup4D.e8SpinElem k⁆ =
      ⟨(0, fun r ↦ e8SpinorGen a b r k)⟩ := by
  have _ := hab
  have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ) (Pi.single k 1)).1 = 0 := by
    change (e8SpinorBilinLin 0 (Pi.single k 1)).1 = 0; rw [map_zero]; rfl
  have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) 0 = 0 := by
    change e8SpinorActLin 0 0 = 0; rw [map_zero]
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext
    change ((so16Elem a b).1 * 0 - 0 * (so16Elem a b).1) +
      (-1 : ℝ) • (e8SpinorBilin 0 (Pi.single k 1)).1 = 0
    rw [hb0]; simp
  · change e8SpinorAct (so16Elem a b).1 (Pi.single k 1) - e8SpinorAct 0 0 = _
    rw [ha0, sub_zero, e8SpinorAct_so16Elem]
    ext r
    simp

private def octPairIntEx (a b : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ :=
  octLeftInt a * (octLeftInt b)ᵀ - octLeftInt b * (octLeftInt a)ᵀ

private def s9IntEx (a b : Fin 9) : Matrix (Fin 16) (Fin 16) ℤ :=
  maj9Int a * maj9Int b - maj9Int b * maj9Int a

private lemma oct_and_maj9_ex_certs :
    (∀ u : Fin 7, ∀ i j : Fin 8, octLeftInt u j i = -octLeftInt u i j) ∧
    (∀ p : Fin 9, ∀ i j : Fin 16, maj9Int p j i = maj9Int p i j) ∧
    (∀ s : Fin 16, maj9Int 0 s ⟨4 * (s.val / 4) + (3 - s.val % 4), by omega⟩ ≠ 0) ∧
    (octLeftInt 0 1 0 = 1 ∧
      (octPairIntEx 1 2 + octPairIntEx 3 4 - octPairIntEx 5 6) 1 0 = -6) ∧
    (∀ v : Fin 8, (octPairIntEx 0 1 - octPairIntEx 3 6) v 2 = if v.val = 1 then 4 else 0) ∧
    (octPairIntEx 0 1 2 1 ≠ 0 ∧ (octPairIntEx 3 6 - octPairIntEx 4 5) 3 0 ≠ 0) ∧
    (octPairIntEx 0 3 4 1 ≠ 0 ∧ octPairIntEx 0 3 6 3 ≠ 0) := by
  have h1 : ∀ u : Fin 7, (octLeftInt u)ᵀ = -octLeftInt u := by decide +kernel
  have h2 : ∀ p : Fin 9, (maj9Int p)ᵀ = maj9Int p := by decide +kernel
  have h3 : ∀ s : Fin 16, maj9Int 0 s ⟨4 * (s.val / 4) + (3 - s.val % 4), by omega⟩ ≠ 0 := by
    decide +kernel
  have h4 : octLeftInt 0 1 0 = 1 ∧
      (octPairIntEx 1 2 + octPairIntEx 3 4 - octPairIntEx 5 6) 1 0 = -6 := by
    decide +kernel
  have h5 : (fun v : Fin 8 ↦ (octPairIntEx 0 1 - octPairIntEx 3 6) v 2) =
      fun v : Fin 8 ↦ if v.val = 1 then 4 else 0 := by
    decide +kernel
  have h6 : octPairIntEx 0 1 2 1 ≠ 0 ∧ (octPairIntEx 3 6 - octPairIntEx 4 5) 3 0 ≠ 0 := by
    decide +kernel
  have h7 : octPairIntEx 0 3 4 1 ≠ 0 ∧ octPairIntEx 0 3 6 3 ≠ 0 := by decide +kernel
  exact ⟨fun u i j ↦ congrFun (congrFun (h1 u) i) j, fun p i j ↦ congrFun (congrFun (h2 p) i) j,
    h3, h4, fun v ↦ congrFun h5 v, h6, h7⟩

private lemma majorana9Real_eq_intCast_ex (p : Fin 9) :
    majorana9Real p = (maj9Int p).map Int.cast := by
  unfold majorana9Real maj9Int
  by_cases h1 : p.val < 7
  · simp only [h1, ↓reduceDIte]; ext i j
    rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective i with ⟨⟨vi, εi⟩, rfl⟩
    rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective j with ⟨⟨vj, εj⟩, rfl⟩
    simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    change (((octLeftInt ⟨p.val, h1⟩).map Int.cast) ⊗ₖ !![(0 : ℝ), 1; -1, 0]) (vi, εi) (vj, εj) =
      Int.cast ((octLeftInt ⟨p.val, h1⟩ ⊗ₖ !![(0 : ℤ), 1; -1, 0]) (vi, εi) (vj, εj))
    fin_cases εi <;> fin_cases εj <;> simp [Matrix.kroneckerMap_apply]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : p.val = 7
    · simp only [h2, ↓reduceIte]; ext i j
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective i with ⟨⟨vi, εi⟩, rfl⟩
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective j with ⟨⟨vj, εj⟩, rfl⟩
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
      change ((1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ !![(0 : ℝ), 1; 1, 0]) (vi, εi) (vj, εj) =
        Int.cast (((1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ !![(0 : ℤ), 1; 1, 0]) (vi, εi) (vj, εj))
      by_cases hv : vi = vj <;> fin_cases εi <;> fin_cases εj <;>
        simp [hv, Matrix.kroneckerMap_apply]
    · simp only [h2, ↓reduceIte]; ext i j
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective i with ⟨⟨vi, εi⟩, rfl⟩
      rcases (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin 16).surjective j with ⟨⟨vj, εj⟩, rfl⟩
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
      change ((1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ !![(1 : ℝ), 0; 0, -1]) (vi, εi) (vj, εj) =
        Int.cast (((1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ !![(1 : ℤ), 0; 0, -1]) (vi, εi) (vj, εj))
      by_cases hv : vi = vj <;> fin_cases εi <;> fin_cases εj <;>
        simp [hv, Matrix.kroneckerMap_apply]

private lemma clifford16WeylG_kronecker_ex (μ : Fin 16) :
    clifford16WeylG μ =
      if h : μ.val < 7 then
        ((octLeftInt ⟨μ.val, h⟩).map Int.cast) ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℝ)
      else
        (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ ((maj9Int ⟨μ.val - 7, by omega⟩).map Int.cast) := by
  by_cases h : μ.val < 7
  · unfold clifford16WeylG; simp only [h, ↓reduceDIte]; rfl
  · unfold clifford16WeylG; simp only [h, ↓reduceDIte, majorana9Real_eq_intCast_ex]

private lemma e8SpinorGen_lt7_lt7_ex {a b : Fin 16} (ha : a.val < 7) (hb : b.val < 7)
    (v u : Fin 8) (t s : Fin 16) :
    e8SpinorGen a b (v, t) (u, s) =
      (1 / 4 : ℝ) * (octPairIntEx ⟨a.val, ha⟩ ⟨b.val, hb⟩ v u : ℝ) *
        (if t = s then 1 else 0) := by
  unfold e8SpinorGen
  rw [clifford16WeylG_kronecker_ex a, clifford16WeylG_kronecker_ex b]
  simp only [ha, hb, ↓reduceDIte]
  simp only [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one]
  simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul,
    octPairIntEx, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  push_cast; ring

private lemma e8SpinorGen_lt7_ge7_ex {a b : Fin 16} (ha : a.val < 7) (hb : 7 ≤ b.val)
    (v u : Fin 8) (t s : Fin 16) :
    e8SpinorGen a b (v, t) (u, s) =
      (1 / 2 : ℝ) * (octLeftInt ⟨a.val, ha⟩ v u : ℝ) *
        (maj9Int ⟨b.val - 7, by omega⟩ t s : ℝ) := by
  have hbn : ¬ b.val < 7 := by omega
  unfold e8SpinorGen
  rw [clifford16WeylG_kronecker_ex a, clifford16WeylG_kronecker_ex b]
  simp only [ha, hbn, ↓reduceDIte]
  simp only [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]
  have hsk : ((octLeftInt ⟨a.val, ha⟩).map (Int.cast : ℤ → ℝ))ᵀ =
      -((octLeftInt ⟨a.val, ha⟩).map (Int.cast : ℤ → ℝ)) := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply]
    exact_mod_cast oct_and_maj9_ex_certs.1 ⟨a.val, ha⟩ i j
  have hsy : ((maj9Int ⟨b.val - 7, by omega⟩).map (Int.cast : ℤ → ℝ))ᵀ =
      (maj9Int ⟨b.val - 7, by omega⟩).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact_mod_cast oct_and_maj9_ex_certs.2.1 ⟨b.val - 7, by omega⟩ i j
  rw [hsk, hsy]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.neg_apply,
    Matrix.map_apply, smul_eq_mul]
  ring

private lemma e8SpinorGen_ge7_ge7_ex {a b : Fin 16} (ha : 7 ≤ a.val) (hb : 7 ≤ b.val)
    (v u : Fin 8) (t s : Fin 16) :
    e8SpinorGen a b (v, t) (u, s) =
      if v = u then (1 / 4 : ℝ) * (s9IntEx ⟨a.val - 7, by omega⟩ ⟨b.val - 7, by omega⟩ t s : ℝ)
      else 0 := by
  have han : ¬ a.val < 7 := by omega
  have hbn : ¬ b.val < 7 := by omega
  have hsy_a : ((maj9Int ⟨a.val - 7, by omega⟩).map (Int.cast : ℤ → ℝ))ᵀ =
      (maj9Int ⟨a.val - 7, by omega⟩).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact_mod_cast oct_and_maj9_ex_certs.2.1 ⟨a.val - 7, by omega⟩ i j
  have hsy_b : ((maj9Int ⟨b.val - 7, by omega⟩).map (Int.cast : ℤ → ℝ))ᵀ =
      (maj9Int ⟨b.val - 7, by omega⟩).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.map_apply]
    exact_mod_cast oct_and_maj9_ex_certs.2.1 ⟨b.val - 7, by omega⟩ i j
  unfold e8SpinorGen
  rw [clifford16WeylG_kronecker_ex a, clifford16WeylG_kronecker_ex b]
  simp only [han, hbn, ↓reduceDIte]
  rw [← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    hsy_a, hsy_b, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul]
  by_cases hvu : v = u
  · subst hvu
    simp only [↓reduceIte, Matrix.smul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      one_mul, smul_eq_mul, s9IntEx, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
    push_cast; ring
  · simp [hvu, Matrix.kroneckerMap_apply, Matrix.one_apply_ne hvu]

private lemma clifford16WeylG_ge7_ex (p : Fin 9) :
    clifford16WeylG ⟨p.val + 7, by have := p.isLt; omega⟩ =
      (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ (maj9Int p).map (Int.cast : ℤ → ℝ) := by
  rw [clifford16WeylG_kronecker_ex]
  split_ifs with h
  · exfalso
    have h' : p.val + 7 < 7 := h
    omega
  · have hX : (⟨(⟨p.val + 7, by have := p.isLt; omega⟩ : Fin 16).val - 7,
        by change p.val + 7 - 7 < 9; have := p.isLt; omega⟩ : Fin 9) = p :=
      Fin.ext (show p.val + 7 - 7 = p.val by omega)
    rw [hX]

private lemma kron_one_mul_transpose_ex (A B : Matrix (Fin 16) (Fin 16) ℝ) (hB : Bᵀ = B) :
    (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ A * ((1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ B)ᵀ =
      (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ (A * B) := by
  rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, hB, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

private lemma kron_one_left_inj_ex {A B : Matrix (Fin 16) (Fin 16) ℝ}
    (h : (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ A = (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ B) : A = B := by
  ext s t
  simpa [Matrix.kronecker_apply] using congrFun (congrFun h (0, s)) (0, t)

private lemma map_intCast_mul_ex (M N : Matrix (Fin 16) (Fin 16) ℤ) :
    (M * N).map (Int.cast : ℤ → ℝ) = M.map (Int.cast : ℤ → ℝ) * N.map (Int.cast : ℤ → ℝ) :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

/-- Integer Clifford relations of the nine `SO(9)` Majorana matrices, read off the public
`clifford16WeylG_anticomm` through `clifford16WeylG μ = 1 ⊗ₖ maj9Int (μ - 7)` (`7 ≤ μ`). -/
private lemma maj9Int_clifford_ex (p q : Fin 9) :
    maj9Int p * maj9Int q + maj9Int q * maj9Int p = (if p = q then (2 : ℤ) else 0) • 1 := by
  have hsym : ∀ r : Fin 9, ((maj9Int r).map (Int.cast : ℤ → ℝ))ᵀ = (maj9Int r).map Int.cast :=
    fun r ↦ by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.map_apply]
      exact_mod_cast oct_and_maj9_ex_certs.2.1 r i j
  have hA0 := (clifford16WeylG_anticomm ⟨p.val + 7, by have := p.isLt; omega⟩
    ⟨q.val + 7, by have := q.isLt; omega⟩).1
  rw [clifford16WeylG_ge7_ex p, clifford16WeylG_ge7_ex q, kron_one_mul_transpose_ex _ _ (hsym q),
    kron_one_mul_transpose_ex _ _ (hsym p), ← Matrix.kronecker_add, ← Matrix.one_kronecker_one,
    ← Matrix.kronecker_smul] at hA0
  have hR := kron_one_left_inj_ex hA0
  rw [← map_intCast_mul_ex, ← map_intCast_mul_ex] at hR
  have hc : (if (⟨p.val + 7, by have := p.isLt; omega⟩ : Fin 16) =
        ⟨q.val + 7, by have := q.isLt; omega⟩ then (2 : ℝ) else 0) =
      ((if p = q then (2 : ℤ) else 0 : ℤ) : ℝ) := by
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : (⟨p.val + 7, by have := p.isLt; omega⟩ : Fin 16) ≠
          ⟨q.val + 7, by have := q.isLt; omega⟩ :=
        fun h ↦ hpq (Fin.ext (by have := congrArg Fin.val h; simpa using this))
      rw [ite_eq_right hne, ite_eq_right hpq, Int.cast_zero]
  rw [hc] at hR
  refine Matrix.map_injective (f := (Int.cast : ℤ → ℝ)) Int.cast_injective ?_
  ext s t
  have he := congrFun (congrFun hR s) t
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply] at he ⊢
  exact_mod_cast he

private lemma maj9Int_sq_ex (p : Fin 9) : maj9Int p * maj9Int p = 1 := by
  have h := maj9Int_clifford_ex p p
  rw [ite_eq_left rfl] at h
  ext i j
  have he := congrFun (congrFun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at he
  linarith

private lemma maj9Int_anticomm_ex {p q : Fin 9} (hpq : p ≠ q) :
    maj9Int q * maj9Int p = -(maj9Int p * maj9Int q) := by
  have h := maj9Int_clifford_ex p q
  rw [ite_eq_right hpq, zero_smul] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The `72` squares `s9IntEx a b ^ 2 = -4` (`a ≠ b`) by algebra from the Clifford relations. -/
private lemma s9IntEx_sq_ex (a b : Fin 9) (hab : a ≠ b) :
    s9IntEx a b * s9IntEx a b = (-4 : ℤ) • 1 := by
  have hA := maj9Int_sq_ex a
  have hB := maj9Int_sq_ex b
  have hBA := maj9Int_anticomm_ex hab
  have h1 : maj9Int a * maj9Int b * (maj9Int a * maj9Int b) = -1 := by
    calc maj9Int a * maj9Int b * (maj9Int a * maj9Int b)
        = maj9Int a * (maj9Int b * maj9Int a) * maj9Int b := by simp only [mul_assoc]
      _ = -(maj9Int a * maj9Int a * (maj9Int b * maj9Int b)) := by
          rw [hBA]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [hA, hB, mul_one]
  unfold s9IntEx
  rw [hBA, sub_neg_eq_add]
  simp only [add_mul, mul_add, h1]
  abel

/-- Literal table of `s9IntEx 0 1`, checked against the definition in `s9IntEx_eq_lits_ex`. -/
private def s9Lit01 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]

/-- Literal table of `s9IntEx 2 7`, checked against the definition in `s9IntEx_eq_lits_ex`. -/
private def s9Lit27 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0]

/-- Literal table of `s9IntEx 3 6`, checked against the definition in `s9IntEx_eq_lits_ex`. -/
private def s9Lit36 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0]

/-- Literal table of `s9IntEx 4 5`, checked against the definition in `s9IntEx_eq_lits_ex`. -/
private def s9Lit45 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0]

/-- Literal table of `s9IntEx 0 2`, checked against the definition in `s9IntEx_eq_lits_ex`. -/
private def s9Lit02 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0]

/-- Literal table of `s9IntEx 3 5`, checked against the definition in `s9IntEx_eq_lits_ex`. -/
private def s9Lit35 : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2;
    0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]

/-- The six literal tables equal their definitions: one `decide +kernel` per table, each
`16 × 16` entries of `s9IntEx`. An entry of `s9IntEx` is the difference of two entries of a
product of two `16 × 16` matrices, so it reads `maj9Int` `64` times, and a table `16384` times. -/
private lemma s9IntEx_eq_lits_ex :
    s9IntEx 0 1 = s9Lit01 ∧ s9IntEx 2 7 = s9Lit27 ∧ s9IntEx 3 6 = s9Lit36 ∧
      s9IntEx 4 5 = s9Lit45 ∧ s9IntEx 0 2 = s9Lit02 ∧ s9IntEx 3 5 = s9Lit35 := by
  have h01 : ∀ s : Fin 16, (fun t ↦ s9IntEx 0 1 s t) = fun t ↦ s9Lit01 s t := by
    decide +kernel
  have h27 : ∀ s : Fin 16, (fun t ↦ s9IntEx 2 7 s t) = fun t ↦ s9Lit27 s t := by
    decide +kernel
  have h36 : ∀ s : Fin 16, (fun t ↦ s9IntEx 3 6 s t) = fun t ↦ s9Lit36 s t := by
    decide +kernel
  have h45 : ∀ s : Fin 16, (fun t ↦ s9IntEx 4 5 s t) = fun t ↦ s9Lit45 s t := by
    decide +kernel
  have h02 : ∀ s : Fin 16, (fun t ↦ s9IntEx 0 2 s t) = fun t ↦ s9Lit02 s t := by
    decide +kernel
  have h35 : ∀ s : Fin 16, (fun t ↦ s9IntEx 3 5 s t) = fun t ↦ s9Lit35 s t := by
    decide +kernel
  exact ⟨Matrix.ext fun s t ↦ congrFun (h01 s) t, Matrix.ext fun s t ↦ congrFun (h27 s) t,
    Matrix.ext fun s t ↦ congrFun (h36 s) t, Matrix.ext fun s t ↦ congrFun (h45 s) t,
    Matrix.ext fun s t ↦ congrFun (h02 s) t, Matrix.ext fun s t ↦ congrFun (h35 s) t⟩

-- Universal 4-product diagonal Walsh certificate on `Fin 16`:
private def walsh16DiagInt (r : Fin 4) (s : Fin 16) : ℤ :=
  match r with
  | ⟨0, _⟩ => (s9IntEx 0 1 * s9IntEx 2 7) s s / 4
  | ⟨1, _⟩ => (s9IntEx 0 1 * s9IntEx 3 6) s s / 4
  | ⟨2, _⟩ => (s9IntEx 0 1 * s9IntEx 4 5) s s / 4
  | ⟨3, _⟩ => (s9IntEx 0 2 * s9IntEx 3 5) s s / 4

private lemma s9_walsh_and_sq_certs :
    (∀ a b : Fin 9, a ≠ b → s9IntEx a b * s9IntEx a b = (-4 : ℤ) • 1) ∧
    (s9IntEx 0 1 * s9IntEx 2 7 = Matrix.diagonal fun s ↦ 4 * walsh16DiagInt 0 s) ∧
    (s9IntEx 0 1 * s9IntEx 3 6 = Matrix.diagonal fun s ↦ 4 * walsh16DiagInt 1 s) ∧
    (s9IntEx 0 1 * s9IntEx 4 5 = Matrix.diagonal fun s ↦ 4 * walsh16DiagInt 2 s) ∧
    (s9IntEx 0 2 * s9IntEx 3 5 = Matrix.diagonal fun s ↦ 4 * walsh16DiagInt 3 s) ∧
    Function.Injective (fun s : Fin 16 ↦
      walsh16DiagInt 0 s + 2 * walsh16DiagInt 1 s +
        4 * walsh16DiagInt 2 s + 8 * walsh16DiagInt 3 s) ∧
    (∀ s : Fin 16, walsh16DiagInt 0 s = 1 ∨ walsh16DiagInt 0 s = -1) ∧
    (∀ s : Fin 16, walsh16DiagInt 1 s = 1 ∨ walsh16DiagInt 1 s = -1) ∧
    (∀ s : Fin 16, walsh16DiagInt 2 s = 1 ∨ walsh16DiagInt 2 s = -1) ∧
    (∀ s : Fin 16, walsh16DiagInt 3 s = 1 ∨ walsh16DiagInt 3 s = -1) := by
  obtain ⟨h01, h27, h36, h45, h02, h35⟩ := s9IntEx_eq_lits_ex
  have hw0 : ∀ s, walsh16DiagInt 0 s = (s9Lit01 * s9Lit27) s s / 4 := fun s ↦ by
    have h : walsh16DiagInt 0 s = (s9IntEx 0 1 * s9IntEx 2 7) s s / 4 := rfl
    rw [h, h01, h27]
  have hw1 : ∀ s, walsh16DiagInt 1 s = (s9Lit01 * s9Lit36) s s / 4 := fun s ↦ by
    have h : walsh16DiagInt 1 s = (s9IntEx 0 1 * s9IntEx 3 6) s s / 4 := rfl
    rw [h, h01, h36]
  have hw2 : ∀ s, walsh16DiagInt 2 s = (s9Lit01 * s9Lit45) s s / 4 := fun s ↦ by
    have h : walsh16DiagInt 2 s = (s9IntEx 0 1 * s9IntEx 4 5) s s / 4 := rfl
    rw [h, h01, h45]
  have hw3 : ∀ s, walsh16DiagInt 3 s = (s9Lit02 * s9Lit35) s s / 4 := fun s ↦ by
    have h : walsh16DiagInt 3 s = (s9IntEx 0 2 * s9IntEx 3 5) s s / 4 := rfl
    rw [h, h02, h35]
  refine ⟨s9IntEx_sq_ex, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h01, h27]; simp only [hw0]; decide +kernel
  · rw [h01, h36]; simp only [hw1]; decide +kernel
  · rw [h01, h45]; simp only [hw2]; decide +kernel
  · rw [h02, h35]; simp only [hw3]; decide +kernel
  · simp only [hw0, hw1, hw2, hw3]; decide +kernel
  · simp only [hw0]; decide +kernel
  · simp only [hw1]; decide +kernel
  · simp only [hw2]; decide +kernel
  · simp only [hw3]; decide +kernel

end E8SharedHelpers
/-!
## Shared `e8Inner` Linearity & Centralizer Membership Helpers for `F_4`, `E_6`, `E_7`
-/

section E8SubalgHelpers

private lemma e8Inner_zero_right_ex (x : E8Compact) : e8Inner x 0 = 0 := by
  change e8InnerBilin x 0 = 0; rw [map_zero]

private lemma e8Inner_zero_left_ex (x : E8Compact) : e8Inner 0 x = 0 := by
  rw [e8Inner_symm, e8Inner_zero_right_ex]

private lemma e8Inner_add_right_ex (x y z : E8Compact) :
    e8Inner x (y + z) = e8Inner x y + e8Inner x z := by
  change e8InnerBilin x (y + z) = _; rw [map_add]; rfl

private lemma e8Inner_add_left_ex (x y z : E8Compact) :
    e8Inner (x + y) z = e8Inner x z + e8Inner y z := by
  rw [e8Inner_symm, e8Inner_add_right_ex, e8Inner_symm z x, e8Inner_symm z y]

private lemma e8Inner_sub_right_ex (x y z : E8Compact) :
    e8Inner x (y - z) = e8Inner x y - e8Inner x z := by
  change e8InnerBilin x (y - z) = _; rw [map_sub]; rfl

private lemma e8Inner_sub_left_ex (x y z : E8Compact) :
    e8Inner (x - y) z = e8Inner x z - e8Inner y z := by
  rw [e8Inner_symm, e8Inner_sub_right_ex, e8Inner_symm z x, e8Inner_symm z y]

private lemma e8Inner_smul_right_ex (r : ℝ) (x y : E8Compact) :
    e8Inner x (r • y) = r * e8Inner x y := by
  change e8InnerBilin x (r • y) = _; rw [LinearMap.map_smul, smul_eq_mul]; rfl

private lemma e8Inner_smul_left_ex (r : ℝ) (x y : E8Compact) :
    e8Inner (r • x) y = r * e8Inner x y := by
  rw [e8Inner_symm, e8Inner_smul_right_ex, e8Inner_symm y x]

private lemma e8Inner_neg_right_ex (x y : E8Compact) :
    e8Inner x (-y) = -e8Inner x y := by
  change e8InnerBilin x (-y) = _; rw [map_neg]; rfl

private lemma e8Inner_neg_left_ex (x y : E8Compact) :
    e8Inner (-x) y = -e8Inner x y := by
  rw [e8Inner_symm, e8Inner_neg_right_ex, e8Inner_symm y x]

private lemma e8Inner_eq_zero_iff_ex (x : E8Compact) :
    e8Inner x x = 0 ↔ x = 0 :=
  ⟨fun h0 ↦ by by_contra hne; exact (e8Inner_pos_of_ne_zero hne).ne' h0,
   fun hx ↦ by rw [hx, e8Inner_zero_right_ex]⟩

private lemma lie_e8Bos_disjoint {a b c d : Fin 16}
    (h1 : b ≠ c) (h2 : a ≠ c) (h3 : b ≠ d) (h4 : a ≠ d) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem a b,
      AdjointCompactSimpleGroup4D.e8BosElem c d⁆ = 0 := by
  rw [bracket_e8Bos]; simp [h1, h2, h3, h4]

private lemma qOct_subalg_certs :
    (∀ v : Fin 8, (octPairIntEx 3 4 + octPairIntEx 5 6) v 0 = 0 ∧
      (octPairIntEx 3 5 - octPairIntEx 4 6) v 0 = 0 ∧
      (octPairIntEx 1 2 - octPairIntEx 3 4) v 0 = 0 ∧
      (octPairIntEx 1 3 + octPairIntEx 2 4) v 0 = 0 ∧
      (octPairIntEx 0 1 - octPairIntEx 3 6) v 0 = 0 ∧
      (octPairIntEx 0 2 + octPairIntEx 3 5) v 0 = 0) ∧
    (∀ v : Fin 8, (octPairIntEx 3 4 + octPairIntEx 5 6) v 1 = 0 ∧
      (octPairIntEx 3 5 - octPairIntEx 4 6) v 1 = 0 ∧
      (octPairIntEx 1 2 - octPairIntEx 3 4) v 1 = 0 ∧
      (octPairIntEx 1 3 + octPairIntEx 2 4) v 1 = 0) ∧
    (∀ u : Fin 8, u.val < 4 → ∀ v : Fin 8,
      (octPairIntEx 3 4 + octPairIntEx 5 6) v u = 0 ∧
      (octPairIntEx 3 5 - octPairIntEx 4 6) v u = 0) := by
  decide +kernel

private lemma lie_pair_spin_eq_zero {a₁ b₁ a₂ b₂ : Fin 7} {c : ℤ} {u : Fin 8} (s : Fin 16)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (hcert : ∀ v : Fin 8,
      (octPairIntEx a₁ b₁ + c • octPairIntEx a₂ b₂) v u = 0) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem ⟨a₁.val, by omega⟩ ⟨b₁.val, by omega⟩ +
        (c : ℝ) • AdjointCompactSimpleGroup4D.e8BosElem ⟨a₂.val, by omega⟩ ⟨b₂.val, by omega⟩,
      AdjointCompactSimpleGroup4D.e8SpinElem (u, s)⁆ = 0 := by
  have ne1 : (⟨a₁.val, by omega⟩ : Fin 16) ≠ ⟨b₁.val, by omega⟩ :=
    fun h ↦ h1 (Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h))
  have ne2 : (⟨a₂.val, by omega⟩ : Fin 16) ≠ ⟨b₂.val, by omega⟩ :=
    fun h ↦ h2 (Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h))
  rw [add_lie, smul_lie, bracket_e8Bos_spin ne1, bracket_e8Bos_spin ne2]
  apply E8Compact.ext; apply Prod.ext; · simp
  · ext ⟨v, t⟩
    simp only [e8Compact_add_val, e8Compact_smul_val, e8Compact_zero_val, Prod.snd_add,
      Prod.smul_snd, Prod.snd_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    rw [e8SpinorGen_lt7_lt7_ex a₁.isLt b₁.isLt v u t s,
        e8SpinorGen_lt7_lt7_ex a₂.isLt b₂.isLt v u t s]
    have hv := congrArg (Int.cast : ℤ → ℝ) (hcert v)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_zero] at hv
    by_cases hts : t = s
    · subst hts; simp only [↓reduceIte, mul_one, Fin.eta]; linear_combination (1 / 4 : ℝ) * hv
    · simp [hts]

private lemma bos_mem_f4 {a b : Fin 16} (ha : 7 ≤ a.val) (hb : 7 ≤ b.val) :
    AdjointCompactSimpleGroup4D.e8BosElem a b ∈ AdjointCompactSimpleGroup4D.f4Subalgebra := by
  intro q hq
  have hd : ∀ c d : Fin 16, c.val < 7 → d.val < 7 →
      ⁅AdjointCompactSimpleGroup4D.e8BosElem c d,
        AdjointCompactSimpleGroup4D.e8BosElem a b⁆ = 0 := fun c d hc hd ↦
    lie_e8Bos_disjoint (by omega) (by omega) (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (first
      | unfold AdjointCompactSimpleGroup4D.qE7_1
      | unfold AdjointCompactSimpleGroup4D.qE7_2
      | unfold AdjointCompactSimpleGroup4D.qE6_3
      | unfold AdjointCompactSimpleGroup4D.qE6_4
      | unfold AdjointCompactSimpleGroup4D.qF4_5
      | unfold AdjointCompactSimpleGroup4D.qF4_6) <;>
    simp only [add_lie, sub_lie,
      hd 3 4 (by decide) (by decide), hd 5 6 (by decide) (by decide),
      hd 3 5 (by decide) (by decide), hd 4 6 (by decide) (by decide),
      hd 1 2 (by decide) (by decide), hd 1 3 (by decide) (by decide),
      hd 2 4 (by decide) (by decide), hd 0 1 (by decide) (by decide),
      hd 3 6 (by decide) (by decide), hd 0 2 (by decide) (by decide),
      add_zero, sub_self]

private lemma spin0_mem_f4 (s : Fin 16) :
    AdjointCompactSimpleGroup4D.e8SpinElem (0, s) ∈ AdjointCompactSimpleGroup4D.f4Subalgebra := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · have h := lie_pair_spin_eq_zero (a₁ := 3) (b₁ := 4) (a₂ := 5) (b₂ := 6) (c := 1) (u := 0) s
      (by decide) (by decide) (fun v ↦ by simpa using (qOct_subalg_certs.1 v).1)
    simp only [Int.cast_one, one_smul] at h
    exact h
  · have h := lie_pair_spin_eq_zero (a₁ := 3) (b₁ := 5) (a₂ := 4) (b₂ := 6) (c := -1) (u := 0) s
      (by decide) (by decide)
      (fun v ↦ by simpa [sub_eq_add_neg] using (qOct_subalg_certs.1 v).2.1)
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  · have h := lie_pair_spin_eq_zero (a₁ := 1) (b₁ := 2) (a₂ := 3) (b₂ := 4) (c := -1) (u := 0) s
      (by decide) (by decide)
      (fun v ↦ by simpa [sub_eq_add_neg] using (qOct_subalg_certs.1 v).2.2.1)
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  · have h := lie_pair_spin_eq_zero (a₁ := 1) (b₁ := 3) (a₂ := 2) (b₂ := 4) (c := 1) (u := 0) s
      (by decide) (by decide) (fun v ↦ by simpa using (qOct_subalg_certs.1 v).2.2.2.1)
    simp only [Int.cast_one, one_smul] at h
    exact h
  · have h := lie_pair_spin_eq_zero (a₁ := 0) (b₁ := 1) (a₂ := 3) (b₂ := 6) (c := -1) (u := 0) s
      (by decide) (by decide)
      (fun v ↦ by simpa [sub_eq_add_neg] using (qOct_subalg_certs.1 v).2.2.2.2.1)
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  · have h := lie_pair_spin_eq_zero (a₁ := 0) (b₁ := 2) (a₂ := 3) (b₂ := 5) (c := 1) (u := 0) s
      (by decide) (by decide) (fun v ↦ by simpa using (qOct_subalg_certs.1 v).2.2.2.2.2)
    simp only [Int.cast_one, one_smul] at h
    exact h

private lemma bos0_mem_e6 {b : Fin 16} (hb : 7 ≤ b.val) :
    AdjointCompactSimpleGroup4D.e8BosElem 0 b ∈ AdjointCompactSimpleGroup4D.e6Subalgebra := by
  intro q hq
  have hd : ∀ c d : Fin 16, 1 ≤ c.val → c.val < 7 → 1 ≤ d.val → d.val < 7 →
      ⁅AdjointCompactSimpleGroup4D.e8BosElem c d,
        AdjointCompactSimpleGroup4D.e8BosElem 0 b⁆ = 0 := fun c d hc1 hc7 hd1 hd7 ↦
    lie_e8Bos_disjoint (by omega) (by omega) (by omega) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    (first
      | unfold AdjointCompactSimpleGroup4D.qE7_1
      | unfold AdjointCompactSimpleGroup4D.qE7_2
      | unfold AdjointCompactSimpleGroup4D.qE6_3
      | unfold AdjointCompactSimpleGroup4D.qE6_4) <;>
    simp only [add_lie, sub_lie,
      hd 3 4 (by decide) (by decide) (by decide) (by decide),
      hd 5 6 (by decide) (by decide) (by decide) (by decide),
      hd 3 5 (by decide) (by decide) (by decide) (by decide),
      hd 4 6 (by decide) (by decide) (by decide) (by decide),
      hd 1 2 (by decide) (by decide) (by decide) (by decide),
      hd 1 3 (by decide) (by decide) (by decide) (by decide),
      hd 2 4 (by decide) (by decide) (by decide) (by decide),
      add_zero, sub_self]

private lemma spin1_mem_e6 (s : Fin 16) :
    AdjointCompactSimpleGroup4D.e8SpinElem (1, s) ∈ AdjointCompactSimpleGroup4D.e6Subalgebra := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · have h := lie_pair_spin_eq_zero (a₁ := 3) (b₁ := 4) (a₂ := 5) (b₂ := 6) (c := 1) (u := 1) s
      (by decide) (by decide) (fun v ↦ by simpa using (qOct_subalg_certs.2.1 v).1)
    simp only [Int.cast_one, one_smul] at h
    exact h
  · have h := lie_pair_spin_eq_zero (a₁ := 3) (b₁ := 5) (a₂ := 4) (b₂ := 6) (c := -1) (u := 1) s
      (by decide) (by decide)
      (fun v ↦ by simpa [sub_eq_add_neg] using (qOct_subalg_certs.2.1 v).2.1)
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  · have h := lie_pair_spin_eq_zero (a₁ := 1) (b₁ := 2) (a₂ := 3) (b₂ := 4) (c := -1) (u := 1) s
      (by decide) (by decide)
      (fun v ↦ by simpa [sub_eq_add_neg] using (qOct_subalg_certs.2.1 v).2.2.1)
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at h
    exact h
  · have h := lie_pair_spin_eq_zero (a₁ := 1) (b₁ := 3) (a₂ := 2) (b₂ := 4) (c := 1) (u := 1) s
      (by decide) (by decide) (fun v ↦ by simpa using (qOct_subalg_certs.2.1 v).2.2.2)
    simp only [Int.cast_one, one_smul] at h
    exact h

private lemma j6Elem_mem_e6 :
    AdjointCompactSimpleGroup4D.j6Elem ∈ AdjointCompactSimpleGroup4D.e6Subalgebra := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    (dsimp [AdjointCompactSimpleGroup4D.qE7_1, AdjointCompactSimpleGroup4D.qE7_2,
       AdjointCompactSimpleGroup4D.qE6_3, AdjointCompactSimpleGroup4D.qE6_4,
       AdjointCompactSimpleGroup4D.j6Elem]
     simp only [add_lie, sub_lie, lie_add, lie_sub, bracket_e8Bos]
     norm_num [e8Bos_swap 1 3, e8Bos_swap 1 4, e8Bos_swap 2 3, e8Bos_swap 2 4,
       e8Bos_swap 3 5, e8Bos_swap 3 6, e8Bos_swap 4 5, e8Bos_swap 4 6]
     try simp [AdjointCompactSimpleGroup4D.e8BosElem, so16Elem_diag]
     try abel)

private lemma bos_mem_e7 {a b : Fin 16}
    (ha : a.val < 3 ∨ 7 ≤ a.val) (hb : b.val < 3 ∨ 7 ≤ b.val) :
    AdjointCompactSimpleGroup4D.e8BosElem a b ∈ AdjointCompactSimpleGroup4D.e7Subalgebra := by
  intro q hq
  have hd : ∀ c d : Fin 16, 3 ≤ c.val → c.val ≤ 6 → 3 ≤ d.val → d.val ≤ 6 →
      ⁅AdjointCompactSimpleGroup4D.e8BosElem c d,
        AdjointCompactSimpleGroup4D.e8BosElem a b⁆ = 0 := fun c d hc1 hc2 hd1 hd2 ↦
    lie_e8Bos_disjoint (by rcases ha with h | h <;> omega)
      (by rcases ha with h | h <;> omega)
      (by rcases hb with h | h <;> omega)
      (by rcases hb with h | h <;> omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;>
    (first
      | unfold AdjointCompactSimpleGroup4D.qE7_1
      | unfold AdjointCompactSimpleGroup4D.qE7_2) <;>
    simp only [add_lie, sub_lie,
      hd 3 4 (by decide) (by decide) (by decide) (by decide),
      hd 5 6 (by decide) (by decide) (by decide) (by decide),
      hd 3 5 (by decide) (by decide) (by decide) (by decide),
      hd 4 6 (by decide) (by decide) (by decide) (by decide),
      add_zero, sub_self]

private lemma spin_lt4_mem_e7 {u : Fin 8} (hu : u.val < 4) (s : Fin 16) :
    AdjointCompactSimpleGroup4D.e8SpinElem (u, s) ∈ AdjointCompactSimpleGroup4D.e7Subalgebra := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · have h := lie_pair_spin_eq_zero (a₁ := 3) (b₁ := 4) (a₂ := 5) (b₂ := 6) (c := 1) (u := u) s
      (by decide) (by decide) (fun v ↦ by simpa using (qOct_subalg_certs.2.2 u hu v).1)
    simp only [Int.cast_one, one_smul] at h
    exact h
  · have h := lie_pair_spin_eq_zero (a₁ := 3) (b₁ := 5) (a₂ := 4) (b₂ := 6) (c := -1) (u := u) s
      (by decide) (by decide)
      (fun v ↦ by simpa [sub_eq_add_neg] using (qOct_subalg_certs.2.2 u hu v).2)
    simp only [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at h
    exact h

private lemma r12_mem_e7 :
    AdjointCompactSimpleGroup4D.r1Elem ∈ AdjointCompactSimpleGroup4D.e7Subalgebra ∧
    AdjointCompactSimpleGroup4D.r2Elem ∈ AdjointCompactSimpleGroup4D.e7Subalgebra := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩ <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
      (dsimp [AdjointCompactSimpleGroup4D.qE7_1, AdjointCompactSimpleGroup4D.qE7_2,
         AdjointCompactSimpleGroup4D.r1Elem, AdjointCompactSimpleGroup4D.r2Elem]
       simp only [add_lie, sub_lie, lie_add, lie_sub, bracket_e8Bos]
       norm_num [e8Bos_swap 3 5, e8Bos_swap 3 6, e8Bos_swap 4 5, e8Bos_swap 4 6]
       try simp [AdjointCompactSimpleGroup4D.e8BosElem, so16Elem_diag]
       try abel)

end E8SubalgHelpers
section E8WalshShared

private lemma lie_two_bos_ge7_spin {a b c d : Fin 16}
    (ha : 7 ≤ a.val) (hb : 7 ≤ b.val) (hab : a ≠ b)
    (hc : 7 ≤ c.val) (hd : 7 ≤ d.val) (hcd : c ≠ d)
    (u : Fin 8) (s : Fin 16) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem a b,
      ⁅AdjointCompactSimpleGroup4D.e8BosElem c d,
        AdjointCompactSimpleGroup4D.e8SpinElem (u, s)⁆⁆ =
      ⟨(0, fun r ↦ if r.1 = u then
        (1 / 16 : ℝ) * ((s9IntEx ⟨a.val - 7, by omega⟩ ⟨b.val - 7, by omega⟩ *
          s9IntEx ⟨c.val - 7, by omega⟩ ⟨d.val - 7, by omega⟩) r.2 s : ℝ)
        else 0)⟩ := by
  have _ := hab
  rw [bracket_e8Bos_spin hcd]
  have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ)
      (fun r ↦ e8SpinorGen c d r (u, s))).1 = 0 := by
    change (e8SpinorBilinLin 0 _).1 = 0; rw [map_zero]; rfl
  have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) 0 = 0 := by
    change e8SpinorActLin 0 0 = 0; rw [map_zero]
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext
    change ((so16Elem a b).1 * 0 - 0 * (so16Elem a b).1) +
      (-1 : ℝ) • (e8SpinorBilin 0 (fun r ↦ e8SpinorGen c d r (u, s))).1 = 0
    rw [hb0]; simp
  · change e8SpinorAct (so16Elem a b).1 (fun r ↦ e8SpinorGen c d r (u, s)) -
      e8SpinorAct 0 0 = _
    rw [ha0, sub_zero]
    ext ⟨v, t⟩
    have hact : e8SpinorAct (so16Elem a b).1 (fun r ↦ e8SpinorGen c d r (u, s)) (v, t) =
        ∑ w : Fin 8 × Fin 16, e8SpinorGen a b (v, t) w * e8SpinorGen c d w (u, s) := by
      rw [e8SpinorAct_so16Elem]; rfl
    rw [hact, Fintype.sum_prod_type]
    simp_rw [e8SpinorGen_ge7_ge7_ex ha hb v _ t _, e8SpinorGen_ge7_ge7_ex hc hd _ u _ s]
    by_cases hvu : v = u
    · subst hvu
      rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      · intro w _ hwv; exact Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hwv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hvu, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hvw : v = w
      · subst hvw; simp [hvu]
      · simp [hvw]

private lemma lie_sq_bos_ge7_spin {a b : Fin 16}
    (ha : 7 ≤ a.val) (hb : 7 ≤ b.val) (hab : a ≠ b) (u : Fin 8) (s : Fin 16) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem a b,
      ⁅AdjointCompactSimpleGroup4D.e8BosElem a b,
        AdjointCompactSimpleGroup4D.e8SpinElem (u, s)⁆⁆ =
      (-1 / 4 : ℝ) • AdjointCompactSimpleGroup4D.e8SpinElem (u, s) := by
  rw [lie_two_bos_ge7_spin ha hb hab ha hb hab u s]
  have hne : (⟨a.val - 7, by omega⟩ : Fin 9) ≠ ⟨b.val - 7, by omega⟩ := fun h ↦
    hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  have hsq := s9_walsh_and_sq_certs.1 _ _ hne
  apply E8Compact.ext; apply Prod.ext; · simp [AdjointCompactSimpleGroup4D.e8SpinElem]
  · ext ⟨v, t⟩
    rw [hsq]
    by_cases hvu : v = u
    · subst hvu
      by_cases hts : t = s
      · subst hts; simp [AdjointCompactSimpleGroup4D.e8SpinElem]; norm_num
      · simp [hts, AdjointCompactSimpleGroup4D.e8SpinElem, Matrix.one_apply_ne hts]
    · simp [hvu, AdjointCompactSimpleGroup4D.e8SpinElem]

private def walshBosPairs (r : Fin 4) : (Fin 16 × Fin 16) × (Fin 16 × Fin 16) :=
  match r with
  | ⟨0, _⟩ => ((7, 8), (9, 14))
  | ⟨1, _⟩ => ((7, 8), (10, 13))
  | ⟨2, _⟩ => ((7, 8), (11, 12))
  | ⟨3, _⟩ => ((7, 9), (10, 12))

private lemma lie_walsh_spin (r : Fin 4) (u : Fin 8) (s : Fin 16) :
    let p := walshBosPairs r
    ⁅AdjointCompactSimpleGroup4D.e8BosElem p.1.1 p.1.2,
      ⁅AdjointCompactSimpleGroup4D.e8BosElem p.2.1 p.2.2,
        AdjointCompactSimpleGroup4D.e8SpinElem (u, s)⁆⁆ =
      ((1 / 4 : ℝ) * (walsh16DiagInt r s : ℝ)) •
        AdjointCompactSimpleGroup4D.e8SpinElem (u, s) := by
  have hcert : s9IntEx ⟨(walshBosPairs r).1.1.val - 7, by fin_cases r <;> decide⟩
        ⟨(walshBosPairs r).1.2.val - 7, by fin_cases r <;> decide⟩ *
      s9IntEx ⟨(walshBosPairs r).2.1.val - 7, by fin_cases r <;> decide⟩
        ⟨(walshBosPairs r).2.2.val - 7, by fin_cases r <;> decide⟩ =
      Matrix.diagonal fun s ↦ 4 * walsh16DiagInt r s := by
    fin_cases r
    · exact s9_walsh_and_sq_certs.2.1
    · exact s9_walsh_and_sq_certs.2.2.1
    · exact s9_walsh_and_sq_certs.2.2.2.1
    · exact s9_walsh_and_sq_certs.2.2.2.2.1
  dsimp only
  rw [lie_two_bos_ge7_spin (by fin_cases r <;> decide) (by fin_cases r <;> decide)
    (by fin_cases r <;> decide) (by fin_cases r <;> decide) (by fin_cases r <;> decide)
    (by fin_cases r <;> decide) u s]
  apply E8Compact.ext; apply Prod.ext; · simp [AdjointCompactSimpleGroup4D.e8SpinElem]
  · ext ⟨v, t⟩
    rw [hcert]
    by_cases hvu : v = u
    · subst hvu
      by_cases hts : t = s
      · subst hts; simp [AdjointCompactSimpleGroup4D.e8SpinElem]; ring
      · simp [hts, AdjointCompactSimpleGroup4D.e8SpinElem]
    · simp [hvu, AdjointCompactSimpleGroup4D.e8SpinElem]

private lemma lie_walsh_bos_lt7 (r : Fin 4) {q p : Fin 16} (hq : q.val < 7)
    (hp : p.val < 7 ∨ 7 ≤ p.val) :
    let w := walshBosPairs r
    ⁅AdjointCompactSimpleGroup4D.e8BosElem w.1.1 w.1.2,
      ⁅AdjointCompactSimpleGroup4D.e8BosElem w.2.1 w.2.2,
        AdjointCompactSimpleGroup4D.e8BosElem q p⁆⁆ = 0 := by
  have _ := hp
  dsimp only
  fin_cases r <;>
    (dsimp [walshBosPairs]
     rw [bracket_e8Bos]
     have nq1 : ∀ m : Fin 16, 7 ≤ m.val → m ≠ q := fun m hm ↦ by omega
     simp only [nq1 9 (by decide), nq1 14 (by decide), nq1 10 (by decide),
       nq1 13 (by decide), nq1 11 (by decide), nq1 12 (by decide), ↓reduceIte,
       zero_smul, sub_zero, zero_sub]
     split_ifs <;>
       simp [lie_zero, lie_neg, lie_e8Bos_disjoint,
         nq1 7 (by decide), nq1 8 (by decide), nq1 9 (by decide)])

private lemma lie_sq_bos_ge7_lt7_right {a b q p : Fin 16}
    (ha : 7 ≤ a.val) (hb : 7 ≤ b.val) (hab : a ≠ b) (hq : q.val < 7) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem a b,
      ⁅AdjointCompactSimpleGroup4D.e8BosElem a b,
        AdjointCompactSimpleGroup4D.e8BosElem q p⁆⁆ =
      if p = a ∨ p = b then -AdjointCompactSimpleGroup4D.e8BosElem q p else 0 := by
  have haq : a ≠ q := by omega
  have hbq : b ≠ q := by omega
  by_cases hpa : p = a
  · subst hpa
    simp [bracket_e8Bos, hab, hab.symm, haq, hbq, e8Bos_swap p q]
  · by_cases hpb : p = b
    · subst hpb
      simp [bracket_e8Bos, hab, hab.symm, haq, hbq, e8Bos_swap p q]
    · simp [bracket_e8Bos, haq, hbq, hpa, hpb, Ne.symm hpa, Ne.symm hpb]

private lemma lie_sq_bos_ge7_lt7_left {a b p q : Fin 16}
    (ha : 7 ≤ a.val) (hb : 7 ≤ b.val) (hab : a ≠ b) (hq : q.val < 7) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem a b,
      ⁅AdjointCompactSimpleGroup4D.e8BosElem a b,
        AdjointCompactSimpleGroup4D.e8BosElem p q⁆⁆ =
      if p = a ∨ p = b then -AdjointCompactSimpleGroup4D.e8BosElem p q else 0 := by
  rw [e8Bos_swap q p, lie_neg, lie_neg, lie_sq_bos_ge7_lt7_right ha hb hab hq]
  by_cases h : p = a ∨ p = b <;> simp [h]

private def walsh16SumInt (s : Fin 16) : ℤ :=
  walsh16DiagInt 0 s + 2 * walsh16DiagInt 1 s +
    4 * walsh16DiagInt 2 s + 8 * walsh16DiagInt 3 s

private lemma walsh16SumInt_inj_and_bounds :
    Function.Injective walsh16SumInt ∧
    ∀ s : Fin 16, -15 ≤ walsh16SumInt s ∧ walsh16SumInt s ≤ 15 := by
  refine ⟨s9_walsh_and_sq_certs.2.2.2.2.2.1, fun s ↦ ?_⟩
  have h0 := s9_walsh_and_sq_certs.2.2.2.2.2.2.1 s
  have h1 := s9_walsh_and_sq_certs.2.2.2.2.2.2.2.1 s
  have h2 := s9_walsh_and_sq_certs.2.2.2.2.2.2.2.2.1 s
  have h3 := s9_walsh_and_sq_certs.2.2.2.2.2.2.2.2.2 s
  dsimp [walsh16SumInt]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> omega

end E8WalshShared
/-!
## Section 3 (`EX2`): The Compact Group `F_4 ≤ SO(26) ≤ U(26)` (`d = 26`, `dim 𝔤 = 52`)
-/

section F4FundSection

private def f4FundSubspace : Submodule ℝ E8Compact where
  carrier := {v : E8Compact | v ∈ AdjointCompactSimpleGroup4D.e6Subalgebra ∧
    ∀ y : AdjointCompactSimpleGroup4D.f4Subalgebra, e8Inner y.1 v = 0}
  zero_mem' := ⟨AdjointCompactSimpleGroup4D.e6Subalgebra.zero_mem,
    fun y ↦ e8Inner_zero_right_ex y.1⟩
  add_mem' {a b} ha hb := ⟨AdjointCompactSimpleGroup4D.e6Subalgebra.add_mem ha.1 hb.1,
    fun y ↦ by rw [e8Inner_add_right_ex, ha.2 y, hb.2 y, add_zero]⟩
  smul_mem' r {a} ha := ⟨AdjointCompactSimpleGroup4D.e6Subalgebra.smul_mem r ha.1,
    fun y ↦ by rw [e8Inner_smul_right_ex, ha.2 y, mul_zero]⟩

private lemma f4Fund_lie_mem (x : AdjointCompactSimpleGroup4D.f4Subalgebra)
    {v : E8Compact} (hv : v ∈ f4FundSubspace) :
    ⁅x.1, v⁆ ∈ f4FundSubspace := by
  refine ⟨AdjointCompactSimpleGroup4D.e6Subalgebra.lie_mem
    (AdjointCompactSimpleGroup4D.f4Subalgebra_le_e6Subalgebra x.2) hv.1, fun y ↦ ?_⟩
  have hsk := e8Compact_ad_skew x.1 v y.1
  have hxy : e8Inner ⁅x.1, y.1⁆ v = 0 := hv.2 ⁅x, y⁆
  rw [e8Inner_symm v ⁅x.1, y.1⁆, hxy, add_zero, e8Inner_symm] at hsk
  exact hsk

private noncomputable def f4RawVec (k : Fin 26) : E8Compact :=
  if k.val = 0 then AdjointCompactSimpleGroup4D.e8BosElem 0 7
  else if k.val = 1 then (1 / Real.sqrt 3) • AdjointCompactSimpleGroup4D.j6Elem
  else if h2 : k.val < 10 then
    AdjointCompactSimpleGroup4D.e8BosElem 0 ⟨k.val + 6, by omega⟩
  else
    AdjointCompactSimpleGroup4D.e8SpinElem (1, ⟨k.val - 10, by omega⟩)

private lemma orth_f4_of_lie_q {q : E8Compact}
    (hq : q ∈ [AdjointCompactSimpleGroup4D.qE7_1, AdjointCompactSimpleGroup4D.qE7_2,
               AdjointCompactSimpleGroup4D.qE6_3, AdjointCompactSimpleGroup4D.qE6_4,
               AdjointCompactSimpleGroup4D.qF4_5, AdjointCompactSimpleGroup4D.qF4_6])
    (z : E8Compact) (y : AdjointCompactSimpleGroup4D.f4Subalgebra) :
    e8Inner y.1 ⁅q, z⁆ = 0 := by
  have h0 : ⁅q, y.1⁆ = 0 := y.2 q hq
  have hsk := e8Compact_ad_skew q z y.1
  rw [h0, e8Inner_zero_right_ex, add_zero, e8Inner_symm] at hsk
  exact hsk

private lemma f4RawVec_mem (k : Fin 26) : f4RawVec k ∈ f4FundSubspace := by
  have hbos0_orth : ∀ (p : Fin 16), 7 ≤ p.val →
      ∀ y : AdjointCompactSimpleGroup4D.f4Subalgebra,
        e8Inner y.1 (AdjointCompactSimpleGroup4D.e8BosElem 0 p) = 0 := fun p hp y ↦ by
    have heq : AdjointCompactSimpleGroup4D.e8BosElem 0 p =
        ⁅AdjointCompactSimpleGroup4D.qF4_5, AdjointCompactSimpleGroup4D.e8BosElem 1 p⁆ := by
      dsimp [AdjointCompactSimpleGroup4D.qF4_5]
      rw [sub_lie, bracket_e8Bos, bracket_e8Bos]
      have n1 : (1 : Fin 16) ≠ p := by omega
      have n0 : (0 : Fin 16) ≠ p := by omega
      have n3 : (3 : Fin 16) ≠ p := by omega
      have n6 : (6 : Fin 16) ≠ p := by omega
      simp [n1, n0, n3, n6]
    rw [heq]
    exact orth_f4_of_lie_q (by simp) _ y
  unfold f4RawVec
  split_ifs with h0 h1 h2
  · exact ⟨bos0_mem_e6 (by decide), hbos0_orth 7 (by decide)⟩
  · refine ⟨AdjointCompactSimpleGroup4D.e6Subalgebra.smul_mem _ j6Elem_mem_e6, fun y ↦ ?_⟩
    rw [e8Inner_smul_right_ex]
    have hj6_eq : AdjointCompactSimpleGroup4D.j6Elem =
        (-2 : ℝ) • ⁅AdjointCompactSimpleGroup4D.qF4_5,
          AdjointCompactSimpleGroup4D.e8BosElem 0 2⁆ -
        ⁅AdjointCompactSimpleGroup4D.qE6_4, AdjointCompactSimpleGroup4D.e8BosElem 1 4⁆ +
        ⁅AdjointCompactSimpleGroup4D.qF4_5, AdjointCompactSimpleGroup4D.e8BosElem 3 5⁆ := by
      dsimp [AdjointCompactSimpleGroup4D.j6Elem, AdjointCompactSimpleGroup4D.qF4_5,
        AdjointCompactSimpleGroup4D.qE6_4]
      simp only [add_lie, sub_lie, bracket_e8Bos]
      norm_num [e8Bos_swap 2 1, e8Bos_swap 6 5]
      module
    rw [hj6_eq, e8Inner_add_right_ex, e8Inner_sub_right_ex, e8Inner_smul_right_ex,
      orth_f4_of_lie_q (by simp), orth_f4_of_lie_q (by simp), orth_f4_of_lie_q (by simp)]
    ring
  · exact ⟨bos0_mem_e6 (by change 7 ≤ k.val + 6; omega),
      hbos0_orth ⟨k.val + 6, by omega⟩ (by change 7 ≤ k.val + 6; omega)⟩
  · refine ⟨spin1_mem_e6 ⟨k.val - 10, by omega⟩, fun y ↦ ?_⟩
    set s : Fin 16 := ⟨k.val - 10, by omega⟩
    have heq : AdjointCompactSimpleGroup4D.e8SpinElem (1, s) =
        ⁅AdjointCompactSimpleGroup4D.qF4_5, AdjointCompactSimpleGroup4D.e8SpinElem (2, s)⁆ := by
      dsimp [AdjointCompactSimpleGroup4D.qF4_5]
      rw [sub_lie, bracket_e8Bos_spin (by decide), bracket_e8Bos_spin (by decide)]
      apply E8Compact.ext; apply Prod.ext; · simp [AdjointCompactSimpleGroup4D.e8SpinElem]
      · ext ⟨v, t⟩
        simp only [AdjointCompactSimpleGroup4D.e8SpinElem, e8Compact_sub_val, Prod.snd_sub,
          Pi.sub_apply]
        rw [e8SpinorGen_lt7_lt7_ex (by decide) (by decide) v 2 t s,
            e8SpinorGen_lt7_lt7_ex (by decide) (by decide) v 2 t s]
        have e01 : octPairIntEx ⟨(0 : Fin 16).val, by decide⟩ ⟨(1 : Fin 16).val, by decide⟩ =
            octPairIntEx 0 1 := rfl
        have e36 : octPairIntEx ⟨(3 : Fin 16).val, by decide⟩ ⟨(6 : Fin 16).val, by decide⟩ =
            octPairIntEx 3 6 := rfl
        rw [e01, e36]
        have hc := congrArg (Int.cast : ℤ → ℝ) (oct_and_maj9_ex_certs.2.2.2.2.1 v)
        simp only [Matrix.sub_apply, Int.cast_sub] at hc
        by_cases hts : t = s
        · subst hts
          by_cases hv1 : v = 1
          · subst hv1; simp only [↓reduceIte, Pi.single_eq_same] at hc ⊢; norm_num at hc; linarith
          · have hvn : v.val ≠ 1 := fun h ↦ hv1 (Fin.ext h)
            have hne : (v, s) ≠ (1, s) := fun h ↦ hv1 (Prod.mk.inj h).1
            simp only [hvn, ↓reduceIte, mul_one, Int.cast_zero, Pi.single_eq_of_ne hne] at hc ⊢
            linarith
        · simp [hts]
    rw [heq]
    exact orth_f4_of_lie_q (by simp) _ y

private lemma f4RawVec_eq0 {k : Fin 26} (h : k.val = 0) :
    f4RawVec k = AdjointCompactSimpleGroup4D.e8BosElem 0 7 := by
  unfold f4RawVec; simp only [h, ↓reduceIte]

private lemma f4RawVec_eq1 {k : Fin 26} (h : k.val = 1) :
    f4RawVec k = (1 / Real.sqrt 3) • AdjointCompactSimpleGroup4D.j6Elem := by
  unfold f4RawVec; simp only [h, one_ne_zero, ↓reduceIte]

private lemma f4RawVec_eq2 {k : Fin 26} (h0 : k.val ≠ 0) (h1 : k.val ≠ 1) (h2 : k.val < 10) :
    f4RawVec k = AdjointCompactSimpleGroup4D.e8BosElem 0 ⟨k.val + 6, by omega⟩ := by
  unfold f4RawVec; simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]

private lemma f4RawVec_eq3 {k : Fin 26} (h0 : k.val ≠ 0) (h1 : k.val ≠ 1)
    (h2 : ¬ k.val < 10) :
    f4RawVec k = AdjointCompactSimpleGroup4D.e8SpinElem (1, ⟨k.val - 10, by omega⟩) := by
  unfold f4RawVec; simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]

private lemma f4RawVec_orthonormal (i j : Fin 26) :
    e8Inner (f4RawVec i) (f4RawVec j) = if i = j then 1 else 0 := by
  have hj6_norm : e8Inner AdjointCompactSimpleGroup4D.j6Elem
      AdjointCompactSimpleGroup4D.j6Elem = 3 := by
    change e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 2 +
      AdjointCompactSimpleGroup4D.e8BosElem 3 4 -
      AdjointCompactSimpleGroup4D.e8BosElem 5 6) AdjointCompactSimpleGroup4D.j6Elem = 3
    rw [e8Inner_sub_left_ex, e8Inner_add_left_ex,
      e8Inner_bos_left (by decide), e8Inner_bos_left (by decide), e8Inner_bos_left (by decide)]
    simp [AdjointCompactSimpleGroup4D.j6Elem, AdjointCompactSimpleGroup4D.e8BosElem]; norm_num
  have hs3 : (1 / Real.sqrt 3) * ((1 / Real.sqrt 3) * 3) = 1 := by
    have hp : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    field_simp [hp.ne']; linarith
  have hbos0_j6 : ∀ p : Fin 16, 7 ≤ p.val →
      e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 0 p)
        AdjointCompactSimpleGroup4D.j6Elem = 0 := fun p hp ↦ by
    rw [e8Inner_bos_left (by omega)]
    have hn : ∀ c d : Fin 16, 1 ≤ c.val → 1 ≤ d.val →
        (so16Elem c d).1 0 p = 0 := fun c d hc hd ↦ by
      rw [so16Elem_apply]
      have n1 : ¬ ((0 : Fin 16) = c ∧ p = d) := fun ⟨h, _⟩ ↦ by rw [← h] at hc; omega
      have n2 : ¬ ((0 : Fin 16) = d ∧ p = c) := fun ⟨h, _⟩ ↦ by rw [← h] at hd; omega
      simp [n1, n2]
    change (so16Elem 1 2).1 0 p + (so16Elem 3 4).1 0 p - (so16Elem 5 6).1 0 p = 0
    rw [hn 1 2 (by decide) (by decide), hn 3 4 (by decide) (by decide),
      hn 5 6 (by decide) (by decide)]; ring
  have hb : ∀ p q : Fin 16, 7 ≤ p.val → 7 ≤ q.val →
      e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 0 p)
        (AdjointCompactSimpleGroup4D.e8BosElem 0 q) = if p = q then 1 else 0 :=
    fun p q hp hq ↦ by
      rw [e8Inner_bos_left (Fin.lt_def.mpr (lt_of_lt_of_le (by decide) hp))]
      have hq0 : (0 : Fin 16) ≠ q := fun h ↦ by subst h; exact absurd hq (by decide)
      simp [AdjointCompactSimpleGroup4D.e8BosElem, so16Elem_apply, hq0]
  have hbs : ∀ (p : Fin 16) (k : Fin 8 × Fin 16),
      e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 0 p)
        (AdjointCompactSimpleGroup4D.e8SpinElem k) = 0 := fun p k ↦ by
    rw [e8Inner_symm, e8Inner_spin_left]; simp [AdjointCompactSimpleGroup4D.e8BosElem]
  have hsb : ∀ (p : Fin 16) (k : Fin 8 × Fin 16),
      e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem k)
        (AdjointCompactSimpleGroup4D.e8BosElem 0 p) = 0 := fun p k ↦ by
    rw [e8Inner_spin_left]; simp [AdjointCompactSimpleGroup4D.e8BosElem]
  have hjs : ∀ k : Fin 8 × Fin 16,
      e8Inner AdjointCompactSimpleGroup4D.j6Elem (AdjointCompactSimpleGroup4D.e8SpinElem k) = 0 :=
    fun k ↦ by
      rw [e8Inner_symm, e8Inner_spin_left]
      simp [AdjointCompactSimpleGroup4D.j6Elem, AdjointCompactSimpleGroup4D.e8BosElem]
  have hsj : ∀ k : Fin 8 × Fin 16,
      e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem k) AdjointCompactSimpleGroup4D.j6Elem = 0 :=
    fun k ↦ by
      rw [e8Inner_spin_left]
      simp [AdjointCompactSimpleGroup4D.j6Elem, AdjointCompactSimpleGroup4D.e8BosElem]
  have hss : ∀ k k' : Fin 8 × Fin 16,
      e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem k)
        (AdjointCompactSimpleGroup4D.e8SpinElem k') = if k = k' then 1 else 0 := fun k k' ↦ by
    rw [e8Inner_spin_left]; simp only [AdjointCompactSimpleGroup4D.e8SpinElem, Pi.single_apply]
  have hcase : ∀ k : Fin 26, k.val = 0 ∨ k.val = 1 ∨ (k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val < 10) ∨
      (k.val ≠ 0 ∧ k.val ≠ 1 ∧ ¬ k.val < 10) := fun k ↦ by omega
  rcases hcase i with hi | hi | ⟨hi0, hi1, hi2⟩ | ⟨hi0, hi1, hi2⟩ <;>
    rcases hcase j with hj | hj | ⟨hj0, hj1, hj2⟩ | ⟨hj0, hj1, hj2⟩
  · have hij : i = j := Fin.ext (hi.trans hj.symm)
    rw [f4RawVec_eq0 hi, f4RawVec_eq0 hj, hb 7 7 (by decide) (by decide)]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq0 hi, f4RawVec_eq1 hj, e8Inner_smul_right_ex, hbos0_j6 7 (by decide),
      mul_zero, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    have hne : (7 : Fin 16) ≠ ⟨j.val + 6, by omega⟩ := fun h ↦ by
      rw [Fin.ext_iff] at h; change 7 = j.val + 6 at h; omega
    rw [f4RawVec_eq0 hi, f4RawVec_eq2 hj0 hj1 hj2,
      hb _ _ (by decide) (by change 7 ≤ j.val + 6; omega), ite_eq_right hne, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq0 hi, f4RawVec_eq3 hj0 hj1 hj2, hbs, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq1 hi, f4RawVec_eq0 hj, e8Inner_smul_left_ex, e8Inner_symm,
      hbos0_j6 7 (by decide), mul_zero, ite_eq_right hij]
  · have hij : i = j := Fin.ext (hi.trans hj.symm)
    rw [f4RawVec_eq1 hi, f4RawVec_eq1 hj, e8Inner_smul_left_ex, e8Inner_smul_right_ex,
      hj6_norm, hs3, ite_eq_left hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq1 hi, f4RawVec_eq2 hj0 hj1 hj2, e8Inner_smul_left_ex, e8Inner_symm,
      hbos0_j6 _ (by change 7 ≤ j.val + 6; omega), mul_zero, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq1 hi, f4RawVec_eq3 hj0 hj1 hj2, e8Inner_smul_left_ex, hjs, mul_zero,
      ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    have hne : (⟨i.val + 6, by omega⟩ : Fin 16) ≠ 7 := fun h ↦ by
      rw [Fin.ext_iff] at h; change i.val + 6 = 7 at h; omega
    rw [f4RawVec_eq2 hi0 hi1 hi2, f4RawVec_eq0 hj,
      hb _ _ (by change 7 ≤ i.val + 6; omega) (by decide), ite_eq_right hne, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq2 hi0 hi1 hi2, f4RawVec_eq1 hj, e8Inner_smul_right_ex,
      hbos0_j6 _ (by change 7 ≤ i.val + 6; omega), mul_zero, ite_eq_right hij]
  · rw [f4RawVec_eq2 hi0 hi1 hi2, f4RawVec_eq2 hj0 hj1 hj2,
      hb _ _ (by change 7 ≤ i.val + 6; omega) (by change 7 ≤ j.val + 6; omega)]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val + 6, by omega⟩ : Fin 16) ≠ ⟨j.val + 6, by omega⟩ := fun h ↦ by
        rw [Fin.ext_iff] at h; change i.val + 6 = j.val + 6 at h; exact hij (Fin.ext (by omega))
      rw [ite_eq_right hne, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq2 hi0 hi1 hi2, f4RawVec_eq3 hj0 hj1 hj2, hbs, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq3 hi0 hi1 hi2, f4RawVec_eq0 hj, hsb, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq3 hi0 hi1 hi2, f4RawVec_eq1 hj, e8Inner_smul_right_ex, hsj, mul_zero,
      ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [f4RawVec_eq3 hi0 hi1 hi2, f4RawVec_eq2 hj0 hj1 hj2, hsb, ite_eq_right hij]
  · rw [f4RawVec_eq3 hi0 hi1 hi2, f4RawVec_eq3 hj0 hj1 hj2, hss]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ((1 : Fin 8), (⟨i.val - 10, by omega⟩ : Fin 16)) ≠
          (1, ⟨j.val - 10, by omega⟩) := fun h ↦ by
        have h2 := congrArg (fun q : Fin 8 × Fin 16 ↦ q.2.val) h
        change i.val - 10 = j.val - 10 at h2
        exact hij (Fin.ext (by omega))
      rw [ite_eq_right hne, ite_eq_right hij]

private noncomputable def f4SubVec (k : Fin 26) : f4FundSubspace :=
  ⟨f4RawVec k, f4RawVec_mem k⟩

private noncomputable def f4VecBasis : Module.Basis (Fin 26) ℝ f4FundSubspace := by
  have : FiniteDimensional ℝ AdjointCompactSimpleGroup4D.e6Subalgebra :=
    Module.Finite.of_basis AdjointCompactSimpleGroup4D.e6Basis
  have : FiniteDimensional ℝ AdjointCompactSimpleGroup4D.f4Subalgebra :=
    Module.Finite.of_basis AdjointCompactSimpleGroup4D.f4Basis
  let incF4 : AdjointCompactSimpleGroup4D.f4Subalgebra →ₗ[ℝ]
      AdjointCompactSimpleGroup4D.e6Subalgebra :=
    { toFun := fun y ↦ ⟨y.1, AdjointCompactSimpleGroup4D.f4Subalgebra_le_e6Subalgebra y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let incFund : f4FundSubspace →ₗ[ℝ] AdjointCompactSimpleGroup4D.e6Subalgebra :=
    { toFun := fun v ↦ ⟨v.1, v.2.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hincF4_inj : Function.Injective incF4 := fun a b h ↦
    Subtype.ext (by have h' := congrArg Subtype.val h; exact h')
  have hincFund_inj : Function.Injective incFund := fun a b h ↦
    Subtype.ext (by have h' := congrArg Subtype.val h; exact h')
  have : FiniteDimensional ℝ f4FundSubspace :=
    FiniteDimensional.of_injective incFund hincFund_inj
  have hdisj : Disjoint (LinearMap.range incF4) (LinearMap.range incFund) := by
    rw [Submodule.disjoint_def]
    rintro z ⟨y, rfl⟩ ⟨v, hv_eq⟩
    have h0 : e8Inner y.1 y.1 = 0 := by
      have hy : y.1 = v.1 := congrArg Subtype.val hv_eq.symm
      nth_rw 2 [hy]; exact v.2.2 y
    exact Subtype.ext ((e8Inner_eq_zero_iff_ex y.1).mp h0)
  have hdim_le : Module.finrank ℝ f4FundSubspace ≤ 26 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range incF4) (LinearMap.range incFund)
    rw [hdisj.eq_bot, finrank_bot, add_zero,
      LinearMap.finrank_range_of_inj hincF4_inj,
      LinearMap.finrank_range_of_inj hincFund_inj,
      Module.finrank_eq_card_basis AdjointCompactSimpleGroup4D.f4Basis,
      Fintype.card_fin] at hsup
    have hle := Submodule.finrank_le (LinearMap.range incF4 ⊔ LinearMap.range incFund)
    rw [Module.finrank_eq_card_basis AdjointCompactSimpleGroup4D.e6Basis,
      Fintype.card_fin] at hle
    omega
  have hli : LinearIndependent ℝ f4SubVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hcoe : ∀ s : Finset (Fin 26),
        (∑ i ∈ s, c i • f4SubVec i).1 = ∑ i ∈ s, c i • f4RawVec i := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha _ih => simp [Finset.sum_insert ha, f4SubVec]
    have h0 : e8InnerBilin (f4RawVec k) (∑ i : Fin 26, c i • f4SubVec i).1 = 0 := by
      rw [hc]; simp
    rw [hcoe Finset.univ, map_sum] at h0
    simp only [LinearMap.map_smul, smul_eq_mul,
      show ∀ i : Fin 26, e8InnerBilin (f4RawVec k) (f4RawVec i) =
        e8Inner (f4RawVec k) (f4RawVec i) from fun _ ↦ rfl,
      f4RawVec_orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  have hspan_eq : Submodule.span ℝ (Set.range f4SubVec) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm
      (Submodule.finrank_le _)
      (by rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hdim_le))
  exact Module.Basis.mk hli (by rw [hspan_eq])

private lemma f4Fund_parseval {u v : E8Compact}
    (hu : u ∈ f4FundSubspace) (hv : v ∈ f4FundSubspace) :
    (∑ k : Fin 26, e8Inner u (f4RawVec k) * e8Inner (f4RawVec k) v) = e8Inner u v := by
  have _ := hu
  let v_sub : f4FundSubspace := ⟨v, hv⟩
  have hbasis : ∀ i : Fin 26, ((f4VecBasis i : f4FundSubspace) : E8Compact) = f4RawVec i :=
    fun i ↦ by simp [f4VecBasis, f4SubVec]
  have hcoe : ∀ (c : Fin 26 → ℝ) (s : Finset (Fin 26)),
      ((∑ i ∈ s, c i • f4VecBasis i : f4FundSubspace) : E8Compact) =
        ∑ i ∈ s, c i • f4RawVec i := fun c s ↦ by
    rw [Submodule.coe_sum]; simp only [Submodule.coe_smul, hbasis]
  have hv_sum0 : v = ∑ i : Fin 26, (f4VecBasis.repr v_sub i) • f4RawVec i := by
    have h := congrArg Subtype.val (f4VecBasis.sum_repr v_sub).symm
    rwa [hcoe] at h
  have hrepr : ∀ k : Fin 26, f4VecBasis.repr v_sub k = e8Inner (f4RawVec k) v := fun k ↦ by
    conv_rhs => rw [hv_sum0]
    change _ = e8InnerBilin (f4RawVec k) (∑ i : Fin 26, (f4VecBasis.repr v_sub i) • f4RawVec i)
    rw [map_sum]
    simp [smul_eq_mul,
      show ∀ i : Fin 26, e8InnerBilin (f4RawVec k) (f4RawVec i) =
        e8Inner (f4RawVec k) (f4RawVec i) from fun _ ↦ rfl,
      f4RawVec_orthonormal]
  have hv_sum : v = ∑ k : Fin 26, e8Inner (f4RawVec k) v • f4RawVec k :=
    hv_sum0.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hrepr k])
  conv_rhs => rw [hv_sum]
  change _ = e8InnerBilin u (∑ k : Fin 26, e8Inner (f4RawVec k) v • f4RawVec k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.map_smul, smul_eq_mul, mul_comm]; rfl

private noncomputable def f4CoordC (v : E8Compact) : Fin 26 → ℂ :=
  fun i ↦ (e8Inner (f4RawVec i) v : ℂ)

private lemma f4CoordC_rawVec (k : Fin 26) : f4CoordC (f4RawVec k) = Pi.single k 1 := by
  ext i
  simp only [f4CoordC, f4RawVec_orthonormal, Pi.single_apply]
  by_cases h : i = k <;> simp [h]

private lemma f4CoordC_smul_ex (r : ℝ) (v : E8Compact) :
    f4CoordC (r • v) = (r : ℂ) • f4CoordC v := by
  ext i
  simp only [f4CoordC, e8Inner_smul_right_ex, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

private noncomputable def f4FundRho :
    AdjointCompactSimpleGroup4D.f4Subalgebra →ₗ[ℝ] Matrix (Fin 26) (Fin 26) ℂ where
  toFun x := Matrix.of fun i j ↦ (e8Inner (f4RawVec i) ⁅x.1, f4RawVec j⁆ : ℂ)
  map_add' x y := by
    ext i j
    have hc : ((x + y : AdjointCompactSimpleGroup4D.f4Subalgebra) : E8Compact) = x.1 + y.1 := rfl
    simp only [Matrix.of_apply, Matrix.add_apply, hc, add_lie, e8Inner_add_right_ex,
      Complex.ofReal_add]
  map_smul' r x := by
    ext i j
    have hc : ((r • x : AdjointCompactSimpleGroup4D.f4Subalgebra) : E8Compact) = r • x.1 := rfl
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, hc, smul_lie,
      e8Inner_smul_right_ex, Complex.real_smul, Complex.ofReal_mul]

private lemma f4FundRho_mulVec_coord (x : AdjointCompactSimpleGroup4D.f4Subalgebra)
    {v : E8Compact} (hv : v ∈ f4FundSubspace) :
    (f4FundRho x).mulVec (f4CoordC v) = f4CoordC ⁅x.1, v⁆ := by
  ext i
  simp only [f4FundRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
    Matrix.of_apply, f4CoordC, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  have hterm : ∀ j : Fin 26,
      e8Inner (f4RawVec i) ⁅x.1, f4RawVec j⁆ * e8Inner (f4RawVec j) v =
        -(e8Inner ⁅x.1, f4RawVec i⁆ (f4RawVec j) * e8Inner (f4RawVec j) v) := fun j ↦ by
    have hsk := e8Compact_ad_skew x.1 (f4RawVec i) (f4RawVec j)
    linear_combination (e8Inner (f4RawVec j) v) * hsk
  simp_rw [hterm, Finset.sum_neg_distrib]
  rw [f4Fund_parseval (f4Fund_lie_mem x (f4RawVec_mem i)) hv]
  linarith [e8Compact_ad_skew x.1 (f4RawVec i) v]

private lemma f4FundRho_im_zero (x : AdjointCompactSimpleGroup4D.f4Subalgebra) (i j : Fin 26) :
    (f4FundRho x i j).im = 0 := by
  simp [f4FundRho]

private lemma f4FundRho_skew (x : AdjointCompactSimpleGroup4D.f4Subalgebra) :
    (f4FundRho x)ᴴ = -f4FundRho x := by
  ext i j
  simp only [f4FundRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_apply,
    Matrix.of_apply, Complex.star_def, Complex.conj_ofReal, Matrix.neg_apply, ← Complex.ofReal_neg]
  congr 1
  have hsk := e8Compact_ad_skew x.1 (f4RawVec i) (f4RawVec j)
  rw [e8Inner_symm ⁅x.1, f4RawVec i⁆ (f4RawVec j)] at hsk
  linarith

private lemma f4FundRho_trace_zero (x : AdjointCompactSimpleGroup4D.f4Subalgebra) :
    (f4FundRho x).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsk := e8Compact_ad_skew x.1 (f4RawVec i) (f4RawVec i)
  rw [e8Inner_symm ⁅x.1, f4RawVec i⁆ (f4RawVec i)] at hsk
  have h0 : e8Inner (f4RawVec i) ⁅x.1, f4RawVec i⁆ = 0 := by linarith
  change ((e8Inner (f4RawVec i) ⁅x.1, f4RawVec i⁆ : ℝ) : ℂ) = 0
  rw [h0, Complex.ofReal_zero]

private lemma f4FundRho_lie (x y : AdjointCompactSimpleGroup4D.f4Subalgebra) :
    f4FundRho ⁅x, y⁆ = f4FundRho x * f4FundRho y - f4FundRho y * f4FundRho x := by
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  rw [← f4CoordC_rawVec k, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    f4FundRho_mulVec_coord _ (f4RawVec_mem k),
    f4FundRho_mulVec_coord _ (f4RawVec_mem k),
    f4FundRho_mulVec_coord _ (f4Fund_lie_mem y (f4RawVec_mem k)),
    f4FundRho_mulVec_coord _ (f4RawVec_mem k),
    f4FundRho_mulVec_coord _ (f4Fund_lie_mem x (f4RawVec_mem k))]
  ext i
  simp [f4CoordC, e8Inner_sub_right_ex]
private def f4DiagEigInt (k : Fin 26) : ℤ :=
  if k.val = 0 then 2304
  else if k.val = 1 then 0
  else if h2 : k.val < 10 then 64 * (k.val - 1 : ℤ)
  else 576 + walsh16SumInt ⟨k.val - 10, by omega⟩

private lemma f4DiagEigInt_injective : Function.Injective f4DiagEigInt := by
  intro i j hij
  obtain ⟨hwinj, hwbd⟩ := walsh16SumInt_inj_and_bounds
  have hrange : ∀ k : Fin 26, (k.val = 0 ∧ f4DiagEigInt k = 2304) ∨
      (k.val = 1 ∧ f4DiagEigInt k = 0) ∨
      (2 ≤ k.val ∧ k.val < 10 ∧ f4DiagEigInt k = 64 * ((k.val : ℤ) - 1)) ∨
      (10 ≤ k.val ∧ f4DiagEigInt k = 576 + walsh16SumInt ⟨k.val - 10, by omega⟩ ∧
        561 ≤ f4DiagEigInt k ∧ f4DiagEigInt k ≤ 591) := fun k ↦ by
    unfold f4DiagEigInt
    split_ifs with h0 h1 h2
    · exact Or.inl ⟨h0, rfl⟩
    · exact Or.inr (Or.inl ⟨h1, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2, rfl⟩))
    · have := hwbd ⟨k.val - 10, by omega⟩
      exact Or.inr (Or.inr (Or.inr ⟨by omega, rfl, by omega, by omega⟩))
  rcases hrange i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi1, hi2, ei⟩ | ⟨hi, ei, ei1, ei2⟩ <;>
    rcases hrange j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj1, hj2, ej⟩ | ⟨hj, ej, ej1, ej2⟩
  all_goals try exact Fin.ext (by omega)
  have hW : walsh16SumInt ⟨i.val - 10, by omega⟩ = walsh16SumInt ⟨j.val - 10, by omega⟩ := by
    omega
  have h := congrArg Fin.val (hwinj hW)
  change i.val - 10 = j.val - 10 at h
  exact Fin.ext (by omega)

private def f4Bos7Gen (m : Fin 8) : AdjointCompactSimpleGroup4D.f4Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem 7 ⟨m.val + 8, by omega⟩,
    bos_mem_f4 (by decide) (by change 7 ≤ m.val + 8; omega)⟩

private def f4WalshGen1 (r : Fin 4) : AdjointCompactSimpleGroup4D.f4Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem (walshBosPairs r).1.1 (walshBosPairs r).1.2,
    bos_mem_f4 (by fin_cases r <;> decide) (by fin_cases r <;> decide)⟩

private def f4WalshGen2 (r : Fin 4) : AdjointCompactSimpleGroup4D.f4Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem (walshBosPairs r).2.1 (walshBosPairs r).2.2,
    bos_mem_f4 (by fin_cases r <;> decide) (by fin_cases r <;> decide)⟩

private lemma f4_diagOp_eq :
    (∑ m : Fin 8, (-64 * (m.val + 1 : ℂ)) • (f4FundRho (f4Bos7Gen m) * f4FundRho (f4Bos7Gen m))) +
    (∑ r : Fin 4, (4 * ((2 : ℂ) ^ r.val)) •
      (f4FundRho (f4WalshGen1 r) * f4FundRho (f4WalshGen2 r))) =
    Matrix.diagonal (fun k ↦ (f4DiagEigInt k : ℂ)) := by
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  rw [Matrix.diagonal_mulVec_single, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
  have hsq_act : ∀ m : Fin 8,
      (f4FundRho (f4Bos7Gen m) * f4FundRho (f4Bos7Gen m)).mulVec (Pi.single k 1) =
        ((if k.val = 0 then (-1 : ℂ)
          else if k.val = 1 then 0
          else if k.val < 10 then (if k.val = m.val + 2 then -1 else 0)
          else (-1 / 4 : ℂ))) • Pi.single k 1 := fun m ↦ by
    rw [← f4CoordC_rawVec k, ← Matrix.mulVec_mulVec,
      f4FundRho_mulVec_coord _ (f4RawVec_mem k),
      f4FundRho_mulVec_coord _ (f4Fund_lie_mem _ (f4RawVec_mem k)),
      f4CoordC_rawVec k]
    have hbr : ⁅(f4Bos7Gen m).1, ⁅(f4Bos7Gen m).1, f4RawVec k⁆⁆ =
        (if k.val = 0 then (-1 : ℝ)
         else if k.val = 1 then 0
         else if k.val < 10 then (if k.val = m.val + 2 then -1 else 0)
         else (-1 / 4 : ℝ)) • f4RawVec k := by
      unfold f4RawVec f4Bos7Gen
      have hm7 : 7 ≤ (⟨m.val + 8, by omega⟩ : Fin 16).val := by change 7 ≤ m.val + 8; omega
      have hm_ne : (7 : Fin 16) ≠ ⟨m.val + 8, by omega⟩ := fun h ↦ by
        rw [Fin.ext_iff] at h; change 7 = m.val + 8 at h; omega
      have hb_ne : ∀ c : Fin 16, c.val < 7 → (⟨m.val + 8, by omega⟩ : Fin 16) ≠ c :=
        fun c hc h ↦ by rw [Fin.ext_iff] at h; change m.val + 8 = c.val at h; omega
      split_ifs with hk0 hk1 hk2 hkm
      · rw [lie_sq_bos_ge7_lt7_right (by decide) hm7 hm_ne (by decide)]; simp
      · have hj0 : ⁅AdjointCompactSimpleGroup4D.e8BosElem 7 ⟨m.val + 8, by omega⟩,
            AdjointCompactSimpleGroup4D.j6Elem⁆ = 0 := by
          dsimp [AdjointCompactSimpleGroup4D.j6Elem]
          rw [lie_sub, lie_add,
            lie_e8Bos_disjoint (hb_ne 1 (by decide)) (by decide) (hb_ne 2 (by decide))
              (by decide),
            lie_e8Bos_disjoint (hb_ne 3 (by decide)) (by decide) (hb_ne 4 (by decide))
              (by decide),
            lie_e8Bos_disjoint (hb_ne 5 (by decide)) (by decide) (hb_ne 6 (by decide))
              (by decide)]
          simp
        rw [lie_smul, hj0, smul_zero, lie_zero, zero_smul]
      · rw [lie_sq_bos_ge7_lt7_right (by decide) hm7 hm_ne (by decide)]
        have hpeq : (⟨k.val + 6, by omega⟩ : Fin 16) = ⟨m.val + 8, by omega⟩ :=
          Fin.ext (by change k.val + 6 = m.val + 8; omega)
        simp [hpeq]
      · rw [lie_sq_bos_ge7_lt7_right (by decide) hm7 hm_ne (by decide)]
        have hp7 : (⟨k.val + 6, by omega⟩ : Fin 16) ≠ 7 := fun h ↦ by
          rw [Fin.ext_iff] at h; change k.val + 6 = 7 at h; omega
        have hpne : (⟨k.val + 6, by omega⟩ : Fin 16) ≠ ⟨m.val + 8, by omega⟩ := fun h ↦ by
          rw [Fin.ext_iff] at h; change k.val + 6 = m.val + 8 at h; exact hkm (by omega)
        simp [hp7, hpne]
      · exact lie_sq_bos_ge7_spin (by decide) hm7 hm_ne 1 ⟨k.val - 10, by omega⟩
    rw [hbr, f4CoordC_smul_ex, f4CoordC_rawVec k]
    congr 1
    split_ifs <;> simp
  have hw_act : ∀ r : Fin 4,
      (f4FundRho (f4WalshGen1 r) * f4FundRho (f4WalshGen2 r)).mulVec (Pi.single k 1) =
        ((if h : k.val < 10 then (0 : ℂ)
          else (1 / 4 : ℂ) * (walsh16DiagInt r ⟨k.val - 10, by omega⟩ : ℂ))) •
          Pi.single k 1 := fun r ↦ by
    rw [← f4CoordC_rawVec k, ← Matrix.mulVec_mulVec,
      f4FundRho_mulVec_coord _ (f4RawVec_mem k),
      f4FundRho_mulVec_coord _ (f4Fund_lie_mem _ (f4RawVec_mem k)),
      f4CoordC_rawVec k]
    have hbr : ⁅(f4WalshGen1 r).1, ⁅(f4WalshGen2 r).1, f4RawVec k⁆⁆ =
        (if h : k.val < 10 then (0 : ℝ)
         else (1 / 4 : ℝ) * (walsh16DiagInt r ⟨k.val - 10, by omega⟩ : ℝ)) • f4RawVec k := by
      unfold f4RawVec f4WalshGen1 f4WalshGen2
      by_cases hk10 : k.val < 10
      · simp only [hk10, ↓reduceDIte, zero_smul]
        split_ifs with hk0 hk1
        · exact lie_walsh_bos_lt7 r (by decide) (Or.inr (by decide))
        · rw [lie_smul, lie_smul]
          dsimp [AdjointCompactSimpleGroup4D.j6Elem]
          rw [lie_sub, lie_add, lie_sub, lie_add,
            lie_walsh_bos_lt7 r (by decide) (Or.inl (by decide)),
            lie_walsh_bos_lt7 r (by decide) (Or.inl (by decide)),
            lie_walsh_bos_lt7 r (by decide) (Or.inl (by decide))]
          simp
        · exact lie_walsh_bos_lt7 r (by decide) (Or.inr (by change 7 ≤ k.val + 6; omega))
      · have hn0 : k.val ≠ 0 := by omega
        have hn1 : k.val ≠ 1 := by omega
        simp only [hk10, hn0, hn1, ↓reduceIte, ↓reduceDIte]
        exact lie_walsh_spin r 1 ⟨k.val - 10, by omega⟩
    rw [hbr, f4CoordC_smul_ex, f4CoordC_rawVec k]
    congr 1
    split_ifs <;> simp
  simp_rw [Matrix.smul_mulVec, hsq_act, hw_act, smul_smul, ← Finset.sum_smul, ← add_smul]
  have hscalar :
      (∑ m : Fin 8, (-64 * (m.val + 1 : ℂ)) *
        (if k.val = 0 then (-1 : ℂ)
         else if k.val = 1 then 0
         else if k.val < 10 then (if k.val = m.val + 2 then -1 else 0)
         else (-1 / 4 : ℂ))) +
      (∑ r : Fin 4, (4 * ((2 : ℂ) ^ r.val)) *
        (if h : k.val < 10 then (0 : ℂ)
         else (1 / 4 : ℂ) * (walsh16DiagInt r ⟨k.val - 10, by omega⟩ : ℂ))) =
      (f4DiagEigInt k : ℂ) := by
    unfold f4DiagEigInt
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte]
      rw [Fin.sum_univ_eight]; norm_num
    · by_cases hk1 : k.val = 1
      · simp [hk1]
      · by_cases hk2 : k.val < 10
        · simp only [hk0, hk1, hk2, ↓reduceIte, ↓reduceDIte, mul_zero, Finset.sum_const_zero,
            add_zero]
          let m₀ : Fin 8 := ⟨k.val - 2, by omega⟩
          rw [Finset.sum_eq_single m₀]
          · have heq : k.val = m₀.val + 2 := by dsimp [m₀]; omega
            simp only [heq, ↓reduceIte]; dsimp [m₀]
            have hk_ge : 1 ≤ k.val := by omega
            push_cast [Int.ofNat_sub hk_ge]; ring
          · intro m _ hm
            have hne : k.val ≠ m.val + 2 := fun h ↦ hm (Fin.ext (by dsimp [m₀]; omega))
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hk0, hk1, hk2, ↓reduceIte, ↓reduceDIte]
          have hs1 : (∑ m : Fin 8, (-64 * (m.val + 1 : ℂ)) * (-1 / 4 : ℂ)) = 576 := by
            rw [Fin.sum_univ_eight]; norm_num
          have hs2 : (∑ r : Fin 4, (4 * ((2 : ℂ) ^ r.val)) *
              ((1 / 4 : ℂ) * (walsh16DiagInt r ⟨k.val - 10, by omega⟩ : ℂ))) =
              (walsh16SumInt ⟨k.val - 10, by omega⟩ : ℂ) := by
            rw [Fin.sum_univ_four]; dsimp [walsh16SumInt]; push_cast; ring
          rw [hs1, hs2]; push_cast; ring
  rw [hscalar]
  ext i; by_cases h : i = k <;> simp [h]

private theorem f4FundRho_irred_and_schur :
    (∀ W : Submodule ℂ (Fin 26 → ℂ),
      (∀ x : AdjointCompactSimpleGroup4D.f4Subalgebra,
        ∀ v ∈ W, (f4FundRho x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ M : Matrix (Fin 26) (Fin 26) ℂ,
      (∀ x : AdjointCompactSimpleGroup4D.f4Subalgebra, M * f4FundRho x = f4FundRho x * M) →
        M = M 0 0 • 1) := by
  let d_eig : Fin 26 → ℂ := fun k ↦ (f4DiagEigInt k : ℂ)
  have hd_inj : Function.Injective d_eig := fun i j hij ↦
    f4DiagEigInt_injective (Int.cast_injective hij)
  have hskew_ne : ∀ (z : AdjointCompactSimpleGroup4D.f4Subalgebra) {a b : Fin 26},
      f4FundRho z b a ≠ 0 → f4FundRho z a b ≠ 0 := fun z {a b} hne h0 ↦ by
    have hsk := congrFun (congrFun (f4FundRho_skew z) b) a
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, h0, star_zero] at hsk
    exact hne (neg_eq_zero.mp hsk.symm)
  have hspin_edge : ∀ s : Fin 16,
      ∃ z : AdjointCompactSimpleGroup4D.f4Subalgebra,
        f4FundRho z 0 ⟨s.val + 10, by omega⟩ ≠ 0 := fun s ↦ by
    let s' : Fin 16 := ⟨4 * (s.val / 4) + (3 - s.val % 4), by omega⟩
    let z : AdjointCompactSimpleGroup4D.f4Subalgebra :=
      ⟨AdjointCompactSimpleGroup4D.e8SpinElem (0, s'), spin0_mem_f4 s'⟩
    refine ⟨z, hskew_ne z ?_⟩
    simp only [f4FundRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ne_eq,
      Complex.ofReal_eq_zero]
    have hf0 : f4RawVec 0 = AdjointCompactSimpleGroup4D.e8BosElem 0 7 := rfl
    have hfk : f4RawVec ⟨s.val + 10, by omega⟩ =
        AdjointCompactSimpleGroup4D.e8SpinElem (1, s) := by
      unfold f4RawVec
      have n1 : s.val + 10 ≠ 1 := by omega
      have n2 : ¬ (s.val + 10 < 10) := by omega
      simp [n1, n2]
    rw [hf0, hfk, ← lie_skew]
    change e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem (1, s))
      (-⁅AdjointCompactSimpleGroup4D.e8BosElem 0 7,
        AdjointCompactSimpleGroup4D.e8SpinElem (0, s')⁆) ≠ 0
    rw [e8Inner_neg_right_ex, neg_ne_zero, bracket_e8Bos_spin (by decide), e8Inner_spin_left]
    change e8SpinorGen 0 7 (1, s) (0, s') ≠ 0
    rw [e8SpinorGen_lt7_ge7_ex (a := 0) (b := 7) (by decide) (by decide) 1 0 s s']
    have ho : (octLeftInt ⟨(0 : Fin 16).val, by decide⟩ 1 0 : ℝ) = 1 := by
      exact_mod_cast oct_and_maj9_ex_certs.2.2.2.1.1
    have hm : (maj9Int ⟨(7 : Fin 16).val - 7, by decide⟩ s s' : ℝ) ≠ 0 := by
      exact_mod_cast oct_and_maj9_ex_certs.2.2.1 s
    rw [ho]; intro h0
    exact hm (by linarith)
  refine irred_and_schur_of_diag_star (by decide : 2 ≤ 26) f4FundRho f4FundRho_skew
    d_eig hd_inj (fun W hW v hv ↦ ?_) (fun M hM ↦ ?_) (fun k hk ↦ ?_)
  · rw [← f4_diagOp_eq, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
    refine W.add_mem (W.sum_mem fun m _ ↦ ?_) (W.sum_mem fun r _ ↦ ?_)
    · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      exact W.smul_mem _ (hW _ _ (hW _ v hv))
    · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      exact W.smul_mem _ (hW _ _ (hW _ v hv))
  · rw [← f4_diagOp_eq, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;>
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← Matrix.mul_assoc M,
        hM _, Matrix.mul_assoc, hM _, ← Matrix.mul_assoc]
  · by_cases hk1 : k.val = 1
    · have hk_eq : k = 1 := Fin.ext hk1
      subst hk_eq; right
      obtain ⟨z₁, hz₁⟩ := hspin_edge 0
      let z₂ : AdjointCompactSimpleGroup4D.f4Subalgebra :=
        ⟨AdjointCompactSimpleGroup4D.e8SpinElem (0, 0), spin0_mem_f4 0⟩
      refine ⟨10, z₁, z₂, hz₁, ?_⟩
      simp only [f4FundRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ne_eq,
        Complex.ofReal_eq_zero]
      have hf10 : f4RawVec 10 = AdjointCompactSimpleGroup4D.e8SpinElem (1, 0) := by
        unfold f4RawVec; simp
      have hf1 : f4RawVec 1 = (1 / Real.sqrt 3) • AdjointCompactSimpleGroup4D.j6Elem := by
        unfold f4RawVec; simp
      rw [hf10, hf1, lie_smul, e8Inner_smul_right_ex, ← lie_skew, e8Inner_neg_right_ex]
      have hj : e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem (1, 0))
          ⁅AdjointCompactSimpleGroup4D.j6Elem,
            AdjointCompactSimpleGroup4D.e8SpinElem (0, 0)⁆ = -3 / 2 := by
        dsimp [AdjointCompactSimpleGroup4D.j6Elem, z₂]
        rw [sub_lie, add_lie,
          bracket_e8Bos_spin (by decide), bracket_e8Bos_spin (by decide),
          bracket_e8Bos_spin (by decide),
          e8Inner_sub_right_ex, e8Inner_add_right_ex,
          e8Inner_spin_left, e8Inner_spin_left, e8Inner_spin_left]
        change e8SpinorGen 1 2 (1, 0) (0, 0) + e8SpinorGen 3 4 (1, 0) (0, 0) -
          e8SpinorGen 5 6 (1, 0) (0, 0) = -3 / 2
        rw [e8SpinorGen_lt7_lt7_ex (a := 1) (b := 2) (by decide) (by decide) 1 0 0 0,
          e8SpinorGen_lt7_lt7_ex (a := 3) (b := 4) (by decide) (by decide) 1 0 0 0,
          e8SpinorGen_lt7_lt7_ex (a := 5) (b := 6) (by decide) (by decide) 1 0 0 0]
        have e12 : octPairIntEx ⟨(1 : Fin 16).val, by decide⟩ ⟨(2 : Fin 16).val, by decide⟩ =
            octPairIntEx 1 2 := rfl
        have e34 : octPairIntEx ⟨(3 : Fin 16).val, by decide⟩ ⟨(4 : Fin 16).val, by decide⟩ =
            octPairIntEx 3 4 := rfl
        have e56 : octPairIntEx ⟨(5 : Fin 16).val, by decide⟩ ⟨(6 : Fin 16).val, by decide⟩ =
            octPairIntEx 5 6 := rfl
        rw [e12, e34, e56]
        have hc := congrArg (Int.cast : ℤ → ℝ) oct_and_maj9_ex_certs.2.2.2.1.2
        simp only [Matrix.sub_apply, Matrix.add_apply, Int.cast_sub, Int.cast_add, Int.cast_neg,
          Int.cast_ofNat] at hc
        simp only [↓reduceIte, mul_one]; linarith
      rw [hj]
      have hp : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
      intro h; linarith
    · left
      have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      by_cases hk2 : k.val < 10
      · let m : Fin 8 := ⟨k.val - 2, by omega⟩
        refine ⟨f4Bos7Gen m, ?_⟩
        simp only [f4FundRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ne_eq,
          Complex.ofReal_eq_zero]
        have hf0 : f4RawVec ⟨0, by decide⟩ = AdjointCompactSimpleGroup4D.e8BosElem 0 7 := rfl
        have hfk : f4RawVec k = AdjointCompactSimpleGroup4D.e8BosElem 0 ⟨k.val + 6, by omega⟩ :=
          f4RawVec_eq2 hk0 hk1 hk2
        have hm_eq : (⟨m.val + 8, by omega⟩ : Fin 16) = ⟨k.val + 6, by omega⟩ :=
          Fin.ext (by change k.val - 2 + 8 = k.val + 6; omega)
        rw [hf0, hfk]
        change e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 0 7)
          ⁅AdjointCompactSimpleGroup4D.e8BosElem 7 ⟨m.val + 8, by omega⟩,
            AdjointCompactSimpleGroup4D.e8BosElem 0 ⟨k.val + 6, by omega⟩⁆ ≠ 0
        rw [hm_eq, bracket_e8Bos]
        have n1 : (⟨k.val + 6, by omega⟩ : Fin 16) ≠ 0 := fun h ↦ by
          rw [Fin.ext_iff] at h; change k.val + 6 = 0 at h; omega
        have n2 : (7 : Fin 16) ≠ 0 := by decide
        have n3 : (7 : Fin 16) ≠ ⟨k.val + 6, by omega⟩ := fun h ↦ by
          rw [Fin.ext_iff] at h; change 7 = k.val + 6 at h; omega
        simp only [n1, n2, n3, ↓reduceIte, zero_smul, one_smul, sub_zero, zero_sub, add_zero]
        rw [e8Bos_swap 0 7, neg_neg, e8Inner_bos_left (by decide : (0 : Fin 16) < 7)]
        simp [AdjointCompactSimpleGroup4D.e8BosElem, so16Elem_apply]
      · obtain ⟨z, hz⟩ := hspin_edge ⟨k.val - 10, by omega⟩
        have hkeq : (⟨(⟨k.val - 10, by omega⟩ : Fin 16).val + 10, by omega⟩ : Fin 26) = k :=
          Fin.ext (by change k.val - 10 + 10 = k.val; omega)
        rw [hkeq] at hz
        exact ⟨z, hz⟩

-- Freudenthal–Albert complexified trilinear form `f4CubicC` on `ℂ^26`:
private noncomputable def f4CubicEntry (i j k : Fin 26) : ℂ :=
  (e8Inner ⁅f4RawVec i, ⁅AdjointCompactSimpleGroup4D.qF4_5, f4RawVec j⁆⁆
    ⁅AdjointCompactSimpleGroup4D.qF4_6, f4RawVec k⁆ : ℂ)

private noncomputable def f4CubicC (u v w : Fin 26 → ℂ) : ℂ :=
  ∑ i : Fin 26, ∑ j : Fin 26, ∑ k : Fin 26, u i * v j * w k * f4CubicEntry i j k

private lemma f4CubicC_lin1 (a b y z : Fin 26 → ℂ) (c : ℂ) :
    f4CubicC (a + b) y z = f4CubicC a y z + f4CubicC b y z ∧
    f4CubicC (c • a) y z = c * f4CubicC a y z := by
  refine ⟨?_, ?_⟩
  · simp only [f4CubicC, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [f4CubicC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring

private lemma f4CubicC_lin2 (x a b z : Fin 26 → ℂ) (c : ℂ) :
    f4CubicC x (a + b) z = f4CubicC x a z + f4CubicC x b z ∧
    f4CubicC x (c • a) z = c * f4CubicC x a z := by
  refine ⟨?_, ?_⟩
  · simp only [f4CubicC, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [f4CubicC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring

private lemma f4CubicC_lin3 (x y a b : Fin 26 → ℂ) (c : ℂ) :
    f4CubicC x y (a + b) = f4CubicC x y a + f4CubicC x y b ∧
    f4CubicC x y (c • a) = c * f4CubicC x y a := by
  refine ⟨?_, ?_⟩
  · simp only [f4CubicC, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [f4CubicC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring

private lemma f4CubicC_coord {a b c : E8Compact}
    (ha : a ∈ f4FundSubspace) (hb : b ∈ f4FundSubspace) (hc : c ∈ f4FundSubspace) :
    f4CubicC (f4CoordC a) (f4CoordC b) (f4CoordC c) =
      (e8Inner ⁅a, ⁅AdjointCompactSimpleGroup4D.qF4_5, b⁆⁆
        ⁅AdjointCompactSimpleGroup4D.qF4_6, c⁆ : ℂ) := by
  have hsum : ∀ x : E8Compact, x ∈ f4FundSubspace →
      x = ∑ i : Fin 26, e8Inner (f4RawVec i) x • f4RawVec i := fun x hx ↦ by
    let xs : f4FundSubspace := ⟨x, hx⟩
    have hbasis : ∀ i : Fin 26, ((f4VecBasis i : f4FundSubspace) : E8Compact) = f4RawVec i :=
      fun i ↦ by simp [f4VecBasis, f4SubVec]
    have hcoe : ∀ (c : Fin 26 → ℝ) (s : Finset (Fin 26)),
        ((∑ k ∈ s, c k • f4VecBasis k : f4FundSubspace) : E8Compact) =
          ∑ k ∈ s, c k • f4RawVec k := fun c s ↦ by
      rw [Submodule.coe_sum]; simp only [Submodule.coe_smul, hbasis]
    have h1 : x = ∑ k : Fin 26, (f4VecBasis.repr xs k) • f4RawVec k := by
      have h := congrArg Subtype.val (f4VecBasis.sum_repr xs).symm
      rwa [hcoe] at h
    have hr : ∀ i : Fin 26, f4VecBasis.repr xs i = e8Inner (f4RawVec i) x := fun i ↦ by
      conv_rhs => rw [h1]
      change _ = e8InnerBilin (f4RawVec i) _
      rw [map_sum]
      simp [smul_eq_mul,
        show ∀ k : Fin 26, e8InnerBilin (f4RawVec i) (f4RawVec k) =
          e8Inner (f4RawVec i) (f4RawVec k) from fun _ ↦ rfl, f4RawVec_orthonormal]
    exact h1.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hr k])
  unfold f4CubicC f4CubicEntry f4CoordC
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  let L : E8Compact →ₗ[ℝ] E8Compact →ₗ[ℝ] E8Compact →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun z ↦
                e8InnerBilin ⁅x, ⁅AdjointCompactSimpleGroup4D.qF4_5, y⁆⁆
                  ⁅AdjointCompactSimpleGroup4D.qF4_6, z⁆
              map_add' := fun z₁ z₂ ↦ by rw [lie_add, map_add]
              map_smul' := fun r z₁ ↦ by rw [lie_smul, LinearMap.map_smul]; rfl }
          map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by
            dsimp; rw [lie_add, lie_add, map_add, LinearMap.add_apply]
          map_smul' := fun r y₁ ↦ LinearMap.ext fun z ↦ by
            dsimp; rw [lie_smul, lie_smul, map_smul, LinearMap.smul_apply]; rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
        dsimp; rw [add_lie, map_add, LinearMap.add_apply]
      map_smul' := fun r x₁ ↦ LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
        dsimp; rw [smul_lie, map_smul, LinearMap.smul_apply]; rfl }
  have e1 : ∀ (f : Fin 26 → ℝ) (y z : E8Compact),
      L (∑ i, f i • f4RawVec i) y z = ∑ i, f i * L (f4RawVec i) y z := fun f y z ↦ by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have e2 : ∀ (x : E8Compact) (f : Fin 26 → ℝ) (z : E8Compact),
      L x (∑ j, f j • f4RawVec j) z = ∑ j, f j * L x (f4RawVec j) z := fun x f z ↦ by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have e3 : ∀ (x y : E8Compact) (f : Fin 26 → ℝ),
      L x y (∑ k, f k • f4RawVec k) = ∑ k, f k * L x y (f4RawVec k) := fun x y f ↦ by
    simp only [map_sum, map_smul, smul_eq_mul]
  change (∑ i, ∑ j, ∑ k, _ * L (f4RawVec i) (f4RawVec j) (f4RawVec k)) = L a b c
  conv_rhs => rw [hsum a ha, hsum b hb, hsum c hc]
  rw [e1]
  simp only [e2, e3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

private lemma f4CubicC_der (x : AdjointCompactSimpleGroup4D.f4Subalgebra)
    (u v w : Fin 26 → ℂ) :
    f4CubicC ((f4FundRho x).mulVec u) v w +
      f4CubicC u ((f4FundRho x).mulVec v) w +
      f4CubicC u v ((f4FundRho x).mulVec w) = 0 := by
  have hbasis : ∀ i j k : Fin 26,
      f4CubicC ((f4FundRho x).mulVec (Pi.single i 1)) (Pi.single j 1) (Pi.single k 1) +
      f4CubicC (Pi.single i 1) ((f4FundRho x).mulVec (Pi.single j 1)) (Pi.single k 1) +
      f4CubicC (Pi.single i 1) (Pi.single j 1) ((f4FundRho x).mulVec (Pi.single k 1)) = 0 := by
    intro i j k
    rw [← f4CoordC_rawVec i, ← f4CoordC_rawVec j, ← f4CoordC_rawVec k,
      f4FundRho_mulVec_coord x (f4RawVec_mem i),
      f4FundRho_mulVec_coord x (f4RawVec_mem j),
      f4FundRho_mulVec_coord x (f4RawVec_mem k),
      f4CubicC_coord (f4Fund_lie_mem x (f4RawVec_mem i)) (f4RawVec_mem j) (f4RawVec_mem k),
      f4CubicC_coord (f4RawVec_mem i) (f4Fund_lie_mem x (f4RawVec_mem j)) (f4RawVec_mem k),
      f4CubicC_coord (f4RawVec_mem i) (f4RawVec_mem j) (f4Fund_lie_mem x (f4RawVec_mem k)),
      ← Complex.ofReal_add, ← Complex.ofReal_add]
    have hq5 : ⁅x.1, AdjointCompactSimpleGroup4D.qF4_5⁆ = 0 := by
      rw [← lie_skew, x.2 _ (by simp), neg_zero]
    have hq6 : ⁅x.1, AdjointCompactSimpleGroup4D.qF4_6⁆ = 0 := by
      rw [← lie_skew, x.2 _ (by simp), neg_zero]
    have hc5 : ⁅AdjointCompactSimpleGroup4D.qF4_5, ⁅x.1, f4RawVec j⁆⁆ =
        ⁅x.1, ⁅AdjointCompactSimpleGroup4D.qF4_5, f4RawVec j⁆⁆ := by
      rw [leibniz_lie x.1 AdjointCompactSimpleGroup4D.qF4_5 (f4RawVec j), hq5, zero_lie, zero_add]
    have hc6 : ⁅AdjointCompactSimpleGroup4D.qF4_6, ⁅x.1, f4RawVec k⁆⁆ =
        ⁅x.1, ⁅AdjointCompactSimpleGroup4D.qF4_6, f4RawVec k⁆⁆ := by
      rw [leibniz_lie x.1 AdjointCompactSimpleGroup4D.qF4_6 (f4RawVec k), hq6, zero_lie, zero_add]
    rw [hc5, hc6, ← e8Inner_add_left_ex,
      ← leibniz_lie x.1 (f4RawVec i) ⁅AdjointCompactSimpleGroup4D.qF4_5, f4RawVec j⁆]
    have hsk := e8Compact_ad_skew x.1
      ⁅f4RawVec i, ⁅AdjointCompactSimpleGroup4D.qF4_5, f4RawVec j⁆⁆
      ⁅AdjointCompactSimpleGroup4D.qF4_6, f4RawVec k⁆
    exact Complex.ofReal_eq_zero.mpr hsk
  have hexp_v : ∀ z : Fin 26 → ℂ, z = ∑ r : Fin 26, z r • Pi.single r 1 := fun z ↦ by
    ext r; simp [Pi.single_apply]
  have hlin_sum1 : ∀ (s : Finset (Fin 26)) (f : Fin 26 → Fin 26 → ℂ) (y z : Fin 26 → ℂ),
      f4CubicC (∑ r ∈ s, f r) y z = ∑ r ∈ s, f4CubicC (f r) y z := fun s f y z ↦ by
    induction s using Finset.induction_on with
    | empty => unfold f4CubicC; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, (f4CubicC_lin1 _ _ y z 1).1,
        Finset.sum_insert ha, ih]
  have hlin_sum2 : ∀ (x : Fin 26 → ℂ) (s : Finset (Fin 26)) (f : Fin 26 → Fin 26 → ℂ)
      (z : Fin 26 → ℂ),
      f4CubicC x (∑ r ∈ s, f r) z = ∑ r ∈ s, f4CubicC x (f r) z := fun x s f z ↦ by
    induction s using Finset.induction_on with
    | empty => unfold f4CubicC; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, (f4CubicC_lin2 x _ _ z 1).1,
        Finset.sum_insert ha, ih]
  have hlin_sum3 : ∀ (x y : Fin 26 → ℂ) (s : Finset (Fin 26)) (f : Fin 26 → Fin 26 → ℂ),
      f4CubicC x y (∑ r ∈ s, f r) = ∑ r ∈ s, f4CubicC x y (f r) := fun x y s f ↦ by
    induction s using Finset.induction_on with
    | empty => unfold f4CubicC; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, (f4CubicC_lin3 x y _ _ 1).1,
        Finset.sum_insert ha, ih]
  conv_lhs =>
    rw [hexp_v u, hexp_v v, hexp_v w]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hlin_sum1, hlin_sum1, hlin_sum1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [(f4CubicC_lin1 _ 0 _ _ (u i)).2]
  rw [hlin_sum2, hlin_sum2, hlin_sum2, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
  simp_rw [(f4CubicC_lin2 _ _ 0 _ (v j)).2]
  rw [hlin_sum3, hlin_sum3, hlin_sum3, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
  rw [(f4CubicC_lin3 _ _ _ 0 (w k)).2, (f4CubicC_lin3 _ _ _ 0 (w k)).2,
    (f4CubicC_lin3 _ _ _ 0 (w k)).2, ← mul_add, ← mul_add, hbasis i j k, mul_zero]

private lemma f4CubicEntry_001_ne_zero : f4CubicEntry 0 0 1 ≠ 0 := by
  unfold f4CubicEntry
  have hf0 : f4RawVec 0 = AdjointCompactSimpleGroup4D.e8BosElem 0 7 := rfl
  have hf1 : f4RawVec 1 = (1 / Real.sqrt 3) • AdjointCompactSimpleGroup4D.j6Elem := by
    unfold f4RawVec; simp
  rw [hf0, hf1, lie_smul, e8Inner_smul_right_ex]
  have hb1 : ⁅AdjointCompactSimpleGroup4D.e8BosElem 0 7,
      ⁅AdjointCompactSimpleGroup4D.qF4_5, AdjointCompactSimpleGroup4D.e8BosElem 0 7⁆⁆ =
      AdjointCompactSimpleGroup4D.e8BosElem 0 1 := by
    dsimp [AdjointCompactSimpleGroup4D.qF4_5]
    rw [sub_lie, bracket_e8Bos, bracket_e8Bos]
    simp only [↓reduceIte, show (1 : Fin 16) ≠ 0 by decide, show (1 : Fin 16) ≠ 7 by decide,
      show (0 : Fin 16) ≠ 7 by decide, show (6 : Fin 16) ≠ 0 by decide,
      show (3 : Fin 16) ≠ 0 by decide, show (6 : Fin 16) ≠ 7 by decide,
      show (3 : Fin 16) ≠ 7 by decide, one_smul, zero_smul, sub_zero, zero_sub, add_zero, sub_zero]
    rw [lie_neg, bracket_e8Bos]
    simp [e8Bos_swap 1 0]
  have hb2 : ⁅AdjointCompactSimpleGroup4D.qF4_6, AdjointCompactSimpleGroup4D.j6Elem⁆ =
      -AdjointCompactSimpleGroup4D.e8BosElem 0 1 -
        AdjointCompactSimpleGroup4D.e8BosElem 3 6 +
        AdjointCompactSimpleGroup4D.e8BosElem 4 5 := by
    dsimp [AdjointCompactSimpleGroup4D.qF4_6, AdjointCompactSimpleGroup4D.j6Elem]
    simp only [add_lie, lie_sub, lie_add, bracket_e8Bos]
    norm_num [e8Bos_swap 2 1, e8Bos_swap 5 4]
    module
  rw [hb1, hb2, e8Inner_add_right_ex, e8Inner_sub_right_ex, e8Inner_neg_right_ex,
    e8Inner_bos_left (by decide : (0 : Fin 16) < 1),
    e8Inner_bos_left (by decide : (0 : Fin 16) < 1),
    e8Inner_bos_left (by decide : (0 : Fin 16) < 1)]
  simp only [AdjointCompactSimpleGroup4D.e8BosElem, so16Elem_apply, ne_eq, Complex.ofReal_eq_zero]
  norm_num

private noncomputable def f4AmbSubgroup : Subgroup (Matrix.unitaryGroup (Fin 26) ℂ) where
  carrier := {U | U ∈ realUnitarySubgroup 26 ∧
    ∀ u v w : Fin 26 → ℂ,
      f4CubicC (U.1.mulVec u) (U.1.mulVec v) (U.1.mulVec w) = f4CubicC u v w}
  one_mem' := ⟨(realUnitarySubgroup 26).one_mem, fun u v w ↦ by simp⟩
  mul_mem' {a b} ha hb := ⟨(realUnitarySubgroup 26).mul_mem ha.1 hb.1, fun u v w ↦ by
    change f4CubicC ((a.1 * b.1).mulVec u) ((a.1 * b.1).mulVec v) ((a.1 * b.1).mulVec w) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha.2, hb.2]⟩
  inv_mem' {a} ha := ⟨(realUnitarySubgroup 26).inv_mem ha.1, fun u v w ↦ by
    have hmul : a.1 * (a⁻¹ : Matrix.unitaryGroup (Fin 26) ℂ).1 = 1 := by
      change (a * a⁻¹).1 = 1; simp
    have h1 := ha.2 ((a⁻¹).1.mulVec u) ((a⁻¹).1.mulVec v) ((a⁻¹).1.mulVec w)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1.symm⟩

private lemma isClosed_f4AmbSubgroup :
    IsClosed (f4AmbSubgroup : Set (Matrix.unitaryGroup (Fin 26) ℂ)) := by
  have hcont_cubic : ∀ u v w : Fin 26 → ℂ,
      Continuous (fun U : Matrix.unitaryGroup (Fin 26) ℂ ↦
        f4CubicC (U.1.mulVec u) (U.1.mulVec v) (U.1.mulVec w)) := fun u v w ↦ by
    unfold f4CubicC
    have hm : ∀ (x : Fin 26 → ℂ) (r : Fin 26),
        Continuous (fun U : Matrix.unitaryGroup (Fin 26) ℂ ↦ U.1.mulVec x r) := fun x r ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun m _ ↦
        (Continuous.matrix_elem continuous_subtype_val r m).mul continuous_const
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun k _ ↦
        (((hm u i).mul (hm v j)).mul (hm w k)).mul continuous_const
  have heq : (f4AmbSubgroup : Set (Matrix.unitaryGroup (Fin 26) ℂ)) =
      (realUnitarySubgroup 26 : Set (Matrix.unitaryGroup (Fin 26) ℂ)) ∩
        ⋂ u : Fin 26 → ℂ, ⋂ v : Fin 26 → ℂ, ⋂ w : Fin 26 → ℂ,
          {U | f4CubicC (U.1.mulVec u) (U.1.mulVec v) (U.1.mulVec w) = f4CubicC u v w} := by
    ext U; simp [f4AmbSubgroup]
  rw [heq]
  exact (isClosed_realUnitarySubgroup 26).inter
    (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun w ↦
      isClosed_eq (hcont_cubic u v w) continuous_const)

private lemma exp_mem_f4AmbSubgroup (x : AdjointCompactSimpleGroup4D.f4Subalgebra) (t : ℝ) :
    expUnitary (t • f4FundRho x) (skew_real_smul t (f4FundRho_skew x)) ∈ f4AmbSubgroup :=
  ⟨exp_mem_realUnitarySubgroup (f4FundRho_skew x) (f4FundRho_im_zero x) t,
   exp_preserves_trilinearC f4CubicC f4CubicC_lin1 f4CubicC_lin2 f4CubicC_lin3
     (f4CubicC_der x) t⟩

private noncomputable def f4FundBasis :
    Module.Basis (Fin 52) ℝ AdjointCompactSimpleGroup4D.f4Subalgebra :=
  (repAdBasisPkg (by decide : 2 ≤ 26) AdjointCompactSimpleGroup4D.f4Basis
    f4FundRho f4FundRho_skew f4FundRho_lie f4FundRho_irred_and_schur.1).1

private lemma f4FundBasis_spec :
    (∀ i j : Fin 52, frobInner (f4FundRho (f4FundBasis i)) (f4FundRho (f4FundBasis j)) =
      if i = j then 1 else 0) ∧
    (∀ x : AdjointCompactSimpleGroup4D.f4Subalgebra,
      (AdjointCompactSimpleGroup4D.genAdMatR f4FundBasis x)ᵀ =
        -AdjointCompactSimpleGroup4D.genAdMatR f4FundBasis x) :=
  (repAdBasisPkg (by decide : 2 ≤ 26) AdjointCompactSimpleGroup4D.f4Basis
    f4FundRho f4FundRho_skew f4FundRho_lie f4FundRho_irred_and_schur.1).2

/-- **EX2 (`F4FundCompactGroup`):** the compact group `F_4 ≤ SO(26) ≤ U(26)` (`d = 26`). That it
is simply connected is classical and is not proved in this file. -/
abbrev F4FundCompactGroup : Type :=
  SimpleRepGroup (by decide : 2 ≤ 26) f4FundBasis f4FundRho f4FundRho_lie
    f4FundRho_irred_and_schur.1 f4AmbSubgroup

/-- Canonical `26`-dimensional alias `F4CompactGroup := F4FundCompactGroup`. -/
abbrev F4CompactGroup : Type := F4FundCompactGroup

instance instCompactSpaceF4Fund : CompactSpace F4FundCompactGroup :=
  isCompact_iff_compactSpace.mp
    (isClosed_repSubgroup (by decide : 2 ≤ 26) f4FundBasis f4FundRho f4FundRho_lie
      f4FundRho_irred_and_schur.1 f4AmbSubgroup isClosed_f4AmbSubgroup).isCompact

/-- Exact center cardinality `Nat.card (Subgroup.center F4CompactGroup) = 1`. -/
theorem f4CompactGroup_center_card : Nat.card (Subgroup.center F4CompactGroup) = 1 := by
  have hbot : Subgroup.center F4CompactGroup = ⊥ := by
    rw [eq_bot_iff]; intro g hg
    obtain ⟨c, _, hsc⟩ := (repCoverHom_ker_eq_center_and_scalar (by decide) (by decide)
      (by decide : 2 ≤ 26) f4FundBasis f4FundRho f4FundBasis_spec.1 f4FundBasis_spec.2
      f4FundRho_skew f4FundRho_trace_zero f4FundRho_lie f4FundRho_irred_and_schur.1
      f4FundRho_irred_and_schur.2 f4AmbSubgroup exp_mem_f4AmbSubgroup).2 g hg
    rcases g.2 with ⟨w, _, hw⟩
    have him0 : c.im = 0 := by
      have h00 : (g.1.1 0 0).im = 0 := by rw [← hw]; exact w.2.1.1 0 0
      rw [hsc] at h00; simpa using h00
    have hc3 : c ^ 3 = 1 := by
      let e0 : Fin 26 → ℂ := Pi.single 0 1
      let e1 : Fin 26 → ℂ := Pi.single 1 1
      have hpres : f4CubicC (g.1.1.mulVec e0) (g.1.1.mulVec e0) (g.1.1.mulVec e1) =
          f4CubicC e0 e0 e1 := by
        have hg_eq : g.1.1 = w.1.1 := by rw [← hw]; rfl
        rw [hg_eq]; exact w.2.1.2 e0 e0 e1
      rw [hsc, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        (f4CubicC_lin1 _ 0 _ _ c).2, (f4CubicC_lin2 _ _ 0 _ c).2,
        (f4CubicC_lin3 _ _ _ 0 c).2] at hpres
      have hval : f4CubicC e0 e0 e1 = f4CubicEntry 0 0 1 := by
        unfold f4CubicC
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 1]
            · simp [e0, e1]
            · intro k _ hk; simp [e1, hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro j _ hj; exact Finset.sum_eq_zero fun _ _ ↦ by
              simp [e0, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [e0, Pi.single_apply, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hval] at hpres
      have hsub : (c ^ 3 - 1) * f4CubicEntry 0 0 1 = 0 := by linear_combination hpres
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right f4CubicEntry_001_ne_zero)
    have hc_re : c = (c.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hre3 : c.re ^ 3 = 1 ^ 3 := by
      have h1 : ((c.re ^ 3 : ℝ) : ℂ) = (1 : ℂ) := by push_cast; rw [← hc_re]; exact hc3
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      linarith
    have hre1 : c.re = 1 := Odd.pow_injective (by decide : Odd 3) hre3
    apply Subtype.ext; apply Subtype.ext
    change g.1.1 = 1
    rw [hsc, hc_re, hre1]; simp
  rw [hbot]; exact Nat.card_unique

/-- `IsCompactConnectedSimpleLieGroup` witness for `F4FundCompactGroup` (`d = 26`, `dim = 52`). -/
noncomputable def f4FundIsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup F4FundCompactGroup :=
  simpleRepIsCompactConnectedSimpleLieGroup (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl : 2 ≤ 26)
    f4FundBasis f4FundRho f4FundBasis_spec.1 f4FundBasis_spec.2 f4FundRho_skew
    f4FundRho_trace_zero f4FundRho_lie f4FundRho_irred_and_schur.1 f4FundRho_irred_and_schur.2
    f4AmbSubgroup isClosed_f4AmbSubgroup exp_mem_f4AmbSubgroup
    CompactSimpleGaugeFamily.f4.toCentralQuotientDatum f4CompactGroup_center_card

/-- Alias `f4IsCompactConnectedSimpleLieGroup`. -/
noncomputable abbrev f4IsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup F4CompactGroup :=
  f4FundIsCompactConnectedSimpleLieGroup

/-- Faithful `26`-dimensional gauge carrier `FaithfulGaugeCarrier F4FundCompactGroup 26`. -/
noncomputable def f4FundFaithfulGaugeCarrier : FaithfulGaugeCarrier F4FundCompactGroup 26 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup f4FundIsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- Alias `f4FaithfulGaugeCarrier`. -/
noncomputable abbrev f4FaithfulGaugeCarrier : FaithfulGaugeCarrier F4CompactGroup 26 :=
  f4FundFaithfulGaugeCarrier

/-- Exact intrinsic Lie dimension `simpleLieDim f4FundIsCompactConnectedSimpleLieGroup = 52`. -/
theorem simpleLieDim_f4Fund_eq : simpleLieDim f4FundIsCompactConnectedSimpleLieGroup = 52 :=
  simpleLieDim_simpleRep_eq (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl : 2 ≤ 26)
    f4FundBasis f4FundRho f4FundBasis_spec.1 f4FundBasis_spec.2 f4FundRho_skew
    f4FundRho_trace_zero f4FundRho_lie f4FundRho_irred_and_schur.1 f4FundRho_irred_and_schur.2
    f4AmbSubgroup isClosed_f4AmbSubgroup exp_mem_f4AmbSubgroup
    CompactSimpleGaugeFamily.f4.toCentralQuotientDatum f4CompactGroup_center_card

/-- Alias `simpleLieDim_f4_eq`. -/
theorem simpleLieDim_f4_eq : simpleLieDim f4IsCompactConnectedSimpleLieGroup = 52 :=
  simpleLieDim_f4Fund_eq

/-- Sharp `β ^ 416 * exp (-(β * δ))` four-dimensional even-box Wilson plaquette large-field bound
for `F4CompactGroup` (`8 * 52 = 416`). -/
theorem f4_plaquette_largeField_evenBox :
    8 * simpleLieDim f4IsCompactConnectedSimpleLieGroup = 416 ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D F4CompactGroup f4IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ 26 - f4IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 416 * Real.exp (-(β * δ)) := by
  have hdim := simpleLieDim_f4_eq
  refine ⟨by rw [hdim], ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox f4IsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb; exact hb

end F4FundSection
/-!
## Shared Complex-Pair Representation Builder (`J₀^2 = -id`) for `E_6 (27_ℂ)` & `E_7 (56_ℂ)`
-/

section ComplexPairRepBuilder

private lemma trace_zero_of_simple_lie {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [LieAlgebra.IsSimple ℝ 𝔤] {n : ℕ}
    (ρ : 𝔤 →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (hlie : ∀ x y : 𝔤, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) (x : 𝔤) :
    (ρ x).trace = 0 := by
  let J_tr : LieIdeal ℝ 𝔤 :=
    { carrier := {z : 𝔤 | (ρ z).trace = 0}
      zero_mem' := by change (ρ 0).trace = 0; rw [map_zero, Matrix.trace_zero]
      add_mem' := fun {a b} ha hb ↦ by
        change (ρ (a + b)).trace = 0; rw [map_add, Matrix.trace_add, ha, hb, add_zero]
      smul_mem' := fun r {a} ha ↦ by
        change (ρ (r • a)).trace = 0; rw [map_smul, Matrix.trace_smul, ha, smul_zero]
      lie_mem := fun {y a} _ ↦ by
        change (ρ ⁅y, a⁆).trace = 0
        rw [hlie, Matrix.trace_sub, Matrix.trace_mul_comm (ρ y) (ρ a), sub_self] }
  have hne_bot : J_tr ≠ ⊥ := by
    have hex : ∃ a b : 𝔤, ⁅a, b⁆ ≠ 0 := by
      by_contra hall; push Not at hall
      exact (LieAlgebra.IsSimple.non_abelian ℝ : ¬IsLieAbelian 𝔤) ⟨hall⟩
    obtain ⟨a, b, hab⟩ := hex
    intro hbot
    have hm : ⁅a, b⁆ ∈ J_tr := by
      change (ρ ⁅a, b⁆).trace = 0
      rw [hlie, Matrix.trace_sub, Matrix.trace_mul_comm (ρ a) (ρ b), sub_self]
    rw [hbot, LieSubmodule.mem_bot] at hm
    exact hab hm
  have htop : J_tr = ⊤ := (LieAlgebra.IsSimple.eq_bot_or_eq_top J_tr).resolve_left hne_bot
  have hx : x ∈ J_tr := by rw [htop]; trivial
  exact hx

private def cpxSubspace (J₀ : E8Compact) : Submodule ℝ E8Compact where
  carrier := {w : E8Compact | ⁅J₀, ⁅J₀, w⁆⁆ = -w}
  zero_mem' := by change ⁅J₀, ⁅J₀, 0⁆⁆ = -0; simp
  add_mem' {a b} ha hb := by
    change ⁅J₀, ⁅J₀, a + b⁆⁆ = -(a + b)
    rw [lie_add, lie_add, ha, hb, neg_add]
  smul_mem' r {a} ha := by
    change ⁅J₀, ⁅J₀, r • a⁆⁆ = -(r • a)
    rw [lie_smul, lie_smul, ha, smul_neg]

private lemma cpxSubspace_J_mem {J₀ w : E8Compact} (hw : w ∈ cpxSubspace J₀) :
    ⁅J₀, w⁆ ∈ cpxSubspace J₀ := by
  change ⁅J₀, ⁅J₀, ⁅J₀, w⁆⁆⁆ = -⁅J₀, w⁆
  have h : ⁅J₀, ⁅J₀, w⁆⁆ = -w := hw
  rw [h, lie_neg]

private lemma cpxSubspace_lie_mem {J₀ x w : E8Compact}
    (hcomm : ⁅J₀, x⁆ = 0) (hw : w ∈ cpxSubspace J₀) :
    ⁅x, w⁆ ∈ cpxSubspace J₀ := by
  change ⁅J₀, ⁅J₀, ⁅x, w⁆⁆⁆ = -⁅x, w⁆
  have h1 : ⁅J₀, ⁅x, w⁆⁆ = ⁅x, ⁅J₀, w⁆⁆ := by
    rw [leibniz_lie J₀ x w, hcomm, zero_lie, zero_add]
  have h2 : ⁅J₀, ⁅x, ⁅J₀, w⁆⁆⁆ = ⁅x, ⁅J₀, ⁅J₀, w⁆⁆⁆ := by
    rw [leibniz_lie J₀ x ⁅J₀, w⁆, hcomm, zero_lie, zero_add]
  have hw' : ⁅J₀, ⁅J₀, w⁆⁆ = -w := hw
  rw [h1, h2, hw', lie_neg]

private lemma cpxSubspace_orth_of_ad2 {J₀ z w : E8Compact} {c : ℝ}
    (hc : c ≠ -1) (hz : ⁅J₀, ⁅J₀, z⁆⁆ = c • z) (hw : w ∈ cpxSubspace J₀) :
    e8Inner z w = 0 := by
  have hw' : ⁅J₀, ⁅J₀, w⁆⁆ = -w := hw
  have h1 := e8Compact_ad_skew J₀ ⁅J₀, z⁆ w
  have h2 := e8Compact_ad_skew J₀ z ⁅J₀, w⁆
  have hsym : e8Inner ⁅J₀, ⁅J₀, z⁆⁆ w = e8Inner z ⁅J₀, ⁅J₀, w⁆⁆ := by linarith
  rw [hz, hw', e8Inner_smul_left_ex, e8Inner_neg_right_ex] at hsym
  have hsub : (c + 1) * e8Inner z w = 0 := by linarith
  exact (mul_eq_zero.mp hsub).resolve_left (by intro h0; apply hc; linarith)

private noncomputable def cpxCoordC {n : ℕ} (J₀ : E8Compact) (u : Fin n → E8Compact)
    (w : E8Compact) : Fin n → ℂ :=
  fun i ↦ (e8Inner (u i) w : ℂ) + Complex.I * (e8Inner ⁅J₀, u i⁆ w : ℂ)

private lemma cpxCoordC_add {n : ℕ} (J₀ : E8Compact) (u : Fin n → E8Compact)
    (a b : E8Compact) :
    cpxCoordC J₀ u (a + b) = cpxCoordC J₀ u a + cpxCoordC J₀ u b := by
  ext i
  simp only [cpxCoordC, Pi.add_apply, e8Inner_add_right_ex, Complex.ofReal_add]
  ring

private lemma cpxCoordC_smul {n : ℕ} (J₀ : E8Compact) (u : Fin n → E8Compact)
    (r : ℝ) (a : E8Compact) :
    cpxCoordC J₀ u (r • a) = (r : ℂ) • cpxCoordC J₀ u a := by
  ext i
  simp only [cpxCoordC, Pi.smul_apply, smul_eq_mul, e8Inner_smul_right_ex, Complex.ofReal_mul]
  ring

private lemma cpxCoordC_J {n : ℕ} (J₀ : E8Compact) (u : Fin n → E8Compact)
    (hu : ∀ i : Fin n, u i ∈ cpxSubspace J₀) (w : E8Compact) :
    cpxCoordC J₀ u ⁅J₀, w⁆ = Complex.I • cpxCoordC J₀ u w := by
  ext i
  simp only [cpxCoordC, Pi.smul_apply, smul_eq_mul]
  have h1 : e8Inner (u i) ⁅J₀, w⁆ = -e8Inner ⁅J₀, u i⁆ w := by
    linarith [e8Compact_ad_skew J₀ (u i) w]
  have h2 : e8Inner ⁅J₀, u i⁆ ⁅J₀, w⁆ = e8Inner (u i) w := by
    have hsk := e8Compact_ad_skew J₀ ⁅J₀, u i⁆ w
    have hui : ⁅J₀, ⁅J₀, u i⁆⁆ = -u i := hu i
    rw [hui, e8Inner_neg_left_ex] at hsk
    linarith
  rw [h1, h2]
  push_cast
  linear_combination (-(e8Inner ⁅J₀, u i⁆ w : ℂ)) * Complex.I_sq

private lemma cpxPair_orthonormal {n : ℕ} {J₀ : E8Compact} {u : Fin n → E8Compact}
    (hu : ∀ i : Fin n, u i ∈ cpxSubspace J₀)
    (huu : ∀ i j : Fin n, e8Inner (u i) (u j) = if i = j then 1 else 0)
    (huv : ∀ i j : Fin n, e8Inner (u i) ⁅J₀, u j⁆ = 0) :
    (∀ i j : Fin n, e8Inner ⁅J₀, u i⁆ ⁅J₀, u j⁆ = if i = j then 1 else 0) ∧
    (∀ k : Fin n, cpxCoordC J₀ u (u k) = Pi.single k 1) ∧
    (∀ k : Fin n, cpxCoordC J₀ u ⁅J₀, u k⁆ = Complex.I • Pi.single k 1) := by
  have hvv : ∀ i j : Fin n, e8Inner ⁅J₀, u i⁆ ⁅J₀, u j⁆ = if i = j then 1 else 0 :=
    fun i j ↦ by
      have hsk := e8Compact_ad_skew J₀ ⁅J₀, u i⁆ (u j)
      have hui : ⁅J₀, ⁅J₀, u i⁆⁆ = -u i := hu i
      rw [hui, e8Inner_neg_left_ex] at hsk
      have heq : e8Inner ⁅J₀, u i⁆ ⁅J₀, u j⁆ = e8Inner (u i) (u j) := by linarith
      rw [heq, huu i j]
  have hcu : ∀ k : Fin n, cpxCoordC J₀ u (u k) = Pi.single k 1 := fun k ↦ by
    ext i
    have hvu : e8Inner ⁅J₀, u i⁆ (u k) = 0 := by
      rw [e8Inner_symm]; exact huv k i
    simp only [cpxCoordC, huu i k, hvu, Complex.ofReal_zero, mul_zero, add_zero, Pi.single_apply]
    by_cases h : i = k <;> simp [h]
  refine ⟨hvv, hcu, fun k ↦ ?_⟩
  rw [cpxCoordC_J J₀ u hu (u k), hcu k]

private noncomputable def cpxRho {S : LieSubalgebra ℝ E8Compact} {n : ℕ}
    (J₀ : E8Compact) (u : Fin n → E8Compact) :
    S →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun x := Matrix.of fun i j ↦ cpxCoordC J₀ u ⁅x.1, u j⁆ i
  map_add' x y := by
    ext i j
    have hc : ((x + y : S) : E8Compact) = x.1 + y.1 := rfl
    simp only [Matrix.of_apply, Matrix.add_apply, hc, add_lie, cpxCoordC_add, Pi.add_apply]
  map_smul' r x := by
    ext i j
    have hc : ((r • x : S) : E8Compact) = r • x.1 := rfl
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, hc, smul_lie,
      cpxCoordC_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private lemma cpxRho_mulVec_coord {S : LieSubalgebra ℝ E8Compact} {n : ℕ}
    (J₀ : E8Compact) (u : Fin n → E8Compact)
    (hu : ∀ i : Fin n, u i ∈ cpxSubspace J₀)
    (huu : ∀ i j : Fin n, e8Inner (u i) (u j) = if i = j then 1 else 0)
    (huv : ∀ i j : Fin n, e8Inner (u i) ⁅J₀, u j⁆ = 0)
    (hspan : ∀ w : E8Compact, w ∈ cpxSubspace J₀ →
      w = ∑ k : Fin n, (e8Inner (u k) w • u k + e8Inner ⁅J₀, u k⁆ w • ⁅J₀, u k⁆))
    (hcomm : ∀ x : S, ⁅J₀, x.1⁆ = 0)
    (x : S) {w : E8Compact} (hw : w ∈ cpxSubspace J₀) :
    (cpxRho J₀ u x).mulVec (cpxCoordC J₀ u w) = cpxCoordC J₀ u ⁅x.1, w⁆ := by
  obtain ⟨_, hcu, hcv⟩ := cpxPair_orthonormal hu huu huv
  have hon_u : ∀ k : Fin n,
      (cpxRho J₀ u x).mulVec (cpxCoordC J₀ u (u k)) = cpxCoordC J₀ u ⁅x.1, u k⁆ := fun k ↦ by
    rw [hcu k, Matrix.mulVec_single_one]; rfl
  have hon_v : ∀ k : Fin n,
      (cpxRho J₀ u x).mulVec (cpxCoordC J₀ u ⁅J₀, u k⁆) =
        cpxCoordC J₀ u ⁅x.1, ⁅J₀, u k⁆⁆ := fun k ↦ by
    rw [hcv k, Matrix.mulVec_smul, ← hcu k, hon_u k, ← cpxCoordC_J J₀ u hu]
    congr 1
    rw [leibniz_lie J₀ x.1 (u k), hcomm x, zero_lie, zero_add]
  have hsum_c : ∀ s : Finset (Fin n),
      cpxCoordC J₀ u (∑ k ∈ s, (e8Inner (u k) w • u k + e8Inner ⁅J₀, u k⁆ w • ⁅J₀, u k⁆)) =
      ∑ k ∈ s, ((e8Inner (u k) w : ℂ) • cpxCoordC J₀ u (u k) +
        (e8Inner ⁅J₀, u k⁆ w : ℂ) • cpxCoordC J₀ u ⁅J₀, u k⁆) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => ext i; simp [cpxCoordC, e8Inner_zero_right_ex]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, cpxCoordC_add, cpxCoordC_add, cpxCoordC_smul, cpxCoordC_smul,
        Finset.sum_insert ha, ih]
  have hsum_lie : ∀ s : Finset (Fin n),
      cpxCoordC J₀ u ⁅x.1,
        ∑ k ∈ s, (e8Inner (u k) w • u k + e8Inner ⁅J₀, u k⁆ w • ⁅J₀, u k⁆)⁆ =
      ∑ k ∈ s, ((e8Inner (u k) w : ℂ) • cpxCoordC J₀ u ⁅x.1, u k⁆ +
        (e8Inner ⁅J₀, u k⁆ w : ℂ) • cpxCoordC J₀ u ⁅x.1, ⁅J₀, u k⁆⁆) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => ext i; simp [cpxCoordC, e8Inner_zero_right_ex]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, lie_add, lie_add, lie_smul, lie_smul,
        cpxCoordC_add, cpxCoordC_add, cpxCoordC_smul, cpxCoordC_smul,
        Finset.sum_insert ha, ih]
  conv_lhs => rw [hspan w hw]
  conv_rhs => rw [hspan w hw]
  rw [hsum_c Finset.univ, hsum_lie Finset.univ, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hon_u k, hon_v k]

private lemma cpxRho_skew {S : LieSubalgebra ℝ E8Compact} {n : ℕ}
    (J₀ : E8Compact) (u : Fin n → E8Compact)
    (hcomm : ∀ x : S, ⁅J₀, x.1⁆ = 0) (x : S) :
    (cpxRho J₀ u x)ᴴ = -cpxRho J₀ u x := by
  ext i j
  simp only [cpxRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.neg_apply, cpxCoordC]
  have hre : e8Inner (u j) ⁅x.1, u i⁆ = -e8Inner (u i) ⁅x.1, u j⁆ := by
    have hsk := e8Compact_ad_skew x.1 (u i) (u j)
    rw [e8Inner_symm ⁅x.1, u i⁆ (u j)] at hsk; linarith
  have him : e8Inner ⁅J₀, u j⁆ ⁅x.1, u i⁆ = e8Inner ⁅J₀, u i⁆ ⁅x.1, u j⁆ := by
    have h1 := e8Compact_ad_skew J₀ (u j) ⁅x.1, u i⁆
    have hc : ⁅J₀, ⁅x.1, u i⁆⁆ = ⁅x.1, ⁅J₀, u i⁆⁆ := by
      rw [leibniz_lie J₀ x.1 (u i), hcomm x, zero_lie, zero_add]
    rw [hc] at h1
    have h2 := e8Compact_ad_skew x.1 (u j) ⁅J₀, u i⁆
    linarith [e8Inner_symm ⁅J₀, u j⁆ ⁅x.1, u i⁆, e8Inner_symm ⁅x.1, u j⁆ ⁅J₀, u i⁆]
  rw [hre, him]
  apply Complex.ext <;> simp

private lemma cpxRho_lie {S : LieSubalgebra ℝ E8Compact} {n : ℕ}
    (J₀ : E8Compact) (u : Fin n → E8Compact)
    (hu : ∀ i : Fin n, u i ∈ cpxSubspace J₀)
    (huu : ∀ i j : Fin n, e8Inner (u i) (u j) = if i = j then 1 else 0)
    (huv : ∀ i j : Fin n, e8Inner (u i) ⁅J₀, u j⁆ = 0)
    (hspan : ∀ w : E8Compact, w ∈ cpxSubspace J₀ →
      w = ∑ k : Fin n, (e8Inner (u k) w • u k + e8Inner ⁅J₀, u k⁆ w • ⁅J₀, u k⁆))
    (hcomm : ∀ x : S, ⁅J₀, x.1⁆ = 0) (x y : S) :
    cpxRho J₀ u ⁅x, y⁆ = cpxRho J₀ u x * cpxRho J₀ u y - cpxRho J₀ u y * cpxRho J₀ u x := by
  obtain ⟨_, hcu, _⟩ := cpxPair_orthonormal hu huu huv
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  rw [← hcu k, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    cpxRho_mulVec_coord J₀ u hu huu huv hspan hcomm ⁅x, y⁆ (hu k),
    cpxRho_mulVec_coord J₀ u hu huu huv hspan hcomm y (hu k),
    cpxRho_mulVec_coord J₀ u hu huu huv hspan hcomm x (cpxSubspace_lie_mem (hcomm y) (hu k)),
    cpxRho_mulVec_coord J₀ u hu huu huv hspan hcomm x (hu k),
    cpxRho_mulVec_coord J₀ u hu huu huv hspan hcomm y (cpxSubspace_lie_mem (hcomm x) (hu k))]
  have hjac : ⁅(⁅x, y⁆ : S).1, u k⁆ = ⁅x.1, ⁅y.1, u k⁆⁆ - ⁅y.1, ⁅x.1, u k⁆⁆ := by
    change ⁅⁅x.1, y.1⁆, u k⁆ = _
    rw [leibniz_lie x.1 y.1 (u k)]; abel
  ext i
  simp only [cpxCoordC, hjac, e8Inner_sub_right_ex, Complex.ofReal_sub, Pi.sub_apply]
  ring

end ComplexPairRepBuilder
/-!
## Section 4 (`EX3`): `E_6^{sc} ≤ SU(27)` (`|Z| = 3`) & Its Three-to-One Map onto `E_6^{ad}`
-/

section E6Section

private noncomputable def e6J0 : E8Compact :=
  AdjointCompactSimpleGroup4D.e8BosElem 1 2 -
    (1 / 2 : ℝ) • AdjointCompactSimpleGroup4D.e8BosElem 3 4 +
    (1 / 2 : ℝ) • AdjointCompactSimpleGroup4D.e8BosElem 5 6

private lemma e6J0_eq_q :
    e6J0 = (1 / 2 : ℝ) • ((2 : ℝ) • AdjointCompactSimpleGroup4D.qE6_3 +
      AdjointCompactSimpleGroup4D.qE7_1) := by
  dsimp [e6J0, AdjointCompactSimpleGroup4D.qE6_3, AdjointCompactSimpleGroup4D.qE7_1]
  module

private lemma e6J0_comm (x : AdjointCompactSimpleGroup4D.e6Subalgebra) :
    ⁅e6J0, x.1⁆ = 0 := by
  rw [e6J0_eq_q, smul_lie, add_lie, smul_lie, x.2 _ (by simp), x.2 _ (by simp)]
  simp

private def t6OctInt : Matrix (Fin 8) (Fin 8) ℤ :=
  (2 : ℤ) • octPairIntEx 1 2 - octPairIntEx 3 4 + octPairIntEx 5 6

private def j6OctInt : Matrix (Fin 8) (Fin 8) ℤ :=
  octPairIntEx 1 2 + octPairIntEx 3 4 - octPairIntEx 5 6

/-- Literal table of `t6OctInt`, checked against the definition in `e6_oct_certs`. -/
private def t6OctLit : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 8, 0, 0, 0, 0;
    0, 0, -8, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -4, 0, 0;
    0, 0, 0, 0, 4, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, -4, 0]

private lemma e6_oct_certs :
    (∀ v : Fin 8, t6OctInt v 2 = if v.val = 3 then -8 else 0) ∧
    (∀ v : Fin 8, t6OctInt v 3 = if v.val = 2 then 8 else 0) ∧
    (∀ u v : Fin 8, (t6OctInt * t6OctInt) v u =
      if v = u then (if u.val < 2 then 0 else if u.val < 4 then -64 else -16) else 0) ∧
    (∀ v : Fin 8, j6OctInt v 2 = if v.val = 3 then 2 else 0) := by
  have ht : ∀ v : Fin 8, (fun u ↦ t6OctInt v u) = fun u ↦ t6OctLit v u := by
    decide +kernel
  rw [show t6OctInt = t6OctLit from Matrix.ext fun v u ↦ congrFun (ht v) u]
  decide +kernel

private lemma lie_e6J0_spin (u : Fin 8) (s : Fin 16) :
    ⁅e6J0, AdjointCompactSimpleGroup4D.e8SpinElem (u, s)⁆ =
      ⟨(0, fun r ↦ if r.2 = s then (1 / 8 : ℝ) * (t6OctInt r.1 u : ℝ) else 0)⟩ := by
  dsimp [e6J0]
  rw [add_lie, sub_lie, smul_lie, smul_lie,
    bracket_e8Bos_spin (by decide), bracket_e8Bos_spin (by decide),
    bracket_e8Bos_spin (by decide)]
  apply E8Compact.ext; apply Prod.ext; · simp
  · ext ⟨v, t⟩
    simp only [e8Compact_add_val, e8Compact_sub_val, e8Compact_smul_val, Prod.snd_add,
      Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [e8SpinorGen_lt7_lt7_ex (by decide) (by decide) v u t s,
        e8SpinorGen_lt7_lt7_ex (by decide) (by decide) v u t s,
        e8SpinorGen_lt7_lt7_ex (by decide) (by decide) v u t s]
    have e12 : octPairIntEx ⟨(1 : Fin 16).val, by decide⟩ ⟨(2 : Fin 16).val, by decide⟩ =
        octPairIntEx 1 2 := rfl
    have e34 : octPairIntEx ⟨(3 : Fin 16).val, by decide⟩ ⟨(4 : Fin 16).val, by decide⟩ =
        octPairIntEx 3 4 := rfl
    have e56 : octPairIntEx ⟨(5 : Fin 16).val, by decide⟩ ⟨(6 : Fin 16).val, by decide⟩ =
        octPairIntEx 5 6 := rfl
    rw [e12, e34, e56]
    by_cases hts : t = s
    · subst hts
      simp only [↓reduceIte, mul_one, t6OctInt, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul,
        Int.cast_ofNat]
      ring
    · simp [hts]

private lemma e8Compact_sum_val_ex {ι : Type*} (s : Finset ι) (f : ι → E8Compact) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (AddMonoidHom.mk' E8Compact.val e8Compact_add_val : E8Compact →+ E8Carrier) f s

private lemma lie_sq_e6J0_spin (u : Fin 8) (s : Fin 16) :
    ⁅e6J0, ⁅e6J0, AdjointCompactSimpleGroup4D.e8SpinElem (u, s)⁆⁆ =
      (if u.val < 2 then (0 : ℝ) else if u.val < 4 then -1 else -1 / 4) •
        AdjointCompactSimpleGroup4D.e8SpinElem (u, s) := by
  have h1 : (⟨(0, fun r : Fin 8 × Fin 16 ↦
      if r.2 = s then (1 / 8 : ℝ) * (t6OctInt r.1 u : ℝ) else 0)⟩ : E8Compact) =
      ∑ w : Fin 8, ((1 / 8 : ℝ) * (t6OctInt w u : ℝ)) •
        AdjointCompactSimpleGroup4D.e8SpinElem (w, s) := by
    apply E8Compact.ext
    rw [e8Compact_sum_val_ex]
    apply Prod.ext
    · rw [Prod.fst_sum]
      simp only [e8Compact_smul_val, Prod.smul_fst, AdjointCompactSimpleGroup4D.e8SpinElem,
        smul_zero, Finset.sum_const_zero]
    · ext ⟨v, t⟩
      rw [Prod.snd_sum, Finset.sum_apply]
      simp only [e8Compact_smul_val, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      by_cases hts : t = s
      · subst hts
        rw [Finset.sum_eq_single v]
        · simp [AdjointCompactSimpleGroup4D.e8SpinElem]
        · intro w _ hwv
          simp [AdjointCompactSimpleGroup4D.e8SpinElem, Ne.symm hwv]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hts, ↓reduceIte]
        refine (Finset.sum_eq_zero fun w _ ↦ ?_).symm
        simp [AdjointCompactSimpleGroup4D.e8SpinElem, hts]
  rw [lie_e6J0_spin, h1, lie_sum]
  simp_rw [lie_smul, lie_e6J0_spin]
  apply E8Compact.ext
  rw [e8Compact_sum_val_ex]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp only [e8Compact_smul_val, Prod.smul_fst, AdjointCompactSimpleGroup4D.e8SpinElem,
      smul_zero, Finset.sum_const_zero]
  · ext ⟨v, t⟩
    rw [Prod.snd_sum, Finset.sum_apply]
    simp only [e8Compact_smul_val, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have hprod := congrArg (Int.cast : ℤ → ℝ) (e6_oct_certs.2.2.1 u v)
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul] at hprod
    by_cases hts : t = s
    · subst hts
      have hlhs : (∑ w : Fin 8, (1 / 8 : ℝ) * (t6OctInt w u : ℝ) *
          ((1 / 8 : ℝ) * (t6OctInt v w : ℝ))) =
          (1 / 64 : ℝ) * ∑ w : Fin 8, (t6OctInt v w : ℝ) * (t6OctInt w u : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring
      simp only [↓reduceIte]
      rw [hlhs, hprod]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte, AdjointCompactSimpleGroup4D.e8SpinElem, Pi.single_eq_same]
        split_ifs <;> norm_num
      · simp [hvu, AdjointCompactSimpleGroup4D.e8SpinElem]
    · simp [hts, AdjointCompactSimpleGroup4D.e8SpinElem]

private noncomputable def e6U (k : Fin 27) : E8Compact :=
  if k.val = 0 then AdjointCompactSimpleGroup4D.e8BosElem 0 1
  else if k.val = 1 then
    (1 / Real.sqrt 2) • (AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
      AdjointCompactSimpleGroup4D.e8BosElem 4 5)
  else if h2 : k.val < 11 then
    AdjointCompactSimpleGroup4D.e8BosElem 1 ⟨k.val + 5, by omega⟩
  else
    AdjointCompactSimpleGroup4D.e8SpinElem (2, ⟨k.val - 11, by omega⟩)

private lemma e6V_eq (k : Fin 27) :
    ⁅e6J0, e6U k⁆ =
      if k.val = 0 then -AdjointCompactSimpleGroup4D.e8BosElem 0 2
      else if k.val = 1 then
        (1 / Real.sqrt 2) • (AdjointCompactSimpleGroup4D.e8BosElem 3 5 +
          AdjointCompactSimpleGroup4D.e8BosElem 4 6)
      else if h2 : k.val < 11 then
        -AdjointCompactSimpleGroup4D.e8BosElem 2 ⟨k.val + 5, by omega⟩
      else
        -AdjointCompactSimpleGroup4D.e8SpinElem (3, ⟨k.val - 11, by omega⟩) := by
  unfold e6U
  split_ifs with hk0 hk1 hk2
  · dsimp [e6J0]
    simp only [add_lie, sub_lie, smul_lie, bracket_e8Bos]
    norm_num [e8Bos_swap 2 0]
  · rw [lie_smul]; congr 1
    dsimp [e6J0]
    simp only [add_lie, sub_lie, smul_lie, lie_sub, bracket_e8Bos]
    norm_num [e8Bos_swap 4 6, e8Bos_swap 3 5]
    module
  · set p : Fin 16 := ⟨k.val + 5, by omega⟩
    have hp7 : 7 ≤ p.val := by change 7 ≤ k.val + 5; omega
    have hp1 : p ≠ 1 := by omega
    have hp2 : p ≠ 2 := by omega
    have hp3 : p ≠ 3 := by omega
    have hp4 : p ≠ 4 := by omega
    have hp5 : p ≠ 5 := by omega
    have hp6 : p ≠ 6 := by omega
    dsimp [e6J0]
    rw [add_lie, sub_lie, smul_lie, smul_lie,
      lie_e8Bos_disjoint (by decide) (by decide) hp4.symm hp3.symm,
      lie_e8Bos_disjoint (by decide) (by decide) hp6.symm hp5.symm,
      bracket_e8Bos]
    simp [hp1.symm, hp2.symm]
  · rw [lie_e6J0_spin]
    apply E8Compact.ext; apply Prod.ext; · simp [AdjointCompactSimpleGroup4D.e8SpinElem]
    · ext ⟨v, t⟩
      simp only [e8Compact_neg_val, Prod.snd_neg, Pi.neg_apply,
        AdjointCompactSimpleGroup4D.e8SpinElem, Pi.single_apply, Prod.mk.injEq]
      rw [e6_oct_certs.1 v]
      by_cases hts : t = ⟨k.val - 11, by omega⟩
      · by_cases hv3 : v = 3
        · subst hv3; norm_num [hts]
        · have hvn : v.val ≠ 3 := fun h ↦ hv3 (Fin.ext h)
          simp [hts, hvn, hv3]
      · simp [hts]

private lemma e6U_eq0 {k : Fin 27} (h : k.val = 0) :
    e6U k = AdjointCompactSimpleGroup4D.e8BosElem 0 1 := by
  unfold e6U; simp only [h, ↓reduceIte]

private lemma e6U_eq1 {k : Fin 27} (h : k.val = 1) :
    e6U k = (1 / Real.sqrt 2) • (AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
      AdjointCompactSimpleGroup4D.e8BosElem 4 5) := by
  unfold e6U; simp only [h, one_ne_zero, ↓reduceIte]

private lemma e6U_eq2 {k : Fin 27} (h0 : k.val ≠ 0) (h1 : k.val ≠ 1) (h2 : k.val < 11) :
    e6U k = AdjointCompactSimpleGroup4D.e8BosElem 1 ⟨k.val + 5, by omega⟩ := by
  unfold e6U; simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]

private lemma e6U_eq3 {k : Fin 27} (h0 : k.val ≠ 0) (h1 : k.val ≠ 1) (h2 : ¬ k.val < 11) :
    e6U k = AdjointCompactSimpleGroup4D.e8SpinElem (2, ⟨k.val - 11, by omega⟩) := by
  unfold e6U; simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]

private lemma e6V_eq0 {k : Fin 27} (h : k.val = 0) :
    ⁅e6J0, e6U k⁆ = -AdjointCompactSimpleGroup4D.e8BosElem 0 2 := by
  rw [e6V_eq k]; simp only [h, ↓reduceIte]

private lemma e6V_eq1 {k : Fin 27} (h : k.val = 1) :
    ⁅e6J0, e6U k⁆ = (1 / Real.sqrt 2) • (AdjointCompactSimpleGroup4D.e8BosElem 3 5 +
      AdjointCompactSimpleGroup4D.e8BosElem 4 6) := by
  rw [e6V_eq k]; simp only [h, one_ne_zero, ↓reduceIte]

private lemma e6V_eq2 {k : Fin 27} (h0 : k.val ≠ 0) (h1 : k.val ≠ 1) (h2 : k.val < 11) :
    ⁅e6J0, e6U k⁆ = -AdjointCompactSimpleGroup4D.e8BosElem 2 ⟨k.val + 5, by omega⟩ := by
  rw [e6V_eq k]; simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]

private lemma e6V_eq3 {k : Fin 27} (h0 : k.val ≠ 0) (h1 : k.val ≠ 1) (h2 : ¬ k.val < 11) :
    ⁅e6J0, e6U k⁆ = -AdjointCompactSimpleGroup4D.e8SpinElem (3, ⟨k.val - 11, by omega⟩) := by
  rw [e6V_eq k]; simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]

private lemma e6U_mem_subspace (k : Fin 27) : e6U k ∈ cpxSubspace e6J0 := by
  change ⁅e6J0, ⁅e6J0, e6U k⁆⁆ = -e6U k
  by_cases hk11 : k.val < 11
  · rw [e6V_eq k]; unfold e6U
    split_ifs with hk0 hk1
    · dsimp [e6J0]
      simp only [lie_neg, add_lie, sub_lie, smul_lie, bracket_e8Bos]
      norm_num [e8Bos_swap 1 0]
    · rw [lie_smul, ← smul_neg]; congr 1
      dsimp [e6J0]
      simp only [add_lie, sub_lie, smul_lie, lie_add, bracket_e8Bos]
      norm_num [e8Bos_swap 4 5, e8Bos_swap 3 6]
      module
    · set p : Fin 16 := ⟨k.val + 5, by omega⟩
      have hp7 : 7 ≤ p.val := by change 7 ≤ k.val + 5; omega
      have hp1 : p ≠ 1 := by omega
      have hp2 : p ≠ 2 := by omega
      have hp3 : p ≠ 3 := by omega
      have hp4 : p ≠ 4 := by omega
      have hp5 : p ≠ 5 := by omega
      have hp6 : p ≠ 6 := by omega
      dsimp [e6J0]
      rw [lie_neg, add_lie, sub_lie, smul_lie, smul_lie,
        lie_e8Bos_disjoint (by decide) (by decide) hp4.symm hp3.symm,
        lie_e8Bos_disjoint (by decide) (by decide) hp6.symm hp5.symm,
        bracket_e8Bos]
      simp [hp1.symm, hp2.symm]
  · have hn0 : k.val ≠ 0 := by omega
    have hn1 : k.val ≠ 1 := by omega
    have hu_eq : e6U k = AdjointCompactSimpleGroup4D.e8SpinElem (2, ⟨k.val - 11, by omega⟩) := by
      unfold e6U; simp [hn0, hn1, hk11]
    rw [hu_eq, lie_sq_e6J0_spin]; simp

private lemma e8Inner_bos_bos_lt_ex (a b : Fin 16) (hab : a < b) (c d : Fin 16) :
    e8Inner (AdjointCompactSimpleGroup4D.e8BosElem a b)
      (AdjointCompactSimpleGroup4D.e8BosElem c d) =
      (if a = c ∧ b = d then 1 else 0) - (if a = d ∧ b = c then 1 else 0) := by
  rw [e8Inner_bos_left hab]; simp only [AdjointCompactSimpleGroup4D.e8BosElem, so16Elem_apply]

private lemma e8Inner_bos_spin_ex (a b : Fin 16) (k : Fin 8 × Fin 16) :
    e8Inner (AdjointCompactSimpleGroup4D.e8BosElem a b)
      (AdjointCompactSimpleGroup4D.e8SpinElem k) = 0 := by
  rw [e8Inner_symm, e8Inner_spin_left]; simp [AdjointCompactSimpleGroup4D.e8BosElem]

private lemma e8Inner_spin_bos_ex (k : Fin 8 × Fin 16) (a b : Fin 16) :
    e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem k)
      (AdjointCompactSimpleGroup4D.e8BosElem a b) = 0 := by
  rw [e8Inner_spin_left]; simp [AdjointCompactSimpleGroup4D.e8BosElem]

private lemma e8Inner_spin_spin_ex (k k' : Fin 8 × Fin 16) :
    e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem k)
      (AdjointCompactSimpleGroup4D.e8SpinElem k') = if k = k' then 1 else 0 := by
  rw [e8Inner_spin_left]; simp only [AdjointCompactSimpleGroup4D.e8SpinElem, Pi.single_apply]

private lemma fin16_ge7_ex {p : Fin 16} (hp : 7 ≤ p.val) :
    p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 2 ∧ (1 : Fin 16) < p ∧ (2 : Fin 16) < p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma e6U_orthonormal (i j : Fin 27) :
    e8Inner (e6U i) (e6U j) = if i = j then 1 else 0 := by
  have hs2 : (1 / Real.sqrt 2) * ((1 / Real.sqrt 2) * 2) = 1 := by
    have hp : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [hp.ne']; linarith
  have h1_norm : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
      AdjointCompactSimpleGroup4D.e8BosElem 4 5)
      (AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
        AdjointCompactSimpleGroup4D.e8BosElem 4 5) = 2 := by
    rw [e8Inner_sub_left_ex, e8Inner_bos_left (by decide), e8Inner_bos_left (by decide)]
    simp [AdjointCompactSimpleGroup4D.e8BosElem]; norm_num
  have hcase : ∀ k : Fin 27, k.val = 0 ∨ k.val = 1 ∨ (k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val < 11) ∨
      (k.val ≠ 0 ∧ k.val ≠ 1 ∧ ¬ k.val < 11) := fun k ↦ by omega
  rcases hcase i with hi | hi | ⟨hi0, hi1, hi2⟩ | ⟨hi0, hi1, hi2⟩ <;>
    rcases hcase j with hj | hj | ⟨hj0, hj1, hj2⟩ | ⟨hj0, hj1, hj2⟩
  · have hij : i = j := Fin.ext (hi.trans hj.symm)
    rw [e6U_eq0 hi, e6U_eq0 hj, e8Inner_bos_bos_lt_ex 0 1 (by decide)]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e6U_eq0 hi, e6U_eq1 hj, e8Inner_smul_right_ex, e8Inner_sub_right_ex,
      e8Inner_bos_bos_lt_ex 0 1 (by decide), e8Inner_bos_bos_lt_ex 0 1 (by decide)]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    obtain ⟨hq0, -⟩ := fin16_ge7_ex (p := ⟨j.val + 5, by omega⟩)
      (by change 7 ≤ j.val + 5; omega)
    rw [e6U_eq0 hi, e6U_eq2 hj0 hj1 hj2, e8Inner_bos_bos_lt_ex 0 1 (by decide)]
    simp [hij, hq0.symm]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e6U_eq0 hi, e6U_eq3 hj0 hj1 hj2, e8Inner_bos_spin_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e6U_eq1 hi, e6U_eq0 hj, e8Inner_smul_left_ex, e8Inner_sub_left_ex,
      e8Inner_bos_bos_lt_ex 3 6 (by decide), e8Inner_bos_bos_lt_ex 4 5 (by decide)]
    simp [hij]
  · have hij : i = j := Fin.ext (hi.trans hj.symm)
    rw [e6U_eq1 hi, e6U_eq1 hj, e8Inner_smul_left_ex, e8Inner_smul_right_ex, h1_norm, hs2,
      ite_eq_left hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e6U_eq1 hi, e6U_eq2 hj0 hj1 hj2, e8Inner_smul_left_ex, e8Inner_sub_left_ex,
      e8Inner_bos_bos_lt_ex 3 6 (by decide), e8Inner_bos_bos_lt_ex 4 5 (by decide)]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e6U_eq1 hi, e6U_eq3 hj0 hj1 hj2, e8Inner_smul_left_ex, e8Inner_sub_left_ex,
      e8Inner_bos_spin_ex, e8Inner_bos_spin_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    obtain ⟨hq0, -, -, hq1, -⟩ := fin16_ge7_ex (p := ⟨i.val + 5, by omega⟩)
      (by change 7 ≤ i.val + 5; omega)
    rw [e6U_eq2 hi0 hi1 hi2, e6U_eq0 hj, e8Inner_bos_bos_lt_ex _ _ hq1]
    simp [hij, hq0]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    obtain ⟨-, -, -, hq1, -⟩ := fin16_ge7_ex (p := ⟨i.val + 5, by omega⟩)
      (by change 7 ≤ i.val + 5; omega)
    rw [e6U_eq2 hi0 hi1 hi2, e6U_eq1 hj, e8Inner_smul_right_ex, e8Inner_sub_right_ex,
      e8Inner_bos_bos_lt_ex _ _ hq1, e8Inner_bos_bos_lt_ex _ _ hq1]
    simp [hij]
  · obtain ⟨-, -, -, hq1, -⟩ := fin16_ge7_ex (p := ⟨i.val + 5, by omega⟩)
      (by change 7 ≤ i.val + 5; omega)
    obtain ⟨-, hr1, -⟩ := fin16_ge7_ex (p := ⟨j.val + 5, by omega⟩)
      (by change 7 ≤ j.val + 5; omega)
    rw [e6U_eq2 hi0 hi1 hi2, e6U_eq2 hj0 hj1 hj2, e8Inner_bos_bos_lt_ex _ _ hq1]
    by_cases hij : i = j
    · subst hij; simp [hr1.symm]
    · have hne : (⟨i.val + 5, by omega⟩ : Fin 16) ≠ ⟨j.val + 5, by omega⟩ := fun e ↦ by
        rw [Fin.ext_iff] at e; change i.val + 5 = j.val + 5 at e; exact hij (Fin.ext (by omega))
      simp [hij, hne, hr1.symm]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e6U_eq2 hi0 hi1 hi2, e6U_eq3 hj0 hj1 hj2, e8Inner_bos_spin_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e6U_eq3 hi0 hi1 hi2, e6U_eq0 hj, e8Inner_spin_bos_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e6U_eq3 hi0 hi1 hi2, e6U_eq1 hj, e8Inner_smul_right_ex, e8Inner_sub_right_ex,
      e8Inner_spin_bos_ex, e8Inner_spin_bos_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e6U_eq3 hi0 hi1 hi2, e6U_eq2 hj0 hj1 hj2, e8Inner_spin_bos_ex]
    simp [hij]
  · rw [e6U_eq3 hi0 hi1 hi2, e6U_eq3 hj0 hj1 hj2, e8Inner_spin_spin_ex]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ((2 : Fin 8), (⟨i.val - 11, by omega⟩ : Fin 16)) ≠
          (2, ⟨j.val - 11, by omega⟩) := fun h ↦ by
        have h2 := congrArg (fun q : Fin 8 × Fin 16 ↦ q.2.val) h
        change i.val - 11 = j.val - 11 at h2
        exact hij (Fin.ext (by omega))
      rw [ite_eq_right hne, ite_eq_right hij]

private lemma e6UV_orth (i j : Fin 27) : e8Inner (e6U i) ⁅e6J0, e6U j⁆ = 0 := by
  have hcase : ∀ k : Fin 27, k.val = 0 ∨ k.val = 1 ∨ (k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val < 11) ∨
      (k.val ≠ 0 ∧ k.val ≠ 1 ∧ ¬ k.val < 11) := fun k ↦ by omega
  rcases hcase i with hi | hi | ⟨hi0, hi1, hi2⟩ | ⟨hi0, hi1, hi2⟩ <;>
    rcases hcase j with hj | hj | ⟨hj0, hj1, hj2⟩ | ⟨hj0, hj1, hj2⟩
  · rw [e6U_eq0 hi, e6V_eq0 hj, e8Inner_neg_right_ex, e8Inner_bos_bos_lt_ex 0 1 (by decide)]
    simp
  · rw [e6U_eq0 hi, e6V_eq1 hj, e8Inner_smul_right_ex, e8Inner_add_right_ex,
      e8Inner_bos_bos_lt_ex 0 1 (by decide), e8Inner_bos_bos_lt_ex 0 1 (by decide)]
    simp
  · rw [e6U_eq0 hi, e6V_eq2 hj0 hj1 hj2, e8Inner_neg_right_ex,
      e8Inner_bos_bos_lt_ex 0 1 (by decide)]
    simp
  · rw [e6U_eq0 hi, e6V_eq3 hj0 hj1 hj2, e8Inner_neg_right_ex, e8Inner_bos_spin_ex, neg_zero]
  · rw [e6U_eq1 hi, e6V_eq0 hj, e8Inner_smul_left_ex, e8Inner_neg_right_ex,
      e8Inner_sub_left_ex, e8Inner_bos_bos_lt_ex 3 6 (by decide),
      e8Inner_bos_bos_lt_ex 4 5 (by decide)]
    simp
  · rw [e6U_eq1 hi, e6V_eq1 hj, e8Inner_smul_left_ex, e8Inner_smul_right_ex,
      e8Inner_sub_left_ex, e8Inner_add_right_ex, e8Inner_add_right_ex,
      e8Inner_bos_bos_lt_ex 3 6 (by decide), e8Inner_bos_bos_lt_ex 3 6 (by decide),
      e8Inner_bos_bos_lt_ex 4 5 (by decide), e8Inner_bos_bos_lt_ex 4 5 (by decide)]
    simp
  · rw [e6U_eq1 hi, e6V_eq2 hj0 hj1 hj2, e8Inner_smul_left_ex, e8Inner_neg_right_ex,
      e8Inner_sub_left_ex, e8Inner_bos_bos_lt_ex 3 6 (by decide),
      e8Inner_bos_bos_lt_ex 4 5 (by decide)]
    simp
  · rw [e6U_eq1 hi, e6V_eq3 hj0 hj1 hj2, e8Inner_smul_left_ex, e8Inner_neg_right_ex,
      e8Inner_sub_left_ex, e8Inner_bos_spin_ex, e8Inner_bos_spin_ex]
    simp
  · obtain ⟨-, -, -, hq1, -⟩ := fin16_ge7_ex (p := ⟨i.val + 5, by omega⟩)
      (by change 7 ≤ i.val + 5; omega)
    rw [e6U_eq2 hi0 hi1 hi2, e6V_eq0 hj, e8Inner_neg_right_ex, e8Inner_bos_bos_lt_ex _ _ hq1]
    simp
  · obtain ⟨-, -, -, hq1, -⟩ := fin16_ge7_ex (p := ⟨i.val + 5, by omega⟩)
      (by change 7 ≤ i.val + 5; omega)
    rw [e6U_eq2 hi0 hi1 hi2, e6V_eq1 hj, e8Inner_smul_right_ex, e8Inner_add_right_ex,
      e8Inner_bos_bos_lt_ex _ _ hq1, e8Inner_bos_bos_lt_ex _ _ hq1]
    simp
  · obtain ⟨-, -, -, hq1, -⟩ := fin16_ge7_ex (p := ⟨i.val + 5, by omega⟩)
      (by change 7 ≤ i.val + 5; omega)
    obtain ⟨-, hr1, -⟩ := fin16_ge7_ex (p := ⟨j.val + 5, by omega⟩)
      (by change 7 ≤ j.val + 5; omega)
    rw [e6U_eq2 hi0 hi1 hi2, e6V_eq2 hj0 hj1 hj2, e8Inner_neg_right_ex,
      e8Inner_bos_bos_lt_ex _ _ hq1]
    simp [hr1.symm]
  · rw [e6U_eq2 hi0 hi1 hi2, e6V_eq3 hj0 hj1 hj2, e8Inner_neg_right_ex, e8Inner_bos_spin_ex,
      neg_zero]
  · rw [e6U_eq3 hi0 hi1 hi2, e6V_eq0 hj, e8Inner_neg_right_ex, e8Inner_spin_bos_ex, neg_zero]
  · rw [e6U_eq3 hi0 hi1 hi2, e6V_eq1 hj, e8Inner_smul_right_ex, e8Inner_add_right_ex,
      e8Inner_spin_bos_ex, e8Inner_spin_bos_ex]
    simp
  · rw [e6U_eq3 hi0 hi1 hi2, e6V_eq2 hj0 hj1 hj2, e8Inner_neg_right_ex, e8Inner_spin_bos_ex,
      neg_zero]
  · rw [e6U_eq3 hi0 hi1 hi2, e6V_eq3 hj0 hj1 hj2, e8Inner_neg_right_ex, e8Inner_spin_spin_ex]
    simp
private lemma e6_bos_eig_outside {a b : Fin 16} (_hab : a < b)
    (hcase : (a = 0 ∧ 7 ≤ b.val) ∨ (7 ≤ a.val ∧ 7 ≤ b.val)) :
    ⁅e6J0, ⁅e6J0, AdjointCompactSimpleGroup4D.e8BosElem a b⁆⁆ =
      (0 : ℝ) • AdjointCompactSimpleGroup4D.e8BosElem a b := by
  have hz : ⁅e6J0, AdjointCompactSimpleGroup4D.e8BosElem a b⁆ = 0 := by
    dsimp [e6J0]
    have hd : ∀ c d : Fin 16, 1 ≤ c.val → c.val ≤ 6 → 1 ≤ d.val → d.val ≤ 6 →
        ⁅AdjointCompactSimpleGroup4D.e8BosElem c d,
          AdjointCompactSimpleGroup4D.e8BosElem a b⁆ = 0 := fun c d hc1 hc2 hd1 hd2 ↦
      lie_e8Bos_disjoint (by rcases hcase with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega)
        (by rcases hcase with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega)
        (by rcases hcase with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega)
        (by rcases hcase with ⟨rfl, _⟩ | ⟨_, _⟩ <;> omega)
    rw [add_lie, sub_lie, smul_lie, smul_lie,
      hd 1 2 (by decide) (by decide) (by decide) (by decide),
      hd 3 4 (by decide) (by decide) (by decide) (by decide),
      hd 5 6 (by decide) (by decide) (by decide) (by decide)]
    simp
  rw [hz, lie_zero, zero_smul]

private lemma e6_bos_eig_quarter {a b : Fin 16}
    (ha : 3 ≤ a.val ∧ a.val ≤ 6) (hb : b = 0 ∨ 7 ≤ b.val) :
    ⁅e6J0, ⁅e6J0, AdjointCompactSimpleGroup4D.e8BosElem a b⁆⁆ =
      (-1 / 4 : ℝ) • AdjointCompactSimpleGroup4D.e8BosElem a b := by
  have hb1 : b ≠ 1 ∧ b ≠ 2 ∧ b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 6 := by
    rcases hb with rfl | hb7 <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have ha_cases : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
    have : a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 := by omega
    rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
  rcases ha_cases with rfl | rfl | rfl | rfl <;>
    (dsimp [e6J0]
     simp only [add_lie, sub_lie, smul_lie, bracket_e8Bos,
       hb1.1.symm, hb1.2.1.symm, hb1.2.2.1.symm, hb1.2.2.2.1.symm,
       hb1.2.2.2.2.1.symm, hb1.2.2.2.2.2.symm, ↓reduceIte]
     norm_num [e8Bos_swap 4 b, e8Bos_swap 3 b, e8Bos_swap 6 b, e8Bos_swap 5 b]
     simp only [bracket_e8Bos,
       hb1.1.symm, hb1.2.1.symm, hb1.2.2.1.symm, hb1.2.2.2.1.symm,
       hb1.2.2.2.2.1.symm, hb1.2.2.2.2.2.symm, ↓reduceIte]
     norm_num [e8Bos_swap 4 b, e8Bos_swap 3 b, e8Bos_swap 6 b, e8Bos_swap 5 b]
     module)

private lemma e6_span (w : E8Compact) (hw : w ∈ cpxSubspace e6J0) :
    w = ∑ k : Fin 27, (e8Inner (e6U k) w • e6U k + e8Inner ⁅e6J0, e6U k⁆ w • ⁅e6J0, e6U k⁆) := by
  obtain ⟨hvv, _, _⟩ := cpxPair_orthonormal e6U_mem_subspace e6U_orthonormal e6UV_orth
  let s_w := ∑ k : Fin 27,
    (e8Inner (e6U k) w • e6U k + e8Inner ⁅e6J0, e6U k⁆ w • ⁅e6J0, e6U k⁆)
  have hs_mem : s_w ∈ cpxSubspace e6J0 :=
    (cpxSubspace e6J0).sum_mem fun k _ ↦
      (cpxSubspace e6J0).add_mem
        ((cpxSubspace e6J0).smul_mem _ (e6U_mem_subspace k))
        ((cpxSubspace e6J0).smul_mem _ (cpxSubspace_J_mem (e6U_mem_subspace k)))
  let r := w - s_w
  have hr_mem : r ∈ cpxSubspace e6J0 := (cpxSubspace e6J0).sub_mem hw hs_mem
  have hr_orth : ∀ i : Fin 27, e8Inner (e6U i) r = 0 ∧ e8Inner ⁅e6J0, e6U i⁆ r = 0 := fun i ↦ by
    have hsum : ∀ x : E8Compact, e8Inner x s_w =
        ∑ k : Fin 27, (e8Inner (e6U k) w * e8Inner x (e6U k) +
          e8Inner ⁅e6J0, e6U k⁆ w * e8Inner x ⁅e6J0, e6U k⁆) := fun x ↦ by
      change e8InnerBilin x s_w = _
      dsimp [s_w]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; rfl
    have hvu : ∀ a b : Fin 27, e8Inner ⁅e6J0, e6U a⁆ (e6U b) = 0 := fun a b ↦ by
      rw [e8Inner_symm]; exact e6UV_orth b a
    refine ⟨?_, ?_⟩
    · dsimp [r]; rw [e8Inner_sub_right_ex, hsum (e6U i)]
      simp [e6U_orthonormal, e6UV_orth]
    · dsimp [r]; rw [e8Inner_sub_right_ex, hsum ⁅e6J0, e6U i⁆]
      simp [hvv, hvu]
  have hr_spin : r.val.2 = 0 := by
    ext ⟨u, s⟩
    rw [← e8Inner_spin_left (u, s) r]
    by_cases hu2 : u.val = 2
    · have hu_eq : u = 2 := Fin.ext hu2
      subst hu_eq
      have hs' : (⟨(⟨s.val + 11, by omega⟩ : Fin 27).val - 11, by omega⟩ : Fin 16) = s :=
        Fin.ext (by change s.val + 11 - 11 = s.val; omega)
      have heq : AdjointCompactSimpleGroup4D.e8SpinElem (2, s) = e6U ⟨s.val + 11, by omega⟩ := by
        rw [e6U_eq3 (by change s.val + 11 ≠ 0; omega) (by change s.val + 11 ≠ 1; omega)
          (by change ¬ s.val + 11 < 11; omega), hs']
      rw [heq]; exact (hr_orth _).1
    · by_cases hu3 : u.val = 3
      · have hu_eq : u = 3 := Fin.ext hu3
        subst hu_eq
        have hs' : (⟨(⟨s.val + 11, by omega⟩ : Fin 27).val - 11, by omega⟩ : Fin 16) = s :=
          Fin.ext (by change s.val + 11 - 11 = s.val; omega)
        have heq : AdjointCompactSimpleGroup4D.e8SpinElem (3, s) =
            -⁅e6J0, e6U ⟨s.val + 11, by omega⟩⁆ := by
          rw [e6V_eq3 (by change s.val + 11 ≠ 0; omega) (by change s.val + 11 ≠ 1; omega)
            (by change ¬ s.val + 11 < 11; omega), neg_neg, hs']
        rw [heq, e8Inner_neg_left_ex, (hr_orth _).2, neg_zero]; rfl
      · have hne_c : (if u.val < 2 then (0 : ℝ) else if u.val < 4 then -1 else -1 / 4) ≠ -1 := by
          split_ifs with h1 h2
          · norm_num
          · exfalso; omega
          · norm_num
        exact cpxSubspace_orth_of_ad2 hne_c (lie_sq_e6J0_spin u s) hr_mem
  have hr_16 : ∀ a b : Fin 16, 1 ≤ a.val → a.val ≤ 6 → 1 ≤ b.val → b.val ≤ 6 → a < b →
      e8Inner (AdjointCompactSimpleGroup4D.e8BosElem a b) r = 0 := by
    have heig : ∀ (z : E8Compact) (c : ℝ), c ≠ -1 → ⁅e6J0, ⁅e6J0, z⁆⁆ = c • z →
        e8Inner z r = 0 := fun z c hc hz ↦ cpxSubspace_orth_of_ad2 hc hz hr_mem
    have mk_eig : ∀ z : E8Compact, (⁅e6J0, ⁅e6J0, z⁆⁆ = (0 : ℝ) • z → e8Inner z r = 0) ∧
        (⁅e6J0, ⁅e6J0, z⁆⁆ = (-1 / 4 : ℝ) • z → e8Inner z r = 0) ∧
        (⁅e6J0, ⁅e6J0, z⁆⁆ = (-9 / 4 : ℝ) • z → e8Inner z r = 0) := fun z ↦
      ⟨heig z 0 (by norm_num), heig z (-1 / 4) (by norm_num), heig z (-9 / 4) (by norm_num)⟩
    have z12 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 2) r = 0 :=
      (mk_eig _).1 (by simp [e6J0, bracket_e8Bos])
    have z34 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 4) r = 0 :=
      (mk_eig _).1 (by simp [e6J0, bracket_e8Bos])
    have z56 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 5 6) r = 0 :=
      (mk_eig _).1 (by simp [e6J0, bracket_e8Bos])
    have p_13_24 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 3 +
        AdjointCompactSimpleGroup4D.e8BosElem 2 4) r = 0 :=
      (mk_eig _).2.2 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_add, bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 4 3]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 4 3, e8Bos_swap 3 1, e8Bos_swap 4 2,
          e8Bos_swap 3 2, e8Bos_swap 4 1]; module)
    have m_13_24 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 3 -
        AdjointCompactSimpleGroup4D.e8BosElem 2 4) r = 0 :=
      (mk_eig _).2.1 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_sub, bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 4 3]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 4 3, e8Bos_swap 3 1, e8Bos_swap 4 2,
          e8Bos_swap 3 2, e8Bos_swap 4 1]; module)
    have p_14_23 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 4 +
        AdjointCompactSimpleGroup4D.e8BosElem 2 3) r = 0 :=
      (mk_eig _).2.1 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_add, bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 4 3]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 4 3, e8Bos_swap 3 1, e8Bos_swap 4 2,
          e8Bos_swap 3 2, e8Bos_swap 4 1]; module)
    have m_14_23 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 4 -
        AdjointCompactSimpleGroup4D.e8BosElem 2 3) r = 0 :=
      (mk_eig _).2.2 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_sub, bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 4 3]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 4 3, e8Bos_swap 3 1, e8Bos_swap 4 2,
          e8Bos_swap 3 2, e8Bos_swap 4 1]; module)
    have p_15_26 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 5 +
        AdjointCompactSimpleGroup4D.e8BosElem 2 6) r = 0 :=
      (mk_eig _).2.1 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_add, bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 6 5]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 6 5, e8Bos_swap 5 1, e8Bos_swap 6 2,
          e8Bos_swap 5 2, e8Bos_swap 6 1]; module)
    have m_15_26 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 5 -
        AdjointCompactSimpleGroup4D.e8BosElem 2 6) r = 0 :=
      (mk_eig _).2.2 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_sub, bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 6 5]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 6 5, e8Bos_swap 5 1, e8Bos_swap 6 2,
          e8Bos_swap 5 2, e8Bos_swap 6 1]; module)
    have p_16_25 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 6 +
        AdjointCompactSimpleGroup4D.e8BosElem 2 5) r = 0 :=
      (mk_eig _).2.2 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_add, bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 6 5]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 6 5, e8Bos_swap 5 1, e8Bos_swap 6 2,
          e8Bos_swap 5 2, e8Bos_swap 6 1]; module)
    have m_16_25 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 6 -
        AdjointCompactSimpleGroup4D.e8BosElem 2 5) r = 0 :=
      (mk_eig _).2.1 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_sub, bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 6 5]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 2 1, e8Bos_swap 6 5, e8Bos_swap 5 1, e8Bos_swap 6 2,
          e8Bos_swap 5 2, e8Bos_swap 6 1]; module)
    have p_36_45 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 6 +
        AdjointCompactSimpleGroup4D.e8BosElem 4 5) r = 0 :=
      (mk_eig _).1 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_add, bracket_e8Bos]
        norm_num [e8Bos_swap 4 6, e8Bos_swap 3 5]; abel_nf)
    have m_35_46 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 5 -
        AdjointCompactSimpleGroup4D.e8BosElem 4 6) r = 0 :=
      (mk_eig _).1 (by
        dsimp [e6J0]
        simp only [add_lie, sub_lie, smul_lie, lie_sub, bracket_e8Bos]
        norm_num [e8Bos_swap 4 5, e8Bos_swap 3 6]; abel_nf)
    have m_36_45 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
        AdjointCompactSimpleGroup4D.e8BosElem 4 5) r = 0 := by
      have h := (hr_orth 1).1
      have hu1 : e6U 1 = (1 / Real.sqrt 2) • (AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
          AdjointCompactSimpleGroup4D.e8BosElem 4 5) := by unfold e6U; simp
      rw [hu1, e8Inner_smul_left_ex] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
    have p_35_46 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 5 +
        AdjointCompactSimpleGroup4D.e8BosElem 4 6) r = 0 := by
      have h := (hr_orth 1).2
      rw [e6V_eq 1] at h; dsimp at h
      rw [e8Inner_smul_left_ex] at h
      exact (mul_eq_zero.mp h).resolve_left (by positivity)
    rw [e8Inner_add_left_ex] at p_13_24 p_14_23 p_15_26 p_16_25 p_36_45 p_35_46
    rw [e8Inner_sub_left_ex] at m_13_24 m_14_23 m_15_26 m_16_25 m_36_45 m_35_46
    intro a b ha1 ha6 hb1 hb6 hab
    have hac : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
      have : a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 := by omega
      rcases this with h | h | h | h | h | h <;> simp [Fin.ext_iff, h]
    have hbc : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by
      have : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 := by omega
      rcases this with h | h | h | h | h | h <;> simp [Fin.ext_iff, h]
    rcases hac with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hbc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | linarith
  have hr_bos : r.val.1 = 0 := by
    apply Subtype.ext; ext a b
    have hlt_zero : ∀ i j : Fin 16, i < j → r.val.1.1 i j = 0 := fun i j hij ↦ by
      rw [← e8Inner_bos_left hij r]
      by_cases hi0 : i = 0
      · subst hi0
        by_cases hj1 : j = 1
        · subst hj1; exact (hr_orth 0).1
        · by_cases hj2 : j = 2
          · subst hj2
            have h := (hr_orth 0).2
            rw [e6V_eq 0] at h; dsimp at h
            rw [e8Inner_neg_left_ex] at h; linarith
          · by_cases hj6 : j.val ≤ 6
            · rw [e8Bos_swap j 0, e8Inner_neg_left_ex, neg_eq_zero]
              exact cpxSubspace_orth_of_ad2 (by norm_num)
                (e6_bos_eig_quarter ⟨by omega, hj6⟩ (Or.inl rfl)) hr_mem
            · exact cpxSubspace_orth_of_ad2 (by norm_num)
                (e6_bos_eig_outside hij (Or.inl ⟨rfl, by omega⟩)) hr_mem
      · by_cases hi6 : i.val ≤ 6
        · by_cases hj6 : j.val ≤ 6
          · exact hr_16 i j (by omega) hi6 (by omega) hj6 hij
          · by_cases hi2 : i.val ≤ 2
            · by_cases hi1 : i = 1
              · subst hi1
                have heq : AdjointCompactSimpleGroup4D.e8BosElem 1 j =
                    e6U ⟨j.val - 5, by omega⟩ := by
                  unfold e6U
                  have n0 : j.val - 5 ≠ 0 := by omega
                  have n1 : j.val - 5 ≠ 1 := by omega
                  have n2 : j.val - 5 < 11 := by omega
                  have hj_eq : (⟨j.val - 5 + 5, by omega⟩ : Fin 16) = j := Fin.ext (by dsimp; omega)
                  simp [n0, n1, n2, hj_eq]
                rw [heq]; exact (hr_orth _).1
              · have hi_eq : i = 2 := Fin.ext (by omega)
                subst hi_eq
                have heq : AdjointCompactSimpleGroup4D.e8BosElem 2 j =
                    -⁅e6J0, e6U ⟨j.val - 5, by omega⟩⁆ := by
                  rw [e6V_eq]
                  have n0 : j.val - 5 ≠ 0 := by omega
                  have n1 : j.val - 5 ≠ 1 := by omega
                  have n2 : j.val - 5 < 11 := by omega
                  have hj_eq : (⟨j.val - 5 + 5, by omega⟩ : Fin 16) = j := Fin.ext (by dsimp; omega)
                  simp [n0, n1, n2, hj_eq]
                rw [heq, e8Inner_neg_left_ex, (hr_orth _).2, neg_zero]
            · exact cpxSubspace_orth_of_ad2 (by norm_num)
                (e6_bos_eig_quarter ⟨by omega, hi6⟩ (Or.inr (by omega))) hr_mem
        · exact cpxSubspace_orth_of_ad2 (by norm_num)
            (e6_bos_eig_outside hij (Or.inr ⟨by omega, by omega⟩)) hr_mem
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt_zero a b hab
    · exact so16_diag_ex r.val.1 a
    · rw [so16_skew_ex r.val.1 b a, hlt_zero b a hba, neg_zero]; rfl
  have hr0 : r = 0 := E8Compact.ext (Prod.ext hr_bos hr_spin)
  exact sub_eq_zero.mp hr0
private lemma exp_smul_diagonal_ex {m : ℕ} (f : Fin m → ℂ) (t : ℝ) :
    NormedSpace.exp (t • Matrix.diagonal f) =
      Matrix.diagonal (fun i ↦ Complex.exp ((t : ℂ) * f i)) := by
  let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal f
  let W : ℝ → Matrix (Fin m) (Fin m) ℂ :=
    fun s ↦ Matrix.diagonal (fun i ↦ Complex.exp ((s : ℂ) * f i))
  have hdW : ∀ (s : ℝ) (i j : Fin m),
      HasDerivAt (fun r : ℝ ↦ W r i j) ((W s * D) i j) s := fun s i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [W, D, Matrix.diagonal_apply_eq, Matrix.mul_diagonal]
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (f i)).cexp
      exact h1.congr_deriv (by simp [mul_comm])
    · simp only [W, D, Matrix.diagonal_apply_ne _ hij, Matrix.mul_diagonal, zero_mul]
      exact hasDerivAt_const s 0
  let Q : ℝ → Matrix (Fin m) (Fin m) ℂ := fun s ↦ W s * NormedSpace.exp (s • (-D))
  have hQ_const : ∀ i j : Fin m, Q t i j = Q 0 i j := fun i j ↦ by
    refine complex_const_of_deriv_zero (f := fun r ↦ Q r i j) (fun s ↦ ?_) t
    have hdE : ∀ a c : Fin m,
        HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-D)) a c)
          ((-D * NormedSpace.exp (s • (-D))) a c) s := fun a c ↦ by
      have h := hasDerivAt_ex_matrix_exp_entry (-D) s a c
      rwa [exp_smul_comm_self_ex (-D) s] at h
    have hprod := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin m))) fun k _ ↦
      (hdW s i k).mul (hdE k j)
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    swap
    · simp [Q, Matrix.mul_apply]
    have hz : (W s * D) * NormedSpace.exp (s • (-D)) +
        W s * (-D * NormedSpace.exp (s • (-D))) = 0 := by noncomm_ring
    have hsum_eq : (∑ k : Fin m, ((W s * D) i k * NormedSpace.exp (s • (-D)) k j +
        W s i k * (-D * NormedSpace.exp (s • (-D))) k j)) =
        ((W s * D) * NormedSpace.exp (s • (-D)) +
          W s * (-D * NormedSpace.exp (s • (-D)))) i j := by
      simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    rw [hsum_eq, hz, Matrix.zero_apply]
  have hQ1 : Q t = 1 := by
    ext i j; rw [hQ_const i j]
    by_cases h : i = j
    · subst h; simp [Q, W]
    · simp [Q, W, h, Matrix.one_apply_ne]
  have hmul : NormedSpace.exp (t • (-D)) * NormedSpace.exp (t • D) = 1 := by
    have hc : Commute (t • (-D)) (t • D) := by
      change (t • (-D)) * (t • D) = (t • D) * (t • (-D))
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [← Matrix.exp_add_of_commute _ _ hc, smul_neg, neg_add_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp (t • D)
      = Q t * NormedSpace.exp (t • D) := by rw [hQ1, Matrix.one_mul]
    _ = W t * (NormedSpace.exp (t • (-D)) * NormedSpace.exp (t • D)) := by
          dsimp [Q]; rw [Matrix.mul_assoc]
    _ = W t := by rw [hmul, Matrix.mul_one]

private noncomputable def e6CoordC (w : E8Compact) : Fin 27 → ℂ :=
  cpxCoordC e6J0 e6U w

private noncomputable def e6FundRho :
    AdjointCompactSimpleGroup4D.e6Subalgebra →ₗ[ℝ] Matrix (Fin 27) (Fin 27) ℂ :=
  cpxRho e6J0 e6U

private lemma e6FundRho_mulVec_coord (x : AdjointCompactSimpleGroup4D.e6Subalgebra)
    {w : E8Compact} (hw : w ∈ cpxSubspace e6J0) :
    (e6FundRho x).mulVec (e6CoordC w) = e6CoordC ⁅x.1, w⁆ :=
  cpxRho_mulVec_coord e6J0 e6U e6U_mem_subspace e6U_orthonormal e6UV_orth e6_span e6J0_comm x hw

private lemma e6CoordC_u (k : Fin 27) : e6CoordC (e6U k) = Pi.single k 1 :=
  (cpxPair_orthonormal e6U_mem_subspace e6U_orthonormal e6UV_orth).2.1 k

private lemma e6CoordC_v (k : Fin 27) :
    e6CoordC ⁅e6J0, e6U k⁆ = Complex.I • Pi.single k 1 :=
  (cpxPair_orthonormal e6U_mem_subspace e6U_orthonormal e6UV_orth).2.2 k

private lemma e6FundRho_skew (x : AdjointCompactSimpleGroup4D.e6Subalgebra) :
    (e6FundRho x)ᴴ = -e6FundRho x :=
  cpxRho_skew e6J0 e6U e6J0_comm x

private lemma e6FundRho_lie (x y : AdjointCompactSimpleGroup4D.e6Subalgebra) :
    e6FundRho ⁅x, y⁆ = e6FundRho x * e6FundRho y - e6FundRho y * e6FundRho x :=
  cpxRho_lie e6J0 e6U e6U_mem_subspace e6U_orthonormal e6UV_orth e6_span e6J0_comm x y

private lemma e6FundRho_trace_zero (x : AdjointCompactSimpleGroup4D.e6Subalgebra) :
    (e6FundRho x).trace = 0 :=
  trace_zero_of_simple_lie e6FundRho e6FundRho_lie x

private def e6J6Gen : AdjointCompactSimpleGroup4D.e6Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.j6Elem, j6Elem_mem_e6⟩

private noncomputable def e6J6Eig (k : Fin 27) : ℂ :=
  if k.val = 0 then Complex.I
  else if k.val = 1 then -2 * Complex.I
  else if k.val < 11 then Complex.I
  else (-1 / 2 : ℂ) * Complex.I

private lemma e6FundRho_j6_eq_diagonal :
    e6FundRho e6J6Gen = Matrix.diagonal e6J6Eig := by
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  rw [Matrix.diagonal_mulVec_single, ← e6CoordC_u k,
    e6FundRho_mulVec_coord e6J6Gen (e6U_mem_subspace k)]
  have hbr : ⁅AdjointCompactSimpleGroup4D.j6Elem, e6U k⁆ =
      (if k.val = 0 then (1 : ℝ)
       else if k.val = 1 then -2
       else if k.val < 11 then 1
       else (-1 / 2 : ℝ)) • ⁅e6J0, e6U k⁆ := by
    rw [e6V_eq k]; unfold e6U
    split_ifs with hk0 hk1 hk2
    · dsimp [AdjointCompactSimpleGroup4D.j6Elem]
      simp only [add_lie, sub_lie, bracket_e8Bos, one_smul]
      norm_num [e8Bos_swap 2 0]
    · rw [lie_smul, smul_comm]; congr 1
      dsimp [AdjointCompactSimpleGroup4D.j6Elem]
      simp only [add_lie, sub_lie, lie_sub, bracket_e8Bos]
      norm_num [e8Bos_swap 4 6, e8Bos_swap 3 5]; module
    · set p : Fin 16 := ⟨k.val + 5, by omega⟩
      have hp7 : 7 ≤ p.val := by change 7 ≤ k.val + 5; omega
      have hp1 : p ≠ 1 := by omega
      have hp2 : p ≠ 2 := by omega
      have hp3 : p ≠ 3 := by omega
      have hp4 : p ≠ 4 := by omega
      have hp5 : p ≠ 5 := by omega
      have hp6 : p ≠ 6 := by omega
      dsimp [AdjointCompactSimpleGroup4D.j6Elem]
      rw [sub_lie, add_lie,
        lie_e8Bos_disjoint (by decide) (by decide) hp4.symm hp3.symm,
        lie_e8Bos_disjoint (by decide) (by decide) hp6.symm hp5.symm,
        bracket_e8Bos]
      simp [hp1.symm, hp2.symm]
    · set s : Fin 16 := ⟨k.val - 11, by omega⟩
      dsimp [AdjointCompactSimpleGroup4D.j6Elem]
      rw [sub_lie, add_lie,
        bracket_e8Bos_spin (by decide), bracket_e8Bos_spin (by decide),
        bracket_e8Bos_spin (by decide)]
      apply E8Compact.ext; apply Prod.ext; · simp [AdjointCompactSimpleGroup4D.e8SpinElem]
      · ext ⟨v, t⟩
        simp only [e8Compact_sub_val, e8Compact_add_val, Prod.snd_sub, Prod.snd_add,
          Pi.sub_apply, Pi.add_apply]
        rw [e8SpinorGen_lt7_lt7_ex (a := 1) (b := 2) (by decide) (by decide) v 2 t s,
          e8SpinorGen_lt7_lt7_ex (a := 3) (b := 4) (by decide) (by decide) v 2 t s,
          e8SpinorGen_lt7_lt7_ex (a := 5) (b := 6) (by decide) (by decide) v 2 t s]
        have e12 : octPairIntEx ⟨(1 : Fin 16).val, by decide⟩ ⟨(2 : Fin 16).val, by decide⟩ =
            octPairIntEx 1 2 := rfl
        have e34 : octPairIntEx ⟨(3 : Fin 16).val, by decide⟩ ⟨(4 : Fin 16).val, by decide⟩ =
            octPairIntEx 3 4 := rfl
        have e56 : octPairIntEx ⟨(5 : Fin 16).val, by decide⟩ ⟨(6 : Fin 16).val, by decide⟩ =
            octPairIntEx 5 6 := rfl
        rw [e12, e34, e56]
        have hc := congrArg (Int.cast : ℤ → ℝ) (e6_oct_certs.2.2.2 v)
        simp only [j6OctInt, Matrix.sub_apply, Matrix.add_apply, Int.cast_sub, Int.cast_add] at hc
        by_cases hts : t = s
        · subst hts
          by_cases hv3 : v = 3
          · subst hv3
            rw [ite_eq_left (show ((3 : Fin 8) : ℕ) = 3 from rfl), Int.cast_ofNat] at hc
            simp only [↓reduceIte, mul_one, e8Compact_smul_val, e8Compact_neg_val,
              Prod.smul_snd, Prod.snd_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
              AdjointCompactSimpleGroup4D.e8SpinElem, Pi.single_eq_same]
            linarith
          · have hvn : v.val ≠ 3 := fun h ↦ hv3 (Fin.ext h)
            have hne : (v, s) ≠ (3, s) := fun h ↦ hv3 (Prod.mk.inj h).1
            rw [ite_eq_right hvn, Int.cast_zero] at hc
            simp only [↓reduceIte, mul_one, e8Compact_smul_val, e8Compact_neg_val,
              Prod.smul_snd, Prod.snd_neg, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
              AdjointCompactSimpleGroup4D.e8SpinElem, Pi.single_eq_of_ne hne]
            linarith
        · simp [hts, AdjointCompactSimpleGroup4D.e8SpinElem]
  change e6CoordC ⁅AdjointCompactSimpleGroup4D.j6Elem, e6U k⁆ = _
  rw [hbr]
  change cpxCoordC e6J0 e6U (_ • ⁅e6J0, e6U k⁆) = _
  rw [cpxCoordC_smul]
  change _ • e6CoordC ⁅e6J0, e6U k⁆ = _
  rw [e6CoordC_v k, smul_smul]
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, e6J6Eig]
    split_ifs <;> push_cast <;> ring
  · simp [hik]

private def e6DiagEigInt (k : Fin 27) : ℤ :=
  if k.val = 0 then 4
  else if k.val = 1 then -8
  else if k.val = 2 then 9220
  else if h3 : k.val < 11 then 4 + 256 * (k.val - 2 : ℤ)
  else 2302 + walsh16SumInt ⟨k.val - 11, by omega⟩

private lemma e6DiagEigInt_injective : Function.Injective e6DiagEigInt := by
  intro i j hij
  obtain ⟨hwinj, hwbd⟩ := walsh16SumInt_inj_and_bounds
  unfold e6DiagEigInt at hij
  by_cases hi11 : i.val < 11 <;> by_cases hj11 : j.val < 11
  · split_ifs at hij <;> exact Fin.ext (by omega)
  · have := hwbd ⟨j.val - 11, by omega⟩
    split_ifs at hij <;> omega
  · have := hwbd ⟨i.val - 11, by omega⟩
    split_ifs at hij <;> omega
  · have ni0 : i.val ≠ 0 := by omega
    have ni1 : i.val ≠ 1 := by omega
    have ni2 : i.val ≠ 2 := by omega
    have nj0 : j.val ≠ 0 := by omega
    have nj1 : j.val ≠ 1 := by omega
    have nj2 : j.val ≠ 2 := by omega
    simp only [ni0, ni1, ni2, hi11, nj0, nj1, nj2, hj11, ↓reduceIte, ↓reduceDIte] at hij
    have hs : (⟨i.val - 11, by omega⟩ : Fin 16) = ⟨j.val - 11, by omega⟩ := hwinj (by omega)
    have h := congrArg Fin.val hs
    change i.val - 11 = j.val - 11 at h
    exact Fin.ext (by omega)

private def e6Bos7Gen (m : Fin 8) : AdjointCompactSimpleGroup4D.e6Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem 7 ⟨m.val + 8, by omega⟩,
    AdjointCompactSimpleGroup4D.f4Subalgebra_le_e6Subalgebra
      (bos_mem_f4 (by decide) (by change 7 ≤ m.val + 8; omega))⟩

private def e6WalshGen1 (r : Fin 4) : AdjointCompactSimpleGroup4D.e6Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem (walshBosPairs r).1.1 (walshBosPairs r).1.2,
    AdjointCompactSimpleGroup4D.f4Subalgebra_le_e6Subalgebra
      (bos_mem_f4 (by fin_cases r <;> decide) (by fin_cases r <;> decide))⟩

private def e6WalshGen2 (r : Fin 4) : AdjointCompactSimpleGroup4D.e6Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem (walshBosPairs r).2.1 (walshBosPairs r).2.2,
    AdjointCompactSimpleGroup4D.f4Subalgebra_le_e6Subalgebra
      (bos_mem_f4 (by fin_cases r <;> decide) (by fin_cases r <;> decide))⟩

private lemma e6_diagOp_eq :
    ((-4 * Complex.I) • e6FundRho e6J6Gen) +
    (∑ m : Fin 8, (-256 * (m.val + 1 : ℂ)) • (e6FundRho (e6Bos7Gen m) * e6FundRho (e6Bos7Gen m))) +
    (∑ r : Fin 4, (4 * ((2 : ℂ) ^ r.val)) •
      (e6FundRho (e6WalshGen1 r) * e6FundRho (e6WalshGen2 r))) =
    Matrix.diagonal (fun k ↦ (e6DiagEigInt k : ℂ)) := by
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  rw [Matrix.diagonal_mulVec_single, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    e6FundRho_j6_eq_diagonal, Matrix.diagonal_mulVec_single, Matrix.sum_mulVec,
    Matrix.sum_mulVec]
  have hsq_act : ∀ m : Fin 8,
      (e6FundRho (e6Bos7Gen m) * e6FundRho (e6Bos7Gen m)).mulVec (Pi.single k 1) =
        ((if k.val = 0 ∨ k.val = 1 then (0 : ℂ)
          else if k.val = 2 then (-1 : ℂ)
          else if k.val < 11 then (if k.val = m.val + 3 then -1 else 0)
          else (-1 / 4 : ℂ))) • Pi.single k 1 := fun m ↦ by
    rw [← e6CoordC_u k, ← Matrix.mulVec_mulVec,
      e6FundRho_mulVec_coord _ (e6U_mem_subspace k),
      e6FundRho_mulVec_coord _ (cpxSubspace_lie_mem (e6J0_comm _) (e6U_mem_subspace k))]
    have hbr : ⁅(e6Bos7Gen m).1, ⁅(e6Bos7Gen m).1, e6U k⁆⁆ =
        (if k.val = 0 ∨ k.val = 1 then (0 : ℝ)
         else if k.val = 2 then (-1 : ℝ)
         else if k.val < 11 then (if k.val = m.val + 3 then -1 else 0)
         else (-1 / 4 : ℝ)) • e6U k := by
      unfold e6U e6Bos7Gen
      have hm7 : 7 ≤ (⟨m.val + 8, by omega⟩ : Fin 16).val := by change 7 ≤ m.val + 8; omega
      have hm_ne : (7 : Fin 16) ≠ ⟨m.val + 8, by omega⟩ := fun h ↦ by
        rw [Fin.ext_iff] at h; change 7 = m.val + 8 at h; omega
      have hb_ne : ∀ c : Fin 16, c.val < 7 → (⟨m.val + 8, by omega⟩ : Fin 16) ≠ c :=
        fun c hc h ↦ by rw [Fin.ext_iff] at h; change m.val + 8 = c.val at h; omega
      by_cases hk0 : k.val = 0
      · simp only [hk0, true_or, ↓reduceIte, zero_smul]
        rw [lie_sq_bos_ge7_lt7_right (by decide) hm7 hm_ne (by decide)]; simp
      · by_cases hk1 : k.val = 1
        · simp only [hk1, one_ne_zero, or_true, ↓reduceIte, zero_smul, lie_smul, lie_sub]
          rw [lie_e8Bos_disjoint (hb_ne 3 (by decide)) (by decide) (hb_ne 6 (by decide))
                (by decide),
              lie_e8Bos_disjoint (hb_ne 4 (by decide)) (by decide) (hb_ne 5 (by decide))
                (by decide)]
          simp
        · by_cases hk2 : k.val = 2
          · have hk11 : k.val < 11 := by omega
            have hp7' : (⟨k.val + 5, by omega⟩ : Fin 16) = 7 :=
              Fin.ext (by change k.val + 5 = 7; omega)
            simp only [hk0, hk1, eq_true hk2, hk11, or_self, ↓reduceIte, ↓reduceDIte]
            rw [lie_sq_bos_ge7_lt7_right (by decide) hm7 hm_ne (by decide)]; simp [hp7']
          · by_cases hk11 : k.val < 11
            · simp only [hk0, hk1, hk2, hk11, or_self, ↓reduceIte, ↓reduceDIte]
              rw [lie_sq_bos_ge7_lt7_right (by decide) hm7 hm_ne (by decide)]
              have hp7 : (⟨k.val + 5, by omega⟩ : Fin 16) ≠ 7 := fun h ↦ by
                rw [Fin.ext_iff] at h; change k.val + 5 = 7 at h; omega
              by_cases hkm : k.val = m.val + 3
              · simp [hkm]
              · have hpne : (⟨k.val + 5, by omega⟩ : Fin 16) ≠ ⟨m.val + 8, by omega⟩ :=
                  fun h ↦ by
                    rw [Fin.ext_iff] at h; change k.val + 5 = m.val + 8 at h
                    exact hkm (by omega)
                simp [hkm, hp7, hpne]
            · simp only [hk0, hk1, hk2, hk11, or_self, ↓reduceIte, ↓reduceDIte]
              exact lie_sq_bos_ge7_spin (by decide) hm7 hm_ne 2 ⟨k.val - 11, by omega⟩
    change cpxCoordC e6J0 e6U ⁅(e6Bos7Gen m).1, ⁅(e6Bos7Gen m).1, e6U k⁆⁆ = _
    rw [hbr, cpxCoordC_smul]
    change _ • e6CoordC (e6U k) = _
    rw [e6CoordC_u k]
    congr 1
    split_ifs <;> simp
  have hw_act : ∀ r : Fin 4,
      (e6FundRho (e6WalshGen1 r) * e6FundRho (e6WalshGen2 r)).mulVec (Pi.single k 1) =
        ((if h : k.val < 11 then (0 : ℂ)
          else (1 / 4 : ℂ) * (walsh16DiagInt r ⟨k.val - 11, by omega⟩ : ℂ))) •
          Pi.single k 1 := fun r ↦ by
    rw [← e6CoordC_u k, ← Matrix.mulVec_mulVec,
      e6FundRho_mulVec_coord _ (e6U_mem_subspace k),
      e6FundRho_mulVec_coord _ (cpxSubspace_lie_mem (e6J0_comm _) (e6U_mem_subspace k))]
    have hbr : ⁅(e6WalshGen1 r).1, ⁅(e6WalshGen2 r).1, e6U k⁆⁆ =
        (if h : k.val < 11 then (0 : ℝ)
         else (1 / 4 : ℝ) * (walsh16DiagInt r ⟨k.val - 11, by omega⟩ : ℝ)) • e6U k := by
      unfold e6U e6WalshGen1 e6WalshGen2
      by_cases hk11 : k.val < 11
      · simp only [hk11, ↓reduceDIte, zero_smul]
        split_ifs with hk0 hk1
        · exact lie_walsh_bos_lt7 r (by decide) (Or.inl (by decide))
        · rw [lie_smul, lie_smul, lie_sub, lie_sub,
            lie_walsh_bos_lt7 r (by decide) (Or.inl (by decide)),
            lie_walsh_bos_lt7 r (by decide) (Or.inl (by decide))]; simp
        · exact lie_walsh_bos_lt7 r (by decide) (Or.inr (by change 7 ≤ k.val + 5; omega))
      · have hn0 : k.val ≠ 0 := by omega
        have hn1 : k.val ≠ 1 := by omega
        simp only [hk11, hn0, hn1, ↓reduceIte, ↓reduceDIte]
        exact lie_walsh_spin r 2 ⟨k.val - 11, by omega⟩
    change cpxCoordC e6J0 e6U ⁅(e6WalshGen1 r).1, ⁅(e6WalshGen2 r).1, e6U k⁆⁆ = _
    rw [hbr, cpxCoordC_smul]
    change _ • e6CoordC (e6U k) = _
    rw [e6CoordC_u k]
    congr 1
    split_ifs <;> simp
  simp_rw [Matrix.smul_mulVec, hsq_act, hw_act, smul_smul, ← Finset.sum_smul]
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      e6J6Eig, e6DiagEigInt]
    by_cases hk0 : i.val = 0
    · simp [hk0]
      linear_combination (-4 : ℂ) * Complex.I_sq
    · by_cases hk1 : i.val = 1
      · simp [hk1]; ring_nf; simp [Complex.I_sq]
      · by_cases hk2 : i.val = 2
        · simp only [hk2, ↓reduceIte]
          rw [Fin.sum_univ_eight]; norm_num
          linear_combination (-4 : ℂ) * Complex.I_sq
        · by_cases hk11 : i.val < 11
          · simp only [hk0, hk1, hk2, hk11, or_self, ↓reduceIte, ↓reduceDIte, mul_zero,
              Finset.sum_const_zero, add_zero]
            let m₀ : Fin 8 := ⟨i.val - 3, by omega⟩
            rw [Finset.sum_eq_single m₀]
            · have heq : i.val = m₀.val + 3 := by dsimp [m₀]; omega
              have hi_ge : 2 ≤ i.val := by omega
              simp only [heq, ↓reduceIte]; dsimp [m₀]
              push_cast [Int.ofNat_sub hi_ge]; ring_nf; simp [Complex.I_sq]; ring
            · intro m _ hm
              have hne : i.val ≠ m.val + 3 := fun h ↦ hm (Fin.ext (by dsimp [m₀]; omega))
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hk0, hk1, hk2, hk11, or_self, ↓reduceIte, ↓reduceDIte]
            have hs1 : (∑ m : Fin 8, (-256 * (m.val + 1 : ℂ)) * (-1 / 4 : ℂ)) = 2304 := by
              rw [Fin.sum_univ_eight]; norm_num
            have hs2 : (∑ r : Fin 4, (4 * ((2 : ℂ) ^ r.val)) *
                ((1 / 4 : ℂ) * (walsh16DiagInt r ⟨i.val - 11, by omega⟩ : ℂ))) =
                (walsh16SumInt ⟨i.val - 11, by omega⟩ : ℂ) := by
              rw [Fin.sum_univ_four]; dsimp [walsh16SumInt]; push_cast; ring
            rw [hs1, hs2]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  · simp [hik, ite_apply, dite_apply]
private theorem e6FundRho_irred_and_schur :
    (∀ W : Submodule ℂ (Fin 27 → ℂ),
      (∀ x : AdjointCompactSimpleGroup4D.e6Subalgebra,
        ∀ v ∈ W, (e6FundRho x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ M : Matrix (Fin 27) (Fin 27) ℂ,
      (∀ x : AdjointCompactSimpleGroup4D.e6Subalgebra, M * e6FundRho x = e6FundRho x * M) →
        M = M 0 0 • 1) := by
  let d_eig : Fin 27 → ℂ := fun k ↦ (e6DiagEigInt k : ℂ)
  have hd_inj : Function.Injective d_eig := fun i j hij ↦
    e6DiagEigInt_injective (Int.cast_injective hij)
  have hskew_ne : ∀ (z : AdjointCompactSimpleGroup4D.e6Subalgebra) {a b : Fin 27},
      e6FundRho z b a ≠ 0 → e6FundRho z a b ≠ 0 := fun z {a b} hne h0 ↦ by
    have hsk := congrFun (congrFun (e6FundRho_skew z) b) a
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, h0, star_zero] at hsk
    exact hne (neg_eq_zero.mp hsk.symm)
  have hspin_edge : ∀ s : Fin 16,
      ∃ z : AdjointCompactSimpleGroup4D.e6Subalgebra,
        e6FundRho z 0 ⟨s.val + 11, by omega⟩ ≠ 0 := fun s ↦ by
    let z : AdjointCompactSimpleGroup4D.e6Subalgebra :=
      ⟨AdjointCompactSimpleGroup4D.e8SpinElem (1, s), spin1_mem_e6 s⟩
    refine ⟨z, hskew_ne z ?_⟩
    simp only [e6FundRho, cpxRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, cpxCoordC]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
      Complex.ofReal_im, sub_zero, add_zero, Complex.zero_re, Complex.mul_re] at hre
    have hu0 : e6U 0 = AdjointCompactSimpleGroup4D.e8BosElem 0 1 := rfl
    have huk : e6U ⟨s.val + 11, by omega⟩ =
        AdjointCompactSimpleGroup4D.e8SpinElem (2, s) := by
      unfold e6U
      have n1 : s.val + 11 ≠ 1 := by omega
      have n2 : ¬ (s.val + 11 < 11) := by omega
      simp [n1, n2]
    rw [hu0, huk, ← lie_skew] at hre
    change e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem (2, s))
      (-⁅AdjointCompactSimpleGroup4D.e8BosElem 0 1,
        AdjointCompactSimpleGroup4D.e8SpinElem (1, s)⁆) = 0 at hre
    rw [e8Inner_neg_right_ex, bracket_e8Bos_spin (by decide), e8Inner_spin_left] at hre
    change -(e8SpinorGen 0 1 (2, s) (1, s)) = 0 at hre
    rw [e8SpinorGen_lt7_lt7_ex (a := 0) (b := 1) (by decide) (by decide) 2 1 s s] at hre
    have e01 : octPairIntEx ⟨(0 : Fin 16).val, by decide⟩ ⟨(1 : Fin 16).val, by decide⟩ =
        octPairIntEx 0 1 := rfl
    rw [e01] at hre
    simp only [↓reduceIte, mul_one] at hre
    have hne : (octPairIntEx 0 1 2 1 : ℝ) ≠ 0 := by
      exact_mod_cast oct_and_maj9_ex_certs.2.2.2.2.2.1.1
    exact hne (by linarith)
  refine irred_and_schur_of_diag_star (by decide : 2 ≤ 27) e6FundRho e6FundRho_skew
    d_eig hd_inj (fun W hW v hv ↦ ?_) (fun M hM ↦ ?_) (fun k hk ↦ ?_)
  · rw [← e6_diagOp_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.sum_mulVec, Matrix.sum_mulVec]
    refine W.add_mem (W.add_mem (W.smul_mem _ (hW _ v hv))
      (W.sum_mem fun m _ ↦ ?_)) (W.sum_mem fun r _ ↦ ?_)
    · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      exact W.smul_mem _ (hW _ _ (hW _ v hv))
    · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      exact W.smul_mem _ (hW _ _ (hW _ v hv))
  · rw [← e6_diagOp_eq, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hM e6J6Gen,
      Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← Matrix.mul_assoc M,
        hM _, Matrix.mul_assoc, hM _, ← Matrix.mul_assoc]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← Matrix.mul_assoc M,
        hM _, Matrix.mul_assoc, hM _, ← Matrix.mul_assoc]
  · by_cases hk1 : k.val = 1
    · have hk_eq : k = 1 := Fin.ext hk1
      subst hk_eq; right
      obtain ⟨z₁, hz₁⟩ := hspin_edge 0
      let z₂ : AdjointCompactSimpleGroup4D.e6Subalgebra :=
        ⟨AdjointCompactSimpleGroup4D.e8SpinElem (0, 0),
          AdjointCompactSimpleGroup4D.f4Subalgebra_le_e6Subalgebra (spin0_mem_f4 0)⟩
      refine ⟨11, z₁, z₂, hz₁, ?_⟩
      simp only [e6FundRho, cpxRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, cpxCoordC]
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.I_re, zero_mul, Complex.I_im,
        one_mul, Complex.ofReal_re, zero_add, Complex.zero_im, Complex.mul_im] at him
      have hv11 : ⁅e6J0, e6U 11⁆ = -AdjointCompactSimpleGroup4D.e8SpinElem (3, 0) := by
        rw [e6V_eq 11]; simp
      have hu1 : e6U 1 = (1 / Real.sqrt 2) • (AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
          AdjointCompactSimpleGroup4D.e8BosElem 4 5) := by unfold e6U; simp
      rw [hv11, hu1, lie_smul, e8Inner_neg_left_ex, e8Inner_smul_right_ex, ← lie_skew,
        e8Inner_neg_right_ex] at him
      change -((1 / Real.sqrt 2) * -(e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem (3, 0))
        ⁅AdjointCompactSimpleGroup4D.e8BosElem 3 6 - AdjointCompactSimpleGroup4D.e8BosElem 4 5,
          AdjointCompactSimpleGroup4D.e8SpinElem (0, 0)⁆)) = 0 at him
      rw [sub_lie, bracket_e8Bos_spin (by decide), bracket_e8Bos_spin (by decide),
        e8Inner_sub_right_ex, e8Inner_spin_left, e8Inner_spin_left] at him
      change -((1 / Real.sqrt 2) * -(e8SpinorGen 3 6 (3, 0) (0, 0) -
        e8SpinorGen 4 5 (3, 0) (0, 0))) = 0 at him
      rw [e8SpinorGen_lt7_lt7_ex (a := 3) (b := 6) (by decide) (by decide) 3 0 0 0,
        e8SpinorGen_lt7_lt7_ex (a := 4) (b := 5) (by decide) (by decide) 3 0 0 0] at him
      have e36 : octPairIntEx ⟨(3 : Fin 16).val, by decide⟩ ⟨(6 : Fin 16).val, by decide⟩ =
          octPairIntEx 3 6 := rfl
      have e45 : octPairIntEx ⟨(4 : Fin 16).val, by decide⟩ ⟨(5 : Fin 16).val, by decide⟩ =
          octPairIntEx 4 5 := rfl
      rw [e36, e45] at him
      simp only [↓reduceIte, mul_one] at him
      have hc : ((octPairIntEx 3 6 - octPairIntEx 4 5) 3 0 : ℝ) ≠ 0 := by
        exact_mod_cast oct_and_maj9_ex_certs.2.2.2.2.2.1.2
      simp only [Matrix.sub_apply, Int.cast_sub] at hc
      have hs2 : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      apply hc
      have hmul : (1 / Real.sqrt 2) *
          ((1 / 4 : ℝ) * ((octPairIntEx 3 6 3 0 : ℝ) - (octPairIntEx 4 5 3 0 : ℝ))) = 0 := by
        linarith
      have hq := (mul_eq_zero.mp hmul).resolve_left hs2
      linarith
    · left
      have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      by_cases hk11 : k.val < 11
      · set p : Fin 16 := ⟨k.val + 5, by omega⟩
        let z : AdjointCompactSimpleGroup4D.e6Subalgebra :=
          ⟨AdjointCompactSimpleGroup4D.e8BosElem 0 p,
            bos0_mem_e6 (by change 7 ≤ k.val + 5; omega)⟩
        refine ⟨z, hskew_ne z ?_⟩
        simp only [e6FundRho, cpxRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, cpxCoordC]
        intro h0
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, zero_mul, Complex.I_im,
          one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.zero_re, Complex.mul_re] at hre
        have hu0 : e6U ⟨0, by decide⟩ = AdjointCompactSimpleGroup4D.e8BosElem 0 1 := rfl
        have huk : e6U k = AdjointCompactSimpleGroup4D.e8BosElem 1 p := by
          unfold e6U; simp [hk0, hk1, hk11, p]
        rw [hu0, huk] at hre
        change e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 1 p)
          ⁅AdjointCompactSimpleGroup4D.e8BosElem 0 p,
            AdjointCompactSimpleGroup4D.e8BosElem 0 1⁆ = 0 at hre
        rw [bracket_e8Bos] at hre
        have hp7 : 7 ≤ p.val := by change 7 ≤ k.val + 5; omega
        have np0 : p ≠ 0 := by omega
        have np1 : p ≠ 1 := by omega
        have hlt : (1 : Fin 16) < p := by omega
        simp only [np0, np1, show (0 : Fin 16) ≠ 1 by decide, ↓reduceIte, zero_smul, one_smul,
          zero_sub, sub_zero, add_zero] at hre
        rw [e8Bos_swap 1 p, neg_neg, e8Inner_bos_left hlt] at hre
        simp [AdjointCompactSimpleGroup4D.e8BosElem, so16Elem_apply, np1.symm] at hre
      · obtain ⟨z, hz⟩ := hspin_edge ⟨k.val - 11, by omega⟩
        have hkeq : (⟨(⟨k.val - 11, by omega⟩ : Fin 16).val + 11, by omega⟩ : Fin 27) = k :=
          Fin.ext (by change k.val - 11 + 11 = k.val; omega)
        rw [hkeq] at hz
        exact ⟨z, hz⟩

-- Holomorphic Freudenthal cubic form `e6CubicC` on `ℂ^27`:
private noncomputable def e6R6 (a b c : E8Compact) : ℝ :=
  e8Inner ⁅a, ⁅AdjointCompactSimpleGroup4D.qE6_4, b⁆⁆
    ⁅⁅AdjointCompactSimpleGroup4D.qE7_2, AdjointCompactSimpleGroup4D.qE6_4⁆, c⁆

private noncomputable def e6ActJ (e : Fin 2) (w : E8Compact) : E8Compact :=
  if e.val = 0 then w else ⁅e6J0, w⁆

private noncomputable def e6HolCubicW (a b c : E8Compact) : ℂ :=
  ∑ e₁ : Fin 2, ∑ e₂ : Fin 2, ∑ e₃ : Fin 2,
    ((-Complex.I) ^ (e₁.val + e₂.val + e₃.val)) *
      (e6R6 (e6ActJ e₁ a) (e6ActJ e₂ b) (e6ActJ e₃ c) : ℂ)

private noncomputable def e6CubicEntry (i j k : Fin 27) : ℂ :=
  e6HolCubicW (e6U i) (e6U j) (e6U k)

private noncomputable def e6CubicC (u v w : Fin 27 → ℂ) : ℂ :=
  ∑ i : Fin 27, ∑ j : Fin 27, ∑ k : Fin 27, u i * v j * w k * e6CubicEntry i j k

private lemma e6CubicC_lin1 (a b y z : Fin 27 → ℂ) (c : ℂ) :
    e6CubicC (a + b) y z = e6CubicC a y z + e6CubicC b y z ∧
    e6CubicC (c • a) y z = c * e6CubicC a y z := by
  refine ⟨?_, ?_⟩
  · simp only [e6CubicC, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [e6CubicC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring

private lemma e6CubicC_lin2 (x a b z : Fin 27 → ℂ) (c : ℂ) :
    e6CubicC x (a + b) z = e6CubicC x a z + e6CubicC x b z ∧
    e6CubicC x (c • a) z = c * e6CubicC x a z := by
  refine ⟨?_, ?_⟩
  · simp only [e6CubicC, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [e6CubicC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring

private lemma e6CubicC_lin3 (x y a b : Fin 27 → ℂ) (c : ℂ) :
    e6CubicC x y (a + b) = e6CubicC x y a + e6CubicC x y b ∧
    e6CubicC x y (c • a) = c * e6CubicC x y a := by
  refine ⟨?_, ?_⟩
  · simp only [e6CubicC, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  · simp only [e6CubicC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring

private noncomputable def e6HolCubicLin :
    E8Compact →ₗ[ℝ] E8Compact →ₗ[ℝ] E8Compact →ₗ[ℝ] ℂ where
  toFun a :=
    { toFun := fun b ↦
        { toFun := fun c ↦ e6HolCubicW a b c
          map_add' := fun c₁ c₂ ↦ by
            unfold e6HolCubicW e6R6 e6ActJ
            simp only [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦
              Finset.sum_congr rfl fun e₃ _ ↦ ?_
            split_ifs <;> simp only [lie_add, e8Inner_add_right_ex, Complex.ofReal_add] <;> ring
          map_smul' := fun r c₁ ↦ by
            unfold e6HolCubicW e6R6 e6ActJ
            simp only [RingHom.id_apply, Complex.real_smul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦
              Finset.sum_congr rfl fun e₃ _ ↦ ?_
            split_ifs <;> simp only [lie_smul, e8Inner_smul_right_ex, Complex.ofReal_mul] <;>
              ring }
      map_add' := fun b₁ b₂ ↦ LinearMap.ext fun c ↦ by
        dsimp; unfold e6HolCubicW e6R6 e6ActJ
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦
          Finset.sum_congr rfl fun e₃ _ ↦ ?_
        split_ifs <;> simp only [lie_add, e8Inner_add_left_ex, Complex.ofReal_add] <;> ring
      map_smul' := fun r b₁ ↦ LinearMap.ext fun c ↦ by
        dsimp; unfold e6HolCubicW e6R6 e6ActJ
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦
          Finset.sum_congr rfl fun e₃ _ ↦ ?_
        split_ifs <;> simp only [lie_smul, e8Inner_smul_left_ex, Complex.ofReal_mul] <;> ring }
  map_add' a₁ a₂ := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
    dsimp; unfold e6HolCubicW e6R6 e6ActJ
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦
      Finset.sum_congr rfl fun e₃ _ ↦ ?_
    split_ifs <;> simp only [lie_add, add_lie, e8Inner_add_left_ex, Complex.ofReal_add] <;> ring
  map_smul' r a₁ := LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
    dsimp; unfold e6HolCubicW e6R6 e6ActJ
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦
      Finset.sum_congr rfl fun e₃ _ ↦ ?_
    split_ifs <;> simp only [lie_smul, smul_lie, e8Inner_smul_left_ex, Complex.ofReal_mul] <;>
      ring

private lemma e6HolCubicW_J_slots {a b c : E8Compact}
    (ha : a ∈ cpxSubspace e6J0) (hb : b ∈ cpxSubspace e6J0) (hc : c ∈ cpxSubspace e6J0) :
    e6HolCubicW ⁅e6J0, a⁆ b c = Complex.I * e6HolCubicW a b c ∧
    e6HolCubicW a ⁅e6J0, b⁆ c = Complex.I * e6HolCubicW a b c ∧
    e6HolCubicW a b ⁅e6J0, c⁆ = Complex.I * e6HolCubicW a b c := by
  have ha' : ⁅e6J0, ⁅e6J0, a⁆⁆ = -a := ha
  have hb' : ⁅e6J0, ⁅e6J0, b⁆⁆ = -b := hb
  have hc' : ⁅e6J0, ⁅e6J0, c⁆⁆ = -c := hc
  refine ⟨?_, ?_, ?_⟩
  · unfold e6HolCubicW
    conv_lhs => rw [Fin.sum_univ_two]
    conv_rhs => rw [Fin.sum_univ_two]
    rw [mul_add]
    simp only [e6ActJ, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, ha']
    have hn : ∀ e₂ e₃ : Fin 2,
        e6R6 (-a) (if e₂.val = 0 then b else ⁅e6J0, b⁆)
          (if e₃.val = 0 then c else ⁅e6J0, c⁆) =
        -e6R6 a (if e₂.val = 0 then b else ⁅e6J0, b⁆)
          (if e₃.val = 0 then c else ⁅e6J0, c⁆) := fun _ _ ↦ by
      unfold e6R6; rw [neg_lie, e8Inner_neg_left_ex]
    simp_rw [hn, Complex.ofReal_neg, Finset.mul_sum]
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e₂ _ ↦ Finset.sum_congr rfl fun e₃ _ ↦ ?_)
      (Finset.sum_congr rfl fun e₂ _ ↦ Finset.sum_congr rfl fun e₃ _ ↦ ?_)
    · rw [show 1 + e₂.val + e₃.val = (0 + e₂.val + e₃.val) + 1 by omega, pow_succ]
      ring
    · rw [show 1 + e₂.val + e₃.val = (0 + e₂.val + e₃.val) + 1 by omega, pow_succ]
      linear_combination ((-Complex.I) ^ (0 + e₂.val + e₃.val) *
        (e6R6 ⁅e6J0, a⁆ (if e₂.val = 0 then b else ⁅e6J0, b⁆)
          (if e₃.val = 0 then c else ⁅e6J0, c⁆) : ℂ)) * Complex.I_sq
  · unfold e6HolCubicW
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    conv_lhs => rw [Fin.sum_univ_two]
    conv_rhs => rw [Fin.sum_univ_two]
    rw [mul_add]
    simp only [e6ActJ, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, hb']
    have hn : ∀ e₃ : Fin 2,
        e6R6 (if e₁.val = 0 then a else ⁅e6J0, a⁆) (-b)
          (if e₃.val = 0 then c else ⁅e6J0, c⁆) =
        -e6R6 (if e₁.val = 0 then a else ⁅e6J0, a⁆) b
          (if e₃.val = 0 then c else ⁅e6J0, c⁆) := fun _ ↦ by
      unfold e6R6; rw [lie_neg, lie_neg, e8Inner_neg_left_ex]
    simp_rw [hn, Complex.ofReal_neg, Finset.mul_sum]
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e₃ _ ↦ ?_)
      (Finset.sum_congr rfl fun e₃ _ ↦ ?_)
    · rw [show e₁.val + 1 + e₃.val = (e₁.val + 0 + e₃.val) + 1 by omega, pow_succ]
      ring
    · rw [show e₁.val + 1 + e₃.val = (e₁.val + 0 + e₃.val) + 1 by omega, pow_succ]
      linear_combination ((-Complex.I) ^ (e₁.val + 0 + e₃.val) *
        (e6R6 (if e₁.val = 0 then a else ⁅e6J0, a⁆) ⁅e6J0, b⁆
          (if e₃.val = 0 then c else ⁅e6J0, c⁆) : ℂ)) * Complex.I_sq
  · unfold e6HolCubicW
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    rw [Fin.sum_univ_two, Fin.sum_univ_two, mul_add]
    simp only [e6ActJ, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, hc']
    have hn : e6R6 (if e₁.val = 0 then a else ⁅e6J0, a⁆)
        (if e₂.val = 0 then b else ⁅e6J0, b⁆) (-c) =
        -e6R6 (if e₁.val = 0 then a else ⁅e6J0, a⁆)
          (if e₂.val = 0 then b else ⁅e6J0, b⁆) c := by
      unfold e6R6; rw [lie_neg, e8Inner_neg_right_ex]
    rw [hn, Complex.ofReal_neg, add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [pow_succ]
      ring
    · rw [pow_succ]
      linear_combination ((-Complex.I) ^ (e₁.val + e₂.val + 0) *
        (e6R6 (if e₁.val = 0 then a else ⁅e6J0, a⁆)
          (if e₂.val = 0 then b else ⁅e6J0, b⁆) ⁅e6J0, c⁆ : ℂ)) * Complex.I_sq

private lemma e6CubicC_coord {a b c : E8Compact}
    (ha : a ∈ cpxSubspace e6J0) (hb : b ∈ cpxSubspace e6J0) (hc : c ∈ cpxSubspace e6J0) :
    e6CubicC (e6CoordC a) (e6CoordC b) (e6CoordC c) = e6HolCubicW a b c := by
  change e6CubicC (e6CoordC a) (e6CoordC b) (e6CoordC c) = e6HolCubicLin a b c
  conv_rhs => rw [e6_span a ha, e6_span b hb, e6_span c hc]
  simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, Complex.real_smul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  unfold e6CubicC e6CubicEntry e6CoordC cpxCoordC
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hW : ∀ x y z : E8Compact, e6HolCubicLin x y z = e6HolCubicW x y z := fun _ _ _ ↦ rfl
  simp only [hW]
  have hi := e6U_mem_subspace i
  have hj := e6U_mem_subspace j
  have hk := e6U_mem_subspace k
  have hvi := cpxSubspace_J_mem hi
  have hvj := cpxSubspace_J_mem hj
  have hvk := cpxSubspace_J_mem hk
  rw [(e6HolCubicW_J_slots hi hj hk).2.2,
      (e6HolCubicW_J_slots hi hj hk).2.1,
      (e6HolCubicW_J_slots hi hvj hk).2.2,
      (e6HolCubicW_J_slots hi hj hk).2.1,
      (e6HolCubicW_J_slots hi hj hk).1,
      (e6HolCubicW_J_slots hvi hj hk).2.2,
      (e6HolCubicW_J_slots hi hj hk).1,
      (e6HolCubicW_J_slots hvi hj hk).2.1,
      (e6HolCubicW_J_slots hi hj hk).1,
      (e6HolCubicW_J_slots hvi hvj hk).2.2,
      (e6HolCubicW_J_slots hvi hj hk).2.1,
      (e6HolCubicW_J_slots hi hj hk).1]
  ring
private lemma e6CubicC_der (x : AdjointCompactSimpleGroup4D.e6Subalgebra)
    (u v w : Fin 27 → ℂ) :
    e6CubicC ((e6FundRho x).mulVec u) v w +
      e6CubicC u ((e6FundRho x).mulVec v) w +
      e6CubicC u v ((e6FundRho x).mulVec w) = 0 := by
  have hq4 : ⁅x.1, AdjointCompactSimpleGroup4D.qE6_4⁆ = 0 := by
    rw [← lie_skew, x.2 _ (by simp), neg_zero]
  have hq2 : ⁅x.1, AdjointCompactSimpleGroup4D.qE7_2⁆ = 0 := by
    rw [← lie_skew, x.2 _ (by simp), neg_zero]
  have hq5 : ⁅x.1, ⁅AdjointCompactSimpleGroup4D.qE7_2, AdjointCompactSimpleGroup4D.qE6_4⁆⁆ = 0 := by
    rw [leibniz_lie, hq2, hq4, zero_lie, lie_zero, add_zero]
  have hJ_x : ∀ (e : Fin 2) (a : E8Compact),
      e6ActJ e ⁅x.1, a⁆ = ⁅x.1, e6ActJ e a⁆ := fun e a ↦ by
    unfold e6ActJ
    split_ifs
    · rfl
    · rw [leibniz_lie e6J0 x.1 a, e6J0_comm x, zero_lie, zero_add]
  have hR6_der : ∀ a b c : E8Compact,
      e6R6 ⁅x.1, a⁆ b c + e6R6 a ⁅x.1, b⁆ c + e6R6 a b ⁅x.1, c⁆ = 0 := fun a b c ↦ by
    unfold e6R6
    have hc4 : ⁅AdjointCompactSimpleGroup4D.qE6_4, ⁅x.1, b⁆⁆ =
        ⁅x.1, ⁅AdjointCompactSimpleGroup4D.qE6_4, b⁆⁆ := by
      rw [leibniz_lie x.1 AdjointCompactSimpleGroup4D.qE6_4 b, hq4, zero_lie, zero_add]
    have hc5 : ⁅⁅AdjointCompactSimpleGroup4D.qE7_2, AdjointCompactSimpleGroup4D.qE6_4⁆,
        ⁅x.1, c⁆⁆ =
        ⁅x.1, ⁅⁅AdjointCompactSimpleGroup4D.qE7_2, AdjointCompactSimpleGroup4D.qE6_4⁆, c⁆⁆ := by
      rw [leibniz_lie x.1 _ c, hq5, zero_lie, zero_add]
    rw [hc4, hc5, ← e8Inner_add_left_ex,
      ← leibniz_lie x.1 a ⁅AdjointCompactSimpleGroup4D.qE6_4, b⁆]
    exact e8Compact_ad_skew x.1 _ _
  have hbasis : ∀ i j k : Fin 27,
      e6CubicC ((e6FundRho x).mulVec (Pi.single i 1)) (Pi.single j 1) (Pi.single k 1) +
      e6CubicC (Pi.single i 1) ((e6FundRho x).mulVec (Pi.single j 1)) (Pi.single k 1) +
      e6CubicC (Pi.single i 1) (Pi.single j 1) ((e6FundRho x).mulVec (Pi.single k 1)) = 0 := by
    intro i j k
    have hi := e6U_mem_subspace i
    have hj := e6U_mem_subspace j
    have hk := e6U_mem_subspace k
    rw [← e6CoordC_u i, ← e6CoordC_u j, ← e6CoordC_u k,
      e6FundRho_mulVec_coord x hi, e6FundRho_mulVec_coord x hj, e6FundRho_mulVec_coord x hk,
      e6CubicC_coord (cpxSubspace_lie_mem (e6J0_comm x) hi) hj hk,
      e6CubicC_coord hi (cpxSubspace_lie_mem (e6J0_comm x) hj) hk,
      e6CubicC_coord hi hj (cpxSubspace_lie_mem (e6J0_comm x) hk)]
    unfold e6HolCubicW
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e₂ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e₃ _ ↦ ?_
    rw [hJ_x, hJ_x, hJ_x, ← mul_add, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_add,
      hR6_der, Complex.ofReal_zero, mul_zero]
  have hexp_v : ∀ z : Fin 27 → ℂ, z = ∑ r : Fin 27, z r • Pi.single r 1 := fun z ↦ by
    ext r; simp [Pi.single_apply]
  have hlin_sum1 : ∀ (s : Finset (Fin 27)) (f : Fin 27 → Fin 27 → ℂ) (y z : Fin 27 → ℂ),
      e6CubicC (∑ r ∈ s, f r) y z = ∑ r ∈ s, e6CubicC (f r) y z := fun s f y z ↦ by
    induction s using Finset.induction_on with
    | empty => unfold e6CubicC; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, (e6CubicC_lin1 _ _ y z 1).1,
        Finset.sum_insert ha, ih]
  have hlin_sum2 : ∀ (x : Fin 27 → ℂ) (s : Finset (Fin 27)) (f : Fin 27 → Fin 27 → ℂ)
      (z : Fin 27 → ℂ),
      e6CubicC x (∑ r ∈ s, f r) z = ∑ r ∈ s, e6CubicC x (f r) z := fun x s f z ↦ by
    induction s using Finset.induction_on with
    | empty => unfold e6CubicC; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, (e6CubicC_lin2 x _ _ z 1).1,
        Finset.sum_insert ha, ih]
  have hlin_sum3 : ∀ (x y : Fin 27 → ℂ) (s : Finset (Fin 27)) (f : Fin 27 → Fin 27 → ℂ),
      e6CubicC x y (∑ r ∈ s, f r) = ∑ r ∈ s, e6CubicC x y (f r) := fun x y s f ↦ by
    induction s using Finset.induction_on with
    | empty => unfold e6CubicC; simp
    | insert a s ha ih => rw [Finset.sum_insert ha, (e6CubicC_lin3 x y _ _ 1).1,
        Finset.sum_insert ha, ih]
  conv_lhs =>
    rw [hexp_v u, hexp_v v, hexp_v w]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hlin_sum1, hlin_sum1, hlin_sum1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [(e6CubicC_lin1 _ 0 _ _ (u i)).2]
  rw [hlin_sum2, hlin_sum2, hlin_sum2, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
  simp_rw [(e6CubicC_lin2 _ _ 0 _ (v j)).2]
  rw [hlin_sum3, hlin_sum3, hlin_sum3, ← mul_add, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun k _ ↦ ?_, mul_zero]
  rw [(e6CubicC_lin3 _ _ _ 0 (w k)).2, (e6CubicC_lin3 _ _ _ 0 (w k)).2,
    (e6CubicC_lin3 _ _ _ 0 (w k)).2, ← mul_add, ← mul_add, hbasis i j k, mul_zero]

private lemma e6CubicEntry_001_ne_zero : e6CubicEntry 0 0 1 ≠ 0 := by
  have hq5_eq : ⁅AdjointCompactSimpleGroup4D.qE7_2, AdjointCompactSimpleGroup4D.qE6_4⁆ =
      -AdjointCompactSimpleGroup4D.e8BosElem 1 5 +
        AdjointCompactSimpleGroup4D.e8BosElem 2 6 := by
    dsimp [AdjointCompactSimpleGroup4D.qE7_2, AdjointCompactSimpleGroup4D.qE6_4]
    simp only [sub_lie, lie_add, bracket_e8Bos]
    norm_num [e8Bos_swap 5 1, e8Bos_swap 6 2]
  have hq4_u0 : ⁅AdjointCompactSimpleGroup4D.qE6_4,
      AdjointCompactSimpleGroup4D.e8BosElem 0 1⁆ =
      -AdjointCompactSimpleGroup4D.e8BosElem 0 3 := by
    dsimp [AdjointCompactSimpleGroup4D.qE6_4]
    simp only [add_lie, bracket_e8Bos]; norm_num [e8Bos_swap 3 0]
  have hq4_v0 : ⁅AdjointCompactSimpleGroup4D.qE6_4,
      -AdjointCompactSimpleGroup4D.e8BosElem 0 2⁆ =
      AdjointCompactSimpleGroup4D.e8BosElem 0 4 := by
    dsimp [AdjointCompactSimpleGroup4D.qE6_4]
    simp only [lie_neg, add_lie, bracket_e8Bos]; norm_num [e8Bos_swap 4 0]
  have hq5_u1 : ⁅-AdjointCompactSimpleGroup4D.e8BosElem 1 5 +
      AdjointCompactSimpleGroup4D.e8BosElem 2 6,
      AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
        AdjointCompactSimpleGroup4D.e8BosElem 4 5⁆ =
      -AdjointCompactSimpleGroup4D.e8BosElem 1 4 -
        AdjointCompactSimpleGroup4D.e8BosElem 2 3 := by
    simp only [add_lie, neg_lie, lie_sub, bracket_e8Bos]
    norm_num [e8Bos_swap 4 1]
    abel
  have hq5_v1 : ⁅-AdjointCompactSimpleGroup4D.e8BosElem 1 5 +
      AdjointCompactSimpleGroup4D.e8BosElem 2 6,
      AdjointCompactSimpleGroup4D.e8BosElem 3 5 +
        AdjointCompactSimpleGroup4D.e8BosElem 4 6⁆ =
      AdjointCompactSimpleGroup4D.e8BosElem 1 3 -
        AdjointCompactSimpleGroup4D.e8BosElem 2 4 := by
    simp only [add_lie, neg_lie, lie_add, bracket_e8Bos]
    norm_num
    abel
  have hu0 : e6U 0 = AdjointCompactSimpleGroup4D.e8BosElem 0 1 := rfl
  have hv0 : ⁅e6J0, e6U 0⁆ = -AdjointCompactSimpleGroup4D.e8BosElem 0 2 := by
    rw [e6V_eq 0]; simp
  have hu1 : e6U 1 = (1 / Real.sqrt 2) • (AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
      AdjointCompactSimpleGroup4D.e8BosElem 4 5) := by unfold e6U; simp
  have hv1 : ⁅e6J0, e6U 1⁆ = (1 / Real.sqrt 2) • (AdjointCompactSimpleGroup4D.e8BosElem 3 5 +
      AdjointCompactSimpleGroup4D.e8BosElem 4 6) := by rw [e6V_eq 1]; simp
  unfold e6CubicEntry e6HolCubicW
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, e6ActJ, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero,
    hv0, hv1]
  simp only [hu0, hu1, e6R6, hq5_eq, hq4_u0, hq4_v0, lie_smul, hq5_u1, hq5_v1,
    e8Inner_smul_right_ex]
  have b00 : ⁅AdjointCompactSimpleGroup4D.e8BosElem 0 1,
      -AdjointCompactSimpleGroup4D.e8BosElem 0 3⁆ =
      AdjointCompactSimpleGroup4D.e8BosElem 1 3 := by
    rw [lie_neg, bracket_e8Bos]; simp [e8Bos_swap 3 1]
  have b01 : ⁅AdjointCompactSimpleGroup4D.e8BosElem 0 1,
      AdjointCompactSimpleGroup4D.e8BosElem 0 4⁆ =
      -AdjointCompactSimpleGroup4D.e8BosElem 1 4 := by
    rw [bracket_e8Bos]; simp [e8Bos_swap 4 1]
  have b10 : ⁅-AdjointCompactSimpleGroup4D.e8BosElem 0 2,
      -AdjointCompactSimpleGroup4D.e8BosElem 0 3⁆ =
      -AdjointCompactSimpleGroup4D.e8BosElem 2 3 := by
    rw [neg_lie, lie_neg, neg_neg, bracket_e8Bos]; simp [e8Bos_swap 3 2]
  have b11 : ⁅-AdjointCompactSimpleGroup4D.e8BosElem 0 2,
      AdjointCompactSimpleGroup4D.e8BosElem 0 4⁆ =
      AdjointCompactSimpleGroup4D.e8BosElem 2 4 := by
    rw [neg_lie, bracket_e8Bos]; simp [e8Bos_swap 4 2]
  rw [b00, b01, b10, b11]
  set c : ℝ := 1 / Real.sqrt 2 with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  simp only [e8Inner_neg_left_ex, e8Inner_sub_right_ex, e8Inner_neg_right_ex,
    e8Inner_bos_bos_lt_ex 1 3 (by decide), e8Inner_bos_bos_lt_ex 1 4 (by decide),
    e8Inner_bos_bos_lt_ex 2 3 (by decide), e8Inner_bos_bos_lt_ex 2 4 (by decide)]
  intro h0
  have him := congrArg Complex.im h0
  norm_num [Complex.mul_im, Complex.mul_re, pow_succ] at him
  linarith

private noncomputable def e6AmbSubgroup : Subgroup (Matrix.unitaryGroup (Fin 27) ℂ) where
  carrier := {U | ∀ u v w : Fin 27 → ℂ,
    e6CubicC (U.1.mulVec u) (U.1.mulVec v) (U.1.mulVec w) = e6CubicC u v w}
  one_mem' u v w := by simp
  mul_mem' {a b} ha hb u v w := by
    change e6CubicC ((a.1 * b.1).mulVec u) ((a.1 * b.1).mulVec v) ((a.1 * b.1).mulVec w) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha, hb]
  inv_mem' {a} ha u v w := by
    have hmul : a.1 * (a⁻¹ : Matrix.unitaryGroup (Fin 27) ℂ).1 = 1 := by
      change (a * a⁻¹).1 = 1; simp
    have h1 := ha ((a⁻¹).1.mulVec u) ((a⁻¹).1.mulVec v) ((a⁻¹).1.mulVec w)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul,
      Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1.symm

private lemma isClosed_e6AmbSubgroup :
    IsClosed (e6AmbSubgroup : Set (Matrix.unitaryGroup (Fin 27) ℂ)) := by
  have hcont : ∀ u v w : Fin 27 → ℂ,
      Continuous (fun U : Matrix.unitaryGroup (Fin 27) ℂ ↦
        e6CubicC (U.1.mulVec u) (U.1.mulVec v) (U.1.mulVec w)) := fun u v w ↦ by
    unfold e6CubicC
    have hm : ∀ (x : Fin 27 → ℂ) (r : Fin 27),
        Continuous (fun U : Matrix.unitaryGroup (Fin 27) ℂ ↦ U.1.mulVec x r) := fun x r ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun m _ ↦
        (Continuous.matrix_elem continuous_subtype_val r m).mul continuous_const
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      continuous_finsetSum _ fun k _ ↦
        (((hm u i).mul (hm v j)).mul (hm w k)).mul continuous_const
  have heq : (e6AmbSubgroup : Set (Matrix.unitaryGroup (Fin 27) ℂ)) =
      ⋂ u : Fin 27 → ℂ, ⋂ v : Fin 27 → ℂ, ⋂ w : Fin 27 → ℂ,
        {U | e6CubicC (U.1.mulVec u) (U.1.mulVec v) (U.1.mulVec w) = e6CubicC u v w} := by
    ext U; simp [e6AmbSubgroup]
  rw [heq]
  exact isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun w ↦
    isClosed_eq (hcont u v w) continuous_const

private lemma exp_mem_e6AmbSubgroup (x : AdjointCompactSimpleGroup4D.e6Subalgebra) (t : ℝ) :
    expUnitary (t • e6FundRho x) (skew_real_smul t (e6FundRho_skew x)) ∈ e6AmbSubgroup :=
  exp_preserves_trilinearC e6CubicC e6CubicC_lin1 e6CubicC_lin2 e6CubicC_lin3
    (e6CubicC_der x) t

private noncomputable def e6ScBasis :
    Module.Basis (Fin 78) ℝ AdjointCompactSimpleGroup4D.e6Subalgebra :=
  (repAdBasisPkg (by decide : 2 ≤ 27) AdjointCompactSimpleGroup4D.e6Basis
    e6FundRho e6FundRho_skew e6FundRho_lie e6FundRho_irred_and_schur.1).1

private lemma e6ScBasis_spec :
    (∀ i j : Fin 78, frobInner (e6FundRho (e6ScBasis i)) (e6FundRho (e6ScBasis j)) =
      if i = j then 1 else 0) ∧
    (∀ x : AdjointCompactSimpleGroup4D.e6Subalgebra,
      (AdjointCompactSimpleGroup4D.genAdMatR e6ScBasis x)ᵀ =
        -AdjointCompactSimpleGroup4D.genAdMatR e6ScBasis x) :=
  (repAdBasisPkg (by decide : 2 ≤ 27) AdjointCompactSimpleGroup4D.e6Basis
    e6FundRho e6FundRho_skew e6FundRho_lie e6FundRho_irred_and_schur.1).2

/-- **EX3 (`E6ScCompactGroup`):** `E_6^{sc} ≤ SU(27)` (`d = 27`, `|Z| = 3`). That it is simply
connected is classical and is not proved in this file. -/
abbrev E6ScCompactGroup : Type :=
  SimpleRepGroup (by decide : 2 ≤ 27) e6ScBasis e6FundRho e6FundRho_lie
    e6FundRho_irred_and_schur.1 e6AmbSubgroup

instance instCompactSpaceE6Sc : CompactSpace E6ScCompactGroup :=
  isCompact_iff_compactSpace.mp
    (isClosed_repSubgroup (by decide : 2 ≤ 27) e6ScBasis e6FundRho e6FundRho_lie
      e6FundRho_irred_and_schur.1 e6AmbSubgroup isClosed_e6AmbSubgroup).isCompact

/-- Exact center cardinality `Nat.card (Subgroup.center E6ScCompactGroup) = 3`. -/
theorem e6ScCompactGroup_center_card : Nat.card (Subgroup.center E6ScCompactGroup) = 3 := by
  let ω : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
  have hω3 : ω ^ 3 = 1 := by
    dsimp [ω]; rw [← Complex.exp_nat_mul]
    have heq : (3 : ℕ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_two_pi_mul_I]
  have hω_im : 0 < ω.im := by
    dsimp [ω]; rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hω_ne1 : ω ≠ 1 := fun h ↦ by rw [h, Complex.one_im] at hω_im; exact lt_irrefl 0 hω_im
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    have h1 : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hcube_roots : ∀ c : ℂ, c ^ 3 = 1 → c = 1 ∨ c = ω ∨ c = ω ^ 2 := fun c hc3 ↦ by
    have hfac : (c - 1) * (c - ω) * (c - ω ^ 2) = 0 := by
      have hid : (c - 1) * (c - ω) * (c - ω ^ 2) =
          (c ^ 3 - 1) - (1 + ω + ω ^ 2) * c ^ 2 +
            ω * (1 + ω + ω ^ 2) * c + (1 - ω ^ 3) := by ring
      rw [hid, hc3, hω_sum, hω3]; ring
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  let g_ω : E6ScCompactGroup :=
    repExp (by decide : 2 ≤ 27) e6ScBasis e6FundRho e6FundRho_skew e6FundRho_trace_zero
      e6FundRho_lie e6FundRho_irred_and_schur.1 e6AmbSubgroup exp_mem_e6AmbSubgroup
      e6J6Gen (-4 * Real.pi / 3)
  have hg_ω_mat : g_ω.1.1 = ω • (1 : Matrix (Fin 27) (Fin 27) ℂ) := by
    change NormedSpace.exp ((-4 * Real.pi / 3 : ℝ) • e6FundRho e6J6Gen) = _
    rw [e6FundRho_j6_eq_diagonal, exp_smul_diagonal_ex]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, e6J6Eig]
      split_ifs with h0 h1 h2
      · dsimp [ω]
        have heq : ((-4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
            (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) - 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [heq, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      · dsimp [ω]
        have heq : ((-4 * Real.pi / 3 : ℝ) : ℂ) * (-2 * Complex.I) =
            (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      · dsimp [ω]
        have heq : ((-4 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
            (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) - 2 * Real.pi * Complex.I := by
          push_cast; ring
        rw [heq, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      · dsimp [ω]; congr 1; push_cast; ring
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hpow_cent : ∀ r : Fin 3, g_ω ^ r.val ∈ Subgroup.center E6ScCompactGroup := fun r ↦ by
    rw [Subgroup.mem_center_iff]; intro h
    apply Subtype.ext; apply Subtype.ext
    have hp : (g_ω ^ r.val).1.1 = (ω ^ r.val) • (1 : Matrix (Fin 27) (Fin 27) ℂ) := by
      fin_cases r
      · simp
      · simpa [pow_one] using hg_ω_mat
      · change (g_ω ^ 2).1.1 = (ω ^ 2) • 1
        rw [sq]
        change g_ω.1.1 * g_ω.1.1 = (ω ^ 2) • 1
        rw [hg_ω_mat, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Matrix.one_mul,
          sq]
    change h.1.1 * (g_ω ^ r.val).1.1 = (g_ω ^ r.val).1.1 * h.1.1
    rw [hp, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, Matrix.one_mul]
  let phi : Fin 3 → Subgroup.center E6ScCompactGroup := fun r ↦ ⟨g_ω ^ r.val, hpow_cent r⟩
  have hφ_inj : Function.Injective phi := fun a b hab ↦ by
    have hm := congrArg (fun z : Subgroup.center E6ScCompactGroup ↦ z.1.1.1 0 0) hab
    have hval : ∀ r : Fin 3, (phi r).1.1.1 0 0 = ω ^ r.val := fun r ↦ by
      fin_cases r
      · simp [phi]
      · simp [phi, pow_one, hg_ω_mat]
      · change (g_ω ^ 2).1.1 0 0 = ω ^ 2
        rw [sq]
        change (g_ω.1.1 * g_ω.1.1) 0 0 = ω ^ 2
        rw [hg_ω_mat, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Matrix.one_mul]
        simp [sq]
    rw [hval a, hval b] at hm
    have hω_ne0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hω2_ne1 : ω ^ 2 ≠ 1 := fun h2 ↦ by
      have h1 : ω = 1 := by
        calc ω = ω ^ 3 / ω ^ 2 := by field_simp [hω_ne0]
          _ = 1 := by rw [hω3, h2, div_one]
      exact hω_ne1 h1
    have hω2_neω : ω ^ 2 ≠ ω := fun h2 ↦ hω_ne1 (mul_right_cancel₀ hω_ne0 (by
      calc ω * ω = ω ^ 2 := (sq ω).symm
        _ = 1 * ω := by rw [h2, one_mul]))
    fin_cases a <;> fin_cases b <;> simp only [pow_zero, pow_one] at hm
    · rfl
    · exact absurd hm.symm hω_ne1
    · exact absurd hm.symm hω2_ne1
    · exact absurd hm hω_ne1
    · rfl
    · exact absurd hm.symm hω2_neω
    · exact absurd hm hω2_ne1
    · exact absurd hm hω2_neω
    · rfl
  have hφ_surj : Function.Surjective phi := by
    rintro ⟨g, hg⟩
    obtain ⟨c, _, hsc⟩ := (repCoverHom_ker_eq_center_and_scalar (by decide) (by decide)
      (by decide : 2 ≤ 27) e6ScBasis e6FundRho e6ScBasis_spec.1 e6ScBasis_spec.2
      e6FundRho_skew e6FundRho_trace_zero e6FundRho_lie e6FundRho_irred_and_schur.1
      e6FundRho_irred_and_schur.2 e6AmbSubgroup exp_mem_e6AmbSubgroup).2 g hg
    rcases g.2 with ⟨w, _, hw⟩
    have hc3 : c ^ 3 = 1 := by
      let e0 : Fin 27 → ℂ := Pi.single 0 1
      let e1 : Fin 27 → ℂ := Pi.single 1 1
      have hpres : e6CubicC (g.1.1.mulVec e0) (g.1.1.mulVec e0) (g.1.1.mulVec e1) =
          e6CubicC e0 e0 e1 := by
        have hg_eq : g.1.1 = w.1.1 := by rw [← hw]; rfl
        rw [hg_eq]; exact w.2.1 e0 e0 e1
      rw [hsc, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        (e6CubicC_lin1 _ 0 _ _ c).2, (e6CubicC_lin2 _ _ 0 _ c).2,
        (e6CubicC_lin3 _ _ _ 0 c).2] at hpres
      have hval : e6CubicC e0 e0 e1 = e6CubicEntry 0 0 1 := by
        unfold e6CubicC
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · rw [Finset.sum_eq_single 1]
            · simp [e0, e1]
            · intro k _ hk; simp [e1, hk]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro j _ hj; exact Finset.sum_eq_zero fun _ _ ↦ by
              simp [e0, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [e0, Pi.single_apply, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hval] at hpres
      have hsub : (c ^ 3 - 1) * e6CubicEntry 0 0 1 = 0 := by linear_combination hpres
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right e6CubicEntry_001_ne_zero)
    rcases hcube_roots c hc3 with rfl | rfl | rfl
    · refine ⟨0, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      change (1 : Matrix (Fin 27) (Fin 27) ℂ) = g.1.1; rw [hsc, one_smul]
    · refine ⟨1, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      change (g_ω ^ 1).1.1 = g.1.1; rw [pow_one, hg_ω_mat, hsc]
    · refine ⟨2, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      change (g_ω ^ 2).1.1 = g.1.1
      rw [sq]
      change g_ω.1.1 * g_ω.1.1 = g.1.1
      rw [hg_ω_mat, hsc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        Matrix.one_mul, sq]
  rw [← Nat.card_congr (Equiv.ofBijective phi ⟨hφ_inj, hφ_surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- `IsCompactConnectedSimpleLieGroup` witness for `E6ScCompactGroup` (`d = 27`, `|Z| = 3`). -/
noncomputable def e6ScIsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup E6ScCompactGroup :=
  simpleRepIsCompactConnectedSimpleLieGroup (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl : 2 ≤ 27)
    e6ScBasis e6FundRho e6ScBasis_spec.1 e6ScBasis_spec.2 e6FundRho_skew
    e6FundRho_trace_zero e6FundRho_lie e6FundRho_irred_and_schur.1 e6FundRho_irred_and_schur.2
    e6AmbSubgroup isClosed_e6AmbSubgroup exp_mem_e6AmbSubgroup
    CompactSimpleGaugeFamily.e6Sc.toCentralQuotientDatum e6ScCompactGroup_center_card

/-- Faithful `27`-dimensional gauge carrier `FaithfulGaugeCarrier E6ScCompactGroup 27`. -/
noncomputable def e6ScFaithfulGaugeCarrier : FaithfulGaugeCarrier E6ScCompactGroup 27 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup e6ScIsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- Exact intrinsic Lie dimension `simpleLieDim e6ScIsCompactConnectedSimpleLieGroup = 78`. -/
theorem simpleLieDim_e6Sc_eq : simpleLieDim e6ScIsCompactConnectedSimpleLieGroup = 78 :=
  simpleLieDim_simpleRep_eq (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl : 2 ≤ 27)
    e6ScBasis e6FundRho e6ScBasis_spec.1 e6ScBasis_spec.2 e6FundRho_skew
    e6FundRho_trace_zero e6FundRho_lie e6FundRho_irred_and_schur.1 e6FundRho_irred_and_schur.2
    e6AmbSubgroup isClosed_e6AmbSubgroup exp_mem_e6AmbSubgroup
    CompactSimpleGaugeFamily.e6Sc.toCentralQuotientDatum e6ScCompactGroup_center_card

/-- Sharp `β ^ 624 * exp (-(β *
  δ))` four-dimensional even-box Wilson plaquette bound for `E_6^{sc}`. -/
theorem e6Sc_plaquette_largeField_evenBox :
    8 * simpleLieDim e6ScIsCompactConnectedSimpleLieGroup = 624 ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D E6ScCompactGroup e6ScIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ 27 - e6ScIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 624 * Real.exp (-(β * δ)) := by
  have hdim := simpleLieDim_e6Sc_eq
  refine ⟨by rw [hdim], ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox e6ScIsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb; exact hb

/-- The adjoint group `E6AdCompactGroup` (`|Z| = 1`), the image of `E6ScCompactGroup` under
`e6Cover`, whose kernel has three elements. -/
abbrev E6AdCompactGroup : Type :=
  AdjointCompactSimpleGroup4D.AdjointCompactGroup e6ScBasis

/-- `IsCompactConnectedSimpleLieGroup` witness for `E6AdCompactGroup` (`d = 78`, `|Z| = 1`). -/
noncomputable def e6AdIsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup E6AdCompactGroup :=
  AdjointCompactSimpleGroup4D.adjointIsCompactConnectedSimpleLieGroup e6ScBasis
    (by decide) (by decide) e6ScBasis_spec.2 LieAlgebra.IsSimple.eq_bot_or_eq_top
    (simple_nonabelian e6ScBasis (by decide))
    CompactSimpleGaugeFamily.e6Ad.toCentralQuotientDatum rfl

/-- Faithful `78`-dimensional gauge carrier `FaithfulGaugeCarrier E6AdCompactGroup 78`. -/
noncomputable def e6AdFaithfulGaugeCarrier : FaithfulGaugeCarrier E6AdCompactGroup 78 :=
  AdjointCompactSimpleGroup4D.adjointFaithfulGaugeCarrier e6ScBasis
    (by decide) (by decide) e6ScBasis_spec.2 LieAlgebra.IsSimple.eq_bot_or_eq_top
    (simple_nonabelian e6ScBasis (by decide))
    CompactSimpleGaugeFamily.e6Ad.toCentralQuotientDatum rfl

/-- Exact intrinsic Lie dimension `simpleLieDim e6AdIsCompactConnectedSimpleLieGroup = 78`. -/
theorem simpleLieDim_e6Ad_eq : simpleLieDim e6AdIsCompactConnectedSimpleLieGroup = 78 :=
  AdjointCompactSimpleGroup4D.simpleLieDim_adjoint_eq e6ScBasis
    (by decide) (by decide) e6ScBasis_spec.2 LieAlgebra.IsSimple.eq_bot_or_eq_top
    (simple_nonabelian e6ScBasis (by decide))
    CompactSimpleGaugeFamily.e6Ad.toCentralQuotientDatum rfl

/-- Sharp `β ^ 624 * exp (-(β *
  δ))` four-dimensional even-box Wilson plaquette bound for `E_6^{ad}`. -/
theorem e6Ad_plaquette_largeField_evenBox :
    8 * simpleLieDim e6AdIsCompactConnectedSimpleLieGroup = 624 ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D E6AdCompactGroup e6AdIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ 78 - e6AdIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 624 * Real.exp (-(β * δ)) := by
  have hdim := simpleLieDim_e6Ad_eq
  refine ⟨by rw [hdim], ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox e6AdIsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb; exact hb

/-- Canonical central triple cover `e6Cover : E6ScCompactGroup →* E6AdCompactGroup`. -/
noncomputable def e6Cover : E6ScCompactGroup →* E6AdCompactGroup :=
  repCoverHom (by decide : 2 ≤ 27) e6ScBasis e6FundRho e6ScBasis_spec.1 e6FundRho_lie
    e6FundRho_irred_and_schur.1 e6AmbSubgroup

theorem e6Cover_continuous : Continuous e6Cover :=
  continuous_repCoverHom (by decide : 2 ≤ 27) e6ScBasis e6FundRho e6ScBasis_spec.1 e6FundRho_lie
    e6FundRho_irred_and_schur.1 e6AmbSubgroup

theorem e6Cover_surjective : Function.Surjective e6Cover :=
  surjective_repCoverHom (by decide) (by decide) (by decide : 2 ≤ 27) e6ScBasis e6FundRho
    e6ScBasis_spec.1 e6ScBasis_spec.2 e6FundRho_skew e6FundRho_trace_zero e6FundRho_lie
    e6FundRho_irred_and_schur.1 e6AmbSubgroup exp_mem_e6AmbSubgroup

theorem e6Cover_ker_le_center : e6Cover.ker ≤ Subgroup.center E6ScCompactGroup :=
  (repCoverHom_ker_eq_center_and_scalar (by decide) (by decide) (by decide : 2 ≤ 27)
    e6ScBasis e6FundRho e6ScBasis_spec.1 e6ScBasis_spec.2 e6FundRho_skew e6FundRho_trace_zero
    e6FundRho_lie e6FundRho_irred_and_schur.1 e6FundRho_irred_and_schur.2 e6AmbSubgroup
    exp_mem_e6AmbSubgroup).1.le

theorem e6Cover_ker_card : Nat.card e6Cover.ker = 3 := by
  have heq := (repCoverHom_ker_eq_center_and_scalar (by decide) (by decide) (by decide : 2 ≤ 27)
    e6ScBasis e6FundRho e6ScBasis_spec.1 e6ScBasis_spec.2 e6FundRho_skew e6FundRho_trace_zero
    e6FundRho_lie e6FundRho_irred_and_schur.1 e6FundRho_irred_and_schur.2 e6AmbSubgroup
    exp_mem_e6AmbSubgroup).1
  rw [show e6Cover.ker = Subgroup.center E6ScCompactGroup from heq]
  exact e6ScCompactGroup_center_card

theorem e6Cover_probHaar :
    Measure.map e6Cover (probHaar E6ScCompactGroup) = probHaar E6AdCompactGroup :=
  exProbHaar_map_of_surjective e6Cover e6Cover_continuous e6Cover_surjective

end E6Section
/-!
## Section 5 (`EX4`): `E_7^{sc} ≤ SU(56)` (`|Z| = 2`) & Its Two-to-One Map onto `E_7^{ad}`
-/

section E7Section

private abbrev e7J0 : E8Compact := AdjointCompactSimpleGroup4D.qE7_1
private abbrev e7K0 : E8Compact := AdjointCompactSimpleGroup4D.qE7_2

private lemma e7J0_comm (x : AdjointCompactSimpleGroup4D.e7Subalgebra) : ⁅e7J0, x.1⁆ = 0 :=
  x.2 _ (by simp)

private lemma e7K0_comm (x : AdjointCompactSimpleGroup4D.e7Subalgebra) : ⁅e7K0, x.1⁆ = 0 :=
  x.2 _ (by simp)

private lemma e7Oct_certs :
    (∀ v : Fin 8, (octPairIntEx 3 4 + octPairIntEx 5 6) v 4 = if v.val = 5 then -4 else 0) ∧
    (∀ v : Fin 8, (octPairIntEx 3 4 + octPairIntEx 5 6) v 5 = if v.val = 4 then 4 else 0) ∧
    (∀ v : Fin 8, (octPairIntEx 3 4 + octPairIntEx 5 6) v 6 = if v.val = 7 then -4 else 0) ∧
    (∀ v : Fin 8, (octPairIntEx 3 4 + octPairIntEx 5 6) v 7 = if v.val = 6 then 4 else 0) ∧
    (∀ v : Fin 8, (octPairIntEx 3 5 - octPairIntEx 4 6) v 4 = if v.val = 6 then -4 else 0) ∧
    (∀ v : Fin 8, (octPairIntEx 3 5 - octPairIntEx 4 6) v 5 = if v.val = 7 then 4 else 0) ∧
    (∀ v : Fin 8, (octPairIntEx 3 5 - octPairIntEx 4 6) v 6 = if v.val = 4 then 4 else 0) ∧
    (∀ v : Fin 8, (octPairIntEx 3 5 - octPairIntEx 4 6) v 7 = if v.val = 5 then -4 else 0) ∧
    (∀ u : Fin 8, 4 ≤ u.val → ∀ v : Fin 8, (octPairIntEx 3 4 - octPairIntEx 5 6) v u = 0) ∧
    (∀ v : Fin 8, octPairIntEx 1 2 v 4 = if v.val = 5 then 2 else 0) ∧
    (∀ v : Fin 8, octPairIntEx 1 2 v 5 = if v.val = 4 then -2 else 0) ∧
    (∀ v : Fin 8, octPairIntEx 1 2 v 6 = if v.val = 7 then -2 else 0) ∧
    (∀ v : Fin 8, octPairIntEx 1 2 v 7 = if v.val = 6 then 2 else 0) := by
  decide +kernel

private def e7PosIdx (m : Fin 12) : Fin 16 :=
  if m.val < 3 then ⟨m.val, by omega⟩ else ⟨m.val + 4, by omega⟩

private lemma e7PosIdx_outside (m : Fin 12) :
    (e7PosIdx m).val < 3 ∨ 7 ≤ (e7PosIdx m).val := by
  unfold e7PosIdx; split_ifs <;> [exact Or.inl (by dsimp; omega); exact Or.inr (by dsimp; omega)]

private lemma e7PosIdx_injective : Function.Injective e7PosIdx := by
  intro a b hab
  unfold e7PosIdx at hab
  split_ifs at hab with ha hb hb'
  · exact Fin.ext (by have h' := congrArg Fin.val hab; exact h')
  · have := congrArg Fin.val hab; dsimp at this; omega
  · have := congrArg Fin.val hab; dsimp at this; omega
  · have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)

private def e7U (k : Fin 56) : E8Compact :=
  if h1 : k.val < 12 then
    AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx ⟨k.val, h1⟩) 3
  else if h2 : k.val < 24 then
    AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx ⟨k.val - 12, by omega⟩) 5
  else if h3 : k.val < 40 then
    AdjointCompactSimpleGroup4D.e8SpinElem (4, ⟨k.val - 24, by omega⟩)
  else
    AdjointCompactSimpleGroup4D.e8SpinElem (6, ⟨k.val - 40, by omega⟩)

private lemma lie_pair_spin_single {a₁ b₁ a₂ b₂ : Fin 7} {c d_out : ℤ} {u u' : Fin 8} (s : Fin 16)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂)
    (hcert : ∀ v : Fin 8,
      (octPairIntEx a₁ b₁ + c • octPairIntEx a₂ b₂) v u = if v.val = u'.val then d_out else 0) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem ⟨a₁.val, by omega⟩ ⟨b₁.val, by omega⟩ +
        (c : ℝ) • AdjointCompactSimpleGroup4D.e8BosElem ⟨a₂.val, by omega⟩ ⟨b₂.val, by omega⟩,
      AdjointCompactSimpleGroup4D.e8SpinElem (u, s)⁆ =
      ((1 / 4 : ℝ) * (d_out : ℝ)) • AdjointCompactSimpleGroup4D.e8SpinElem (u', s) := by
  have ne1 : (⟨a₁.val, by omega⟩ : Fin 16) ≠ ⟨b₁.val, by omega⟩ :=
    fun h ↦ h1 (Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h))
  have ne2 : (⟨a₂.val, by omega⟩ : Fin 16) ≠ ⟨b₂.val, by omega⟩ :=
    fun h ↦ h2 (Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h))
  rw [add_lie, smul_lie, bracket_e8Bos_spin ne1, bracket_e8Bos_spin ne2]
  apply E8Compact.ext; apply Prod.ext; · simp [AdjointCompactSimpleGroup4D.e8SpinElem]
  · ext ⟨v, t⟩
    simp only [e8Compact_add_val, e8Compact_smul_val, Prod.snd_add, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, AdjointCompactSimpleGroup4D.e8SpinElem]
    rw [e8SpinorGen_lt7_lt7_ex a₁.isLt b₁.isLt v u t s,
        e8SpinorGen_lt7_lt7_ex a₂.isLt b₂.isLt v u t s]
    simp only [Fin.eta]
    have hv := congrArg (Int.cast : ℤ → ℝ) (hcert v)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul] at hv
    by_cases hts : t = s
    · subst hts
      by_cases hvu : v = u'
      · subst hvu
        rw [ite_eq_left rfl] at hv
        simp only [↓reduceIte, mul_one, Pi.single_eq_same]
        linear_combination (1 / 4 : ℝ) * hv
      · have hvn : v.val ≠ u'.val := fun h ↦ hvu (Fin.ext h)
        have hne : (v, t) ≠ (u', t) := fun h ↦ hvu (Prod.mk.inj h).1
        rw [ite_eq_right hvn, Int.cast_zero] at hv
        simp only [↓reduceIte, mul_one, Pi.single_eq_of_ne hne, mul_zero]
        linear_combination (1 / 4 : ℝ) * hv
    · simp [hts]

private lemma e7V_eq (k : Fin 56) :
    ⁅e7J0, e7U k⁆ =
      if h1 : k.val < 12 then
        -AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx ⟨k.val, h1⟩) 4
      else if h2 : k.val < 24 then
        -AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx ⟨k.val - 12, by omega⟩) 6
      else if h3 : k.val < 40 then
        -AdjointCompactSimpleGroup4D.e8SpinElem (5, ⟨k.val - 24, by omega⟩)
      else
        -AdjointCompactSimpleGroup4D.e8SpinElem (7, ⟨k.val - 40, by omega⟩) := by
  unfold e7U
  split_ifs with h1 h2 h3
  · set p := e7PosIdx ⟨k.val, h1⟩
    have hp := e7PosIdx_outside ⟨k.val, h1⟩
    have hp3 : p ≠ 3 := by rcases hp with h | h <;> omega
    have hp4 : p ≠ 4 := by rcases hp with h | h <;> omega
    have hp5 : p ≠ 5 := by rcases hp with h | h <;> omega
    have hp6 : p ≠ 6 := by rcases hp with h | h <;> omega
    dsimp [e7J0, AdjointCompactSimpleGroup4D.qE7_1]
    rw [add_lie, lie_e8Bos_disjoint hp6.symm hp5.symm (by decide) (by decide), add_zero,
      bracket_e8Bos]
    simp [hp3.symm, hp4.symm, e8Bos_swap 4 p]
  · set p := e7PosIdx ⟨k.val - 12, by omega⟩
    have hp := e7PosIdx_outside ⟨k.val - 12, by omega⟩
    have hp3 : p ≠ 3 := by rcases hp with h | h <;> omega
    have hp4 : p ≠ 4 := by rcases hp with h | h <;> omega
    have hp5 : p ≠ 5 := by rcases hp with h | h <;> omega
    have hp6 : p ≠ 6 := by rcases hp with h | h <;> omega
    dsimp [e7J0, AdjointCompactSimpleGroup4D.qE7_1]
    rw [add_lie, lie_e8Bos_disjoint hp4.symm hp3.symm (by decide) (by decide), zero_add,
      bracket_e8Bos]
    simp [hp5.symm, hp6.symm, e8Bos_swap 6 p]
  · have h := lie_pair_spin_single (a₁ := 3) (b₁ := 4) (a₂ := 5) (b₂ := 6) (c := 1) (d_out := -4)
      (u := 4) (u' := 5) ⟨k.val - 24, by omega⟩ (by decide) (by decide)
      (fun v ↦ by simpa using e7Oct_certs.1 v)
    simp only [Int.cast_one, one_smul] at h
    rw [show ((1 / 4 : ℝ) * ((-4 : ℤ) : ℝ)) = -1 by norm_num, neg_one_smul] at h
    exact h
  · have h := lie_pair_spin_single (a₁ := 3) (b₁ := 4) (a₂ := 5) (b₂ := 6) (c := 1) (d_out := -4)
      (u := 6) (u' := 7) ⟨k.val - 40, by omega⟩ (by decide) (by decide)
      (fun v ↦ by simpa using e7Oct_certs.2.2.1 v)
    simp only [Int.cast_one, one_smul] at h
    rw [show ((1 / 4 : ℝ) * ((-4 : ℤ) : ℝ)) = -1 by norm_num, neg_one_smul] at h
    exact h

private lemma e7U_mem_subspace (k : Fin 56) : e7U k ∈ cpxSubspace e7J0 := by
  change ⁅e7J0, ⁅e7J0, e7U k⁆⁆ = -e7U k
  rw [e7V_eq k]; unfold e7U
  split_ifs with h1 h2 h3
  · set p := e7PosIdx ⟨k.val, h1⟩
    have hp := e7PosIdx_outside ⟨k.val, h1⟩
    have hp3 : p ≠ 3 := by rcases hp with h | h <;> omega
    have hp4 : p ≠ 4 := by rcases hp with h | h <;> omega
    have hp5 : p ≠ 5 := by rcases hp with h | h <;> omega
    have hp6 : p ≠ 6 := by rcases hp with h | h <;> omega
    dsimp [e7J0, AdjointCompactSimpleGroup4D.qE7_1]
    rw [lie_neg, add_lie, lie_e8Bos_disjoint hp6.symm hp5.symm (by decide) (by decide),
      add_zero, bracket_e8Bos]
    simp [hp3.symm, hp4.symm, e8Bos_swap 3 p]
  · set p := e7PosIdx ⟨k.val - 12, by omega⟩
    have hp := e7PosIdx_outside ⟨k.val - 12, by omega⟩
    have hp3 : p ≠ 3 := by rcases hp with h | h <;> omega
    have hp4 : p ≠ 4 := by rcases hp with h | h <;> omega
    have hp5 : p ≠ 5 := by rcases hp with h | h <;> omega
    have hp6 : p ≠ 6 := by rcases hp with h | h <;> omega
    dsimp [e7J0, AdjointCompactSimpleGroup4D.qE7_1]
    rw [lie_neg, add_lie, lie_e8Bos_disjoint hp4.symm hp3.symm (by decide) (by decide),
      zero_add, bracket_e8Bos]
    simp [hp5.symm, hp6.symm, e8Bos_swap 5 p]
  · rw [lie_neg]
    have h := lie_pair_spin_single (a₁ := 3) (b₁ := 4) (a₂ := 5) (b₂ := 6) (c := 1) (d_out := 4)
      (u := 5) (u' := 4) ⟨k.val - 24, by omega⟩ (by decide) (by decide)
      (fun v ↦ by simpa using e7Oct_certs.2.1 v)
    simp only [Int.cast_one, one_smul] at h
    rw [show ((1 / 4 : ℝ) * ((4 : ℤ) : ℝ)) = 1 by norm_num, one_smul] at h
    have h' : ⁅e7J0, AdjointCompactSimpleGroup4D.e8SpinElem (5, ⟨k.val - 24, by omega⟩)⁆ =
        AdjointCompactSimpleGroup4D.e8SpinElem (4, ⟨k.val - 24, by omega⟩) := h
    rw [h']
  · rw [lie_neg]
    have h := lie_pair_spin_single (a₁ := 3) (b₁ := 4) (a₂ := 5) (b₂ := 6) (c := 1) (d_out := 4)
      (u := 7) (u' := 6) ⟨k.val - 40, by omega⟩ (by decide) (by decide)
      (fun v ↦ by simpa using e7Oct_certs.2.2.2.1 v)
    simp only [Int.cast_one, one_smul] at h
    rw [show ((1 / 4 : ℝ) * ((4 : ℤ) : ℝ)) = 1 by norm_num, one_smul] at h
    have h' : ⁅e7J0, AdjointCompactSimpleGroup4D.e8SpinElem (7, ⟨k.val - 40, by omega⟩)⁆ =
        AdjointCompactSimpleGroup4D.e8SpinElem (6, ⟨k.val - 40, by omega⟩) := h
    rw [h']

private lemma e8Inner_bos_bos_ex {a b c d : Fin 16} (hab : a ≠ b) :
    e8Inner (AdjointCompactSimpleGroup4D.e8BosElem a b)
      (AdjointCompactSimpleGroup4D.e8BosElem c d) =
      if a = c ∧ b = d then 1 else if a = d ∧ b = c then -1 else 0 := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [e8Inner_bos_bos_lt_ex a b hlt]
    by_cases h1 : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hab, Ne.symm hab]
    · by_cases h2 : a = d ∧ b = c
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hab, Ne.symm hab]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2, sub_self]
  · exact absurd rfl hab
  · rw [e8Bos_swap b a, e8Inner_neg_left_ex, e8Inner_bos_bos_lt_ex b a hgt]
    by_cases h1 : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hab, Ne.symm hab]
    · by_cases h2 : a = d ∧ b = c
      · obtain ⟨rfl, rfl⟩ := h2
        simp [hab, Ne.symm hab]
      · have n1 : ¬ (b = c ∧ a = d) := fun ⟨hc, hd⟩ ↦ h2 ⟨hd, hc⟩
        have n2 : ¬ (b = d ∧ a = c) := fun ⟨hd, hc⟩ ↦ h1 ⟨hc, hd⟩
        rw [ite_eq_right n1, ite_eq_right n2, ite_eq_right h1, ite_eq_right h2, sub_self,
          neg_zero]

private lemma e7U_eq0 {k : Fin 56} (h : k.val < 12) :
    e7U k = AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx ⟨k.val, h⟩) 3 := by
  unfold e7U; simp only [h, ↓reduceDIte]

private lemma e7U_eq1 {k : Fin 56} (h1 : ¬ k.val < 12) (h2 : k.val < 24) :
    e7U k = AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx ⟨k.val - 12, by omega⟩) 5 := by
  unfold e7U; simp only [h1, h2, ↓reduceDIte]

private lemma e7U_eq2 {k : Fin 56} (h2 : ¬ k.val < 24) (h3 : k.val < 40) :
    e7U k = AdjointCompactSimpleGroup4D.e8SpinElem (4, ⟨k.val - 24, by omega⟩) := by
  have h1 : ¬ k.val < 12 := by omega
  unfold e7U; simp only [h1, h2, h3, ↓reduceDIte]

private lemma e7U_eq3 {k : Fin 56} (h3 : ¬ k.val < 40) :
    e7U k = AdjointCompactSimpleGroup4D.e8SpinElem (6, ⟨k.val - 40, by omega⟩) := by
  have h1 : ¬ k.val < 12 := by omega
  have h2 : ¬ k.val < 24 := by omega
  unfold e7U; simp only [h1, h2, h3, ↓reduceDIte]

private lemma e7U_orthonormal (i j : Fin 56) :
    e8Inner (e7U i) (e7U j) = if i = j then 1 else 0 := by
  have hp_ne : ∀ (m : Fin 12) (q : Fin 16), 3 ≤ q.val → q.val ≤ 6 → e7PosIdx m ≠ q := by
    intro m q hq1 hq2
    rcases e7PosIdx_outside m with h | h <;> omega
  have hcase : ∀ k : Fin 56, k.val < 12 ∨ (¬ k.val < 12 ∧ k.val < 24) ∨
      (¬ k.val < 24 ∧ k.val < 40) ∨ ¬ k.val < 40 := fun k ↦ by omega
  rcases hcase i with hi | ⟨hi1, hi2⟩ | ⟨hi2, hi3⟩ | hi3 <;>
    rcases hcase j with hj | ⟨hj1, hj2⟩ | ⟨hj2, hj3⟩ | hj3
  · rw [e7U_eq0 hi, e7U_eq0 hj, e8Inner_bos_bos_ex (hp_ne _ 3 (by decide) (by decide))]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e7PosIdx ⟨i.val, hi⟩ ≠ e7PosIdx ⟨j.val, hj⟩ := fun h ↦ hij (Fin.ext (by
        have h' := congrArg Fin.val (e7PosIdx_injective h)
        exact h'))
      simp [hij, hne, hp_ne _ 3 (by decide) (by decide)]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq0 hi, e7U_eq1 hj1 hj2, e8Inner_bos_bos_ex (hp_ne _ 3 (by decide) (by decide))]
    simp [hij, hp_ne _ 5 (by decide) (by decide)]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq0 hi, e7U_eq2 hj2 hj3, e8Inner_bos_spin_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq0 hi, e7U_eq3 hj3, e8Inner_bos_spin_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq1 hi1 hi2, e7U_eq0 hj, e8Inner_bos_bos_ex (hp_ne _ 5 (by decide) (by decide))]
    simp [hij, hp_ne _ 3 (by decide) (by decide)]
  · rw [e7U_eq1 hi1 hi2, e7U_eq1 hj1 hj2,
      e8Inner_bos_bos_ex (hp_ne _ 5 (by decide) (by decide))]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : e7PosIdx ⟨i.val - 12, by omega⟩ ≠ e7PosIdx ⟨j.val - 12, by omega⟩ :=
        fun h ↦ by
          have hv := congrArg Fin.val (e7PosIdx_injective h)
          change i.val - 12 = j.val - 12 at hv
          exact hij (Fin.ext (by omega))
      simp [hij, hne, hp_ne _ 5 (by decide) (by decide)]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq1 hi1 hi2, e7U_eq2 hj2 hj3, e8Inner_bos_spin_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq1 hi1 hi2, e7U_eq3 hj3, e8Inner_bos_spin_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq2 hi2 hi3, e7U_eq0 hj, e8Inner_spin_bos_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq2 hi2 hi3, e7U_eq1 hj1 hj2, e8Inner_spin_bos_ex]
    simp [hij]
  · rw [e7U_eq2 hi2 hi3, e7U_eq2 hj2 hj3, e8Inner_spin_spin_ex]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ((4 : Fin 8), (⟨i.val - 24, by omega⟩ : Fin 16)) ≠
          (4, ⟨j.val - 24, by omega⟩) := fun h ↦ by
        have h2 := congrArg (fun q : Fin 8 × Fin 16 ↦ q.2.val) h
        change i.val - 24 = j.val - 24 at h2
        exact hij (Fin.ext (by omega))
      rw [ite_eq_right hne, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq2 hi2 hi3, e7U_eq3 hj3, e8Inner_spin_spin_ex]
    have hne : ((4 : Fin 8), (⟨i.val - 24, by omega⟩ : Fin 16)) ≠
        (6, ⟨j.val - 40, by omega⟩) := fun h ↦ by
      have h1 := congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h
      change 4 = 6 at h1; omega
    rw [ite_eq_right hne, ite_eq_right hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq3 hi3, e7U_eq0 hj, e8Inner_spin_bos_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq3 hi3, e7U_eq1 hj1 hj2, e8Inner_spin_bos_ex]
    simp [hij]
  · have hij : i ≠ j := fun h ↦ by subst h; omega
    rw [e7U_eq3 hi3, e7U_eq2 hj2 hj3, e8Inner_spin_spin_ex]
    have hne : ((6 : Fin 8), (⟨i.val - 40, by omega⟩ : Fin 16)) ≠
        (4, ⟨j.val - 24, by omega⟩) := fun h ↦ by
      have h1 := congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h
      change 6 = 4 at h1; omega
    rw [ite_eq_right hne, ite_eq_right hij]
  · rw [e7U_eq3 hi3, e7U_eq3 hj3, e8Inner_spin_spin_ex]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ((6 : Fin 8), (⟨i.val - 40, by omega⟩ : Fin 16)) ≠
          (6, ⟨j.val - 40, by omega⟩) := fun h ↦ by
        have h2 := congrArg (fun q : Fin 8 × Fin 16 ↦ q.2.val) h
        change i.val - 40 = j.val - 40 at h2
        exact hij (Fin.ext (by omega))
      rw [ite_eq_right hne, ite_eq_right hij]

private lemma e7V_eq0 {k : Fin 56} (h : k.val < 12) :
    ⁅e7J0, e7U k⁆ = -AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx ⟨k.val, h⟩) 4 := by
  rw [e7V_eq k]; simp only [h, ↓reduceDIte]

private lemma e7V_eq1 {k : Fin 56} (h1 : ¬ k.val < 12) (h2 : k.val < 24) :
    ⁅e7J0, e7U k⁆ =
      -AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx ⟨k.val - 12, by omega⟩) 6 := by
  rw [e7V_eq k]; simp only [h1, h2, ↓reduceDIte]

private lemma e7V_eq2 {k : Fin 56} (h2 : ¬ k.val < 24) (h3 : k.val < 40) :
    ⁅e7J0, e7U k⁆ = -AdjointCompactSimpleGroup4D.e8SpinElem (5, ⟨k.val - 24, by omega⟩) := by
  have h1 : ¬ k.val < 12 := by omega
  rw [e7V_eq k]; simp only [h1, h2, h3, ↓reduceDIte]

private lemma e7V_eq3 {k : Fin 56} (h3 : ¬ k.val < 40) :
    ⁅e7J0, e7U k⁆ = -AdjointCompactSimpleGroup4D.e8SpinElem (7, ⟨k.val - 40, by omega⟩) := by
  have h1 : ¬ k.val < 12 := by omega
  have h2 : ¬ k.val < 24 := by omega
  rw [e7V_eq k]; simp only [h1, h2, h3, ↓reduceDIte]

private lemma e7UV_orth (i j : Fin 56) : e8Inner (e7U i) ⁅e7J0, e7U j⁆ = 0 := by
  have hp_ne : ∀ (m : Fin 12) (q : Fin 16), 3 ≤ q.val → q.val ≤ 6 → e7PosIdx m ≠ q := by
    intro m q hq1 hq2
    rcases e7PosIdx_outside m with h | h <;> omega
  have hne_u : ∀ (u v : Fin 8) (s t : Fin 16), u.val ≠ v.val → (u, s) ≠ (v, t) :=
    fun _ _ _ _ huv h ↦ huv (congrArg (fun q : Fin 8 × Fin 16 ↦ q.1.val) h)
  have hcase : ∀ k : Fin 56, k.val < 12 ∨ (¬ k.val < 12 ∧ k.val < 24) ∨
      (¬ k.val < 24 ∧ k.val < 40) ∨ ¬ k.val < 40 := fun k ↦ by omega
  rcases hcase i with hi | ⟨hi1, hi2⟩ | ⟨hi2, hi3⟩ | hi3 <;>
    rcases hcase j with hj | ⟨hj1, hj2⟩ | ⟨hj2, hj3⟩ | hj3
  · rw [e7U_eq0 hi, e7V_eq0 hj, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_bos_bos_ex (hp_ne _ 3 (by decide) (by decide))]
    simp [hp_ne _ 4 (by decide) (by decide)]
  · rw [e7U_eq0 hi, e7V_eq1 hj1 hj2, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_bos_bos_ex (hp_ne _ 3 (by decide) (by decide))]
    simp [hp_ne _ 6 (by decide) (by decide)]
  · rw [e7U_eq0 hi, e7V_eq2 hj2 hj3, e8Inner_neg_right_ex, neg_eq_zero, e8Inner_bos_spin_ex]
  · rw [e7U_eq0 hi, e7V_eq3 hj3, e8Inner_neg_right_ex, neg_eq_zero, e8Inner_bos_spin_ex]
  · rw [e7U_eq1 hi1 hi2, e7V_eq0 hj, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_bos_bos_ex (hp_ne _ 5 (by decide) (by decide))]
    simp [hp_ne _ 4 (by decide) (by decide)]
  · rw [e7U_eq1 hi1 hi2, e7V_eq1 hj1 hj2, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_bos_bos_ex (hp_ne _ 5 (by decide) (by decide))]
    simp [hp_ne _ 6 (by decide) (by decide)]
  · rw [e7U_eq1 hi1 hi2, e7V_eq2 hj2 hj3, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_bos_spin_ex]
  · rw [e7U_eq1 hi1 hi2, e7V_eq3 hj3, e8Inner_neg_right_ex, neg_eq_zero, e8Inner_bos_spin_ex]
  · rw [e7U_eq2 hi2 hi3, e7V_eq0 hj, e8Inner_neg_right_ex, neg_eq_zero, e8Inner_spin_bos_ex]
  · rw [e7U_eq2 hi2 hi3, e7V_eq1 hj1 hj2, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_spin_bos_ex]
  · rw [e7U_eq2 hi2 hi3, e7V_eq2 hj2 hj3, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_spin_spin_ex, ite_eq_right (hne_u 4 5 _ _ (by decide))]
  · rw [e7U_eq2 hi2 hi3, e7V_eq3 hj3, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_spin_spin_ex, ite_eq_right (hne_u 4 7 _ _ (by decide))]
  · rw [e7U_eq3 hi3, e7V_eq0 hj, e8Inner_neg_right_ex, neg_eq_zero, e8Inner_spin_bos_ex]
  · rw [e7U_eq3 hi3, e7V_eq1 hj1 hj2, e8Inner_neg_right_ex, neg_eq_zero, e8Inner_spin_bos_ex]
  · rw [e7U_eq3 hi3, e7V_eq2 hj2 hj3, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_spin_spin_ex, ite_eq_right (hne_u 6 5 _ _ (by decide))]
  · rw [e7U_eq3 hi3, e7V_eq3 hj3, e8Inner_neg_right_ex, neg_eq_zero,
      e8Inner_spin_spin_ex, ite_eq_right (hne_u 6 7 _ _ (by decide))]
private lemma e7_span (w : E8Compact) (hw : w ∈ cpxSubspace e7J0) :
    w = ∑ k : Fin 56, (e8Inner (e7U k) w • e7U k + e8Inner ⁅e7J0, e7U k⁆ w • ⁅e7J0, e7U k⁆) := by
  obtain ⟨hvv, _, _⟩ := cpxPair_orthonormal e7U_mem_subspace e7U_orthonormal e7UV_orth
  let s_w := ∑ k : Fin 56,
    (e8Inner (e7U k) w • e7U k + e8Inner ⁅e7J0, e7U k⁆ w • ⁅e7J0, e7U k⁆)
  have hs_mem : s_w ∈ cpxSubspace e7J0 :=
    (cpxSubspace e7J0).sum_mem fun k _ ↦
      (cpxSubspace e7J0).add_mem
        ((cpxSubspace e7J0).smul_mem _ (e7U_mem_subspace k))
        ((cpxSubspace e7J0).smul_mem _ (cpxSubspace_J_mem (e7U_mem_subspace k)))
  let r := w - s_w
  have hr_mem : r ∈ cpxSubspace e7J0 := (cpxSubspace e7J0).sub_mem hw hs_mem
  have hr_orth : ∀ i : Fin 56, e8Inner (e7U i) r = 0 ∧ e8Inner ⁅e7J0, e7U i⁆ r = 0 := fun i ↦ by
    have hsum : ∀ x : E8Compact, e8Inner x s_w =
        ∑ k : Fin 56, (e8Inner (e7U k) w * e8Inner x (e7U k) +
          e8Inner ⁅e7J0, e7U k⁆ w * e8Inner x ⁅e7J0, e7U k⁆) := fun x ↦ by
      change e8InnerBilin x s_w = _
      dsimp [s_w]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_add, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; rfl
    have hvu : ∀ a b : Fin 56, e8Inner ⁅e7J0, e7U a⁆ (e7U b) = 0 := fun a b ↦ by
      rw [e8Inner_symm]; exact e7UV_orth b a
    refine ⟨?_, ?_⟩
    · dsimp [r]; rw [e8Inner_sub_right_ex, hsum (e7U i)]; simp [e7U_orthonormal, e7UV_orth]
    · dsimp [r]; rw [e8Inner_sub_right_ex, hsum ⁅e7J0, e7U i⁆]; simp [hvv, hvu]
  have orth_e7 : ∀ z : E8Compact, ⁅e7J0, z⁆ = 0 → e8Inner z r = 0 := fun z hz ↦
    cpxSubspace_orth_of_ad2 (by norm_num : (0 : ℝ) ≠ -1)
      (by rw [hz, lie_zero, zero_smul]) hr_mem
  have hr_spin : r.val.2 = 0 := by
    ext ⟨u, s⟩
    rw [← e8Inner_spin_left (u, s) r]
    by_cases hu4 : u.val < 4
    · exact orth_e7 _ (spin_lt4_mem_e7 hu4 s _ (by simp))
    · have huc : u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by
        have : u.val = 4 ∨ u.val = 5 ∨ u.val = 6 ∨ u.val = 7 := by omega
        rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
      rcases huc with rfl | rfl | rfl | rfl
      · have heq : AdjointCompactSimpleGroup4D.e8SpinElem (4, s) = e7U ⟨s.val + 24, by omega⟩ := by
          unfold e7U
          have n1 : ¬ s.val + 24 < 12 := by omega
          have n2 : ¬ s.val + 24 < 24 := by omega
          have h3 : s.val + 24 < 40 := by omega
          simp [n1, n2, h3]
        rw [heq]; exact (hr_orth _).1
      · have heq : AdjointCompactSimpleGroup4D.e8SpinElem (5, s) =
            -⁅e7J0, e7U ⟨s.val + 24, by omega⟩⁆ := by
          rw [e7V_eq]
          have n1 : ¬ s.val + 24 < 12 := by omega
          have n2 : ¬ s.val + 24 < 24 := by omega
          have h3 : s.val + 24 < 40 := by omega
          simp [n1, n2, h3]
        rw [heq, e8Inner_neg_left_ex, (hr_orth _).2, neg_zero]; rfl
      · have heq : AdjointCompactSimpleGroup4D.e8SpinElem (6, s) = e7U ⟨s.val + 40, by omega⟩ := by
          unfold e7U
          have n1 : ¬ s.val + 40 < 12 := by omega
          have n2 : ¬ s.val + 40 < 24 := by omega
          have n3 : ¬ s.val + 40 < 40 := by omega
          simp [n1, n2, n3]
        rw [heq]; exact (hr_orth _).1
      · have heq : AdjointCompactSimpleGroup4D.e8SpinElem (7, s) =
            -⁅e7J0, e7U ⟨s.val + 40, by omega⟩⁆ := by
          rw [e7V_eq]
          have n1 : ¬ s.val + 40 < 12 := by omega
          have n2 : ¬ s.val + 40 < 24 := by omega
          have n3 : ¬ s.val + 40 < 40 := by omega
          simp [n1, n2, n3]
        rw [heq, e8Inner_neg_left_ex, (hr_orth _).2, neg_zero]; rfl
  have hr_36 : ∀ a b : Fin 16, 3 ≤ a.val → a.val ≤ 6 → 3 ≤ b.val → b.val ≤ 6 → a < b →
      e8Inner (AdjointCompactSimpleGroup4D.e8BosElem a b) r = 0 := by
    have p34_56 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 4 +
        AdjointCompactSimpleGroup4D.e8BosElem 5 6) r = 0 := orth_e7 e7J0 (lie_self _)
    have m34_56 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 4 -
        AdjointCompactSimpleGroup4D.e8BosElem 5 6) r = 0 :=
      orth_e7 AdjointCompactSimpleGroup4D.r1Elem (r12_mem_e7.1 _ (by simp))
    have p35_46 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 5 +
        AdjointCompactSimpleGroup4D.e8BosElem 4 6) r = 0 :=
      orth_e7 AdjointCompactSimpleGroup4D.r2Elem (r12_mem_e7.2 _ (by simp))
    have m36_45 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 6 -
        AdjointCompactSimpleGroup4D.e8BosElem 4 5) r = 0 :=
      orth_e7 _ (by
        dsimp [e7J0, AdjointCompactSimpleGroup4D.qE7_1]
        simp only [add_lie, lie_sub, bracket_e8Bos]
        norm_num [e8Bos_swap 3 5, e8Bos_swap 4 6]; module)
    have m35_46 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 5 -
        AdjointCompactSimpleGroup4D.e8BosElem 4 6) r = 0 :=
      cpxSubspace_orth_of_ad2 (by norm_num : (-4 : ℝ) ≠ -1) (by
        dsimp [e7J0, AdjointCompactSimpleGroup4D.qE7_1]
        simp only [add_lie, lie_sub, bracket_e8Bos]
        norm_num [e8Bos_swap 4 5, e8Bos_swap 3 6]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 4 6, e8Bos_swap 3 5]; module) hr_mem
    have p36_45 : e8Inner (AdjointCompactSimpleGroup4D.e8BosElem 3 6 +
        AdjointCompactSimpleGroup4D.e8BosElem 4 5) r = 0 :=
      cpxSubspace_orth_of_ad2 (by norm_num : (-4 : ℝ) ≠ -1) (by
        dsimp [e7J0, AdjointCompactSimpleGroup4D.qE7_1]
        simp only [add_lie, lie_add, bracket_e8Bos]
        norm_num [e8Bos_swap 4 6, e8Bos_swap 3 5]
        simp only [bracket_e8Bos]
        norm_num [e8Bos_swap 4 5, e8Bos_swap 3 6]; module) hr_mem
    rw [e8Inner_add_left_ex] at p34_56 p35_46 p36_45
    rw [e8Inner_sub_left_ex] at m34_56 m36_45 m35_46
    intro a b ha3 ha6 hb3 hb6 hab
    have hac : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by
      have : a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 := by omega
      rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
    have hbc : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by
      have : b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 := by omega
      rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
    rcases hac with rfl | rfl | rfl | rfl <;>
      rcases hbc with rfl | rfl | rfl | rfl <;>
      first | omega | linarith
  have hpos_Zero : ∀ (p : Fin 16) (hp : p.val < 3 ∨ 7 ≤ p.val) (q : Fin 16),
      3 ≤ q.val → q.val ≤ 6 →
      e8Inner (AdjointCompactSimpleGroup4D.e8BosElem p q) r = 0 := fun p hp q hq3 hq6 ↦ by
    let m : Fin 12 := if h : p.val < 3 then ⟨p.val, by omega⟩ else ⟨p.val - 4, by omega⟩
    have hm_eq : e7PosIdx m = p := by
      unfold e7PosIdx; dsimp [m]
      rcases hp with h | h
      · simp [h]
      · have hn : ¬ p.val < 3 := by omega
        have hn2 : ¬ p.val - 4 < 3 := by omega
        simp only [hn, hn2, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    rw [← hm_eq]
    have hqc : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by
      have : q.val = 3 ∨ q.val = 4 ∨ q.val = 5 ∨ q.val = 6 := by omega
      rcases this with h | h | h | h <;> simp [Fin.ext_iff, h]
    rcases hqc with rfl | rfl | rfl | rfl
    · have heq : AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx m) 3 =
          e7U ⟨m.val, by omega⟩ := by unfold e7U; simp [m.isLt]
      rw [heq]; exact (hr_orth _).1
    · have heq : AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx m) 4 =
          -⁅e7J0, e7U ⟨m.val, by omega⟩⁆ := by rw [e7V_eq]; simp [m.isLt]
      rw [heq, e8Inner_neg_left_ex, (hr_orth _).2, neg_zero]
    · have heq : AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx m) 5 =
          e7U ⟨m.val + 12, by omega⟩ := by
        unfold e7U
        have n1 : ¬ m.val + 12 < 12 := by omega
        have h2 : m.val + 12 < 24 := by omega
        simp [n1, h2]
      rw [heq]; exact (hr_orth _).1
    · have heq : AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx m) 6 =
          -⁅e7J0, e7U ⟨m.val + 12, by omega⟩⁆ := by
        rw [e7V_eq]
        have n1 : ¬ m.val + 12 < 12 := by omega
        have h2 : m.val + 12 < 24 := by omega
        simp [n1, h2]
      rw [heq, e8Inner_neg_left_ex, (hr_orth _).2, neg_zero]
  have hr_bos : r.val.1 = 0 := by
    apply Subtype.ext; ext a b
    have hlt_zero : ∀ i j : Fin 16, i < j → r.val.1.1 i j = 0 := fun i j hij ↦ by
      rw [← e8Inner_bos_left hij r]
      by_cases hi : i.val < 3 ∨ 7 ≤ i.val <;> by_cases hj : j.val < 3 ∨ 7 ≤ j.val
      · exact orth_e7 _ (bos_mem_e7 hi hj _ (by simp))
      · exact hpos_Zero i hi j (by omega) (by omega)
      · rw [e8Bos_swap j i, e8Inner_neg_left_ex, neg_eq_zero]
        exact hpos_Zero j hj i (by omega) (by omega)
      · exact hr_36 i j (by omega) (by omega) (by omega) (by omega) hij
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hlt_zero a b hab
    · exact so16_diag_ex r.val.1 a
    · rw [so16_skew_ex r.val.1 b a, hlt_zero b a hba, neg_zero]; rfl
  have hr0 : r = 0 := E8Compact.ext (Prod.ext hr_bos hr_spin)
  exact sub_eq_zero.mp hr0

private noncomputable def e7CoordC (w : E8Compact) : Fin 56 → ℂ :=
  cpxCoordC e7J0 e7U w

private noncomputable def e7FundRho :
    AdjointCompactSimpleGroup4D.e7Subalgebra →ₗ[ℝ] Matrix (Fin 56) (Fin 56) ℂ :=
  cpxRho e7J0 e7U

private lemma e7FundRho_mulVec_coord (x : AdjointCompactSimpleGroup4D.e7Subalgebra)
    {w : E8Compact} (hw : w ∈ cpxSubspace e7J0) :
    (e7FundRho x).mulVec (e7CoordC w) = e7CoordC ⁅x.1, w⁆ :=
  cpxRho_mulVec_coord e7J0 e7U e7U_mem_subspace e7U_orthonormal e7UV_orth e7_span e7J0_comm x hw

private lemma e7CoordC_u (k : Fin 56) : e7CoordC (e7U k) = Pi.single k 1 :=
  (cpxPair_orthonormal e7U_mem_subspace e7U_orthonormal e7UV_orth).2.1 k

private lemma e7CoordC_v (k : Fin 56) :
    e7CoordC ⁅e7J0, e7U k⁆ = Complex.I • Pi.single k 1 :=
  (cpxPair_orthonormal e7U_mem_subspace e7U_orthonormal e7UV_orth).2.2 k

private lemma e7FundRho_skew (x : AdjointCompactSimpleGroup4D.e7Subalgebra) :
    (e7FundRho x)ᴴ = -e7FundRho x :=
  cpxRho_skew e7J0 e7U e7J0_comm x

private lemma e7FundRho_lie (x y : AdjointCompactSimpleGroup4D.e7Subalgebra) :
    e7FundRho ⁅x, y⁆ = e7FundRho x * e7FundRho y - e7FundRho y * e7FundRho x :=
  cpxRho_lie e7J0 e7U e7U_mem_subspace e7U_orthonormal e7UV_orth e7_span e7J0_comm x y

private lemma e7FundRho_trace_zero (x : AdjointCompactSimpleGroup4D.e7Subalgebra) :
    (e7FundRho x).trace = 0 :=
  trace_zero_of_simple_lie e7FundRho e7FundRho_lie x
private def e7R1Gen : AdjointCompactSimpleGroup4D.e7Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.r1Elem, r12_mem_e7.1⟩

private def e7R2Gen : AdjointCompactSimpleGroup4D.e7Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.r2Elem, r12_mem_e7.2⟩

private def e7Bos12Gen : AdjointCompactSimpleGroup4D.e7Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem 1 2, bos_mem_e7 (Or.inl (by decide)) (Or.inl (by decide))⟩

private noncomputable def e7R1Eig (k : Fin 56) : ℂ :=
  if k.val < 12 then Complex.I
  else if k.val < 24 then -Complex.I
  else 0

private lemma e7FundRho_r1_eq_diagonal :
    e7FundRho e7R1Gen = Matrix.diagonal e7R1Eig := by
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  rw [Matrix.diagonal_mulVec_single, ← e7CoordC_u k,
    e7FundRho_mulVec_coord e7R1Gen (e7U_mem_subspace k)]
  have hbr : ⁅AdjointCompactSimpleGroup4D.r1Elem, e7U k⁆ =
      (if k.val < 12 then (1 : ℝ)
       else if k.val < 24 then (-1 : ℝ)
       else 0) • ⁅e7J0, e7U k⁆ := by
    rw [e7V_eq k]; unfold e7U
    split_ifs with h1 h2 h3
    · set p := e7PosIdx ⟨k.val, h1⟩
      have hp := e7PosIdx_outside ⟨k.val, h1⟩
      have hp3 : p ≠ 3 := by rcases hp with h | h <;> omega
      have hp4 : p ≠ 4 := by rcases hp with h | h <;> omega
      have hp5 : p ≠ 5 := by rcases hp with h | h <;> omega
      have hp6 : p ≠ 6 := by rcases hp with h | h <;> omega
      dsimp [AdjointCompactSimpleGroup4D.r1Elem]
      rw [sub_lie, lie_e8Bos_disjoint hp6.symm hp5.symm (by decide) (by decide), sub_zero,
        bracket_e8Bos]
      simp [hp3.symm, hp4.symm, e8Bos_swap 4 p]
    · set p := e7PosIdx ⟨k.val - 12, by omega⟩
      have hp := e7PosIdx_outside ⟨k.val - 12, by omega⟩
      have hp3 : p ≠ 3 := by rcases hp with h | h <;> omega
      have hp4 : p ≠ 4 := by rcases hp with h | h <;> omega
      have hp5 : p ≠ 5 := by rcases hp with h | h <;> omega
      have hp6 : p ≠ 6 := by rcases hp with h | h <;> omega
      dsimp [AdjointCompactSimpleGroup4D.r1Elem]
      rw [sub_lie, lie_e8Bos_disjoint hp4.symm hp3.symm (by decide) (by decide), zero_sub,
        bracket_e8Bos]
      simp [hp5.symm, hp6.symm, e8Bos_swap 6 p]
    · rw [zero_smul]
      convert lie_pair_spin_eq_zero (a₁ := 3) (b₁ := 4) (a₂ := 5) (b₂ := 6) (c := -1)
        (u := 4) ⟨k.val - 24, by omega⟩ (by decide) (by decide)
        (fun v ↦ by simpa [sub_eq_add_neg] using e7Oct_certs.2.2.2.2.2.2.2.2.1 4 (by decide) v)
        using 2
      dsimp [AdjointCompactSimpleGroup4D.r1Elem]; module
    · rw [zero_smul]
      convert lie_pair_spin_eq_zero (a₁ := 3) (b₁ := 4) (a₂ := 5) (b₂ := 6) (c := -1)
        (u := 6) ⟨k.val - 40, by omega⟩ (by decide) (by decide)
        (fun v ↦ by simpa [sub_eq_add_neg] using e7Oct_certs.2.2.2.2.2.2.2.2.1 6 (by decide) v)
        using 2
      dsimp [AdjointCompactSimpleGroup4D.r1Elem]; module
  change cpxCoordC e7J0 e7U ⁅AdjointCompactSimpleGroup4D.r1Elem, e7U k⁆ = _
  rw [hbr, cpxCoordC_smul]
  change _ • e7CoordC ⁅e7J0, e7U k⁆ = _
  rw [e7CoordC_v k, smul_smul]
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, e7R1Eig]
    split_ifs <;> push_cast <;> ring
  · simp [hik]

private def e7OtherIdx (j : Fin 11) : Fin 16 :=
  if j.val < 3 then ⟨j.val, by omega⟩ else ⟨j.val + 5, by omega⟩

private lemma e7OtherIdx_spec (j : Fin 11) :
    ((e7OtherIdx j).val < 3 ∨ 8 ≤ (e7OtherIdx j).val) ∧ e7OtherIdx j ≠ 7 := by
  unfold e7OtherIdx
  split_ifs
  · refine ⟨Or.inl (by dsimp; omega), fun he ↦ ?_⟩
    rw [Fin.ext_iff] at he; change j.val = 7 at he; omega
  · refine ⟨Or.inr (by dsimp; omega), fun he ↦ ?_⟩
    rw [Fin.ext_iff] at he; change j.val + 5 = 7 at he; omega

private def e7Bos7Gen (j : Fin 11) : AdjointCompactSimpleGroup4D.e7Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem 7 (e7OtherIdx j),
    bos_mem_e7 (Or.inr (by decide))
      (by rcases (e7OtherIdx_spec j).1 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])⟩

private def e7WalshGen1 (r : Fin 4) : AdjointCompactSimpleGroup4D.e7Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem (walshBosPairs r).1.1 (walshBosPairs r).1.2,
    bos_mem_e7 (Or.inr (by fin_cases r <;> decide)) (Or.inr (by fin_cases r <;> decide))⟩

private def e7WalshGen2 (r : Fin 4) : AdjointCompactSimpleGroup4D.e7Subalgebra :=
  ⟨AdjointCompactSimpleGroup4D.e8BosElem (walshBosPairs r).2.1 (walshBosPairs r).2.2,
    bos_mem_e7 (Or.inr (by fin_cases r <;> decide)) (Or.inr (by fin_cases r <;> decide))⟩

private lemma octLeftInt_sq_lt3_ex :
    ∀ i : Fin 3, octLeftInt ⟨i.val, by omega⟩ * octLeftInt ⟨i.val, by omega⟩ =
      (-1 : ℤ) • 1 := by
  decide +kernel

private lemma lie_sq_bos7_lt3_spin {q : Fin 16} (hq : q.val < 3) (u : Fin 8) (s : Fin 16) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem 7 q,
      ⁅AdjointCompactSimpleGroup4D.e8BosElem 7 q,
        AdjointCompactSimpleGroup4D.e8SpinElem (u, s)⁆⁆ =
      (-1 / 4 : ℝ) • AdjointCompactSimpleGroup4D.e8SpinElem (u, s) := by
  have hq7 : q.val < 7 := by omega
  have hne : q ≠ 7 := by omega
  rw [e8Bos_swap q 7, neg_lie, neg_lie, lie_neg, neg_neg, bracket_e8Bos_spin hne]
  have hb0 : (e8SpinorBilin (0 : (Fin 8 × Fin 16) → ℝ)
      (fun r ↦ e8SpinorGen q 7 r (u, s))).1 = 0 := by
    change (e8SpinorBilinLin 0 _).1 = 0; rw [map_zero]; rfl
  have ha0 : e8SpinorAct (0 : Matrix (Fin 16) (Fin 16) ℝ) 0 = 0 := by
    change e8SpinorActLin 0 0 = 0; rw [map_zero]
  have hoct_sq : octLeftInt ⟨q.val, hq7⟩ * octLeftInt ⟨q.val, hq7⟩ = (-1 : ℤ) • 1 :=
    octLeftInt_sq_lt3_ex ⟨q.val, hq⟩
  have hmaj_sq : maj9Int 0 * maj9Int 0 = (1 : Matrix (Fin 16) (Fin 16) ℤ) := maj9Int_sq_ex 0
  have hm0 : (⟨(7 : Fin 16).val - 7, by decide⟩ : Fin 9) = 0 := rfl
  apply E8Compact.ext; apply Prod.ext
  · apply Subtype.ext
    change ((so16Elem q 7).1 * 0 - 0 * (so16Elem q 7).1) +
      (-1 : ℝ) • (e8SpinorBilin 0 (fun r ↦ e8SpinorGen q 7 r (u, s))).1 = _
    rw [hb0]; simp [AdjointCompactSimpleGroup4D.e8SpinElem]
  · change e8SpinorAct (so16Elem q 7).1 (fun r ↦ e8SpinorGen q 7 r (u, s)) -
      e8SpinorAct 0 0 = _
    rw [ha0, sub_zero]
    ext ⟨v, t⟩
    have hact : e8SpinorAct (so16Elem q 7).1 (fun r ↦ e8SpinorGen q 7 r (u, s)) (v, t) =
        ∑ w : Fin 8 × Fin 16, e8SpinorGen q 7 (v, t) w * e8SpinorGen q 7 w (u, s) := by
      rw [e8SpinorAct_so16Elem]; rfl
    rw [hact, Fintype.sum_prod_type]
    simp_rw [e8SpinorGen_lt7_ge7_ex (a := q) (b := 7) hq7 (by decide) v _ t _,
      e8SpinorGen_lt7_ge7_ex (a := q) (b := 7) hq7 (by decide) _ u _ s]
    try simp only [hm0]
    have hfac : (∑ w : Fin 8, ∑ m : Fin 16,
        (1 / 2 : ℝ) * (octLeftInt ⟨q.val, hq7⟩ v w : ℝ) * (maj9Int 0 t m : ℝ) *
          ((1 / 2 : ℝ) * (octLeftInt ⟨q.val, hq7⟩ w u : ℝ) * (maj9Int 0 m s : ℝ))) =
        (1 / 4 : ℝ) * (((octLeftInt ⟨q.val, hq7⟩ * octLeftInt ⟨q.val, hq7⟩) v u : ℤ) : ℝ) *
          (((maj9Int 0 * maj9Int 0) t s : ℤ) : ℝ) := by
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
    change (∑ x : Fin 8, ∑ y : Fin 16, _) = _
    rw [hfac, hoct_sq, hmaj_sq]
    by_cases hvu : v = u
    · subst hvu
      by_cases hts : t = s
      · subst hts; simp [AdjointCompactSimpleGroup4D.e8SpinElem]; norm_num
      · simp [hts, AdjointCompactSimpleGroup4D.e8SpinElem, Matrix.one_apply_ne hts]
    · simp [hvu, AdjointCompactSimpleGroup4D.e8SpinElem, Matrix.one_apply_ne hvu]

private def e7Bos12CostInt (m : Fin 12) : ℤ :=
  if m.val < 3 then 64 * (m.val + 1 : ℤ)
  else if m.val = 3 then 4224
  else 64 * (m.val : ℤ)

private def e7DiagEigInt (k : Fin 56) : ℤ :=
  if h1 : k.val < 12 then 16384 + e7Bos12CostInt ⟨k.val, h1⟩
  else if h2 : k.val < 24 then -16384 + e7Bos12CostInt ⟨k.val - 12, by omega⟩
  else if h3 : k.val < 40 then
    1056 - 32 * walsh16DiagInt 0 ⟨k.val - 24, by omega⟩ +
      walsh16SumInt ⟨k.val - 24, by omega⟩
  else
    1056 + 32 * walsh16DiagInt 0 ⟨k.val - 40, by omega⟩ +
      walsh16SumInt ⟨k.val - 40, by omega⟩

private lemma e7DiagEigInt_injective : Function.Injective e7DiagEigInt := by
  have hcost_inj : Function.Injective e7Bos12CostInt := by
    intro a b hab; unfold e7Bos12CostInt at hab
    split_ifs at hab <;> exact Fin.ext (by omega)
  have hcost_bd : ∀ m : Fin 12, 64 ≤ e7Bos12CostInt m ∧ e7Bos12CostInt m ≤ 4224 := fun m ↦ by
    unfold e7Bos12CostInt; split_ifs <;> omega
  obtain ⟨hwinj, hwbd⟩ := walsh16SumInt_inj_and_bounds
  have hw0 : ∀ s : Fin 16, walsh16DiagInt 0 s = 1 ∨ walsh16DiagInt 0 s = -1 :=
    s9_walsh_and_sq_certs.2.2.2.2.2.2.1
  have hsp_bd : ∀ s : Fin 16,
      (-47 ≤ -32 * walsh16DiagInt 0 s + walsh16SumInt s ∧
       -32 * walsh16DiagInt 0 s + walsh16SumInt s ≤ 47) ∧
      (-47 ≤ 32 * walsh16DiagInt 0 s + walsh16SumInt s ∧
       32 * walsh16DiagInt 0 s + walsh16SumInt s ≤ 47) := fun s ↦ by
    have b := hwbd s; rcases hw0 s with h | h <;> rw [h] <;> omega
  have e0 : ∀ {k : Fin 56} (h : k.val < 12),
      e7DiagEigInt k = 16384 + e7Bos12CostInt ⟨k.val, h⟩ := fun h ↦ by
    unfold e7DiagEigInt; simp only [h, ↓reduceDIte]
  have e1 : ∀ {k : Fin 56} (h1 : ¬ k.val < 12) (h2 : k.val < 24),
      e7DiagEigInt k = -16384 + e7Bos12CostInt ⟨k.val - 12, by omega⟩ := fun h1 h2 ↦ by
    unfold e7DiagEigInt; simp only [h1, h2, ↓reduceDIte]
  have e2 : ∀ {k : Fin 56} (h2 : ¬ k.val < 24) (h3 : k.val < 40),
      e7DiagEigInt k = 1056 - 32 * walsh16DiagInt 0 ⟨k.val - 24, by omega⟩ +
        walsh16SumInt ⟨k.val - 24, by omega⟩ := fun {k} h2 h3 ↦ by
    have h1 : ¬ k.val < 12 := by omega
    unfold e7DiagEigInt; simp only [h1, h2, h3, ↓reduceDIte]
  have e3 : ∀ {k : Fin 56} (h3 : ¬ k.val < 40),
      e7DiagEigInt k = 1056 + 32 * walsh16DiagInt 0 ⟨k.val - 40, by omega⟩ +
        walsh16SumInt ⟨k.val - 40, by omega⟩ := fun {k} h3 ↦ by
    have h1 : ¬ k.val < 12 := by omega
    have h2 : ¬ k.val < 24 := by omega
    unfold e7DiagEigInt; simp only [h1, h2, h3, ↓reduceDIte]
  intro i j hij
  have hcase : ∀ k : Fin 56, k.val < 12 ∨ (¬ k.val < 12 ∧ k.val < 24) ∨
      (¬ k.val < 24 ∧ k.val < 40) ∨ ¬ k.val < 40 := fun k ↦ by omega
  rcases hcase i with hi | ⟨hi1, hi2⟩ | ⟨hi2, hi3⟩ | hi3 <;>
    rcases hcase j with hj | ⟨hj1, hj2⟩ | ⟨hj2, hj3⟩ | hj3
  · rw [e0 hi, e0 hj] at hij
    have hm := hcost_inj (show e7Bos12CostInt ⟨i.val, hi⟩ = e7Bos12CostInt ⟨j.val, hj⟩ by omega)
    exact Fin.ext (by have h' := congrArg Fin.val hm; exact h')
  · rw [e0 hi, e1 hj1 hj2] at hij
    have := hcost_bd ⟨i.val, hi⟩; have := hcost_bd ⟨j.val - 12, by omega⟩; omega
  · rw [e0 hi, e2 hj2 hj3] at hij
    have := hcost_bd ⟨i.val, hi⟩; have := (hsp_bd ⟨j.val - 24, by omega⟩).1; omega
  · rw [e0 hi, e3 hj3] at hij
    have := hcost_bd ⟨i.val, hi⟩; have := (hsp_bd ⟨j.val - 40, by omega⟩).2; omega
  · rw [e1 hi1 hi2, e0 hj] at hij
    have := hcost_bd ⟨i.val - 12, by omega⟩; have := hcost_bd ⟨j.val, hj⟩; omega
  · rw [e1 hi1 hi2, e1 hj1 hj2] at hij
    have hm := hcost_inj (show e7Bos12CostInt ⟨i.val - 12, by omega⟩ =
      e7Bos12CostInt ⟨j.val - 12, by omega⟩ by omega)
    have hv := congrArg Fin.val hm
    change i.val - 12 = j.val - 12 at hv
    exact Fin.ext (by omega)
  · rw [e1 hi1 hi2, e2 hj2 hj3] at hij
    have := hcost_bd ⟨i.val - 12, by omega⟩; have := (hsp_bd ⟨j.val - 24, by omega⟩).1; omega
  · rw [e1 hi1 hi2, e3 hj3] at hij
    have := hcost_bd ⟨i.val - 12, by omega⟩; have := (hsp_bd ⟨j.val - 40, by omega⟩).2; omega
  · rw [e2 hi2 hi3, e0 hj] at hij
    have := (hsp_bd ⟨i.val - 24, by omega⟩).1; have := hcost_bd ⟨j.val, hj⟩; omega
  · rw [e2 hi2 hi3, e1 hj1 hj2] at hij
    have := (hsp_bd ⟨i.val - 24, by omega⟩).1; have := hcost_bd ⟨j.val - 12, by omega⟩; omega
  · rw [e2 hi2 hi3, e2 hj2 hj3] at hij
    have hs : (⟨i.val - 24, by omega⟩ : Fin 16) = ⟨j.val - 24, by omega⟩ := by
      apply hwinj
      have := hwbd ⟨i.val - 24, by omega⟩; have := hwbd ⟨j.val - 24, by omega⟩
      rcases hw0 ⟨i.val - 24, by omega⟩ with hwi | hwi <;>
        rcases hw0 ⟨j.val - 24, by omega⟩ with hwj | hwj <;> omega
    have hv := congrArg Fin.val hs
    change i.val - 24 = j.val - 24 at hv
    exact Fin.ext (by omega)
  · rw [e2 hi2 hi3, e3 hj3] at hij
    exfalso
    have := hwbd ⟨i.val - 24, by omega⟩; have := hwbd ⟨j.val - 40, by omega⟩
    rcases hw0 ⟨i.val - 24, by omega⟩ with hwi | hwi <;>
      rcases hw0 ⟨j.val - 40, by omega⟩ with hwj | hwj
    · omega
    · have hs : (⟨i.val - 24, by omega⟩ : Fin 16) = ⟨j.val - 40, by omega⟩ :=
        hwinj (by omega)
      rw [hs] at hwi; omega
    · have hs : (⟨i.val - 24, by omega⟩ : Fin 16) = ⟨j.val - 40, by omega⟩ :=
        hwinj (by omega)
      rw [hs] at hwi; omega
    · omega
  · rw [e3 hi3, e0 hj] at hij
    have := (hsp_bd ⟨i.val - 40, by omega⟩).2; have := hcost_bd ⟨j.val, hj⟩; omega
  · rw [e3 hi3, e1 hj1 hj2] at hij
    have := (hsp_bd ⟨i.val - 40, by omega⟩).2; have := hcost_bd ⟨j.val - 12, by omega⟩; omega
  · rw [e3 hi3, e2 hj2 hj3] at hij
    exfalso
    have := hwbd ⟨i.val - 40, by omega⟩; have := hwbd ⟨j.val - 24, by omega⟩
    rcases hw0 ⟨i.val - 40, by omega⟩ with hwi | hwi <;>
      rcases hw0 ⟨j.val - 24, by omega⟩ with hwj | hwj
    · omega
    · have hs : (⟨i.val - 40, by omega⟩ : Fin 16) = ⟨j.val - 24, by omega⟩ :=
        hwinj (by omega)
      rw [hs] at hwi; omega
    · have hs : (⟨i.val - 40, by omega⟩ : Fin 16) = ⟨j.val - 24, by omega⟩ :=
        hwinj (by omega)
      rw [hs] at hwi; omega
    · omega
  · rw [e3 hi3, e3 hj3] at hij
    have hs : (⟨i.val - 40, by omega⟩ : Fin 16) = ⟨j.val - 40, by omega⟩ := by
      apply hwinj
      have := hwbd ⟨i.val - 40, by omega⟩; have := hwbd ⟨j.val - 40, by omega⟩
      rcases hw0 ⟨i.val - 40, by omega⟩ with hwi | hwi <;>
        rcases hw0 ⟨j.val - 40, by omega⟩ with hwj | hwj <;> omega
    have hv := congrArg Fin.val hs
    change i.val - 40 = j.val - 40 at hv
    exact Fin.ext (by omega)
private lemma e7_bos12_act_spin (k : Fin 56) (hk : 24 ≤ k.val) :
    (e7FundRho e7Bos12Gen).mulVec (Pi.single k 1) =
      ((if k.val < 40 then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) * Complex.I) • Pi.single k 1 := by
  rw [← e7CoordC_u k, e7FundRho_mulVec_coord e7Bos12Gen (e7U_mem_subspace k)]
  have hbr : ⁅AdjointCompactSimpleGroup4D.e8BosElem 1 2, e7U k⁆ =
      (if k.val < 40 then (-1 / 2 : ℝ) else (1 / 2 : ℝ)) • ⁅e7J0, e7U k⁆ := by
    rw [e7V_eq k]; unfold e7U
    have n1 : ¬ k.val < 12 := by omega
    have n2 : ¬ k.val < 24 := by omega
    simp only [n1, n2, ↓reduceDIte]
    by_cases h3 : k.val < 40
    · simp only [h3, ↓reduceDIte, ↓reduceIte, smul_neg]
      have h0 := lie_pair_spin_single (a₁ := 1) (b₁ := 2) (a₂ := 1) (b₂ := 2) (c := 0)
        (d_out := 2) (u := 4) (u' := 5) ⟨k.val - 24, by omega⟩ (by decide) (by decide)
        (fun v ↦ by simpa [zero_smul] using e7Oct_certs.2.2.2.2.2.2.2.2.2.1 v)
      have h1 : ⁅AdjointCompactSimpleGroup4D.e8BosElem 1 2,
          AdjointCompactSimpleGroup4D.e8SpinElem (4, ⟨k.val - 24, by omega⟩)⁆ =
          (4⁻¹ * 2 : ℝ) • AdjointCompactSimpleGroup4D.e8SpinElem (5, ⟨k.val - 24, by omega⟩) := by
        simpa using h0
      rw [h1]; module
    · simp only [h3, ↓reduceDIte, ↓reduceIte, smul_neg]
      have h0 := lie_pair_spin_single (a₁ := 1) (b₁ := 2) (a₂ := 1) (b₂ := 2) (c := 0)
        (d_out := -2) (u := 6) (u' := 7) ⟨k.val - 40, by omega⟩ (by decide) (by decide)
        (fun v ↦ by simpa [zero_smul] using e7Oct_certs.2.2.2.2.2.2.2.2.2.2.2.1 v)
      have h1 : ⁅AdjointCompactSimpleGroup4D.e8BosElem 1 2,
          AdjointCompactSimpleGroup4D.e8SpinElem (6, ⟨k.val - 40, by omega⟩)⁆ =
          -((4⁻¹ * 2 : ℝ) •
            AdjointCompactSimpleGroup4D.e8SpinElem (7, ⟨k.val - 40, by omega⟩)) := by
        simpa [neg_smul] using h0
      rw [h1]; module
  change cpxCoordC e7J0 e7U ⁅AdjointCompactSimpleGroup4D.e8BosElem 1 2, e7U k⁆ = _
  rw [hbr, cpxCoordC_smul]
  change _ • e7CoordC ⁅e7J0, e7U k⁆ = _
  rw [e7CoordC_v k, smul_smul, e7CoordC_u k]
  ext i
  by_cases hik : i = k
  · subst hik; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    split_ifs <;> push_cast <;> ring
  · simp [hik]

private lemma e7_bos7_sq_pos_ex (j : Fin 11) (m : Fin 12) (q0 : Fin 16) (hq3 : 3 ≤ q0.val)
    (hq6 : q0.val ≤ 6) :
    ⁅AdjointCompactSimpleGroup4D.e8BosElem 7 (e7OtherIdx j),
      ⁅AdjointCompactSimpleGroup4D.e8BosElem 7 (e7OtherIdx j),
        AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx m) q0⁆⁆ =
    (if e7PosIdx m = 7 ∨ e7PosIdx m = e7OtherIdx j then (-1 : ℝ) else 0) •
      AdjointCompactSimpleGroup4D.e8BosElem (e7PosIdx m) q0 := by
  have h7_ne : (7 : Fin 16) ≠ q0 := by omega
  have hqj_ne : e7OtherIdx j ≠ q0 := by
    rcases (e7OtherIdx_spec j).1 with h | h <;> omega
  have hq7 : e7OtherIdx j ≠ 7 := (e7OtherIdx_spec j).2
  by_cases hp7 : e7PosIdx m = 7
  · rw [hp7]
    simp [bracket_e8Bos, hq7, Ne.symm hq7, hqj_ne, h7_ne]
  · by_cases hpq : e7PosIdx m = e7OtherIdx j
    · rw [hpq]
      simp [bracket_e8Bos, hq7, Ne.symm hq7, hqj_ne, h7_ne]
    · simp [bracket_e8Bos, hp7, hpq, Ne.symm hp7, Ne.symm hpq, hqj_ne, h7_ne]

private lemma e7_bos7_sq_eU_ex (j : Fin 11) (k : Fin 56) :
    ⁅(e7Bos7Gen j).1, ⁅(e7Bos7Gen j).1, e7U k⁆⁆ =
      (if h1 : k.val < 12 then
        (if e7PosIdx ⟨k.val, h1⟩ = 7 ∨ e7PosIdx ⟨k.val, h1⟩ = e7OtherIdx j then (-1 : ℝ) else 0)
       else if h2 : k.val < 24 then
        (if e7PosIdx ⟨k.val - 12, by omega⟩ = 7 ∨
            e7PosIdx ⟨k.val - 12, by omega⟩ = e7OtherIdx j then (-1 : ℝ) else 0)
       else (-1 / 4 : ℝ)) • e7U k := by
  change ⁅AdjointCompactSimpleGroup4D.e8BosElem 7 (e7OtherIdx j),
    ⁅AdjointCompactSimpleGroup4D.e8BosElem 7 (e7OtherIdx j), e7U k⁆⁆ = _
  by_cases h1 : k.val < 12
  · rw [e7U_eq0 h1]; simp only [h1, ↓reduceDIte]
    exact e7_bos7_sq_pos_ex j ⟨k.val, h1⟩ 3 (by decide) (by decide)
  · by_cases h2 : k.val < 24
    · rw [e7U_eq1 h1 h2]; simp only [h1, h2, ↓reduceDIte]
      exact e7_bos7_sq_pos_ex j ⟨k.val - 12, by omega⟩ 5 (by decide) (by decide)
    · simp only [h1, h2, ↓reduceDIte]
      by_cases h3 : k.val < 40
      · rw [e7U_eq2 h2 h3]
        rcases (e7OtherIdx_spec j).1 with hlt3 | hge8
        · exact lie_sq_bos7_lt3_spin hlt3 4 ⟨k.val - 24, by omega⟩
        · exact lie_sq_bos_ge7_spin (by decide) (by omega) (e7OtherIdx_spec j).2.symm
            4 ⟨k.val - 24, by omega⟩
      · rw [e7U_eq3 h3]
        rcases (e7OtherIdx_spec j).1 with hlt3 | hge8
        · exact lie_sq_bos7_lt3_spin hlt3 6 ⟨k.val - 40, by omega⟩
        · exact lie_sq_bos_ge7_spin (by decide) (by omega) (e7OtherIdx_spec j).2.symm
            6 ⟨k.val - 40, by omega⟩

private lemma e7_diagOp_eq :
    ((-16384 * Complex.I) • e7FundRho e7R1Gen) +
    (∑ j : Fin 11, (-64 * (j.val + 1 : ℂ)) • (e7FundRho (e7Bos7Gen j) * e7FundRho (e7Bos7Gen j))) +
    ((-256 * Complex.I) •
      (e7FundRho e7Bos12Gen * (e7FundRho (e7WalshGen1 0) * e7FundRho (e7WalshGen2 0)))) +
    (∑ r : Fin 4, (4 * ((2 : ℂ) ^ r.val)) •
      (e7FundRho (e7WalshGen1 r) * e7FundRho (e7WalshGen2 r))) =
    Matrix.diagonal (fun k ↦ (e7DiagEigInt k : ℂ)) := by
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  rw [Matrix.diagonal_mulVec_single, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, e7FundRho_r1_eq_diagonal, Matrix.diagonal_mulVec_single,
    Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have hw_act : ∀ r : Fin 4,
      (e7FundRho (e7WalshGen1 r) * e7FundRho (e7WalshGen2 r)).mulVec (Pi.single k 1) =
        ((if k.val < 24 then (0 : ℂ)
          else if h3 : k.val < 40 then
            (1 / 4 : ℂ) * (walsh16DiagInt r ⟨k.val - 24, by omega⟩ : ℂ)
          else (1 / 4 : ℂ) * (walsh16DiagInt r ⟨k.val - 40, by omega⟩ : ℂ))) •
          Pi.single k 1 := fun r ↦ by
    rw [← e7CoordC_u k, ← Matrix.mulVec_mulVec,
      e7FundRho_mulVec_coord _ (e7U_mem_subspace k),
      e7FundRho_mulVec_coord _ (cpxSubspace_lie_mem (e7J0_comm _) (e7U_mem_subspace k))]
    have hbr : ⁅(e7WalshGen1 r).1, ⁅(e7WalshGen2 r).1, e7U k⁆⁆ =
        (if k.val < 24 then (0 : ℝ)
         else if h3 : k.val < 40 then
           (1 / 4 : ℝ) * (walsh16DiagInt r ⟨k.val - 24, by omega⟩ : ℝ)
         else (1 / 4 : ℝ) * (walsh16DiagInt r ⟨k.val - 40, by omega⟩ : ℝ)) • e7U k := by
      unfold e7U e7WalshGen1 e7WalshGen2
      by_cases hk24 : k.val < 24
      · simp only [hk24, ↓reduceIte, zero_smul]
        split_ifs with hk12
        · rw [e8Bos_swap 3 (e7PosIdx ⟨k.val, hk12⟩), lie_neg, lie_neg,
            lie_walsh_bos_lt7 r (by decide) (by
              rcases e7PosIdx_outside ⟨k.val, hk12⟩ with h | h
              · exact Or.inl (by omega)
              · exact Or.inr h), neg_zero]
        · rw [e8Bos_swap 5 (e7PosIdx ⟨k.val - 12, by omega⟩), lie_neg, lie_neg,
            lie_walsh_bos_lt7 r (by decide) (by
              rcases e7PosIdx_outside ⟨k.val - 12, by omega⟩ with h | h
              · exact Or.inl (by omega)
              · exact Or.inr h), neg_zero]
      · have n1 : ¬ k.val < 12 := by omega
        simp only [n1, hk24, ↓reduceIte, ↓reduceDIte]
        split_ifs with hk40
        · exact lie_walsh_spin r 4 ⟨k.val - 24, by omega⟩
        · exact lie_walsh_spin r 6 ⟨k.val - 40, by omega⟩
    change cpxCoordC e7J0 e7U ⁅(e7WalshGen1 r).1, ⁅(e7WalshGen2 r).1, e7U k⁆⁆ = _
    rw [hbr, cpxCoordC_smul]
    change _ • e7CoordC (e7U k) = _
    rw [e7CoordC_u k]
    congr 1
    split_ifs <;> simp
  have hsq_act : ∀ j : Fin 11,
      (e7FundRho (e7Bos7Gen j) * e7FundRho (e7Bos7Gen j)).mulVec (Pi.single k 1) =
        ((if h1 : k.val < 12 then
            (if e7PosIdx ⟨k.val, h1⟩ = 7 ∨ e7PosIdx ⟨k.val, h1⟩ = e7OtherIdx j then (-1 : ℂ) else 0)
          else if h2 : k.val < 24 then
            (if e7PosIdx ⟨k.val - 12, by omega⟩ = 7 ∨
                e7PosIdx ⟨k.val - 12, by omega⟩ = e7OtherIdx j then (-1 : ℂ) else 0)
          else (-1 / 4 : ℂ))) • Pi.single k 1 := fun j ↦ by
    rw [← e7CoordC_u k, ← Matrix.mulVec_mulVec,
      e7FundRho_mulVec_coord _ (e7U_mem_subspace k),
      e7FundRho_mulVec_coord _ (cpxSubspace_lie_mem (e7J0_comm _) (e7U_mem_subspace k))]
    have hbr : ⁅(e7Bos7Gen j).1, ⁅(e7Bos7Gen j).1, e7U k⁆⁆ =
        (if h1 : k.val < 12 then
          (if e7PosIdx ⟨k.val, h1⟩ = 7 ∨ e7PosIdx ⟨k.val, h1⟩ = e7OtherIdx j then (-1 : ℝ) else 0)
         else if h2 : k.val < 24 then
          (if e7PosIdx ⟨k.val - 12, by omega⟩ = 7 ∨
              e7PosIdx ⟨k.val - 12, by omega⟩ = e7OtherIdx j then (-1 : ℝ) else 0)
         else (-1 / 4 : ℝ)) • e7U k :=
      e7_bos7_sq_eU_ex j k
    change cpxCoordC e7J0 e7U ⁅(e7Bos7Gen j).1, ⁅(e7Bos7Gen j).1, e7U k⁆⁆ = _
    rw [hbr, cpxCoordC_smul]
    change _ • e7CoordC (e7U k) = _
    rw [e7CoordC_u k]
    congr 1
    split_ifs <;> simp
  have hbos_cost_sum : ∀ m : Fin 12,
      (∑ j : Fin 11, (-64 * (j.val + 1 : ℂ)) *
        (if e7PosIdx m = 7 ∨ e7PosIdx m = e7OtherIdx j then (-1 : ℂ) else 0)) =
      (e7Bos12CostInt m : ℂ) := fun m ↦ by
    unfold e7Bos12CostInt
    by_cases hm3 : m.val < 3
    · have hp7 : e7PosIdx m ≠ 7 := fun h ↦ by
        unfold e7PosIdx at h; simp only [hm3, ↓reduceIte] at h
        rw [Fin.ext_iff] at h; change m.val = 7 at h; omega
      simp only [hm3, hp7, false_or, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 11, j₀.val = m.val := ⟨⟨m.val, by omega⟩, rfl⟩
      rw [Finset.sum_eq_single j₀]
      · have hj3 : j₀.val < 3 := by omega
        have heq : e7PosIdx m = e7OtherIdx j₀ := by
          unfold e7PosIdx e7OtherIdx; simp only [hm3, hj3, ↓reduceIte]
          exact Fin.ext (by change m.val = j₀.val; omega)
        rw [ite_eq_left heq, hj₀]; push_cast; ring
      · intro j _ hj
        have hne : e7PosIdx m ≠ e7OtherIdx j := fun h ↦ by
          unfold e7PosIdx e7OtherIdx at h; simp only [hm3, ↓reduceIte] at h
          split_ifs at h with hj3
          · rw [Fin.ext_iff] at h; change m.val = j.val at h
            exact hj (Fin.ext (by omega))
          · rw [Fin.ext_iff] at h; change m.val = j.val + 5 at h; omega
        rw [ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hmeq3 : m.val = 3
      · have hp7 : e7PosIdx m = 7 := by unfold e7PosIdx; simp [hmeq3]
        simp only [hmeq3, hp7, true_or, ↓reduceIte]
        have hc : (∑ j : Fin 11, ((j.val : ℤ) + 1)) = 66 := by decide
        have hcC := congrArg (Int.cast : ℤ → ℂ) hc
        simp only [Int.cast_sum, Int.cast_add, Int.cast_natCast, Int.cast_one] at hcC
        have h1 : (∑ j : Fin 11, (-64 * (j.val + 1 : ℂ)) * (-1 : ℂ)) =
            (64 : ℂ) * ∑ j : Fin 11, ((j.val : ℂ) + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, hcC]; norm_num
      · have hp7 : e7PosIdx m ≠ 7 := fun h ↦ by
          unfold e7PosIdx at h; simp only [hm3, ↓reduceIte] at h
          rw [Fin.ext_iff] at h; change m.val + 4 = 7 at h; omega
        simp only [hm3, hmeq3, hp7, false_or, ↓reduceIte]
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 11, j₀.val = m.val - 1 := ⟨⟨m.val - 1, by omega⟩, rfl⟩
        rw [Finset.sum_eq_single j₀]
        · have hj3 : ¬ j₀.val < 3 := by omega
          have heq : e7PosIdx m = e7OtherIdx j₀ := by
            unfold e7PosIdx e7OtherIdx; simp only [hm3, hj3, ↓reduceIte]
            exact Fin.ext (by change m.val + 4 = j₀.val + 5; omega)
          rw [ite_eq_left heq]
          have hc : ((j₀.val : ℕ) : ℂ) + 1 = (m.val : ℂ) := by
            have hsub : j₀.val + 1 = m.val := by omega
            exact_mod_cast hsub
          rw [hc]; push_cast; ring
        · intro j _ hj
          have hne : e7PosIdx m ≠ e7OtherIdx j := fun h ↦ by
            unfold e7PosIdx e7OtherIdx at h; simp only [hm3, ↓reduceIte] at h
            split_ifs at h with hj3
            · rw [Fin.ext_iff] at h; change m.val + 4 = j.val at h; omega
            · rw [Fin.ext_iff] at h; change m.val + 4 = j.val + 5 at h
              exact hj (Fin.ext (by omega))
          rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [Matrix.smul_mulVec, hsq_act, smul_smul, ← Finset.sum_smul]
  rw [← Matrix.mulVec_mulVec (M := e7FundRho e7Bos12Gen), hw_act 0]
  simp_rw [hw_act, smul_smul, ← Finset.sum_smul]
  by_cases hk24 : k.val < 24
  · simp only [hk24, ↓reduceIte, zero_smul, Matrix.mulVec_zero, smul_zero, add_zero]
    ext i
    by_cases hik : i = k
    · subst hik
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        e7R1Eig, e7DiagEigInt]
      by_cases hk12 : i.val < 12
      · simp only [hk12, ↓reduceIte, ↓reduceDIte, hbos_cost_sum ⟨i.val, hk12⟩]
        push_cast; ring_nf; simp [Complex.I_sq]
      · simp only [hk12, hk24, ↓reduceIte, ↓reduceDIte,
          hbos_cost_sum ⟨i.val - 12, by omega⟩]
        push_cast; ring_nf; simp [Complex.I_sq]
    · simp [hik, dite_apply]
  · have hk_ge24 : 24 ≤ k.val := by omega
    rw [Matrix.mulVec_smul, e7_bos12_act_spin k hk_ge24, smul_smul, smul_smul]
    ext i
    by_cases hik : i = k
    · subst hik
      have n12 : ¬ i.val < 12 := by omega
      have hs11 : (∑ j : Fin 11, (-64 * (j.val + 1 : ℂ)) * (-1 / 4 : ℂ)) = 1056 := by
        have hc : (∑ j : Fin 11, ((j.val : ℤ) + 1)) = 66 := by decide
        have hcC := congrArg (Int.cast : ℤ → ℂ) hc
        simp only [Int.cast_sum, Int.cast_add, Int.cast_natCast, Int.cast_one] at hcC
        have h1 : (∑ j : Fin 11, (-64 * (j.val + 1 : ℂ)) * (-1 / 4 : ℂ)) =
            (16 : ℂ) * ∑ j : Fin 11, ((j.val : ℂ) + 1) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [h1, hcC]; norm_num
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        e7R1Eig, e7DiagEigInt, n12, hk24, ↓reduceIte, ↓reduceDIte, mul_zero, zero_add, hs11]
      by_cases hk40 : i.val < 40
      · simp only [hk40, ↓reduceIte, ↓reduceDIte]
        have hs4 : (∑ r : Fin 4, (4 * ((2 : ℂ) ^ r.val)) *
            ((1 / 4 : ℂ) * (walsh16DiagInt r ⟨i.val - 24, by omega⟩ : ℂ))) =
            (walsh16SumInt ⟨i.val - 24, by omega⟩ : ℂ) := by
          rw [Fin.sum_univ_four]; dsimp [walsh16SumInt]; push_cast; ring
        rw [hs4]; push_cast; ring_nf; simp [Complex.I_sq]; ring
      · simp only [hk40, ↓reduceIte, ↓reduceDIte]
        have hs4 : (∑ r : Fin 4, (4 * ((2 : ℂ) ^ r.val)) *
            ((1 / 4 : ℂ) * (walsh16DiagInt r ⟨i.val - 40, by omega⟩ : ℂ))) =
            (walsh16SumInt ⟨i.val - 40, by omega⟩ : ℂ) := by
          rw [Fin.sum_univ_four]; dsimp [walsh16SumInt]; push_cast; ring
        rw [hs4]; push_cast; ring_nf; simp [Complex.I_sq]
    · simp [hik, ite_apply, dite_apply]
private theorem e7FundRho_irred_and_schur :
    (∀ W : Submodule ℂ (Fin 56 → ℂ),
      (∀ x : AdjointCompactSimpleGroup4D.e7Subalgebra,
        ∀ v ∈ W, (e7FundRho x).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    (∀ M : Matrix (Fin 56) (Fin 56) ℂ,
      (∀ x : AdjointCompactSimpleGroup4D.e7Subalgebra, M * e7FundRho x = e7FundRho x * M) →
        M = M 0 0 • 1) := by
  let d_eig : Fin 56 → ℂ := fun k ↦ (e7DiagEigInt k : ℂ)
  have hd_inj : Function.Injective d_eig := fun i j hij ↦
    e7DiagEigInt_injective (Int.cast_injective hij)
  have hskew_ne : ∀ (z : AdjointCompactSimpleGroup4D.e7Subalgebra) {a b : Fin 56},
      e7FundRho z b a ≠ 0 → e7FundRho z a b ≠ 0 := fun z {a b} hne h0 ↦ by
    have hsk := congrFun (congrFun (e7FundRho_skew z) b) a
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, h0, star_zero] at hsk
    exact hne (neg_eq_zero.mp hsk.symm)
  have hbos_0_to_m : ∀ (m : Fin 12), m ≠ 0 →
      ∃ z : AdjointCompactSimpleGroup4D.e7Subalgebra,
        e7FundRho z 0 ⟨m.val, by omega⟩ ≠ 0 := fun m hm0 ↦ by
    set p := e7PosIdx m
    have hp0 : p ≠ 0 := fun h ↦ hm0 (e7PosIdx_injective (h.trans (by rfl)))
    let z : AdjointCompactSimpleGroup4D.e7Subalgebra :=
      ⟨AdjointCompactSimpleGroup4D.e8BosElem 0 p,
        bos_mem_e7 (Or.inl (by decide)) (e7PosIdx_outside m)⟩
    refine ⟨z, hskew_ne z ?_⟩
    simp only [e7FundRho, cpxRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, cpxCoordC]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, zero_mul, Complex.I_im,
      one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.zero_re, Complex.mul_re] at hre
    have hu0 : e7U 0 = AdjointCompactSimpleGroup4D.e8BosElem 0 3 := rfl
    have hum : e7U ⟨m.val, by omega⟩ = AdjointCompactSimpleGroup4D.e8BosElem p 3 := by
      unfold e7U; simp [m.isLt, p]
    rw [hu0, hum] at hre
    change e8Inner (AdjointCompactSimpleGroup4D.e8BosElem p 3)
      ⁅AdjointCompactSimpleGroup4D.e8BosElem 0 p,
        AdjointCompactSimpleGroup4D.e8BosElem 0 3⁆ = 0 at hre
    have hp3 : p ≠ 3 := by rcases e7PosIdx_outside m with h | h <;> omega
    rw [bracket_e8Bos] at hre
    simp only [hp0, hp3, show (0 : Fin 16) ≠ 3 by decide, ↓reduceIte, zero_smul, one_smul,
      zero_sub, sub_zero, add_zero] at hre
    rw [e8Inner_neg_right_ex, e8Inner_bos_bos_ex hp3] at hre
    simp at hre
  have hr2_edge : ∀ (m : Fin 12),
      e7FundRho e7R2Gen ⟨m.val, by omega⟩ ⟨m.val + 12, by omega⟩ ≠ 0 := fun m ↦ by
    refine hskew_ne e7R2Gen ?_
    simp only [e7FundRho, cpxRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, cpxCoordC]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, zero_mul, Complex.I_im,
      one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.zero_re, Complex.mul_re] at hre
    set p := e7PosIdx m
    have hum : e7U ⟨m.val, by omega⟩ = AdjointCompactSimpleGroup4D.e8BosElem p 3 := by
      unfold e7U; simp [m.isLt, p]
    have hum12 : e7U ⟨m.val + 12, by omega⟩ = AdjointCompactSimpleGroup4D.e8BosElem p 5 := by
      unfold e7U
      have n1 : ¬ m.val + 12 < 12 := by omega
      have h2 : m.val + 12 < 24 := by omega
      simp [n1, h2, p]
    rw [hum, hum12] at hre
    have hp3 : p ≠ 3 := by rcases e7PosIdx_outside m with h | h <;> omega
    have hp4 : p ≠ 4 := by rcases e7PosIdx_outside m with h | h <;> omega
    have hp5 : p ≠ 5 := by rcases e7PosIdx_outside m with h | h <;> omega
    have hp6 : p ≠ 6 := by rcases e7PosIdx_outside m with h | h <;> omega
    change e8Inner (AdjointCompactSimpleGroup4D.e8BosElem p 5)
      ⁅AdjointCompactSimpleGroup4D.e8BosElem 3 5 + AdjointCompactSimpleGroup4D.e8BosElem 4 6,
        AdjointCompactSimpleGroup4D.e8BosElem p 3⁆ = 0 at hre
    rw [add_lie, lie_e8Bos_disjoint hp6.symm hp4.symm (by decide) (by decide), add_zero,
      bracket_e8Bos] at hre
    simp only [hp5.symm, hp3.symm, show (5 : Fin 16) ≠ 3 by decide, ↓reduceIte, zero_smul,
      one_smul, sub_zero, zero_add] at hre
    rw [e8Inner_bos_bos_ex hp5] at hre
    simp [hp5] at hre
  refine irred_and_schur_of_diag_star (by decide : 2 ≤ 56) e7FundRho e7FundRho_skew
    d_eig hd_inj (fun W hW v hv ↦ ?_) (fun M hM ↦ ?_) (fun k hk ↦ ?_)
  · rw [← e7_diagOp_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
    refine W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ (hW _ v hv))
      (W.sum_mem fun j _ ↦ ?_)) ?_) (W.sum_mem fun r _ ↦ ?_)
    · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      exact W.smul_mem _ (hW _ _ (hW _ v hv))
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact W.smul_mem _ (hW _ _ (hW _ _ (hW _ v hv)))
    · rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
      exact W.smul_mem _ (hW _ _ (hW _ v hv))
  · rw [← e7_diagOp_eq, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hM e7R1Gen,
      Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← Matrix.mul_assoc M,
          hM _, Matrix.mul_assoc, hM _, ← Matrix.mul_assoc]
      · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; congr 1
        calc M * (e7FundRho e7Bos12Gen * (e7FundRho (e7WalshGen1 0) * e7FundRho (e7WalshGen2 0)))
            = (M * e7FundRho e7Bos12Gen) * (e7FundRho (e7WalshGen1 0) *
              e7FundRho (e7WalshGen2 0)) :=
              by simp only [Matrix.mul_assoc]
          _ = e7FundRho e7Bos12Gen * ((M * e7FundRho (e7WalshGen1 0)) *
            e7FundRho (e7WalshGen2 0)) :=
              by rw [hM e7Bos12Gen]; simp only [Matrix.mul_assoc]
          _ = e7FundRho e7Bos12Gen * (e7FundRho (e7WalshGen1 0) * (M *
            e7FundRho (e7WalshGen2 0))) :=
              by rw [hM (e7WalshGen1 0)]; simp only [Matrix.mul_assoc]
          _ = (e7FundRho e7Bos12Gen * (e7FundRho (e7WalshGen1 0) * e7FundRho (e7WalshGen2 0))) *
            M :=
              by rw [hM (e7WalshGen2 0)]; simp only [Matrix.mul_assoc]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← Matrix.mul_assoc M,
        hM _, Matrix.mul_assoc, hM _, ← Matrix.mul_assoc]
  · by_cases hk12 : k.val < 12
    · left
      have hm0 : (⟨k.val, hk12⟩ : Fin 12) ≠ 0 := fun h ↦ hk (Fin.ext (by
        have h' := congrArg Fin.val h
        exact h'))
      exact hbos_0_to_m ⟨k.val, hk12⟩ hm0
    · by_cases hk24 : k.val < 24
      · by_cases hkeq12 : k.val = 12
        · left
          have hk_eq : k = 12 := Fin.ext hkeq12
          subst hk_eq
          exact ⟨e7R2Gen, hr2_edge 0⟩
        · right
          obtain ⟨m, hm⟩ : ∃ m : Fin 12, m.val = k.val - 12 := ⟨⟨k.val - 12, by omega⟩, rfl⟩
          have hm0 : m ≠ 0 := fun h ↦ hkeq12 (by
            rw [h] at hm
            change 0 = k.val - 12 at hm
            omega)
          obtain ⟨z₁, hz₁⟩ := hbos_0_to_m m hm0
          have hk_eq : (⟨m.val + 12, by omega⟩ : Fin 56) = k :=
            Fin.ext (by change m.val + 12 = k.val; omega)
          refine ⟨⟨m.val, lt_trans m.isLt (by decide)⟩, z₁, e7R2Gen, hz₁, ?_⟩
          rw [← hk_eq]; exact hr2_edge m
      · left
        by_cases hk40 : k.val < 40
        · set s : Fin 16 := ⟨k.val - 24, by omega⟩
          let z : AdjointCompactSimpleGroup4D.e7Subalgebra :=
            ⟨AdjointCompactSimpleGroup4D.e8SpinElem (1, s), spin_lt4_mem_e7 (by decide) s⟩
          refine ⟨z, hskew_ne z ?_⟩
          simp only [e7FundRho, cpxRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, cpxCoordC]
          intro h0
          have hre := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, zero_mul, Complex.I_im,
            one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.zero_re, Complex.mul_re] at hre
          have hu0 : e7U ⟨0, by decide⟩ = AdjointCompactSimpleGroup4D.e8BosElem 0 3 := rfl
          have huk : e7U k = AdjointCompactSimpleGroup4D.e8SpinElem (4, s) := by
            unfold e7U; simp [hk12, hk24, hk40, s]
          rw [hu0, huk, ← lie_skew] at hre
          change e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem (4, s))
            (-⁅AdjointCompactSimpleGroup4D.e8BosElem 0 3,
              AdjointCompactSimpleGroup4D.e8SpinElem (1, s)⁆) = 0 at hre
          rw [e8Inner_neg_right_ex, bracket_e8Bos_spin (by decide), e8Inner_spin_left] at hre
          change -(e8SpinorGen 0 3 (4, s) (1, s)) = 0 at hre
          rw [e8SpinorGen_lt7_lt7_ex (a := 0) (b := 3) (by decide) (by decide) 4 1 s s] at hre
          have e03 : octPairIntEx ⟨(0 : Fin 16).val, by decide⟩ ⟨(3 : Fin 16).val, by decide⟩ =
              octPairIntEx 0 3 := rfl
          rw [e03] at hre
          simp only [↓reduceIte, mul_one] at hre
          have hne : (octPairIntEx 0 3 4 1 : ℝ) ≠ 0 := by
            exact_mod_cast oct_and_maj9_ex_certs.2.2.2.2.2.2.1
          exact hne (by linarith)
        · set s : Fin 16 := ⟨k.val - 40, by omega⟩
          let z : AdjointCompactSimpleGroup4D.e7Subalgebra :=
            ⟨AdjointCompactSimpleGroup4D.e8SpinElem (3, s), spin_lt4_mem_e7 (by decide) s⟩
          refine ⟨z, hskew_ne z ?_⟩
          simp only [e7FundRho, cpxRho, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, cpxCoordC]
          intro h0
          have hre := congrArg Complex.re h0
          simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, zero_mul, Complex.I_im,
            one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.zero_re, Complex.mul_re] at hre
          have hu0 : e7U ⟨0, by decide⟩ = AdjointCompactSimpleGroup4D.e8BosElem 0 3 := rfl
          have huk : e7U k = AdjointCompactSimpleGroup4D.e8SpinElem (6, s) := by
            unfold e7U; simp [hk12, hk24, hk40, s]
          rw [hu0, huk, ← lie_skew] at hre
          change e8Inner (AdjointCompactSimpleGroup4D.e8SpinElem (6, s))
            (-⁅AdjointCompactSimpleGroup4D.e8BosElem 0 3,
              AdjointCompactSimpleGroup4D.e8SpinElem (3, s)⁆) = 0 at hre
          rw [e8Inner_neg_right_ex, bracket_e8Bos_spin (by decide), e8Inner_spin_left] at hre
          change -(e8SpinorGen 0 3 (6, s) (3, s)) = 0 at hre
          rw [e8SpinorGen_lt7_lt7_ex (a := 0) (b := 3) (by decide) (by decide) 6 3 s s] at hre
          have e03 : octPairIntEx ⟨(0 : Fin 16).val, by decide⟩ ⟨(3 : Fin 16).val, by decide⟩ =
              octPairIntEx 0 3 := rfl
          rw [e03] at hre
          simp only [↓reduceIte, mul_one] at hre
          have hne : (octPairIntEx 0 3 6 3 : ℝ) ≠ 0 := by
            exact_mod_cast oct_and_maj9_ex_certs.2.2.2.2.2.2.2
          exact hne (by linarith)

-- Quaternionic-symplectic involution `e7SympJ` induced by `e7K0 = qE7_2`:
private def e7SympJ : Matrix (Fin 56) (Fin 56) ℂ :=
  Matrix.of fun i j ↦
    if j.val < 12 then (if i.val = j.val + 12 then -1 else 0)
    else if j.val < 24 then (if i.val + 12 = j.val then 1 else 0)
    else if j.val < 40 then (if i.val = j.val + 16 then -1 else 0)
    else (if i.val + 16 = j.val then 1 else 0)

private lemma e7K0_act_u (k : Fin 56) :
    ⁅e7K0, e7U k⁆ ∈ cpxSubspace e7J0 ∧
      e7CoordC ⁅e7K0, e7U k⁆ = e7SympJ.mulVec (Pi.single k 1) := by
  by_cases hk12 : k.val < 12
  · have hbr : ⁅e7K0, e7U k⁆ = -e7U ⟨k.val + 12, by omega⟩ := by
      unfold e7U
      have n1 : ¬ k.val + 12 < 12 := by omega
      have h2 : k.val + 12 < 24 := by omega
      simp only [hk12, n1, h2, ↓reduceDIte]
      have hp := e7PosIdx_outside ⟨k.val, hk12⟩
      have hp3 : e7PosIdx ⟨k.val, hk12⟩ ≠ 3 := by rcases hp with h | h <;> omega
      have hp4 : e7PosIdx ⟨k.val, hk12⟩ ≠ 4 := by rcases hp with h | h <;> omega
      have hp5 : e7PosIdx ⟨k.val, hk12⟩ ≠ 5 := by rcases hp with h | h <;> omega
      have hp6 : e7PosIdx ⟨k.val, hk12⟩ ≠ 6 := by rcases hp with h | h <;> omega
      dsimp [e7K0, AdjointCompactSimpleGroup4D.qE7_2]
      rw [sub_lie, lie_e8Bos_disjoint hp6.symm hp4.symm (by decide) (by decide), sub_zero,
        bracket_e8Bos]
      simp [hp5.symm, hp3.symm, e8Bos_swap 5 (e7PosIdx ⟨k.val, hk12⟩)]
    refine ⟨by rw [hbr]; exact (cpxSubspace e7J0).neg_mem (e7U_mem_subspace _), ?_⟩
    change cpxCoordC e7J0 e7U ⁅e7K0, e7U k⁆ = _
    rw [hbr, ← neg_one_smul ℝ, cpxCoordC_smul]
    change ((-1 : ℝ) : ℂ) • e7CoordC (e7U ⟨k.val + 12, by omega⟩) = _
    rw [e7CoordC_u, Matrix.mulVec_single_one]
    ext i; simp only [e7SympJ, Matrix.of_apply, hk12, ↓reduceIte, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, Fin.ext_iff, Matrix.col_apply]
    by_cases hi : i.val = k.val + 12 <;> simp [hi]
  · by_cases hk24 : k.val < 24
    · have hbr : ⁅e7K0, e7U k⁆ = e7U ⟨k.val - 12, by omega⟩ := by
        unfold e7U
        have h1 : k.val - 12 < 12 := by omega
        simp only [hk12, hk24, h1, ↓reduceDIte]
        set p := e7PosIdx ⟨k.val - 12, by omega⟩
        have hp := e7PosIdx_outside ⟨k.val - 12, by omega⟩
        have hp3 : p ≠ 3 := by rcases hp with h | h <;> omega
        have hp4 : p ≠ 4 := by rcases hp with h | h <;> omega
        have hp5 : p ≠ 5 := by rcases hp with h | h <;> omega
        have hp6 : p ≠ 6 := by rcases hp with h | h <;> omega
        dsimp [e7K0, AdjointCompactSimpleGroup4D.qE7_2]
        rw [sub_lie, lie_e8Bos_disjoint hp6.symm hp4.symm (by decide) (by decide), sub_zero,
          bracket_e8Bos]
        simp [hp5.symm, hp3.symm, e8Bos_swap 3 p]
      refine ⟨by rw [hbr]; exact e7U_mem_subspace _, ?_⟩
      rw [hbr, e7CoordC_u, Matrix.mulVec_single_one]
      ext i; simp only [e7SympJ, Matrix.of_apply, hk12, hk24, ↓reduceIte,
        Pi.single_apply, Fin.ext_iff, Matrix.col_apply]
      by_cases hi : i.val + 12 = k.val
      · have hi2 : i.val = k.val - 12 := by omega
        simp [hi2, show k.val - 12 + 12 = k.val by omega]
      · have hi2 : i.val ≠ k.val - 12 := by omega
        simp [hi, hi2]
    · by_cases hk40 : k.val < 40
      · have hbr : ⁅e7K0, e7U k⁆ = -e7U ⟨k.val + 16, by omega⟩ := by
          unfold e7U
          have n1 : ¬ k.val + 16 < 12 := by omega
          have n2 : ¬ k.val + 16 < 24 := by omega
          have n3 : ¬ k.val + 16 < 40 := by omega
          simp only [hk12, hk24, hk40, n1, n2, n3, ↓reduceDIte]
          have h0 := lie_pair_spin_single (a₁ := 3) (b₁ := 5) (a₂ := 4) (b₂ := 6) (c := -1)
            (d_out := -4) (u := 4) (u' := 6) ⟨k.val - 24, by omega⟩ (by decide) (by decide)
            (fun v ↦ by simpa [sub_eq_add_neg] using e7Oct_certs.2.2.2.2.1 v)
          have hsub : k.val + 16 - 40 = k.val - 24 := by omega
          simp only [hsub]
          rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num, neg_one_smul, ← sub_eq_add_neg,
            show ((1 / 4 : ℝ) * ((-4 : ℤ) : ℝ)) = -1 by norm_num, neg_one_smul] at h0
          exact h0
        refine ⟨by rw [hbr]; exact (cpxSubspace e7J0).neg_mem (e7U_mem_subspace _), ?_⟩
        change cpxCoordC e7J0 e7U ⁅e7K0, e7U k⁆ = _
        rw [hbr, ← neg_one_smul ℝ, cpxCoordC_smul]
        change ((-1 : ℝ) : ℂ) • e7CoordC (e7U ⟨k.val + 16, by omega⟩) = _
        rw [e7CoordC_u, Matrix.mulVec_single_one]
        ext i; simp only [e7SympJ, Matrix.of_apply, hk12, hk24, hk40, ↓reduceIte, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul, Fin.ext_iff, Matrix.col_apply]
        by_cases hi : i.val = k.val + 16 <;> simp [hi]
      · have hbr : ⁅e7K0, e7U k⁆ = e7U ⟨k.val - 16, by omega⟩ := by
          unfold e7U
          have n1 : ¬ k.val - 16 < 12 := by omega
          have n2 : ¬ k.val - 16 < 24 := by omega
          have h3 : k.val - 16 < 40 := by omega
          simp only [hk12, hk24, hk40, n1, n2, h3, ↓reduceDIte]
          have h0 := lie_pair_spin_single (a₁ := 3) (b₁ := 5) (a₂ := 4) (b₂ := 6) (c := -1)
            (d_out := 4) (u := 6) (u' := 4) ⟨k.val - 40, by omega⟩ (by decide) (by decide)
            (fun v ↦ by simpa [sub_eq_add_neg] using e7Oct_certs.2.2.2.2.2.2.1 v)
          have hsub : k.val - 16 - 24 = k.val - 40 := by omega
          simp only [hsub]
          rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num, neg_one_smul, ← sub_eq_add_neg,
            show ((1 / 4 : ℝ) * ((4 : ℤ) : ℝ)) = 1 by norm_num, one_smul] at h0
          exact h0
        refine ⟨by rw [hbr]; exact e7U_mem_subspace _, ?_⟩
        rw [hbr, e7CoordC_u, Matrix.mulVec_single_one]
        ext i; simp only [e7SympJ, Matrix.of_apply, hk12, hk24, hk40, ↓reduceIte,
          Pi.single_apply, Fin.ext_iff, Matrix.col_apply]
        by_cases hi : i.val + 16 = k.val
        · have hi2 : i.val = k.val - 16 := by omega
          simp [hi2, show k.val - 16 + 16 = k.val by omega]
        · have hi2 : i.val ≠ k.val - 16 := by omega
          simp [hi, hi2]

private lemma e7K0_act_v (k : Fin 56) :
    e7CoordC ⁅e7K0, ⁅e7J0, e7U k⁆⁆ = e7SympJ.mulVec (-Complex.I • Pi.single k 1) := by
  rw [Matrix.mulVec_smul, ← (e7K0_act_u k).2]
  by_cases hk12 : k.val < 12
  · have hbr : ⁅e7K0, ⁅e7J0, e7U k⁆⁆ = ⁅e7J0, e7U ⟨k.val + 12, by omega⟩⁆ := by
      rw [e7V_eq k, e7V_eq ⟨k.val + 12, by omega⟩]
      have n1 : ¬ k.val + 12 < 12 := by omega
      have h2 : k.val + 12 < 24 := by omega
      simp only [hk12, n1, h2, ↓reduceDIte]
      have hp := e7PosIdx_outside ⟨k.val, hk12⟩
      have hp3 : e7PosIdx ⟨k.val, hk12⟩ ≠ 3 := by rcases hp with h | h <;> omega
      have hp4 : e7PosIdx ⟨k.val, hk12⟩ ≠ 4 := by rcases hp with h | h <;> omega
      have hp5 : e7PosIdx ⟨k.val, hk12⟩ ≠ 5 := by rcases hp with h | h <;> omega
      have hp6 : e7PosIdx ⟨k.val, hk12⟩ ≠ 6 := by rcases hp with h | h <;> omega
      dsimp [e7K0, AdjointCompactSimpleGroup4D.qE7_2]
      rw [lie_neg, sub_lie, lie_e8Bos_disjoint hp5.symm hp3.symm (by decide) (by decide), zero_sub,
        neg_neg, bracket_e8Bos]
      simp [hp6.symm, hp4.symm, e8Bos_swap 6 (e7PosIdx ⟨k.val, hk12⟩)]
    rw [hbr, e7CoordC_v, (e7K0_act_u k).2, Matrix.mulVec_single_one]
    ext i; simp only [e7SympJ, Matrix.of_apply, hk12, ↓reduceIte, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, Fin.ext_iff, Matrix.col_apply]
    by_cases hi : i.val = k.val + 12 <;> simp [hi]
  · by_cases hk24 : k.val < 24
    · have hbr : ⁅e7K0, ⁅e7J0, e7U k⁆⁆ = -⁅e7J0, e7U ⟨k.val - 12, by omega⟩⁆ := by
        rw [e7V_eq k, e7V_eq ⟨k.val - 12, by omega⟩]
        have h1 : k.val - 12 < 12 := by omega
        simp only [hk12, hk24, h1, ↓reduceDIte, neg_neg]
        set p := e7PosIdx ⟨k.val - 12, by omega⟩
        have hp := e7PosIdx_outside ⟨k.val - 12, by omega⟩
        have hp3 : p ≠ 3 := by rcases hp with h | h <;> omega
        have hp4 : p ≠ 4 := by rcases hp with h | h <;> omega
        have hp5 : p ≠ 5 := by rcases hp with h | h <;> omega
        have hp6 : p ≠ 6 := by rcases hp with h | h <;> omega
        dsimp [e7K0, AdjointCompactSimpleGroup4D.qE7_2]
        rw [lie_neg, sub_lie, lie_e8Bos_disjoint hp5.symm hp3.symm (by decide) (by decide),
          zero_sub,
          neg_neg, bracket_e8Bos]
        simp [hp6.symm, hp4.symm, e8Bos_swap 4 p]
      change cpxCoordC e7J0 e7U ⁅e7K0, ⁅e7J0, e7U k⁆⁆ = _
      rw [hbr, ← neg_one_smul ℝ, cpxCoordC_smul]
      change ((-1 : ℝ) : ℂ) • e7CoordC ⁅e7J0, e7U ⟨k.val - 12, by omega⟩⁆ = _
      rw [e7CoordC_v, (e7K0_act_u k).2, Matrix.mulVec_single_one]
      ext i; simp only [e7SympJ, Matrix.of_apply, hk12, hk24, ↓reduceIte, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, Fin.ext_iff, Matrix.col_apply]
      by_cases hi : i.val + 12 = k.val
      · have hi2 : i.val = k.val - 12 := by omega
        simp [hi2, show k.val - 12 + 12 = k.val by omega]
      · have hi2 : i.val ≠ k.val - 12 := by omega
        simp [hi, hi2]
    · by_cases hk40 : k.val < 40
      · have hbr : ⁅e7K0, ⁅e7J0, e7U k⁆⁆ = ⁅e7J0, e7U ⟨k.val + 16, by omega⟩⁆ := by
          rw [e7V_eq k, e7V_eq ⟨k.val + 16, by omega⟩]
          have n1 : ¬ k.val + 16 < 12 := by omega
          have n2 : ¬ k.val + 16 < 24 := by omega
          have n3 : ¬ k.val + 16 < 40 := by omega
          simp only [hk12, hk24, hk40, n1, n2, n3, ↓reduceDIte, lie_neg]
          congr 1
          have h0 := lie_pair_spin_single (a₁ := 3) (b₁ := 5) (a₂ := 4) (b₂ := 6) (c := -1)
            (d_out := 4) (u := 5) (u' := 7) ⟨k.val - 24, by omega⟩ (by decide) (by decide)
            (fun v ↦ by simpa [sub_eq_add_neg] using e7Oct_certs.2.2.2.2.2.1 v)
          have hsub : k.val + 16 - 40 = k.val - 24 := by omega
          simp only [hsub]
          rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num, neg_one_smul, ← sub_eq_add_neg,
            show ((1 / 4 : ℝ) * ((4 : ℤ) : ℝ)) = 1 by norm_num, one_smul] at h0
          exact h0
        rw [hbr, e7CoordC_v, (e7K0_act_u k).2, Matrix.mulVec_single_one]
        ext i; simp only [e7SympJ, Matrix.of_apply, hk12, hk24, hk40, ↓reduceIte, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul, Fin.ext_iff, Matrix.col_apply]
        by_cases hi : i.val = k.val + 16 <;> simp [hi]
      · have hbr : ⁅e7K0, ⁅e7J0, e7U k⁆⁆ = -⁅e7J0, e7U ⟨k.val - 16, by omega⟩⁆ := by
          rw [e7V_eq k, e7V_eq ⟨k.val - 16, by omega⟩]
          have n1 : ¬ k.val - 16 < 12 := by omega
          have n2 : ¬ k.val - 16 < 24 := by omega
          have h3 : k.val - 16 < 40 := by omega
          simp only [hk12, hk24, hk40, n1, n2, h3, ↓reduceDIte, lie_neg, neg_neg]
          have h0 := lie_pair_spin_single (a₁ := 3) (b₁ := 5) (a₂ := 4) (b₂ := 6) (c := -1)
            (d_out := -4) (u := 7) (u' := 5) ⟨k.val - 40, by omega⟩ (by decide) (by decide)
            (fun v ↦ by simpa [sub_eq_add_neg] using e7Oct_certs.2.2.2.2.2.2.2.1 v)
          have hsub : k.val - 16 - 24 = k.val - 40 := by omega
          simp only [hsub]
          rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num, neg_one_smul, ← sub_eq_add_neg,
            show ((1 / 4 : ℝ) * ((-4 : ℤ) : ℝ)) = -1 by norm_num, neg_one_smul] at h0
          have h1 := congrArg Neg.neg h0
          rw [neg_neg] at h1
          exact h1
        change cpxCoordC e7J0 e7U ⁅e7K0, ⁅e7J0, e7U k⁆⁆ = _
        rw [hbr, ← neg_one_smul ℝ, cpxCoordC_smul]
        change ((-1 : ℝ) : ℂ) • e7CoordC ⁅e7J0, e7U ⟨k.val - 16, by omega⟩⁆ = _
        rw [e7CoordC_v, (e7K0_act_u k).2, Matrix.mulVec_single_one]
        ext i; simp only [e7SympJ, Matrix.of_apply, hk12, hk24, hk40, ↓reduceIte, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul, Fin.ext_iff, Matrix.col_apply]
        by_cases hi : i.val + 16 = k.val
        · have hi2 : i.val = k.val - 16 := by omega
          simp [hi2, show k.val - 16 + 16 = k.val by omega]
        · have hi2 : i.val ≠ k.val - 16 := by omega
          simp [hi, hi2]

private lemma e7CoordC_K0 {w : E8Compact} (hw : w ∈ cpxSubspace e7J0) :
    e7CoordC ⁅e7K0, w⁆ = e7SympJ.mulVec (star (e7CoordC w)) := by
  have hsum_lie : ∀ s : Finset (Fin 56),
      e7CoordC ⁅e7K0,
        ∑ k ∈ s, (e8Inner (e7U k) w • e7U k + e8Inner ⁅e7J0, e7U k⁆ w • ⁅e7J0, e7U k⁆)⁆ =
      ∑ k ∈ s, ((e8Inner (e7U k) w : ℂ) • e7CoordC ⁅e7K0, e7U k⁆ +
        (e8Inner ⁅e7J0, e7U k⁆ w : ℂ) • e7CoordC ⁅e7K0, ⁅e7J0, e7U k⁆⁆) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => ext i; simp [e7CoordC, cpxCoordC, e8Inner_zero_right_ex]
    | insert a s ha ih =>
      unfold e7CoordC at ih ⊢
      rw [Finset.sum_insert ha, lie_add, lie_add, lie_smul, lie_smul,
        cpxCoordC_add, cpxCoordC_add, cpxCoordC_smul, cpxCoordC_smul,
        Finset.sum_insert ha, ih]
  have hstar : star (e7CoordC w) =
      ∑ k : Fin 56, ((e8Inner (e7U k) w : ℂ) • Pi.single k 1 +
        (e8Inner ⁅e7J0, e7U k⁆ w : ℂ) • (-Complex.I • Pi.single k 1)) := by
    ext i
    simp only [Pi.star_apply, e7CoordC, cpxCoordC, Finset.sum_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hki; simp [Pi.single_eq_of_ne (Ne.symm hki)]
    · intro h; exact absurd (Finset.mem_univ i) h
  conv_lhs => rw [e7_span w hw]
  rw [hsum_lie Finset.univ, hstar, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, (e7K0_act_u k).2, e7K0_act_v k]

private lemma e7FundRho_symp (x : AdjointCompactSimpleGroup4D.e7Subalgebra) :
    e7FundRho x * e7SympJ = e7SympJ * (e7FundRho x).map star := by
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← (e7K0_act_u k).2,
    e7FundRho_mulVec_coord x (e7K0_act_u k).1]
  have hcomm_br : ⁅x.1, ⁅e7K0, e7U k⁆⁆ = ⁅e7K0, ⁅x.1, e7U k⁆⁆ := by
    have hj := leibniz_lie e7K0 x.1 (e7U k)
    rw [e7K0_comm x, zero_lie, zero_add] at hj
    exact hj.symm
  rw [hcomm_br, e7CoordC_K0 (cpxSubspace_lie_mem (e7J0_comm x) (e7U_mem_subspace k))]
  congr 1
  rw [← e7FundRho_mulVec_coord x (e7U_mem_subspace k), e7CoordC_u]
  ext i
  simp

private def e7AmbSubgroup : Subgroup (Matrix.unitaryGroup (Fin 56) ℂ) where
  carrier := {U | U.1 * e7SympJ = e7SympJ * U.1.map star}
  one_mem' := by
    change 1 * e7SympJ = e7SympJ * (1 : Matrix (Fin 56) (Fin 56) ℂ).map star
    have h1 : (1 : Matrix (Fin 56) (Fin 56) ℂ).map star = 1 := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    rw [h1, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) * e7SympJ = e7SympJ * (a.1 * b.1).map star
    have hm : (a.1 * b.1).map star = a.1.map star * b.1.map star := by
      ext i j; simp [Matrix.mul_apply]
    have ha' : a.1 * e7SympJ = e7SympJ * a.1.map star := ha
    have hb' : b.1 * e7SympJ = e7SympJ * b.1.map star := hb
    rw [hm, Matrix.mul_assoc, hb', ← Matrix.mul_assoc a.1, ha', Matrix.mul_assoc]
  inv_mem' {a} ha := by
    change (a⁻¹).1 * e7SympJ = e7SympJ * (a⁻¹).1.map star
    have ha' : a.1 * e7SympJ = e7SympJ * a.1.map star := ha
    have hl : (a⁻¹).1 * a.1 = 1 := congrArg Subtype.val (inv_mul_cancel a)
    have hr : a.1.map star * (a⁻¹).1.map star = 1 := by
      have hm : (a.1 * (a⁻¹).1).map star = a.1.map star * (a⁻¹).1.map star := by
        ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']
      have h1 : a.1 * (a⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel a)
      rw [← hm, h1]
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [Matrix.one_apply_ne h]
    calc (a⁻¹).1 * e7SympJ
        = (a⁻¹).1 * e7SympJ * (a.1.map star * (a⁻¹).1.map star) := by rw [hr, Matrix.mul_one]
      _ = (a⁻¹).1 * (a.1 * e7SympJ) * (a⁻¹).1.map star := by
          rw [ha']; simp only [Matrix.mul_assoc]
      _ = e7SympJ * (a⁻¹).1.map star := by rw [← Matrix.mul_assoc (a⁻¹).1, hl, Matrix.one_mul]

private lemma isClosed_e7AmbSubgroup :
    IsClosed (e7AmbSubgroup : Set (Matrix.unitaryGroup (Fin 56) ℂ)) := by
  have heq : (e7AmbSubgroup : Set (Matrix.unitaryGroup (Fin 56) ℂ)) =
      ⋂ i : Fin 56, ⋂ j : Fin 56,
        {U | (U.1 * e7SympJ) i j = (e7SympJ * U.1.map star) i j} := by
    ext U; simp [e7AmbSubgroup, ← Matrix.ext_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ ?_
  · simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun m _ ↦
      (Continuous.matrix_elem continuous_subtype_val i m).mul continuous_const
  · simp only [Matrix.mul_apply, Matrix.map_apply]
    exact continuous_finsetSum _ fun m _ ↦
      continuous_const.mul
        (continuous_star.comp (Continuous.matrix_elem continuous_subtype_val m j))

private lemma exp_mem_e7AmbSubgroup (x : AdjointCompactSimpleGroup4D.e7Subalgebra) (t : ℝ) :
    expUnitary (t • e7FundRho x) (skew_real_smul t (e7FundRho_skew x)) ∈ e7AmbSubgroup := by
  change NormedSpace.exp (t • e7FundRho x) * e7SympJ =
    e7SympJ * (NormedSpace.exp (t • e7FundRho x)).map star
  set A := e7FundRho x
  have hAJ : A * e7SympJ = e7SympJ * A.map star := e7FundRho_symp x
  let E_neg (s : ℝ) := NormedSpace.exp (s • (-A))
  let E_bar (s : ℝ) := (NormedSpace.exp (s • A)).map star
  let G (s : ℝ) := E_neg s * e7SympJ * E_bar s
  have hd_mul : ∀ {f g : ℝ → Matrix (Fin 56) (Fin 56) ℂ} {f' g' : Matrix (Fin 56) (Fin 56) ℂ}
      (s : ℝ),
      (∀ p q, HasDerivAt (fun r ↦ f r p q) (f' p q) s) →
      (∀ p q, HasDerivAt (fun r ↦ g r p q) (g' p q) s) →
      ∀ p q, HasDerivAt (fun r ↦ (f r * g r) p q) ((f' * g s + f s * g') p q) s := by
    intro f g f' g' s hf hg p q
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 56))) fun m _ ↦
      (hf p m).mul (hg m q)
    refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    · simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    · simp [Matrix.mul_apply]
  have hG_const : ∀ p q : Fin 56, G t p q = G 0 p q := fun p q ↦ by
    refine complex_const_of_deriv_zero (f := fun r ↦ G r p q) (fun s ↦ ?_) t
    have hd1 : ∀ a b, HasDerivAt (fun r ↦ E_neg r a b) ((E_neg s * (-A)) a b) s :=
      fun a b ↦ hasDerivAt_ex_matrix_exp_entry (-A) s a b
    have hd_J : ∀ a b,
      HasDerivAt (fun _ : ℝ ↦ e7SympJ a b) ((0 : Matrix (Fin 56) (Fin 56) ℂ) a b) s :=
      fun a b ↦ hasDerivAt_const s (e7SympJ a b)
    have hd3 : ∀ a b, HasDerivAt (fun r ↦ E_bar r a b) ((A.map star * E_bar s) a b) s :=
      fun a b ↦ by
      have h0 := hasDerivAt_ex_matrix_exp_entry A s a b
      rw [exp_smul_comm_self_ex A s] at h0
      exact h0.star.congr_deriv (by simp [E_bar, Matrix.mul_apply])
    have hd12 := hd_mul s hd1 hd_J
    have hd123 := hd_mul s hd12 hd3 p q
    refine hd123.congr_deriv ?_
    have hz : (E_neg s * (-A) * e7SympJ + E_neg s * 0) * E_bar s +
        (E_neg s * e7SympJ) * (A.map star * E_bar s) = 0 := by
      rw [Matrix.mul_zero, add_zero, Matrix.mul_neg, Matrix.neg_mul,
        Matrix.mul_assoc (E_neg s) A e7SympJ, hAJ]
      noncomm_ring
    rw [hz, Matrix.zero_apply]
  have hG_eq : G t = e7SympJ := by
    ext p q; rw [hG_const p q]
    simp [G, E_neg, E_bar]
  have hmul_id : NormedSpace.exp (t • A) * E_neg t = 1 := by
    dsimp [E_neg]
    have hc : Commute (t • A) (t • (-A)) := by
      change (t • A) * (t • (-A)) = (t • (-A)) * (t • A)
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [← Matrix.exp_add_of_commute _ _ hc, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp (t • A) * e7SympJ
      = NormedSpace.exp (t • A) * (E_neg t * e7SympJ * E_bar t) := by
          congr 1; exact hG_eq.symm
    _ = (NormedSpace.exp (t • A) * E_neg t) * e7SympJ * E_bar t := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = e7SympJ * E_bar t := by rw [hmul_id, Matrix.one_mul]

private noncomputable def e7ScBasis :
    Module.Basis (Fin 133) ℝ AdjointCompactSimpleGroup4D.e7Subalgebra :=
  (repAdBasisPkg (by decide : 2 ≤ 56) AdjointCompactSimpleGroup4D.e7Basis
    e7FundRho e7FundRho_skew e7FundRho_lie e7FundRho_irred_and_schur.1).1

private lemma e7ScBasis_spec :
    (∀ i j : Fin 133, frobInner (e7FundRho (e7ScBasis i)) (e7FundRho (e7ScBasis j)) =
      if i = j then 1 else 0) ∧
    (∀ x : AdjointCompactSimpleGroup4D.e7Subalgebra,
      (AdjointCompactSimpleGroup4D.genAdMatR e7ScBasis x)ᵀ =
        -AdjointCompactSimpleGroup4D.genAdMatR e7ScBasis x) :=
  (repAdBasisPkg (by decide : 2 ≤ 56) AdjointCompactSimpleGroup4D.e7Basis
    e7FundRho e7FundRho_skew e7FundRho_lie e7FundRho_irred_and_schur.1).2

/-- **EX4 (`E7ScCompactGroup`):** `E_7^{sc} ≤ SU(56)` (`d = 56`, `|Z| = 2`). That it is simply
connected is classical and is not proved in this file. -/
abbrev E7ScCompactGroup : Type :=
  SimpleRepGroup (by decide : 2 ≤ 56) e7ScBasis e7FundRho e7FundRho_lie
    e7FundRho_irred_and_schur.1 e7AmbSubgroup

instance instCompactSpaceE7Sc : CompactSpace E7ScCompactGroup :=
  isCompact_iff_compactSpace.mp
    (isClosed_repSubgroup (by decide : 2 ≤ 56) e7ScBasis e7FundRho e7FundRho_lie
      e7FundRho_irred_and_schur.1 e7AmbSubgroup isClosed_e7AmbSubgroup).isCompact

private lemma exp_two_pi_skew_three_eigs {B : Matrix (Fin 56) (Fin 56) ℂ}
    {d_sq : Fin 56 → ℂ} (hskew : Bᴴ = -B) (hsq : B * B = Matrix.diagonal d_sq)
    (hcases : ∀ k : Fin 56, d_sq k = 0 ∨ d_sq k = -1 ∨ d_sq k = (-1 / 4 : ℂ)) :
    NormedSpace.exp ((2 * Real.pi) • B) =
      Matrix.diagonal (fun k ↦ if d_sq k = (-1 / 4 : ℂ) then (-1 : ℂ) else 1) := by
  have hcol_zero : ∀ k : Fin 56, d_sq k = 0 → ∀ i : Fin 56, B i k = 0 := fun k hk0 i ↦ by
    have hdiag : (Bᴴ * B) k k = 0 := by
      rw [hskew, Matrix.neg_mul, Matrix.neg_apply, hsq, Matrix.diagonal_apply_eq, hk0, neg_zero]
    have hre := congrArg Complex.re hdiag
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.zero_re] at hre
    have hterm : ∀ m : Fin 56, (star (B m k) * B m k).re = Complex.normSq (B m k) := fun m ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hterm] at hre
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ Complex.normSq_nonneg (B m k)).mp hre
    exact Complex.normSq_eq_zero.mp (hall0 i (Finset.mem_univ i))
  let c0 (k : Fin 56) (s : ℝ) : ℂ :=
    if d_sq k = 0 then 1
    else if d_sq k = -1 then (Real.cos s : ℂ)
    else (Real.cos (s / 2) : ℂ)
  let c1 (k : Fin 56) (s : ℝ) : ℂ :=
    if d_sq k = 0 then 0
    else if d_sq k = -1 then (Real.sin s : ℂ)
    else (2 * Real.sin (s / 2) : ℂ)
  let C0 (s : ℝ) : Matrix (Fin 56) (Fin 56) ℂ := Matrix.diagonal (fun k ↦ c0 k s)
  let C1 (s : ℝ) : Matrix (Fin 56) (Fin 56) ℂ := Matrix.diagonal (fun k ↦ c1 k s)
  let F (s : ℝ) : Matrix (Fin 56) (Fin 56) ℂ := C0 s + B * C1 s
  let G (s : ℝ) : Matrix (Fin 56) (Fin 56) ℂ := NormedSpace.exp (s • (-B)) * F s
  have hd_c0 : ∀ (k : Fin 56) (s : ℝ),
      HasDerivAt (c0 k) (d_sq k * c1 k s) s := fun k s ↦ by
    dsimp [c0, c1]
    rcases hcases k with h0 | h1 | h4
    · simp only [h0, ↓reduceIte, zero_mul]; exact hasDerivAt_const s 1
    · have hn0 : (-1 : ℂ) ≠ 0 := by norm_num
      simp only [h1, hn0, ↓reduceIte]
      have hd := (Real.hasDerivAt_cos s).ofReal_comp
      exact hd.congr_deriv (by push_cast; ring)
    · have hn0 : (-1 / 4 : ℂ) ≠ 0 := by norm_num
      have hn1 : (-1 / 4 : ℂ) ≠ -1 := by norm_num
      simp only [h4, hn0, hn1, ↓reduceIte]
      have hd_half : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) s := by
        simpa using (hasDerivAt_id s).div_const (2 : ℝ)
      have hd := ((Real.hasDerivAt_cos (s / 2)).comp s hd_half).ofReal_comp
      exact hd.congr_deriv (by push_cast; ring)
  have hd_c1 : ∀ (k : Fin 56) (s : ℝ),
      HasDerivAt (c1 k) (if d_sq k = 0 then 0 else c0 k s) s := fun k s ↦ by
    dsimp [c0, c1]
    rcases hcases k with h0 | h1 | h4
    · simp only [h0, ↓reduceIte]; exact hasDerivAt_const s 0
    · have hn0 : (-1 : ℂ) ≠ 0 := by norm_num
      simp only [h1, hn0, ↓reduceIte]
      exact (Real.hasDerivAt_sin s).ofReal_comp
    · have hn0 : (-1 / 4 : ℂ) ≠ 0 := by norm_num
      have hn1 : (-1 / 4 : ℂ) ≠ -1 := by norm_num
      simp only [h4, hn0, hn1, ↓reduceIte]
      have hd_half : HasDerivAt (fun r : ℝ ↦ r / 2) (1 / 2) s := by
        simpa using (hasDerivAt_id s).div_const (2 : ℝ)
      have hd_sin := (Real.hasDerivAt_sin (s / 2)).comp s hd_half
      have hd := hd_sin.ofReal_comp.const_mul (2 : ℂ)
      exact hd.congr_deriv (by push_cast; ring)
  have hd_F : ∀ (s : ℝ) (i j : Fin 56),
      HasDerivAt (fun r ↦ F r i j) ((B * F s) i j) s := fun s i j ↦ by
    have hd0 : HasDerivAt (fun r ↦ C0 r i j) (((B * B) * C1 s) i j) s := by
      rw [hsq, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij; simp only [C0, Matrix.diagonal_apply_eq]; exact hd_c0 i s
      · simp only [C0, Matrix.diagonal_apply_ne _ hij]; exact hasDerivAt_const s 0
    have hd1 : HasDerivAt (fun r ↦ (B * C1 r) i j) ((B * C0 s) i j) s := by
      have hfn : (fun r ↦ (B * C1 r) i j) = fun r ↦ B i j * c1 j r := by
        ext r; simp [C1, Matrix.mul_diagonal]
      rw [hfn]
      refine ((hd_c1 j s).const_mul (B i j)).congr_deriv ?_
      simp only [C0, Matrix.mul_diagonal]
      by_cases hj0 : d_sq j = 0
      · simp [hj0, hcol_zero j hj0 i]
      · simp [hj0]
    exact (hd0.add hd1).congr_deriv (by simp [F, Matrix.mul_add, Matrix.mul_assoc]; ring)
  have hG_const : ∀ i j : Fin 56, G (2 * Real.pi) i j = G 0 i j := fun i j ↦ by
    refine complex_const_of_deriv_zero (f := fun r ↦ G r i j) (fun s ↦ ?_) (2 * Real.pi)
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 56))) fun m _ ↦
      (hasDerivAt_ex_matrix_exp_entry (-B) s i m).mul (hd_F s m j)
    refine (hsum.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
    swap
    · simp [G, Matrix.mul_apply]
    have hz : (NormedSpace.exp (s • (-B)) * (-B)) * F s +
        NormedSpace.exp (s • (-B)) * (B * F s) = 0 := by noncomm_ring
    have hz_ij := congrFun (congrFun hz i) j
    simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hz_ij
  have hG_eq : G (2 * Real.pi) = 1 := by
    ext i j; rw [hG_const i j]
    by_cases hij : i = j
    · subst hij
      simp only [G, F, C0, C1, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, c0, c1,
        zero_div, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
        mul_zero, ite_self, Matrix.diagonal_zero, add_zero,
        Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    · simp [G, F, C0, C1, c1, Matrix.diagonal_zero, Matrix.one_apply_ne hij]
  have hmul_id : NormedSpace.exp ((2 * Real.pi) • B) * NormedSpace.exp ((2 * Real.pi) • (-B)) =
      1 := by
    have hc : Commute ((2 * Real.pi) • B) ((2 * Real.pi) • (-B)) := by
      change ((2 * Real.pi) • B) * ((2 * Real.pi) • (-B)) =
        ((2 * Real.pi) • (-B)) * ((2 * Real.pi) • B)
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [← Matrix.exp_add_of_commute _ _ hc, smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  have hF_eq : F (2 * Real.pi) = NormedSpace.exp ((2 * Real.pi) • B) := by
    calc F (2 * Real.pi)
        = (NormedSpace.exp ((2 * Real.pi) • B) *
            NormedSpace.exp ((2 * Real.pi) • (-B))) * F (2 * Real.pi) := by
          rw [hmul_id, Matrix.one_mul]
      _ = NormedSpace.exp ((2 * Real.pi) • B) * G (2 * Real.pi) := by rw [Matrix.mul_assoc]
      _ = NormedSpace.exp ((2 * Real.pi) • B) := by rw [hG_eq, Matrix.mul_one]
  rw [← hF_eq]
  have hc1_zero : C1 (2 * Real.pi) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [C1, c1]
    · simp [C1, Matrix.diagonal_apply_ne _ hij]
  dsimp [F]
  rw [hc1_zero, Matrix.mul_zero, add_zero]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiv : 2 * Real.pi / 2 = Real.pi := by ring
    simp only [C0, c0, Matrix.diagonal_apply_eq, Real.cos_two_pi, hdiv, Real.cos_pi,
      Complex.ofReal_one, Complex.ofReal_neg]
    rcases hcases i with h0 | h1 | h4
    · have hn : (0 : ℂ) ≠ (-1 / 4 : ℂ) := by norm_num
      simp [h0, hn]
    · have hn0 : (-1 : ℂ) ≠ 0 := by norm_num
      have hn4 : (-1 : ℂ) ≠ (-1 / 4 : ℂ) := by norm_num
      simp [h1, hn0, hn4]
    · have hn0 : (-1 / 4 : ℂ) ≠ 0 := by norm_num
      have hn1 : (-1 / 4 : ℂ) ≠ -1 := by norm_num
      simp [h4, hn0, hn1]
  · simp [C0, Matrix.diagonal_apply_ne _ hij]

private lemma e7_bos78_sq_eq_diagonal :
    e7FundRho (e7Bos7Gen 3) * e7FundRho (e7Bos7Gen 3) =
      Matrix.diagonal (fun k : Fin 56 ↦
        if h1 : k.val < 12 then
          (if e7PosIdx ⟨k.val, h1⟩ = 7 ∨ e7PosIdx ⟨k.val, h1⟩ = e7OtherIdx 3 then (-1 : ℂ) else 0)
        else if h2 : k.val < 24 then
          (if e7PosIdx ⟨k.val - 12, by omega⟩ = 7 ∨
              e7PosIdx ⟨k.val - 12, by omega⟩ = e7OtherIdx 3 then (-1 : ℂ) else 0)
        else (-1 / 4 : ℂ)) := by
  refine Matrix.ext_of_mulVec_single fun k ↦ ?_
  rw [Matrix.diagonal_mulVec_single, ← e7CoordC_u k, ← Matrix.mulVec_mulVec,
    e7FundRho_mulVec_coord _ (e7U_mem_subspace k),
    e7FundRho_mulVec_coord _ (cpxSubspace_lie_mem (e7J0_comm _) (e7U_mem_subspace k))]
  have hbr : ⁅(e7Bos7Gen 3).1, ⁅(e7Bos7Gen 3).1, e7U k⁆⁆ =
      (if h1 : k.val < 12 then
        (if e7PosIdx ⟨k.val, h1⟩ = 7 ∨ e7PosIdx ⟨k.val, h1⟩ = e7OtherIdx 3 then (-1 : ℝ) else 0)
       else if h2 : k.val < 24 then
        (if e7PosIdx ⟨k.val - 12, by omega⟩ = 7 ∨
            e7PosIdx ⟨k.val - 12, by omega⟩ = e7OtherIdx 3 then (-1 : ℝ) else 0)
       else (-1 / 4 : ℝ)) • e7U k :=
    e7_bos7_sq_eU_ex 3 k
  change cpxCoordC e7J0 e7U ⁅(e7Bos7Gen 3).1, ⁅(e7Bos7Gen 3).1, e7U k⁆⁆ = _
  rw [hbr, cpxCoordC_smul]
  change _ • e7CoordC (e7U k) = _
  rw [e7CoordC_u k]
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    split_ifs <;> simp
  · simp [hik]

/-- Exact center cardinality `Nat.card (Subgroup.center E7ScCompactGroup) = 2`. -/
theorem e7ScCompactGroup_center_card : Nat.card (Subgroup.center E7ScCompactGroup) = 2 := by
  let g1 : E7ScCompactGroup :=
    repExp (by decide : 2 ≤ 56) e7ScBasis e7FundRho e7FundRho_skew e7FundRho_trace_zero
      e7FundRho_lie e7FundRho_irred_and_schur.1 e7AmbSubgroup exp_mem_e7AmbSubgroup
      e7R1Gen Real.pi
  let g2 : E7ScCompactGroup :=
    repExp (by decide : 2 ≤ 56) e7ScBasis e7FundRho e7FundRho_skew e7FundRho_trace_zero
      e7FundRho_lie e7FundRho_irred_and_schur.1 e7AmbSubgroup exp_mem_e7AmbSubgroup
      (e7Bos7Gen 3) (2 * Real.pi)
  let g_neg : E7ScCompactGroup := g1 * g2
  have hg1_mat : g1.1.1 = Matrix.diagonal (fun k : Fin 56 ↦ if k.val < 24 then -1 else 1) := by
    change NormedSpace.exp (Real.pi • e7FundRho e7R1Gen) = _
    rw [e7FundRho_r1_eq_diagonal, exp_smul_diagonal_ex]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, e7R1Eig]
      by_cases h12 : i.val < 12
      · have h24 : i.val < 24 := by omega
        simp only [h12, h24, ↓reduceIte, Complex.exp_pi_mul_I]
      · by_cases h24 : i.val < 24
        · simp only [h12, h24, ↓reduceIte]
          have heq : (Real.pi : ℂ) * -Complex.I =
              Real.pi * Complex.I - 2 * Real.pi * Complex.I := by ring
          rw [heq, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, div_one]
        · simp [h12, h24]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hg2_mat : g2.1.1 = Matrix.diagonal (fun k : Fin 56 ↦ if k.val < 24 then 1 else -1) := by
    change NormedSpace.exp ((2 * Real.pi) • e7FundRho (e7Bos7Gen 3)) = _
    rw [exp_two_pi_skew_three_eigs (e7FundRho_skew (e7Bos7Gen 3)) e7_bos78_sq_eq_diagonal
      (fun k ↦ by
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl))]
    congr 1; ext k
    by_cases hk24 : k.val < 24
    · by_cases hk12 : k.val < 12
      · simp only [hk12, hk24, ↓reduceDIte, ↓reduceIte]
        split_ifs <;> norm_num at *
      · simp only [hk12, hk24, ↓reduceDIte, ↓reduceIte]
        split_ifs <;> norm_num at *
    · have n12 : ¬ k.val < 12 := by omega
      simp [n12, hk24]
  have hg_neg_mat : g_neg.1.1 = (-1 : ℂ) • (1 : Matrix (Fin 56) (Fin 56) ℂ) := by
    change g1.1.1 * g2.1.1 = _
    rw [hg1_mat, hg2_mat, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases h24 : i.val < 24 <;> simp [h24]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hg_neg_cent : g_neg ∈ Subgroup.center E7ScCompactGroup := by
    rw [Subgroup.mem_center_iff]; intro h
    apply Subtype.ext; apply Subtype.ext
    change h.1.1 * g_neg.1.1 = g_neg.1.1 * h.1.1
    rw [hg_neg_mat, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, Matrix.one_mul]
  let phi : Fin 2 → Subgroup.center E7ScCompactGroup :=
    fun r ↦ if r.val = 0 then 1 else ⟨g_neg, hg_neg_cent⟩
  have hφ_inj : Function.Injective phi := fun a b hab ↦ by
    have hm := congrArg (fun z : Subgroup.center E7ScCompactGroup ↦ z.1.1.1 0 0) hab
    fin_cases a <;> fin_cases b <;> dsimp [phi] at hm ⊢
    · rw [hg_neg_mat] at hm; norm_num at hm
    · rw [hg_neg_mat] at hm; norm_num at hm
  have hφ_surj : Function.Surjective phi := by
    rintro ⟨g, hg⟩
    obtain ⟨c, hc_norm, hsc⟩ := (repCoverHom_ker_eq_center_and_scalar (by decide) (by decide)
      (by decide : 2 ≤ 56) e7ScBasis e7FundRho e7ScBasis_spec.1 e7ScBasis_spec.2
      e7FundRho_skew e7FundRho_trace_zero e7FundRho_lie e7FundRho_irred_and_schur.1
      e7FundRho_irred_and_schur.2 e7AmbSubgroup exp_mem_e7AmbSubgroup).2 g hg
    rcases g.2 with ⟨w, _, hw⟩
    have hc_real : c = star c := by
      have hg_eq : g.1.1 = w.1.1 := by rw [← hw]; rfl
      have hsymp : g.1.1 * e7SympJ = e7SympJ * g.1.1.map star := by rw [hg_eq]; exact w.2.1
      have h012 := congrFun (congrFun hsymp 0) 12
      have hs_map : (c • (1 : Matrix (Fin 56) (Fin 56) ℂ)).map star = star c • 1 := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · simp [Matrix.one_apply_ne h]
      rw [hsc, hs_map, Algebra.smul_mul_assoc, Matrix.one_mul, Algebra.mul_smul_comm,
        Matrix.mul_one] at h012
      have hj012 : e7SympJ 0 12 = 1 := by simp [e7SympJ]
      simpa [Matrix.smul_apply, hj012] using h012
    have hc2 : c ^ 2 = 1 := by
      have hu : (g.1.1 * g.1.1ᴴ) 0 0 = 1 :=
        congrFun (congrFun (Unitary.mem_iff.mp g.1.2).2 0) 0
      rw [hsc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, Matrix.one_mul, ← hc_real] at hu
      simpa [sq] using hu
    have hfac : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · refine ⟨0, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      change (1 : Matrix (Fin 56) (Fin 56) ℂ) = g.1.1
      rw [hsc, sub_eq_zero.mp h1, one_smul]
    · refine ⟨1, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      change g_neg.1.1 = g.1.1
      have hc_eq : c = -1 := by linear_combination hm1
      rw [hg_neg_mat, hsc, hc_eq]
  rw [← Nat.card_congr (Equiv.ofBijective phi ⟨hφ_inj, hφ_surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- `IsCompactConnectedSimpleLieGroup` witness for `E7ScCompactGroup` (`d = 56`, `|Z| = 2`). -/
noncomputable def e7ScIsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup E7ScCompactGroup :=
  simpleRepIsCompactConnectedSimpleLieGroup (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl : 2 ≤ 56)
    e7ScBasis e7FundRho e7ScBasis_spec.1 e7ScBasis_spec.2 e7FundRho_skew
    e7FundRho_trace_zero e7FundRho_lie e7FundRho_irred_and_schur.1 e7FundRho_irred_and_schur.2
    e7AmbSubgroup isClosed_e7AmbSubgroup exp_mem_e7AmbSubgroup
    CompactSimpleGaugeFamily.e7Sc.toCentralQuotientDatum e7ScCompactGroup_center_card

/-- Faithful `56`-dimensional gauge carrier `FaithfulGaugeCarrier E7ScCompactGroup 56`. -/
noncomputable def e7ScFaithfulGaugeCarrier : FaithfulGaugeCarrier E7ScCompactGroup 56 :=
  FaithfulGaugeCarrier.ofSimpleLieGroup e7ScIsCompactConnectedSimpleLieGroup
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h))

/-- Exact intrinsic Lie dimension `simpleLieDim e7ScIsCompactConnectedSimpleLieGroup = 133`. -/
theorem simpleLieDim_e7Sc_eq : simpleLieDim e7ScIsCompactConnectedSimpleLieGroup = 133 :=
  simpleLieDim_simpleRep_eq (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl : 2 ≤ 56)
    e7ScBasis e7FundRho e7ScBasis_spec.1 e7ScBasis_spec.2 e7FundRho_skew
    e7FundRho_trace_zero e7FundRho_lie e7FundRho_irred_and_schur.1 e7FundRho_irred_and_schur.2
    e7AmbSubgroup isClosed_e7AmbSubgroup exp_mem_e7AmbSubgroup
    CompactSimpleGaugeFamily.e7Sc.toCentralQuotientDatum e7ScCompactGroup_center_card

/-- Sharp `β ^ 1064 * exp (-(β *
  δ))` four-dimensional even-box Wilson plaquette bound for `E_7^{sc}`. -/
theorem e7Sc_plaquette_largeField_evenBox :
    8 * simpleLieDim e7ScIsCompactConnectedSimpleLieGroup = 1064 ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D E7ScCompactGroup e7ScIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ 56 - e7ScIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 1064 * Real.exp (-(β * δ)) := by
  have hdim := simpleLieDim_e7Sc_eq
  refine ⟨by rw [hdim], ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox e7ScIsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb; exact hb

/-- The adjoint group `E7AdCompactGroup` (`|Z| = 1`), the image of `E7ScCompactGroup` under
`e7Cover`, whose kernel has two elements. -/
abbrev E7AdCompactGroup : Type :=
  AdjointCompactSimpleGroup4D.AdjointCompactGroup e7ScBasis

/-- `IsCompactConnectedSimpleLieGroup` witness for `E7AdCompactGroup` (`d = 133`, `|Z| = 1`). -/
noncomputable def e7AdIsCompactConnectedSimpleLieGroup :
    IsCompactConnectedSimpleLieGroup E7AdCompactGroup :=
  AdjointCompactSimpleGroup4D.adjointIsCompactConnectedSimpleLieGroup e7ScBasis
    (by decide) (by decide) e7ScBasis_spec.2 LieAlgebra.IsSimple.eq_bot_or_eq_top
    (simple_nonabelian e7ScBasis (by decide))
    CompactSimpleGaugeFamily.e7Ad.toCentralQuotientDatum rfl

/-- Faithful `133`-dimensional gauge carrier `FaithfulGaugeCarrier E7AdCompactGroup 133`. -/
noncomputable def e7AdFaithfulGaugeCarrier : FaithfulGaugeCarrier E7AdCompactGroup 133 :=
  AdjointCompactSimpleGroup4D.adjointFaithfulGaugeCarrier e7ScBasis
    (by decide) (by decide) e7ScBasis_spec.2 LieAlgebra.IsSimple.eq_bot_or_eq_top
    (simple_nonabelian e7ScBasis (by decide))
    CompactSimpleGaugeFamily.e7Ad.toCentralQuotientDatum rfl

/-- Exact intrinsic Lie dimension `simpleLieDim e7AdIsCompactConnectedSimpleLieGroup = 133`. -/
theorem simpleLieDim_e7Ad_eq : simpleLieDim e7AdIsCompactConnectedSimpleLieGroup = 133 :=
  AdjointCompactSimpleGroup4D.simpleLieDim_adjoint_eq e7ScBasis
    (by decide) (by decide) e7ScBasis_spec.2 LieAlgebra.IsSimple.eq_bot_or_eq_top
    (simple_nonabelian e7ScBasis (by decide))
    CompactSimpleGaugeFamily.e7Ad.toCentralQuotientDatum rfl

/-- Sharp `β ^ 1064 * exp (-(β *
  δ))` four-dimensional even-box Wilson plaquette bound for `E_7^{ad}`. -/
theorem e7Ad_plaquette_largeField_evenBox :
    8 * simpleLieDim e7AdIsCompactConnectedSimpleLieGroup = 1064 ∧
    ∃ C_rate : ℝ, 0 < C_rate ∧
      ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
      ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
        wilsonProb4D E7AdCompactGroup e7AdIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq β N
            {U | δ ≤ 133 - e7AdIsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq
              (plaquetteHolonomy4D U p)} ≤
          C_rate * β ^ 1064 * Real.exp (-(β * δ)) := by
  have hdim := simpleLieDim_e7Ad_eq
  refine ⟨by rw [hdim], ?_⟩
  obtain ⟨C_rate, hC, hbound⟩ :=
    simple_lie_plaquette_largeField_evenBox e7AdIsCompactConnectedSimpleLieGroup
  refine ⟨C_rate, hC, fun {N} _ n hN {β} hβ p δ ↦ ?_⟩
  have hb := hbound n hN hβ p δ
  rw [hdim] at hb; exact hb

/-- Canonical central double cover `e7Cover : E7ScCompactGroup →* E7AdCompactGroup`. -/
noncomputable def e7Cover : E7ScCompactGroup →* E7AdCompactGroup :=
  repCoverHom (by decide : 2 ≤ 56) e7ScBasis e7FundRho e7ScBasis_spec.1 e7FundRho_lie
    e7FundRho_irred_and_schur.1 e7AmbSubgroup

theorem e7Cover_continuous : Continuous e7Cover :=
  continuous_repCoverHom (by decide : 2 ≤ 56) e7ScBasis e7FundRho e7ScBasis_spec.1 e7FundRho_lie
    e7FundRho_irred_and_schur.1 e7AmbSubgroup

theorem e7Cover_surjective : Function.Surjective e7Cover :=
  surjective_repCoverHom (by decide) (by decide) (by decide : 2 ≤ 56) e7ScBasis e7FundRho
    e7ScBasis_spec.1 e7ScBasis_spec.2 e7FundRho_skew e7FundRho_trace_zero e7FundRho_lie
    e7FundRho_irred_and_schur.1 e7AmbSubgroup exp_mem_e7AmbSubgroup

theorem e7Cover_ker_le_center : e7Cover.ker ≤ Subgroup.center E7ScCompactGroup :=
  (repCoverHom_ker_eq_center_and_scalar (by decide) (by decide) (by decide : 2 ≤ 56)
    e7ScBasis e7FundRho e7ScBasis_spec.1 e7ScBasis_spec.2 e7FundRho_skew e7FundRho_trace_zero
    e7FundRho_lie e7FundRho_irred_and_schur.1 e7FundRho_irred_and_schur.2 e7AmbSubgroup
    exp_mem_e7AmbSubgroup).1.le

theorem e7Cover_ker_card : Nat.card e7Cover.ker = 2 := by
  have heq := (repCoverHom_ker_eq_center_and_scalar (by decide) (by decide) (by decide : 2 ≤ 56)
    e7ScBasis e7FundRho e7ScBasis_spec.1 e7ScBasis_spec.2 e7FundRho_skew e7FundRho_trace_zero
    e7FundRho_lie e7FundRho_irred_and_schur.1 e7FundRho_irred_and_schur.2 e7AmbSubgroup
    exp_mem_e7AmbSubgroup).1
  rw [show e7Cover.ker = Subgroup.center E7ScCompactGroup from heq]
  exact e7ScCompactGroup_center_card

theorem e7Cover_probHaar :
    Measure.map e7Cover (probHaar E7ScCompactGroup) = probHaar E7AdCompactGroup :=
  exProbHaar_map_of_surjective e7Cover e7Cover_continuous e7Cover_surjective

end E7Section
/-!
## Section 6 (`EX5`): Unified Synthesis Across All `7` Exceptional Families
-/

/-- Predicate selecting the `7` exceptional members (`.g2, .f4, .e6Sc, .e6Ad, .e7Sc, .e7Ad, .e8`)
of the `20`-family classification `CompactSimpleGaugeFamily`. -/
def IsExceptionalFamily (F : CompactSimpleGaugeFamily) : Prop :=
  F = .g2 ∨ F = .f4 ∨ F = .e6Sc ∨ F = .e6Ad ∨ F = .e7Sc ∨ F = .e7Ad ∨ F = .e8

/-- **`EX5` (`exceptional7_central_cover_and_plaquette_largeField`).**
For every exceptional family `F` (`IsExceptionalFamily F`) there are:
1. a group `G` with its record `L` and a faithful carrier of dimension `L.repDim`, with
   `L.repDim = F.faithfulRepDim`, `L.quotientDatum = F.toCentralQuotientDatum` (which, with the
   record's field `hCenter_card`, gives the order of the centre of `G`) and
   `simpleLieDim L = F.lieDim`;
2. a second group `G_sc` with its record `L_sc`, `simpleLieDim L_sc = F.lieDim`, and a continuous
   surjective homomorphism `π : G_sc →* G` whose kernel lies in the centre and has `F.pi1Order`
   elements, and which maps Haar measure to Haar measure. The conjunct
   `L_sc.quotientDatum.pi1Order = 1` is a statement about a label: that `G_sc` is simply
   connected is not proved here, and for five of the seven families `G_sc` is `G` and `π` is the
   identity;
3. the four-dimensional single-plaquette large-field bound on boxes of even sides, for `1 ≤ β`:
   `wilsonProb4D G L.carrier.wilsonPlaq β N {U | δ ≤ L.repDim - s(U_p)} ≤
      C_rate * β ^ (8 * F.lieDim) * exp (-(β * δ))`. -/
theorem exceptional7_central_cover_and_plaquette_largeField
    (F : CompactSimpleGaugeFamily) (hF : IsExceptionalFamily F) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : SecondCountableTopology G)
      (_ : MeasurableSpace G) (_ : BorelSpace G)
      (L : IsCompactConnectedSimpleLieGroup G)
      (_ : FaithfulGaugeCarrier G L.repDim)
      (G_sc : Type) (_ : Group G_sc) (_ : TopologicalSpace G_sc) (_ : IsTopologicalGroup G_sc)
      (_ : CompactSpace G_sc) (_ : T2Space G_sc) (_ : SecondCountableTopology G_sc)
      (_ : MeasurableSpace G_sc) (_ : BorelSpace G_sc)
      (L_sc : IsCompactConnectedSimpleLieGroup G_sc)
      (_ : FaithfulGaugeCarrier G_sc L_sc.repDim)
      (π : G_sc →* G),
      Continuous π ∧
      Function.Surjective π ∧
      π.ker ≤ Subgroup.center G_sc ∧
      Nat.card π.ker = F.pi1Order ∧
      L.repDim = F.faithfulRepDim ∧
      L.quotientDatum = F.toCentralQuotientDatum ∧
      L_sc.quotientDatum.pi1Order = 1 ∧
      Measure.map π (probHaar G_sc) = probHaar G ∧
      simpleLieDim L = F.lieDim ∧
      simpleLieDim L_sc = F.lieDim ∧
      ∃ C_rate : ℝ, 0 < C_rate ∧
        ∀ {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ), (∀ μ, N μ = 2 * n μ) →
        ∀ {β : ℝ}, 1 ≤ β → ∀ (p : Plaquette4D N) (δ : ℝ),
          wilsonProb4D G L.carrier.wilsonPlaq β N
              {U | δ ≤ (L.repDim : ℝ) - L.carrier.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
            C_rate * β ^ (8 * F.lieDim) * Real.exp (-(β * δ)) := by
  have hid_ker : ∀ {H : Type} [Group H],
      (MonoidHom.id H).ker ≤ Subgroup.center H ∧ Nat.card (MonoidHom.id H).ker = 1 := by
    intro H _
    have hk : (MonoidHom.id H).ker = ⊥ := MonoidHom.ker_id
    rw [hk]
    exact ⟨bot_le, Nat.card_unique⟩
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨C_rate, hC, hplaq⟩ :=
      simple_lie_plaquette_largeField_evenBox g2IsCompactConnectedSimpleLieGroup
    refine ⟨G2CompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      g2IsCompactConnectedSimpleLieGroup, g2FaithfulGaugeCarrier,
      G2CompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      g2IsCompactConnectedSimpleLieGroup, g2FaithfulGaugeCarrier,
      MonoidHom.id G2CompactGroup, continuous_id, Function.surjective_id,
      hid_ker.1, hid_ker.2, rfl, rfl, rfl, Measure.map_id,
      simpleLieDim_g2_eq, simpleLieDim_g2_eq, C_rate, hC, ?_⟩
    intro N _ n hN β hβ p δ
    have hb := hplaq n hN hβ p δ
    rw [simpleLieDim_g2_eq] at hb; exact hb
  · obtain ⟨C_rate, hC, hplaq⟩ :=
      simple_lie_plaquette_largeField_evenBox f4IsCompactConnectedSimpleLieGroup
    refine ⟨F4CompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      f4IsCompactConnectedSimpleLieGroup, f4FaithfulGaugeCarrier,
      F4CompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      f4IsCompactConnectedSimpleLieGroup, f4FaithfulGaugeCarrier,
      MonoidHom.id F4CompactGroup, continuous_id, Function.surjective_id,
      hid_ker.1, hid_ker.2, rfl, rfl, rfl, Measure.map_id,
      simpleLieDim_f4_eq, simpleLieDim_f4_eq, C_rate, hC, ?_⟩
    intro N _ n hN β hβ p δ
    have hb := hplaq n hN hβ p δ
    rw [simpleLieDim_f4_eq] at hb; exact hb
  · obtain ⟨C_rate, hC, hplaq⟩ :=
      simple_lie_plaquette_largeField_evenBox e6ScIsCompactConnectedSimpleLieGroup
    refine ⟨E6ScCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e6ScIsCompactConnectedSimpleLieGroup, e6ScFaithfulGaugeCarrier,
      E6ScCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e6ScIsCompactConnectedSimpleLieGroup, e6ScFaithfulGaugeCarrier,
      MonoidHom.id E6ScCompactGroup, continuous_id, Function.surjective_id,
      hid_ker.1, hid_ker.2, rfl, rfl, rfl, Measure.map_id,
      simpleLieDim_e6Sc_eq, simpleLieDim_e6Sc_eq, C_rate, hC, ?_⟩
    intro N _ n hN β hβ p δ
    have hb := hplaq n hN hβ p δ
    rw [simpleLieDim_e6Sc_eq] at hb; exact hb
  · obtain ⟨C_rate, hC, hplaq⟩ :=
      simple_lie_plaquette_largeField_evenBox e6AdIsCompactConnectedSimpleLieGroup
    refine ⟨E6AdCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e6AdIsCompactConnectedSimpleLieGroup, e6AdFaithfulGaugeCarrier,
      E6ScCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e6ScIsCompactConnectedSimpleLieGroup, e6ScFaithfulGaugeCarrier,
      e6Cover, e6Cover_continuous, e6Cover_surjective,
      e6Cover_ker_le_center, e6Cover_ker_card, rfl, rfl, rfl, e6Cover_probHaar,
      simpleLieDim_e6Ad_eq, simpleLieDim_e6Sc_eq, C_rate, hC, ?_⟩
    intro N _ n hN β hβ p δ
    have hb := hplaq n hN hβ p δ
    rw [simpleLieDim_e6Ad_eq] at hb; exact hb
  · obtain ⟨C_rate, hC, hplaq⟩ :=
      simple_lie_plaquette_largeField_evenBox e7ScIsCompactConnectedSimpleLieGroup
    refine ⟨E7ScCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e7ScIsCompactConnectedSimpleLieGroup, e7ScFaithfulGaugeCarrier,
      E7ScCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e7ScIsCompactConnectedSimpleLieGroup, e7ScFaithfulGaugeCarrier,
      MonoidHom.id E7ScCompactGroup, continuous_id, Function.surjective_id,
      hid_ker.1, hid_ker.2, rfl, rfl, rfl, Measure.map_id,
      simpleLieDim_e7Sc_eq, simpleLieDim_e7Sc_eq, C_rate, hC, ?_⟩
    intro N _ n hN β hβ p δ
    have hb := hplaq n hN hβ p δ
    rw [simpleLieDim_e7Sc_eq] at hb; exact hb
  · obtain ⟨C_rate, hC, hplaq⟩ :=
      simple_lie_plaquette_largeField_evenBox e7AdIsCompactConnectedSimpleLieGroup
    refine ⟨E7AdCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e7AdIsCompactConnectedSimpleLieGroup, e7AdFaithfulGaugeCarrier,
      E7ScCompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e7ScIsCompactConnectedSimpleLieGroup, e7ScFaithfulGaugeCarrier,
      e7Cover, e7Cover_continuous, e7Cover_surjective,
      e7Cover_ker_le_center, e7Cover_ker_card, rfl, rfl, rfl, e7Cover_probHaar,
      simpleLieDim_e7Ad_eq, simpleLieDim_e7Sc_eq, C_rate, hC, ?_⟩
    intro N _ n hN β hβ p δ
    have hb := hplaq n hN hβ p δ
    rw [simpleLieDim_e7Ad_eq] at hb; exact hb
  · obtain ⟨C_rate, hC, hplaq⟩ :=
      simple_lie_plaquette_largeField_evenBox e8IsCompactConnectedSimpleLieGroup
    refine ⟨E8CompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e8IsCompactConnectedSimpleLieGroup, e8FaithfulGaugeCarrier,
      E8CompactGroup, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance,
      e8IsCompactConnectedSimpleLieGroup, e8FaithfulGaugeCarrier,
      MonoidHom.id E8CompactGroup, continuous_id, Function.surjective_id,
      hid_ker.1, hid_ker.2, rfl, rfl, rfl, Measure.map_id,
      simpleLieDim_e8_eq, simpleLieDim_e8_eq, C_rate, hC, ?_⟩
    intro N _ n hN β hβ p δ
    have hb := hplaq n hN hβ p δ
    rw [simpleLieDim_e8_eq] at hb; exact hb

end

end Aperanton.ExceptionalCompactLieGroups4D
