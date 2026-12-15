import Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D

set_option linter.style.header false

/-!
# Exact `1 × 2` Rectangle Domination, Equipartition Deficit-Ratio Bound, and Unconditional
  Dressed-Action Cutoff Removal (`UNB §55-bis`, stake `a4c599d9bc`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 55 (`a4c599d9bc`, indexed as `Section 55-bis` in `57844dba0f`), strictly before any code
in this file was written.

Section 53 (`BalabanThreeZoneCutoffAndDressedAnnulus4D`) carried Balaban's small-field cutoff
`χ_k = coarseSmallFieldCutoff F.wilsonPlaq δ_k` inside the effective RG weight `χ_k * B_k` and
reduced the global cutoff removal problem to a single exit-scale inequality on `M₀` (`BTZC4h`)
plus a small-field annulus ratio `δ_ann` on `(χ_mid - χ_c) * B_c`.  Unlike bare Wilson, a
dressed action `S_dressed = β S_W + c_rect S_rect + K_poly` with `c_rect < 0` or range-6 local
patches `Φ_loc` does not enjoy unit-stride chessboard reflection positivity directly.

This module proves an unconditional, zero-gauge-fixing comparison from any Symanzik +
plaquette-dominated dressed Boltzmann weight to bare Wilson at shifted couplings `β_±`:

1. **`SRDC1`:** Exact group factorization of every `1 × 2` rectangle `rect1x2Holonomy4D U x μ ν`
   (`μ ≠ ν`) into a conjugated adjacent plaquette times the base plaquette (inverted when `ν < μ`),
   global factor-`8` domination `0 ≤ 12 |Site4D N| d - symanzikRectAction4D ≤ 8 ∑_p D_p`, and the
   pointwise two-sided Wilson-deficit sandwich for every plaquette-dominated `dressedBoltzmann4D`.
2. **`SRDC2`:** Unconditional 4D Site-RP chessboard equipartition mean bound
   `ymExpect4D D_p ≤ (log C_rate + 8 dim 𝔤 log β) / β` (`1 ≤ β`, four-even `N`) and zero-calculus
   `Real.add_one_le_exp` Jensen bound on `wilsonDeficitPartition β_lo / wilsonDeficitPartition β_hi`
   (`1 ≤ β_lo ≤ β_hi`).
3. **`SRDC3`:** Unconditional dressed-action cutoff removal and small-field annulus `L¹` bounds
   `∫ (1 - χ_c) B_dressed ≤ ε_dr ∫ B_dressed` and
   `∫ (χ_mid - χ_c) B_dressed ≤ (ε_dr / (1 - ε_dr)) ∫ χ_c B_dressed` on every four-even torus.
4. **`SRDC4`:** Direct discharge of `BTZC4h` (`cutoffExit_to_generalRangeExit`) from `SRDC3` for
   every `CutoffBanachPolymerExitTheory` on even `M₀` with plaquette-dominated `Φ_loc` and exit
   bounds `ε_dr_h ≤ 1 / 10240`, `ε_dr_f ≤ 2 * (1 / 10240)`.

`W = 0` on classical `1 × 2` plaquette-product factorization, `Real.add_one_le_exp` Jensen bounds,
and 4D Site-RP chessboard equipartition.

## From which hypotheses

Each statement takes the hypotheses it names.  The comparison of `SRDC2` and `SRDC3` with
Wilson's weight carries the extensive factor
`6 * |Site4D N| * (β_hi - β_lo) * (log C_rate + 8 dim 𝔤 log β_lo) / β_lo` in the exponent, so
`ε_dr ≤ 1 / 10240` with a cutoff `δ_cut` that does not depend on the volume asks
`|Site4D N| * (β_hi - β_lo) * log β_lo / β_lo^2` small.  In `SRDC4` the plaquette domination of
the range-6 patch action `Φ_loc`
(`|localPatchAction4D Φ_loc U - localPatchAction4D Φ_loc 1| ≤ C_Φ ∑ D_p`) and the two bounds
`ε_dr ≤ 1 / 10240` are hypotheses.

## Origin

A text of the working directory of 2026-11-26, the ninth of a chain of seventeen texts: folder
`STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`SymanzikRectDominationAndDressedCutoffRemoval4D.lean`.  As found it did not compile (22 errors
on the repaired texts below it).  The repairs of 2026-12-14 are in proof bodies (the scripts
`chain9_fix1.cjs`, `chain9_fix2.cjs`, `chain9_fix3.cjs`, folder
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): a weight named by its local name
before a linear step, integrals of sums and differences with their functions written out, the
sum of a dependent `if` over the ordered pairs taken through the filter, and the sandwich with
its coupling and its rectangle coefficient named.  Statements: in `SRDC4` the constant field of
the two domination hypotheses is written with its type
(`(fun _ ↦ (1 : G) : Link4D (boxHalf4D M₀) → G)` and the same on the full box; as found the
statement did not elaborate, the box of the constant field was not determined); every other
statement is as found.
-/

set_option autoImplicit false

namespace Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.GradedBridgeReduction4D Aperanton.MonopoleFreeOpenCylinder4D
open Aperanton.PlaquetteChessboard4D Aperanton.EvenBoxPlaquetteChessboard4D
open Aperanton.CarrierSmallBallRate4D Aperanton.PerturbativeUVDriftCone4D
open Aperanton.KoteckyPreissSymanzikDress4D Aperanton.DressedDobrushinColdBase4D
open Aperanton.SymanzikPolymerLatticeReblock4D Aperanton.BlockedWeightSchurExtraction4D
open Aperanton.QuotientCoverAndUVEquiv4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.IntrinsicOrbitLaplacianAndBanachStep4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D

noncomputable section

/-! ## Section 1 (`SRDC1`): Exact `1 × 2` Rectangle Domination & Wilson-Deficit Sandwich -/

section SRDC1

private def repUnitary_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨F.rep.ρ g, ⟨F.rep.ρ_conjTranspose_mul g, F.rep.ρ_unitary g⟩⟩

private lemma frobNorm_rep_mul_left_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repUnitary_srdc F g) A

private lemma frobNorm_rep_mul_right_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * F.rep.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (repUnitary_srdc F g)

private lemma rep_inv_eq_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    F.rep.ρ g * F.rep.ρ g⁻¹ = 1 ∧ F.rep.ρ g⁻¹ * F.rep.ρ g = 1 :=
  ⟨by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
   by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma frobNorm_rep_sub_one_inv_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm (F.rep.ρ g⁻¹ - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ g * (F.rep.ρ g⁻¹ - 1) = 1 - F.rep.ρ g := by
    rw [mul_sub, mul_one, (rep_inv_eq_srdc F g).1]
  rw [← frobNorm_rep_mul_left_srdc F g (F.rep.ρ g⁻¹ - 1), heq, frobNorm_sub_rev]

private lemma frobNorm_rep_sub_one_conj_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h g : G) :
    frobNorm (F.rep.ρ (h * g * h⁻¹) - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ (h * g * h⁻¹) - 1 = F.rep.ρ h * (F.rep.ρ g - 1) * F.rep.ρ h⁻¹ := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul, mul_sub, sub_mul, mul_one, (rep_inv_eq_srdc F h).1]
  rw [heq, frobNorm_rep_mul_right_srdc F _ h⁻¹, frobNorm_rep_mul_left_srdc F h _]

private lemma frobNorm_rep_sub_one_mul_le_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ (g * h) - 1) ≤ frobNorm (F.rep.ρ g - 1) + frobNorm (F.rep.ρ h - 1) := by
  have heq : F.rep.ρ (g * h) - 1 = F.rep.ρ g * (F.rep.ρ h - 1) + (F.rep.ρ g - 1) := by
    rw [F.rep.ρ_mul, mul_sub, mul_one]; abel
  rw [heq]
  have h1 := frobNorm_add_le (F.rep.ρ g * (F.rep.ρ h - 1)) (F.rep.ρ g - 1)
  rw [frobNorm_rep_mul_left_srdc F g _] at h1
  linarith

private lemma wilsonDefect_nonneg_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    0 ≤ (d : ℝ) - F.wilsonPlaq g := by
  have h1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  rw [h1] at hid
  rw [hid]
  positivity

private lemma wilsonDefect_inv_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    (d : ℝ) - F.wilsonPlaq g⁻¹ = (d : ℝ) - F.wilsonPlaq g := by
  have h1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hi := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g⁻¹
  have hg := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  rw [h1] at hi hg
  rw [hi, hg, frobNorm_rep_sub_one_inv_srdc]

private lemma wilsonDefect_conj_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h g : G) :
    (d : ℝ) - F.wilsonPlaq (h * g * h⁻¹) = (d : ℝ) - F.wilsonPlaq g := by
  have h1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hc := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (h * g * h⁻¹)
  have hg := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  rw [h1] at hc hg
  rw [hc, hg, frobNorm_rep_sub_one_conj_srdc]

private lemma wilsonDefect_mul_le_two_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    (d : ℝ) - F.wilsonPlaq (g * h) ≤
      2 * ((d : ℝ) - F.wilsonPlaq g) + 2 * ((d : ℝ) - F.wilsonPlaq h) := by
  have h1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hgh := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (g * h)
  have hg := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F g
  have hh := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F h
  rw [h1] at hgh hg hh
  have htri := frobNorm_rep_sub_one_mul_le_srdc F g h
  have hsq : frobNorm (F.rep.ρ (g * h) - 1) ^ 2 ≤
      (frobNorm (F.rep.ρ g - 1) + frobNorm (F.rep.ρ h - 1)) ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
  have hab : (frobNorm (F.rep.ρ g - 1) + frobNorm (F.rep.ρ h - 1)) ^ 2 ≤
      2 * frobNorm (F.rep.ρ g - 1) ^ 2 + 2 * frobNorm (F.rep.ρ h - 1) ^ 2 := by
    nlinarith [sq_nonneg (frobNorm (F.rep.ρ g - 1) - frobNorm (F.rep.ρ h - 1))]
  linarith

/-- **`SRDC1a` (`rect1x2Holonomy4D_eq_conj_plaq_mul_plaq`):**
    Exact non-Abelian group factorization of every `1 × 2` rectangle `rect1x2Holonomy4D U x μ ν`
    (`μ ≠ ν`) into the link-`U(x, μ)`-conjugated adjacent plaquette at `shiftSite4D x μ` times the
    base plaquette at `x` (both inverted when `ν < μ`). -/
theorem rect1x2Holonomy4D_eq_conj_plaq_mul_plaq
    {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (μ ν : Fin 4) :
    (∀ hlt : μ < ν,
      rect1x2Holonomy4D U x μ ν =
        U (x, μ) * plaquetteHolonomy4D U (shiftSite4D x μ, ⟨(μ, ν), hlt⟩) * (U (x, μ))⁻¹ *
          plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩)) ∧
    (∀ hgt : ν < μ,
      rect1x2Holonomy4D U x μ ν =
        U (x, μ) * (plaquetteHolonomy4D U (shiftSite4D x μ, ⟨(ν, μ), hgt⟩))⁻¹ * (U (x, μ))⁻¹ *
          (plaquetteHolonomy4D U (x, ⟨(ν, μ), hgt⟩))⁻¹) := by
  constructor
  · intro hlt
    have hc : shiftSite4D (shiftSite4D x ν) μ = shiftSite4D (shiftSite4D x μ) ν :=
      shiftSite4D_comm x (ne_of_lt hlt).symm
    unfold rect1x2Holonomy4D plaquetteHolonomy4D
    dsimp only
    rw [hc]
    group
  · intro hgt
    have hc : shiftSite4D (shiftSite4D x ν) μ = shiftSite4D (shiftSite4D x μ) ν :=
      shiftSite4D_comm x (ne_of_lt hgt)
    unfold rect1x2Holonomy4D plaquetteHolonomy4D
    dsimp only
    rw [hc]
    group

private def shiftSite4DEquiv_srdc {N : Fin 4 → ℕ} (μ : Fin 4) : Equiv.Perm (Site4D N) where
  toFun := fun x ↦ shiftSite4D x μ
  invFun := fun x ↦ Function.update x μ (x μ - 1)
  left_inv := fun x ↦ by
    funext ν
    by_cases h : ν = μ
    · subst h; simp [shiftSite4D, add_sub_cancel_right]
    · simp [shiftSite4D, h]
  right_inv := fun x ↦ by
    funext ν
    by_cases h : ν = μ
    · subst h; simp [shiftSite4D, sub_add_cancel]
    · simp [shiftSite4D, h]

private lemma sum_shiftSite4D_eq_srdc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (μ : Fin 4) (f : Site4D N → ℝ) :
    ∑ x : Site4D N, f (shiftSite4D x μ) = ∑ x : Site4D N, f x :=
  Equiv.sum_comp (shiftSite4DEquiv_srdc μ) f

private lemma sum_symPlane_eq_two_mul_planes_srdc
    (g : {pq : Fin 4 × Fin 4 // pq.1 < pq.2} → ℝ) :
    (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
      (if h : μ < ν then g ⟨(μ, ν), h⟩
       else if h' : ν < μ then g ⟨(ν, μ), h'⟩ else 0)) =
      2 * ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, g pq := by
  let symG : Fin 4 → Fin 4 → ℝ := fun μ ν ↦
    if h : μ < ν then g ⟨(μ, ν), h⟩
    else if h' : ν < μ then g ⟨(ν, μ), h'⟩ else 0
  have hdiag : ∀ μ : Fin 4, symG μ μ = 0 := fun μ ↦ by
    dsimp only [symG]; simp
  have herase : ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, symG μ ν =
      ∑ μ : Fin 4, ∑ ν : Fin 4, symG μ ν := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hadd := Finset.add_sum_erase Finset.univ (symG μ) (Finset.mem_univ μ)
    rw [hdiag μ, zero_add] at hadd
    exact hadd
  have hprod : ∑ μ : Fin 4, ∑ ν : Fin 4, symG μ ν =
      ∑ pq : Fin 4 × Fin 4, symG pq.1 pq.2 :=
    (Fintype.sum_prod_type (fun pq : Fin 4 × Fin 4 ↦ symG pq.1 pq.2)).symm
  have hsplit : ∀ pq : Fin 4 × Fin 4,
      symG pq.1 pq.2 =
        (if h : pq.1 < pq.2 then g ⟨pq, h⟩ else 0) +
          (if h' : pq.2 < pq.1 then g ⟨(pq.2, pq.1), h'⟩ else 0) := fun ⟨μ, ν⟩ ↦ by
    dsimp only [symG]
    by_cases h : μ < ν
    · have hnot : ¬ ν < μ := lt_asymm h
      simp [h, hnot]
    · by_cases h' : ν < μ
      · simp [h, h']
      · simp [h, h']
  have hsub : ∑ pq : Fin 4 × Fin 4, (if h : pq.1 < pq.2 then g ⟨pq, h⟩ else 0) =
      ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, g pq := by
    have hfil : ∑ pq ∈ Finset.univ.filter (fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2),
        (if h : pq.1 < pq.2 then g ⟨pq, h⟩ else 0) =
        ∑ pq : Fin 4 × Fin 4, (if h : pq.1 < pq.2 then g ⟨pq, h⟩ else 0) :=
      Finset.sum_filter_of_ne fun pq _ hne ↦ by
        by_contra hlt
        exact hne (dite_eq_right hlt)
    rw [← hfil, Finset.sum_subtype (p := fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2)
      (Finset.univ.filter (fun pq : Fin 4 × Fin 4 ↦ pq.1 < pq.2)) (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun pq _ ↦ ?_
    exact dite_eq_left pq.2
  have hswap : ∑ pq : Fin 4 × Fin 4, (if h' : pq.2 < pq.1 then g ⟨(pq.2, pq.1), h'⟩ else 0) =
      ∑ pq : Fin 4 × Fin 4, (if h : pq.1 < pq.2 then g ⟨pq, h⟩ else 0) :=
    Equiv.sum_comp (Equiv.prodComm (Fin 4) (Fin 4))
      (fun pq : Fin 4 × Fin 4 ↦ if h : pq.1 < pq.2 then g ⟨pq, h⟩ else 0)
  calc ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, symG μ ν
      = ∑ pq : Fin 4 × Fin 4, symG pq.1 pq.2 := herase.trans hprod
    _ = ∑ pq : Fin 4 × Fin 4,
          ((if h : pq.1 < pq.2 then g ⟨pq, h⟩ else 0) +
            (if h' : pq.2 < pq.1 then g ⟨(pq.2, pq.1), h'⟩ else 0)) :=
        Finset.sum_congr rfl fun pq _ ↦ hsplit pq
    _ = (∑ pq : Fin 4 × Fin 4, (if h : pq.1 < pq.2 then g ⟨pq, h⟩ else 0)) +
          (∑ pq : Fin 4 × Fin 4, (if h' : pq.2 < pq.1 then g ⟨(pq.2, pq.1), h'⟩ else 0)) :=
        Finset.sum_add_distrib
    _ = 2 * ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, g pq := by
        rw [hswap, hsub]; ring

/-- **`SRDC1b` (`symanzikRect_deficit_le_eight_wilsonDeficit`):**
    Exact unconditional global factor-`8` domination of the `1 × 2` Symanzik rectangular deficit by
    the Wilson plaquette deficit on every periodic 4D lattice `N` and every
    `FaithfulGaugeCarrier G d`. -/
theorem symanzikRect_deficit_le_eight_wilsonDeficit
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (U : Link4D N → G) :
    0 ≤ 12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ) -
          symanzikRectAction4D F.wilsonPlaq U ∧
    12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ) -
        symanzikRectAction4D F.wilsonPlaq U ≤
      8 * ∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := by
  have h12 : 12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ) =
      ∑ _x : Site4D N, ∑ μ : Fin 4, ∑ _ν ∈ Finset.univ.erase μ, (d : ℝ) := by
    have herase_card : ∀ μ : Fin 4, (Finset.univ.erase μ).card = 3 := fun μ ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]
    simp only [Finset.sum_const, herase_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hdiff : 12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ) -
      symanzikRectAction4D F.wilsonPlaq U =
      ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        ((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U x μ ν)) := by
    rw [h12]
    unfold symanzikRectAction4D
    simp only [← Finset.sum_sub_distrib]
  have hnn : 0 ≤ 12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ) -
      symanzikRectAction4D F.wilsonPlaq U := by
    rw [hdiff]
    exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun μ _ ↦
      Finset.sum_nonneg fun ν _ ↦ wilsonDefect_nonneg_srdc F _
  refine ⟨hnn, ?_⟩
  let gPlane : {pq : Fin 4 × Fin 4 // pq.1 < pq.2} → ℝ := fun pq ↦
    ∑ x : Site4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, pq)))
  have hswap_x : ∑ x : Site4D N, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
        ((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U x μ ν)) =
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ x : Site4D N,
        ((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U x μ ν)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm
  have hpair : ∀ (μ : Fin 4) (ν : Fin 4), ν ∈ Finset.univ.erase μ →
      ∑ x : Site4D N, ((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U x μ ν)) ≤
        4 * (if h : μ < ν then gPlane ⟨(μ, ν), h⟩
             else if h' : ν < μ then gPlane ⟨(ν, μ), h'⟩ else 0) := by
    intro μ ν hν
    have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpt : ∀ x : Site4D N,
          (d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U x μ ν) ≤
            2 * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (shiftSite4D x μ, ⟨(μ, ν), hlt⟩))) +
              2 * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩))) := fun x ↦ by
        rw [(rect1x2Holonomy4D_eq_conj_plaq_mul_plaq U x μ ν).1 hlt]
        have hm := wilsonDefect_mul_le_two_srdc F
          (U (x, μ) * plaquetteHolonomy4D U (shiftSite4D x μ, ⟨(μ, ν), hlt⟩) * (U (x, μ))⁻¹)
          (plaquetteHolonomy4D U (x, ⟨(μ, ν), hlt⟩))
        rwa [wilsonDefect_conj_srdc] at hm
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_shiftSite4D_eq_srdc μ (fun y ↦
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (y, ⟨(μ, ν), hlt⟩)))] at hsum
      have hite : (if h : μ < ν then gPlane ⟨(μ, ν), h⟩
          else if h' : ν < μ then gPlane ⟨(ν, μ), h'⟩ else 0) = gPlane ⟨(μ, ν), hlt⟩ := by
        simp [hlt]
      rw [hite]
      dsimp only [gPlane]
      linarith
    · have hpt : ∀ x : Site4D N,
          (d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U x μ ν) ≤
            2 * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (shiftSite4D x μ, ⟨(ν, μ), hgt⟩))) +
              2 * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (x, ⟨(ν, μ), hgt⟩))) := fun x ↦ by
        rw [(rect1x2Holonomy4D_eq_conj_plaq_mul_plaq U x μ ν).2 hgt]
        have hm := wilsonDefect_mul_le_two_srdc F
          (U (x, μ) * (plaquetteHolonomy4D U (shiftSite4D x μ, ⟨(ν, μ), hgt⟩))⁻¹ * (U (x, μ))⁻¹)
          (plaquetteHolonomy4D U (x, ⟨(ν, μ), hgt⟩))⁻¹
        rwa [wilsonDefect_conj_srdc, wilsonDefect_inv_srdc, wilsonDefect_inv_srdc] at hm
      have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_shiftSite4D_eq_srdc μ (fun y ↦
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U (y, ⟨(ν, μ), hgt⟩)))] at hsum
      have hnot : ¬ μ < ν := lt_asymm hgt
      have hite : (if h : μ < ν then gPlane ⟨(μ, ν), h⟩
          else if h' : ν < μ then gPlane ⟨(ν, μ), h'⟩ else 0) = gPlane ⟨(ν, μ), hgt⟩ := by
        simp [hnot, hgt]
      rw [hite]
      dsimp only [gPlane]
      linarith
  have hplaq_sum : ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, gPlane pq =
      ∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := by
    dsimp only [gPlane]
    rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type
      (fun p : Plaquette4D N ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))).symm
  calc 12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ) - symanzikRectAction4D F.wilsonPlaq U
      = ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, ∑ x : Site4D N,
          ((d : ℝ) - F.wilsonPlaq (rect1x2Holonomy4D U x μ ν)) := hdiff.trans hswap_x
    _ ≤ ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          4 * (if h : μ < ν then gPlane ⟨(μ, ν), h⟩
               else if h' : ν < μ then gPlane ⟨(ν, μ), h'⟩ else 0) :=
        Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν hν ↦ hpair μ ν hν
    _ = 4 * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          (if h : μ < ν then gPlane ⟨(μ, ν), h⟩
           else if h' : ν < μ then gPlane ⟨(ν, μ), h'⟩ else 0) := by
        simp only [← Finset.mul_sum]
    _ = 4 * (2 * ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, gPlane pq) := by
        rw [sum_symPlane_eq_two_mul_planes_srdc]
    _ = 8 * ∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := by
        rw [hplaq_sum]; ring

/-- Normalized Wilson deficit Boltzmann weight `exp(-β ∑_p (d - F.wilsonPlaq (U_p)))` on
    `Link4D N → G`, proportional to `wilsonBoltzmann4D F.wilsonPlaq β` by the exact positive
    constant `exp(-β * |Plaquette4D N| * d)` and equal to `1` on the trivial vacuum `U = 1`. -/
def wilsonDeficitBoltzmann4D {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (β : ℝ) (U : Link4D N → G) : ℝ :=
  Real.exp (-(β * ∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))))

private lemma wilsonDeficitBoltzmann4D_eq_const_mul_srdc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (β : ℝ) (U : Link4D N → G) :
    wilsonDeficitBoltzmann4D F β U =
      Real.exp (-(β * (Fintype.card (Plaquette4D N) : ℝ) * (d : ℝ))) *
        wilsonBoltzmann4D F.wilsonPlaq β U := by
  unfold wilsonDeficitBoltzmann4D wilsonBoltzmann4D wilsonAction4D
  rw [← Real.exp_add]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma continuous_wilsonDeficitBoltzmann4D_srdc {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (β : ℝ) :
    Continuous (wilsonDeficitBoltzmann4D (N := N) F β) := by
  have heq : wilsonDeficitBoltzmann4D (N := N) F β =
      fun U ↦ Real.exp (-(β * (Fintype.card (Plaquette4D N) : ℝ) * (d : ℝ))) *
        wilsonBoltzmann4D F.wilsonPlaq β U :=
    funext fun U ↦ wilsonDeficitBoltzmann4D_eq_const_mul_srdc F β U
  rw [heq]
  exact continuous_const.mul (continuous_wilsonBoltzmann4D G F.continuous_wilsonPlaq β)

/-- **`SRDC1c` (`dressedBoltzmann4D_twoSided_wilsonDeficit_sandwich`):**
    Pointwise two-sided Wilson-deficit sandwich for every Symanzik + plaquette-dominated
    `dressedBoltzmann4D` on any periodic 4D lattice `N` and `FaithfulGaugeCarrier G d`. -/
theorem dressedBoltzmann4D_twoSided_wilsonDeficit_sandwich
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {β c_rect C_K η_abs K_ref : ℝ} {K_poly : (Link4D N → G) → ℝ}
    (hK_dom : ∀ U : Link4D N → G,
      |K_poly U - K_ref| ≤
        C_K * (∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) + η_abs)
    (U : Link4D N → G) :
    let S_def : ℝ :=
      ∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))
    let A_ref : ℝ :=
      β * (6 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ)) +
        c_rect * (12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ)) + K_ref
    let S_dr : ℝ :=
      wilsonAction4D F.wilsonPlaq β U + symanzikPolymerTilt F.wilsonPlaq c_rect K_poly U
    (β - 8 * |c_rect| - C_K) * S_def - η_abs ≤ A_ref - S_dr ∧
    A_ref - S_dr ≤ (β + 8 * |c_rect| + C_K) * S_def + η_abs ∧
    Real.exp (A_ref - η_abs) * wilsonDeficitBoltzmann4D F (β + 8 * |c_rect| + C_K) U ≤
      dressedBoltzmann4D F.wilsonPlaq β c_rect K_poly U ∧
    dressedBoltzmann4D F.wilsonPlaq β c_rect K_poly U ≤
      Real.exp (A_ref + η_abs) * wilsonDeficitBoltzmann4D F (β - 8 * |c_rect| - C_K) U := by
  dsimp only
  set S_def : ℝ := ∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))
  set S_rect_def : ℝ :=
    12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ) - symanzikRectAction4D F.wilsonPlaq U
  set A_ref : ℝ :=
    β * (6 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ)) +
      c_rect * (12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ)) + K_ref
  set S_dr : ℝ :=
    wilsonAction4D F.wilsonPlaq β U + symanzikPolymerTilt F.wilsonPlaq c_rect K_poly U
  have hcard_p : (Fintype.card (Plaquette4D N) : ℝ) = 6 * (Fintype.card (Site4D N) : ℝ) := by
    rw [card_plaquette4D N, card_site4D N]; push_cast; ring
  have hwil_diff : β * (6 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ)) -
      wilsonAction4D F.wilsonPlaq β U = β * S_def := by
    unfold wilsonAction4D
    dsimp only [S_def]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]
    ring
  have hact_diff : A_ref - S_dr = β * S_def + c_rect * S_rect_def - (K_poly U - K_ref) := by
    dsimp only [A_ref, S_dr, S_rect_def]
    unfold symanzikPolymerTilt
    linarith [hwil_diff]
  obtain ⟨hrect_nn, hrect_le⟩ := symanzikRect_deficit_le_eight_wilsonDeficit F U
  have hrect_abs : |c_rect * S_rect_def| ≤ 8 * |c_rect| * S_def := by
    rw [abs_mul, abs_of_nonneg hrect_nn]
    have hmul := mul_le_mul_of_nonneg_left hrect_le (abs_nonneg c_rect)
    linarith
  have hrect_bounds := abs_le.mp hrect_abs
  have hK_bounds := abs_le.mp (hK_dom U)
  have hlo_act : (β - 8 * |c_rect| - C_K) * S_def - η_abs ≤ A_ref - S_dr := by linarith
  have hhi_act : A_ref - S_dr ≤ (β + 8 * |c_rect| + C_K) * S_def + η_abs := by linarith
  have hB_eq : dressedBoltzmann4D F.wilsonPlaq β c_rect K_poly U = Real.exp S_dr := by
    unfold dressedBoltzmann4D wilsonBoltzmann4D
    rw [← Real.exp_add]
  have hlo_B : Real.exp (A_ref - η_abs) * wilsonDeficitBoltzmann4D F (β + 8 * |c_rect| + C_K) U ≤
      dressedBoltzmann4D F.wilsonPlaq β c_rect K_poly U := by
    rw [hB_eq]
    unfold wilsonDeficitBoltzmann4D
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhi_B : dressedBoltzmann4D F.wilsonPlaq β c_rect K_poly U ≤
      Real.exp (A_ref + η_abs) * wilsonDeficitBoltzmann4D F (β - 8 * |c_rect| - C_K) U := by
    rw [hB_eq]
    unfold wilsonDeficitBoltzmann4D
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  exact ⟨hlo_act, hhi_act, hlo_B, hhi_B⟩

end SRDC1

/-! ## Section 2 (`SRDC2`): Equipartition Mean and Deficit-Partition Log-Ratio Bounds -/

section SRDC2

/-- Canonical positive chessboard exponential-moment rate constant `C_ball⁻¹ ^ 16 * exp 384`
    extracted from `faithful_ball_mass_ge F` for a `FaithfulGaugeCarrier G d`. -/
def faithfulRateConst
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) : ℝ :=
  ((faithful_ball_mass_ge F).choose)⁻¹ ^ 16 * Real.exp 384

theorem faithfulRateConst_pos
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    0 < faithfulRateConst G F := by
  unfold faithfulRateConst
  have hC_pos : 0 < (faithful_ball_mass_ge F).choose := (faithful_ball_mass_ge F).choose_spec.1
  positivity

private lemma faithful_exp_plaquette_deficit_le_evenBox_srdc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β : ℝ} (hβ : 1 ≤ β) (p : Plaquette4D N) :
    ymExpect4D G F.wilsonPlaq β N
        (fun U ↦ Real.exp (β * ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))) ≤
      faithfulRateConst G F * β ^ (8 * Module.finrank ℝ F.lieAlg) := by
  set C_ball : ℝ := (faithful_ball_mass_ge F).choose
  have hC_pos : 0 < C_ball := (faithful_ball_mass_ge F).choose_spec.1
  have hball : ∀ r : ℝ, 0 < r → r ≤ 1 →
      C_ball * r ^ (Module.finrank ℝ F.lieAlg) ≤
        ((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal :=
    (faithful_ball_mass_ge F).choose_spec.2
  set k_dim : ℕ := Module.finrank ℝ F.lieAlg
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
  have hsqrt1 : 1 ≤ Real.sqrt β := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ
  set r : ℝ := 1 / Real.sqrt β
  have hr0 : 0 < r := div_pos zero_lt_one hsqrt
  have hr1 : r ≤ 1 := (div_le_one hsqrt).mpr hsqrt1
  have hr2 : r ^ 2 = 1 / β := by
    dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt hβ0.le]
  have hplaq_eq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hW : IsOpen {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2} :=
    isOpen_lt (continuous_const.sub (continuous_charPlaq G F.rep)) continuous_const
  have h1W : (1 : G) ∈ {g : G | (d : ℝ) - charPlaq G F.rep g < r ^ 2} := by
    change (d : ℝ) - charPlaq G F.rep 1 < r ^ 2
    rw [charPlaq_one_dim, sub_self]
    exact sq_pos_of_pos hr0
  have hmax : ∀ g : G, charPlaq G F.rep g ≤ charPlaq G F.rep 1 := fun g ↦ by
    rw [charPlaq_one_dim]
    exact (le_abs_self _).trans (abs_charPlaq_le_dim G F.rep g)
  have hPC := ymExpect4D_exp_plaquette_deficit_le_evenBox n hN
    (continuous_charPlaq G F.rep) (charPlaq_conj G F.rep)
    (charPlaq_inv G F.rep) hmax hW h1W
    (m := (d : ℝ) - 16 * r ^ 2)
    (fun a ha b hb c hc e he ↦ carrier_plaquette_floor F.rep ha hb hc he) hβ0.le le_rfl p
  rw [charPlaq_one_dim, ← hplaq_eq] at hPC
  have hexp384 : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * r ^ 2)) = 384 := by
    have h1 : 24 * β * ((d : ℝ) - ((d : ℝ) - 16 * r ^ 2)) = 384 * (β * r ^ 2) := by ring
    rw [h1, hr2, mul_one_div, div_self hβ0.ne', mul_one]
  rw [hexp384] at hPC
  have hv := hball r hr0 hr1
  have hv0 : 0 < C_ball * r ^ k_dim := mul_pos hC_pos (pow_pos hr0 _)
  have hinv : (((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal)⁻¹ ≤
      (C_ball * r ^ k_dim)⁻¹ := inv_anti₀ hv0 hv
  have hpow16 : (((probHaar G) {g : G | (d : ℝ) - F.wilsonPlaq g < r ^ 2}).toReal)⁻¹ ^ 16 ≤
      ((C_ball * r ^ k_dim)⁻¹) ^ 16 :=
    pow_le_pow_left₀ (inv_nonneg.mpr ENNReal.toReal_nonneg) hinv 16
  have hr_pow : ((r ^ k_dim)⁻¹) ^ 16 = β ^ (8 * k_dim) := by
    have hk16 : k_dim * 16 = 2 * (8 * k_dim) := by ring
    rw [← inv_pow, ← pow_mul, hk16, pow_mul, inv_pow, hr2, one_div, inv_inv]
  have halg : ((C_ball * r ^ k_dim)⁻¹) ^ 16 * Real.exp 384 =
      faithfulRateConst G F * β ^ (8 * k_dim) := by
    unfold faithfulRateConst
    rw [mul_inv, mul_pow, hr_pow]
    ring
  exact hPC.trans ((mul_le_mul_of_nonneg_right hpow16 (Real.exp_pos _).le).trans_eq halg)

private lemma faithful_plaquette_largeField_const_evenBox_srdc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β : ℝ} (hβ : 1 ≤ β) (p : Plaquette4D N) (δ : ℝ) :
    wilsonProb4D G F.wilsonPlaq β N
        {U | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)} ≤
      faithfulRateConst G F * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) := by
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hmom := faithful_exp_plaquette_deficit_le_evenBox_srdc G F n hN hβ p
  have hplaq_eq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hch := wilsonProb4D_deficit_le_of_expMoment (continuous_charPlaq G F.rep)
    β p (θ := β) (δ := δ) (K := faithfulRateConst G F * β ^ (8 * Module.finrank ℝ F.lieAlg))
    hβ0.le (by rw [charPlaq_one_dim, ← hplaq_eq]; exact hmom)
  rw [charPlaq_one_dim, ← hplaq_eq] at hch
  exact hch.trans (le_of_eq (mul_comm _ _))

/-- **`SRDC2a` (`faithful_plaquette_equipartition_mean_evenBox`):**
    Unconditional 4D Site-RP chessboard equipartition mean bound proved strictly via
    `Real.add_one_le_exp` (zero calculus dependencies): on every four-even torus `N μ = 2 * n μ`
    and at every coupling `1 ≤ β`,
    `ymExpect4D G F.wilsonPlaq β N D_p ≤ (log (faithfulRateConst G F) + 8 dim 𝔤 log β) / β`. -/
theorem faithful_plaquette_equipartition_mean_evenBox
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β : ℝ} (hβ : 1 ≤ β) (p : Plaquette4D N) :
    ymExpect4D G F.wilsonPlaq β N
        (fun U ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) ≤
      (Real.log (faithfulRateConst G F) +
        8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β) / β := by
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos hβ
  have hs := F.continuous_wilsonPlaq
  have hC_pos : 0 < faithfulRateConst G F := faithfulRateConst_pos G F
  set M : ℝ := faithfulRateConst G F * β ^ (8 * Module.finrank ℝ F.lieAlg)
  have hM_pos : 0 < M := mul_pos hC_pos (pow_pos hβ0 _)
  have hlogM : Real.log M =
      Real.log (faithfulRateConst G F) + 8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β := by
    dsimp only [M]
    rw [Real.log_mul hC_pos.ne' (pow_pos hβ0 _).ne', Real.log_pow]
    push_cast
    ring
  let wB : (Link4D N → G) → ℝ := wilsonBoltzmann4D F.wilsonPlaq β
  let Dp : (Link4D N → G) → ℝ := fun U ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)
  have hwB_cont : Continuous wB := continuous_wilsonBoltzmann4D G hs β
  have hDp_cont : Continuous Dp :=
    continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  have hZ_pos : 0 < wilsonPartition4D G F.wilsonPlaq β N := wilsonPartition4D_pos G hs β N
  have hpt : ∀ U : Link4D N → G,
      β * (wB U * Dp U) + (1 - Real.log M) * wB U ≤
        (1 / M) * (wB U * Real.exp (β * Dp U)) := fun U ↦ by
    have h1 := Real.add_one_le_exp (β * Dp U - Real.log M)
    have hexp : Real.exp (β * Dp U - Real.log M) = (1 / M) * Real.exp (β * Dp U) := by
      rw [Real.exp_sub, Real.exp_log hM_pos, div_eq_mul_inv, one_div, mul_comm]
    rw [hexp] at h1
    have hw0 : 0 ≤ wB U := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left h1 hw0
    linarith
  have hi1 : Integrable (fun U ↦ β * (wB U * Dp U)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul (hwB_cont.mul hDp_cont))
  have hi2 : Integrable (fun U ↦ (1 - Real.log M) * wB U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hwB_cont)
  have hi3 : Integrable (fun U ↦ (1 / M) * (wB U * Real.exp (β * Dp U))) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G
      (continuous_const.mul (hwB_cont.mul (Real.continuous_exp.comp
        (continuous_const.mul hDp_cont))))
  have hmono : (∫ U, (β * (wB U * Dp U) + (1 - Real.log M) * wB U) ∂(linkHaar4D G N)) ≤
      ∫ U, (1 / M) * (wB U * Real.exp (β * Dp U)) ∂(linkHaar4D G N) :=
    MeasureTheory.integral_mono (hi1.add hi2) hi3 hpt
  rw [MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hmono
  have hdiv : β * ymExpect4D G F.wilsonPlaq β N Dp + (1 - Real.log M) ≤
      (1 / M) * ymExpect4D G F.wilsonPlaq β N (fun U ↦ Real.exp (β * Dp U)) := by
    unfold ymExpect4D
    have hdiv0 := div_le_div_of_nonneg_right hmono hZ_pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at hdiv0
    have hZ_eq : (∫ U : Link4D N → G, wB U ∂(linkHaar4D G N)) /
        wilsonPartition4D G F.wilsonPlaq β N = 1 :=
      div_self hZ_pos.ne'
    rw [hZ_eq, mul_one] at hdiv0
    exact hdiv0
  have hmom := faithful_exp_plaquette_deficit_le_evenBox_srdc G F n hN hβ p
  have hrhs : (1 / M) * ymExpect4D G F.wilsonPlaq β N (fun U ↦ Real.exp (β * Dp U)) ≤ 1 := by
    calc (1 / M) * ymExpect4D G F.wilsonPlaq β N (fun U ↦ Real.exp (β * Dp U))
        ≤ (1 / M) * M := mul_le_mul_of_nonneg_left hmom (by positivity)
      _ = 1 := one_div_mul_cancel hM_pos.ne'
  have hβD : β * ymExpect4D G F.wilsonPlaq β N Dp ≤ Real.log M := by linarith
  rw [← hlogM]
  exact (le_div_iff₀' hβ0).mpr hβD

/-- Deficit-normalized Wilson partition function `∫ exp(-β ∑_p D_p(U)) dμ_Haar` on
    `Link4D N → G`. -/
def wilsonDeficitPartition
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  ∫ U : Link4D N → G, wilsonDeficitBoltzmann4D F β U ∂(linkHaar4D G N)

private lemma wilsonDeficitPartition_eq_const_mul_srdc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    wilsonDeficitPartition G F β N =
      Real.exp (-(β * (Fintype.card (Plaquette4D N) : ℝ) * (d : ℝ))) *
        wilsonPartition4D G F.wilsonPlaq β N := by
  unfold wilsonDeficitPartition wilsonPartition4D
  simp_rw [wilsonDeficitBoltzmann4D_eq_const_mul_srdc]
  exact MeasureTheory.integral_const_mul _ _

private lemma wilsonDeficitPartition_pos_srdc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (β : ℝ)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    0 < wilsonDeficitPartition G F β N := by
  rw [wilsonDeficitPartition_eq_const_mul_srdc]
  exact mul_pos (Real.exp_pos _) (wilsonPartition4D_pos G F.continuous_wilsonPlaq β N)

/-- **`SRDC2b` (`wilsonDeficitPartition_logRatio_le_evenBox`):**
    Zero-calculus `Real.add_one_le_exp` Jensen bound on the ratio of deficit-normalized Wilson
    partition functions `wilsonDeficitPartition G F β_lo N / wilsonDeficitPartition G F β_hi N` for
    all `1 ≤ β_lo ≤ β_hi` on every four-even torus `N μ = 2 * n μ`. -/
theorem wilsonDeficitPartition_logRatio_le_evenBox
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β_lo β_hi : ℝ} (hβ_lo : 1 ≤ β_lo) (hβ_le : β_lo ≤ β_hi) :
    wilsonDeficitPartition G F β_lo N / wilsonDeficitPartition G F β_hi N ≤
      Real.exp (6 * (Fintype.card (Site4D N) : ℝ) * (β_hi - β_lo) *
        (Real.log (faithfulRateConst G F) +
          8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo) := by
  have hs := F.continuous_wilsonPlaq
  have hΔ_nn : 0 ≤ β_hi - β_lo := sub_nonneg.mpr hβ_le
  set Δβ : ℝ := β_hi - β_lo
  let S_def : (Link4D N → G) → ℝ := fun U ↦
    ∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))
  have hS_cont : Continuous S_def :=
    continuous_finsetSum _ fun p _ ↦
      continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))
  let w_lo : (Link4D N → G) → ℝ := wilsonDeficitBoltzmann4D F β_lo
  let w_hi : (Link4D N → G) → ℝ := wilsonDeficitBoltzmann4D F β_hi
  have hwlo_cont : Continuous w_lo := continuous_wilsonDeficitBoltzmann4D_srdc G F β_lo
  have hwhi_cont : Continuous w_hi := continuous_wilsonDeficitBoltzmann4D_srdc G F β_hi
  have hZlo_pos : 0 < wilsonDeficitPartition G F β_lo N :=
    wilsonDeficitPartition_pos_srdc G F β_lo N
  have hZhi_pos : 0 < wilsonDeficitPartition G F β_hi N :=
    wilsonDeficitPartition_pos_srdc G F β_hi N
  set μ_def : ℝ :=
    (∫ U : Link4D N → G, w_lo U * S_def U ∂(linkHaar4D G N)) /
      wilsonDeficitPartition G F β_lo N
  have hμ_eq : μ_def = ∑ p : Plaquette4D N,
      ymExpect4D G F.wilsonPlaq β_lo N
        (fun U ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := by
    set c_lo : ℝ := Real.exp (-(β_lo * (Fintype.card (Plaquette4D N) : ℝ) * (d : ℝ)))
    have hc_pos : 0 < c_lo := Real.exp_pos _
    have hnum : ∫ U : Link4D N → G, w_lo U * S_def U ∂(linkHaar4D G N) =
        c_lo * ∫ U : Link4D N → G,
          wilsonBoltzmann4D F.wilsonPlaq β_lo U * S_def U ∂(linkHaar4D G N) := by
      have hfn : ∀ U, w_lo U * S_def U =
          c_lo * (wilsonBoltzmann4D F.wilsonPlaq β_lo U * S_def U) := fun U ↦ by
        dsimp only [w_lo, c_lo]
        rw [wilsonDeficitBoltzmann4D_eq_const_mul_srdc, mul_assoc]
      simp_rw [hfn]
      exact MeasureTheory.integral_const_mul _ _
    have hden : wilsonDeficitPartition G F β_lo N =
        c_lo * wilsonPartition4D G F.wilsonPlaq β_lo N :=
      wilsonDeficitPartition_eq_const_mul_srdc G F β_lo N
    dsimp only [μ_def]
    rw [hnum, hden, mul_div_mul_left _ _ hc_pos.ne']
    have hsum_fn : ∀ U : Link4D N → G,
        wilsonBoltzmann4D F.wilsonPlaq β_lo U * S_def U =
          ∑ p : Plaquette4D N,
            wilsonBoltzmann4D F.wilsonPlaq β_lo U *
              ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)) := fun U ↦
      Finset.mul_sum _ _ _
    simp_rw [hsum_fn]
    have hint_p : ∀ p ∈ (Finset.univ : Finset (Plaquette4D N)), Integrable
        (fun U : Link4D N → G ↦ wilsonBoltzmann4D F.wilsonPlaq β_lo U *
          ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) (linkHaar4D G N) := fun p _ ↦
      integrable_continuous_linkHaar4D G
        ((continuous_wilsonBoltzmann4D G hs β_lo).mul
          (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p))))
    rw [integral_finsetSum Finset.univ hint_p, Finset.sum_div]
    rfl
  have hcard_p : (Fintype.card (Plaquette4D N) : ℝ) = 6 * (Fintype.card (Site4D N) : ℝ) := by
    rw [card_plaquette4D N, card_site4D N]; push_cast; ring
  have hμ_le : μ_def ≤ 6 * (Fintype.card (Site4D N) : ℝ) *
      ((Real.log (faithfulRateConst G F) +
        8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo) := by
    rw [hμ_eq]
    calc ∑ p : Plaquette4D N,
          ymExpect4D G F.wilsonPlaq β_lo N
            (fun U ↦ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))
        ≤ ∑ _p : Plaquette4D N,
            ((Real.log (faithfulRateConst G F) +
              8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo) :=
          Finset.sum_le_sum fun p _ ↦
            faithful_plaquette_equipartition_mean_evenBox G F n hN hβ_lo p
      _ = 6 * (Fintype.card (Site4D N) : ℝ) *
            ((Real.log (faithfulRateConst G F) +
              8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]
  have hpt : ∀ U : Link4D N → G,
      (1 + Δβ * μ_def) * w_lo U - Δβ * (w_lo U * S_def U) ≤
        Real.exp (Δβ * μ_def) * w_hi U := fun U ↦ by
    have h1 := Real.add_one_le_exp (-(Δβ * (S_def U - μ_def)))
    have hw_rel : w_lo U * Real.exp (-(Δβ * (S_def U - μ_def))) =
        Real.exp (Δβ * μ_def) * w_hi U := by
      dsimp only [w_lo, w_hi, Δβ, S_def]
      unfold wilsonDeficitBoltzmann4D
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hw0 : 0 ≤ w_lo U := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left h1 hw0
    rw [hw_rel] at hmul
    linarith
  have hi1 : Integrable (fun U ↦ (1 + Δβ * μ_def) * w_lo U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hwlo_cont)
  have hi2 : Integrable (fun U ↦ Δβ * (w_lo U * S_def U)) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul (hwlo_cont.mul hS_cont))
  have hi3 : Integrable (fun U ↦ Real.exp (Δβ * μ_def) * w_hi U) (linkHaar4D G N) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hwhi_cont)
  have hmono : (∫ U, ((1 + Δβ * μ_def) * w_lo U - Δβ * (w_lo U * S_def U))
        ∂(linkHaar4D G N)) ≤
      ∫ U, Real.exp (Δβ * μ_def) * w_hi U ∂(linkHaar4D G N) :=
    MeasureTheory.integral_mono (hi1.sub hi2) hi3 hpt
  rw [MeasureTheory.integral_sub hi1 hi2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hmono
  have hμ_cancel : ∫ U : Link4D N → G, w_lo U * S_def U ∂(linkHaar4D G N) =
      μ_def * wilsonDeficitPartition G F β_lo N :=
    (div_mul_cancel₀ _ hZlo_pos.ne').symm
  have hZ_ineq : wilsonDeficitPartition G F β_lo N ≤
      Real.exp (Δβ * μ_def) * wilsonDeficitPartition G F β_hi N := by
    have hlo_eq : ∫ U : Link4D N → G, w_lo U ∂(linkHaar4D G N) =
        wilsonDeficitPartition G F β_lo N := rfl
    have hhi_eq : ∫ U : Link4D N → G, w_hi U ∂(linkHaar4D G N) =
        wilsonDeficitPartition G F β_hi N := rfl
    rw [hlo_eq, hhi_eq, hμ_cancel] at hmono
    linarith
  have hratio : wilsonDeficitPartition G F β_lo N / wilsonDeficitPartition G F β_hi N ≤
      Real.exp (Δβ * μ_def) :=
    (div_le_iff₀ hZhi_pos).mpr hZ_ineq
  have hexp_le : Δβ * μ_def ≤
      6 * (Fintype.card (Site4D N) : ℝ) * (β_hi - β_lo) *
        (Real.log (faithfulRateConst G F) +
          8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo := by
    have hmul := mul_le_mul_of_nonneg_left hμ_le hΔ_nn
    have halg : Δβ * (6 * (Fintype.card (Site4D N) : ℝ) *
        ((Real.log (faithfulRateConst G F) +
          8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo)) =
        6 * (Fintype.card (Site4D N) : ℝ) * (β_hi - β_lo) *
          (Real.log (faithfulRateConst G F) +
            8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo := by
      dsimp only [Δβ]; ring
    linarith
  exact hratio.trans (Real.exp_le_exp.mpr hexp_le)

end SRDC2

/-! ## Section 3 (`SRDC3`): Unconditional Dressed-Action Cutoff Removal and Annulus `L¹` Bounds -/

section SRDC3

private lemma wilsonPlaq_conj_srdc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
    inv_mul_cancel, F.rep.ρ_one, one_mul]

/-- Explicit dressed-action cutoff-removal factor `ε_dr` arising from the global Wilson-deficit
    sandwich (`SRDC1`), chessboard large-field union bound (`SRDC2`), and zero-calculus Jensen
    deficit-partition ratio (`SRDC2b`). -/
def dressedCutoffBound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (β c_rect C_K η_abs δ : ℝ) : ℝ :=
  let β_lo : ℝ := β - 8 * |c_rect| - C_K
  let β_hi : ℝ := β + 8 * |c_rect| + C_K
  let C_rate : ℝ := faithfulRateConst G F
  6 * (Fintype.card (Site4D N) : ℝ) * C_rate *
    β_lo ^ (8 * Module.finrank ℝ F.lieAlg) *
    Real.exp (-(β_lo * δ) + 2 * η_abs +
      6 * (Fintype.card (Site4D N) : ℝ) * (β_hi - β_lo) *
        (Real.log C_rate + 8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo)

private lemma bareWilson_deficit_cutoff_l1_le_srdc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β δ : ℝ} (hβ : 1 ≤ β) (hδ : 0 < δ) :
    ∫ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ U) *
        wilsonDeficitBoltzmann4D F β U ∂(linkHaar4D G N) ≤
      6 * (Fintype.card (Site4D N) : ℝ) * faithfulRateConst G F *
        β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) *
        wilsonDeficitPartition G F β N := by
  have hs := F.continuous_wilsonPlaq
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  obtain ⟨hχ_cont, _, _, _, _, hχ_union, hfac_props⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := N) hs (wilsonPlaq_conj_srdc F) hδ
  let wB : (Link4D N → G) → ℝ := wilsonBoltzmann4D F.wilsonPlaq β
  have hwB_cont : Continuous wB := continuous_wilsonBoltzmann4D G hs β
  have hwB_int : Integrable wB (linkHaar4D G N) := integrable_continuous_linkHaar4D G hwB_cont
  have hwB_nn : ∀ U, 0 ≤ wB U := fun _ ↦ (Real.exp_pos _).le
  let E_p : Plaquette4D N → Set (Link4D N → G) :=
    fun p ↦ {U | δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)}
  have hEp_meas : ∀ p : Plaquette4D N, MeasurableSet (E_p p) := fun p ↦
    (isClosed_le continuous_const
      (continuous_const.sub (hs.comp (continuous_plaquetteHolonomy4D G p)))).measurableSet
  have hpt : ∀ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ U) * wB U ≤
        ∑ p : Plaquette4D N, (E_p p).indicator wB U := fun U ↦ by
    calc (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ U) * wB U
        ≤ (∑ p : Plaquette4D N, (1 - coarsePlaqCutoffFactor F.wilsonPlaq δ p U)) * wB U :=
          mul_le_mul_of_nonneg_right (hχ_union U) (hwB_nn U)
      _ = ∑ p : Plaquette4D N, (1 - coarsePlaqCutoffFactor F.wilsonPlaq δ p U) * wB U :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ p : Plaquette4D N, (E_p p).indicator wB U := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          by_cases hU : U ∈ E_p p
          · rw [Set.indicator_of_mem hU]
            exact (mul_le_mul_of_nonneg_right (hfac_props U p).2.1 (hwB_nn U)).trans_eq (one_mul _)
          · rw [Set.indicator_of_notMem hU]
            have hle : F.wilsonPlaq 1 - F.wilsonPlaq (plaquetteHolonomy4D U p) ≤ δ := by
              rw [hs1]
              change ¬ δ ≤ (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p) at hU
              linarith
            rw [(hfac_props U p).2.2 hle, zero_mul]
  have hZ_pos : 0 < wilsonPartition4D G F.wilsonPlaq β N := wilsonPartition4D_pos G hs β N
  have hbare : ∫ U : Link4D N → G,
        (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ U) * wB U ∂(linkHaar4D G N) ≤
      6 * (Fintype.card (Site4D N) : ℝ) * faithfulRateConst G F *
        β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) *
        wilsonPartition4D G F.wilsonPlaq β N := by
    have hmono := MeasureTheory.integral_mono
      (integrable_continuous_linkHaar4D G ((continuous_const.sub hχ_cont).mul hwB_cont))
      (integrable_finsetSum Finset.univ fun p _ ↦ hwB_int.indicator (hEp_meas p)) hpt
    rw [integral_finsetSum Finset.univ fun p _ ↦ hwB_int.indicator (hEp_meas p)] at hmono
    have hp_le : ∀ p : Plaquette4D N,
        ∫ U, (E_p p).indicator wB U ∂(linkHaar4D G N) ≤
          faithfulRateConst G F * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) *
            wilsonPartition4D G F.wilsonPlaq β N := fun p ↦ by
      have hprob := faithful_plaquette_largeField_const_evenBox_srdc G F n hN hβ p δ
      unfold wilsonProb4D at hprob
      exact (div_le_iff₀ hZ_pos).mp hprob
    have hsum_le := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hp_le p
    have hcard_p : (Fintype.card (Plaquette4D N) : ℝ) = 6 * (Fintype.card (Site4D N) : ℝ) := by
      rw [card_plaquette4D N, card_site4D N]; push_cast; ring
    have hconst : ∑ _p : Plaquette4D N,
        (faithfulRateConst G F * β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) *
          wilsonPartition4D G F.wilsonPlaq β N) =
        6 * (Fintype.card (Site4D N) : ℝ) * faithfulRateConst G F *
          β ^ (8 * Module.finrank ℝ F.lieAlg) * Real.exp (-(β * δ)) *
          wilsonPartition4D G F.wilsonPlaq β N := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p]; ring
    exact hmono.trans (hsum_le.trans_eq hconst)
  set c_fac : ℝ := Real.exp (-(β * (Fintype.card (Plaquette4D N) : ℝ) * (d : ℝ)))
  have hc_pos : 0 < c_fac := Real.exp_pos _
  have hlhs : ∫ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ U) *
        wilsonDeficitBoltzmann4D F β U ∂(linkHaar4D G N) =
      c_fac * ∫ U : Link4D N → G,
        (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ U) * wB U ∂(linkHaar4D G N) := by
    have hfn : ∀ U, (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ U) *
        wilsonDeficitBoltzmann4D F β U =
        c_fac * ((1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ U) * wB U) := fun U ↦ by
      dsimp only [wB, c_fac]
      rw [wilsonDeficitBoltzmann4D_eq_const_mul_srdc]
      ring
    simp_rw [hfn]
    exact MeasureTheory.integral_const_mul _ _
  have hrhs : wilsonDeficitPartition G F β N = c_fac * wilsonPartition4D G F.wilsonPlaq β N :=
    wilsonDeficitPartition_eq_const_mul_srdc G F β N
  rw [hlhs, hrhs]
  have hmul := mul_le_mul_of_nonneg_left hbare hc_pos.le
  linarith

/-- **`SRDC3` (`dressedBoltzmann_cutoff_and_annulus_l1_le`):**
    Unconditional, zero-gauge-fixing dressed-action cutoff removal and small-field annulus `L¹`
    bounds on every four-even torus `N μ = 2 * n μ` for every Symanzik + plaquette-dominated
    `dressedBoltzmann4D` (`1 ≤ β - 8 |c_rect| - C_K`, `0 < δ_c ≤ δ_mid`, `ε_dr < 1`). -/
theorem dressedBoltzmann_cutoff_and_annulus_l1_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (n : Fin 4 → ℕ) (hN : ∀ μ, N μ = 2 * n μ)
    {β c_rect C_K η_abs K_ref δ_c δ_mid : ℝ} {K_poly : (Link4D N → G) → ℝ}
    (hK_cont : Continuous K_poly) (hCK_nn : 0 ≤ C_K)
    (hβ_lo : 1 ≤ β - 8 * |c_rect| - C_K) (hδ_c : 0 < δ_c) (hδ_le : δ_c ≤ δ_mid)
    (hK_dom : ∀ U : Link4D N → G,
      |K_poly U - K_ref| ≤
        C_K * (∑ p : Plaquette4D N, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) + η_abs)
    (hε_lt1 : dressedCutoffBound G F N β c_rect C_K η_abs δ_c < 1) :
    let B_dr := dressedBoltzmann4D F.wilsonPlaq β c_rect K_poly
    let ε_dr := dressedCutoffBound G F N β c_rect C_K η_abs δ_c
    (∫ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N) ≤
      ε_dr * ∫ U : Link4D N → G, B_dr U ∂(linkHaar4D G N)) ∧
    (∫ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N) ≤
      (ε_dr / (1 - ε_dr)) *
        ∫ U : Link4D N → G,
          coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U * B_dr U ∂(linkHaar4D G N)) ∧
    (0 ≤ ∫ U : Link4D N → G,
      (coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_mid U -
        coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N) ∧
    ∫ U : Link4D N → G,
      (coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_mid U -
        coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N) ≤
      (ε_dr / (1 - ε_dr)) *
        ∫ U : Link4D N → G,
          coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U * B_dr U ∂(linkHaar4D G N)) := by
  dsimp only
  have hs := F.continuous_wilsonPlaq
  set β_lo : ℝ := β - 8 * |c_rect| - C_K
  set β_hi : ℝ := β + 8 * |c_rect| + C_K
  set B_dr : (Link4D N → G) → ℝ := dressedBoltzmann4D F.wilsonPlaq β c_rect K_poly
  set ε_dr : ℝ := dressedCutoffBound G F N β c_rect C_K η_abs δ_c
  set A_ref : ℝ :=
    β * (6 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ)) +
      c_rect * (12 * (Fintype.card (Site4D N) : ℝ) * (d : ℝ)) + K_ref
  have hβ_le : β_lo ≤ β_hi := by
    dsimp only [β_lo, β_hi]; linarith [abs_nonneg c_rect, hCK_nn]
  have hB_cont : Continuous B_dr :=
    (dressedBoltzmann4D_continuous_gauge_and_shift_invariant G hs (wilsonPlaq_conj_srdc F)
      β c_rect hK_cont).1
  have hB_nn : ∀ U, 0 ≤ B_dr U := fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hδ_mid : 0 < δ_mid := lt_of_lt_of_le hδ_c hδ_le
  obtain ⟨hχc_cont, _, hχc_01, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := N) hs (wilsonPlaq_conj_srdc F) hδ_c
  obtain ⟨hχm_cont, _, _, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := N) hs (wilsonPlaq_conj_srdc F) hδ_mid
  have hnum_ub : ∫ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N) ≤
      Real.exp (A_ref + η_abs) *
        ∫ U : Link4D N → G,
          (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) *
            wilsonDeficitBoltzmann4D F β_lo U ∂(linkHaar4D G N) := by
    have hpt : ∀ U : Link4D N → G,
        (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ≤
          Real.exp (A_ref + η_abs) *
            ((1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) *
              wilsonDeficitBoltzmann4D F β_lo U) := fun U ↦ by
      have hsw : B_dr U ≤ Real.exp (A_ref + η_abs) * wilsonDeficitBoltzmann4D F β_lo U :=
        (dressedBoltzmann4D_twoSided_wilsonDeficit_sandwich (β := β) (c_rect := c_rect)
          F hK_dom U).2.2.2
      have h1m : 0 ≤ 1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U :=
        sub_nonneg.mpr (hχc_01 U).2
      have hmul := mul_le_mul_of_nonneg_left hsw h1m
      linarith
    have hi1 : Integrable
        (fun U ↦ (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U)
        (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((continuous_const.sub hχc_cont).mul hB_cont)
    have hi2 : Integrable
        (fun U ↦ Real.exp (A_ref + η_abs) *
          ((1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) *
            wilsonDeficitBoltzmann4D F β_lo U))
        (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G
        (continuous_const.mul ((continuous_const.sub hχc_cont).mul
          (continuous_wilsonDeficitBoltzmann4D_srdc G F β_lo)))
    have hmono := MeasureTheory.integral_mono hi1 hi2 hpt
    rwa [MeasureTheory.integral_const_mul] at hmono
  have hden_lb : Real.exp (A_ref - η_abs) * wilsonDeficitPartition G F β_hi N ≤
      ∫ U : Link4D N → G, B_dr U ∂(linkHaar4D G N) := by
    have hpt : ∀ U : Link4D N → G,
        Real.exp (A_ref - η_abs) * wilsonDeficitBoltzmann4D F β_hi U ≤ B_dr U := fun U ↦
      (dressedBoltzmann4D_twoSided_wilsonDeficit_sandwich F hK_dom U).2.2.1
    have hi1 : Integrable
        (fun U ↦ Real.exp (A_ref - η_abs) * wilsonDeficitBoltzmann4D F β_hi U)
        (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G
        (continuous_const.mul (continuous_wilsonDeficitBoltzmann4D_srdc G F β_hi))
    have hmono := MeasureTheory.integral_mono hi1 (integrable_continuous_linkHaar4D G hB_cont) hpt
    rwa [MeasureTheory.integral_const_mul] at hmono
  have hbare := bareWilson_deficit_cutoff_l1_le_srdc G F n hN hβ_lo hδ_c
  have hratio := wilsonDeficitPartition_logRatio_le_evenBox G F n hN hβ_lo hβ_le
  have hZhi_pos : 0 < wilsonDeficitPartition G F β_hi N :=
    wilsonDeficitPartition_pos_srdc G F β_hi N
  have hZlo_le : wilsonDeficitPartition G F β_lo N ≤
      Real.exp (6 * (Fintype.card (Site4D N) : ℝ) * (β_hi - β_lo) *
        (Real.log (faithfulRateConst G F) +
          8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo) *
        wilsonDeficitPartition G F β_hi N :=
    (div_le_iff₀ hZhi_pos).mp hratio
  set R_log : ℝ :=
    6 * (Fintype.card (Site4D N) : ℝ) * (β_hi - β_lo) *
      (Real.log (faithfulRateConst G F) +
        8 * (Module.finrank ℝ F.lieAlg : ℝ) * Real.log β_lo) / β_lo
  set P_pre : ℝ :=
    6 * (Fintype.card (Site4D N) : ℝ) * faithfulRateConst G F *
      β_lo ^ (8 * Module.finrank ℝ F.lieAlg)
  have hP_nn : 0 ≤ P_pre := by
    have hC_pos := faithfulRateConst_pos G F
    have hβ_pos : 0 < β_lo := lt_of_lt_of_le one_pos hβ_lo
    dsimp only [P_pre]
    positivity
  have hε_nn : 0 ≤ ε_dr := by
    have hC_pos := faithfulRateConst_pos G F
    have hβ_pos : 0 < β_lo := lt_of_lt_of_le one_pos hβ_lo
    dsimp only [ε_dr, dressedCutoffBound]
    positivity
  have hstep1 : ∫ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N) ≤
      ε_dr * ∫ U : Link4D N → G, B_dr U ∂(linkHaar4D G N) := by
    have h1 := hnum_ub.trans (mul_le_mul_of_nonneg_left hbare (Real.exp_pos _).le)
    have h2 : Real.exp (A_ref + η_abs) *
        (P_pre * Real.exp (-(β_lo * δ_c)) * wilsonDeficitPartition G F β_lo N) ≤
        Real.exp (A_ref + η_abs) *
          (P_pre * Real.exp (-(β_lo * δ_c)) *
            (Real.exp R_log * wilsonDeficitPartition G F β_hi N)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hZlo_le (mul_nonneg hP_nn (Real.exp_pos _).le))
        (Real.exp_pos _).le
    have halg : Real.exp (A_ref + η_abs) *
        (P_pre * Real.exp (-(β_lo * δ_c)) *
          (Real.exp R_log * wilsonDeficitPartition G F β_hi N)) =
        ε_dr * (Real.exp (A_ref - η_abs) * wilsonDeficitPartition G F β_hi N) := by
      have hexp : Real.exp (A_ref + η_abs) * Real.exp (-(β_lo * δ_c)) * Real.exp R_log =
          Real.exp (-(β_lo * δ_c) + 2 * η_abs + R_log) * Real.exp (A_ref - η_abs) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      dsimp only [ε_dr, dressedCutoffBound, P_pre, R_log, β_lo, β_hi]
      calc Real.exp (A_ref + η_abs) *
            (6 * (Fintype.card (Site4D N) : ℝ) * faithfulRateConst G F *
              (β - 8 * |c_rect| - C_K) ^ (8 * Module.finrank ℝ F.lieAlg) *
              Real.exp (-((β - 8 * |c_rect| - C_K) * δ_c)) *
              (Real.exp R_log * wilsonDeficitPartition G F (β + 8 * |c_rect| + C_K) N))
          = 6 * (Fintype.card (Site4D N) : ℝ) * faithfulRateConst G F *
              (β - 8 * |c_rect| - C_K) ^ (8 * Module.finrank ℝ F.lieAlg) *
              (Real.exp (A_ref + η_abs) * Real.exp (-((β - 8 * |c_rect| - C_K) * δ_c)) *
                Real.exp R_log) * wilsonDeficitPartition G F (β + 8 * |c_rect| + C_K) N := by ring
        _ = 6 * (Fintype.card (Site4D N) : ℝ) * faithfulRateConst G F *
              (β - 8 * |c_rect| - C_K) ^ (8 * Module.finrank ℝ F.lieAlg) *
              (Real.exp (-((β - 8 * |c_rect| - C_K) * δ_c) + 2 * η_abs + R_log) *
                Real.exp (A_ref - η_abs)) *
              wilsonDeficitPartition G F (β + 8 * |c_rect| + C_K) N := by rw [hexp]
        _ = 6 * (Fintype.card (Site4D N) : ℝ) * faithfulRateConst G F *
              (β - 8 * |c_rect| - C_K) ^ (8 * Module.finrank ℝ F.lieAlg) *
              Real.exp (-((β - 8 * |c_rect| - C_K) * δ_c) + 2 * η_abs + R_log) *
              (Real.exp (A_ref - η_abs) *
                wilsonDeficitPartition G F (β + 8 * |c_rect| + C_K) N) := by ring
    exact (h1.trans h2).trans ((le_of_eq halg).trans (mul_le_mul_of_nonneg_left hden_lb hε_nn))
  have hsplit : ∫ U : Link4D N → G, B_dr U ∂(linkHaar4D G N) =
      (∫ U : Link4D N → G,
        coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U * B_dr U ∂(linkHaar4D G N)) +
      (∫ U : Link4D N → G,
        (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N)) := by
    have hi1 : Integrable
        (fun U ↦ coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U * B_dr U)
        (linkHaar4D G N) := integrable_continuous_linkHaar4D G (hχc_cont.mul hB_cont)
    have hi2 : Integrable
        (fun U ↦ (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U)
        (linkHaar4D G N) :=
      integrable_continuous_linkHaar4D G ((continuous_const.sub hχc_cont).mul hB_cont)
    rw [← MeasureTheory.integral_add hi1 hi2]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U ↦
      (by ring : B_dr U = coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U * B_dr U +
        (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U))
  have h1mε_pos : 0 < 1 - ε_dr := sub_pos.mpr hε_lt1
  have hstep2 : ∫ U : Link4D N → G,
      (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N) ≤
      (ε_dr / (1 - ε_dr)) *
        ∫ U : Link4D N → G,
          coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U * B_dr U ∂(linkHaar4D G N) := by
    have hmul : (1 - ε_dr) *
        (∫ U : Link4D N → G,
          (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N)) ≤
        ε_dr *
          (∫ U : Link4D N → G,
            coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U * B_dr U ∂(linkHaar4D G N)) := by
      have hstep1' : (∫ U : Link4D N → G,
            (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U
            ∂(linkHaar4D G N)) ≤
          ε_dr * ((∫ U : Link4D N → G,
              coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U * B_dr U ∂(linkHaar4D G N)) +
            (∫ U : Link4D N → G,
              (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U
              ∂(linkHaar4D G N))) := by
        rw [← hsplit]; exact hstep1
      linarith [hstep1']
    rw [div_mul_eq_mul_div, le_div_iff₀' h1mε_pos]
    exact hmul
  have hann_nn : 0 ≤ ∫ U : Link4D N → G,
      (coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_mid U -
        coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N) := by
    refine MeasureTheory.integral_nonneg fun U ↦ ?_
    have hmono := coarseSmallFieldCutoff_mono_delta (Nc := N) F hδ_c hδ_le U
    exact mul_nonneg (sub_nonneg.mpr hmono.2.1) (hB_nn U)
  have hann_ub : ∫ U : Link4D N → G,
      (coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_mid U -
        coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ∂(linkHaar4D G N) ≤
      (ε_dr / (1 - ε_dr)) *
        ∫ U : Link4D N → G,
          coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U * B_dr U ∂(linkHaar4D G N) := by
    have hpt : ∀ U : Link4D N → G,
        (coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_mid U -
          coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U ≤
          (1 - coarseSmallFieldCutoff (Nc := N) F.wilsonPlaq δ_c U) * B_dr U := fun U ↦ by
      have hmono := coarseSmallFieldCutoff_mono_delta (Nc := N) F hδ_c hδ_le U
      exact mul_le_mul_of_nonneg_right (by linarith [hmono.2.2]) (hB_nn U)
    have hle := MeasureTheory.integral_mono
      (integrable_continuous_linkHaar4D G ((hχm_cont.sub hχc_cont).mul hB_cont))
      (integrable_continuous_linkHaar4D G ((continuous_const.sub hχc_cont).mul hB_cont)) hpt
    exact hle.trans hstep2
  exact ⟨hstep1, hstep2, hann_nn, hann_ub⟩

end SRDC3

/-! ## Section 4 (`SRDC4`): Direct Discharge of `BTZC4h` (`cutoffExit_to_generalRangeExit`) -/

section SRDC4

private lemma sum_abs_poly_le_card_mul_sitePolymerNorm_srdc
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (K : Finset (Site4D N) → ℝ) :
    ∑ Γ : Finset (Site4D N), |K Γ| ≤
      (Fintype.card (Site4D N) : ℝ) * sitePolymerNorm kappaBanachUV N K := by
  have hk_pos : 0 < kappaBanachUV := kappaBanachUV_gt_13_20.2
  have hsum : ∑ Γ : Finset (Site4D N), |K Γ| ≤
      polymerBanachNorm kappaBanachUV (torusSpan4D N) K := by
    unfold polymerBanachNorm
    refine Finset.sum_le_sum fun Γ _ ↦ ?_
    have hexp : (1 : ℝ) ≤ Real.exp (kappaBanachUV * (torusSpan4D N Γ : ℝ)) :=
      Real.one_le_exp (by positivity)
    nlinarith [abs_nonneg (K Γ)]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Site4D N) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold sitePolymerNorm
  rw [← mul_assoc, mul_one_div_cancel hcard_pos.ne', one_mul]
  exact hsum

/-- **`SRDC4` (`dressedExit_cutoffRemoval_to_generalRangeExit`):**
    Discharges `BTZC4h` (`cutoffExit_to_generalRangeExit`) directly from `SRDC3` for every
    `CutoffBanachPolymerExitTheory` on even `M₀` whose local patch potential `Φ_loc` is
    plaquette-dominated (`|localPatchAction4D Φ_loc U - localPatchAction4D Φ_loc 1| ≤ C_Φ ∑ D_p`)
    and whose exit parameters satisfy `ε_dr_h ≤ 1 / 10240`, `ε_dr_f ≤ 2 * (1 / 10240)`. -/
theorem dressedExit_cutoffRemoval_to_generalRangeExit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d) (M₀ : ℕ) [NeZero M₀]
    (hM_even : ∃ m : ℕ, M₀ = 2 * m)
    {B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 C_Φ : ℝ}
    (T : CutoffBanachPolymerExitTheory G d F B_Φ B_poly M₀)
    (htube : InCutoffBanachPolymerTube G F B_Φ B_poly β_lo β_hi C_rect η_wrap η_l1 T)
    (hCΦ_nn : 0 ≤ C_Φ) (hβ_lo_dr : 1 ≤ T.β_eff - 8 * |T.c_rect| - C_Φ)
    (hΦ_dom_h : ∀ U : Link4D (boxHalf4D M₀) → G,
      |localPatchAction4D T.Φ_loc U -
          localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxHalf4D M₀) → G)| ≤
        C_Φ * ∑ p : Plaquette4D (boxHalf4D M₀), ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p)))
    (hΦ_dom_f : ∀ V : Link4D (boxFull4D M₀) → G,
      |localPatchAction4D T.Φ_loc V -
          localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxFull4D M₀) → G)| ≤
        C_Φ * ∑ p : Plaquette4D (boxFull4D M₀), ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p)))
    (hε_h : dressedCutoffBound G F (boxHalf4D M₀) T.β_eff T.c_rect C_Φ
      ((Fintype.card (Site4D (boxHalf4D M₀)) : ℝ) * B_poly + η_wrap) T.δ_cut ≤ 1 / 10240)
    (hε_f : dressedCutoffBound G F (boxFull4D M₀) T.β_eff T.c_rect C_Φ
      ((Fintype.card (Site4D (boxFull4D M₀)) : ℝ) * B_poly + 2 * η_wrap) T.δ_cut ≤
      2 * (1 / 10240)) :
    ∃ T_out : BanachPolymerExitTheory G d F B_Φ B_poly M₀,
      T_out.base.sideTheory = T.sideTheory ∧
      T_out.base.β_bare = T.β_bare ∧
      T_out.base.sharpnesses = T.sharpnesses ∧
      T_out.base.β_eff = T.β_eff ∧
      T_out.base.c_rect = T.c_rect ∧
      T_out.base.Φ_loc = T.Φ_loc ∧
      InBanachPolymerGradedTube G F B_Φ B_poly β_lo β_hi C_rect η_wrap (η_l1 + 1 / 10240)
        T_out := by
  obtain ⟨m, hm⟩ := hM_even
  let n_h : Fin 4 → ℕ := ![m, M₀, M₀, M₀]
  have hNh : ∀ μ : Fin 4, boxHalf4D M₀ μ = 2 * n_h μ := fun μ ↦ by
    fin_cases μ <;> simp [boxHalf4D, n_h, hm]
  let n_f : Fin 4 → ℕ := ![M₀, M₀, M₀, M₀]
  have hNf : ∀ μ : Fin 4, boxFull4D M₀ μ = 2 * n_f μ := fun μ ↦ by
    fin_cases μ <;> simp [boxFull4D, n_f]
  let K_h : (Link4D (boxHalf4D M₀) → G) → ℝ := fun U' ↦
    localPatchAction4D T.Φ_loc U' + ((∑ Γ, T.W_poly_h Γ U') + T.R_true_h U')
  let K_f : (Link4D (boxFull4D M₀) → G) → ℝ := fun V' ↦
    localPatchAction4D T.Φ_loc V' + ((∑ Γ, T.W_poly_f Γ V') + T.R_true_f V')
  have hKh_cont : Continuous K_h :=
    (continuous_localPatchAction4D T.hΦ_cont).add
      ((continuous_finsetSum _ fun Γ _ ↦ T.hWp_h_cont Γ).add T.hRt_h_cont)
  have hKf_cont : Continuous K_f :=
    (continuous_localPatchAction4D T.hΦ_cont).add
      ((continuous_finsetSum _ fun Γ _ ↦ T.hWp_f_cont Γ).add T.hRt_f_cont)
  have hKh_dom : ∀ U : Link4D (boxHalf4D M₀) → G,
      |K_h U - localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxHalf4D M₀) → G)| ≤
        C_Φ * (∑ p : Plaquette4D (boxHalf4D M₀),
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D U p))) +
          ((Fintype.card (Site4D (boxHalf4D M₀)) : ℝ) * B_poly + η_wrap) := fun U ↦ by
    have hsplit : K_h U - localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxHalf4D M₀) → G) =
        (localPatchAction4D T.Φ_loc U -
            localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxHalf4D M₀) → G)) +
          ((∑ Γ, T.W_poly_h Γ U) + T.R_true_h U) := by dsimp only [K_h]; ring
    have hW_bd : |∑ Γ : Finset (Site4D (boxHalf4D M₀)), T.W_poly_h Γ U| ≤
        (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ) * B_poly := by
      calc |∑ Γ, T.W_poly_h Γ U|
          ≤ ∑ Γ, |T.W_poly_h Γ U| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ Γ, |T.K_poly_h Γ| := Finset.sum_le_sum fun Γ _ ↦ htube.hWK_h Γ U
        _ ≤ (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ) *
              sitePolymerNorm kappaBanachUV (boxHalf4D M₀) T.K_poly_h :=
            sum_abs_poly_le_card_mul_sitePolymerNorm_srdc T.K_poly_h
        _ ≤ (Fintype.card (Site4D (boxHalf4D M₀)) : ℝ) * B_poly :=
            mul_le_mul_of_nonneg_left htube.hKp_h_norm (Nat.cast_nonneg _)
    rw [hsplit]
    have htri1 := abs_add_le
      (localPatchAction4D T.Φ_loc U -
          localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxHalf4D M₀) → G))
      ((∑ Γ, T.W_poly_h Γ U) + T.R_true_h U)
    have htri2 := abs_add_le (∑ Γ, T.W_poly_h Γ U) (T.R_true_h U)
    linarith [hΦ_dom_h U, hW_bd, htube.hRt_h_bd U]
  have hKf_dom : ∀ V : Link4D (boxFull4D M₀) → G,
      |K_f V - localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxFull4D M₀) → G)| ≤
        C_Φ * (∑ p : Plaquette4D (boxFull4D M₀),
            ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p))) +
          ((Fintype.card (Site4D (boxFull4D M₀)) : ℝ) * B_poly + 2 * η_wrap) := fun V ↦ by
    have hsplit : K_f V - localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxFull4D M₀) → G) =
        (localPatchAction4D T.Φ_loc V -
            localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxFull4D M₀) → G)) +
          ((∑ Γ, T.W_poly_f Γ V) + T.R_true_f V) := by dsimp only [K_f]; ring
    have hW_bd : |∑ Γ : Finset (Site4D (boxFull4D M₀)), T.W_poly_f Γ V| ≤
        (Fintype.card (Site4D (boxFull4D M₀)) : ℝ) * B_poly := by
      calc |∑ Γ, T.W_poly_f Γ V|
          ≤ ∑ Γ, |T.W_poly_f Γ V| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ Γ, |T.K_poly_f Γ| := Finset.sum_le_sum fun Γ _ ↦ htube.hWK_f Γ V
        _ ≤ (Fintype.card (Site4D (boxFull4D M₀)) : ℝ) *
              sitePolymerNorm kappaBanachUV (boxFull4D M₀) T.K_poly_f :=
            sum_abs_poly_le_card_mul_sitePolymerNorm_srdc T.K_poly_f
        _ ≤ (Fintype.card (Site4D (boxFull4D M₀)) : ℝ) * B_poly :=
            mul_le_mul_of_nonneg_left htube.hKp_f_norm (Nat.cast_nonneg _)
    rw [hsplit]
    have htri1 := abs_add_le
      (localPatchAction4D T.Φ_loc V -
          localPatchAction4D T.Φ_loc (fun _ ↦ (1 : G) : Link4D (boxFull4D M₀) → G))
      ((∑ Γ, T.W_poly_f Γ V) + T.R_true_f V)
    have htri2 := abs_add_le (∑ Γ, T.W_poly_f Γ V) (T.R_true_f V)
    linarith [hΦ_dom_f V, hW_bd, htube.hRt_f_bd V]
  have hcut_h := (dressedBoltzmann_cutoff_and_annulus_l1_le G F n_h hNh hKh_cont hCΦ_nn hβ_lo_dr
    T.hδ_cut_pos le_rfl hKh_dom (by linarith [hε_h])).1
  have hcut_f := (dressedBoltzmann_cutoff_and_annulus_l1_le G F n_f hNf hKf_cont hCΦ_nn hβ_lo_dr
    T.hδ_cut_pos le_rfl hKf_dom (by linarith [hε_f])).1
  have hZh_nn : 0 ≤ ∫ U, dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect K_h U
      ∂(linkHaar4D G (boxHalf4D M₀)) :=
    MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hZf_nn : 0 ≤ ∫ V, dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect K_f V
      ∂(linkHaar4D G (boxFull4D M₀)) :=
    MeasureTheory.integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hrem_h :
      ∫ U, (1 - coarseSmallFieldCutoff (Nc := boxHalf4D M₀) F.wilsonPlaq T.δ_cut U) *
        dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect K_h U
        ∂(linkHaar4D G (boxHalf4D M₀)) ≤
        (1 / 10240 : ℝ) * ∫ U, dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect K_h U
          ∂(linkHaar4D G (boxHalf4D M₀)) :=
    hcut_h.trans (mul_le_mul_of_nonneg_right hε_h hZh_nn)
  have hrem_f :
      ∫ V, (1 - coarseSmallFieldCutoff (Nc := boxFull4D M₀) F.wilsonPlaq T.δ_cut V) *
        dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect K_f V
        ∂(linkHaar4D G (boxFull4D M₀)) ≤
        (2 * (1 / 10240 : ℝ)) * ∫ V, dressedBoltzmann4D F.wilsonPlaq T.β_eff T.c_rect K_f V
          ∂(linkHaar4D G (boxFull4D M₀)) :=
    hcut_f.trans (mul_le_mul_of_nonneg_right hε_f hZf_nn)
  exact cutoffExit_to_generalRangeExit G F M₀ (by norm_num : (0 : ℝ) ≤ 1 / 10240)
    T htube hrem_h hrem_f

end SRDC4

end
end Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D
