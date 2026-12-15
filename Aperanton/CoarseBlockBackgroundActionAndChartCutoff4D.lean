import Aperanton.NonTreeChartLocalizationAndSaddleSplit4D

set_option linter.style.header false

/-!
# Exact Coarse-Block Background Actions, Unconditional Chart-Ball Fine-Cutoff Saturation,
  and Bare-Saddle Three-Zone Weld (`UNB §59`, stake `fe6cb9c989`)

Preregistered in `DOCS/III-UNB-DRESSED-BLOCKED-STEP-AND-TWOLOOP-CROSSOVER-4D-PREREGISTRATION.md`,
Section 59 (`fe6cb9c989`), strictly before any code in this file was written.

Section 58 (`NonTreeChartLocalizationAndSaddleSplit4D`) decomposed `stepStapledWeight (χ_f * B_f)`
exactly into the zero-Gribov `FCSI2b` Euclidean Lie-algebra saddle integral `stepStapledChartPart`
around the local non-tree background `coarseBlockBg hNf V` plus an unconditionally Peierls-damped
`L¹` non-chart tail.  Two structural pieces remained inside `stepStapledChartPart`:
(a) exact evaluation of the bare Wilson and Symanzik `1 × 2` actions at the zero-global-gauge-fixing
    background `U_bg = extendTreeOne (coarseBlockBg hNf V)`;
(b) eliminating the fine small-field cutoff `χ_f` inside the Euclidean chart ball so `FCSI3` can
    act on the bare smooth Boltzmann integrand `B_f` without cutoff boundaries.

This module closes both unconditionally:

1. **`CBBC1`:** Exact fine plaquette holonomy identity for `U_bg = extendTreeOne (coarseBlockBg V)`
   (`12` of every `16` fine plaquettes equal `1`, `4` equal the coarse plaquette `V_p`), yielding
   `wilsonAction4D F.wilsonPlaq β U_bg = 4 * wilsonAction4D F.wilsonPlaq β V + 12 β |Plaq_c| d`
   and `∑ p_f, D(U_bg_{p_f}) = 4 * ∑ p_c, D(V_{p_c})`.
2. **`CBBC2`:** Exact `1 × 2` fine-rectangle holonomy identity for `U_bg` (`8` of `16` parities
   equal `1`, `8` equal `V_p` or `V_p⁻¹`), yielding
   `symanzikRectAction4D F.wilsonPlaq U_bg = 16 * wilsonAction4D F.wilsonPlaq 1 V + 96 |Site_c| d`.
3. **`CBBC3`:** Exact chart-ball fine-plaquette deficit bound `D(U_ξ) ≤ 2 * δ_V + 64 * r_w ^ 2`
   (`0 < r_w ≤ 1 / 10`, via `expEucl_biLipschitz_tenth`), proving unconditionally that
   `coarseSmallFieldCutoff δ_f U_ξ = 1` identically whenever `2 * δ_V + 64 * r_w ^ 2 ≤ δ_f`, so
   `stepStapledChartPart (χ_f * B_f) V = stepStapledChartPart B_f V`.
4. **`CBBC4`:** Direct discharge of `NTCL4`'s `hchart_l1` from a bare (cutoff-free) pointwise
   two-sided Euclidean saddle sandwich `(1 - ε_sad) * zV * B_c ≤ stepStapledChartPart B_f ≤
   (1 + ε_sad) * zV * B_c` on `χ_in > 0` (`4 * δ_in + 64 * r_w ^ 2 ≤ δ_f`) plus the upper bound
   on `χ_m > 0`, welding directly into `threeZone_chartBootstrap_l1_le`.

`W = 0` on classical dyadic lattice-background plaquette/rectangle summation, `expEucl`
bi-Lipschitz perturbation bounds, and elementary integral comparison.

## From which hypotheses

Each statement takes the hypotheses it names.  In `CBBC4` the two-sided bound of the Euclidean
saddle integral `(1 - ε_sad) * zV * B_c ≤ stepStapledChartPart B_f ≤ (1 + ε_sad) * zV * B_c`
around `coarseBlockBg hNf V`, the annulus ratio `δ_ann`, the outer mismatch bound and the bound
of the tail outside the chart are hypotheses.

## Origin

A text of the working directory of 2026-11-26, the eleventh of a chain of seventeen texts:
folder `STDLIB/build/aperanton/exothen2/unify/integrate_2026-11-26/stack`, file
`CoarseBlockBackgroundActionAndChartCutoff4D.lean`.  As found it did not compile (17 errors on
the repaired texts below it).  The repairs of 2026-12-14 are in proof bodies (the scripts
`chain_generic3.cjs`, `chain_warnfix.cjs`, `chain11_fix1.cjs`, `chain11_fix2.cjs`,
`chain11_fix3.cjs`, folder `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/chain`): the
step of a true bit and of a false bit with the conditional reduced, the wrap of a coarse
coordinate by a stated cast equation, the sums over the blocks through `Finset.sum_congr` and
`Fintype.sum_prod_type` with its function given, the perturbation on a non-tree bond by
`dite_eq_left` and `inv_mul_cancel_left`, local definitions reduced before a congruence, and
the repairs that recur from the ninth and tenth texts.  Every statement is as found.
-/

set_option autoImplicit false

namespace Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.CovariantSoftBlockStep4D Aperanton.CovariantStapledBlockGauge4D
open Aperanton.CarrierSmallBallRate4D Aperanton.DressedBlockedTheory4D
open Aperanton.LieExpHaarJacobian4D Aperanton.KoteckyPreissSymanzikDress4D
open Aperanton.BlockedWeightSchurExtraction4D Aperanton.QuotientCoverAndUVEquiv4D
open Aperanton.FaithfulCurvedBCHAndIteratedPolymerFlow4D
open Aperanton.UVMultiscalePolymerDescent4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.FaithfulCurvedSaddleIntegralAndDeckDet4D
open Aperanton.CoarseSmallFieldCutoffAndPeierlsMismatch4D
open Aperanton.BalabanThreeZoneCutoffAndDressedAnnulus4D
open Aperanton.SymanzikRectDominationAndDressedCutoffRemoval4D
open Aperanton.NonTreeChartLocalizationAndSaddleSplit4D

noncomputable section

/-! ## Section 1 (`CBBC1`): Exact Plaquette Holonomy and Wilson Action of `coarseBlockBg` -/

section CBBC1

private lemma shiftSite4D_blockSite4D_false_cbbc {Nc Nf : Fin 4 → ℕ}
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ : Fin 4} (hη : η μ = false) :
    shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
      blockSite4D (Nf := Nf) x (Function.update η μ true) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    simp [shiftSite4D, blockSite4D, fineOffset, hη, boolStep]
  · simp [shiftSite4D, h, blockSite4D, fineOffset]

private lemma shiftSite4D_blockSite4D_true_cbbc {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ : Fin 4} (hη : η μ = true) :
    shiftSite4D (blockSite4D (Nf := Nf) x η) μ =
      blockSite4D (Nf := Nf) (shiftSite4D x μ) (Function.update η μ false) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    have hlt : (x ν).val < Nc ν := ZMod.val_lt (x ν)
    have hstep_lhs : shiftSite4D (blockSite4D (Nf := Nf) x η) ν ν =
        ((2 * ((x ν).val + 1) : ℕ) : ZMod (Nf ν)) := by
      simp only [shiftSite4D, Function.update_self, blockSite4D, dblSite4D, fineOffset,
        Pi.add_apply, hη, boolStep, Bool.cond_true]
      push_cast
      ring
    have hstep_rhs : blockSite4D (Nf := Nf) (shiftSite4D x ν) (Function.update η ν false) ν =
        ((2 * (x ν + 1).val : ℕ) : ZMod (Nf ν)) := by
      simp only [blockSite4D, dblSite4D, fineOffset, Pi.add_apply, shiftSite4D,
        Function.update_self, boolStep, Bool.cond_false, Nat.cast_zero, add_zero]
    rw [hstep_lhs, hstep_rhs]
    by_cases hwrap : (x ν).val + 1 < Nc ν
    · have hval : (x ν + 1).val = (x ν).val + 1 := by
        have h1 : x ν + 1 = (((x ν).val + 1 : ℕ) : ZMod (Nc ν)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hwrap]
      rw [hval]
    · have heq : (x ν).val + 1 = Nc ν := by omega
      have hval0 : (x ν + 1).val = 0 := by
        have h1 : x ν + 1 = ((Nc ν : ℕ) : ZMod (Nc ν)) := by
          have hc : (((x ν).val + 1 : ℕ) : ZMod (Nc ν)) = ((Nc ν : ℕ) : ZMod (Nc ν)) :=
            congrArg (Nat.cast : ℕ → ZMod (Nc ν)) heq
          rw [← hc, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.natCast_self, ZMod.val_zero]
      rw [heq, hval0, mul_zero, Nat.cast_zero, ← hNf ν, ZMod.natCast_self]
  · simp [shiftSite4D, h, blockSite4D, dblSite4D, fineOffset]

private lemma exitLink_notMem_treeLinkFinset_cbbc {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) (hη : η μ = true) :
    (blockSite4D (Nf := Nf) x η, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨t, _, ht⟩
  unfold intraBlockTreeLink at ht
  have hsite : (blockSiteEquiv hNf) (t.coarse, treeParentParity t.parity.1) =
      (blockSiteEquiv hNf) (x, η) := congrArg Prod.fst ht
  have hax : lastTrueAxis t.parity.1 = μ := congrArg Prod.snd ht
  have hpair := (blockSiteEquiv hNf).injective hsite
  have hpar : treeParentParity t.parity.1 = η := congrArg Prod.snd hpair
  have hfalse : η μ = false := by
    rw [← hpar, ← hax]
    simp [treeParentParity]
  rw [hη] at hfalse
  exact Bool.false_ne_true hfalse.symm

private lemma extendTreeOne_coarseBlockBg_apply_cbbc {G : Type*} [One G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (x : Site4D Nc) (η : Fin 4 → Bool) (μ : Fin 4) :
    extendTreeOne (coarseBlockBg hNf V) (blockSite4D x η, μ) =
      if η μ then V (x, μ) else 1 := by
  cases hη : η μ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold extendTreeOne
    by_cases he : (blockSite4D (Nf := Nf) x η, μ) ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · simp only [he]
      unfold coarseBlockBg
      have hs : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x η) = (x, η) :=
        (blockSiteEquiv hNf).left_inv (x, η)
      simp [hs, hη]
    · simp only [he, ↓reduceDIte]
  · simp only [↓reduceIte]
    have hnot := exitLink_notMem_treeLinkFinset_cbbc hNf x η μ hη
    unfold extendTreeOne
    simp only [hnot]
    unfold coarseBlockBg
    have hs : (blockSiteEquiv hNf).symm (blockSite4D (Nf := Nf) x η) = (x, η) :=
      (blockSiteEquiv hNf).left_inv (x, η)
    simp [hs, hη]

/-- **`CBBC1a` (`coarseBlockBg_plaquetteHolonomy_eq`):**
    Exact fine plaquette holonomy identity for `U_bg = extendTreeOne (coarseBlockBg hNf V)`:
    `12` of every `16` fine plaquettes equal `1`, and the `4` corner plaquettes (`η μ = true ∧
    η ν = true`) equal `plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)`. -/
theorem coarseBlockBg_plaquetteHolonomy_eq {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4} (hlt : μ < ν) :
    plaquetteHolonomy4D (extendTreeOne (coarseBlockBg hNf V))
        (blockSite4D x η, ⟨(μ, ν), hlt⟩) =
      if η μ && η ν then plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩) else 1 := by
  have hne : μ ≠ ν := ne_of_lt hlt
  unfold plaquetteHolonomy4D
  dsimp only
  cases hμ : η μ <;> cases hν : η ν
  · rw [shiftSite4D_blockSite4D_false_cbbc x η hμ, shiftSite4D_blockSite4D_false_cbbc x η hν,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x η μ,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x (Function.update η μ true) ν,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x (Function.update η ν true) μ,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x η ν,
      Function.update_of_ne hne.symm, Function.update_of_ne hne, hμ, hν]
    simp
  · rw [shiftSite4D_blockSite4D_false_cbbc x η hμ, shiftSite4D_blockSite4D_true_cbbc hNf x η hν,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x η μ,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x (Function.update η μ true) ν,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V (shiftSite4D x ν) (Function.update η ν false) μ,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x η ν,
      Function.update_of_ne hne.symm, Function.update_of_ne hne, hμ, hν]
    simp
  · rw [shiftSite4D_blockSite4D_true_cbbc hNf x η hμ, shiftSite4D_blockSite4D_false_cbbc x η hν,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x η μ,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V (shiftSite4D x μ) (Function.update η μ false) ν,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x (Function.update η ν true) μ,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x η ν,
      Function.update_of_ne hne.symm, Function.update_of_ne hne, hμ, hν]
    simp
  · rw [shiftSite4D_blockSite4D_true_cbbc hNf x η hμ, shiftSite4D_blockSite4D_true_cbbc hNf x η hν,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x η μ,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V (shiftSite4D x μ) (Function.update η μ false) ν,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V (shiftSite4D x ν) (Function.update η ν false) μ,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x η ν,
      Function.update_of_ne hne.symm, Function.update_of_ne hne, hμ, hν]
    simp

private lemma sum_bool4_and_ite_cbbc {μ ν : Fin 4} (hne : μ ≠ ν) (a b : ℝ) :
    (∑ η : Fin 4 → Bool, if η μ && η ν then a else b) = 4 * a + 12 * b := by
  have h1 : (Finset.univ.filter fun η : Fin 4 → Bool ↦ η μ && η ν).card = 4 := by
    fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hne | decide
  have h2 : (Finset.univ.filter fun η : Fin 4 → Bool ↦ ¬ (η μ && η ν)).card = 12 := by
    fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hne | decide
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hf1 : (Finset.univ.filter fun η : Fin 4 → Bool ↦ (η μ && η ν) = true).card = 4 := by
    simpa using h1
  have hf2 : (Finset.univ.filter fun η : Fin 4 → Bool ↦ ¬ (η μ && η ν) = true).card = 12 := by
    simpa using h2
  rw [hf1, hf2]
  norm_num

/-- **`CBBC1b` (`coarseBlockBg_wilsonAction_eq`):**
    Exact global Wilson action identity for `U_bg = extendTreeOne (coarseBlockBg hNf V)`:
    `wilsonAction4D F.wilsonPlaq β U_bg = 4 * wilsonAction4D F.wilsonPlaq β V +
    12 * β * |Plaquette4D Nc| * d`. -/
theorem coarseBlockBg_wilsonAction_eq
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (β : ℝ) (V : Link4D Nc → G) :
    wilsonAction4D F.wilsonPlaq β (extendTreeOne (coarseBlockBg hNf V)) =
      4 * wilsonAction4D F.wilsonPlaq β V +
        12 * β * (Fintype.card (Plaquette4D Nc) : ℝ) * (d : ℝ) := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  unfold wilsonAction4D
  have hsum : ∑ p : Plaquette4D Nf,
        F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne (coarseBlockBg hNf V)) p) =
      4 * (∑ p : Plaquette4D Nc, F.wilsonPlaq (plaquetteHolonomy4D V p)) +
        12 * (Fintype.card (Plaquette4D Nc) : ℝ) * (d : ℝ) := by
    rw [Fintype.sum_prod_type]
    rw [← Equiv.sum_comp (blockSiteEquiv hNf)]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Site4D Nc,
        ∑ η : Fin 4 → Bool, ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
          F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne (coarseBlockBg hNf V))
            (blockSite4D x η, pq)) =
        ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
          (4 * F.wilsonPlaq (plaquetteHolonomy4D V (x, pq)) + 12 * (d : ℝ)) := fun x ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      have hterm : ∀ η : Fin 4 → Bool,
          F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne (coarseBlockBg hNf V))
            (blockSite4D x η, pq)) =
          if η pq.1.1 && η pq.1.2 then F.wilsonPlaq (plaquetteHolonomy4D V (x, pq))
          else (d : ℝ) := fun η ↦ by
        rcases pq with ⟨⟨μ, ν⟩, hlt⟩
        rw [coarseBlockBg_plaquetteHolonomy_eq hNf V x η hlt]
        cases η μ && η ν <;> simp [hs1]
      simp_rw [hterm]
      exact sum_bool4_and_ite_cbbc (ne_of_lt pq.2) _ _
    refine (Finset.sum_congr rfl fun x _ ↦ hinner x).trans ?_
    have hA : ∑ x : Site4D Nc, ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
          (4 * F.wilsonPlaq (plaquetteHolonomy4D V (x, pq)) + 12 * (d : ℝ)) =
        ∑ p : Plaquette4D Nc, (4 * F.wilsonPlaq (plaquetteHolonomy4D V p) + 12 * (d : ℝ)) :=
      (Fintype.sum_prod_type (fun p : Plaquette4D Nc ↦
        4 * F.wilsonPlaq (plaquetteHolonomy4D V p) + 12 * (d : ℝ))).symm
    rw [hA, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [hsum]
  ring

/-- **`CBBC1c` (`coarseBlockBg_wilsonDeficit_eq`):**
    Exact global Wilson deficit identity:
    `∑ p_f : Plaquette4D Nf, (d - F.wilsonPlaq (U_bg_{p_f})) =
    4 * ∑ p_c : Plaquette4D Nc, (d - F.wilsonPlaq (V_{p_c}))`. -/
theorem coarseBlockBg_wilsonDeficit_eq
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) :
    (∑ p_f : Plaquette4D Nf,
      ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (extendTreeOne (coarseBlockBg hNf V)) p_f))) =
      4 * ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)) := by
  have hact := coarseBlockBg_wilsonAction_eq F hNf 1 V
  unfold wilsonAction4D at hact
  simp only [one_mul, mul_one] at hact
  have hcard_f : (Fintype.card (Plaquette4D Nf) : ℝ) =
      16 * (Fintype.card (Plaquette4D Nc) : ℝ) := by
    have hnat : Fintype.card (Plaquette4D Nf) = 16 * Fintype.card (Plaquette4D Nc) := by
      rw [card_plaquette4D Nf, card_plaquette4D Nc]
      simp only [Fin.prod_univ_four, hNf]
      ring
    exact_mod_cast hnat
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcard_f, hact]
  ring

end CBBC1

/-! ## Section 2 (`CBBC2`): Exact `1 × 2` Rectangle Holonomy & Symanzik Action of `coarseBlockBg` -/

section CBBC2

/-- **`CBBC2a` (`coarseBlockBg_rect1x2Holonomy_eq`):**
    Exact `1 × 2` fine-rectangle holonomy identity for `U_bg = extendTreeOne (coarseBlockBg hNf V)`:
    for every `μ ≠ ν`, all `8` parities with `η ν = false` give `1`, while all `8` parities with
    `η ν = true` give the `1 × 1` coarse plaquette `V_p` (`μ < ν`) or `V_p⁻¹` (`ν < μ`). -/
theorem coarseBlockBg_rect1x2Holonomy_eq {G : Type*} [Group G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G)
    (x : Site4D Nc) (η : Fin 4 → Bool) {μ ν : Fin 4} (_hne : μ ≠ ν) :
    (η ν = false →
      rect1x2Holonomy4D (extendTreeOne (coarseBlockBg hNf V)) (blockSite4D x η) μ ν = 1) ∧
    (∀ hlt : μ < ν, η ν = true →
      rect1x2Holonomy4D (extendTreeOne (coarseBlockBg hNf V)) (blockSite4D x η) μ ν =
        plaquetteHolonomy4D V (x, ⟨(μ, ν), hlt⟩)) ∧
    (∀ hgt : ν < μ, η ν = true →
      rect1x2Holonomy4D (extendTreeOne (coarseBlockBg hNf V)) (blockSite4D x η) μ ν =
        (plaquetteHolonomy4D V (x, ⟨(ν, μ), hgt⟩))⁻¹) := by
  have hstep2 : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool),
      shiftSite4D (shiftSite4D (blockSite4D (Nf := Nf) z ζ) μ) μ =
        blockSite4D (Nf := Nf) (shiftSite4D z μ) ζ := fun z ζ ↦ by
    cases hζ : ζ μ
    · rw [shiftSite4D_blockSite4D_false_cbbc z ζ hζ,
        shiftSite4D_blockSite4D_true_cbbc hNf z (Function.update ζ μ true)
          (Function.update_self _ _ _),
        Function.update_idem, ← hζ, Function.update_eq_self]
    · rw [shiftSite4D_blockSite4D_true_cbbc hNf z ζ hζ,
        shiftSite4D_blockSite4D_false_cbbc (shiftSite4D z μ) (Function.update ζ μ false)
          (Function.update_self _ _ _),
        Function.update_idem, ← hζ, Function.update_eq_self]
  have hlong_eq : ∀ (z : Site4D Nc) (ζ : Fin 4 → Bool),
      extendTreeOne (coarseBlockBg hNf V) (blockSite4D z ζ, μ) *
        extendTreeOne (coarseBlockBg hNf V) (shiftSite4D (blockSite4D z ζ) μ, μ) = V (z, μ) := by
    intro z ζ
    cases hζ : ζ μ
    · rw [shiftSite4D_blockSite4D_false_cbbc z ζ hζ,
        extendTreeOne_coarseBlockBg_apply_cbbc hNf V z ζ μ,
        extendTreeOne_coarseBlockBg_apply_cbbc hNf V z (Function.update ζ μ true) μ,
        hζ, Function.update_self]
      simp
    · rw [shiftSite4D_blockSite4D_true_cbbc hNf z ζ hζ,
        extendTreeOne_coarseBlockBg_apply_cbbc hNf V z ζ μ,
        extendTreeOne_coarseBlockBg_apply_cbbc hNf V (shiftSite4D z μ)
          (Function.update ζ μ false) μ,
        hζ, Function.update_self]
      simp
  have hrect_gen : ∀ (hν : Bool), η ν = hν →
      rect1x2Holonomy4D (extendTreeOne (coarseBlockBg hNf V)) (blockSite4D x η) μ ν =
        if hν then
          V (x, μ) * V (shiftSite4D x μ, ν) * (V (shiftSite4D x ν, μ))⁻¹ * (V (x, ν))⁻¹
        else 1 := by
    intro hν hη
    unfold rect1x2Holonomy4D
    dsimp only
    rw [hstep2 x η, extendTreeOne_coarseBlockBg_apply_cbbc hNf V (shiftSite4D x μ) η ν,
      extendTreeOne_coarseBlockBg_apply_cbbc hNf V x η ν, hη]
    cases hν
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, inv_one]
      rw [shiftSite4D_blockSite4D_false_cbbc x η hη]
      have hbot := hlong_eq x η
      have htop := hlong_eq x (Function.update η ν true)
      calc extendTreeOne (coarseBlockBg hNf V) (blockSite4D x η, μ) *
              extendTreeOne (coarseBlockBg hNf V) (shiftSite4D (blockSite4D x η) μ, μ) *
              (extendTreeOne (coarseBlockBg hNf V)
                (shiftSite4D (blockSite4D x (Function.update η ν true)) μ, μ))⁻¹ *
              (extendTreeOne (coarseBlockBg hNf V)
                (blockSite4D x (Function.update η ν true), μ))⁻¹
          = (extendTreeOne (coarseBlockBg hNf V) (blockSite4D x η, μ) *
              extendTreeOne (coarseBlockBg hNf V) (shiftSite4D (blockSite4D x η) μ, μ)) *
              (extendTreeOne (coarseBlockBg hNf V) (blockSite4D x (Function.update η ν true), μ) *
                extendTreeOne (coarseBlockBg hNf V)
                  (shiftSite4D (blockSite4D x (Function.update η ν true)) μ, μ))⁻¹ := by group
        _ = V (x, μ) * (V (x, μ))⁻¹ := by rw [hbot, htop]
        _ = 1 := mul_inv_cancel _
    · simp only [↓reduceIte]
      rw [shiftSite4D_blockSite4D_true_cbbc hNf x η hη]
      have hbot := hlong_eq x η
      have htop := hlong_eq (shiftSite4D x ν) (Function.update η ν false)
      calc extendTreeOne (coarseBlockBg hNf V) (blockSite4D x η, μ) *
              extendTreeOne (coarseBlockBg hNf V) (shiftSite4D (blockSite4D x η) μ, μ) *
              V (shiftSite4D x μ, ν) *
              (extendTreeOne (coarseBlockBg hNf V)
                (shiftSite4D (blockSite4D (shiftSite4D x ν) (Function.update η ν false)) μ, μ))⁻¹ *
              (extendTreeOne (coarseBlockBg hNf V)
                (blockSite4D (shiftSite4D x ν) (Function.update η ν false), μ))⁻¹ *
              (V (x, ν))⁻¹
          = (extendTreeOne (coarseBlockBg hNf V) (blockSite4D x η, μ) *
              extendTreeOne (coarseBlockBg hNf V) (shiftSite4D (blockSite4D x η) μ, μ)) *
              V (shiftSite4D x μ, ν) *
              (extendTreeOne (coarseBlockBg hNf V)
                  (blockSite4D (shiftSite4D x ν) (Function.update η ν false), μ) *
                extendTreeOne (coarseBlockBg hNf V)
                  (shiftSite4D (blockSite4D (shiftSite4D x ν) (Function.update η ν false)) μ,
                    μ))⁻¹ *
              (V (x, ν))⁻¹ := by group
        _ = V (x, μ) * V (shiftSite4D x μ, ν) * (V (shiftSite4D x ν, μ))⁻¹ * (V (x, ν))⁻¹ := by
            rw [hbot, htop]
  refine ⟨fun hfalse ↦ by simpa using hrect_gen false hfalse, fun hlt htrue ↦ ?_,
    fun hgt htrue ↦ ?_⟩
  · simpa [plaquetteHolonomy4D] using hrect_gen true htrue
  · have h := hrect_gen true htrue
    simp only [↓reduceIte] at h
    rw [h]
    unfold plaquetteHolonomy4D
    dsimp only
    group

private lemma sum_bool4_single_ite_cbbc (ν : Fin 4) (a b : ℝ) :
    (∑ η : Fin 4 → Bool, if η ν then a else b) = 8 * a + 8 * b := by
  have h1 : (Finset.univ.filter fun η : Fin 4 → Bool ↦ η ν = true).card = 8 := by
    fin_cases ν <;> decide
  have h2 : (Finset.univ.filter fun η : Fin 4 → Bool ↦ ¬ η ν = true).card = 8 := by
    fin_cases ν <;> decide
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, h1, h2]
  norm_num

private lemma sum_ordered_planes_cbbc (g : {pq : Fin 4 × Fin 4 // pq.1 < pq.2} → ℝ) :
    (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
      (if h : μ < ν then g ⟨(μ, ν), h⟩
       else if h' : ν < μ then g ⟨(ν, μ), h'⟩ else 0)) =
      2 * ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2}, g pq := by
  let symG : Fin 4 → Fin 4 → ℝ := fun μ ν ↦
    if h : μ < ν then g ⟨(μ, ν), h⟩
    else if h' : ν < μ then g ⟨(ν, μ), h'⟩ else 0
  have hdiag : ∀ μ : Fin 4, symG μ μ = 0 := fun μ ↦ by dsimp only [symG]; simp
  have herase : ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ, symG μ ν =
      ∑ μ : Fin 4, ∑ ν : Fin 4, symG μ ν := by
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hadd := Finset.add_sum_erase Finset.univ (symG μ) (Finset.mem_univ μ)
    rw [hdiag μ, zero_add] at hadd
    exact hadd
  have hprod : ∑ μ : Fin 4, ∑ ν : Fin 4, symG μ ν = ∑ pq : Fin 4 × Fin 4, symG pq.1 pq.2 :=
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

/-- **`CBBC2b` (`coarseBlockBg_symanzikRectAction_eq`):**
    Exact global Symanzik `1 × 2` action and deficit identities for
    `U_bg = extendTreeOne (coarseBlockBg hNf V)`:
    `symanzikRectAction4D F.wilsonPlaq U_bg = 16 * wilsonAction4D F.wilsonPlaq 1 V +
    96 * |Site4D Nc| * d`, and the rect deficit equals `16` times the coarse Wilson deficit. -/
theorem coarseBlockBg_symanzikRectAction_eq
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (V : Link4D Nc → G) :
    symanzikRectAction4D F.wilsonPlaq (extendTreeOne (coarseBlockBg hNf V)) =
      16 * wilsonAction4D F.wilsonPlaq 1 V + 96 * (Fintype.card (Site4D Nc) : ℝ) * (d : ℝ) ∧
    12 * (Fintype.card (Site4D Nf) : ℝ) * (d : ℝ) -
        symanzikRectAction4D F.wilsonPlaq (extendTreeOne (coarseBlockBg hNf V)) =
      16 * ∑ p_c : Plaquette4D Nc, ((d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c)) := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hs_inv : ∀ u : G, F.wilsonPlaq u⁻¹ = F.wilsonPlaq u := charPlaq_inv G F.rep
  have hact : symanzikRectAction4D F.wilsonPlaq (extendTreeOne (coarseBlockBg hNf V)) =
      16 * wilsonAction4D F.wilsonPlaq 1 V + 96 * (Fintype.card (Site4D Nc) : ℝ) * (d : ℝ) := by
    unfold symanzikRectAction4D wilsonAction4D
    rw [← Equiv.sum_comp (blockSiteEquiv hNf), Fintype.sum_prod_type]
    have hx_sum : ∀ x : Site4D Nc,
        ∑ η : Fin 4 → Bool, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.erase μ,
          F.wilsonPlaq (rect1x2Holonomy4D (extendTreeOne (coarseBlockBg hNf V))
            (blockSite4D x η) μ ν) =
        16 * (∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
            F.wilsonPlaq (plaquetteHolonomy4D V (x, pq))) + 96 * (d : ℝ) := fun x ↦ by
      rw [Finset.sum_comm]
      have hμ : ∀ μ : Fin 4,
          ∑ η : Fin 4 → Bool, ∑ ν ∈ Finset.univ.erase μ,
            F.wilsonPlaq (rect1x2Holonomy4D (extendTreeOne (coarseBlockBg hNf V))
              (blockSite4D x η) μ ν) =
          ∑ ν ∈ Finset.univ.erase μ,
            (8 * (if h : μ < ν then F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), h⟩))
                  else if h' : ν < μ then F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), h'⟩))
                  else 0) + 8 * (d : ℝ)) := fun μ ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν hν ↦ ?_
        have hne : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
        have hterm : ∀ η : Fin 4 → Bool,
            F.wilsonPlaq (rect1x2Holonomy4D (extendTreeOne (coarseBlockBg hNf V))
              (blockSite4D x η) μ ν) =
            if η ν then
              (if h : μ < ν then F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(μ, ν), h⟩))
               else if h' : ν < μ then F.wilsonPlaq (plaquetteHolonomy4D V (x, ⟨(ν, μ), h'⟩))
               else 0)
            else (d : ℝ) := fun η ↦ by
          obtain ⟨hf, hlt_fn, hgt_fn⟩ := coarseBlockBg_rect1x2Holonomy_eq hNf V x η hne
          cases hη : η ν
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hf hη, hs1]
          · simp only [↓reduceIte]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [hlt_fn hlt hη]; simp [hlt]
            · have hnot : ¬ μ < ν := lt_asymm hgt
              rw [hgt_fn hgt hη, hs_inv]; simp [hnot, hgt]
        simp_rw [hterm]
        exact sum_bool4_single_ite_cbbc ν _ _
      simp_rw [hμ, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_ordered_planes_cbbc (fun pq ↦ F.wilsonPlaq (plaquetteHolonomy4D V (x, pq)))]
      have hcard3 : ∀ μ : Fin 4, (Finset.univ.erase μ).card = 3 := fun μ ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]
      simp only [Finset.sum_const, hcard3, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    refine (Finset.sum_congr rfl fun x _ ↦ hx_sum x).trans ?_
    have hB : ∑ x : Site4D Nc, ∑ pq : {pq : Fin 4 × Fin 4 // pq.1 < pq.2},
          F.wilsonPlaq (plaquetteHolonomy4D V (x, pq)) =
        ∑ p : Plaquette4D Nc, F.wilsonPlaq (plaquetteHolonomy4D V p) :=
      (Fintype.sum_prod_type (fun p : Plaquette4D Nc ↦
        F.wilsonPlaq (plaquetteHolonomy4D V p))).symm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hB, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  refine ⟨hact, ?_⟩
  have hcard_s : (Fintype.card (Site4D Nf) : ℝ) = 16 * (Fintype.card (Site4D Nc) : ℝ) := by
    have hnat : Fintype.card (Site4D Nf) = 16 * Fintype.card (Site4D Nc) := by
      rw [card_site4D Nf, card_site4D Nc]
      simp only [Fin.prod_univ_four, hNf]
      ring
    exact_mod_cast hnat
  have hcard_p : (Fintype.card (Plaquette4D Nc) : ℝ) = 6 * (Fintype.card (Site4D Nc) : ℝ) := by
    rw [card_plaquette4D Nc, card_site4D Nc]; push_cast; ring
  rw [hact, hcard_s]
  unfold wilsonAction4D
  simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard_p]
  ring

end CBBC2

/-! ## Section 3 (`CBBC3`): Chart-Ball Fine-Plaquette Bound and Unconditional Cutoff Saturation -/

section CBBC3

private def repUnitary_cbbc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) : Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨F.rep.ρ g, ⟨F.rep.ρ_conjTranspose_mul g, F.rep.ρ_unitary g⟩⟩

private lemma rep_inv_eq_cbbc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    F.rep.ρ g * F.rep.ρ g⁻¹ = 1 ∧ F.rep.ρ g⁻¹ * F.rep.ρ g = 1 :=
  ⟨by rw [← F.rep.ρ_mul, mul_inv_cancel, F.rep.ρ_one],
   by rw [← F.rep.ρ_mul, inv_mul_cancel, F.rep.ρ_one]⟩

private lemma frobNorm_rep_mul_left_cbbc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) (A : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (F.rep.ρ g * A) = frobNorm A :=
  frobNorm_unitary_mul_left (repUnitary_cbbc F g) A

private lemma frobNorm_rep_mul_right_cbbc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (A : Matrix (Fin d) (Fin d) ℂ) (g : G) :
    frobNorm (A * F.rep.ρ g) = frobNorm A :=
  frobNorm_unitary_mul_right A (repUnitary_cbbc F g)

private lemma frobNorm_rep_sub_one_inv_cbbc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g : G) :
    frobNorm (F.rep.ρ g⁻¹ - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ g * (F.rep.ρ g⁻¹ - 1) = 1 - F.rep.ρ g := by
    rw [mul_sub, mul_one, (rep_inv_eq_cbbc F g).1]
  rw [← frobNorm_rep_mul_left_cbbc F g (F.rep.ρ g⁻¹ - 1), heq, frobNorm_sub_rev]

private lemma frobNorm_rep_sub_one_conj_cbbc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h g : G) :
    frobNorm (F.rep.ρ (h * g * h⁻¹) - 1) = frobNorm (F.rep.ρ g - 1) := by
  have heq : F.rep.ρ (h * g * h⁻¹) - 1 = F.rep.ρ h * (F.rep.ρ g - 1) * F.rep.ρ h⁻¹ := by
    rw [F.rep.ρ_mul, F.rep.ρ_mul, mul_sub, sub_mul, mul_one, (rep_inv_eq_cbbc F h).1]
  rw [heq, frobNorm_rep_mul_right_cbbc F _ h⁻¹, frobNorm_rep_mul_left_cbbc F h _]

private lemma frobNorm_rep_sub_eq_cbbc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (g h : G) :
    frobNorm (F.rep.ρ g - F.rep.ρ h) = frobNorm (F.rep.ρ (h⁻¹ * g) - 1) := by
  have heq : F.rep.ρ h⁻¹ * (F.rep.ρ g - F.rep.ρ h) = F.rep.ρ (h⁻¹ * g) - 1 := by
    rw [mul_sub, ← F.rep.ρ_mul, (rep_inv_eq_cbbc F h).2]
  rw [← frobNorm_rep_mul_left_cbbc F h⁻¹ (F.rep.ρ g - F.rep.ρ h), heq]

private lemma frobNorm_prod4_diff_le_cbbc
    {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (v0 v1 v2 v3 w0 w1 w2 w3 : G) :
    frobNorm (F.rep.ρ (v0 * v1 * v2⁻¹ * v3⁻¹) - F.rep.ρ (w0 * w1 * w2⁻¹ * w3⁻¹)) ≤
      frobNorm (F.rep.ρ (w0⁻¹ * v0) - 1) + frobNorm (F.rep.ρ (w1⁻¹ * v1) - 1) +
        frobNorm (F.rep.ρ (w2⁻¹ * v2) - 1) + frobNorm (F.rep.ρ (w3⁻¹ * v3) - 1) := by
  have hstep : ∀ (a b c e : G),
      frobNorm (F.rep.ρ (a * b) - F.rep.ρ (c * e)) ≤
        frobNorm (F.rep.ρ a - F.rep.ρ c) + frobNorm (F.rep.ρ b - F.rep.ρ e) := by
    intro a b c e
    have heq : F.rep.ρ (a * b) - F.rep.ρ (c * e) =
        (F.rep.ρ a - F.rep.ρ c) * F.rep.ρ b + F.rep.ρ c * (F.rep.ρ b - F.rep.ρ e) := by
      rw [F.rep.ρ_mul, F.rep.ρ_mul, sub_mul, mul_sub]; abel
    rw [heq]
    have h1 := frobNorm_add_le ((F.rep.ρ a - F.rep.ρ c) * F.rep.ρ b)
      (F.rep.ρ c * (F.rep.ρ b - F.rep.ρ e))
    rw [frobNorm_rep_mul_right_cbbc F _ b, frobNorm_rep_mul_left_cbbc F c _] at h1
    exact h1
  have hinv_diff : ∀ (v w : G),
      frobNorm (F.rep.ρ v⁻¹ - F.rep.ρ w⁻¹) = frobNorm (F.rep.ρ (w⁻¹ * v) - 1) := by
    intro v w
    rw [frobNorm_rep_sub_eq_cbbc F v⁻¹ w⁻¹, inv_inv]
    have hconj : w * v⁻¹ = w * (w⁻¹ * v)⁻¹ * w⁻¹ := by group
    rw [hconj, frobNorm_rep_sub_one_conj_cbbc F, frobNorm_rep_sub_one_inv_cbbc F]
  have h1 := hstep (v0 * v1 * v2⁻¹) v3⁻¹ (w0 * w1 * w2⁻¹) w3⁻¹
  have h2 := hstep (v0 * v1) v2⁻¹ (w0 * w1) w2⁻¹
  have h3 := hstep v0 v1 w0 w1
  rw [frobNorm_rep_sub_eq_cbbc F v0 w0, frobNorm_rep_sub_eq_cbbc F v1 w1] at h3
  rw [hinv_diff v2 w2] at h2
  rw [hinv_diff v3 w3] at h1
  linarith

/-- Tree-fixed fine gauge configuration parameterized by Euclidean Lie-algebra coordinates
    `ξ : (Site4D Nc × CellNonTreeIdx) → E` around the zero-global-gauge-fixing local background
    `coarseBlockBg hNf V`. -/
def chartPerturbedConfig
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (V : Link4D Nc → G)
    (ξ : (Site4D Nc × CellNonTreeIdx) →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F)))) :
    Link4D Nf → G :=
  extendTreeOne (fun w ↦ coarseBlockBg hNf V w *
    (faithfulHomeomorph F).symm
      (expEucl (faithfulRange F) (isClosed_faithfulRange F)
        (ξ ((nonTreeCellEquiv hNf).symm w))))

/-- **`CBBC3a` (`chartPerturbed_plaquetteDeficit_le`):**
    Exact chart-ball fine-plaquette deficit bound: if every coarse plaquette of `V` obeys
    `(d : ℝ) - F.wilsonPlaq (V_{p_c}) ≤ δ_V` (`0 ≤ δ_V`) and `ξ` lies in the `r_w`-cube
    `∀ i, ‖ξ i‖ < r_w` (`0 < r_w ≤ 1 / 10`), then every fine plaquette `p_f` of
    `chartPerturbedConfig F hNf V ξ` obeys `(d : ℝ) - F.wilsonPlaq (U_ξ_{p_f}) ≤
    2 * δ_V + 64 * r_w ^ 2`. -/
theorem chartPerturbed_plaquetteDeficit_le
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V : Link4D Nc → G} {δ_V r_w : ℝ} (hδV_nn : 0 ≤ δ_V)
    (hrw_pos : 0 < r_w) (hrw_10 : r_w ≤ 1 / 10)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (ξ : (Site4D Nc × CellNonTreeIdx) →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (hξ : ∀ i : Site4D Nc × CellNonTreeIdx, ‖ξ i‖ < r_w)
    (p_f : Plaquette4D Nf) :
    (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D (chartPerturbedConfig F hNf V ξ) p_f) ≤
      2 * δ_V + 64 * r_w ^ 2 := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  let U_bg : Link4D Nf → G := extendTreeOne (coarseBlockBg hNf V)
  let U_ξ : Link4D Nf → G := chartPerturbedConfig F hNf V ξ
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hlink_pert : ∀ e : Link4D Nf,
      frobNorm (F.rep.ρ ((U_bg e)⁻¹ * U_ξ e) - 1) ≤ 2 * r_w := fun e ↦ by
    dsimp only [U_bg, U_ξ, chartPerturbedConfig]
    unfold extendTreeOne
    by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
    · rw [dite_eq_left he, dite_eq_left he, inv_mul_cancel_left]
      change frobNorm (F.rep.ρ ((faithfulHomeomorph F).symm
        (expEucl H hCl (ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)))) - 1) ≤ 2 * r_w
      set v := ξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)
      have hv_10 : ‖v‖ ≤ 1 / 10 := (hξ _).le.trans hrw_10
      have h0_10 : ‖(0 : EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl)))‖ ≤ 1 / 10 := by
        rw [norm_zero]; norm_num
      have hlip := (expEucl_biLipschitz_tenth H hCl (x₁ := v) (x₂ := 0) hv_10 h0_10).2
      rw [sub_zero, expEucl_zero_mat H hCl] at hlip
      have hrep_eq : F.rep.ρ ((faithfulHomeomorph F).symm (expEucl H hCl v)) =
          ((expEucl H hCl v).1 : Matrix (Fin d) (Fin d) ℂ) := by
        have happ := (faithfulHomeomorph F).apply_symm_apply (expEucl H hCl v)
        have hval := congrArg (fun u : H ↦ (u.1 : Matrix (Fin d) (Fin d) ℂ)) happ
        exact hval
      rw [hrep_eq]
      exact hlip.trans (by linarith [hξ ((nonTreeCellEquiv hNf).symm ⟨e, he⟩)])
    · simp only [he, ↓reduceDIte, inv_one, mul_one, F.rep.ρ_one, sub_self, frobNorm_zero]
      linarith
  have hbg_plaq : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_bg p_f) - 1) ≤
      Real.sqrt (2 * δ_V) := by
    rcases p_f with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    set p := (blockSiteEquiv hNf).symm y
    have hy : y = blockSite4D (Nf := Nf) p.1 p.2 := ((blockSiteEquiv hNf).right_inv y).symm
    rw [hy]
    dsimp only [U_bg]
    rw [coarseBlockBg_plaquetteHolonomy_eq hNf V p.1 p.2 hlt]
    cases p.2 μ && p.2 ν
    · simp only [Bool.false_eq_true, ↓reduceIte, F.rep.ρ_one, sub_self, frobNorm_zero]
      exact Real.sqrt_nonneg _
    · simp only [↓reduceIte]
      have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F
        (plaquetteHolonomy4D V (p.1, ⟨(μ, ν), hlt⟩))
      rw [hs1] at hid
      have hbd := hV (p.1, ⟨(μ, ν), hlt⟩)
      have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D V (p.1, ⟨(μ, ν), hlt⟩)) - 1) ^ 2 ≤
          2 * δ_V := by linarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (frobNorm_nonneg _)] at hrt
  have hdiff : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_ξ p_f) -
      F.rep.ρ (plaquetteHolonomy4D U_bg p_f)) ≤ 8 * r_w := by
    rcases p_f with ⟨y, ⟨⟨μ, ν⟩, hlt⟩⟩
    unfold plaquetteHolonomy4D
    dsimp only
    have h4 := frobNorm_prod4_diff_le_cbbc F
      (U_ξ (y, μ)) (U_ξ (shiftSite4D y μ, ν)) (U_ξ (shiftSite4D y ν, μ)) (U_ξ (y, ν))
      (U_bg (y, μ)) (U_bg (shiftSite4D y μ, ν)) (U_bg (shiftSite4D y ν, μ)) (U_bg (y, ν))
    linarith [hlink_pert (y, μ), hlink_pert (shiftSite4D y μ, ν),
      hlink_pert (shiftSite4D y ν, μ), hlink_pert (y, ν)]
  have htri : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_ξ p_f) - 1) ≤
      Real.sqrt (2 * δ_V) + 8 * r_w := by
    have heq : F.rep.ρ (plaquetteHolonomy4D U_ξ p_f) - 1 =
        (F.rep.ρ (plaquetteHolonomy4D U_ξ p_f) - F.rep.ρ (plaquetteHolonomy4D U_bg p_f)) +
          (F.rep.ρ (plaquetteHolonomy4D U_bg p_f) - 1) := by abel
    rw [heq]
    exact (frobNorm_add_le _ _).trans (by linarith)
  have hsq : frobNorm (F.rep.ρ (plaquetteHolonomy4D U_ξ p_f) - 1) ^ 2 ≤
      (Real.sqrt (2 * δ_V) + 8 * r_w) ^ 2 :=
    pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
  have hsq2 : (Real.sqrt (2 * δ_V) + 8 * r_w) ^ 2 ≤
      2 * (Real.sqrt (2 * δ_V)) ^ 2 + 2 * (8 * r_w) ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt (2 * δ_V) - 8 * r_w)]
  have hrt_sq : (Real.sqrt (2 * δ_V)) ^ 2 = 2 * δ_V := Real.sq_sqrt (by positivity)
  have hid := faithfulCarrier_wilsonDefect_eq_half_frobNorm_sq F (plaquetteHolonomy4D U_ξ p_f)
  rw [hs1] at hid
  nlinarith [hsq, hsq2, hrt_sq, hid]

/-- **`CBBC3b` (`coarseSmallFieldCutoff_eq_one_on_chartBall`):**
    Unconditional saturation of Balaban's fine small-field cutoff on the entire chart cube:
    whenever `∀ p_c, D(V_{p_c}) ≤ δ_V`, `0 < r_w ≤ 1 / 10`, and `2 * δ_V + 64 * r_w ^ 2 ≤ δ_f`,
    `coarseSmallFieldCutoff F.wilsonPlaq δ_f (chartPerturbedConfig F hNf V ξ) = 1` identically. -/
theorem coarseSmallFieldCutoff_eq_one_on_chartBall
    {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] [∀ μ, NeZero (Nf μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {V : Link4D Nc → G} {δ_V δ_f r_w : ℝ} (hδV_nn : 0 ≤ δ_V) (hδf : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_10 : r_w ≤ 1 / 10) (hsat : 2 * δ_V + 64 * r_w ^ 2 ≤ δ_f)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V)
    (ξ : (Site4D Nc × CellNonTreeIdx) →
      EuclideanSpace ℝ (Fin (lieDimSubgroup (faithfulRange F) (isClosed_faithfulRange F))))
    (hξ : ∀ i : Site4D Nc × CellNonTreeIdx, ‖ξ i‖ < r_w) :
    coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (chartPerturbedConfig F hNf V ξ) = 1 := by
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  unfold coarseSmallFieldCutoff
  refine Finset.prod_eq_one fun p_f _ ↦ ?_
  have hdef := chartPerturbed_plaquetteDeficit_le F hNf hδV_nn hrw_pos hrw_10 hV ξ hξ p_f
  have hle_δf : F.wilsonPlaq 1 -
      F.wilsonPlaq (plaquetteHolonomy4D (chartPerturbedConfig F hNf V ξ) p_f) ≤ δ_f := by
    rw [hs1]; linarith
  have hq : (F.wilsonPlaq 1 -
      F.wilsonPlaq (plaquetteHolonomy4D (chartPerturbedConfig F hNf V ξ) p_f)) / δ_f ≤ 1 :=
    (div_le_one hδf).mpr hle_δf
  have hmin : min (1 : ℝ) (2 - (F.wilsonPlaq 1 -
      F.wilsonPlaq (plaquetteHolonomy4D (chartPerturbedConfig F hNf V ξ) p_f)) / δ_f) = 1 :=
    min_eq_left (by linarith)
  rw [hmin]
  exact max_eq_right zero_le_one

/-- **`CBBC3c` (`stepStapledChartPart_cutoff_eq_bare`):**
    Complete elimination of the fine small-field cutoff `χ_f` from `stepStapledChartPart`:
    whenever `∀ p_c, D(V_{p_c}) ≤ δ_V`, `0 < r_w ≤ 1 / 10`, and `2 * δ_V + 64 * r_w ^ 2 ≤ δ_f`,
    `stepStapledChartPart (χ_f * B_f) V = stepStapledChartPart B_f V` identically. -/
theorem stepStapledChartPart_cutoff_eq_bare
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    (a₀ : ℝ) (B_f : (Link4D Nf → G) → ℝ)
    {V : Link4D Nc → G} {δ_V δ_f r_w : ℝ} (hδV_nn : 0 ≤ δ_V) (hδf : 0 < δ_f)
    (hrw_pos : 0 < r_w) (hrw_10 : r_w ≤ 1 / 10) (hsat : 2 * δ_V + 64 * r_w ^ 2 ≤ δ_f)
    (hV : ∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ δ_V) :
    stepStapledChartPart G F hNf a₀
        (fun U ↦ coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f U * B_f U) r_w V =
      stepStapledChartPart G F hNf a₀ B_f r_w V := by
  let H := faithfulRange F
  let hCl := isClosed_faithfulRange F
  let E := EuclideanSpace ℝ (Fin (lieDimSubgroup H hCl))
  let S : Set ((Site4D Nc × CellNonTreeIdx) → E) :=
    { ξ | ∀ i : Site4D Nc × CellNonTreeIdx, ‖ξ i‖ < r_w }
  have hS_meas : MeasurableSet S := by
    have heq : S = Set.univ.pi (fun _ : Site4D Nc × CellNonTreeIdx ↦ Metric.ball (0 : E) r_w) := by
      ext ξ; simp [S, Metric.mem_ball, dist_zero_right]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  unfold stepStapledChartPart
  dsimp only
  congr 1
  refine MeasureTheory.setIntegral_congr_fun hS_meas fun ξ hξ ↦ ?_
  have hχ1 := coarseSmallFieldCutoff_eq_one_on_chartBall F hNf hδV_nn hδf hrw_pos hrw_10 hsat hV ξ
    hξ
  change (stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
      (chartPerturbedConfig F hNf V ξ) V *
      (coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f (chartPerturbedConfig F hNf V ξ) *
        B_f (chartPerturbedConfig F hNf V ξ))) * _ = _
  rw [hχ1, one_mul]
  rfl

end CBBC3

/-! ## Section 4 (`CBBC4`): Direct Bare-Saddle Discharge into `NTCL4` Three-Zone Bootstrap -/

section CBBC4

private lemma wilsonPlaq_conj_cbbc {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (F : FaithfulGaugeCarrier G d) (h u : G) :
    F.wilsonPlaq (h * u * h⁻¹) = F.wilsonPlaq u := by
  unfold FaithfulGaugeCarrier.wilsonPlaq ContUnitaryRep.char
  rw [F.rep.ρ_mul, F.rep.ρ_mul, Matrix.trace_mul_cycle, ← F.rep.ρ_mul,
    inv_mul_cancel, F.rep.ρ_one, one_mul]

private lemma continuous_extendTreeOne_cbbc {G : Type*} [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)] :
    Continuous (extendTreeOne (G := G) (Nc := Nc) (Nf := Nf)) := by
  refine continuous_pi fun e ↦ ?_
  unfold extendTreeOne
  by_cases he : e ∉ treeLinkFinset (Nc := Nc) (Nf := Nf)
  · simp only [he]
    exact continuous_apply (⟨e, he⟩ : NonTreeLink4D Nc Nf)
  · simp only [he, ↓reduceDIte]
    exact continuous_const

private lemma continuous_coarseBlockBg_eval_cbbc {G : Type*} [One G] [TopologicalSpace G]
    {Nc Nf : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) (w : NonTreeLink4D Nc Nf) :
    Continuous (fun V : Link4D Nc → G ↦ coarseBlockBg hNf V w) := by
  cases hp : ((blockSiteEquiv hNf).symm w.1.1).2 w.1.2
  · have hfun : (fun V : Link4D Nc → G ↦ coarseBlockBg hNf V w) = fun _ ↦ (1 : G) := by
      funext V; unfold coarseBlockBg; simp [hp]
    rw [hfun]; exact continuous_const
  · have hfun : (fun V : Link4D Nc → G ↦ coarseBlockBg hNf V w) =
        fun V ↦ V (((blockSiteEquiv hNf).symm w.1.1).1, w.1.2) := by
      funext V; unfold coarseBlockBg; simp [hp]
    rw [hfun]; exact continuous_apply _

private lemma isOpen_joint_nonTreeChart_cbbc
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ) {r_w : ℝ}
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F)) :
    IsOpen { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
      p.2 ∈ nonTreeChartRegion F hNf r_w p.1 } := by
  have heq : { p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) |
        p.2 ∈ nonTreeChartRegion F hNf r_w p.1 } =
      ⋂ w : NonTreeLink4D Nc Nf,
        (fun p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) ↦
          faithfulOnto F ((coarseBlockBg hNf p.1 w)⁻¹ * p.2 w)) ⁻¹'
            expBall (faithfulRange F) (isClosed_faithfulRange F) r_w := by
    ext ⟨V, W⟩
    simp [nonTreeChartRegion]
  have hNf_ne : ∀ μ : Fin 4, NeZero (Nf μ) := fun μ ↦
    ⟨by rw [hNf μ]; exact Nat.mul_ne_zero two_ne_zero (NeZero.ne (Nc μ))⟩
  rw [heq]
  refine isOpen_iInter_of_finite fun w ↦ ?_
  have hcont : Continuous fun p : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) ↦
      faithfulOnto F ((coarseBlockBg hNf p.1 w)⁻¹ * p.2 w) :=
    (continuous_faithfulOnto F).comp
      ((((continuous_coarseBlockBg_eval_cbbc hNf w).comp continuous_fst).inv).mul
        ((continuous_apply w).comp continuous_snd))
  exact (isOpen_expBall (faithfulRange F) (isClosed_faithfulRange F) hrw_le).preimage hcont

/-- **`CBBC4` (`chartSaddle_sandwich_to_threeZone_l1`):**
    Discharges `NTCL4`'s `hchart_l1` directly from a bare (zero-`χ_f`) pointwise two-sided
    Euclidean saddle sandwich `(1 - ε_sad) * zV * B_c V ≤ stepStapledChartPart B_f V ≤
    (1 + ε_sad) * zV * B_c V` on `χ_in > 0` (`4 * δ_in + 64 * r_w ^ 2 ≤ δ_f`) plus the upper
    bound on `χ_m > 0`, welding directly into `threeZone_chartBootstrap_l1_le`. -/
theorem chartSaddle_sandwich_to_threeZone_l1
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (F : FaithfulGaugeCarrier G d)
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (hNf : ∀ μ : Fin 4, Nf μ = 2 * Nc μ)
    {a₀ δ_f δ_c δ_in δ_mid r_w zV ε_sad δ_ann ε_mis ε_nc : ℝ}
    (hδ_f : 0 < δ_f) (hδ_c : 0 < δ_c) (hδ_c_in : δ_c ≤ δ_in) (hδ_in_le : δ_in ≤ δ_mid)
    (hrw_pos : 0 < r_w)
    (hrw_le : r_w ≤ haarChartRadius (faithfulRange F) (isClosed_faithfulRange F))
    (hsat : 4 * δ_in + 64 * r_w ^ 2 ≤ δ_f)
    (hzV : 0 < zV) (hε_sad : 0 ≤ ε_sad) (hεm_nn : 0 ≤ ε_mis) (hεn_nn : 0 ≤ ε_nc)
    (hε_lt1 : ε_mis + ε_nc < 1)
    {B_f : (Link4D Nf → G) → ℝ} (hBf_cont : Continuous B_f) (hBf_nn : ∀ U, 0 ≤ B_f U)
    (hBf_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G), B_f (gaugeTransform4D g U) = B_f U)
    {B_c : (Link4D Nc → G) → ℝ} (hBc_cont : Continuous B_c) (hBc_nn : ∀ V, 0 ≤ B_c V)
    (hsad_lo : ∀ V : Link4D Nc → G,
      (∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ 2 * δ_in) →
      (1 - ε_sad) * (zV * B_c V) ≤ stepStapledChartPart G F hNf a₀ B_f r_w V)
    (hsad_hi : ∀ V : Link4D Nc → G,
      (∀ p_c : Plaquette4D Nc, (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ 2 * δ_mid) →
      stepStapledChartPart G F hNf a₀ B_f r_w V ≤ (1 + ε_sad) * (zV * B_c V))
    (hann_l1 :
      let χ_m := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
      ∫ V : Link4D Nc → G, (χ_m V - χ_c V) * B_c V ∂(linkHaar4D G Nc) ≤
        δ_ann * ∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc))
    (hmis_l1 :
      let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
      let χ_m := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
      ∫ V : Link4D Nc → G,
        (1 - χ_m V) * stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀
          (fun U ↦ χ_f U * B_f U) V ∂(linkHaar4D G Nc) ≤
        ε_mis * ∫ U : Link4D Nf → G, χ_f U * B_f U ∂(linkHaar4D G Nf))
    (hnc_l1 :
      let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
      ∫ V : Link4D Nc → G,
        stepStapledNonChartTail G F hNf a₀ (fun U ↦ χ_f U * B_f U) r_w V
          ∂(linkHaar4D G Nc) ≤
        ε_nc * ∫ U : Link4D Nf → G, χ_f U * B_f U ∂(linkHaar4D G Nf)) :
    let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
    let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
    let W_st := stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (fun U ↦ χ_f U * B_f U)
    let ΔE : (Link4D Nc → G) → ℝ := fun V ↦ W_st V - zV * (χ_c V * B_c V)
    Continuous ΔE ∧
    (∀ V : Link4D Nc → G, W_st V = zV * (χ_c V * B_c V) + ΔE V) ∧
    ∫ V : Link4D Nc → G, |ΔE V| ∂(linkHaar4D G Nc) ≤
      ((ε_sad + (2 + 2 * ε_sad) * δ_ann + ε_mis + ε_nc) / (1 - ε_mis - ε_nc)) *
        (zV * ∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc)) := by
  dsimp only
  have hs := F.continuous_wilsonPlaq
  have hs1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hδ_in_pos : 0 < δ_in := lt_of_lt_of_le hδ_c hδ_c_in
  have hδ_le : δ_c ≤ δ_mid := hδ_c_in.trans hδ_in_le
  have hδ_m : 0 < δ_mid := lt_of_lt_of_le hδ_c hδ_le
  have hrw_10 : r_w ≤ 1 / 10 :=
    hrw_le.trans (haarChartRadius_le_tenth (faithfulRange F) (isClosed_faithfulRange F))
  obtain ⟨hχf_cont, hχf_gi, hχf_01, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nf) hs (wilsonPlaq_conj_cbbc F) hδ_f
  obtain ⟨_, _, _, _, hχin_zero, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_cbbc F) hδ_in_pos
  obtain ⟨hχm_cont, _, hχm_01, _, hχm_zero, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_cbbc F) hδ_m
  obtain ⟨hχc_cont, _, _, _, _, _, _⟩ :=
    coarseSmallFieldCutoff_gaugeInv_and_union_le (Nc := Nc) hs (wilsonPlaq_conj_cbbc F) hδ_c
  let χ_f := coarseSmallFieldCutoff (Nc := Nf) F.wilsonPlaq δ_f
  let χ_in := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_in
  let χ_m := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_mid
  let χ_c := coarseSmallFieldCutoff (Nc := Nc) F.wilsonPlaq δ_c
  let W_cut : (Link4D Nf → G) → ℝ := fun U ↦ χ_f U * B_f U
  have hWcut_cont : Continuous W_cut := hχf_cont.mul hBf_cont
  have hWcut_nn : ∀ U, 0 ≤ W_cut U := fun U ↦ mul_nonneg (hχf_01 U).1 (hBf_nn U)
  have hWcut_gi : ∀ (g : Site4D Nf → G) (U : Link4D Nf → G),
      W_cut (gaugeTransform4D g U) = W_cut U := fun g U ↦ by
    dsimp only [W_cut, χ_f]; rw [hχf_gi g U, hBf_gi g U]
  let W_ch_cut := stepStapledChartPart G F hNf a₀ W_cut r_w
  let W_ch_bare := stepStapledChartPart G F hNf a₀ B_f r_w
  -- Pointwise bounds `0 ≤ W_ch_cut V ≤ W_ch_bare V` via `FCSI2b`.
  have hch_bounds : ∀ V : Link4D Nc → G, 0 ≤ W_ch_cut V ∧ W_ch_cut V ≤ W_ch_bare V := fun V ↦ by
    let Φ_cut : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne W) V *
        W_cut (extendTreeOne W)
    let Φ_bare : (NonTreeLink4D Nc Nf → G) → ℝ := fun W ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne W) V *
        B_f (extendTreeOne W)
    have hker_W : Continuous fun W : NonTreeLink4D Nc Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne W) V :=
      (CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
        (continuous_extendTreeOne_cbbc.prodMk continuous_const)
    have hΦc_cont : Continuous Φ_cut := hker_W.mul (hWcut_cont.comp continuous_extendTreeOne_cbbc)
    have hΦb_cont : Continuous Φ_bare := hker_W.mul (hBf_cont.comp continuous_extendTreeOne_cbbc)
    have hpull_c :=
      faithfulNonTreeSaddlePullback F hNf (coarseBlockBg hNf V) hΦc_cont hrw_pos hrw_le
    have hpull_b :=
      faithfulNonTreeSaddlePullback F hNf (coarseBlockBg hNf V) hΦb_cont hrw_pos hrw_le
    have heq_c : W_ch_cut V = ∫ W in nonTreeChartRegion F hNf r_w V, Φ_cut W
        ∂(nonTreeHaar4D G Nc Nf) := hpull_c.symm
    have heq_b : W_ch_bare V = ∫ W in nonTreeChartRegion F hNf r_w V, Φ_bare W
        ∂(nonTreeHaar4D G Nc Nf) := hpull_b.symm
    rw [heq_c, heq_b]
    refine ⟨MeasureTheory.integral_nonneg fun W ↦ mul_nonneg
        (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ (extendTreeOne W) V).le
        (hWcut_nn (extendTreeOne W)), ?_⟩
    refine MeasureTheory.integral_mono
      ((hΦc_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict)
      ((hΦb_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).restrict)
      fun W ↦ ?_
    have hk_nn := (CovariantStapledBlockGauge4D.stapledBlockKer_pos G hs a₀ (extendTreeOne W) V).le
    have hle : W_cut (extendTreeOne W) ≤ B_f (extendTreeOne W) :=
      (mul_le_mul_of_nonneg_right (hχf_01 (extendTreeOne W)).2 (hBf_nn (extendTreeOne W))).trans_eq
        (one_mul _)
    exact mul_le_mul_of_nonneg_left hle hk_nn
  -- Integrability of `χ_m V * |W_ch_cut V - zV * B_c V|`.
  let W_st := stepStapledWeight G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ W_cut
  let W_nc := stepStapledNonChartTail G F hNf a₀ W_cut r_w
  let S_out : Set ((Link4D Nc → G) × (NonTreeLink4D Nc Nf → G)) :=
    { p | p.2 ∈ nonTreeChartRegion F hNf r_w p.1 }ᶜ
  have hSout_meas : MeasurableSet S_out :=
    (isOpen_joint_nonTreeChart_cbbc G F (Nf := Nf) hNf hrw_le).isClosed_compl.measurableSet
  let F_joint : (Link4D Nc → G) × (NonTreeLink4D Nc Nf → G) → ℝ := fun p ↦
    stapledBlockKer G (Nf := Nf) (Nc := Nc) F.wilsonPlaq a₀ (extendTreeOne p.2) p.1 *
      W_cut (extendTreeOne p.2)
  have hFj_cont : Continuous F_joint :=
    ((CovariantStapledBlockGauge4D.continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a₀).comp
      ((continuous_extendTreeOne_cbbc.comp continuous_snd).prodMk continuous_fst)).mul
      (hWcut_cont.comp (continuous_extendTreeOne_cbbc.comp continuous_snd))
  have hprod_int : Integrable (S_out.indicator F_joint)
      ((linkHaar4D G Nc).prod (nonTreeHaar4D G Nc Nf)) :=
    (hFj_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
      hSout_meas
  have hWnc_int : Integrable W_nc (linkHaar4D G Nc) := by
    have hWnc_eq : W_nc = fun V ↦ ∫ W : NonTreeLink4D Nc Nf → G, S_out.indicator F_joint (V, W)
        ∂(nonTreeHaar4D G Nc Nf) := by
      funext V
      dsimp only [W_nc]
      unfold stepStapledNonChartTail
      have hS_V : MeasurableSet (nonTreeChartRegion F hNf r_w V)ᶜ :=
        ((isOpen_joint_nonTreeChart_cbbc G F (Nf := Nf) hNf hrw_le).preimage
          (continuous_const.prodMk continuous_id)).isClosed_compl.measurableSet
      rw [← MeasureTheory.integral_indicator hS_V]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
      dsimp only
      by_cases hmem : W ∈ (nonTreeChartRegion F hNf r_w V)ᶜ
      · have hmem2 : (V, W) ∈ S_out := hmem
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem2]
      · have hmem2 : (V, W) ∉ S_out := hmem
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem2]
    rw [hWnc_eq]
    exact hprod_int.integral_prod_left
  have hWch_int : Integrable W_ch_cut (linkHaar4D G Nc) := by
    have hsplit : W_ch_cut = fun V ↦ W_st V - W_nc V := funext fun V ↦ by
      have h := stepStapledWeight_eq_nonTreeChart_add_tail G F hNf a₀ hWcut_cont hWcut_gi
        hrw_pos hrw_le V
      linarith
    rw [hsplit]
    exact (integrable_continuous_linkHaar4D G
      (continuous_stepStapledWeight G hs a₀ hWcut_cont)).sub hWnc_int
  have hBc_z_int : Integrable (fun V ↦ zV * B_c V) (linkHaar4D G Nc) :=
    integrable_continuous_linkHaar4D G (continuous_const.mul hBc_cont)
  have hT_int : Integrable (fun V ↦ χ_m V * |W_ch_cut V - zV * B_c V|) (linkHaar4D G Nc) := by
    refine Integrable.mono' ((hWch_int.sub hBc_z_int).abs)
      ((hχm_cont.aestronglyMeasurable).mul (hWch_int.sub hBc_z_int).abs.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun V ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχm_01 V).1, abs_abs]
    exact (mul_le_mul_of_nonneg_right (hχm_01 V).2 (abs_nonneg _)).trans_eq (one_mul _)
  -- Pointwise bound discharging `hchart_l1` with `δ_chart := ε_sad + (1 + 2 * ε_sad) * δ_ann`.
  have hpt : ∀ V : Link4D Nc → G,
      χ_m V * |W_ch_cut V - zV * B_c V| ≤
        ε_sad * (zV * (χ_c V * B_c V)) +
          (1 + 2 * ε_sad) * (zV * ((χ_m V - χ_c V) * B_c V)) := fun V ↦ by
    have hmc := coarseSmallFieldCutoff_mono_delta (Nc := Nc) F hδ_c hδ_le V
    have hci := coarseSmallFieldCutoff_mono_delta (Nc := Nc) F hδ_c hδ_c_in V
    have him := coarseSmallFieldCutoff_mono_delta (Nc := Nc) F hδ_in_pos hδ_in_le V
    have hB_nn : 0 ≤ zV * B_c V := mul_nonneg hzV.le (hBc_nn V)
    by_cases hχm0 : χ_m V = 0
    · rw [hχm0, zero_mul]
      have hχc0 : χ_c V = 0 := le_antisymm (hmc.2.1.trans (le_of_eq hχm0)) hmc.1
      rw [hχc0]; simp
    · have hV_mid : ∀ p_c : Plaquette4D Nc,
          (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ 2 * δ_mid := by
        intro p_c
        by_contra hgt
        exact hχm0 (hχm_zero V ⟨p_c, by rw [hs1]; linarith⟩)
      have hhi_m : W_ch_cut V ≤ (1 + ε_sad) * (zV * B_c V) :=
        (hch_bounds V).2.trans (hsad_hi V hV_mid)
      have habs_m : |W_ch_cut V - zV * B_c V| ≤ (1 + ε_sad) * (zV * B_c V) :=
        abs_le.mpr ⟨by nlinarith [(hch_bounds V).1, hB_nn, hε_sad], by linarith⟩
      have hin_term : χ_in V * |W_ch_cut V - zV * B_c V| ≤ χ_in V * (ε_sad * (zV * B_c V)) := by
        by_cases hχin0 : χ_in V = 0
        · rw [hχin0, zero_mul, zero_mul]
        · have hV_in : ∀ p_c : Plaquette4D Nc,
              (d : ℝ) - F.wilsonPlaq (plaquetteHolonomy4D V p_c) ≤ 2 * δ_in := by
            intro p_c
            by_contra hgt
            exact hχin0 (hχin_zero V ⟨p_c, by rw [hs1]; linarith⟩)
          have hcut_eq : W_ch_cut V = W_ch_bare V :=
            stepStapledChartPart_cutoff_eq_bare G F hNf a₀ B_f (by linarith) hδ_f hrw_pos
              hrw_10 (by linarith) hV_in
          have habs_in : |W_ch_cut V - zV * B_c V| ≤ ε_sad * (zV * B_c V) := by
            rw [hcut_eq]
            exact abs_le.mpr ⟨by linarith [hsad_lo V hV_in], by linarith [hsad_hi V hV_mid]⟩
          exact mul_le_mul_of_nonneg_left habs_in him.1
      have hann_term : (χ_m V - χ_in V) * |W_ch_cut V - zV * B_c V| ≤
          (χ_m V - χ_in V) * ((1 + ε_sad) * (zV * B_c V)) :=
        mul_le_mul_of_nonneg_left habs_m (sub_nonneg.mpr him.2.1)
      have hsum : χ_m V * |W_ch_cut V - zV * B_c V| ≤
          (χ_m V * ε_sad + (χ_m V - χ_in V)) * (zV * B_c V) := by
        nlinarith [hin_term, hann_term]
      have hstep : χ_m V * ε_sad + (χ_m V - χ_in V) ≤
          ε_sad * χ_c V + (1 + 2 * ε_sad) * (χ_m V - χ_c V) := by
        nlinarith [hci.2.1, hmc.2.1, hε_sad]
      have hfin := mul_le_mul_of_nonneg_right hstep hB_nn
      linarith
  have hchart_l1 : ∫ V : Link4D Nc → G, χ_m V * |W_ch_cut V - zV * B_c V| ∂(linkHaar4D G Nc) ≤
      (ε_sad + (1 + 2 * ε_sad) * δ_ann) *
        (zV * ∫ V : Link4D Nc → G, χ_c V * B_c V ∂(linkHaar4D G Nc)) := by
    have hr1 : Integrable (fun V ↦ ε_sad * (zV * (χ_c V * B_c V))) (linkHaar4D G Nc) :=
      integrable_continuous_linkHaar4D G
        (continuous_const.mul (continuous_const.mul (hχc_cont.mul hBc_cont)))
    have hr2 : Integrable (fun V ↦ (1 + 2 * ε_sad) * (zV * ((χ_m V - χ_c V) * B_c V)))
        (linkHaar4D G Nc) :=
      integrable_continuous_linkHaar4D G
        (continuous_const.mul (continuous_const.mul ((hχm_cont.sub hχc_cont).mul hBc_cont)))
    have hmono := MeasureTheory.integral_mono hT_int (hr1.add hr2) hpt
    rw [MeasureTheory.integral_add' hr1 hr2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at hmono
    have hann_mul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hann_l1 hzV.le)
      (by linarith : (0 : ℝ) ≤ 1 + 2 * ε_sad)
    linarith
  have hboot := threeZone_chartBootstrap_l1_le G F hNf hδ_f hδ_c hδ_le hrw_pos hrw_le hzV
    hεm_nn hεn_nn hε_lt1 hBf_cont hBf_nn hBf_gi hBc_cont hBc_nn hchart_l1 hann_l1 hmis_l1 hnc_l1
  refine ⟨hboot.1, hboot.2.1, ?_⟩
  have hcoef : (ε_sad + (1 + 2 * ε_sad) * δ_ann + δ_ann + ε_mis + ε_nc) / (1 - ε_mis - ε_nc) =
      (ε_sad + (2 + 2 * ε_sad) * δ_ann + ε_mis + ε_nc) / (1 - ε_mis - ε_nc) := by ring
  simpa only [hcoef] using hboot.2.2

end CBBC4

end
end Aperanton.CoarseBlockBackgroundActionAndChartCutoff4D
