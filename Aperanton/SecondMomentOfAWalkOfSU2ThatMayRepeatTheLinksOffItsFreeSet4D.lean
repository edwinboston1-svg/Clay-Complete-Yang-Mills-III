/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.SecondMomentOfAFamilyOfWalksAndSquaresOfSU2OnTheSlice4D

/-!
# The second moment of a walk of SU(2) that may repeat the links off its free set

## What it binds
`walkVal`, `walkMat`, `splitPre`, `splitSlots`, `walkMat_eq_split`, `splitSlots_links`,
`su2_spin_scaledUnitary_linkMean`, `trace_walkMat_spin`, `charPlaq_sq_eq`, `level_two_four_le`,
`trace_slotRho_prod_re` of root 2016; `integral_prod_sq_le`, `walkVal_update_of_not_mem` of
root 2017; `norm_integral_wordProd_le_pow` of root 1979; `MutuallyFree` of root 1972; `slotRho`
of root 1998; `spatW` of `Aperanton.BondMoveDecimation4D`; `wilsonP` of
`Aperanton.LayerBlockSplit4D`.

## The statement it supplies
The statements of roots 2016 and 2017 for a walk whose links in the mutually free set `T` are
different, while its other links may occur more than once: the expansion of the layer in powers
of the character puts several strands on a link, and a walk of a family may pass a link twice.
For such a walk `g` that holds every link of `T`, and a continuous `Φ` free of `T`, the
integral of the character of the spin `m / 2` at the member along `g` times `Φ` is at most
`(m + 1) u ^ card T` times the integral of `|Φ|`; for `Φ ≥ 0` the integral of the square of the
character is at most `1 + 3 u ^ card T` times the integral of `Φ`, and on the window
`0.32956 ≤ β ≤ 0.32957` with `u = 0.2035`. The same for a family of such walks. The line works
toward the hypothesis `h` of `su2_first_rung_from_tenth_of_centred` (root 1976) and its form
with the bar `1/50` (root 1994): the second moments of the families of walks in the sum of
squares of the centred form (root 2015).

## What it proves
* `length_filter_eq_card`: a list whose members in `T` are different and that holds every
  member of `T` has `card T` members in `T`.
* `su2_norm_integral_spin_walkMat_le_rep`, `su2_abs_integral_spinChar_walk_le_rep`: Lemma F (b)
  in every spin for a walk that may repeat the links off `T`.
* `su2_integral_walk_sq_le_rep`, `su2_integral_walk_sq_le_window_rep`,
  `su2_integral_trace_sq_le_window_rep`: the second moment of such a walk.
* `su2_walk_sq_bound_rep`, `su2_integral_family_sq_le_window_rep`: the second moment of a
  family of such walks.

## From which hypotheses
The sides of the slice are even; `β ≥ 0`, and `32956/100000 ≤ β ≤ 32957/100000` in the
statements on the window; the links of the walk in `T` are different and `T` is mutually free.

## The domain of the theorems
SU(2) at Wilson's weight on a slice of even sides.
-/

set_option autoImplicit false

open MeasureTheory
open scoped Matrix

namespace Aperanton.WalksThatRepeatLinks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondMoveDecimation4D (Plane4 spatPlane spatW continuous_spatW)
open Aperanton.LayerBlockSplit4D (wilsonP)
open Aperanton.FourColouringOfTheLinksOfTheSlice4D
open Aperanton.ProductFormOfTheSliceWeightOnFreeLinks4D
open Aperanton.WordOfMutuallyFreeLinks4D
open Aperanton.SpinsOfSU2OnTheLattice4D
open Aperanton.SquareMeanOfSU2OnTheSlice4D (continuous_wilsonP)
open Aperanton.WalksOfEverySpinOfSU2OnTheSlice4D
open Aperanton.SecondMomentOfAFamily4D (integral_prod_sq_le walkVal_update_of_not_mem)
open Aperanton.FactorForEveryLinkOfSU2OnTheSlice4D (slotRho)

noncomputable section

local notation "χ" => charPlaq SU2Group su2FundRep

/-- A list whose members in `T` are different and that holds every member of `T` has `card T`
members in `T`. -/
theorem length_filter_eq_card {α : Type*} [DecidableEq α] {l : List α} {T : Finset α}
    (hnd : (l.filter (· ∈ T)).Nodup) (hT : ∀ e ∈ T, e ∈ l) :
    (l.filter (· ∈ T)).length = T.card := by
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext e
  rw [List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨_, h⟩
    simpa using h
  · intro h
    exact ⟨hT e h, by simpa using h⟩

section Bound

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **Lemma F (b) in the spin `m / 2`, for a walk that may repeat the links off `T`.** On a
slice of even sides at Wilson's weight with `β ≥ 0`, for `u` a bound of the level of the spin
`m / 2` on `[0, 4 β]`: for a walk whose links in the mutually free set `T` are different and a
continuous `Φ` free of the links of `T`, the integral of the trace of the walk in the spin
`m / 2` times `Φ` against the weight of the slice is at most `u ^ k (m + 1)` times the integral
of `‖Φ‖`, `k` the number of the links of the walk in `T`. -/
theorem su2_norm_integral_spin_walkMat_le_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup) {Φ : (Link3D M → SU2Group) → ℂ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → |spinLevel m κ| ≤ u) :
    ‖∫ V, (walkMat (spinRep m) g V).trace * Φ V *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      u ^ ((g.map Prod.fst).filter (· ∈ T)).length * ((m + 1 : ℕ) : ℝ) *
        ∫ V, ‖Φ V‖ * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hpos : ∀ q g, 0 < wilsonP χ β q g := fun _ _ ↦ Real.exp_pos _
  have hnd' : ((splitSlots (spinRep m) T g).map Prod.fst).Nodup := by
    rw [splitSlots_links]
    exact hnd
  have h := norm_integral_wordProd_le_pow SU2Group hM hw hpos hT hΦc hΦ
    (splitSlots (spinRep m) T g) hnd' (slotsOver_splitSlots (spinRep m) T g)
    (A := splitPre (spinRep m) T g) (matCont_splitPre (spinRep m) T g)
    (matFree_splitPre (spinRep m) T g) (splitPre_unitary (spinRep m) T g) (u := u)
    (fun s hs V ↦ by
      rcases splitSlots_rho (spinRep m) T g s hs with h | h
      · rw [h]
        exact (su2_spin_scaledUnitary_linkMean hM hβ m s.1 V hu).1
      · rw [h]
        exact (su2_spin_scaledUnitary_linkMean hM hβ m s.1 V hu).2)
    (splitSlots_unitary (spinRep m) T g)
  have hlen : (splitSlots (spinRep m) T g).length =
      ((g.map Prod.fst).filter (· ∈ T)).length := by
    rw [← splitSlots_links (spinRep m) T g, List.length_map]
  rw [hlen] at h
  simp only [← walkMat_eq_split] at h
  exact h

/-- **Lemma F (b) for the character of the spin `m / 2` of a walk that may repeat the links off
`T`.** For a walk whose links in the mutually free set `T` are different and that holds every
link of `T`, and a continuous real `Φ` free of the links of `T`: the integral of the character
of the spin `m / 2` at the member along the walk times `Φ` against the weight of the slice is
at most `u ^ card T (m + 1)` times the integral of `|Φ|`. -/
theorem su2_abs_integral_spinChar_walk_le_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup) (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → |spinLevel m κ| ≤ u) :
    |∫ V, spinChar m (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)| ≤
      u ^ T.card * ((m : ℝ) + 1) *
        ∫ V, |Φ V| * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h : ‖∫ V, (walkMat (spinRep m) g V).trace * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M)‖ ≤
      u ^ ((g.map Prod.fst).filter (· ∈ T)).length * ((m + 1 : ℕ) : ℝ) *
        ∫ V, ‖((Φ V : ℝ) : ℂ)‖ * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) :=
    su2_norm_integral_spin_walkMat_le_rep hM hβ m hT hnd
      (Φ := fun V ↦ ((Φ V : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hΦc)
      (fun e he V x ↦ by simp only [hΦ e he V x]) hu
  have e1 : ∫ V, (walkMat (spinRep m) g V).trace * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) ∂(sliceHaar3D SU2Group M) =
      ((∫ V, spinChar m (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change (walkMat (spinRep m) g V).trace * ((Φ V : ℝ) : ℂ) *
        ((spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ) =
      ((spinChar m (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V : ℝ) : ℂ)
    rw [trace_walkMat_spin, Complex.ofReal_mul, Complex.ofReal_mul]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
    push_cast
    ring
  rw [e1, Complex.norm_real, Real.norm_eq_abs, length_filter_eq_card hnd hTg, hcast] at h
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- **The second moment of a walk that may repeat the links off `T`.** For a walk whose links
in the mutually free set `T` are different and that holds every link of `T`, and a continuous
`Φ ≥ 0` free of the links of `T`: the integral of the square of the character at the member
along the walk times `Φ` against the weight of the slice is at most `1 + 3 u ^ card T` times
the integral of `Φ`, with `u` a bound of the level of the spin one on `[0, 4 β]`. -/
theorem su2_integral_walk_sq_le_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ : 0 ≤ β)
    {T : Finset (Link3D M)} (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup) (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) {u : ℝ}
    (hu : ∀ κ : ℝ, 0 ≤ κ → κ ≤ 4 * β → |spinLevel 2 κ| ≤ u) :
    ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      (1 + 3 * u ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have hw : ∀ q, Continuous (wilsonP χ β q) := fun q ↦ continuous_wilsonP β q
  have hW : Continuous fun V : Link3D M → SU2Group ↦ spatW SU2Group (wilsonP χ β) V :=
    continuous_spatW SU2Group hw
  have hS : Continuous fun V : Link3D M → SU2Group ↦ spinChar 2 (walkVal g V) :=
    (continuous_spinChar 2).comp (continuous_walkVal g)
  have h := su2_abs_integral_spinChar_walk_le_rep hM hβ 2 hT hnd hTg hΦc hΦ hu
  have habs : (fun V : Link3D M → SU2Group ↦ |Φ V| * spatW SU2Group (wilsonP χ β) V) =
      fun V ↦ Φ V * spatW SU2Group (wilsonP χ β) V := by
    funext V
    rw [abs_of_nonneg (hΦ0 V)]
  rw [habs] at h
  have i1 : Integrable (fun V : Link3D M → SU2Group ↦
      Φ V * spatW SU2Group (wilsonP χ β) V) (sliceHaar3D SU2Group M) :=
    (hΦc.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun V : Link3D M → SU2Group ↦
      spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V)
      (sliceHaar3D SU2Group M) :=
    ((hS.mul hΦc).mul hW).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) =
      ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) +
        ∫ V, spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_)
    change χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V =
      Φ V * spatW SU2Group (wilsonP χ β) V +
        spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
    rw [charPlaq_sq_eq]
    ring
  have h' : |∫ V, spinChar 2 (walkVal g V) * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M)| ≤
      u ^ T.card * 3 *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
    refine h.trans (le_of_eq ?_)
    norm_num
  rw [hsplit]
  linarith [(abs_le.mp h').2]

/-- **The second moment on the window of the first rung of a walk that may repeat the links
off `T`**: at most `1 + 3 (0.2035) ^ card T` times the integral of `Φ`. -/
theorem su2_integral_walk_sq_le_window_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    ∫ V, χ (walkVal g V) ^ 2 * Φ V * spatW SU2Group (wilsonP χ β) V
        ∂(sliceHaar3D SU2Group M) ≤
      (1 + 3 * (2035 / 10000) ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  su2_integral_walk_sq_le_rep hM (by linarith) hT hnd hTg hΦc hΦ hΦ0
    fun κ h0 h4 ↦ level_two_four_le h0 (by linarith)

/-- **The same second moment in the form of roots 1998 and 2010**: the square of the real part
of the trace of the product of the matrices of the links of the walk. -/
theorem su2_integral_trace_sq_le_window_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)}
    (hT : MutuallyFree T) {g : List (Link3D M × Bool)}
    (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) {Φ : (Link3D M → SU2Group) → ℝ}
    (hΦc : Continuous Φ)
    (hΦ : ∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) (hΦ0 : ∀ V, 0 ≤ Φ V) :
    ∫ V, ((g.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re ^ 2 * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      (1 + 3 * (2035 / 10000) ^ T.card) *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  simp only [trace_slotRho_prod_re]
  exact su2_integral_walk_sq_le_window_rep hM hβ1 hβ2 hT hnd hTg hΦc hΦ hΦ0

/-- **The second moment on the window of a walk that may repeat the links off `T`, as a
factor.** -/
theorem su2_walk_sq_bound_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ} (hβ1 : 32956 / 100000 ≤ β)
    (hβ2 : β ≤ 32957 / 100000) {T : Finset (Link3D M)} (hT : MutuallyFree T)
    {g : List (Link3D M × Bool)} (hnd : ((g.map Prod.fst).filter (· ∈ T)).Nodup)
    (hTg : ∀ e ∈ T, e ∈ g.map Prod.fst) :
    ∀ Ψ : (Link3D M → SU2Group) → ℝ, Continuous Ψ → (∀ V, 0 ≤ Ψ V) →
      (∀ e ∈ T, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
        Ψ (Function.update V e x) = Ψ V) →
      ∫ V, χ (walkVal g V) ^ 2 * Ψ V * spatW SU2Group (wilsonP χ β) V
          ∂(sliceHaar3D SU2Group M) ≤
        (1 + 3 * (2035 / 10000) ^ T.card) *
          ∫ V, Ψ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) :=
  fun _ hc h0 hf ↦ su2_integral_walk_sq_le_window_rep hM hβ1 hβ2 hT hnd hTg hc hf h0

/-- **The second moment of a family of walks that may repeat the links off their sets.** For
SU(2) at Wilson's weight with `0.32956 ≤ β ≤ 0.32957` on a slice of even sides: let every walk
of a list have different links in its mutually free set `T` and hold every link of `T`, and let
no link of the set of a walk lie on a later walk of the list. Then for a continuous `Φ ≥ 0`
free of all the sets, the integral of the product of the squares of the traces of the walks
times `Φ` against the weight of the slice is at most the product of
`1 + 3 (0.2035) ^ card T` over the walks times the integral of `Φ`. -/
theorem su2_integral_family_sq_le_window_rep (hM : ∀ a, 2 ∣ M a) {β : ℝ}
    (hβ1 : 32956 / 100000 ≤ β) (hβ2 : β ≤ 32957 / 100000)
    (fam : List (List (Link3D M × Bool) × Finset (Link3D M)))
    (hgood : ∀ p ∈ fam, MutuallyFree p.2 ∧ ((p.1.map Prod.fst).filter (· ∈ p.2)).Nodup ∧
      ∀ e ∈ p.2, e ∈ p.1.map Prod.fst)
    (hdisj : fam.Pairwise fun p q ↦ ∀ e ∈ p.2, e ∉ q.1.map Prod.fst)
    {Φ : (Link3D M → SU2Group) → ℝ} (hΦc : Continuous Φ) (hΦ0 : ∀ V, 0 ≤ Φ V)
    (hΦ : ∀ p ∈ fam, ∀ e ∈ p.2, ∀ (V : Link3D M → SU2Group) (x : SU2Group),
      Φ (Function.update V e x) = Φ V) :
    ∫ V, (fam.map fun p ↦
          ((p.1.map fun x ↦ slotRho x.2 (V x.1)).prod).trace.re ^ 2).prod * Φ V *
        spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) ≤
      (fam.map fun p ↦ 1 + 3 * (2035 / 10000 : ℝ) ^ p.2.card).prod *
        ∫ V, Φ V * spatW SU2Group (wilsonP χ β) V ∂(sliceHaar3D SU2Group M) := by
  have h := integral_prod_sq_le SU2Group (wilsonP χ β)
    (fun (p : List (Link3D M × Bool) × Finset (Link3D M)) (V : Link3D M → SU2Group) ↦
      χ (walkVal p.1 V))
    (fun p ↦ p.2) (fun p ↦ 1 + 3 * (2035 / 10000 : ℝ) ^ p.2.card) fam
    (fun p _ ↦ by positivity)
    (fun p _ ↦ (continuous_charPlaq SU2Group su2FundRep).comp (continuous_walkVal p.1))
    (fun p hp ↦ su2_walk_sq_bound_rep hM hβ1 hβ2 (hgood p hp).1 (hgood p hp).2.1
      (hgood p hp).2.2)
    (hdisj.imp fun {p q} hpq e he V x ↦
      congrArg (charPlaq SU2Group su2FundRep) (walkVal_update_of_not_mem (hpq e he) V x))
    hΦc hΦ0 hΦ
  simp only [trace_slotRho_prod_re]
  exact h

end Bound

end

end Aperanton.WalksThatRepeatLinks4D
