/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OneBondOfSU2WithFurtherBondsSummedOverTheSetsOfLinksAgainstTheWeightOfTheSlice4D
import Aperanton.LayerWithTheSpinOneAtOneLinkByTheNumbersOfTheWalksThroughTheLink4D

/-!
# One bond with further bonds through a link, by the numbers of the walks with no backtracking

Namespace `Aperanton.BondsThroughALinkByTheNumbersOfWalks4D`.

The further bonds are the bonds through a link `e`: for a pair `k` of links, the bond from the
other site of `k.1` at the far end of `e` to the other site of `k.2` at the base of `e`, along
the walk `thru e k.1 k.2`. The weight `LX` of the continuations of a walk with such bonds is
bounded here by the series, with no ceiling, of the numbers of the walks with no backtracking
between the steps of the links of the pairs.

* `pS t N ρ σ`: the sum over `j ≤ N` of `t ^ j` times the number of the lists of `j` steps after
  the step `σ` that the step `ρ` may follow; `pS_zero`, `pS_succ`.
* `unroll`: a weight `Φ U c p` that is at most a sum over targets `r` of `wt r` times the mark
  that the target step may follow the last step, plus `t` times the sum over the links of `U` at
  `c` of the weight after the step, is at most the sum over `r` of `wt r · pS`.
* `uS`, `vS`, `wS`, `zS`: the steps into the far end of `e`, out of its base, into its base and
  out of its far end along a link; `tbs`, `tbe`, `tbw`: the first site, the last site and the walk
  of the bond through `e` of a pair of links.
* `GX t ν N e s0 s X`: for a walk with the first step `s0` and the last step `s` and a set `X`
  of pairs: `ν / 2 · pS s0 s` times the same for one pair of `X` as the first bond with the rest
  of `X`, plus half the sum over the pairs `k` of `X` of `pS (uS k.1) s · GX s0 (vS k.2)` and
  `pS (wS k.2) s · GX s0 (zS k.1)` with `k` taken out.
* `LX_le_GX`: THE STATEMENT. For ceilings with `mc D p ≤ ν` at the walks that meet every link
  but `e` once and hold a link off `e` and `D`, pairs of links off `T` and other than `e`, all
  different, and a walk that meets every link but `e` once, holds no link of `U` and no link of a
  pair of `X`: `LX ≤ GX`.
* `GX_empty`, `GX_singleton`, `GX_pair_le`: with no further bond `GX` is `ν / 2 · pS s0 s`; with
  one bond it is `gOne`; with two different bonds it is at most `gTwoS` at the two orders of the
  bonds.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.BondsThroughALinkByTheNumbersOfWalks4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.BondThroughTheGaugeMembersOfTheSlice4D
open Aperanton.SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D
open Aperanton.TwoBondsSummedOverTheSets4D
open Aperanton.SpinOneAtOneLinkOfTheLayer4D
open Aperanton.WeightsByTheNumbersOfWalks4D
open Aperanton.ClosedWalksOnTheTorus4D
open Aperanton.ClosedTrailsOnTheSlice4D (revWalk)
open Aperanton.RootedClosedTrailsAndTheExponentOfTheTrace4D (stepSrc_stepB stepDst_stepB)
open Aperanton.BondMoveDecimation4D (Plane4 spatW)
open Aperanton.SpinOneAtOneLinkByTheWalksThroughTheLink4D
open Aperanton.BondWithFurtherBondsOverTheSets4D

noncomputable section

local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. A weight by its next steps, as series over the numbers of the walks -/

section Unroll

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The series with no ceiling of the walks after the step `σ` that the step `ρ` may follow. -/
def pS (t : ℝ) (N : ℕ) (ρ σ : Step M) : ℝ := countSeries (fun j ↦ t ^ j) ρ σ N

theorem pS_nonneg {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (ρ σ : Step M) : 0 ≤ pS t N ρ σ :=
  countSeries_nonneg (fun j ↦ pow_nonneg ht j) ρ σ N

theorem pS_zero (t : ℝ) (ρ σ : Step M) : pS t 0 ρ σ = (followsW σ ρ : ℝ) := by
  have h := countSeries_zero (fun j ↦ t ^ j) ρ σ
  simp only [pow_zero, one_mul] at h
  exact h

theorem pS_succ (t : ℝ) (N : ℕ) (ρ σ : Step M) :
    pS t (N + 1) ρ σ = (followsW σ ρ : ℝ) +
      t * ∑ s' : Step M, (followsW σ s' : ℝ) * pS t N ρ s' := by
  have h := countSeries_succ (fun j ↦ t ^ j) ρ σ N
  have hs : ∀ s' : Step M, countSeries (fun j ↦ t ^ (j + 1)) ρ s' N =
      t * countSeries (fun j ↦ t ^ j) ρ s' N := by
    intro s'
    have e : (fun j : ℕ ↦ t ^ (j + 1)) = fun j ↦ t * t ^ j := funext fun j ↦ pow_succ' t j
    rw [e, countSeries_const_mul]
  simp only [pow_zero, one_mul, hs] at h
  unfold pS
  rw [h, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun s' _ ↦ by ring

/-- **A weight by its next steps.** -/
theorem unroll {t : ℝ} (ht : 0 ≤ t) {ι' : Type*} (R : Finset ι') (ρ : ι' → Step M)
    (wt : ι' → ℝ) (hwt : ∀ r ∈ R, 0 ≤ wt r)
    (Φ : Finset (Link3D M) → Site3D M → List (Step M) → ℝ)
    (Inv : Finset (Link3D M) → List (Step M) → Step M → Prop)
    (hstep : ∀ (U : Finset (Link3D M)) (c : Site3D M) (p : List (Step M)) (s : Step M),
      stepDst s = c → Inv U p s →
      Φ U c p ≤ ∑ r ∈ R, wt r * (followsW s (ρ r) : ℝ) +
        t * ∑ f ∈ atS U c, Φ (U.erase f) (oth c f) (p ++ [(f, stB c f)]))
    (hinv : ∀ (U : Finset (Link3D M)) (c : Site3D M) (p : List (Step M)) (s : Step M)
      (f : Link3D M), stepDst s = c → Inv U p s → f ∈ atS U c →
      Inv (U.erase f) (p ++ [(f, stB c f)]) (f, stB c f))
    (hsU : ∀ (U : Finset (Link3D M)) (p : List (Step M)) (s : Step M), Inv U p s → s.1 ∉ U) :
    ∀ (n : ℕ) (U : Finset (Link3D M)) (c : Site3D M) (p : List (Step M)) (s : Step M),
      U.card ≤ n → stepDst s = c → Inv U p s →
      Φ U c p ≤ ∑ r ∈ R, wt r * pS t n (ρ r) s := by
  intro n
  induction n with
  | zero =>
    intro U c p s hU hsc hI
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    have h := hstep U c p s hsc hI
    have hat : atS U c = ∅ := by
      rw [hU0]
      unfold atS
      exact Finset.filter_empty _
    rw [hat, Finset.sum_empty, mul_zero, add_zero] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_))
    rw [pS_zero]
  | succ n ih =>
    intro U c p s hU hsc hI
    have h := hstep U c p s hsc hI
    have hstepf : ∀ f ∈ atS U c, Φ (U.erase f) (oth c f) (p ++ [(f, stB c f)]) ≤
        ∑ r ∈ R, wt r * pS t n (ρ r) (f, stB c f) := by
      intro f hf
      have hfU : f ∈ U := mem_of_mem_atS hf
      refine ih (U.erase f) (oth c f) (p ++ [(f, stB c f)]) (f, stB c f) ?_
        (stepDst_stepB c f) (hinv U c p s f hsc hI hf)
      have h1 := Finset.card_erase_add_one hfU
      omega
    have hG : ∀ s' : Step M, 0 ≤ ∑ r ∈ R, wt r * pS t n (ρ r) s' := fun s' ↦
      Finset.sum_nonneg fun r hr ↦ mul_nonneg (hwt r hr) (pS_nonneg ht n _ _)
    have hsum : ∑ f ∈ atS U c, Φ (U.erase f) (oth c f) (p ++ [(f, stB c f)]) ≤
        ∑ s' : Step M, (followsW s s' : ℝ) * ∑ r ∈ R, wt r * pS t n (ρ r) s' :=
      (Finset.sum_le_sum hstepf).trans
        (sum_atS_le_sum_follows hsc (hsU U p s hI)
          (fun s' ↦ ∑ r ∈ R, wt r * pS t n (ρ r) s') hG)
    have hrec : ∑ r ∈ R, wt r * pS t (n + 1) (ρ r) s =
        ∑ r ∈ R, wt r * (followsW s (ρ r) : ℝ) +
          t * ∑ s' : Step M, (followsW s s' : ℝ) * ∑ r ∈ R, wt r * pS t n (ρ r) s' := by
      have e1 : ∀ r ∈ R, wt r * pS t (n + 1) (ρ r) s = wt r * (followsW s (ρ r) : ℝ) +
          t * ∑ s' : Step M, (followsW s s' : ℝ) * (wt r * pS t n (ρ r) s') := by
        intro r _
        rw [pS_succ, mul_add]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      congr 2
      exact Finset.sum_congr rfl fun s' _ ↦ by rw [Finset.mul_sum]
    rw [hrec]
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum ht))

/-- The sum over one target, and two targets for every member of a set. -/
theorem sum_targets {κ' : Type*} (X : Finset κ') (g : Unit ⊕ (κ' ⊕ κ') → ℝ) :
    ∑ r ∈ ({()} : Finset Unit).disjSum (X.disjSum X), g r =
      g (Sum.inl ()) +
        (∑ k ∈ X, g (Sum.inr (Sum.inl k)) + ∑ k ∈ X, g (Sum.inr (Sum.inr k))) := by
  rw [Finset.sum_disjSum, Finset.sum_singleton, Finset.sum_disjSum]

omit [∀ a, NeZero (M a)] in
/-- The mark of a step from a site, with the site on the left. -/
theorem ind_le_followsW' {s s' : Step M} {c : Site3D M} (hsc : stepDst s = c)
    (hne : s.1 ≠ s'.1) : (if c = stepSrc s' then (1 : ℝ) else 0) ≤ (followsW s s' : ℝ) := by
  have h := ind_le_followsW (s := s) (s' := s') hsc hne
  by_cases hc : c = stepSrc s'
  · rw [ite_eq_left hc]
    rw [ite_eq_left hc.symm] at h
    exact h
  · rw [ite_eq_right hc]
    exact Nat.cast_nonneg _

end Unroll


/-! ## Section 2. The bonds through a link -/

section ThruBonds

variable {M : Fin 3 → ℕ}

/-- The step into the far end of `e` along the link `i`. -/
def uS (e i : Link3D M) : Step M := (i, !stB (far e) i)

/-- The step out of the base of `e` along the link `j`. -/
def vS (e j : Link3D M) : Step M := (j, stB e.1 j)

/-- The step into the base of `e` along the link `j`. -/
def wS (e j : Link3D M) : Step M := (j, !stB e.1 j)

/-- The step out of the far end of `e` along the link `i`. -/
def zS (e i : Link3D M) : Step M := (i, stB (far e) i)

/-- The first site of the bond through `e` of a pair of links. -/
def tbs (e : Link3D M) (k : Link3D M × Link3D M) : Site3D M := oth (far e) k.1

/-- The last site of the bond through `e` of a pair of links. -/
def tbe (e : Link3D M) (k : Link3D M × Link3D M) : Site3D M := oth e.1 k.2

/-- The walk of the bond through `e` of a pair of links. -/
def tbw (e : Link3D M) (k : Link3D M × Link3D M) : List (Step M) := thru e k.1 k.2

theorem thru_eq (e i j : Link3D M) : thru e i j = [uS e i, (e, true), vS e j] := rfl

theorem revWalk_thru (e i j : Link3D M) :
    revWalk (thru e i j) = [wS e j, (e, false), zS e i] := by
  unfold revWalk thru wS zS
  simp [revStep]

theorem stepSrc_uS (e i : Link3D M) : stepSrc (uS e i) = oth (far e) i :=
  stepSrc_not_stepB (far e) i

theorem stepDst_vS (e j : Link3D M) : stepDst (vS e j) = oth e.1 j := stepDst_stepB e.1 j

theorem stepSrc_wS (e j : Link3D M) : stepSrc (wS e j) = oth e.1 j :=
  stepSrc_not_stepB e.1 j

theorem stepDst_zS (e i : Link3D M) : stepDst (zS e i) = oth (far e) i :=
  stepDst_stepB (far e) i

theorem mem_map_fst_thru {e i j x : Link3D M} :
    x ∈ (thru e i j).map Prod.fst ↔ x = i ∨ x = e ∨ x = j := by
  rw [map_fst_thru]
  simp only [List.mem_cons, List.not_mem_nil, or_false]

theorem mem_xlinks_tbw {e x : Link3D M} {X : Finset (Link3D M × Link3D M)}
    (h : x ∈ xlinks (tbw e) X) : ∃ k ∈ X, x = k.1 ∨ x = e ∨ x = k.2 := by
  unfold xlinks at h
  obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.mp h
  exact ⟨k, hk, mem_map_fst_thru.mp (List.mem_toFinset.mp hx)⟩

theorem onceOff_mono {X X' : Finset (Link3D M)} {p : List (Step M)} (h : OnceOff X p)
    (hsub : X ⊆ X') : OnceOff X' p :=
  fun x hx ↦ h x fun hxX ↦ hx (hsub hxX)

/-- The pairs of links of the bonds through `e`: off the set `T`, other than `e`, and all
different. -/
structure ThruConfig (e : Link3D M) (T : Finset (Link3D M))
    (Θ : Finset (Link3D M × Link3D M)) : Prop where
  eT : e ∉ T
  legsT : ∀ k ∈ Θ, k.1 ∉ T ∧ k.2 ∉ T
  legsE : ∀ k ∈ Θ, k.1 ≠ e ∧ k.2 ≠ e ∧ k.1 ≠ k.2
  distinct : ∀ k ∈ Θ, ∀ k' ∈ Θ, k ≠ k' → k.1 ≠ k'.1 ∧ k.1 ≠ k'.2 ∧ k.2 ≠ k'.1 ∧ k.2 ≠ k'.2

/-- The standing conditions of a walk among the bonds through `e`: it holds the links of its
last step and of the first step `s0`, no link of `U`, every link but `e` at most once, and no
link of a pair of `X`; the links of its last step and of `s0` differ. -/
structure WalkInv (e : Link3D M) (X : Finset (Link3D M × Link3D M)) (s0 : Step M)
    (U : Finset (Link3D M)) (p : List (Step M)) (s : Step M) : Prop where
  last : s.1 ∈ p.map Prod.fst
  first : s0.1 ∈ p.map Prod.fst
  off : ∀ x ∈ p.map Prod.fst, x ∉ U
  once : OnceOff {e} p
  legs : ∀ k ∈ X, k.1 ∉ p.map Prod.fst ∧ k.2 ∉ p.map Prod.fst
  ne : s.1 ≠ s0.1

theorem onceOff_thru_pair {e : Link3D M} {T : Finset (Link3D M)}
    {Θ : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e T Θ) {k : Link3D M × Link3D M}
    (hk : k ∈ Θ) : OnceOff {e} (thru e k.1 k.2) := by
  obtain ⟨h1, h2, h3⟩ := hcfg.legsE k hk
  exact onceOff_thru {e} h1 h3 (Ne.symm h2)

/-- The links of a pair are off the walk of another pair. -/
theorem legs_notMem_thru {e : Link3D M} {T : Finset (Link3D M)}
    {Θ : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e T Θ) {k k' : Link3D M × Link3D M}
    (hk : k ∈ Θ) (hk' : k' ∈ Θ) (hne : k' ≠ k) :
    k'.1 ∉ (thru e k.1 k.2).map Prod.fst ∧ k'.2 ∉ (thru e k.1 k.2).map Prod.fst := by
  obtain ⟨d1, d2, d3, d4⟩ := hcfg.distinct k' hk' k hk hne
  obtain ⟨e1, e2, -⟩ := hcfg.legsE k' hk'
  exact ⟨notMem_map_fst_thru d1 e1 d2, notMem_map_fst_thru d3 e2 d4⟩

/-- The walk of a pair as the first walk. -/
theorem walkInv_start {e : Link3D M} {T : Finset (Link3D M)}
    {Θ : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e T Θ) {k : Link3D M × Link3D M}
    (hk : k ∈ Θ) {X : Finset (Link3D M × Link3D M)} (hX : X ⊆ Θ) (hkX : k ∉ X)
    {U : Finset (Link3D M)} (hU : U ⊆ T) :
    WalkInv e X (uS e k.1) U (thru e k.1 k.2) (vS e k.2) := by
  obtain ⟨h1, h2, h3⟩ := hcfg.legsE k hk
  obtain ⟨t1, t2⟩ := hcfg.legsT k hk
  refine ⟨mem_map_fst_thru.mpr (Or.inr (Or.inr rfl)), mem_map_fst_thru.mpr (Or.inl rfl), ?_,
    onceOff_thru_pair hcfg hk, ?_, fun h ↦ h3 h.symm⟩
  · intro x hx hxU
    rcases mem_map_fst_thru.mp hx with hx | hx | hx
    · exact t1 (hx ▸ hU hxU)
    · exact hcfg.eT (hx ▸ hU hxU)
    · exact t2 (hx ▸ hU hxU)
  · intro k' hk'
    exact legs_notMem_thru hcfg hk (hX hk') fun h ↦ hkX (h ▸ hk')

/-- One more step along a link of `U`. -/
theorem walkInv_step {e : Link3D M} {T : Finset (Link3D M)}
    {Θ : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e T Θ)
    {X : Finset (Link3D M × Link3D M)} (hX : X ⊆ Θ) {s0 s : Step M} {U : Finset (Link3D M)}
    (hU : U ⊆ T) {p : List (Step M)} (hI : WalkInv e X s0 U p s) {c : Site3D M}
    {f : Link3D M} (hf : f ∈ U) :
    WalkInv e X s0 (U.erase f) (p ++ [(f, stB c f)]) (f, stB c f) := by
  have hfp : f ∉ p.map Prod.fst := fun h ↦ hI.off f h hf
  refine ⟨?_, ?_, ?_, onceOff_snoc hI.once hfp, ?_, ?_⟩
  · rw [List.map_append, List.mem_append]
    exact Or.inr (by simp)
  · rw [List.map_append, List.mem_append]
    exact Or.inl hI.first
  · intro x hx
    rcases mem_map_fst_snoc hx with hx | hx
    · exact fun h ↦ hI.off x hx (Finset.mem_of_mem_erase h)
    · rw [hx]
      exact Finset.notMem_erase f U
  · intro k hk
    obtain ⟨l1, l2⟩ := hI.legs k hk
    obtain ⟨t1, t2⟩ := hcfg.legsT k (hX hk)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_map_fst_snoc h with h | h
      · exact l1 h
      · exact t1 (h ▸ hU hf)
    · rcases mem_map_fst_snoc h with h | h
      · exact l2 h
      · exact t2 (h ▸ hU hf)
  · intro h
    have h' : f = s0.1 := h
    exact hfp (h' ▸ hI.first)

/-- The walk goes on along the bond of a pair, from its first site. -/
theorem walkInv_forward {e : Link3D M} {T : Finset (Link3D M)}
    {Θ : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e T Θ)
    {X : Finset (Link3D M × Link3D M)} (hX : X ⊆ Θ) {s0 s : Step M} {U : Finset (Link3D M)}
    (hU : U ⊆ T) {p : List (Step M)} (hI : WalkInv e X s0 U p s) {k : Link3D M × Link3D M}
    (hk : k ∈ X) :
    WalkInv e (X.erase k) s0 U (p ++ thru e k.1 k.2) (vS e k.2) := by
  obtain ⟨l1, l2⟩ := hI.legs k hk
  obtain ⟨t1, t2⟩ := hcfg.legsT k (hX hk)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.mem_append]
    exact Or.inr (mem_map_fst_thru.mpr (Or.inr (Or.inr rfl)))
  · rw [List.map_append, List.mem_append]
    exact Or.inl hI.first
  · intro x hx hxU
    rcases mem_map_fst_append hx with hx | hx
    · exact hI.off x hx hxU
    · rcases mem_map_fst_thru.mp hx with hx | hx | hx
      · exact t1 (hx ▸ hU hxU)
      · exact hcfg.eT (hx ▸ hU hxU)
      · exact t2 (hx ▸ hU hxU)
  · refine onceOff_append hI.once (onceOff_thru_pair hcfg (hX hk)) fun x hx hxe ↦ ?_
    exact notMem_map_fst_thru (fun h ↦ l1 (h ▸ hx))
      (fun h ↦ hxe (Finset.mem_singleton.mpr h)) (fun h ↦ l2 (h ▸ hx))
  · intro k' hk'
    obtain ⟨hne, hk'X⟩ := Finset.mem_erase.mp hk'
    obtain ⟨m1, m2⟩ := hI.legs k' hk'X
    obtain ⟨n1, n2⟩ := legs_notMem_thru hcfg (hX hk) (hX hk'X) hne
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_map_fst_append h with h | h
      · exact m1 h
      · exact n1 h
    · rcases mem_map_fst_append h with h | h
      · exact m2 h
      · exact n2 h
  · intro h
    have h' : k.2 = s0.1 := h
    exact l2 (h' ▸ hI.first)

/-- The walk goes on along the bond of a pair, from its last site. -/
theorem walkInv_backward {e : Link3D M} {T : Finset (Link3D M)}
    {Θ : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e T Θ)
    {X : Finset (Link3D M × Link3D M)} (hX : X ⊆ Θ) {s0 s : Step M} {U : Finset (Link3D M)}
    (hU : U ⊆ T) {p : List (Step M)} (hI : WalkInv e X s0 U p s) {k : Link3D M × Link3D M}
    (hk : k ∈ X) :
    WalkInv e (X.erase k) s0 U (p ++ revWalk (thru e k.1 k.2)) (zS e k.1) := by
  obtain ⟨l1, l2⟩ := hI.legs k hk
  obtain ⟨t1, t2⟩ := hcfg.legsT k (hX hk)
  have hmem : ∀ x : Link3D M, x ∈ (revWalk (thru e k.1 k.2)).map Prod.fst →
      x = k.1 ∨ x = e ∨ x = k.2 :=
    fun x hx ↦ mem_map_fst_thru.mp ((mem_map_fst_revWalk _ x).mp hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.mem_append]
    exact Or.inr ((mem_map_fst_revWalk _ _).mpr (mem_map_fst_thru.mpr (Or.inl rfl)))
  · rw [List.map_append, List.mem_append]
    exact Or.inl hI.first
  · intro x hx hxU
    rcases mem_map_fst_append hx with hx | hx
    · exact hI.off x hx hxU
    · rcases hmem x hx with hx | hx | hx
      · exact t1 (hx ▸ hU hxU)
      · exact hcfg.eT (hx ▸ hU hxU)
      · exact t2 (hx ▸ hU hxU)
  · refine onceOff_append hI.once (onceOff_revWalk (onceOff_thru_pair hcfg (hX hk)))
      fun x hx hxe hxr ↦ ?_
    rcases hmem x hxr with h | h | h
    · exact l1 (h ▸ hx)
    · exact hxe (Finset.mem_singleton.mpr h)
    · exact l2 (h ▸ hx)
  · intro k' hk'
    obtain ⟨hne, hk'X⟩ := Finset.mem_erase.mp hk'
    obtain ⟨m1, m2⟩ := hI.legs k' hk'X
    obtain ⟨n1, n2⟩ := legs_notMem_thru hcfg (hX hk) (hX hk'X) hne
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_map_fst_append h with h | h
      · exact m1 h
      · exact n1 ((mem_map_fst_revWalk _ _).mp h)
    · rcases mem_map_fst_append h with h | h
      · exact m2 h
      · exact n2 ((mem_map_fst_revWalk _ _).mp h)
  · intro h
    have h' : k.1 = s0.1 := h
    exact l1 (h' ▸ hI.first)

end ThruBonds


/-! ## Section 3. The weight with the bonds through a link, by the series -/

section Count

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The bound of the weight `LX` with the bonds through `e` of the pairs of `X`, for a walk
with the first step `s0` and the last step `s`. -/
def GX (t ν : ℝ) (N : ℕ) (e : Link3D M) (s0 s : Step M)
    (X : Finset (Link3D M × Link3D M)) : ℝ :=
  ν / 2 * pS t N s0 s *
      (if h : X.Nonempty then
        GX t ν N e (uS e h.choose.1) (vS e h.choose.2) (X.erase h.choose)
      else 1) +
    1 / 2 * ∑ k ∈ X.attach,
      (pS t N (uS e k.1.1) s * GX t ν N e s0 (vS e k.1.2) (X.erase k.1) +
        pS t N (wS e k.1.2) s * GX t ν N e s0 (zS e k.1.1) (X.erase k.1))
termination_by X.card
decreasing_by
  all_goals
    first
      | exact Finset.card_erase_lt_of_mem h.choose_spec
      | exact Finset.card_erase_lt_of_mem k.2

theorem GX_eq (t ν : ℝ) (N : ℕ) (e : Link3D M) (s0 s : Step M)
    (X : Finset (Link3D M × Link3D M)) :
    GX t ν N e s0 s X =
      ν / 2 * pS t N s0 s *
          (if h : X.Nonempty then
            GX t ν N e (uS e h.choose.1) (vS e h.choose.2) (X.erase h.choose)
          else 1) +
        1 / 2 * ∑ k ∈ X,
          (pS t N (uS e k.1) s * GX t ν N e s0 (vS e k.2) (X.erase k) +
            pS t N (wS e k.2) s * GX t ν N e s0 (zS e k.1) (X.erase k)) := by
  rw [GX, Finset.sum_attach X
    (fun k ↦ pS t N (uS e k.1) s * GX t ν N e s0 (vS e k.2) (X.erase k) +
      pS t N (wS e k.2) s * GX t ν N e s0 (zS e k.1) (X.erase k))]

theorem GX_nonneg {t : ℝ} (ht : 0 ≤ t) {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ) (e : Link3D M) :
    ∀ n : ℕ, ∀ X : Finset (Link3D M × Link3D M), X.card = n → ∀ s0 s : Step M,
      0 ≤ GX t ν N e s0 s X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hn s0 s
    rw [GX_eq]
    refine add_nonneg (mul_nonneg (mul_nonneg (div_nonneg hν (by norm_num))
      (pS_nonneg ht N _ _)) ?_) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_))
    · by_cases h : X.Nonempty
      · rw [dite_eq_left h]
        have hc : (X.erase h.choose).card < n := by
          rw [← hn]
          exact Finset.card_erase_lt_of_mem h.choose_spec
        exact ih _ hc _ rfl _ _
      · rw [dite_eq_right h]
        exact zero_le_one
    · have hc : (X.erase k).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hk
      exact add_nonneg (mul_nonneg (pS_nonneg ht N _ _) (ih _ hc _ rfl _ _))
        (mul_nonneg (pS_nonneg ht N _ _) (ih _ hc _ rfl _ _))

/-- **The weight with the bonds through a link, by the series.** -/
theorem LX_le_GX {t : ℝ} (ht : 0 ≤ t) {ν : ℝ} (hν : 0 ≤ ν)
    (mc : Finset (Link3D M) → List (Step M) → ℝ) (hmc0 : ∀ D p, 0 ≤ mc D p)
    (e : Link3D M)
    (hmcν : ∀ (D : Finset (Link3D M)) (p : List (Step M)), OnceOff (insert e D) p →
      (∃ x ∈ p.map Prod.fst, x ∉ insert e D) → mc D p ≤ ν)
    {T : Finset (Link3D M)} {Θ : Finset (Link3D M × Link3D M)} (hcfg : ThruConfig e T Θ)
    (N : ℕ) (hN : T.card ≤ N) :
    ∀ n : ℕ, ∀ X : Finset (Link3D M × Link3D M), X ⊆ Θ → X.card = n →
      ∀ U : Finset (Link3D M), U ⊆ T → ∀ (c : Site3D M) (p : List (Step M)) (s0 s : Step M),
      stepDst s = c → s0.1 ≠ e → WalkInv e X s0 U p s →
      LX t mc (tbs e) (tbe e) (tbw e) (stepSrc s0) X U c p ≤ GX t ν N e s0 s X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hXΘ hcard U hUT c p s0 s hsc hs0e hI
    -- the weight of the bonds of `X` with one of them as the first bond
    obtain ⟨GPv, hGPv⟩ : ∃ g : ℝ, g = (if h : X.Nonempty then
        GX t ν N e (uS e h.choose.1) (vS e h.choose.2) (X.erase h.choose) else 1) := ⟨_, rfl⟩
    have hGP0 : 0 ≤ GPv := by
      rw [hGPv]
      by_cases h : X.Nonempty
      · rw [dite_eq_left h]
        exact GX_nonneg ht hν N e _ _ rfl _ _
      · rw [dite_eq_right h]
        exact zero_le_one
    have hGX0 : ∀ (X' : Finset (Link3D M × Link3D M)) (a b : Step M),
        0 ≤ GX t ν N e a b X' := fun X' a b ↦ GX_nonneg ht hν N e _ X' rfl a b
    have hLX0 : ∀ (X' : Finset (Link3D M × Link3D M)) (U' : Finset (Link3D M))
        (a' c' : Site3D M) (p' : List (Step M)),
        0 ≤ LX t mc (tbs e) (tbe e) (tbw e) a' X' U' c' p' := fun X' U' a' c' p' ↦
      LX_nonneg ht hmc0 (tbs e) (tbe e) (tbw e) _ X' U' rfl a' c' p'
    -- the step of the weight at every walk with the standing conditions
    have hstep : ∀ (U' : Finset (Link3D M)) (c' : Site3D M) (p' : List (Step M))
        (s' : Step M), stepDst s' = c' → (WalkInv e X s0 U' p' s' ∧ U' ⊆ T) →
        LX t mc (tbs e) (tbe e) (tbw e) (stepSrc s0) X U' c' p' ≤
          ∑ r ∈ ({()} : Finset Unit).disjSum (X.disjSum X),
              (Sum.elim (fun _ : Unit ↦ ν / 2 * GPv)
                (Sum.elim (fun k : Link3D M × Link3D M ↦
                    1 / 2 * GX t ν N e s0 (vS e k.2) (X.erase k))
                  (fun k : Link3D M × Link3D M ↦
                    1 / 2 * GX t ν N e s0 (zS e k.1) (X.erase k))) r) *
                (followsW s' ((Sum.elim (fun _ : Unit ↦ s0)
                  (Sum.elim (fun k : Link3D M × Link3D M ↦ uS e k.1)
                    (fun k : Link3D M × Link3D M ↦ wS e k.2))) r) : ℝ) +
            t * ∑ f ∈ atS U' c', LX t mc (tbs e) (tbe e) (tbw e) (stepSrc s0) X (U'.erase f)
              (oth c' f) (p' ++ [(f, stB c' f)]) := by
      intro U' c' p' s' hsc' hInv
      obtain ⟨hI', hU'T⟩ := hInv
      rw [sum_targets, LX_eq]
      change _ ≤ ν / 2 * GPv * (followsW s' s0 : ℝ) +
          (∑ k ∈ X, 1 / 2 * GX t ν N e s0 (vS e k.2) (X.erase k) *
              (followsW s' (uS e k.1) : ℝ) +
            ∑ k ∈ X, 1 / 2 * GX t ν N e s0 (zS e k.1) (X.erase k) *
              (followsW s' (wS e k.2) : ℝ)) + _
      -- (A) the closing term
      have hA : (if c' = stepSrc s0 then (1 : ℝ) else 0) *
          (mc (xlinks (tbw e) X) p' / 2 *
            (if h : X.Nonempty then
              LX t mc (tbs e) (tbe e) (tbw e) (tbs e h.choose) (X.erase h.choose) U'
                (tbe e h.choose) (tbw e h.choose)
            else 1)) ≤ ν / 2 * GPv * (followsW s' s0 : ℝ) := by
        have hind := ind_le_followsW' (s := s') (s' := s0) hsc' hI'.ne
        have hind0 : (0 : ℝ) ≤ if c' = stepSrc s0 then (1 : ℝ) else 0 := ite_one_zero_nonneg _
        have hmc : mc (xlinks (tbw e) X) p' ≤ ν := by
          refine hmcν _ p' (onceOff_mono hI'.once ?_) ⟨s0.1, hI'.first, ?_⟩
          · intro x hx
            rw [Finset.mem_singleton] at hx
            rw [hx]
            exact Finset.mem_insert_self e _
          · intro hmem
            rcases Finset.mem_insert.mp hmem with h | h
            · exact hs0e h
            · obtain ⟨k, hk, hx⟩ := mem_xlinks_tbw h
              rcases hx with hx | hx | hx
              · exact (hI'.legs k hk).1 (hx ▸ hI'.first)
              · exact hs0e hx
              · exact (hI'.legs k hk).2 (hx ▸ hI'.first)
        have hCL : (if h : X.Nonempty then
              LX t mc (tbs e) (tbe e) (tbw e) (tbs e h.choose) (X.erase h.choose) U'
                (tbe e h.choose) (tbw e h.choose)
            else 1) ≤ GPv ∧ 0 ≤ (if h : X.Nonempty then
              LX t mc (tbs e) (tbe e) (tbw e) (tbs e h.choose) (X.erase h.choose) U'
                (tbe e h.choose) (tbw e h.choose)
            else 1) := by
          rw [hGPv]
          by_cases h : X.Nonempty
          · rw [dite_eq_left h, dite_eq_left h]
            have hk : h.choose ∈ X := h.choose_spec
            have hc : (X.erase h.choose).card < n := by
              rw [← hcard]
              exact Finset.card_erase_lt_of_mem hk
            have hih := ih _ hc (X.erase h.choose) ((Finset.erase_subset _ X).trans hXΘ) rfl
              U' hU'T (tbe e h.choose) (thru e h.choose.1 h.choose.2) (uS e h.choose.1)
              (vS e h.choose.2) (stepDst_vS e h.choose.2) (hcfg.legsE _ (hXΘ hk)).1
              (walkInv_start hcfg (hXΘ hk) ((Finset.erase_subset _ X).trans hXΘ)
                (Finset.notMem_erase _ X) hU'T)
            rw [stepSrc_uS] at hih
            exact ⟨hih, hLX0 _ _ _ _ _⟩
          · rw [dite_eq_right h, dite_eq_right h]
            exact ⟨le_rfl, zero_le_one⟩
        have h1 : mc (xlinks (tbw e) X) p' / 2 *
            (if h : X.Nonempty then
              LX t mc (tbs e) (tbe e) (tbw e) (tbs e h.choose) (X.erase h.choose) U'
                (tbe e h.choose) (tbw e h.choose)
            else 1) ≤ ν / 2 * GPv :=
          mul_le_mul (by linarith) hCL.1 hCL.2 (div_nonneg hν (by norm_num))
        have h2 : (0 : ℝ) ≤ mc (xlinks (tbw e) X) p' / 2 *
            (if h : X.Nonempty then
              LX t mc (tbs e) (tbe e) (tbw e) (tbs e h.choose) (X.erase h.choose) U'
                (tbe e h.choose) (tbw e h.choose)
            else 1) := mul_nonneg (div_nonneg (hmc0 _ _) (by norm_num)) hCL.2
        calc (if c' = stepSrc s0 then (1 : ℝ) else 0) * _
            ≤ (followsW s' s0 : ℝ) * (ν / 2 * GPv) :=
              mul_le_mul hind h1 h2 (Nat.cast_nonneg _)
          _ = ν / 2 * GPv * (followsW s' s0 : ℝ) := by ring
      -- (B) the bonds at the last site
      have hB : ∑ k ∈ X.filter (fun k ↦ tbs e k = c' ∨ tbe e k = c'),
          LX t mc (tbs e) (tbe e) (tbw e) (stepSrc s0) (X.erase k) U'
            (xoth (tbs e) (tbe e) c' k) (p' ++ xwalk (tbs e) (tbw e) c' k) ≤
          ∑ k ∈ X, (GX t ν N e s0 (vS e k.2) (X.erase k) * (followsW s' (uS e k.1) : ℝ) +
            GX t ν N e s0 (zS e k.1) (X.erase k) * (followsW s' (wS e k.2) : ℝ)) := by
        have hterm : ∀ k ∈ X.filter (fun k ↦ tbs e k = c' ∨ tbe e k = c'),
            LX t mc (tbs e) (tbe e) (tbw e) (stepSrc s0) (X.erase k) U'
              (xoth (tbs e) (tbe e) c' k) (p' ++ xwalk (tbs e) (tbw e) c' k) ≤
            GX t ν N e s0 (vS e k.2) (X.erase k) * (followsW s' (uS e k.1) : ℝ) +
              GX t ν N e s0 (zS e k.1) (X.erase k) * (followsW s' (wS e k.2) : ℝ) := by
          intro k hk
          obtain ⟨hkX, hkc⟩ := Finset.mem_filter.mp hk
          have hc : (X.erase k).card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hkX
          obtain ⟨l1, l2⟩ := hI'.legs k hkX
          by_cases hb : tbs e k = c'
          · have hx : xoth (tbs e) (tbe e) c' k = tbe e k := by
              unfold xoth
              rw [ite_eq_left hb]
            have hw : xwalk (tbs e) (tbw e) c' k = thru e k.1 k.2 := by
              unfold xwalk
              rw [ite_eq_left hb]
              rfl
            rw [hx, hw]
            have hih := ih _ hc (X.erase k) ((Finset.erase_subset _ X).trans hXΘ) rfl U' hU'T
              (tbe e k) (p' ++ thru e k.1 k.2) s0 (vS e k.2) (stepDst_vS e k.2) hs0e
              (walkInv_forward hcfg hXΘ hU'T hI' hkX)
            have hfol : followsW s' (uS e k.1) = 1 := by
              rw [followsW_eq_one_iff]
              refine ⟨hsc'.trans (hb.symm.trans (stepSrc_uS e k.1).symm), fun h' ↦ l1 ?_⟩
              have h3 : k.1 = s'.1 := congrArg Prod.fst h'
              rw [h3]
              exact hI'.last
            rw [hfol, Nat.cast_one, mul_one]
            exact hih.trans (le_add_of_nonneg_right
              (mul_nonneg (hGX0 _ _ _) (Nat.cast_nonneg _)))
          · have he : tbe e k = c' := hkc.resolve_left hb
            have hx : xoth (tbs e) (tbe e) c' k = tbs e k := by
              unfold xoth
              rw [ite_eq_right hb]
            have hw : xwalk (tbs e) (tbw e) c' k = revWalk (thru e k.1 k.2) := by
              unfold xwalk
              rw [ite_eq_right hb]
              rfl
            rw [hx, hw]
            have hih := ih _ hc (X.erase k) ((Finset.erase_subset _ X).trans hXΘ) rfl U' hU'T
              (tbs e k) (p' ++ revWalk (thru e k.1 k.2)) s0 (zS e k.1) (stepDst_zS e k.1) hs0e
              (walkInv_backward hcfg hXΘ hU'T hI' hkX)
            have hfol : followsW s' (wS e k.2) = 1 := by
              rw [followsW_eq_one_iff]
              refine ⟨hsc'.trans (he.symm.trans (stepSrc_wS e k.2).symm), fun h' ↦ l2 ?_⟩
              have h3 : k.2 = s'.1 := congrArg Prod.fst h'
              rw [h3]
              exact hI'.last
            rw [hfol, Nat.cast_one, mul_one]
            exact hih.trans (le_add_of_nonneg_left
              (mul_nonneg (hGX0 _ _ _) (Nat.cast_nonneg _)))
        exact (Finset.sum_le_sum hterm).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ X) fun k _ _ ↦
            add_nonneg (mul_nonneg (hGX0 _ _ _) (Nat.cast_nonneg _))
              (mul_nonneg (hGX0 _ _ _) (Nat.cast_nonneg _)))
      have hB' : 1 / 2 * ∑ k ∈ X.filter (fun k ↦ tbs e k = c' ∨ tbe e k = c'),
          LX t mc (tbs e) (tbe e) (tbw e) (stepSrc s0) (X.erase k) U'
            (xoth (tbs e) (tbe e) c' k) (p' ++ xwalk (tbs e) (tbw e) c' k) ≤
          ∑ k ∈ X, 1 / 2 * GX t ν N e s0 (vS e k.2) (X.erase k) *
              (followsW s' (uS e k.1) : ℝ) +
            ∑ k ∈ X, 1 / 2 * GX t ν N e s0 (zS e k.1) (X.erase k) *
              (followsW s' (wS e k.2) : ℝ) := by
        have e2 : ∑ k ∈ X, 1 / 2 * GX t ν N e s0 (vS e k.2) (X.erase k) *
              (followsW s' (uS e k.1) : ℝ) +
            ∑ k ∈ X, 1 / 2 * GX t ν N e s0 (zS e k.1) (X.erase k) *
              (followsW s' (wS e k.2) : ℝ) =
            1 / 2 * ∑ k ∈ X, (GX t ν N e s0 (vS e k.2) (X.erase k) *
                (followsW s' (uS e k.1) : ℝ) +
              GX t ν N e s0 (zS e k.1) (X.erase k) * (followsW s' (wS e k.2) : ℝ)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left hB (by norm_num)
      linarith
    have hinv : ∀ (U' : Finset (Link3D M)) (c' : Site3D M) (p' : List (Step M))
        (s' : Step M) (f : Link3D M), stepDst s' = c' → (WalkInv e X s0 U' p' s' ∧ U' ⊆ T) →
        f ∈ atS U' c' →
        (WalkInv e X s0 (U'.erase f) (p' ++ [(f, stB c' f)]) (f, stB c' f) ∧
          U'.erase f ⊆ T) :=
      fun U' c' p' s' f _ hInv hf ↦
        ⟨walkInv_step hcfg hXΘ hInv.2 hInv.1 (mem_of_mem_atS hf),
          (Finset.erase_subset f U').trans hInv.2⟩
    have hsU : ∀ (U' : Finset (Link3D M)) (p' : List (Step M)) (s' : Step M),
        (WalkInv e X s0 U' p' s' ∧ U' ⊆ T) → s'.1 ∉ U' :=
      fun U' p' s' hInv ↦ hInv.1.off _ hInv.1.last
    have hwt : ∀ r ∈ ({()} : Finset Unit).disjSum (X.disjSum X),
        0 ≤ (Sum.elim (fun _ : Unit ↦ ν / 2 * GPv)
          (Sum.elim (fun k : Link3D M × Link3D M ↦
              1 / 2 * GX t ν N e s0 (vS e k.2) (X.erase k))
            (fun k : Link3D M × Link3D M ↦
              1 / 2 * GX t ν N e s0 (zS e k.1) (X.erase k)))) r := by
      intro r _
      rcases r with u | k | k
      · exact mul_nonneg (div_nonneg hν (by norm_num)) hGP0
      · exact mul_nonneg (by norm_num) (hGX0 _ _ _)
      · exact mul_nonneg (by norm_num) (hGX0 _ _ _)
    have key := unroll ht (({()} : Finset Unit).disjSum (X.disjSum X))
      (Sum.elim (fun _ : Unit ↦ s0)
        (Sum.elim (fun k : Link3D M × Link3D M ↦ uS e k.1)
          (fun k : Link3D M × Link3D M ↦ wS e k.2)))
      (Sum.elim (fun _ : Unit ↦ ν / 2 * GPv)
        (Sum.elim (fun k : Link3D M × Link3D M ↦ 1 / 2 * GX t ν N e s0 (vS e k.2) (X.erase k))
          (fun k : Link3D M × Link3D M ↦ 1 / 2 * GX t ν N e s0 (zS e k.1) (X.erase k))))
      hwt
      (fun U' c' p' ↦ LX t mc (tbs e) (tbe e) (tbw e) (stepSrc s0) X U' c' p')
      (fun U' p' s' ↦ WalkInv e X s0 U' p' s' ∧ U' ⊆ T) hstep hinv hsU N U c p s
      ((Finset.card_le_card hUT).trans hN) hsc ⟨hI, hUT⟩
    rw [sum_targets] at key
    have e3 : GX t ν N e s0 s X = ν / 2 * GPv * pS t N s0 s +
        (∑ k ∈ X, 1 / 2 * GX t ν N e s0 (vS e k.2) (X.erase k) * pS t N (uS e k.1) s +
          ∑ k ∈ X, 1 / 2 * GX t ν N e s0 (zS e k.1) (X.erase k) * pS t N (wS e k.2) s) := by
      rw [GX_eq, ← hGPv, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e3]
    exact key

end Count


/-! ## Section 4. The bound with no further bond, with one and with two -/

section Small

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

theorem GX_empty (t ν : ℝ) (N : ℕ) (e : Link3D M) (s0 s : Step M) :
    GX t ν N e s0 s ∅ = ν / 2 * pS t N s0 s := by
  rw [GX_eq, dite_eq_right Finset.not_nonempty_empty, Finset.sum_empty, mul_zero, add_zero,
    mul_one]

/-- The bound with one further bond `k`, for a walk with the first step `s0` and the last
step `s`. -/
def gOne (t ν : ℝ) (N : ℕ) (e : Link3D M) (s0 s : Step M) (k : Link3D M × Link3D M) : ℝ :=
  ν / 2 * pS t N s0 s * (ν / 2 * pS t N (uS e k.1) (vS e k.2)) +
    1 / 2 * (pS t N (uS e k.1) s * (ν / 2 * pS t N s0 (vS e k.2)) +
      pS t N (wS e k.2) s * (ν / 2 * pS t N s0 (zS e k.1)))

theorem GX_singleton (t ν : ℝ) (N : ℕ) (e : Link3D M) (s0 s : Step M)
    (k : Link3D M × Link3D M) : GX t ν N e s0 s {k} = gOne t ν N e s0 s k := by
  have hne : ({k} : Finset (Link3D M × Link3D M)).Nonempty := Finset.singleton_nonempty k
  have hc : hne.choose = k := Finset.mem_singleton.mp hne.choose_spec
  rw [GX_eq, dite_eq_left hne, hc, Finset.sum_singleton, Finset.erase_singleton]
  unfold gOne
  rw [GX_empty, GX_empty, GX_empty]

theorem gOne_nonneg {t : ℝ} (ht : 0 ≤ t) {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ) (e : Link3D M)
    (s0 s : Step M) (k : Link3D M × Link3D M) : 0 ≤ gOne t ν N e s0 s k := by
  rw [← GX_singleton]
  exact GX_nonneg ht hν N e _ _ rfl _ _

/-- The part of the bound with two further bonds in which `k` is met before `k'`. -/
def gTwoS (t ν : ℝ) (N : ℕ) (e : Link3D M) (s0 s : Step M)
    (k k' : Link3D M × Link3D M) : ℝ :=
  ν / 2 * pS t N s0 s * gOne t ν N e (uS e k.1) (vS e k.2) k' +
    1 / 2 * (pS t N (uS e k.1) s * gOne t ν N e s0 (vS e k.2) k' +
      pS t N (wS e k.2) s * gOne t ν N e s0 (zS e k.1) k')

theorem gTwoS_nonneg {t : ℝ} (ht : 0 ≤ t) {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ) (e : Link3D M)
    (s0 s : Step M) (k k' : Link3D M × Link3D M) : 0 ≤ gTwoS t ν N e s0 s k k' := by
  unfold gTwoS
  have hg : ∀ (a b : Step M) (x : Link3D M × Link3D M), 0 ≤ gOne t ν N e a b x :=
    fun a b x ↦ gOne_nonneg ht hν N e a b x
  have hP : ∀ a b : Step M, 0 ≤ pS t N a b := fun a b ↦ pS_nonneg ht N a b
  exact add_nonneg (mul_nonneg (mul_nonneg (div_nonneg hν (by norm_num)) (hP _ _)) (hg _ _ _))
    (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (hP _ _) (hg _ _ _)) (mul_nonneg (hP _ _) (hg _ _ _))))

/-- **The bound with two further bonds.** -/
theorem GX_pair_le {t : ℝ} (ht : 0 ≤ t) {ν : ℝ} (hν : 0 ≤ ν) (N : ℕ) (e : Link3D M)
    (s0 s : Step M) {k k' : Link3D M × Link3D M} (hkk : k ≠ k') :
    GX t ν N e s0 s {k, k'} ≤ gTwoS t ν N e s0 s k k' + gTwoS t ν N e s0 s k' k := by
  have hne : ({k, k'} : Finset (Link3D M × Link3D M)).Nonempty :=
    ⟨k, Finset.mem_insert_self k _⟩
  have e1 : ({k, k'} : Finset (Link3D M × Link3D M)).erase k = {k'} :=
    Finset.erase_insert fun h ↦ hkk (Finset.mem_singleton.mp h)
  have e2 : ({k, k'} : Finset (Link3D M × Link3D M)).erase k' = {k} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert fun h ↦ hkk (Finset.mem_singleton.mp h).symm
  have hg0 : ∀ (a b : Step M) (x : Link3D M × Link3D M), 0 ≤ gOne t ν N e a b x :=
    fun a b x ↦ gOne_nonneg ht hν N e a b x
  have hc0 : 0 ≤ ν / 2 * pS t N s0 s :=
    mul_nonneg (div_nonneg hν (by norm_num)) (pS_nonneg ht N _ _)
  -- the weight of the two bonds with one of them as the first bond
  have hGP : GX t ν N e (uS e hne.choose.1) (vS e hne.choose.2)
      (({k, k'} : Finset (Link3D M × Link3D M)).erase hne.choose) ≤
      gOne t ν N e (uS e k.1) (vS e k.2) k' + gOne t ν N e (uS e k'.1) (vS e k'.2) k := by
    rcases Finset.mem_insert.mp hne.choose_spec with hc | hc
    · rw [hc, e1, GX_singleton]
      exact le_add_of_nonneg_right (hg0 _ _ _)
    · have hc' : hne.choose = k' := Finset.mem_singleton.mp hc
      rw [hc', e2, GX_singleton]
      exact le_add_of_nonneg_left (hg0 _ _ _)
  have hA : ν / 2 * pS t N s0 s * GX t ν N e (uS e hne.choose.1) (vS e hne.choose.2)
      (({k, k'} : Finset (Link3D M × Link3D M)).erase hne.choose) ≤
      ν / 2 * pS t N s0 s * gOne t ν N e (uS e k.1) (vS e k.2) k' +
        ν / 2 * pS t N s0 s * gOne t ν N e (uS e k'.1) (vS e k'.2) k := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hGP hc0
  rw [GX_eq, dite_eq_left hne, Finset.sum_pair hkk, e1, e2]
  simp only [GX_singleton]
  unfold gTwoS
  linarith

end Small

end

end Aperanton.BondsThroughALinkByTheNumbersOfWalks4D
