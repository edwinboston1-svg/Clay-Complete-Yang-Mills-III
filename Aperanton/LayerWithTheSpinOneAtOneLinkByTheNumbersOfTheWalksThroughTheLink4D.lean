/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.WeightsOfTheClosedWalksOfOneAndOfTwoBondsByTheNumbersOfTheWalksWithNoBacktracking4D

/-!
# The layer with the spin one at one link, by the numbers of the walks through the link

Namespace `Aperanton.SpinOneAtOneLinkByTheWalksThroughTheLink4D`.

The statement of the module of the layer with the spin one at one link holds a sum over four
links of the weights `L2`. Here that sum is bounded by five series over the numbers of the walks
with no backtracking that pass the link `e`.

* `countSeries2 a ρ σ n`: the sum over `j ≤ n` of `a j` times the number of the lists of `j + 2`
  steps after the step `σ` that the step `ρ` may follow.
* `linkSeries a c₁ c₂ N x y`: the series of the walks that leave the site `c₂` along the link
  `y` and reach the site `c₁` along the link `x`; `sum_two_ends_le`: its sum over the links `x`
  at the first site of `ρ` and `y` at the last site of `σ` is at most `countSeries2 a ρ σ n`.
* `L2_thru_le`: the weight of two bonds through the link `e` along four different links, by
  three products of two series.
* `sum_L2_le`: the sum over the four links is at most
  `S₁ · S₁ + S₂ · S₃ + S₄ · S₅`, with `S₁`, `S₂`, `S₃` the series of the closed walks that pass
  `e` (ceilings over two, ceilings over four, no ceiling), and `S₄`, `S₅` the series of the walks
  from an end of `e` back to it.
* `wmean_oneLayer_le_counts`: THE STATEMENT. The layer with the spin one at `e`, against the
  weight of the slice, is at most `4 / 9 · t ^ 4 · (S₁ · S₁ + S₂ · S₃ + S₄ · S₅) · E` times the
  total of the weight.
-/

set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SpinOneAtOneLinkByTheWalksThroughTheLink4D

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

noncomputable section

local notation "stB" => SpinOneHalfPartOfTheTraceOfOneStepOnTheSlice4D.stepB

/-! ## Section 1. Sums of four factors -/

section Sums

theorem sum_sum_series {ι κ : Type*} (s : Finset ι) (r : Finset κ) (n : ℕ) (a : ℕ → ℝ)
    (C : ι → κ → ℕ → ℝ) :
    ∑ f ∈ s, ∑ f' ∈ r, ∑ j ∈ Finset.range (n + 1), a j * C f f' j =
      ∑ j ∈ Finset.range (n + 1), a j * ∑ f ∈ s, ∑ f' ∈ r, C f f' j := by
  have h1 : ∀ f ∈ s, ∑ f' ∈ r, ∑ j ∈ Finset.range (n + 1), a j * C f f' j =
      ∑ j ∈ Finset.range (n + 1), ∑ f' ∈ r, a j * C f f' j := fun f _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]

theorem sum_four_13_24 {ι κ : Type*} (s : Finset ι) (r : Finset κ) (u v : ι → κ → ℝ) :
    ∑ f ∈ s, ∑ g ∈ s, ∑ g' ∈ r, ∑ f' ∈ r, u f f' * v g g' =
      (∑ f ∈ s, ∑ f' ∈ r, u f f') * ∑ g ∈ s, ∑ g' ∈ r, v g g' := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g' _ ↦ ?_
  rw [Finset.sum_mul]

theorem sum_four_23_14 {ι κ : Type*} (s : Finset ι) (r : Finset κ) (u v : ι → κ → ℝ) :
    ∑ f ∈ s, ∑ g ∈ s, ∑ g' ∈ r, ∑ f' ∈ r, u g f' * v f g' =
      (∑ g ∈ s, ∑ f' ∈ r, u g f') * ∑ f ∈ s, ∑ g' ∈ r, v f g' := by
  rw [Finset.sum_comm]
  exact sum_four_13_24 s r u v

theorem sum_four_34_12 {ι κ : Type*} (s : Finset ι) (r : Finset κ) (u : κ → κ → ℝ)
    (v : ι → ι → ℝ) :
    ∑ f ∈ s, ∑ g ∈ s, ∑ g' ∈ r, ∑ f' ∈ r, u g' f' * v f g =
      (∑ g' ∈ r, ∑ f' ∈ r, u g' f') * ∑ f ∈ s, ∑ g ∈ s, v f g := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g' _ ↦ ?_
  rw [Finset.sum_mul]

/-- The sum over four links taken out of a set one after the other is at most the sum over four
links of the set. -/
theorem sum_four_le_indep {M : Fin 3 → ℕ} (T : Finset (Link3D M)) (c a : Site3D M)
    (H : Link3D M → Link3D M → Link3D M → Link3D M → ℝ) (hH : ∀ f g g' f', 0 ≤ H f g g' f') :
    ∑ f ∈ atS T c, ∑ g ∈ atS (T.erase f) c, ∑ g' ∈ atS ((T.erase f).erase g) a,
        ∑ f' ∈ atS (((T.erase f).erase g).erase g') a, H f g g' f' ≤
      ∑ f ∈ atS T c, ∑ g ∈ atS T c, ∑ g' ∈ atS T a, ∑ f' ∈ atS T a, H f g g' f' := by
  refine Finset.sum_le_sum fun f _ ↦ ?_
  calc ∑ g ∈ atS (T.erase f) c, ∑ g' ∈ atS ((T.erase f).erase g) a,
          ∑ f' ∈ atS (((T.erase f).erase g).erase g') a, H f g g' f'
      ≤ ∑ g ∈ atS (T.erase f) c, ∑ g' ∈ atS T a, ∑ f' ∈ atS T a, H f g g' f' := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        calc ∑ g' ∈ atS ((T.erase f).erase g) a,
                ∑ f' ∈ atS (((T.erase f).erase g).erase g') a, H f g g' f'
            ≤ ∑ g' ∈ atS ((T.erase f).erase g) a, ∑ f' ∈ atS T a, H f g g' f' :=
              Finset.sum_le_sum fun g' _ ↦
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun x hx ↦ mem_atS_of_erase (mem_atS_of_erase (mem_atS_of_erase hx)))
                  fun f' _ _ ↦ hH f g g' f'
          _ ≤ ∑ g' ∈ atS T a, ∑ f' ∈ atS T a, H f g g' f' :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun x hx ↦ mem_atS_of_erase (mem_atS_of_erase hx))
                fun g' _ _ ↦ Finset.sum_nonneg fun f' _ ↦ hH f g g' f'
    _ ≤ ∑ g ∈ atS T c, ∑ g' ∈ atS T a, ∑ f' ∈ atS T a, H f g g' f' :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ mem_atS_of_erase hx)
          fun g _ _ ↦ Finset.sum_nonneg fun g' _ ↦ Finset.sum_nonneg fun f' _ ↦
            hH f g g' f'

end Sums

/-! ## Section 2. The walks between a link at one site and a link at another -/

section TwoEnds

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- The sum over `j ≤ n` of `a j` times the number of the lists of `j + 2` steps after the
step `σ` that the step `ρ` may follow. -/
def countSeries2 (a : ℕ → ℝ) (ρ σ : Step M) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), a j * (nbCount ρ σ (j + 2) : ℝ)

theorem countSeries2_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (ρ σ : Step M) (n : ℕ) :
    0 ≤ countSeries2 a ρ σ n :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (Nat.cast_nonneg _)

/-- The series of the walks that leave the site `c₂` along the link `y` and reach the site
`c₁` along the link `x`. -/
def linkSeries (a : ℕ → ℝ) (c₁ c₂ : Site3D M) (N : ℕ) (x y : Link3D M) : ℝ :=
  countSeries a (x, !stB c₁ x) (y, stB c₂ y) N

theorem linkSeries_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (c₁ c₂ : Site3D M) (N : ℕ)
    (x y : Link3D M) : 0 ≤ linkSeries a c₁ c₂ N x y :=
  countSeries_nonneg ha _ _ N

/-- The walks of `j` steps between a link at the last site of `σ` and a link at the first site
of `ρ` are among the walks of `j + 2` steps after `σ` that `ρ` may follow. -/
theorem sum_nbCount_le (σ ρ : Step M) (S₁ S₂ : Finset (Link3D M)) (hρ : ρ.1 ∉ S₁)
    (hσ : σ.1 ∉ S₂) (j : ℕ) :
    ∑ x ∈ atS S₁ (stepSrc ρ), ∑ y ∈ atS S₂ (stepDst σ),
        (nbCount ((x, !stB (stepSrc ρ) x) : Step M) (y, stB (stepDst σ) y) j : ℝ) ≤
      (nbCount ρ σ (j + 2) : ℝ) := by
  have h1 : ∀ x ∈ atS S₁ (stepSrc ρ), ∑ y ∈ atS S₂ (stepDst σ),
      (nbCount ((x, !stB (stepSrc ρ) x) : Step M) (y, stB (stepDst σ) y) j : ℝ) ≤
        ∑ s₁ : Step M, (followsW σ s₁ : ℝ) *
          (nbCount ((x, !stB (stepSrc ρ) x) : Step M) s₁ j : ℝ) := fun x _ ↦
    sum_atS_le_sum_follows rfl hσ
      (fun s₁ ↦ (nbCount ((x, !stB (stepSrc ρ) x) : Step M) s₁ j : ℝ)) fun _ ↦
        Nat.cast_nonneg _
  have h2 : ∀ s₁ : Step M, ∑ x ∈ atS S₁ (stepSrc ρ),
      (nbCount ((x, !stB (stepSrc ρ) x) : Step M) s₁ j : ℝ) ≤
        ∑ z : Step M, (followsW z ρ : ℝ) * (nbCount z s₁ j : ℝ) := fun s₁ ↦
    sum_atS_le_sum_follows_in rfl hρ (fun z ↦ (nbCount z s₁ j : ℝ)) fun _ ↦
      Nat.cast_nonneg _
  have e2 : nbCount ρ σ (j + 2) = ∑ s₁ : Step M, followsW σ s₁ *
      ∑ z : Step M, followsW z ρ * nbCount z s₁ j := by
    change nbCount ρ σ (j + 1 + 1) = _
    rw [nbCount_succ]
    exact Finset.sum_congr rfl fun s₁ _ ↦ by rw [nbCount_succ_last]
  have h3 : (nbCount ρ σ (j + 2) : ℝ) = ∑ s₁ : Step M, (followsW σ s₁ : ℝ) *
      ∑ z : Step M, (followsW z ρ : ℝ) * (nbCount z s₁ j : ℝ) := by
    rw [e2]
    simp only [Nat.cast_sum, Nat.cast_mul]
  rw [h3]
  calc ∑ x ∈ atS S₁ (stepSrc ρ), ∑ y ∈ atS S₂ (stepDst σ),
        (nbCount ((x, !stB (stepSrc ρ) x) : Step M) (y, stB (stepDst σ) y) j : ℝ)
      ≤ ∑ x ∈ atS S₁ (stepSrc ρ), ∑ s₁ : Step M, (followsW σ s₁ : ℝ) *
          (nbCount ((x, !stB (stepSrc ρ) x) : Step M) s₁ j : ℝ) := Finset.sum_le_sum h1
    _ = ∑ s₁ : Step M, (followsW σ s₁ : ℝ) * ∑ x ∈ atS S₁ (stepSrc ρ),
          (nbCount ((x, !stB (stepSrc ρ) x) : Step M) s₁ j : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ s₁ : Step M, (followsW σ s₁ : ℝ) *
          ∑ z : Step M, (followsW z ρ : ℝ) * (nbCount z s₁ j : ℝ) :=
        Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_left (h2 s₁) (Nat.cast_nonneg _)

/-- **The two ends.** -/
theorem sum_two_ends_le (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (σ ρ : Step M)
    (S₁ S₂ : Finset (Link3D M)) (hρ : ρ.1 ∉ S₁) (hσ : σ.1 ∉ S₂) (n : ℕ) :
    ∑ x ∈ atS S₁ (stepSrc ρ), ∑ y ∈ atS S₂ (stepDst σ),
        linkSeries a (stepSrc ρ) (stepDst σ) n x y ≤ countSeries2 a ρ σ n := by
  unfold linkSeries countSeries countSeries2
  rw [sum_sum_series (atS S₁ (stepSrc ρ)) (atS S₂ (stepDst σ)) n a
    (fun x y j ↦ (nbCount ((x, !stB (stepSrc ρ) x) : Step M) (y, stB (stepDst σ) y) j : ℝ))]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (sum_nbCount_le σ ρ S₁ S₂ hρ hσ j) (ha j)

end TwoEnds

/-! ## Section 3. The walks of three steps through the link -/

section Thru

variable {M : Fin 3 → ℕ}

theorem nodup_three {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, b, c].Nodup := by
  simp [hab, hac, hbc]

theorem notMem_map_fst_thru {e g g' x : Link3D M} (h1 : x ≠ g) (h2 : x ≠ e) (h3 : x ≠ g') :
    x ∉ (thru e g g').map Prod.fst := by
  intro h
  have h' : x ∈ [g, e, g'] := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  rcases h' with h' | h' | h'
  · exact h1 h'
  · exact h2 h'
  · exact h3 h'

theorem two_le_offLen_thru {X : Finset (Link3D M)} (e f f' : Link3D M) (hf : f ∉ X)
    (hf' : f' ∉ X) : 2 ≤ offLen X (thru e f f') := by
  have h : thru e f f' = [(f, !stB (far e) f)] ++ ([(e, true)] ++ [(f', stB e.1 f')]) := rfl
  rw [h, offLen_append, offLen_append,
    offLen_single (X := X) (s := (f, !stB (far e) f)) hf,
    offLen_single (X := X) (s := (f', stB e.1 f')) hf']
  omega

theorem onceOff_thru (X : Finset (Link3D M)) {e f f' : Link3D M} (hfe : f ≠ e)
    (hff' : f ≠ f') (hef' : e ≠ f') : OnceOff X (thru e f f') :=
  onceOff_of_nodup (show ((thru e f f').map Prod.fst).Nodup from nodup_three hfe hff' hef')

end Thru

/-! ## Section 4. The weight of two bonds through the link along four links -/

section FourLinks

variable {M : Fin 3 → ℕ} [∀ a, NeZero (M a)]

/-- **Two bonds through the link along four different links.** -/
theorem L2_thru_le {t : ℝ} (ht : 0 ≤ t) (ν : ℕ → ℝ) (hν0 : ∀ k, 0 ≤ ν k)
    (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k) (m : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p)
    (m1 : Finset (Link3D M) → List (Step M) → ℝ) (e : Link3D M)
    (hmν : ∀ p, OnceOff {e} p → m p ≤ ν (offLen {e} p))
    (hm1ν : ∀ D p, OnceOff D p → m1 D p ≤ ν (offLen D p))
    (T : Finset (Link3D M)) (heT : e ∉ T) {f g g' f' : Link3D M} (hf : f ∈ T)
    (hg : g ∈ T.erase f) (hg' : g' ∈ (T.erase f).erase g)
    (hf' : f' ∈ ((T.erase f).erase g).erase g') :
    L2 t m (m1 ((thru e g g').map Prod.fst).toFinset) (oth (far e) g) (oth e.1 g')
        (thru e g g') (oth (far e) f) ((((T.erase f).erase g).erase g').erase f')
        (oth e.1 f') (thru e f f') ≤
      linkSeries (coef t ν 2 2) (far e) e.1 T.card f f' *
          linkSeries (coef t ν 2 2) (far e) e.1 T.card g g' +
        linkSeries (coef t ν 4 4) (far e) e.1 T.card g f' *
          linkSeries (fun j ↦ t ^ j) (far e) e.1 T.card f g' +
        linkSeries (coef t ν 4 4) e.1 e.1 T.card g' f' *
          linkSeries (fun j ↦ t ^ j) (far e) (far e) T.card f g := by
  -- the four links and the link `e` are different
  have hfe : f ≠ e := fun h ↦ heT (h ▸ hf)
  have hgT : g ∈ T := Finset.mem_of_mem_erase hg
  have hge : g ≠ e := fun h ↦ heT (h ▸ hgT)
  have hgf : g ≠ f := Finset.ne_of_mem_erase hg
  have hg'1 : g' ∈ T.erase f := Finset.mem_of_mem_erase hg'
  have hg'T : g' ∈ T := Finset.mem_of_mem_erase hg'1
  have hg'e : g' ≠ e := fun h ↦ heT (h ▸ hg'T)
  have hg'g : g' ≠ g := Finset.ne_of_mem_erase hg'
  have hg'f : g' ≠ f := Finset.ne_of_mem_erase hg'1
  have hf'1 : f' ∈ (T.erase f).erase g := Finset.mem_of_mem_erase hf'
  have hf'2 : f' ∈ T.erase f := Finset.mem_of_mem_erase hf'1
  have hf'T : f' ∈ T := Finset.mem_of_mem_erase hf'2
  have hf'e : f' ≠ e := fun h ↦ heT (h ▸ hf'T)
  have hf'g' : f' ≠ g' := Finset.ne_of_mem_erase hf'
  have hf'g : f' ≠ g := Finset.ne_of_mem_erase hf'1
  have hf'f : f' ≠ f := Finset.ne_of_mem_erase hf'2
  -- the set that is left
  have hsub : (((T.erase f).erase g).erase g').erase f' ⊆ T := fun x hx ↦
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hx)))
  have hfU : f ∉ (((T.erase f).erase g).erase g').erase f' := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase h)))).1 rfl
  have hgU : g ∉ (((T.erase f).erase g).erase g').erase f' := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1 rfl
  have hg'U : g' ∉ (((T.erase f).erase g).erase g').erase f' := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hf'U : f' ∉ (((T.erase f).erase g).erase g').erase f' := fun h ↦
    (Finset.mem_erase.mp h).1 rfl
  have heU : e ∉ (((T.erase f).erase g).erase g').erase f' := fun h ↦ heT (hsub h)
  have hpU : ∀ x ∈ (thru e f f').map Prod.fst,
      x ∉ (((T.erase f).erase g).erase g').erase f' := by
    intro x hx
    have hx' : x ∈ [f, e, f'] := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact hfU
    · exact heU
    · exact hf'U
  have hp₂U : ∀ x ∈ (thru e g g').map Prod.fst,
      x ∉ (((T.erase f).erase g).erase g').erase f' := by
    intro x hx
    have hx' : x ∈ [g, e, g'] := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact hgU
    · exact heU
    · exact hg'U
  -- the walks of three steps
  have hfX : f ∉ ({e} : Finset (Link3D M)) := fun h ↦ hfe (Finset.mem_singleton.mp h)
  have hf'X : f' ∉ ({e} : Finset (Link3D M)) := fun h ↦ hf'e (Finset.mem_singleton.mp h)
  have hgX : g ∉ ({e} : Finset (Link3D M)) := fun h ↦ hge (Finset.mem_singleton.mp h)
  have hg'X : g' ∉ ({e} : Finset (Link3D M)) := fun h ↦ hg'e (Finset.mem_singleton.mp h)
  have honP : ∀ X : Finset (Link3D M), OnceOff X (thru e f f') := fun X ↦
    onceOff_thru X hfe hf'f.symm hf'e.symm
  have honQ : OnceOff ({e} : Finset (Link3D M)) (thru e g g') :=
    onceOff_thru {e} hge hg'g.symm hg'e.symm
  have hkP : 2 ≤ offLen ({e} : Finset (Link3D M)) (thru e f f') :=
    two_le_offLen_thru e f f' hfX hf'X
  have hkQ : 2 ≤ offLen ({e} : Finset (Link3D M)) (thru e g g') :=
    two_le_offLen_thru e g g' hgX hg'X
  have hfD : f ∉ ((thru e g g').map Prod.fst).toFinset := fun h ↦
    notMem_map_fst_thru hgf.symm hfe hg'f.symm (List.mem_toFinset.mp h)
  have hf'D : f' ∉ ((thru e g g').map Prod.fst).toFinset := fun h ↦
    notMem_map_fst_thru hf'g hf'e hf'g' (List.mem_toFinset.mp h)
  have hkD : 2 ≤ offLen ((thru e g g').map Prod.fst).toFinset (thru e f f') :=
    two_le_offLen_thru e f f' hfD hf'D
  have hd : ∀ x ∈ (thru e f f').map Prod.fst, x ∉ ({e} : Finset (Link3D M)) →
      x ∉ (thru e g g').map Prod.fst := by
    intro x hx hxe
    have hx' : x ∈ [f, e, f'] := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact notMem_map_fst_thru hgf.symm hfe hg'f.symm
    · exact absurd (Finset.mem_singleton_self x) hxe
    · exact notMem_map_fst_thru hf'g hf'e hf'g'
  have honf : OnceOff ({e} : Finset (Link3D M)) (thru e f f' ++ thru e g g') :=
    onceOff_append (honP {e}) honQ hd
  have honb : OnceOff ({e} : Finset (Link3D M)) (thru e f f' ++ revWalk (thru e g g')) :=
    onceOff_append (honP {e}) (onceOff_revWalk honQ) fun x hx hxe h ↦
      hd x hx hxe ((mem_map_fst_revWalk (thru e g g') x).mp h)
  have hk₃ : 4 ≤ offLen ({e} : Finset (Link3D M)) (thru e f f') +
      offLen ({e} : Finset (Link3D M)) (thru e g g') := by omega
  have hrev : revStep ((g, !stB (far e) g) : Step M) = (g, stB (far e) g) := by
    change ((g, !!stB (far e) g) : Step M) = (g, stB (far e) g)
    rw [Bool.not_not]
  have h := L2_le_countSeries ht ν hν0 hνa ({e} : Finset (Link3D M))
    ((thru e g g').map Prod.fst).toFinset m (m1 ((thru e g g').map Prod.fst).toFinset) hm0
    hmν (hm1ν _) ((f, !stB (far e) f) : Step M) ((g, !stB (far e) g) : Step M)
    ((g', stB e.1 g') : Step M) (thru e g g') T.card 2 hg'g hg'f hgf honQ hkQ _ _ _ rfl rfl
    rfl T.card le_rfl ((((T.erase f).erase g).erase g').erase f') (oth e.1 f') (thru e f f')
    ((f', stB e.1 f') : Step M) 2 4 (Finset.card_le_card hsub) hfU hgU hg'U
    (stepDst_stepB e.1 f') hf'U hf'f hf'g hf'g' hpU hp₂U
    (fun x hx hxe ↦ heU ((Finset.mem_singleton.mp hxe) ▸ hx))
    (fun x hx hxD ↦ hp₂U x (List.mem_toFinset.mp hxD) hx) (honP _) hkD honf honb hk₃
  rw [stepSrc_not_stepB (far e) g, stepDst_stepB e.1 g', stepSrc_not_stepB (far e) f,
    hrev] at h
  exact h

/-- **The sum over the four links.** -/
theorem sum_L2_le {t : ℝ} (ht : 0 ≤ t) (ν : ℕ → ℝ) (hν0 : ∀ k, 0 ≤ ν k)
    (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k) (m : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p)
    (m1 : Finset (Link3D M) → List (Step M) → ℝ) (e : Link3D M)
    (hmν : ∀ p, OnceOff {e} p → m p ≤ ν (offLen {e} p))
    (hm1ν : ∀ D p, OnceOff D p → m1 D p ≤ ν (offLen D p))
    (T : Finset (Link3D M)) (heT : e ∉ T) :
    ∑ f ∈ atS T (far e), ∑ g ∈ atS (T.erase f) (far e),
        ∑ g' ∈ atS ((T.erase f).erase g) e.1,
          ∑ f' ∈ atS (((T.erase f).erase g).erase g') e.1,
            L2 t m (m1 ((thru e g g').map Prod.fst).toFinset) (oth (far e) g) (oth e.1 g')
              (thru e g g') (oth (far e) f) ((((T.erase f).erase g).erase g').erase f')
              (oth e.1 f') (thru e f f') ≤
      countSeries2 (coef t ν 2 2) (e, true) (e, true) T.card *
          countSeries2 (coef t ν 2 2) (e, true) (e, true) T.card +
        countSeries2 (coef t ν 4 4) (e, true) (e, true) T.card *
          countSeries2 (fun j ↦ t ^ j) (e, true) (e, true) T.card +
        countSeries2 (coef t ν 4 4) (e, false) (e, true) T.card *
          countSeries2 (fun j ↦ t ^ j) (e, true) (e, false) T.card := by
  have ha2 : ∀ j, 0 ≤ coef t ν 2 2 j := coef_nonneg ht hν0 2 (by norm_num) 2
  have ha4 : ∀ j, 0 ≤ coef t ν 4 4 j := coef_nonneg ht hν0 4 (by norm_num) 4
  have hap : ∀ j : ℕ, 0 ≤ t ^ j := fun j ↦ pow_nonneg ht j
  -- every term, then the four links of the set
  have hterm : ∀ f ∈ atS T (far e), ∀ g ∈ atS (T.erase f) (far e),
      ∀ g' ∈ atS ((T.erase f).erase g) e.1,
        ∀ f' ∈ atS (((T.erase f).erase g).erase g') e.1,
          L2 t m (m1 ((thru e g g').map Prod.fst).toFinset) (oth (far e) g) (oth e.1 g')
              (thru e g g') (oth (far e) f) ((((T.erase f).erase g).erase g').erase f')
              (oth e.1 f') (thru e f f') ≤
            linkSeries (coef t ν 2 2) (far e) e.1 T.card f f' *
                linkSeries (coef t ν 2 2) (far e) e.1 T.card g g' +
              linkSeries (coef t ν 4 4) (far e) e.1 T.card g f' *
                linkSeries (fun j ↦ t ^ j) (far e) e.1 T.card f g' +
              linkSeries (coef t ν 4 4) e.1 e.1 T.card g' f' *
                linkSeries (fun j ↦ t ^ j) (far e) (far e) T.card f g :=
    fun f hf g hg g' hg' f' hf' ↦
      L2_thru_le ht ν hν0 hνa m hm0 m1 e hmν hm1ν T heT (mem_of_mem_atS hf)
        (mem_of_mem_atS hg) (mem_of_mem_atS hg') (mem_of_mem_atS hf')
  have hH : ∀ f g g' f' : Link3D M,
      0 ≤ linkSeries (coef t ν 2 2) (far e) e.1 T.card f f' *
            linkSeries (coef t ν 2 2) (far e) e.1 T.card g g' +
          linkSeries (coef t ν 4 4) (far e) e.1 T.card g f' *
            linkSeries (fun j ↦ t ^ j) (far e) e.1 T.card f g' +
          linkSeries (coef t ν 4 4) e.1 e.1 T.card g' f' *
            linkSeries (fun j ↦ t ^ j) (far e) (far e) T.card f g := fun f g g' f' ↦
    add_nonneg (add_nonneg
      (mul_nonneg (linkSeries_nonneg ha2 _ _ _ _ _) (linkSeries_nonneg ha2 _ _ _ _ _))
      (mul_nonneg (linkSeries_nonneg ha4 _ _ _ _ _) (linkSeries_nonneg hap _ _ _ _ _)))
      (mul_nonneg (linkSeries_nonneg ha4 _ _ _ _ _) (linkSeries_nonneg hap _ _ _ _ _))
  have h2 := sum_four_le_indep T (far e) e.1
    (fun f g g' f' ↦ linkSeries (coef t ν 2 2) (far e) e.1 T.card f f' *
        linkSeries (coef t ν 2 2) (far e) e.1 T.card g g' +
      linkSeries (coef t ν 4 4) (far e) e.1 T.card g f' *
        linkSeries (fun j ↦ t ^ j) (far e) e.1 T.card f g' +
      linkSeries (coef t ν 4 4) e.1 e.1 T.card g' f' *
        linkSeries (fun j ↦ t ^ j) (far e) (far e) T.card f g) hH
  -- the three sums of products
  have h3 : ∑ f ∈ atS T (far e), ∑ g ∈ atS T (far e), ∑ g' ∈ atS T e.1, ∑ f' ∈ atS T e.1,
      (linkSeries (coef t ν 2 2) (far e) e.1 T.card f f' *
          linkSeries (coef t ν 2 2) (far e) e.1 T.card g g' +
        linkSeries (coef t ν 4 4) (far e) e.1 T.card g f' *
          linkSeries (fun j ↦ t ^ j) (far e) e.1 T.card f g' +
        linkSeries (coef t ν 4 4) e.1 e.1 T.card g' f' *
          linkSeries (fun j ↦ t ^ j) (far e) (far e) T.card f g) =
      (∑ f ∈ atS T (far e), ∑ f' ∈ atS T e.1,
          linkSeries (coef t ν 2 2) (far e) e.1 T.card f f') *
          (∑ g ∈ atS T (far e), ∑ g' ∈ atS T e.1,
            linkSeries (coef t ν 2 2) (far e) e.1 T.card g g') +
        (∑ g ∈ atS T (far e), ∑ f' ∈ atS T e.1,
            linkSeries (coef t ν 4 4) (far e) e.1 T.card g f') *
          (∑ f ∈ atS T (far e), ∑ g' ∈ atS T e.1,
            linkSeries (fun j ↦ t ^ j) (far e) e.1 T.card f g') +
        (∑ g' ∈ atS T e.1, ∑ f' ∈ atS T e.1,
            linkSeries (coef t ν 4 4) e.1 e.1 T.card g' f') *
          (∑ f ∈ atS T (far e), ∑ g ∈ atS T (far e),
            linkSeries (fun j ↦ t ^ j) (far e) (far e) T.card f g) := by
    rw [← sum_four_13_24 (atS T (far e)) (atS T e.1)
        (fun f f' ↦ linkSeries (coef t ν 2 2) (far e) e.1 T.card f f')
        (fun g g' ↦ linkSeries (coef t ν 2 2) (far e) e.1 T.card g g'),
      ← sum_four_23_14 (atS T (far e)) (atS T e.1)
        (fun g f' ↦ linkSeries (coef t ν 4 4) (far e) e.1 T.card g f')
        (fun f g' ↦ linkSeries (fun j ↦ t ^ j) (far e) e.1 T.card f g'),
      ← sum_four_34_12 (atS T (far e)) (atS T e.1)
        (fun g' f' ↦ linkSeries (coef t ν 4 4) e.1 e.1 T.card g' f')
        (fun f g ↦ linkSeries (fun j ↦ t ^ j) (far e) (far e) T.card f g)]
    simp only [Finset.sum_add_distrib]
  -- the five series
  have k1 : ∑ f ∈ atS T (far e), ∑ f' ∈ atS T e.1,
      linkSeries (coef t ν 2 2) (far e) e.1 T.card f f' ≤
        countSeries2 (coef t ν 2 2) (e, true) (e, true) T.card :=
    sum_two_ends_le (coef t ν 2 2) ha2 ((e, true) : Step M) (e, true) T T heT heT T.card
  have k2 : ∑ g ∈ atS T (far e), ∑ f' ∈ atS T e.1,
      linkSeries (coef t ν 4 4) (far e) e.1 T.card g f' ≤
        countSeries2 (coef t ν 4 4) (e, true) (e, true) T.card :=
    sum_two_ends_le (coef t ν 4 4) ha4 ((e, true) : Step M) (e, true) T T heT heT T.card
  have k3 : ∑ f ∈ atS T (far e), ∑ g' ∈ atS T e.1,
      linkSeries (fun j ↦ t ^ j) (far e) e.1 T.card f g' ≤
        countSeries2 (fun j ↦ t ^ j) (e, true) (e, true) T.card :=
    sum_two_ends_le (fun j ↦ t ^ j) hap ((e, true) : Step M) (e, true) T T heT heT T.card
  have k4 : ∑ g' ∈ atS T e.1, ∑ f' ∈ atS T e.1,
      linkSeries (coef t ν 4 4) e.1 e.1 T.card g' f' ≤
        countSeries2 (coef t ν 4 4) (e, false) (e, true) T.card :=
    sum_two_ends_le (coef t ν 4 4) ha4 ((e, true) : Step M) (e, false) T T heT heT T.card
  have k5 : ∑ f ∈ atS T (far e), ∑ g ∈ atS T (far e),
      linkSeries (fun j ↦ t ^ j) (far e) (far e) T.card f g ≤
        countSeries2 (fun j ↦ t ^ j) (e, true) (e, false) T.card :=
    sum_two_ends_le (fun j ↦ t ^ j) hap ((e, false) : Step M) (e, true) T T heT heT T.card
  have n1 : 0 ≤ ∑ f ∈ atS T (far e), ∑ f' ∈ atS T e.1,
      linkSeries (coef t ν 2 2) (far e) e.1 T.card f f' :=
    Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun f' _ ↦ linkSeries_nonneg ha2 _ _ _ _ _
  have n3 : 0 ≤ ∑ f ∈ atS T (far e), ∑ g' ∈ atS T e.1,
      linkSeries (fun j ↦ t ^ j) (far e) e.1 T.card f g' :=
    Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun g' _ ↦ linkSeries_nonneg hap _ _ _ _ _
  have n5 : 0 ≤ ∑ f ∈ atS T (far e), ∑ g ∈ atS T (far e),
      linkSeries (fun j ↦ t ^ j) (far e) (far e) T.card f g :=
    Finset.sum_nonneg fun f _ ↦ Finset.sum_nonneg fun g _ ↦ linkSeries_nonneg hap _ _ _ _ _
  have c1 : 0 ≤ countSeries2 (coef t ν 2 2) ((e, true) : Step M) (e, true) T.card :=
    countSeries2_nonneg ha2 _ _ _
  have c2 : 0 ≤ countSeries2 (coef t ν 4 4) ((e, true) : Step M) (e, true) T.card :=
    countSeries2_nonneg ha4 _ _ _
  have c4 : 0 ≤ countSeries2 (coef t ν 4 4) ((e, false) : Step M) (e, true) T.card :=
    countSeries2_nonneg ha4 _ _ _
  rw [h3] at h2
  refine le_trans (Finset.sum_le_sum fun f hf ↦ Finset.sum_le_sum fun g hg ↦
    Finset.sum_le_sum fun g' hg' ↦ Finset.sum_le_sum fun f' hf' ↦
      hterm f hf g hg g' hg' f' hf') ?_
  exact h2.trans (add_le_add (add_le_add (mul_le_mul k1 k1 n1 c1)
    (mul_le_mul k2 k3 n3 c2)) (mul_le_mul k4 k5 n5 c4))

/-- **The layer with the spin one at one link, by the numbers of the walks through the
link.** -/
theorem wmean_oneLayer_le_counts (hloop : ∀ e : Link3D M, far e ≠ e.1) {t : ℝ} (ht : 0 ≤ t)
    {w : Plane4 → SU2Group → ℝ} (hw : ∀ q, Continuous (w q)) (hw0 : ∀ q g, 0 ≤ w q g)
    (ν : ℕ → ℝ) (hν0 : ∀ k, 0 ≤ ν k) (hνa : ∀ k k', k ≤ k' → ν k' ≤ ν k)
    (m : List (Step M) → ℝ) (hm0 : ∀ p, 0 ≤ m p) (hm : ∀ p, MomentCeiling w p (m p))
    (m1 : Finset (Link3D M) → List (Step M) → ℝ) (hm10 : ∀ D p, 0 ≤ m1 D p)
    (hm1 : ∀ D p, MomentCeilingOff w p D (m1 D p)) (e : Link3D M)
    (hmν : ∀ p, OnceOff {e} p → m p ≤ ν (offLen {e} p))
    (hm1ν : ∀ D p, OnceOff D p → m1 D p ≤ ν (offLen D p))
    (T : Finset (Link3D M)) (heT : e ∉ T)
    (hpar : ∀ i ∈ T, (i.1 = far e ∨ far i = far e) → ¬(i.1 = e.1 ∨ far i = e.1))
    (htri : ∀ f ∈ atS T (far e), ∀ f' ∈ atS T e.1, oth (far e) f ≠ oth e.1 f')
    (E : ℝ) (hE0 : 0 ≤ E)
    (hE : ∀ U' : Finset (Link3D M), U' ⊆ T →
      ∑ A ∈ U'.powerset, wmean w (fun _ ↦ 1) (fun V ↦ Pt t V A) ≤
        E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) :
    wmean w (fun _ ↦ 1) (fun V ↦ oneLayer t e T V) ≤
      4 / 9 * (t ^ 4 *
        (countSeries2 (coef t ν 2 2) (e, true) (e, true) T.card *
            countSeries2 (coef t ν 2 2) (e, true) (e, true) T.card +
          countSeries2 (coef t ν 4 4) (e, true) (e, true) T.card *
            countSeries2 (fun j ↦ t ^ j) (e, true) (e, true) T.card +
          countSeries2 (coef t ν 4 4) (e, false) (e, true) T.card *
            countSeries2 (fun j ↦ t ^ j) (e, true) (e, false) T.card)) *
        (E * wmean (M := M) w (fun _ ↦ 1) (fun _ ↦ 1)) := by
  have hI0 : 0 ≤ wmean w (fun _ ↦ (1 : ℝ)) (fun _ : Link3D M → SU2Group ↦ (1 : ℝ)) :=
    wmean_nonneg hw0 (fun _ ↦ zero_le_one) fun _ ↦ zero_le_one
  have hK0 : 0 ≤ E * wmean w (fun _ ↦ (1 : ℝ)) (fun _ : Link3D M → SU2Group ↦ (1 : ℝ)) :=
    mul_nonneg hE0 hI0
  have h1 := wmean_oneLayer_le hloop ht hw hw0 m hm0 hm m1 hm10 hm1 e T heT hpar htri E hE
  simp only [← Finset.sum_mul] at h1
  have h2 := sum_L2_le ht ν hν0 hνa m hm0 m1 e hmν hm1ν T heT
  have h3 := mul_le_mul_of_nonneg_right h2 hK0
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (pow_nonneg ht 4))
    (by norm_num : (0 : ℝ) ≤ 4 / 9)
  refine (h1.trans h4).trans (le_of_eq ?_)
  ring

end FourLinks

end

end Aperanton.SpinOneAtOneLinkByTheWalksThroughTheLink4D
