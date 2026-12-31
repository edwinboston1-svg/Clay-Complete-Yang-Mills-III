/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D
import Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
import Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D
/-!
# The links in a comb gauge are products of plaquettes carried along walks in the box

Namespace `Aperanton.TheLinksInACombGaugeAreProductsOfPlaquettesCarriedAlongWalksInTheBox4D`.

## What it binds

A link field `U` of any group on a torus, a box of sites with a base site (`baseBox`, set 1222tf)
and the comb paths from the base site, which run along the axes in their order (root 2965).
`Walk U A m g` says that `g` is a product of `m` links with both ends in `A`, `Loops U A Λ n g` that
`g` is a product of `n` conjugates of products round squares of `A` by walks of at most `Λ` links.

## What it proves

1. `walk_mul`, `loops_mul`, `loops_conj`, `loops_inv`: the laws of walks and of such products.
2. `exists_ladder`: a link carried along an axis is the link at the start of the axis after the
   plaquettes between, each carried along the line.
3. `exists_comb_loops`: THE LOOP OF A LINK THROUGH THE COMB PATHS OF ITS TWO ENDS is a product of
   plaquettes of the box carried along walks there, at most `4 L` of them.
4. `exists_gauge_loops`: ONE GAUGE FOR ALL SIZES. The field alone gives a gauge whose values on the
   box are walks and in which every link is such a product.
5. `size_walk_le`, `size_loops_sub_one_le`, `size_link_le`: walks and such products in a ring with a
   size.
6. `exists_gauge_size`: THE GAUGE OF A COMB IN ANY SIZE ON A RING. If the links have sizes of at
   most `1 + x` with `4 L x ≤ 1` and the plaquettes are within `s` of one, then in the gauge of the
   comb the links and their inverses are within `72 L s` of one.

## The proof

One step of a ladder is a conjugate of one plaquette by the line up to there, an equation in the
group. The comb of a link is taken apart axis by axis, and the parts are carried along the comb. A
size of a product is at most the product of the sizes, so a walk has at most the size
`(1 + x) ^ (4 L) ≤ 3` and a conjugate loses at most nine.

## The row

Root 2965 and set 1222tf have this for the distance from the unit in one field, where a walk loses
nothing. In the ring of four points (set 1222ua) the size weighs the differences of four fields,
walks have a size above one, and the statement bounds in one line the links of the four fields in
the gauges of their own combs, their first differences and their second difference by those of the
plaquettes.

## The constants at the values the hypotheses force

`72 L s` against `3 L s` in set 1222tf: nine for the walks, two for the powers, four in the place of
three axes. On a tile `L` is a power of the logarithm of the side of a step.

## The controls

For the unit field all products are one and `s = 0`. The forged claim leaves out `4 L x ≤ 1`.

## The field it works towards

The second derivative of the action of a level at a clean field, and with it the exchange of
outsides at every level (roots 2982, 3002) in the second hypothesis of the end theorem of SU(2)
(root 2935).

## The names it supplies

`Walk`; `Loops`; `walk_mul`; `loops_mono`; `loops_mul`; `loops_conj`; `loops_inv`; `update_le`;
`wire_zero`; `seg_from_zero`; `walk_wire`; `mix_le`; `walk_comb`; `exists_ladder`;
`exists_comb_loops`; `exists_gauge_loops`; `size_walk_le`; `size_loops_sub_one_le`; `size_link_le`;
`exists_gauge_size`.

## The domain of the statements

Every torus of four dimensions, every group, every box with sides below those of the torus less one;
sections 3: every homomorphism into a ring with a size.
-/

set_option autoImplicit false

namespace Aperanton.TheLinksInACombGaugeAreProductsOfPlaquettesCarriedAlongWalksInTheBox4D



noncomputable section

open Finset
open Aperanton.LatticeGaugeModel4D
open Aperanton.EnergyOfAChainOfBlockAveragesOverAllOffsets4D renaming lineHol → axisHol,
  lineHol_zero → axisHol_zero
open Aperanton.FramesOfAnyFieldInACubeAtTheCostOfItsPlaquettesTimesTheSquareOfTheSide4D (pt shift_pt
  wire wire_succ seg seg_succ mix mix_succ mix_four update_mix_self mix_apply_self comb comb_succ
  comb_congr rel rel_pt)
open Aperanton.MovingMirror4D (loop loop_swap)
open Aperanton.AFunctionSmallNearTheUnitFieldChangesByASmallMultipleOfTheEnergyNearTheChange4D
  (baseBox mem_baseBox)
open Aperanton.TheFourPointsOfAParallelogramAreARingWithASizeThatWeighsTheirDifferences4D

/-! ## Section 1. Walks, and products of plaquettes carried along walks -/

section Walks

variable {N : Fin 4 → ℕ} {G : Type*} [Group G]

/-- **A WALK IN A SET OF SITES**: a product of `m` links with both ends in the set, in the one or
    the other direction. -/
inductive Walk (U : Link4D N → G) (A : Set (Site4D N)) : ℕ → G → Prop
  | nil : Walk U A 0 1
  | out {m : ℕ} {g : G} (h : Walk U A m g) {z : Site4D N} {ν : Fin 4} (hz : z ∈ A)
      (hz' : shiftSite4D z ν ∈ A) : Walk U A (m + 1) (g * U (z, ν))
  | back {m : ℕ} {g : G} (h : Walk U A m g) {z : Site4D N} {ν : Fin 4} (hz : z ∈ A)
      (hz' : shiftSite4D z ν ∈ A) : Walk U A (m + 1) (g * (U (z, ν))⁻¹)

/-- **A PRODUCT OF PLAQUETTES CARRIED ALONG WALKS**: `n` conjugates of products round squares of a
    set of sites by walks of at most `Λ` links there. -/
inductive Loops (U : Link4D N → G) (A : Set (Site4D N)) (Λ : ℕ) : ℕ → G → Prop
  | nil : Loops U A Λ 0 1
  | cons {n m : ℕ} {g p : G} (h : Loops U A Λ n g) (hp : Walk U A m p) (hm : m ≤ Λ)
      {x : Site4D N} {μ ν : Fin 4} (hμν : μ ≠ ν) (h1 : x ∈ A) (h2 : shiftSite4D x μ ∈ A)
      (h3 : shiftSite4D x ν ∈ A) (h4 : shiftSite4D (shiftSite4D x μ) ν ∈ A) :
      Loops U A Λ (n + 1) (p * loop U x μ ν * p⁻¹ * g)

variable {U : Link4D N → G} {A : Set (Site4D N)}

theorem walk_mul {m m' : ℕ} {g g' : G} (h : Walk U A m g) (h' : Walk U A m' g') :
    Walk U A (m + m') (g * g') := by
  induction h' with
  | nil =>
    rw [add_zero, mul_one]
    exact h
  | out _ hz hz' ih =>
    rw [← mul_assoc, ← add_assoc]
    exact Walk.out ih hz hz'
  | back _ hz hz' ih =>
    rw [← mul_assoc, ← add_assoc]
    exact Walk.back ih hz hz'

theorem loops_mono {Λ Λ' n : ℕ} {g : G} (hΛ : Λ ≤ Λ') (h : Loops U A Λ n g) :
    Loops U A Λ' n g := by
  induction h with
  | nil => exact Loops.nil
  | cons _ hp hm hμν h1 h2 h3 h4 ih => exact Loops.cons ih hp (hm.trans hΛ) hμν h1 h2 h3 h4

theorem loops_mul {Λ n n' : ℕ} {g g' : G} (h : Loops U A Λ n g) (h' : Loops U A Λ n' g') :
    Loops U A Λ (n + n') (g * g') := by
  induction h with
  | nil =>
    rw [zero_add, one_mul]
    exact h'
  | cons _ hp hm hμν h1 h2 h3 h4 ih =>
    rw [mul_assoc, add_right_comm]
    exact Loops.cons ih hp hm hμν h1 h2 h3 h4

/-- The product carried along one more walk. -/
theorem loops_conj {Λ n m : ℕ} {g p : G} (hp : Walk U A m p) (h : Loops U A Λ n g) :
    Loops U A (m + Λ) n (p * g * p⁻¹) := by
  induction h with
  | nil =>
    rw [mul_one, mul_inv_cancel]
    exact Loops.nil
  | @cons n k g q _ hq hk x μ ν hμν h1 h2 h3 h4 ih =>
    have e : p * (q * loop U x μ ν * q⁻¹ * g) * p⁻¹ =
        p * q * loop U x μ ν * (p * q)⁻¹ * (p * g * p⁻¹) := by group
    rw [e]
    exact Loops.cons ih (walk_mul hp hq) (Nat.add_le_add_left hk m) hμν h1 h2 h3 h4

theorem loops_inv {Λ n : ℕ} {g : G} (h : Loops U A Λ n g) : Loops U A Λ n g⁻¹ := by
  induction h with
  | nil =>
    rw [inv_one]
    exact Loops.nil
  | @cons n k g q _ hq hk x μ ν hμν h1 h2 h3 h4 ih =>
    have e : (q * loop U x μ ν * q⁻¹ * g)⁻¹ = g⁻¹ * (q * loop U x ν μ * q⁻¹ * 1) := by
      rw [loop_swap U x μ ν]
      group
    rw [e]
    refine loops_mul ih (Loops.cons Loops.nil hq hk hμν.symm h1 h3 h2 ?_)
    rw [← shiftSite4D_comm x hμν]
    exact h4

end Walks

/-! ## Section 2. The loop of a link through the comb paths of its ends -/

section Combs

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {U : Link4D N → G} {x₀ : Site4D N} {n : Fin 4 → ℕ}

theorem update_le {a : Fin 4 → ℕ} (ha : ∀ κ, a κ ≤ n κ) {k : Fin 4} {j : ℕ} (hj : j ≤ n k) :
    ∀ κ, Function.update a k j κ ≤ n κ := by
  intro κ
  by_cases h : κ = k
  · subst h
    rw [Function.update_self]
    exact hj
  · rw [Function.update_of_ne h]
    exact ha κ

theorem wire_zero (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) :
    wire U x₀ a k 0 = 1 := by
  unfold wire
  rw [axisHol_zero]

theorem seg_from_zero (U : Link4D N → G) (x₀ : Site4D N) (a : Fin 4 → ℕ) (k : Fin 4) (q : ℕ) :
    seg U x₀ a k 0 q = wire U x₀ a k q := by
  unfold seg
  rw [wire_zero, inv_one, one_mul]

/-- The line along one axis of a box is a walk. -/
theorem walk_wire {a : Fin 4 → ℕ} (ha : ∀ κ, a κ ≤ n κ) (k : Fin 4) {q : ℕ} (hq : q ≤ n k) :
    Walk U (baseBox x₀ n) q (wire U x₀ a k q) := by
  induction q with
  | zero =>
    rw [wire_zero]
    exact Walk.nil
  | succ q ih =>
    rw [wire_succ]
    refine Walk.out (ih (by omega)) (mem_baseBox (update_le ha (by omega))) ?_
    rw [shift_pt, Function.update_self, Function.update_idem]
    exact mem_baseBox (update_le ha hq)

theorem mix_le {z : Fin 4 → ℕ} (hz : ∀ κ, z κ ≤ n κ) (k : ℕ) :
    ∀ κ, mix k z (fun _ ↦ 0) κ ≤ n κ := by
  intro κ
  unfold mix
  split_ifs
  · exact hz κ
  · exact Nat.zero_le _

/-- The comb path to a place of a box is a walk. -/
theorem walk_comb {z : Fin 4 → ℕ} (hz : ∀ κ, z κ ≤ n κ) {L : ℕ} (hL : ∀ κ, n κ ≤ L) (k : ℕ)
    (hk : k ≤ 4) : ∃ m ≤ k * L, Walk U (baseBox x₀ n) m (comb U x₀ (fun _ ↦ 0) z k) := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _, Walk.nil⟩
  | succ k ih =>
    obtain ⟨m, hm, h⟩ := ih (by omega)
    obtain ⟨κ, rfl⟩ : ∃ κ : Fin 4, (κ : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    refine ⟨m + z κ, ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact Nat.add_le_add hm ((hz κ).trans (hL κ))
    · rw [comb_succ, seg_from_zero]
      exact walk_mul h (walk_wire (mix_le hz κ) κ (hz κ))

/-- **THE LADDER**: a link carried along an axis is the link at the start of the axis after the
    plaquettes between, each carried along the line. -/
theorem exists_ladder {a : Fin 4 → ℕ} (ha : ∀ κ, a κ ≤ n κ) {i k : Fin 4} (hik : i ≠ k)
    (hi : a i + 1 ≤ n i) {q : ℕ} (hq : q ≤ n k) : ∃ g, Loops U (baseBox x₀ n) q q g ∧
      wire U x₀ a k q * U (pt x₀ (Function.update a k q), i) *
        (wire U x₀ (Function.update a i (a i + 1)) k q)⁻¹ =
          g * U (pt x₀ (Function.update a k 0), i) := by
  induction q with
  | zero =>
    refine ⟨1, Loops.nil, ?_⟩
    rw [wire_zero, wire_zero, inv_one, mul_one]
  | succ q ih =>
    obtain ⟨g, hg, e⟩ := ih (by omega)
    obtain ⟨x, hx⟩ : ∃ x, x = pt x₀ (Function.update a k q) := ⟨_, rfl⟩
    have h1 : pt x₀ (Function.update a k (q + 1)) = shiftSite4D x k := by
      rw [hx, shift_pt, Function.update_self, Function.update_idem]
    have h2 : pt x₀ (Function.update (Function.update a i (a i + 1)) k q) = shiftSite4D x i := by
      rw [hx, shift_pt, Function.update_of_ne hik, Function.update_comm hik]
    have h3 : pt x₀ (Function.update (Function.update a i (a i + 1)) k (q + 1)) =
        shiftSite4D (shiftSite4D x k) i := by
      rw [← h1, shift_pt, Function.update_of_ne hik, Function.update_comm hik]
    have ha' := update_le (n := n) ha hi
    refine ⟨wire U x₀ a k q * loop U x k i * (wire U x₀ a k q)⁻¹ * g,
      Loops.cons (loops_mono (Nat.le_succ q) hg) (walk_wire ha k (by omega)) (Nat.le_succ q)
        hik.symm ?_ ?_ ?_ ?_, ?_⟩
    · rw [hx]
      exact mem_baseBox (update_le ha (by omega))
    · rw [← h1]
      exact mem_baseBox (update_le ha hq)
    · rw [← h2]
      exact mem_baseBox (update_le ha' (by omega))
    · rw [← h3]
      exact mem_baseBox (update_le ha' hq)
    · rw [mul_assoc _ g, ← e, wire_succ, wire_succ, h1, h2, ← hx]
      unfold loop
      group

/-- **THE LOOP OF A LINK THROUGH THE COMB PATHS OF ITS TWO ENDS** is a product of plaquettes of the
    box carried along walks there. -/
theorem exists_comb_loops {z : Fin 4 → ℕ} (hz : ∀ κ, z κ ≤ n κ) {i : Fin 4} (hi : z i + 1 ≤ n i)
    {L : ℕ} (hL : ∀ κ, n κ ≤ L) (k : ℕ) (hk : (i : ℕ) + 1 ≤ k) (hk4 : k ≤ 4) :
    ∃ c ≤ k * L, Loops U (baseBox x₀ n) (4 * L) c (comb U x₀ (fun _ ↦ 0) z k *
      U (pt x₀ (mix k z fun _ ↦ 0), i) *
        (comb U x₀ (fun _ ↦ 0) (Function.update z i (z i + 1)) k)⁻¹) := by
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (z i + 1) := ⟨_, rfl⟩
  have hi' : z' i = z i + 1 := by rw [hz', Function.update_self]
  have hne : ∀ μ, μ ≠ i → z' μ = z μ := fun μ h ↦ by rw [hz', Function.update_of_ne h]
  rw [← hz']
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : comb U x₀ (fun _ ↦ 0) z' i = comb U x₀ (fun _ ↦ 0) z i :=
      comb_congr U x₀ (fun _ ↦ 0) i fun μ hμ ↦ hne μ fun h ↦ by
        rw [h] at hμ
        exact lt_irrefl _ hμ
    have h2 : mix (i : ℕ) z' (fun _ ↦ 0) = mix (i : ℕ) z fun _ ↦ 0 := funext fun μ ↦ by
      unfold mix
      split_ifs with h
      · refine hne μ fun h3 ↦ ?_
        rw [h3] at h
        exact lt_irrefl _ h
      · rfl
    have e : comb U x₀ (fun _ ↦ 0) z ((i : ℕ) + 1) *
        U (pt x₀ (mix ((i : ℕ) + 1) z fun _ ↦ 0), i) *
          (comb U x₀ (fun _ ↦ 0) z' ((i : ℕ) + 1))⁻¹ = 1 := by
      rw [comb_succ, comb_succ, h1, h2, hi', seg_succ, mix_succ]
      group
    rw [e]
    exact ⟨0, Nat.zero_le _, Loops.nil⟩
  | succ k hk ih =>
    obtain ⟨κ, rfl⟩ : ∃ κ : Fin 4, (κ : ℕ) = k := ⟨⟨k, hk4⟩, rfl⟩
    obtain ⟨c, hc, ih'⟩ := ih (Nat.le_of_succ_le hk4)
    have hlt : (i : ℕ) < κ := hk
    have hiκ : i ≠ κ := fun h ↦ by
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have h1 : mix (κ : ℕ) z (fun _ ↦ 0) i = z i := by
      unfold mix
      simp only [hlt, ↓reduceIte]
    have h2 : mix (κ : ℕ) z' (fun _ ↦ 0) =
        Function.update (mix (κ : ℕ) z fun _ ↦ 0) i (mix (κ : ℕ) z (fun _ ↦ 0) i + 1) := by
      rw [h1]
      funext μ
      by_cases h : μ = i
      · rw [h, Function.update_self]
        unfold mix
        simp only [hlt, ↓reduceIte, hi']
      · rw [Function.update_of_ne h]
        simp only [mix, hne μ h]
    have h3 : z' κ = z κ := hne κ hiκ.symm
    obtain ⟨g, hg, e1⟩ := exists_ladder (U := U) (x₀ := x₀) (mix_le hz (κ : ℕ)) hiκ (by
      rw [h1]
      exact hi) (hz κ)
    have h4 : Function.update (mix (κ : ℕ) z fun _ ↦ 0) κ 0 = mix (κ : ℕ) z fun _ ↦ 0 :=
      update_mix_self κ z fun _ ↦ 0
    rw [h4, ← mix_succ κ z fun _ ↦ 0, ← h2] at e1
    obtain ⟨m, hm, hw⟩ := walk_comb (U := U) (x₀ := x₀) hz hL (κ : ℕ) (by omega)
    have e : comb U x₀ (fun _ ↦ 0) z ((κ : ℕ) + 1) *
        U (pt x₀ (mix ((κ : ℕ) + 1) z fun _ ↦ 0), i) *
          (comb U x₀ (fun _ ↦ 0) z' ((κ : ℕ) + 1))⁻¹ =
        comb U x₀ (fun _ ↦ 0) z κ * g * (comb U x₀ (fun _ ↦ 0) z κ)⁻¹ *
          (comb U x₀ (fun _ ↦ 0) z κ * U (pt x₀ (mix (κ : ℕ) z fun _ ↦ 0), i) *
            (comb U x₀ (fun _ ↦ 0) z' κ)⁻¹) := by
      rw [comb_succ, comb_succ, h3, seg_from_zero, seg_from_zero]
      have e2 := congrArg (fun t ↦ comb U x₀ (fun _ ↦ 0) z κ * t *
        (comb U x₀ (fun _ ↦ 0) z' κ)⁻¹) e1
      calc comb U x₀ (fun _ ↦ 0) z κ * wire U x₀ (mix (κ : ℕ) z fun _ ↦ 0) κ (z κ) *
            U (pt x₀ (mix ((κ : ℕ) + 1) z fun _ ↦ 0), i) *
              (comb U x₀ (fun _ ↦ 0) z' κ * wire U x₀ (mix (κ : ℕ) z' fun _ ↦ 0) κ (z κ))⁻¹ =
          comb U x₀ (fun _ ↦ 0) z κ * (wire U x₀ (mix (κ : ℕ) z fun _ ↦ 0) κ (z κ) *
            U (pt x₀ (mix ((κ : ℕ) + 1) z fun _ ↦ 0), i) *
              (wire U x₀ (mix (κ : ℕ) z' fun _ ↦ 0) κ (z κ))⁻¹) *
                (comb U x₀ (fun _ ↦ 0) z' κ)⁻¹ := by group
        _ = comb U x₀ (fun _ ↦ 0) z κ * (g * U (pt x₀ (mix (κ : ℕ) z fun _ ↦ 0), i)) *
            (comb U x₀ (fun _ ↦ 0) z' κ)⁻¹ := e2
        _ = _ := by group
    rw [e]
    have hzL : z κ ≤ L := (hz κ).trans (hL κ)
    have hκ3 : (κ : ℕ) * L + L ≤ 4 * L := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right L hk4
    refine ⟨z κ + c, ?_, loops_mul (loops_mono ?_ (loops_conj hw hg)) ih'⟩
    · rw [Nat.succ_mul]
      omega
    · omega

/-- **THE GAUGE OF A COMB IN A BOX**: a field alone gives one gauge for all sizes. Its values are
    walks of at most `4 L` links, and in it every link of the box is a product of at most `4 L`
    plaquettes carried along such walks. -/
theorem exists_gauge_loops (U : Link4D N → G) (x₀ : Site4D N) {n : Fin 4 → ℕ} {L : ℕ}
    (hn : ∀ κ, n κ + 1 < N κ) (hL : ∀ κ, n κ ≤ L) : ∃ g : Site4D N → G,
      (∀ z ∈ baseBox x₀ n, ∃ m ≤ 4 * L, Walk U (baseBox x₀ n) m (g z)) ∧
        ∀ z ν, z ∈ baseBox x₀ n → shiftSite4D z ν ∈ baseBox x₀ n →
          ∃ c ≤ 4 * L, Loops U (baseBox x₀ n) (4 * L) c (gaugeTransform4D g U (z, ν)) := by
  have room : ∀ {c : Fin 4 → ℕ}, (∀ κ, c κ ≤ n κ) → ∀ κ, c κ < N κ := fun hc κ ↦ by
    have h1 := hc κ
    have h2 := hn κ
    omega
  refine ⟨fun z ↦ comb U x₀ (fun _ ↦ 0) (rel x₀ z) 4, ?_, fun z i hz hz' ↦ ?_⟩
  · rintro z ⟨a, ha, rfl⟩
    have ra : rel x₀ (pt x₀ a) = a := rel_pt x₀ (room ha)
    change ∃ m ≤ 4 * L, Walk U (baseBox x₀ n) m (comb U x₀ (fun _ ↦ 0) (rel x₀ (pt x₀ a)) 4)
    rw [ra]
    exact walk_comb ha hL 4 le_rfl
  · obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨b, hb, hab⟩ := hz'
    have ra : rel x₀ (pt x₀ a) = a := rel_pt x₀ (room ha)
    have h1 : ∀ κ, Function.update a i (a i + 1) κ < N κ := by
      intro κ
      have h2 := hn κ
      by_cases h : κ = i
      · subst h
        rw [Function.update_self]
        have h3 := ha κ
        omega
      · rw [Function.update_of_ne h]
        have h3 := ha κ
        omega
    have eb : b = Function.update a i (a i + 1) := by
      rw [shift_pt] at hab
      have h2 := congrArg (rel x₀) hab
      rw [rel_pt x₀ h1, rel_pt x₀ (room hb)] at h2
      exact h2.symm
    have hi : a i + 1 ≤ n i := by
      have h2 := hb i
      rwa [eb, Function.update_self] at h2
    have rb : rel x₀ (shiftSite4D (pt x₀ a) i) = Function.update a i (a i + 1) := by
      rw [shift_pt, rel_pt x₀ h1]
    obtain ⟨c, hc, h2⟩ := exists_comb_loops (U := U) (x₀ := x₀) ha hi hL 4 i.2 le_rfl
    rw [mix_four] at h2
    have e1 : gaugeTransform4D (fun z ↦ comb U x₀ (fun _ ↦ 0) (rel x₀ z) 4) U (pt x₀ a, i) =
        comb U x₀ (fun _ ↦ 0) a 4 * U (pt x₀ a, i) *
          (comb U x₀ (fun _ ↦ 0) (Function.update a i (a i + 1)) 4)⁻¹ := by
      change comb U x₀ (fun _ ↦ 0) (rel x₀ (pt x₀ a)) 4 * U (pt x₀ a, i) *
        (comb U x₀ (fun _ ↦ 0) (rel x₀ (shiftSite4D (pt x₀ a) i)) 4)⁻¹ = _
      rw [ra, rb]
    refine ⟨c, hc, ?_⟩
    rw [e1]
    exact h2

end Combs

/-! ## Section 3. The links in the gauge of a comb, in any size on a ring -/

section Sizes

variable {N : Fin 4 → ℕ} {G : Type*} [Group G] {M : Type*} [Ring M] {S : M → ℝ} {ρ : G →* M}
  {U : Link4D N → G} {A : Set (Site4D N)}

/-- The sizes of a walk and of its inverse. -/
theorem size_walk_le (hS : RingSize S) {x : ℝ} (hx : 0 ≤ x)
    (hU : ∀ z ν, z ∈ A → shiftSite4D z ν ∈ A →
      S (ρ (U (z, ν))) ≤ 1 + x ∧ S (ρ (U (z, ν))⁻¹) ≤ 1 + x) {m : ℕ} {g : G} (h : Walk U A m g) :
    S (ρ g) ≤ (1 + x) ^ m ∧ S (ρ g⁻¹) ≤ (1 + x) ^ m := by
  have h1 : 0 ≤ 1 + x := by linarith only [hx]
  induction h with
  | nil =>
    rw [inv_one, map_one, pow_zero]
    exact ⟨hS.one, hS.one⟩
  | @out m g _ z ν hz hz' ih =>
    obtain ⟨h2, h3⟩ := hU z ν hz hz'
    have h4 : 0 ≤ (1 + x) ^ m := pow_nonneg h1 m
    constructor
    · rw [map_mul, pow_succ]
      exact (hS.mul _ _).trans (mul_le_mul ih.1 h2 (hS.nonneg _) h4)
    · rw [mul_inv_rev, map_mul, pow_succ, mul_comm ((1 + x) ^ m)]
      exact (hS.mul _ _).trans (mul_le_mul h3 ih.2 (hS.nonneg _) h1)
  | @back m g _ z ν hz hz' ih =>
    obtain ⟨h2, h3⟩ := hU z ν hz hz'
    have h4 : 0 ≤ (1 + x) ^ m := pow_nonneg h1 m
    constructor
    · rw [map_mul, pow_succ]
      exact (hS.mul _ _).trans (mul_le_mul ih.1 h3 (hS.nonneg _) h4)
    · rw [mul_inv_rev, inv_inv, map_mul, pow_succ, mul_comm ((1 + x) ^ m)]
      exact (hS.mul _ _).trans (mul_le_mul h2 ih.2 (hS.nonneg _) h1)

/-- **PRODUCTS OF PLAQUETTES CARRIED ALONG WALKS ARE NEAR ONE**, with a loss of at most nine for
    the walks if a walk of the greatest length has links whose excesses over one add up to at most
    one. -/
theorem size_loops_sub_one_le (hS : RingSize S) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hU : ∀ z ν, z ∈ A → shiftSite4D z ν ∈ A →
      S (ρ (U (z, ν))) ≤ 1 + x ∧ S (ρ (U (z, ν))⁻¹) ≤ 1 + x)
    (hp : ∀ z μ ν, μ ≠ ν → z ∈ A → shiftSite4D z μ ∈ A → shiftSite4D z ν ∈ A →
      shiftSite4D (shiftSite4D z μ) ν ∈ A → S (ρ (loop U z μ ν) - 1) ≤ s)
    {Λ n : ℕ} (hΛ : (Λ : ℝ) * x ≤ 1) {g : G} (h : Loops U A Λ n g) :
    S (ρ g - 1) ≤ (1 + 9 * s) ^ n - 1 := by
  induction h with
  | nil =>
    rw [map_one, sub_self, hS.zero, pow_zero, sub_self]
  | @cons n m g p _ hw hm z μ ν hμν h1 h2 h3 h4 ih =>
    obtain ⟨w1, w2⟩ := size_walk_le hS hx hU hw
    have hx1 : (1 : ℝ) ≤ 1 + x := by linarith only [hx]
    have w3 : (1 + x) ^ m ≤ 3 := by
      refine (pow_le_pow_right₀ hx1 hm).trans ((pow_one_add_le hx hΛ).trans ?_)
      linarith only [hΛ]
    have e1 : ρ p * ρ p⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have c1 := size_conj_sub_one_le hS (c := ρ (loop U z μ ν)) e1 (w1.trans w3) (w2.trans w3)
    have c2 : S (ρ p * ρ (loop U z μ ν) * ρ p⁻¹ - 1) ≤ 9 * s := by
      refine c1.trans ?_
      have h5 := hp z μ ν hμν h1 h2 h3 h4
      linarith only [h5]
    rw [map_mul, map_mul, map_mul]
    refine (size_mul_sub_one_le hS _ _).trans ?_
    have h6 : (1 + S (ρ p * ρ (loop U z μ ν) * ρ p⁻¹ - 1)) * (1 + S (ρ g - 1)) ≤
        (1 + 9 * s) * (1 + 9 * s) ^ n := by
      refine mul_le_mul (by linarith only [c2]) (by linarith only [ih]) ?_ (by linarith only [hs])
      have h7 := hS.nonneg (ρ g - 1)
      linarith only [h7]
    rw [pow_succ, mul_comm ((1 + 9 * s) ^ n)]
    linarith only [h6]

/-- **A LINK THAT IS A PRODUCT OF CARRIED PLAQUETTES IS NEAR ONE**, and so is its inverse. -/
theorem size_link_le (hS : RingSize S) {L : ℕ} {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hU : ∀ z ν, z ∈ A → shiftSite4D z ν ∈ A →
      S (ρ (U (z, ν))) ≤ 1 + x ∧ S (ρ (U (z, ν))⁻¹) ≤ 1 + x)
    (hp : ∀ z μ ν, μ ≠ ν → z ∈ A → shiftSite4D z μ ∈ A → shiftSite4D z ν ∈ A →
      shiftSite4D (shiftSite4D z μ) ν ∈ A → S (ρ (loop U z μ ν) - 1) ≤ s)
    (hΛ : 4 * (L : ℝ) * x ≤ 1) (hs1 : 36 * (L : ℝ) * s ≤ 1) {c : ℕ} (hc : c ≤ 4 * L) {g : G}
    (h2 : Loops U A (4 * L) c g) :
    S (ρ g - 1) ≤ 72 * (L : ℝ) * s ∧ S (ρ g⁻¹ - 1) ≤ 72 * (L : ℝ) * s := by
  have hΛ' : ((4 * L : ℕ) : ℝ) * x ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact hΛ
  have hc' : (c : ℝ) ≤ 4 * L := by
    have h3 : (c : ℝ) ≤ ((4 * L : ℕ) : ℝ) := Nat.cast_le.mpr hc
    rwa [Nat.cast_mul, Nat.cast_ofNat] at h3
  have h9 : 0 ≤ 9 * s := by linarith only [hs]
  have h4 : (c : ℝ) * (9 * s) ≤ 36 * L * s := by
    refine (mul_le_mul_of_nonneg_right hc' h9).trans (le_of_eq ?_)
    ring
  have h5 := pow_one_add_le h9 (h4.trans hs1)
  constructor
  · refine (size_loops_sub_one_le hS hx hs hU hp hΛ' h2).trans ?_
    linarith only [h4, h5]
  · refine (size_loops_sub_one_le hS hx hs hU hp hΛ' (loops_inv h2)).trans ?_
    linarith only [h4, h5]

/-- **THE GAUGE OF A COMB IN A BOX, IN ANY SIZE ON A RING.** For a homomorphism into a ring with a
    size, a field whose links in the box have sizes of at most `1 + x` with `4 L x ≤ 1` and whose
    plaquettes there are within `s` of one has in the gauge of the comb links that are within
    `72 L s` of one, and so are their inverses. No other bound of the links is asked. -/
theorem exists_gauge_size (hS : RingSize S) {x₀ : Site4D N} {n : Fin 4 → ℕ} {L : ℕ}
    (hn : ∀ κ, n κ + 1 < N κ) (hL : ∀ κ, n κ ≤ L) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hU : ∀ z ν, z ∈ baseBox x₀ n → shiftSite4D z ν ∈ baseBox x₀ n →
      S (ρ (U (z, ν))) ≤ 1 + x ∧ S (ρ (U (z, ν))⁻¹) ≤ 1 + x)
    (hp : ∀ z μ ν, μ ≠ ν → z ∈ baseBox x₀ n → shiftSite4D z μ ∈ baseBox x₀ n →
      shiftSite4D z ν ∈ baseBox x₀ n → shiftSite4D (shiftSite4D z μ) ν ∈ baseBox x₀ n →
        S (ρ (loop U z μ ν) - 1) ≤ s)
    (hΛ : 4 * (L : ℝ) * x ≤ 1) (hs1 : 36 * (L : ℝ) * s ≤ 1) :
    ∃ g : Site4D N → G, ∀ z ν, z ∈ baseBox x₀ n → shiftSite4D z ν ∈ baseBox x₀ n →
      S (ρ (gaugeTransform4D g U (z, ν)) - 1) ≤ 72 * (L : ℝ) * s ∧
        S (ρ (gaugeTransform4D g U (z, ν))⁻¹ - 1) ≤ 72 * (L : ℝ) * s := by
  obtain ⟨g, -, hg⟩ := exists_gauge_loops U x₀ hn hL
  refine ⟨g, fun z ν hz hz' ↦ ?_⟩
  obtain ⟨c, hc, h2⟩ := hg z ν hz hz'
  exact size_link_le hS hx hs hU hp hΛ hs1 hc h2

end Sizes

end

end Aperanton.TheLinksInACombGaugeAreProductsOfPlaquettesCarriedAlongWalksInTheBox4D
