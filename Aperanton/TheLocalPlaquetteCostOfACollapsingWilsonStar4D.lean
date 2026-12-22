/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D

/-!
# The plaquette cost of a small sum of staples

Use the axis along the chosen link as time. At each transverse vertex
keep the two frames given by the spatial links in the end slices.
Moving the frames to the two outer slices uses the time links of
those slices. Products of the moved frames telescope. This realizes
the comparison across each octahedral edge by plaquettes at four
successive times.

The functional bill records each face by its coordinates and signed
directions. Its two half weights account for the exchange of the
first two or the last two directions of a path, respectively.
The estimate holds for arbitrary assignments of the oriented links.
-/

namespace Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D

open Finset
open Aperanton.FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D
  (spin spin_unit act Frame act_mul)
open Aperanton.AnOctahedralEnergyBoundForTheSixWilsonStaples4D
open Aperanton.LatticeGaugeModel4D

set_option autoImplicit false
noncomputable section

local notation "G" => SU2Group

abbrev P := Fin 3 → ℤ

def step (i : Arm) : P := fun a ↦ if a = i.1 then if i.2 then 1 else -1 else 0

structure Patch where
  s : ℤ → P → Arm → G
  t : ℤ → P → G

theorem positiveU (x y : G) : 0 ≤ distU x y := norm_nonneg _

theorem flipU (x y : G) : distU x y = distU y x := norm_sub_rev _ _

theorem invU (x y : G) : distU x⁻¹ y⁻¹ = distU x y := by
  rw [← dist_left x, ← dist_right y, mul_inv_cancel, one_mul, mul_assoc, inv_mul_cancel,
    mul_one, flipU]

theorem same (A : Frame) (x y : G) : distU (act A x) (act A y) = distU x y := by
  rw [act,act,dist_right,dist_left]

theorem sides (A B : Frame) (x : G) :
    distU (act A x) (act (B.1,A.2) x) = distU A.1 B.1 ∧
    distU (act B x) (act (B.1,A.2) x) = distU A.2 B.2 := by
  constructor
  · simp only [act,dist_right]
  · simp only [act,dist_left,invU]
    exact flipU _ _

theorem short (A B : Frame) (x : G) :
    distU (act A x) (act B x) ≤ distU A.1 B.1 + distU A.2 B.2 := by
  have h := dist_tri (act A x) (act (B.1,A.2) x) (act B x)
  rw [(sides A B x).1,flipU (act (B.1,A.2) x) (act B x),(sides A B x).2] at h
  exact h

theorem round_short (A B : Frame) (x : G) :
    5 / 9 * distU (act A x) (act B x) ^ 2 - 1 / 45 ≤
    distU A.1 B.1 ^ 2 + distU A.2 B.2 ^ 2 := by
  rw [← (sides A B x).1, ← (sides A B x).2]
  exact chord (spin_unit _) (spin_unit _) (spin_unit _)

theorem four {x a b c d : ℝ} (hx : 0 ≤ x) (h : x ≤ a + (c + d) + b) :
    1 / 4 * x ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ∧
    1 / 12 * x ^ 2 ≤ (a ^ 2 + b ^ 2) / 4 + (c ^ 2 + d ^ 2) / 2 := by
  have h₂ := pow_le_pow_left₀ hx h 2
  constructor
  · linarith only [h₂,sq_nonneg (a - b),sq_nonneg (c - d),sq_nonneg (a + b - (c + d))]
  · linarith only [h₂,sq_nonneg (a - b),sq_nonneg (c - d),sq_nonneg (a + b - 2 * (c + d))]

theorem six {x a b c d e f : ℝ} (hx : 0 ≤ x)
    (h : x ≤ (a + b) + (c + d) + (e + f)) :
    1 / 9 * x ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 := by
  linarith only [pow_le_pow_left₀ hx h 2, sq_nonneg (a - b),sq_nonneg (c - d),
    sq_nonneg (e - f),sq_nonneg (a + b - (c + d)),sq_nonneg (a + b - (e + f)),
    sq_nonneg (c + d - (e + f)),sq_nonneg x]

variable (U : Patch)

def side (a : ℤ) (p : P) (i : Arm) :=
  distU (U.s a p i * U.t a (p + step i)) (U.t a p * U.s (a + 1) p i)

def face (a : ℤ) (p : P) (i j : Arm) :=
  distU (U.s a p i * U.s a (p + step i) j) (U.s a p j * U.s a (p + step j) i)

def pair (p : P) (i : Arm) : Frame := (U.s 0 p i,U.s 1 p i)

def moved (p : P) (i : Arm) : Frame :=
  ((U.t (-1) p)⁻¹ * U.s (-1) p i * U.t (-1) (p + step i),
    U.t 1 p * U.s 2 p i * (U.t 1 (p + step i))⁻¹)

def via (p : P) (i : Arm) := act (pair U p i) (U.t 0 (p + step i))

def twice (p : P) (i j : Arm) := act (pair U p i) (via U (p + step i) j)

def swivel (i : Arm) : Frame := moved U 0 i * (pair U 0 i)⁻¹

theorem via_side (p : P) (i : Arm) :
    distU (via U p i) (U.t 0 p) = side U 0 p i := by
  rw [← dist_right (U.s 1 p i)]
  simp only [via, pair, act, inv_mul_cancel_right]
  rfl

theorem twice_side (p : P) (i j : Arm) :
    distU (twice U p i j) (via U p i) = side U 0 (p + step i) j := by
  exact (same (pair U p i) (via U (p + step i) j) (U.t 0 (p + step i))).trans (via_side U _ j)

theorem across_two (p : P) (i j : Arm) :
    distU (twice U p i j) (twice U p j i) ≤ face U 0 p i j + face U 1 p i j ∧
    5 / 9 * distU (twice U p i j) (twice U p j i) ^ 2 - 1 / 45 ≤
      face U 0 p i j ^ 2 + face U 1 p i j ^ 2 := by
  unfold twice via
  rw [← act_mul,← act_mul,add_right_comm p (step j) (step i)]
  exact ⟨short _ _ _,round_short _ _ _⟩

theorem across_four (p : P) (i j : Arm) :
    distU (via U p i) (via U p j) ≤ side U 0 (p + step i) j +
      (face U 0 p i j + face U 1 p i j) + side U 0 (p + step j) i := by
  apply (dist_tri _ (twice U p j i) _).trans
  rw [twice_side]
  refine add_le_add ?_ le_rfl
  apply (dist_tri _ (twice U p i j) _).trans
  rw [flipU _ (twice U p i j),twice_side]
  exact add_le_add le_rfl (across_two U p i j).1

theorem outer (p : P) (i : Arm) :
    distU (moved U p i).1 (pair U p i).1 = side U (-1) p i ∧
    distU (moved U p i).2 (pair U p i).2 = side U 1 p i := by
  constructor
  · rw [← dist_left (U.t (-1) p)]
    simp only [moved,pair,← mul_assoc,mul_inv_cancel,one_mul]
    rfl
  · rw [← dist_right (U.t 1 (p + step i)),flipU]
    simp only [moved,pair,inv_mul_cancel_right]
    rfl

theorem swivel_side (i : Arm) :
    distU (swivel U i).1 1 = side U (-1) 0 i ∧
    distU (swivel U i).2 1 = side U 1 0 i := by
  constructor
  · rw [← dist_right (pair U 0 i).1]
    simpa only [swivel,Prod.fst_mul,Prod.fst_inv,inv_mul_cancel_right,one_mul] using
      (outer U 0 i).1
  · rw [← dist_right (pair U 0 i).2]
    simpa only [swivel,Prod.snd_mul,Prod.snd_inv,inv_mul_cancel_right,one_mul] using
      (outer U 0 i).2

theorem through (a b c d x y z w : G) :
    distU (a * x * b⁻¹ * (b * y * d)) (a * z * c⁻¹ * (c * w * d)) =
      distU (x * y) (z * w) := by
  rw [show a * x * b⁻¹ * (b * y * d) = a * (x * y) * d by group,
    show a * z * c⁻¹ * (c * w * d) = a * (z * w) * d by group,dist_right,dist_left]

theorem outer_face (p : P) (i j : Arm) :
    distU (moved U p i * moved U (p + step i) j).1
        (moved U p j * moved U (p + step j) i).1 = face U (-1) p i j ∧
    distU (moved U p i * moved U (p + step i) j).2
        (moved U p j * moved U (p + step j) i).2 = face U 2 p i j := by
  simp only [Prod.fst_mul,Prod.snd_mul,moved,add_right_comm p (step j) (step i)]
  constructor
  · simpa only [inv_inv,face] using through (U.t (-1) p)⁻¹ (U.t (-1) (p + step i))⁻¹
      (U.t (-1) (p + step j))⁻¹ (U.t (-1) (p + step i + step j))
      (U.s (-1) p i) (U.s (-1) (p + step i) j) (U.s (-1) p j) (U.s (-1) (p + step j) i)
  · exact through _ _ _ _ _ _ _ _

def extended (i j : Arm) :=
  act (moved U 0 i * moved U (step i) j) (U.t 0 (step i + step j))

theorem outer_edge (i j : Arm) : distU (extended U i j) (extended U j i) ≤
    face U (-1) 0 i j + face U 2 0 i j := by
  unfold extended
  rw [add_comm (step j),← (outer_face U 0 i j).1,← (outer_face U 0 i j).2]
  simp only [zero_add]
  exact short _ _ _

theorem replace_edge (i j : Arm) :
    distU (act (swivel U i) (twice U 0 i j)) (extended U i j) ≤
      side U (-1) (step i) j + side U 1 (step i) j := by
  unfold swivel twice extended via
  rw [← act_mul,inv_mul_cancel_right,act_mul,zero_add,same,flipU,
    ← (outer U (step i) j).1,← (outer U (step i) j).2]
  exact short _ _ _

theorem long_way (i j : Arm) :
    distU (act (swivel U i) (twice U 0 i j)) (act (swivel U j) (twice U 0 j i)) ≤
    (side U (-1) (step i) j + side U 1 (step i) j) + (face U (-1) 0 i j + face U 2 0 i j) +
    (side U (-1) (step j) i + side U 1 (step j) i) := by
  apply (dist_tri _ (extended U j i) _).trans
  rw [flipU (extended U j i)]
  refine add_le_add ?_ (replace_edge U j i)
  exact (dist_tri _ (extended U i j) _).trans (add_le_add (replace_edge U i j) (outer_edge U i j))

abbrev TimeCost := ℤ → P → Arm → ℝ
abbrev SpaceCost := ℤ → P → Arm → Arm → ℝ

def outerSides (T : TimeCost) (i j : Arm) :=
  T (-1) (step i) j + T 1 (step i) j

def baseFaces (S : SpaceCost) (i j : Arm) :=
  S 0 0 i j + S 1 0 i j + S (-1) 0 i j + S 2 0 i j

def radial (T : TimeCost) (i : Arm) :=
  T 0 (step i) i + T (-1) 0 i + T 1 0 i

def corner (T : TimeCost) (S : SpaceCost) (i j : Arm) :=
  T 0 (step i) j + T 0 (step i + step j) i + T 0 (step i + step i) j +
    S 0 (step i) j i + S 1 (step i) j i

def triple (T : TimeCost) (S : SpaceCost) (i j k : Arm) :=
  T 0 (step i + step j) k + S 0 (step i) j k + S 1 (step i) j k

def row (T : TimeCost) (S : SpaceCost) (i : Arm) :=
  radial T i + (∑ j ∈ near i, corner T S i j) +
    1 / 2 * ∑ j ∈ near i, ∑ k ∈ across i j, triple T S i j k

def bill (T : TimeCost) (S : SpaceCost) :=
  (∑ i, T 0 0 i) + ((∑ i, row T S i) + ((∑ i, ∑ j ∈ near i, outerSides T i j) +
    1 / 2 * ∑ i, ∑ j ∈ near i, baseFaces S i j))

def timeSq : TimeCost := fun a p i ↦ side U a p i ^ 2

def spaceSq : SpaceCost := fun a p i j ↦ face U a p i j ^ 2

theorem edge_cost (i j : Arm) :
    bendBill (twice U 0) (swivel U) i j ≤ baseFaces (spaceSq U) i j +
      (outerSides (timeSq U) i j + outerSides (timeSq U) j i) := by
  unfold bendBill baseFaces outerSides timeSq spaceSq
  linarith only [(across_two U 0 i j).2, six (positiveU _ _) (long_way U i j)]

theorem edges_cost :
    1 / 2 * ∑ i, ∑ j ∈ near i, bendBill (twice U 0) (swivel U) i j ≤
      (∑ i, ∑ j ∈ near i, outerSides (timeSq U) i j) +
      1 / 2 * ∑ i, ∑ j ∈ near i, baseFaces (spaceSq U) i j := by
  have h := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := near i) fun j _ ↦ edge_cost U i j
  simp only [sum_add_distrib,reverse_sum (outerSides (timeSq U))] at h
  linarith only [h]

theorem corner_cost (i j : Arm) :
    distU (twice U 0 i j) (via U 0 i) ^ 2 +
      1 / 4 * distU (twice U 0 i j) (twice U 0 i i) ^ 2 ≤
      corner (timeSq U) (spaceSq U) i j := by
  rw [twice_side]
  unfold twice corner timeSq spaceSq
  rw [same,zero_add]
  linarith only [(four (positiveU _ _) (across_four U (step i) j i)).1]

theorem corners_cost (i : Arm) :
    (∑ j ∈ near i, distU (twice U 0 i j) (via U 0 i) ^ 2) +
      1 / 4 * ∑ j ∈ near i, distU (twice U 0 i j) (twice U 0 i i) ^ 2 ≤
      ∑ j ∈ near i, corner (timeSq U) (spaceSq U) i j := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ ↦ corner_cost U i j

theorem three_cost (i j k : Arm) :
    1 / 12 * distU (twice U 0 i j) (twice U 0 i k) ^ 2 ≤
    (timeSq U 0 (step i + step j) k + timeSq U 0 (step i + step k) j) / 4 +
      (spaceSq U 0 (step i) j k + spaceSq U 1 (step i) j k) / 2 := by
  unfold twice
  rw [same,zero_add]
  exact (four (positiveU _ _) (across_four U (step i) j k)).2

theorem triples_cost (i : Arm) :
    1 / 12 * (∑ j ∈ near i, ∑ k ∈ across i j, distU (twice U 0 i j) (twice U 0 i k) ^ 2) ≤
    1 / 2 * ∑ j ∈ near i, ∑ k ∈ across i j, triple (timeSq U) (spaceSq U) i j k := by
  have h := sum_le_sum (s := near i) fun j _ ↦
    sum_le_sum (s := across i j) fun k _ ↦ three_cost U i j k
  simp only [← mul_sum, ← sum_div, sum_add_distrib,
    around_reverse (fun j k ↦ timeSq U 0 (step i + step j) k) i] at h
  simp only [triple,sum_add_distrib]
  linarith only [h]

theorem row_cost (i : Arm) :
    rowBill (via U 0 i) (twice U 0 i i) (twice U 0 i) (swivel U i) i ≤
      row (timeSq U) (spaceSq U) i := by
  unfold rowBill row radial
  rw [twice_side U 0 i i, zero_add, (swivel_side U i).1,(swivel_side U i).2]
  have hc := corners_cost U i
  have ht := triples_cost U i
  unfold timeSq at hc ht ⊢
  linarith only [hc,ht]

/-- The path comparison uses only the listed time and space faces. -/
theorem face_comparison :
    energy (U.t 0 0) (via U 0) (fun i ↦ twice U 0 i i) (twice U 0) (swivel U) ≤
      bill (timeSq U) (spaceSq U) := by
  unfold energy bill
  refine add_le_add ?_ (add_le_add (sum_le_sum fun i _ ↦ row_cost U i) (edges_cost U))
  exact sum_le_sum fun i _ ↦ le_of_eq (congrArg (· ^ 2) (via_side U 0 i))

theorem local_cost (h : ‖∑ i, spin (via U 0 i)‖ ≤ 1 / 16) :
    108 / 5 ≤ bill (timeSq U) (spaceSq U) :=
  (su2_star _ _ _ _ _ h).trans (face_comparison U)

end
end Aperanton.TheLocalPlaquetteCostOfACollapsingWilsonStar4D
