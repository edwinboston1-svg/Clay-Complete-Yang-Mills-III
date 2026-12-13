/-
  Aperanton.RingIndexedChessboardAndOddSliceJointBound4D
  The reflection estimate for an arrangement of several functions indexed by a ring of positions
  along the axis `0`, and its instance for the odd slices. (UNB) is not proved; (A) is not
  proved; `hmgf` and `hoffB` are not proved.
-/
import Aperanton.MultiFunctionSlabChessboardJointBound4D

/-!
# The chessboard for several functions on a ring of positions, and the odd slices

WHY. Root 855 is the reflection estimate for an arrangement of several SLAB functions (a
function sits between two neighbouring hyperplanes of sites). A plaquette in the plane of the
axes `0` and `1` is a slab function along those two axes, and along the axes `2` and `3` it sits
ON a hyperplane of sites: there the library's estimate is the one of the odd slices (row `ES4`).
The joint bound for a set of plaquettes needs both, for several functions. This module proves
the estimate once, for a family indexed by a ring of `2 n'` positions, and reads the odd slices
from it.

WHAT THE MODULE HOLDS.

* `RIC1` (`ringArrangement_rp`). A family `Gf a U k`, `k` in a ring of `m' = 2 n'` positions,
  on a torus whose axis `0` has the side `2 n`: each function continuous, the first `n'`
  positions not reading the negative half, the site reflection sending the position `k` to
  `-k - 1`, and every turn of the ring realised by a shift of the axis `0`. The Wilson
  expectation of the product of the functions of an arrangement has the mirror inequality at
  every cut of the ring.
* `RIC2` (`ymExpect4D_multi_ring_chess_axis0`). With functions that are not negative: if for
  each kind `a` the expectation of the product over the whole ring is at most `w a ^ m'`, then
  for every arrangement `τ` the expectation of `∏ k, Gf (τ k) · k` is at most `∏ k, w (τ k)`.
* `RIC3` (`ymExpect4D_multi_odd_slice_chess_axis0`). THE ODD SLICES. On an axis of the side
  `2 n` with `n = 2 n'`: a finite family of slice functions with the hypotheses of row `ES4`.
  The ring is the `n` odd slices, the position `k` being the slice `2 k + 1`. If for each kind
  the expectation of the product over all odd slices is at most `w a ^ n`, then for every
  arrangement of kinds on the odd slices the expectation of the product is at most the product
  of the weights.

WHAT IT IS NOT. One axis. The sides whose half is odd are not covered by `RIC3` (a slice then
lies on the mirror plane). No bound of an all-ring total is in this module. It binds
`ymExpect4D`; it holds for every compact group and every coupling.
-/

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SiteReflectionSchwarz4D Aperanton.EvenSideChessboard4D
open Aperanton.MultiFunctionSlabChessboardJointBound4D

namespace Aperanton.RingIndexedChessboardAndOddSliceJointBound4D

noncomputable section

/-! ## Section 1. The half products of a family on a ring of positions -/

section HalfProducts

variable {G : Type*} {N : Fin 4 → ℕ}

/-- The product of the functions of an arrangement over the first `n'` positions of the ring. -/
def ringHalfProd {m' : ℕ} [NeZero m'] (n' : ℕ) {A : Type*}
    (Gf : A → (Link4D N → G) → ZMod m' → ℝ) (σ : ZMod m' → A) (U : Link4D N → G) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : ZMod m' ↦ k.val < n'), Gf (σ k) U k

theorem ringHalfProd_supp {m' : ℕ} [NeZero m'] (n n' : ℕ) {A : Type*}
    (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hsupp : ∀ a (k : ZMod m'), k.val < n' → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → Gf a U k = Gf a V k)
    (σ : ZMod m' → A) (U V : Link4D N → G)
    (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    ringHalfProd n' Gf σ U = ringHalfProd n' Gf σ V :=
  Finset.prod_congr rfl fun k hk ↦ hsupp (σ k) k (Finset.mem_filter.mp hk).2 U V hUV

theorem continuous_ringHalfProd [TopologicalSpace G] {m' : ℕ} [NeZero m'] (n' : ℕ)
    {A : Type*} (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hcont : ∀ a k, Continuous (fun U ↦ Gf a U k)) (σ : ZMod m' → A) :
    Continuous (ringHalfProd n' Gf σ) := by
  change Continuous fun U : Link4D N → G ↦
    ∏ k ∈ Finset.univ.filter (fun k : ZMod m' ↦ k.val < n'), Gf (σ k) U k
  exact continuous_finsetProd _ fun k _ ↦ hcont (σ k) k

variable [Group G]

theorem ringHalfProd_refl {m' : ℕ} [NeZero m'] (n' : ℕ) {A : Type*}
    (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hrefl : ∀ a U k, Gf a (reflLinkConfig0 U) k = Gf a U (-k - 1))
    (σ : ZMod m' → A) (U : Link4D N → G) :
    ringHalfProd n' Gf σ (reflLinkConfig0 U) =
      ∏ k ∈ Finset.univ.filter (fun k : ZMod m' ↦ k.val < n'), Gf (σ k) U (-k - 1) :=
  Finset.prod_congr rfl fun k _ ↦ hrefl (σ k) U k

theorem ring_full_eq_refl_mul {m' n' : ℕ} [NeZero m'] (hm' : m' = 2 * n') {A : Type*}
    (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hrefl : ∀ a U k, Gf a (reflLinkConfig0 U) k = Gf a U (-k - 1))
    (τ : ZMod m' → A) (U : Link4D N → G) :
    ∏ k : ZMod m', Gf (τ k) U k =
      ringHalfProd n' Gf (fun k ↦ τ (-k - 1)) (reflLinkConfig0 U) * ringHalfProd n' Gf τ U := by
  rw [ringHalfProd_refl n' Gf hrefl (fun k ↦ τ (-k - 1)) U, mul_comm]
  exact prod_split_halves hm' (fun k ↦ Gf (τ k) U k)

theorem ring_full_otherRefl_eq {m' n' : ℕ} [NeZero m'] (hm' : m' = 2 * n') {A : Type*}
    (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hrefl : ∀ a U k, Gf a (reflLinkConfig0 U) k = Gf a U (-k - 1))
    (τ : ZMod m' → A) (U : Link4D N → G) :
    ∏ k : ZMod m', Gf (otherRefl n' 0 τ k) U k =
      ringHalfProd n' Gf (fun k ↦ τ (-k - 1)) (reflLinkConfig0 U) *
        ringHalfProd n' Gf (fun k ↦ τ (-k - 1)) U := by
  rw [ringHalfProd_refl n' Gf hrefl (fun k ↦ τ (-k - 1)) U, mul_comm,
    prod_split_halves hm' (fun k ↦ Gf (otherRefl n' 0 τ k) U k)]
  congr 1
  · exact Finset.prod_congr rfl fun k hk ↦ by
      rw [otherRefl_zero_of_lt n' τ (Finset.mem_filter.mp hk).2]
  · exact Finset.prod_congr rfl fun k hk ↦ by
      rw [otherRefl_zero_mirror_of_lt hm' τ (Finset.mem_filter.mp hk).2]

theorem ring_full_keepRefl_eq {m' n' : ℕ} [NeZero m'] (hm' : m' = 2 * n') {A : Type*}
    (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hrefl : ∀ a U k, Gf a (reflLinkConfig0 U) k = Gf a U (-k - 1))
    (τ : ZMod m' → A) (U : Link4D N → G) :
    ∏ k : ZMod m', Gf (keepRefl n' 0 τ k) U k =
      ringHalfProd n' Gf τ (reflLinkConfig0 U) * ringHalfProd n' Gf τ U := by
  rw [ringHalfProd_refl n' Gf hrefl τ U, mul_comm,
    prod_split_halves hm' (fun k ↦ Gf (keepRefl n' 0 τ k) U k)]
  congr 1
  · exact Finset.prod_congr rfl fun k hk ↦ by
      rw [keepRefl_zero_of_lt n' τ (Finset.mem_filter.mp hk).2]
  · exact Finset.prod_congr rfl fun k hk ↦ by
      rw [keepRefl_zero_mirror_of_lt hm' τ (Finset.mem_filter.mp hk).2]

end HalfProducts

/-! ## Section 2 (`RIC1`, `RIC2`). The mirror inequality and the chessboard on a ring -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The Wilson expectation of the product of the functions of an arrangement of kinds on a ring
    of positions. -/
def ringArrangement (s : G → ℝ) (β : ℝ) {m' : ℕ} [NeZero m'] {A : Type*}
    (Gf : A → (Link4D N → G) → ZMod m' → ℝ) (τ : ZMod m' → A) : ℝ :=
  ymExpect4D G s β N (fun U ↦ ∏ k : ZMod m', Gf (τ k) U k)

/-- The expectation of an arrangement does not change when the arrangement is turned around the
    ring. -/
theorem ringArrangement_shift (s : G → ℝ) (β : ℝ) {m' : ℕ} [NeZero m'] {A : Type*}
    (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hshift : ∀ c : ZMod m', ∃ j : ℤ, ∀ a U k, Gf a (shift0Conf j U) k = Gf a U (k + c))
    (τ : ZMod m' → A) (c : ZMod m') :
    ringArrangement s β Gf (fun k ↦ τ (k - c)) = ringArrangement s β Gf τ := by
  obtain ⟨j, hj⟩ := hshift c
  unfold ringArrangement
  rw [← ymExpect4D_shift0Conf G s β N j (fun U ↦ ∏ k : ZMod m', Gf (τ k) U k)]
  refine congrArg (ymExpect4D G s β N) (funext fun U ↦ ?_)
  symm
  calc ∏ k : ZMod m', Gf (τ k) (shift0Conf j U) k
      = ∏ k : ZMod m', Gf (τ k) U (k + c) := Finset.prod_congr rfl fun k _ ↦ hj _ U k
    _ = ∏ k : ZMod m', Gf (τ (k - c)) U k :=
        Fintype.prod_equiv (Equiv.addRight c) _ _ fun k ↦ by
          change Gf (τ k) U (k + c) = Gf (τ (k + c - c)) U (k + c)
          rw [add_sub_cancel_right]

/-- The mirror inequality of an arrangement at the cut `0` of the ring. -/
theorem ringArrangement_rp_zero {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {m' n' : ℕ} [NeZero m'] (hm' : m' = 2 * n')
    {A : Type*} (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hcont : ∀ a k, Continuous (fun U ↦ Gf a U k))
    (hsupp : ∀ a (k : ZMod m'), k.val < n' → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → Gf a U k = Gf a V k)
    (hrefl : ∀ a U k, Gf a (reflLinkConfig0 U) k = Gf a U (-k - 1))
    (τ : ZMod m' → A) :
    ringArrangement s β Gf τ ^ 2 ≤
      ringArrangement s β Gf (keepRefl n' 0 τ) * ringArrangement s β Gf (otherRefl n' 0 τ) := by
  have hSch := site_refl_schwarz hN0 hn hs hs_conj hs_inv β
    (continuous_ringHalfProd n' Gf hcont fun k ↦ τ (-k - 1))
    (continuous_ringHalfProd n' Gf hcont τ)
    (ringHalfProd_supp n n' Gf hsupp fun k ↦ τ (-k - 1)) (ringHalfProd_supp n n' Gf hsupp τ)
  have e1 : (fun U : Link4D N → G ↦ ∏ k : ZMod m', Gf (τ k) U k) = fun U ↦
      ringHalfProd n' Gf (fun k ↦ τ (-k - 1)) (reflLinkConfig0 U) * ringHalfProd n' Gf τ U :=
    funext fun U ↦ ring_full_eq_refl_mul hm' Gf hrefl τ U
  have e2 : (fun U : Link4D N → G ↦ ∏ k : ZMod m', Gf (otherRefl n' 0 τ k) U k) = fun U ↦
      ringHalfProd n' Gf (fun k ↦ τ (-k - 1)) (reflLinkConfig0 U) *
        ringHalfProd n' Gf (fun k ↦ τ (-k - 1)) U :=
    funext fun U ↦ ring_full_otherRefl_eq hm' Gf hrefl τ U
  have e3 : (fun U : Link4D N → G ↦ ∏ k : ZMod m', Gf (keepRefl n' 0 τ k) U k) = fun U ↦
      ringHalfProd n' Gf τ (reflLinkConfig0 U) * ringHalfProd n' Gf τ U :=
    funext fun U ↦ ring_full_keepRefl_eq hm' Gf hrefl τ U
  unfold ringArrangement
  rw [e1, e2, e3]
  exact hSch.trans (le_of_eq (mul_comm _ _))

/-- **`RIC1` (`ringArrangement_rp`).** The mirror inequality of an arrangement at every cut of
    the ring. -/
theorem ringArrangement_rp {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {m' n' : ℕ} [NeZero m'] (hm' : m' = 2 * n')
    {A : Type*} (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hcont : ∀ a k, Continuous (fun U ↦ Gf a U k))
    (hsupp : ∀ a (k : ZMod m'), k.val < n' → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → Gf a U k = Gf a V k)
    (hrefl : ∀ a U k, Gf a (reflLinkConfig0 U) k = Gf a U (-k - 1))
    (hshift : ∀ c : ZMod m', ∃ j : ℤ, ∀ a U k, Gf a (shift0Conf j U) k = Gf a U (k + c))
    (c : ZMod m') (τ : ZMod m' → A) :
    ringArrangement s β Gf τ ^ 2 ≤
      ringArrangement s β Gf (keepRefl n' c τ) * ringArrangement s β Gf (otherRefl n' c τ) := by
  have h0 := ringArrangement_rp_zero hN0 hn hs hs_conj hs_inv β hm' Gf hcont hsupp hrefl
    (fun k ↦ τ (k + c))
  have hk : keepRefl n' 0 (fun k ↦ τ (k + c)) = fun k ↦ keepRefl n' c τ (k - (-c)) := by
    funext t
    change (if (t - 0).val < n' then τ (t + c) else τ (2 * 0 - 1 - t + c)) =
      (if (t - (-c) - c).val < n' then τ (t - (-c)) else τ (2 * c - 1 - (t - (-c))))
    have e1 : t - (-c) - c = t - 0 := by ring
    have e2 : t - (-c) = t + c := by ring
    have e3 : 2 * c - 1 - (t + c) = 2 * 0 - 1 - t + c := by ring
    rw [e1, e2, e3]
  have ho : otherRefl n' 0 (fun k ↦ τ (k + c)) = fun k ↦ otherRefl n' c τ (k - (-c)) := by
    funext t
    change (if (t - 0).val < n' then τ (2 * 0 - 1 - t + c) else τ (t + c)) =
      (if (t - (-c) - c).val < n' then τ (2 * c - 1 - (t - (-c))) else τ (t - (-c)))
    have e1 : t - (-c) - c = t - 0 := by ring
    have e2 : t - (-c) = t + c := by ring
    have e3 : 2 * c - 1 - (t + c) = 2 * 0 - 1 - t + c := by ring
    rw [e1, e2, e3]
  have hτ : (fun k ↦ τ (k + c)) = fun k ↦ τ (k - (-c)) :=
    funext fun k ↦ by rw [sub_neg_eq_add]
  rw [hk, ho, ringArrangement_shift s β Gf hshift (keepRefl n' c τ) (-c),
    ringArrangement_shift s β Gf hshift (otherRefl n' c τ) (-c), hτ,
    ringArrangement_shift s β Gf hshift τ (-c)] at h0
  exact h0

/-- **`RIC2` (`ymExpect4D_multi_ring_chess_axis0`).** The chessboard for several functions on a
    ring of `m' = 2 n'` positions along the axis `0`. -/
theorem ymExpect4D_multi_ring_chess_axis0 {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {s : G → ℝ} (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {m' n' : ℕ} [NeZero m'] (hm' : m' = 2 * n')
    {A : Type*} [Finite A] (Gf : A → (Link4D N → G) → ZMod m' → ℝ)
    (hcont : ∀ a k, Continuous (fun U ↦ Gf a U k)) (hnn : ∀ a U k, 0 ≤ Gf a U k)
    (hsupp : ∀ a (k : ZMod m'), k.val < n' → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) → Gf a U k = Gf a V k)
    (hrefl : ∀ a U k, Gf a (reflLinkConfig0 U) k = Gf a U (-k - 1))
    (hshift : ∀ c : ZMod m', ∃ j : ℤ, ∀ a U k, Gf a (shift0Conf j U) k = Gf a U (k + c))
    (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hconst : ∀ a, ymExpect4D G s β N (fun U ↦ ∏ k : ZMod m', Gf a U k) ≤ w a ^ m')
    (τ : ZMod m' → A) :
    ymExpect4D G s β N (fun U ↦ ∏ k : ZMod m', Gf (τ k) U k) ≤ ∏ k : ZMod m', w (τ k) :=
  arrangement_le_prod_of_reflection_positive hm' (ringArrangement s β Gf)
    (fun _ ↦ ymExpect4D_nonneg G hs β N fun U ↦ Finset.prod_nonneg fun k _ ↦ hnn _ U k)
    (fun c σ ↦ ringArrangement_rp hN0 hn hs hs_conj hs_inv β hm' Gf hcont hsupp hrefl
      hshift c σ)
    w hw hconst τ

end Lattice

/-! ## Section 3 (`RIC3`). The odd slices -/

/-- The mirror image of the odd slice of the position `k`. -/
theorem oddPos_neg {n M : ℕ} [NeZero n] (hM : M = 2 * n) (k : ZMod n) :
    ((2 * (-k - 1).val + 1 : ℕ) : ZMod M) = -((2 * k.val + 1 : ℕ) : ZMod M) := by
  have hk := ZMod.val_lt k
  rw [neg_sub_one_val]
  have hsum : 2 * (n - 1 - k.val) + 1 + (2 * k.val + 1) = M := by omega
  have h0 : ((2 * (n - 1 - k.val) + 1 : ℕ) : ZMod M) + ((2 * k.val + 1 : ℕ) : ZMod M) = 0 := by
    rw [← Nat.cast_add, hsum, ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left h0

/-- The odd slice of the position `k + c` is the odd slice of `k` shifted by `2 c`. -/
theorem oddPos_add {n M : ℕ} [NeZero n] (hM : M = 2 * n) (k c : ZMod n) :
    ((2 * (k + c).val + 1 : ℕ) : ZMod M) =
      ((2 * k.val + 1 : ℕ) : ZMod M) + (((2 * c.val : ℕ) : ℤ) : ZMod M) := by
  have h1 : 2 * ((k.val + c.val) % n) = (2 * (k.val + c.val)) % M := by
    rw [hM, Nat.mul_mod_mul_left]
  rw [ZMod.val_add, Int.cast_natCast, Nat.cast_add, Nat.cast_one, h1, ZMod.natCast_mod]
  push_cast
  ring

section OddSlices

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- **`RIC3` (`ymExpect4D_multi_odd_slice_chess_axis0`).** THE CHESSBOARD OF THE ODD SLICES FOR
    SEVERAL FUNCTIONS. On a torus whose axis `0` has the side `2 n` with `n = 2 n'`: a finite
    family of slice functions with the hypotheses of row `ES4`. If for each kind `a` the
    expectation of the product of its copies on all `n` odd slices is at most `w a ^ n`, then for
    every arrangement `τ` of kinds on the odd slices the expectation of the product is at most
    `∏ k, w (τ k)`. -/
theorem ymExpect4D_multi_odd_slice_chess_axis0 {n n' : ℕ} [NeZero n] (hN0 : N 0 = 2 * n)
    (hn : 0 < n) (hnn' : n = 2 * n') {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {A : Type*} [Finite A] (g : A → (Link4D N → G) → ZMod (N 0) → ℝ)
    (hg_cont : ∀ a t, Continuous (fun U ↦ g a U t)) (hg_nn : ∀ a U t, 0 ≤ g a U t)
    (hg_supp : ∀ a (t : ℕ), t ≤ n → ∀ U V : Link4D N → G,
      (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      g a U (t : ZMod (N 0)) = g a V (t : ZMod (N 0)))
    (hg_refl : ∀ a U t, g a (reflLinkConfig0 U) t = g a U (-t))
    (hg_shift : ∀ a U (j : ℤ) t, g a (shift0Conf j U) t = g a U (t + (j : ZMod (N 0))))
    (w : A → ℝ) (hw : ∀ a, 0 < w a)
    (hconst : ∀ a, ymExpect4D G s β N
      (fun U ↦ ∏ k : ZMod n, g a U ((2 * k.val + 1 : ℕ) : ZMod (N 0))) ≤ w a ^ n)
    (τ : ZMod n → A) :
    ymExpect4D G s β N
        (fun U ↦ ∏ k : ZMod n, g (τ k) U ((2 * k.val + 1 : ℕ) : ZMod (N 0))) ≤
      ∏ k : ZMod n, w (τ k) :=
  ymExpect4D_multi_ring_chess_axis0 hN0 hn hs hs_conj hs_inv β hnn'
    (fun a U (k : ZMod n) ↦ g a U ((2 * k.val + 1 : ℕ) : ZMod (N 0)))
    (fun a _ ↦ hg_cont a _) (fun a U _ ↦ hg_nn a U _)
    (fun a k hk U V hUV ↦ hg_supp a (2 * k.val + 1) (by omega) U V hUV)
    (fun a U k ↦ by rw [hg_refl, oddPos_neg hN0 k])
    (fun c ↦ ⟨((2 * c.val : ℕ) : ℤ), fun a U k ↦ by rw [hg_shift, oddPos_add hN0 k c]⟩)
    w hw hconst τ

end OddSlices

end

end Aperanton.RingIndexedChessboardAndOddSliceJointBound4D
