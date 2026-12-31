/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D

/-!
# Cancellation between the four arcs and the Wilson contact

Subtract h at each end of each arc. This changes neither the alternating
sum B nor the fact that cross moments of different arcs equal those of
their two-slice projections. Write g for the projected remainder on
one arc. Site reflection on the two diameters of the long circle gives

    E_full[B²] ≤ 4 E_full[g²].

Use the change of density D on the two cuts before estimating the
contact Y from root 2781. This transfers the entire positive term to
the short circle. The new contact is Y − g². At h = 0 the square of
the conditional mean disappears and the conditional second moment
remains. The surplus in the reflection inequality is subtracted exactly.

Put a = A(t), w = a log²(a), u = aw / t², p = u g² and
x = u (Y − g² − z). At each pair of cuts take the largest l in [0,1]
with 2 l p + (l x)² ≤ a. The same l multiplies both contributions
to p − D x. The pinned square is formed from D + l x. At every side
the common part costs at most four in units of w Q. The rest is the
signed mean of (1 − l)(p − D x), supported on 2p + x² > a.
-/

namespace Aperanton.WilsonArcBalance
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D Aperanton.ContinuumRungBridge4D
open Aperanton.SlabTwoSliceReduction4D Aperanton.WilsonPinnedArcs
open Aperanton.CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D
open Aperanton.TraceRung (slice4)
open Aperanton.SiteReflectionSchwarz4D (not_isNegHalfLink_of_time)
open Aperanton.SlabPolynomialAlgebra4D (shift0Conf_reflLinkConfig0)
open private arc_ct arc_loc_at from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D
open Finset
noncomputable section
set_option autoImplicit false
local notation "G" => SU2Group
local notation "R" => su2FundRep
local notation "χ" => charPlaq G R
local notation "E" => ymExpect4D G χ
variable (N : ℕ) [NeZero N]
local notation "M" => slice4 N
local notation "H" => (2 * N)
local notation "L" => (2 * (2 * N))
local notation "P" => cons4 H M
local notation "Q" => cons4 L M

/-- The centered arc with the same one-slice observable subtracted at both ends. -/
def adjusted (t : ℝ) (h : (Link3D M → G) → ℝ) (i : ℕ) (U : Link4D Q → G) :=
  arc N t (centre N t) L i U - h (sliceAt ((i * N : ℕ) : ZMod L) U) -
    h (sliceAt (((i + 1) * N : ℕ) : ZMod L) U)

theorem adjusted_ct (t : ℝ) (h : (Link3D M → G) → ℝ) (hc : Continuous h) (i : ℕ) :
    Continuous (adjusted N t h i) := by
  unfold adjusted
  exact ((arc_ct N t (centre N t) L i).sub (hc.comp (continuous_sliceAt _))).sub
    (hc.comp (continuous_sliceAt _))

private theorem adjusted_support (t : ℝ) (h : (Link3D M → G) → ℝ) (i : ℕ) (hi : i ≤ 1)
    (U V : Link4D Q → G) (hv : ∀ e : Link4D Q, ¬ isNegHalfLink H e → U e = V e) :
    adjusted N t h i U = adjusted N t h i V := by
  have hL : Q 0 = 2 * H := rfl
  have hi' : i * N ≤ N := by simpa only [one_mul] using Nat.mul_le_mul_right N hi
  have hs (e : Link4D Q) (he : slabClosed ((i * N : ℕ) : ZMod L) N e) : U e = V e := by
    apply hv
    obtain ⟨k,hk,heq,htl⟩ : ∃ k : ℕ, k ≤ N ∧ linkTime e = (↑(i * N) : ZMod L) + ↑k ∧
        (e.2 = 0 → k < N) := by
      rcases he with ⟨_,k,hk,heq⟩|⟨hne,k,hk,heq⟩
      · exact ⟨k,hk.le,heq,fun _ ↦ hk⟩
      · exact ⟨k,by omega,heq,fun h₀ ↦ (hne h₀).elim⟩
    apply not_isNegHalfLink_of_time hL (NeZero.pos _) (m := ((i * N + k : ℕ) : ℤ))
      (by omega) (by omega)
    · rw [Int.cast_natCast, Nat.cast_add]
      exact heq
    · intro h₀
      have := htl h₀
      omega
  have hw (k : ℕ) (hk : k ≤ N) :
      sliceAt ((i * N + k : ℕ) : ZMod L) U = sliceAt ((i * N + k : ℕ) : ZMod L) V := by
    funext e
    exact hs _ ((slabClosed_spatial _ _ _ e.1 e.2).mpr ⟨k, by omega, Nat.cast_add _ _⟩)
  have h₀ : sliceAt ((i * N : ℕ) : ZMod L) U = sliceAt ((i * N : ℕ) : ZMod L) V :=
    hw 0 (Nat.zero_le N)
  unfold adjusted
  rw [arc_loc_at N t (centre N t) L i U V hs, Nat.succ_mul i N, hw N le_rfl, h₀]

private theorem adjusted_reflected (t : ℝ) (h : (Link3D M → G) → ℝ) (i j : ℕ) (hij : i + j = 3)
    (U : Link4D Q → G) :
    adjusted N t h i (reflLinkConfig0 U) = adjusted N t h j U := by
  have neg (p q : ℕ) (hpq : p + q = 4) :
      -((p * N : ℕ) : ZMod L) = ((q * N : ℕ) : ZMod L) := by
    apply neg_eq_of_add_eq_zero_right
    rw [← Nat.cast_add, ← Nat.add_mul, hpq, show 4 * N = L by omega,
      ZMod.natCast_self]
  have h₀ := neg i (j + 1) (by omega)
  have h₁ := neg (i + 1) j (by omega)
  have hr (k : ℕ) : lay G R t L M (k : ZMod L) (reflLinkConfig0 U) =
      lay G R t L M (-1 + -(k : ZMod L)) U := by
    have he := lay_shift0Conf G R t (k : ℤ) (0 : ZMod L) (reflLinkConfig0 U)
    rw [zero_add,Int.cast_natCast,shift0Conf_reflLinkConfig0,lay_reflLinkConfig0,
      lay_shift0Conf,Int.cast_neg,Int.cast_natCast] at he
    exact he.symm
  have ha : arc N t (centre N t) L i (reflLinkConfig0 U) = arc N t (centre N t) L j U := by
    unfold arc
    refine congrArg (· - centre N t) ?_
    conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.mp hk
    rw [← Nat.cast_add, hr, Nat.cast_add, neg_add, h₀, Nat.succ_mul j N, Nat.cast_add,
      Nat.cast_sub (by omega : k ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    congr 1
    ring
  unfold adjusted
  rw [ha, sliceAt_reflLinkConfig0, sliceAt_reflLinkConfig0, h₀, h₁, sub_right_comm]

/-- Reflection in slice zero takes the first pair of arcs to the last pair in reverse order. -/
theorem reflect_adjacent (t : ℝ) (h : (Link3D M → G) → ℝ) (hc : Continuous h) (a : ℝ) :
    0 ≤ E t Q (fun U ↦ (adjusted N t h 0 U + a * adjusted N t h 1 U) *
      (adjusted N t h 3 U + a * adjusted N t h 2 U)) := by
  let f (U : Link4D Q → G) := adjusted N t h 0 U + a * adjusted N t h 1 U
  have cf : Continuous f :=
    (adjusted_ct N t h hc 0).add (continuous_const.mul (adjusted_ct N t h hc 1))
  have hf (U V : Link4D Q → G) (hv : ∀ e, ¬ isNegHalfLink H e → U e = V e) :
      f U = f V := by
    unfold f
    rw [adjusted_support N t h 0 (by decide) U V hv, adjusted_support N t h 1 le_rfl U V hv]
  have hp := ymExpect4D_site_reflection_positive G (show Q 0 = 2 * H from rfl)
    (NeZero.pos H) (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R) t cf hf
  unfold f at hp
  simp only [adjusted_reflected N t h 0 3 rfl, adjusted_reflected N t h 1 2 rfl,
    mul_comm (_ + a * adjusted N t h 2 _) (_ + a * adjusted N t h 1 _)] at hp
  exact hp

open private project_right separate read raw edge proj_ct delta_cont
  response_cont seam_second captured_le from
  Aperanton.TheSignedWilsonActionIncrementThroughFourArcsAndTheirPinnedCovariance4D
open Aperanton.SecondMomentOfTheWilsonSeamProjectedOntoTheTwoCutsOfASlab4D
  (cuts contrast_integral)
open Aperanton.TheEarlyWilsonRiseAndTheCostOfBoundingTheShiftedSum4D (slope)
open Aperanton.SignedCovarianceOnShortIntervalsAtTheCorrectedWilsonCrossings4D
  (weightedShift)
open Aperanton.UVMultiscalePolymerDescent4D (scaleBox4D)
open Aperanton.WilsonSmallSlope (factor)
local notation "Ω" k:max => (Link4D (cons4 k M) → G)
local notation "Ξ" => (Link3D M → G)
local notation "A" => swapDefect4D G χ
local notation "W" => su2GaugeCarrier

section Endpoint

variable (t : ℝ) (h : (Link3D (slice4 N) → G) → ℝ)

private def ends (i : ℕ) (U : Ω L) :=
  h (sliceAt ((i * N : ℕ) : ZMod L) U) + h (sliceAt (((i + 1) * N : ℕ) : ZMod L) U)

omit [NeZero N] in
private theorem ends_ct (hc : Continuous h) (i : ℕ) : Continuous (ends N h i) :=
  (hc.comp (continuous_sliceAt _)).add (hc.comp (continuous_sliceAt _))

omit [NeZero N] in
private theorem ends_local (i : ℕ) (U V : Ω L)
    (hf : ∀ e, slabClosed ((i * N : ℕ) : ZMod L) N e → U e = V e) :
    ends N h i U = ends N h i V := by
  unfold ends
  refine congrArg₂ (fun x y ↦ h x + h y) ?_ ?_
  · funext e
    exact hf _ ((slabClosed_spatial _ _ _ e.1 e.2).mpr ⟨0, by omega, by simp⟩)
  · funext e
    exact hf _ ((slabClosed_spatial _ _ _ e.1 e.2).mpr
      ⟨N, by omega, by rw [Nat.succ_mul i, Nat.cast_add]⟩)

variable (hc : Continuous h)

private def ep (i : ℕ) (hc : Continuous h) : C(Ω L, ℝ) :=
  ⟨ends N h i, ends_ct N h hc i⟩

private def sample (i : ℕ) (hc : Continuous h) : C(Ω L, ℝ) :=
  ⟨adjusted N t h i, adjusted_ct N t h hc i⟩

private def remC (i : ℕ) (hc : Continuous h) : C(Ω L, ℝ) :=
  ⟨remainder N t h i, ((proj_ct N t (centre N t) L i).sub
    (hc.comp (continuous_sliceAt _))).sub (hc.comp (continuous_sliceAt _))⟩

private theorem vMix (i j : ℕ) (hi : (i + 1) * N ≤ L) (hj : (j + 1) * N ≤ L)
    (hne : i ≠ j) :
    read N t L (ep N h i hc * raw N t (centre N t) L j) =
      read N t L (ep N h i hc * edge N t (centre N t) L j) :=
  project_right N t (centre N t) L (by omega) j (ends_ct N h hc i)
    (fun U V hv ↦ ends_local N h i U V fun e he ↦
      hv e (separate N L i j hi hj hne e he))

private theorem vCross (i j : ℕ) (hi : (i + 1) * N ≤ L) (hj : (j + 1) * N ≤ L)
    (hne : i ≠ j) :
    read N t L (sample N t h i hc * sample N t h j hc) =
      read N t L (remC N t h i hc * remC N t h j hc) := by
  have e (p : ℕ) : sample N t h p hc = raw N t (centre N t) L p - ep N h p hc := by
    ext U
    exact sub_sub (arc N t (centre N t) L p U) (h (sliceAt ((p * N : ℕ) : ZMod L) U))
      (h (sliceAt (((p + 1) * N : ℕ) : ZMod L) U))
  have f (p : ℕ) : remC N t h p hc = edge N t (centre N t) L p - ep N h p hc := by
    ext U
    exact sub_sub (proj N t (centre N t) L p U) (h (sliceAt ((p * N : ℕ) : ZMod L) U))
      (h (sliceAt (((p + 1) * N : ℕ) : ZMod L) U))
  have v : read N t L (raw N t (centre N t) L i * raw N t (centre N t) L j) =
      read N t L (edge N t (centre N t) L i * edge N t (centre N t) L j) :=
    cross N t (centre N t) L (by omega) i j hi hj hne
  simp only [e, f, sub_mul, mul_sub, map_sub, v, vMix N t h hc i j hi hj hne,
    mul_comm (raw N t (centre N t) L i) (ep N h j hc),
    mul_comm (edge N t (centre N t) L i) (ep N h j hc), vMix N t h hc j i hj hi hne.symm]

private theorem vTranslate (i : ℕ) :
    read N t L (remC N t h i hc ^ 2) = read N t L (remC N t h 0 hc ^ 2) := by
  change E t Q (fun U ↦ remainder N t h i U ^ 2) = E t Q (fun U ↦ remainder N t h 0 U ^ 2)
  rw [← ymExpect4D_shift0Conf G χ t Q (↑(i * N) : ℤ) (fun U ↦ remainder N t h 0 U ^ 2)]
  refine congrArg (E t Q) ?_
  funext U
  simp only [remainder, proj, sliceAt_shift0Conf, zero_mul, Nat.cast_zero, zero_add, one_mul,
    Int.cast_natCast, add_mul, Nat.cast_add, add_comm (N : ZMod L)]

private theorem vShift (i : ℕ) (U : Ω L) :
    adjusted N t h i (shift0Conf (N : ℤ) U) = adjusted N t h (i + 1) U := by
  have e (j : ℕ) :
      sliceAt ((j * N : ℕ) : ZMod L) (shift0Conf (N : ℤ) U) =
        sliceAt (((j + 1) * N : ℕ) : ZMod L) U := by
    rw [sliceAt_shift0Conf, Int.cast_natCast, Nat.succ_mul j, Nat.cast_add]
  unfold adjusted arc
  rw [e, e]
  simp only [lay_shift0Conf, Int.cast_natCast, Nat.succ_mul i, Nat.cast_add, add_right_comm
    ((i * N : ℕ) : ZMod L) _ (N : ZMod L)]

private theorem vWrap (U : Ω L) : adjusted N t h 4 U = adjusted N t h 0 U := by
  have e : ((4 * N : ℕ) : ZMod L) = 0 := by
    rw [show 4 * N = L by omega, ZMod.natCast_self]
  unfold adjusted arc
  rw [Nat.succ_mul 4, Nat.cast_add, e]
  simp

private theorem vShiftTest (a : ℝ) :
    E t Q (fun U ↦ (adjusted N t h 1 U + a * adjusted N t h 2 U) *
      (adjusted N t h 0 U + a * adjusted N t h 3 U)) =
    E t Q (fun U ↦ (adjusted N t h 0 U + a * adjusted N t h 1 U) *
      (adjusted N t h 3 U + a * adjusted N t h 2 U)) := by
  refine Eq.trans ?_ (ymExpect4D_shift0Conf G χ t Q (N : ℤ) _)
  refine congrArg (E t Q) ?_
  funext U
  rw [vShift, vShift, vShift, vShift, vWrap]

private theorem vFour {T : Type*} [CommRing T] [Algebra ℝ T] (m : T →ₗ[ℝ] ℝ)
    (a b c d x y z w : T)
    (ab : m (a * b) = m (x * y)) (ac : m (a * c) = m (x * z)) (ad : m (a * d) = m (x * w))
    (bc : m (b * c) = m (y * z)) (bd : m (b * d) = m (y * w)) (cd : m (c * d) = m (z * w))
    (yy : m (y ^ 2) = m (x ^ 2)) (zz : m (z ^ 2) = m (x ^ 2)) (ww : m (w ^ 2) = m (x ^ 2))
    (p : 0 ≤ m ((a + b) * (d + c))) (q : 0 ≤ m ((b + c) * (a + d)))
    (r : 0 ≤ m ((a - b) * (d - c))) (s : 0 ≤ m ((b - c) * (a - d))) :
    m ((x - y + z - w) ^ 2) ≤ 4 * m (x ^ 2) := by
  have e : (x - y + z - w) ^ 2 = (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) -
      ((x * y + y * z + z * w + x * w) + (x * y + y * z + z * w + x * w)) +
      ((x * z + y * w) + (x * z + y * w)) := by ring
  rw [e]
  simp only [map_add, map_sub, yy, zz, ww]
  simp only [add_mul, sub_mul, mul_add, mul_sub, map_add, map_sub,
    mul_comm b a, mul_comm c a, ab, ac, ad, bc, bd, cd] at p q r s
  linear_combination p / 2 + q / 2 + 3 * r / 2 + 3 * s / 2

/-- Reflection on the two diameters bounds the alternating energy by
four times the energy of one arc after subtracting any endpoint field. -/
theorem cycle_bound (hc : Continuous h) :
    E t Q (fun U ↦ cycle N t U ^ 2) ≤ 4 * E t Q (fun U ↦ remainder N t h 0 U ^ 2) := by
  have rp (a : ℝ) :
      0 ≤ E t Q (fun U ↦ (adjusted N t h 1 U + a * adjusted N t h 2 U) *
        (adjusted N t h 0 U + a * adjusted N t h 3 U)) := by
    rw [vShiftTest]
    exact reflect_adjacent N t h hc a
  have p := reflect_adjacent N t h hc 1
  have q := rp 1
  have r := reflect_adjacent N t h hc (-1)
  have s := rp (-1)
  simp only [one_mul] at p q
  simp only [neg_one_mul, ← sub_eq_add_neg] at r s
  have v := vFour (read N t L) _ _ _ _ _ _ _ _
    (vCross N t h hc 0 1 (by omega) (by omega) (by decide))
    (vCross N t h hc 0 2 (by omega) (by omega) (by decide))
    (vCross N t h hc 0 3 (by omega) (by omega) (by decide))
    (vCross N t h hc 1 2 (by omega) (by omega) (by decide))
    (vCross N t h hc 1 3 (by omega) (by omega) (by decide))
    (vCross N t h hc 2 3 (by omega) (by omega) (by decide))
    (vTranslate N t h hc 1) (vTranslate N t h hc 2) (vTranslate N t h hc 3) p q r s
  simp_rw [cycle_eq N t h]
  exact v

end Endpoint

/-- Square remaining in a single short-box arc after removing both endpoint energies. -/
def energy (t : ℝ) (h : Ξ → ℝ) (U : Ω H) :=
  (face N t (centre N t) (cuts M (N - 1) H U).1 (cuts M (N - 1) H U).2 -
    h (cuts M (N - 1) H U).1 - h (cuts M (N - 1) H U).2) ^ 2

private def twoEnds (t : ℝ) (h : Ξ → ℝ) (p : Ξ × Ξ) :=
  (face N t (centre N t) p.1 p.2 - h p.1 - h p.2) ^ 2

private theorem twoEnds_cont (t : ℝ) {h : Ξ → ℝ} (hc : Continuous h) :
    Continuous (twoEnds N t h) := by
  have hφ : Continuous (fun p : Ξ × Ξ ↦ face N t (centre N t) p.1 p.2) :=
    continuous_slabTwoSliceFn G (continuous_charPlaq G R) t (0 : ZMod H) N
      (arc_ct N t (centre N t) H 0)
  exact ((hφ.sub (hc.comp continuous_fst)).sub (hc.comp continuous_snd)).pow 2

private theorem energy_cont (t : ℝ) {h : Ξ → ℝ} (hc : Continuous h) :
    Continuous (energy N t h) :=
  (twoEnds_cont N t hc).comp' ((continuous_sliceAt 0).prodMk (continuous_sliceAt _))

private theorem crossing (t : ℝ) {h : Ξ → ℝ} (hc : Continuous h) :
    E t P (fun U ↦ delta N t U * energy N t h U) =
      E t Q (fun U ↦ remainder N t h 0 U ^ 2) - E t P (energy N t h) := by
  have hn := NeZero.pos N
  have hd := contrast_integral W t M (N - 1) H (by omega) (twoEnds_cont N t hc)
  have he : (fun U : Ω L ↦ twoEnds N t h (cuts M (N - 1) L U)) =
      fun U ↦ remainder N t h 0 U ^ 2 := by
    funext U
    have hm : N - 1 + 1 = N := by omega
    simp only [twoEnds, cuts, remainder, proj, zero_mul, Nat.cast_zero, zero_add, one_mul, hm]
  rw [he] at hd
  exact hd

/-- The contact after the long-box square has been moved to the short box. -/
def contactRest (t : ℝ) (h : Ξ → ℝ) (U : Ω H) :=
  response N t U - energy N t h U

/-- With zero endpoint field the entire squared first moment in the contact cancels. -/
theorem contactRest_zero (t : ℝ) (U : Ω H) :
    contactRest N t (fun _ ↦ 0) U =
      slabTwoSliceFn G χ t (0 : ZMod H) N (fun V ↦ arc N t (centre N t) H 0 V ^ 2)
        (cuts M (N - 1) H U).1 (cuts M (N - 1) H U).2 := by
  simp only [contactRest, response, Function.uncurry, contact, energy, sub_zero,
    add_sub_cancel_right]

def surplus (t : ℝ) (h : Ξ → ℝ) :=
  4 * E t Q (fun U ↦ remainder N t h 0 U ^ 2) - E t Q (fun U ↦ cycle N t U ^ 2)

theorem surplus_nonneg (t : ℝ) {h : Ξ → ℝ} (hc : Continuous h) :
    0 ≤ surplus N t h :=
  sub_nonneg.mpr (cycle_bound N t h hc)

def balance (t : ℝ) (h : Ξ → ℝ) :=
  E t P (energy N t h) - E t P (fun U ↦ delta N t U * contactRest N t h U)

/-- The alternating square has disappeared from the positive side. All the
remaining positive contributions are evaluated in the shorter Wilson box. -/
theorem short_identity {t : ℝ} (ht : 0 < t) {h : Ξ → ℝ} (hc : Continuous h) :
    t ^ 2 * (weightedShift N t + slope N t ^ 2 / 2) + overlap N t + surplus N t h =
      4 * balance N t h := by
  have hd := delta_cont N t
  unfold balance surplus contactRest
  simp_rw [mul_sub]
  rw [ymExpect4D_sub G (continuous_charPlaq G R) t P
    (F := fun U ↦ delta N t U * response N t U)
    (F' := fun U ↦ delta N t U * energy N t h U)
    (hd.mul (response_cont N t)) (hd.mul (energy_cont N t hc)), crossing N t hc,
    signed_identity N ht]
  unfold seam
  ring

/-- Largest common multiplier in [0,1] for which the two costs together
fit in a. It is used on the signed expression, before taking the mean. -/
def share (a p x : ℝ) := a / max a (p + Real.sqrt (p ^ 2 + a * x ^ 2))

theorem share_bounds {a : ℝ} (ha : 0 < a) (p x : ℝ) :
    0 < share a p x ∧ share a p x ≤ 1 ∧
    2 * share a p x * p + (share a p x * x) ^ 2 ≤ a ∧
    ∀ l : ℝ, l ≤ 1 → 2 * l * p + (l * x) ^ 2 ≤ a → l ≤ share a p x := by
  let y := Real.sqrt (p ^ 2 + a * x ^ 2)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hyy : y ^ 2 = p ^ 2 + a * x ^ 2 :=
    Real.sq_sqrt (by positivity)
  let m := max a (p + y)
  have hm : 0 < m := ha.trans_le (le_max_left _ _)
  change 0 < a / m ∧ a / m ≤ 1 ∧ 2 * (a / m) * p + (a / m * x) ^ 2 ≤ a ∧
    ∀ l : ℝ, l ≤ 1 → 2 * l * p + (l * x) ^ 2 ≤ a → l ≤ a / m
  refine ⟨div_pos ha hm, (div_le_one hm).mpr (le_max_left _ _), ?_, ?_⟩
  · have hl : y ≤ m - p := by linarith only [show p + y ≤ m from le_max_right _ _]
    have hsq := pow_le_pow_left₀ hy hl 2
    rw [hyy] at hsq
    field_simp
    linarith only [hsq]
  · intro l hl he
    rw [le_div_iff₀ hm]
    rcases max_choice a (p + y) with h|h
    · change l * max a (p + y) ≤ a
      rw [h]
      exact mul_le_of_le_one_left ha.le hl
    · change l * max a (p + y) ≤ a
      rw [h]
      have hs : (l * y) ^ 2 ≤ (a - l * p) ^ 2 := by
        rw [mul_pow, hyy]
        linarith only [mul_le_mul_of_nonneg_left he ha.le]
      have hp : 0 ≤ a - l * p := by linarith only [he, sq_nonneg (l * x), ha]
      have hh : l * y ≤ a - l * p := le_of_sq_le_sq hs hp
      linarith only [hh]

theorem share_one_iff {a : ℝ} (ha : 0 < a) (p x : ℝ) :
    share a p x = 1 ↔ 2 * p + x ^ 2 ≤ a := by
  obtain ⟨_, hu, he, hm⟩ := share_bounds ha p x
  constructor
  · intro h
    simpa only [h, mul_one, one_mul] using he
  · exact fun h ↦ le_antisymm hu (hm 1 le_rfl (by simpa only [mul_one, one_mul] using h))

private theorem share_ct {Z : Type*} [TopologicalSpace Z] {p x : Z → ℝ}
    (hp : Continuous p) (hx : Continuous x) {a : ℝ} (ha : 0 < a) :
    Continuous (fun z ↦ share a (p z) (x z)) :=
  continuous_const.div (continuous_const.max
    (hp.add ((hp.pow 2).add (continuous_const.mul (hx.pow 2))).sqrt))
    (fun _ ↦ (ha.trans_le (le_max_left _ _)).ne')

/-- The comparison at a real pair of readings. The two contributions
are multiplied by exactly the same factor, including on the tail. -/
private theorem paid {a : ℝ} (ha : 0 < a) (p x d : ℝ) :
    2 * (p - d * x) + (d + share a p x * x) ^ 2 ≤
      d ^ 2 + a + 2 * ((1 - share a p x) * (p - d * x)) := by
  linarith only [(share_bounds ha p x).2.2.1]

/-- The centered second-order statistic after the four-arc cancellation. -/
def charge (t : ℝ) (h : Ξ → ℝ) (z u : ℝ) (U : Ω H) :=
  u * (contactRest N t h U - z)

def portion (t : ℝ) (h : Ξ → ℝ) (z u a : ℝ) (U : Ω H) :=
  share a (u * energy N t h U) (charge N t h z u U)

/-- A single observable for the pin. -/
def combined (t : ℝ) (h : Ξ → ℝ) (z u a : ℝ) (U : Ω H) :=
  delta N t U + portion N t h z u a U * charge N t h z u U

/-- The excess preserves the relative sign of energy and contact. -/
def excess (t : ℝ) (h : Ξ → ℝ) (z u a : ℝ) (U : Ω H) :=
  (1 - portion N t h z u a U) *
    (u * energy N t h U - delta N t U * charge N t h z u U)

theorem excess_eq_zero_iff {a : ℝ} (ha : 0 < a) (t : ℝ) (h : Ξ → ℝ) (z u : ℝ) (U : Ω H) :
    excess N t h z u a U = 0 ↔
      2 * (u * energy N t h U) + charge N t h z u U ^ 2 ≤ a ∨
      u * energy N t h U = delta N t U * charge N t h z u U := by
  rw [excess, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), portion, share_one_iff ha,
    sub_eq_zero]

private theorem charge_ct (t : ℝ) {h : Ξ → ℝ} (hc : Continuous h) (z u : ℝ) :
    Continuous (charge N t h z u) :=
  continuous_const.mul (((response_cont N t).sub (energy_cont N t hc)).sub continuous_const)

private theorem mean_score (t : ℝ) {h : Ξ → ℝ} (hc : Continuous h) (z u : ℝ) :
    E t P (fun U ↦ u * energy N t h U - delta N t U * charge N t h z u U) =
      u * balance N t h := by
  have hs := continuous_charPlaq G R
  have hd := delta_cont N t
  have hr : Continuous (contactRest N t h) := (response_cont N t).sub (energy_cont N t hc)
  have hid : (fun U ↦ delta N t U * charge N t h z u U) =
      fun U ↦ u * (delta N t U * contactRest N t h U) - (z * u) * delta N t U := by
    funext U
    unfold charge
    ring
  rw [ymExpect4D_sub G hs t P (F := fun U ↦ u * energy N t h U)
    (F' := fun U ↦ delta N t U * charge N t h z u U)
    (continuous_const.mul (energy_cont N t hc)) (hd.mul (charge_ct N t hc z u)), hid,
    ymExpect4D_sub G hs t P (F := fun U ↦ u * (delta N t U * contactRest N t h U))
      (F' := fun U ↦ (z * u) * delta N t U) (continuous_const.mul (hd.mul hr))
      (continuous_const.mul hd),
    ymExpect4D_const_mul, ymExpect4D_const_mul, ymExpect4D_const_mul, delta_mean]
  unfold balance
  ring

private theorem avg (t : ℝ) {f g d b : Ω H → ℝ} (a : ℝ)
    (hf : Continuous f) (hg : Continuous g) (hd : Continuous d) (hb : Continuous b)
    (he : ∀ U, 2 * f U + g U ^ 2 ≤ d U ^ 2 + a + 2 * b U) :
    2 * E t P f + E t P (fun U ↦ g U ^ 2) ≤
      E t P (fun U ↦ d U ^ 2) + a + 2 * E t P b := by
  have hs := continuous_charPlaq G R
  have e1 : Continuous (fun U ↦ 2 * f U) := continuous_const.mul hf
  have e2 : Continuous (fun U ↦ g U ^ 2) := hg.pow 2
  have e3 : Continuous (fun U ↦ d U ^ 2) := hd.pow 2
  have e4 : Continuous (fun _ : Ω H ↦ a) := continuous_const
  have e5 : Continuous (fun U ↦ 2 * b U) := continuous_const.mul hb
  have e6 : Continuous (fun U ↦ d U ^ 2 + a) := e3.add e4
  rw [← ymExpect4D_const_mul G χ t P 2 f, ← ymExpect4D_add G hs t P e1 e2,
    ← ymExpect4D_const_mul G χ t P 2 b, ← ymExpect4D_const G hs t P a,
    ← ymExpect4D_add G hs t P e3 e4, ← ymExpect4D_add G hs t P e6 e5]
  exact ymExpect4D_mono G hs t P (e1.add e2) (e6.add e5) he

private theorem density {a t : ℝ} (ht : 0 < t) (he : A t H = a)
    (ha : 0 < a) (ha' : a ≤ 1 / 80) : E t P (fun U ↦ delta N t U ^ 2) ≤ a := by
  refine (seam_second N ht.le).trans ?_
  rw [he]
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a / 2)))
    (Real.exp_pos (a / 2)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  have hl := mul_le_mul_of_nonneg_right hm (show 0 ≤ 1 + a by linarith)
  have hn := mul_le_mul_of_nonneg_left (show 0 ≤ a - a ^ 2 by nlinarith) (Real.exp_pos (a / 2)).le
  linarith only [hl, hn]

/-- Uniform cost of the common part, with the pinned square retained.
The mean of the remaining part still carries the relative sign. -/
theorem pinned_balance {t a : ℝ} (ht : 0 < t) (he : A t H = a) (ha : 0 < a)
    (ha' : a ≤ 1 / 80) {h : Ξ → ℝ} (hc : Continuous h) (z u : ℝ)
    (seq : ℕ → ℝ) {B : Fin 4 → ℕ} [∀ i, NeZero (B i)] {r : ℕ} (e : scaleBox4D r B = P) :
    2 * (u * balance N t h) + captured seq t B r e (combined N t h z u a) ≤
      2 * a + 2 * E t P (excess N t h z u a) := by
  have hd := delta_cont N t
  have hp : Continuous (fun U ↦ u * energy N t h U) :=
    continuous_const.mul (energy_cont N t hc)
  have hx := charge_ct N t hc z u
  have hl : Continuous (portion N t h z u a) := share_ct hp hx ha
  have hf : Continuous (fun U ↦ u * energy N t h U - delta N t U * charge N t h z u U) :=
    hp.sub (hd.mul hx)
  have hg : Continuous (combined N t h z u a) := hd.add (hl.mul hx)
  have hb : Continuous (excess N t h z u a) := (continuous_const.sub hl).mul hf
  have hv := avg N t a hf hg hd hb (fun U ↦
    paid ha (u * energy N t h U) (charge N t h z u U) (delta N t U))
  rw [mean_score N t hc z u] at hv
  have hm := captured_le seq t B r (D := P) e (f := combined N t h z u a) hg
  linarith only [hv, hm, density N ht he ha ha']

/-- Weighted Wilson curvature. The two reflection terms and the joint
pinned energy all have the favorable sign. -/
theorem weighted {t a : ℝ} (ht : 0 < t) (he : A t H = a) (ha : 0 < a)
    (ha' : a ≤ 1 / 80) {h : Ξ → ℝ} (hc : Continuous h) (z : ℝ)
    (seq : ℕ → ℝ) {B : Fin 4 → ℕ} [∀ i, NeZero (B i)] {r : ℕ} (e : scaleBox4D r B = P) :
    let u := factor a * a / t ^ 2
    factor a * (weightedShift N t + slope N t ^ 2 / 2 +
        (overlap N t + surplus N t h) / t ^ 2) +
      2 * captured seq t B r e (combined N t h z u a) / a ≤
    4 + 4 * E t P (excess N t h z u a) / a := by
  intro u
  have hv := pinned_balance N ht he ha ha' hc z u seq e
  have hs : a * (factor a * (weightedShift N t + slope N t ^ 2 / 2 +
      (overlap N t + surplus N t h) / t ^ 2)) = u * (4 * balance N t h) := by
    rw [← short_identity N ht hc]
    unfold u
    field_simp
    ring
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add, mul_div_cancel₀ _ ha.ne', hs, mul_add a 4, mul_div_cancel₀ _ ha.ne']
  linarith only [hv]

end
end Aperanton.WilsonArcBalance
