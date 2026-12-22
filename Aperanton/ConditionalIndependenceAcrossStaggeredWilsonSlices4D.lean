import Aperanton.ConditionalWilsonResamplingOfArbitrarySpacetimeBonds4D
import Aperanton.GaugeInvariantScoresAtSeparatedTimesOfTheWilsonStrip4D

/-!
# Conditional independence across staggered Wilson slices

Keep an arbitrary selection of spatial links from either of two
successive times. Keep the connecting temporal bonds where choices
meet. The remaining variables on both sides may be resampled jointly.
Exchanging the part beyond this cut preserves the joint law of the
two conditional replicas, even when no complete time slice is fixed.

A cut between successive score readings annihilates their conditional
covariance. The resulting inverse-square cost concerns the exact
exponential Wilson strip, including its end weights.
-/

noncomputable section

open Finset MeasureTheory
open Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.TraceRung
open Aperanton.PositiveVacuumAndSimpleTopOfTheWilsonGramSlice4D
open Aperanton.AveragedBoundarySignalsInAllFourWilsonDirections4D
open Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D
open Aperanton.StraightSpatialBondAsAStapledWilsonLine4D (gauge_half)
open Aperanton.PersistenceUnderConditionalWilsonResamplingSchedules4D (pairing)
open Aperanton.ConditionalWilsonResamplingOfArbitrarySpacetimeBonds4D
open Aperanton.GaugeInvariantScoresAtSeparatedTimesOfTheWilsonStrip4D

namespace Aperanton.ConditionalIndependenceAcrossStaggeredWilsonSlices4D

set_option synthInstance.maxSize 512

local notation "G" => SU2Group
local notation "R" => su2FundRep

variable {S : Fin 3 → ℕ} {N : ℕ}
local notation "Z" => Link3D S
local notation "H" => Site3D S
local notation "Ω" => History S N

variable (m : Mask S) (u : ℕ) (A : Finset (Site3D S))

def tail : Mask S where
  links i := if u < i then m.links i else ∅
  sites i := if u < i then m.sites i else if i = u then A ∩ m.sites i else ∅

theorem tail_within : Within (tail m u A) m := by
  constructor
  · intro i
    simp only [tail]
    split
    · exact Subset.rfl
    · exact empty_subset _
  · intro i
    simp only [tail]
    split
    · exact Subset.rfl
    · split
      · exact inter_subset_right
      · exact empty_subset _

def join (a c : Ω) : Ω := fun i ↦
  (if u < i.val then (c i).1 else (a i).1,
    fun y ↦ if u < i.val then (c i).2 y else
      if i.val = u ∧ y ∈ A then (c i).2 y else (a i).2 y)

theorem first_join (a b : Ω) :
    splice (tail m u A) a b = join u A a (splice m a b) := by
  funext i
  apply Prod.ext
  · funext e
    by_cases h : u < i.val <;> simp [splice, tail, join, h]
  · funext y
    by_cases h : u < i.val
    · simp [splice, tail, join, h]
    · by_cases he : i.val = u <;> by_cases hy : y ∈ A <;>
        simp [splice, tail, join, h, he, hy]

theorem second_join (a b : Ω) :
    splice m (splice (tail m u A) a b) (splice (tail m u A) b a) =
      join u A (splice m a b) a := by
  funext i
  apply Prod.ext
  · funext e
    by_cases h : u < i.val <;> by_cases he : e ∈ m.links i.val <;>
      simp [splice, tail, join, h, he]
  · funext y
    by_cases h : u < i.val
    · by_cases hy : y ∈ m.sites i.val <;> simp [splice, tail, join, h, hy]
    · by_cases he : i.val = u
      · subst u
        by_cases hy : y ∈ A <;> by_cases hz : y ∈ m.sites i.val <;>
          simp [splice, tail, join, hy, hz]
      · simp [splice, tail, join, h, he]

theorem join_links {i : ℕ} (hi : i ≤ N) (a c : Ω) :
    (coord i (join u A a c)).1 =
      if u < i then (coord i c).1 else (coord i a).1 := by
  simp only [coord, join, tick, min_eq_left hi]

theorem join_sites {i : ℕ} (hi : i ≤ N) (a c : Ω) (y : H) :
    (coord i (join u A a c)).2 y =
      if u < i then (coord i c).2 y else
      if i = u ∧ y ∈ A then (coord i c).2 y else (coord i a).2 y := by
  simp only [coord, join, tick, min_eq_left hi]

theorem splice_links {i : ℕ} (hi : i ≤ N) (a b : Ω) {e : Z} (h : e ∉ m.links i) :
    (coord i (splice m a b)).1 e = (coord i a).1 e := by
  simp [coord, splice, tick, min_eq_left hi, h]

theorem splice_sites {i : ℕ} (hi : i ≤ N) (a b : Ω) {y : H} (h : y ∉ m.sites i) :
    (coord i (splice m a b)).2 y = (coord i a).2 y := by
  simp [coord, splice, tick, min_eq_left hi, h]

variable [∀ i, NeZero (S i)]

/-- Each temporal plaquette at the cut must have its unfrozen entries
on a common side. The choice can be made separately for every link. -/
def Screen : Prop := ∀ e : Z,
  (e ∉ m.links (u + 1) ∧
    (e.1 ∉ A ∨ e.1 ∉ m.sites u) ∧
    (shiftSite3D e.1 e.2 ∉ A ∨ shiftSite3D e.1 e.2 ∉ m.sites u)) ∨
  (e ∉ m.links u ∧
    (e.1 ∈ A ∨ e.1 ∉ m.sites u) ∧
    (shiftSite3D e.1 e.2 ∈ A ∨ shiftSite3D e.1 e.2 ∉ m.sites u))

def Cut (m : Mask S) (u : ℕ) : Prop := ∃ A, Screen m u A

theorem cut_of_left (h : m.links u = ∅) : Cut m u :=
  ⟨univ,fun e ↦ Or.inr ⟨by simp [h],Or.inl (mem_univ _),Or.inl (mem_univ _)⟩⟩

omit [∀ i, NeZero (S i)] in
theorem cut_of_right (h : m.links (u + 1) = ∅) : Cut m u :=
  ⟨∅,fun e ↦ Or.inl ⟨by simp [h],Or.inl (notMem_empty _),Or.inl (notMem_empty _)⟩⟩

omit [∀ i, NeZero (S i)] in
theorem cut_of_stagger (h : Disjoint (m.links u) (m.links (u + 1)))
    (hs : m.sites u = ∅) : Cut m u := by
  refine ⟨∅, fun e ↦ ?_⟩
  by_cases he : e ∈ m.links u
  · exact Or.inl ⟨disjoint_left.mp h he,Or.inl (notMem_empty _),Or.inl (notMem_empty _)⟩
  · exact Or.inr ⟨he,Or.inr (by simp [hs]),Or.inr (by simp [hs])⟩

local notation "W" => wilson
local notation "D" => Field S

def tile (p q : D) (e : Z) := gauge3D p.2 p.1 e * (q.1 e)⁻¹

omit [∀ i, NeZero (S i)] in
theorem tile_eq {p q p' q' : D} {e : Z}
    (hp : p.1 e = p'.1 e) (hq : q.1 e = q'.1 e)
    (hl : p.2 e.1 = p'.2 e.1) (hr : p.2 (shiftSite3D e.1 e.2) = p'.2 (shiftSite3D e.1 e.2)) :
    tile p q e = tile p' q' e := by
  unfold tile gauge3D
  rw [hp,hq,hl,hr]

def face (a : Ω) (i : ℕ) (e : Z) := tile (coord i a) (coord (i + 1) a) e

omit [∀ i, NeZero (S i)] in
theorem face_early (a c : Ω) {i : ℕ} (hi : i < u) (hn : i < N) (e : Z) :
    face (join u A a c) i e = face a i e := by
  have h (y : H) : (coord i (join u A a c)).2 y = (coord i a).2 y := by
    rw [join_sites u A hn.le]
    simp [hi.ne, not_lt_of_ge hi.le]
  unfold face
  refine tile_eq ?_ ?_ (h _) (h _)
  · rw [join_links u A hn.le, ite_eq_right (not_lt_of_ge hi.le)]
  · rw [join_links u A hn, ite_eq_right (not_lt_of_ge hi)]

omit [∀ i, NeZero (S i)] in
theorem face_late (a c : Ω) {i : ℕ} (hi : u < i) (hn : i < N) (e : Z) :
    face (join u A a c) i e = face c i e := by
  have h (y : H) : (coord i (join u A a c)).2 y = (coord i c).2 y := by
    rw [join_sites u A hn.le, ite_eq_left hi]
  unfold face
  refine tile_eq ?_ ?_ (h _) (h _)
  · rw [join_links u A hn.le, ite_eq_left hi]
  · rw [join_links u A hn, ite_eq_left (Nat.lt_succ_of_lt hi)]

omit [∀ i, NeZero (S i)] in
theorem site_early (hu : u < N) (a c : Ω) {y : H}
    (h : y ∉ A ∨ (coord u a).2 y = (coord u c).2 y) :
    (coord u (join u A a c)).2 y = (coord u a).2 y := by
  rw [join_sites u A hu.le]
  rcases h with h|h <;> simp [h]

omit [∀ i, NeZero (S i)] in
theorem site_late (hu : u < N) (a c : Ω) {y : H}
    (h : y ∈ A ∨ (coord u a).2 y = (coord u c).2 y) :
    (coord u (join u A a c)).2 y = (coord u c).2 y := by
  rw [join_sites u A hu.le]
  rcases h with h|h <;> simp [h]

omit [∀ i, NeZero (S i)] in
theorem through_early (hu : u < N) (a c : Ω) {e : Z}
    (h : (coord (u + 1) c).1 e = (coord (u + 1) a).1 e)
    (hl : e.1 ∉ A ∨ (coord u a).2 e.1 = (coord u c).2 e.1)
    (hr : shiftSite3D e.1 e.2 ∉ A ∨
      (coord u a).2 (shiftSite3D e.1 e.2) = (coord u c).2 (shiftSite3D e.1 e.2)) :
    face (join u A a c) u e = face a u e := by
  unfold face
  refine tile_eq ?_ ?_ (site_early u A hu a c hl) (site_early u A hu a c hr)
  · rw [join_links u A hu.le, ite_eq_right (lt_irrefl _)]
  · rw [join_links u A hu, ite_eq_left (Nat.lt_succ_self _), h]

omit [∀ i, NeZero (S i)] in
theorem through_late (hu : u < N) (a c : Ω) {e : Z}
    (h : (coord u a).1 e = (coord u c).1 e)
    (hl : e.1 ∈ A ∨ (coord u a).2 e.1 = (coord u c).2 e.1)
    (hr : shiftSite3D e.1 e.2 ∈ A ∨
      (coord u a).2 (shiftSite3D e.1 e.2) = (coord u c).2 (shiftSite3D e.1 e.2)) :
    face (join u A a c) u e = face c u e := by
  unfold face
  refine tile_eq ?_ ?_ (site_late u A hu a c hl) (site_late u A hu a c hr)
  · rw [join_links u A hu.le, ite_eq_right (lt_irrefl _), h]
  · rw [join_links u A hu, ite_eq_left (Nat.lt_succ_self _)]

omit [∀ i, NeZero (S i)] in
theorem face_pair (h : Screen m u A) (a b : Ω) {i : ℕ} (hi : i < N)
    (t : ℝ) (e : Z) :
    let c := splice m a b
    W t (face (join u A a c) i e) * W t (face (join u A c a) i e) =
      W t (face a i e) * W t (face c i e) := by
  intro c
  rcases lt_trichotomy i u with he|he|he
  · rw [face_early u A a c he hi, face_early u A c a he hi]
  · subst i
    have hv (y : H) (hy : y ∉ m.sites u) : (coord u c).2 y = (coord u a).2 y :=
      splice_sites m hi.le a b hy
    rcases h e with ⟨h₀,hl,hr⟩|⟨h₀,hl,hr⟩
    · have hx := splice_links m hi a b h₀
      rw [through_early u A hi a c hx (hl.imp_right fun h ↦ (hv _ h).symm)
          (hr.imp_right fun h ↦ (hv _ h).symm),
        through_early u A hi c a hx.symm (hl.imp_right (hv _)) (hr.imp_right (hv _))]
    · have hx := splice_links m hi.le a b h₀
      rw [through_late u A hi a c hx.symm (hl.imp_right fun h ↦ (hv _ h).symm)
          (hr.imp_right fun h ↦ (hv _ h).symm),
        through_late u A hi c a hx (hl.imp_right (hv _)) (hr.imp_right (hv _)), mul_comm]
  · rw [face_late u A a c he hi, face_late u A c a he hi, mul_comm]

theorem halves_pair (t : ℝ) (a c : Ω) {i : ℕ} (hi : i ≤ N) :
    half (W t) (coord i (join u A a c)).1 * half (W t) (coord i (join u A c a)).1 =
      half (W t) (coord i a).1 * half (W t) (coord i c).1 := by
  rw [join_links u A hi, join_links u A hi]
  split
  · exact mul_comm _ _
  · rfl

theorem edge_pair (h : Screen m u A) (a b : Ω) {i : ℕ} (hi : i < N)
    (t : ℝ) :
    let c := splice m a b
    let p := join u A a c
    let q := join u A c a
    let step := fun d : Ω ↦ edge (W t) (coord i d) (coord (i + 1) d)
    step p * step q = step a * step c := by
  intro c p q step
  have ht : (∏ e, W t (face p i e)) * (∏ e, W t (face q i e)) =
      (∏ e, W t (face a i e)) * (∏ e, W t (face c i e)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun e _ ↦ face_pair m u A h a b hi t e
  have hs (d : Ω) : step d = half (W t) (coord i d).1 *
      half (W t) (coord (i + 1) d).1 * ∏ e, W t (face d i e) := by
    unfold step edge factor
    rw [gauge_half]
    rfl
  rw [hs p,hs q,hs a,hs c,mul_mul_mul_comm,ht,
    mul_mul_mul_comm (half _ (coord i p).1), halves_pair u A t a c hi.le,
    halves_pair u A t a c hi]
  ring

theorem body_pair (h : Screen m u A) (a b : Ω) (t : ℝ) :
    let c := splice m a b
    body (W t) N (join u A a c) * body (W t) N (join u A c a) =
      body (W t) N a * body (W t) N c := by
  intro c
  unfold body
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun _ hi ↦ edge_pair m u A h a b (mem_range.mp hi) t

variable {t : ℝ} {k : ℕ} {b : Modes S k}
variable (ht : 0 ≤ t) (hb : gramEig G S R t k b = gramTopEig G S R t k)
    (x : Config S)

local notation "Q" => cylinder ht hb x N
local notation "πN" => product (Measure.prod (sliceHaar3D G S) (siteHaar3D G S)) N
local notation "F" => read ht hb x N
local notation "P" => resample (cylinder_cont ht hb x N) (cylinder_pos ht hb x N)

theorem tail_factor (hu : u < N) (h : Screen m u A) :
    Factor m (tail m u A) Q := by
  refine ⟨tail_within m u A, ?_⟩
  intro a d
  rw [second_join,first_join]
  let c := splice m a d
  have he : ends ht hb x N (coord 0 (join u A a c)).1 (coord N (join u A a c)).1 *
      ends ht hb x N (coord 0 (join u A c a)).1 (coord N (join u A c a)).1 =
      ends ht hb x N (coord 0 a).1 (coord N a).1 *
        ends ht hb x N (coord 0 c).1 (coord N c).1 := by
    simp only [join_links u A (Nat.zero_le N), join_links u A (le_refl N),
      ite_eq_left hu, ite_eq_right (Nat.not_lt_zero u), ends]
    ring
  unfold Aperanton.ExponentialWilsonStripsWithASlowBoundarySignal4D.cylinder
  rw [mul_mul_mul_comm, he, body_pair m u A h a d t, mul_mul_mul_comm]

theorem read_cut {i j : ℕ} (hi : i ≤ u) (hj : u < j) (hn : j ≤ N) (h : Cut m u) :
    pairing Q (F i) (P m (F j)) = pairing Q (F i) (F j) := by
  obtain ⟨V,hV⟩ := h
  have he := tail_factor m u V ht hb x (hj.trans_le hn) hV
  refine cross_cut m _ _ he (f := F i) (g := F j) ?_ ?_
  · intro a d
    rw [first_join]
    change Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D.signal
      ht hb x N i (coord i (join u V a (splice m a d))).1 = _
    rw [join_links u V (hi.trans (hj.le.trans hn)), ite_eq_right (not_lt_of_ge hi)]
    rfl
  · intro a d
    rw [second_join]
    change Aperanton.BoundedBoundarySignalsOnTheWilsonTransferStrip4D.signal
      ht hb x N j (coord j (join u V (splice m a d) a)).1 = _
    rw [join_links u V hn, ite_eq_left hj]
    rfl

theorem cut_cost {n : ℕ} (hn : 0 < n) {τ : ℕ → ℕ}
    (hτ : ∀ i ≤ n, τ i ≤ N)
    (h : ∀ i < n, ∃ r, τ i ≤ r ∧ r < τ (i + 1) ∧ Cut m r)
    (hq : ∀ a, Tube (Real.log 2) (pathWeight ht hb x N a) (Q a)) :
    let f := sampled ht hb x N n τ
    (n : ℝ) ^ 2 * cost πN Q f (P m f) ≤ 2 * weight πN Q := by
  have hm (i : ℕ) (hi : i < n) : τ i ≤ τ (i + 1) := by
    obtain ⟨_,hl,hr,_⟩ := h i hi
    exact hl.trans hr.le
  refine le_trans (cut_energy m _ _ hn (fun i ↦ F (τ i)) ?_)
    (read_total_wilson ht hb x N hq hτ hm)
  intro i hi j hj hij
  obtain ⟨r,h₁,h₂,h₃⟩ := h i hi
  have h₄ : τ (i + 1) ≤ τ j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hm j hj)
  exact read_cut m r ht hb x h₁ (h₂.trans_le h₄) (hτ j hj) h₃

end Aperanton.ConditionalIndependenceAcrossStaggeredWilsonSlices4D
