/-
  Aperanton/SpaceFarSum4D.lean -- THE FAR SET OF A CELL ALONG THE AXES OF SPACE, AND THE FAR SUM:
  THE SUM, OVER THE PLAQUETTES OF SPACE WHOSE BASE SITE IS NOT WITHIN `ρ` OF A CELL, OF THE SIZES
  OF THE COVARIANCES OF THE CUBE FIELD AT THAT CELL WITH THE PLAQUETTE.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  section 86.1 (staked before this module, commit 04075d0b92).  It is the object of the row
  "in 3b" of the chain of section 77 for the record's 5.1 (ii): the tail that seat iii-44 bounds
  is stated on `farSum`, and H5b consumes it as a number.  Seat iii-6f, 2026-11-19.

  It builds on what the kernel holds: `ClayMillenniumSpec4D.SiteNear4D` (the integer form of
  nearness over the four axes; `spaceNear_of_siteNear4D`) and seat iii-44's
  `ColdPairTimeAxis4D.cubePlaqCov`, which is imported and not respelled.

   FS1  `circNear ρ a b` on `ZMod n`: there is an integer `d`, `|d| ≤ ρ`, with `b = a + d`.
        `circNear_refl`, `circNear_symm`, `circNear_mono`, `circNear_add_right`, and
        `circNear_trans`: THE RADII ADD.
   FS2  `circNear_iff_val`: for `n ≠ 0`, `circNear ρ a b ↔ (b - a).val ≤ ρ ∨ (a - b).val ≤ ρ`;
        the `Decidable` instance through it.
   FS3  `card_circNear_le`: at most `2 ρ + 1` residues are near a given one.
   FS4  `spaceNear ρ x w` on `Site4D N`: near along each of the three axes of space; the time is
        not read.  Decidable; `spaceNear_refl`, `_symm`, `_mono`, `_trans`, `_add_right`.
   FS5  `not_spaceNear_iff_val`, `not_spaceNear_iff_val'`: the far side by values, with the axis
        as `i : Fin 3` and as `μ : Fin 4`, `μ ≠ 0`.
   FS6  `farPlaq x ρ`: the plaquettes of space, at every time, with `¬ spaceNear ρ x p.1`;
        `farPlaq_anti`; `farPlaq_subset_of_near`: THE TRIANGLE STEP.
   FS7  `farSum s β x ρ`; `farSum_nonneg`; `farSum_anti`; `sum_abs_cubePlaqCov_le_farSum`.

  WHAT IS NOT PROVED.  Any bound of `farSum` (that is the row "in 3b", seat iii-44).  The split
  of the plaquettes of space into the tube and the far part and H5b proper (the next module).
  (V), (UNB), `hoffB`, `hrot`, `hUrsell4_lb`.  The four-dimensional continuum gap is not proved.
  It takes no cold box, no gap and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ColdPairTimeAxis4D
import Aperanton.ClayMillenniumSpec4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

open MeasureTheory

namespace Aperanton.SpaceFarSum4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ClayMillenniumSpec4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.ColdPairTimeAxis4D

noncomputable section

/-! ## Part 1. The circle -/

section Circle

variable {n : ℕ}

/-- `b` lies within `ρ` steps of `a` on the circle `ZMod n`: the integer form. -/
def circNear (ρ : ℕ) (a b : ZMod n) : Prop :=
  ∃ d : ℤ, |d| ≤ (ρ : ℤ) ∧ b = a + ((d : ℤ) : ZMod n)

lemma circNear_refl (ρ : ℕ) (a : ZMod n) : circNear ρ a a := by
  refine ⟨0, ?_, ?_⟩
  · rw [abs_zero]
    exact Nat.cast_nonneg ρ
  · rw [Int.cast_zero, add_zero]

lemma circNear_symm {ρ : ℕ} {a b : ZMod n} (h : circNear ρ a b) : circNear ρ b a := by
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨-d, ?_, ?_⟩
  · rw [abs_neg]
    exact hd
  · rw [Int.cast_neg]
    ring

lemma circNear_mono {ρ ρ' : ℕ} (hρ : ρ ≤ ρ') {a b : ZMod n} (h : circNear ρ a b) :
    circNear ρ' a b := by
  obtain ⟨d, hd, hb⟩ := h
  exact ⟨d, hd.trans (by exact_mod_cast hρ), hb⟩

/-- **FS1. THE RADII ADD.** -/
theorem circNear_trans {ρ h : ℕ} {a b c : ZMod n} (h1 : circNear ρ a b)
    (h2 : circNear h b c) : circNear (ρ + h) a c := by
  obtain ⟨d, hd, rfl⟩ := h1
  obtain ⟨e, he, rfl⟩ := h2
  refine ⟨d + e, ?_, ?_⟩
  · rw [abs_le] at hd he ⊢
    omega
  · rw [Int.cast_add]
    ring

/-- Nearness on the circle is invariant under a translation of both points. -/
lemma circNear_add_right (ρ : ℕ) (a b v : ZMod n) :
    circNear ρ (a + v) (b + v) ↔ circNear ρ a b := by
  unfold circNear
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hb
    have h2 : b + v - v = a + v + ((d : ℤ) : ZMod n) - v := by rw [hb]
    rw [add_sub_cancel_right] at h2
    rw [h2]
    ring
  · intro hb
    rw [hb]
    ring

/-- **FS2. NEARNESS BY VALUES.** -/
theorem circNear_iff_val [NeZero n] (ρ : ℕ) (a b : ZMod n) :
    circNear ρ a b ↔ (b - a).val ≤ ρ ∨ (a - b).val ≤ ρ := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [abs_le] at hd
    by_cases h0 : 0 ≤ d
    · left
      have ht : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg h0
      have e : a + ((d : ℤ) : ZMod n) - a = ((d.toNat : ℕ) : ZMod n) := by
        rw [add_sub_cancel_left, ZMod.natCast_toNat n h0]
      rw [e, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
    · right
      have h0' : (0 : ℤ) ≤ -d := by omega
      have ht : (((-d).toNat : ℕ) : ℤ) = -d := Int.toNat_of_nonneg h0'
      have e : a - (a + ((d : ℤ) : ZMod n)) = (((-d).toNat : ℕ) : ZMod n) := by
        rw [ZMod.natCast_toNat n h0', Int.cast_neg]
        ring
      rw [e, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans (by omega)
  · rintro (h | h)
    · refine ⟨((b - a).val : ℤ), ?_, ?_⟩
      · have h1 : |((b - a).val : ℤ)| = ((b - a).val : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [h1]
        exact_mod_cast h
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        ring
    · refine ⟨-((a - b).val : ℤ), ?_, ?_⟩
      · have h1 : |((a - b).val : ℤ)| = ((a - b).val : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_neg, h1]
        exact_mod_cast h
      · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
        ring

instance circNear.instDecidable [NeZero n] (ρ : ℕ) (a b : ZMod n) :
    Decidable (circNear ρ a b) :=
  decidable_of_iff _ (circNear_iff_val ρ a b).symm

/-- **FS3.** At most `2 ρ + 1` residues are near a given one. -/
theorem card_circNear_le [NeZero n] (ρ : ℕ) (a : ZMod n) :
    ((Finset.univ : Finset (ZMod n)).filter fun b ↦ circNear ρ a b).card ≤ 2 * ρ + 1 := by
  have hsub : ((Finset.univ : Finset (ZMod n)).filter fun b ↦ circNear ρ a b) ⊆
      (Finset.Icc (-(ρ : ℤ)) (ρ : ℤ)).image fun d : ℤ ↦ a + ((d : ℤ) : ZMod n) := by
    intro b hb
    obtain ⟨d, hd, hbd⟩ := (Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨d, Finset.mem_Icc.mpr (abs_le.mp hd), hbd.symm⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Int.card_Icc, Int.toNat_le]
  omega

end Circle

/-! ## Part 2. The axes of space -/

section Space

variable {N : Fin 4 → ℕ}

/-- The site `w` lies within `ρ` steps of the site `x` along each of the three axes of space.
The time is not read. -/
def spaceNear (ρ : ℕ) (x w : Site4D N) : Prop :=
  ∀ i : Fin 3, circNear ρ (x i.succ) (w i.succ)

instance spaceNear.instDecidable [∀ μ, NeZero (N μ)] (ρ : ℕ) (x w : Site4D N) :
    Decidable (spaceNear ρ x w) :=
  inferInstanceAs (Decidable (∀ i : Fin 3, circNear ρ (x i.succ) (w i.succ)))

lemma spaceNear_refl (ρ : ℕ) (x : Site4D N) : spaceNear ρ x x :=
  fun i ↦ circNear_refl ρ (x i.succ)

lemma spaceNear_symm {ρ : ℕ} {x w : Site4D N} (h : spaceNear ρ x w) : spaceNear ρ w x :=
  fun i ↦ circNear_symm (h i)

lemma spaceNear_mono {ρ ρ' : ℕ} (hρ : ρ ≤ ρ') {x w : Site4D N} (h : spaceNear ρ x w) :
    spaceNear ρ' x w :=
  fun i ↦ circNear_mono hρ (h i)

/-- **FS4. THE RADII ADD**, along the axes of space. -/
theorem spaceNear_trans {ρ h : ℕ} {x y w : Site4D N} (h1 : spaceNear ρ x y)
    (h2 : spaceNear h y w) : spaceNear (ρ + h) x w :=
  fun i ↦ circNear_trans (h1 i) (h2 i)

/-- Nearness along the axes of space is invariant under the translations of the torus. -/
lemma spaceNear_add_right (ρ : ℕ) (x w v : Site4D N) :
    spaceNear ρ (x + v) (w + v) ↔ spaceNear ρ x w := by
  unfold spaceNear
  exact forall_congr' fun i ↦ circNear_add_right ρ (x i.succ) (w i.succ) (v i.succ)

/-- The kernel's nearness over the four axes implies the nearness along the axes of space. -/
lemma spaceNear_of_siteNear4D {r : ℕ} {x y : Site4D N} (h : SiteNear4D N r x y) :
    spaceNear r x y := by
  obtain ⟨k, hk, hy⟩ := h
  exact fun i ↦ ⟨k i.succ, hk i.succ, hy i.succ⟩

/-- **FS5. THE FAR SIDE BY VALUES**, the axis of space as `i : Fin 3`. -/
theorem not_spaceNear_iff_val [∀ μ, NeZero (N μ)] (ρ : ℕ) (x w : Site4D N) :
    ¬ spaceNear ρ x w ↔
      ∃ i : Fin 3, ρ < (w i.succ - x i.succ).val ∧ ρ < (x i.succ - w i.succ).val := by
  unfold spaceNear
  rw [not_forall]
  refine exists_congr fun i ↦ ?_
  rw [circNear_iff_val, not_or, not_le, not_le]

/-- **FS5. THE FAR SIDE BY VALUES**, the axis of space as `μ : Fin 4`, `μ ≠ 0`. -/
theorem not_spaceNear_iff_val' [∀ μ, NeZero (N μ)] (ρ : ℕ) (x w : Site4D N) :
    ¬ spaceNear ρ x w ↔
      ∃ μ : Fin 4, μ ≠ 0 ∧ ρ < (w μ - x μ).val ∧ ρ < (x μ - w μ).val := by
  rw [not_spaceNear_iff_val]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i.succ, Fin.succ_ne_zero i, hi⟩
  · rintro ⟨μ, hμ, h⟩
    induction μ using Fin.cases with
    | zero => exact absurd rfl hμ
    | succ i => exact ⟨i, h⟩

end Space

/-! ## Part 3. The far set of plaquettes -/

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The plaquettes of space, at EVERY time, whose base site does not lie within `ρ` of the cell
`x` along the axes of space. -/
def farPlaq (x : Site4D N) (ρ : ℕ) : Finset (Plaquette4D N) :=
  Finset.univ.filter fun p ↦ p.2.1.1 ≠ 0 ∧ ¬ spaceNear ρ x p.1

lemma mem_farPlaq {x : Site4D N} {ρ : ℕ} {p : Plaquette4D N} :
    p ∈ farPlaq x ρ ↔ p.2.1.1 ≠ 0 ∧ ¬ spaceNear ρ x p.1 := by
  unfold farPlaq
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

/-- Membership of the far set by values: seat iii-44's form of the set. -/
lemma mem_farPlaq_iff_val {x : Site4D N} {ρ : ℕ} {p : Plaquette4D N} :
    p ∈ farPlaq x ρ ↔
      p.2.1.1 ≠ 0 ∧ ∃ μ : Fin 4, μ ≠ 0 ∧ ρ < (p.1 μ - x μ).val ∧ ρ < (x μ - p.1 μ).val := by
  rw [mem_farPlaq, not_spaceNear_iff_val']

lemma farPlaq_anti (x : Site4D N) {ρ ρ' : ℕ} (hρ : ρ ≤ ρ') : farPlaq x ρ' ⊆ farPlaq x ρ := by
  intro p hp
  rw [mem_farPlaq] at hp ⊢
  exact ⟨hp.1, fun hn ↦ hp.2 (spaceNear_mono hρ hn)⟩

/-- **FS6. THE TRIANGLE STEP.**  For a cube `σ` within `h` of the centre `x₀`, a plaquette that
is far from the centre by more than `ρ + h` is far from the cube by more than `ρ`. -/
theorem farPlaq_subset_of_near {h : ℕ} {x₀ σ : Site4D N} (hσ : spaceNear h x₀ σ) (ρ : ℕ) :
    farPlaq x₀ (ρ + h) ⊆ farPlaq σ ρ := by
  intro p hp
  rw [mem_farPlaq] at hp ⊢
  refine ⟨hp.1, fun hn ↦ hp.2 ?_⟩
  rw [Nat.add_comm ρ h]
  exact spaceNear_trans hσ hn

/-! ## Part 4. The far sum -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE FAR SUM.**  The sum, over the plaquettes of space that are far from the cell `x`, of the
sizes of the covariances of the cube field at `x` with the plaquette. -/
def farSum (s : G → ℝ) (β : ℝ) (x : Site4D N) (ρ : ℕ) : ℝ :=
  ∑ p ∈ farPlaq x ρ, |cubePlaqCov s β x p|

lemma farSum_nonneg (s : G → ℝ) (β : ℝ) (x : Site4D N) (ρ : ℕ) : 0 ≤ farSum s β x ρ :=
  Finset.sum_nonneg fun p _ ↦ abs_nonneg _

lemma farSum_anti (s : G → ℝ) (β : ℝ) (x : Site4D N) {ρ ρ' : ℕ} (hρ : ρ ≤ ρ') :
    farSum s β x ρ' ≤ farSum s β x ρ :=
  Finset.sum_le_sum_of_subset_of_nonneg (farPlaq_anti x hρ) fun p _ _ ↦ abs_nonneg _

/-- **FS7.**  For a cube `σ` within `h` of the centre `x₀`, the sizes of its covariances with the
plaquettes that are far from the centre by more than `ρ + h` sum to at most its far sum at `ρ`. -/
theorem sum_abs_cubePlaqCov_le_farSum (s : G → ℝ) (β : ℝ) {h : ℕ} {x₀ σ : Site4D N}
    (hσ : spaceNear h x₀ σ) (ρ : ℕ) :
    ∑ p ∈ farPlaq x₀ (ρ + h), |cubePlaqCov s β σ p| ≤ farSum s β σ ρ :=
  Finset.sum_le_sum_of_subset_of_nonneg (farPlaq_subset_of_near hσ ρ)
    fun p _ _ ↦ abs_nonneg _

end

end Aperanton.SpaceFarSum4D

#print axioms Aperanton.SpaceFarSum4D.circNear_trans
#print axioms Aperanton.SpaceFarSum4D.circNear_iff_val
#print axioms Aperanton.SpaceFarSum4D.card_circNear_le
#print axioms Aperanton.SpaceFarSum4D.spaceNear_trans
#print axioms Aperanton.SpaceFarSum4D.not_spaceNear_iff_val'
#print axioms Aperanton.SpaceFarSum4D.farPlaq_subset_of_near
#print axioms Aperanton.SpaceFarSum4D.sum_abs_cubePlaqCov_le_farSum
