/-
  Aperanton.ColdBoxesAlongTheOutsideCouplingsGiveTheGapOfTheOutsideLimit4D
  FROM the outside statement of the continuum limit of SU(2) and cold boxes of bounded physical
  side along its couplings: the limit of the outside statement has the gap, in the variance
  form, along one coordinate.
-/
import Aperanton.OutsideStatementOfTheContinuumLimitOfSU2AndItsLatticeMeasure4D
import Aperanton.PlaquetteEnergySumsClusterInTheVarianceFormOnEveryLargeTorus4D
import Aperanton.TraceAmplitudeWeld4D
import Aperanton.W4RetypedWeld

set_option linter.style.header false
set_option autoImplicit false

/-!
# Cold boxes along the outside couplings give the gap of the outside limit

## What it binds
The outside statement of root 1269 (`YangMills.Wilson.ContinuumLimitFor`, the centred moments of
the smeared plaquette energy, the bare coupling fixed by the reference equation); the library's
swap defect of SU(2); the variance form of the cluster bound on every large torus (root 1266).

## What it proves
* `OG1`, `OG2` (`coefG_refl0`, `coefG_back0`): the smeared energy of a test reflected in the
  coordinate `0`, or translated by lattice steps along it, has the coefficients of the test at
  the reflected, or shifted, plaquettes; the periodic images are reindexed.
* `OG3` (`inWindow_coefG`): a test carried by a slab has coefficients carried by a time window.
  `OG4` (`abs_coefG_le`): a bounded test carried by a box smaller than half the physical side
  has bounded coefficients.
* `OG5` (`smear_eq`), `OG6` (`centeredMoment_eq`): the smeared energy of the outside statement
  is a sum of plaquette energies of the library's configuration, and the centred moments of the
  outside statement are the library's expectations of products of centred energy sums, at half
  the outside coupling.
* `OG7` (`lattice_gap_inequality`): THE LATTICE INEQUALITY.  FROM one cold box of side `N₀` at
  half the outside coupling, on the torus of the outside statement of side `2 L ^ (m + K)` with
  `32 N₀ ≤ L ^ (m + K)`, for tests carried by a slab `τ₁ ≤ x₀ ≤ τ₂`: the centred moment of the
  reflected tests with the tests translated by `τ`, less the square of the centred moment of the
  tests, is at most `(1 / 2) ^ (τ L ^ K / (64 N₀))` times the same with no translation, plus a
  remainder with the factor `(1 / 2) ^ (L ^ (m + K) / (64 N₀))`.
* `OG8` (`energyConst_le`), `remainder_tendsto_zero`: the remainder tends to zero with the side
  of the torus at a fixed cutoff.  `OG9` (`fixed_cutoff_inequality`): the inequality in infinite
  volume at one cutoff, with no remainder.  `OG10` (`gap_of_iterated_limits`): cold boxes of
  physical side at most `ℓ` along the cutoffs give the inequality for the iterated limit, with
  the rate `(1 / 2) ^ (τ / (64 ℓ))`.
* `OG11` (`gap_of_outsideLimitData`): LEMMA 3.  FROM the clauses of the outside statement for
  one sequence of cutoffs (`OutsideLimitData`) and `ColdAlong`: `GapAlongAxisZero S ℓ`.
* `OG12` (`outside_limit_with_gap`): THE JOINT STATEMENT.  FROM
  `ContinuumLimitFor (specialUnitary 2)` and cold boxes of bounded physical side along the
  couplings of every one of its sequences of cutoffs: for every admitted `L` and `g₀` there are
  a sequence of cutoffs and a limit `S` with every clause of the outside statement, and `S` has
  the gap along the coordinate `0`.
* `OG13` (`asymptoticFreedom_in_kernel_units`): along the cutoffs of the outside statement, the
  library's coupling divided by the number of doublings of the cutoff tends to `su2OneLoopStep`.
* `OG14` (`osHasMassGap_of_cluster`): LEMMA 4 ON A DATUM.  An Osterwalder–Schrader datum
  (`OSData`) whose form has the cluster bound at a rate `Δ` on every vector has `OSHasMassGap` at
  `Δ`: on its Hilbert space the semigroup contracts at the rate `Δ` off the vacuum, and the
  vacuum is the only invariant vector.  The datum of the limit of the outside statement is NOT
  built in this module.  It asks: the inequality of `GapAlongAxisZero` on the finite combinations
  of the families and at every real time; the positivity of the reflected form on those
  combinations; the symmetry of the translations for the reflected form.

## The reading of the gap
`GapAlongAxisZero S ℓ` is stated on the Schwinger functions of the limit, which are limits of
CENTRED moments.  For a family of one test it bounds the two-point function of the action
density at the time distance `τ`, normalised by its reflected variance; for a family of `n`
tests it bounds the same for the product of `n` smeared fields.  The rate is `log 2 / (64 ℓ)`
in the physical units of the outside statement, `ℓ` the physical side of the cold boxes.
The reflection is in the coordinate `0` and the translation is along it; the outside statement
reflects the coordinate `3`.  The Schwinger functions of the outside statement are invariant
under the orthogonal group on tests flat at collisions (its clause `euclidean`); this module
does not carry the inequality to the coordinate `3`.

## From which hypotheses
`OG12` has two hypotheses.  (1) `ContinuumLimitFor (specialUnitary 2)`: the outside statement of
root 1269, a hypothesis here; a proof of it is in the outside repository and not in this library.
(2) For every
sequence of cutoffs along which the bare coupling is the least solution of the reference
equation: cold boxes of the library's SU(2), of physical side at most one length, at half the
outside coupling, at all large cutoffs (`ColdAlong`).  No statement of this module derives (2)
for Wilson's weight: it is the gap premise of the library, asked on the couplings of the
outside statement.

## The domain
SU(2); the tori of the outside statement, of side `2 L ^ (m + K)` with `L` odd: no side of a
torus is asked to be a doubling of the side of a cold box.
-/

namespace Aperanton.OutsideGap

open MeasureTheory Filter Topology
open YangMills.Wilson
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.OutsideBridge Aperanton.PlaquetteEnergyCluster4D

noncomputable section

/-! ## Part 1. Points, residues and periodic images -/

/-- The reflection of the coordinate `0` of a point of four-space. -/
def refl0 (x : Point) : Point := fun i => if i = 0 then -x i else x i

/-- The translation of the coordinate `0` of a point by `-s`. -/
def back0 (s : ℝ) (x : Point) : Point := fun i => if i = 0 then x i - s else x i

theorem zmod_val_intCast_real (S : ℕ) [NeZero S] (k : ℤ) :
    ∃ n : ℤ, (((k : ZMod S).val : ℕ) : ℝ) = (k : ℝ) + (S : ℝ) * (n : ℝ) := by
  refine ⟨-(k / (S : ℤ)), ?_⟩
  have h1 : (((k : ZMod S).val : ℕ) : ℤ) = k % (S : ℤ) := ZMod.val_intCast k
  have h2 : k % (S : ℤ) = k - (S : ℤ) * (k / (S : ℤ)) := Int.emod_def k S
  have h3 : (((k : ZMod S).val : ℕ) : ℤ) = k + (S : ℤ) * (-(k / (S : ℤ))) := by
    rw [h1, h2]
    ring
  exact_mod_cast h3

theorem zmod_val_neg_add (S : ℕ) [NeZero S] (t : ZMod S) (b : ℤ) :
    ∃ n : ℤ, (((-t + (b : ZMod S)).val : ℕ) : ℝ) =
      -((t.val : ℕ) : ℝ) + (b : ℝ) + (S : ℝ) * (n : ℝ) := by
  obtain ⟨n, hn⟩ := zmod_val_intCast_real S (-(t.val : ℤ) + b)
  refine ⟨n, ?_⟩
  have e : ((-(t.val : ℤ) + b : ℤ) : ZMod S) = -t + (b : ZMod S) := by
    rw [Int.cast_add, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e] at hn
  rw [hn, Int.cast_add, Int.cast_neg, Int.cast_natCast]

theorem zmod_val_add (S : ℕ) [NeZero S] (t : ZMod S) (b : ℤ) :
    ∃ n : ℤ, (((t + (b : ZMod S)).val : ℕ) : ℝ) =
      ((t.val : ℕ) : ℝ) + (b : ℝ) + (S : ℝ) * (n : ℝ) := by
  obtain ⟨n, hn⟩ := zmod_val_intCast_real S ((t.val : ℤ) + b)
  refine ⟨n, ?_⟩
  have e : (((t.val : ℤ) + b : ℤ) : ZMod S) = t + (b : ZMod S) := by
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e] at hn
  rw [hn, Int.cast_add, Int.cast_natCast]

/-- The reindexing of the periodic images under the reflection. -/
def reflIdx (n : ℤ) : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) where
  toFun z := fun i => if i = 0 then -z i - n else z i
  invFun z := fun i => if i = 0 then -z i - n else z i
  left_inv z := by
    funext i
    change (if i = 0 then -(if i = 0 then -z i - n else z i) - n
      else (if i = 0 then -z i - n else z i)) = z i
    split_ifs <;> ring
  right_inv z := by
    funext i
    change (if i = 0 then -(if i = 0 then -z i - n else z i) - n
      else (if i = 0 then -z i - n else z i)) = z i
    split_ifs <;> ring

/-- The reindexing of the periodic images under a time shift. -/
def shiftIdx (n : ℤ) : (Fin 4 → ℤ) ≃ (Fin 4 → ℤ) where
  toFun z := fun i => if i = 0 then z i - n else z i
  invFun z := fun i => if i = 0 then z i + n else z i
  left_inv z := by
    funext i
    change (if i = 0 then (if i = 0 then z i - n else z i) + n
      else (if i = 0 then z i - n else z i)) = z i
    split_ifs <;> ring
  right_inv z := by
    funext i
    change (if i = 0 then (if i = 0 then z i + n else z i) - n
      else (if i = 0 then z i + n else z i)) = z i
    split_ifs <;> ring

theorem abs_tsum_le_of_subsingleton_support {ι : Type*} (g : ι → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hg : ∀ z, |g z| ≤ A) (h1 : ∀ z z', g z ≠ 0 → g z' ≠ 0 → z = z') : |∑' z, g z| ≤ A := by
  by_cases h : ∃ z₀, g z₀ ≠ 0
  · obtain ⟨z₀, hz₀⟩ := h
    have hs : ∑' z, g z = g z₀ := tsum_eq_single z₀ fun z hz => by
      by_contra hne
      exact hz (h1 z z₀ hne hz₀)
    rw [hs]
    exact hg z₀
  · have h0 : ∀ z, g z = 0 := fun z => by
      by_contra hz
      exact h ⟨z, hz⟩
    simp only [h0, tsum_zero, abs_zero]
    exact hA

/-! ## Part 2. The coefficients of a smeared energy on a box -/

section Generic

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The barycentre of a plaquette in physical units, in the `z`-th periodic image: the lattice
spacing is `a` and the physical side is `side`. -/
def baryG (a side : ℝ) (p : Plaquette4D N) (z : Fin 4 → ℤ) : Point :=
  fun i => ((((p.1 i).val : ℕ) : ℝ) + (if i = p.2.1.1 then 1 / 2 else 0) +
    (if i = p.2.1.2 then 1 / 2 else 0)) * a + side * (z i : ℝ)

/-- The coefficient of a plaquette in the smeared energy of a test: the periodic sum of the test
at the barycentre. -/
def coefG (a side : ℝ) (f : Point → ℝ) (p : Plaquette4D N) : ℝ :=
  ∑' z : Fin 4 → ℤ, f (baryG a side p z)

omit [∀ μ, NeZero (N μ)] in
theorem zero_ne_second (p : Plaquette4D N) : (0 : Fin 4) ≠ p.2.1.2 := fun h => by
  have h1 : p.2.1.1 < p.2.1.2 := p.2.2
  rw [← h] at h1
  exact absurd h1 (Fin.not_lt_zero _)

theorem refl0_baryG (a side : ℝ) (hside : ((N 0 : ℕ) : ℝ) * a = side) (p : Plaquette4D N) :
    ∃ n : ℤ, ∀ z : Fin 4 → ℤ,
      refl0 (baryG a side p z) =
        baryG a side (reflPlaq0 p) (fun i => if i = 0 then -z i - n else z i) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hν : (0 : Fin 4) ≠ ν := zero_ne_second ((x, ⟨(μ, ν), hμν⟩) : Plaquette4D N)
  by_cases hμ : μ = 0
  · subst hμ
    obtain ⟨n, hn⟩ := zmod_val_neg_add (N 0) (x 0) (-1)
    refine ⟨n, fun z => ?_⟩
    have hp : reflPlaq0 ((x, ⟨(0, ν), hμν⟩) : Plaquette4D N) =
        (Function.update x 0 (-x 0 - 1), ⟨(0, ν), hμν⟩) := by
      rw [reflPlaq0_apply]
      simp
    rw [hp]
    have hval : (((-x 0 - 1 : ZMod (N 0)).val : ℕ) : ℝ) =
        -(((x 0).val : ℕ) : ℝ) + ((-1 : ℤ) : ℝ) + ((N 0 : ℕ) : ℝ) * (n : ℝ) := by
      have e : (-x 0 - 1 : ZMod (N 0)) = -x 0 + ((-1 : ℤ) : ZMod (N 0)) := by
        push_cast
        ring
      rw [e]
      exact hn
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [refl0, baryG, eq_self, hν, ↓reduceIte, Function.update_self]
      rw [hval]
      push_cast
      linear_combination (-(n : ℝ)) * hside
    · simp only [refl0, baryG, hi, ↓reduceIte, Function.update_of_ne hi]
  · have hμ0 : (0 : Fin 4) ≠ μ := fun h => hμ h.symm
    obtain ⟨n, hn⟩ := zmod_val_neg_add (N 0) (x 0) 0
    refine ⟨n, fun z => ?_⟩
    have hp : reflPlaq0 ((x, ⟨(μ, ν), hμν⟩) : Plaquette4D N) =
        (reflSite0 x, ⟨(μ, ν), hμν⟩) := by
      rw [reflPlaq0_apply]
      simp [hμ]
    rw [hp]
    have hval : (((-x 0 : ZMod (N 0)).val : ℕ) : ℝ) =
        -(((x 0).val : ℕ) : ℝ) + ((0 : ℤ) : ℝ) + ((N 0 : ℕ) : ℝ) * (n : ℝ) := by
      have e : (-x 0 : ZMod (N 0)) = -x 0 + ((0 : ℤ) : ZMod (N 0)) := by
        simp
      rw [e]
      exact hn
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [refl0, baryG, reflSite0, eq_self, hμ0, hν, ↓reduceIte, Function.update_self]
      rw [hval]
      push_cast
      linear_combination (-(n : ℝ)) * hside
    · simp only [refl0, baryG, reflSite0, hi, ↓reduceIte, Function.update_of_ne hi]

/-- **`OG1`.** The coefficients of the reflected test are the coefficients of the test at the
reflected plaquettes. -/
theorem coefG_refl0 (a side : ℝ) (hside : ((N 0 : ℕ) : ℝ) * a = side) (f : Point → ℝ)
    (p : Plaquette4D N) :
    coefG a side (fun x => f (refl0 x)) p = coefG a side f (reflPlaq0 p) := by
  obtain ⟨n, hn⟩ := refl0_baryG a side hside p
  unfold coefG
  simp only [hn]
  exact (reflIdx n).tsum_eq (fun z => f (baryG a side (reflPlaq0 p) z))

theorem back0_baryG (a side : ℝ) (hside : ((N 0 : ℕ) : ℝ) * a = side) (J : ℤ)
    (p : Plaquette4D N) :
    ∃ n : ℤ, ∀ z : Fin 4 → ℤ,
      back0 ((J : ℝ) * a) (baryG a side p z) =
        baryG a side ((shift0PlaqEquiv J).symm p) (fun i => if i = 0 then z i - n else z i) := by
  rcases p with ⟨x, pq⟩
  obtain ⟨n, hn⟩ := zmod_val_add (N 0) (x 0) (-J)
  refine ⟨n, fun z => ?_⟩
  have hp : (shift0PlaqEquiv J).symm ((x, pq) : Plaquette4D N) =
      (Function.update x 0 (x 0 + ((-J : ℤ) : ZMod (N 0))), pq) := rfl
  rw [hp]
  funext i
  by_cases hi : i = 0
  · subst hi
    simp only [back0, baryG, eq_self, ↓reduceIte, Function.update_self]
    rw [hn]
    push_cast
    linear_combination (-(n : ℝ)) * hside
  · simp only [back0, baryG, hi, ↓reduceIte, Function.update_of_ne hi]

/-- **`OG2`.** The coefficients of the test translated by `J` lattice steps along the coordinate
`0` are the coefficients of the test at the plaquettes shifted back by `J`. -/
theorem coefG_back0 (a side : ℝ) (hside : ((N 0 : ℕ) : ℝ) * a = side) (f : Point → ℝ) (J : ℤ)
    (p : Plaquette4D N) :
    coefG a side (fun x => f (back0 ((J : ℝ) * a) x)) p =
      coefG a side f ((shift0PlaqEquiv J).symm p) := by
  obtain ⟨n, hn⟩ := back0_baryG a side hside J p
  unfold coefG
  simp only [hn]
  exact (shiftIdx n).tsum_eq (fun z => f (baryG a side ((shift0PlaqEquiv J).symm p) z))

/-- **`OG3`.** A test carried by the slab `k₁ a ≤ x₀ ≤ k₂ a`, on a box whose physical side is
larger than `k₂ a`, has coefficients carried by the time window that starts at the slice `k₁`
and has the width `k₂ - k₁`. -/
theorem inWindow_coefG (a side : ℝ) (ha : 0 < a) (hside : ((N 0 : ℕ) : ℝ) * a = side)
    (f : Point → ℝ) (k₁ k₂ : ℕ)
    (hf : ∀ x, f x ≠ 0 → (k₁ : ℝ) * a ≤ x 0 ∧ x 0 ≤ (k₂ : ℝ) * a)
    (hfit : (k₂ : ℝ) * a < side) :
    InWindow k₁ (k₂ - k₁) (coefG a side f : Plaquette4D N → ℝ) := by
  intro p hp
  have hex : ∃ z, f (baryG a side p z) ≠ 0 := by
    by_contra hno
    apply hp
    unfold coefG
    have h0 : ∀ z, f (baryG a side p z) = 0 := fun z => by
      by_contra hz
      exact hno ⟨z, hz⟩
    simp only [h0, tsum_zero]
  obtain ⟨z, hz⟩ := hex
  obtain ⟨h1, h2⟩ := hf _ hz
  have hvlt : (p.1 0).val < N 0 := ZMod.val_lt (p.1 0)
  have hvR : (((p.1 0).val : ℕ) : ℝ) + 1 ≤ ((N 0 : ℕ) : ℝ) := by exact_mod_cast hvlt
  have h2nd : (if (0 : Fin 4) = p.2.1.2 then (1 / 2 : ℝ) else 0) = 0 := by
    simp only [zero_ne_second p, ↓reduceIte]
  have hb : baryG a side p z 0 = ((((p.1 0).val : ℕ) : ℝ) +
      (if (0 : Fin 4) = p.2.1.1 then (1 / 2 : ℝ) else 0)) * a + side * (z 0 : ℝ) := by
    simp only [baryG, h2nd, add_zero]
  rw [hb] at h1 h2
  have he0 : (0 : ℝ) ≤ (if (0 : Fin 4) = p.2.1.1 then (1 / 2 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have he1 : (if (0 : Fin 4) = p.2.1.1 then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
    split_ifs <;> norm_num
  have hv0 : (0 : ℝ) ≤ (((p.1 0).val : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk1 : (0 : ℝ) ≤ (k₁ : ℝ) := Nat.cast_nonneg _
  have hsidepos : 0 < side := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k₂) ha.le) hfit
  have hlt : ((((p.1 0).val : ℕ) : ℝ) +
      (if (0 : Fin 4) = p.2.1.1 then (1 / 2 : ℝ) else 0)) * a < side := by
    rw [← hside]
    exact mul_lt_mul_of_pos_right (by linarith) ha
  have hnn : 0 ≤ ((((p.1 0).val : ℕ) : ℝ) +
      (if (0 : Fin 4) = p.2.1.1 then (1 / 2 : ℝ) else 0)) * a :=
    mul_nonneg (by linarith) ha.le
  have hz0 : z 0 = 0 := by
    rcases lt_trichotomy (z 0) 0 with hneg | hzero | hpos
    · exfalso
      have hzi : z 0 ≤ -1 := by omega
      have hz1 : (z 0 : ℝ) ≤ -1 := by exact_mod_cast hzi
      have hs : side * (z 0 : ℝ) ≤ side * (-1) := mul_le_mul_of_nonneg_left hz1 hsidepos.le
      linarith [mul_nonneg hk1 ha.le]
    · exact hzero
    · exfalso
      have hzi : 1 ≤ z 0 := by omega
      have hz1 : (1 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast hzi
      have hs : side * 1 ≤ side * (z 0 : ℝ) := mul_le_mul_of_nonneg_left hz1 hsidepos.le
      linarith
  rw [hz0, Int.cast_zero, mul_zero, add_zero] at h1 h2
  have h1' : (k₁ : ℝ) ≤ (((p.1 0).val : ℕ) : ℝ) +
      (if (0 : Fin 4) = p.2.1.1 then (1 / 2 : ℝ) else 0) := le_of_mul_le_mul_right h1 ha
  have h2' : (((p.1 0).val : ℕ) : ℝ) +
      (if (0 : Fin 4) = p.2.1.1 then (1 / 2 : ℝ) else 0) ≤ (k₂ : ℝ) :=
    le_of_mul_le_mul_right h2 ha
  by_cases hT : p.2.1.1 = 0
  · have hee : (if (0 : Fin 4) = p.2.1.1 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      split_ifs with h
      · rfl
      · exact absurd hT.symm h
    rw [hee] at h1' h2'
    have hk1v : k₁ ≤ (p.1 0).val := by
      have h3 : (k₁ : ℝ) < (((p.1 0).val + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have h4 : k₁ < (p.1 0).val + 1 := by exact_mod_cast h3
      omega
    have hvk2 : (p.1 0).val < k₂ := by
      have h3 : (((p.1 0).val : ℕ) : ℝ) < (k₂ : ℝ) := by linarith
      exact_mod_cast h3
    refine ⟨(p.1 0).val - k₁, ?_, ?_⟩
    · rw [Nat.add_sub_cancel' hk1v, ZMod.natCast_zmod_val]
    · split_ifs with h
      · omega
      · exact absurd hT h
  · have hee : (if (0 : Fin 4) = p.2.1.1 then (1 / 2 : ℝ) else 0) = 0 := by
      split_ifs with h
      · exact absurd h.symm hT
      · rfl
    rw [hee, add_zero] at h1' h2'
    have hk1v : k₁ ≤ (p.1 0).val := by exact_mod_cast h1'
    have hvk2 : (p.1 0).val ≤ k₂ := by exact_mod_cast h2'
    refine ⟨(p.1 0).val - k₁, ?_, ?_⟩
    · rw [Nat.add_sub_cancel' hk1v, ZMod.natCast_zmod_val]
    · split_ifs with h
      · exact absurd h hT
      · omega

omit [∀ μ, NeZero (N μ)] in
/-- **`OG4`.** A bounded test carried by a box smaller than half the physical side has
coefficients bounded by the bound of the test: at most one periodic image meets the box. -/
theorem abs_coefG_le (a side : ℝ) (f : Point → ℝ) {A R : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, |f x| ≤ A) (hbox : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hR : 2 * R < side)
    (p : Plaquette4D N) : |coefG a side f p| ≤ A := by
  unfold coefG
  apply abs_tsum_le_of_subsingleton_support _ hA0 (fun z => hA _)
  intro z z' hz hz'
  funext i
  have h1 := hbox _ hz i
  have h2 := hbox _ hz' i
  have hd : baryG a side p z i - baryG a side p z' i = side * ((z i : ℝ) - (z' i : ℝ)) := by
    simp only [baryG]
    ring
  have habs : |side * ((z i : ℝ) - (z' i : ℝ))| ≤ 2 * R := by
    rw [← hd]
    calc |baryG a side p z i - baryG a side p z' i|
        ≤ |baryG a side p z i| + |baryG a side p z' i| := abs_sub _ _
      _ ≤ 2 * R := by linarith
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) h1
  have hsidepos : 0 < side := by linarith
  by_contra hne
  have hint : (1 : ℤ) ≤ |z i - z' i| := Int.one_le_abs (sub_ne_zero.mpr hne)
  have hreal : (1 : ℝ) ≤ |(z i : ℝ) - (z' i : ℝ)| := by exact_mod_cast hint
  rw [abs_mul, abs_of_pos hsidepos] at habs
  have hmul := mul_le_mul_of_nonneg_left hreal hsidepos.le
  linarith

theorem sum_abs_coefG_le (a side : ℝ) (f : Point → ℝ) {A R : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, |f x| ≤ A) (hbox : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hR : 2 * R < side) :
    ∑ p : Plaquette4D N, |coefG a side f p| ≤ A * (Fintype.card (Plaquette4D N) : ℝ) := by
  calc ∑ p : Plaquette4D N, |coefG a side f p|
      ≤ ∑ _p : Plaquette4D N, A :=
        Finset.sum_le_sum fun p _ => abs_coefG_le a side f hA0 hA hbox hR p
    _ = A * (Fintype.card (Plaquette4D N) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end Generic


/-! ## Part 3. The smeared energy of the outside statement on the library's box -/

section Outside

variable {M : GaugeModel}

/-- The lattice spacing of the outside statement at the cutoff `K`. -/
def spacing (L K : ℕ) : ℝ := (L : ℝ) ^ (-(K : ℤ))

theorem spacing_pos (L K : ℕ) [NeZero L] : 0 < spacing L K :=
  zpow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _

theorem pow_mul_spacing (L K : ℕ) [NeZero L] : ((L ^ K : ℕ) : ℝ) * spacing L K = 1 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  unfold spacing
  rw [Nat.cast_pow, zpow_neg, zpow_natCast]
  exact mul_inv_cancel₀ (pow_ne_zero K hL)

theorem nat_mul_pow_mul_spacing (L K τ : ℕ) [NeZero L] :
    ((τ * L ^ K : ℕ) : ℝ) * spacing L K = (τ : ℝ) := by
  have h := pow_mul_spacing L K
  rw [Nat.cast_mul]
  linear_combination (τ : ℝ) * h

theorem side_eq (L m K : ℕ) [NeZero L] :
    ((cube4 (siteCount L m K) 0 : ℕ) : ℝ) * spacing L K = physicalSide L m := by
  have h := pow_mul_spacing L K
  change ((2 * L ^ (m + K) : ℕ) : ℝ) * spacing L K = 2 * (L : ℝ) ^ m
  rw [pow_add]
  push_cast
  push_cast at h
  linear_combination (2 * (L : ℝ) ^ m) * h

/-- The coefficients of the smeared energy of the outside statement on the plaquettes of the
library's box. -/
def cf (L m K : ℕ) (f : Point → ℝ) : Plaquette4D (cube4 (siteCount L m K)) → ℝ :=
  coefG (spacing L K) (physicalSide L m) f

local notation "EV(" L ", " m ", " K ", " β ")" =>
  ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 (siteCount L m K))

/-- **`OG5`.** The smeared energy of the outside statement is a sum of plaquette energies of the
library's configuration. -/
theorem smear_eq (ι : CarrierIso M) (L m K : ℕ) [NeZero L] (f : Point → ℝ)
    (U : Field M (siteCount L m K)) :
    smear M L m K f U =
      energySum su2GaugeCarrier.rep (cf L m K f) (toLinks ι (siteCount L m K) U) := by
  unfold smear energySum
  have h := (faceEquiv (siteCount L m K)).sum_comp
    (fun p : Plaquette4D (cube4 (siteCount L m K)) =>
      cf L m K f p * (1 - charPlaq SU2Group su2GaugeCarrier.rep
        (plaquetteHolonomy4D (toLinks ι (siteCount L m K) U) p) / ((2 : ℕ) : ℝ)))
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [energy_eq ι]
  have hcoef : cf L m K f (faceEquiv (siteCount L m K) q) =
      ∑' z : Fin 4 → ℤ, f (fun i => (((q.1.1 i).val : ℝ) +
        (if i = q.1.2.1 then 1 / 2 else 0) + (if i = q.1.2.2 then 1 / 2 else 0)) *
          (L : ℝ) ^ (-(K : ℤ)) + physicalSide L m * (z i : ℝ)) := rfl
  rw [hcoef]
  have hch : su2GaugeCarrier.wilsonPlaq (plaquetteHolonomy4D
      (toLinks ι (siteCount L m K) U) (faceEquiv (siteCount L m K) q)) =
      charPlaq SU2Group su2GaugeCarrier.rep (plaquetteHolonomy4D
        (toLinks ι (siteCount L m K) U) (faceEquiv (siteCount L m K) q)) := rfl
  rw [hch]
  push_cast
  ring

theorem integral_smear (ι : CarrierIso M) (L m K : ℕ) [NeZero L] (β : ℝ) (f : Point → ℝ) :
    ∫ U, smear M L m K f U ∂(law M (siteCount L m K) β) =
      EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K f)) := by
  rw [integral_law ι]
  congr 1
  funext W
  rw [smear_eq ι, toLinks_ofLinks]

/-- **`OG6`.** The centred moment of the outside statement is the library's expectation of the
product of the centred energy sums. -/
theorem centeredMoment_eq (ι : CarrierIso M) (L m K : ℕ) [NeZero L] (β : ℝ) {n : ℕ}
    (f : Fin n → Point → ℝ) :
    centeredMoment M L m K β f =
      EV(L, m, K, β) (centredProduct su2GaugeCarrier.rep (fun i => cf L m K (f i))
        (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i))))) := by
  unfold centeredMoment
  simp only [integral_smear ι]
  rw [integral_law ι]
  congr 1
  funext W
  unfold centredProduct
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [smear_eq ι, toLinks_ofLinks]

theorem centeredMoment_append (ι : CarrierIso M) (L m K : ℕ) [NeZero L] (β : ℝ) {n k : ℕ}
    (a : Fin n → Point → ℝ) (b : Fin k → Point → ℝ) :
    centeredMoment M L m K β (Fin.append a b) =
      EV(L, m, K, β) (fun W =>
        centredProduct su2GaugeCarrier.rep (fun i => cf L m K (a i))
            (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (a i)))) W *
          centredProduct su2GaugeCarrier.rep (fun i => cf L m K (b i))
            (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (b i)))) W) := by
  rw [centeredMoment_eq ι]
  congr 1
  funext W
  unfold centredProduct
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem centredProduct_refl (L m K : ℕ) [NeZero L] (β : ℝ) {n : ℕ} (f : Fin n → Point → ℝ)
    (W : Link4D (cube4 (siteCount L m K)) → SU2Group) :
    centredProduct su2GaugeCarrier.rep (fun i => cf L m K (fun x => f i (refl0 x)))
        (fun i => EV(L, m, K, β)
          (energySum su2GaugeCarrier.rep (cf L m K (fun x => f i (refl0 x))))) W =
      centredProduct su2GaugeCarrier.rep (fun i => cf L m K (f i))
        (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i))))
        (reflLinkConfig0 W) := by
  have hc : ∀ i, cf L m K (fun x => f i (refl0 x)) =
      fun p => cf L m K (f i) (reflPlaq0 p) := fun i =>
    funext fun p => coefG_refl0 (spacing L K) (physicalSide L m) (side_eq L m K) (f i) p
  have hm : ∀ i, EV(L, m, K, β) (energySum su2GaugeCarrier.rep
      (fun p => cf L m K (f i) (reflPlaq0 p))) =
      EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i))) := fun i => by
    have h := ymExpect4D_reflLinkConfig0 (G := SU2Group) su2GaugeCarrier.wilsonPlaq_conj
      su2GaugeCarrier.wilsonPlaq_inv (β / 2) (cube4 (siteCount L m K))
      (energySum su2GaugeCarrier.rep (cf L m K (f i)))
    rw [← h]
    congr 1
    funext V
    rw [energySum_reflLinkConfig0]
  unfold centredProduct
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [hc i, hm i, energySum_reflLinkConfig0]

theorem centredProduct_back (L m K : ℕ) [NeZero L] (β : ℝ) {n : ℕ} (f : Fin n → Point → ℝ)
    (J : ℤ) (W : Link4D (cube4 (siteCount L m K)) → SU2Group) :
    centredProduct su2GaugeCarrier.rep
        (fun i => cf L m K (fun x => f i (back0 ((J : ℝ) * spacing L K) x)))
        (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep
          (cf L m K (fun x => f i (back0 ((J : ℝ) * spacing L K) x))))) W =
      centredProduct su2GaugeCarrier.rep (fun i => cf L m K (f i))
        (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i))))
        (shift0Conf J W) := by
  have hc : ∀ i, cf L m K (fun x => f i (back0 ((J : ℝ) * spacing L K) x)) =
      fun p => cf L m K (f i) ((shift0PlaqEquiv J).symm p) := fun i =>
    funext fun p => coefG_back0 (spacing L K) (physicalSide L m) (side_eq L m K) (f i) J p
  have hm : ∀ i, EV(L, m, K, β) (energySum su2GaugeCarrier.rep
      (fun p => cf L m K (f i) ((shift0PlaqEquiv J).symm p))) =
      EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i))) := fun i => by
    have h := ymExpect4D_shift0Conf SU2Group su2GaugeCarrier.wilsonPlaq (β / 2)
      (cube4 (siteCount L m K)) J (energySum su2GaugeCarrier.rep (cf L m K (f i)))
    rw [← h]
    congr 1
    funext V
    rw [energySum_shift0Conf]
  unfold centredProduct
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [hc i, hm i, energySum_shift0Conf]

/-- **`OG7`. THE LATTICE INEQUALITY.**  FROM one cold box of side `N₀` at half the outside
coupling: on the torus of the outside statement of side `2 L ^ (m + K)` with
`32 N₀ ≤ L ^ (m + K)`, for tests carried by the slab `τ₁ ≤ x₀ ≤ τ₂` with `2 τ₂ + τ ≤ L ^ m`:
the centred moment of the reflected tests with the tests translated by `τ`, less the square of
the centred moment of the tests, is at most `(1 / 2) ^ (τ L ^ K / (64 N₀))` times the same with
no translation, plus a remainder that carries `(1 / 2) ^ (L ^ (m + K) / (64 N₀))`. -/
theorem lattice_gap_inequality (ι : CarrierIso M) (L m K : ℕ) [NeZero L] {β : ℝ} (hβ : 0 < β)
    {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) N₀ ≤ 1 / 80)
    (hfar : 32 * N₀ ≤ L ^ (m + K))
    {n : ℕ} (f : Fin n → Point → ℝ) (τ₁ τ₂ τ : ℕ) (hτ1 : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    (hgeom : 2 * τ₂ + τ ≤ L ^ m)
    (hf : ∀ i x, f i x ≠ 0 → (τ₁ : ℝ) ≤ x 0 ∧ x 0 ≤ (τ₂ : ℝ)) :
    |centeredMoment M L m K β (Fin.append (fun i x => f i (refl0 x))
          (fun i x => f i (back0 (τ : ℝ) x))) - centeredMoment M L m K β f ^ 2| ≤
      (1 / 2 : ℝ) ^ (((τ * L ^ K : ℕ) : ℝ) / (64 * (N₀ : ℝ))) *
          max (centeredMoment M L m K β (Fin.append (fun i x => f i (refl0 x)) f) -
            centeredMoment M L m K β f ^ 2) 0 +
        (3 / 5) * energyConst 2 (fun i => cf L m K (f i))
            (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i)))) ^ 2 *
          (1 / 2 : ℝ) ^ (((L ^ (m + K) : ℕ) : ℝ) / (64 * (N₀ : ℝ))) := by
  have hXpos : 0 < L ^ K := pow_pos (NeZero.pos L) _
  have hYpos : 0 < L ^ m := pow_pos (NeZero.pos L) _
  have h1 : centeredMoment M L m K β (Fin.append (fun i x => f i (refl0 x))
        (fun i x => f i (back0 (τ : ℝ) x))) =
      EV(L, m, K, β) (fun W =>
        centredProduct su2GaugeCarrier.rep (fun i => cf L m K (f i))
            (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i))))
            (reflLinkConfig0 W) *
          centredProduct su2GaugeCarrier.rep (fun i => cf L m K (f i))
            (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i))))
            (shift0Conf ((τ * L ^ K : ℕ) : ℤ) W)) := by
    rw [centeredMoment_append ι]
    congr 1
    funext W
    rw [centredProduct_refl L m K β f W]
    have hb := centredProduct_back L m K β f ((τ * L ^ K : ℕ) : ℤ) W
    have hJ : (((τ * L ^ K : ℕ) : ℤ) : ℝ) * spacing L K = (τ : ℝ) := by
      rw [Int.cast_natCast]
      exact nat_mul_pow_mul_spacing L K τ
    rw [hJ] at hb
    rw [hb]
  have h2 : centeredMoment M L m K β (Fin.append (fun i x => f i (refl0 x)) f) =
      EV(L, m, K, β) (fun W =>
        centredProduct su2GaugeCarrier.rep (fun i => cf L m K (f i))
            (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i))))
            (reflLinkConfig0 W) *
          centredProduct su2GaugeCarrier.rep (fun i => cf L m K (f i))
            (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i)))) W) := by
    rw [centeredMoment_append ι]
    congr 1
    funext W
    rw [centredProduct_refl L m K β f W]
  have h3 := centeredMoment_eq ι L m K β f
  have hwin : ∀ i, InWindow (τ₁ * L ^ K - 1 + 1) ((τ₂ - τ₁) * L ^ K) (cf L m K (f i)) := by
    intro i
    have ha1 : 1 ≤ τ₁ * L ^ K := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hfit : ((τ₂ * L ^ K : ℕ) : ℝ) * spacing L K < physicalSide L m := by
      rw [nat_mul_pow_mul_spacing]
      have h4 : τ₂ ≤ L ^ m := by omega
      have h5 : (τ₂ : ℝ) ≤ ((L ^ m : ℕ) : ℝ) := by exact_mod_cast h4
      have h6 : (0 : ℝ) < ((L ^ m : ℕ) : ℝ) := by exact_mod_cast hYpos
      unfold physicalSide
      push_cast at h5 h6 ⊢
      linarith
    have hw := inWindow_coefG (spacing L K) (physicalSide L m) (spacing_pos L K)
      (side_eq L m K) (f i) (τ₁ * L ^ K) (τ₂ * L ^ K)
      (fun x hx => by
        rw [nat_mul_pow_mul_spacing, nat_mul_pow_mul_spacing]
        exact hf i x hx) hfit
    rw [Nat.sub_add_cancel ha1, Nat.sub_mul]
    exact hw
  have hN' : L ^ (m + K) = L ^ m * L ^ K := pow_add L m K
  have ha1 : 1 ≤ τ₁ * L ^ K := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have ha12 : τ₁ * L ^ K ≤ τ₂ * L ^ K := Nat.mul_le_mul_right _ hτ
  have hg : 2 * (τ₂ * L ^ K) + τ * L ^ K ≤ L ^ (m + K) := by
    rw [hN']
    calc 2 * (τ₂ * L ^ K) + τ * L ^ K = (2 * τ₂ + τ) * L ^ K := by ring
      _ ≤ L ^ m * L ^ K := Nat.mul_le_mul_right _ hgeom
  have hw : (τ₂ - τ₁) * L ^ K = τ₂ * L ^ K - τ₁ * L ^ K := Nat.sub_mul _ _ _
  have hLeq : 2 * ((τ₂ - τ₁) * L ^ K + 1) + (2 * (τ₁ * L ^ K - 1) + 1) + τ * L ^ K +
      (2 * L ^ (m + K) - (2 * (τ₂ * L ^ K) + τ * L ^ K + 1)) = 2 * L ^ (m + K) := by
    rw [hw]
    omega
  have hg' : L ^ (m + K) ≤ 2 * L ^ (m + K) - (2 * (τ₂ * L ^ K) + τ * L ^ K + 1) + 1 := by
    omega
  have : NeZero (L ^ (m + K)) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  have hmain := energy_variance_cluster_cube su2GaugeCarrier (half_pos hβ) hN₀ hcold
    (L ^ (m + K)) hfar n (τ₁ * L ^ K - 1) ((τ₂ - τ₁) * L ^ K) (τ * L ^ K)
    (2 * L ^ (m + K) - (2 * (τ₂ * L ^ K) + τ * L ^ K + 1)) hLeq hg'
    (fun i => cf L m K (f i))
    (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i)))) hwin
  rw [h1, h2, h3]
  exact hmain

theorem card_plaquette_cube (S : ℕ) [NeZero S] :
    Fintype.card (Plaquette4D (cube4 S)) = 6 * S ^ 4 := by
  have h1 : Fintype.card (Plaquette4D (cube4 S)) =
      Fintype.card (Site4D (cube4 S)) * Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } :=
    Fintype.card_prod _ _
  have h6 : Fintype.card { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } = 6 := by decide
  have hS : Fintype.card (Site4D (cube4 S)) = S ^ 4 := by
    have hcard : ∀ a : Fin 4, Fintype.card (ZMod (cube4 S a)) = S := fun a => ZMod.card _
    rw [Fintype.card_pi, Finset.prod_congr rfl (fun a _ => hcard a), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [h1, h6, hS]
  ring

/-- **`OG8`.** The constant of the remainder is at most a power of the number of plaquettes. -/
theorem energyConst_le (L m K : ℕ) [NeZero L] (β : ℝ) {n : ℕ} (f : Fin n → Point → ℝ)
    {A R : ℝ} (hA0 : 0 ≤ A) (hA : ∀ i x, |f i x| ≤ A)
    (hbox : ∀ i x, f i x ≠ 0 → ∀ μ, |x μ| ≤ R) (hR : 2 * R < physicalSide L m) :
    energyConst 2 (fun i => cf L m K (f i))
        (fun i => EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i)))) ≤
      (7 * A * (Fintype.card (Plaquette4D (cube4 (siteCount L m K))) : ℝ)) ^ n := by
  have hs : Continuous su2GaugeCarrier.wilsonPlaq := su2GaugeCarrier.continuous_wilsonPlaq
  have hsum : ∀ i, ∑ p, |cf L m K (f i) p| ≤
      A * (Fintype.card (Plaquette4D (cube4 (siteCount L m K))) : ℝ) := fun i =>
    sum_abs_coefG_le (spacing L K) (physicalSide L m) (f i) hA0 (hA i) (hbox i) hR
  have hsum0 : ∀ i, 0 ≤ ∑ p, |cf L m K (f i) p| := fun i =>
    Finset.sum_nonneg fun p _ => abs_nonneg _
  have hpt : ∀ i (W : Link4D (cube4 (siteCount L m K)) → SU2Group),
      |energySum su2GaugeCarrier.rep (cf L m K (f i)) W| ≤ 2 * ∑ p, |cf L m K (f i) p| := by
    intro i W
    unfold energySum
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hch := abs_charPlaq_le_dim SU2Group su2GaugeCarrier.rep
      (plaquetteHolonomy4D W p)
    rw [abs_le] at hch ⊢
    push_cast at hch ⊢
    constructor <;> linarith [hch.1, hch.2]
  have hmean : ∀ i, |EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i)))| ≤
      2 * ∑ p, |cf L m K (f i) p| := by
    intro i
    have h := abs_ymExpect4D_le (G := SU2Group) hs (β / 2)
      (energySum su2GaugeCarrier.rep (cf L m K (f i)))
      (H := fun _ => 2 * ∑ p, |cf L m K (f i) p|) continuous_const (hpt i)
    rw [ymExpect4D_const (G := SU2Group) hs] at h
    exact h
  unfold energyConst
  calc ∏ i, (2 * (2 * ((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) * (∑ p, |cf L m K (f i) p|) +
        |EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i)))|)
      ≤ ∏ _i : Fin n,
          (7 * A * (Fintype.card (Plaquette4D (cube4 (siteCount L m K))) : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
        · have := hsum0 i
          have := abs_nonneg
            (EV(L, m, K, β) (energySum su2GaugeCarrier.rep (cf L m K (f i))))
          push_cast
          nlinarith
        · have h1 := hsum i
          have h2 := hmean i
          have h3 := hsum0 i
          push_cast
          nlinarith
    _ = (7 * A * (Fintype.card (Plaquette4D (cube4 (siteCount L m K))) : ℝ)) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Outside

/-! ## Part 4. The two limits -/

section Limits

variable {M : GaugeModel}

local notation "EV(" L ", " m ", " K ", " β ")" =>
  ymExpect4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) (cube4 (siteCount L m K))

theorem energyConst_nonneg (d : ℕ) {B : Fin 4 → ℕ} [∀ μ, NeZero (B μ)] {n : ℕ}
    (c : Fin n → Plaquette4D B → ℝ) (m : Fin n → ℝ) : 0 ≤ energyConst d c m := by
  unfold energyConst
  refine Finset.prod_nonneg fun i _ => ?_
  have h1 : 0 ≤ ∑ p, |c i p| := Finset.sum_nonneg fun p _ => abs_nonneg _
  have h2 : (0 : ℝ) ≤ 2 * (2 * (d : ℝ) + 1) / (d : ℝ) := by positivity
  exact add_nonneg (mul_nonneg h2 h1) (abs_nonneg _)

theorem tendsto_pow_of_physicalSide (L : ℕ) (mt : ℕ → ℕ)
    (hv : Tendsto (fun t => physicalSide L (mt t)) atTop atTop) :
    Tendsto (fun t => L ^ mt t) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine (hv.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr fun t => ?_
  unfold physicalSide
  push_cast
  ring

theorem tendsto_pow_add_of_physicalSide (L K : ℕ) [NeZero L] (mt : ℕ → ℕ)
    (hv : Tendsto (fun t => physicalSide L (mt t)) atTop atTop) :
    Tendsto (fun t => L ^ (mt t + K)) atTop atTop := by
  refine tendsto_atTop_mono (fun t => ?_) (tendsto_pow_of_physicalSide L mt hv)
  rw [pow_add]
  exact Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos L) K)

/-- The remainder of the lattice inequality tends to zero with the side of the torus. -/
theorem remainder_tendsto_zero (L K : ℕ) [NeZero L] {N₀ : ℕ} (hN₀ : 0 < N₀) (A : ℝ) (n : ℕ)
    (mt : ℕ → ℕ) (hv : Tendsto (fun t => physicalSide L (mt t)) atTop atTop) :
    Tendsto (fun t => (3 / 5 : ℝ) *
        ((7 * A * ((6 * (2 * L ^ (mt t + K)) ^ 4 : ℕ) : ℝ)) ^ n) ^ 2 *
      (1 / 2 : ℝ) ^ (((L ^ (mt t + K) : ℕ) : ℝ) / (64 * (N₀ : ℝ)))) atTop (𝓝 0) := by
  have hN0R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hN0ne : (N₀ : ℝ) ≠ 0 := hN0R.ne'
  have hr0 : 0 < (1 / 2 : ℝ) ^ (1 / (64 * (N₀ : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : (1 / 2 : ℝ) ^ (1 / (64 * (N₀ : ℝ))) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have habs : |(1 / 2 : ℝ) ^ (1 / (64 * (N₀ : ℝ)))| < 1 := by
    rw [abs_of_pos hr0]
    exact hr1
  have hx := tendsto_pow_add_of_physicalSide L K mt hv
  have hbase := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (8 * n) habs).comp hx
  have hconst := hbase.const_mul ((3 / 5 : ℝ) * (672 * A) ^ (2 * n))
  rw [mul_zero] at hconst
  refine hconst.congr fun t => ?_
  have hpow : (1 / 2 : ℝ) ^ (((L ^ (mt t + K) : ℕ) : ℝ) / (64 * (N₀ : ℝ))) =
      ((1 / 2 : ℝ) ^ (1 / (64 * (N₀ : ℝ)))) ^ (L ^ (mt t + K)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  rw [hpow]
  simp only [Function.comp]
  push_cast
  ring

/-- **`OG9`. THE INEQUALITY AT ONE CUTOFF, IN INFINITE VOLUME.** -/
theorem fixed_cutoff_inequality (ι : CarrierIso M) (L K : ℕ) [NeZero L] (mt : ℕ → ℕ)
    (hv : Tendsto (fun t => physicalSide L (mt t)) atTop atTop)
    {β : ℝ} (hβ : 0 < β) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hcold : swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β / 2) N₀ ≤ 1 / 80)
    {n : ℕ} (f : Fin n → Point → ℝ) (τ₁ τ₂ τ : ℕ) (hτ1 : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    (hf : ∀ i x, f i x ≠ 0 → (τ₁ : ℝ) ≤ x 0 ∧ x 0 ≤ (τ₂ : ℝ))
    {A R : ℝ} (hA0 : 0 ≤ A) (hA : ∀ i x, |f i x| ≤ A)
    (hbox : ∀ i x, f i x ≠ 0 → ∀ μ, |x μ| ≤ R)
    {a₁ a₂ a₃ : ℝ}
    (h₁ : Tendsto (fun t => centeredMoment M L (mt t) K β
      (Fin.append (fun i x => f i (refl0 x)) (fun i x => f i (back0 (τ : ℝ) x)))) atTop (𝓝 a₁))
    (h₂ : Tendsto (fun t => centeredMoment M L (mt t) K β
      (Fin.append (fun i x => f i (refl0 x)) f)) atTop (𝓝 a₂))
    (h₃ : Tendsto (fun t => centeredMoment M L (mt t) K β f) atTop (𝓝 a₃)) :
    |a₁ - a₃ ^ 2| ≤
      (1 / 2 : ℝ) ^ (((τ * L ^ K : ℕ) : ℝ) / (64 * (N₀ : ℝ))) * max (a₂ - a₃ ^ 2) 0 := by
  have hx := tendsto_pow_add_of_physicalSide L K mt hv
  have hy := tendsto_pow_of_physicalSide L mt hv
  have hev : ∀ᶠ t in atTop, 32 * N₀ ≤ L ^ (mt t + K) ∧ 2 * τ₂ + τ ≤ L ^ (mt t) ∧
      2 * R < physicalSide L (mt t) :=
    ((hx.eventually_ge_atTop (32 * N₀)).and
      ((hy.eventually_ge_atTop (2 * τ₂ + τ)).and (hv.eventually_gt_atTop (2 * R))))
  have herr := remainder_tendsto_zero L K hN₀ A n mt hv
  have hLHS := (h₁.sub (h₃.pow 2)).abs
  have hRHS := ((((h₂.sub (h₃.pow 2)).max
    (tendsto_const_nhds (x := (0 : ℝ)))).const_mul
      ((1 / 2 : ℝ) ^ (((τ * L ^ K : ℕ) : ℝ) / (64 * (N₀ : ℝ))))).add herr)
  have hle : ∀ᶠ t in atTop,
      |centeredMoment M L (mt t) K β (Fin.append (fun i x => f i (refl0 x))
          (fun i x => f i (back0 (τ : ℝ) x))) - centeredMoment M L (mt t) K β f ^ 2| ≤
        (1 / 2 : ℝ) ^ (((τ * L ^ K : ℕ) : ℝ) / (64 * (N₀ : ℝ))) *
            max (centeredMoment M L (mt t) K β (Fin.append (fun i x => f i (refl0 x)) f) -
              centeredMoment M L (mt t) K β f ^ 2) 0 +
          (3 / 5 : ℝ) * ((7 * A * ((6 * (2 * L ^ (mt t + K)) ^ 4 : ℕ) : ℝ)) ^ n) ^ 2 *
            (1 / 2 : ℝ) ^ (((L ^ (mt t + K) : ℕ) : ℝ) / (64 * (N₀ : ℝ))) := by
    filter_upwards [hev] with t ht
    obtain ⟨h32, hg, hR⟩ := ht
    have hlat := lattice_gap_inequality ι L (mt t) K hβ hN₀ hcold h32 f τ₁ τ₂ τ hτ1 hτ hg hf
    refine hlat.trans (add_le_add le_rfl ?_)
    have hE := energyConst_le L (mt t) K β f hA0 hA hbox hR
    have hE0 := energyConst_nonneg 2 (fun i => cf L (mt t) K (f i))
      (fun i => EV(L, mt t, K, β) (energySum su2GaugeCarrier.rep (cf L (mt t) K (f i))))
    have hc : Fintype.card (Plaquette4D (cube4 (siteCount L (mt t) K))) =
        6 * (2 * L ^ (mt t + K)) ^ 4 := card_plaquette_cube (siteCount L (mt t) K)
    rw [hc] at hE
    have hsq := pow_le_pow_left₀ hE0 hE 2
    have hq : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (((L ^ (mt t + K) : ℕ) : ℝ) / (64 * (N₀ : ℝ))) := by
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hq
  have hfin := le_of_tendsto_of_tendsto hLHS hRHS hle
  rw [add_zero] at hfin
  exact hfin

/-- The iterated limit of the centred moments of a family along a sequence of cutoffs: first the
side of the torus, then the cutoff. -/
def IteratedLimit (M : GaugeModel) (L : ℕ) [NeZero L] (K : ℕ → ℕ) (v : ℕ → ℕ → ℕ)
    (β : ℕ → ℝ) {n : ℕ} (F : Fin n → Point → ℝ) (s : ℂ) : Prop :=
  ∃ z : ℕ → ℂ,
    (∀ j, Tendsto (fun t => ((centeredMoment M L (v j t) (K j) (β j) F : ℝ) : ℂ)) atTop
      (𝓝 (z j))) ∧ Tendsto z atTop (𝓝 s)

theorem tendsto_re_of_tendsto_ofReal {u : ℕ → ℝ} {w : ℂ}
    (h : Tendsto (fun t => ((u t : ℝ) : ℂ)) atTop (𝓝 w)) : Tendsto u atTop (𝓝 w.re) := by
  have h' := (Complex.continuous_re.tendsto w).comp h
  refine h'.congr fun t => ?_
  simp only [Function.comp, Complex.ofReal_re]

/-- **`OG10`. COLD BOXES OF BOUNDED PHYSICAL SIDE ALONG THE CUTOFFS GIVE THE GAP OF THE ITERATED
LIMIT.** -/
theorem gap_of_iterated_limits (ι : CarrierIso M) (L : ℕ) [NeZero L] (K : ℕ → ℕ)
    (v : ℕ → ℕ → ℕ) (β : ℕ → ℝ) (hβ : ∀ j, 0 < β j)
    (hv : ∀ j, Tendsto (fun t => physicalSide L (v j t)) atTop atTop)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hcold : ∀ᶠ j in atTop, ∃ N₀ : ℕ, 0 < N₀ ∧ (N₀ : ℝ) ≤ ℓ * (L : ℝ) ^ (K j) ∧
      swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq (β j / 2) N₀ ≤ 1 / 80)
    {n : ℕ} (f : Fin n → Point → ℝ) (τ₁ τ₂ τ : ℕ) (hτ1 : 1 ≤ τ₁) (hτ : τ₁ ≤ τ₂)
    (hf : ∀ i x, f i x ≠ 0 → (τ₁ : ℝ) ≤ x 0 ∧ x 0 ≤ (τ₂ : ℝ))
    {A R : ℝ} (hA0 : 0 ≤ A) (hA : ∀ i x, |f i x| ≤ A)
    (hbox : ∀ i x, f i x ≠ 0 → ∀ μ, |x μ| ≤ R)
    {s₁ s₂ s₃ : ℂ}
    (h₁ : IteratedLimit M L K v β
      (Fin.append (fun i x => f i (refl0 x)) (fun i x => f i (back0 (τ : ℝ) x))) s₁)
    (h₂ : IteratedLimit M L K v β (Fin.append (fun i x => f i (refl0 x)) f) s₂)
    (h₃ : IteratedLimit M L K v β f s₃) :
    |s₁.re - s₃.re ^ 2| ≤ (1 / 2 : ℝ) ^ ((τ : ℝ) / (64 * ℓ)) * max (s₂.re - s₃.re ^ 2) 0 := by
  obtain ⟨z₁, hz₁, hz₁'⟩ := h₁
  obtain ⟨z₂, hz₂, hz₂'⟩ := h₂
  obtain ⟨z₃, hz₃, hz₃'⟩ := h₃
  have hj : ∀ᶠ j in atTop, |(z₁ j).re - (z₃ j).re ^ 2| ≤
      (1 / 2 : ℝ) ^ ((τ : ℝ) / (64 * ℓ)) * max ((z₂ j).re - (z₃ j).re ^ 2) 0 := by
    filter_upwards [hcold] with j hj
    obtain ⟨N₀, hN₀, hNℓ, hc⟩ := hj
    have h := fixed_cutoff_inequality ι L (K j) (v j) (hv j) (hβ j) hN₀ hc f τ₁ τ₂ τ hτ1 hτ
      hf hA0 hA hbox (tendsto_re_of_tendsto_ofReal (hz₁ j))
      (tendsto_re_of_tendsto_ofReal (hz₂ j)) (tendsto_re_of_tendsto_ofReal (hz₃ j))
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (le_max_right _ _))
    have hN0R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
    have hLK : (0 : ℝ) < (L : ℝ) ^ (K j) := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) _
    have hτ0 : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
    apply Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hNℓ hτ0]
  have hL := (((Complex.continuous_re.tendsto s₁).comp hz₁').sub
    (((Complex.continuous_re.tendsto s₃).comp hz₃').pow 2)).abs
  have hR := ((((Complex.continuous_re.tendsto s₂).comp hz₂').sub
    (((Complex.continuous_re.tendsto s₃).comp hz₃').pow 2)).max
      (tendsto_const_nhds (x := (0 : ℝ)))).const_mul ((1 / 2 : ℝ) ^ ((τ : ℝ) / (64 * ℓ)))
  exact le_of_tendsto_of_tendsto hL hR hj

end Limits

/-! ## Part 5. The outside statement, the three families and the gap -/

section Final

open scoped ContDiff
open YangMills

theorem refl0_refl0 (x : Point) : refl0 (refl0 x) = x := by
  funext i
  change (if i = 0 then -(if i = 0 then -x i else x i)
    else (if i = 0 then -x i else x i)) = x i
  split_ifs <;> ring

theorem back0_neg_back0 (s : ℝ) (x : Point) : back0 (-s) (back0 s x) = x := by
  funext i
  change (if i = 0 then (if i = 0 then x i - s else x i) - -s
    else (if i = 0 then x i - s else x i)) = x i
  split_ifs <;> ring

theorem back0_back0_neg (s : ℝ) (x : Point) : back0 s (back0 (-s) x) = x := by
  funext i
  change (if i = 0 then (if i = 0 then x i - -s else x i) - s
    else (if i = 0 then x i - -s else x i)) = x i
  split_ifs <;> ring

theorem contDiff_refl0 : ContDiff ℝ ∞ refl0 := by
  refine contDiff_pi.mpr fun i => ?_
  change ContDiff ℝ ∞ (fun x : Point => if i = 0 then -x i else x i)
  split_ifs
  · exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).neg
  · exact contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i

theorem contDiff_back0 (s : ℝ) : ContDiff ℝ ∞ (back0 s) := by
  refine contDiff_pi.mpr fun i => ?_
  change ContDiff ℝ ∞ (fun x : Point => if i = 0 then x i - s else x i)
  split_ifs
  · exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).sub contDiff_const
  · exact contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i

/-- The reflection of the coordinate `0` as a homeomorphism. -/
def reflHomeo : Point ≃ₜ Point where
  toFun := refl0
  invFun := refl0
  left_inv := refl0_refl0
  right_inv := refl0_refl0
  continuous_toFun := contDiff_refl0.continuous
  continuous_invFun := contDiff_refl0.continuous

/-- The translation of the coordinate `0` as a homeomorphism. -/
def backHomeo (s : ℝ) : Point ≃ₜ Point where
  toFun := back0 s
  invFun := back0 (-s)
  left_inv := back0_neg_back0 s
  right_inv := back0_back0_neg s
  continuous_toFun := (contDiff_back0 s).continuous
  continuous_invFun := (contDiff_back0 (-s)).continuous

theorem separated_comp_homeo {n : ℕ} {f : Fin n → Point → ℝ} (hf : Separated f)
    (φ : Point ≃ₜ Point) (hφ : ContDiff ℝ ∞ φ) : Separated (fun i x => f i (φ x)) := by
  refine ⟨fun i => ⟨(hf.1 i).1.comp hφ, (hf.1 i).2.comp_homeomorph φ⟩, fun i j hij => ?_⟩
  have h := hf.2 hij
  change Disjoint (tsupport ((f i) ∘ φ)) (tsupport ((f j) ∘ φ))
  rw [tsupport_comp_eq_preimage (f i) φ, tsupport_comp_eq_preimage (f j) φ]
  exact h.preimage φ

theorem separated_append {n k : ℕ} {a : Fin n → Point → ℝ} {b : Fin k → Point → ℝ}
    (ha : Separated a) (hb : Separated b)
    (hab : ∀ i j, Disjoint (tsupport (a i)) (tsupport (b j))) : Separated (Fin.append a b) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact ha.1 i
    · rw [Fin.append_right]
      exact hb.1 i
  · change Disjoint (tsupport (Fin.append a b i)) (tsupport (Fin.append a b j))
    revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
    · rw [Fin.append_left, Fin.append_left]
      exact ha.2 fun h => hij (by rw [h])
    · rw [Fin.append_left, Fin.append_right]
      exact hab i j
    · rw [Fin.append_right, Fin.append_left]
      exact (hab j i).symm
    · rw [Fin.append_right, Fin.append_right]
      exact hb.2 fun h => hij (by rw [h])

theorem tsupport_subset_closed {g : Point → ℝ} {C : Set Point} (hC : IsClosed C)
    (h : ∀ x, g x ≠ 0 → x ∈ C) : tsupport g ⊆ C :=
  closure_minimal (fun x hx => h x hx) hC

/-- The reflected tests and the translated tests form a separated family. -/
theorem separated_refl_back {n : ℕ} {f : Fin n → Point → ℝ} (hsep : Separated f) (τ₁ : ℕ)
    (hτ1 : 1 ≤ τ₁) (hlow : ∀ i x, f i x ≠ 0 → (τ₁ : ℝ) ≤ x 0) (s : ℝ) (hs : 0 ≤ s) :
    Separated (Fin.append (fun i x => f i (refl0 x)) (fun i x => f i (back0 s x))) := by
  have hτR : (1 : ℝ) ≤ (τ₁ : ℝ) := by exact_mod_cast hτ1
  refine separated_append (separated_comp_homeo hsep reflHomeo contDiff_refl0)
    (separated_comp_homeo hsep (backHomeo s) (contDiff_back0 s)) fun i j => ?_
  have h1 : tsupport (fun x => f i (refl0 x)) ⊆ {x : Point | (τ₁ : ℝ) ≤ -x 0} :=
    tsupport_subset_closed (isClosed_le continuous_const (continuous_apply 0).neg)
      fun x hx => by
        have h := hlow i _ hx
        simpa [refl0] using h
  have h2 : tsupport (fun x => f j (back0 s x)) ⊆ {x : Point | (τ₁ : ℝ) ≤ x 0 - s} :=
    tsupport_subset_closed
      (isClosed_le continuous_const ((continuous_apply 0).sub continuous_const))
      fun x hx => by
        have h := hlow j _ hx
        simpa [back0] using h
  refine Set.disjoint_of_subset h1 h2 (Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
  have e1 : (τ₁ : ℝ) ≤ -x 0 := hx1
  have e2 : (τ₁ : ℝ) ≤ x 0 - s := hx2
  linarith

/-- The reflected tests and the tests form a separated family. -/
theorem separated_refl_self {n : ℕ} {f : Fin n → Point → ℝ} (hsep : Separated f) (τ₁ : ℕ)
    (hτ1 : 1 ≤ τ₁) (hlow : ∀ i x, f i x ≠ 0 → (τ₁ : ℝ) ≤ x 0) :
    Separated (Fin.append (fun i x => f i (refl0 x)) f) := by
  have hτR : (1 : ℝ) ≤ (τ₁ : ℝ) := by exact_mod_cast hτ1
  refine separated_append (separated_comp_homeo hsep reflHomeo contDiff_refl0) hsep
    fun i j => ?_
  have h1 : tsupport (fun x => f i (refl0 x)) ⊆ {x : Point | (τ₁ : ℝ) ≤ -x 0} :=
    tsupport_subset_closed (isClosed_le continuous_const (continuous_apply 0).neg)
      fun x hx => by
        have h := hlow i _ hx
        simpa [refl0] using h
  have h2 : tsupport (f j) ⊆ {x : Point | (τ₁ : ℝ) ≤ x 0} :=
    tsupport_subset_closed (isClosed_le continuous_const (continuous_apply 0))
      fun x hx => hlow j x hx
  refine Set.disjoint_of_subset h1 h2 (Set.disjoint_left.mpr fun x hx1 hx2 => ?_)
  have e1 : (τ₁ : ℝ) ≤ -x 0 := hx1
  have e2 : (τ₁ : ℝ) ≤ x 0 := hx2
  linarith

/-- A separated family is bounded and carried by one box. -/
theorem exists_bound_of_separated {n : ℕ} {f : Fin n → Point → ℝ} (hsep : Separated f) :
    ∃ A R : ℝ, 0 ≤ A ∧ (∀ i x, |f i x| ≤ A) ∧ ∀ i x, f i x ≠ 0 → ∀ μ, |x μ| ≤ R := by
  have h1 : ∀ i, ∃ C, ∀ x, ‖f i x‖ ≤ C := fun i =>
    (hsep.1 i).1.continuous.bounded_above_of_compact_support (hsep.1 i).2
  choose C hC using h1
  have h2 : ∀ i, ∃ r, tsupport (f i) ⊆ Metric.closedBall (0 : Point) r := fun i =>
    (Metric.isBounded_iff_subset_closedBall 0).mp (hsep.1 i).2.isCompact.isBounded
  choose r hr using h2
  refine ⟨∑ i, |C i|, ∑ i, |r i|, Finset.sum_nonneg fun i _ => abs_nonneg _,
    fun i x => ?_, fun i x hx μ => ?_⟩
  · calc |f i x| = ‖f i x‖ := (Real.norm_eq_abs _).symm
      _ ≤ C i := hC i x
      _ ≤ |C i| := le_abs_self _
      _ ≤ ∑ j, |C j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
  · have hmem : x ∈ Metric.closedBall (0 : Point) (r i) := hr i (subset_tsupport _ hx)
    rw [mem_closedBall_zero_iff] at hmem
    calc |x μ| = ‖x μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x μ
      _ ≤ r i := hmem
      _ ≤ |r i| := le_abs_self _
      _ ≤ ∑ j, |r j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (r j)) (Finset.mem_univ i)

/-- The clauses of the outside statement about one sequence of cutoffs and its limit: the body
of `ContinuumLimitFor` after its quantifiers, copied from it. -/
def OutsideLimitData (G : GaugeModel) (L M : ℕ+) (g₀ : ℝ) (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+)
    (S : WilsonOS.Family) : Prop :=
  let g := fun k : ℕ => bareCoupling G L M k g₀
  StrictMono K ∧
    Tendsto (fun j => physicalSide L (m j)) atTop atTop ∧
    (∀ j, Tendsto (fun t => physicalSide L (v j t)) atTop atTop) ∧
    (∀ j, IsLeast (couplingsAt G L M (K j) g₀) (g (K j))) ∧
    Tendsto (fun j => g (K j)^2 * (K j:ℝ) * Real.log (L:ℝ)) atTop
      (𝓝 (24 * Real.pi^2 / (11 * G.adjointCasimir))) ∧
    (∀ n (f : Fin n → Point → ℝ), Separated f → ∃ z : ℕ → ℂ,
      (∀ j, Tendsto (fun t => (centeredMoment G L (v j t) (K j) ((g (K j))^2)⁻¹ f : ℂ))
        atTop (𝓝 (z j))) ∧ Tendsto z atTop (𝓝 (S n (WilsonOS.tensor f))) ∧
      Tendsto (fun j => (centeredMoment G L (m j) (K j) ((g (K j))^2)⁻¹ f : ℂ))
        atTop (𝓝 (S n (WilsonOS.tensor f)))) ∧
    WilsonOS.EuclideanAxioms S ∧ HasOSDecomposition S ∧
    (∃ f : Fin 2 → Point → ℝ, Separated f ∧ 0 < (S 2 (WilsonOS.tensor f)).re) ∧
    ∃ f : Fin 4 → Point → ℝ, Separated f ∧ 0 < connected S f

/-- The outside statement gives, for every admitted `L` and every admitted `g₀`, one sequence of
cutoffs and one limit with the clauses of `OutsideLimitData`. -/
theorem outsideLimitData_of_continuumLimitFor {G : GaugeModel} (h : ContinuumLimitFor G) :
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L:ℕ) → L₀ ≤ (L:ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        ∀ g₀ ∈ Set.Ioo (0:ℝ) δ, ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family),
          OutsideLimitData G L M g₀ K m v S := by
  obtain ⟨L₀, h⟩ := h
  refine ⟨L₀, fun L ho hL => ?_⟩
  obtain ⟨M, δ, h8, hδ, -, hmain⟩ := h L ho hL
  exact ⟨M, δ, h8, hδ, fun g₀ hg₀ => hmain g₀ hg₀⟩

/-- **THE GAP ALONG THE COORDINATE `0`, IN THE VARIANCE FORM**, with the rate
`log 2 / (64 ℓ)`: for every separated family of tests carried by a slab `τ₁ ≤ x₀ ≤ τ₂` with
`1 ≤ τ₁`, and every translation `τ`: the Schwinger function of the reflected tests with the
translated tests, less the square of the Schwinger function of the tests, is in absolute value
at most `(1 / 2) ^ (τ / (64 ℓ))` times the same with no translation. -/
def GapAlongAxisZero (S : WilsonOS.Family) (ℓ : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → Point → ℝ) (τ₁ τ₂ τ : ℕ), 1 ≤ τ₁ → τ₁ ≤ τ₂ → Separated f →
    (∀ i x, f i x ≠ 0 → (τ₁ : ℝ) ≤ x 0 ∧ x 0 ≤ (τ₂ : ℝ)) →
    |(S (n + n) (WilsonOS.tensor (Fin.append (fun i x => f i (refl0 x))
          (fun i x => f i (back0 (τ : ℝ) x))))).re - (S n (WilsonOS.tensor f)).re ^ 2| ≤
      (1 / 2 : ℝ) ^ ((τ : ℝ) / (64 * ℓ)) *
        max ((S (n + n) (WilsonOS.tensor (Fin.append (fun i x => f i (refl0 x)) f))).re -
          (S n (WilsonOS.tensor f)).re ^ 2) 0

/-- Cold boxes of physical side at most `ℓ` along the couplings of the outside statement: at
all large `j`, a box of the library's SU(2) of side at most `ℓ L ^ (K j)` lattice units is cold
at half the outside coupling `1 / g (K j) ^ 2`. -/
def ColdAlong (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+) (ℓ : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∃ N₀ : ℕ, 0 < N₀ ∧ (N₀ : ℝ) ≤ ℓ * ((L : ℕ) : ℝ) ^ ((K j : ℕ)) ∧
    swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq
      (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) N₀ ≤ 1 / 80

/-- **`OG11`. LEMMA 3.**  FROM the clauses of the outside statement for one sequence of cutoffs
and cold boxes of bounded physical side along its couplings: the limit has the gap along the
coordinate `0`. -/
theorem gap_of_outsideLimitData (L M : ℕ+) (g₀ : ℝ) (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+)
    (S : WilsonOS.Family) (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hcold : ColdAlong L M g₀ K ℓ) : GapAlongAxisZero S ℓ := by
  obtain ⟨hK, hm, hv, hIs, hAF, hconv, hE, hDec, h2, h4⟩ := hD
  intro n f τ₁ τ₂ τ hτ1 hτ hsep hf
  obtain ⟨A, R, hA0, hA, hbox⟩ := exists_bound_of_separated hsep
  have hlow : ∀ i x, f i x ≠ 0 → (τ₁ : ℝ) ≤ x 0 := fun i x hx => (hf i x hx).1
  have hsep₁ := separated_refl_back hsep τ₁ hτ1 hlow (τ : ℝ) (Nat.cast_nonneg τ)
  have hsep₂ := separated_refl_self hsep τ₁ hτ1 hlow
  obtain ⟨z₁, hz₁, hz₁', -⟩ := hconv (n + n) _ hsep₁
  obtain ⟨z₂, hz₂, hz₂', -⟩ := hconv (n + n) _ hsep₂
  obtain ⟨z₃, hz₃, hz₃', -⟩ := hconv n f hsep
  have hβ : ∀ j, 0 < ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ := fun j =>
    inv_pos.mpr (pow_pos (hIs j).1.1 2)
  exact gap_of_iterated_limits su2CarrierIso (L : ℕ) (fun j => (K j : ℕ))
    (fun j t => (v j t : ℕ)) (fun j => ((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹)
    hβ hv hℓ hcold f τ₁ τ₂ τ hτ1 hτ hf hA0 hA hbox ⟨z₁, hz₁, hz₁'⟩ ⟨z₂, hz₂, hz₂'⟩
    ⟨z₃, hz₃, hz₃'⟩

/-- **`OG12`. THE JOINT STATEMENT.**  FROM the outside statement of the continuum limit of
SU(2), and cold boxes of bounded physical side along the couplings of every one of its sequences
of cutoffs: for every admitted `L` and `g₀` there are a sequence of cutoffs and a limit `S` with
every clause of the outside statement, and `S` has the gap along the coordinate `0`. -/
theorem outside_limit_with_gap (hOut : ContinuumLimitFor (specialUnitary 2))
    (hCold : ∀ (L M : ℕ+) (g₀ : ℝ) (K : ℕ → ℕ+), StrictMono K →
      (∀ j, IsLeast (couplingsAt (specialUnitary 2) L M (K j) g₀)
        (bareCoupling (specialUnitary 2) L M (K j) g₀)) →
      ∃ ℓ : ℝ, 0 < ℓ ∧ ColdAlong L M g₀ K ℓ) :
    ∃ L₀ : ℕ, ∀ L : ℕ+, Odd (L:ℕ) → L₀ ≤ (L:ℕ) →
      ∃ (M : ℕ+) (δ : ℝ), 8 ≤ physicalSide L M ∧ 0 < δ ∧
        ∀ g₀ ∈ Set.Ioo (0:ℝ) δ, ∃ (K m : ℕ → ℕ+) (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family),
          OutsideLimitData (specialUnitary 2) L M g₀ K m v S ∧
            ∃ ℓ : ℝ, 0 < ℓ ∧ GapAlongAxisZero S ℓ := by
  obtain ⟨L₀, h⟩ := outsideLimitData_of_continuumLimitFor hOut
  refine ⟨L₀, fun L ho hL => ?_⟩
  obtain ⟨M, δ, h8, hδ, hmain⟩ := h L ho hL
  refine ⟨M, δ, h8, hδ, fun g₀ hg₀ => ?_⟩
  obtain ⟨K, m, v, S, hD⟩ := hmain g₀ hg₀
  have hD' := hD
  obtain ⟨hK, -, -, hIs, -⟩ := hD'
  obtain ⟨ℓ, hℓ, hc⟩ := hCold L M g₀ K hK hIs
  exact ⟨K, m, v, S, hD, ℓ, hℓ, gap_of_outsideLimitData L M g₀ K m v S hD hℓ hc⟩

theorem kernelCoupling_per_doubling_tendsto_su2OneLoopStep {g κ : ℕ → ℝ} {ℓ : ℝ}
    (h : Tendsto (fun j ↦ g j ^ 2 * κ j * ℓ) atTop (𝓝 (24 * Real.pi ^ 2 / (11 * 8)))) :
    Tendsto (fun j ↦ ((g j ^ 2)⁻¹ / 2) / (κ j * (ℓ / Real.log 2))) atTop
      (𝓝 Aperanton.Klitys.su2OneLoopStep) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hlim : (24 * Real.pi ^ 2 / (11 * 8) : ℝ) ≠ 0 := by positivity
  have h2 := (h.inv₀ hlim).const_mul (Real.log 2 / 2)
  have hval : Real.log 2 / 2 * (24 * Real.pi ^ 2 / (11 * 8))⁻¹ =
      Aperanton.Klitys.su2OneLoopStep := by
    rw [Aperanton.Klitys.su2OneLoopStep_eq, inv_div]
    field_simp
    first | done | ring
  rw [hval] at h2
  refine h2.congr (fun j ↦ ?_)
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- **`OG13`. ASYMPTOTIC FREEDOM IN THE LIBRARY'S UNITS.**  Along the cutoffs of the outside
statement for SU(2), the library's coupling divided by the number of doublings of the cutoff
tends to the one-loop step of SU(2). -/
theorem asymptoticFreedom_in_kernel_units (L M : ℕ+) (g₀ : ℝ) (K m : ℕ → ℕ+)
    (v : ℕ → ℕ → ℕ+) (S : WilsonOS.Family)
    (hD : OutsideLimitData (specialUnitary 2) L M g₀ K m v S) :
    Tendsto (fun j => (((bareCoupling (specialUnitary 2) L M (K j) g₀) ^ 2)⁻¹ / 2) /
      (((K j : ℕ) : ℝ) * (Real.log ((L : ℕ) : ℝ) / Real.log 2))) atTop
      (𝓝 Aperanton.Klitys.su2OneLoopStep) := by
  obtain ⟨-, -, -, -, hAF, -⟩ := hD
  have hC : (specialUnitary 2).adjointCasimir = 8 := by
    change 2 * (((2 : ℕ) : ℝ)) ^ 2 = 8
    norm_num
  rw [hC] at hAF
  exact kernelCoupling_per_doubling_tendsto_su2OneLoopStep hAF

end Final

/-! ## Part 6. The gap of a datum -/

section Datum

open Aperanton.W4Bridge

/-- **`OG14`. LEMMA 4 ON A DATUM.**  An Osterwalder–Schrader datum whose form has the cluster
bound at the rate `Δ` on every vector has the mass gap `Δ` on its Hilbert space. -/
theorem osHasMassGap_of_cluster {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E)
    {Δ : ℝ} (hΔ : 0 < Δ) (K : E → ℝ)
    (hcluster : ∀ (x : E) {t : ℝ}, 0 ≤ t →
      |D.S x (D.shift t x) - (D.S x D.u0) ^ 2| ≤ K x * Real.exp (-Δ * t)) :
    OSHasMassGap D Δ :=
  ⟨hΔ, fun {_t} ht => os_semigroup_mass_gap D hΔ K hcluster ht,
    fun ψ => os_vacuum_unique D hΔ K hcluster ψ⟩

end Datum

end

end Aperanton.OutsideGap
