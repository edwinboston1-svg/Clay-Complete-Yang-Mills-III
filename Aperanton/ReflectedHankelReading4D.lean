/-
  Aperanton/ReflectedHankelReading4D.lean -- THE HANKEL FORM OF THE READINGS OF A RUNG IS POSITIVE
  SEMIDEFINITE, AND THE ANNIHILATOR OF ORDER ONE.

  The page: DOCS/III-READING-AT-TWO-PATH-LENGTHS-4D-THE-ACOUSTIC-FARADAY-RECORDS-AND-THE-ONE-SIDED-DECAY-BOUND.md,
  section 8 (staked before this module); predictions E5 and E6.

  `geometric_of_eq` (E6): a sequence with `h(0) > 0`, `h(1) > 0` and equality
     `h(k+1)² = h(k)·h(k+2)` at every height is exactly geometric:
     `h(k)·h(0)^k = h(1)^k·h(0)`.
  `reading … p m = conn p (τ_m p)`.
  `conn_sum_sum`: the connected reflected form is bilinear on finite combinations.
  `hankel_nonneg` (E5): `0 ≤ ∑_{i,j ≤ J} c_i c_j reading (i + j)` for every real `c`.

  What is NOT in this module.  The annihilator of order `r`; the measure of the masses; an upper
  bound for a reading.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ReflectedDecayReading4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.DecayReading4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecZeroPropagation4D

noncomputable section

/-! ## The annihilator of order one -/

/-- **THE ANNIHILATOR OF ORDER ONE** (E6): equality in the log-convexity at every height makes
the sequence exactly geometric. -/
theorem geometric_of_eq {J : ℕ} (h : ℕ → ℝ) (h0 : 0 < h 0) (h1 : 0 < h 1)
    (hc : ∀ k : ℕ, k + 1 + 1 ≤ J → h (k + 1) ^ 2 = h k * h (k + 1 + 1)) :
    ∀ k : ℕ, k + 1 ≤ J →
      h k * h 0 ^ k = h 1 ^ k * h 0 ∧ h (k + 1) * h 0 ^ (k + 1) = h 1 ^ (k + 1) * h 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · simp
    · simp
  | succ k ih =>
    intro hJ
    obtain ⟨A, B⟩ := ih (by omega)
    refine ⟨B, ?_⟩
    have hcs := hc k hJ
    have hpos : 0 < h 1 ^ k * h 0 := mul_pos (pow_pos h1 k) h0
    refine mul_left_cancel₀ hpos.ne' ?_
    linear_combination (h (k + 1) * h 0 ^ k * h 0 + h 1 ^ k * h 1 * h 0) * B -
      (h 0 ^ k) ^ 2 * (h 0) ^ 2 * hcs - (h (k + 1 + 1) * h 0 ^ k * h 0 ^ 2) * A

/-! ## The Hankel form -/

section Rung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
  {φ : Site4D N → (Link4D N → G) → ℝ} {s : G → ℝ}

/-- The reading: the connected reflected correlation of a polynomial with itself moved `m`
lattice steps up. -/
def reading (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (s : G → ℝ) (β : ℝ) (p : MvPolynomial Sym ℝ)
    (m : ℕ) : ℝ :=
  conn N a φ s β p (MvPolynomial.rename (symShift (a * (m : ℝ))) p)

variable {n : ℕ} (hN0 : N 0 = 2 * n)
  (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
  (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
  (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
  (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
    (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
  (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
  (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))

include hs hcont in
/-- The connected reflected form on finite combinations. -/
theorem conn_sum_sum (S : Finset ℕ) (c : ℕ → ℝ) (P : ℕ → MvPolynomial Sym ℝ) :
    conn N a φ s β (∑ i ∈ S, c i • P i) (∑ j ∈ S, c j • P j) =
      ∑ i ∈ S, ∑ j ∈ S, c i * c j * conn N a φ s β (P i) (P j) := by
  have hL : ∀ q : MvPolynomial Sym ℝ,
      rungEv N a φ s β q = rungEvL (N := N) (a := a) hs β hcont q := fun q ↦ rfl
  have e1 : MvPolynomial.rename symRefl (∑ i ∈ S, c i • P i) =
      ∑ i ∈ S, c i • MvPolynomial.rename symRefl (P i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have e2 : (∑ i ∈ S, c i • MvPolynomial.rename symRefl (P i)) * (∑ j ∈ S, c j • P j) =
      ∑ i ∈ S, ∑ j ∈ S, (c i * c j) • (MvPolynomial.rename symRefl (P i) * P j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have e3 : rungEv N a φ s β
        (∑ i ∈ S, ∑ j ∈ S, (c i * c j) • (MvPolynomial.rename symRefl (P i) * P j)) =
      ∑ i ∈ S, ∑ j ∈ S,
        c i * c j * rungEv N a φ s β (MvPolynomial.rename symRefl (P i) * P j) := by
    rw [hL, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have e4 : rungEv N a φ s β (∑ i ∈ S, c i • P i) =
      ∑ i ∈ S, c i * rungEv N a φ s β (P i) := by
    rw [hL, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rfl
  unfold conn
  rw [e1, e2, e3, e4, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **THE HANKEL FORM OF THE READINGS IS POSITIVE SEMIDEFINITE** (E5). -/
theorem hankel_nonneg {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) (c : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range (J + 1), ∑ j ∈ Finset.range (J + 1),
      c i * c j * reading N a φ s β p (i + j) := by
  have hRJ : 0 < R + a * (J : ℝ) := by
    have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) J)
    linarith
  have hq : (∑ i ∈ Finset.range (J + 1),
      c i • MvPolynomial.rename (symShift (a * (i : ℝ))) p) ∈ boxAlg t₀ (R + a * (J : ℝ)) :=
    Subalgebra.sum_mem _ fun i hi ↦ Subalgebra.smul_mem _
      (shift_mem ha hR J hp i (by have := Finset.mem_range.mp hi; omega)) (c i)
  have h := conn_self_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hRJ hlow hhigh hq
  rw [conn_sum_sum hs β hcont] at h
  have e : ∀ i j : ℕ, conn N a φ s β (MvPolynomial.rename (symShift (a * (i : ℝ))) p)
      (MvPolynomial.rename (symShift (a * (j : ℝ))) p) = reading N a φ s β p (i + j) :=
    fun i j ↦ conn_shift_shift hs hs_conj hs_inv β ha hcont hcov hcell p i j
  simp only [e] at h
  exact h

end Rung

end

end Aperanton.DecayReading4D

#print axioms Aperanton.DecayReading4D.geometric_of_eq
#print axioms Aperanton.DecayReading4D.conn_sum_sum
#print axioms Aperanton.DecayReading4D.hankel_nonneg
