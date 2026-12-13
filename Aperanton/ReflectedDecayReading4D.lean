/-
  Aperanton/ReflectedDecayReading4D.lean -- THE READING AT TWO PATH LENGTHS: THE CONNECTED
  REFLECTED CORRELATION OF A RUNG IS LOG-CONVEX IN THE HEIGHT, SO TWO READINGS BOUND EVERY READING
  FROM ONE SIDE.

  The page: DOCS/III-READING-AT-TWO-PATH-LENGTHS-4D-THE-ACOUSTIC-FARADAY-RECORDS-AND-THE-ONE-SIDED-DECAY-BOUND.md
  (staked before this module, commit c42b37b6b8); predictions E1, E2, E3.

  Part 1 (E1).  Sequences.  For `h ≥ 0` on `0 … J` with `h(k+1)² ≤ h(k)·h(k+2)`:
    `ratio_mono`: `h(j+1)·h(m) ≤ h(j)·h(m+1)` for `j ≤ m`, `m + 1 ≤ J`;
    `pow_reading_le`: `h(1)^k·h(0) ≤ h(k)·h(0)^k` for `k ≤ J`.
    No hypothesis of positivity.
  Part 2 (E2).  A rung.  `heightVar … p k = conn (τ_k p) (τ_k p)`.
    `heightVar_nonneg`, `heightVar_logconvex`, `heightVar_ratio_mono`,
    `heightVar_pow_reading_le`.
  Part 3 (E3).  `heightVar_X_eq_latVar`: at `X y` it is the lattice variance functional at `y`
    moved `k` steps up.

  The bound is one-sided: it bounds the decay of the correlation from below.  A mass gap is the
  other side and is not here.

  What is NOT in this module.  An upper bound for the correlation.  A bound for the normalised
  field.  No term of `GroundedYangMills4D G L`.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecCouplingAnalytic4D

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

/-! ## Part 1. Sequences -/

/-- **THE RATIO OF CONSECUTIVE READINGS DOES NOT FALL.** -/
theorem ratio_mono {J : ℕ} (h : ℕ → ℝ) (hnn : ∀ k : ℕ, k ≤ J → 0 ≤ h k)
    (hc : ∀ k : ℕ, k + 1 + 1 ≤ J → h (k + 1) ^ 2 ≤ h k * h (k + 1 + 1)) (j : ℕ) :
    ∀ m : ℕ, j ≤ m → m + 1 ≤ J → h (j + 1) * h m ≤ h j * h (m + 1) := by
  intro m hjm
  induction m, hjm using Nat.le_induction with
  | base =>
    intro _
    exact le_of_eq (mul_comm _ _)
  | succ m hjm ih =>
    intro hJ
    have hIH := ih (by omega)
    have hcs := hc m hJ
    have h0 := hnn m (by omega)
    have h1 := hnn (m + 1) (by omega)
    have h2 := hnn (m + 1 + 1) hJ
    have hj := hnn j (by omega)
    rcases h0.eq_or_lt with hz | hpos
    · have hsq : h (m + 1) ^ 2 ≤ 0 := by
        rw [← hz, zero_mul] at hcs
        exact hcs
      have hzero : h (m + 1) = 0 := by nlinarith [sq_nonneg (h (m + 1))]
      rw [hzero, mul_zero]
      exact mul_nonneg hj h2
    · refine le_of_mul_le_mul_left ?_ hpos
      calc h m * (h (j + 1) * h (m + 1))
          = (h (j + 1) * h m) * h (m + 1) := by ring
        _ ≤ (h j * h (m + 1)) * h (m + 1) := mul_le_mul_of_nonneg_right hIH h1
        _ = h j * h (m + 1) ^ 2 := by ring
        _ ≤ h j * (h m * h (m + 1 + 1)) := mul_le_mul_of_nonneg_left hcs hj
        _ = h m * (h j * h (m + 1 + 1)) := by ring

/-- **TWO READINGS BOUND EVERY READING FROM BELOW.** -/
theorem pow_reading_le {J : ℕ} (h : ℕ → ℝ) (hnn : ∀ k : ℕ, k ≤ J → 0 ≤ h k)
    (hc : ∀ k : ℕ, k + 1 + 1 ≤ J → h (k + 1) ^ 2 ≤ h k * h (k + 1 + 1)) :
    ∀ k : ℕ, k ≤ J → h 1 ^ k * h 0 ≤ h k * h 0 ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hJ
    have hIH := ih (by omega)
    have hM : h 1 * h k ≤ h 0 * h (k + 1) := by
      have := ratio_mono h hnn hc 0 k (Nat.zero_le k) hJ
      simpa using this
    have h0 := hnn 0 (by omega)
    have h1 := hnn 1 (by omega)
    calc h 1 ^ (k + 1) * h 0 = h 1 * (h 1 ^ k * h 0) := by ring
      _ ≤ h 1 * (h k * h 0 ^ k) := mul_le_mul_of_nonneg_left hIH h1
      _ = (h 1 * h k) * h 0 ^ k := by ring
      _ ≤ (h 0 * h (k + 1)) * h 0 ^ k := mul_le_mul_of_nonneg_right hM (pow_nonneg h0 k)
      _ = h (k + 1) * h 0 ^ (k + 1) := by ring

/-- **THE FIRST STEP IS THE WORST** (E4): a bound for the first ratio is a bound for every step. -/
theorem step_le_of_first {J : ℕ} (h : ℕ → ℝ) (hnn : ∀ k : ℕ, k ≤ J → 0 ≤ h k)
    (hc : ∀ k : ℕ, k + 1 + 1 ≤ J → h (k + 1) ^ 2 ≤ h k * h (k + 1 + 1)) {M : ℝ} (hM : 0 ≤ M)
    (h01 : h 0 ≤ M * h 1) : ∀ m : ℕ, m + 1 ≤ J → h m ≤ M * h (m + 1) := by
  intro m hm
  have h1 := hnn 1 (by omega)
  have hm1 := hnn (m + 1) hm
  rcases h1.eq_or_lt with hz | hpos
  · have hall : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ J → h i = 0 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro _
        exact hz.symm
      | succ i hi ih =>
        intro hJ
        have hi0 := ih (by omega)
        have hcs := hc i hJ
        rw [hi0, zero_mul] at hcs
        nlinarith [sq_nonneg (h (i + 1))]
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0]
      simpa using h01
    · rw [hall m hmpos hm]
      exact mul_nonneg hM hm1
  · have hr : h 1 * h m ≤ h 0 * h (m + 1) := by
      have := ratio_mono h hnn hc 0 m (Nat.zero_le m) hm
      simpa using this
    refine le_of_mul_le_mul_left ?_ hpos
    calc h 1 * h m ≤ h 0 * h (m + 1) := hr
      _ ≤ (M * h 1) * h (m + 1) := mul_le_mul_of_nonneg_right h01 hm1
      _ = h 1 * (M * h (m + 1)) := by ring

/-- **ONE RATIO CONTROLS THE READING AT EVERY LOWER HEIGHT** (E4). -/
theorem le_pow_mul_of_first {J : ℕ} (h : ℕ → ℝ) (hnn : ∀ k : ℕ, k ≤ J → 0 ≤ h k)
    (hc : ∀ k : ℕ, k + 1 + 1 ≤ J → h (k + 1) ^ 2 ≤ h k * h (k + 1 + 1)) {M : ℝ} (hM : 0 ≤ M)
    (h01 : h 0 ≤ M * h 1) : ∀ d j : ℕ, j + d ≤ J → h j ≤ M ^ d * h (j + d) := by
  intro d
  induction d with
  | zero =>
    intro j _
    simp
  | succ d ih =>
    intro j hj
    have e : j + (d + 1) = j + d + 1 := by omega
    rw [e]
    have h1 := ih j (by omega)
    have h2 := step_le_of_first h hnn hc hM h01 (j + d) (by omega)
    calc h j ≤ M ^ d * h (j + d) := h1
      _ ≤ M ^ d * (M * h (j + d + 1)) := mul_le_mul_of_nonneg_left h2 (pow_nonneg hM d)
      _ = M ^ (d + 1) * h (j + d + 1) := by ring

/-! ## Part 2. A rung -/

section Rung

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
  {φ : Site4D N → (Link4D N → G) → ℝ} {s : G → ℝ}

/-- The connected reflected correlation of a polynomial moved `k` lattice steps up. -/
def heightVar (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ) (s : G → ℝ) (β : ℝ) (p : MvPolynomial Sym ℝ)
    (k : ℕ) : ℝ :=
  conn N a φ s β (MvPolynomial.rename (symShift (a * (k : ℝ))) p)
    (MvPolynomial.rename (symShift (a * (k : ℝ))) p)

variable {n : ℕ} (hN0 : N 0 = 2 * n)
  (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
  (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (ha : 0 < a)
  (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
  (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
    (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
  (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
  (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))

include ha in
lemma shift_mem {t₀ R : ℝ} (hR : 0 < R) (J : ℕ) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) (i : ℕ) (hi : i ≤ J) :
    MvPolynomial.rename (symShift (a * (i : ℝ))) p ∈ boxAlg t₀ (R + a * (J : ℝ)) := by
  have h1 := rename_symShift_mem_boxAlg (t₀ := t₀) hR
    (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) i)) hp
  have hle : R + a * (i : ℝ) ≤ R + a * (J : ℝ) := by
    have hc : (i : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hi
    have := mul_le_mul_of_nonneg_left hc ha.le
    linarith
  have hR0 : 0 ≤ R + a * (i : ℝ) := by
    have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) i)
    linarith
  exact boxAlg_mono hR0 hle h1

include hN0 hs hs_conj hs_inv ha hcont hloc hcell in
/-- The reading at a height is `≥ 0`. -/
theorem heightVar_nonneg {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) (k : ℕ) (hk : k ≤ J) : 0 ≤ heightVar N a φ s β p k := by
  have hRJ : 0 < R + a * (J : ℝ) := by
    have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) J)
    linarith
  exact conn_self_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hRJ hlow hhigh
    (shift_mem ha hR J hp k hk)

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **THE READING IS LOG-CONVEX IN THE HEIGHT.** -/
theorem heightVar_logconvex {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) (k : ℕ) (hk : k + 1 + 1 ≤ J) :
    heightVar N a φ s β p (k + 1) ^ 2 ≤
      heightVar N a φ s β p k * heightVar N a φ s β p (k + 1 + 1) := by
  have hRJ : 0 < R + a * (J : ℝ) := by
    have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) J)
    linarith
  have hgg : ∀ i j : ℕ, conn N a φ s β (MvPolynomial.rename (symShift (a * (i : ℝ))) p)
      (MvPolynomial.rename (symShift (a * (j : ℝ))) p) =
      conn N a φ s β p (MvPolynomial.rename (symShift (a * ((i + j : ℕ) : ℝ))) p) :=
    fun i j ↦ conn_shift_shift hs hs_conj hs_inv β ha hcont hcov hcell p i j
  have hcs := conn_sq_le hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hRJ hlow hhigh
    (shift_mem ha hR J hp k (by omega)) (shift_mem ha hR J hp (k + 1 + 1) hk)
  have e : k + (k + 1 + 1) = (k + 1) + (k + 1) := by omega
  unfold heightVar
  rw [hgg (k + 1) (k + 1), ← e, ← hgg k (k + 1 + 1)]
  exact hcs

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **THE RATIO OF CONSECUTIVE READINGS DOES NOT FALL: THE EFFECTIVE MASS IS MONOTONE.** -/
theorem heightVar_ratio_mono {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) {j m : ℕ} (hjm : j ≤ m) (hm : m + 1 ≤ J) :
    heightVar N a φ s β p (j + 1) * heightVar N a φ s β p m ≤
      heightVar N a φ s β p j * heightVar N a φ s β p (m + 1) :=
  ratio_mono (heightVar N a φ s β p)
    (fun k hk ↦ heightVar_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hR hlow J hhigh
      hp k hk)
    (fun k hk ↦ heightVar_logconvex hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow J
      hhigh hp k hk) j m hjm hm

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **TWO READINGS BOUND EVERY READING FROM BELOW.** -/
theorem heightVar_pow_reading_le {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) {k : ℕ} (hk : k ≤ J) :
    heightVar N a φ s β p 1 ^ k * heightVar N a φ s β p 0 ≤
      heightVar N a φ s β p k * heightVar N a φ s β p 0 ^ k :=
  pow_reading_le (heightVar N a φ s β p)
    (fun k hk ↦ heightVar_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hR hlow J hhigh
      hp k hk)
    (fun k hk ↦ heightVar_logconvex hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow J
      hhigh hp k hk) k hk

include hN0 hs hs_conj hs_inv ha hcont hloc hcov hcell in
/-- **ON A RUNG, ONE RATIO CONTROLS THE READING AT EVERY LOWER HEIGHT** (E4). -/
theorem heightVar_le_pow_mul {t₀ R : ℝ} (hR : 0 < R) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a) {p : MvPolynomial Sym ℝ}
    (hp : p ∈ boxAlg t₀ R) {M : ℝ} (hM : 0 ≤ M)
    (h01 : heightVar N a φ s β p 0 ≤ M * heightVar N a φ s β p 1) {j d : ℕ} (hjd : j + d ≤ J) :
    heightVar N a φ s β p j ≤ M ^ d * heightVar N a φ s β p (j + d) :=
  le_pow_mul_of_first (heightVar N a φ s β p)
    (fun k hk ↦ heightVar_nonneg hN0 hs hs_conj hs_inv β ha hcont r hloc hcell hR hlow J hhigh
      hp k hk)
    (fun k hk ↦ heightVar_logconvex hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow J
      hhigh hp k hk) hM h01 d j hjd

/-! ## Part 3. The lattice variance functional -/

include hs hcont in
/-- **AT A SYMBOL THE READING IS THE LATTICE VARIANCE FUNCTIONAL AT THE SYMBOL MOVED UP.** -/
theorem heightVar_X_eq_latVar (y : Sym) (k : ℕ) (R' : ℝ) (hR' : 0 < R') (t₀ : ℝ)
    (ht₀ : 0 < t₀)
    (hb : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 → euclidNormSq4 v ≤ R' ^ 2)
    (hp : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 → t₀ ≤ v 0) :
    heightVar N a φ s β (MvPolynomial.X y) k =
      Aperanton.ClaySpecLatticeVariance4D.latVar s β N a φ R' hR' t₀ ht₀
        (symShift (a * (k : ℝ)) y).1 hb hp := by
  unfold heightVar
  rw [MvPolynomial.rename_X]
  exact (latVar_eq_conn hs β hcont (symShift (a * (k : ℝ)) y) R' hR' t₀ ht₀ hb hp).symm

end Rung

end

end Aperanton.DecayReading4D

#print axioms Aperanton.DecayReading4D.ratio_mono
#print axioms Aperanton.DecayReading4D.pow_reading_le
#print axioms Aperanton.DecayReading4D.heightVar_logconvex
#print axioms Aperanton.DecayReading4D.heightVar_ratio_mono
#print axioms Aperanton.DecayReading4D.heightVar_pow_reading_le
#print axioms Aperanton.DecayReading4D.heightVar_X_eq_latVar
#print axioms Aperanton.DecayReading4D.step_le_of_first
#print axioms Aperanton.DecayReading4D.le_pow_mul_of_first
#print axioms Aperanton.DecayReading4D.heightVar_le_pow_mul
