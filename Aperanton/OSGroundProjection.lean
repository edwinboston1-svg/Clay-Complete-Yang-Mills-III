/-
  Aperanton/OSGroundProjection.lean -- ON THE TREE'S OWN OSTERWALDER–SCHRADER DATUM: THE TRANSFER
  SEMIGROUP IS A SYMMETRIC POSITIVE CONTRACTION, ITS POWERS CONVERGE WITH NO GAP ASKED, AND A UNIQUE
  GROUND VECTOR GIVES CLUSTERING OF THE TWO-POINT FUNCTIONS.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 26
  (staked before this module, commit ff2581bf25); the instance of G1 to G3 on `OSData`.

  `osSemigroup_posContraction`: `osSemigroup D t` is a `PosContraction` for `t ≥ 0`.
  `osSemigroup_pow`: `(osSemigroup D t)ⁿ = osSemigroup D (n t)`.
  `os_ground_limit`: `osSemigroup D (n t) ψ` converges, to a vector fixed by `osSemigroup D t` that
     has the inner products of `ψ` with every fixed vector.
  `os_cluster_of_unique_ground`: if the vectors fixed by `osSemigroup D t` are the line of the vacuum,
     then `⟪φ, osSemigroup D (n t) ψ⟫ → ⟪φ, Ω⟫ ⟪Ω, ψ⟫`.

  WHAT THIS IS NOT.  A rate, and not the decomposition into phases: the hypothesis of the last
  theorem is the uniqueness of the ground vector, which is what a phase has and a mixture has not.
  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.GroundProjection

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aperanton

open Filter Topology
open scoped RealInnerProductSpace
open Aperanton.GroundProjection

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **THE TRANSFER SEMIGROUP OF AN OSTERWALDER–SCHRADER DATUM IS A SYMMETRIC POSITIVE
CONTRACTION.** -/
theorem osSemigroup_posContraction (D : OSData E) {t : ℝ} (ht : 0 ≤ t) :
    PosContraction (osSemigroup D t) where
  symm := osSemigroup_symm D ht
  pos := fun ψ ↦ by
    have h2 : (0 : ℝ) ≤ t / 2 := by positivity
    have e : osSemigroup D t = (osSemigroup D (t / 2)).comp (osSemigroup D (t / 2)) := by
      rw [← osSemigroup_add D h2 h2]
      congr 1
      ring
    rw [e, ContinuousLinearMap.comp_apply, ← osSemigroup_symm D h2]
    exact real_inner_self_nonneg
  contr := osSemigroup_norm_le D ht

/-- The powers of the transfer operator are the semigroup at the multiples of the time. -/
theorem osSemigroup_pow (D : OSData E) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    (osSemigroup D t) ^ n = osSemigroup D ((n : ℝ) * t) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, osSemigroup_zero]
    rfl
  | succ k ih =>
    have hk : (0 : ℝ) ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht
    have e : ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t := by
      push_cast
      ring
    rw [pow_succ, ih, e, osSemigroup_add D hk ht]
    rfl

/-- **THE TRANSFER POWERS CONVERGE ON EVERY VECTOR**, with no gap asked: the limit is fixed by the
transfer operator and has the inner products of the vector with every fixed vector. -/
theorem os_ground_limit (D : OSData E) {t : ℝ} (ht : 0 ≤ t) (ψ : OSHilbert D) :
    ∃ q : OSHilbert D, Tendsto (fun n : ℕ ↦ osSemigroup D ((n : ℝ) * t) ψ) atTop (𝓝 q) ∧
      osSemigroup D t q = q ∧
      ∀ g : OSHilbert D, osSemigroup D t g = g → ⟪g, q⟫ = ⟪g, ψ⟫ := by
  obtain ⟨q, hq, h1, h2⟩ := (osSemigroup_posContraction D ht).limit_spec ψ
  simp only [osSemigroup_pow D ht] at hq
  exact ⟨q, hq, h1, h2⟩

/-- **A UNIQUE GROUND VECTOR GIVES CLUSTERING OF THE TWO-POINT FUNCTIONS**, with no rate: if the
vectors fixed by the transfer operator are the line of the vacuum, the two-point function at the
multiples of the time tends to the product of the vacuum expectations. -/
theorem os_cluster_of_unique_ground (D : OSData E) {t : ℝ} (ht : 0 ≤ t)
    (huniq : ∀ g : OSHilbert D, osSemigroup D t g = g → ∃ z : ℝ, g = z • osVacuum D)
    (φ ψ : OSHilbert D) :
    Tendsto (fun n : ℕ ↦ ⟪φ, osSemigroup D ((n : ℝ) * t) ψ⟫) atTop
      (𝓝 (⟪φ, osVacuum D⟫ * ⟪osVacuum D, ψ⟫)) := by
  have h := (osSemigroup_posContraction D ht).tendsto_vacuum_line (osVacuum_norm D)
    (osSemigroup_vacuum D ht) huniq ψ
  simp only [osSemigroup_pow D ht] at h
  have h2 : Tendsto (fun n : ℕ ↦ ⟪φ, osSemigroup D ((n : ℝ) * t) ψ⟫) atTop
      (𝓝 ⟪φ, ⟪osVacuum D, ψ⟫ • osVacuum D⟫) :=
    ((continuous_const.inner continuous_id).tendsto _).comp h
  have e : ⟪φ, ⟪osVacuum D, ψ⟫ • osVacuum D⟫ =
      ⟪φ, osVacuum D⟫ * ⟪osVacuum D, ψ⟫ := by
    rw [real_inner_smul_right, mul_comm]
  rw [← e]
  exact h2

/-! ## A pure phase, and the gap -/

/-- **A PURE PHASE**: the vectors the transfer operator fixes are the line of the vacuum. -/
def IsPurePhase (D : OSData E) : Prop :=
  ∀ {t : ℝ}, 0 < t → ∀ g : OSHilbert D, osSemigroup D t g = g → ∃ z : ℝ, g = z • osVacuum D

/-- **A DATUM WITH A GAP IS A PURE PHASE**: under the exponential clustering hypothesis of
`os_semigroup_mass_gap`, the transfer operator at any one positive time fixes the vacuum line
only.  No phase has to be selected where there is a gap. -/
theorem isPurePhase_of_gap (D : OSData E) {Δ : ℝ} (hΔ : 0 < Δ) (K : E → ℝ)
    (hcluster : ∀ (x : E) {t : ℝ}, 0 ≤ t →
      |D.S x (D.shift t x) - (D.S x D.u0) ^ 2| ≤ K x * Real.exp (-Δ * t)) :
    IsPurePhase D := by
  intro t ht g hg
  refine ⟨⟪osVacuum D, g⟫, ?_⟩
  have horth : ⟪osVacuum D, g - ⟪osVacuum D, g⟫ • osVacuum D⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, osVacuum_inner_self, mul_one, sub_self]
  have hinv : osSemigroup D t (g - ⟪osVacuum D, g⟫ • osVacuum D) =
      g - ⟪osVacuum D, g⟫ • osVacuum D := by
    rw [map_sub, map_smul, hg, osSemigroup_vacuum D ht.le]
  have hgap := (os_semigroup_mass_gap D hΔ K hcluster ht.le
    (g - ⟪osVacuum D, g⟫ • osVacuum D) horth).1
  rw [hinv] at hgap
  have hprod : 0 < Δ * t := mul_pos hΔ ht
  have hlt : Real.exp (-Δ * t) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -Δ * t < 0 by linarith)
    rwa [Real.exp_zero] at h
  have hw0 : ‖g - ⟪osVacuum D, g⟫ • osVacuum D‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖g - ⟪osVacuum D, g⟫ • osVacuum D‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have h := mul_lt_mul_of_pos_right hlt hpos
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hw0)

/-- **A PURE PHASE CLUSTERS**, with no rate asked. -/
theorem IsPurePhase.cluster {D : OSData E} (hD : IsPurePhase D) {t : ℝ} (ht : 0 < t)
    (φ ψ : OSHilbert D) :
    Tendsto (fun n : ℕ ↦ ⟪φ, osSemigroup D ((n : ℝ) * t) ψ⟫) atTop
      (𝓝 (⟪φ, osVacuum D⟫ * ⟪osVacuum D, ψ⟫)) :=
  os_cluster_of_unique_ground D ht.le (hD ht) φ ψ

end Aperanton

#print axioms Aperanton.isPurePhase_of_gap
#print axioms Aperanton.IsPurePhase.cluster
#print axioms Aperanton.osSemigroup_posContraction
#print axioms Aperanton.osSemigroup_pow
#print axioms Aperanton.os_ground_limit
#print axioms Aperanton.os_cluster_of_unique_ground
