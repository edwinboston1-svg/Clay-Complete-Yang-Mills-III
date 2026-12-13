/-
  Aperanton/ClaySpecExcitedCriterion4D.lean -- THE EXACT CRITERION FOR A VECTOR OUTSIDE THE LINE OF
  THE VACUUM, ITS FORM ON THE LATTICE, AND THE OTHER SIDE OF THE CONTROL.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 18
  (staked before this module, commit a01e3384dc).

  Part 0.  Every Osterwalder–Schrader datum (added after the stake, the page's 18.4).
    `os_vac_sq_le`: `S(u₀, x)² ≤ S(x, x)`.
    `os_osHilbert_eq_line_iff`, `os_exists_excited_iff`: the two criteria of Part 1 for the tree's
       `OSData` on any real vector space, with no algebra of observables.

  Part 1.  Every time-axis datum.
    `ev_sq_le_rp`: `ev(x)² ≤ ev(refl x · x)` for every observable `x` of positive time.
    `osHilbert_eq_line_iff`: the Hilbert space is the line of the vacuum if and only if equality
       holds at every `x` of positive time.
    `exists_excited_iff`: a vector orthogonal to the vacuum and not `0` exists if and only if
       `ev(x)² < ev(refl x · x)` at some `x` of positive time.

  Part 2.  A field state, and a limit of the lattice.
    `fieldDatum_exists_excited_iff`: the same, in the polynomials of the symbols of positive
       time.
    `lt_iff_eventually_of_tendsto`: for a pointwise limit `ev` of functionals `E k`,
       `ev(a)² < ev(b)` if and only if `E k a² + δ ≤ E k b` eventually, for one `δ > 0`.
    `excited_iff_lattice`: for a field state that is the limit of the states of rungs, a vector
       orthogonal to the vacuum exists if and only if some polynomial `a` of positive time has
       `rungEv_k(a)² + δ ≤ rungEv_k(refl a · a)` eventually, for one `δ > 0`.

  Part 3.  The other side of the control.
    `signState`: the state of the field that is one random sign, the same at every point.
    `isFieldState_signState`: it is a field state.
    `signState_exists_excited`: the Hilbert space of its datum has a vector orthogonal to the
       vacuum that is not `0`.
    `signState_no_decay`: its two-point functions do not depend on the time.

  What is NOT in this module.  The inequality `ev(a)² < ev(refl a · a)` for a field of the
  lattice.  The random sign is not shown to be a limit of the lattice, and its second vector has
  energy zero.  No term of the structure.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecFlatLimit4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.ClaySpecExcitedCriterion4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecTimeAxisLimit4D Aperanton.ClaySpecRealTime4D
open Aperanton.ClaySpecFlatLimit4D

noncomputable section

/-! ## Part 0. Every Osterwalder–Schrader datum

The criterion with no algebra of observables: for the tree's `OSData` on any real vector space.
It is the form that a limit known only away from the coinciding points can use. -/

section OS

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (D : OSData E)

lemma os_inner_vacuum_osEmbed (x : E) :
    inner ℝ (osVacuum D) (osEmbed D x) = D.S D.u0 x :=
  osEmbed_inner D D.u0 x

/-- The Cauchy–Schwarz inequality of the form against the vacuum. -/
theorem os_vac_sq_le (x : E) : (D.S D.u0 x) ^ 2 ≤ D.S x x := by
  have h := os_cauchy_schwarz D D.u0 x
  rw [D.S_u0, one_mul] at h
  exact h

theorem os_osEmbed_eq_smul_vacuum_of_var (hvar : ∀ x : E, D.S x x = (D.S D.u0 x) ^ 2)
    (x : E) : osEmbed D x = D.S D.u0 x • osVacuum D := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = D.S D.u0 x := ⟨_, rfl⟩
  rw [← hc]
  have hS : D.S (x - c • D.u0) (x - c • D.u0) = 0 := by
    have hxu : D.S x D.u0 = c := by rw [D.S_symm, hc]
    have hexp : D.S (x - c • D.u0) (x - c • D.u0) =
        D.S x x - c * D.S x D.u0 - c * D.S D.u0 x + c * c * D.S D.u0 D.u0 := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hexp, hxu, ← hc, D.S_u0, hvar x, ← hc]
    ring
  have hnorm : ‖osEmbed D (x - c • D.u0)‖ ^ 2 = 0 := by
    rw [osEmbed_norm_sq, hS]
  have h0 : osEmbed D (x - c • D.u0) = 0 := by
    rw [← norm_eq_zero]
    exact (pow_eq_zero_iff two_ne_zero).mp hnorm
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

theorem os_osHilbert_eq_line_of_var (hvar : ∀ x : E, D.S x x = (D.S D.u0 x) ^ 2)
    (ψ : OSHilbert D) : ψ = inner ℝ (osVacuum D) ψ • osVacuum D := by
  have hin : Continuous (fun ψ : OSHilbert D ↦ inner ℝ (osVacuum D) ψ) :=
    continuous_const.inner continuous_id'
  have hline : Continuous (fun ψ : OSHilbert D ↦ inner ℝ (osVacuum D) ψ • osVacuum D) :=
    hin.smul continuous_const
  have hclosed : IsClosed {ψ : OSHilbert D | ψ = inner ℝ (osVacuum D) ψ • osVacuum D} :=
    isClosed_eq continuous_id' hline
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact hclosed
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change osEmbed D x = inner ℝ (osVacuum D) (osEmbed D x) • osVacuum D
    rw [os_inner_vacuum_osEmbed]
    exact os_osEmbed_eq_smul_vacuum_of_var D hvar x

/-- **THE CRITERION FOR THE LINE, FOR EVERY OSTERWALDER–SCHRADER DATUM.**  The Hilbert space is the
line of the vacuum if and only if `S(x, x) = S(u₀, x)²` at every `x`. -/
theorem os_osHilbert_eq_line_iff :
    (∀ ψ : OSHilbert D, ψ = inner ℝ (osVacuum D) ψ • osVacuum D) ↔
      ∀ x : E, D.S x x = (D.S D.u0 x) ^ 2 := by
  constructor
  · intro hline x
    have h1 := hline (osEmbed D x)
    rw [os_inner_vacuum_osEmbed] at h1
    have h2 := osEmbed_norm_sq D x
    rw [h1, norm_smul, mul_pow, osVacuum_norm, one_pow, mul_one, Real.norm_eq_abs, sq_abs]
      at h2
    exact h2.symm
  · intro hvar ψ
    exact os_osHilbert_eq_line_of_var D hvar ψ

/-- **THE CRITERION FOR A VECTOR OUTSIDE THE LINE, FOR EVERY OSTERWALDER–SCHRADER DATUM.**  A vector
orthogonal to the vacuum and not `0` exists if and only if `S(u₀, x)² < S(x, x)` at some `x`. -/
theorem os_exists_excited_iff :
    (∃ ψ : OSHilbert D, inner ℝ (osVacuum D) ψ = 0 ∧ ψ ≠ 0) ↔
      ∃ x : E, (D.S D.u0 x) ^ 2 < D.S x x := by
  constructor
  · rintro ⟨ψ, hperp, hne⟩
    by_contra hcon
    have hvar : ∀ x : E, D.S x x = (D.S D.u0 x) ^ 2 :=
      fun x ↦ le_antisymm (not_lt.mp fun hlt ↦ hcon ⟨x, hlt⟩) (os_vac_sq_le D x)
    have h := os_osHilbert_eq_line_of_var D hvar ψ
    rw [hperp, zero_smul] at h
    exact hne h
  · rintro ⟨x, hx⟩
    refine ⟨osEmbed D x - D.S D.u0 x • osVacuum D, ?_, ?_⟩
    · rw [inner_sub_right, inner_smul_right, os_inner_vacuum_osEmbed,
        real_inner_self_eq_norm_sq, osVacuum_norm]
      ring
    · intro h0
      rw [sub_eq_zero] at h0
      have h2 := osEmbed_norm_sq D x
      rw [h0, norm_smul, mul_pow, osVacuum_norm, one_pow, mul_one, Real.norm_eq_abs, sq_abs]
        at h2
      linarith

/-- **ON THE LINE THE SEMIGROUP IS THE IDENTITY.** -/
theorem os_semigroup_eq_self_of_line
    (hline : ∀ ψ : OSHilbert D, ψ = inner ℝ (osVacuum D) ψ • osVacuum D) {t : ℝ} (ht : 0 ≤ t)
    (ψ : OSHilbert D) : osSemigroup D t ψ = ψ := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ψ = c • osVacuum D := ⟨_, hline ψ⟩
  rw [hc, map_smul, osSemigroup_vacuum D ht]

/-- **ON THE LINE THE REAL-TIME EVOLUTION IS THE IDENTITY**, on the complexification. -/
theorem os_realTime_eq_self_of_line
    (hline : ∀ ψ : OSHilbert D, ψ = inner ℝ (osVacuum D) ψ • osVacuum D) (t : ℝ)
    (x : Aperanton.OSRealTime.OSHilbertC D) : Aperanton.OSRealTime.osRealTime D t x = x := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, x.re = a • osVacuum D := ⟨_, hline x.re⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, x.im = b • osVacuum D := ⟨_, hline x.im⟩
  have hx : x = (⟨a, b⟩ : ℂ) • Aperanton.OSRealTime.osVacuumC D := by
    ext
    · simp [Aperanton.OSRealTime.osVacuumC, Aperanton.OSRealTime.Cx.ofReal, ha]
    · simp [Aperanton.OSRealTime.osVacuumC, Aperanton.OSRealTime.Cx.ofReal, hb]
  rw [hx, map_smul, Aperanton.OSRealTime.osRealTime_vacuum]

end OS

/-! ## Part 1. Every time-axis datum -/

section Datum

variable (𝔗 : Aperanton.W4Bridge.TimeAxisDatum)

lemma S_self (x : 𝔗.Pos) :
    𝔗.toOSData.S x x = 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) :=
  Aperanton.W4Bridge.TimeAxisDatum.rpForm_apply 𝔗 x x

lemma S_vac (x : 𝔗.Pos) : 𝔗.toOSData.S 𝔗.toOSData.u0 x = 𝔗.ev (x : 𝔗.Obs) := by
  show 𝔗.rpForm (1 : 𝔗.Pos) x = _
  rw [Aperanton.W4Bridge.TimeAxisDatum.rpForm_apply, Subalgebra.coe_one, map_one, one_mul]

lemma inner_vacuum_osEmbed (x : 𝔗.Pos) :
    inner ℝ (osVacuum 𝔗.toOSData) (osEmbed 𝔗.toOSData x) = 𝔗.ev (x : 𝔗.Obs) := by
  have h := osEmbed_inner 𝔗.toOSData 𝔗.toOSData.u0 x
  rw [S_vac] at h
  exact h

/-- **THE INEQUALITY**: the Cauchy–Schwarz inequality of the reflection form against the
vacuum. -/
theorem ev_sq_le_rp (x : 𝔗.Pos) :
    𝔗.ev (x : 𝔗.Obs) ^ 2 ≤ 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) := by
  have h := os_cauchy_schwarz 𝔗.toOSData 𝔗.toOSData.u0 x
  rw [S_vac, 𝔗.toOSData.S_u0, one_mul, S_self] at h
  exact h

/-- If equality holds in the inequality at every observable of positive time, the vector of an
observable of positive time is its expectation times the vacuum. -/
theorem osEmbed_eq_smul_vacuum_of_var
    (hvar : ∀ x : 𝔗.Pos, 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) = 𝔗.ev (x : 𝔗.Obs) ^ 2)
    (x : 𝔗.Pos) :
    osEmbed 𝔗.toOSData x = 𝔗.ev (x : 𝔗.Obs) • osVacuum 𝔗.toOSData := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 𝔗.ev (x : 𝔗.Obs) := ⟨_, rfl⟩
  rw [← hc]
  have hy : 𝔗.ev (((x - c • (1 : 𝔗.Pos) : 𝔗.Pos)) : 𝔗.Obs) = 0 := by
    rw [Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_one, map_sub, map_smul,
      𝔗.ev_one, ← hc, smul_eq_mul, mul_one, sub_self]
  have hS : 𝔗.toOSData.S (x - c • (1 : 𝔗.Pos)) (x - c • (1 : 𝔗.Pos)) = 0 := by
    rw [S_self, hvar, hy]
    norm_num
  have hnorm : ‖osEmbed 𝔗.toOSData (x - c • (1 : 𝔗.Pos))‖ ^ 2 = 0 := by
    rw [osEmbed_norm_sq, hS]
  have h0 : osEmbed 𝔗.toOSData (x - c • (1 : 𝔗.Pos)) = 0 := by
    rw [← norm_eq_zero]
    exact (pow_eq_zero_iff two_ne_zero).mp hnorm
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

theorem osHilbert_eq_line_of_var
    (hvar : ∀ x : 𝔗.Pos, 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) = 𝔗.ev (x : 𝔗.Obs) ^ 2)
    (ψ : OSHilbert 𝔗.toOSData) :
    ψ = inner ℝ (osVacuum 𝔗.toOSData) ψ • osVacuum 𝔗.toOSData := by
  have hin : Continuous (fun ψ : OSHilbert 𝔗.toOSData ↦ inner ℝ (osVacuum 𝔗.toOSData) ψ) :=
    continuous_const.inner continuous_id'
  have hline : Continuous (fun ψ : OSHilbert 𝔗.toOSData ↦
      inner ℝ (osVacuum 𝔗.toOSData) ψ • osVacuum 𝔗.toOSData) :=
    hin.smul continuous_const
  have hclosed : IsClosed {ψ : OSHilbert 𝔗.toOSData |
      ψ = inner ℝ (osVacuum 𝔗.toOSData) ψ • osVacuum 𝔗.toOSData} :=
    isClosed_eq continuous_id' hline
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact hclosed
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change osEmbed 𝔗.toOSData x =
      inner ℝ (osVacuum 𝔗.toOSData) (osEmbed 𝔗.toOSData x) • osVacuum 𝔗.toOSData
    rw [inner_vacuum_osEmbed]
    exact osEmbed_eq_smul_vacuum_of_var 𝔗 hvar x

/-- **THE CRITERION FOR THE LINE.**  The Hilbert space of a time-axis datum is the line of the
vacuum if and only if `ev(refl x · x) = ev(x)²` at every observable `x` of positive time. -/
theorem osHilbert_eq_line_iff :
    (∀ ψ : OSHilbert 𝔗.toOSData,
        ψ = inner ℝ (osVacuum 𝔗.toOSData) ψ • osVacuum 𝔗.toOSData) ↔
      ∀ x : 𝔗.Pos, 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) = 𝔗.ev (x : 𝔗.Obs) ^ 2 := by
  constructor
  · intro hline x
    have h1 := hline (osEmbed 𝔗.toOSData x)
    rw [inner_vacuum_osEmbed] at h1
    have h2 := osEmbed_norm_sq 𝔗.toOSData x
    rw [h1, norm_smul, mul_pow, osVacuum_norm, one_pow, mul_one, Real.norm_eq_abs, sq_abs,
      S_self] at h2
    exact h2.symm
  · intro hvar ψ
    exact osHilbert_eq_line_of_var 𝔗 hvar ψ

/-- **THE CRITERION FOR A VECTOR OUTSIDE THE LINE.**  A vector orthogonal to the vacuum and not
`0` exists if and only if `ev(x)² < ev(refl x · x)` at some observable `x` of positive time. -/
theorem exists_excited_iff :
    (∃ ψ : OSHilbert 𝔗.toOSData, inner ℝ (osVacuum 𝔗.toOSData) ψ = 0 ∧ ψ ≠ 0) ↔
      ∃ x : 𝔗.Pos, 𝔗.ev (x : 𝔗.Obs) ^ 2 < 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) := by
  constructor
  · rintro ⟨ψ, hperp, hne⟩
    by_contra hcon
    have hvar : ∀ x : 𝔗.Pos,
        𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) = 𝔗.ev (x : 𝔗.Obs) ^ 2 :=
      fun x ↦ le_antisymm (not_lt.mp fun hlt ↦ hcon ⟨x, hlt⟩) (ev_sq_le_rp 𝔗 x)
    have h := osHilbert_eq_line_of_var 𝔗 hvar ψ
    rw [hperp, zero_smul] at h
    exact hne h
  · rintro ⟨x, hx⟩
    refine ⟨osEmbed 𝔗.toOSData x - 𝔗.ev (x : 𝔗.Obs) • osVacuum 𝔗.toOSData, ?_, ?_⟩
    · rw [inner_sub_right, inner_smul_right, inner_vacuum_osEmbed, real_inner_self_eq_norm_sq,
        osVacuum_norm]
      ring
    · intro h0
      rw [sub_eq_zero] at h0
      have h2 := osEmbed_norm_sq 𝔗.toOSData x
      rw [h0, norm_smul, mul_pow, osVacuum_norm, one_pow, mul_one, Real.norm_eq_abs, sq_abs,
        S_self] at h2
      linarith

end Datum

/-! ## Part 2. A field state, and a limit of the lattice -/

/-- **THE CRITERION AT A FIELD STATE.**  A vector orthogonal to the vacuum and not `0` exists if
and only if some polynomial `a` in the symbols of positive time has `ev(a)² < ev(refl a · a)`. -/
theorem fieldDatum_exists_excited_iff (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev) :
    (∃ ψ : OSHilbert (fieldDatum ev h).toOSData,
        inner ℝ (osVacuum (fieldDatum ev h).toOSData) ψ = 0 ∧ ψ ≠ 0) ↔
      ∃ a : MvPolynomial Sym ℝ, a ∈ posAlg ∧
        ev a ^ 2 < ev (MvPolynomial.rename symRefl a * a) := by
  refine (exists_excited_iff (fieldDatum ev h)).trans ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨x.1, x.2, hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨⟨a, ha⟩, hx⟩

/-- For a pointwise limit `ev` of functionals `E k`: `ev(a)² < ev(b)` if and only if
`E k a² + δ ≤ E k b` eventually, for one `δ > 0`. -/
theorem lt_iff_eventually_of_tendsto {E : ℕ → MvPolynomial Sym ℝ → ℝ}
    {ev : MvPolynomial Sym ℝ → ℝ}
    (hE : ∀ p : MvPolynomial Sym ℝ, Tendsto (fun k : ℕ ↦ E k p) atTop (𝓝 (ev p)))
    (a b : MvPolynomial Sym ℝ) :
    ev a ^ 2 < ev b ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, E k a ^ 2 + δ ≤ E k b := by
  constructor
  · intro hlt
    refine ⟨(ev b - ev a ^ 2) / 2, by linarith, ?_⟩
    have hlim : Tendsto (fun k : ℕ ↦ E k b - E k a ^ 2) atTop (𝓝 (ev b - ev a ^ 2)) :=
      (hE b).sub ((hE a).pow 2)
    have hev := (tendsto_order.1 hlim).1 ((ev b - ev a ^ 2) / 2) (by linarith)
    filter_upwards [hev] with k hk
    linarith
  · rintro ⟨δ, hδ, hev⟩
    have h1 : Tendsto (fun k : ℕ ↦ E k a ^ 2 + δ) atTop (𝓝 (ev a ^ 2 + δ)) :=
      ((hE a).pow 2).add tendsto_const_nhds
    have h2 := le_of_tendsto_of_tendsto h1 (hE b) hev
    linarith

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE CRITERION ON THE LATTICE.**  For a field state that is the limit of the states of rungs
along a sequence: a vector orthogonal to the vacuum and not `0` exists if and only if some
polynomial `a` in the symbols of positive time has
`rungEv_k(a)² + δ ≤ rungEv_k(refl a · a)` eventually, for one `δ > 0`. -/
theorem excited_iff_lattice
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (a_lat β_lat : ℕ → ℝ) (s : G → ℝ)
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (ν : ℕ → ℕ) (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev)
    (hconv : ∀ p : MvPolynomial Sym ℝ,
      Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) s
        (β_lat (ν k)) p) atTop (𝓝 (ev p))) :
    (∃ ψ : OSHilbert (fieldDatum ev h).toOSData,
        inner ℝ (osVacuum (fieldDatum ev h).toOSData) ψ = 0 ∧ ψ ≠ 0) ↔
      ∃ a : MvPolynomial Sym ℝ, a ∈ posAlg ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
        rungEv (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) s (β_lat (ν k)) a ^ 2 + δ ≤
          rungEv (cube4 (N_lat (ν k))) (a_lat (ν k)) (φ_lat (ν k)) s (β_lat (ν k))
            (MvPolynomial.rename symRefl a * a) := by
  rw [fieldDatum_exists_excited_iff]
  constructor
  · rintro ⟨a, ha, hlt⟩
    exact ⟨a, ha, (lt_iff_eventually_of_tendsto (ev := fun p ↦ ev p) hconv a
      (MvPolynomial.rename symRefl a * a)).mp hlt⟩
  · rintro ⟨a, ha, hδ⟩
    exact ⟨a, ha, (lt_iff_eventually_of_tendsto (ev := fun p ↦ ev p) hconv a
      (MvPolynomial.rename symRefl a * a)).mpr hδ⟩

end Lattice

/-! ## Part 3. The other side of the control -/

lemma symInt_symRefl (x : Sym) : symInt (symRefl x) = symInt x := by
  unfold symInt
  have h : (∫ v : Spacetime4, (symRefl x).1 v) = ∫ v : Spacetime4, x.1 v :=
    integral_timeRefl (fun v : Spacetime4 ↦ x.1 v)
  rw [h]

lemma symInt_symShift (t : ℝ) (x : Sym) : symInt (symShift t x) = symInt x := by
  unfold symInt
  have h : (∫ v : Spacetime4, (symShift t x).1 v) = ∫ v : Spacetime4, x.1 v :=
    integral_sub_right_eq_self (μ := (volume : Measure Spacetime4))
      (fun v : Spacetime4 ↦ x.1 v) (timeVec t)
  rw [h]

/-- The value of a polynomial at the symbols' integrals times a constant: the state of the field
that is the constant `c` at every point. -/
def signEval (c : ℝ) (p : MvPolynomial Sym ℝ) : ℝ :=
  MvPolynomial.eval (fun x : Sym ↦ c * symInt x) p

lemma signEval_one (c : ℝ) : signEval c 1 = 1 := by
  unfold signEval
  exact map_one _

lemma signEval_mul (c : ℝ) (p q : MvPolynomial Sym ℝ) :
    signEval c (p * q) = signEval c p * signEval c q := by
  unfold signEval
  exact map_mul _ _ _

lemma signEval_X (c : ℝ) (x : Sym) : signEval c (MvPolynomial.X x) = c * symInt x := by
  unfold signEval
  exact MvPolynomial.eval_X _

lemma signEval_refl (c : ℝ) (p : MvPolynomial Sym ℝ) :
    signEval c (MvPolynomial.rename symRefl p) = signEval c p := by
  unfold signEval
  rw [MvPolynomial.eval_rename]
  have hfun : ((fun x : Sym ↦ c * symInt x) ∘ symRefl) = fun x : Sym ↦ c * symInt x := by
    funext x
    show c * symInt (symRefl x) = c * symInt x
    rw [symInt_symRefl]
  rw [hfun]

lemma signEval_shift (c : ℝ) (t : ℝ) (p : MvPolynomial Sym ℝ) :
    signEval c (MvPolynomial.rename (symShift t) p) = signEval c p := by
  unfold signEval
  rw [MvPolynomial.eval_rename]
  have hfun : ((fun x : Sym ↦ c * symInt x) ∘ symShift t) = fun x : Sym ↦ c * symInt x := by
    funext x
    show c * symInt (symShift t x) = c * symInt x
    rw [symInt_symShift]
  rw [hfun]

/-- **THE STATE OF THE RANDOM SIGN**: the field that is one fair sign, the same at every point. -/
def signState : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ where
  toFun p := (signEval 1 p + signEval (-1) p) / 2
  map_add' p q := by
    unfold signEval
    rw [map_add, map_add]
    ring
  map_smul' c p := by
    unfold signEval
    rw [MvPolynomial.smul_eval, MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]
    ring

lemma signState_apply (p : MvPolynomial Sym ℝ) :
    signState p = (signEval 1 p + signEval (-1) p) / 2 := rfl

/-- **THE STATE OF THE RANDOM SIGN IS A FIELD STATE.** -/
theorem isFieldState_signState : IsFieldState signState where
  one := by
    rw [signState_apply, signEval_one, signEval_one]
    norm_num
  sq_nonneg a := by
    rw [signState_apply, signEval_mul, signEval_mul]
    nlinarith [mul_self_nonneg (signEval 1 a), mul_self_nonneg (signEval (-1) a)]
  refl a := by
    rw [signState_apply, signState_apply, signEval_refl, signEval_refl]
  trans t a := by
    rw [signState_apply, signState_apply, signEval_shift, signEval_shift]
  rp a _ := by
    rw [signState_apply, signEval_mul, signEval_mul, signEval_refl, signEval_refl]
    nlinarith [mul_self_nonneg (signEval 1 a), mul_self_nonneg (signEval (-1) a)]

/-- The witness of `ClaySpecEuclideanModel4D` as a symbol. -/
def witnessSym : Sym :=
  ⟨Aperanton.ClaySpecEuclideanModel4D.witnessF,
    fun v ↦ cubeBump4D_im_eq_zero (1 / 2) (by norm_num)
      Aperanton.ClaySpecEuclideanModel4D.witnessCentre v,
    ⟨3, by norm_num, Aperanton.ClaySpecEuclideanModel4D.witnessF_bdd⟩⟩

lemma isPosSym_witnessSym : IsPosSym witnessSym :=
  ⟨1, one_pos, Aperanton.ClaySpecEuclideanModel4D.witnessF_pos⟩

lemma symInt_witnessSym_pos : 0 < symInt witnessSym :=
  Aperanton.ClaySpecEuclideanModel4D.cubeBump_integral_re_pos (1 / 2) (by norm_num)
    Aperanton.ClaySpecEuclideanModel4D.witnessCentre

/-- **THE OTHER SIDE OF THE CONTROL.**  The Hilbert space of the datum of the random sign has a
vector orthogonal to the vacuum that is not `0`. -/
theorem signState_exists_excited :
    ∃ ψ : OSHilbert (fieldDatum signState isFieldState_signState).toOSData,
      inner ℝ (osVacuum (fieldDatum signState isFieldState_signState).toOSData) ψ = 0 ∧
        ψ ≠ 0 := by
  rw [fieldDatum_exists_excited_iff]
  refine ⟨MvPolynomial.X witnessSym, MvPolynomial.X_mem_supported.mpr isPosSym_witnessSym, ?_⟩
  rw [signState_apply, signState_apply, signEval_mul, signEval_mul, signEval_refl,
    signEval_refl, signEval_X, signEval_X]
  have hw := symInt_witnessSym_pos
  nlinarith [mul_pos hw hw]

/-- **THE TWO-POINT FUNCTIONS OF THE RANDOM SIGN DO NOT DEPEND ON THE TIME**: its second vector has
energy zero. -/
theorem signState_no_decay (t : ℝ) (a b : MvPolynomial Sym ℝ) :
    signState (MvPolynomial.rename symRefl a * MvPolynomial.rename (symShift t) b) =
      signState (MvPolynomial.rename symRefl a * b) := by
  rw [signState_apply, signState_apply, signEval_mul, signEval_mul, signEval_mul, signEval_mul,
    signEval_shift, signEval_shift]

/-! ## Part 4. The evolution of the limit of the plaquette cell field is the identity -/

section PlaqCell

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE SEMIGROUP AND THE REAL-TIME GROUP OF THE LIMIT OF THE PLAQUETTE CELL FIELD AT `β → ∞` ARE
THE IDENTITY**: the sentence of the page's 17.3, as a theorem. -/
theorem plaqCell_limit_evolution_is_identity
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (hN_even : ∀ m : ℕ, Even (N_lat m))
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) (hβ : Tendsto β_lat atTop atTop) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ (ev : MvPolynomial Sym ℝ →ₗ[ℝ] ℝ) (h : IsFieldState ev),
      (∀ p : MvPolynomial Sym ℝ,
        Tendsto (fun k : ℕ ↦ rungEv (cube4 (N_lat (ν k))) (a_lat (ν k))
          (fun x U ↦ plaqCellField L.carrier.wilsonPlaq x U) L.carrier.wilsonPlaq
          (β_lat (ν k)) p) atTop (𝓝 (ev p))) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ ψ : OSHilbert (fieldDatum ev h).toOSData,
        osSemigroup (fieldDatum ev h).toOSData t ψ = ψ) ∧
      (∀ (t : ℝ) (x : Aperanton.OSRealTime.OSHilbertC (fieldDatum ev h).toOSData),
        Aperanton.OSRealTime.osRealTime (fieldDatum ev h).toOSData t x = x) := by
  obtain ⟨ν, hν, ev, h, hconv, -, hline⟩ := plaqCell_limit_is_flat L N_lat hN_even a_lat ha_pos
    ha_zero hIR β_lat hβ
  exact ⟨ν, hν, ev, h, hconv,
    fun t ht ψ ↦ os_semigroup_eq_self_of_line (fieldDatum ev h).toOSData hline ht ψ,
    fun t x ↦ os_realTime_eq_self_of_line (fieldDatum ev h).toOSData hline t x⟩

end PlaqCell

end

end Aperanton.ClaySpecExcitedCriterion4D

#print axioms Aperanton.ClaySpecExcitedCriterion4D.ev_sq_le_rp
#print axioms Aperanton.ClaySpecExcitedCriterion4D.osHilbert_eq_line_iff
#print axioms Aperanton.ClaySpecExcitedCriterion4D.exists_excited_iff
#print axioms Aperanton.ClaySpecExcitedCriterion4D.fieldDatum_exists_excited_iff
#print axioms Aperanton.ClaySpecExcitedCriterion4D.excited_iff_lattice
#print axioms Aperanton.ClaySpecExcitedCriterion4D.isFieldState_signState
#print axioms Aperanton.ClaySpecExcitedCriterion4D.signState_exists_excited
#print axioms Aperanton.ClaySpecExcitedCriterion4D.signState_no_decay
#print axioms Aperanton.ClaySpecExcitedCriterion4D.os_vac_sq_le
#print axioms Aperanton.ClaySpecExcitedCriterion4D.os_osHilbert_eq_line_iff
#print axioms Aperanton.ClaySpecExcitedCriterion4D.os_exists_excited_iff
#print axioms Aperanton.ClaySpecExcitedCriterion4D.os_semigroup_eq_self_of_line
#print axioms Aperanton.ClaySpecExcitedCriterion4D.os_realTime_eq_self_of_line
#print axioms Aperanton.ClaySpecExcitedCriterion4D.plaqCell_limit_evolution_is_identity
