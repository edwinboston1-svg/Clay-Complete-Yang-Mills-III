/-
  Aperanton/ClaySpecCouplingAnalytic4D.lean -- THE COUPLING OF A RUNG IS FREE: AN EXPECTATION IS
  ANALYTIC IN IT, AND ONE GOOD COUPLING GIVES ARBITRARILY LARGE ONES.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 21
  (staked before this module, commit a119e87944).

  Part 1.  Analyticity.
    `analyticAt_ymExpect4D`: for a continuous plaquette function and a continuous observable `F`,
       `β ↦ ymExpect4D G s β N F` is real-analytic at every real `β`.  The numerator is the moment
       generating function of the action sum under the measure with the density `F + c`
       (Mathlib's `analyticAt_mgf`; lane A15's `SwapDefectAnalytic4D` for the denominator).
    `analyticAt_rungEv`, `analyticAt_conn`: the state of a rung at a polynomial, and the connected
       reflected form, are analytic in the coupling.

  Part 2.  One coupling gives arbitrarily large ones.
    `exists_ge_ne_zero_of_analytic`: a function analytic on the line that is not `0` at one point
       is not `0` at some point of every half-line `[B, ∞)`.
    `exists_coupling_ge_conn_pos`: if `conn p p ≥ 0` at every coupling and `> 0` at one, it is
       `> 0` at a coupling `≥ B`, for every `B`.

  Part 3.  With `ClaySpecZeroPropagation4D`.
    `exists_coupling_ge_latVar_pos`: on a rung, for a symbol `y` that fits with room for `J`
       steps and `1 ≤ k ≤ J`: if `latVar` at `y` translated one lattice step upward is positive at
       ONE real coupling, then for every `B` there is a coupling `β ≥ B` at which `latVar` is
       positive at `y` translated `k` steps upward.

  What is NOT in this module.  A coupling at which the one-step inequality holds, for any field
  on any rung.  How the good couplings depend on the rung.  No term of the structure.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.ClaySpecZeroPropagation4D
import Aperanton.SwapDefectAnalytic4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory ProbabilityTheory

namespace Aperanton.ClaySpecCouplingAnalytic4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecTimeAxisLimit4D Aperanton.ClaySpecZeroPropagation4D
open Aperanton.Klitys

noncomputable section

/-! ## Part 2 (stated first, it needs no lattice). One point gives every half-line -/

/-- **A FUNCTION ANALYTIC ON THE LINE THAT IS NOT `0` AT ONE POINT IS NOT `0` SOMEWHERE ON EVERY
HALF-LINE.** -/
theorem exists_ge_ne_zero_of_analytic {V : ℝ → ℝ} (hV : ∀ β : ℝ, AnalyticAt ℝ V β) {β₁ : ℝ}
    (h1 : V β₁ ≠ 0) (B : ℝ) : ∃ β : ℝ, B ≤ β ∧ V β ≠ 0 := by
  by_contra hcon
  have hzero : ∀ β : ℝ, B ≤ β → V β = 0 := fun β hβ ↦ by
    by_contra hne
    exact hcon ⟨β, hβ, hne⟩
  have hAn : AnalyticOnNhd ℝ V Set.univ := fun β _ ↦ hV β
  have hfreq : ∃ᶠ z in 𝓝[≠] (B + 1), V z = 0 := by
    apply Filter.Eventually.frequently
    have hB : B < B + 1 := by linarith
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hB)] with z hz
    exact hzero z (le_of_lt hz)
  have h := hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (B + 1)) hfreq
  exact h1 (h (Set.mem_univ β₁))

/-! ## Part 1. Analyticity in the coupling -/

section Analytic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE EXPECTATION OF A CONTINUOUS OBSERVABLE IS REAL-ANALYTIC IN THE COUPLING**, at every real
coupling. -/
theorem analyticAt_ymExpect4D {s : G → ℝ} (hs : Continuous s) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] {F : (Link4D N → G) → ℝ} (hF : Continuous F) (β : ℝ) :
    AnalyticAt ℝ (fun b : ℝ ↦ ymExpect4D G s b N F) β := by
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hF.continuousOn (s := Set.univ))
  have hH0 : ∀ U : Link4D N → G, 0 ≤ F U + c := fun U ↦ by
    have h := hc U (Set.mem_univ U)
    rw [Real.norm_eq_abs] at h
    have h2 := (abs_le.mp h).1
    linarith
  have hHcont : Continuous (fun U : Link4D N → G ↦ F U + c) := hF.add continuous_const
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (Link4D N → G),
      ν = (linkHaar4D G N).withDensity (fun U ↦ ENNReal.ofReal (F U + c)) := ⟨_, rfl⟩
  have hfin : IsFiniteMeasure ν := by
    rw [hν]
    exact isFiniteMeasure_withDensity_ofReal
      (integrable_continuous_linkHaar4D G hHcont).hasFiniteIntegral
  have hcontE : ∀ t : ℝ, Continuous (fun U : Link4D N → G ↦ Real.exp (t * plaqSum s U)) :=
    fun t ↦ Real.continuous_exp.comp (continuous_const.mul (continuous_plaqSum hs))
  have hmem : β ∈ interior (integrableExpSet (plaqSum s) ν) := by
    have hall : integrableExpSet (plaqSum s) ν = Set.univ :=
      Set.eq_univ_of_forall fun t ↦
        (hcontE t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hall, interior_univ]
    exact Set.mem_univ β
  have hAν : AnalyticAt ℝ (mgf (plaqSum s) ν) β := analyticAt_mgf hmem
  have hAμ : AnalyticAt ℝ (mgf (plaqSum s) (linkHaar4D G N)) β :=
    analyticAt_mgf (mem_interior_integrableExpSet_plaqSum hs N β)
  have hnum : ∀ b : ℝ, ∫ U : Link4D N → G, wilsonBoltzmann4D s b U * F U ∂(linkHaar4D G N) =
      mgf (plaqSum s) ν b - c * mgf (plaqSum s) (linkHaar4D G N) b := by
    intro b
    have h1 : mgf (plaqSum s) ν b =
        ∫ U : Link4D N → G, (F U + c) * Real.exp (b * plaqSum s U) ∂(linkHaar4D G N) := by
      show ∫ U : Link4D N → G, Real.exp (b * plaqSum s U) ∂ν = _
      rw [hν, integral_withDensity_eq_integral_toReal_smul₀
        (hHcont.measurable.ennreal_ofReal.aemeasurable)
        (Filter.Eventually.of_forall fun U ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
      show (ENNReal.ofReal (F U + c)).toReal • Real.exp (b * plaqSum s U) =
        (F U + c) * Real.exp (b * plaqSum s U)
      rw [ENNReal.toReal_ofReal (hH0 U), smul_eq_mul]
    have h2 : mgf (plaqSum s) (linkHaar4D G N) b =
        ∫ U : Link4D N → G, Real.exp (b * plaqSum s U) ∂(linkHaar4D G N) := rfl
    have hI1 : Integrable (fun U : Link4D N → G ↦ (F U + c) * Real.exp (b * plaqSum s U))
        (linkHaar4D G N) := integrable_continuous_linkHaar4D G (hHcont.mul (hcontE b))
    have hI2 : Integrable (fun U : Link4D N → G ↦ c * Real.exp (b * plaqSum s U))
        (linkHaar4D G N) := integrable_continuous_linkHaar4D G (continuous_const.mul (hcontE b))
    rw [h1, h2, ← integral_const_mul, ← integral_sub hI1 hI2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    show wilsonBoltzmann4D s b U * F U =
      (F U + c) * Real.exp (b * plaqSum s U) - c * Real.exp (b * plaqSum s U)
    rw [wilsonBoltzmann4D_eq_exp_plaqSum]
    ring
  have hfun : (fun b : ℝ ↦ ymExpect4D G s b N F) = fun b ↦
      (mgf (plaqSum s) ν b - c * mgf (plaqSum s) (linkHaar4D G N) b) /
        mgf (plaqSum s) (linkHaar4D G N) b := by
    funext b
    unfold ymExpect4D
    rw [hnum b]
    rfl
  rw [hfun]
  refine (hAν.sub (analyticAt_const.mul hAμ)).div hAμ ?_
  exact (wilsonPartition4D_pos G hs β N).ne'

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {a : ℝ}
  {φ : Site4D N → (Link4D N → G) → ℝ} {s : G → ℝ}

/-- The state of a rung at a polynomial is analytic in the coupling. -/
theorem analyticAt_rungEv (hs : Continuous s) (hcont : ∀ x, Continuous (φ x))
    (p : MvPolynomial Sym ℝ) (β : ℝ) :
    AnalyticAt ℝ (fun b : ℝ ↦ rungEv N a φ s b p) β :=
  analyticAt_ymExpect4D hs N (continuous_rungFn N a φ hcont p) β

/-- **THE CONNECTED REFLECTED FORM IS ANALYTIC IN THE COUPLING.** -/
theorem analyticAt_conn (hs : Continuous s) (hcont : ∀ x, Continuous (φ x))
    (p q : MvPolynomial Sym ℝ) (β : ℝ) :
    AnalyticAt ℝ (fun b : ℝ ↦ conn N a φ s b p q) β := by
  unfold conn
  exact (analyticAt_rungEv hs hcont _ β).sub
    ((analyticAt_rungEv hs hcont p β).mul (analyticAt_rungEv hs hcont q β))

/-- **ONE COUPLING GIVES ARBITRARILY LARGE ONES.** -/
theorem exists_coupling_ge_conn_pos (hs : Continuous s) (hcont : ∀ x, Continuous (φ x))
    (p : MvPolynomial Sym ℝ) (hnn : ∀ β : ℝ, 0 ≤ conn N a φ s β p p) {β₁ : ℝ}
    (h1 : 0 < conn N a φ s β₁ p p) (B : ℝ) :
    ∃ β : ℝ, B ≤ β ∧ 0 < conn N a φ s β p p := by
  obtain ⟨β, hβ, hne⟩ := exists_ge_ne_zero_of_analytic
    (V := fun b : ℝ ↦ conn N a φ s b p p) (fun β ↦ analyticAt_conn hs hcont p p β) h1.ne' B
  exact ⟨β, hβ, lt_of_le_of_ne (hnn β) (Ne.symm hne)⟩

/-! ## Part 3. With the propagation of section 20 -/

/-- **ONE REAL COUPLING AT ONE LATTICE STEP GIVES EVERY HEIGHT AT COUPLINGS AS LARGE AS ONE
WISHES.**  On a rung, for a symbol `y` supported in `t₀ ≤ v₀`, `|v| ≤ R`, with room for `J` steps,
and `1 ≤ k ≤ J`: if the lattice variance functional at `y` translated one lattice step upward is
positive at ONE real coupling `β₁`, then for every `B` there is a coupling `β ≥ B` at which it is
positive at `y` translated `k` steps upward. -/
theorem exists_coupling_ge_latVar_pos {n : ℕ} (hN0 : N 0 = 2 * n)
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (ha : 0 < a)
    (hcont : ∀ x, Continuous (φ x)) (r : ℕ)
    (hloc : ∀ (x : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r x e.1 → U e = V e) → φ x U = φ x V)
    (hcov : ∀ (x v : Site4D N) (U : Link4D N → G), φ (x + v) (shiftConfig v U) = φ x U)
    (hcell : ∀ (x : Site4D N) (U : Link4D N → G), φ (cellRefl0 x) U = φ x (reflLinkConfig0 U))
    {t₀ R : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀) (hlow : (r : ℝ) * a ≤ t₀) (J : ℕ)
    (hhigh : R + a * (J : ℝ) + (r : ℝ) * a < (n : ℝ) * a)
    (y : Sym) (hy : y ∈ boxSyms t₀ R) {k : ℕ} (hk1 : 1 ≤ k) (hkJ : k ≤ J)
    (R₁ : ℝ) (hR₁ : 0 < R₁)
    (hb₁ : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 → euclidNormSq4 v ≤ R₁ ^ 2)
    (hp₁ : ∀ v : Spacetime4, (symShift (a * ((1 : ℕ) : ℝ)) y).1 v ≠ 0 → t₀ ≤ v 0)
    (R₂ : ℝ) (hR₂ : 0 < R₂)
    (hb₂ : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 → euclidNormSq4 v ≤ R₂ ^ 2)
    (hp₂ : ∀ v : Spacetime4, (symShift (a * (k : ℝ)) y).1 v ≠ 0 → t₀ ≤ v 0)
    {β₁ : ℝ}
    (hpos : 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β₁ N a φ R₁ hR₁ t₀ ht₀
      (symShift (a * ((1 : ℕ) : ℝ)) y).1 hb₁ hp₁) (B : ℝ) :
    ∃ β : ℝ, B ≤ β ∧ 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β N a φ R₂ hR₂ t₀ ht₀
      (symShift (a * (k : ℝ)) y).1 hb₂ hp₂ := by
  have hpX : (MvPolynomial.X y : MvPolynomial Sym ℝ) ∈ boxAlg t₀ R :=
    MvPolynomial.X_mem_supported.mpr hy
  have hRJ : 0 < R + a * (J : ℝ) := by
    have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) J)
    linarith
  have hmem1 : MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) (MvPolynomial.X y) ∈
      boxAlg t₀ (R + a * (J : ℝ)) := by
    have h1 := rename_symShift_mem_boxAlg (t₀ := t₀) hR
      (mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) 1)) hpX
    have hle : R + a * ((1 : ℕ) : ℝ) ≤ R + a * (J : ℝ) := by
      have hc : ((1 : ℕ) : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr (le_trans hk1 hkJ)
      have := mul_le_mul_of_nonneg_left hc ha.le
      linarith
    have hR0 : 0 ≤ R + a * ((1 : ℕ) : ℝ) := by
      have h := mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) 1)
      linarith
    exact boxAlg_mono hR0 hle h1
  rw [latVar_eq_conn hs β₁ hcont, ← MvPolynomial.rename_X (R := ℝ)] at hpos
  obtain ⟨β, hβ, hβpos⟩ := exists_coupling_ge_conn_pos hs hcont
    (MvPolynomial.rename (symShift (a * ((1 : ℕ) : ℝ))) (MvPolynomial.X y))
    (fun b ↦ conn_self_nonneg hN0 hs hs_conj hs_inv b ha hcont r hloc hcell hRJ hlow hhigh hmem1)
    hpos B
  refine ⟨β, hβ, ?_⟩
  rw [latVar_eq_conn hs β hcont, ← MvPolynomial.rename_X (R := ℝ)]
  exact conn_shift_pos_of_pos hN0 hs hs_conj hs_inv β ha hcont r hloc hcov hcell hR hlow J hhigh
    hpX hk1 hkJ hβpos

end Analytic

end

end Aperanton.ClaySpecCouplingAnalytic4D

#print axioms Aperanton.ClaySpecCouplingAnalytic4D.exists_ge_ne_zero_of_analytic
#print axioms Aperanton.ClaySpecCouplingAnalytic4D.analyticAt_ymExpect4D
#print axioms Aperanton.ClaySpecCouplingAnalytic4D.analyticAt_conn
#print axioms Aperanton.ClaySpecCouplingAnalytic4D.exists_coupling_ge_conn_pos
#print axioms Aperanton.ClaySpecCouplingAnalytic4D.exists_coupling_ge_latVar_pos
