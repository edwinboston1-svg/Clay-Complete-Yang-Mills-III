/-
  Aperanton/OffDiagWrap4D.lean -- THE BOUND ON THE OFF-DIAGONAL SHELLS REACHES THE DIAGONAL THROUGH
  THE PERIOD OF THE TORUS: A CONTROL ON THE HYPOTHESIS `hoff`.

  The page: DOCS/III-CLAY-MILLENNIUM-SPEC-4D-THE-GROUNDED-AXIOMS-PREREGISTRATION.md, section 31
  (staked before this module, commit 1f8e433922); predictions W1 to W4.

  `siteCorr` is periodic with the torus and `offDiagShell4D` is a shell of `ℝ⁴` in the Euclidean
  distance, so two points one period apart lie in the shell and have one site.

  W1.  `pointSite_add_period`: `y` and `y + L a e₀` have the same site of the cubic torus of side `L`.
       `siteCorr_two_wrap`: the two-point function there is the expectation of the square of the
       field at one site.
  W2.  `wrap_mem_shell`: the pair lies in `offDiagShell4D 2 δ` whenever `0 ≤ δ ≤ L a`.
  W3.  `hoff_bounds_onsite`: with `N_m a_m → ∞`, the bound `hoff` gives, eventually, that the
       expectation of the square of the field at every site is at most `8 C₀²`.
  W4.  `selfNorm_onsite_sq`: the square of the self-normalised field at a site has the expectation
       of the squared centred field over the lattice variance functional.
       `hoff_selfNorm_onsite_variance`: the bound `hoff` for the self-normalised fields gives,
       eventually, that expectation at most `8 C₀²` times the lattice variance functional.

  WHAT THIS IS NOT.  A proof that `hoff` fails: that needs a field whose correlation across the
  reflection is small against its variance at a site, and no decay is proved here.  It is the reading
  of what `hoff` asks.  The four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OffDiagSchwingerCompactness4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

open Filter Topology MeasureTheory

namespace Aperanton.OffDiagWrap

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D

noncomputable section

/-! ## W1. Two points one period apart have one site -/

/-- The site of a point of space-time on the cubic torus of side `L` and spacing `a`. -/
def pointSite (L : ℕ) (a : ℝ) (y : Spacetime4) : Site4D (cube4 L) :=
  idxSite (cube4 L) (fun μ ↦ ⌊y μ / a⌋)

/-- **W1: `y` AND `y + L a e₀` HAVE THE SAME SITE.** -/
theorem pointSite_add_period (L : ℕ) (a : ℝ) (ha : 0 < a) (y : Spacetime4) :
    pointSite L a (y + timeVec ((L : ℝ) * a)) = pointSite L a y := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ
    have h0 : (y + timeVec ((L : ℝ) * a)) 0 = y 0 + (L : ℝ) * a := by simp [timeVec]
    have e : (y + timeVec ((L : ℝ) * a)) 0 / a = y 0 / a + ((L : ℕ) : ℝ) := by
      rw [h0, add_div, mul_div_assoc, div_self ha.ne', mul_one]
    show ((⌊(y + timeVec ((L : ℝ) * a)) 0 / a⌋ : ℤ) : ZMod L) = ((⌊y 0 / a⌋ : ℤ) : ZMod L)
    rw [e, Int.floor_add_natCast]
    push_cast
    simp
  · have e : (y + timeVec ((L : ℝ) * a)) μ = y μ := by simp [timeVec, hμ]
    show ((⌊(y + timeVec ((L : ℝ) * a)) μ / a⌋ : ℤ) : ZMod L) = ((⌊y μ / a⌋ : ℤ) : ZMod L)
    rw [e]

section Field

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE TWO-POINT FUNCTION AT TWO POINTS ONE PERIOD APART IS THE EXPECTATION OF THE SQUARE OF THE
FIELD AT ONE SITE.** -/
theorem siteCorr_two_wrap (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (a : ℝ) (ha : 0 < a)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ) (y : Spacetime4) :
    siteCorr s β (cube4 L) a φ 2 ![y, y + timeVec ((L : ℝ) * a)] =
      ymExpect4D G s β (cube4 L) (fun U ↦ φ (pointSite L a y) U * φ (pointSite L a y) U) := by
  have e1 : pointSite L a (y + timeVec ((L : ℝ) * a)) = pointSite L a y :=
    pointSite_add_period L a ha y
  have e2 : (fun U : Link4D (cube4 L) → G ↦
      ∏ i : Fin 2, φ (idxSite (cube4 L) (cellIdx a 2 ![y, y + timeVec ((L : ℝ) * a)] i)) U) =
      fun U ↦ φ (pointSite L a y) U * φ (pointSite L a y) U := by
    funext U
    rw [Fin.prod_univ_two]
    show φ (pointSite L a y) U * φ (pointSite L a (y + timeVec ((L : ℝ) * a))) U = _
    rw [e1]
  show ymExpect4D G s β (cube4 L) (fun U ↦
    ∏ i : Fin 2, φ (idxSite (cube4 L) (cellIdx a 2 ![y, y + timeVec ((L : ℝ) * a)] i)) U) = _
  rw [e2]

end Field

/-! ## W2. The pair lies in the shell -/

lemma normSq_sub_add_timeVec (y : Spacetime4) (c : ℝ) :
    euclidNormSq4 (y - (y + timeVec c)) = c ^ 2 := by
  rw [euclidNormSq4_eq]
  have h0 : (y - (y + timeVec c)) 0 = -c := by simp [timeVec]
  have h1 : (y - (y + timeVec c)) 1 = 0 := by simp [timeVec]
  have h2 : (y - (y + timeVec c)) 2 = 0 := by simp [timeVec]
  have h3 : (y - (y + timeVec c)) 3 = 0 := by simp [timeVec]
  rw [h0, h1, h2, h3]
  ring

lemma normSq_add_timeVec_sub (y : Spacetime4) (c : ℝ) :
    euclidNormSq4 (y + timeVec c - y) = c ^ 2 := by
  rw [euclidNormSq4_eq]
  have h0 : (y + timeVec c - y) 0 = c := by simp [timeVec]
  have h1 : (y + timeVec c - y) 1 = 0 := by simp [timeVec]
  have h2 : (y + timeVec c - y) 2 = 0 := by simp [timeVec]
  have h3 : (y + timeVec c - y) 3 = 0 := by simp [timeVec]
  rw [h0, h1, h2, h3]
  ring

/-- **W2: THE PAIR LIES IN EVERY SHELL UP TO THE PERIOD.** -/
theorem wrap_mem_shell (L : ℕ) (a δ : ℝ) (hδ : 0 ≤ δ) (h : δ ≤ (L : ℝ) * a) (y : Spacetime4) :
    (![y, y + timeVec ((L : ℝ) * a)] : SpacetimeN 2) ∈ offDiagShell4D 2 δ := by
  have hsq : δ ^ 2 ≤ ((L : ℝ) * a) ^ 2 := pow_le_pow_left₀ hδ h 2
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · show δ ^ 2 ≤ euclidNormSq4 (y - (y + timeVec ((L : ℝ) * a)))
    rw [normSq_sub_add_timeVec]
    exact hsq
  · show δ ^ 2 ≤ euclidNormSq4 (y + timeVec ((L : ℝ) * a) - y)
    rw [normSq_add_timeVec_sub]
    exact hsq
  · exact (hij rfl).elim

/-! ## W3 and W4. What `hoff` asks -/

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **W3: `hoff` BOUNDS THE DIAGONAL.**  With `N_m a_m → ∞`, the bound on the off-diagonal shells
gives, eventually in the rung, that the expectation of the square of the field at every site is at
most `8 C₀²`. -/
theorem hoff_bounds_onsite
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) {s : G → ℝ}
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (C₀ : ℝ)
    (hoff : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ,
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) :
    ∀ᶠ m : ℕ in atTop, ∀ y : Spacetime4,
      |ymExpect4D G s (β_lat m) (cube4 (N_lat m))
        (fun U ↦ φ_lat m (pointSite (N_lat m) (a_lat m) y) U *
          φ_lat m (pointSite (N_lat m) (a_lat m) y) U)| ≤ 8 * C₀ ^ 2 := by
  have h2 := hoff 2 one_pos
  have hbig := hIR.eventually_ge_atTop 1
  filter_upwards [h2, hbig] with m hm hL y
  have hmem := wrap_mem_shell (N_lat m) (a_lat m) 1 zero_le_one hL y
  have h := hm _ hmem
  rw [siteCorr_two_wrap s (β_lat m) (N_lat m) (a_lat m) (ha_pos m) (φ_lat m) y] at h
  have hf : (Nat.factorial 2 : ℝ) = 2 := by norm_num [Nat.factorial]
  have hval : C₀ ^ 2 * (Nat.factorial 2 : ℝ) ^ 2 * (1 + (1 : ℝ) ^ (-(4 * ((2 : ℕ) : ℤ) + 3))) =
      8 * C₀ ^ 2 := by
    rw [one_zpow, hf]
    ring
  exact h.trans (le_of_eq hval)

/-- **THE SQUARE OF THE SELF-NORMALISED FIELD AT A SITE** has the expectation of the squared centred
field over the lattice variance functional. -/
theorem selfNorm_onsite_sq (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : Site4D N → (Link4D N → G) → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : 0 < latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos) (σ : Site4D N) :
    ymExpect4D G s β N (fun U ↦
        selfNorm s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos σ U *
          selfNorm s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos σ U) =
      1 / latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos *
        ymExpect4D G s β N (fun U ↦
          (φ σ U - fieldMean s β N φ) * (φ σ U - fieldMean s β N φ)) := by
  have h1 : (fun U : Link4D N → G ↦
      selfNorm s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos σ U *
        selfNorm s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos σ U) =
      fun U ↦ (1 / Real.sqrt (latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos) *
          (1 / Real.sqrt (latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos))) *
        ((φ σ U - fieldMean s β N φ) * (φ σ U - fieldMean s β N φ)) := by
    funext U
    unfold selfNorm aff
    ring
  rw [h1, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const_mul, div_mul_div_comm, one_mul,
    Real.mul_self_sqrt hV.le]

/-- **W4: FOR THE SELF-NORMALISED FIELD, `hoff` ASKS THAT THE VARIANCE AT A SITE BE AT MOST `8 C₀²`
TIMES THE REFLECTED VARIANCE FUNCTIONAL.** -/
theorem hoff_selfNorm_onsite_variance
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    (β_lat : ℕ → ℝ) {s : G → ℝ}
    (φ_lat : ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (hV : ∀ m : ℕ, 0 < latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
      R hR t₀ ht₀ f hf_bdd hf_pos)
    (C₀ : ℝ)
    (hoff : ∀ (n : ℕ) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ x ∈ offDiagShell4D n δ,
        |siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd hf_pos)
          n x| ≤
          C₀ ^ n * (Nat.factorial n : ℝ) ^ 2 * (1 + δ ^ (-(4 * (n : ℤ) + 3)))) :
    ∀ᶠ m : ℕ in atTop, ∀ y : Spacetime4,
      ymExpect4D G s (β_lat m) (cube4 (N_lat m)) (fun U ↦
          (φ_lat m (pointSite (N_lat m) (a_lat m) y) U -
              fieldMean s (β_lat m) (cube4 (N_lat m)) (φ_lat m)) *
            (φ_lat m (pointSite (N_lat m) (a_lat m) y) U -
              fieldMean s (β_lat m) (cube4 (N_lat m)) (φ_lat m))) ≤
        8 * C₀ ^ 2 * latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m)
          R hR t₀ ht₀ f hf_bdd hf_pos := by
  have h := hoff_bounds_onsite N_lat a_lat ha_pos hIR β_lat
    (fun m ↦ selfNorm s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd
      hf_pos) C₀ hoff
  filter_upwards [h] with m hm y
  have hy := hm y
  have hVm := hV m
  rw [selfNorm_onsite_sq s (β_lat m) (cube4 (N_lat m)) (a_lat m) (φ_lat m) R hR t₀ ht₀ f hf_bdd
    hf_pos hVm (pointSite (N_lat m) (a_lat m) y), abs_mul,
    abs_of_pos (one_div_pos.mpr hVm)] at hy
  have h4 : ∀ (V E : ℝ), 0 < V → 1 / V * |E| ≤ 8 * C₀ ^ 2 → E ≤ 8 * C₀ ^ 2 * V := by
    intro V E hV0 hE
    have h5 : |E| = V * (1 / V * |E|) := by
      field_simp
    calc E ≤ |E| := le_abs_self E
      _ = V * (1 / V * |E|) := h5
      _ ≤ V * (8 * C₀ ^ 2) := mul_le_mul_of_nonneg_left hE hV0.le
      _ = 8 * C₀ ^ 2 * V := by ring
  exact h4 _ _ hVm hy

end Lattice

end

end Aperanton.OffDiagWrap

#print axioms Aperanton.OffDiagWrap.pointSite_add_period
#print axioms Aperanton.OffDiagWrap.siteCorr_two_wrap
#print axioms Aperanton.OffDiagWrap.wrap_mem_shell
#print axioms Aperanton.OffDiagWrap.hoff_bounds_onsite
#print axioms Aperanton.OffDiagWrap.selfNorm_onsite_sq
#print axioms Aperanton.OffDiagWrap.hoff_selfNorm_onsite_variance
