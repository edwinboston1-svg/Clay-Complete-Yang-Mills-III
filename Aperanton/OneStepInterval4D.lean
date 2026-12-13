/-
  Aperanton/OneStepInterval4D.lean -- THE COUPLINGS WHERE THE LATTICE VARIANCE FUNCTIONAL VANISHES
  ARE ISOLATED: EVERY OPEN INTERVAL OF COUPLINGS HOLDS A GOOD ONE, AND A SCHEDULE EXISTS WITHIN
  ANY TOLERANCE OF ANY PRESCRIBED ONE.

  The page: DOCS/III-ONE-STEP-INEQUALITY-4D-THE-CONNECTED-CORRELATION-OF-THE-CELL-FIELD-IS-NOT-ZERO.md,
  section 9 (staked before this module, commit f4351dde9d); predictions S10 and S11.

  `exists_mem_Ioo_ne_zero_of_analytic`: a function analytic on the line and not `0` at one point
     is not `0` somewhere in every open interval.
  `exists_coupling_Ioo_latVar_pos`: on a rung, for a continuous local field that reads the cell
     and a symbol that fits: if `0 < latVar` at one coupling, every open interval of couplings
     holds one with `0 < latVar`.
  `interval_one_rung`, `cube_interval_one_rung`: under the hypotheses of Theorem S on one rung,
     for the plaquette cell field and for the 24-face cube field.
  `carrier_schedule_near`, `carrier_cube_schedule_near`: for every carrier, every prescribed
     schedule `β⁰` and every tolerance `ε m > 0`, a schedule with `β⁰ m < β_lat m < β⁰ m + ε m`
     and `0 < latVar` at every rung.

  What is NOT in this module.  A lower bound for the variance at the chosen coupling.  A bound
  for the normalised field.  No term of `GroundedYangMills4D G L`.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepCubeSchedule4D

set_option linter.style.header false
set_option maxSynthPendingDepth 3
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.OneStep4D

open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Psychrotes Aperanton.Peristrophe
open Aperanton.PlaquetteFourthCumulant4D Aperanton.PlaquetteSliceCumulant4D
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecSmearedField4D
open Aperanton.ClaySpecFieldAlgebra4D

noncomputable section

/-- **A FUNCTION ANALYTIC ON THE LINE THAT IS NOT `0` AT ONE POINT IS NOT `0` SOMEWHERE IN EVERY
OPEN INTERVAL.** -/
theorem exists_mem_Ioo_ne_zero_of_analytic {V : ℝ → ℝ} (hV : ∀ β : ℝ, AnalyticAt ℝ V β)
    {β₁ : ℝ} (h1 : V β₁ ≠ 0) {c d : ℝ} (hcd : c < d) : ∃ β : ℝ, c < β ∧ β < d ∧ V β ≠ 0 := by
  by_contra hcon
  have hzero : ∀ β : ℝ, c < β → β < d → V β = 0 := fun β hc hd ↦ by
    by_contra hne
    exact hcon ⟨β, hc, hd, hne⟩
  have hAn : AnalyticOnNhd ℝ V Set.univ := fun β _ ↦ hV β
  have hmid1 : c < (c + d) / 2 := by linarith
  have hmid2 : (c + d) / 2 < d := by linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] ((c + d) / 2), V z = 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hmid1 hmid2)] with z hz
    exact hzero z hz.1 hz.2
  have h := hAn.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ ((c + d) / 2)) hfreq
  exact h1 (h (Set.mem_univ β₁))

section Interval

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **ON A RUNG, ONE GOOD COUPLING GIVES ONE IN EVERY OPEN INTERVAL.** -/
theorem exists_coupling_Ioo_latVar_pos {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {n : ℕ}
    (hN0 : N 0 = 2 * n) {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) {a : ℝ}
    (ha : 0 < a) {φ : Site4D N → (Link4D N → G) → ℝ} (hcont : ∀ σ, Continuous (φ σ)) (r : ℕ)
    (hloc : ∀ (σ : Site4D N) (U V : Link4D N → G),
      (∀ e : Link4D N, SiteNear4D N r σ e.1 → U e = V e) → φ σ U = φ σ V)
    (hcell : ∀ (σ : Site4D N) (U : Link4D N → G), φ (cellRefl0 σ) U = φ σ (reflLinkConfig0 U))
    (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hlow : (r : ℝ) * a ≤ t₀) (hhigh : R + (r : ℝ) * a < (n : ℝ) * a) {β₁ : ℝ}
    (hβ₁ : 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β₁ N a φ R hR t₀ ht₀ x.1 hbdd hpos)
    {c d : ℝ} (hcd : c < d) :
    ∃ β : ℝ, c < β ∧ β < d ∧
      0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β N a φ R hR t₀ ht₀ x.1 hbdd hpos := by
  have hmem : (MvPolynomial.X x : MvPolynomial Sym ℝ) ∈
      Aperanton.ClaySpecZeroPropagation4D.boxAlg t₀ R :=
    MvPolynomial.X_mem_supported.mpr ⟨hpos, hbdd⟩
  have heq : ∀ β : ℝ,
      Aperanton.ClaySpecLatticeVariance4D.latVar s β N a φ R hR t₀ ht₀ x.1 hbdd hpos =
        Aperanton.ClaySpecZeroPropagation4D.conn N a φ s β (MvPolynomial.X x)
          (MvPolynomial.X x) :=
    fun β ↦ Aperanton.ClaySpecZeroPropagation4D.latVar_eq_conn hs β hcont x R hR t₀ ht₀ hbdd hpos
  rw [heq β₁] at hβ₁
  obtain ⟨β, hc, hd, hne⟩ := exists_mem_Ioo_ne_zero_of_analytic
    (V := fun b : ℝ ↦ Aperanton.ClaySpecZeroPropagation4D.conn N a φ s b (MvPolynomial.X x)
      (MvPolynomial.X x))
    (fun β ↦ Aperanton.ClaySpecCouplingAnalytic4D.analyticAt_conn hs hcont (MvPolynomial.X x)
      (MvPolynomial.X x) β) hβ₁.ne' hcd
  refine ⟨β, hc, hd, ?_⟩
  rw [heq β]
  exact lt_of_le_of_ne
    (Aperanton.ClaySpecZeroPropagation4D.conn_self_nonneg hN0 hs hs_conj hs_inv β ha hcont r
      hloc hcell hR hlow hhigh hmem) (Ne.symm hne)

/-- **EVERY OPEN INTERVAL OF COUPLINGS HOLDS A GOOD ONE: THE PLAQUETTE CELL FIELD.** -/
theorem interval_one_rung {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ}
    (hs : IsCentralSym s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0) {a : ℝ}
    (ha : 0 < a) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) {k : ℕ} (hk : 1 ≤ k)
    (hlayer : ((k : ℝ) + 1) * a ≤ t₀) (vstar : Spacetime4) (hvpos : 0 < (x.1 vstar).re)
    (hvlayer : ⌊vstar 0 / a⌋ = (k : ℤ) + 1)
    (hroom : R + a * (2 * (k : ℝ) + 2) < (n : ℝ) * a) {c d : ℝ} (hcd : c < d) :
    ∃ β : ℝ, c < β ∧ β < d ∧ 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β N a
      (plaqCellField s) R hR t₀ ht₀ x.1 hbdd hpos := by
  obtain ⟨β₁, -, hβ₁⟩ := schedule_one_rung hN hev hN0 hn hs hs0 h1 ha x hR ht₀ hbdd hpos hre hk
    hlayer vstar hvpos hvlayer hroom 0
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hka : 0 ≤ a * (k : ℝ) := mul_nonneg ha.le hk0
  have hlow : ((1 : ℕ) : ℝ) * a ≤ t₀ := by
    push_cast
    nlinarith
  have hhigh : R + ((1 : ℕ) : ℝ) * a < (n : ℝ) * a := by
    push_cast
    nlinarith
  exact exists_coupling_Ioo_latVar_pos hN0 hs.cont hs.conj hs.inv ha
    (fun σ ↦ continuous_plaqCellField hs.cont σ) 1
    (fun σ U V h ↦ plaqCellField_local s σ U V h)
    (fun σ U ↦ plaqCellField_cellRefl0 s hs.conj hs.inv σ U) x hR ht₀ hbdd hpos hlow hhigh hβ₁
    hcd

/-- **EVERY OPEN INTERVAL OF COUPLINGS HOLDS A GOOD ONE: THE CUBE FIELD.** -/
theorem cube_interval_one_rung {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (hN : ∀ μ : Fin 4, 3 ≤ N μ)
    (hev : ∀ μ : Fin 4, 2 ∣ N μ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 8 ≤ n) {s : G → ℝ}
    (hs : IsCentralSym s) (hs0 : ∫ g : G, s g ∂(probHaar G) = 0) (h1 : s 1 ≠ 0) {a : ℝ}
    (ha : 0 < a) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re) {k : ℕ} (hk : 1 ≤ k)
    (hlayer : ((k : ℝ) + 1) * a ≤ t₀) (vstar : Spacetime4) (hvpos : 0 < (x.1 vstar).re)
    (hvlayer : ⌊vstar 0 / a⌋ = (k : ℤ) + 1)
    (hroom : R + a * (2 * (k : ℝ) + 2) < (n : ℝ) * a) {c d : ℝ} (hcd : c < d) :
    ∃ β : ℝ, c < β ∧ β < d ∧ 0 < Aperanton.ClaySpecLatticeVariance4D.latVar s β N a
      (plaqCubeCellField s) R hR t₀ ht₀ x.1 hbdd hpos := by
  obtain ⟨β₁, -, hβ₁⟩ := cube_schedule_one_rung hN hev hN0 hn hs hs0 h1 ha x hR ht₀ hbdd hpos
    hre hk hlayer vstar hvpos hvlayer hroom 0
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hka : 0 ≤ a * (k : ℝ) := mul_nonneg ha.le hk0
  have hlow : ((1 : ℕ) : ℝ) * a ≤ t₀ := by
    push_cast
    nlinarith
  have hhigh : R + ((1 : ℕ) : ℝ) * a < (n : ℝ) * a := by
    push_cast
    nlinarith
  exact exists_coupling_Ioo_latVar_pos hN0 hs.cont hs.conj hs.inv ha
    (fun σ ↦ continuous_plaqCubeCellField hs.cont σ) 1
    (fun σ U V h ↦ plaqCubeCellField_local s σ U V h)
    (fun σ U ↦ plaqCubeCellField_cellRefl0 s hs.conj hs.inv σ U) x hR ht₀ hbdd hpos hlow hhigh
    hβ₁ hcd

/-- **A SCHEDULE WITHIN ANY TOLERANCE OF ANY PRESCRIBED ONE: THE PLAQUETTE CELL FIELD OF A
CARRIER.** -/
theorem carrier_schedule_near {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) (β0 ε : ℕ → ℝ)
    (hε : ∀ m : ℕ, 0 < ε m) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, β0 m < β_lat m ∧ β_lat m < β0 m + ε m) ∧
      ∀ m : ℕ, 0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos := by
  have key : ∀ m : ℕ, ∃ β : ℝ, β0 m < β ∧ β < β0 m + ε m ∧
      0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq β (cube4 (N_lat m)) (a_lat m)
        (plaqCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos := by
    intro m
    obtain ⟨k, hk1, hlayer, v, hv, hvl⟩ := exists_layer_point (ha m) x hpos htight (h2 m)
    have hroom' : R + a_lat m * (2 * (k : ℝ) + 2) < (n m : ℝ) * a_lat m := by
      have e : a_lat m * (2 * (k : ℝ) + 2) = 2 * (((k : ℝ) + 1) * a_lat m) := by ring
      rw [e]
      linarith [hroom m]
    have hNm : ∀ μ : Fin 4, 3 ≤ cube4 (N_lat m) μ := fun μ ↦ by
      show 3 ≤ N_lat m
      have := hN0 m
      have := hn m
      omega
    have hevm : ∀ μ : Fin 4, 2 ∣ cube4 (N_lat m) μ := fun μ ↦ ⟨n m, hN0 m⟩
    exact interval_one_rung (N := cube4 (N_lat m)) hNm hevm (hN0 m) (hn m)
      (isCentralSym_wilsonPlaq C) (integral_wilsonPlaq_eq_zero C) (wilsonPlaq_one_pos C).ne'
      (ha m) x hR ht₀ hbdd hpos hre hk1 hlayer v hv hvl hroom' (by linarith [hε m])
  choose β hβ using key
  exact ⟨β, fun m ↦ ⟨(hβ m).1, (hβ m).2.1⟩, fun m ↦ (hβ m).2.2⟩

/-- **A SCHEDULE WITHIN ANY TOLERANCE OF ANY PRESCRIBED ONE: THE CUBE FIELD OF A CARRIER.** -/
theorem carrier_cube_schedule_near {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)] (n : ℕ → ℕ)
    (hN0 : ∀ m : ℕ, N_lat m = 2 * n m) (hn : ∀ m : ℕ, 8 ≤ n m) (a_lat : ℕ → ℝ)
    (ha : ∀ m : ℕ, 0 < a_lat m) (x : Sym) {R t₀ : ℝ} (hR : 0 < R) (ht₀ : 0 < t₀)
    (hbdd : ∀ v : Spacetime4, x.1 v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hpos : ∀ v : Spacetime4, x.1 v ≠ 0 → t₀ ≤ v 0)
    (hre : ∀ v : Spacetime4, 0 ≤ (x.1 v).re)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ v : Spacetime4, 0 < (x.1 v).re ∧ v 0 < t₀ + ε)
    (h2 : ∀ m : ℕ, 2 * a_lat m ≤ t₀)
    (hroom : ∀ m : ℕ, R + 2 * t₀ < (n m : ℝ) * a_lat m) (β0 ε : ℕ → ℝ)
    (hε : ∀ m : ℕ, 0 < ε m) :
    ∃ β_lat : ℕ → ℝ, (∀ m : ℕ, β0 m < β_lat m ∧ β_lat m < β0 m + ε m) ∧
      ∀ m : ℕ, 0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq (β_lat m)
        (cube4 (N_lat m)) (a_lat m) (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd
        hpos := by
  have key : ∀ m : ℕ, ∃ β : ℝ, β0 m < β ∧ β < β0 m + ε m ∧
      0 < Aperanton.ClaySpecLatticeVariance4D.latVar C.wilsonPlaq β (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ x.1 hbdd hpos := by
    intro m
    obtain ⟨k, hk1, hlayer, v, hv, hvl⟩ := exists_layer_point (ha m) x hpos htight (h2 m)
    have hroom' : R + a_lat m * (2 * (k : ℝ) + 2) < (n m : ℝ) * a_lat m := by
      have e : a_lat m * (2 * (k : ℝ) + 2) = 2 * (((k : ℝ) + 1) * a_lat m) := by ring
      rw [e]
      linarith [hroom m]
    have hNm : ∀ μ : Fin 4, 3 ≤ cube4 (N_lat m) μ := fun μ ↦ by
      show 3 ≤ N_lat m
      have := hN0 m
      have := hn m
      omega
    have hevm : ∀ μ : Fin 4, 2 ∣ cube4 (N_lat m) μ := fun μ ↦ ⟨n m, hN0 m⟩
    exact cube_interval_one_rung (N := cube4 (N_lat m)) hNm hevm (hN0 m) (hn m)
      (isCentralSym_wilsonPlaq C) (integral_wilsonPlaq_eq_zero C) (wilsonPlaq_one_pos C).ne'
      (ha m) x hR ht₀ hbdd hpos hre hk1 hlayer v hv hvl hroom' (by linarith [hε m])
  choose β hβ using key
  exact ⟨β, fun m ↦ ⟨(hβ m).1, (hβ m).2.1⟩, fun m ↦ (hβ m).2.2⟩

end Interval

end

end Aperanton.OneStep4D

#print axioms Aperanton.OneStep4D.exists_mem_Ioo_ne_zero_of_analytic
#print axioms Aperanton.OneStep4D.exists_coupling_Ioo_latVar_pos
#print axioms Aperanton.OneStep4D.carrier_schedule_near
#print axioms Aperanton.OneStep4D.carrier_cube_schedule_near
