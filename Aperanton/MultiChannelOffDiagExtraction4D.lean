/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.OSBorchersPositivityAndWightmanTarget4D
import Aperanton.ClayCompleteJaffeWittenTarget4D
import Aperanton.MultiChannelWightmanAndEMT4D

/-!
# Countable Multi-Channel Off-Diagonal Subsequence Extraction, Schwartz-Ball Normalization, and
Sublist Centering in 4D

Serves `DOCS/III-WALL5-QUOTIENT-TWIST-DECOUPLING-AND-MULTICHANNEL-DISCHARGE-4D-PREREGISTRATION.md`
and `DOCS/III-MULTI-CHANNEL-CURVATURE-EMT-AND-QUOTIENT-SYNTHESIS-4D-PREREGISTRATION.md`.

## Summary of Sections

1. **Countable Multi-Channel Off-Diagonal Extraction (`exists_subseq_mixed_offDiag_limit`):**
   Simultaneous Cantor diagonal extraction of a single strictly increasing subsequence `ν : ℕ → ℕ`
   across all arities `n : ℕ`, all channel tuples `αs : Fin n → ι`, and all harmonic separation
   scales `shellSep q = 1 / (q + 1)` over a countable channel index `ι`, preserving Euclidean shift
   invariance, reality on real test functions, zero-point normalization, and scalar consistency.
2. **Two-Sided `[1/2, 1]` Schwartz-Ball Normalization (`schwartz_ball_rescaling_pin`):**
   Smooth 4D plateau cutoffs `cutoffSchwartz4D` converging in every `(Q, Q)` Schwartz seminorm and
   exact reciprocal supremum rescaling achieving both upper unit-ball bound `≤ 1` and
   compact-support
   lower excitation `≥ 1 / 2`.
3. **Recursive Sublist Centering (`displacedPlaq_centeredProduct_eq_combo`,
   `closedLoop_centeredProduct_eq_combo`):**
   Exact finite linear expansion of centered displaced-plaquette monomials and closed Wilson-loop
   polynomials into strictly shorter proper sublists with monotone spatial locality radius.

Classical weak-* compactness and Schwartz space seminar bounds carry `W = 0`; the 4D lattice-to-
continuum multi-channel extraction and composite loop sublist centering are machine-checked here
with zero `sorry` and zero custom axioms.

## What this file does not prove

* `exists_subseq_mixed_offDiag_limit` takes the shell bound `hM_shell` as a hypothesis: for each
  arity, tuple of channels and separation, a bound of the mixed site correlator on the
  off-diagonal shell, eventually along the schedule. Nothing here proves that bound. It is the
  many-channel form of the off-diagonal bound, which is open.
* `schwartz_ball_rescaling_pin` is a statement about a continuous linear map into a Hilbert
  space that is handed to it. No Hilbert space is built in this file.
* The file was written under the name `MultiChannelOSHilbert4D`. Rows `MCH1` to `MCH4` of the
  Wall-5 page name objects that are not in it; that page's section 7 scores the rows.
* `(UNB)` is not proved. The four-dimensional continuum gap is not proved.
-/

namespace Aperanton.MultiChannelOffDiagExtraction4D

open Aperanton.MultiChannelWightmanAndEMT4D


open Filter Set Topology MeasureTheory Metric Finset
open scoped InnerProductSpace ComplexConjugate ENNReal
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCompactness4D
open Aperanton.ClaySpecSmearedField4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.OffDiagSchwingerCompactness4D Aperanton.OffDiagOSDatum
open Aperanton.ClayCompleteJaffeWittenTarget4D

noncomputable section

/-!
## Section 1. Countable Multi-Channel Off-Diagonal Subsequence Extraction

In four-dimensional lattice gauge theory, smearing an `n`-tuple of site observables
`φs : Fin n → Site4D N → (Link4D N → G) → ℝ` against a Schwartz test function `F` defines the
mixed lattice Schwinger distribution `latticeMixedSchwinger`. We first establish its exact integral
representation, zero-point normalization, reality on real-valued test functions, lattice-vector
shift invariance, and ball-truncated shell bounds, and then perform simultaneous Banach–Alaoglu
extraction over the countable product indexed by `Σ n : ℕ, (Fin n → ι) × ℕ`.
-/

section MixedLatticeAndCompactness

/-- Integral pairing representation of `latticeMixedSchwinger` against the piecewise-constant
    correlator `latticeMixedSiteCorr`. -/
theorem latticeMixedSchwinger_apply_siteCorr
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeMixedSchwinger s β N a n φs F =
      ∫ x : SpacetimeN n, F x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ) := by
  unfold latticeMixedSchwinger
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_latticeMixedSiteCorr s β N a n φs)] with x hx
  rw [hx, smul_eq_mul]

/-- At arity `n = 0`, the empty product of observables is identically `1`, so `ymExpect4D`
    normalizes `latticeMixedSchwinger` to point evaluation `F 0`. -/
theorem latticeMixedSchwinger_zero_apply
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φs : Fin 0 → Site4D N → (Link4D N → G) → ℝ)
    (F : SchwartzMap (SpacetimeN 0) ℂ) :
    latticeMixedSchwinger s β N a 0 φs F = F 0 := by
  rw [latticeMixedSchwinger_apply_siteCorr]
  have hcorr1 : ∀ x : SpacetimeN 0, latticeMixedSiteCorr s β N a 0 φs x = 1 := fun x ↦ by
    unfold latticeMixedSiteCorr latticeMixedSiteCorrSites
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1
  simp_rw [hcorr1, Complex.ofReal_one, mul_one]
  have h0 := Aperanton.Peristrophe.lebesgue_zero_apply F
  rwa [Aperanton.Peristrophe.lebesgueTD_apply] at h0

/-- Every mixed lattice Schwinger distribution takes real values on real-valued Schwartz test
    functions because `latticeMixedSiteCorr` is real-valued. -/
theorem latticeMixedSchwinger_im_eq_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (F : SchwartzMap (SpacetimeN n) ℂ)
    (hF : ∀ x : SpacetimeN n, (F x).im = 0) :
    (latticeMixedSchwinger s β N a n φs F).im = 0 := by
  rw [latticeMixedSchwinger_apply_siteCorr]
  have h : (fun x : SpacetimeN n ↦ F x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) =
      fun x : SpacetimeN n ↦ (((F x).re * latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ) := by
    funext x
    apply Complex.ext
    · simp
    · simp [hF x]
  rw [h, integral_complex_ofReal]
  exact Complex.ofReal_im _

/-- Simultaneous torus translation of all `n` evaluation sites leaves `latticeMixedSiteCorrSites`
    unchanged whenever each factor `φs i` is shift-covariant. -/
lemma latticeMixedSiteCorrSites_add
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (hφs : ∀ (i : Fin n) (x v : Site4D N) (U : Link4D N → G),
      φs i (x + v) (shiftConfig v U) = φs i x U)
    (σ : Fin n → Site4D N) (v : Site4D N) :
    latticeMixedSiteCorrSites s β N n φs (fun i ↦ σ i + v) =
      latticeMixedSiteCorrSites s β N n φs σ := by
  unfold latticeMixedSiteCorrSites
  have h := Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) s β v
    (fun U : Link4D N → G ↦ ∏ i : Fin n, φs i (σ i + v) U)
  refine h.symm.trans ?_
  congr 1
  funext U
  exact Finset.prod_congr rfl fun i _ ↦ hφs i (σ i) v U

/-- Diagonal translation of `(ℝ⁴)ⁿ` by an integer multiple `a · k` of a positive grid spacing
    `a > 0` leaves `latticeMixedSiteCorr` unchanged. -/
lemma latticeMixedSiteCorr_add_lattice
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {a : ℝ} (ha : a ≠ 0) (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (hφs : ∀ (i : Fin n) (x v : Site4D N) (U : Link4D N → G),
      φs i (x + v) (shiftConfig v U) = φs i x U)
    (k : Fin 4 → ℤ) (x : SpacetimeN n) :
    latticeMixedSiteCorr s β N a n φs (x + fun _ : Fin n ↦ fun μ : Fin 4 ↦ a * (k μ : ℝ)) =
      latticeMixedSiteCorr s β N a n φs x := by
  unfold latticeMixedSiteCorr
  have hcell : (fun i : Fin n ↦ idxSite N
      (cellIdx a n (x + fun _ : Fin n ↦ fun μ : Fin 4 ↦ a * (k μ : ℝ)) i)) =
      fun i : Fin n ↦ idxSite N (cellIdx a n x i) + idxSite N k := by
    funext i
    rw [Aperanton.RungSchwingerLimit.cellIdx_add_diag ha n x k i,
      Aperanton.RungSchwingerLimit.idxSite_add]
  rw [hcell]
  exact latticeMixedSiteCorrSites_add s β N n φs hφs _ (idxSite N k)

/-- Every continuum shift vector `c ∈ ℝ⁴` lies within distance `a` in each coordinate of a discrete
    lattice vector `c' = a ⌊c / a⌋` under which `latticeMixedSchwinger` is invariant. -/
theorem exists_near_shift_invariant_mixed
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {a : ℝ} (ha : 0 < a) (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    (hφs : ∀ (i : Fin n) (x v : Site4D N) (U : Link4D N → G),
      φs i (x + v) (shiftConfig v U) = φs i x U)
    (c : Spacetime4) :
    ∃ c' : Spacetime4, (∀ μ : Fin 4, |c μ - c' μ| ≤ a) ∧
      ∀ F : SchwartzMap (SpacetimeN n) ℂ,
        latticeMixedSchwinger s β N a n φs (schwartzShiftN n c' F) =
          latticeMixedSchwinger s β N a n φs F := by
  let k : Fin 4 → ℤ := fun μ ↦ ⌊c μ / a⌋
  refine ⟨fun μ : Fin 4 ↦ a * ((k μ : ℤ) : ℝ), fun μ ↦ ?_, fun F ↦ ?_⟩
  · have hca : a * (c μ / a) = c μ := mul_div_cancel₀ (c μ) ha.ne'
    have h1 : c μ - a * ((k μ : ℤ) : ℝ) = a * (c μ / a - ((k μ : ℤ) : ℝ)) := by
      rw [mul_sub, hca]
    have h2 : |c μ / a - ((k μ : ℤ) : ℝ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [Int.floor_le (c μ / a)], by linarith [Int.lt_floor_add_one (c μ / a)]⟩
    rw [h1, abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left h2 ha.le).trans (mul_one a).le
  · rw [latticeMixedSchwinger_apply_siteCorr, latticeMixedSchwinger_apply_siteCorr]
    exact Aperanton.Peristrophe.integral_shift_mul_periodic n F
      (latticeMixedSiteCorr s β N a n φs)
      (fun _ : Fin n ↦ fun μ : Fin 4 ↦ a * ((k μ : ℤ) : ℝ))
      (latticeMixedSiteCorr_add_lattice s β N ha.ne' n φs hφs k)

/-- Norm bound for `latticeMixedSchwinger` when `F` is supported inside `offDiagShell4D n δ ∩ ballN
    n ρ`
    and `|latticeMixedSiteCorr| ≤ C` on that shell-ball intersection. -/
lemma norm_latticeMixedSchwinger_le_of_ball_shell_bound
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (n : ℕ) (φs : Fin n → Site4D N → (Link4D N → G) → ℝ)
    {δ ρ C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x ∈ offDiagShell4D n δ, x ∈ ballN n ρ →
      |latticeMixedSiteCorr s β N a n φs x| ≤ C)
    (F : SchwartzMap (SpacetimeN n) ℂ)
    (hF_supp : ∀ x : SpacetimeN n, F x ≠ 0 → x ∈ offDiagShell4D n δ)
    (hF_ball : ∀ x : SpacetimeN n, F x ≠ 0 → x ∈ ballN n ρ) :
    ‖latticeMixedSchwinger s β N a n φs F‖ ≤ C * ∫ x : SpacetimeN n, ‖F x‖ := by
  rw [latticeMixedSchwinger_apply_siteCorr]
  have e : (∫ x : SpacetimeN n, F x * ((latticeMixedSiteCorr s β N a n φs x : ℝ) : ℂ)) =
      ∫ x : SpacetimeN n,
        F x * (((ballN n ρ).indicator (latticeMixedSiteCorr s β N a n φs) x : ℝ) : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : F x = 0
    · change F x * _ = F x * _
      rw [hx, zero_mul, zero_mul]
    · change F x * _ = F x * _
      rw [Set.indicator_of_mem (hF_ball x hx)]
  rw [e]
  refine norm_integral_le_of_shell_bound δ
    ((ballN n ρ).indicator (latticeMixedSiteCorr s β N a n φs))
    ((measurable_latticeMixedSiteCorr s β N a n φs).indicator (measurableSet_ballN n ρ))
    hC0 (fun x hx ↦ ?_) F hF_supp
  by_cases hb : x ∈ ballN n ρ
  · rw [Set.indicator_of_mem hb]
    exact hC x hx hb
  · rw [Set.indicator_of_notMem hb, abs_zero]
    exact hC0

/-- **Abstract Countable Multi-Channel Off-Diagonal Kernel Extraction
    (`exists_subseq_mixed_kernel_pairing`):**
    For any countable channel type `ι` (`[Countable ι]`) and measurable real kernels
    `K m n αs : SpacetimeN n → ℝ` eventually bounded by `M_shell n αs δ` on each `offDiagShell4D
    n δ`
    (`δ > 0`), sequential compactness of the countable product of weak-* dual balls over
    `Σ n : ℕ, (Fin n → ι) × ℕ` extracts a SINGLE `StrictMono ν` and complex-linear functionals
    `S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` converging simultaneously
    across all arities `n` and all channel tuples `αs : Fin n → ι`, with sharp `L¹` shell bounds. -/
theorem exists_subseq_mixed_kernel_pairing
    {ι : Type} [Countable ι]
    (K : ℕ → ∀ n : ℕ, (Fin n → ι) → SpacetimeN n → ℝ)
    (hK_meas : ∀ (m n : ℕ) (αs : Fin n → ι), Measurable (K m n αs))
    (M_shell : ∀ n : ℕ, (Fin n → ι) → ℝ → ℝ)
    (hM : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ, |K m n αs y| ≤ M_shell n αs δ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ ∫ x : SpacetimeN n, F.1 x * ((K (ν k) n αs x : ℝ) : ℂ))
            atTop (𝓝 (S_mix n αs F))) ∧
        (∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ → ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤ max 0 (M_shell n αs δ) * ∫ x : SpacetimeN n, ‖F.1 x‖) := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let Idx : Type := Σ n : ℕ, (Fin n → ι) × ℕ
  have : Countable Idx := inferInstance
  let B : Idx → ℝ := fun p ↦ max 0 (M_shell p.1 p.2.1 (shellSep p.2.2))
  have hB0 : ∀ p : Idx, 0 ≤ B p := fun _ ↦ le_max_left 0 _
  have hev : ∀ p : Idx, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∀ y ∈ offDiagShell4D p.1 (shellSep p.2.2), |K m p.1 p.2.1 y| ≤ B p := by
    intro p
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hM p.1 p.2.1 (shellSep_pos p.2.2))
    exact ⟨m₀, fun m hm y hy ↦ (hm₀ m hm y hy).trans (le_max_right 0 _)⟩
  choose m₀ hm₀ using hev
  let truncK : ∀ (p : Idx) (m : ℕ), SpacetimeN p.1 → ℝ := fun p m ↦
    if m₀ p ≤ m then (offDiagShell4D p.1 (shellSep p.2.2)).indicator (K m p.1 p.2.1) else 0
  have htrunc_meas : ∀ (p : Idx) (m : ℕ), Measurable (truncK p m) := by
    intro p m
    dsimp only [truncK]
    split_ifs
    · exact (hK_meas m p.1 p.2.1).indicator (measurableSet_offDiagShell4D p.1 (shellSep p.2.2))
    · exact measurable_const
  have htrunc_bdd : ∀ (p : Idx) (m : ℕ) (x : SpacetimeN p.1), |truncK p m x| ≤ B p := by
    intro p m x
    dsimp only [truncK]
    split_ifs with hm
    · by_cases hx : x ∈ offDiagShell4D p.1 (shellSep p.2.2)
      · rw [Set.indicator_of_mem hx]
        exact hm₀ p m hm x hx
      · rw [Set.indicator_of_notMem hx, abs_zero]
        exact hB0 p
    · simp [hB0 p]
  let Λ : ∀ (p : Idx) (m : ℕ),
      StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN p.1))) :=
    fun p m ↦ pairCLM (truncK p m) (htrunc_meas p m) (B p) (htrunc_bdd p m)
  let Ball : ∀ p : Idx,
      Set (WeakDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN p.1)))) :=
    fun p ↦ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN p.1)))) (B p)
  have hBc : ∀ p : Idx, IsCompact (Ball p) := fun p ↦
    WeakDual.isCompact_closedBall
      (0 : StrongDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN p.1)))) (B p)
  have : ∀ p : Idx, CompactSpace (Ball p) := fun p ↦ isCompact_iff_compactSpace.mp (hBc p)
  have : ∀ p : Idx, TopologicalSpace.MetrizableSpace (Ball p) := fun p ↦
    WeakDual.metrizable_of_isCompact ℂ _ (Ball p) (hBc p)
  have : ∀ p : Idx, FirstCountableTopology (Ball p) := fun _ ↦
    TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology
  have : FirstCountableTopology (∀ p : Idx, Ball p) := inferInstance
  let seq : ℕ → ∀ p : Idx, Ball p := fun m p ↦
    ⟨StrongDual.toWeakDual (Λ p m), by
      change WeakDual.toStrongDual (StrongDual.toWeakDual (Λ p m)) ∈ Metric.closedBall 0 (B p)
      rw [mem_closedBall_zero_iff]
      exact norm_pairCLM_le _ _ _ _ (hB0 p)⟩
  obtain ⟨lim, ν, hν, hlim⟩ := CompactSpace.tendsto_subseq seq
  have hconv_pt : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      ∃ z : ℂ, Tendsto (fun k : ℕ ↦ ∫ x : SpacetimeN n, F.1 x * ((K (ν k) n αs x : ℝ) : ℂ))
        atTop (𝓝 z) := by
    intro n αs F
    obtain ⟨δ, _, hsep⟩ := F.2
    obtain ⟨q, hq⟩ := exists_shellSep_le hsep.1
    let p : Idx := ⟨n, (αs, q)⟩
    have hF_q : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n (shellSep q) :=
      fun x hx ↦ offDiagShell4D_anti n (shellSep_pos q).le hq (mem_offDiagShell4D_of_sep hsep hx)
    refine ⟨(lim p).1 (F.1.toLp 1 volume), ?_⟩
    have h1 : Tendsto (fun k : ℕ ↦ seq (ν k) p) atTop (𝓝 (lim p)) :=
      ((continuous_apply p).tendsto lim).comp hlim
    have h2 : Tendsto (fun k : ℕ ↦ ((seq (ν k) p : Ball p) :
        WeakDual ℂ (Lp ℂ 1 (volume : Measure (SpacetimeN n))))) atTop (𝓝 (lim p).1) :=
      (continuous_subtype_val.tendsto (lim p)).comp h1
    have h3 := ((WeakDual.eval_continuous (F.1.toLp 1 volume)).tendsto (lim p).1).comp h2
    refine h3.congr' ?_
    filter_upwards [hν.tendsto_atTop.eventually (eventually_ge_atTop (m₀ p))] with k hk
    change Λ p (ν k) (F.1.toLp 1 volume) = ∫ x : SpacetimeN n, F.1 x * ((K (ν k) n αs x : ℝ) : ℂ)
    rw [pairCLM_apply]
    refine integral_congr_ae ?_
    filter_upwards [F.1.coeFn_toLp 1 volume] with x hx
    rw [hx]
    dsimp only [truncK, p]
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hk).elim]
    by_cases hFx : F.1 x = 0
    · rw [hFx, zero_mul, zero_mul]
    · rw [Set.indicator_of_mem (hF_q x hFx)]
  choose Sfun hSfun using hconv_pt
  have hint_ev : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      ∀ᶠ k : ℕ in atTop,
        Integrable (fun x : SpacetimeN n ↦ F.1 x * ((K (ν k) n αs x : ℝ) : ℂ)) volume := by
    intro n αs F
    obtain ⟨δ, _, hsep⟩ := F.2
    have hsupp : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ :=
      fun x hx ↦ mem_offDiagShell4D_of_sep hsep hx
    filter_upwards [hν.tendsto_atTop.eventually (hM n αs hsep.1)] with k hk
    let Ck : ℝ := max 0 (M_shell n αs δ)
    have hKm : AEStronglyMeasurable
        (fun x : SpacetimeN n ↦
          (((offDiagShell4D n δ).indicator (K (ν k) n αs) x : ℝ) : ℂ)) volume :=
      (Complex.measurable_ofReal.comp
        ((hK_meas (ν k) n αs).indicator (measurableSet_offDiagShell4D n δ))).aestronglyMeasurable
    have hbdd : Integrable (fun x : SpacetimeN n ↦
        (((offDiagShell4D n δ).indicator (K (ν k) n αs) x : ℝ) : ℂ) * F.1 x) volume :=
      (F.1.integrable (μ := volume)).bdd_mul (c := Ck) hKm (Filter.Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_indicator_offDiagShell4D_le δ (K (ν k) n αs) (le_max_left 0 _)
          (fun y hy ↦ (hk y hy).trans (le_max_right 0 _)) x)
    refine hbdd.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hFx : F.1 x = 0
    · simp [hFx]
    · rw [Set.indicator_of_mem (hsupp x hFx), mul_comm]
  let S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ := fun n αs ↦
    { toFun := Sfun n αs
      map_add' := fun F₁ F₂ ↦ by
        refine tendsto_nhds_unique (hSfun n αs (F₁ + F₂))
          (((hSfun n αs F₁).add (hSfun n αs F₂)).congr' ?_)
        filter_upwards [hint_ev n αs F₁, hint_ev n αs F₂] with k hi₁ hi₂
        rw [← integral_add hi₁ hi₂]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hadd : (F₁ + F₂).1 x = F₁.1 x + F₂.1 x := rfl
        rw [hadd, add_mul]
      map_smul' := fun c F ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        refine tendsto_nhds_unique (hSfun n αs (c • F))
          (((hSfun n αs F).const_mul c).congr fun k ↦ ?_)
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hsmul : (c • F).1 x = c * F.1 x := rfl
        rw [hsmul, mul_assoc] }
  refine ⟨ν, hν, S_mix, hSfun, fun n αs {δ} hδ F hF_supp ↦ ?_⟩
  have hnorm_tendsto : Tendsto
      (fun k : ℕ ↦ ‖∫ x : SpacetimeN n, F.1 x * ((K (ν k) n αs x : ℝ) : ℂ)‖)
      atTop (𝓝 ‖S_mix n αs F‖) :=
    (continuous_norm.tendsto (S_mix n αs F)).comp (hSfun n αs F)
  refine le_of_tendsto hnorm_tendsto ?_
  filter_upwards [hν.tendsto_atTop.eventually (hM n αs hδ)] with k hk
  exact norm_integral_le_of_shell_bound δ (K (ν k) n αs) (hK_meas (ν k) n αs) (le_max_left 0 _)
    (fun x hx ↦ (hk x hx).trans (le_max_right 0 _)) F.1 hF_supp

/-- **Countable Multi-Channel Off-Diagonal Continuum Subsequence Extraction
    (`exists_subseq_mixed_offDiag_limit`):**
    Given ANY countable channel index `ι : Type` (`[Countable ι]`), lattice schedule `(N_lat : ℕ
    → ℕ)`
    (`[∀ m, NeZero (N_lat m)]`), spacings and bare couplings `(a_lat β_lat : ℕ → ℝ)` with `0 <
    a_lat m`,
    `a_lat m → 0`, and `(N_lat m : ℝ) * a_lat m → ∞`, continuous action density `s : G → ℝ`, and
    continuous shift-covariant lattice observables `φ_m` whose mixed correlators
    `latticeMixedSiteCorr`
    are eventually bounded by `M_shell n αs δ` on `offDiagShell4D n δ ∩ ballN n ((N_lat m : ℝ) *
    a_lat m / 4)`,
    there exist ONE strictly increasing `ν : ℕ → ℕ` and continuum linear functionals
    `S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ` satisfying:
    1. Simultaneous convergence `latticeMixedSchwinger ... (ν k) ... F.1 → S_mix n αs F` for all
    `n`, `αs`, `F`;
    2. Full `ℝ⁴` translation invariance `S_mix n αs (offDiagShiftN n a F) = S_mix n αs F`;
    3. Reality `(S_mix n αs F).im = 0` on real-valued test functions `F`;
    4. Vacuum zero-point normalization `S_mix 0 αs F = F.1 0`;
    5. Sharp `L¹` shell bound `‖S_mix n αs F‖ ≤ max 0 (M_shell n αs δ) * ∫ ‖F.1‖` with zero δ-loss;
    6. Genuine Bochner integrability of every finite-rung Wilson–Haar mixed site product along
    `ν`. -/
theorem exists_subseq_mixed_offDiag_limit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {ι : Type} [Countable ι]
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ)
    (ha_pos : ∀ m : ℕ, 0 < a_lat m)
    (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (hIR : Tendsto (fun m : ℕ ↦ (N_lat m : ℝ) * a_lat m) atTop atTop)
    {s : G → ℝ} (hs : Continuous s)
    (φ_m : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (hcont : ∀ (α : ι) (m : ℕ) (x : Site4D (cube4 (N_lat m))), Continuous (φ_m α m x))
    (hcov : ∀ (α : ι) (m : ℕ) (x v : Site4D (cube4 (N_lat m)))
      (U : Link4D (cube4 (N_lat m)) → G),
      φ_m α m (x + v) (shiftConfig v U) = φ_m α m x U)
    (M_shell : ∀ n : ℕ, (Fin n → ι) → ℝ → ℝ)
    (hM_shell : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ,
        y ∈ ballN n ((N_lat m : ℝ) * a_lat m / 4) →
        |latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
          (fun i ↦ φ_m (αs i) m) y| ≤ M_shell n αs δ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧
      ∃ S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ,
        (∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
          Tendsto (fun k : ℕ ↦ latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
            (a_lat (ν k)) n (fun i ↦ φ_m (αs i) (ν k)) F.1) atTop (𝓝 (S_mix n αs F))) ∧
        (∀ (n : ℕ) (αs : Fin n → ι) (a : Spacetime4) (F : OffDiagSchwartzSubmodule n),
          S_mix n αs (offDiagShiftN n a F) = S_mix n αs F) ∧
        (∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
          (∀ x : SpacetimeN n, (F.1 x).im = 0) → (S_mix n αs F).im = 0) ∧
        (∀ (αs : Fin 0 → ι) (F : OffDiagSchwartzSubmodule 0),
          S_mix 0 αs F = F.1 0) ∧
        (∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ → ∀ F : OffDiagSchwartzSubmodule n,
          (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
          ‖S_mix n αs F‖ ≤ max 0 (M_shell n αs δ) * ∫ x : SpacetimeN n, ‖F.1 x‖) ∧
        (∀ (k n : ℕ) (αs : Fin n → ι) (σ : Fin n → Site4D (cube4 (N_lat (ν k)))),
          Integrable (fun U : Link4D (cube4 (N_lat (ν k))) → G ↦
            wilsonBoltzmann4D s (β_lat (ν k)) U * ∏ i : Fin n, φ_m (αs i) (ν k) (σ i) U)
            (linkHaar4D G (cube4 (N_lat (ν k))))) := by
  let ρ_lat : ℕ → ℝ := fun m ↦ (N_lat m : ℝ) * a_lat m / 4
  have hρ : Tendsto ρ_lat atTop atTop :=
    hIR.atTop_div_const (by norm_num : (0 : ℝ) < 4)
  let B_max : ∀ n : ℕ, (Fin n → ι) → ℝ → ℝ := fun n αs δ ↦ max 0 (M_shell n αs δ)
  let K : ∀ (m n : ℕ), (Fin n → ι) → SpacetimeN n → ℝ := fun m n αs ↦
    (ballN n (ρ_lat m)).indicator
      (latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n (fun i ↦ φ_m (αs i) m))
  have hK_meas : ∀ (m n : ℕ) (αs : Fin n → ι), Measurable (K m n αs) := fun m n αs ↦
    (measurable_latticeMixedSiteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) n
      (fun i ↦ φ_m (αs i) m)).indicator (measurableSet_ballN n (ρ_lat m))
  have hKM : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ →
      ∀ᶠ m : ℕ in atTop, ∀ y ∈ offDiagShell4D n δ, |K m n αs y| ≤ B_max n αs δ := by
    intro n αs δ hδ
    filter_upwards [hM_shell n αs hδ] with m hm y hy
    dsimp only [K, B_max]
    by_cases hb : y ∈ ballN n (ρ_lat m)
    · rw [Set.indicator_of_mem hb]
      exact (hm y hy hb).trans (le_max_right 0 _)
    · rw [Set.indicator_of_notMem hb, abs_zero]
      exact le_max_left 0 _
  obtain ⟨ν, hν, S_mix, hconv_int, hL1_raw⟩ :=
    exists_subseq_mixed_kernel_pairing K hK_meas B_max hKM
  have hball_ev : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      ∀ᶠ k : ℕ in atTop, ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ ballN n (ρ_lat (ν k)) := by
    intro n F
    obtain ⟨_, R, hsep⟩ := F.2
    have hR : 0 < R := hsep.2.1
    filter_upwards [(hρ.comp hν.tendsto_atTop).eventually_ge_atTop R] with k hk x hx i
    exact ((hsep.2.2 x hx).1 i).trans (pow_le_pow_left₀ hR.le hk 2)
  have hconv : ∀ (n : ℕ) (αs : Fin n → ι) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) n (fun i ↦ φ_m (αs i) (ν k)) F.1) atTop (𝓝 (S_mix n αs F)) := by
    intro n αs F
    refine (hconv_int n αs F).congr' ?_
    filter_upwards [hball_ev n F] with k hk
    rw [latticeMixedSchwinger_apply_siteCorr]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : F.1 x = 0
    · change F.1 x * _ = F.1 x * _
      rw [hx, zero_mul, zero_mul]
    · change F.1 x * (((ballN n (ρ_lat (ν k))).indicator _ x : ℝ) : ℂ) = F.1 x * _
      rw [Set.indicator_of_mem (hk x hx)]
  have hL1 : ∀ (n : ℕ) (αs : Fin n → ι) {δ : ℝ}, 0 < δ → ∀ F : OffDiagSchwartzSubmodule n,
      (∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ) →
      ‖S_mix n αs F‖ ≤ max 0 (M_shell n αs δ) * ∫ x : SpacetimeN n, ‖F.1 x‖ := by
    intro n αs δ hδ F hsupp
    have hb := hL1_raw n αs hδ F hsupp
    dsimp only [B_max] at hb
    rwa [max_eq_right (le_max_left 0 (M_shell n αs δ))] at hb
  refine ⟨ν, hν, S_mix, hconv, ?_, ?_, ?_, hL1, ?_⟩
  · -- Translation invariance along `offDiagShiftN n a F`
    intro n αs c F
    obtain ⟨δ, R, hsep⟩ := F.2
    have hδ : 0 < δ := hsep.1
    have hF_shell : ∀ x : SpacetimeN n, F.1 x ≠ 0 → x ∈ offDiagShell4D n δ :=
      fun x hx ↦ mem_offDiagShell4D_of_sep hsep hx
    have hex : ∀ k : ℕ, ∃ c' : Spacetime4, (∀ μ : Fin 4, |c μ - c' μ| ≤ a_lat (ν k)) ∧
        ∀ H : SchwartzMap (SpacetimeN n) ℂ,
          latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) n
            (fun i ↦ φ_m (αs i) (ν k)) (schwartzShiftN n c' H) =
          latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) n
            (fun i ↦ φ_m (αs i) (ν k)) H :=
      fun k ↦ exists_near_shift_invariant_mixed s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (ha_pos (ν k)) n (fun i ↦ φ_m (αs i) (ν k)) (fun i ↦ hcov (αs i) (ν k)) c
    choose c' hc' hinv using hex
    have hH_shell : ∀ (k : ℕ) (x : SpacetimeN n),
        (schwartzShiftN n c F.1 - schwartzShiftN n (c' k) F.1) x ≠ 0 →
        x ∈ offDiagShell4D n δ := by
      intro k x hx
      change F.1 (x - fun _ : Fin n ↦ c) - F.1 (x - fun _ : Fin n ↦ c' k) ≠ 0 at hx
      by_cases h1 : F.1 (x - fun _ : Fin n ↦ c) = 0
      · rw [h1, zero_sub, neg_ne_zero] at hx
        exact (offDiagShell4D_sub_const n δ (c' k) x).mp (hF_shell _ hx)
      · exact (offDiagShell4D_sub_const n δ c x).mp (hF_shell _ h1)
    have hspacing : Tendsto (fun k : ℕ ↦ a_lat (ν k)) atTop (𝓝 0) :=
      ha_zero.comp hν.tendsto_atTop
    have hBst : 0 ≤ 2 * R ^ 2 + 4 * euclidNormSq4 c + 16 := by
      have := euclidNormSq4_nonneg' c
      positivity
    have hH_ball : ∀ (k : ℕ), a_lat (ν k) ≤ 1 →
        Real.sqrt (2 * R ^ 2 + 4 * euclidNormSq4 c + 16) ≤ ρ_lat (ν k) →
        ∀ x : SpacetimeN n, (schwartzShiftN n c F.1 - schwartzShiftN n (c' k) F.1) x ≠ 0 →
          x ∈ ballN n (ρ_lat (ν k)) := by
      intro k hak hρk x hx i
      change F.1 (x - fun _ : Fin n ↦ c) - F.1 (x - fun _ : Fin n ↦ c' k) ≠ 0 at hx
      have hρ2 : 2 * R ^ 2 + 4 * euclidNormSq4 c + 16 ≤ ρ_lat (ν k) ^ 2 := by
        have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hρk 2
        rwa [Real.sq_sqrt hBst] at h3
      have hc4 : euclidNormSq4 (c' k - c) ≤ 4 :=
        euclidNormSq4_sub_le_four c (c' k) (hc' k) hak
      have hck : euclidNormSq4 (c' k) ≤ 2 * 4 + 2 * euclidNormSq4 c :=
        (euclidNormSq4_le_two (c' k) c).trans (by linarith)
      have hc0 := euclidNormSq4_nonneg' c
      by_cases h1 : F.1 (x - fun _ : Fin n ↦ c) = 0
      · rw [h1, zero_sub, neg_ne_zero] at hx
        have h4 : euclidNormSq4 (x i - c' k) ≤ R ^ 2 := (hsep.2.2 _ hx).1 i
        have h5 := euclidNormSq4_le_two (x i) (c' k)
        linarith
      · have h4 : euclidNormSq4 (x i - c) ≤ R ^ 2 := (hsep.2.2 _ h1).1 i
        have h5 := euclidNormSq4_le_two (x i) c
        linarith
    have hdiff_ev : ∀ᶠ k : ℕ in atTop,
        ‖latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) n
            (fun i ↦ φ_m (αs i) (ν k)) (offDiagShiftN n c F).1 -
          latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) n
            (fun i ↦ φ_m (αs i) (ν k)) F.1‖ ≤
        B_max n αs δ * ∫ x : SpacetimeN n, ‖F.1 (x - fun _ : Fin n ↦ c - c' k) - F.1 x‖ := by
      filter_upwards [hν.tendsto_atTop.eventually (hM_shell n αs hδ),
        hspacing.eventually_le_const zero_lt_one,
        (hρ.comp hν.tendsto_atTop).eventually_ge_atTop
          (Real.sqrt (2 * R ^ 2 + 4 * euclidNormSq4 c + 16))] with k hk hak hρk
      change ‖latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) n
          (fun i ↦ φ_m (αs i) (ν k)) (schwartzShiftN n c F.1) - _‖ ≤ _
      have e1 : latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) n
            (fun i ↦ φ_m (αs i) (ν k)) (schwartzShiftN n c F.1) -
          latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) n
            (fun i ↦ φ_m (αs i) (ν k)) F.1 =
          latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k))) (a_lat (ν k)) n
            (fun i ↦ φ_m (αs i) (ν k)) (schwartzShiftN n c F.1 - schwartzShiftN n (c' k) F.1) := by
        rw [map_sub, hinv k F.1]
      rw [e1]
      refine (norm_latticeMixedSchwinger_le_of_ball_shell_bound s (β_lat (ν k))
        (cube4 (N_lat (ν k))) (a_lat (ν k)) n (fun i ↦ φ_m (αs i) (ν k))
        (le_max_left 0 _) (fun y hy hb ↦ (hk y hy hb).trans (le_max_right 0 _)) _
        (hH_shell k) (hH_ball k hak hρk)).trans (le_of_eq ?_)
      congr 1
      have h := integral_sub_right_eq_self (μ := (volume : Measure (SpacetimeN n)))
        (fun y : SpacetimeN n ↦ ‖F.1 (y - fun _ : Fin n ↦ c - c' k) - F.1 y‖)
        (fun _ : Fin n ↦ c' k)
      refine Eq.trans ?_ h
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      change ‖F.1 (x - fun _ : Fin n ↦ c) - F.1 (x - fun _ : Fin n ↦ c' k)‖ =
        ‖F.1 (x - (fun _ : Fin n ↦ c' k) - fun _ : Fin n ↦ c - c' k) -
          F.1 (x - fun _ : Fin n ↦ c' k)‖
      have e2 : x - (fun _ : Fin n ↦ c' k) - (fun _ : Fin n ↦ c - c' k) =
          x - fun _ : Fin n ↦ c := by
        funext i μ
        simp only [Pi.sub_apply]
        ring
      rw [e2]
    have hvec : Tendsto (fun k : ℕ ↦ (fun _ : Fin n ↦ c - c' k : SpacetimeN n)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro μ
      change Tendsto (fun k : ℕ ↦ c μ - c' k μ) atTop (𝓝 0)
      refine squeeze_zero_norm (fun k ↦ ?_) hspacing
      rw [Real.norm_eq_abs]
      exact hc' k μ
    have hL1_zero : Tendsto (fun k : ℕ ↦
        B_max n αs δ * ∫ x : SpacetimeN n, ‖F.1 (x - fun _ : Fin n ↦ c - c' k) - F.1 x‖)
        atTop (𝓝 0) := by
      have h := ((Aperanton.RungSchwingerLimit.tendsto_integral_norm_comp_sub_sub n F.1).comp
        hvec).const_mul (B_max n αs δ)
      rw [mul_zero] at h
      exact h
    have hlim0 := squeeze_zero_norm' hdiff_ev hL1_zero
    have hlim1 := (hconv n αs (offDiagShiftN n c F)).sub (hconv n αs F)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)
  · -- Reality on real-valued test functions
    intro n αs F hF_real
    have him_tendsto : Tendsto
        (fun k : ℕ ↦ (latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) n (fun i ↦ φ_m (αs i) (ν k)) F.1).im)
        atTop (𝓝 (S_mix n αs F).im) :=
      (Complex.continuous_im.tendsto (S_mix n αs F)).comp (hconv n αs F)
    have him_zero : ∀ k : ℕ,
        (latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) n (fun i ↦ φ_m (αs i) (ν k)) F.1).im = 0 :=
      fun k ↦ latticeMixedSchwinger_im_eq_zero s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) n (fun i ↦ φ_m (αs i) (ν k)) F.1 hF_real
    exact tendsto_nhds_unique him_tendsto (tendsto_const_nhds.congr fun k ↦ (him_zero k).symm)
  · -- Zero-point normalization `S_mix 0 αs F = F.1 0`
    intro αs F
    have h0_eq : ∀ k : ℕ,
        latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
          (a_lat (ν k)) 0 (fun i ↦ φ_m (αs i) (ν k)) F.1 = F.1 0 :=
      fun k ↦ latticeMixedSchwinger_zero_apply hs (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (fun i ↦ φ_m (αs i) (ν k)) F.1
    exact tendsto_nhds_unique (hconv 0 αs F) (tendsto_const_nhds.congr fun k ↦ (h0_eq k).symm)
  · -- Genuine compact-group Bochner integrability at every rung along `ν`
    intro k n αs σ
    exact integrable_continuous_linkHaar4D G
      ((continuous_wilsonBoltzmann4D G hs (β_lat (ν k))).mul
        (continuous_finsetProd _ fun i _ ↦ hcont (αs i) (ν k) (σ i)))

/-- Single-channel consistency along `ν`: whenever the constant channel tuple `(fun _ ↦ α₀)`
    converges along `ν` to both `S_mix n (fun _ ↦ α₀)` and a single-channel functional `S₀ n`,
    `S_mix n (fun _ ↦ α₀) = S₀ n` identically. -/
theorem mixed_offDiag_scalar_consistency
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {ι : Type}
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (a_lat β_lat : ℕ → ℝ) (s : G → ℝ)
    (φ_m : ι → ∀ m : ℕ, Site4D (cube4 (N_lat m)) → (Link4D (cube4 (N_lat m)) → G) → ℝ)
    (α₀ : ι) (ν : ℕ → ℕ)
    (S_mix : ∀ n : ℕ, (Fin n → ι) → OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (S₀ : ∀ n : ℕ, OffDiagSchwartzSubmodule n →ₗ[ℂ] ℂ)
    (hconv_mix : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeMixedSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) n (fun _ ↦ φ_m α₀ (ν k)) F.1) atTop (𝓝 (S_mix n (fun _ ↦ α₀) F)))
    (hconv_single : ∀ (n : ℕ) (F : OffDiagSchwartzSubmodule n),
      Tendsto (fun k : ℕ ↦ latticeSchwinger s (β_lat (ν k)) (cube4 (N_lat (ν k)))
        (a_lat (ν k)) (φ_m α₀ (ν k)) n F.1) atTop (𝓝 (S₀ n F)))
    (n : ℕ) :
    S_mix n (fun _ ↦ α₀) = S₀ n := by
  ext F
  refine tendsto_nhds_unique (hconv_mix n F) ((hconv_single n F).congr fun k ↦ ?_)
  exact (latticeMixedSchwinger_const_eq s (β_lat (ν k)) (cube4 (N_lat (ν k)))
    (a_lat (ν k)) (φ_m α₀ (ν k)) n ▸ rfl)

end MixedLatticeAndCompactness

/-!
## Section 2. Smooth Plateau Cutoff Approximation and Two-Sided `[1/2, 1]` Schwartz-Ball
Normalization

To rescale a continuous linear quantum state map `Ψ : SchwartzMap Spacetime4 ℂ →L[ℂ] H` so that its
vacuum-subtracted norm is bounded above by `1` across the unit `(Q, Q)`-seminorm ball while reaching
at least `1 / 2` on a compactly supported test function inside that same unit ball, we establish:
1. Contraction of orthogonal vacuum subtraction `v ↦ v - ⟪Ω, v⟫_ℂ • Ω` for any unit vector `‖Ω‖ =
1`;
2. Smooth four-dimensional plateau approximation `cutoffSchwartz4D f k → f` in every `(Q, Q)`
   Schwartz seminorm via iterated Fréchet Leibniz bounds and `(p + 1)` rapid decay;
3. The two-sided `[1/2, 1]` rescaling theorem `schwartz_ball_rescaling_pin`.
-/

section SchwartzBallRescaling

/-- For any unit vector `Ω` (`‖Ω‖ = 1`) in a complex inner-product space `H`, subtracting the
    `Ω`-component `⟪Ω, v⟫_ℂ • Ω` never increases the norm: `‖v - ⟪Ω, v⟫_ℂ • Ω‖ ≤ ‖v‖`. -/
theorem norm_sub_vacuum_proj_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω v : H) (hΩ : ‖Ω‖ = 1) :
    ‖v - ⟪Ω, v⟫_ℂ • Ω‖ ≤ ‖v‖ := by
  let c : ℂ := ⟪Ω, v⟫_ℂ
  have hΩ_inner : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have horth : ⟪v - c • Ω, c • Ω⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right, hΩ_inner, mul_one]
    have hconj : ⟪v, Ω⟫_ℂ = starRingEnd ℂ c := (inner_conj_symm v Ω).symm
    rw [hconj]
    ring
  have hpyth : ‖v‖ ^ 2 = ‖v - c • Ω‖ ^ 2 + ‖c • Ω‖ ^ 2 := by
    have hsplit : v = (v - c • Ω) + c • Ω := (sub_add_cancel v (c • Ω)).symm
    conv_lhs => rw [hsplit]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (v - c • Ω) (c • Ω) horth
    linarith
  have hsq : ‖v - c • Ω‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖c • Ω‖]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- Smooth one-dimensional symmetric plateau `φ(2 - t) * φ(2 + t)`, equal to `1` on `[-1, 1]`
    and vanishing outside `(-2, 2)`. -/
def axisPlateau1D (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t) * Real.smoothTransition (2 + t)

/-- Smooth four-dimensional box plateau `∏_{μ : Fin 4} axisPlateau1D (x μ)` valued in `ℂ`. -/
def boxPlateauRaw4D (x : Spacetime4) : ℂ :=
  ((∏ μ : Fin 4, axisPlateau1D (x μ) : ℝ) : ℂ)

private lemma boxPlateauRaw4D_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) boxPlateauRaw4D := by
  have hp : ∀ μ : Fin 4, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Spacetime4 ↦ axisPlateau1D (x μ)) :=
    fun μ ↦ by
    have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Spacetime4 ↦ x μ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) μ).contDiff
    exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub hc)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add hc))
  have hprod : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Spacetime4 ↦ ∏ μ : Fin 4, axisPlateau1D (x μ)) := by
    have heq : (fun x : Spacetime4 ↦ ∏ μ : Fin 4, axisPlateau1D (x μ)) =
        fun x ↦ ((axisPlateau1D (x 0) * axisPlateau1D (x 1)) *
          axisPlateau1D (x 2)) * axisPlateau1D (x 3) := by
      funext x
      rw [Fin.prod_univ_four]
    rw [heq]
    exact (((hp 0).mul (hp 1)).mul (hp 2)).mul (hp 3)
  exact Complex.ofRealCLM.contDiff.comp hprod

private lemma boxPlateauRaw4D_supp {x : Spacetime4} (hx : boxPlateauRaw4D x ≠ 0) :
    ‖x‖ ≤ 2 := by
  have hprod_ne : (∏ μ : Fin 4, axisPlateau1D (x μ)) ≠ 0 :=
    fun h0 ↦ hx (by simp [boxPlateauRaw4D, h0])
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro μ
  rw [Real.norm_eq_abs]
  have hμ := (Finset.prod_ne_zero_iff.mp hprod_ne) μ (Finset.mem_univ μ)
  have h1 : Real.smoothTransition (2 - x μ) ≠ 0 := left_ne_zero_of_mul hμ
  have h2 : Real.smoothTransition (2 + x μ) ≠ 0 := right_ne_zero_of_mul hμ
  have hp1 : 0 < 2 - x μ := by
    by_contra hle
    exact h1 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  have hp2 : 0 < 2 + x μ := by
    by_contra hle
    exact h2 (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma boxPlateauRaw4D_hasCompactSupport : HasCompactSupport boxPlateauRaw4D := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Spacetime4) 2) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact boxPlateauRaw4D_supp (Function.mem_support.mp hx)

private lemma boxPlateauRaw4D_eq_one {x : Spacetime4} (hx : ‖x‖ ≤ 1) :
    boxPlateauRaw4D x = 1 := by
  unfold boxPlateauRaw4D axisPlateau1D
  have hprod :
      (∏ μ : Fin 4, Real.smoothTransition (2 - x μ) * Real.smoothTransition (2 + x μ)) = 1 := by
    refine Finset.prod_eq_one fun μ _ ↦ ?_
    have hμ : |x μ| ≤ 1 := by
      have h := (norm_le_pi_norm x μ).trans hx
      rwa [Real.norm_eq_abs] at h
    have habs := abs_le.mp hμ
    rw [Real.smoothTransition.one_of_one_le (by linarith [habs.2]),
      Real.smoothTransition.one_of_one_le (by linarith [habs.1]), mul_one]
  rw [hprod, Complex.ofReal_one]

/-- Smooth compactly supported unit plateau `boxPlateauSchwartz4D ∈ 𝓢(Spacetime4, ℂ)`. -/
def boxPlateauSchwartz4D : SchwartzMap Spacetime4 ℂ :=
  boxPlateauRaw4D_hasCompactSupport.toSchwartzMap boxPlateauRaw4D_contDiff

@[simp]
lemma boxPlateauSchwartz4D_apply (x : Spacetime4) :
    boxPlateauSchwartz4D x = boxPlateauRaw4D x :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

/-- Rescaled smooth cutoff `(k + 1)⁻¹` applied to `f : SchwartzMap Spacetime4 ℂ`. -/
def cutoffRaw4D (f : SchwartzMap Spacetime4 ℂ) (k : ℕ) (x : Spacetime4) : ℂ :=
  boxPlateauSchwartz4D (((k : ℝ) + 1)⁻¹ • x) * f x

private lemma cutoffRaw4D_contDiff (f : SchwartzMap Spacetime4 ℂ) (k : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoffRaw4D f k) :=
  (boxPlateauSchwartz4D.smooth'.comp (contDiff_id.const_smul ((k : ℝ) + 1)⁻¹)).mul f.smooth'

private lemma cutoffRaw4D_norm_le {f : SchwartzMap Spacetime4 ℂ} {k : ℕ} {x : Spacetime4}
    (hx : cutoffRaw4D f k x ≠ 0) :
    ‖x‖ ≤ 2 * ((k : ℝ) + 1) := by
  have hRk_pos : 0 < (k : ℝ) + 1 := by positivity
  have hb_ne : boxPlateauRaw4D (((k : ℝ) + 1)⁻¹ • x) ≠ 0 := by
    intro h0
    apply hx
    simp [cutoffRaw4D, h0]
  have hb := boxPlateauRaw4D_supp hb_ne
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRk_pos)] at hb
  have hmul := mul_le_mul_of_nonneg_left hb hRk_pos.le
  have hc : ((k : ℝ) + 1) * (((k : ℝ) + 1)⁻¹ * ‖x‖) = ‖x‖ :=
    mul_inv_cancel_left₀ hRk_pos.ne' ‖x‖
  linarith

private lemma cutoffRaw4D_hasCompactSupport (f : SchwartzMap Spacetime4 ℂ) (k : ℕ) :
    HasCompactSupport (cutoffRaw4D f k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Spacetime4) (2 * ((k : ℝ) + 1))) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact cutoffRaw4D_norm_le (Function.mem_support.mp hx)

/-- Smooth compactly supported cutoff `cutoffSchwartz4D f k ∈ 𝓢(Spacetime4, ℂ)` equal to `f`
    on `‖x‖ ≤ k + 1` and vanishing outside Euclidean ball radius `4 * (k + 1)`. -/
def cutoffSchwartz4D (f : SchwartzMap Spacetime4 ℂ) (k : ℕ) : SchwartzMap Spacetime4 ℂ :=
  (cutoffRaw4D_hasCompactSupport f k).toSchwartzMap (cutoffRaw4D_contDiff f k)

@[simp]
lemma cutoffSchwartz4D_apply (f : SchwartzMap Spacetime4 ℂ) (k : ℕ) (x : Spacetime4) :
    cutoffSchwartz4D f k x = cutoffRaw4D f k x :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

/-- Every non-zero point of `cutoffSchwartz4D f k` lies inside the Euclidean ball
    `euclidNormSq4 v ≤ (4 * ((k : ℝ) + 1)) ^ 2`. -/
theorem cutoffSchwartz4D_euclidNormSq4_le (f : SchwartzMap Spacetime4 ℂ) (k : ℕ)
    (v : Spacetime4) (hv : cutoffSchwartz4D f k v ≠ 0) :
    euclidNormSq4 v ≤ (4 * ((k : ℝ) + 1)) ^ 2 := by
  have hnorm := cutoffRaw4D_norm_le (by rwa [cutoffSchwartz4D_apply] at hv)
  have hRk_nn : 0 ≤ 2 * ((k : ℝ) + 1) := by positivity
  have hcoord : ∀ μ : Fin 4, (v μ) ^ 2 ≤ (2 * ((k : ℝ) + 1)) ^ 2 := fun μ ↦ by
    have h1 : |v μ| ≤ 2 * ((k : ℝ) + 1) := by
      have h := (norm_le_pi_norm v μ).trans hnorm
      rwa [Real.norm_eq_abs] at h
    have h2 := pow_le_pow_left₀ (abs_nonneg (v μ)) h1 2
    rwa [sq_abs] at h2
  rw [euclidNormSq4_eq]
  nlinarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]

private lemma norm_iteratedFDeriv_scale_inv_le {k : ℕ} (i : ℕ) (x : Spacetime4) :
    let L_k : Spacetime4 →L[ℝ] Spacetime4 := ((k : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ Spacetime4
    ‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D ∘ L_k) x‖ ≤
      SchwartzMap.seminorm ℂ 0 i boxPlateauSchwartz4D := by
  intro L_k
  have hRk1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hRk_pos : 0 < (k : ℝ) + 1 := lt_of_lt_of_le one_pos hRk1
  have hLk_le1 : ‖L_k‖ ≤ 1 := by
    dsimp [L_k]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRk_pos)]
    have hid : ‖ContinuousLinearMap.id ℝ Spacetime4‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hRk1
    nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ Spacetime4)]
  have hcomp := L_k.iteratedFDeriv_comp_right boxPlateauSchwartz4D.smooth'
    (x := x) (i := i) (WithTop.coe_le_coe.mpr le_top)
  change ‖iteratedFDeriv ℝ i (boxPlateauSchwartz4D.toFun ∘ ⇑L_k) x‖ ≤ _
  rw [hcomp]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D) (L_k x)) (fun _ : Fin i ↦ L_k)
  have hprod : (∏ _j : Fin i, ‖L_k‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L_k) hLk_le1
  have hsem := SchwartzMap.le_seminorm ℂ 0 i boxPlateauSchwartz4D (L_k x)
  rw [pow_zero, one_mul] at hsem
  calc ‖(iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D) (L_k x)).compContinuousLinearMap fun _ ↦ L_k‖
      ≤ ‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D) (L_k x)‖ * ∏ _j : Fin i, ‖L_k‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D) (L_k x)‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D) (L_k x)‖ := mul_one _
    _ ≤ SchwartzMap.seminorm ℂ 0 i boxPlateauSchwartz4D := hsem

/-- **Quantitative Smooth Cutoff Approximation in `(Q, Q)` Schwartz Seminorms
    (`tendsto_cutoffSchwartz4D_sup_seminorm`):**
    For every `Q : ℕ` and every `f : SchwartzMap Spacetime4 ℂ`, the compactly supported sequence
    `cutoffSchwartz4D f k` converges to `f` in `(Finset.Iic (Q, Q)).sup (SchwartzMap.seminorm ℂ
    m.1 m.2)`
    as `k → ∞`. -/
theorem tendsto_cutoffSchwartz4D_sup_seminorm (Q : ℕ) (f : SchwartzMap Spacetime4 ℂ) :
    Tendsto
      (fun k : ℕ ↦
        (Finset.Iic (Q, Q)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2)
          (cutoffSchwartz4D f k - f))
      atTop (𝓝 0) := by
  let qB : ℝ := (Finset.Iic ((0, Q) : ℕ × ℕ)).sup
    (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) boxPlateauSchwartz4D
  let qF : ℝ := (Finset.Iic ((Q + 1, Q) : ℕ × ℕ)).sup
    (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f
  have hqB_nn : 0 ≤ qB := apply_nonneg _ _
  have hqF_nn : 0 ≤ qF := apply_nonneg _ _
  let C_tot : ℝ := ((2 : ℝ) ^ Q * qB + 1) * qF
  have hC_nn : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  have hsup_le : ∀ (s : Finset (ℕ × ℕ)) (H : SchwartzMap Spacetime4 ℂ) {B : ℝ},
      0 ≤ B →
      (∀ pm ∈ s, SchwartzMap.seminorm ℂ pm.1 pm.2 H ≤ B) →
      s.sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) H ≤ B := by
    intro s H B hB
    induction s using Finset.cons_induction with
    | empty =>
        intro _
        simp [Seminorm.bot_eq_zero, hB]
    | cons a t _ ih =>
        intro hs
        rw [Finset.sup_cons, Seminorm.sup_apply]
        exact max_le (hs a (Finset.mem_cons_self a t))
          (ih fun b hb ↦ hs b (Finset.mem_cons_of_mem hb))
  have hdecay_k : ∀ k : ℕ,
      (Finset.Iic (Q, Q)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2)
        (cutoffSchwartz4D f k - f) ≤ C_tot * ((k : ℝ) + 1)⁻¹ := by
    intro k
    let R_k : ℝ := (k : ℝ) + 1
    have hRk_pos : 0 < R_k := by dsimp [R_k]; positivity
    refine hsup_le (Finset.Iic (Q, Q)) (cutoffSchwartz4D f k - f) (by positivity) fun pm hpm ↦ ?_
    obtain ⟨hp_le, hm_le⟩ := Prod.mk_le_mk.mp (Finset.mem_Iic.mp hpm)
    refine SchwartzMap.seminorm_le_bound ℂ pm.1 pm.2 (cutoffSchwartz4D f k - f)
      (by positivity) fun x ↦ ?_
    by_cases hx_in : ‖x‖ < R_k
    · -- Inside `‖y‖ < R_k`, `cutoffSchwartz4D f k - f` vanishes on an open neighborhood of `x`
      have hev : ⇑(cutoffSchwartz4D f k - f) =ᶠ[𝓝 x] (fun _ : Spacetime4 ↦ (0 : ℂ)) := by
        have hopen : IsOpen {y : Spacetime4 | ‖y‖ < R_k} :=
          isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds hx_in] with y hy
        change cutoffSchwartz4D f k y - f y = 0
        rw [cutoffSchwartz4D_apply, cutoffRaw4D, boxPlateauSchwartz4D_apply]
        have hscaled : ‖R_k⁻¹ • y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRk_pos)]
          have hy1 : ‖y‖ < R_k * 1 := by linarith [hy]
          exact ((inv_mul_lt_iff₀ hRk_pos).mpr hy1).le
        rw [boxPlateauRaw4D_eq_one hscaled, one_mul, sub_self]
      rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev pm.2).eq_of_nhds]
      rcases pm.2 with _ | m'
      · rw [norm_iteratedFDeriv_zero, norm_zero, mul_zero]
        positivity
      · have h0 : iteratedFDeriv ℝ (m' + 1) (fun _ : Spacetime4 ↦ (0 : ℂ)) x = 0 :=
          congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m') (0 : ℂ)) x
        rw [h0, norm_zero, mul_zero]
        positivity
    · -- Outside `R_k ≤ ‖x‖`, apply Leibniz rule and gain `R_k⁻¹` from `(pm.1 + 1)` decay of `f`
      have hx_ge : R_k ≤ ‖x‖ := not_lt.mp hx_in
      have hsub_d : iteratedFDeriv ℝ pm.2 (⇑(cutoffSchwartz4D f k - f)) x =
          iteratedFDeriv ℝ pm.2 (⇑(cutoffSchwartz4D f k)) x - iteratedFDeriv ℝ pm.2 (⇑f) x :=
        iteratedFDeriv_sub_apply ((cutoffSchwartz4D f k).smooth pm.2).contDiffAt
          (f.smooth pm.2).contDiffAt
      let L_k : Spacetime4 →L[ℝ] Spacetime4 := R_k⁻¹ • ContinuousLinearMap.id ℝ Spacetime4
      have hcut_eq : ⇑(cutoffSchwartz4D f k) =
          fun y : Spacetime4 ↦ (⇑boxPlateauSchwartz4D ∘ L_k) y * f y := by
        funext y
        simp [cutoffSchwartz4D_apply, cutoffRaw4D, L_k, R_k]
      have hcd_L : ContDiff ℝ (↑(⊤ : ℕ∞)) (⇑boxPlateauSchwartz4D ∘ L_k) :=
        boxPlateauSchwartz4D.smooth'.comp L_k.contDiff
      have hleib : ‖iteratedFDeriv ℝ pm.2 (⇑(cutoffSchwartz4D f k)) x‖ ≤
          ∑ i ∈ Finset.range (pm.2 + 1),
            (pm.2.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D ∘ L_k) x‖ *
              ‖iteratedFDeriv ℝ (pm.2 - i) (⇑f) x‖ := by
        rw [hcut_eq]
        exact norm_iteratedFDeriv_mul_le hcd_L f.smooth' x (n := pm.2)
          (WithTop.coe_le_coe.mpr le_top)
      have hf_decay : ∀ j : ℕ, j ≤ Q →
          ‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ j (⇑f) x‖ ≤ qF * R_k⁻¹ := by
        intro j hj
        have hsem_f : ‖x‖ ^ (pm.1 + 1) * ‖iteratedFDeriv ℝ j (⇑f) x‖ ≤ qF := by
          have h1 := SchwartzMap.le_seminorm ℂ (pm.1 + 1) j f x
          have hmem : (pm.1 + 1, j) ∈ Finset.Iic ((Q + 1, Q) : ℕ × ℕ) :=
            Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.add_le_add_right hp_le 1, hj⟩)
          exact h1.trans
            (Seminorm.le_def.mp (Finset.le_sup
              (f := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) hmem) f)
        have hmul_R : R_k * (‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ j (⇑f) x‖) ≤ qF := by
          calc R_k * (‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ j (⇑f) x‖)
              ≤ ‖x‖ * (‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ j (⇑f) x‖) :=
                mul_le_mul_of_nonneg_right hx_ge (by positivity)
            _ = ‖x‖ ^ (pm.1 + 1) * ‖iteratedFDeriv ℝ j (⇑f) x‖ := by
                rw [pow_succ']
                ring
            _ ≤ qF := hsem_f
        exact (le_div_iff₀' hRk_pos).mpr hmul_R |>.trans_eq (div_eq_mul_inv qF R_k)
      have hterm_le : ∀ i ∈ Finset.range (pm.2 + 1),
          ‖x‖ ^ pm.1 * (‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D ∘ L_k) x‖ *
            ‖iteratedFDeriv ℝ (pm.2 - i) (⇑f) x‖) ≤ qB * (qF * R_k⁻¹) := by
        intro i hi
        have hi_le : i ≤ pm.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hi_Q : i ≤ Q := hi_le.trans hm_le
        have hni_Q : pm.2 - i ≤ Q := (Nat.sub_le pm.2 i).trans hm_le
        have hb_i : ‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D ∘ L_k) x‖ ≤ qB := by
          have h1 := norm_iteratedFDeriv_scale_inv_le (k := k) i x
          have hmem : (0, i) ∈ Finset.Iic ((0, Q) : ℕ × ℕ) :=
            Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, hi_Q⟩)
          exact h1.trans
            (Seminorm.le_def.mp (Finset.le_sup
              (f := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) hmem) boxPlateauSchwartz4D)
        have hf_i := hf_decay (pm.2 - i) hni_Q
        calc ‖x‖ ^ pm.1 * (‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D ∘ L_k) x‖ *
              ‖iteratedFDeriv ℝ (pm.2 - i) (⇑f) x‖)
            = ‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D ∘ L_k) x‖ *
                (‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ (pm.2 - i) (⇑f) x‖) := by ring
          _ ≤ qB * (qF * R_k⁻¹) :=
              mul_le_mul hb_i hf_i (by positivity) hqB_nn
      have hsum_choose : (∑ i ∈ Finset.range (pm.2 + 1), (pm.2.choose i : ℝ)) ≤ (2 : ℝ) ^ Q := by
        have heq : (∑ i ∈ Finset.range (pm.2 + 1), (pm.2.choose i : ℝ)) = (2 : ℝ) ^ pm.2 := by
          exact_mod_cast Nat.sum_range_choose pm.2
        rw [heq]
        exact pow_le_pow_right₀ (by norm_num) hm_le
      have hcut_tot : ‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ pm.2 (⇑(cutoffSchwartz4D f k)) x‖ ≤
          (2 : ℝ) ^ Q * qB * qF * R_k⁻¹ := by
        calc ‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ pm.2 (⇑(cutoffSchwartz4D f k)) x‖
            ≤ ‖x‖ ^ pm.1 * ∑ i ∈ Finset.range (pm.2 + 1),
                (pm.2.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D ∘ L_k) x‖ *
                  ‖iteratedFDeriv ℝ (pm.2 - i) (⇑f) x‖ :=
              mul_le_mul_of_nonneg_left hleib (by positivity)
          _ = ∑ i ∈ Finset.range (pm.2 + 1),
                (pm.2.choose i : ℝ) *
                  (‖x‖ ^ pm.1 * (‖iteratedFDeriv ℝ i (⇑boxPlateauSchwartz4D ∘ L_k) x‖ *
                    ‖iteratedFDeriv ℝ (pm.2 - i) (⇑f) x‖)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ i ∈ Finset.range (pm.2 + 1), (pm.2.choose i : ℝ) * (qB * (qF * R_k⁻¹)) :=
              Finset.sum_le_sum fun i hi ↦
                mul_le_mul_of_nonneg_left (hterm_le i hi) (Nat.cast_nonneg _)
          _ = (∑ i ∈ Finset.range (pm.2 + 1), (pm.2.choose i : ℝ)) * (qB * (qF * R_k⁻¹)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ (2 : ℝ) ^ Q * (qB * (qF * R_k⁻¹)) :=
              mul_le_mul_of_nonneg_right hsum_choose (by positivity)
          _ = (2 : ℝ) ^ Q * qB * qF * R_k⁻¹ := by ring
      have hf_top := hf_decay pm.2 hm_le
      calc ‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ pm.2 (⇑(cutoffSchwartz4D f k - f)) x‖
          = ‖x‖ ^ pm.1 *
              ‖iteratedFDeriv ℝ pm.2 (⇑(cutoffSchwartz4D f k)) x -
                iteratedFDeriv ℝ pm.2 (⇑f) x‖ := by
              rw [hsub_d]
        _ ≤ ‖x‖ ^ pm.1 *
              (‖iteratedFDeriv ℝ pm.2 (⇑(cutoffSchwartz4D f k)) x‖ +
                ‖iteratedFDeriv ℝ pm.2 (⇑f) x‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
        _ = ‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ pm.2 (⇑(cutoffSchwartz4D f k)) x‖ +
              ‖x‖ ^ pm.1 * ‖iteratedFDeriv ℝ pm.2 (⇑f) x‖ := mul_add _ _ _
        _ ≤ (2 : ℝ) ^ Q * qB * qF * R_k⁻¹ + qF * R_k⁻¹ := add_le_add hcut_tot hf_top
        _ = C_tot * R_k⁻¹ := by dsimp [C_tot]; ring
  have hinv_tendsto : Tendsto (fun k : ℕ ↦ C_tot * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ one_div ((k : ℝ) + 1)
    simpa using h1.const_mul C_tot
  exact squeeze_zero (fun k ↦ apply_nonneg _ _) hdecay_k hinv_tendsto

/-- **Two-Sided `[1/2, 1]` Schwartz-Seminorm Ball Rescaling Theorem
    (`schwartz_ball_rescaling_pin`):**
    Given a complex Hilbert space `H`, a unit vacuum vector `Ω` (`‖Ω‖ = 1`), a seminorm index `Q
    : ℕ`,
    and a continuous linear state map `Ψ : SchwartzMap Spacetime4 ℂ →L[ℂ] H` that is orthogonal
    to `Ω`,
    bounded above by `C_up > 0` times the `(Q, Q)`-supremum Schwartz seminorm, and non-zero on at
    least
    one compactly supported Schwartz test function `f₀`, there exists a strictly positive scalar
    `α_scale : ℝ` (`0 < α_scale`) such that `Ψ' := α_scale • Ψ` satisfies BOTH:
    1. For every `f` in the unit `(Q, Q)`-seminorm ball, `‖Ψ' f - ⟪Ω, Ψ' f⟫_ℂ • Ω‖ ≤ 1`; and
    2. There exists a compactly supported `f` in the unit `(Q, Q)`-seminorm ball with
       `⟪Ω, Ψ' f⟫_ℂ = 0` and `1 / 2 ≤ ‖Ψ' f‖`. -/
theorem schwartz_ball_rescaling_pin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (hΩ : ‖Ω‖ = 1) (Q : ℕ)
    (Ψ : SchwartzMap Spacetime4 ℂ →L[ℂ] H)
    (h_orth : ∀ f : SchwartzMap Spacetime4 ℂ, ⟪Ω, Ψ f⟫_ℂ = 0)
    (h_bound : ∃ C_up : ℝ, 0 < C_up ∧
      ∀ f : SchwartzMap Spacetime4 ℂ,
        ‖Ψ f‖ ≤ C_up * (Finset.Iic (Q, Q)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f)
    (h_nontriv : ∃ (R₀ : ℝ) (_ : 0 < R₀) (f₀ : SchwartzMap Spacetime4 ℂ),
      (∀ v : Spacetime4, f₀ v ≠ 0 → euclidNormSq4 v ≤ R₀ ^ 2) ∧ Ψ f₀ ≠ 0) :
    ∃ α_scale : ℝ, 0 < α_scale ∧
      let Ψ' : SchwartzMap Spacetime4 ℂ →L[ℂ] H := α_scale • Ψ
      (∀ f : SchwartzMap Spacetime4 ℂ,
        (Finset.Iic (Q, Q)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 →
        ‖Ψ' f - ⟪Ω, Ψ' f⟫_ℂ • Ω‖ ≤ 1) ∧
      (∃ (R : ℝ) (_ : 0 < R) (f : SchwartzMap Spacetime4 ℂ),
        (∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2) ∧
        (Finset.Iic (Q, Q)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2) f ≤ 1 ∧
        ⟪Ω, Ψ' f⟫_ℂ = 0 ∧
        (1 / 2 : ℝ) ≤ ‖Ψ' f‖) := by
  let q_sem : Seminorm ℂ (SchwartzMap Spacetime4 ℂ) :=
    (Finset.Iic (Q, Q)).sup (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2)
  obtain ⟨C_up, hC_up, hΨ_le⟩ := h_bound
  obtain ⟨_, _, f₀, _, hf₀_ne⟩ := h_nontriv
  have hΨf₀_pos : 0 < ‖Ψ f₀‖ := norm_pos_iff.mpr hf₀_ne
  have hqf₀_pos : 0 < q_sem f₀ := by
    by_contra hle
    have hq0 : q_sem f₀ = 0 := le_antisymm (not_lt.mp hle) (apply_nonneg q_sem f₀)
    have hb := hΨ_le f₀
    change ‖Ψ f₀‖ ≤ C_up * q_sem f₀ at hb
    rw [hq0, mul_zero] at hb
    linarith
  let inv_qf₀ : ℝ := (q_sem f₀)⁻¹
  have hinv_qf₀_pos : 0 < inv_qf₀ := inv_pos.mpr hqf₀_pos
  let g₀ : SchwartzMap Spacetime4 ℂ := (inv_qf₀ : ℂ) • f₀
  have hqg₀ : q_sem g₀ ≤ 1 := by
    have hs : q_sem g₀ = ‖(inv_qf₀ : ℂ)‖ * q_sem f₀ := map_smul_eq_mul q_sem (inv_qf₀ : ℂ) f₀
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hinv_qf₀_pos]
    dsimp [inv_qf₀]
    rw [inv_mul_cancel₀ hqf₀_pos.ne']
  have hΨg₀_pos : 0 < ‖Ψ g₀‖ := by
    have hm : Ψ g₀ = (inv_qf₀ : ℂ) • Ψ f₀ := Ψ.map_smul (inv_qf₀ : ℂ) f₀
    rw [hm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hinv_qf₀_pos]
    exact mul_pos hinv_qf₀_pos hΨf₀_pos
  let A : Set ℝ := {r : ℝ | ∃ f : SchwartzMap Spacetime4 ℂ, q_sem f ≤ 1 ∧ r = ‖Ψ f‖}
  have hA_bdd : BddAbove A := by
    refine ⟨C_up, ?_⟩
    rintro r ⟨f, hf1, rfl⟩
    calc ‖Ψ f‖ ≤ C_up * q_sem f := hΨ_le f
      _ ≤ C_up * 1 := mul_le_mul_of_nonneg_left hf1 hC_up.le
      _ = C_up := mul_one C_up
  have hg₀_mem : ‖Ψ g₀‖ ∈ A := ⟨g₀, hqg₀, rfl⟩
  let S_all : ℝ := sSup A
  have hS_pos : 0 < S_all := lt_of_lt_of_le hΨg₀_pos (le_csSup hA_bdd hg₀_mem)
  let α_scale : ℝ := S_all⁻¹
  have hα_pos : 0 < α_scale := inv_pos.mpr hS_pos
  refine ⟨α_scale, hα_pos, ?_, ?_⟩
  · -- Upper `[0, 1]` bound on the entire unit `(Q, Q)`-seminorm ball
    intro f hf1
    have hf_mem : ‖Ψ f‖ ∈ A := ⟨f, hf1, rfl⟩
    have hΨf_le : ‖Ψ f‖ ≤ S_all := le_csSup hA_bdd hf_mem
    have hnorm_Ψ' : ‖(α_scale • Ψ) f‖ ≤ 1 := by
      change ‖α_scale • Ψ f‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      calc α_scale * ‖Ψ f‖ ≤ S_all⁻¹ * S_all :=
            mul_le_mul_of_nonneg_left hΨf_le hα_pos.le
        _ = 1 := inv_mul_cancel₀ hS_pos.ne'
    exact (norm_sub_vacuum_proj_le Ω ((α_scale • Ψ) f) hΩ).trans hnorm_Ψ'
  · -- Lower `[1/2, 1]` compactly supported witness via smooth plateau approximation
    have hlt_S : (3 / 4 : ℝ) * S_all < S_all := by linarith
    obtain ⟨r₁, ⟨f₁, hqf₁, rfl⟩, hf₁_gt⟩ :=
      exists_lt_of_lt_csSup ⟨‖Ψ g₀‖, hg₀_mem⟩ hlt_S
    have hcut_lim : Tendsto (fun k : ℕ ↦ q_sem (cutoffSchwartz4D f₁ k - f₁)) atTop (𝓝 0) :=
      tendsto_cutoffSchwartz4D_sup_seminorm Q f₁
    let δ_sem : ℝ := min (1 / 8 : ℝ) (S_all / (8 * C_up))
    have hδ_pos : 0 < δ_sem := by dsimp [δ_sem]; positivity
    obtain ⟨k₀, hk₀⟩ := (hcut_lim.eventually (gt_mem_nhds hδ_pos)).exists
    have hk_eight : q_sem (cutoffSchwartz4D f₁ k₀ - f₁) < 1 / 8 :=
      lt_of_lt_of_le hk₀ (min_le_left _ _)
    have hk_Ψ : q_sem (cutoffSchwartz4D f₁ k₀ - f₁) < S_all / (8 * C_up) :=
      lt_of_lt_of_le hk₀ (min_le_right _ _)
    let f_cut : SchwartzMap Spacetime4 ℂ := cutoffSchwartz4D f₁ k₀
    have hq_cut : q_sem f_cut ≤ 9 / 8 := by
      have hsplit : f_cut = f₁ + (f_cut - f₁) := (add_sub_cancel f₁ f_cut).symm
      calc q_sem f_cut = q_sem (f₁ + (f_cut - f₁)) := congrArg q_sem hsplit
        _ ≤ q_sem f₁ + q_sem (f_cut - f₁) := map_add_le_add q_sem f₁ (f_cut - f₁)
        _ ≤ 1 + 1 / 8 := add_le_add hqf₁ hk_eight.le
        _ = 9 / 8 := by norm_num
    have hΨ_diff : ‖Ψ (f_cut - f₁)‖ ≤ (1 / 8 : ℝ) * S_all := by
      calc ‖Ψ (f_cut - f₁)‖ ≤ C_up * q_sem (f_cut - f₁) := hΨ_le (f_cut - f₁)
        _ ≤ C_up * (S_all / (8 * C_up)) := mul_le_mul_of_nonneg_left hk_Ψ.le hC_up.le
        _ = (1 / 8 : ℝ) * S_all := by field_simp [hC_up.ne']
    have hΨ_cut_ge : (5 / 8 : ℝ) * S_all ≤ ‖Ψ f_cut‖ := by
      have htri : ‖Ψ f₁‖ ≤ ‖Ψ f_cut‖ + ‖Ψ (f_cut - f₁)‖ := by
        have heq : Ψ f₁ = Ψ f_cut - Ψ (f_cut - f₁) := by
          rw [← map_sub]
          congr 1
          abel
        conv_lhs => rw [heq]
        exact norm_sub_le (Ψ f_cut) (Ψ (f_cut - f₁))
      linarith
    let r₈₉ : ℝ := 8 / 9
    have hr₈₉_pos : 0 < r₈₉ := by dsimp [r₈₉]; norm_num
    let f_wit : SchwartzMap Spacetime4 ℂ := (r₈₉ : ℂ) • f_cut
    let R_wit : ℝ := 4 * ((k₀ : ℝ) + 1)
    have hR_pos : 0 < R_wit := by dsimp [R_wit]; positivity
    refine ⟨R_wit, hR_pos, f_wit, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hv_cut : f_cut v ≠ 0 := by
        intro h0
        apply hv
        change (r₈₉ : ℂ) • f_cut v = 0
        rw [h0, smul_zero]
      exact cutoffSchwartz4D_euclidNormSq4_le f₁ k₀ v hv_cut
    · change q_sem ((r₈₉ : ℂ) • f_cut) ≤ 1
      rw [map_smul_eq_mul q_sem (r₈₉ : ℂ) f_cut, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr₈₉_pos]
      dsimp [r₈₉]
      calc (8 / 9 : ℝ) * q_sem f_cut ≤ (8 / 9 : ℝ) * (9 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left hq_cut (by norm_num)
        _ = 1 := by norm_num
    · change ⟪Ω, α_scale • Ψ f_wit⟫_ℂ = 0
      rw [← Complex.coe_smul, inner_smul_right, h_orth f_wit, mul_zero]
    · change (1 / 2 : ℝ) ≤ ‖α_scale • Ψ f_wit‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
      have hm : Ψ f_wit = (r₈₉ : ℂ) • Ψ f_cut := Ψ.map_smul (r₈₉ : ℂ) f_cut
      rw [hm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₈₉_pos]
      dsimp [r₈₉]
      have hΨ_wit : (1 / 2 : ℝ) * S_all ≤ (8 / 9 : ℝ) * ‖Ψ f_cut‖ := by
        calc (1 / 2 : ℝ) * S_all ≤ (5 / 9 : ℝ) * S_all := by linarith
          _ = (8 / 9 : ℝ) * ((5 / 8 : ℝ) * S_all) := by ring
          _ ≤ (8 / 9 : ℝ) * ‖Ψ f_cut‖ := mul_le_mul_of_nonneg_left hΨ_cut_ge (by norm_num)
      calc (1 / 2 : ℝ) = S_all⁻¹ * ((1 / 2 : ℝ) * S_all) := by
            field_simp [hS_pos.ne']
        _ ≤ α_scale * ((8 / 9 : ℝ) * ‖Ψ f_cut‖) :=
            mul_le_mul_of_nonneg_left hΨ_wit hα_pos.le

end SchwartzBallRescaling

/-!
## Section 3. Sublist Centering Decomposition for `displacedPlaqCombo` and `closedLoopPolyCombo`

To subtract vacuum and lower-dimensional sub-cluster expectations from an `L`-factor
displaced-plaquette
word `w` or closed-loop polynomial `p` without leaving the allowed finite mixing classes
`displacedPlaqCombo`
and `closedLoopPolyCombo`, we construct `centeredEmptyConst` and `centeredSublistMix` by
recursion on
the factor list, prove the exact polynomial identity `centeredProduct_eq_combo`, and specialize
it to
Wilson–Haar single-plaquette and single-loop expectations with monotonic locality radii.
-/

section SublistCenteringDecomposition

/-- Monotonicity of `foldr max init` along any sublist `v.Sublist w`. -/
theorem foldr_max_mono_sublist {α : Type*} (f : α → ℕ) (init : ℕ) {v w : List α}
    (h : v.Sublist w) :
    (v.map f).foldr max init ≤ (w.map f).foldr max init := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => exact ih.trans (le_max_right (f a) _)
  | cons_cons a _ ih => exact max_le_max_left (f a) ih

/-- Every sublist `v` of a displaced-plaquette word `w` satisfies `plaqWordRadius v ≤ plaqWordRadius
    w`. -/
theorem plaqWordRadius_mono_sublist (v w : DisplacedPlaqMonomial4D) (h : v.Sublist w) :
    plaqWordRadius v ≤ plaqWordRadius w := by
  unfold plaqWordRadius
  exact foldr_max_mono_sublist
    (fun it : (Fin 4 → ℤ) × Fin 4 × Fin 4 ↦ (∑ μ : Fin 4, (it.1 μ).natAbs) + 1) 1 h

/-- Every sublist `q` of a closed-loop polynomial `p` satisfies `loopPolyRadius q ≤ loopPolyRadius
    p`. -/
theorem loopPolyRadius_mono_sublist (q p : ClosedLoopPoly4D) (h : q.Sublist p) :
    loopPolyRadius q ≤ loopPolyRadius p := by
  unfold loopPolyRadius
  exact foldr_max_mono_sublist
    (fun it : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool ↦
      (∑ μ : Fin 4, (it.1 μ).natAbs) + it.2.1.length + 1) 1 h

/-- Subtracted scalar constant `c_∅` in the centered-product expansion `∏_{i} (a_i - μ_i)`. -/
def centeredEmptyConst {α : Type*} (mu : α → ℝ) : List α → ℝ
  | [] => 0
  | [a] => mu a
  | a :: b :: rest => -mu a * centeredEmptyConst mu (b :: rest)

/-- Nonempty proper sublist mixing list `(c_S, S)` in `∏_{i} (a_i - μ_i) = ∏ a_i + ∑ c_S ∏_{S} a_j -
    c_∅`. -/
def centeredSublistMix {α : Type*} (mu : α → ℝ) : List α → List (ℝ × List α)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
      let tail := b :: rest
      let mix_t := centeredSublistMix mu tail
      let c_t := centeredEmptyConst mu tail
      (mix_t.map fun q ↦ (q.1, a :: q.2)) ++
        [(-c_t, [a]), (-mu a, tail)] ++
        (mix_t.map fun q ↦ (-mu a * q.1, q.2))

private lemma sum_map_mul_left {β : Type*} (c : ℝ) (f : β → ℝ) (l : List β) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- **Exact Finite-List Centered Product Identity (`centeredProduct_eq_combo`):**
    For every list `l : List α` and functions `val mu : α → ℝ`:
    1. `∏_{it ∈ l} (val it - mu it) = ∏_{it ∈ l} val it + ∑_{(c_S, S) ∈ centeredSublistMix mu l}
    c_S (∏_{j ∈ S} val j) - centeredEmptyConst mu l`;
    2. Every mixing entry `q ∈ centeredSublistMix mu l` is a nonempty strictly proper sublist of `l`
       (`q.2 ≠ []`, `q.2.Sublist l`, and `q.2.length < l.length`). -/
theorem centeredProduct_eq_combo {α : Type*} (val mu : α → ℝ) :
    ∀ l : List α,
      ((l.map fun it ↦ val it - mu it).prod =
        (l.map val).prod +
          ((centeredSublistMix mu l).map fun q ↦ q.1 * (q.2.map val).prod).sum -
          centeredEmptyConst mu l) ∧
      (∀ q ∈ centeredSublistMix mu l,
        q.2 ≠ [] ∧ q.2.Sublist l ∧ q.2.length < l.length)
  | [] => by simp [centeredSublistMix, centeredEmptyConst]
  | [a] => by
      refine ⟨?_, fun _ h ↦ nomatch h⟩
      simp [centeredSublistMix, centeredEmptyConst]
  | a :: b :: rest => by
      obtain ⟨ih_eq, ih_sub⟩ := centeredProduct_eq_combo val mu (b :: rest)
      let tail := b :: rest
      let mix_t := centeredSublistMix mu tail
      let c_t := centeredEmptyConst mu tail
      refine ⟨?_, ?_⟩
      · have hhead : ((a :: tail).map fun it ↦ val it - mu it).prod =
            (val a - mu a) * ((tail.map fun it ↦ val it - mu it).prod) := rfl
        have hlead : ((a :: tail).map val).prod = val a * (tail.map val).prod := rfl
        have hmap1 :
            ((mix_t.map fun q ↦ (q.1, a :: q.2)).map fun q ↦ q.1 * (q.2.map val).prod).sum =
            val a * (mix_t.map fun q ↦ q.1 * (q.2.map val).prod).sum := by
          rw [List.map_map]
          have hcongr : ((fun q : ℝ × List α ↦ q.1 * (q.2.map val).prod) ∘
              fun q : ℝ × List α ↦ (q.1, a :: q.2)) =
              fun q : ℝ × List α ↦ val a * (q.1 * (q.2.map val).prod) := by
            funext q
            simp only [Function.comp_apply, List.map_cons, List.prod_cons]
            ring
          rw [hcongr, sum_map_mul_left]
        have hmap2 :
            ((mix_t.map fun q ↦ (-mu a * q.1, q.2)).map fun q ↦ q.1 * (q.2.map val).prod).sum =
            -mu a * (mix_t.map fun q ↦ q.1 * (q.2.map val).prod).sum := by
          rw [List.map_map]
          have hcongr : ((fun q : ℝ × List α ↦ q.1 * (q.2.map val).prod) ∘
              fun q : ℝ × List α ↦ (-mu a * q.1, q.2)) =
              fun q : ℝ × List α ↦ -mu a * (q.1 * (q.2.map val).prod) := by
            funext q
            simp only [Function.comp_apply]
            ring
          rw [hcongr, sum_map_mul_left]
        change ((a :: tail).map fun it ↦ val it - mu it).prod =
          ((a :: tail).map val).prod +
            (((mix_t.map fun q ↦ (q.1, a :: q.2)) ++ [(-c_t, [a]), (-mu a, tail)] ++
              (mix_t.map fun q ↦ (-mu a * q.1, q.2))).map fun q ↦ q.1 * (q.2.map val).prod).sum -
            (-mu a * c_t)
        rw [hhead, ih_eq, hlead]
        simp only [List.map_append, List.sum_append, hmap1, hmap2]
        dsimp only [mix_t, c_t, tail]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          List.sum_cons, List.sum_nil, mul_one, add_zero]
        ring
      · intro q hq
        change q ∈ (mix_t.map fun r ↦ (r.1, a :: r.2)) ++
          [(-c_t, [a]), (-mu a, tail)] ++
          (mix_t.map fun r ↦ (-mu a * r.1, r.2)) at hq
        rcases List.mem_append.mp hq with hq12 | hq3
        · rcases List.mem_append.mp hq12 with hq1 | hq2
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq1
            obtain ⟨_, hr_sub, hr_len⟩ := ih_sub r hr
            exact ⟨List.cons_ne_nil a r.2, List.Sublist.cons_cons a hr_sub,
              Nat.succ_lt_succ hr_len⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with rfl | rfl
            · exact ⟨List.cons_ne_nil a [],
                List.Sublist.cons_cons a (List.nil_sublist tail),
                by simp⟩
            · exact ⟨List.cons_ne_nil b rest,
                List.Sublist.cons a (List.Sublist.refl tail),
                Nat.lt_succ_self tail.length⟩
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq3
          obtain ⟨hr_ne, hr_sub, hr_len⟩ := ih_sub r hr
          exact ⟨hr_ne, List.Sublist.cons a hr_sub,
            lt_trans hr_len (Nat.lt_succ_self tail.length)⟩

/-- Single displaced-plaquette observable `s(U_{x + δ, μ ν})` corresponding to one factor of `w`. -/
def singlePlaqObs {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (item : (Fin 4 → ℤ) × Fin 4 × Fin 4)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  s (orientedPlaqHolonomy4D U (x + idxSite N item.1) item.2.1 item.2.2)

/-- Site-independent Wilson–Haar expectation of a single displaced plaquette on `Site4D N`. -/
def singlePlaqMean4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (item : (Fin 4 → ℤ) × Fin 4 × Fin 4) : ℝ :=
  ymExpect4D G s β N (singlePlaqObs s item 0)

private lemma shiftSite4D_add_vec {N : Fin 4 → ℕ} (y v : Site4D N) (μ : Fin 4) :
    shiftSite4D (y + v) μ = shiftSite4D y μ + v := by
  rw [shiftSite4D_eq_add_single, shiftSite4D_eq_add_single, add_right_comm]

private lemma orientedPlaqHolonomy4D_shiftConfig
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (y v : Site4D N) (μ ν : Fin 4) (U : Link4D N → G) :
    orientedPlaqHolonomy4D (shiftConfig v U) (y + v) μ ν = orientedPlaqHolonomy4D U y μ ν := by
  unfold orientedPlaqHolonomy4D
  rw [shiftSite4D_add_vec y v μ, shiftSite4D_add_vec y v ν,
    shiftConfig_apply, shiftConfig_apply, shiftConfig_apply, shiftConfig_apply]

/-- Torus translation invariance of `ymExpect4D` on any single displaced plaquette. -/
theorem ymExpect4D_singlePlaqObs_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (item : (Fin 4 → ℤ) × Fin 4 × Fin 4) (x : Site4D N) :
    ymExpect4D G s β N (singlePlaqObs s item x) = singlePlaqMean4D G s β N item := by
  unfold singlePlaqMean4D
  have hsh : singlePlaqObs s item x = fun U ↦ singlePlaqObs s item 0 (shiftConfig (-x) U) := by
    funext U
    unfold singlePlaqObs
    have hp : orientedPlaqHolonomy4D (shiftConfig (-x) U) (0 + idxSite N item.1) item.2.1 item.2.2 =
        orientedPlaqHolonomy4D U (x + idxSite N item.1) item.2.1 item.2.2 := by
      have hsite : (0 : Site4D N) + idxSite N item.1 = (x + idxSite N item.1) + (-x) := by abel
      rw [hsite]
      exact orientedPlaqHolonomy4D_shiftConfig (x + idxSite N item.1) (-x) item.2.1 item.2.2 U
    rw [hp]
  rw [hsh]
  exact Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) s β (-x) (singlePlaqObs s item 0)

/-- Sublist mixing partners `(c_v, v)` for the centered displaced-plaquette word `w`. -/
def plaqCenteredMix
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (w : DisplacedPlaqMonomial4D) : List (ℝ × DisplacedPlaqMonomial4D) :=
  centeredSublistMix (singlePlaqMean4D G s β N) w

/-- Subtracted scalar constant `c_∅` for the centered displaced-plaquette word `w`. -/
def plaqCenteredConst
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (w : DisplacedPlaqMonomial4D) : ℝ :=
  centeredEmptyConst (singlePlaqMean4D G s β N) w

/-- **Centered Product Decomposition for `displacedPlaqCombo`
    (`displacedPlaq_centeredProduct_eq_combo`):**
    Every displaced-plaquette word `w` satisfies:
    1. `displacedPlaqCombo s w (plaqCenteredMix G s β N w) x U - plaqCenteredConst G s β N w =
    ∏_{item ∈ w} (singlePlaqObs s item x U - ymExpect4D G s β N (singlePlaqObs s item x))`;
    2. Every mixing partner `q ∈ plaqCenteredMix G s β N w` is a nonempty proper sublist of `w`,
       hence `q.2.length ≤ w.length`, `plaqWordRadius q.2 ≤ plaqWordRadius w`, and preserves
       `IsProperPlaqWord4D`. -/
theorem displacedPlaq_centeredProduct_eq_combo
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (w : DisplacedPlaqMonomial4D) :
    (∀ (x : Site4D N) (U : Link4D N → G),
      displacedPlaqCombo s w (plaqCenteredMix G s β N w) x U - plaqCenteredConst G s β N w =
        (w.map fun item ↦
          singlePlaqObs s item x U - ymExpect4D G s β N (singlePlaqObs s item x)).prod) ∧
    (∀ q ∈ plaqCenteredMix G s β N w,
      q.2 ≠ [] ∧ q.2.Sublist w ∧ q.2.length ≤ w.length ∧
      plaqWordRadius q.2 ≤ plaqWordRadius w ∧
      (IsProperPlaqWord4D w → IsProperPlaqWord4D q.2)) := by
  refine ⟨fun x U ↦ ?_, fun q hq ↦ ?_⟩
  · have h := (centeredProduct_eq_combo (fun item ↦ singlePlaqObs s item x U)
      (singlePlaqMean4D G s β N) w).1
    have hmean : (w.map fun item ↦
          singlePlaqObs s item x U - ymExpect4D G s β N (singlePlaqObs s item x)) =
        w.map fun item ↦ singlePlaqObs s item x U - singlePlaqMean4D G s β N item := by
      refine List.map_congr_left fun item _ ↦ ?_
      rw [ymExpect4D_singlePlaqObs_eq G s β N item x]
    rw [hmean, h]
    rfl
  · obtain ⟨hq_ne, hq_sub, hq_lt⟩ :=
      (centeredProduct_eq_combo (fun _ ↦ (0 : ℝ)) (singlePlaqMean4D G s β N) w).2 q hq
    refine ⟨hq_ne, hq_sub, hq_lt.le, plaqWordRadius_mono_sublist q.2 w hq_sub, fun hw ↦ ?_⟩
    exact ⟨hq_ne, fun item hit ↦ hw.2 item (hq_sub.subset hit)⟩

/-- Single closed-loop trace observable `closedLoopTraceObs` corresponding to one factor of `p`. -/
def singleLoopObs {N : Fin 4 → ℕ} {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (item : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool)
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  closedLoopTraceObs R item.1 item.2.1 item.2.2 x U

/-- Site-independent Wilson–Haar expectation of a single closed-loop trace factor on `Site4D N`. -/
def singleLoopMean4D
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {d : ℕ} (R : ContUnitaryRep G d)
    (item : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool) : ℝ :=
  ymExpect4D G s β N (singleLoopObs R item 0)

private lemma stepSite4D_add_vec {N : Fin 4 → ℕ} (y v : Site4D N) (st : Fin 4 × Bool) :
    stepSite4D (y + v) st = stepSite4D y st + v := by
  unfold stepSite4D
  split_ifs
  · exact add_right_comm y v _
  · abel

private lemma stepLinkElem4D_shiftConfig
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (y v : Site4D N) (st : Fin 4 × Bool) (U : Link4D N → G) :
    stepLinkElem4D (shiftConfig v U) (y + v) st = stepLinkElem4D U y st := by
  unfold stepLinkElem4D
  split_ifs
  · exact shiftConfig_apply v U y st.1
  · have hsub : y + v - Pi.single st.1 1 = (y - Pi.single st.1 1) + v := by abel
    rw [hsub, shiftConfig_apply]

private lemma pathHolonomy4D_shiftConfig
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} (y v : Site4D N) (steps : List (Fin 4 × Bool)) (U : Link4D N → G) :
    pathHolonomy4D (shiftConfig v U) (y + v) steps = pathHolonomy4D U y steps := by
  induction steps generalizing y with
  | nil => rfl
  | cons st rest ih =>
      simp only [pathHolonomy4D]
      rw [stepLinkElem4D_shiftConfig y v st U, stepSite4D_add_vec y v st, ih (stepSite4D y st)]

/-- Torus translation invariance of `ymExpect4D` on any single closed-loop trace observable. -/
theorem ymExpect4D_singleLoopObs_eq
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {d : ℕ} (R : ContUnitaryRep G d)
    (item : (Fin 4 → ℤ) × List (Fin 4 × Bool) × Bool) (x : Site4D N) :
    ymExpect4D G s β N (singleLoopObs R item x) = singleLoopMean4D G s β N R item := by
  unfold singleLoopMean4D
  have hsh : singleLoopObs R item x = fun U ↦ singleLoopObs R item 0 (shiftConfig (-x) U) := by
    funext U
    have hp : pathHolonomy4D (shiftConfig (-x) U) (0 + idxSite N item.1) item.2.1 =
        pathHolonomy4D U (x + idxSite N item.1) item.2.1 := by
      have hsite : (0 : Site4D N) + idxSite N item.1 = (x + idxSite N item.1) + (-x) := by abel
      rw [hsite]
      exact pathHolonomy4D_shiftConfig (x + idxSite N item.1) (-x) item.2.1 U
    unfold singleLoopObs closedLoopTraceObs
    rw [hp]
  rw [hsh]
  exact Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) s β (-x) (singleLoopObs R item 0)

/-- Sublist mixing partners `(c_q, q)` for the centered closed-loop polynomial `p`. -/
def loopCenteredMix
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {d : ℕ} (R : ContUnitaryRep G d)
    (p : ClosedLoopPoly4D) : List (ℝ × ClosedLoopPoly4D) :=
  centeredSublistMix (singleLoopMean4D G s β N R) p

/-- Subtracted scalar constant `c_∅` for the centered closed-loop polynomial `p`. -/
def loopCenteredConst
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {d : ℕ} (R : ContUnitaryRep G d)
    (p : ClosedLoopPoly4D) : ℝ :=
  centeredEmptyConst (singleLoopMean4D G s β N R) p

/-- **Centered Product Decomposition for `closedLoopPolyCombo`
    (`closedLoop_centeredProduct_eq_combo`):**
    Every closed-loop polynomial `p` satisfies:
    1. `closedLoopPolyCombo R p (loopCenteredMix G s β N R p) x U - loopCenteredConst G s β N R p
    = ∏_{item ∈ p} (singleLoopObs R item x U - ymExpect4D G s β N (singleLoopObs R item x))`;
    2. Every mixing partner `q ∈ loopCenteredMix G s β N R p` is a nonempty proper sublist of `p`,
       hence `q.2.length ≤ p.length`, `loopPolyRadius q.2 ≤ loopPolyRadius p`, and preserves
       `IsActiveClosedLoopPoly4D`. -/
theorem closedLoop_centeredProduct_eq_combo
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    {d : ℕ} (R : ContUnitaryRep G d)
    (p : ClosedLoopPoly4D) :
    (∀ (x : Site4D N) (U : Link4D N → G),
      closedLoopPolyCombo R p (loopCenteredMix G s β N R p) x U - loopCenteredConst G s β N R p =
        (p.map fun item ↦
          singleLoopObs R item x U - ymExpect4D G s β N (singleLoopObs R item x)).prod) ∧
    (∀ q ∈ loopCenteredMix G s β N R p,
      q.2 ≠ [] ∧ q.2.Sublist p ∧ q.2.length ≤ p.length ∧
      loopPolyRadius q.2 ≤ loopPolyRadius p ∧
      (IsActiveClosedLoopPoly4D p → IsActiveClosedLoopPoly4D q.2)) := by
  refine ⟨fun x U ↦ ?_, fun q hq ↦ ?_⟩
  · have h := (centeredProduct_eq_combo (fun item ↦ singleLoopObs R item x U)
      (singleLoopMean4D G s β N R) p).1
    have hmean : (p.map fun item ↦
          singleLoopObs R item x U - ymExpect4D G s β N (singleLoopObs R item x)) =
        p.map fun item ↦ singleLoopObs R item x U - singleLoopMean4D G s β N R item := by
      refine List.map_congr_left fun item _ ↦ ?_
      rw [ymExpect4D_singleLoopObs_eq G s β N R item x]
    rw [hmean, h]
    rfl
  · obtain ⟨hq_ne, hq_sub, hq_lt⟩ :=
      (centeredProduct_eq_combo (fun _ ↦ (0 : ℝ)) (singleLoopMean4D G s β N R) p).2 q hq
    refine ⟨hq_ne, hq_sub, hq_lt.le, loopPolyRadius_mono_sublist q.2 p hq_sub, fun hp ↦ ?_⟩
    exact ⟨hq_ne, fun item hit ↦ hp.2 item (hq_sub.subset hit)⟩

end SublistCenteringDecomposition

end


end Aperanton.MultiChannelOffDiagExtraction4D
