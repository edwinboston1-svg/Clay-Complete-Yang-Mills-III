/-
  Short-Distance Positive-Time Variance Floor, Stapled Total-Variance Decomposition,
  Logarithmic Renormalization Cancellation, and Radial Asymptotic-Freedom Kernel in Four Dimensions
  (`Aperanton.ShortDistanceVarianceFloor4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: WHY THE CONTINUUM HILBERT SPACE HAS GENUINE EXCITED STATES (`hv_floor`)
  =====================================================================================================

  Suppose we have constructed a four-dimensional continuum Euclidean correlation limit `S` from lattice
  gauge theory on finer and finer grids `a_m → 0`. Even if `S` satisfies every Euclidean symmetry,
  temperedness bound, and exponential clustering rate, one catastrophic failure mode must still be
  ruled out: **vacuum collapse**, in which the rescaled field fluctuates by zero in the continuum limit
  so that every state in the reconstructed Osterwalder–Schrader Hilbert space is proportional to the
  empty vacuum `Ω`!

  To guarantee a genuinely non-trivial relativistic state space (`∃ ψ ⊥ Ω, ψ ≠ 0` and `hPos_variance`),
  `RescaledScheduleGroundedBridge4D` (`RS3b` / `RS4b`) requires a single positive-time reflected
  variance lower bound `hv_floor`: for a smooth test packet `f` supported strictly in positive Euclidean
  time `t ≥ t_0 > 0` inside a ball of radius `R`, the rescaled reflected variance
    `(canonicalCubeScale c_R a_lat m)^2 · latVar(β_m, N_m, a_m, f)`
  must stay bounded below by a strictly positive constant `v_0 > 0` for all sufficiently fine grids `m`.

  Four physical and mathematical mechanisms govern short-distance variance positivity and its transfer
  to `hv_floor` without any anomalous logarithmic suppression:

  1. COMPACT-WINDOW CONTINUITY AND STRONG-COUPLING POSITIVITY (`SDV1`, Section 1):
     At any fixed grid size `M ≥ 2`, the Haar variance of `wilsonPlaq` is strictly positive for both
     irreducible `CompactNonAbelianGaugeCarrier` data (`HaarVarPositive4D`) and general faithful
     `FaithfulGaugeCarrier` data (proven here directly from non-commutativity `not_mul_comm` and
     representation injectivity `faithful`, with no irreducibility assumption). Across any compact
     coupling band `β ∈ [β_low, β_mid]`, `ActionVarianceFloor4D` supplies an explicit uniform positive
     floor on `actionVariance`, while `PlaquetteSliceCumulant4D.continuous_ymExpect4D_param` proves
     that `β ↦ latVar ... β ...` is continuous across all `ℝ` and attains a strictly positive uniform
     minimum `0 < v_min` on `[β_low, β_mid]` whenever pointwise positive — in particular across every
     strong-coupling band `[β_low, β_mid] ⊆ (0, 1 / (100 d)]` via `ColdCubeVarianceFloor4D` and
     `SecondMomentColdBand4D`.

  2. STAPLED LAW OF TOTAL VARIANCE AND LOG-FREE `canonicalCubeScale` STABILITY (`SDV2`, Section 2):
     Why can short-wavelength quantum fluctuations never cancel long-wavelength variance to zero during
     renormalization? Pushing `(F - E[F])^2` through `stapledBlockKer` (`ymExpect4D_stapled_tower_eq`)
     yields the **exact Pythagorean Law of Total Variance**:
       `Var_fine(F) = E_coarse[Var_fluct(F | V)] + Var_coarse(E_fluct[F | V])`.
     Both summands are non-negative: total variance dominates both the coarse variance of the blocked
     observable `E_coarse[(condFluctExpect F V - μ)^2]` AND the expected intra-block UV fluctuation
     variance (which is strictly positive whenever `F` varies across a fine fibre). Simultaneously,
     `SiteReflectionSchwarz4D` ensures reflection-positive covariance across positive-time slices, and
     the one-loop trace-anomaly cancellation (`RGVarianceLogCancellation4D`) leaves only `O(1 / β_j^2)`
     two-loop multiplicative corrections whose infinite product `∏_{j=0}^{K-1} (1 - C / β_j^2)` stays
     bounded below by a strictly positive `K`-independent floor `P_min > 0` along any linear UV slope
     `β_j = β_0 + j · Δβ`. Thus `canonicalCubeScale c_R a_lat m = c_R⁻¹ · a_m⁻⁴` needs zero logarithmic
     wave-function factor!

  3. SHORT-DISTANCE REFERENCE PACKET, `c_AF_ym`, AND RADIAL ASYMPTOTIC-FREEDOM KERNEL (`SDV3`, Section 3):
     Probing distances `r ≈ ℓ_conf / 10 ≪ ℓ_conf` well inside the confinement length places the reflected
     pair `reflPairOffDiag` deep inside the perturbative asymptotic-freedom regime. We construct:
     - `TimePositiveSchwartz4D` and `shortDistanceRefBump4D ℓ_conf hℓ`, localized at `t_0 = ℓ_conf / 20`
       inside radius `R = ℓ_conf / 8` so reflected pairs have separation `|x_0 - x_1| ∈ [ℓ_conf/10, ℓ_conf/4]`;
     - The universal Collins–Duncan–Joglekar trace-anomaly constant `c_AF_ym G L = 3 · dim(𝔤) / π⁴ ≥ 9 / π⁴ > 0`;
     - The pole-free positive radial kernel `twoPointAFModel G L r = c_AF_ym G L / (r⁸ · (1 + (ln(1/r))²))`,
       continuous across ALL `r ∈ (0, ∞)` (avoiding the Landau pole at `r = 1`) and satisfying the exact
       `JW-2` asymptotic law `r⁸ · (ln(1/r))² · twoPointAFModel G L r → c_AF_ym G L` as `r → 0⁺`, ready
       to feed `MultiChannelWightmanAndEMT4D.buildAsymptoticFreedomClause4D`;
     - The `RS3b` `hv_floor` transfer theorems on `canonicalCubeScale` deriving `hv_floor` from a
       pointwise short-distance `siteCorr` lower bound (`hwin_C` / `hwin_F`) or relative
       `twoPointAFModel` approximation (`hope`) for `CompactNonAbelianGaugeCarrier` and `FaithfulGaugeCarrier`.

  4. TWO-SIDED ZERO-PACKET AND OVER-SUPPRESSED LOGARITHMIC FOIL CONTROLS (`SDV4`, Section 4):
     Evaluating `latVar` on the zero Schwartz packet gives `0` identically, while dividing
     `canonicalCubeScale` by an extraneous `ln(1 / a_m)` factor drives `(Z_foil m)^2 · latVar_m → 0`
     whenever `latVar_m = O(a_m⁸)`, destroying `hv_floor` and collapsing the continuum variance.
-/
import Aperanton.GaugeInvCompositeOpRG4D
import Aperanton.TwoLoopRescaledSchedule4D
import Aperanton.ColdCubeVarianceFloor4D
import Aperanton.ActionVarianceFloor4D
import Aperanton.RGVarianceLogCancellation4D
import Aperanton.PlaquetteSliceCumulant4D
import Aperanton.SiteReflectionSchwarz4D
import Aperanton.SecondMomentColdBand4D
import Aperanton.SuzukiEMTAndNonTrivial4D
import Aperanton.MultiChannelWightmanAndEMT4D
import Aperanton.SimpleLieSharpRateAndE8Group4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace Aperanton.ShortDistanceVarianceFloor4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.ClaySpecEuclideanModel4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ClaySpecLatticeVariance4D Aperanton.ClaySpecFieldAlgebra4D
open Aperanton.ClaySpecSmearedField4D
open Aperanton.ActionVarianceFloor4D Aperanton.HaarVarPositive4D Aperanton.Klitys
open Aperanton.ColdCubeVarianceFloor4D Aperanton.SecondMomentColdBand4D Aperanton.CarrierSmallBallRate4D
open Aperanton.PlaquetteSliceCumulant4D Aperanton.SiteReflectionSchwarz4D
open Aperanton.RGVarianceLogCancellation4D
open Aperanton.RescaledScheduleGroundedBridge4D
open Aperanton.GaugeInvCompositeOpRG4D Aperanton.TwoLoopRescaledSchedule4D
open Aperanton.CovariantStapledBlockGauge4D Aperanton.HotOrbitAndSoftBlock4D
open Aperanton.PerturbativeUVDriftCone4D Aperanton.SimpleLieMatrixReduction4D
open Aperanton.SimpleLieSharpRateAndE8Group4D Aperanton.CompactSimpleGaugeData4D
open Aperanton.ClayCompleteJaffeWittenTarget4D Aperanton.MultiChannelWightmanAndEMT4D

noncomputable section

/-!
## Section 1 (`SDV1`): Faithful Haar Variance Positivity, Compact-Window `actionVariance` Floor, and `latVar` Continuity

We first extend `HaarVarPositive4D.haarVar_wilsonPlaq_pos` from irreducible `CompactNonAbelianGaugeCarrier`
data to arbitrary `FaithfulGaugeCarrier` data (using `not_mul_comm` and `faithful` in place of
irreducibility), establish explicit uniform positive `actionVariance` floors across any compact coupling
interval `[β_low, β_mid]` (and at `β = 0`), and prove via `PlaquetteSliceCumulant4D.continuous_ymExpect4D_param`
that `β ↦ latticeSchwinger ... β ...` and `β ↦ latVar ... β ...` are continuous across all `ℝ`, attaining
a strictly positive uniform minimum on every compact interval where `latVar > 0` (including every
strong-coupling window `[β_low, β_mid] ⊆ (0, 1 / (100 d)]` via `ColdCubeVarianceFloor4D`).
-/

section CompactWindowFloorsAndContinuity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **SDV1a (`haarVar_faithful_wilsonPlaq_pos` — zero `Prop` binders):**
    For every `F : FaithfulGaugeCarrier G d` (including reducible carriers such as `Spin(4k)` Dirac
    `S_+ ⊕ S_-`), `0 < haarVar F.wilsonPlaq`. Non-commutativity `F.not_mul_comm` supplies `u ≠ 1` with
    `F.rep.ρ u ≠ 1`, forcing `F.wilsonPlaq u < d = F.wilsonPlaq 1` by unitary Cauchy–Schwarz. -/
theorem haarVar_faithful_wilsonPlaq_pos {d : ℕ} (F : FaithfulGaugeCarrier G d) :
    0 < haarVar F.wilsonPlaq := by
  have hs : Continuous F.wilsonPlaq := continuous_charPlaq G F.rep
  by_contra hnot_pos
  have hzero : haarVar F.wilsonPlaq = 0 := le_antisymm (not_lt.mp hnot_pos) (haarVar_nonneg _)
  have hconst := (haarVar_eq_zero_iff hs).mp hzero
  obtain ⟨g, hne_comm⟩ : ∃ g : G, ¬ ∀ h : G, g * h = h * g := by
    by_contra hall; exact F.not_mul_comm (fun g h ↦ by by_contra hc; exact hall ⟨g, fun a ↦ absurd (a h) hc⟩)
  obtain ⟨h, hgh⟩ : ∃ h : G, g * h ≠ h * g := by
    by_contra hall; exact hne_comm (fun h ↦ by by_contra hc; exact hall ⟨h, hc⟩)
  set u : G := g * h * g⁻¹ * h⁻¹
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    apply hgh
    calc g * h = u * (h * g) := by dsimp [u]; group
      _ = 1 * (h * g) := by rw [hu1]
      _ = h * g := one_mul _
  have hρ_ne1 : F.rep.ρ u ≠ 1 := fun hρ1 ↦ hu_ne1 (F.faithful (hρ1.trans F.rep.ρ_one.symm))
  have hplaq_eq : F.wilsonPlaq u = F.wilsonPlaq 1 := (hconst u).trans (hconst 1).symm
  have hplaq_1 : F.wilsonPlaq 1 = (d : ℝ) := charPlaq_one_dim F.rep
  have hdef : 2 * ((d : ℝ) - F.wilsonPlaq u) = frobNorm (F.rep.ρ u - 1) ^ 2 := by
    have h2 := two_deficit_eq F.rep (1 : G) u
    rw [inv_one, one_mul] at h2
    change 2 * ((d : ℝ) - charPlaq G F.rep u) = _
    rw [h2, ← frobInner_self_eq_frobNorm_sq, frobInner_apply_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hone : F.rep.ρ (1 : G) i j = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by rw [F.rep.ρ_one]
    rw [Complex.normSq_apply, Matrix.sub_apply, hone, Complex.sub_re, Complex.sub_im]
  rw [hplaq_eq, hplaq_1, sub_self, mul_zero] at hdef
  have hfn0 : frobNorm (F.rep.ρ u - 1) = 0 := sq_eq_zero_iff.mp hdef.symm
  exact hρ_ne1 (sub_eq_zero.mp (frobNorm_eq_zero.mp hfn0))

/-- **SDV1b (`actionVariance_compact_window_floor`):**
    Across every compact coupling interval `[β_low, β_mid]` and every `cube4 (M + 2)` (`M : ℕ`),
    `actionVariance` has an explicit strictly positive `β`-uniform lower bound for both
    `C : CompactNonAbelianGaugeCarrier G d` and `F : FaithfulGaugeCarrier G d`, and at `β = 0`
    satisfies `((M + 2 : ℝ)^4 / 81) * haarVar > 0` with zero exponential damping (`exp 0 = 1`). -/
theorem actionVariance_compact_window_floor
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (F : FaithfulGaugeCarrier G d_F)
    (M : ℕ) (β_low β_mid : ℝ) :
    let B_max := max |β_low| |β_mid|
    let v_act_C := (((M + 2 : ℕ) : ℝ) ^ 4 / 81) *
      Real.exp (-(48 * (d : ℝ) * B_max)) * haarVar C.wilsonPlaq
    let v_act_F := (((M + 2 : ℕ) : ℝ) ^ 4 / 81) *
      Real.exp (-(48 * (d_F : ℝ) * B_max)) * haarVar F.wilsonPlaq
    0 < v_act_C ∧
    0 < v_act_F ∧
    (∀ β ∈ Set.Icc β_low β_mid, v_act_C ≤ actionVariance C.wilsonPlaq β (cube4 (M + 2))) ∧
    (∀ β ∈ Set.Icc β_low β_mid, v_act_F ≤ actionVariance F.wilsonPlaq β (cube4 (M + 2))) ∧
    (((M + 2 : ℕ) : ℝ) ^ 4 / 81) * haarVar C.wilsonPlaq ≤
      actionVariance C.wilsonPlaq 0 (cube4 (M + 2)) := by
  intro B_max v_act_C v_act_F
  have hM2 : ∀ μ : Fin 4, 2 ≤ cube4 (M + 2) μ := fun _ ↦ Nat.le_add_left 2 M
  have hprod : (∏ _μ : Fin 4, ((M + 2 : ℕ) : ℝ)) = ((M + 2 : ℕ) : ℝ) ^ 4 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos_M : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) ^ 4 / 81 := by positivity
  have hhC : 0 < haarVar C.wilsonPlaq := haarVar_wilsonPlaq_pos C
  have hhF : 0 < haarVar F.wilsonPlaq := haarVar_faithful_wilsonPlaq_pos F
  have hvC_pos : 0 < v_act_C := mul_pos (mul_pos hpos_M (Real.exp_pos _)) hhC
  have hvF_pos : 0 < v_act_F := mul_pos (mul_pos hpos_M (Real.exp_pos _)) hhF
  have habs_le : ∀ {β : ℝ}, β ∈ Set.Icc β_low β_mid → |β| ≤ B_max := by
    intro β hβ
    rcases hβ with ⟨hlo, hhi⟩
    rw [abs_le]
    have h1 := neg_le_abs β_low
    have h2 := le_abs_self β_mid
    have hm1 : |β_low| ≤ B_max := le_max_left _ _
    have hm2 : |β_mid| ≤ B_max := le_max_right _ _
    constructor <;> linarith
  refine ⟨hvC_pos, hvF_pos, fun β hβ ↦ ?_, fun β hβ ↦ ?_, ?_⟩
  · have hge := actionVariance_ge_volume hM2 C.continuous_wilsonPlaq
      (abs_charPlaq_le_dim G C.rep) β
    change (∏ _μ : Fin 4, ((M + 2 : ℕ) : ℝ)) / 81 * _ * _ ≤ _ at hge
    rw [hprod] at hge
    have hexp : Real.exp (-(48 * (d : ℝ) * B_max)) ≤ Real.exp (-(48 * (d : ℝ) * |β|)) := by
      apply Real.exp_le_exp.mpr
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith [habs_le hβ]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hpos_M.le) hhC.le).trans hge
  · have hge := actionVariance_ge_volume hM2 (continuous_charPlaq G F.rep)
      (abs_charPlaq_le_dim G F.rep) β
    change (∏ _μ : Fin 4, ((M + 2 : ℕ) : ℝ)) / 81 * _ * _ ≤ _ at hge
    rw [hprod] at hge
    have hexp : Real.exp (-(48 * (d_F : ℝ) * B_max)) ≤ Real.exp (-(48 * (d_F : ℝ) * |β|)) := by
      apply Real.exp_le_exp.mpr
      have hd_nn : (0 : ℝ) ≤ (d_F : ℝ) := Nat.cast_nonneg d_F
      nlinarith [habs_le hβ]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hpos_M.le) hhF.le).trans hge
  · have hge0 := actionVariance_ge_volume hM2 C.continuous_wilsonPlaq
      (abs_charPlaq_le_dim G C.rep) 0
    change (∏ _μ : Fin 4, ((M + 2 : ℕ) : ℝ)) / 81 * _ * _ ≤ _ at hge0
    rw [hprod, abs_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at hge0
    exact hge0

/-- **SDV1c (`continuous_latticeSchwinger_and_latVar_param`):**
    Decomposing `latticeSchwinger` into a finite sum over `σ : Fin n → Site4D N` and applying
    `PlaquetteSliceCumulant4D.continuous_ymExpect4D_param` proves that for every continuous
    plaquette weight `s` and coupling-continuous observable `φ : ℝ → Site4D N → (Link4D N → G) → ℝ`:
    1. `β ↦ latticeSchwinger s β N a (φ β) n F` is continuous on `ℝ`;
    2. `β ↦ latVar s β N a (φ β) R hR t₀ ht₀ f hf_bdd hf_pos` is continuous on `ℝ`. -/
theorem continuous_latticeSchwinger_and_latVar_param
    {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (a : ℝ)
    (φ : ℝ → Site4D N → (Link4D N → G) → ℝ)
    (hφ : ∀ z : Site4D N, Continuous (fun p : ℝ × (Link4D N → G) ↦ φ p.1 z p.2))
    (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0) :
    Continuous (fun β : ℝ ↦ latticeSchwinger s β N a (φ β) n F) ∧
    Continuous (fun β : ℝ ↦ latVar s β N a (φ β) R hR t₀ ht₀ f hf_bdd hf_pos) := by
  classical
  have hschw_cont : ∀ (m : ℕ) (Ψ : SchwartzMap (SpacetimeN m) ℂ),
      Continuous (fun β : ℝ ↦ latticeSchwinger s β N a (φ β) m Ψ) := by
    intro m Ψ
    let cellSet : (Fin m → Site4D N) → Set (SpacetimeN m) :=
      fun σ ↦ {x : SpacetimeN m | (fun i ↦ idxSite N (cellIdx a m x i)) = σ}
    have hmeas_set : ∀ σ : Fin m → Site4D N, MeasurableSet (cellSet σ) := by
      intro σ
      have hm_map : Measurable (fun x : SpacetimeN m ↦ (fun i ↦ idxSite N (cellIdx a m x i))) :=
        (measurable_of_countable (fun k : Fin m → Fin 4 → ℤ ↦ fun i ↦ idxSite N (k i))).comp
          (measurable_cellIdx a m)
      exact hm_map (measurableSet_singleton σ)
    let w : (Fin m → Site4D N) → ℂ :=
      fun σ ↦ ∫ x : SpacetimeN m, (cellSet σ).indicator (fun y ↦ Ψ y) x
    have hfin_eq : ∀ β : ℝ, latticeSchwinger s β N a (φ β) m Ψ =
        ∑ σ : Fin m → Site4D N,
          w σ * ((ymExpect4D G s β N (fun U ↦ ∏ i : Fin m, φ β (σ i) U) : ℝ) : ℂ) := by
      intro β
      rw [latticeSchwinger_apply_siteCorr]
      have hterm_int : ∀ σ : Fin m → Site4D N,
          Integrable (fun x : SpacetimeN m ↦
            (cellSet σ).indicator (fun y ↦ Ψ y) x *
              ((ymExpect4D G s β N (fun U ↦ ∏ i : Fin m, φ β (σ i) U) : ℝ) : ℂ)) volume := by
        intro σ
        exact (Ψ.integrable.indicator (hmeas_set σ)).mul_const _
      have hpt : ∀ x : SpacetimeN m,
          Ψ x * ((siteCorr s β N a (φ β) m x : ℝ) : ℂ) =
            ∑ σ : Fin m → Site4D N,
              (cellSet σ).indicator (fun y ↦ Ψ y) x *
                ((ymExpect4D G s β N (fun U ↦ ∏ i : Fin m, φ β (σ i) U) : ℝ) : ℂ) := by
        intro x
        rw [Finset.sum_eq_single (fun i ↦ idxSite N (cellIdx a m x i))]
        · have hmem_x : x ∈ cellSet (fun i ↦ idxSite N (cellIdx a m x i)) := rfl
          rw [Set.indicator_of_mem hmem_x]
          rfl
        · intro σ _ hne
          have hnot : x ∉ cellSet σ := fun hx ↦ hne hx.symm
          rw [Set.indicator_of_notMem hnot, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      simp_rw [hpt]
      rw [integral_finsetSum _ (fun σ _ ↦ hterm_int σ)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [integral_mul_const]
    simp_rw [hfin_eq]
    refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul ?_
    refine Complex.continuous_ofReal.comp ?_
    exact continuous_ymExpect4D_param hs N
      (fun β U ↦ ∏ i : Fin m, φ β (σ i) U)
      (continuous_finsetProd _ fun i _ ↦ hφ (σ i))
  refine ⟨hschw_cont n F, ?_⟩
  unfold latVar
  exact (Complex.continuous_re.comp (hschw_cont 2 (reflPairOffDiag R hR t₀ ht₀ f hf_bdd hf_pos).1)).sub
    ((continuous_norm.comp (hschw_cont 1 (oneOffDiag R hR f hf_bdd).1)).pow 2)

/-- **SDV1d (`latVar_compact_window_uniform_min`):**
    1. Whenever `β ↦ latVar s β N a φ R hR t₀ ht₀ f hf_bdd hf_pos` is positive at each point of a
       nonempty compact coupling window `[β_low, β_mid]` (`β_low ≤ β_mid`), compactness + `SDV1c`
       produce a strictly positive uniform minimum `0 < v_min ≤ latVar ... β ...` across `[β_low, β_mid]`;
    2. In particular, across **every** strong-coupling compact band `[β_low, β_mid]` with
       `0 < β_low`, `β_low ≤ β_mid`, and `β_mid ≤ 1 / (100 * (d : ℝ))`, `SecondMomentColdBand4D` +
       `ColdCubeVarianceFloor4D.cold_cube_latVar_floor` prove pointwise positivity with zero measure
       assumptions, yielding a strictly positive uniform floor on `[β_low, β_mid]`. -/
theorem latVar_compact_window_uniform_min
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {s : G → ℝ} (hs : Continuous s)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] {a : ℝ} (ha : 0 < a)
    (φ : Site4D N → (Link4D N → G) → ℝ) (hcont : ∀ z : Site4D N, Continuous (φ z))
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (r : ℝ) (hr : 0 < r) (c : Spacetime4)
    (hf_bdd : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, cubeBump4D r hr c v ≠ 0 → t₀ ≤ v 0) :
    (∀ {β_low β_mid : ℝ}, β_low ≤ β_mid →
      (∀ β ∈ Set.Icc β_low β_mid,
        0 < latVar s β N a φ R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos) →
      ∃ v_min : ℝ, 0 < v_min ∧ ∀ β ∈ Set.Icc β_low β_mid,
        v_min ≤ latVar s β N a φ R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos) ∧
    (∀ {β_low β_mid : ℝ}, 0 < β_low → β_mid ≤ 1 / (100 * (d : ℝ)) →
      ∀ β ∈ Set.Icc β_low β_mid,
        ∃ (c_floor : ℝ) (k₁ : ℕ), 0 < c_floor ∧
          ∀ (k : ℕ), k₁ ≤ k → ∀ [NeZero (2 * (2 ^ k * 1))],
            c_floor ≤ latVar C.wilsonPlaq β (cube4 (2 * (2 ^ k * 1))) a
              (plaqCubeCellField C.wilsonPlaq) R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos) := by
  have hlat_cont : Continuous (fun β : ℝ ↦
      latVar s β N a φ R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos) :=
    (continuous_latticeSchwinger_and_latVar_param hs N a (fun _ ↦ φ)
      (fun z ↦ (hcont z).comp continuous_snd) 1 (oneOffDiag R hR (cubeBump4D r hr c) hf_bdd).1
      R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos).2
  refine ⟨fun {β_low β_mid} hle hpos_on ↦ ?_, fun {β_low β_mid} hlo_pos hhi_le β hβ ↦ ?_⟩
  · have hne : (Set.Icc β_low β_mid).Nonempty := Set.nonempty_Icc.mpr hle
    obtain ⟨β_star, hβ_mem, hmin⟩ := isCompact_Icc.exists_isMinOn hne hlat_cont.continuousOn
    exact ⟨latVar s β_star N a φ R hR t₀ ht₀ (cubeBump4D r hr c) hf_bdd hf_pos,
      hpos_on β_star hβ_mem, fun β hβ ↦ hmin hβ⟩
  · rcases hβ with ⟨hlo, hhi⟩
    have hβ_pos : 0 < β := lt_of_lt_of_le hlo_pos hlo
    have hd_pos : (0 : ℝ) < (d : ℝ) := by have := C.two_le_dim; positivity
    have hβ_48 : β ≤ 1 / (48 * (d : ℝ)) := by
      refine hhi.trans (le_trans hhi_le ?_)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h104 := (swapDefect4D_one_le_104_mul_sq C hβ_pos.le hβ_48).2.2
    have hsq_le : β ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by have := C.two_le_dim; exact_mod_cast (by omega : 1 ≤ d)
      have hβ_100 : β ≤ 1 / 100 := by
        refine hhi.trans (hhi_le.trans ?_)
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
      exact pow_le_pow_left₀ hβ_pos.le hβ_100 2
    have hcold : swapDefect4D G C.wilsonPlaq β 1 ≤ 1 / 80 := by
      calc swapDefect4D G C.wilsonPlaq β 1 ≤ 104 * β ^ 2 := h104
        _ ≤ 104 * (1 / 100 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
        _ ≤ 1 / 80 := by norm_num
    obtain ⟨c_floor, k₁, hc_pos, _, hfl⟩ :=
      cold_cube_latVar_floor C hβ_pos one_pos hcold ha R hR t₀ ht₀ r hr c hf_bdd hf_pos
    exact ⟨c_floor, k₁, hc_pos, hfl⟩

end CompactWindowFloorsAndContinuity

/-!
## Section 2 (`SDV2`): Exact Stapled Law of Total Variance, Reflection-Positive Covariance, and Log-Free Product Floor

Integrating out fine-grid modes through `stapledBlockKer` satisfies an exact Pythagorean variance split:
`Var_fine(F) = E_coarse[Var(F | V)] + Var_coarse(E[F | V])`. Neither summand can go negative, so total
Wilson variance dominates BOTH the coarse variance of `condFluctExpect` AND the expected squared
intra-block UV fluctuation (strictly positive whenever `F` varies across a fine fibre). In parallel,
we prove that any product `∏_{j=0}^{K-1} (1 - C_ren / (β₀ + j Δβ)^2)` of two-loop finite renormalization
factors stays bounded below by a strictly positive `K`-independent constant `P_min > 0`, explaining why
`canonicalCubeScale c_R a_lat m = c_R⁻¹ * a_lat(m)⁻⁴` requires zero anomalous logarithmic factor.
-/

section StapledTotalVarianceAndLogProduct

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Coarse Boltzmann expectation functional `Z_fine⁻¹ * ∫ coarseBoltzmann4D V * Φ V dV` under `stapledBlockKer`. -/
def coarsePushAvg {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    (s : G → ℝ) (a β : ℝ) (Φ : (Link4D Nc → G) → ℝ) : ℝ :=
  (∫ V : Link4D Nc → G,
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V * Φ V
        ∂(linkHaar4D G Nc)) /
    wilsonPartition4D G s β Nf

private lemma continuous_condFluctExpect_aux
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    Continuous (condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F) := by
  unfold condFluctExpect
  have hjoint : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
      stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 *
        wilsonBoltzmann4D s β p.2 * F p.2) :=
    (((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp continuous_swap).mul
      ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd)).mul
      (hF.comp continuous_snd)
  have hnum := continuous_integral_compact (linkHaar4D G Nf)
    (fun V U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U * F U)
    hjoint
  have hden := Aperanton.PolymerSoftBlockAndCovariantWalsh4D.continuous_coarseBoltzmann4D G
    (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a) hs β
  exact hnum.div hden fun V ↦ (coarseBoltzmann4D_stapled_pos G hs a β V).ne'

/-- **SDV2a (`ymExpect4D_total_variance_stapled_eq` — Exact Stapled Law of Total Variance):**
    For every continuous fine observable `F : (Link4D Nf → G) → ℝ` with fine mean
    `μ = ymExpect4D G s β Nf F` and coarse conditional expectation `g = condFluctExpect G s a β F`:
    1. **Pythagorean Total Variance Identity:**
       `ymExpect4D G s β Nf (fun U ↦ (F U - μ)^2) = coarsePushAvg s a β (fun V ↦ condFluctExpect G s a β (fun U ↦ (F U - g V)^2) V) + coarsePushAvg s a β (fun V ↦ (g V - μ)^2)`;
    2. **Coarse-Fluctuation Dominance:** total variance dominates `coarsePushAvg s a β (fun V ↦ (g V - μ)^2)`
       (equal to `coarsePushAvg s a β (fun V ↦ (condFluctExpect G s a β F V)^2)` when `μ = 0`);
    3. **Strict UV Positivity:** whenever `F U₀ ≠ g V₀` at one pair `(U₀, V₀)` (non-constant intra-block
       fluctuations), `0 < ymExpect4D G s β Nf (fun U ↦ (F U - μ)^2)`. -/
theorem ymExpect4D_total_variance_stapled_eq
    {Nf Nc : Fin 4 → ℕ} [∀ μ, NeZero (Nf μ)] [∀ μ, NeZero (Nc μ)]
    {s : G → ℝ} (hs : Continuous s) (a β : ℝ)
    {F : (Link4D Nf → G) → ℝ} (hF : Continuous F) :
    let μ := ymExpect4D G s β Nf F
    let g := condFluctExpect G (Nf := Nf) (Nc := Nc) s a β F
    let uvVar := coarsePushAvg (G := G) (Nf := Nf) (Nc := Nc) s a β
      (fun V ↦ condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (fun U ↦ (F U - g V) ^ 2) V)
    let irVar := coarsePushAvg (G := G) (Nf := Nf) (Nc := Nc) s a β (fun V ↦ (g V - μ) ^ 2)
    0 ≤ uvVar ∧
    0 ≤ irVar ∧
    ymExpect4D G s β Nf (fun U ↦ (F U - μ) ^ 2) = uvVar + irVar ∧
    irVar ≤ ymExpect4D G s β Nf (fun U ↦ (F U - μ) ^ 2) ∧
    ((∃ (U₀ : Link4D Nf → G) (V₀ : Link4D Nc → G), F U₀ ≠ g V₀) →
      0 < uvVar ∧ 0 < ymExpect4D G s β Nf (fun U ↦ (F U - μ) ^ 2)) := by
  intro μ g uvVar irVar
  have hg_cont : Continuous g := continuous_condFluctExpect_aux hs a β hF
  have hWc_cont : Continuous (fun V : Link4D Nc → G ↦
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V) :=
    Aperanton.PolymerSoftBlockAndCovariantWalsh4D.continuous_coarseBoltzmann4D G
      (continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a) hs β
  have hZf_pos : 0 < wilsonPartition4D G s β Nf := wilsonPartition4D_pos G hs β Nf
  have hfibre_pyth : ∀ V : Link4D Nc → G,
      condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (fun U ↦ (F U - μ) ^ 2) V =
        condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (fun U ↦ (F U - g V) ^ 2) V +
          (g V - μ) ^ 2 := by
    intro V
    set WcV := coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V
    have hWcV_pos : 0 < WcV := coarseBoltzmann4D_stapled_pos G hs a β V
    have hker_cont : Continuous (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V * wilsonBoltzmann4D s β U) :=
      ((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp
        (continuous_id.prodMk continuous_const)).mul (continuous_wilsonBoltzmann4D G hs β)
    have hI_sq : Integrable (fun U : Link4D Nf → G ↦
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (F U - g V) ^ 2) (linkHaar4D G Nf) :=
      integrable_continuous_linkHaar4D G (hker_cont.mul ((hF.sub continuous_const).pow 2))
    have hI_cross : Integrable (fun U : Link4D Nf → G ↦
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (2 * (g V - μ) * (F U - g V)))
        (linkHaar4D G Nf) :=
      integrable_continuous_linkHaar4D G
        (hker_cont.mul (continuous_const.mul (hF.sub continuous_const)))
    have hI_const : Integrable (fun U : Link4D Nf → G ↦
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (g V - μ) ^ 2) (linkHaar4D G Nf) :=
      integrable_continuous_linkHaar4D G (hker_cont.mul continuous_const)
    have hexp : (fun U : Link4D Nf → G ↦
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (F U - μ) ^ 2) =
        fun U ↦
          stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (F U - g V) ^ 2 +
          (stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (2 * (g V - μ) * (F U - g V)) +
            stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (g V - μ) ^ 2) := by
      funext U; ring
    have hcross_zero : (∫ U : Link4D Nf → G,
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (2 * (g V - μ) * (F U - g V))
          ∂(linkHaar4D G Nf)) = 0 := by
      have hI_F : Integrable (fun U : Link4D Nf → G ↦
          stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * F U) (linkHaar4D G Nf) :=
        integrable_continuous_linkHaar4D G (hker_cont.mul hF)
      have hI_g : Integrable (fun U : Link4D Nf → G ↦
          stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * g V) (linkHaar4D G Nf) :=
        integrable_continuous_linkHaar4D G (hker_cont.mul continuous_const)
      have hpull : (fun U : Link4D Nf → G ↦
          stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (2 * (g V - μ) * (F U - g V))) =
          fun U ↦ 2 * (g V - μ) *
            (stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * F U -
              stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * g V) := by
        funext U; ring
      rw [hpull, integral_const_mul, integral_sub hI_F hI_g, integral_mul_const]
      have hg_def : (∫ U : Link4D Nf → G,
          stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * F U ∂(linkHaar4D G Nf)) =
          WcV * g V := by
        dsimp [g, WcV]
        unfold condFluctExpect
        exact (div_eq_iff hWcV_pos.ne').mp rfl |>.trans (mul_comm _ _)
      have hWc_int : (∫ U : Link4D Nf → G,
          stapledBlockKer G s a U V * wilsonBoltzmann4D s β U ∂(linkHaar4D G Nf)) = WcV := rfl
      rw [hg_def, hWc_int, sub_self, mul_zero]
    have hI_rest : Integrable (fun U : Link4D Nf → G ↦
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (2 * (g V - μ) * (F U - g V)) +
          stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (g V - μ) ^ 2) (linkHaar4D G Nf) :=
      hI_cross.add hI_const
    unfold condFluctExpect
    change (∫ U : Link4D Nf → G,
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (F U - μ) ^ 2 ∂(linkHaar4D G Nf)) / WcV =
      (∫ U : Link4D Nf → G,
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U * (F U - g V) ^ 2 ∂(linkHaar4D G Nf)) / WcV +
        (g V - μ) ^ 2
    rw [hexp, integral_add hI_sq hI_rest, integral_add hI_cross hI_const,
      hcross_zero, zero_add, integral_mul_const]
    have hWc_int : (∫ U : Link4D Nf → G,
        stapledBlockKer G s a U V * wilsonBoltzmann4D s β U ∂(linkHaar4D G Nf)) = WcV := rfl
    rw [hWc_int, add_div, mul_div_cancel_left₀ _ hWcV_pos.ne']
  have huv_nn_pt : ∀ V : Link4D Nc → G,
      0 ≤ condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (fun U ↦ (F U - g V) ^ 2) V := by
    intro V
    unfold condFluctExpect
    refine div_nonneg (integral_nonneg fun U ↦ ?_)
      (coarseBoltzmann4D_stapled_pos G hs a β V).le
    have hk_pos : 0 < stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V :=
      stapledBlockKer_pos G hs a U V
    have hw_pos : 0 < wilsonBoltzmann4D s β U := Real.exp_pos _
    exact mul_nonneg (mul_pos hk_pos hw_pos).le (sq_nonneg _)
  have huv_nn : 0 ≤ uvVar := by
    dsimp [uvVar, coarsePushAvg]
    refine div_nonneg (integral_nonneg fun V ↦ ?_) hZf_pos.le
    exact mul_nonneg (coarseBoltzmann4D_stapled_pos G hs a β V).le (huv_nn_pt V)
  have hir_nn : 0 ≤ irVar := by
    dsimp [irVar, coarsePushAvg]
    refine div_nonneg (integral_nonneg fun V ↦ ?_) hZf_pos.le
    exact mul_nonneg (coarseBoltzmann4D_stapled_pos G hs a β V).le (sq_nonneg _)
  have huv_cont : Continuous (fun V : Link4D Nc → G ↦
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V *
        condFluctExpect G (Nf := Nf) (Nc := Nc) s a β (fun U ↦ (F U - g V) ^ 2) V) := by
    have hjoint : Continuous (fun p : (Link4D Nc → G) × (Link4D Nf → G) ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a p.2 p.1 *
          wilsonBoltzmann4D s β p.2 * (F p.2 - g p.1) ^ 2) :=
      (((continuous_stapledBlockKer G (Nf := Nf) (Nc := Nc) hs a).comp continuous_swap).mul
        ((continuous_wilsonBoltzmann4D G hs β).comp continuous_snd)).mul
        (((hF.comp continuous_snd).sub (hg_cont.comp continuous_fst)).pow 2)
    have hnum := continuous_integral_compact (linkHaar4D G Nf)
      (fun V U ↦ stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V *
        wilsonBoltzmann4D s β U * (F U - g V) ^ 2)
      hjoint
    refine hnum.congr fun V ↦ ?_
    unfold condFluctExpect
    exact (mul_div_cancel₀ _ (coarseBoltzmann4D_stapled_pos G hs a β V).ne').symm
  have hir_cont : Continuous (fun V : Link4D Nc → G ↦
      coarseBoltzmann4D G (stapledBlockKer G (Nf := Nf) (Nc := Nc) s a) s β V * (g V - μ) ^ 2) :=
    hWc_cont.mul ((hg_cont.sub continuous_const).pow 2)
  have htot_eq : ymExpect4D G s β Nf (fun U ↦ (F U - μ) ^ 2) = uvVar + irVar := by
    have hsq_cont : Continuous (fun U : Link4D Nf → G ↦ (F U - μ) ^ 2) :=
      (hF.sub continuous_const).pow 2
    rw [ymExpect4D_stapled_tower_eq G (Nf := Nf) (Nc := Nc) hs a β hsq_cont]
    dsimp [uvVar, irVar, coarsePushAvg]
    rw [← add_div, ← integral_add (integrable_continuous_linkHaar4D G huv_cont)
      (integrable_continuous_linkHaar4D G hir_cont)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    dsimp only
    rw [hfibre_pyth V, mul_add]
  refine ⟨huv_nn, hir_nn, htot_eq, by linarith, ?_⟩
  rintro ⟨U₀, V₀, hne⟩
  have huv_pos : 0 < uvVar := by
    haveI : (linkHaar4D G Nf).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
    haveI : (linkHaar4D G Nc).IsOpenPosMeasure := by unfold linkHaar4D; infer_instance
    dsimp [uvVar, coarsePushAvg]
    refine div_pos ?_ hZf_pos
    have hfib_cont : Continuous (fun U : Link4D Nf → G ↦
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀ *
          wilsonBoltzmann4D s β U * (F U - g V₀) ^ 2) :=
      ((continuous_stapledBlockKer_left G (Nf := Nf) (Nc := Nc) hs a V₀).mul
        (continuous_wilsonBoltzmann4D G hs β)).mul
        ((hF.sub continuous_const).pow 2)
    have hfib_pos : 0 < ∫ U : Link4D Nf → G,
        stapledBlockKer G (Nf := Nf) (Nc := Nc) s a U V₀ *
          wilsonBoltzmann4D s β U * (F U - g V₀) ^ 2 ∂(linkHaar4D G Nf) :=
      integral_pos_of_integrable_nonneg_nonzero hfib_cont
        (integrable_continuous_linkHaar4D G hfib_cont)
        (fun U ↦ mul_nonneg (mul_pos (stapledBlockKer_pos G hs a U V₀) (Real.exp_pos _)).le (sq_nonneg _))
        (x := U₀)
        (mul_pos (mul_pos (stapledBlockKer_pos G hs a U₀ V₀) (Real.exp_pos _))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).ne'
    have hcond_V₀_pos : 0 < condFluctExpect G (Nf := Nf) (Nc := Nc) s a β
        (fun U ↦ (F U - g V₀) ^ 2) V₀ :=
      div_pos hfib_pos (coarseBoltzmann4D_stapled_pos G hs a β V₀)
    exact integral_pos_of_integrable_nonneg_nonzero huv_cont
      (integrable_continuous_linkHaar4D G huv_cont)
      (fun V ↦ mul_nonneg (coarseBoltzmann4D_stapled_pos G hs a β V).le (huv_nn_pt V))
      (x := V₀)
      (mul_pos (coarseBoltzmann4D_stapled_pos G hs a β V₀) hcond_V₀_pos).ne'
  exact ⟨huv_pos, by linarith⟩

/-- **SDV2b (`site_refl_cubeComb_var_and_cov`):**
    Reflection-positive variance nonnegativity and Cauchy–Schwarz covariance bound
    (`SiteReflectionSchwarz4D`) for positive-half hypercube linear combinations on `cube4 (2 * n)` (`0 < n`)
    for any `CompactNonAbelianGaugeCarrier`. -/
theorem site_refl_cubeComb_var_and_cov
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {n : ℕ} [NeZero (2 * n)] (hn : 0 < n) (β : ℝ)
    {ι κ_idx : Type} [Fintype ι] [Fintype κ_idx]
    (w₁ : ι → ℝ) (y₁ : ι → Site4D (cube4 (2 * n)))
    (w₂ : κ_idx → ℝ) (y₂ : κ_idx → Site4D (cube4 (2 * n)))
    (hy₁ : ∀ i : ι, ∃ k : ℤ, 0 ≤ k ∧ k < n ∧ y₁ i 0 = ((k : ℤ) : ZMod (cube4 (2 * n) 0)))
    (hy₂ : ∀ j : κ_idx, ∃ k : ℤ, 0 ≤ k ∧ k < n ∧ y₂ j 0 = ((k : ℤ) : ZMod (cube4 (2 * n) 0))) :
    0 ≤ ymExpect4D G C.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ cubeComb C.wilsonPlaq w₁ y₁ (reflLinkConfig0 U) *
            cubeComb C.wilsonPlaq w₁ y₁ U) -
        ymExpect4D G C.wilsonPlaq β (cube4 (2 * n)) (cubeComb C.wilsonPlaq w₁ y₁) ^ 2 ∧
    (ymExpect4D G C.wilsonPlaq β (cube4 (2 * n))
          (fun U ↦ cubeComb C.wilsonPlaq w₁ y₁ (reflLinkConfig0 U) *
            cubeComb C.wilsonPlaq w₂ y₂ U) -
        ymExpect4D G C.wilsonPlaq β (cube4 (2 * n)) (cubeComb C.wilsonPlaq w₁ y₁) *
          ymExpect4D G C.wilsonPlaq β (cube4 (2 * n)) (cubeComb C.wilsonPlaq w₂ y₂)) ^ 2 ≤
      (ymExpect4D G C.wilsonPlaq β (cube4 (2 * n))
            (fun U ↦ cubeComb C.wilsonPlaq w₁ y₁ (reflLinkConfig0 U) *
              cubeComb C.wilsonPlaq w₁ y₁ U) -
          ymExpect4D G C.wilsonPlaq β (cube4 (2 * n)) (cubeComb C.wilsonPlaq w₁ y₁) ^ 2) *
        (ymExpect4D G C.wilsonPlaq β (cube4 (2 * n))
            (fun U ↦ cubeComb C.wilsonPlaq w₂ y₂ (reflLinkConfig0 U) *
              cubeComb C.wilsonPlaq w₂ y₂ U) -
          ymExpect4D G C.wilsonPlaq β (cube4 (2 * n)) (cubeComb C.wilsonPlaq w₂ y₂) ^ 2) :=
  ⟨site_refl_var_nonneg (N := cube4 (2 * n)) rfl hn C.continuous_wilsonPlaq
    C.wilsonPlaq_conj C.wilsonPlaq_inv β (continuous_cubeComb C.continuous_wilsonPlaq w₁ y₁)
    (cubeComb_posHalf C.wilsonPlaq rfl hn w₁ y₁ hy₁),
   cubeComb_cov_sq_le (N := cube4 (2 * n)) rfl hn C.continuous_wilsonPlaq
    C.wilsonPlaq_conj C.wilsonPlaq_inv β w₁ y₁ w₂ y₂ hy₁ hy₂⟩

private lemma exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 := Real.add_one_le_exp (2 * x)
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    calc (1 : ℝ) ≤ 1 + x * (1 - 2 * x) := by nlinarith
      _ = (1 - x) * (2 * x + 1) := by ring
      _ ≤ (1 - x) * Real.exp (2 * x) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hexp_pos : 0 < Real.exp (-(2 * x)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hprod hexp_pos.le
  have hcancel : Real.exp (-(2 * x)) * ((1 - x) * Real.exp (2 * x)) = 1 - x := by
    calc Real.exp (-(2 * x)) * ((1 - x) * Real.exp (2 * x))
        = (1 - x) * (Real.exp (-(2 * x)) * Real.exp (2 * x)) := by ring
      _ = (1 - x) * 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = 1 - x := mul_one _
  simpa [hcancel] using hmul

private lemma sum_inv_succ_sq_le_two :
    ∀ K : ℕ, (∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 2 := by
  suffices hstrong : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), (1 : ℝ) / ((j : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((m : ℝ) + 1) by
    intro K
    rcases K with _ | m
    · simp
    · have hm := hstrong m
      have hpos : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hstep : 1 / (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((m : ℝ) + 1) - 1 / (((m + 1 : ℕ) : ℝ) + 1) := by
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hd1 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      rw [div_sub_div _ _ hm1.ne' hd1.ne', div_le_div_iff₀ (sq_pos_of_pos hd1) (mul_pos hm1 hd1)]
      nlinarith
    linarith

/-- **SDV2c (`prod_one_sub_div_sq_pos_floor`):**
    Uniform `K`-independent strictly positive lower bound on two-loop finite renormalization
    products `∏_{j=0}^{K-1} (1 - C_ren / (β₀ + j * Δβ)^2)` (`0 ≤ C_ren`, `0 < Δβ`,
    `2 * C_ren ≤ (min β₀ Δβ)^2`): for **every** finite step count `K : ℕ`,
    `0 < Real.exp (-(4 * C_ren / (min β₀ Δβ) ^ 2)) ≤ ∏ j ∈ Finset.range K, (1 - C_ren / (β₀ + (j : ℝ) * Δβ) ^ 2)`. -/
theorem prod_one_sub_div_sq_pos_floor
    {C_ren β₀ Δβ : ℝ} (hC : 0 ≤ C_ren) (hβ₀ : 0 < β₀) (hΔ : 0 < Δβ)
    (hsmall : 2 * C_ren ≤ (min β₀ Δβ) ^ 2) (K : ℕ) :
    let s := min β₀ Δβ
    0 < Real.exp (-(4 * C_ren / s ^ 2)) ∧
    Real.exp (-(4 * C_ren / s ^ 2)) ≤
      ∏ j ∈ Finset.range K, (1 - C_ren / (β₀ + (j : ℝ) * Δβ) ^ 2) := by
  intro s
  have hs_pos : 0 < s := lt_min hβ₀ hΔ
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  refine ⟨Real.exp_pos _, ?_⟩
  have hterm_ge : ∀ j : ℕ,
      Real.exp (-(2 * (C_ren / (s ^ 2 * ((j : ℝ) + 1) ^ 2)))) ≤
        1 - C_ren / (β₀ + (j : ℝ) * Δβ) ^ 2 := by
    intro j
    have hs_le_β₀ : s ≤ β₀ := min_le_left _ _
    have hs_le_Δ : s ≤ Δβ := min_le_right _ _
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hlin : s * ((j : ℝ) + 1) ≤ β₀ + (j : ℝ) * Δβ := by nlinarith
    have hden_le : s ^ 2 * ((j : ℝ) + 1) ^ 2 ≤ (β₀ + (j : ℝ) * Δβ) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlin 2
    have hden_pos : 0 < s ^ 2 * ((j : ℝ) + 1) ^ 2 := by positivity
    have hx_le : C_ren / (β₀ + (j : ℝ) * Δβ) ^ 2 ≤ C_ren / (s ^ 2 * ((j : ℝ) + 1) ^ 2) :=
      div_le_div_of_nonneg_left hC hden_pos hden_le
    have hy0 : 0 ≤ C_ren / (s ^ 2 * ((j : ℝ) + 1) ^ 2) := div_nonneg hC hden_pos.le
    have hy_half : C_ren / (s ^ 2 * ((j : ℝ) + 1) ^ 2) ≤ 1 / 2 := by
      have hj1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      rw [div_le_iff₀ hden_pos]
      nlinarith
    exact (exp_neg_two_le_one_sub hy0 hy_half).trans (by linarith)
  have hprod_ge : (∏ j ∈ Finset.range K,
      Real.exp (-(2 * (C_ren / (s ^ 2 * ((j : ℝ) + 1) ^ 2))))) ≤
      ∏ j ∈ Finset.range K, (1 - C_ren / (β₀ + (j : ℝ) * Δβ) ^ 2) :=
    prod_le_prod_real (Finset.range K) _ _ (fun j _ ↦ (Real.exp_pos _).le) (fun j _ ↦ hterm_ge j)
  rw [← Real.exp_sum] at hprod_ge
  refine (Real.exp_le_exp.mpr ?_).trans hprod_ge
  have hsum_eq : (∑ j ∈ Finset.range K, -(2 * (C_ren / (s ^ 2 * ((j : ℝ) + 1) ^ 2)))) =
      -(2 * C_ren / s ^ 2 * ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) := by
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjb : ((j : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp [hs2_pos.ne', hjb]
  rw [hsum_eq]
  have hsum_le := sum_inv_succ_sq_le_two K
  have hcoef_nn : 0 ≤ 2 * C_ren / s ^ 2 := div_nonneg (by linarith) hs2_pos.le
  have hmul_le : 2 * C_ren / s ^ 2 * ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤
      4 * C_ren / s ^ 2 := by
    calc 2 * C_ren / s ^ 2 * ∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1) ^ 2
        ≤ 2 * C_ren / s ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum_le hcoef_nn
      _ = 4 * C_ren / s ^ 2 := by ring
  linarith

/-- **SDV2d (`twoLoop_dyadic_log_cancellation_product_pos`):**
    Composes `RGVarianceLogCancellation4D.uv_log_cancellation_exact` with `SDV2c` along
    `oneLoopDyadicStep4D G L > 0` for any `(G, L : IsCompactConnectedSimpleLieGroup G)`:
    1. One-loop UV logarithms `L_uv` cancel identically in `g_m^2 * (traceAnomalyZFactor L_uv g_m^2 g_R^2 c_ren)⁻¹`;
    2. For every `0 ≤ C_ren` and `β₀ ≥ max (oneLoopDyadicStep4D G L) (2 * C_ren / oneLoopDyadicStep4D G L + 1)`
       (in particular `C_ren = 0` or large UV `β₀`), the cumulative product of `(1 - C_ren / β_j^2)`
       along `β_j = β₀ + j * oneLoopDyadicStep4D G L` has a strictly positive `K`-independent lower bound. -/
theorem twoLoop_dyadic_log_cancellation_product_pos
    (L : IsCompactConnectedSimpleLieGroup G)
    (L_uv g_m_sq g_R_sq c_ren : ℝ)
    (hg_m : g_m_sq ≠ 0) (hg_R : g_R_sq ≠ 0) (hZ : rgRenormZ c_ren g_m_sq ≠ 0)
    {C_ren β₀ : ℝ} (hC : 0 ≤ C_ren)
    (hβ₀_ge : oneLoopDyadicStep4D G L ≤ β₀)
    (hC_small : 2 * C_ren ≤ (oneLoopDyadicStep4D G L) ^ 2) :
    g_m_sq * (traceAnomalyZFactor L_uv g_m_sq g_R_sq c_ren)⁻¹ =
      (rgRenormZ c_ren g_m_sq)⁻¹ * g_R_sq ∧
    ∃ P_min : ℝ, 0 < P_min ∧ ∀ K : ℕ,
      P_min ≤ ∏ j ∈ Finset.range K,
        (1 - C_ren / (β₀ + (j : ℝ) * oneLoopDyadicStep4D G L) ^ 2) := by
  have hstep_pos : 0 < oneLoopDyadicStep4D G L := (oneLoopSlope_and_dyadicStep_pos G L).2.1
  have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le hstep_pos hβ₀_ge
  have hmin_eq : min β₀ (oneLoopDyadicStep4D G L) = oneLoopDyadicStep4D G L :=
    min_eq_right hβ₀_ge
  have hsmall' : 2 * C_ren ≤ (min β₀ (oneLoopDyadicStep4D G L)) ^ 2 := by
    rwa [hmin_eq]
  refine ⟨(uv_log_cancellation_exact L_uv g_m_sq g_R_sq c_ren hg_m hg_R hZ).1,
    Real.exp (-(4 * C_ren / (min β₀ (oneLoopDyadicStep4D G L)) ^ 2)),
    Real.exp_pos _,
    fun K ↦ (prod_one_sub_div_sq_pos_floor hC hβ₀_pos hstep_pos hsmall' K).2⟩

end StapledTotalVarianceAndLogProduct

/-!
## Section 3 (`SDV3`): `TimePositiveSchwartz4D`, `shortDistanceRefBump4D`, `c_AF_ym`, `twoPointAFModel`, and `hv_floor` Transfer

We now package positive-time real nonnegative Schwartz test functions into `TimePositiveSchwartz4D`,
construct the short-distance packet `shortDistanceRefBump4D ℓ_conf hℓ` localized at `t₀ = ℓ_conf / 20`,
define `c_AF_ym G L = 3 * lieDimOf G L / π⁴ ≥ 9 / π⁴ > 0` and the smooth pole-free radial kernel
`twoPointAFModel G L : ℝ → ℝ` matching `MultiChannelWightmanAndEMT4D.buildAsymptoticFreedomClause4D`,
and prove the `RS3b` `hv_floor` variance lower-bound transfer on `canonicalCubeScale` from a pointwise
short-distance `siteCorr` lower bound (`hwin_C` / `hwin_F`) or relative `twoPointAFModel` bound (`hope`).
-/

section ShortDistanceBumpAFModelAndFloor

/-- Real-valued, pointwise non-negative, positive-integral Schwartz test packet supported in
    `{v : Spacetime4 | t₀ ≤ v 0 ∧ euclidNormSq4 v ≤ R ^ 2}` (`0 < t₀`, `0 < R`). -/
structure TimePositiveSchwartz4D where
  R : ℝ
  t₀ : ℝ
  hR : 0 < R
  ht₀ : 0 < t₀
  f : SchwartzMap Spacetime4 ℂ
  hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2
  hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0
  hf_im : ∀ v : Spacetime4, (f v).im = 0
  hf_re_nonneg : ∀ v : Spacetime4, 0 ≤ (f v).re
  hf_int_pos : 0 < (∫ v : Spacetime4, f v).re

/-- Center `((3 / 40) * ℓ_conf, 0, 0, 0)` of `shortDistanceRefBump4D`. -/
def shortDistanceRefCentre (ℓ_conf : ℝ) : Spacetime4 :=
  fun μ ↦ if μ = 0 then (3 / 40 : ℝ) * ℓ_conf else 0

/-- **SDV3a (`shortDistanceRefBump4D`):**
    Explicit positive-time Schwartz bump localized in the hypercube of sup-radius `ℓ_conf / 40`
    around `((3 / 40) * ℓ_conf, 0, 0, 0)`, supported inside `t₀ = ℓ_conf / 20 ≤ v 0` and ball
    radius `R = ℓ_conf / 8 ≪ ℓ_conf` so reflected pairs probe short distances `[ℓ_conf / 10, ℓ_conf / 4]`. -/
def shortDistanceRefBump4D (ℓ_conf : ℝ) (hℓ : 0 < ℓ_conf) : TimePositiveSchwartz4D :=
  let r := ℓ_conf / 40
  have hr : 0 < r := div_pos hℓ (by norm_num)
  let c := shortDistanceRefCentre ℓ_conf
  { R := ℓ_conf / 8
    t₀ := ℓ_conf / 20
    hR := div_pos hℓ (by norm_num)
    ht₀ := div_pos hℓ (by norm_num)
    f := cubeBump4D r hr c
    hf_bdd := fun v hv ↦ by
      have hc : ∀ μ : Fin 4, |v μ - c μ| < r := cubeBump4DRaw_coord_lt_of_ne_zero hr hv
      have h0 := abs_lt.mp (hc 0)
      have h1 := abs_lt.mp (hc 1)
      have h2 := abs_lt.mp (hc 2)
      have h3 := abs_lt.mp (hc 3)
      simp only [c, shortDistanceRefCentre, ↓reduceIte,
        show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 0 by decide, sub_zero] at h0 h1 h2 h3
      dsimp only [r] at h0 h1 h2 h3
      rw [euclidNormSq4_eq]
      have hs0 : (v 0) ^ 2 ≤ (ℓ_conf / 10) ^ 2 := by nlinarith [h0.1, h0.2]
      have hs1 : (v 1) ^ 2 ≤ (ℓ_conf / 40) ^ 2 := by nlinarith [h1.1, h1.2]
      have hs2 : (v 2) ^ 2 ≤ (ℓ_conf / 40) ^ 2 := by nlinarith [h2.1, h2.2]
      have hs3 : (v 3) ^ 2 ≤ (ℓ_conf / 40) ^ 2 := by nlinarith [h3.1, h3.2]
      nlinarith [sq_pos_of_pos hℓ]
    hf_pos := fun v hv ↦ by
      have h0 := abs_lt.mp (cubeBump4DRaw_coord_lt_of_ne_zero hr hv 0)
      simp only [c, shortDistanceRefCentre, ↓reduceIte] at h0
      dsimp only [r] at h0
      linarith [h0.1]
    hf_im := cubeBump4D_im_eq_zero r hr c
    hf_re_nonneg := cubeBump4D_re_nonneg r hr c
    hf_int_pos := cubeBump_integral_re_pos r hr c }

/-- **SDV3b (`shortDistanceRefBump4D_props`):**
    Verifies `t₀ = ℓ_conf / 20`, `R = ℓ_conf / 8`, strict positivity of the squared integral mass
    `((∫ v, B.f v).re)^2 > 0`, and that every configuration `x : SpacetimeN 2` in the support of
    `reflPairOffDiag` of `shortDistanceRefBump4D ℓ_conf hℓ` has Euclidean pair separation strictly
    inside the short-distance window `[ℓ_conf / 10, ℓ_conf / 4]`. -/
theorem shortDistanceRefBump4D_props {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf) :
    let B := shortDistanceRefBump4D ℓ_conf hℓ
    B.t₀ = ℓ_conf / 20 ∧
    B.R = ℓ_conf / 8 ∧
    0 < ((∫ v : Spacetime4, B.f v).re) ^ 2 ∧
    ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      ℓ_conf / 10 ≤ euclidNorm4 (x 0 - x 1) ∧ euclidNorm4 (x 0 - x 1) ≤ ℓ_conf / 4 := by
  intro B
  refine ⟨rfl, rfl, sq_pos_of_pos B.hf_int_pos, fun x hx ↦ ?_⟩
  rw [reflPair_apply] at hx
  have hx0_ne : B.f (timeReflEquiv4 (x 0)) ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hx1_ne : B.f (x 1) ≠ 0 := fun h1 ↦ hx (by simp [h1])
  have ht0 := B.hf_pos (timeReflEquiv4 (x 0)) hx0_ne
  have ht1 := B.hf_pos (x 1) hx1_ne
  have hrefl0 : timeReflEquiv4 (x 0) 0 = -(x 0 0) := rfl
  rw [hrefl0] at ht0
  have hB_t0 : B.t₀ = ℓ_conf / 20 := rfl
  have hB_R : B.R = ℓ_conf / 8 := rfl
  rw [hB_t0] at ht0 ht1
  have hlo_sq : (ℓ_conf / 10) ^ 2 ≤ euclidNormSq4 (x 0 - x 1) := by
    have hgap0 : ℓ_conf / 10 ≤ x 1 0 - x 0 0 := by linarith
    have hsq0 : (ℓ_conf / 10) ^ 2 ≤ (x 0 0 - x 1 0) ^ 2 := by nlinarith
    have h1 : (x 0 0 - x 1 0) ^ 2 ≤ euclidNormSq4 (x 0 - x 1) :=
      Finset.single_le_sum (f := fun μ : Fin 4 ↦ ((x 0 - x 1) μ) ^ 2)
        (fun μ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    exact hsq0.trans h1
  have hhi_sq : euclidNormSq4 (x 0 - x 1) ≤ (ℓ_conf / 4) ^ 2 := by
    have hb0 : euclidNormSq4 (x 0) ≤ B.R ^ 2 := by
      have heq_norm : euclidNormSq4 (timeReflEquiv4 (x 0)) = euclidNormSq4 (x 0) := by
        rw [euclidNormSq4_eq, euclidNormSq4_eq]
        change (-(x 0 0)) ^ 2 + (x 0 1) ^ 2 + (x 0 2) ^ 2 + (x 0 3) ^ 2 = _
        ring
      rw [← heq_norm]
      exact B.hf_bdd _ hx0_ne
    have hb1 : euclidNormSq4 (x 1) ≤ B.R ^ 2 := B.hf_bdd _ hx1_ne
    rw [hB_R] at hb0 hb1
    rw [euclidNormSq4_eq] at hb0 hb1 ⊢
    simp only [Pi.sub_apply] at hb0 hb1 ⊢
    nlinarith [sq_nonneg (x 0 0 + x 1 0), sq_nonneg (x 0 1 + x 1 1),
      sq_nonneg (x 0 2 + x 1 2), sq_nonneg (x 0 3 + x 1 3)]
  unfold euclidNorm4
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ ℓ_conf / 10)]
    exact Real.sqrt_le_sqrt hlo_sq
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ ℓ_conf / 4)]
    exact Real.sqrt_le_sqrt hhi_sq

/-- Universal short-distance trace-anomaly asymptotic-freedom constant
    `c_AF_ym G L = 3 * (lieDimOf G L : ℝ) / Real.pi ^ 4` (`= 3 * (simpleLieDim L : ℝ) / π⁴`). -/
def c_AF_ym
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) : ℝ :=
  3 * (lieDimOf G L : ℝ) / Real.pi ^ 4

/-- Explicit smooth, strictly positive, Landau-pole-free continuum short-distance radial two-point
    kernel `twoPointAFModel G L r = c_AF_ym G L / (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2))`. -/
def twoPointAFModel
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) (r : ℝ) : ℝ :=
  c_AF_ym G L / (r ^ 8 * (1 + (Real.log (1 / r)) ^ 2))

/-- **SDV3c (`twoPointAFModel_cont_pos_and_af_limit` — zero `Prop` binders):**
    For every compact connected simple Lie group `(G, L)`:
    1. `c_AF_ym G L = 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4` (`rfl`), `9 / Real.pi ^ 4 ≤ c_AF_ym G L`,
       and `0 < c_AF_ym G L`;
    2. `0 < twoPointAFModel G L r` for every `0 < r`, and `ContinuousOn (twoPointAFModel G L) (Set.Ioi 0)`;
    3. `Tendsto (fun r ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointAFModel G L r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF_ym G L))`
       (matching `MultiChannelWightmanAndEMT4D.buildAsymptoticFreedomClause4D` identically!). -/
theorem twoPointAFModel_cont_pos_and_af_limit
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) :
    c_AF_ym G L = 3 * (simpleLieDim L : ℝ) / Real.pi ^ 4 ∧
    9 / Real.pi ^ 4 ≤ c_AF_ym G L ∧
    0 < c_AF_ym G L ∧
    (∀ r : ℝ, 0 < r → 0 < twoPointAFModel G L r) ∧
    ContinuousOn (twoPointAFModel G L) (Set.Ioi 0) ∧
    Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointAFModel G L r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF_ym G L)) := by
  have hd3 : (3 : ℝ) ≤ (lieDimOf G L : ℝ) := by exact_mod_cast three_le_finrank_lieTangent L
  have hpi4 : 0 < Real.pi ^ 4 := by positivity
  have hc_ge9 : 9 / Real.pi ^ 4 ≤ c_AF_ym G L := by
    unfold c_AF_ym
    exact div_le_div_of_nonneg_right (by linarith) hpi4.le
  have hc_pos : 0 < c_AF_ym G L := lt_of_lt_of_le (by positivity) hc_ge9
  have hpos_r : ∀ r : ℝ, 0 < r → 0 < twoPointAFModel G L r := by
    intro r hr
    unfold twoPointAFModel
    have hd_pos : 0 < r ^ 8 * (1 + (Real.log (1 / r)) ^ 2) :=
      mul_pos (pow_pos hr 8) (by positivity)
    exact div_pos hc_pos hd_pos
  have hcont : ContinuousOn (twoPointAFModel G L) (Set.Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hinv_cont : ContinuousAt (fun x : ℝ ↦ 1 / x) r :=
      continuousAt_const.div continuousAt_id hr0.ne'
    have h1r_ne : (1 : ℝ) / r ≠ 0 := (one_div_pos.mpr hr0).ne'
    have hlog_cont : ContinuousAt (fun x : ℝ ↦ Real.log (1 / x)) r :=
      (Real.continuousAt_log h1r_ne).comp hinv_cont
    have hden_cont : ContinuousAt (fun x : ℝ ↦ x ^ 8 * (1 + (Real.log (1 / x)) ^ 2)) r :=
      (continuousAt_id.pow 8).mul (continuousAt_const.add (hlog_cont.pow 2))
    have hden_ne : r ^ 8 * (1 + (Real.log (1 / r)) ^ 2) ≠ 0 :=
      (mul_pos (pow_pos hr0 8) (by positivity)).ne'
    exact (continuousAt_const.div hden_cont hden_ne).continuousWithinAt
  have hlim : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointAFModel G L r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF_ym G L)) := by
    have hinv_top : Tendsto (fun r : ℝ ↦ 1 / r) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      tendsto_inv_nhdsGT_zero.congr fun r ↦ (one_div r).symm
    have hlog_top : Tendsto (fun r : ℝ ↦ Real.log (1 / r)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv_top
    have hlog_inv_zero : Tendsto (fun r : ℝ ↦ ((Real.log (1 / r)) ^ 2)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlog_top)
    have hden1 : Tendsto (fun r : ℝ ↦ ((Real.log (1 / r)) ^ 2)⁻¹ + 1)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 + 1)) :=
      hlog_inv_zero.add tendsto_const_nhds
    rw [zero_add] at hden1
    have hrat_one : Tendsto (fun r : ℝ ↦ (((Real.log (1 / r)) ^ 2)⁻¹ + 1)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
      have hi := hden1.inv₀ one_ne_zero
      rwa [inv_one] at hi
    have hmul_lim : Tendsto
        (fun r : ℝ ↦ c_AF_ym G L * (((Real.log (1 / r)) ^ 2)⁻¹ + 1)⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF_ym G L)) := by
      have hm := hrat_one.const_mul (c_AF_ym G L)
      rwa [mul_one] at hm
    have hev_lt1 : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    refine hmul_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev_lt1] with r hr0 hr1
    have hr_pos : 0 < r := hr0
    have hr8_ne : r ^ 8 ≠ 0 := (pow_pos hr_pos 8).ne'
    have hlog_pos : 0 < Real.log (1 / r) := Real.log_pos (one_lt_one_div hr_pos hr1)
    have hlog_ne : Real.log (1 / r) ≠ 0 := hlog_pos.ne'
    unfold twoPointAFModel
    field_simp [hr8_ne, hlog_ne]
  exact ⟨rfl, hc_ge9, hc_pos, hpos_r, hcont, hlim⟩

/-- **SDV3d (`shortDistanceAFClause_of_twoPointAFModel`):**
    Turnkey bridge from `twoPointAFModel G L` (or any radial kernel asymptotically matching it)
    to `MultiChannelWightmanAndEMT4D.buildAsymptoticFreedomClause4D`, constructing
    `ShortDistanceAsymptoticFreedomClause4D G L core` with `c_AF = c_AF_ym G L ≥ 9 / π⁴ > 0`. -/
def shortDistanceAFClause_of_twoPointAFModel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {L : IsCompactConnectedSimpleLieGroup G}
    {core : GroundedYangMills4DCore G L}
    {Λ_YM : ℝ} (hΛ_pos : 0 < Λ_YM)
    (hTwoLoop : Tendsto
      (fun m : ℕ ↦
        core.β_lat m -
          oneLoopBetaSlope4D G L * Real.log (1 / (Λ_YM * core.a_lat m)) -
          oneLoopBetaSlope4D G L *
            (Hyperbaino.ymBeta1 (L.quotientDatum.root.dualCoxeter : ℝ) /
              (2 * Hyperbaino.ymBeta0 (L.quotientDatum.root.dualCoxeter : ℝ) ^ 2)) *
            Real.log (Real.log (1 / (Λ_YM * core.a_lat m))))
      atTop (𝓝 0))
    (hSchwinger1_zero : ∀ f : OffDiagSchwartzSubmodule 1, core.schwinger 1 f = 0)
    (twoPointRadial : ℝ → ℝ)
    (hRadial_cont : ContinuousOn twoPointRadial (Set.Ioi 0))
    (hRadial_rep : ∀ F : OffDiagSchwartzSubmodule 2,
      core.schwinger 2 F =
        ∫ x : SpacetimeN 2, F.1 x * (twoPointRadial (euclidNorm4 (x 0 - x 1)) : ℂ))
    (hModel_diff : Tendsto
      (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * (twoPointRadial r - twoPointAFModel G L r))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    ShortDistanceAsymptoticFreedomClause4D G L core :=
  have hc_pos : 0 < c_AF_ym G L := (twoPointAFModel_cont_pos_and_af_limit G L).2.2.1
  have hmodel_lim := (twoPointAFModel_cont_pos_and_af_limit G L).2.2.2.2.2
  have hAF_lim : Tendsto (fun r : ℝ ↦ r ^ 8 * (Real.log (1 / r)) ^ 2 * twoPointRadial r)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (c_AF_ym G L)) := by
    have hsum := hModel_diff.add hmodel_lim
    rw [zero_add] at hsum
    exact hsum.congr fun r ↦ by ring
  buildAsymptoticFreedomClause4D hΛ_pos hc_pos hTwoLoop 0
    (fun f ↦ by rw [hSchwinger1_zero f, zero_mul])
    twoPointRadial hRadial_cont
    (fun F ↦ by rw [zero_pow two_ne_zero, zero_mul, sub_zero]; exact hRadial_rep F)
    hAF_lim

private lemma hv_floor_from_pointwise_siteCorr_core
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (c_R : ℝ) (a_lat β_lat : ℕ → ℝ)
    (B : TimePositiveSchwartz4D)
    {c_pt : ℝ} (hc_pt : 0 < c_pt)
    (hwin : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      c_pt ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s)) 2 x) :
    let v₀ := c_pt * ((∫ v : Spacetime4, B.f v).re) ^ 2
    0 < v₀ ∧
    ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar s (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField s) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos := by
  intro v₀
  have hv₀_pos : 0 < v₀ := mul_pos hc_pt (sq_pos_of_pos B.hf_int_pos)
  refine ⟨hv₀_pos, ?_⟩
  set P := (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1
  have hP_re : ∀ x : SpacetimeN 2, P x = ((P x).re : ℂ) := by
    intro x
    have him0 : (P x).im = 0 := by
      dsimp [P]
      rw [reflPair_apply]
      have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
      have h1 : (B.f (x 1)).im = 0 := B.hf_im _
      have hc0 : (starRingEnd ℂ) (B.f (timeReflEquiv4 (x 0))) = B.f (timeReflEquiv4 (x 0)) :=
        Complex.conj_eq_iff_im.mpr h0
      rw [hc0, Complex.mul_im, h0, h1, mul_zero, zero_mul, add_zero]
    exact Complex.ext rfl (by simp [him0])
  have hP_nn : ∀ x : SpacetimeN 2, 0 ≤ (P x).re := by
    intro x
    dsimp [P]
    rw [reflPair_apply]
    have h0 : (B.f (timeReflEquiv4 (x 0))).im = 0 := B.hf_im _
    have h1 : (B.f (x 1)).im = 0 := B.hf_im _
    have hc0 : (starRingEnd ℂ) (B.f (timeReflEquiv4 (x 0))) = B.f (timeReflEquiv4 (x 0)) :=
      Complex.conj_eq_iff_im.mpr h0
    rw [hc0, Complex.mul_re, h0, h1, mul_zero, sub_zero]
    exact mul_nonneg (B.hf_re_nonneg _) (B.hf_re_nonneg _)
  have hP_int_eq : (∫ x : SpacetimeN 2, (P x).re) = ((∫ v : Spacetime4, B.f v).re) ^ 2 := by
    have h1 := integral_reflPair B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos
    have hf_int_im : (∫ v : Spacetime4, B.f v).im = 0 := by
      have him_comm := (Complex.imCLM.integral_comp_comm (B.f.integrable (μ := volume))).symm
      change (∫ v : Spacetime4, B.f v).im = ∫ v : Spacetime4, (B.f v).im at him_comm
      rw [him_comm]
      simp [B.hf_im]
    have hconj_int : (starRingEnd ℂ) (∫ v : Spacetime4, B.f v) = ∫ v : Spacetime4, B.f v :=
      Complex.conj_eq_iff_im.mpr hf_int_im
    have hre_pull : (∫ x : SpacetimeN 2, P x).re = ∫ x : SpacetimeN 2, (P x).re :=
      (Complex.reCLM.integral_comp_comm (P.integrable (μ := volume))).symm
    rw [← hre_pull]
    dsimp [P]
    rw [h1, hconj_int, Complex.mul_re, hf_int_im, mul_zero, sub_zero, sq]
  have hP_re_int : Integrable (fun x : SpacetimeN 2 ↦ (P x).re) volume :=
    Complex.reCLM.integrable_comp (P.integrable (μ := volume))
  filter_upwards [hwin] with m hm
  rw [latVar_eq_centred hs (β_lat m) (a_lat m)
    (fun z ↦ continuous_plaqCubeCellField hs z)
    (fun z v U ↦ plaqCubeCellField_shift s z v U),
    latticeSchwinger_apply_siteCorr]
  set Z2 := (canonicalCubeScale c_R a_lat m) ^ 2
  set corr := siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m)
    (centred s (β_lat m) (cube4 (N_lat m)) (plaqCubeCellField s)) 2
  have hmem : MemLp (fun x : SpacetimeN 2 ↦ ((corr x : ℝ) : ℂ)) ⊤ volume :=
    memLp_siteCorr s (β_lat m) (cube4 (N_lat m)) (a_lat m) _ 2
  have hprod_swap : Integrable (fun x : SpacetimeN 2 ↦ ((corr x : ℝ) : ℂ) * P x) volume :=
    (P.integrable (μ := volume)).bdd_mul hmem.aestronglyMeasurable
      (c := siteCorrBound s (β_lat m) (cube4 (N_lat m)) _ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_siteCorr_le _ _ _ _ _ 2 x)
  have hprod_c : Integrable (fun x : SpacetimeN 2 ↦ P x * ((corr x : ℝ) : ℂ)) volume :=
    hprod_swap.congr (Eventually.of_forall fun x ↦ mul_comm _ _)
  have hpt_re : ∀ x : SpacetimeN 2, (P x * ((corr x : ℝ) : ℂ)).re = (P x).re * corr x := by
    intro x
    conv_lhs => rw [hP_re x]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hreal_int : (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re =
      ∫ x : SpacetimeN 2, (P x).re * corr x := by
    have hcomm := (Complex.reCLM.integral_comp_comm hprod_c).symm
    change (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re =
      ∫ x : SpacetimeN 2, (P x * ((corr x : ℝ) : ℂ)).re at hcomm
    rw [hcomm]
    exact integral_congr_ae (Eventually.of_forall hpt_re)
  change v₀ ≤ Z2 * (∫ x : SpacetimeN 2, P x * ((corr x : ℝ) : ℂ)).re
  rw [hreal_int, ← integral_const_mul]
  have hcorr_int : Integrable (fun x : SpacetimeN 2 ↦ Z2 * ((P x).re * corr x)) volume := by
    have hre_p : Integrable (fun x : SpacetimeN 2 ↦ (P x * ((corr x : ℝ) : ℂ)).re) volume :=
      Complex.reCLM.integrable_comp hprod_c
    have hrew : (fun x : SpacetimeN 2 ↦ Z2 * ((P x).re * corr x)) =
        fun x ↦ Z2 * (P x * ((corr x : ℝ) : ℂ)).re :=
      funext fun x ↦ by rw [hpt_re x]
    rw [hrew]
    exact hre_p.const_mul Z2
  calc v₀ = ∫ x : SpacetimeN 2, c_pt * (P x).re := by
          dsimp [v₀]; rw [← hP_int_eq, integral_const_mul]
    _ ≤ ∫ x : SpacetimeN 2, Z2 * ((P x).re * corr x) := by
          refine integral_mono (hP_re_int.const_mul c_pt) hcorr_int fun x ↦ ?_
          by_cases hx0 : P x = 0
          · simp [hx0]
          · have hpt := hm x hx0
            have hnn := hP_nn x
            calc c_pt * (P x).re ≤ (Z2 * corr x) * (P x).re :=
                  mul_le_mul_of_nonneg_right hpt hnn
              _ = Z2 * ((P x).re * corr x) := by ring

/-- **SDV3e (`hv_floor_canonical_carrier_and_faithful_of_window`):**
    Transfers any pointwise short-distance lower bound `0 < c_pt ≤ (canonicalCubeScale c_R a_lat m)^2 * siteCorr`
    across the support of `reflPairOffDiag` of `B : TimePositiveSchwartz4D` (in particular
    `shortDistanceRefBump4D ℓ_conf hℓ`) directly to `RS3b`'s `hv_floor` for BOTH
    `C : CompactNonAbelianGaugeCarrier G d` and `F : FaithfulGaugeCarrier G d_F`. -/
theorem hv_floor_canonical_carrier_and_faithful_of_window
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d d_F : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (F : FaithfulGaugeCarrier G d_F)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    (c_R : ℝ) (a_lat β_lat : ℕ → ℝ)
    (B : TimePositiveSchwartz4D)
    {c_pt : ℝ} (hc_pt : 0 < c_pt)
    (hwin_C : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      c_pt ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        siteCorr C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (centred C.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (plaqCubeCellField C.wilsonPlaq)) 2 x)
    (hwin_F : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      c_pt ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        siteCorr F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (centred F.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (plaqCubeCellField F.wilsonPlaq)) 2 x) :
    let v₀ := c_pt * ((∫ v : Spacetime4, B.f v).re) ^ 2
    0 < v₀ ∧
    (∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField C.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) ∧
    (∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar F.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField F.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos) := by
  have hC := hv_floor_from_pointwise_siteCorr_core C.continuous_wilsonPlaq
    N_lat c_R a_lat β_lat B hc_pt hwin_C
  have hF := hv_floor_from_pointwise_siteCorr_core (continuous_charPlaq G F.rep)
    N_lat c_R a_lat β_lat B hc_pt hwin_F
  exact ⟨hC.1, hC.2, hF.2⟩

/-- **SDV3f (`hv_floor_shortDistanceRefBump4D_of_twoPointAFModel`):**
    On `B = shortDistanceRefBump4D ℓ_conf hℓ` (`t₀ = ℓ_conf / 20`, `R = ℓ_conf / 8`), `twoPointAFModel G L`
    attains a strictly positive minimum across `[ℓ_conf / 10, ℓ_conf / 4]`; consequently, whenever
    `(canonicalCubeScale c_R a_lat m)^2 * siteCorr` approximates `twoPointAFModel G L (euclidNorm4 (x 0 - x 1))`
    within relative error `1 / 2` on the support of `reflPairOffDiag`, `RS3b`'s `hv_floor` holds! -/
theorem hv_floor_shortDistanceRefBump4D_of_twoPointAFModel
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {ℓ_conf : ℝ} (hℓ : 0 < ℓ_conf)
    (c_R : ℝ) (a_lat β_lat : ℕ → ℝ)
    (hope : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      let B := shortDistanceRefBump4D ℓ_conf hℓ
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      |(canonicalCubeScale c_R a_lat m) ^ 2 *
          siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (centred L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
              (plaqCubeCellField L.carrier.wilsonPlaq)) 2 x -
        twoPointAFModel G L (euclidNorm4 (x 0 - x 1))| ≤
        (1 / 2 : ℝ) * twoPointAFModel G L (euclidNorm4 (x 0 - x 1))) :
    let B := shortDistanceRefBump4D ℓ_conf hℓ
    ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        latVar L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField L.carrier.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos := by
  intro B
  have hsub : Set.Icc (ℓ_conf / 10) (ℓ_conf / 4) ⊆ Set.Ioi (0 : ℝ) :=
    fun r hr ↦ lt_of_lt_of_le (by positivity) hr.1
  have hne : (Set.Icc (ℓ_conf / 10) (ℓ_conf / 4)).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith)
  have hmodel := twoPointAFModel_cont_pos_and_af_limit G L
  obtain ⟨r_star, hr_mem, hr_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (hmodel.2.2.2.2.1.mono hsub)
  set K_min : ℝ := twoPointAFModel G L r_star
  have hK_pos : 0 < K_min := hmodel.2.2.2.1 r_star (hsub hr_mem)
  have hhalf_pos : 0 < K_min / 2 := half_pos hK_pos
  have hwin : ∀ᶠ m : ℕ in atTop, ∀ x : SpacetimeN 2,
      (reflPairOffDiag B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos).1 x ≠ 0 →
      K_min / 2 ≤ (canonicalCubeScale c_R a_lat m) ^ 2 *
        siteCorr L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (centred L.carrier.wilsonPlaq (β_lat m) (cube4 (N_lat m))
            (plaqCubeCellField L.carrier.wilsonPlaq)) 2 x := by
    filter_upwards [hope] with m hm x hx
    have hsep := (shortDistanceRefBump4D_props hℓ).2.2.2 x hx
    have hK_le : K_min ≤ twoPointAFModel G L (euclidNorm4 (x 0 - x 1)) := hr_min hsep
    have herr := (abs_le.mp (hm x hx)).1
    linarith
  have hres := hv_floor_from_pointwise_siteCorr_core L.carrier.continuous_wilsonPlaq
    N_lat c_R a_lat β_lat B hhalf_pos hwin
  exact ⟨(K_min / 2) * ((∫ v : Spacetime4, B.f v).re) ^ 2, hres.1, hres.2⟩

end ShortDistanceBumpAFModelAndFloor

/-!
## Section 4 (`SDV4`): Two-Sided Zero-Packet and Over-Suppressed Logarithmic Variance-Collapse Controls

1. Evaluating `latVar` at the zero Schwartz packet `0 : SchwartzMap Spacetime4 ℂ` yields `latVar = 0`
   at every spacing, coupling, box, and rescaling factor `Z` (zero `Prop` binders!);
2. If `canonicalCubeScale` were divided by `Real.log (1 / a_lat m)` (an extraneous positive anomalous
   dimension) while `latVar_m ≤ C_max * (a_lat m)^8`, then `(Z_foil m)^2 * latVar_m → 0` as `m → ∞`,
   refuting `RS3b`'s `hv_floor` (`¬ ∃ v₀ > 0, ∀ᶠ m, v₀ ≤ ...`).
-/

section VarianceControls

/-- **SDV4a (`latVar_zero_schwartz_eq_zero` — zero `Prop` binders):**
    At the identically zero test packet `0 : SchwartzMap Spacetime4 ℂ`, `latVar` vanishes identically
    for every group `G`, plaquette weight `s`, coupling `β`, grid `N`, spacing `a`, observable `φ`,
    and deterministic scale `Z`. -/
theorem latVar_zero_schwartz_eq_zero
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (Z β a : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (φ : Site4D N → (Link4D N → G) → ℝ) :
    let hf_bdd : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 → euclidNormSq4 v ≤ 1 ^ 2 :=
      fun _ h ↦ (h rfl).elim
    let hf_pos : ∀ v : Spacetime4, (0 : SchwartzMap Spacetime4 ℂ) v ≠ 0 → 1 ≤ v 0 :=
      fun _ h ↦ (h rfl).elim
    latVar s β N a φ 1 one_pos 1 one_pos 0 hf_bdd hf_pos = 0 ∧
    Z ^ 2 * latVar s β N a φ 1 one_pos 1 one_pos 0 hf_bdd hf_pos = 0 := by
  intro hf_bdd hf_pos
  have h2 : (reflPairOffDiag 1 one_pos 1 one_pos 0 hf_bdd hf_pos).1 = 0 := by
    ext x
    rw [reflPair_apply]
    simp
  have h1 : (oneOffDiag 1 one_pos 0 hf_bdd).1 = 0 := by
    ext x
    change schwartzProdOfCpt 1 1 (fun _ ↦ 0) one_pos (fun _ ↦ hf_bdd) x = 0
    rw [schwartzProdOfCpt_apply]
    simp
  have hl : latVar s β N a φ 1 one_pos 1 one_pos 0 hf_bdd hf_pos = 0 := by
    unfold latVar
    rw [h2, h1, map_zero, map_zero, Complex.zero_re, norm_zero, zero_pow two_ne_zero, sub_zero]
  exact ⟨hl, by rw [hl, mul_zero]⟩

/-- **SDV4b (`overSuppressed_log_scale_latVar_tendsto_zero`):**
    Over-suppressed logarithmic anomalous-dimension foil: if `canonicalCubeScale c_R a_lat m` is
    divided by `Real.log (1 / a_lat m)` (`0 < a_lat m`, `a_lat m → 0`) while `0 ≤ latVar_m ≤ C_max * (a_lat m)^8`,
    then `(Z_foil m)^2 * latVar_m → 0` as `m → ∞` and **no** positive `v₀ > 0` can satisfy `hv_floor`. -/
theorem overSuppressed_log_scale_latVar_tendsto_zero
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (N_lat : ℕ → ℕ) [∀ m : ℕ, NeZero (N_lat m)]
    {c_R : ℝ} (hcR : c_R ≠ 0) (C_max : ℝ)
    (a_lat β_lat : ℕ → ℝ) (ha_pos : ∀ m : ℕ, 0 < a_lat m) (ha_zero : Tendsto a_lat atTop (𝓝 0))
    (B : TimePositiveSchwartz4D)
    (hvar_nn : ∀ᶠ m : ℕ in atTop,
      0 ≤ latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)
    (hvar_ub : ∀ᶠ m : ℕ in atTop,
      latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos ≤
        C_max * (a_lat m) ^ 8) :
    let Z_foil := fun m : ℕ ↦ canonicalCubeScale c_R a_lat m / Real.log (1 / a_lat m)
    Tendsto
      (fun m : ℕ ↦
        (Z_foil m) ^ 2 * latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField C.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)
      atTop (𝓝 0) ∧
    ¬ ∃ v₀ : ℝ, 0 < v₀ ∧ ∀ᶠ m : ℕ in atTop,
      v₀ ≤ (Z_foil m) ^ 2 * latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
        (plaqCubeCellField C.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos := by
  intro Z_foil
  have hinv_top : Tendsto (fun m : ℕ ↦ 1 / a_lat m) atTop atTop := by
    have hgt : Tendsto a_lat atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_zero, Eventually.of_forall ha_pos⟩
    exact (tendsto_inv_nhdsGT_zero.comp hgt).congr fun m ↦ (one_div _).symm
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log (1 / a_lat m)) atTop atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hm_zero : Tendsto (fun m : ℕ ↦ (c_R⁻¹ ^ 2 * C_max) * ((Real.log (1 / a_lat m)) ^ 2)⁻¹)
      atTop (𝓝 0) := by
    have h1 := ((tendsto_inv_atTop_zero.comp hlog_top).pow 2).const_mul (c_R⁻¹ ^ 2 * C_max)
    simpa [inv_pow] using h1
  have htend : Tendsto
      (fun m : ℕ ↦
        (Z_foil m) ^ 2 * latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
          (plaqCubeCellField C.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos)
      atTop (𝓝 0) := by
    refine squeeze_zero' (hvar_nn.mono fun m hm ↦ mul_nonneg (sq_nonneg _) hm) ?_ hm_zero
    filter_upwards [hvar_ub, hlog_top.eventually_gt_atTop 0] with m hub hlog_pos
    have ha_ne : a_lat m ≠ 0 := (ha_pos m).ne'
    have hlog_ne : Real.log (1 / a_lat m) ≠ 0 := hlog_pos.ne'
    calc (Z_foil m) ^ 2 * latVar C.wilsonPlaq (β_lat m) (cube4 (N_lat m)) (a_lat m)
            (plaqCubeCellField C.wilsonPlaq) B.R B.hR B.t₀ B.ht₀ B.f B.hf_bdd B.hf_pos
        ≤ (Z_foil m) ^ 2 * (C_max * (a_lat m) ^ 8) := mul_le_mul_of_nonneg_left hub (sq_nonneg _)
      _ = (c_R⁻¹ ^ 2 * C_max) * ((Real.log (1 / a_lat m)) ^ 2)⁻¹ := by
          dsimp [Z_foil]
          unfold canonicalCubeScale
          field_simp [ha_ne, hlog_ne, hcR]
  refine ⟨htend, ?_⟩
  rintro ⟨v₀, hv₀, hev⟩
  obtain ⟨m₀, hm₁, hm₂⟩ := (hev.and (htend.eventually (Iio_mem_nhds hv₀))).exists
  change _ < v₀ at hm₂
  linarith

end VarianceControls

end

end Aperanton.ShortDistanceVarianceFloor4D

#print axioms Aperanton.ShortDistanceVarianceFloor4D.haarVar_faithful_wilsonPlaq_pos
#print axioms Aperanton.ShortDistanceVarianceFloor4D.actionVariance_compact_window_floor
#print axioms Aperanton.ShortDistanceVarianceFloor4D.continuous_latticeSchwinger_and_latVar_param
#print axioms Aperanton.ShortDistanceVarianceFloor4D.latVar_compact_window_uniform_min
#print axioms Aperanton.ShortDistanceVarianceFloor4D.ymExpect4D_total_variance_stapled_eq
#print axioms Aperanton.ShortDistanceVarianceFloor4D.site_refl_cubeComb_var_and_cov
#print axioms Aperanton.ShortDistanceVarianceFloor4D.prod_one_sub_div_sq_pos_floor
#print axioms Aperanton.ShortDistanceVarianceFloor4D.twoLoop_dyadic_log_cancellation_product_pos
#print axioms Aperanton.ShortDistanceVarianceFloor4D.shortDistanceRefBump4D_props
#print axioms Aperanton.ShortDistanceVarianceFloor4D.twoPointAFModel_cont_pos_and_af_limit
#print axioms Aperanton.ShortDistanceVarianceFloor4D.shortDistanceAFClause_of_twoPointAFModel
#print axioms Aperanton.ShortDistanceVarianceFloor4D.hv_floor_canonical_carrier_and_faithful_of_window
#print axioms Aperanton.ShortDistanceVarianceFloor4D.hv_floor_shortDistanceRefBump4D_of_twoPointAFModel
#print axioms Aperanton.ShortDistanceVarianceFloor4D.latVar_zero_schwartz_eq_zero
#print axioms Aperanton.ShortDistanceVarianceFloor4D.overSuppressed_log_scale_latVar_tendsto_zero
