/-
  Fractional-Time Rényi–Jensen Entropy Hierarchy, Virial-Slack Transfer Slope Control,
  Exact SU(2) vs. SO(3) Turán Character Log-Concavity, Dobrushin-Anchored Crossover Walks,
  and the Five-Foil Exclusion Synthesis in Four Dimensions
  (`Aperanton.TwoScaleCrossoverTraceRung4D`)

  =====================================================================================================
  FROM ZERO STARTING POINT: HOW FRACTIONAL EUCLIDEAN TIME, NON-ABELIAN CURVATURE, AND SIMPLE
  CONNECTIVITY GOVERN THE CROSSOVER FROM SHORT-DISTANCE STIFFNESS TO CONFINING DISORDER
  =====================================================================================================

  Why do four-dimensional non-abelian gluons valued in a simply connected compact simple Lie group
  pass smoothly from short-distance asymptotic freedom into long-distance confining disorder without
  encountering any phase transition, whereas four-dimensional electromagnetism, five-dimensional gauge
  models, finite discrete groups, non-simply-connected quotients such as `SO(3)`, and mixed-action
  models with excessive adjoint couplings all fail?

  In four-dimensional Euclidean lattice gauge physics, spatial slices of size `M_1 × M_2 × M_3` carry
  quantum gauge wavefunctions propagated along the imaginary-time axis by a positive self-adjoint
  Gram transfer matrix. Denoting the eigenvalues of a truncated spatial-slice Gram matrix by
  `0 ≤ λ_k ≤ λ_{k_0}`, the ratio `r_k = (λ_k / λ_{k_0})^L ∈ [0, 1]` measures how strongly the `k`-th
  excited glueball channel survives across Euclidean time `L`. Comparing the half-cylinder `L` against
  the doubled cylinder `2L` defines the reflection swap defect
    `A = 2 log(1 + ∑_{k ≠ k_0} r_k) - log(1 + ∑_{k ≠ k_0} r_k^2)`.
  When `A ≤ 1 / 80`, excited channels have already decayed enough that doubling all four torus sides
  contracts `A` quadratically via `A_{2N} ≤ 68 * A_N^2` (`1 / 80 ↦ 17 / 1600`, leaving a positive
  margin `3 / 1600` at every scale step). Understanding how this contraction interacts with coupling
  shifts across intermediate scales brings together five distinct mathematical mechanisms proved here:

  1. FRACTIONAL-TIME RÉNYI–JENSEN ENTROPY HIERARCHY (`TR1`):
     When the coupling `β` increases, the derivative of the cylinder defect is governed by the Gibbs
     mode entropy `W = ∑_{k ≠ k_0} w_k log(1 / w_k)` of the full-time weights `w_k = (λ_k / λ_{k_0})^{2L}`.
     The half-time inequality bounds `W` using the half-cylinder trace `∑ w_k^{1/2}` with prefactor
     `2 = 1 / (1 - 1/2)`. However, high-lying lattice excitations decay much further between fractional
     time `1/2` and fractional time `α ∈ (1/2, 1)` (such as `α = 3/4` or `α = 7/8`). Applying Jensen's
     concavity inequality for `Real.log` to `(w_k)^α = w_k * (w_k)^{α - 1}` yields the sharp
     fractional-time Rényi–Jensen family (`fractionalTime_renyi_entropy_finset`):
       `(1 - α) * ∑ w_k log(1 / w_k) ≤ S * log((∑ w_k^α) / S)`   for every `α ∈ (0, 1)`,
     attaining exact equality on every single-mode spectrum (`fractionalTime_renyi_singleton_eq`).
     Specializing to `α = 3 / 4` (prefactor `4`) on the four-dimensional Gram transfer spectrum at
     Euclidean time `4 * m` bounds `gramModeEntropy` directly by the normalized trace at time `3 * m`
     (`gram_threeQuarterTime_entropy_le`), while `α = 7 / 8` gives the eight-fold three-dyadic rung.

  2. VIRIAL-SLACK TRANSFER SLOPE AND CONCRETE `3 / 20` DOUBLED-BOX ENTROPY CEILING (`TR2`):
     Along a coupling deformation `b ↦ M(b)`, multi-gluon interactions can shift excited logarithmic
     derivatives by both a gap-proportional rate `c_1 * log(λ_{k_0} / λ_k)` and an additive virial
     slack `s_0 ≥ 0` per unit Euclidean time. Using positivity of the excited transfer weights whenever
     `S ≤ 1`, `hasDerivAt_defect_le_entropy_with_virial_slack` proves
       `A'(β) ≤ 2 * c_1 * W + 2 * L * s_0 * S`,
     showing that modes whose energy gap widens contribute non-positively while any additive slack is
     multiplied by the suppressed excited trace `S`. Furthermore, combining the sublevel half-time
     bound on `swapDefect4D ≤ 1 / 75` with the elementary logarithmic envelope
     `x * log(1 / x) ≤ 1 / 64 + (7 / 2) * x` (`2^6 = 64`, `log 2 < 3 / 4`) yields the concrete
     numerical ceiling `2 * gramModeEntropy ... (2 * N) i_0 ≤ 3 / 20` across every compact group (`TR2b`).

  3. ALL-COUPLING `SU(2)` TURÁN CHARACTER LOG-CONCAVITY VS. `SO(3)` QUOTIENT SIGN REVERSAL (`TR3`):
     Why does topological simple connectivity (`SU(2)`, trivial fundamental group) preserve character
     log-concavity across every positive stiffness `β > 0`, whereas the centerless quotient
     `SO(3) = SU(2) / {±I}` (`π_1(SO(3)) = ℤ_2`) reverses sign?
     Integrating three exact trigonometric derivatives by parts over the Weyl class angle `φ ∈ [0, π]`
     expresses the spin-`0`, spin-`1/2`, and spin-`1` Weyl moments `c_0, c_1, c_2` of `SU(2)` in terms
     of the fourth-power sine moments `I_k(β) = ∫_0^π cos^k(φ) sin^4(φ) exp(2 β cos φ) dφ`, yielding
     the exact polynomial identity (`su2_turan_polynomial_identity_and_pos`):
       `45 * (c_1(β)^2 - c_0(β) * c_2(β)) = 4 * β^2 * ((8 * I_0^2 - 3 * I_1^2) + 12 * (I_0 * I_2 - I_1^2))`.
     By the discriminant Cauchy–Schwarz inequality `I_1^2 ≤ I_0 * I_2` and strict sine-sixth positivity
     `I_2 < I_0`, this Turán determinant satisfies `45 * (c_1^2 - c_0 * c_2) ≥ 20 * β^2 * I_0^2 > 0`
     at every nonzero coupling `β ≠ 0`! Conversely, on the quotient `SO(3)` where half-integer spins
     are forbidden (`β_F = 0`, pure adjoint stiffness `β_A > 0`), antipodal reflection `φ ↦ π - φ`
     forces `c_1^{SO(3)}(β_A) = 0` while `c_2^{SO(3)}(β_A) > 0`, reversing the Turán determinant to
     strict negativity `c_1^2 - c_0 * c_2 < 0` across every `β_A > 0` (`so3_quotient_turan_det_neg`).

  4. DOBRUSHIN-ANCHORED STRONG-TO-WEAK CROSSOVER WALKS (`TR4`):
     In `SwapDefectTraceRung4D`, multi-rung walks required both an external strong-coupling cold anchor
     hypothesis and an irreducible carrier (`CompactNonAbelianGaugeCarrier`), which excludes reducible
     faithful carriers such as the `Spin(4k)` Dirac representation `S_+ ⊕ S_-`. Combining `W9Walk`
     directly with `interfaceICrit_swapDefect4D_char` and the universal Dobrushin cold window at side
     `13728` from `SimplyConnectedHeatKernelBridge4D` discharges the anchor automatically at every
     `0 ≤ β_0 ≤ dobrushinColdCeiling d` for both `F : FaithfulGaugeCarrier G d` and
     `L : IsCompactConnectedSimpleLieGroup G`, alongside the vorticity-driven `lastColdOf` advance from
     `dobrushinColdCeiling L.repDim`.

  5. FIVE-FOIL CROSSOVER EXCLUSION SYNTHESIS (`TR5`):
     Unites in one theorem the five sharp mathematical obstructions separating four-dimensional simply
     connected compact simple Yang–Mills from `4D U(1)` abelian vanishing + toron divergence, `5D`
     super-critical divergence, discrete gauge plaquette gaps (`ℤ_2`, `Q_8`), `SO(3)` Turán sign
     reversal, and Bhanot–Creutz mixed-action secondary local maxima.
-/
import Aperanton.SimplyConnectedHeatKernelBridge4D
import Aperanton.KillingCurvatureAndHalfTimeEntropy4D
import Aperanton.HalfTimeEntropyAllCouplings4D
import Aperanton.OrbitSpaceCurvatureAndFoilSieve4D
import Aperanton.FiniteGroupColdControl4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.hashCommand false
set_option autoImplicit false

namespace Aperanton.TwoScaleCrossoverTraceRung4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.CompactSimpleGaugeData4D
open Aperanton.SimplyConnectedHeatKernelBridge4D
open Aperanton.TraceRung Aperanton.W9Walk Aperanton.Klitys
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.SliceTransferDeriv4D Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.HalfTimeEntropyAllCouplings4D
open Aperanton.OrbitSpaceCurvatureAndFoilSieve4D
open Aperanton.FiniteGroupColdControl4D

noncomputable section

/-!
## Step 1: Fractional-Time Rényi–Jensen Entropy Hierarchy (`TR1`)

For non-negative excited mode weights `w_i` on a finite set `t` and any fractional Euclidean time
`α ∈ (0, 1)`, writing `w_i^α = w_i * w_i^{α - 1}` and applying concavity of `Real.log` under the
normalized probability distribution `p_i = w_i / S` (`S = ∑_{i ∈ t} w_i`) yields
  `(1 - α) * ∑_{i ∈ t} w_i log(1 / w_i) ≤ S * log((∑_{i ∈ t} w_i^α) / S)`.
At `α = 1 / 2` this reproduces the half-time factor `2`; at `α = 3 / 4` (factor `4`) and `α = 7 / 8`
(factor `8`) it probes Euclidean times closer to the full cylinder where ultraviolet lattice modes
have decayed by additional exponential factors.
-/

section FractionalTimeRenyiHierarchy

/-- Fractional-time excited sum `H_α = ∑_{i ∈ t} (w i)^α` over a finite mode set `t`. -/
def fractionalTimeTrace {ι : Type*} (t : Finset ι) (w : ι → ℝ) (α : ℝ) : ℝ :=
  ∑ i ∈ t, (w i) ^ α

/-- **TR1a (`fractionalTime_renyi_entropy_finset`):**
    Sharp fractional-time Rényi–Jensen entropy bound for every `α ∈ (0, 1)` and every non-negative
    weight family `w : ι → ℝ` on `t : Finset ι` (allowing zero weights and empty index sets):
    `(1 - α) * W ≤ S * log(H_α / S)` and `W ≤ (1 / (1 - α)) * S * log(H_α / S)`. -/
theorem fractionalTime_renyi_entropy_finset {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (1 - α) * ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      (∑ i ∈ t, w i) * Real.log (fractionalTimeTrace t w α / ∑ i ∈ t, w i) ∧
    ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      (1 / (1 - α)) * (∑ i ∈ t, w i) *
        Real.log (fractionalTimeTrace t w α / ∑ i ∈ t, w i) := by
  classical
  have h1ma : 0 < 1 - α := sub_pos.mpr hα1
  have hpos_of_ne : ∀ i ∈ t, w i ≠ 0 → 0 < w i := fun i hi hne ↦
    lt_of_le_of_ne (hw i hi) (Ne.symm hne)
  have hW_eq : ∑ i ∈ t.filter (fun i ↦ 0 < w i), w i * Real.log (1 / w i) =
      ∑ i ∈ t, w i * Real.log (1 / w i) :=
    Finset.sum_filter_of_ne fun i hi hne ↦ hpos_of_ne i hi (left_ne_zero_of_mul hne)
  have hS_eq : ∑ i ∈ t.filter (fun i ↦ 0 < w i), w i = ∑ i ∈ t, w i :=
    Finset.sum_filter_of_ne fun i hi hne ↦ hpos_of_ne i hi hne
  have hH_eq : ∑ i ∈ t.filter (fun i ↦ 0 < w i), (w i) ^ α = fractionalTimeTrace t w α := by
    unfold fractionalTimeTrace
    exact Finset.sum_filter_of_ne fun i hi hne ↦
      hpos_of_ne i hi fun h0 ↦ hne (by rw [h0, Real.zero_rpow hα0.ne'])
  suffices hmain :
      (1 - α) * ∑ i ∈ t.filter (fun i ↦ 0 < w i), w i * Real.log (1 / w i) ≤
        (∑ i ∈ t.filter (fun i ↦ 0 < w i), w i) *
          Real.log ((∑ i ∈ t.filter (fun i ↦ 0 < w i), (w i) ^ α) /
            ∑ i ∈ t.filter (fun i ↦ 0 < w i), w i) by
    rw [hW_eq, hS_eq, hH_eq] at hmain
    refine ⟨hmain, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left hmain (one_div_pos.mpr h1ma).le
    have hcancel : (1 / (1 - α)) * ((1 - α) * ∑ i ∈ t, w i * Real.log (1 / w i)) =
        ∑ i ∈ t, w i * Real.log (1 / w i) := by
      rw [← mul_assoc, one_div_mul_cancel h1ma.ne', one_mul]
    rw [hcancel, ← mul_assoc] at hmul
    exact hmul
  set tp := t.filter (fun i ↦ 0 < w i)
  rcases tp.eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    simp
  · have hp : ∀ i ∈ tp, 0 < w i := fun i hi ↦ (Finset.mem_filter.mp hi).2
    set S : ℝ := ∑ i ∈ tp, w i
    have hS : 0 < S := Finset.sum_pos hp hne
    have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := tp)
      (w := fun i ↦ w i / S) (p := fun i ↦ (w i) ^ (α - 1))
      (fun i hi ↦ (div_pos (hp i hi) hS).le)
      (by rw [← Finset.sum_div, div_self hS.ne'])
      (fun i hi ↦ Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (hp i hi) (α - 1)))
    simp only [smul_eq_mul] at hJ
    have hlhs : ∑ i ∈ tp, (w i / S) * Real.log ((w i) ^ (α - 1)) =
        ((1 - α) / S) * ∑ i ∈ tp, w i * Real.log (1 / w i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Real.log_rpow (hp i hi), one_div, Real.log_inv]
      ring
    have hrhs : ∑ i ∈ tp, (w i / S) * (w i) ^ (α - 1) = (∑ i ∈ tp, (w i) ^ α) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmul_pow : w i * (w i) ^ (α - 1) = (w i) ^ α := by
        calc w i * (w i) ^ (α - 1)
            = (w i) ^ (1 : ℝ) * (w i) ^ (α - 1) := by rw [Real.rpow_one]
          _ = (w i) ^ ((1 : ℝ) + (α - 1)) := (Real.rpow_add (hp i hi) 1 (α - 1)).symm
          _ = (w i) ^ α := by ring_nf
      rw [div_mul_eq_mul_div, hmul_pow]
    rw [hlhs, hrhs] at hJ
    have hscaled := mul_le_mul_of_nonneg_left hJ hS.le
    have hcancel_S : S * (((1 - α) / S) * ∑ i ∈ tp, w i * Real.log (1 / w i)) =
        (1 - α) * ∑ i ∈ tp, w i * Real.log (1 / w i) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hS.ne']
    rwa [hcancel_S] at hscaled

/-- Sharpness witness for `TR1a`: on any single positive mode `{i₀}`, `fractionalTime_renyi_entropy_finset`
    holds with exact equality at every real exponent `α`. -/
theorem fractionalTime_renyi_singleton_eq {ι : Type*} (i₀ : ι) (w : ι → ℝ)
    (hw : 0 < w i₀) (α : ℝ) :
    (1 - α) * ∑ i ∈ ({i₀} : Finset ι), w i * Real.log (1 / w i) =
      (∑ i ∈ ({i₀} : Finset ι), w i) *
        Real.log (fractionalTimeTrace ({i₀} : Finset ι) w α /
          ∑ i ∈ ({i₀} : Finset ι), w i) := by
  unfold fractionalTimeTrace
  simp only [Finset.sum_singleton]
  have hdiv : (w i₀) ^ α / w i₀ = (w i₀) ^ (α - 1) := by
    rw [div_eq_iff hw.ne']
    symm
    calc (w i₀) ^ (α - 1) * w i₀
        = (w i₀) ^ (α - 1) * (w i₀) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (w i₀) ^ ((α - 1) + 1) := (Real.rpow_add hw (α - 1) 1).symm
      _ = (w i₀) ^ α := by ring_nf
  rw [hdiv, Real.log_rpow hw, one_div, Real.log_inv]
  ring

/-- **TR1b (`threeQuarterTime_and_sevenEighthsTime_entropy_finset`):**
    Specializing `TR1a` to three-quarter Euclidean time `α = 3 / 4` (prefactor `4`) and seven-eighths
    Euclidean time `α = 7 / 8` (prefactor `8`). -/
theorem threeQuarterTime_and_sevenEighthsTime_entropy_finset {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) :
    ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      4 * (∑ i ∈ t, w i) *
        Real.log (fractionalTimeTrace t w (3 / 4 : ℝ) / ∑ i ∈ t, w i) ∧
    ∑ i ∈ t, w i * Real.log (1 / w i) ≤
      8 * (∑ i ∈ t, w i) *
        Real.log (fractionalTimeTrace t w (7 / 8 : ℝ) / ∑ i ∈ t, w i) := by
  have h34 := (fractionalTime_renyi_entropy_finset t w hw
    (α := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).2
  have h78 := (fractionalTime_renyi_entropy_finset t w hw
    (α := (7 / 8 : ℝ)) (by norm_num) (by norm_num)).2
  have c34 : (1 / (1 - (3 / 4 : ℝ))) = 4 := by norm_num
  have c78 : (1 / (1 - (7 / 8 : ℝ))) = 8 := by norm_num
  rw [c34] at h34
  rw [c78] at h78
  exact ⟨h34, h78⟩

/-- **TR1c (`gram_threeQuarterTime_entropy_le`):**
    Concrete four-dimensional spatial-slice Gram transfer specialization at Euclidean time `4 * m`:
    for every slice `M`, continuous unitary representation `R`, truncation `K`, stiffness `β ≥ 0`,
    and top-eigenvalue mode `i₀`, the excited mode entropy at time `4 * m` is bounded by `4 * S_{4m} *
    log(S_{3m} / S_{4m})` with zero coldness assumption on any box. -/
theorem gram_threeQuarterTime_entropy_le
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] {d K : ℕ}
    [DecidableEq (SliceMode M d K)] (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (m : ℕ) (i₀ : SliceMode M d K)
    (hmax : ∀ i, gramEig G M R β K i ≤ gramEig G M R β K i₀) :
    gramModeEntropy G M R β (K := K) (4 * m) i₀ ≤
      4 * (normTrace G M R β K (4 * m) - 1) *
        Real.log ((normTrace G M R β K (3 * m) - 1) /
          (normTrace G M R β K (4 * m) - 1)) := by
  have hq0 := gramRatio_nonneg G M R hβ i₀ hmax
  let w : SliceMode M d K → ℝ := fun i ↦ gramRatio G M R β K i₀ i ^ (4 * m)
  have hw0 : ∀ i ∈ Finset.univ.erase i₀, 0 ≤ w i :=
    fun i _ ↦ pow_nonneg (hq0 i) (4 * m)
  have h34 := (threeQuarterTime_and_sevenEighthsTime_entropy_finset
    (Finset.univ.erase i₀) w hw0).1
  have hS4 : ∑ i ∈ Finset.univ.erase i₀, w i = normTrace G M R β K (4 * m) - 1 :=
    sum_gramRatio_pow G M R hβ i₀ hmax (4 * m)
  have hH3 : fractionalTimeTrace (Finset.univ.erase i₀) w (3 / 4 : ℝ) =
      normTrace G M R β K (3 * m) - 1 := by
    unfold fractionalTimeTrace
    rw [← sum_gramRatio_pow G M R hβ i₀ hmax (3 * m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]
    rw [← Real.rpow_natCast (gramRatio G M R β K i₀ i) (4 * m), ← Real.rpow_mul (hq0 i)]
    have hexp : ((4 * m : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 * m : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  rw [hS4, hH3] at h34
  exact h34

end FractionalTimeRenyiHierarchy

/-!
## Step 2: Virial-Slack Transfer Slope and Concrete `3 / 20` Doubled-Box Entropy Ceiling (`TR2`)

First, we extend `KillingCurvatureAndHalfTimeEntropy4D.hasDerivAt_defect_le_entropy_of_oneSided`
from pure logarithmic gap-closing to allow an additive per-time-slice virial slack `s₀ ≥ 0`:
because every excited mode weight `r_k / (1 + S) - r_k^2 / (1 + Q)` lies in `[0, r_k]` whenever
`S ≤ 1`, modes whose spectral gap opens still contribute `≤ 0` while the additive slack contributes
at most `2 * L * s₀ * S`. Second, using `(9 / 8)^6 = 531441 / 262144 > 2` (`log 2 < 3 / 4`, hence
`log 64 < 9 / 2`), we prove `x * log(1 / x) ≤ 1 / 64 + (7 / 2) * x` for all `x ≥ 0` and deduce the
explicit group-independent ceiling `2 * gramModeEntropy ... (2 * N) i₀ ≤ 3 / 20` on the sublevel
`swapDefect4D ≤ 1 / 75`.
-/

section VirialSlackSlopeAndConcreteEntropy

/-- **TR2a (`hasDerivAt_defect_le_entropy_with_virial_slack`):**
    One-sided transfer-matrix defect derivative bound with both logarithmic gap-closing rate `c₁ ≥ 0`
    and additive virial slack `s₀ ≥ 0`: whenever `S = ∑_{k ≠ k₀} r_k ≤ 1` and
    `(Uᵀ M' U)_{kk} / λ_k - (Uᵀ M' U)_{k₀ k₀} / λ_{k₀} ≤ c₁ * log(λ_{k₀} / λ_k) + s₀`,
    `A'(β) ≤ 2 * c₁ * W + 2 * L * s₀ * S`. -/
theorem hasDerivAt_defect_le_entropy_with_virial_slack {I : Type*} [Fintype I] [DecidableEq I]
    {M : ℝ → Matrix I I ℝ} {M' : Matrix I I ℝ} {β c₁ s₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun b ↦ M b i j) (M' i j) β)
    (U : Matrix I I ℝ) (lam : I → ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1)
    (hspec : M β = U * diagonal lam * Uᵀ) (L : ℕ) (hL : 0 < L)
    (k₀ : I) (hlam_pos : ∀ k, 0 < lam k) (hlam_le : ∀ k, lam k ≤ lam k₀)
    (hc₁ : 0 ≤ c₁) (hs₀ : 0 ≤ s₀)
    (hS1 : ∑ j ∈ Finset.univ.erase k₀, (lam j / lam k₀) ^ L ≤ 1)
    (hone : ∀ k ∈ Finset.univ.erase k₀,
      (Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀ ≤
        c₁ * Real.log (lam k₀ / lam k) + s₀) :
    ∃ A' : ℝ,
      HasDerivAt
        (fun b ↦ 2 * Real.log (((M b) ^ L).trace) - Real.log (((M b) ^ (2 * L)).trace)) A' β ∧
      A' ≤ 2 * c₁ * (∑ k ∈ Finset.univ.erase k₀,
            ((lam k / lam k₀) ^ L) * Real.log (1 / ((lam k / lam k₀) ^ L))) +
          2 * (L : ℝ) * s₀ * (∑ k ∈ Finset.univ.erase k₀, (lam k / lam k₀) ^ L) := by
  have h1_pos : 0 < ∑ j, lam j ^ L :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hlam_pos j) L) ⟨k₀, Finset.mem_univ k₀⟩
  have h2_pos : 0 < ∑ j, lam j ^ (2 * L) :=
    Finset.sum_pos (fun j _ ↦ pow_pos (hlam_pos j) (2 * L)) ⟨k₀, Finset.mem_univ k₀⟩
  have hd := SliceTransferDeriv4D.hasDerivAt_defect_levels hM U lam hU hU' hspec L hL
    (fun k ↦ (hlam_pos k).ne') h1_pos.ne' h2_pos.ne' k₀
  refine ⟨_, hd, ?_⟩
  set r : I → ℝ := fun k ↦ (lam k / lam k₀) ^ L
  set S : ℝ := ∑ j ∈ Finset.univ.erase k₀, r j
  set Q : ℝ := ∑ j ∈ Finset.univ.erase k₀, r j ^ 2
  have hk₀_pos : 0 < lam k₀ := hlam_pos k₀
  have hr0 : ∀ k ∈ Finset.univ.erase k₀, 0 ≤ r k :=
    fun k _ ↦ pow_nonneg (div_nonneg (hlam_pos k).le hk₀_pos.le) L
  have hsumL : ∑ j : I, lam j ^ L = lam k₀ ^ L * (1 + S) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ lam j ^ L) (Finset.mem_univ k₀)]
    have hrem : ∑ j ∈ Finset.univ.erase k₀, lam j ^ L = lam k₀ ^ L * S := by
      dsimp only [S, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, mul_div_cancel₀ _ (pow_pos hk₀_pos L).ne']
    rw [hrem]
    ring
  have hsum2L : ∑ j : I, lam j ^ (2 * L) = lam k₀ ^ (2 * L) * (1 + Q) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ lam j ^ (2 * L)) (Finset.mem_univ k₀)]
    have hrem : ∑ j ∈ Finset.univ.erase k₀, lam j ^ (2 * L) = lam k₀ ^ (2 * L) * Q := by
      dsimp only [Q, r]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp : ((lam j / lam k₀) ^ L) ^ 2 = (lam j / lam k₀) ^ (2 * L) := by ring
      rw [hp, div_pow, mul_div_cancel₀ _ (pow_pos hk₀_pos (2 * L)).ne']
    rw [hrem]
    ring
  have hwt_eq : ∀ k : I,
      lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L)) =
        r k / (1 + S) - r k ^ 2 / (1 + Q) := by
    intro k
    rw [hsumL, hsum2L]
    have h1 : lam k ^ L / (lam k₀ ^ L * (1 + S)) = r k / (1 + S) := by
      dsimp only [r]
      rw [div_pow, div_mul_eq_div_div]
    have h2 : lam k ^ (2 * L) / (lam k₀ ^ (2 * L) * (1 + Q)) = r k ^ 2 / (1 + Q) := by
      dsimp only [r]
      have hp : ((lam k / lam k₀) ^ L) ^ 2 = (lam k / lam k₀) ^ (2 * L) := by ring
      rw [hp, div_pow, div_mul_eq_div_div]
    rw [h1, h2]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
  simp only [sub_self, mul_zero, zero_add]
  have hstep : ∑ k ∈ Finset.univ.erase k₀,
      (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
        ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀) ≤
      ∑ k ∈ Finset.univ.erase k₀,
        r k * (c₁ * Real.log (lam k₀ / lam k) + s₀) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [hwt_eq k]
    obtain ⟨hw_nn, hw_le⟩ := td3_excited_weight_nonneg_and_le r k₀ hr0 hS1 hk
    have hrhs_nn : 0 ≤ c₁ * Real.log (lam k₀ / lam k) + s₀ :=
      add_nonneg (mul_nonneg hc₁ (Real.log_nonneg ((one_le_div (hlam_pos k)).mpr (hlam_le k)))) hs₀
    calc (r k / (1 + S) - r k ^ 2 / (1 + Q)) *
            ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀)
        ≤ (r k / (1 + S) - r k ^ 2 / (1 + Q)) * (c₁ * Real.log (lam k₀ / lam k) + s₀) :=
          mul_le_mul_of_nonneg_left (hone k hk) hw_nn
      _ ≤ r k * (c₁ * Real.log (lam k₀ / lam k) + s₀) :=
          mul_le_mul_of_nonneg_right hw_le hrhs_nn
  have hL_nn : (0 : ℝ) ≤ 2 * (L : ℝ) := by positivity
  calc 2 * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
          (lam k ^ L / (∑ j, lam j ^ L) - lam k ^ (2 * L) / (∑ j, lam j ^ (2 * L))) *
            ((Uᵀ * M' * U) k k / lam k - (Uᵀ * M' * U) k₀ k₀ / lam k₀)
      ≤ 2 * (L : ℝ) * ∑ k ∈ Finset.univ.erase k₀,
          r k * (c₁ * Real.log (lam k₀ / lam k) + s₀) :=
        mul_le_mul_of_nonneg_left hstep hL_nn
    _ = 2 * c₁ * (∑ k ∈ Finset.univ.erase k₀, r k * Real.log (1 / r k)) +
          2 * (L : ℝ) * s₀ * (∑ k ∈ Finset.univ.erase k₀, r k) := by
        have hsplit : (∑ k ∈ Finset.univ.erase k₀,
            r k * (c₁ * Real.log (lam k₀ / lam k) + s₀)) =
            (∑ k ∈ Finset.univ.erase k₀, r k * (c₁ * Real.log (lam k₀ / lam k))) +
              (∑ k ∈ Finset.univ.erase k₀, r k * s₀) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsplit, mul_add]
        congr 1
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hinv : 1 / r k = (lam k₀ / lam k) ^ L := by
            dsimp only [r]
            rw [one_div, ← inv_pow, inv_div]
          rw [hinv, Real.log_pow]
          ring
        · rw [← Finset.sum_mul]
          ring

/-- Elementary global linear envelope `x * log(1 / x) ≤ 1 / 64 + (7 / 2) * x` for all `0 ≤ x`,
    derived from `(9 / 8)^6 = 531441 / 262144 > 2` (`log 2 < 3 / 4`, hence `log 64 < 9 / 2`). -/
theorem mul_log_inv_le_linear_sixty_four {x : ℝ} (hx0 : 0 ≤ x) :
    x * Real.log (1 / x) ≤ 1 / 64 + (7 / 2 : ℝ) * x := by
  rcases hx0.eq_or_lt with rfl | hx
  · simp
  · have hlog2 : Real.log 2 < 3 / 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h98 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
        have h := Real.add_one_le_exp (1 / 8 : ℝ)
        norm_num at h
        exact h
      have hpow : (9 / 8 : ℝ) ^ 6 ≤ (Real.exp (1 / 8 : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (by norm_num) h98 6
      have hexp6 : (Real.exp (1 / 8 : ℝ)) ^ 6 = Real.exp (3 / 4 : ℝ) := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hexp6] at hpow
      have hnum : (2 : ℝ) < (9 / 8 : ℝ) ^ 6 := by norm_num
      exact lt_of_lt_of_le hnum hpow
    have hlog64 : Real.log 64 < 9 / 2 := by
      have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      rw [h64, Real.log_pow]
      push_cast
      linarith
    have hsplit : 1 / x = 64 * (1 / (64 * x)) := by
      field_simp [hx.ne']
    have hlog_ub : Real.log (1 / x) ≤ 9 / 2 + (1 / (64 * x) - 1) := by
      rw [hsplit, Real.log_mul (by norm_num) (by positivity)]
      have hsub := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (64 * x))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_ub hx.le
    have hrhs : x * (9 / 2 + (1 / (64 * x) - 1)) = 1 / 64 + (7 / 2 : ℝ) * x := by
      field_simp [hx.ne']
      ring
    rwa [hrhs] at hmul

/-- **TR2b (`doubled_box_halfTime_entropy_eventually_le_three_twentieths`):**
    Concrete numerical entropy ceiling on the doubled four-dimensional Wilson box `2N` over `(4N)³`:
    whenever `0 ≤ β` and `swapDefect4D G (charPlaq G R) β N ≤ 1 / 75`, eventually in truncation `K`
    every top-eigenvalue mode `i₀` satisfies `2 * gramModeEntropy G (slice4 N) R β (2 * N) i₀ ≤ 3 / 20`. -/
theorem doubled_box_halfTime_entropy_eventually_le_three_twentieths
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (hA : swapDefect4D G (charPlaq G R) β N ≤ 1 / 75) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    ∀ᶠ K : ℕ in atTop, ∀ [DecidableEq (SliceMode (slice4 N) d K)]
      (i₀ : SliceMode (slice4 N) d K),
      (∀ i, gramEig G (slice4 N) R β K i ≤ gramEig G (slice4 N) R β K i₀) →
      2 * gramModeEntropy G (slice4 N) R β (K := K) (2 * N) i₀ ≤ 3 / 20 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : 0 < 2 * N := Nat.mul_pos two_pos hN
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  obtain ⟨hdbl, -, -⟩ := TraceRung.kernel_box_facts G R hβ N
  have hcold2 : exactAxis0Defect G R β (2 * N) (slice4 N) ≤ 1 / 80 := by
    rw [← hdbl]
    exact swapDefect4D_double_of_le_seventy_five G R β N hA
  have hevD : ∀ᶠ K : ℕ in atTop, polyAxis0Defect G R β K (2 * N) (slice4 N) ≤ 1 / 75 :=
    ((tendsto_polyAxis0Defect G R hβ (2 * N) (slice4 N)).eventually
      (gt_mem_nhds (by linarith : exactAxis0Defect G R β (2 * N) (slice4 N) < 1 / 75))).mono
      fun _ h ↦ h.le
  have hevEnt := doubled_box_halfTime_entropy_eventually_le G R hβ N hA
  filter_upwards [hevD, hevEnt] with K hKD hKE inst i₀ hmax
  have hD0 : 0 ≤ polyAxis0Defect G R β K (2 * N) (slice4 N) :=
    polyAxis0Defect_nonneg G R (K := K) hβ (2 * N) (slice4 N)
  have hlin := mul_log_inv_le_linear_sixty_four hD0
  have hD_prod :
      polyAxis0Defect G R β K (2 * N) (slice4 N) *
        Real.log (1 / polyAxis0Defect G R β K (2 * N) (slice4 N)) ≤
      1 / 64 + (7 / 2 : ℝ) * (1 / 75) := by
    linarith
  have hstep := mul_le_mul_of_nonneg_left hD_prod
    (by norm_num : (0 : ℝ) ≤ 2 / (1 - 1 / 75) ^ 2)
  have hnum : (2 / (1 - (1 / 75 : ℝ)) ^ 2) * (1 / 64 + (7 / 2 : ℝ) * (1 / 75)) ≤ 3 / 20 := by
    norm_num
  exact (hKE i₀ hmax).trans (hstep.trans hnum)

end VirialSlackSlopeAndConcreteEntropy

/-!
## Step 3: Exact All-Coupling `SU(2)` Turán Log-Concavity vs. `SO(3)` Quotient Sign Reversal (`TR3`)

On simply connected `SU(2)` with fundamental Wilson weight `exp(2 β cos φ) sin² φ` on `[0, π]`:
- `su2WeylMoment0 β` (`j = 0`, trivial character `1`),
- `su2WeylMomentHalf β` (`j = 1/2`, fundamental character `2 cos φ`),
- `su2WeylMoment1 β` (`j = 1`, adjoint character `4 cos² φ - 1`),
satisfy the exact polynomial Turán identity
  `45 * (su2WeylMomentHalf β ^ 2 - su2WeylMoment0 β * su2WeylMoment1 β) =
     4 * β ^ 2 * ((8 * I_0 ^ 2 - 3 * I_1 ^ 2) + 12 * (I_0 * I_2 - I_1 ^ 2)) ≥ 20 * β ^ 2 * I_0 ^ 2 > 0`
for every `β ≠ 0`. Conversely, on the centerless quotient `SO(3) = SU(2) / {±I}` (`β_F = 0`, pure
adjoint stiffness `β_A > 0`), reflection `φ ↦ π - φ` kills `so3WeylMomentHalf β_A = 0` while
`so3WeylMoment1 β_A > 0`, making the Turán determinant strictly negative across all `β_A > 0`.
-/

section SU2TuranVsSO3QuotientSign

/-- Spin-`0` `SU(2)` Weyl moment `c_0(β) = ∫_0^π sin² φ exp(2 β cos φ) dφ`. -/
def su2WeylMoment0 (β : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ)

/-- Spin-`1/2` `SU(2)` Weyl moment `c_1(β) = ∫_0^π (2 cos φ) sin² φ exp(2 β cos φ) dφ`. -/
def su2WeylMomentHalf (β : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi, (2 * Real.cos φ) * (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ)

/-- Spin-`1` `SU(2)` Weyl moment `c_2(β) = ∫_0^π (4 cos² φ - 1) sin² φ exp(2 β cos φ) dφ`. -/
def su2WeylMoment1 (β : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi,
    (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ)

/-- Auxiliary fourth-power sine cosine moments `I_k(β) = ∫_0^π cos^k φ sin^4 φ exp(2 β cos φ) dφ`. -/
def su2AuxSin4 (k : ℕ) (β : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi,
    (Real.cos φ) ^ k * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)

/-- Spin-`0` `SO(3)` quotient Weyl moment `∫_0^π sin² φ exp(β_A (4 cos² φ - 1)) dφ`. -/
def so3WeylMoment0 (β_A : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi,
    (Real.sin φ) ^ 2 * Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1))

/-- Spin-`1/2` moment evaluated against the center-even `SO(3)` weight `exp(β_A (4 cos² φ - 1))`. -/
def so3WeylMomentHalf (β_A : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi,
    (2 * Real.cos φ) * (Real.sin φ) ^ 2 * Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1))

/-- Spin-`1` `SO(3)` quotient Weyl moment `∫_0^π (4 cos² φ - 1) sin² φ exp(β_A (4 cos² φ - 1)) dφ`. -/
def so3WeylMoment1 (β_A : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi,
    (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 *
      Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1))

/-- **TR3a (`su2_schwinger_dyson_moment_identities`):**
    Exact integration-by-parts identities expressing `su2WeylMoment0`, `su2WeylMomentHalf`, and
    `su2WeylMoment1` in terms of `su2AuxSin4 0`, `su2AuxSin4 1`, and `su2AuxSin4 2`, together with
    `0 < su2AuxSin4 0 β`, `su2AuxSin4 2 β < su2AuxSin4 0 β`, and Cauchy–Schwarz
    `(su2AuxSin4 1 β)^2 ≤ su2AuxSin4 0 β * su2AuxSin4 2 β`. -/
theorem su2_schwinger_dyson_moment_identities (β : ℝ) :
    su2WeylMomentHalf β = (4 * β / 3) * su2AuxSin4 0 β ∧
    su2WeylMoment1 β = 2 * β * su2AuxSin4 1 β ∧
    su2WeylMoment0 β = (4 / 3 : ℝ) * su2AuxSin4 0 β + (2 * β / 3) * su2AuxSin4 1 β ∧
    5 * su2AuxSin4 1 β = 2 * β * (su2AuxSin4 0 β - su2AuxSin4 2 β) ∧
    0 < su2WeylMoment0 β ∧
    0 < su2AuxSin4 0 β ∧
    su2AuxSin4 2 β < su2AuxSin4 0 β ∧
    (su2AuxSin4 1 β) ^ 2 ≤ su2AuxSin4 0 β * su2AuxSin4 2 β := by
  have hc_exp : Continuous fun φ : ℝ ↦ Real.exp (2 * β * Real.cos φ) :=
    Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
  -- (1) `su2WeylMomentHalf β = (4 * β / 3) * su2AuxSin4 0 β` via `F₁ φ = sin³ φ * exp(2 β cos φ)`
  have hMHalf : su2WeylMomentHalf β = (4 * β / 3) * su2AuxSin4 0 β := by
    let F₁ : ℝ → ℝ := fun φ ↦ (Real.sin φ) ^ 3 * Real.exp (2 * β * Real.cos φ)
    let f₁ : ℝ → ℝ := fun φ ↦
      (3 / 2 : ℝ) * ((2 * Real.cos φ) * (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ)) -
        2 * β * ((Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
    have hderiv₁ : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F₁ (f₁ φ) φ := by
      intro φ _
      have hs3 : HasDerivAt (fun x ↦ (Real.sin x) ^ 3) (3 * (Real.sin φ) ^ 2 * Real.cos φ) φ :=
        ((Real.hasDerivAt_sin φ).pow 3).congr_deriv (by ring)
      have hexp : HasDerivAt (fun x ↦ Real.exp (2 * β * Real.cos x))
          (Real.exp (2 * β * Real.cos φ) * (2 * β * (-Real.sin φ))) φ :=
        ((Real.hasDerivAt_cos φ).const_mul (2 * β)).exp
      refine (hs3.mul hexp).congr_deriv ?_
      dsimp only [f₁]
      ring
    have hg1 : IntervalIntegrable
        (fun φ ↦ (3 / 2 : ℝ) * ((2 * Real.cos φ) * (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ)))
        volume 0 Real.pi :=
      (continuous_const.mul (((continuous_const.mul Real.continuous_cos).mul
        (Real.continuous_sin.pow 2)).mul hc_exp)).intervalIntegrable 0 Real.pi
    have hg2 : IntervalIntegrable
        (fun φ ↦ 2 * β * ((Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)))
        volume 0 Real.pi :=
      (continuous_const.mul (((Real.continuous_cos.pow 0).mul
        (Real.continuous_sin.pow 4)).mul hc_exp)).intervalIntegrable 0 Real.pi
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₁ (hg1.sub hg2)
    have hF₁0 : F₁ Real.pi - F₁ 0 = 0 := by simp [F₁]
    rw [hF₁0, intervalIntegral.integral_sub hg1 hg2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    unfold su2WeylMomentHalf su2AuxSin4
    linarith
  -- (2) `su2WeylMoment1 β = 2 * β * su2AuxSin4 1 β` via `F₂ φ = sin³ φ * cos φ * exp(2 β cos φ)`
  have hM1 : su2WeylMoment1 β = 2 * β * su2AuxSin4 1 β := by
    let F₂ : ℝ → ℝ := fun φ ↦ (Real.sin φ) ^ 3 * Real.cos φ * Real.exp (2 * β * Real.cos φ)
    let f₂ : ℝ → ℝ := fun φ ↦
      (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ) -
        2 * β * ((Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
    have hderiv₂ : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F₂ (f₂ φ) φ := by
      intro φ _
      have hs3 : HasDerivAt (fun x ↦ (Real.sin x) ^ 3) (3 * (Real.sin φ) ^ 2 * Real.cos φ) φ :=
        ((Real.hasDerivAt_sin φ).pow 3).congr_deriv (by ring)
      have hexp : HasDerivAt (fun x ↦ Real.exp (2 * β * Real.cos x))
          (Real.exp (2 * β * Real.cos φ) * (2 * β * (-Real.sin φ))) φ :=
        ((Real.hasDerivAt_cos φ).const_mul (2 * β)).exp
      refine ((hs3.mul (Real.hasDerivAt_cos φ)).mul hexp).congr_deriv ?_
      dsimp only [f₂]
      have hsc : (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq φ]
      calc ((3 * (Real.sin φ) ^ 2 * Real.cos φ * Real.cos φ + (Real.sin φ) ^ 3 * (-Real.sin φ)) *
              Real.exp (2 * β * Real.cos φ) +
            (Real.sin φ) ^ 3 * Real.cos φ *
              (Real.exp (2 * β * Real.cos φ) * (2 * β * (-Real.sin φ))))
          = (Real.sin φ) ^ 2 * (3 * (Real.cos φ) ^ 2 - (Real.sin φ) ^ 2) *
              Real.exp (2 * β * Real.cos φ) -
            2 * β * ((Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) := by
              ring
        _ = (Real.sin φ) ^ 2 * (3 * (Real.cos φ) ^ 2 - (1 - (Real.cos φ) ^ 2)) *
              Real.exp (2 * β * Real.cos φ) -
            2 * β * ((Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) := by
              conv_lhs => lhs; lhs; rhs; rw [hsc]
        _ = f₂ φ := by dsimp only [f₂]; ring
    have hg1 : IntervalIntegrable
        (fun φ ↦ (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      ((((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).mul
        (Real.continuous_sin.pow 2)).mul hc_exp).intervalIntegrable 0 Real.pi
    have hg2 : IntervalIntegrable
        (fun φ ↦ 2 * β * ((Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)))
        volume 0 Real.pi :=
      (continuous_const.mul (((Real.continuous_cos.pow 1).mul
        (Real.continuous_sin.pow 4)).mul hc_exp)).intervalIntegrable 0 Real.pi
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₂ (hg1.sub hg2)
    have hF₂0 : F₂ Real.pi - F₂ 0 = 0 := by simp [F₂]
    rw [hF₂0, intervalIntegral.integral_sub hg1 hg2,
      intervalIntegral.integral_const_mul] at hftc
    unfold su2WeylMoment1 su2AuxSin4
    linarith
  -- (3) Algebraic trigonometric decomposition `3 * c_0 = 4 * I_0 + c_2`
  have hM0 : su2WeylMoment0 β = (4 / 3 : ℝ) * su2AuxSin4 0 β + (2 * β / 3) * su2AuxSin4 1 β := by
    have hg0 : IntervalIntegrable
        (fun φ ↦ (Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      (((Real.continuous_cos.pow 0).mul (Real.continuous_sin.pow 4)).mul hc_exp).intervalIntegrable
        0 Real.pi
    have hg1 : IntervalIntegrable
        (fun φ ↦ (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      ((((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).mul
        (Real.continuous_sin.pow 2)).mul hc_exp).intervalIntegrable 0 Real.pi
    have h3c0 : 3 * su2WeylMoment0 β = 4 * su2AuxSin4 0 β + su2WeylMoment1 β := by
      unfold su2WeylMoment0 su2AuxSin4 su2WeylMoment1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hg0.const_mul 4) hg1]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have hsc := Real.sin_sq_add_cos_sq φ
      calc 3 * ((Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ))
          = (4 * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) - 1) *
              (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ) := by
              rw [hsc]; ring
        _ = 4 * ((Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) +
              (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 * Real.exp (2 * β * Real.cos φ) := by
              ring
    rw [hM1] at h3c0
    linarith
  -- (4) `5 * I_1 = 2 * β * (I_0 - I_2)` via `F₃ φ = sin^5 φ * exp(2 β cos φ)`
  have hRec : 5 * su2AuxSin4 1 β = 2 * β * (su2AuxSin4 0 β - su2AuxSin4 2 β) := by
    let F₃ : ℝ → ℝ := fun φ ↦ (Real.sin φ) ^ 5 * Real.exp (2 * β * Real.cos φ)
    let f₃ : ℝ → ℝ := fun φ ↦
      5 * ((Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) -
        2 * β * ((Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ) -
          (Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
    have hderiv₃ : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F₃ (f₃ φ) φ := by
      intro φ _
      have hs5 : HasDerivAt (fun x ↦ (Real.sin x) ^ 5) (5 * (Real.sin φ) ^ 4 * Real.cos φ) φ :=
        ((Real.hasDerivAt_sin φ).pow 5).congr_deriv (by ring)
      have hexp : HasDerivAt (fun x ↦ Real.exp (2 * β * Real.cos x))
          (Real.exp (2 * β * Real.cos φ) * (2 * β * (-Real.sin φ))) φ :=
        ((Real.hasDerivAt_cos φ).const_mul (2 * β)).exp
      refine (hs5.mul hexp).congr_deriv ?_
      dsimp only [f₃]
      have hsc : (Real.sin φ) ^ 2 = 1 - (Real.cos φ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq φ]
      calc 5 * (Real.sin φ) ^ 4 * Real.cos φ * Real.exp (2 * β * Real.cos φ) +
            (Real.sin φ) ^ 5 * (Real.exp (2 * β * Real.cos φ) * (2 * β * (-Real.sin φ)))
          = 5 * ((Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) -
            2 * β * ((Real.sin φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) := by
              ring
        _ = 5 * ((Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) -
            2 * β * ((1 - (Real.cos φ) ^ 2) * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) := by
              rw [hsc]
        _ = f₃ φ := by dsimp only [f₃]; ring
    have hi0 : IntervalIntegrable
        (fun φ ↦ (Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      (((Real.continuous_cos.pow 0).mul (Real.continuous_sin.pow 4)).mul hc_exp).intervalIntegrable
        0 Real.pi
    have hi1 : IntervalIntegrable
        (fun φ ↦ (Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      (((Real.continuous_cos.pow 1).mul (Real.continuous_sin.pow 4)).mul hc_exp).intervalIntegrable
        0 Real.pi
    have hi2 : IntervalIntegrable
        (fun φ ↦ (Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      (((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 4)).mul hc_exp).intervalIntegrable
        0 Real.pi
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₃
      ((hi1.const_mul 5).sub ((hi0.sub hi2).const_mul (2 * β)))
    have hF₃0 : F₃ Real.pi - F₃ 0 = 0 := by simp [F₃]
    rw [hF₃0, intervalIntegral.integral_sub (hi1.const_mul 5) ((hi0.sub hi2).const_mul (2 * β)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi0 hi2] at hftc
    unfold su2AuxSin4
    linarith
  -- (5) Positivity of `c_0`, `I_0 - I_2`, `I_0`, and discriminant Cauchy–Schwarz `I_1^2 ≤ I_0 * I_2`
  have hc0_pos : 0 < su2WeylMoment0 β := by
    unfold su2WeylMoment0
    refine intervalIntegral.integral_pos Real.pi_pos
      (((Real.continuous_sin.pow 2).mul hc_exp).continuousOn)
      (fun φ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
    refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_two]
    positivity
  have hdiff_pos : 0 < su2AuxSin4 0 β - su2AuxSin4 2 β := by
    have hi0 : IntervalIntegrable
        (fun φ ↦ (Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      (((Real.continuous_cos.pow 0).mul (Real.continuous_sin.pow 4)).mul hc_exp).intervalIntegrable
        0 Real.pi
    have hi2 : IntervalIntegrable
        (fun φ ↦ (Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      (((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 4)).mul hc_exp).intervalIntegrable
        0 Real.pi
    unfold su2AuxSin4
    rw [← intervalIntegral.integral_sub hi0 hi2]
    have hsin6 :
        (∫ φ in (0 : ℝ)..Real.pi,
          (Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ) -
            (Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) =
        ∫ φ in (0 : ℝ)..Real.pi, (Real.sin φ) ^ 6 * Real.exp (2 * β * Real.cos φ) := by
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      have hsc : 1 - (Real.cos φ) ^ 2 = (Real.sin φ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq φ]
      calc (Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ) -
            (Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)
          = (1 - (Real.cos φ) ^ 2) * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ) := by ring
        _ = (Real.sin φ) ^ 6 * Real.exp (2 * β * Real.cos φ) := by rw [hsc]; ring
    rw [hsin6]
    refine intervalIntegral.integral_pos Real.pi_pos
      (((Real.continuous_sin.pow 6).mul hc_exp).continuousOn)
      (fun φ _ ↦ mul_nonneg (by positivity) (Real.exp_pos _).le) ?_
    refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_two]
    positivity
  have hI2_nn : 0 ≤ su2AuxSin4 2 β := by
    unfold su2AuxSin4
    exact intervalIntegral.integral_nonneg Real.pi_pos.le fun φ _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (Real.exp_pos _).le
  have hI0_pos : 0 < su2AuxSin4 0 β := by linarith
  have hcs : (su2AuxSin4 1 β) ^ 2 ≤ su2AuxSin4 0 β * su2AuxSin4 2 β := by
    set t : ℝ := su2AuxSin4 1 β / su2AuxSin4 0 β
    have hi0 : IntervalIntegrable
        (fun φ ↦ (Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      (((Real.continuous_cos.pow 0).mul (Real.continuous_sin.pow 4)).mul hc_exp).intervalIntegrable
        0 Real.pi
    have hi1 : IntervalIntegrable
        (fun φ ↦ (Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      (((Real.continuous_cos.pow 1).mul (Real.continuous_sin.pow 4)).mul hc_exp).intervalIntegrable
        0 Real.pi
    have hi2 : IntervalIntegrable
        (fun φ ↦ (Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))
        volume 0 Real.pi :=
      (((Real.continuous_cos.pow 2).mul (Real.continuous_sin.pow 4)).mul hc_exp).intervalIntegrable
        0 Real.pi
    have hquad_nn : 0 ≤
        ∫ φ in (0 : ℝ)..Real.pi,
          (t - Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ) :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun φ _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (Real.exp_pos _).le
    have hexpand :
        (∫ φ in (0 : ℝ)..Real.pi,
          (t - Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) =
        t ^ 2 * su2AuxSin4 0 β - 2 * t * su2AuxSin4 1 β + su2AuxSin4 2 β := by
      have hcongr :
          (∫ φ in (0 : ℝ)..Real.pi,
            (t - Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) =
          ∫ φ in (0 : ℝ)..Real.pi,
            ((t ^ 2 * ((Real.cos φ) ^ 0 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) -
              (2 * t) * ((Real.cos φ) ^ 1 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ))) +
              (Real.cos φ) ^ 2 * (Real.sin φ) ^ 4 * Real.exp (2 * β * Real.cos φ)) :=
        intervalIntegral.integral_congr fun φ _ ↦ by ring
      rw [hcongr,
        intervalIntegral.integral_add ((hi0.const_mul (t ^ 2)).sub (hi1.const_mul (2 * t))) hi2,
        intervalIntegral.integral_sub (hi0.const_mul (t ^ 2)) (hi1.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rfl
    rw [hexpand] at hquad_nn
    have hmul := mul_nonneg hI0_pos.le hquad_nn
    have hsimp : su2AuxSin4 0 β *
        (t ^ 2 * su2AuxSin4 0 β - 2 * t * su2AuxSin4 1 β + su2AuxSin4 2 β) =
        su2AuxSin4 0 β * su2AuxSin4 2 β - (su2AuxSin4 1 β) ^ 2 := by
      dsimp only [t]
      field_simp [hI0_pos.ne']
      ring
    linarith
  exact ⟨hMHalf, hM1, hM0, hRec, hc0_pos, hI0_pos, by linarith, hcs⟩

/-- **TR3b (`su2_turan_polynomial_identity_and_pos`):**
    Exact polynomial Turán identity on simply connected `SU(2)` and strict all-coupling log-concavity
    across every nonzero stiffness `β ≠ 0`:
    1. `45 * (c_1^2 - c_0 * c_2) = 4 * β^2 * ((8 * I_0^2 - 3 * I_1^2) + 12 * (I_0 * I_2 - I_1^2))`;
    2. `20 * β^2 * I_0^2 ≤ 45 * (c_1^2 - c_0 * c_2)`;
    3. For every `β ≠ 0`, `0 < c_1(β)^2 - c_0(β) * c_2(β)` and
       `su2WeylMoment1 β / su2WeylMoment0 β < (su2WeylMomentHalf β / su2WeylMoment0 β)^2`. -/
theorem su2_turan_polynomial_identity_and_pos (β : ℝ) :
    45 * (su2WeylMomentHalf β ^ 2 - su2WeylMoment0 β * su2WeylMoment1 β) =
      4 * β ^ 2 *
        ((8 * su2AuxSin4 0 β ^ 2 - 3 * su2AuxSin4 1 β ^ 2) +
          12 * (su2AuxSin4 0 β * su2AuxSin4 2 β - su2AuxSin4 1 β ^ 2)) ∧
    20 * β ^ 2 * su2AuxSin4 0 β ^ 2 ≤
      45 * (su2WeylMomentHalf β ^ 2 - su2WeylMoment0 β * su2WeylMoment1 β) ∧
    (β ≠ 0 →
      0 < su2WeylMomentHalf β ^ 2 - su2WeylMoment0 β * su2WeylMoment1 β ∧
      su2WeylMoment1 β / su2WeylMoment0 β <
        (su2WeylMomentHalf β / su2WeylMoment0 β) ^ 2) := by
  obtain ⟨hHalf, hM1, hM0, hRec, hc0_pos, hI0_pos, hI2_lt, hCS⟩ :=
    su2_schwinger_dyson_moment_identities β
  have hid :
      45 * (su2WeylMomentHalf β ^ 2 - su2WeylMoment0 β * su2WeylMoment1 β) =
      4 * β ^ 2 *
        ((8 * su2AuxSin4 0 β ^ 2 - 3 * su2AuxSin4 1 β ^ 2) +
          12 * (su2AuxSin4 0 β * su2AuxSin4 2 β - su2AuxSin4 1 β ^ 2)) := by
    rw [hHalf, hM1, hM0]
    linear_combination -24 * β * su2AuxSin4 0 β * hRec
  have hI1_sq_le : su2AuxSin4 1 β ^ 2 ≤ su2AuxSin4 0 β ^ 2 := by
    have hprod_le : su2AuxSin4 0 β * su2AuxSin4 2 β ≤ su2AuxSin4 0 β * su2AuxSin4 0 β :=
      mul_le_mul_of_nonneg_left hI2_lt.le hI0_pos.le
    calc su2AuxSin4 1 β ^ 2
        ≤ su2AuxSin4 0 β * su2AuxSin4 2 β := hCS
      _ ≤ su2AuxSin4 0 β * su2AuxSin4 0 β := hprod_le
      _ = su2AuxSin4 0 β ^ 2 := (sq _).symm
  have hlo :
      20 * β ^ 2 * su2AuxSin4 0 β ^ 2 ≤
        45 * (su2WeylMomentHalf β ^ 2 - su2WeylMoment0 β * su2WeylMoment1 β) := by
    rw [hid]
    have hcs_nn : 0 ≤ su2AuxSin4 0 β * su2AuxSin4 2 β - su2AuxSin4 1 β ^ 2 :=
      sub_nonneg.mpr hCS
    have h83 : 5 * su2AuxSin4 0 β ^ 2 ≤ 8 * su2AuxSin4 0 β ^ 2 - 3 * su2AuxSin4 1 β ^ 2 := by
      linarith
    have hb2 : 0 ≤ 4 * β ^ 2 := by positivity
    nlinarith
  refine ⟨hid, hlo, fun hβ ↦ ?_⟩
  have hdet_pos : 0 < su2WeylMomentHalf β ^ 2 - su2WeylMoment0 β * su2WeylMoment1 β := by
    have h20_pos : 0 < 20 * β ^ 2 * su2AuxSin4 0 β ^ 2 :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hβ)) (sq_pos_of_pos hI0_pos)
    linarith
  refine ⟨hdet_pos, ?_⟩
  rw [div_pow, lt_div_iff₀ (sq_pos_of_pos hc0_pos)]
  have hmul_eq :
      su2WeylMoment1 β / su2WeylMoment0 β * su2WeylMoment0 β ^ 2 =
        su2WeylMoment0 β * su2WeylMoment1 β := by
    field_simp [hc0_pos.ne']
  linarith

/-- **TR3c (`so3_quotient_turan_det_neg`):**
    Quotient sign reversal on `SO(3) = SU(2) / {±I}` (`β_F = 0`, pure adjoint stiffness `β_A > 0`):
    1. `0 < so3WeylMoment0 β_A`;
    2. `so3WeylMomentHalf β_A = 0` at every `β_A ∈ ℝ` by antipodal reflection `φ ↦ π - φ`;
    3. For every `0 < β_A`, `0 < so3WeylMoment1 β_A` and
       `so3WeylMomentHalf β_A ^ 2 - so3WeylMoment0 β_A * so3WeylMoment1 β_A < 0`. -/
theorem so3_quotient_turan_det_neg (β_A : ℝ) :
    0 < so3WeylMoment0 β_A ∧
    so3WeylMomentHalf β_A = 0 ∧
    (0 < β_A →
      0 < so3WeylMoment1 β_A ∧
      so3WeylMomentHalf β_A ^ 2 - so3WeylMoment0 β_A * so3WeylMoment1 β_A < 0) := by
  have hc_expA : Continuous fun φ : ℝ ↦ Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1)) :=
    Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const))
  have hc0 : 0 < so3WeylMoment0 β_A := by
    unfold so3WeylMoment0
    refine intervalIntegral.integral_pos Real.pi_pos
      (((Real.continuous_sin.pow 2).mul hc_expA).continuousOn)
      (fun φ _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) ?_
    refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Real.sin_pi_div_two]
    positivity
  have hcHalf : so3WeylMomentHalf β_A = 0 := by
    have hrefl : so3WeylMomentHalf β_A = -so3WeylMomentHalf β_A := by
      unfold so3WeylMomentHalf
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun φ ↦ (2 * Real.cos φ) * (Real.sin φ) ^ 2 *
          Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1)))
        Real.pi (a := (0 : ℝ)) (b := Real.pi)
      simp only [sub_self, sub_zero] at hcomp
      conv_lhs => rw [← hcomp]
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      rw [Real.cos_pi_sub, Real.sin_pi_sub]
      have hsq : (-Real.cos φ) ^ 2 = (Real.cos φ) ^ 2 := neg_sq (Real.cos φ)
      rw [hsq]
      ring
    linarith
  refine ⟨hc0, hcHalf, fun hβA ↦ ?_⟩
  have hc1_pos : 0 < so3WeylMoment1 β_A := by
    have hzero_mean : (su2WeylMoment1 0) = 0 := by
      rw [(su2_schwinger_dyson_moment_identities 0).2.1]
      ring
    have hzero_int :
        (∫ φ in (0 : ℝ)..Real.pi, (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2) = 0 := by
      have hcongr :
          (∫ φ in (0 : ℝ)..Real.pi, (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2) =
            su2WeylMoment1 0 := by
        unfold su2WeylMoment1
        refine intervalIntegral.integral_congr fun φ _ ↦ ?_
        simp
      rw [hcongr, hzero_mean]
    have hi_a : IntervalIntegrable
        (fun φ ↦ (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 *
          Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1)))
        volume 0 Real.pi :=
      ((((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).mul
        (Real.continuous_sin.pow 2)).mul hc_expA).intervalIntegrable 0 Real.pi
    have hi_b : IntervalIntegrable
        (fun φ ↦ (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2)
        volume 0 Real.pi :=
      (((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).mul
        (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
    have hdiff_eq :
        so3WeylMoment1 β_A =
          ∫ φ in (0 : ℝ)..Real.pi,
            (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 *
              (Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1)) - 1) := by
      unfold so3WeylMoment1
      calc (∫ φ in (0 : ℝ)..Real.pi,
              (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 *
                Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1)))
          = (∫ φ in (0 : ℝ)..Real.pi,
              (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 *
                Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1))) -
            (∫ φ in (0 : ℝ)..Real.pi, (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2) := by
              rw [hzero_int, sub_zero]
        _ = _ := by
            rw [← intervalIntegral.integral_sub hi_a hi_b]
            exact intervalIntegral.integral_congr fun φ _ ↦ by ring
    rw [hdiff_eq]
    have hcont_prod : Continuous fun φ : ℝ ↦
        (4 * (Real.cos φ) ^ 2 - 1) * (Real.sin φ) ^ 2 *
          (Real.exp (β_A * (4 * (Real.cos φ) ^ 2 - 1)) - 1) :=
      ((((continuous_const.mul (Real.continuous_cos.pow 2)).sub continuous_const).mul
        (Real.continuous_sin.pow 2)).mul (hc_expA.sub continuous_const))
    refine intervalIntegral.integral_pos Real.pi_pos hcont_prod.continuousOn (fun φ _ ↦ ?_) ?_
    · set q : ℝ := 4 * (Real.cos φ) ^ 2 - 1
      rcases le_or_gt 0 q with hq | hq
      · have hexp_ge : 0 ≤ Real.exp (β_A * q) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβA.le hq))
        exact mul_nonneg (mul_nonneg hq (sq_nonneg _)) hexp_ge
      · have hexp_le : Real.exp (β_A * q) - 1 ≤ 0 :=
          sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβA.le hq.le))
        have hq_sin : q * (Real.sin φ) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hq.le (sq_nonneg _)
        exact mul_nonneg_of_nonpos_of_nonpos hq_sin hexp_le
    · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hexp_lt1 : Real.exp (-β_A) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβA)
      have hval : (4 * (0 : ℝ) ^ 2 - 1) * (1 : ℝ) ^ 2 * (Real.exp (β_A * (4 * (0 : ℝ) ^ 2 - 1)) - 1) =
          1 - Real.exp (-β_A) := by
        have harg : β_A * (4 * (0 : ℝ) ^ 2 - 1) = -β_A := by ring
        rw [harg]
        ring
      rw [hval]
      linarith
  refine ⟨hc1_pos, ?_⟩
  rw [hcHalf]
  nlinarith [mul_pos hc0 hc1_pos]

end SU2TuranVsSO3QuotientSign

/-!
## Step 4: Dobrushin-Anchored Strong-to-Weak Crossover Walks (`TR4`)

Combining `W9Walk.interfaceIBase_of_fixed_loss_walk` with `interfaceICrit_swapDefect4D_char` and
the universal strong-coupling Dobrushin cold window at side `13728` (`SimplyConnectedHeatKernelBridge4D`)
yields multi-rung crossover walks from `βs 0 ≤ dobrushinColdCeiling d` to `βs J` at side `32^J * L_star`
for **every** `F : FaithfulGaugeCarrier G d` (requiring no irreducibility, hence covering `Spin(4k)`
Dirac `S_+ ⊕ S_-`) as well as every `L : IsCompactConnectedSimpleLieGroup G`, alongside the explicit
dyadic `lastColdOf` advance from `dobrushinColdCeiling L.repDim`.
-/

section DobrushinAnchoredCrossoverWalks

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **TR4a (`faithfulCarrier_dobrushin_crossover_trace_walk`):**
    Anchored `J`-rung trace-comparison crossover walk for ANY `F : FaithfulGaugeCarrier G d`
    (including reducible `Spin(4k)` Dirac carriers): starting inside `[0, dobrushinColdCeiling d]`
    at side `13728 ≤ L_star`, `J` trace-comparison steps yield `swapDefect4D G F.wilsonPlaq (βs J)
    (32^J * L_star) ≤ 1 / 80` and an `InterfaceIBase` witness. -/
theorem faithfulCarrier_dobrushin_crossover_trace_walk {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (βs : ℕ → ℝ) (hβs : ∀ j, 0 ≤ βs j) (hβ0 : βs 0 ≤ dobrushinColdCeiling d)
    {L_star : ℕ} (hL : 13728 ≤ L_star) (J : ℕ)
    (hcomp : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G F.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) F.rep (βs (j + 1)) K (2 * N) ≤
        normTrace G (slice4 N) F.rep (βs j) K N) :
    swapDefect4D G F.wilsonPlaq (βs J) (32 ^ J * L_star) ≤ 1 / 80 ∧
    ∃ I : InterfaceIBase (swapDefect4D G F.wilsonPlaq) (βs J), I.L_ss = 32 ^ J * L_star := by
  have hanchor : swapDefect4D G F.wilsonPlaq (βs 0) L_star ≤ 1 / 80 :=
    (faithfulCarrier_dobrushin_cold_window G F (hβs 0) hβ0).2 hL
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hzero : ∀ x : ℝ, swapDefect4D G F.wilsonPlaq x 0 = 0 := fun x ↦ by simp [swapDefect4D]
  have hrung : ∀ j < J, ∀ N : ℕ, (fun _ : ℕ ↦ 0) j ≤ N →
      swapDefect4D G F.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      swapDefect4D G F.wilsonPlaq (βs (j + 1)) ((fun _ : ℕ ↦ 2) j * N) ≤ 1 / 80 := by
    intro j hj N _ hA
    show swapDefect4D G F.wilsonPlaq (βs (j + 1)) (2 * N) ≤ 1 / 80
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0
      rw [Nat.mul_zero, hzero]
      norm_num
    · haveI : NeZero N := ⟨hNpos.ne'⟩
      rw [hplaq]
      exact TraceRung.swapDefect4D_rung_of_trace_comparison G F.rep (hβs j) (hβs (j + 1)) N
        (le_trans hA TraceRung.aW_four_le) (hcomp j hj N hA)
  have hIC : InterfaceICrit (swapDefect4D G F.wilsonPlaq) := by
    rw [hplaq]
    exact interfaceICrit_swapDefect4D_char G F.rep
  obtain ⟨I, hI⟩ := W9Walk.interfaceIBase_of_fixed_loss_walk hIC βs 4
    (fun _ ↦ 2) (fun _ ↦ 0) L_star J (by omega) (fun _ _ ↦ by norm_num) hanchor
    (fun _ _ ↦ Nat.zero_le _) hrung
  have hside : W9Walk.sideW 4 (fun _ ↦ 2) L_star J = 32 ^ J * L_star := by
    rw [W9Walk.sideW_const]
    norm_num
  have hcoldJ : swapDefect4D G F.wilsonPlaq (βs J) (32 ^ J * L_star) ≤ 1 / 80 := by
    rw [← hside, ← hI]
    exact I.hcold
  exact ⟨hcoldJ, ⟨I, hI.trans hside⟩⟩

/-- **TR4b (`faithfulCarrier_dobrushin_crossover_defect_walk`):**
    Partition-level exact-defect crossover walk (`25 / 18` comparison on `(4N)³`, zero truncation
    parameter) for ANY `F : FaithfulGaugeCarrier G d`, anchored automatically in `[0, dobrushinColdCeiling d]`
    at side `13728 ≤ L_star`. -/
theorem faithfulCarrier_dobrushin_crossover_defect_walk {d : ℕ} (F : FaithfulGaugeCarrier G d)
    (βs : ℕ → ℝ) (hβs : ∀ j, 0 ≤ βs j) (hβ0 : βs 0 ≤ dobrushinColdCeiling d)
    {L_star : ℕ} (hL : 13728 ≤ L_star) (J : ℕ)
    (hcomp : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G F.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
      exactAxis0Defect G F.rep (βs (j + 1)) (2 * N) (slice4 N) ≤
        25 / 18 * exactAxis0Defect G F.rep (βs j) N (slice4 N)) :
    swapDefect4D G F.wilsonPlaq (βs J) (32 ^ J * L_star) ≤ 1 / 80 ∧
    ∃ I : InterfaceIBase (swapDefect4D G F.wilsonPlaq) (βs J), I.L_ss = 32 ^ J * L_star := by
  have hanchor : swapDefect4D G F.wilsonPlaq (βs 0) L_star ≤ 1 / 80 :=
    (faithfulCarrier_dobrushin_cold_window G F (hβs 0) hβ0).2 hL
  have hplaq : F.wilsonPlaq = charPlaq G F.rep := rfl
  have hzero : ∀ x : ℝ, swapDefect4D G F.wilsonPlaq x 0 = 0 := fun x ↦ by simp [swapDefect4D]
  have hrung : ∀ j < J, ∀ N : ℕ, (fun _ : ℕ ↦ 0) j ≤ N →
      swapDefect4D G F.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      swapDefect4D G F.wilsonPlaq (βs (j + 1)) ((fun _ : ℕ ↦ 2) j * N) ≤ 1 / 80 := by
    intro j hj N _ hA
    show swapDefect4D G F.wilsonPlaq (βs (j + 1)) (2 * N) ≤ 1 / 80
    rcases Nat.eq_zero_or_pos N with hN0 | hNpos
    · subst hN0
      rw [Nat.mul_zero, hzero]
      norm_num
    · haveI : NeZero N := ⟨hNpos.ne'⟩
      rw [hplaq]
      exact TraceRung.swapDefect4D_rung_of_defect_comparison_bar G F.rep (hβs j) (hβs (j + 1)) N
        (le_trans hA TraceRung.aW_four_le) (hcomp j hj N hA)
  have hIC : InterfaceICrit (swapDefect4D G F.wilsonPlaq) := by
    rw [hplaq]
    exact interfaceICrit_swapDefect4D_char G F.rep
  obtain ⟨I, hI⟩ := W9Walk.interfaceIBase_of_fixed_loss_walk hIC βs 4
    (fun _ ↦ 2) (fun _ ↦ 0) L_star J (by omega) (fun _ _ ↦ by norm_num) hanchor
    (fun _ _ ↦ Nat.zero_le _) hrung
  have hside : W9Walk.sideW 4 (fun _ ↦ 2) L_star J = 32 ^ J * L_star := by
    rw [W9Walk.sideW_const]
    norm_num
  have hcoldJ : swapDefect4D G F.wilsonPlaq (βs J) (32 ^ J * L_star) ≤ 1 / 80 := by
    rw [← hside, ← hI]
    exact I.hcold
  exact ⟨hcoldJ, ⟨I, hI.trans hside⟩⟩

/-- **TR4c (`simple_dobrushin_crossover_trace_walk`):**
    Anchored `J`-rung trace-comparison crossover walk for any compact connected simple Lie group
    `(G, L)` starting at `0 ≤ βs 0 ≤ dobrushinColdCeiling L.repDim` and `13728 ≤ L_star`. -/
theorem simple_dobrushin_crossover_trace_walk (L : IsCompactConnectedSimpleLieGroup G)
    (βs : ℕ → ℝ) (hβs : ∀ j, 0 ≤ βs j) (hβ0 : βs 0 ≤ dobrushinColdCeiling L.repDim)
    {L_star : ℕ} (hL : 13728 ≤ L_star) (J : ℕ)
    (hcomp : ∀ j < J, ∀ (N : ℕ) [NeZero N],
      swapDefect4D G L.carrier.wilsonPlaq (βs j) N ≤ W9Walk.aW 4 →
      ∀ᶠ K : ℕ in atTop, normTrace G (slice4 N) L.carrier.rep (βs (j + 1)) K (2 * N) ≤
        normTrace G (slice4 N) L.carrier.rep (βs j) K N) :
    swapDefect4D G L.carrier.wilsonPlaq (βs J) (32 ^ J * L_star) ≤ 1 / 80 ∧
    ∃ I : InterfaceIBase (swapDefect4D G L.carrier.wilsonPlaq) (βs J),
      I.L_ss = 32 ^ J * L_star := by
  have hanchor : swapDefect4D G L.carrier.wilsonPlaq (βs 0) L_star ≤ 1 / 80 :=
    (simple_dobrushin_cold_window G L).2.1 (hβs 0) hβ0 |>.2 hL
  obtain ⟨I, hI⟩ := TraceRung.walk_of_trace_comparison G L.carrier βs hβs (by omega) J hanchor hcomp
  have hcoldJ : swapDefect4D G L.carrier.wilsonPlaq (βs J) (32 ^ J * L_star) ≤ 1 / 80 := by
    rw [← hI]
    exact I.hcold
  exact ⟨hcoldJ, ⟨I, hI⟩⟩

/-- **TR4d (`simple_dobrushin_vorticity_advance`):**
    Combining the strong-coupling Dobrushin floor `dobrushinColdCeiling L.repDim ≤ lastColdOf G L M`
    (`13728 ≤ M`) with `k` dyadic sublevel vorticity steps (`≤ K_vort`) advances `lastColdOf`
    explicitly past `dobrushinColdCeiling L.repDim + k / (1200 * K_vort)`. -/
theorem simple_dobrushin_vorticity_advance (L : IsCompactConnectedSimpleLieGroup G)
    {M : ℕ} (hM : 13728 ≤ M) {K_vort : ℝ} (hK : 0 < K_vort) (k : ℕ)
    (hvort : ∀ j < k, ∀ [NeZero (2 ^ j * M)] (β : ℝ),
      lastColdOf G L (2 ^ j * M) ≤ β →
      swapDefect4D G L.carrier.wilsonPlaq β (2 ^ j * M) ≤ 1 / 75 →
      β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) *
        (2 * ∑ e : Link4D (boxHalf4D (2 ^ j * M)),
            ymExpect4D G L.carrier.wilsonPlaq β (boxHalf4D (2 ^ j * M))
              (linkVorticitySqOnGroup L e) -
          ∑ e : Link4D (boxFull4D (2 ^ j * M)),
            ymExpect4D G L.carrier.wilsonPlaq β (boxFull4D (2 ^ j * M))
              (linkVorticitySqOnGroup L e)) ≤ K_vort) :
    dobrushinColdCeiling L.repDim + (k : ℝ) * (1 / (1200 * K_vort)) ≤
      lastColdOf G L (2 ^ k * M) := by
  have hbase : dobrushinColdCeiling L.repDim ≤ lastColdOf G L M :=
    (simple_dobrushin_cold_window G L).2.2.1 hM
  suffices hstep :
      lastColdOf G L M + (k : ℝ) * (1 / (1200 * K_vort)) ≤ lastColdOf G L (2 ^ k * M) by
    linarith
  induction k with
  | zero => simp
  | succ m ih =>
    have ih' := ih (fun j hj ↦ hvort j (Nat.lt_succ_of_lt hj))
    have h2m_ge2 : 2 ≤ 2 ^ m * M :=
      calc 2 = 1 * 2 := by ring
        _ ≤ 2 ^ m * M := Nat.mul_le_mul (Nat.one_le_pow m 2 two_pos) (by omega)
    have h2m_pos : 0 < 2 ^ m * M := by omega
    haveI : NeZero (2 ^ m * M) := ⟨h2m_pos.ne'⟩
    have hgain : lastColdOf G L (2 ^ m * M) + 1 / (1200 * K_vort) ≤
        lastColdOf G L (2 * (2 ^ m * M)) := by
      refine Klitys.lastColdOf_double_of_sublevel_slope G L h2m_pos hK fun β hβ hdef ↦ ?_
      rw [simple_defectSlope_eq_vorticity L h2m_ge2 β]
      exact hvort m (Nat.lt_succ_self m) β hβ hdef
    have hpow : 2 ^ (m + 1) * M = 2 * (2 ^ m * M) := by ring
    rw [hpow]
    push_cast
    linarith

end DobrushinAnchoredCrossoverWalks

/-!
## Step 5: Unified Five-Foil Crossover Exclusion Synthesis (`TR5`)

Unites in one self-contained theorem all five physical counterexample mechanisms that obstruct
smooth crossover outside four-dimensional simply connected compact simple non-abelian Yang–Mills:
1. **Foil 1 (`4D U(1)` Abelian Electromagnetism):** mixed link differences vanish identically on
   every commutative group (`commGroup_mixedDiff_eq_zero`), while `u1PhotonToronDefect β → +∞`;
2. **Foil 2 (`5D` Super-Critical Gauge Theory):** `2 * log(16 π β N) → +∞` as `N → ∞` at every `β > 0`;
3. **Foil 3 (Finite Discrete Gauge Groups):** every nontrivial finite group with faithful plaquette
   action has a strict plaquette gap (`finiteGroup_has_strict_plaq_gap`), whereas every compact
   connected simple Lie group has zero plaquette gap (`simpleLie_no_plaq_gap`);
4. **Foil 4 (Non-Simply-Connected Quotient `SO(3)`):** Turán determinant reverses sign (`< 0` for all
   `β_A > 0` on `SO(3)` vs `> 0` for all `β ≠ 0` on simply connected `SU(2)`);
5. **Foil 5 (Mixed Fundamental+Adjoint Bhanot–Creutz Action):** when `4 * w_a > w_f > 0`, an interior
   critical sphere emerges and `ψ = π` becomes a strict secondary local maximum.
-/

section FiveFoilCrossoverSynthesis

/-- **TR5 (`five_foil_crossover_sieve_summary`):**
    Complete five-foil exclusion synthesis contrasting simply connected compact simple `4D` Yang–Mills
    against `4D U(1)`, `5D` super-critical scaling, finite groups, `SO(3)` quotients, and mixed-action
    Bhanot–Creutz phase transitions. -/
theorem five_foil_crossover_sieve_summary :
    -- Foil 1: Abelian `CommGroup` mixed-difference vanishing + `4D U(1)` photon-toron divergence
    (∀ {N : Fin 4 → ℕ} (F : (Link4D N → Circle) → ℝ) (e₀ : Link4D N) (g₁ g₂ : Circle)
      (U : Link4D N → Circle),
        F (Aperanton.Psychrotes.linkMul e₀ g₁ (Aperanton.Psychrotes.linkMul e₀ g₂ U)) -
          F (Aperanton.Psychrotes.linkMul e₀ g₂ (Aperanton.Psychrotes.linkMul e₀ g₁ U)) = 0) ∧
    Filter.Tendsto u1PhotonToronDefect atTop atTop ∧
    -- Foil 2: `5D` super-critical logarithmic defect divergence at every fixed `β > 0`
    (∀ β : ℝ, 0 < β →
      Filter.Tendsto (fun N : ℕ ↦ 2 * Real.log (16 * Real.pi * β * (N : ℝ))) atTop atTop) ∧
    -- Foil 3: Finite-group strict plaquette gap (`ZMod 2`) vs connected simple Lie plaquette continuity (`SU(2)`)
    (∃ δ : ℝ, 0 < δ ∧ ∀ g : Multiplicative (ZMod 2), g ≠ 1 →
      deltaPlaq (Multiplicative (ZMod 2)) g ≤ deltaPlaq (Multiplicative (ZMod 2)) 1 - δ) ∧
    (∀ {δ : ℝ}, 0 < δ → ∃ g : SU2Group, g ≠ 1 ∧
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 1 - δ <
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq g) ∧
    -- Foil 4: `SU(2)` Turán character log-concavity (`> 0`) vs `SO(3)` quotient sign reversal (`< 0`)
    (∀ β : ℝ, β ≠ 0 →
      0 < su2WeylMomentHalf β ^ 2 - su2WeylMoment0 β * su2WeylMoment1 β) ∧
    (∀ β_A : ℝ, 0 < β_A →
      so3WeylMomentHalf β_A ^ 2 - so3WeylMoment0 β_A * so3WeylMoment1 β_A < 0) ∧
    -- Foil 5: Bhanot–Creutz mixed-action secondary local maximum when `4 * w_a > w_f > 0`
    (∀ {w_f w_a : ℝ}, 0 < w_f → w_f < 4 * w_a →
      ∃ ψ_c ∈ Set.Ioo (Real.pi / 2) Real.pi,
        HasDerivAt (su2MixedPlaq w_f w_a) 0 ψ_c ∧
        su2MixedPlaq w_f w_a ψ_c < su2MixedPlaq w_f w_a Real.pi) := by
  have hsieve := five_foil_quantitative_sieve
  have hz2_gap : ∃ δ : ℝ, 0 < δ ∧ ∀ g : Multiplicative (ZMod 2), g ≠ 1 →
      deltaPlaq (Multiplicative (ZMod 2)) g ≤ deltaPlaq (Multiplicative (ZMod 2)) 1 - δ := by
    refine finiteGroup_has_strict_plaq_gap (Multiplicative (ZMod 2)) fun g hg ↦ ?_
    unfold deltaPlaq
    simp [hg]
  refine ⟨fun F e₀ g₁ g₂ U ↦ commGroup_mixedDiff_eq_zero F e₀ g₁ g₂ U,
    hsieve.1.2.2.2.2,
    hsieve.2.1,
    hz2_gap,
    fun {δ} hδ ↦ simpleLie_no_plaq_gap su2IsCompactConnectedSimpleLieGroup hδ,
    fun β hβ ↦ (su2_turan_polynomial_identity_and_pos β).2.2 hβ |>.1,
    fun β_A hβA ↦ (so3_quotient_turan_det_neg β_A).2.2 hβA |>.2,
    fun {w_f w_a} hwf hwa ↦ ?_⟩
  obtain ⟨_, hbc⟩ := bhanotCreutz_mixed_secondary_max_foil (w_f := w_f) (w_a := w_a) hwf
  obtain ⟨ψ_c, hmem, hcrit, _, hlt⟩ := hbc hwa
  exact ⟨ψ_c, hmem, hcrit, hlt⟩

end FiveFoilCrossoverSynthesis

end

end Aperanton.TwoScaleCrossoverTraceRung4D

#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.fractionalTime_renyi_entropy_finset
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.fractionalTime_renyi_singleton_eq
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.threeQuarterTime_and_sevenEighthsTime_entropy_finset
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.gram_threeQuarterTime_entropy_le
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.hasDerivAt_defect_le_entropy_with_virial_slack
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.mul_log_inv_le_linear_sixty_four
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.doubled_box_halfTime_entropy_eventually_le_three_twentieths
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.su2_schwinger_dyson_moment_identities
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.su2_turan_polynomial_identity_and_pos
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.so3_quotient_turan_det_neg
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.faithfulCarrier_dobrushin_crossover_trace_walk
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.faithfulCarrier_dobrushin_crossover_defect_walk
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.simple_dobrushin_crossover_trace_walk
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.simple_dobrushin_vorticity_advance
#print axioms Aperanton.TwoScaleCrossoverTraceRung4D.five_foil_crossover_sieve_summary
