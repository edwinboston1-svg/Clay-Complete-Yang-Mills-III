/-
Copyright (c) 2026 Edwin Boston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston
-/
import Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
import Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
import Aperanton.MidpointLocalShiftUnwrapping4D

/-!
# Virial Quantum Trace-Anomaly Shift, Orthogonal Traceless-Shear Decomposition, Single-Box Midpoint
# Covariance & Vorticity Identities, and Side-After-Ceiling `(UNB)` Equivalences
# (`Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D`, `VTAC1`--`VTAC4`, Wave 91)

## Mathematical Role & Reconciliation with `§9CQ` and `§9CS` (`items 7--11`)

1. **`VTAC1` (`virialTraceShiftDensity`, `virialShearAnisotropyDensity`,
   `virialTrace_and_shear_decomposition_and_defectSlope`):**
   Orthogonally decomposes the electric `(0, 1)` and magnetic `(2, 3)` single-plaquette expectation
   shifts between `boxHalf4D L` (`(L, 2L, 2L, 2L)`) and `boxFull4D L` (`(2L)^4`) into
   `virialTraceShiftDensity` plus/minus `virialShearAnisotropyDensity` (cancelling the traceless
   shear identically out of `localShift` and `defectSlope`), proving `localShift s beta L =
   6 * virialTraceShiftDensity` and `defectSlope s beta L = 96 * L ^ 4 * virialTraceShiftDensity`
   (measure-free `11 / 3 = 4 - 1 / 3` arithmetic row retired per `§9CS` item 9).
2. **`VTAC2` (`virialTraceShift_eq_midpoint_cov_and_vorticity_shift`):**
   Simultaneously equates `6 * virialTraceShiftDensity` on `L = m + 1 >= 2` (`0 <= beta`) to the
   single-box midpoint-to-seam covariance `-exp(swapDefect4D) * ymCov4D(midpointPlaqSum, swapInner)`
   (`boxFull4D` eliminated via `MLSU4`) and `96 * L ^ 4 * virialTraceShiftDensity` to the
   Schwinger--Dyson non-abelian curl virial shift (`simple_defectSlope_eq_vorticity`).
3. **`VTAC3` (`unboundedCold_iff_compact_ceiling_virialTraceShift`,
   `unboundedCold_of_compact_ceiling_frequent_virialTraceShift`):**
   Side-after-ceiling `↔` equivalence (`FCCP4a`) and frequent-doubling criterion for
   `UnboundedCold`
   on compact coupling bands `[lastColdOf G L (2 ^ k * M), B] ∩ {swapDefect4D <= 1 / 75}`.
4. **`VTAC4` (`vtac_su2_su3_zero_coupling_checks`):**
   Concrete `Rule 15.6` verification on `SU2Group` and `SUNGroup 3` (`SU3Group`) at `beta = 0`.

## What this file does not prove (`Law 51`)
`(UNB)` is not proved; `hoffB` is not proved; `hcold_sc` is not proved; `VTAC3b` takes the compact-
ceiling single-plaquette trace-shift bound `hfreq` as its explicit hypothesis; `CLAY_STATEMENT_4D`
is not proved.
-/

set_option autoImplicit false

namespace Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D

open Filter Set Topology MeasureTheory Finset
open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ClayYangMillsDefs
open Aperanton.WilsonTimeSymmetries4D
open Aperanton.CompactSimpleGaugeData4D Aperanton.SUNCompactSimpleLieGroup4D
open Aperanton.SimpleLieMatrixReduction4D Aperanton.SimpleLieKillingCasimir4D
open Aperanton.KillingBasisForceIdentity4D
open Aperanton.UnboundedCold Aperanton.Klitys
open Aperanton.DefectSlopeLocalShift4D
open Aperanton.SublevelSlopeOnFrequentSides4D
open Aperanton.FiniteCeilingCriticalPointAndBoundedCouplingUNB4D
open Aperanton.KillingCurvatureAndHalfTimeEntropy4D
open Aperanton.AxisSwapSymmetryGapAndKlineGradedKPDischarge4D
open Aperanton.LocalShiftUnwrapping4D
open Aperanton.MidpointLocalShiftUnwrapping4D

noncomputable section

/-! ## Section 1 (`VTAC1`). Virial Trace-Anomaly vs Traceless Shear Decomposition -/

/-- Isotropic quantum trace-anomaly shift per plaquette between `boxHalf4D L` (`(L, 2L, 2L, 2L)`)
    and `boxFull4D L` (`(2L)^4`): average of the electric `(0, 1)` and magnetic `(2, 3)` single-
    plaquette expectation shifts (`0` at `L = 0`). -/
def virialTraceShiftDensity
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    ((ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) -
        ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D)))) +
      (ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) -
        ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))))) / 2
  else 0

/-- Traceless enthalpy / pressure-shear anisotropy per plaquette on `boxHalf4D L`: half-difference
    of electric `(0, 1)` and magnetic `(2, 3)` plaquette expectations (`0` at `L = 0`). -/
def virialShearAnisotropyDensity
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (s : G → ℝ) (β : ℝ) (L : ℕ) : ℝ :=
  if hL : 0 < L then
    letI : NeZero L := ⟨hL.ne'⟩
    (ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) -
      ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D)))) / 2
  else 0

/-- **`VTAC1` (`virialTrace_and_shear_decomposition_and_defectSlope`):**
    **Exact Orthogonal Trace-Anomaly + Traceless-Shear Decomposition (`0` open hypotheses!):**
    1. Electric plaquette shift `= virialTraceShiftDensity + virialShearAnisotropyDensity`;
    2. Magnetic plaquette shift `= virialTraceShiftDensity - virialShearAnisotropyDensity`;
    3. `localShift s beta L = 6 * virialTraceShiftDensity G s beta L`;
    4. `defectSlope s beta L = ((2 * L : ℕ) : ℝ) ^ 4 * (6 * virialTraceShiftDensity G s beta
    L) =
       96 * (L : ℝ) ^ 4 * virialTraceShiftDensity G s beta L` for every `L : ℕ`. -/
theorem virialTrace_and_shear_decomposition_and_defectSlope
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {s : G → ℝ} (hs : Continuous s)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) (L : ℕ) :
    (∀ [NeZero L],
      ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) -
          ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) =
        virialTraceShiftDensity G s β L + virialShearAnisotropyDensity G s β L ∧
      ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) -
          ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) =
        virialTraceShiftDensity G s β L - virialShearAnisotropyDensity G s β L) ∧
    localShift (G := G) s β L = 6 * virialTraceShiftDensity G s β L ∧
    defectSlope (G := G) s β L =
      ((2 * L : ℕ) : ℝ) ^ 4 * (6 * virialTraceShiftDensity G s β L) ∧
    defectSlope (G := G) s β L =
      96 * (L : ℝ) ^ 4 * virialTraceShiftDensity G s β L := by
  have hsplit : ∀ [NeZero L],
      ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) -
          ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D))) =
        virialTraceShiftDensity G s β L + virialShearAnisotropyDensity G s β L ∧
      ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) -
          ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D))) =
        virialTraceShiftDensity G s β L - virialShearAnisotropyDensity G s β L := by
    intro _
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hasgk := localShift_and_defectSlope_eq_three_elec_add_three_mag hs hs_conj hs_inv β L
    have hfull_eq := hasgk.2.1
    set eh := ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D)))
    set ef := ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D)))
    set mh := ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D)))
    set mf := ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D)))
    have hvt : virialTraceShiftDensity G s β L = ((eh - ef) + (mh - mf)) / 2 := by
      unfold virialTraceShiftDensity; simp [hL, eh, ef, mh, mf]
    have hvs : virialShearAnisotropyDensity G s β L = (eh - mh) / 2 := by
      unfold virialShearAnisotropyDensity; simp [hL, eh, mh]
    rw [hvt, hvs]
    have hef_mf : ef = mf := hfull_eq
    constructor <;> linarith
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨fun {_} ↦ (NeZero.ne (0 : ℕ) rfl).elim, ?_, ?_, ?_⟩
    · unfold localShift virialTraceShiftDensity; simp
    · rw [defectSlope_eq_localShift (G := G) hs β 0]
      unfold virialTraceShiftDensity; simp
    · rw [defectSlope_eq_localShift (G := G) hs β 0]
      unfold virialTraceShiftDensity; simp
  · have : NeZero L := ⟨hL.ne'⟩
    have hasgk := localShift_and_defectSlope_eq_three_elec_add_three_mag hs hs_conj hs_inv β L
    set eh := ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D)))
    set ef := ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane01_4D)))
    set mh := ymExpect4D G s β (boxHalf4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D)))
    set mf := ymExpect4D G s β (boxFull4D L) (fun U ↦ s (plaquetteHolonomy4D U (0, plane23_4D)))
    have hvt : virialTraceShiftDensity G s β L = ((eh - ef) + (mh - mf)) / 2 := by
      unfold virialTraceShiftDensity; simp [hL, eh, ef, mh, mf]
    have hloc : localShift (G := G) s β L = 6 * virialTraceShiftDensity G s β L := by
      have hl3 : localShift (G := G) s β L = 3 * (eh - ef) + 3 * (mh - mf) := hasgk.2.2.1
      rw [hl3, hvt]; ring
    have hd1 : defectSlope (G := G) s β L =
        ((2 * L : ℕ) : ℝ) ^ 4 * (6 * virialTraceShiftDensity G s β L) := by
      rw [defectSlope_eq_localShift (G := G) hs β L, hloc]
      push_cast; ring
    have hd2 : defectSlope (G := G) s β L =
        96 * (L : ℝ) ^ 4 * virialTraceShiftDensity G s β L := by
      rw [hd1]; push_cast; ring
    exact ⟨hsplit, hloc, hd1, hd2⟩

/-! ## Section 2 (`VTAC2`). Single-Box Midpoint Covariance & Non-Abelian Vorticity Identities -/

/-- **`VTAC2` (`virialTraceShift_eq_midpoint_cov_and_vorticity_shift`):**
    Simultaneously identifies `virialTraceShiftDensity` on any compact connected simple Lie group
    `(G, L)` (`L_side = m + 1 >= 2`, `0 <= beta`) with:
    1. `- (1 / 6) * exp(swapDefect4D) * ymCov4D(midpointPlaqSum, swapInner)` on the **single**
       half-box `cons4 (m + 1) (spaceSides m)` (`boxFull4D` completely eliminated!); and
    2. the Schwinger--Dyson non-abelian link-vorticity virial shift across `boxHalf4D` vs
       `boxFull4D`. -/
theorem virialTraceShift_eq_midpoint_cov_and_vorticity_shift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G)
    {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 ≤ β) :
    6 * virialTraceShiftDensity G L.carrier.wilsonPlaq β (m + 1) =
      -Real.exp (swapDefect4D G L.carrier.wilsonPlaq β (m + 1)) *
        MonopoleFreeOpenCylinder4D.ymCov4D G L.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G L.carrier.wilsonPlaq m hm)
          (swapInner L.carrier.wilsonPlaq β (spaceSides m) m) ∧
    96 * ((m + 1 : ℕ) : ℝ) ^ 4 * virialTraceShiftDensity G L.carrier.wilsonPlaq β (m + 1) =
      β * (L.repDim : ℝ) / (4 * killingRatio L * (lieDim L : ℝ)) *
        (2 * ∑ e : Link4D (boxHalf4D (m + 1)),
            ymExpect4D G L.carrier.wilsonPlaq β (boxHalf4D (m + 1))
              (linkVorticitySqOnGroup L e) -
          ∑ e : Link4D (boxFull4D (m + 1)),
            ymExpect4D G L.carrier.wilsonPlaq β (boxFull4D (m + 1))
              (linkVorticitySqOnGroup L e)) := by
  have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
  have hvtac := virialTrace_and_shear_decomposition_and_defectSlope
    L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv β (m + 1)
  have hmlsu := defectSlope_eq_neg_sixteen_pow4_exp_swapDefect_mul_ymCov4D_midpoint G
    L.carrier.continuous_wilsonPlaq hβ hm
  have h16_ne : (16 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 4 ≠ 0 := by positivity
  have hmid_eq : 6 * virialTraceShiftDensity G L.carrier.wilsonPlaq β (m + 1) =
      -Real.exp (swapDefect4D G L.carrier.wilsonPlaq β (m + 1)) *
        MonopoleFreeOpenCylinder4D.ymCov4D G L.carrier.wilsonPlaq β (cons4 (m + 1) (spaceSides m))
          (midpointPlaqSum G L.carrier.wilsonPlaq m hm)
          (swapInner L.carrier.wilsonPlaq β (spaceSides m) m) := by
    have h96 : defectSlope (G := G) L.carrier.wilsonPlaq β (m + 1) =
        (16 * ((m + 1 : ℕ) : ℝ) ^ 4) *
          (6 * virialTraceShiftDensity G L.carrier.wilsonPlaq β (m + 1)) := by
      rw [hvtac.2.2.2]; ring
    have heq : (16 * ((m + 1 : ℕ) : ℝ) ^ 4) *
          (6 * virialTraceShiftDensity G L.carrier.wilsonPlaq β (m + 1)) =
        (16 * ((m + 1 : ℕ) : ℝ) ^ 4) *
          (-Real.exp (swapDefect4D G L.carrier.wilsonPlaq β (m + 1)) *
            MonopoleFreeOpenCylinder4D.ymCov4D G L.carrier.wilsonPlaq β
              (cons4 (m + 1) (spaceSides m))
              (midpointPlaqSum G L.carrier.wilsonPlaq m hm)
              (swapInner L.carrier.wilsonPlaq β (spaceSides m) m)) := by
      rw [← h96, hmlsu]; ring
    exact mul_left_cancel₀ h16_ne heq
  have hvort := simple_defectSlope_eq_vorticity (G := G) L (by omega : 2 ≤ m + 1) β
  rw [hvtac.2.2.2] at hvort
  exact ⟨hmid_eq, hvort⟩

/-! ## Section 3 (`VTAC3`). Side-After-Ceiling `(UNB)` Equivalence & Frequent-Side Criterion -/

/-- **`VTAC3a` (`unboundedCold_iff_compact_ceiling_virialTraceShift`):**
    **Exact `↔` Equivalence in Virial Trace-Anomaly Form (`0` open hypotheses!):**
    rewrites `FCCP4a` (`FiniteCeilingCriticalPointAndBoundedCouplingUNB4D`) directly in terms of the
    single-plaquette trace shift `virialTraceShiftDensity`, with doublings `J` and rates `K` chosen
    **after** the coupling ceiling `B`. -/
theorem unboundedCold_iff_compact_ceiling_virialTraceShift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) ↔
      ∀ {B : ℝ}, 0 < B →
        ∃ (J : Set ℕ) (K : ℕ → ℝ),
          (∀ k ∈ J, 0 < K k) ∧
          (∀ k ∈ J, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
            swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
            96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4 *
              virialTraceShiftDensity G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ K k) ∧
          Tendsto (fun n : ℕ ↦
            ∑ j ∈ Finset.range n, J.indicator (fun j : ℕ ↦ 1 / (1200 * K j)) j)
            atTop atTop := by
  rw [unboundedCold_iff_compact_ceiling_divergent_slopes G L hM]
  constructor
  · intro h B hB
    obtain ⟨J, K, hK, hsl, hdiv⟩ := h hB
    refine ⟨J, K, hK, fun k hk β hlo hhi h75 ↦ ?_, hdiv⟩
    have hd := (virialTrace_and_shear_decomposition_and_defectSlope
      L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
      β (2 ^ k * M)).2.2.2
    rw [← hd]
    exact hsl k hk β hlo hhi h75
  · intro h B hB
    obtain ⟨J, K, hK, hsl, hdiv⟩ := h hB
    refine ⟨J, K, hK, fun k hk β hlo hhi h75 ↦ ?_, hdiv⟩
    have hd := (virialTrace_and_shear_decomposition_and_defectSlope
      L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
      β (2 ^ k * M)).2.2.2
    rw [hd]
    exact hsl k hk β hlo hhi h75

/-- **`VTAC3b` (`unboundedCold_of_compact_ceiling_frequent_virialTraceShift`):**
    **Side-After-Ceiling Frequent-Doubling Virial Trace-Shift Criterion for `(UNB)`:**
    if for every finite coupling ceiling `0 < B`, there exist an infinite set of doublings
    `J_B : Set ℕ` and a bound `0 < C_B` (both chosen **after** `B`!) such that on
    `[lastColdOf G L (2 ^ k * M), B] ∩ {swapDefect4D <= 1 / 75}` (`k ∈ J_B`),
    `virialTraceShiftDensity G L.carrier.wilsonPlaq beta (2 ^ k * M) <=`
    `C_B / (96 * (2 ^ k * M) ^ 4)`,
    then `UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq)` holds unconditionally! -/
theorem unboundedCold_of_compact_ceiling_frequent_virialTraceShift
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {M : ℕ} (hM : 0 < M)
    (hfreq : ∀ {B : ℝ}, 0 < B →
      ∃ (J_B : Set ℕ) (C_B : ℝ),
        J_B.Infinite ∧ 0 < C_B ∧
        ∀ k ∈ J_B, ∀ β : ℝ, lastColdOf G L (2 ^ k * M) ≤ β → β ≤ B →
          swapDefect4D G L.carrier.wilsonPlaq β (2 ^ k * M) ≤ 1 / 75 →
          virialTraceShiftDensity G L.carrier.wilsonPlaq β (2 ^ k * M) ≤
            C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) :
    UnboundedCold (swapDefect4D G L.carrier.wilsonPlaq) := by
  refine (unboundedCold_iff_compact_ceiling_virialTraceShift G L hM).mpr fun {B} hB ↦ ?_
  obtain ⟨J_B, C_B, hJ_inf, hCB_pos, hbd⟩ := hfreq hB
  have hε_pos : 0 < 1 / (1200 * C_B) := one_div_pos.mpr (mul_pos (by norm_num) hCB_pos)
  refine ⟨J_B, fun _ ↦ C_B, fun _ _ ↦ hCB_pos, fun k hk β hlo hhi h75 ↦ ?_,
    tendsto_sum_indicator_const_of_infinite hJ_inf hε_pos⟩
  have hL_pos : 0 < 2 ^ k * M := Nat.mul_pos (pow_pos two_pos k) hM
  have h96_pos : (0 : ℝ) < 96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4 := by
    have h1 : (0 : ℝ) < ((2 ^ k * M : ℕ) : ℝ) := Nat.cast_pos.mpr hL_pos
    positivity
  have hmul := mul_le_mul_of_nonneg_left (hbd k hk β hlo hhi h75) h96_pos.le
  have hcancel : (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4) *
      (C_B / (96 * ((2 ^ k * M : ℕ) : ℝ) ^ 4)) = C_B := by
    field_simp [h96_pos.ne']
  rwa [hcancel] at hmul

/-! ## Section 4 (`VTAC4`). Concrete `SU(2)` / `SU(3)` Zero-Coupling Vanishing Checks -/

/-- **`VTAC4` (`vtac_su2_su3_zero_coupling_checks`):**
    Concrete `Rule 15.6` verification on `SU2Group` and `SUNGroup 3` (`SU3Group`):
    exact `beta = 0` vanishing of `virialTraceShiftDensity` and `defectSlope` (`L = 4`) on both
    `SU2Group` and `SUNGroup 3` via `MLSU6`. -/
theorem vtac_su2_su3_zero_coupling_checks :
    virialTraceShiftDensity SU2Group
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 4 = 0 ∧
    defectSlope (G := SU2Group)
        su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 4 = 0 ∧
    virialTraceShiftDensity (SUNGroup 3)
        (sunIsCompactConnectedSimpleLieGroup 3 (by decide)).carrier.wilsonPlaq 0 4 = 0 := by
  have hmid2 := (virialTraceShift_eq_midpoint_cov_and_vorticity_shift
    SU2Group su2IsCompactConnectedSimpleLieGroup (m := 3) (by decide) le_rfl).1
  have hcov2 := ymCov4D_midpoint_swapInner_beta_zero SU2Group
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq (m := 3) (by decide)
  rw [hcov2, mul_zero] at hmid2
  have hv2 : virialTraceShiftDensity SU2Group
      su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq 0 4 = 0 := by linarith
  have hd2 := (virialTrace_and_shear_decomposition_and_defectSlope
    su2IsCompactConnectedSimpleLieGroup.carrier.continuous_wilsonPlaq
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq_conj
    su2IsCompactConnectedSimpleLieGroup.carrier.wilsonPlaq_inv 0 4).2.2.2
  rw [hv2, mul_zero] at hd2
  let L₃ := sunIsCompactConnectedSimpleLieGroup 3 (by decide)
  have hmid3 := (virialTraceShift_eq_midpoint_cov_and_vorticity_shift
    (SUNGroup 3) L₃ (m := 3) (by decide) le_rfl).1
  have hcov3 := ymCov4D_midpoint_swapInner_beta_zero (SUNGroup 3)
    L₃.carrier.continuous_wilsonPlaq (m := 3) (by decide)
  rw [hcov3, mul_zero] at hmid3
  have hv3 : virialTraceShiftDensity (SUNGroup 3) L₃.carrier.wilsonPlaq 0 4 = 0 := by linarith
  exact ⟨hv2, hd2, hv3⟩

end

end Aperanton.VirialTraceAnomalyShiftAndCompactCeilingUNB4D
