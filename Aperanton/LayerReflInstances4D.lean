/-
  Aperanton/LayerReflInstances4D.lean -- THE LAYER FIELDS AND THE SLICE SUMS OF THE TUBE READ
  THE HALF AND ARE GAUGE INVARIANT; H2 AT THE ODD SUMS AND H5c OF THE CHAIN FOLLOW FROM THE
  REFLECTION THROUGH A LAYER.

  The slope page, section 91, rows RI1 to RI8 (staked before this module, commit b03bad5331,
  2026-11-19 08:49 EST).  For the record's 5.1 (ii): H2 at the pairs of odd sum, and H5c at the
  slice `0` and at the slices `-j` (`1 ≤ j ≤ m`).

  WHAT IT PROVES.
    RI1  `plaqCubeCellField_gauge_inv_of_conj`, `layerField_gauge_inv`, `tubeSliceSum_gauge_inv`,
         `endInv_layerField`, `endInv_tubeSliceSum`: for any class function `s`, the cube field,
         every layer field, and every slice sum of a tube are gauge invariant, hence `EndInv q`.
    RI2  `continuous_tubeSliceSum`: `tubeSliceSum s x₀ ρ t` is continuous for continuous `s`.
    RI3  `readsHalf_layerField`: on a box with `q < N 0`, for `t < q`, `layerField H φ t` reads
         the half at depth `q`.
    RI4  `readsHalf_tubeSliceSum`: on a box with `q < N 0`, for `t ≤ q`, `tubeSliceSum s x₀ ρ t`
         reads the half at depth `q`.
    RI5  `layerCov_succ_nonneg`, `layerCov_nonneg_of_odd`: H2 at odd sums on `cube4 (2 * (m + 1))`
         (`0 < m`, `s = charPlaq G R`, `0 ≤ β`, time-independent weight `H`).
    RI6  `cov_layer_zero_plaq_sq_le`: H5c at one spatial plaquette based at time `0` (`0 < β`),
         with constant `G₁ = 8 d⁴ · shiftConst 4 β (4 d) · exp (β · 4 d)`.
    RI7  `abs_cov_layer_zero_tubeSlice_zero_le`: H5c summed over slice `0` of a tube, with factor
         `3 (2 ρ + 1)³ · √(G₁ · layerCov 0 1)`.
    RI8  `cov_layer_zero_tubeSlice_neg_sq_le`: H5c at the slices `-j` (`1 ≤ j ≤ m`, `0 ≤ β`),
         bounded by `lagCov j · layerCov 0 1`.

  WHAT IS NOT PROVED.  The assembly H5 and H6 and the schedule (`ColdCubeVarianceFloor4D`).
  It takes no cold box, no gap, and no limit as a hypothesis.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CubeFieldHalfSupport4D
import Aperanton.LayerReflectionConfig4D
import Aperanton.LayerReflectionChar4D
import Aperanton.LayerReflPair4D
import Aperanton.CubeBumpLayerForm4D
import Aperanton.LayerTubeResponse4D
import Aperanton.LayerMirror4D
import Aperanton.ColdTubeLags4D
import Aperanton.CubeMeshContraction4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option autoImplicit false

namespace Aperanton.LayerReflInstances4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.ContinuumO4Restoration4D
open Aperanton.PositiveFormShift Aperanton.CubeFieldHalfSupport4D
open Aperanton.LayerReflectionConfig4D Aperanton.LayerReflectionChar4D
open Aperanton.LayerReflPair4D Aperanton.CubeBumpLayerForm4D
open Aperanton.LayerTubeResponse4D Aperanton.LayerMirror4D
open Aperanton.ColdTubeLags4D Aperanton.CubeMeshContraction4D

noncomputable section

section PureGroup

variable {G : Type*} [Group G]

/-! ## Part 1. Gauge invariance, `EndInv`, and continuity (RI1, RI2) -/

/-- **RI1 (cube field).** For any class function `s`, `plaqCubeCellField s x` is gauge invariant. -/
theorem plaqCubeCellField_gauge_inv_of_conj {N : Fin 4 → ℕ} {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (x : Site4D N) (g : Site4D N → G)
    (U : Link4D N → G) :
    plaqCubeCellField s x (gaugeTransform4D g U) = plaqCubeCellField s x U := by
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]

/-- **RI1 (layer field).** For any class function `s`, every layer of the cube field is gauge
invariant. -/
theorem layerField_gauge_inv {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (H : Site4D N → ℝ) (t : ZMod (N 0))
    (g : Site4D N → G) (U : Link4D N → G) :
    layerField H (plaqCubeCellField s) t (gaugeTransform4D g U) =
      layerField H (plaqCubeCellField s) t U := by
  unfold layerField
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [plaqCubeCellField_gauge_inv_of_conj hs_conj σ g U]

/-- **RI1 (slice sum of a tube).** For any class function `s`, every slice sum of a tube is gauge
invariant. -/
theorem tubeSliceSum_gauge_inv {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0))
    (g : Site4D N → G) (U : Link4D N → G) :
    tubeSliceSum s x₀ ρ t (gaugeTransform4D g U) = tubeSliceSum s x₀ ρ t U := by
  unfold tubeSliceSum
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [plaquetteHolonomy4D_gaugeTransform, hs_conj]

/-- **RI1 (`EndInv` of a layer field).** -/
theorem endInv_layerField {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (H : Site4D N → ℝ) (t : ZMod (N 0)) (q : ℕ) :
    EndInv q (layerField H (plaqCubeCellField s) t) :=
  EndInv.of_gauge_inv (fun g U ↦ layerField_gauge_inv hs_conj H t g U) q

/-- **RI1 (`EndInv` of a slice sum of a tube).** -/
theorem endInv_tubeSliceSum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0))
    (q : ℕ) :
    EndInv q (tubeSliceSum s x₀ ρ t) :=
  EndInv.of_gauge_inv (fun g U ↦ tubeSliceSum_gauge_inv hs_conj x₀ ρ t g U) q

/-! ## Part 2. Half-torus support at arbitrary depth `q` (RI3, RI4) -/

/-- **RI3.** On a box with `q < N 0`, for a natural `t < q`, the layer field at time `t` reads the
half at depth `q`. -/
theorem readsHalf_layerField {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (H : Site4D N → ℝ)
    {q t : ℕ} (hq : q < N 0) (ht : t < q) :
    ReadsHalf q (layerField H (plaqCubeCellField s) ((t : ℕ) : ZMod (N 0))) := by
  intro U V hUV
  unfold layerField layerWeight
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : σ 0 = ((t : ℕ) : ZMod (N 0))
  · rw [ite_eq_left hσ]
    have hσ' : σ 0 = (((t : ℤ) : ZMod (N 0))) := by simpa [Int.cast_natCast] using hσ
    rw [plaqCubeCellField_notNegHalf s hq (k := (t : ℤ)) (by exact_mod_cast Nat.zero_le t)
      (by exact_mod_cast ht) hσ' U V hUV]
  · rw [ite_eq_right hσ, zero_mul, zero_mul]

/-- **RI4.** On a box with `q < N 0`, for a natural `t ≤ q`, the slice sum of a tube at time `t`
reads the half at depth `q`. -/
theorem readsHalf_tubeSliceSum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] (s : G → ℝ) (x₀ : Site4D N)
    (ρ : ℕ) {q t : ℕ} (hq : q < N 0) (ht : t ≤ q) :
    ReadsHalf q (tubeSliceSum s x₀ ρ ((t : ℕ) : ZMod (N 0))) := by
  intro U V hUV
  unfold tubeSliceSum
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  have hp' := (mem_tubeSlice_iff x₀ ρ ((t : ℕ) : ZMod (N 0)) (x, ⟨(a, b), hab⟩)).mp hp
  have hp0 : x 0 = ((t : ℤ) : ZMod (N 0)) := by simpa [Int.cast_natCast] using hp'.1.1
  have ha0 : a ≠ 0 := hp'.1.2
  have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab)
  have hxa : shiftSite4D x a 0 = ((t : ℤ) : ZMod (N 0)) := by
    unfold shiftSite4D
    rw [Function.update_of_ne (Ne.symm ha0), hp0]
  have hxb : shiftSite4D x b 0 = ((t : ℤ) : ZMod (N 0)) := by
    unfold shiftSite4D
    rw [Function.update_of_ne (Ne.symm hb0), hp0]
  have ht0 : (0 : ℤ) ≤ (t : ℤ) := by exact_mod_cast Nat.zero_le t
  have htq : (t : ℤ) ≤ (q : ℤ) := by exact_mod_cast ht
  have h1 : ¬ isNegHalfLink q ((x, a) : Link4D N) :=
    not_isNegHalfLink_of_time_lt hq ht0 htq hp0 (fun h ↦ absurd h ha0)
  have h2 : ¬ isNegHalfLink q ((shiftSite4D x a, b) : Link4D N) :=
    not_isNegHalfLink_of_time_lt hq ht0 htq hxa (fun h ↦ absurd h hb0)
  have h3 : ¬ isNegHalfLink q ((shiftSite4D x b, a) : Link4D N) :=
    not_isNegHalfLink_of_time_lt hq ht0 htq hxb (fun h ↦ absurd h ha0)
  have h4 : ¬ isNegHalfLink q ((x, b) : Link4D N) :=
    not_isNegHalfLink_of_time_lt hq ht0 htq hp0 (fun h ↦ absurd h hb0)
  congr 1
  simp only [plaquetteHolonomy4D]
  rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

end PureGroup

section CompactMeasure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **RI2.** Every slice sum of a tube is continuous for a continuous plaquette function `s`. -/
theorem continuous_tubeSliceSum {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hs : Continuous s) (x₀ : Site4D N) (ρ : ℕ) (t : ZMod (N 0)) :
    Continuous (tubeSliceSum s x₀ ρ t) :=
  continuous_sum_plaqValue hs (tubeSlice x₀ ρ t)

/-! ## Part 3. H2 at odd sums (RI5) -/

/-- **RI5 (adjacent layers).** On `cube4 (2 * (m + 1))` (`0 < m`), `0 ≤ layerCov t (t + 1)` for
every `t < m`, at `s = charPlaq G R`, `0 ≤ β`, and any time-independent weight `H`. -/
theorem layerCov_succ_nonneg {m : ℕ} [NeZero (2 * (m + 1))] (hm : 0 < m) {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {H : Site4D (cube4 (2 * (m + 1))) → ℝ}
    (hH : ∀ σ : Site4D (cube4 (2 * (m + 1))), H (σ + (Pi.single 0 1 : Site4D (cube4 (2 * (m + 1))))) = H σ)
    {t : ℕ} (ht : t < m) :
    0 ≤ layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
      (plaqCubeCellField (charPlaq G R)) ((t : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
      (((t + 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) := by
  have hN : cube4 (2 * (m + 1)) = cons4 (2 * (m + 1)) (fun _ : Fin 3 ↦ 2 * (m + 1)) :=
    cube4_eq_cons4 (2 * (m + 1))
  have hmN : m < cube4 (2 * (m + 1)) 0 := by
    change m < 2 * (m + 1)
    omega
  have hpos := layer_refl_var_nonneg_char hN hm R hβ
    (continuous_layerField H (fun x ↦ continuous_plaqCubeCellField (continuous_charPlaq G R) x) _)
    (readsHalf_layerField (charPlaq G R) H hmN ht)
    (endInv_layerField (charPlaq_conj G R) H _ m)
  have hid := reflShift_pair_eq_layerCov (N := cube4 (2 * (m + 1)))
    (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R) β hH
    ((t : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
  have hfun : (fun U : Link4D (cube4 (2 * (m + 1))) → G ↦
        layerField H (plaqCubeCellField (charPlaq G R)) ((t : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
          (layerRefl U) *
        layerField H (plaqCubeCellField (charPlaq G R)) ((t : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
          U) =
      fun U ↦
        layerField H (plaqCubeCellField (charPlaq G R)) ((t : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
          (reflLinkConfig0 (Aperanton.WilsonTimeSymmetries4D.shift0Conf (-1) U)) *
        layerField H (plaqCubeCellField (charPlaq G R)) ((t : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
          U := by
    funext U
    rw [layerRefl_def]
  rw [hfun, sq] at hpos
  rw [Nat.cast_add_one, ← hid]
  exact hpos

/-- **RI5 (H2 at all odd sums).** On `cube4 (2 * (m + 1))` (`0 < m`), `0 ≤ layerCov p q` for all
naturals `p, q` with `p + q = 2 * t + 1` and `t < m`. -/
theorem layerCov_nonneg_of_odd {m : ℕ} [NeZero (2 * (m + 1))] (hm : 0 < m) {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {H : Site4D (cube4 (2 * (m + 1))) → ℝ}
    (hH : ∀ σ : Site4D (cube4 (2 * (m + 1))), H (σ + (Pi.single 0 1 : Site4D (cube4 (2 * (m + 1))))) = H σ)
    {p q t : ℕ} (hpq : p + q = 2 * t + 1) (ht : t < m) :
    0 ≤ layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
      (plaqCubeCellField (charPlaq G R)) ((p : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
      ((q : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
  have hs := continuous_charPlaq G R
  have hconj := charPlaq_conj G R
  have hinv := charPlaq_inv G R
  have hcont : ∀ x : Site4D (cube4 (2 * (m + 1))),
      Continuous (plaqCubeCellField (charPlaq G R) x : (Link4D (cube4 (2 * (m + 1))) → G) → ℝ) :=
    fun x ↦ continuous_plaqCubeCellField hs x
  have hcov : ∀ (x v : Site4D (cube4 (2 * (m + 1)))) (U : Link4D (cube4 (2 * (m + 1))) → G),
      plaqCubeCellField (charPlaq G R) (x + v) (shiftConfig v U) =
        plaqCubeCellField (charPlaq G R) x U :=
    fun x v U ↦ plaqCubeCellField_shift (charPlaq G R) x v U
  have hcell : ∀ (x : Site4D (cube4 (2 * (m + 1)))) (U : Link4D (cube4 (2 * (m + 1))) → G),
      plaqCubeCellField (charPlaq G R) (Aperanton.ClaySpecCellReflection4D.cellRefl0 x) U =
        plaqCubeCellField (charPlaq G R) x (reflLinkConfig0 U) :=
    fun x U ↦ plaqCubeCellField_cellRefl0 (charPlaq G R) hconj hinv x U
  have hmid := layerCov_succ_nonneg hm R hβ hH ht
  by_cases hpt : p ≤ t
  · have h1 : p + (t - p) = t := by omega
    have h2 : (t + 1) + (t - p) = q := by omega
    have hsh := layerCov_shift_nat hs β hH hcont hcov hcell (t - p)
      ((p : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
      (((t + 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)))
    have e1 : ((p : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) +
        ((t - p : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) =
        ((t : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
      rw [← Nat.cast_add, h1]
    have e2 : (((t + 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) +
        ((t - p : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) =
        ((q : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
      rw [← Nat.cast_add, h2]
    rw [e1, e2] at hsh
    rw [← hsh]
    exact hmid
  · have hqt : q ≤ t := by omega
    have h1 : q + (t - q) = t := by omega
    have h2 : (t + 1) + (t - q) = p := by omega
    have hsh := layerCov_shift_nat hs β hH hcont hcov hcell (t - q)
      ((q : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
      (((t + 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)))
    have e1 : ((q : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) +
        ((t - q : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) =
        ((t : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
      rw [← Nat.cast_add, h1]
    have e2 : (((t + 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) +
        ((t - q : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) =
        ((p : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
      rw [← Nat.cast_add, h2]
    rw [e1, e2] at hsh
    rw [layerCov_symm hconj hinv β H (plaqCubeCellField (charPlaq G R)), ← hsh]
    exact hmid

/-! ## Part 4. H5c at the slice `0` (RI6, RI7) -/

/-- **RI6 (H5c at one spatial plaquette based at time `0`).** On `cube4 (2 * (m + 1))` (`0 < m`),
`0 < β`, for a spatial plaquette `p` based at time `0`:
`Cov(layerField 0, s_p)² ≤ G₁ · layerCov 0 1`. -/
theorem cov_layer_zero_plaq_sq_le {m : ℕ} [NeZero (2 * (m + 1))] (hm : 0 < m) {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {H : Site4D (cube4 (2 * (m + 1))) → ℝ}
    (hH : ∀ σ : Site4D (cube4 (2 * (m + 1))), H (σ + (Pi.single 0 1 : Site4D (cube4 (2 * (m + 1))))) = H σ)
    (p : Plaquette4D (cube4 (2 * (m + 1)))) (hp0 : p.1 0 = 0) (hp1 : p.2.1.1 ≠ 0) :
    (ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
            charPlaq G R (plaquetteHolonomy4D U p)) -
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (layerField H (plaqCubeCellField (charPlaq G R)) 0) *
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ charPlaq G R (plaquetteHolonomy4D U p))) ^ 2 ≤
      (8 * (d : ℝ) ^ 4 * shiftConst 4 β (4 * (d : ℝ)) * Real.exp (β * (4 * (d : ℝ)))) *
        layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
          (plaqCubeCellField (charPlaq G R)) ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
          ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
  have hN : cube4 (2 * (m + 1)) = cons4 (2 * (m + 1)) (fun _ : Fin 3 ↦ 2 * (m + 1)) :=
    cube4_eq_cons4 (2 * (m + 1))
  have h2 : ∀ μ : Fin 4, μ ≠ 0 → 2 ≤ cube4 (2 * (m + 1)) μ := fun _ _ ↦ by
    change 2 ≤ 2 * (m + 1)
    omega
  have hmN : m < cube4 (2 * (m + 1)) 0 := by
    change m < 2 * (m + 1)
    omega
  have hrh : ReadsHalf m (layerField H (plaqCubeCellField (charPlaq G R)) 0) := by
    simpa [Nat.cast_zero] using readsHalf_layerField (charPlaq G R) H hmN hm
  have hmain := layer_refl_plaq_cov_sq_le_char hN hm h2 R hβ p hp0 hp1
    (continuous_layerField H (fun x ↦ continuous_plaqCubeCellField (continuous_charPlaq G R) x) 0)
    hrh (endInv_layerField (charPlaq_conj G R) H 0 m)
  have hHvar : ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
        (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 (layerRefl U) *
          layerField H (plaqCubeCellField (charPlaq G R)) 0 U) -
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (layerField H (plaqCubeCellField (charPlaq G R)) 0) ^ 2 =
      layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
        (plaqCubeCellField (charPlaq G R)) ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
        ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
    have hid := reflShift_pair_eq_layerCov (N := cube4 (2 * (m + 1)))
      (continuous_charPlaq G R) (charPlaq_conj G R) (charPlaq_inv G R) β hH 0
    have hfun : (fun U : Link4D (cube4 (2 * (m + 1))) → G ↦
          layerField H (plaqCubeCellField (charPlaq G R)) 0 (layerRefl U) *
          layerField H (plaqCubeCellField (charPlaq G R)) 0 U) =
        fun U ↦
          layerField H (plaqCubeCellField (charPlaq G R)) 0
            (reflLinkConfig0 (Aperanton.WilsonTimeSymmetries4D.shift0Conf (-1) U)) *
          layerField H (plaqCubeCellField (charPlaq G R)) 0 U := by
      funext U
      rw [layerRefl_def]
    rw [hfun, sq, hid]
    simp [Nat.cast_zero, Nat.cast_one]
  rw [hHvar] at hmain
  exact hmain

/-- **RI7 (H5c summed over slice `0` of a tube).** -/
theorem abs_cov_layer_zero_tubeSlice_zero_le {m : ℕ} [NeZero (2 * (m + 1))] (hm : 0 < m) {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 < β)
    {H : Site4D (cube4 (2 * (m + 1))) → ℝ}
    (hH : ∀ σ : Site4D (cube4 (2 * (m + 1))), H (σ + (Pi.single 0 1 : Site4D (cube4 (2 * (m + 1))))) = H σ)
    (x₀ : Site4D (cube4 (2 * (m + 1)))) (ρ : ℕ) :
    |ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
            tubeSliceSum (charPlaq G R) x₀ ρ 0 U) -
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (layerField H (plaqCubeCellField (charPlaq G R)) 0) *
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ 0 U)| ≤
      (3 * (2 * (ρ : ℝ) + 1) ^ 3) *
        Real.sqrt ((8 * (d : ℝ) ^ 4 * shiftConst 4 β (4 * (d : ℝ)) * Real.exp (β * (4 * (d : ℝ)))) *
          layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
            (plaqCubeCellField (charPlaq G R)) ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
            ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) := by
  have hs := continuous_charPlaq G R
  have hL : Continuous (layerField H (plaqCubeCellField (charPlaq G R)) 0) :=
    continuous_layerField H (fun x ↦ continuous_plaqCubeCellField hs x) 0
  have hE1 : ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
        (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
          tubeSliceSum (charPlaq G R) x₀ ρ 0 U) =
      ∑ p ∈ tubeSlice x₀ ρ 0,
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
            charPlaq G R (plaquetteHolonomy4D U p)) := by
    have hfun : (fun U : Link4D (cube4 (2 * (m + 1))) → G ↦
          layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
            tubeSliceSum (charPlaq G R) x₀ ρ 0 U) =
        fun U ↦ ∑ p ∈ tubeSlice x₀ ρ 0,
          layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
            charPlaq G R (plaquetteHolonomy4D U p) := by
      funext U
      unfold tubeSliceSum
      rw [Finset.mul_sum]
    rw [hfun]
    exact Aperanton.Peristrophe.ymExpect4D_sum hs β (tubeSlice x₀ ρ 0)
      (fun p U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
        charPlaq G R (plaquetteHolonomy4D U p))
      (fun p _ ↦ hL.mul (continuous_plaqValue hs p))
  have hE2 : ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
        (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ 0 U) =
      ∑ p ∈ tubeSlice x₀ ρ 0,
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ charPlaq G R (plaquetteHolonomy4D U p)) :=
    Aperanton.Peristrophe.ymExpect4D_sum hs β (tubeSlice x₀ ρ 0)
      (fun p U ↦ charPlaq G R (plaquetteHolonomy4D U p))
      (fun p _ ↦ continuous_plaqValue hs p)
  have hsplit : ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
            tubeSliceSum (charPlaq G R) x₀ ρ 0 U) -
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (layerField H (plaqCubeCellField (charPlaq G R)) 0) *
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ 0 U) =
      ∑ p ∈ tubeSlice x₀ ρ 0,
        (ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
            (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
              charPlaq G R (plaquetteHolonomy4D U p)) -
          ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
            (layerField H (plaqCubeCellField (charPlaq G R)) 0) *
          ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
            (fun U ↦ charPlaq G R (plaquetteHolonomy4D U p))) := by
    rw [hE1, hE2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hsplit]
  have hterm : ∀ p ∈ tubeSlice x₀ ρ 0,
      |ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
            charPlaq G R (plaquetteHolonomy4D U p)) -
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (layerField H (plaqCubeCellField (charPlaq G R)) 0) *
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ charPlaq G R (plaquetteHolonomy4D U p))| ≤
        Real.sqrt ((8 * (d : ℝ) ^ 4 * shiftConst 4 β (4 * (d : ℝ)) * Real.exp (β * (4 * (d : ℝ)))) *
          layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
            (plaqCubeCellField (charPlaq G R)) ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
            ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) := by
    intro p hp
    have hp' := (mem_tubeSlice_iff x₀ ρ 0 p).mp hp
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (cov_layer_zero_plaq_sq_le hm R hβ hH p hp'.1.1 hp'.1.2)
  have hcard : ((tubeSlice x₀ ρ 0).card : ℝ) ≤ 3 * (2 * (ρ : ℝ) + 1) ^ 3 := by
    exact_mod_cast card_tubeSlice_le x₀ ρ 0
  calc
    |∑ p ∈ tubeSlice x₀ ρ 0, _|
      ≤ ∑ p ∈ tubeSlice x₀ ρ 0, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ tubeSlice x₀ ρ 0,
          Real.sqrt ((8 * (d : ℝ) ^ 4 * shiftConst 4 β (4 * (d : ℝ)) *
            Real.exp (β * (4 * (d : ℝ)))) *
            layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
              (plaqCubeCellField (charPlaq G R)) ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
              ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) :=
        Finset.sum_le_sum hterm
    _ = ((tubeSlice x₀ ρ 0).card : ℝ) *
          Real.sqrt ((8 * (d : ℝ) ^ 4 * shiftConst 4 β (4 * (d : ℝ)) *
            Real.exp (β * (4 * (d : ℝ)))) *
            layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
              (plaqCubeCellField (charPlaq G R)) ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
              ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (2 * (ρ : ℝ) + 1) ^ 3) *
          Real.sqrt ((8 * (d : ℝ) ^ 4 * shiftConst 4 β (4 * (d : ℝ)) *
            Real.exp (β * (4 * (d : ℝ)))) *
            layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
              (plaqCubeCellField (charPlaq G R)) ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
              ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) :=
        mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)

/-! ## Part 5. H5c at the slices `-j`, `1 ≤ j ≤ m` (RI8) -/

/-- **RI8 (H5c at the slices `-j`).** On `cube4 (2 * (m + 1))` (`0 < m`), `0 ≤ β`, for `1 ≤ j ≤ m`:
`Cov(layerField 0, tubeSliceSum (-j))² ≤ lagCov j · layerCov 0 1`. -/
theorem cov_layer_zero_tubeSlice_neg_sq_le {m : ℕ} [NeZero (2 * (m + 1))] (hm : 0 < m) {d : ℕ}
    (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    {H : Site4D (cube4 (2 * (m + 1))) → ℝ}
    (hH : ∀ σ : Site4D (cube4 (2 * (m + 1))), H (σ + (Pi.single 0 1 : Site4D (cube4 (2 * (m + 1))))) = H σ)
    (x₀ : Site4D (cube4 (2 * (m + 1)))) (ρ : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
            tubeSliceSum (charPlaq G R) x₀ ρ (-((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) U) -
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (layerField H (plaqCubeCellField (charPlaq G R)) 0) *
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ
            (-((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) U)) ^ 2 ≤
      lagCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β x₀ ρ j *
        layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
          (plaqCubeCellField (charPlaq G R)) ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
          ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
  have hN : cube4 (2 * (m + 1)) = cons4 (2 * (m + 1)) (fun _ : Fin 3 ↦ 2 * (m + 1)) :=
    cube4_eq_cons4 (2 * (m + 1))
  have hmN : m < cube4 (2 * (m + 1)) 0 := by
    change m < 2 * (m + 1)
    omega
  have hs := continuous_charPlaq G R
  have hconj := charPlaq_conj G R
  have hinv := charPlaq_inv G R
  have hjm1 : j - 1 ≤ m := by omega
  have hj_cast : ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) =
      ((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) - 1 := by
    rw [Nat.cast_sub hj1, Nat.cast_one]
  have hneg_cast : ((-1 : ℤ) : ZMod (cube4 (2 * (m + 1)) 0)) -
      ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) =
      -((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
    rw [hj_cast, Int.cast_neg, Int.cast_one]
    ring
  have hFrefl : ∀ U : Link4D (cube4 (2 * (m + 1))) → G,
      tubeSliceSum (charPlaq G R) x₀ ρ ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) (layerRefl U) =
        tubeSliceSum (charPlaq G R) x₀ ρ (-((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) U := by
    intro U
    rw [layerRefl_def, tubeSliceSum_reflShift hconj hinv, hneg_cast]
  have hrhL : ReadsHalf m (layerField H (plaqCubeCellField (charPlaq G R)) 0) := by
    simpa [Nat.cast_zero] using readsHalf_layerField (charPlaq G R) H hmN hm
  have hmain := layer_refl_cov_sq_le_char hN hm R hβ
    (F := tubeSliceSum (charPlaq G R) x₀ ρ ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)))
    (H := layerField H (plaqCubeCellField (charPlaq G R)) 0)
    (continuous_tubeSliceSum hs x₀ ρ _)
    (continuous_layerField H (fun x ↦ continuous_plaqCubeCellField hs x) 0)
    (readsHalf_tubeSliceSum (charPlaq G R) x₀ ρ hmN hjm1)
    (endInv_tubeSliceSum hconj x₀ ρ _ m)
    hrhL
    (endInv_layerField hconj H 0 m)
  have hLHS_prod : (fun U : Link4D (cube4 (2 * (m + 1))) → G ↦
        tubeSliceSum (charPlaq G R) x₀ ρ ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
            (layerRefl U) *
          layerField H (plaqCubeCellField (charPlaq G R)) 0 U) =
      fun U ↦
        layerField H (plaqCubeCellField (charPlaq G R)) 0 U *
          tubeSliceSum (charPlaq G R) x₀ ρ (-((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) U := by
    funext U
    rw [hFrefl U, mul_comm]
  have hmean : ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
        (tubeSliceSum (charPlaq G R) x₀ ρ ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) =
      ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
        (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ
          (-((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) U) :=
    ymExpect4D_tubeSliceSum_eq hconj hinv β x₀ ρ _ _
  have hFvar : ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
        (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
            (layerRefl U) *
          tubeSliceSum (charPlaq G R) x₀ ρ ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) U) -
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (tubeSliceSum (charPlaq G R) x₀ ρ ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) ^ 2 =
      lagCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β x₀ ρ j := by
    unfold lagCov
    have h1 : (fun U : Link4D (cube4 (2 * (m + 1))) → G ↦
          tubeSliceSum (charPlaq G R) x₀ ρ ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
              (layerRefl U) *
            tubeSliceSum (charPlaq G R) x₀ ρ ((j - 1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) U) =
        fun U ↦
          tubeSliceSum (charPlaq G R) x₀ ρ (-((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) U *
            tubeSliceSum (charPlaq G R) x₀ ρ
              (((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) - 1) U := by
      funext U
      rw [hFrefl U, hj_cast]
    rw [h1, hj_cast]
  have hHvar : ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
        (fun U ↦ layerField H (plaqCubeCellField (charPlaq G R)) 0 (layerRefl U) *
          layerField H (plaqCubeCellField (charPlaq G R)) 0 U) -
        ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
          (layerField H (plaqCubeCellField (charPlaq G R)) 0) ^ 2 =
      layerCov (N := cube4 (2 * (m + 1))) (charPlaq G R) β H
        (plaqCubeCellField (charPlaq G R)) ((0 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))
        ((1 : ℕ) : ZMod (cube4 (2 * (m + 1)) 0)) := by
    have hid := reflShift_pair_eq_layerCov (N := cube4 (2 * (m + 1))) hs hconj hinv β hH 0
    have h1 : (fun U : Link4D (cube4 (2 * (m + 1))) → G ↦
          layerField H (plaqCubeCellField (charPlaq G R)) 0 (layerRefl U) *
            layerField H (plaqCubeCellField (charPlaq G R)) 0 U) =
        fun U ↦
          layerField H (plaqCubeCellField (charPlaq G R)) 0
            (reflLinkConfig0 (Aperanton.WilsonTimeSymmetries4D.shift0Conf (-1) U)) *
            layerField H (plaqCubeCellField (charPlaq G R)) 0 U := by
      funext U
      rw [layerRefl_def]
    rw [h1, sq, hid]
    simp [Nat.cast_zero, Nat.cast_one]
  rw [hFvar, hHvar, hLHS_prod] at hmain
  rw [hmean, mul_comm (ymExpect4D G (charPlaq G R) β (cube4 (2 * (m + 1)))
      (fun U ↦ tubeSliceSum (charPlaq G R) x₀ ρ
        (-((j : ℕ) : ZMod (cube4 (2 * (m + 1)) 0))) U))] at hmain
  exact hmain

end CompactMeasure

end

end Aperanton.LayerReflInstances4D

#print axioms Aperanton.LayerReflInstances4D.plaqCubeCellField_gauge_inv_of_conj
#print axioms Aperanton.LayerReflInstances4D.layerField_gauge_inv
#print axioms Aperanton.LayerReflInstances4D.tubeSliceSum_gauge_inv
#print axioms Aperanton.LayerReflInstances4D.endInv_layerField
#print axioms Aperanton.LayerReflInstances4D.endInv_tubeSliceSum
#print axioms Aperanton.LayerReflInstances4D.continuous_tubeSliceSum
#print axioms Aperanton.LayerReflInstances4D.readsHalf_layerField
#print axioms Aperanton.LayerReflInstances4D.readsHalf_tubeSliceSum
#print axioms Aperanton.LayerReflInstances4D.layerCov_succ_nonneg
#print axioms Aperanton.LayerReflInstances4D.layerCov_nonneg_of_odd
#print axioms Aperanton.LayerReflInstances4D.cov_layer_zero_plaq_sq_le
#print axioms Aperanton.LayerReflInstances4D.abs_cov_layer_zero_tubeSlice_zero_le
#print axioms Aperanton.LayerReflInstances4D.cov_layer_zero_tubeSlice_neg_sq_le
