/-
  Aperanton/InfiniteVolumeCoherent4D.lean -- ΕΥΑΡΜΟΣΤΙΑ (`euarmostia`):
  All-Axis 3D Spatial & 1D Temporal Exponential Slab Clustering on Cold Cubic Tori,
  Full 384-Element `SignedPerm4` Hyperoctahedral Covariance of `plaqCubeCellField`
  and `latticeSchwinger`, and Coherent Infinite-Volume Exhaustion Bounds.

  Serves: `DOCS/III-INFINITE-VOLUME-COHERENT-4D-THE-SPATIAL-CLUSTER-AND-HYPEROCTAHEDRAL-COHERENCE-PREREGISTRATION.md`
          (staked strictly before code at commit `81fab97c17`, with Pre-Code Addendum I `9f4ad4e948`).

  What is proved in the Lean 4.35.0 kernel:
    - `P1` (`axisSlabObs`, `axisSlabObs_slabFn_locality`, `ymExpect4D_axis_slabSum_cluster_exact`,
      `ymExpect4D_axis_slab_cluster_bound`):
      Uniting `WilsonLatticeGroup4D.ymExpect4D_actConf` (`ofPerm (Equiv.swap 0 μ)`) with
      `WilsonSlabCluster4D.wilson_slabSum_cluster`, on every cold cubic 4-torus `cube4 (2 * N)`
      (`swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80`, `0 ≤ β`), slab combinations along EVERY
      coordinate axis `μ : Fin 4` (spatial axes `1, 2, 3` as well as Euclidean time `0`) satisfy
      both the exact `WilsonSlabCluster4D` decay and the explicit exponential covariance bound
      `|Cov(F, H)| ≤ 4 * W_F * W_H * exp(- (Real.log 64 / N) * d)`.
    - `P2` (`cellActSite`, `cellActSite_mul`, `plaqCubeCellField_signedPerm_iso`,
      `plaqCubeCellField_signedPerm`, `cellActSite_reflAxis_ne_actSite`,
      `plaqCellField_breaks_reflAxis1`):
      Cell-centered left action `cellActSite` of the 384-element hyperoctahedral group
      `SignedPerm4` on compatible periodic lattices (`cellActSite (g * k) = cellActSite g ∘ cellActSite k`),
      exact 384-element covariance of the 24-face hypercube boundary field `plaqCubeCellField`,
      and two-sided controls separating `cellActSite` from naive origin reflection `actSite` and
      separating `plaqCubeCellField` from the axis-0-only `plaqCellField` under `reflAxis 1`.
    - `P3` (`latticeSchwinger_signedPerm_eq`, `plaqCubeCellField_latticeSchwinger_signedPerm_eq`,
      `selfNorm_plaqCubeCellField_latticeSchwinger_signedPerm_eq`):
      On every cubic torus `cube4 L` (`1 ≤ L`, `0 < a`), `latticeSchwinger` of `plaqCubeCellField`
      and of every affine renormalisation `aff c d` / `selfNorm` is invariant under
      `Peristrophe.schwartzO4N n (SignedPerm4.toOrthogonal g)` for ALL 384 elements `g : SignedPerm4`
      (including all improper reflections and spatial inversions).
    - `P4` (`simpleLie_all_axes_cluster_atTop`):
      For every `IsCompactConnectedSimpleLieGroup G` (`L`), across the infinite-volume exhaustion
      `Filter.atTop` (`64 ≤ N`), both the dimension-free normalised cold band `0 ≤ β ≤ 1 / 92`
      (`β_kernel = β / L.repDim`) and the unnormalised band `0 ≤ β_kernel ≤ 1 / (48 * L.repDim)`
      simultaneously satisfy all-4-axis exponential slab clustering, all-4-axis Osterwalder-Schrader
      site reflection positivity, full 384-element `SignedPerm4` Schwinger symmetry of
      `plaqCubeCellField`, and well-posed `SliceVolumeDatum4D.volDatum` with positive slice gap on
      cold schedules.

  Honest Scope Boundary (Law 51):
    Finite-torus and strong-coupling coherent spatial/temporal clustering and 384-element discrete
    hyperoctahedral symmetry do not by themselves establish continuum `O(4)` restoration or the
    `a_m → 0`, `β_m → +∞` non-abelian continuum mass gap; the 4D continuum Yang-Mills mass gap is
    not proved in this module.
  No sorry, no axiom, no native_decide. -/
import Aperanton.ContinuumO4Restoration4D
import Aperanton.WilsonSlabCluster4D
import Aperanton.SecondMomentColdBand4D
import Aperanton.SliceBoxFields4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.flexible false
set_option linter.hashCommand false
set_option linter.unusedDecidableInType false
set_option maxHeartbeats 400000

namespace Aperanton.InfiniteVolumeCoherent4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D Aperanton.ClaySpecLatticeVariance4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.WilsonSlabCluster4D
open Aperanton.SecondMomentColdBand4D
open Aperanton.SliceVolumeDatum4D Aperanton.SliceBoxFields4D
open Aperanton.W4Bridge
open Aperanton.LatticeGroup4D
open SignedPerm4

noncomputable section

/-! ## Part 1. All-axis exponential slab clustering on cold cubic 4-tori (`P1`) -/

lemma boxHalf4D_eq_cons4 (N : ℕ) :
    boxHalf4D N = cons4 N (fun _ : Fin 3 ↦ 2 * N) := by
  funext μ
  fin_cases μ <;> rfl

lemma boxFull4D_eq_cons4 (N : ℕ) :
    boxFull4D N = cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N) := by
  funext μ
  fin_cases μ <;> rfl

lemma consCubeCompat (L : ℕ) (μ : Fin 4) :
    ∀ ν : Fin 4, cube4 L ((ofPerm (Equiv.swap 0 μ)).perm ν) = cons4 L (fun _ : Fin 3 ↦ L) ν := by
  intro ν
  fin_cases ν <;> rfl

lemma cubeConsCompat (L : ℕ) (μ : Fin 4) :
    ∀ ν : Fin 4, cons4 L (fun _ : Fin 3 ↦ L) ((ofPerm (Equiv.swap 0 μ)).perm ν) = cube4 L ν := by
  intro ν
  fin_cases μ <;> fin_cases ν <;> rfl

/-- Identification of `swapDefect4D` on `(N, 2N, 2N, 2N)` vs `(2N, 2N, 2N, 2N)` with
    `exactAxis0Defect` on spatial torus `(2N, 2N, 2N)`. -/
lemma swapDefect4D_eq_exactAxis0Defect_cube
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N] :
    swapDefect4D G C.wilsonPlaq β N =
      exactAxis0Defect G C.rep β N (fun _ : Fin 3 ↦ 2 * N) := by
  have hN : 0 < N := NeZero.pos N
  have hN2 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have e1 := wilsonPartition4D_congr_sides G (s := C.wilsonPlaq) (β := β) (boxHalf4D_eq_cons4 N)
  have e2 := wilsonPartition4D_congr_sides G (s := C.wilsonPlaq) (β := β) (boxFull4D_eq_cons4 N)
  unfold swapDefect4D exactAxis0Defect
  rw [dite_eq_left hN, max_eq_left hβ, e1, e2]
  rfl

/-- Transport of an axis-`0` observable on `cons4 L (fun _ ↦ L)` to coordinate axis `μ : Fin 4`
    on the isotropic 4-torus `cube4 L` via `ofPerm (Equiv.swap 0 μ)`. -/
def axisSlabObs {G : Type*} [Group G] (μ : Fin 4) {L : ℕ}
    (F₀ : (Link4D (cons4 L (fun _ : Fin 3 ↦ L)) → G) → ℝ)
    (U : Link4D (cube4 L) → G) : ℝ :=
  F₀ (actConf (ofPerm (Equiv.swap 0 μ)) (consCubeCompat L μ) U)

lemma continuous_axisSlabObs {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (μ : Fin 4) {L : ℕ} {F₀ : (Link4D (cons4 L (fun _ : Fin 3 ↦ L)) → G) → ℝ}
    (hF₀ : Continuous F₀) :
    Continuous (axisSlabObs μ F₀) :=
  hF₀.comp (continuous_actConf G (ofPerm (Equiv.swap 0 μ)) (consCubeCompat L μ))

/-- Explicit axis-`μ` hyperplane-slice locality of `axisSlabObs μ (slabFn p ℓ)`:
    `axisSlabObs μ (slabFn p ℓ) U` depends ONLY on transverse links `e : Link4D (cube4 L)` with
    `e.2 ≠ μ` whose `μ`-coordinate lies in `{p + j | j < ℓ.length}`. -/
theorem axisSlabObs_slabFn_locality {G : Type*} [Group G] [TopologicalSpace G]
    (μ : Fin 4) {L : ℕ} (p : ZMod L) (ℓ : List (SliceObs G (fun _ : Fin 3 ↦ L)))
    (U V : Link4D (cube4 L) → G)
    (hUV : ∀ e : Link4D (cube4 L), e.2 ≠ μ →
      (∃ j : ℕ, j < ℓ.length ∧ e.1 μ = p + (j : ZMod L)) → U e = V e) :
    axisSlabObs μ (slabFn p ℓ) U = axisSlabObs μ (slabFn p ℓ) V := by
  unfold axisSlabObs
  rw [slabFn_eq_prod_range, slabFn_eq_prod_range]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < ℓ.length := Finset.mem_range.mp hj
  congr 1
  funext d₃
  rcases d₃ with ⟨x₃, a⟩
  unfold sliceAt actConf pullLink
  simp only [ofPerm_neg_apply, Bool.false_eq_true, ↓reduceIte, ofPerm_perm]
  set e₀ : Link4D (cons4 L (fun _ : Fin 3 ↦ L)) :=
    (consSite4D (p + (j : ZMod L)) x₃, Fin.succ a)
  set e : Link4D (cube4 L) :=
    (actSite (ofPerm (Equiv.swap 0 μ))⁻¹ (invCompat (consCubeCompat L μ)) e₀.1,
      Equiv.swap 0 μ e₀.2)
  refine hUV e ?_ ⟨j, hj_lt, ?_⟩
  · intro he2
    have hswap : Equiv.swap 0 μ (Fin.succ a) = Equiv.swap 0 μ 0 :=
      he2.trans (Equiv.swap_apply_left 0 μ).symm
    exact Fin.succ_ne_zero a ((Equiv.swap 0 μ).injective hswap)
  · have hinv : (ofPerm (Equiv.swap 0 μ))⁻¹ = ofPerm (Equiv.swap 0 μ) := by
      rw [← ofPerm_inv, Equiv.swap_inv]
    dsimp only [e]
    rw [actSite_congr_elem hinv _ (cubeConsCompat L μ)]
    rw [actSite_apply]
    simp only [ofPerm_neg_apply, Bool.false_eq_true, ↓reduceIte, ofPerm_perm]
    have hsw : Equiv.swap 0 μ μ = 0 := Equiv.swap_apply_right 0 μ
    have hcast : ∀ (h : cons4 L (fun _ : Fin 3 ↦ L) (Equiv.swap 0 μ μ) = cube4 L μ),
        zmodCast h (e₀.1 (Equiv.swap 0 μ μ)) = p + (j : ZMod L) := by
      intro h
      revert h
      rw [hsw]
      intro h
      exact zmodCast_proof_irrel h rfl (p + (j : ZMod L))
    exact hcast _

private lemma exp_le_80_div_79_of_le_eightieth {A : ℝ} (h1 : A ≤ 1 / 80) :
    Real.exp A ≤ 80 / 79 := by
  have h2 : 1 - A ≤ Real.exp (-A) := by
    have := Real.add_one_le_exp (-A)
    linarith
  have h3 : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 : Real.exp A * (1 - A) ≤ 1 := by
    calc Real.exp A * (1 - A) ≤ Real.exp A * Real.exp (-A) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos A).le
      _ = 1 := h3
  have h5 : Real.exp A * (79 / 80) ≤ Real.exp A * (1 - A) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos A).le
  linarith

private lemma lt_log_two_of_le_eightieth {A : ℝ} (h1 : A ≤ 1 / 80) : A < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  linarith [exp_le_80_div_79_of_le_eightieth h1]

private lemma one_div_64_rpow_half : (1 / 64 : ℝ) ^ (1 / 2 : ℝ) = 1 / 8 := by
  have hsq : (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  norm_num

/-- **EXACT ALL-AXIS SLAB-SUM CLUSTERING ON `cube4 (2 * N)` (`ymExpect4D_axis_slabSum_cluster_exact`):**
    Across EVERY coordinate axis `μ : Fin 4` (including all three spatial axes `1, 2, 3`),
    `axisSlabObs μ` inherits the exact `WilsonSlabCluster4D` decay rate controlled by `swapDefect4D`. -/
theorem ymExpect4D_axis_slabSum_cluster_exact
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_rep : ℕ} (C : CompactNonAbelianGaugeCarrier G d_rep) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (μ : Fin 4)
    (hA : swapDefect4D G C.wilsonPlaq β N < Real.log 2)
    (p : ZMod (2 * N)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (d g' : ℕ)
    (hL : s₁ + d + s₂ + g' = 2 * N) (hg' : N ≤ g' + 1)
    {W₁ W₂ : ℝ}
    {F₁ F₂ : (Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G) → ℝ}
    (h₁ : IsSlabSum p s₁ W₁ F₁)
    (h₂ : IsSlabSum (p + ((s₁ + d : ℕ) : ZMod (2 * N))) s₂ W₂ F₂) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    |ymExpect4D G C.wilsonPlaq β (cube4 (2 * N))
        (fun U ↦ axisSlabObs μ F₁ U * axisSlabObs μ F₂ U) -
      ymExpect4D G C.wilsonPlaq β (cube4 (2 * N)) (axisSlabObs μ F₁) *
        ymExpect4D G C.wilsonPlaq β (cube4 (2 * N)) (axisSlabObs μ F₂)| ≤
      W₁ * W₂ *
        ((Real.exp (swapDefect4D G C.wilsonPlaq β N) - 1) ^ (((d + 1 : ℕ) : ℝ) / (N : ℝ)) +
          6 * (Real.exp (swapDefect4D G C.wilsonPlaq β N) - 1) ^ ((g' + 1) / N)) := by
  letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have hact12 := (ymExpect4D_actConf G (ofPerm (Equiv.swap 0 μ)) (consCubeCompat (2 * N) μ)
    C.wilsonPlaq_conj C.wilsonPlaq_inv β (fun W ↦ F₁ W * F₂ W)).symm
  have hact1 := (ymExpect4D_actConf G (ofPerm (Equiv.swap 0 μ)) (consCubeCompat (2 * N) μ)
    C.wilsonPlaq_conj C.wilsonPlaq_inv β F₁).symm
  have hact2 := (ymExpect4D_actConf G (ofPerm (Equiv.swap 0 μ)) (consCubeCompat (2 * N) μ)
    C.wilsonPlaq_conj C.wilsonPlaq_inv β F₂).symm
  change |ymExpect4D G C.wilsonPlaq β (cube4 (2 * N))
      (fun U ↦ (fun W ↦ F₁ W * F₂ W)
        (actConf (ofPerm (Equiv.swap 0 μ)) (consCubeCompat (2 * N) μ) U)) -
    ymExpect4D G C.wilsonPlaq β (cube4 (2 * N))
      (fun U ↦ F₁ (actConf (ofPerm (Equiv.swap 0 μ)) (consCubeCompat (2 * N) μ) U)) *
      ymExpect4D G C.wilsonPlaq β (cube4 (2 * N))
        (fun U ↦ F₂ (actConf (ofPerm (Equiv.swap 0 μ)) (consCubeCompat (2 * N) μ) U))| ≤ _
  rw [hact12, hact1, hact2, swapDefect4D_eq_exactAxis0Defect_cube C hβ N]
  rw [swapDefect4D_eq_exactAxis0Defect_cube C hβ N] at hA
  exact wilson_slabSum_cluster G C.rep hβ (fun _ : Fin 3 ↦ 2 * N) N (2 * N) hA
    p hs₁ hs₂ d g' hL hg' h₁ h₂

/-- **ALL-AXIS EXPONENTIAL SLAB CLUSTERING ON COLD CUBIC TORI (`ymExpect4D_axis_slab_cluster_bound`, `P1`):**
    On `cube4 (2 * N)` (`0 < N`, in particular `64 ≤ N`, `0 ≤ β`), whenever
    `swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80`, slab combinations separated by gap `d` (`2 * (d + 1) ≤ N`,
    `N ≤ g' + 1`) along ANY coordinate axis `μ : Fin 4` satisfy
    `|Cov(F, H)| ≤ 4 * W_F * W_H * exp(- (Real.log 64 / N) * d)`. -/
theorem ymExpect4D_axis_slab_cluster_bound
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d_rep : ℕ} (C : CompactNonAbelianGaugeCarrier G d_rep) {β : ℝ} (hβ : 0 ≤ β)
    (N : ℕ) [NeZero N] (μ : Fin 4)
    (hcold : swapDefect4D G C.wilsonPlaq β N ≤ 1 / 80)
    (p : ZMod (2 * N)) {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (d g' : ℕ)
    (hL : s₁ + d + s₂ + g' = 2 * N) (hd_half : 2 * (d + 1) ≤ N) (hg' : N ≤ g' + 1)
    {W₁ W₂ : ℝ}
    {F₁ F₂ : (Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G) → ℝ}
    (h₁ : IsSlabSum p s₁ W₁ F₁)
    (h₂ : IsSlabSum (p + ((s₁ + d : ℕ) : ZMod (2 * N))) s₂ W₂ F₂) :
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    |ymExpect4D G C.wilsonPlaq β (cube4 (2 * N))
        (fun U ↦ axisSlabObs μ F₁ U * axisSlabObs μ F₂ U) -
      ymExpect4D G C.wilsonPlaq β (cube4 (2 * N)) (axisSlabObs μ F₁) *
        ymExpect4D G C.wilsonPlaq β (cube4 (2 * N)) (axisSlabObs μ F₂)| ≤
      4 * W₁ * W₂ * Real.exp (-(Real.log 64 / (N : ℝ)) * (d : ℝ)) := by
  letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
  have hN_pos : 0 < N := NeZero.pos N
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hexact := ymExpect4D_axis_slabSum_cluster_exact G C hβ N μ
    (lt_log_two_of_le_eightieth hcold) p hs₁ hs₂ d g' hL hg' h₁ h₂
  set η : ℝ := Real.exp (swapDefect4D G C.wilsonPlaq β N) - 1
  have hA0 : 0 ≤ swapDefect4D G C.wilsonPlaq β N := by
    rw [swapDefect4D_eq_exactAxis0Defect_cube C hβ N]
    exact (exactAxis0Defect_bounds G C.rep hβ N hN_pos (fun _ : Fin 3 ↦ 2 * N)).1
  have hη0 : 0 ≤ η := by
    dsimp [η]
    linarith [Real.add_one_le_exp (swapDefect4D G C.wilsonPlaq β N)]
  have hη79 : η ≤ 1 / 79 := by
    dsimp [η]
    linarith [exp_le_80_div_79_of_le_eightieth hcold]
  have hη64 : η ≤ 1 / 64 := by linarith
  set r : ℝ := ((d + 1 : ℕ) : ℝ) / (N : ℝ)
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hNR_pos.le
  have hr_half : r ≤ 1 / 2 := by
    dsimp [r]
    rw [div_le_iff₀ hNR_pos]
    have hcast : (2 : ℝ) * ((d + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hd_half
    linarith
  have hterm1 : η ^ r ≤ (1 / 64 : ℝ) ^ r := Real.rpow_le_rpow hη0 hη64 hr0
  have hq1 : 1 ≤ (g' + 1) / N := (Nat.le_div_iff_mul_le hN_pos).mpr (by omega)
  have hpow_le : η ^ ((g' + 1) / N) ≤ η := by
    calc η ^ ((g' + 1) / N) ≤ η ^ 1 := pow_le_pow_of_le_one hη0 (by linarith) hq1
      _ = η := pow_one η
  have h64_le : (1 / 64 : ℝ) ≤ (1 / 8 : ℝ) * (1 / 64 : ℝ) ^ r := by
    have hbase : (1 / 8 : ℝ) ≤ (1 / 64 : ℝ) ^ r := by
      rw [← one_div_64_rpow_half]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hr_half
    nlinarith
  have hsum_le : η ^ r + 6 * η ^ ((g' + 1) / N) ≤ 4 * (1 / 64 : ℝ) ^ r := by
    have h6 : 6 * η ^ ((g' + 1) / N) ≤ 6 * ((1 / 8 : ℝ) * (1 / 64 : ℝ) ^ r) := by
      nlinarith [hpow_le, hη64, h64_le]
    have hpos_rpow : 0 ≤ (1 / 64 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) r
    linarith
  have hrpow_exp : (1 / 64 : ℝ) ^ r ≤ Real.exp (-(Real.log 64 / (N : ℝ)) * (d : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 64), one_div, Real.log_inv]
    apply Real.exp_le_exp.mpr
    have hlog_pos : 0 < Real.log 64 := Real.log_pos (by norm_num)
    have hd_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hdiv_le : (d : ℝ) / (N : ℝ) ≤ r :=
      div_le_div_of_nonneg_right hd_le hNR_pos.le
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hlog_pos.le
    have heq1 : -(Real.log 64 / (N : ℝ)) * (d : ℝ) = -(Real.log 64 * ((d : ℝ) / (N : ℝ))) := by ring
    have heq2 : -Real.log 64 * r = -(Real.log 64 * r) := by ring
    rw [heq1, heq2]
    linarith
  have hW : 0 ≤ W₁ * W₂ := mul_nonneg h₁.weight_nonneg h₂.weight_nonneg
  calc _ ≤ W₁ * W₂ * (η ^ r + 6 * η ^ ((g' + 1) / N)) := hexact
    _ ≤ W₁ * W₂ * (4 * (1 / 64 : ℝ) ^ r) := mul_le_mul_of_nonneg_left hsum_le hW
    _ ≤ W₁ * W₂ * (4 * Real.exp (-(Real.log 64 / (N : ℝ)) * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_exp (by norm_num)) hW
    _ = 4 * W₁ * W₂ * Real.exp (-(Real.log 64 / (N : ℝ)) * (d : ℝ)) := by ring

/-! ## Part 2. Cell-centered 384-element `SignedPerm4` action & `plaqCubeCellField` covariance (`P2`) -/

private lemma cell_signed_zmodCast_comp {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (b₂ b₁ : Bool) (z : ZMod m₁) :
    (if (b₂ ^^ b₁) then -zmodCast (h₁.trans h₂) z - 1 else zmodCast (h₁.trans h₂) z) =
      (if b₂ then
        -zmodCast h₂ (if b₁ then -zmodCast h₁ z - 1 else zmodCast h₁ z) - 1
       else
        zmodCast h₂ (if b₁ then -zmodCast h₁ z - 1 else zmodCast h₁ z)) := by
  cases h₁; cases h₂; cases b₂ <;> cases b₁ <;> simp <;> ring

/-- **CELL-CENTERED HYPEROCTAHEDRAL SITE ACTION (`cellActSite`, `P2a`):**
    Covariant left action of `SignedPerm4` on unit hypercubes `[x, x + 1)^4`, sending coordinate
    `x (g.perm μ)` to `-x (g.perm μ) - 1` when `g.neg μ = true` and `x (g.perm μ)` otherwise. -/
def cellActSite (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    (x : Site4D N) : Site4D N' :=
  fun μ ↦
    let z : ZMod (N' μ) := zmodCast (h μ) (x (g.perm μ))
    if g.neg μ then -z - 1 else z

lemma cellActSite_apply (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    (x : Site4D N) (μ : Fin 4) :
    cellActSite g h x μ =
      if g.neg μ then -zmodCast (h μ) (x (g.perm μ)) - 1
      else zmodCast (h μ) (x (g.perm μ)) := rfl

lemma cellActSite_congr_elem {g₁ g₂ : SignedPerm4} (heq : g₁ = g₂) {N N' : Fin 4 → ℕ}
    (h₁ : ∀ μ, N (g₁.perm μ) = N' μ) (h₂ : ∀ μ, N (g₂.perm μ) = N' μ) (x : Site4D N) :
    cellActSite g₁ h₁ x = cellActSite g₂ h₂ x := by
  subst heq
  rfl

@[simp] theorem cellActSite_one {N : Fin 4 → ℕ}
    (h : ∀ μ, N ((1 : SignedPerm4).perm μ) = N μ := oneCompat N) (x : Site4D N) :
    cellActSite 1 h x = x := by
  have hc : cellActSite 1 h x = cellActSite 1 (oneCompat N) x := rfl
  rw [hc]
  funext μ
  rfl

/-- **Covariant left group-action law for `cellActSite`.** -/
theorem cellActSite_mul (g k : SignedPerm4) {N₁ N₂ N₃ : Fin 4 → ℕ}
    (hk : ∀ ν, N₁ (k.perm ν) = N₂ ν) (hg : ∀ μ, N₂ (g.perm μ) = N₃ μ) (x : Site4D N₁) :
    cellActSite (g * k) (mulCompat hk hg) x = cellActSite g hg (cellActSite k hk x) := by
  funext μ
  exact cell_signed_zmodCast_comp (hk (g.perm μ)) (hg μ) (g.neg μ) (k.neg (g.perm μ))
    (x (k.perm (g.perm μ)))

@[simp] theorem cellActSite_inv_left (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (x : Site4D N) :
    cellActSite g⁻¹ (invCompat h) (cellActSite g h x) = x :=
  (cellActSite_mul g⁻¹ g h (invCompat h) x).symm.trans
    ((cellActSite_congr_elem (inv_mul_cancel g) _ (oneCompat N) x).trans
      (cellActSite_one (oneCompat N) x))

@[simp] theorem cellActSite_inv_right (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (y : Site4D N') :
    cellActSite g h (cellActSite g⁻¹ (invCompat h) y) = y :=
  (cellActSite_mul g g⁻¹ (invCompat h) h y).symm.trans
    ((cellActSite_congr_elem (mul_inv_cancel g) _ (oneCompat N') y).trans
      (cellActSite_one (oneCompat N') y))

def cellActSiteEquiv (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ) :
    Site4D N ≃ Site4D N' where
  toFun := cellActSite g h
  invFun := cellActSite g⁻¹ (invCompat h)
  left_inv := cellActSite_inv_left g h
  right_inv := cellActSite_inv_right g h

theorem cellActSite_ofPerm (σ : Equiv.Perm (Fin 4)) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N ((ofPerm σ).perm μ) = N' μ) (x : Site4D N) :
    cellActSite (ofPerm σ) h x = actSite (ofPerm σ) h x := rfl

theorem cellActSite_reflAxis0 {N : Fin 4 → ℕ}
    (h : ∀ μ, N ((reflAxis 0).perm μ) = N μ := reflAxisCompat 0 N) (x : Site4D N) :
    cellActSite (reflAxis 0) h x = cellRefl0 x := by
  have hc : cellActSite (reflAxis 0) h x = cellActSite (reflAxis 0) (reflAxisCompat 0 N) x := rfl
  rw [hc]
  funext μ
  rw [cellActSite_apply]
  by_cases hμ : μ = 0
  · subst hμ
    simp [cellRefl0]
  · simp [cellRefl0, hμ]

/-- **Two-sided site-action control (`cellActSite_reflAxis_ne_actSite`):**
    On any cubic torus `cube4 L` with `2 ≤ L`, cell-centered reflection `cellActSite (reflAxis μ)`
    disagrees with naive origin reflection `actSite (reflAxis μ)` at the origin cell `0`. -/
theorem cellActSite_reflAxis_ne_actSite {L : ℕ} (hL : 2 ≤ L) (μ : Fin 4) :
    cellActSite (reflAxis μ) (isoCompat L (reflAxis μ)) (0 : Site4D (cube4 L)) ≠
      actSite (reflAxis μ) (isoCompat L (reflAxis μ)) (0 : Site4D (cube4 L)) := by
  unfold cube4
  intro heq
  have hμ := congrFun heq μ
  simp only [cellActSite_apply, actSite_apply, reflAxis_neg_apply, decide_true, ↓reduceIte,
    Pi.zero_apply, zmodCast_zero, neg_zero, zero_sub] at hμ
  exact zmod_one_ne_zero hL (neg_eq_zero.mp hμ)

section HypercubeSignedPerm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

private def CellIsoInv {L : ℕ} (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (g : SignedPerm4) : Prop :=
  ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
    φ (cellActSite g (isoCompat L g) x) (actConfIso G g U) = φ x U

private lemma cellIsoInv_one {L : ℕ} (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ) :
    CellIsoInv φ 1 := by
  unfold CellIsoInv cube4 at *
  intro x U
  have hx : cellActSite 1 (isoCompat L 1) x = x := cellActSite_one (isoCompat L 1) x
  have hU : actConfIso G 1 U = U := actConfIso_one G U
  rw [hx, hU]

private lemma cellIsoInv_mul {L : ℕ} {φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ}
    {g k : SignedPerm4} (hg : CellIsoInv φ g) (hk : CellIsoInv φ k) :
    CellIsoInv φ (g * k) := by
  unfold CellIsoInv cube4 at *
  intro x U
  have hx : cellActSite (g * k) (isoCompat L (g * k)) x =
      cellActSite g (isoCompat L g) (cellActSite k (isoCompat L k) x) :=
    cellActSite_mul g k (isoCompat L k) (isoCompat L g) x
  have hU : actConfIso G (g * k) U = actConfIso G g (actConfIso G k U) :=
    actConfIso_mul G g k U
  rw [hx, hU, hg, hk]

private lemma cellIsoInv_plaqCube_reflAxis0 {L : ℕ} (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) :
    CellIsoInv (L := L) (plaqCubeCellField s) (reflAxis 0) := by
  unfold CellIsoInv cube4 at *
  intro x U
  have hx : cellActSite (reflAxis 0) (isoCompat L (reflAxis 0)) x = cellRefl0 x :=
    cellActSite_reflAxis0 (isoCompat L (reflAxis 0)) x
  have hU : actConfIso G (reflAxis 0) U = reflLinkConfig0 U :=
    actConf_reflAxis0 (isoCompat L (reflAxis 0)) U
  rw [hx, hU]
  have h := plaqCubeCellField_cellRefl0 s hs_conj hs_inv (cellRefl0 x) U
  rw [cellRefl0_involutive] at h
  exact h.symm

private lemma cellIsoInv_plaqCube_ofPerm {L : ℕ} (σ : Equiv.Perm (Fin 4)) (s : G → ℝ)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) :
    CellIsoInv (L := L) (plaqCubeCellField s) (ofPerm σ) := by
  intro x U
  exact plaqCubeCellField_ofPerm σ s hs_inv x U

private lemma cellIsoInv_plaqCube_reflAxis {L : ℕ} (μ : Fin 4) (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u) :
    CellIsoInv (L := L) (plaqCubeCellField s) (reflAxis μ) := by
  have hconj : ofPerm (Equiv.swap 0 μ) * reflAxis 0 * ofPerm (Equiv.swap 0 μ) = reflAxis μ := by
    have hc := ofPerm_conj_reflAxis (Equiv.swap 0 μ) 0
    rw [← ofPerm_inv, Equiv.swap_inv, Equiv.swap_apply_left] at hc
    exact hc
  rw [← hconj]
  exact cellIsoInv_mul
    (cellIsoInv_mul (cellIsoInv_plaqCube_ofPerm (Equiv.swap 0 μ) s hs_inv)
      (cellIsoInv_plaqCube_reflAxis0 s hs_conj hs_inv))
    (cellIsoInv_plaqCube_ofPerm (Equiv.swap 0 μ) s hs_inv)

/-- **FULL 384-ELEMENT `SignedPerm4` INVARIANCE OF `plaqCubeCellField` ON `cube4 L` (`P2b`):**
    Simultaneous cell action `cellActSite g` and link action `actConfIso G g` leave
    `plaqCubeCellField s` invariant for EVERY `g : SignedPerm4` (proper rotations, spatial
    reflections, Euclidean time reflection, and parity inversions). -/
theorem plaqCubeCellField_signedPerm_iso {L : ℕ} (g : SignedPerm4)
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqCubeCellField s (cellActSite g (isoCompat L g) x) (actConfIso G g U) =
      plaqCubeCellField s x U := by
  have hstep : ∀ μ : Fin 4, ∀ b : Bool,
      CellIsoInv (L := L) (plaqCubeCellField s) (if b then reflAxis μ else 1) := by
    intro μ b
    cases b
    · exact cellIsoInv_one _
    · exact cellIsoInv_plaqCube_reflAxis μ s hs_conj hs_inv
  have hsign : CellIsoInv (L := L) (plaqCubeCellField s) (signElem g.neg) := by
    rw [signElem_eq_prod_reflAxis g.neg]
    exact cellIsoInv_mul
      (cellIsoInv_mul (cellIsoInv_mul (hstep 0 (g.neg 0)) (hstep 1 (g.neg 1)))
        (hstep 2 (g.neg 2)))
      (hstep 3 (g.neg 3))
  have hall : CellIsoInv (L := L) (plaqCubeCellField s) g := by
    rw [signedPerm4_eq_signElem_mul_ofPerm g]
    exact cellIsoInv_mul hsign (cellIsoInv_plaqCube_ofPerm g.perm s hs_inv)
  exact hall x U

/-- **CONTRAVARIANT CELL COVARIANCE OF `plaqCubeCellField` FOR ALL 384 `SignedPerm4` (`P2c`):**
    `plaqCubeCellField s (cellActSite g⁻¹ _ x) U = plaqCubeCellField s x (actConfIso G g U)`
    for every `g : SignedPerm4`. -/
theorem plaqCubeCellField_signedPerm {L : ℕ} (g : SignedPerm4)
    (s : G → ℝ) (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqCubeCellField s (cellActSite g⁻¹ (isoCompat L g⁻¹) x) U =
      plaqCubeCellField s x (actConfIso G g U) := by
  have hiso := plaqCubeCellField_signedPerm_iso g s hs_conj hs_inv
    (cellActSite g⁻¹ (isoCompat L g⁻¹) x) U
  unfold cube4 at x hiso ⊢
  have hcan : cellActSite g (isoCompat L g) (cellActSite g⁻¹ (isoCompat L g⁻¹) x) = x :=
    cellActSite_inv_right g (isoCompat L g) x
  rw [hcan] at hiso
  exact hiso.symm

/-- **AFFINE RENORMALISATION PRESERVES FULL 384-ELEMENT `SignedPerm4` INVARIANCE.** -/
theorem aff_signedPerm_invariant {L : ℕ} (g : SignedPerm4) (c d : ℝ)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (cellActSite g (isoCompat L g) x) (actConfIso G g U) = φ x U)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    aff c d φ (cellActSite g (isoCompat L g) x) (actConfIso G g U) = aff c d φ x U := by
  unfold aff
  rw [hφ]

/-- **`selfNorm` PRESERVES FULL 384-ELEMENT `SignedPerm4` INVARIANCE.** -/
theorem selfNorm_signedPerm_invariant {L : ℕ} [NeZero L] (g : SignedPerm4)
    (s : G → ℝ) (β a : ℝ)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (cellActSite g (isoCompat L g) x) (actConfIso G g U) = φ x U)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    selfNorm s β (cube4 L) a φ R hR t₀ ht₀ f hf_bdd hf_pos
        (cellActSite g (isoCompat L g) x) (actConfIso G g U) =
      selfNorm s β (cube4 L) a φ R hR t₀ ht₀ f hf_bdd hf_pos x U :=
  aff_signedPerm_invariant g _ _ φ hφ x U

/-- **TWO-SIDED OBSERVABLE CONTROL (`plaqCellField_breaks_reflAxis1`):**
    Unlike `plaqCubeCellField` (which averages all 24 hypercube boundary faces), the 12-plaquette
    time-reflected `plaqCellField` breaks spatial cell reflection `reflAxis 1` on `cube4 L`
    (`2 ≤ L`) whenever `s g₀ ≠ s 1` and `s 1 ≠ 0` (`s u⁻¹ = s u`). -/
theorem plaqCellField_breaks_reflAxis1 (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {L : ℕ} (hL : 2 ≤ L) (g₀ : G) (hg₀ : s g₀ ≠ s 1) (hs1 : s 1 ≠ 0) :
    ∃ U : Link4D (cube4 L) → G,
      plaqCellField s
        (cellActSite (reflAxis 1)⁻¹ (isoCompat L (reflAxis 1)⁻¹) (0 : Site4D (cube4 L))) U ≠
        plaqCellField s (0 : Site4D (cube4 L)) (actConfIso G (reflAxis 1) U) := by
  classical
  unfold cube4
  have hN : ∀ μ : Fin 4, 2 ≤ (fun _ : Fin 4 ↦ L) μ := fun _ ↦ hL
  let z₀ : Site4D (fun _ : Fin 4 ↦ L) := 0
  let U : Link4D (fun _ : Fin 4 ↦ L) → G := fun e ↦ if e = (z₀, (2 : Fin 4)) then g₀ else 1
  refine ⟨U, ?_⟩
  have hU_refl : actConfIso G (reflAxis 1) U = U := by
    funext ⟨w, ν⟩
    have hact : actConfIso G (reflAxis 1) U (w, ν) = reflLinkConfigAxis 1 U (w, ν) := rfl
    rw [hact, reflLinkConfigAxis_apply]
    by_cases hν1 : ν = 1
    · subst hν1
      have hne1 : ((Function.update w 1 (-w 1 - 1), (1 : Fin 4)) : Link4D (fun _ ↦ L)) ≠ (z₀, 2) :=
        fun h ↦ by cases congrArg Prod.snd h
      have hne2 : ((w, (1 : Fin 4)) : Link4D (fun _ ↦ L)) ≠ (z₀, 2) :=
        fun h ↦ by cases congrArg Prod.snd h
      simp [U, hne1, hne2]
    · simp only [hν1, ↓reduceIte]
      have hw0 : reflSiteAxis 1 w = z₀ ↔ w = z₀ := by
        constructor
        · intro hr
          rw [← reflSiteAxis_involutive 1 w, hr]
          funext κ
          by_cases hκ : κ = 1
          · subst hκ; simp [reflSiteAxis, z₀]
          · simp [reflSiteAxis, z₀, hκ]
        · rintro rfl
          funext κ
          by_cases hκ : κ = 1
          · subst hκ; simp [reflSiteAxis, z₀]
          · simp [reflSiteAxis, z₀, hκ]
      by_cases hν2 : ν = 2
      · subst hν2
        by_cases hw : w = z₀
        · subst hw
          have hr0 : reflSiteAxis 1 z₀ = z₀ := hw0.mpr rfl
          simp [U, hr0]
        · have hr_ne : reflSiteAxis 1 w ≠ z₀ := fun h ↦ hw (hw0.mp h)
          simp [U, hw, hr_ne]
      · have hne1 : ((reflSiteAxis 1 w, ν) : Link4D (fun _ ↦ L)) ≠ (z₀, 2) :=
          fun h ↦ hν2 (congrArg Prod.snd h)
        have hne2 : ((w, ν) : Link4D (fun _ ↦ L)) ≠ (z₀, 2) :=
          fun h ↦ hν2 (congrArg Prod.snd h)
        simp [U, hne1, hne2]
  rw [hU_refl]
  have hU_far : ∀ (w : Site4D (fun _ ↦ L)) (ν : Fin 4), w ≠ z₀ → U (w, ν) = 1 := by
    intro w ν hw
    have hne : ((w, ν) : Link4D (fun _ ↦ L)) ≠ (z₀, 2) := fun h ↦ hw (congrArg Prod.fst h)
    simp [U, hne]
  have hU_z0 : ∀ ν : Fin 4, U (z₀, ν) = if ν = 2 then g₀ else 1 := by
    intro ν
    by_cases hν : ν = 2
    · subst hν; simp [U]
    · have hne : ((z₀, ν) : Link4D (fun _ ↦ L)) ≠ (z₀, 2) := fun h ↦ hν (congrArg Prod.snd h)
      simp [U, hne, hν]
  have hsite_z0 : ∀ (a b : Fin 4) (hab : a < b),
      plaquetteHolonomy4D U (z₀, ⟨(a, b), hab⟩) =
        (if a = 2 then g₀ else 1) * (if b = 2 then g₀ else 1)⁻¹ := by
    intro a b hab
    simp only [plaquetteHolonomy4D]
    rw [hU_z0 a, hU_far _ b (shiftSite4D_ne hN z₀ a), hU_far _ a (shiftSite4D_ne hN z₀ b), hU_z0 b]
    simp
  have hne0 : shiftSite4D z₀ 0 ≠ z₀ := shiftSite4D_ne hN z₀ 0
  have hne0_sh : ∀ c : Fin 4, c ≠ 0 → shiftSite4D (shiftSite4D z₀ 0) c ≠ z₀ := by
    intro c hc h
    have h0 := congrFun h 0
    simp only [shiftSite4D, Function.update_of_ne hc.symm, Function.update_self, z₀, Pi.zero_apply,
      zero_add] at h0
    exact zmod_one_ne_zero hL h0
  have hup_z0 : ∀ (a b : Fin 4) (hab : a < b), a ≠ 0 →
      plaquetteHolonomy4D U (shiftSite4D z₀ 0, ⟨(a, b), hab⟩) = 1 := by
    intro a b hab ha
    have hb : b ≠ 0 := fun hb0 ↦ by rw [hb0] at hab; exact absurd hab (Fin.not_lt_zero a)
    simp only [plaquetteHolonomy4D]
    rw [hU_far _ a hne0, hU_far _ b (hne0_sh a ha), hU_far _ a (hne0_sh b hb), hU_far _ b hne0]
    simp
  have hS_z0 : plaqSiteField s z₀ U = (s 1 + s g₀ + s 1 + s g₀ + s 1 + s g₀) / (6 * s 1) := by
    unfold plaqSiteField
    rw [sum_planes]
    simp only [hsite_z0]
    simp [hs_inv]
  have hU_z0_up : plaqUpperField s z₀ U = (s 1 + s g₀ + s 1 + s 1 + s 1 + s 1) / (6 * s 1) := by
    unfold plaqUpperField
    rw [sum_planes]
    have e12 := hup_z0 1 2 (by decide) (by decide)
    have e13 := hup_z0 1 3 (by decide) (by decide)
    have e23 := hup_z0 2 3 (by decide) (by decide)
    simp [hsite_z0, e12, e13, e23, hs_inv]
  set y₀ : Site4D (fun _ ↦ L) := cellActSite (reflAxis 1)⁻¹ (isoCompat L (reflAxis 1)⁻¹) z₀
  have hy₀_coord : ∀ μ : Fin 4, y₀ μ = if μ = 1 then -1 else 0 := by
    intro μ
    dsimp [y₀]
    rw [cellActSite_congr_elem (reflAxis_inv 1) _ (isoCompat L (reflAxis 1)), cellActSite_apply]
    by_cases hμ : μ = 1
    · subst hμ; simp [z₀]
    · simp [z₀, hμ]
  have hy₀_ne : y₀ ≠ z₀ := by
    intro h
    have h1 := congrFun h 1
    rw [hy₀_coord 1] at h1
    simp only [↓reduceIte, z₀, Pi.zero_apply] at h1
    exact zmod_one_ne_zero hL (neg_eq_zero.mp h1)
  have hy₀_sh1 : shiftSite4D y₀ 1 = z₀ := by
    funext μ
    by_cases hμ : μ = 1
    · subst hμ
      simp only [shiftSite4D, Function.update_self, hy₀_coord 1, ↓reduceIte, z₀, Pi.zero_apply]
      ring
    · simp [shiftSite4D, hμ, hy₀_coord μ, z₀]
  have hy₀_sh_ne1 : ∀ c : Fin 4, c ≠ 1 → shiftSite4D y₀ c ≠ z₀ := by
    intro c hc h
    have h1 := congrFun h 1
    simp only [shiftSite4D, Function.update_of_ne hc.symm, hy₀_coord 1, ↓reduceIte, z₀,
      Pi.zero_apply] at h1
    exact zmod_one_ne_zero hL (neg_eq_zero.mp h1)
  have hsite_y0 : ∀ (a b : Fin 4) (hab : a < b),
      plaquetteHolonomy4D U (y₀, ⟨(a, b), hab⟩) = if a = 1 ∧ b = 2 then g₀ else 1 := by
    intro a b hab
    simp only [plaquetteHolonomy4D]
    rw [hU_far y₀ a hy₀_ne, hU_far y₀ b hy₀_ne]
    by_cases ha1 : a = 1
    · subst ha1
      have hb1 : b ≠ 1 := ne_of_gt hab
      rw [hy₀_sh1, hU_z0 b, hU_far _ 1 (hy₀_sh_ne1 b hb1)]
      simp
    · rw [hU_far _ b (hy₀_sh_ne1 a ha1)]
      by_cases hb1 : b = 1
      · subst hb1
        have ha2 : a ≠ 2 := by
          intro h2
          rw [h2] at hab
          exact absurd hab (by decide)
        rw [hy₀_sh1, hU_z0 a]
        simp [ha1, ha2]
      · rw [hU_far _ a (hy₀_sh_ne1 b hb1)]
        simp [ha1]
  have hy₀_sh0_ne : shiftSite4D y₀ 0 ≠ z₀ := hy₀_sh_ne1 0 (by decide)
  have hy₀_sh0_sh_ne : ∀ c : Fin 4, c ≠ 0 → shiftSite4D (shiftSite4D y₀ 0) c ≠ z₀ := by
    intro c hc h
    have h0 := congrFun h 0
    simp only [shiftSite4D, Function.update_of_ne hc.symm, Function.update_self, hy₀_coord 0,
      (by decide : (0 : Fin 4) ≠ 1), ↓reduceIte, z₀, Pi.zero_apply, zero_add] at h0
    exact zmod_one_ne_zero hL h0
  have hup_y0 : ∀ (a b : Fin 4) (hab : a < b), a ≠ 0 →
      plaquetteHolonomy4D U (shiftSite4D y₀ 0, ⟨(a, b), hab⟩) = 1 := by
    intro a b hab ha
    have hb : b ≠ 0 := fun hb0 ↦ by rw [hb0] at hab; exact absurd hab (Fin.not_lt_zero a)
    simp only [plaquetteHolonomy4D]
    rw [hU_far _ a hy₀_sh0_ne, hU_far _ b (hy₀_sh0_sh_ne a ha),
      hU_far _ a (hy₀_sh0_sh_ne b hb), hU_far _ b hy₀_sh0_ne]
    simp
  have hS_y0 : plaqSiteField s y₀ U = (s 1 + s 1 + s 1 + s g₀ + s 1 + s 1) / (6 * s 1) := by
    unfold plaqSiteField
    rw [sum_planes]
    simp only [hsite_y0]
    simp
  have hU_y0_up : plaqUpperField s y₀ U = (s 1 + s 1 + s 1 + s 1 + s 1 + s 1) / (6 * s 1) := by
    unfold plaqUpperField
    rw [sum_planes]
    have u12 := hup_y0 1 2 (by decide) (by decide)
    have u13 := hup_y0 1 3 (by decide) (by decide)
    have u23 := hup_y0 2 3 (by decide) (by decide)
    simp [hsite_y0, u12, u13, u23]
  intro heq
  change plaqCellField s y₀ U = plaqCellField s z₀ U at heq
  unfold plaqCellField at heq
  rw [hS_y0, hU_y0_up, hS_z0, hU_z0_up] at heq
  have h12 : (12 : ℝ) * s 1 ≠ 0 := mul_ne_zero (by norm_num) hs1
  have hlin : (11 * s 1 + s g₀) / (12 * s 1) = (8 * s 1 + 4 * s g₀) / (12 * s 1) := by
    linear_combination heq
  have hnum : 11 * s 1 + s g₀ = 8 * s 1 + 4 * s g₀ :=
    (div_left_inj' h12).mp hlin
  exact hg₀ (by linarith)

/-! ## Part 3. Full 384-element `SignedPerm4` Schwinger distribution symmetry (`P3`) -/

private lemma ae_not_lattice_hyperplane (a : ℝ) (n : ℕ) :
    ∀ᵐ x : SpacetimeN n, ∀ (i : Fin n) (ν : Fin 4) (j : ℤ), x i ν ≠ (j : ℝ) * a := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro ν
  rw [ae_all_iff]
  intro j
  exact (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n ↦ (volume : Measure Spacetime4)) i).ae
    (Measure.ae_eval_ne (fun _ : Fin 4 ↦ (volume : Measure ℝ)) ν ((j : ℝ) * a))

private lemma idxSite_cellIdx_o4EquivN_signedPerm_of_not_hyperplane {L : ℕ} (g : SignedPerm4)
    {a : ℝ} (ha : 0 < a) (n : ℕ) {x : SpacetimeN n}
    (hx : ∀ (i : Fin n) (ν : Fin 4) (j : ℤ), x i ν ≠ (j : ℝ) * a) (i : Fin n) :
    idxSite (cube4 L) (cellIdx a n (o4EquivN n (toOrthogonal g) x) i) =
      cellActSite g (isoCompat L g) (idxSite (cube4 L) (cellIdx a n x i)) := by
  unfold cube4
  funext μ
  have ho4 : o4EquivN n (toOrthogonal g) x i μ =
      (if g.neg μ then (-1 : ℝ) else 1) * x i (g.perm μ) := by
    change (toOrthogonal g).1.mulVec (x i) μ = _
    rw [toOrthogonal_mulVec, smul_apply]
  change ((⌊o4EquivN n (toOrthogonal g) x i μ / a⌋ : ℤ) : ZMod L) =
    cellActSite g (isoCompat L g) (idxSite (fun _ ↦ L) (cellIdx a n x i)) μ
  rw [ho4, cellActSite_apply]
  have hz : zmodCast (isoCompat L g μ) ((idxSite (fun _ ↦ L) (cellIdx a n x i)) (g.perm μ)) =
      ((⌊x i (g.perm μ) / a⌋ : ℤ) : ZMod L) := rfl
  rw [hz]
  cases hneg : g.neg μ
  · simp
  · simp only [↓reduceIte, neg_one_mul]
    rw [floor_neg_div_of_not_int ha (hx i (g.perm μ))]
    push_cast
    ring

private lemma siteCorr_signedPerm_eq_of_not_hyperplane {L : ℕ} [NeZero L] (g : SignedPerm4)
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (cellActSite g (isoCompat L g) x) (actConfIso G g U) = φ x U)
    (n : ℕ) {x : SpacetimeN n}
    (hx : ∀ (i : Fin n) (ν : Fin 4) (j : ℤ), x i ν ≠ (j : ℝ) * a) :
    siteCorr s β (cube4 L) a φ n (o4EquivN n (toOrthogonal g) x) =
      siteCorr s β (cube4 L) a φ n x := by
  have hidx := fun i : Fin n ↦
    idxSite_cellIdx_o4EquivN_signedPerm_of_not_hyperplane (L := L) g ha n hx i
  unfold siteCorr siteCorrSites
  simp only [hidx]
  unfold cube4 at φ hφ ⊢
  rw [← ymExpect4D_actConfIso (G := G) (L := L) g hs_conj hs_inv β
    (fun U ↦ ∏ i : Fin n,
      φ (cellActSite g (isoCompat L g) (idxSite (fun _ ↦ L) (cellIdx a n x i))) U)]
  congr 1
  funext U
  exact Finset.prod_congr rfl fun i _ ↦ hφ _ U

/-- **FULL 384-ELEMENT `SignedPerm4` INVARIANCE OF `latticeSchwinger` (`latticeSchwinger_signedPerm_eq`, `P3`):**
    On every cubic 4-torus `cube4 L` (`1 ≤ L`, `0 < a`), for every site observable `φ` satisfying
    `(cellActSite g, actConfIso G g)` covariance, the smeared `n`-point `latticeSchwinger`
    distribution is invariant under `schwartzO4N n (toOrthogonal g)` for ALL 384 elements
    `g : SignedPerm4` (proper rotations, axis reflections, time reflection, and parity inversions). -/
theorem latticeSchwinger_signedPerm_eq {L : ℕ} [NeZero L] (g : SignedPerm4)
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {a : ℝ} (ha : 0 < a)
    (φ : Site4D (cube4 L) → (Link4D (cube4 L) → G) → ℝ)
    (hφ : ∀ (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      φ (cellActSite g (isoCompat L g) x) (actConfIso G g U) = φ x U)
    (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β (cube4 L) a φ n (schwartzO4N n (toOrthogonal g) F) =
      latticeSchwinger s β (cube4 L) a φ n F := by
  rw [latticeSchwinger_apply_siteCorr, latticeSchwinger_apply_siteCorr]
  set Q := toOrthogonal g
  have hae : ∀ᵐ x : SpacetimeN n,
      schwartzO4N n Q F x * ((siteCorr s β (cube4 L) a φ n x : ℝ) : ℂ) =
        F (o4EquivN n Q x) * ((siteCorr s β (cube4 L) a φ n (o4EquivN n Q x) : ℝ) : ℂ) := by
    filter_upwards [ae_not_lattice_hyperplane a n] with x hx
    rw [siteCorr_signedPerm_eq_of_not_hyperplane g hs_conj hs_inv β ha φ hφ n hx]
    rfl
  rw [integral_congr_ae hae]
  exact MeasurePreserving.integral_comp'
    (f := (o4EquivN n Q).toHomeomorph.toMeasurableEquiv)
    (measurePreserving_o4EquivN n Q)
    (fun y : SpacetimeN n ↦ F y * ((siteCorr s β (cube4 L) a φ n y : ℝ) : ℂ))

/-- **384-ELEMENT `SignedPerm4` SCHWINGER SYMMETRY OF `plaqCubeCellField` (`P3b`).** -/
theorem plaqCubeCellField_latticeSchwinger_signedPerm_eq {L : ℕ} [NeZero L] (g : SignedPerm4)
    {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (β : ℝ) {a : ℝ} (ha : 0 < a) (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β (cube4 L) a (plaqCubeCellField s) n
        (schwartzO4N n (toOrthogonal g) F) =
      latticeSchwinger s β (cube4 L) a (plaqCubeCellField s) n F :=
  latticeSchwinger_signedPerm_eq g hs_conj hs_inv β ha (plaqCubeCellField s)
    (plaqCubeCellField_signedPerm_iso g s hs_conj hs_inv) n F

/-- **384-ELEMENT `SignedPerm4` SCHWINGER SYMMETRY OF `selfNorm` OF `plaqCubeCellField` (`P3c`).** -/
theorem selfNorm_plaqCubeCellField_latticeSchwinger_signedPerm_eq {L : ℕ} [NeZero L]
    (g : SignedPerm4) {s : G → ℝ} (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {a : ℝ} (ha : 0 < a)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (ht₀ : 0 < t₀) (f : SchwartzMap Spacetime4 ℂ)
    (hf_bdd : ∀ v : Spacetime4, f v ≠ 0 → euclidNormSq4 v ≤ R ^ 2)
    (hf_pos : ∀ v : Spacetime4, f v ≠ 0 → t₀ ≤ v 0)
    (n : ℕ) (F : SchwartzMap (SpacetimeN n) ℂ) :
    latticeSchwinger s β (cube4 L) a
        (selfNorm s β (cube4 L) a (plaqCubeCellField s) R hR t₀ ht₀ f hf_bdd hf_pos) n
        (schwartzO4N n (toOrthogonal g) F) =
      latticeSchwinger s β (cube4 L) a
        (selfNorm s β (cube4 L) a (plaqCubeCellField s) R hR t₀ ht₀ f hf_bdd hf_pos) n F :=
  latticeSchwinger_signedPerm_eq g hs_conj hs_inv β ha _
    (selfNorm_signedPerm_invariant g s β a (plaqCubeCellField s)
      (plaqCubeCellField_signedPerm_iso g s hs_conj hs_inv) R hR t₀ ht₀ f hf_bdd hf_pos) n F

end HypercubeSignedPerm

/-! ## Part 4. Coherent infinite-volume exhaustion for all compact simple Lie groups (`P4`) -/

/-- **UNIFORM INFINITE-VOLUME COHERENCE PACKAGE ACROSS ALL COMPACT SIMPLE LIE GROUPS (`simpleLie_all_axes_cluster_atTop`, `P4`):**
    For every `(G, L : IsCompactConnectedSimpleLieGroup G)`, spacing `a > 0`, and both
    - the dimension-free normalised cold band `0 ≤ β_norm ≤ 1 / 92` (`β_kernel = β_norm / L.repDim`), and
    - the unnormalised cold band `0 ≤ β_kernel ≤ 1 / (48 * L.repDim)`:
    1. **Eventually along `Filter.atTop` (`∀ᶠ N in atTop`, specifically `64 ≤ N`) on `cube4 (2 * N)`:**
       - `swapDefect4D` is cold (`≤ 1 / 80`);
       - Across **all four** axes `μ ∈ {0, 1, 2, 3}`, separated slab observables satisfy
         `|Cov(F, H)| ≤ 4 * W₁ * W₂ * exp(-(Real.log 64 / N) * d)`;
       - Across **all four** axes `μ ∈ {0, 1, 2, 3}`, Osterwalder-Schrader site reflection positivity holds;
       - Under **all 384** signed permutations `g : SignedPerm4`, `latticeSchwinger` of `plaqCubeCellField`
         (and `selfNorm`) is invariant under `schwartzO4N n (toOrthogonal g)`.
    2. **Across the infinite spatial box exhaustion (`volDatum` & `boxVolCarrier`):**
       For every base side `M` (`64 ≤ M`) and cold schedule `β_sched` (including constant cold-band
       schedules `β_sched m ∈ [0, 1 / (48 * L.repDim)]` or `Aperanton.SimpleLieMatrixReduction4D.lastColdOf G L (rungN M m)`),
       both `SliceVolumeDatum4D.volDatum` and `SliceBoxFields4D.boxVolCarrier` satisfy `OSHasMassGap`
       with gap `(13 / 80) / (M * a)` and strongly continuous unitary `ℝ³` spatial translations
       commuting with real-time evolution `osRealTime`. -/
theorem simpleLie_all_axes_cluster_atTop
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (L : IsCompactConnectedSimpleLieGroup G) {a : ℝ} (ha : 0 < a) :
    (∀ {β_norm : ℝ}, 0 ≤ β_norm → β_norm ≤ 1 / 92 →
      ∀ᶠ N : ℕ in atTop,
        0 < N ∧
        swapDefect4D G L.carrier.wilsonPlaq (β_norm / (L.repDim : ℝ)) N ≤ 1 / 80 ∧
        (∀ hN : 0 < N,
         letI : NeZero N := ⟨hN.ne'⟩
         letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero hN.ne'⟩
         (∀ (μ : Fin 4) (p : ZMod (2 * N)) {s₁ s₂ : ℕ} (_ : 1 ≤ s₁) (_ : 1 ≤ s₂)
            (d g' : ℕ) (_ : s₁ + d + s₂ + g' = 2 * N) (_ : 2 * (d + 1) ≤ N) (_ : N ≤ g' + 1)
            {W₁ W₂ : ℝ}
            {F₁ F₂ : (Link4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)) → G) → ℝ}
            (_ : IsSlabSum p s₁ W₁ F₁) (_ : IsSlabSum (p + ((s₁ + d : ℕ) : ZMod (2 * N))) s₂ W₂ F₂),
            |ymExpect4D G L.carrier.wilsonPlaq (β_norm / (L.repDim : ℝ)) (cube4 (2 * N))
                (fun U ↦ axisSlabObs μ F₁ U * axisSlabObs μ F₂ U) -
              ymExpect4D G L.carrier.wilsonPlaq (β_norm / (L.repDim : ℝ)) (cube4 (2 * N))
                (axisSlabObs μ F₁) *
                ymExpect4D G L.carrier.wilsonPlaq (β_norm / (L.repDim : ℝ)) (cube4 (2 * N))
                  (axisSlabObs μ F₂)| ≤
              4 * W₁ * W₂ * Real.exp (-(Real.log 64 / (N : ℝ)) * (d : ℝ))) ∧
         (∀ (μ : Fin 4) {F : (Link4D (cube4 (2 * N)) → G) → ℝ}, Continuous F →
            (∀ U V : Link4D (cube4 (2 * N)) → G,
              (∀ e : Link4D (cube4 (2 * N)), ¬ isNegHalfLinkAxis μ N e → U e = V e) → F U = F V) →
            0 ≤ ymExpect4D G L.carrier.wilsonPlaq (β_norm / (L.repDim : ℝ)) (cube4 (2 * N))
              (fun U ↦ F (reflLinkConfigAxis μ U) * F U)) ∧
         (∀ (g : SignedPerm4) (n : ℕ) (Φ : SchwartzMap (SpacetimeN n) ℂ),
            latticeSchwinger L.carrier.wilsonPlaq (β_norm / (L.repDim : ℝ)) (cube4 (2 * N)) a
                (plaqCubeCellField L.carrier.wilsonPlaq) n (schwartzO4N n (toOrthogonal g) Φ) =
              latticeSchwinger L.carrier.wilsonPlaq (β_norm / (L.repDim : ℝ)) (cube4 (2 * N)) a
                (plaqCubeCellField L.carrier.wilsonPlaq) n Φ))) ∧
    (∀ {β : ℝ}, 0 ≤ β → β ≤ 1 / (48 * (L.repDim : ℝ)) →
      ∀ᶠ N : ℕ in atTop,
        swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1 / 80) ∧
    (∀ (M : ℕ) [NeZero M] (β_sched : ℕ → ℝ),
      (∀ m : ℕ, swapDefect4D G L.carrier.wilsonPlaq (β_sched m) (rungN M m) ≤ 1 / 80) →
      OSHasMassGap (volDatum L.carrier β_sched M ha).toOSData ((13 / 80 : ℝ) / ((M : ℝ) * a)) ∧
      OSHasMassGap (boxVolCarrier L.carrier β_sched M ha).osData ((13 / 80 : ℝ) / ((M : ℝ) * a)) ∧
      (∀ s s' : Fin 3 → ℝ,
        spaceOp (boxVolCarrier L.carrier β_sched M ha) (s + s') =
          spaceOp (boxVolCarrier L.carrier β_sched M ha) s *
            spaceOp (boxVolCarrier L.carrier β_sched M ha) s')) := by
  have hd_pos : (0 : ℝ) < (L.repDim : ℝ) := by
    have := L.carrier.two_le_dim
    positivity
  refine ⟨?_, ?_, ?_⟩
  · intro β_norm hβ0 hβ92
    refine Filter.eventually_atTop.mpr ⟨64, fun N hN64 ↦ ?_⟩
    have hN_pos : 0 < N := by omega
    have hβk0 : 0 ≤ β_norm / (L.repDim : ℝ) := div_nonneg hβ0 hd_pos.le
    have hcold_norm := (normPlaq_uniform_cold_band L.carrier).1 hβ0 hβ92 hN64
    rw [swapDefect4D_normPlaq_eq L.carrier hβ0 N] at hcold_norm
    letI : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN_pos⟩
    letI : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (NeZero.ne N)⟩
    refine ⟨hN_pos, hcold_norm, fun _ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro μ p s₁ s₂ hs₁ hs₂ d g' hL hd_half hg' W₁ W₂ F₁ F₂ h₁ h₂
      exact ymExpect4D_axis_slab_cluster_bound G L.carrier hβk0 N μ hcold_norm
        p hs₁ hs₂ d g' hL hd_half hg' h₁ h₂
    · intro μ F hF hF_supp
      exact ymExpect4D_site_reflection_positive_axis G μ rfl hN_pos
        L.carrier.continuous_wilsonPlaq L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv
        (β_norm / (L.repDim : ℝ)) hF hF_supp
    · intro g n Φ
      exact plaqCubeCellField_latticeSchwinger_signedPerm_eq g
        L.carrier.wilsonPlaq_conj L.carrier.wilsonPlaq_inv (β_norm / (L.repDim : ℝ)) ha n Φ
  · intro β hβ0 hβ48
    refine Filter.eventually_atTop.mpr ⟨64, fun N hN64 ↦ ?_⟩
    exact (carrier_uniform_cold_band L.carrier).1 hβ0 hβ48 hN64
  · intro M _ β_sched hcold
    exact ⟨volDatum_gap L.carrier β_sched M ha hcold,
      boxVolDatum_gap L.carrier β_sched M ha hcold,
      spaceOp_add (boxVolCarrier L.carrier β_sched M ha)⟩

end
end Aperanton.InfiniteVolumeCoherent4D

#print axioms Aperanton.InfiniteVolumeCoherent4D.axisSlabObs_slabFn_locality
#print axioms Aperanton.InfiniteVolumeCoherent4D.ymExpect4D_axis_slabSum_cluster_exact
#print axioms Aperanton.InfiniteVolumeCoherent4D.ymExpect4D_axis_slab_cluster_bound
#print axioms Aperanton.InfiniteVolumeCoherent4D.cellActSite_mul
#print axioms Aperanton.InfiniteVolumeCoherent4D.cellActSite_reflAxis_ne_actSite
#print axioms Aperanton.InfiniteVolumeCoherent4D.plaqCubeCellField_signedPerm_iso
#print axioms Aperanton.InfiniteVolumeCoherent4D.plaqCubeCellField_signedPerm
#print axioms Aperanton.InfiniteVolumeCoherent4D.plaqCellField_breaks_reflAxis1
#print axioms Aperanton.InfiniteVolumeCoherent4D.latticeSchwinger_signedPerm_eq
#print axioms Aperanton.InfiniteVolumeCoherent4D.plaqCubeCellField_latticeSchwinger_signedPerm_eq
#print axioms Aperanton.InfiniteVolumeCoherent4D.selfNorm_plaqCubeCellField_latticeSchwinger_signedPerm_eq
#print axioms Aperanton.InfiniteVolumeCoherent4D.simpleLie_all_axes_cluster_atTop
