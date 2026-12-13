/-
  Aperanton/GaugeCurvatureDualAndStress4D.lean -- ΔΕΚΑΣΤΥΛΟΝ (`dekastylon`), Module YM-3:
    Jaffe–Witten (§4–§5) Local Gauge-Invariant Curvature Operator Algebra on `LatticeGaugeModel4D`:
    Parity-Odd Dual-Plaquette Topological Pseudoscalar Density `plaqDualPseudoscalarField` (`0^{-+}`),
    Symmetric Traceless 4D Lattice Stress-Energy Tensor `plaqStressTensorField μ ν` (`2^{++}`),
    Full 384-Element Hyperoctahedral (`SignedPerm4`) Pseudoscalar & Rank-2 Tensor Transformation Laws,
    Multi-Channel Haar Path-Integral Orthogonality (`0^{++} ⊥ 0^{-+} ⊥ 2^{++}`),
    Hyperoctahedral `L = 9` Stabilizer Anisotropy Threshold, and Concrete `SU(2)` Non-Triviality Witnesses.

  Serves:
    `DOCS/III-DEKASTYLON-THE-CLAY-STANDARD-MICRO-OPEN-PROBLEMS-ACROSS-YANG-MILLS-BSD-NAVIER-STOKES-AND-MODULARITY-PREREGISTRATION.md`
    (staked strictly before code at commit `70669b0a34`, row 3 / YM-3).

  What is proved unconditionally in the Lean 4.35.0 kernel:
    1. Hypercube Cell & Corner Covariance (`actCell`, `actCellIso`, `actCorner`, `signedPermDet`,
       `orientedCornerPlaq`, `curvBilinear`):
       - Exact covariant action `actCell` of all 384 elements `g : SignedPerm4` on unit 4-cubes
         `[x, x + 1]⁴`, agreeing on axis permutations `ofPerm σ` with `actSite` and on coordinate
         reflections `reflAxis μ` with `cellReflAxis μ x = Function.update x μ (-x μ - 1)`
         (`cellReflAxis 0 = ClaySpecCellReflection4D.cellRefl0`), with shift cancellation
         `actCellIso g y - actCellIso g x = actSite g (cube4Compat L g) (y - x)`.
       - Corner-based oriented plaquette holonomies `orientedCornerPlaq` inside `[x, x + 1]⁴` and
         bilinear curvature pairing `curvBilinear s A B = s (A⁻¹ * B) - s (A * B)`, proving exact
         basepoint gauge conjugation, inversion oddness in each slot, symmetry `curvBilinear s B A =
         curvBilinear s A B`, and face-holonomy bridge `s_orientedCornerPlaq_eq_plaquetteHolonomy4D`.
    2. Parity-Odd Dual-Plaquette Pseudoscalar Density (`plaqDualPseudoscalarField`, `0^{-+}`):
       - Combines complementary plane pairs `(01, 23)` (`+1`), `(02, 13)` (`-1`), `(03, 12)` (`+1`)
         across all 16 corners of `[x, x + 1]⁴`; proves exact local gauge invariance, torus shift
         covariance, continuity, `|plaqDualPseudoscalarField| ≤ 1`, and `r_loc = 1` locality
         (`latticeFieldBlock_plaqDualPseudoscalar`).
       - Full 384-element `SignedPerm4` pseudoscalar law `plaqDualPseudoscalarField_actConfIso`
         (`= signedPermDet g * plaqDualPseudoscalarField`), exact single-axis reflection oddness
         `plaqDualPseudoscalarField_reflAxis_neg` (`= -plaqDualPseudoscalarField`) vs parity evenness
         `plaqCubeCellField_reflAxis_even` (`= +plaqCubeCellField`), vacuum vanishing
         `ymExpect4D_pseudoscalar_eq_zero`, and exact `0^{++} ⊥ 0^{-+}` Haar path-integral
         orthogonality (`ymExpect4D_scalar_mul_pseudoscalar_of_improper_stab`,
         `ymExpect4D_scalar_mul_pseudoscalar_eq_zero`,
         `ymExpect4D_scalar_mul_pseudoscalar_same_site_eq_zero`,
         `ymExpect4D_scalar_mul_pseudoscalar_timeSlice_eq_zero`,
         `ymExpect4D_scalar_mul_pseudoscalar_torusSum_eq_zero`, and
         `ymExpect4D_scalar_mul_pseudoscalar_all_sites_of_le_eight`), plus the sharp `L = 9`
         hyperoctahedral improper-stabilizer threshold (`b4_improper_stabilizer_threshold_nine`).
    3. Symmetric Traceless 4D Lattice Stress-Energy Tensor (`plaqStressTensorField μ ν`, `2^{++}`):
       - Ties plane averages directly to `plaqCubeCellField`
         (`sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField`), proves gauge invariance, torus shift
         covariance, continuity, and `r_loc = 1` locality (`latticeFieldBlock_plaqStressTensor`),
         exact symmetry `plaqStressTensorField_symm`, pointwise trace-freeness
         `sum_diag_plaqStressTensorField_eq_zero` (`∑ μ : Fin 4, T_{μμ}(x, U) = 0`), full 384-element
         orthogonal rank-2 tensor congruence `plaqStressTensorField_matrix_actConfIso`, isotropic
         vacuum vanishing `ymExpect4D_diag_stress_eq_zero` & `ymExpect4D_stress_eq_zero`, and
         pairwise channel orthogonality `0^{++} ⊥ 2^{++}` & `0^{-+} ⊥ 2^{++}`.
    4. Concrete `SU2Group` Non-Triviality Witnesses (`2 ≤ L`, including `cube4 2`):
       - `plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq 0 su2DualWitnessConfig = 1 / 3 ≠ 0`,
       - `plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 0 0 su2AnisoWitnessConfig = -3 / 4 ≠ 0`
         (with `T_{11} = T_{22} = T_{33} = 1 / 4`),
       - `plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 1 0 su2ShearWitnessConfig = 1 / 2 ≠ 0`.

  Law 51 Scope: Classical lattice gauge operator algebra and hyperoctahedral selection rules (`W = 0`);
  the 4D continuum Yang–Mills mass gap is not claimed as unconditionally proved here.
  Zero `sorry`, zero custom postulates, zero `native_decide`.
-/
import Aperanton.ContinuumO4Restoration4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.style.haveILetI false
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.flexible false
set_option linter.hashCommand false

namespace Aperanton.GaugeCurvatureDualAndStress4D

open Filter Set Topology MeasureTheory Matrix Finset
open Aperanton Aperanton.ClayYangMillsDefs Aperanton.ClayMillenniumSpec4D
open Aperanton.LatticeGaugeModel4D Aperanton.Peristrophe
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ClaySpecFieldChecks4D Aperanton.ClaySpecCellReflection4D
open Aperanton.ContinuumO4Restoration4D
open Aperanton.LatticeGroup4D
open SignedPerm4

noncomputable section

/-! ## Section 1. Hypercube Cell Action `actCell`, Corner Action `actCorner`, and `signedPermDet` -/

/-- Side-compatibility witness on `cube4 L` matching `Site4D (cube4 L)` without unfolding `cube4`. -/
lemma cube4Compat (L : ℕ) (g : SignedPerm4) :
    ∀ μ, cube4 L (g.perm μ) = cube4 L μ := fun _ ↦ rfl

private lemma fin4_cases (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by
  fin_cases μ <;> decide

private lemma fin4_eq_three_of_ne {x : Fin 4} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) : x = 3 := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact (h0 rfl).elim
  · exact (h1 rfl).elim
  · exact (h2 rfl).elim
  · rfl

/-- Time-slice subset `{ y ∈ Site4D (cube4 L) | y 0 = t }` typed cleanly for decidable filtering. -/
def timeSliceSites (L : ℕ) [NeZero L] (t : ZMod L) : Finset (Site4D (cube4 L)) :=
  @Finset.filter (Site4D (cube4 L)) (fun y ↦ @Eq (ZMod L) (y 0) t)
    (fun y ↦ ZMod.decidableEq L (y 0) t) Finset.univ

@[simp] lemma mem_timeSliceSites {L : ℕ} [NeZero L] {t : ZMod L} {y : Site4D (cube4 L)} :
    y ∈ timeSliceSites L t ↔ @Eq (ZMod L) (y 0) t := by
  simp only [timeSliceSites, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Canonical anisotropic test vector `(1, 2, 3, 4) ∈ Site4D (cube4 9)` for the `L = 9`
    hyperoctahedral stabilizer threshold. -/
def b4AnisoSite9 : Site4D (cube4 9) :=
  fun μ ↦ (![(1 : ZMod 9), 2, 3, 4] μ)

/-- Cell reflection along coordinate axis `μ : Fin 4`: sends `[x_μ, x_μ + 1]` to `[-x_μ - 1, -x_μ]`,
    generalizing `ClaySpecCellReflection4D.cellRefl0` (`μ = 0`) to all four Euclidean axes. -/
def cellReflAxis (μ : Fin 4) {N : Fin 4 → ℕ} (x : Site4D N) : Site4D N :=
  Function.update x μ (-x μ - 1)

@[simp] lemma cellReflAxis_zero {N : Fin 4 → ℕ} (x : Site4D N) :
    cellReflAxis 0 x = cellRefl0 x := rfl

@[simp] lemma cellReflAxis_involutive (μ : Fin 4) {N : Fin 4 → ℕ} (x : Site4D N) :
    cellReflAxis μ (cellReflAxis μ x) = x := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [cellReflAxis, Function.update_self]
    ring
  · simp [cellReflAxis, hν]

/-- Equivalence of `Site4D N` induced by `cellReflAxis μ`. -/
def cellReflAxisEquiv (μ : Fin 4) {N : Fin 4 → ℕ} : Site4D N ≃ Site4D N where
  toFun := cellReflAxis μ
  invFun := cellReflAxis μ
  left_inv := cellReflAxis_involutive μ
  right_inv := cellReflAxis_involutive μ

/-- **Covariant action of `g : SignedPerm4` on unit hypercube cells `[x, x + 1]⁴`** between
    compatible lattices `N` and `N'`: agrees with `actSite` on axis permutations (`g.neg μ = false`)
    and reflects unit cells by `z ↦ -z - 1` when `g.neg μ = true`. -/
def actCell (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    (x : Site4D N) : Site4D N' :=
  fun μ ↦
    let z : ZMod (N' μ) := zmodCast (h μ) (x (g.perm μ))
    if g.neg μ then -z - 1 else z

lemma actCell_apply (g : SignedPerm4) {N N' : Fin 4 → ℕ} (h : ∀ μ, N (g.perm μ) = N' μ)
    (x : Site4D N) (μ : Fin 4) :
    actCell g h x μ =
      if g.neg μ then -zmodCast (h μ) (x (g.perm μ)) - 1 else zmodCast (h μ) (x (g.perm μ)) := rfl

lemma actCell_congr_elem {g₁ g₂ : SignedPerm4} (heq : g₁ = g₂) {N N' : Fin 4 → ℕ}
    (h₁ : ∀ μ, N (g₁.perm μ) = N' μ) (h₂ : ∀ μ, N (g₂.perm μ) = N' μ) (x : Site4D N) :
    actCell g₁ h₁ x = actCell g₂ h₂ x := by
  subst heq
  rfl

@[simp] theorem actCell_one {N : Fin 4 → ℕ}
    (h : ∀ μ, N ((1 : SignedPerm4).perm μ) = N μ := oneCompat N) (x : Site4D N) :
    actCell 1 h x = x := by
  have hc : actCell 1 h x = actCell 1 (oneCompat N) x := rfl
  rw [hc]
  funext μ
  rfl

private lemma cell_zmodCast_comp {m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    (b₂ b₁ : Bool) (z : ZMod m₁) :
    (if b₂.xor b₁ then -zmodCast (h₁.trans h₂) z - 1 else zmodCast (h₁.trans h₂) z) =
      (if b₂ then -zmodCast h₂ (if b₁ then -zmodCast h₁ z - 1 else zmodCast h₁ z) - 1
       else zmodCast h₂ (if b₁ then -zmodCast h₁ z - 1 else zmodCast h₁ z)) := by
  cases h₁; cases h₂; cases b₂ <;> cases b₁ <;> simp

/-- **Covariant group-action law of `actCell` across all 384 elements of `SignedPerm4`.** -/
theorem actCell_mul (g k : SignedPerm4) {N₁ N₂ N₃ : Fin 4 → ℕ}
    (hk : ∀ ν, N₁ (k.perm ν) = N₂ ν) (hg : ∀ μ, N₂ (g.perm μ) = N₃ μ) (x : Site4D N₁) :
    actCell (g * k) (mulCompat hk hg) x = actCell g hg (actCell k hk x) := by
  funext μ
  exact cell_zmodCast_comp (hk (g.perm μ)) (hg μ) (g.neg μ) (k.neg (g.perm μ))
    (x (k.perm (g.perm μ)))

@[simp] theorem actCell_inv_left (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (x : Site4D N) :
    actCell g⁻¹ (invCompat h) (actCell g h x) = x :=
  (actCell_mul g⁻¹ g h (invCompat h) x).symm.trans
    ((actCell_congr_elem (inv_mul_cancel g) _ (oneCompat N) x).trans (actCell_one (oneCompat N) x))

@[simp] theorem actCell_inv_right (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (y : Site4D N') :
    actCell g h (actCell g⁻¹ (invCompat h) y) = y :=
  (actCell_mul g g⁻¹ (invCompat h) h y).symm.trans
    ((actCell_congr_elem (mul_inv_cancel g) _ (oneCompat N') y).trans (actCell_one (oneCompat N') y))

theorem actCell_ofPerm (σ : Equiv.Perm (Fin 4)) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N ((ofPerm σ).perm μ) = N' μ) (x : Site4D N) :
    actCell (ofPerm σ) h x = actSite (ofPerm σ) h x := rfl

theorem actCell_reflAxis (μ : Fin 4) {N : Fin 4 → ℕ}
    (h : ∀ ν, N ((reflAxis μ).perm ν) = N ν := reflAxisCompat μ N) (x : Site4D N) :
    actCell (reflAxis μ) h x = cellReflAxis μ x := by
  have hc : actCell (reflAxis μ) h x = actCell (reflAxis μ) (reflAxisCompat μ N) x := rfl
  rw [hc]
  funext ν
  rw [actCell_apply]
  by_cases hν : ν = μ
  · subst hν; simp [cellReflAxis]
  · simp [cellReflAxis, hν]

/-- Isotropic-torus (`cube4 L`) specialization of `actCell`. -/
def actCellIso {L : ℕ} (g : SignedPerm4) (x : Site4D (cube4 L)) : Site4D (cube4 L) :=
  actCell g (cube4Compat L g) x

@[simp] lemma actCellIso_one {L : ℕ} (x : Site4D (cube4 L)) : actCellIso 1 x = x :=
  actCell_one (cube4Compat L 1) x

lemma actCellIso_mul {L : ℕ} (g k : SignedPerm4) (x : Site4D (cube4 L)) :
    actCellIso (g * k) x = actCellIso g (actCellIso k x) :=
  actCell_mul g k (cube4Compat L k) (cube4Compat L g) x

@[simp] lemma actCellIso_inv_left {L : ℕ} (g : SignedPerm4) (x : Site4D (cube4 L)) :
    actCellIso g⁻¹ (actCellIso g x) = x :=
  actCell_inv_left g (cube4Compat L g) x

@[simp] lemma actCellIso_inv_right {L : ℕ} (g : SignedPerm4) (x : Site4D (cube4 L)) :
    actCellIso g (actCellIso g⁻¹ x) = x :=
  actCell_inv_right g (cube4Compat L g) x

lemma actCellIso_ofPerm {L : ℕ} (σ : Equiv.Perm (Fin 4)) (x : Site4D (cube4 L)) :
    actCellIso (ofPerm σ) x = actSite (ofPerm σ) (cube4Compat L (ofPerm σ)) x := rfl

lemma actCellIso_reflAxis {L : ℕ} (μ : Fin 4) (x : Site4D (cube4 L)) :
    actCellIso (reflAxis μ) x = cellReflAxis μ x :=
  actCell_reflAxis μ (cube4Compat L (reflAxis μ)) x

/-- The `- 1` cell-center shift cancels identically in relative separations `y - x`. -/
theorem actCellIso_sub_eq_actSite {L : ℕ} (g : SignedPerm4) (x y : Site4D (cube4 L)) :
    actCellIso g y - actCellIso g x = actSite g (cube4Compat L g) (y - x) := by
  unfold actCellIso
  funext μ
  rw [Pi.sub_apply, actCell_apply, actCell_apply, actSite_apply]
  simp only [Pi.sub_apply, zmodCast_sub]
  cases g.neg μ <;> simp <;> ring

/-- Action of `g : SignedPerm4` on binary corners `ε : Fin 4 → Bool` of `[0, 1]⁴`. -/
def actCorner (g : SignedPerm4) (ε : Fin 4 → Bool) : Fin 4 → Bool :=
  fun μ ↦ (g.neg μ).xor (ε (g.perm μ))

@[simp] lemma actCorner_apply (g : SignedPerm4) (ε : Fin 4 → Bool) (μ : Fin 4) :
    actCorner g ε μ = (g.neg μ).xor (ε (g.perm μ)) := rfl

@[simp] lemma actCorner_one (ε : Fin 4 → Bool) : actCorner 1 ε = ε := by
  funext μ
  simp [actCorner]

lemma actCorner_mul (g k : SignedPerm4) (ε : Fin 4 → Bool) :
    actCorner (g * k) ε = actCorner g (actCorner k ε) := by
  funext μ
  simp [actCorner, Bool.xor_assoc]

@[simp] lemma actCorner_inv_left (g : SignedPerm4) (ε : Fin 4 → Bool) :
    actCorner g⁻¹ (actCorner g ε) = ε := by
  rw [← actCorner_mul, inv_mul_cancel, actCorner_one]

@[simp] lemma actCorner_inv_right (g : SignedPerm4) (ε : Fin 4 → Bool) :
    actCorner g (actCorner g⁻¹ ε) = ε := by
  rw [← actCorner_mul, mul_inv_cancel, actCorner_one]

/-- Permutation equivalence of the 16 corners `Fin 4 → Bool` induced by `g : SignedPerm4`. -/
def actCornerEquiv (g : SignedPerm4) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun := actCorner g
  invFun := actCorner g⁻¹
  left_inv := actCorner_inv_left g
  right_inv := actCorner_inv_right g

/-- **Fundamental cell-corner intertwining identity:** the corner `actCorner g ε` of cell
    `actCell g h x` equals the `actSite g h`-image of corner `ε` of cell `x`. -/
theorem cubeShiftSite_actCell_actCorner (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (x : Site4D N) (ε : Fin 4 → Bool) :
    cubeShiftSite (actCell g h x) (actCorner g ε) = actSite g h (cubeShiftSite x ε) := by
  funext μ
  rw [cubeShiftSite_apply, actCell_apply, actSite_apply, actCorner_apply,
    cubeShiftSite_apply, zmodCast_add]
  cases g.neg μ <;> cases ε (g.perm μ) <;> simp <;> ring

/-- Coordinate sign `±1` carried by `g : SignedPerm4` on axis `μ`. -/
def axisSign (g : SignedPerm4) (μ : Fin 4) : ℝ :=
  if g.neg μ then -1 else 1

@[simp] lemma axisSign_one (μ : Fin 4) : axisSign 1 μ = 1 := rfl

lemma axisSign_ofPerm (σ : Equiv.Perm (Fin 4)) (μ : Fin 4) : axisSign (ofPerm σ) μ = 1 := rfl

lemma axisSign_reflAxis (κ μ : Fin 4) :
    axisSign (reflAxis κ) μ = if μ = κ then -1 else 1 := by
  unfold axisSign
  by_cases h : μ = κ <;> simp [h]

@[simp] lemma axisSign_mul_self (g : SignedPerm4) (μ : Fin 4) :
    axisSign g μ * axisSign g μ = 1 := by
  unfold axisSign
  cases g.neg μ <;> norm_num

lemma axisSign_mul (g k : SignedPerm4) (μ : Fin 4) :
    axisSign (g * k) μ = axisSign g μ * axisSign k (g.perm μ) := by
  unfold axisSign
  rw [mul_neg_apply]
  cases g.neg μ <;> cases k.neg (g.perm μ) <;> simp

/-- Orthogonal determinant `det(g) ∈ {+1, -1}` of a signed permutation `g : SignedPerm4`. -/
def signedPermDet (g : SignedPerm4) : ℝ :=
  ((Equiv.Perm.sign g.perm : ℤ) : ℝ) * ∏ μ : Fin 4, axisSign g μ

@[simp] lemma signedPermDet_one : signedPermDet 1 = 1 := by
  simp [signedPermDet, axisSign]

lemma signedPermDet_ofPerm (σ : Equiv.Perm (Fin 4)) :
    signedPermDet (ofPerm σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  simp [signedPermDet, axisSign_ofPerm]

@[simp] lemma signedPermDet_reflAxis (μ : Fin 4) :
    signedPermDet (reflAxis μ) = -1 := by
  fin_cases μ <;> simp [signedPermDet, axisSign_reflAxis, Fin.prod_univ_four]

theorem signedPermDet_mul (g k : SignedPerm4) :
    signedPermDet (g * k) = signedPermDet g * signedPermDet k := by
  unfold signedPermDet
  rw [mul_perm, map_mul, Units.val_mul, Int.cast_mul]
  have hprod : (∏ μ : Fin 4, axisSign (g * k) μ) =
      (∏ μ : Fin 4, axisSign g μ) * ∏ μ : Fin 4, axisSign k μ := by
    simp_rw [axisSign_mul, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp g.perm (fun ν ↦ axisSign k ν)
  rw [hprod]
  ring

@[simp] lemma signedPermDet_sq (g : SignedPerm4) :
    signedPermDet g * signedPermDet g = 1 := by
  have hs : ((Equiv.Perm.sign g.perm : ℤ) : ℝ) * ((Equiv.Perm.sign g.perm : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g.perm) with h1 | hm1
    · simp [h1]
    · simp [hm1]
  unfold signedPermDet
  have hp : (∏ μ : Fin 4, axisSign g μ) * (∏ μ : Fin 4, axisSign g μ) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [axisSign_mul_self]
  calc
    (((Equiv.Perm.sign g.perm : ℤ) : ℝ) * ∏ μ : Fin 4, axisSign g μ) *
        (((Equiv.Perm.sign g.perm : ℤ) : ℝ) * ∏ μ : Fin 4, axisSign g μ)
      = (((Equiv.Perm.sign g.perm : ℤ) : ℝ) * ((Equiv.Perm.sign g.perm : ℤ) : ℝ)) *
          ((∏ μ : Fin 4, axisSign g μ) * ∏ μ : Fin 4, axisSign g μ) := by ring
    _ = 1 := by rw [hs, hp, mul_one]

@[simp] lemma signedPermDet_inv (g : SignedPerm4) :
    signedPermDet g⁻¹ = signedPermDet g := by
  have h := signedPermDet_mul g⁻¹ g
  rw [inv_mul_cancel, signedPermDet_one] at h
  have h2 := congrArg (fun r : ℝ ↦ r * signedPermDet g) h
  rw [mul_assoc, signedPermDet_sq, mul_one, one_mul] at h2
  exact h2.symm

/-- Explicit 3-transposition factorization of any permutation `σ : Equiv.Perm (Fin 4)`. -/
lemma perm_fin4_eq_three_swaps (σ : Equiv.Perm (Fin 4)) :
    ∃ (a b c : Fin 4),
      σ = Equiv.swap 0 a * (Equiv.swap 1 b * Equiv.swap 2 c) := by
  set σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 (σ 0) * σ
  have h1_0 : σ₁ 0 = 0 := by simp [σ₁]
  set σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 (σ₁ 1) * σ₁
  have h1_1_ne0 : σ₁ 1 ≠ 0 := fun e ↦ by
    have := σ₁.injective (e.trans h1_0.symm)
    exact (by decide : (1 : Fin 4) ≠ 0) this
  have h2_0 : σ₂ 0 = 0 := by
    show Equiv.swap 1 (σ₁ 1) (σ₁ 0) = 0
    rw [h1_0]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) h1_1_ne0.symm
  have h2_1 : σ₂ 1 = 1 := by simp [σ₂]
  set σ₃ : Equiv.Perm (Fin 4) := Equiv.swap 2 (σ₂ 2) * σ₂
  have h2_2_ne0 : σ₂ 2 ≠ 0 := fun e ↦
    (by decide : (2 : Fin 4) ≠ 0) (σ₂.injective (e.trans h2_0.symm))
  have h2_2_ne1 : σ₂ 2 ≠ 1 := fun e ↦
    (by decide : (2 : Fin 4) ≠ 1) (σ₂.injective (e.trans h2_1.symm))
  have h3_0 : σ₃ 0 = 0 := by
    show Equiv.swap 2 (σ₂ 2) (σ₂ 0) = 0
    rw [h2_0]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) h2_2_ne0.symm
  have h3_1 : σ₃ 1 = 1 := by
    show Equiv.swap 2 (σ₂ 2) (σ₂ 1) = 1
    rw [h2_1]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) h2_2_ne1.symm
  have h3_2 : σ₃ 2 = 2 := by simp [σ₃]
  have h3_3 : σ₃ 3 = 3 := by
    have hne0 : σ₃ 3 ≠ 0 := fun e ↦ (by decide : (3 : Fin 4) ≠ 0) (σ₃.injective (e.trans h3_0.symm))
    have hne1 : σ₃ 3 ≠ 1 := fun e ↦ (by decide : (3 : Fin 4) ≠ 1) (σ₃.injective (e.trans h3_1.symm))
    have hne2 : σ₃ 3 ≠ 2 := fun e ↦ (by decide : (3 : Fin 4) ≠ 2) (σ₃.injective (e.trans h3_2.symm))
    exact fin4_eq_three_of_ne hne0 hne1 hne2
  have hσ₃_one : σ₃ = 1 := Equiv.ext fun k ↦ by
    fin_cases k
    · exact h3_0
    · exact h3_1
    · exact h3_2
    · exact h3_3
  refine ⟨σ 0, σ₁ 1, σ₂ 2, ?_⟩
  have hs2 : σ₂ = Equiv.swap 2 (σ₂ 2) := by
    calc σ₂ = Equiv.swap 2 (σ₂ 2) * (Equiv.swap 2 (σ₂ 2) * σ₂) := by simp
      _ = Equiv.swap 2 (σ₂ 2) * σ₃ := rfl
      _ = Equiv.swap 2 (σ₂ 2) := by rw [hσ₃_one, mul_one]
  have hs1 : σ₁ = Equiv.swap 1 (σ₁ 1) * Equiv.swap 2 (σ₂ 2) := by
    calc σ₁ = Equiv.swap 1 (σ₁ 1) * (Equiv.swap 1 (σ₁ 1) * σ₁) := by simp
      _ = Equiv.swap 1 (σ₁ 1) * σ₂ := rfl
      _ = Equiv.swap 1 (σ₁ 1) * Equiv.swap 2 (σ₂ 2) := by rw [← hs2]
  calc σ = Equiv.swap 0 (σ 0) * (Equiv.swap 0 (σ 0) * σ) := by simp
    _ = Equiv.swap 0 (σ 0) * σ₁ := rfl
    _ = Equiv.swap 0 (σ 0) * (Equiv.swap 1 (σ₁ 1) * Equiv.swap 2 (σ₂ 2)) := by rw [← hs1]

theorem toMatrix_det_eq_signedPermDet (g : SignedPerm4) :
    (SignedPerm4.toMatrix g).det = signedPermDet g := by
  have hswap : ∀ i j : Fin 4,
      (SignedPerm4.toMatrix (ofPerm (Equiv.swap i j))).det =
        signedPermDet (ofPerm (Equiv.swap i j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 : Equiv.swap i i = (1 : Equiv.Perm (Fin 4)) := Equiv.swap_self i
      rw [h1, ofPerm_one, toMatrix_one, Matrix.det_one, signedPermDet_one]
    · rw [signedPermDet_ofPerm, Equiv.Perm.sign_swap hij]
      have hneg1 : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by norm_num
      rw [hneg1]
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim |
          (simp [SignedPerm4.toMatrix, ofPerm, Equiv.swap_apply_def, Matrix.det_succ_row_zero,
            Fin.sum_univ_succ, Fin.succAbove] <;> norm_num)
  have hperm : ∀ σ : Equiv.Perm (Fin 4),
      (SignedPerm4.toMatrix (ofPerm σ)).det = signedPermDet (ofPerm σ) := by
    intro σ
    obtain ⟨a, b, c, rfl⟩ := perm_fin4_eq_three_swaps σ
    rw [ofPerm_mul, ofPerm_mul, toMatrix_mul, toMatrix_mul, Matrix.det_mul, Matrix.det_mul,
      signedPermDet_mul, signedPermDet_mul, hswap, hswap, hswap]
  have hrefl : ∀ (κ : Fin 4) (b : Bool),
      (SignedPerm4.toMatrix (if b then reflAxis κ else 1)).det =
        signedPermDet (if b then reflAxis κ else 1) := by
    intro κ b
    cases b
    · simp [toMatrix_one]
    · simp only [↓reduceIte, signedPermDet_reflAxis]
      fin_cases κ <;>
        simp [SignedPerm4.toMatrix, reflAxis, Matrix.det_succ_row_zero,
          Fin.sum_univ_succ, Fin.succAbove]
  rw [signedPerm4_eq_signElem_mul_ofPerm g, signElem_eq_prod_reflAxis g.neg,
    toMatrix_mul, toMatrix_mul, toMatrix_mul, toMatrix_mul,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    signedPermDet_mul, signedPermDet_mul, signedPermDet_mul, signedPermDet_mul,
    hrefl, hrefl, hrefl, hrefl, hperm]

/-! ## Section 2. Hypercube Corner Edges, Oriented Corner Plaquettes, and `curvBilinear` -/

/-- Flip bit `α` of a binary hypercube corner `ε : Fin 4 → Bool`. -/
def flipCorner (ε : Fin 4 → Bool) (α : Fin 4) : Fin 4 → Bool :=
  Function.update ε α (!ε α)

@[simp] lemma flipCorner_apply_self (ε : Fin 4 → Bool) (α : Fin 4) :
    flipCorner ε α α = !ε α := by
  simp [flipCorner]

lemma flipCorner_apply_of_ne (ε : Fin 4 → Bool) {α β : Fin 4} (h : β ≠ α) :
    flipCorner ε α β = ε β := by
  simp [flipCorner, h]

@[simp] lemma flipCorner_involutive (ε : Fin 4 → Bool) (α : Fin 4) :
    flipCorner (flipCorner ε α) α = ε := by
  funext β
  by_cases h : β = α
  · subst h; simp [flipCorner]
  · simp [flipCorner, h]

lemma flipCorner_comm (ε : Fin 4 → Bool) {α β : Fin 4} (h : α ≠ β) :
    flipCorner (flipCorner ε α) β = flipCorner (flipCorner ε β) α := by
  funext κ
  by_cases hα : κ = α
  · subst hα
    simp [flipCorner, h]
  · by_cases hβ : κ = β
    · subst hβ
      simp [flipCorner, Ne.symm h]
    · simp [flipCorner, hα, hβ]

lemma flipCorner_three_of_ne (ε : Fin 4 → Bool) {μ ν : Fin 4} (h : μ ≠ ν) :
    flipCorner (flipCorner (flipCorner ε μ) ν) μ = flipCorner ε ν := by
  rw [flipCorner_comm ε h, flipCorner_involutive]

lemma flipCorner_four_cycle (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    flipCorner (flipCorner (flipCorner (flipCorner ε μ) ν) μ) ν = ε := by
  by_cases h : μ = ν
  · subst h
    simp
  · rw [flipCorner_three_of_ne ε h, flipCorner_involutive]

lemma flipCorner_actCorner (g : SignedPerm4) (ε : Fin 4 → Bool) (μ : Fin 4) :
    flipCorner (actCorner g ε) μ = actCorner g (flipCorner ε (g.perm μ)) := by
  funext κ
  by_cases hκ : κ = μ
  · subst hκ
    simp only [flipCorner, actCorner, Function.update_self]
    cases g.neg κ <;> cases ε (g.perm κ) <;> rfl
  · have hp : g.perm κ ≠ g.perm μ := fun e ↦ hκ (g.perm.injective e)
    simp [flipCorner, actCorner, hκ, hp]

private lemma shiftSite4D_cubeShiftSite_of_false {N : Fin 4 → ℕ}
    (x : Site4D N) {ε : Fin 4 → Bool} {α : Fin 4} (hε : ε α = false) :
    shiftSite4D (cubeShiftSite x ε) α = cubeShiftSite x (flipCorner ε α) := by
  funext ν
  by_cases hν : ν = α
  · subst hν
    simp [shiftSite4D, cubeShiftSite, flipCorner, hε]
  · simp [shiftSite4D, cubeShiftSite, flipCorner, hν]

private lemma backSite_cubeShiftSite_of_true {N : Fin 4 → ℕ}
    (x : Site4D N) {ε : Fin 4 → Bool} {α : Fin 4} (hε : ε α = true) :
    backSite (cubeShiftSite x ε) α = cubeShiftSite x (flipCorner ε α) := by
  funext ν
  by_cases hν : ν = α
  · subst hν
    simp only [backSite, cubeShiftSite, flipCorner, Function.update_self, hε,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    ring
  · simp [backSite, cubeShiftSite, flipCorner, hν]

private lemma siteNear4D_one_cubeShiftSite (N : Fin 4 → ℕ) (x : Site4D N) (ε : Fin 4 → Bool) :
    SiteNear4D N 1 x (cubeShiftSite x ε) := by
  refine ⟨fun ν ↦ if ε ν then 1 else 0, fun ν ↦ ?_, fun ν ↦ ?_⟩
  · by_cases h : ε ν = true <;> simp [h]
  · by_cases h : ε ν = true <;> simp [cubeShiftSite, h]

/-- Directed parallel transport along edge `α` of the unit 4-cube `[x, x + 1]⁴` starting at
    corner `ε` and ending at `flipCorner ε α`. -/
def cubeEdge {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (α : Fin 4) : G :=
  if ε α then (U (cubeShiftSite x (flipCorner ε α), α))⁻¹
  else U (cubeShiftSite x ε, α)

@[simp] lemma cubeEdge_flat {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (x : Site4D N) (ε : Fin 4 → Bool) (α : Fin 4) :
    cubeEdge (fun _ : Link4D N ↦ (1 : G)) x ε α = 1 := by
  unfold cubeEdge
  split_ifs <;> simp

lemma cubeEdge_flip_eq_inv {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (α : Fin 4) :
    cubeEdge U x (flipCorner ε α) α = (cubeEdge U x ε α)⁻¹ := by
  unfold cubeEdge
  rw [flipCorner_apply_self, flipCorner_involutive]
  cases ε α <;> simp

@[simp] lemma cubeEdge_mul_flip {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (α : Fin 4) :
    cubeEdge U x ε α * cubeEdge U x (flipCorner ε α) α = 1 := by
  rw [cubeEdge_flip_eq_inv, mul_inv_cancel]

lemma cubeEdge_shiftConfig {N : Fin 4 → ℕ} {G : Type*} [Group G] [MeasurableSpace G]
    (v : Site4D N) (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (α : Fin 4) :
    cubeEdge (shiftConfig v U) (x + v) ε α = cubeEdge U x ε α := by
  unfold cubeEdge
  split_ifs <;> simp [cubeShiftSite_add, shiftConfig_apply]

lemma cubeEdge_gaugeTransform {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (α : Fin 4) :
    cubeEdge (gaugeTransform4D g U) x ε α =
      g (cubeShiftSite x ε) * cubeEdge U x ε α * (g (cubeShiftSite x (flipCorner ε α)))⁻¹ := by
  unfold cubeEdge
  by_cases hε : ε α = true
  · have hfl : flipCorner ε α α = false := by simp [hε]
    simp only [hε, ↓reduceIte, gaugeTransform4D,
      shiftSite4D_cubeShiftSite_of_false x hfl, flipCorner_involutive]
    group
  · have hfl : ε α = false := Bool.eq_false_iff.mpr hε
    simp only [hfl, Bool.false_eq_true, ↓reduceIte, gaugeTransform4D,
      shiftSite4D_cubeShiftSite_of_false x hfl]

lemma cubeEdge_local {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (x : Site4D N) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e)
    (ε : Fin 4 → Bool) (α : Fin 4) :
    cubeEdge U x ε α = cubeEdge V x ε α := by
  unfold cubeEdge
  split_ifs
  · rw [h (cubeShiftSite x (flipCorner ε α), α) (siteNear4D_one_cubeShiftSite N x _)]
  · rw [h (cubeShiftSite x ε, α) (siteNear4D_one_cubeShiftSite N x _)]

lemma continuous_cubeEdge {N : Fin 4 → ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (x : Site4D N) (ε : Fin 4 → Bool) (α : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ cubeEdge U x ε α) := by
  unfold cubeEdge
  by_cases hε : ε α = true
  · simp only [hε, ↓reduceIte]
    exact (continuous_apply _).inv
  · simp only [hε, ↓reduceIte]
    exact continuous_apply _

/-- **Exact `SignedPerm4` equivariance of `cubeEdge` across all 384 group elements.** -/
theorem cubeEdge_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ : Fin 4) :
    cubeEdge (actConf g h U) (actCell g h x) (actCorner g ε) μ =
      cubeEdge U x ε (g.perm μ) := by
  have hpull : ∀ η : Fin 4 → Bool,
      actSite g⁻¹ (invCompat h) (cubeShiftSite (actCell g h x) (actCorner g η)) =
        cubeShiftSite x η := fun η ↦ by
    rw [cubeShiftSite_actCell_actCorner, actSite_inv_left]
  unfold cubeEdge
  rw [flipCorner_actCorner, actCorner_apply]
  cases hg : g.neg μ <;> cases hε : ε (g.perm μ)
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, actConf, pullLink, hg, hpull]
  · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, actConf, pullLink, hg, hpull]
  · have hfl_true : flipCorner ε (g.perm μ) (g.perm μ) = true := by simp [hε]
    simp only [Bool.true_xor, Bool.not_false, Bool.false_eq_true, ↓reduceIte, actConf, pullLink,
      hg, hpull, backSite_cubeShiftSite_of_true x hfl_true, flipCorner_involutive, inv_inv]
  · simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte, actConf, pullLink,
      hg, hpull, backSite_cubeShiftSite_of_true x hε]

/-- Unoriented corner plaquette loop from corner `ε` stepping along `μ` then `ν`. -/
def rawCornerLoop {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) : G :=
  let ε₁ := flipCorner ε μ
  let ε₂ := flipCorner ε₁ ν
  let ε₃ := flipCorner ε₂ μ
  cubeEdge U x ε μ * cubeEdge U x ε₁ ν * cubeEdge U x ε₂ μ * cubeEdge U x ε₃ ν

@[simp] lemma rawCornerLoop_self {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ : Fin 4) :
    rawCornerLoop U x ε μ μ = 1 := by
  unfold rawCornerLoop
  simp only [flipCorner_involutive, cubeEdge_mul_flip, one_mul]

lemma rawCornerLoop_swap {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    rawCornerLoop U x ε ν μ = (rawCornerLoop U x ε μ ν)⁻¹ := by
  by_cases h : μ = ν
  · subst h; simp
  · unfold rawCornerLoop
    dsimp only
    rw [flipCorner_three_of_ne ε h, flipCorner_three_of_ne ε (Ne.symm h),
      flipCorner_comm ε (Ne.symm h)]
    have e1 := cubeEdge_flip_eq_inv U x ε μ
    have e2 := cubeEdge_flip_eq_inv U x (flipCorner ε μ) ν
    have e3 := cubeEdge_flip_eq_inv U x (flipCorner ε ν) μ
    have e4 := cubeEdge_flip_eq_inv U x ε ν
    rw [← flipCorner_comm ε h] at e3
    calc
      cubeEdge U x ε ν * cubeEdge U x (flipCorner ε ν) μ *
          cubeEdge U x (flipCorner (flipCorner ε μ) ν) ν *
          cubeEdge U x (flipCorner ε μ) μ
        = (cubeEdge U x (flipCorner ε ν) ν)⁻¹ *
            (cubeEdge U x (flipCorner (flipCorner ε μ) ν) μ)⁻¹ *
            (cubeEdge U x (flipCorner ε μ) ν)⁻¹ *
            (cubeEdge U x ε μ)⁻¹ := by
          rw [e1, e2, e3, e4]
          simp only [inv_inv]
      _ = (cubeEdge U x ε μ * cubeEdge U x (flipCorner ε μ) ν *
            cubeEdge U x (flipCorner (flipCorner ε μ) ν) μ *
            cubeEdge U x (flipCorner ε ν) ν)⁻¹ := by group

lemma rawCornerLoop_gaugeTransform {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    rawCornerLoop (gaugeTransform4D g U) x ε μ ν =
      g (cubeShiftSite x ε) * rawCornerLoop U x ε μ ν * (g (cubeShiftSite x ε))⁻¹ := by
  unfold rawCornerLoop
  simp only [cubeEdge_gaugeTransform, flipCorner_four_cycle]
  group

lemma rawCornerLoop_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    rawCornerLoop (actConf g h U) (actCell g h x) (actCorner g ε) μ ν =
      rawCornerLoop U x ε (g.perm μ) (g.perm ν) := by
  unfold rawCornerLoop
  simp only [flipCorner_actCorner, cubeEdge_actConf]

/-- **Positively-oriented `(+μ, +ν)` corner plaquette holonomy** based at `cubeShiftSite x ε`:
    compensates the corner orientation parity `(ε μ).xor (ε ν)` so all 4 corners of each 2-face
    orient coherently with `(μ, ν)`. -/
def orientedCornerPlaq {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) : G :=
  if (ε μ).xor (ε ν) then rawCornerLoop U x ε ν μ
  else rawCornerLoop U x ε μ ν

@[simp] lemma orientedCornerPlaq_self {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ : Fin 4) :
    orientedCornerPlaq U x ε μ μ = 1 := by
  simp [orientedCornerPlaq]

@[simp] lemma orientedCornerPlaq_flat {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    orientedCornerPlaq (fun _ : Link4D N ↦ (1 : G)) x ε μ ν = 1 := by
  unfold orientedCornerPlaq rawCornerLoop
  split_ifs <;> simp

lemma orientedCornerPlaq_swap {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    orientedCornerPlaq U x ε ν μ = (orientedCornerPlaq U x ε μ ν)⁻¹ := by
  unfold orientedCornerPlaq
  rw [Bool.xor_comm (ε ν) (ε μ)]
  split_ifs
  · rw [rawCornerLoop_swap U x ε μ ν, inv_inv]
  · exact rawCornerLoop_swap U x ε μ ν

lemma orientedCornerPlaq_gaugeTransform {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (g : Site4D N → G) (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    orientedCornerPlaq (gaugeTransform4D g U) x ε μ ν =
      g (cubeShiftSite x ε) * orientedCornerPlaq U x ε μ ν * (g (cubeShiftSite x ε))⁻¹ := by
  unfold orientedCornerPlaq
  split_ifs <;> exact rawCornerLoop_gaugeTransform g U x ε _ _

lemma orientedCornerPlaq_shiftConfig {N : Fin 4 → ℕ} {G : Type*} [Group G] [MeasurableSpace G]
    (v : Site4D N) (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    orientedCornerPlaq (shiftConfig v U) (x + v) ε μ ν = orientedCornerPlaq U x ε μ ν := by
  unfold orientedCornerPlaq rawCornerLoop
  split_ifs <;> simp [cubeEdge_shiftConfig]

lemma orientedCornerPlaq_local {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (x : Site4D N) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e)
    (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    orientedCornerPlaq U x ε μ ν = orientedCornerPlaq V x ε μ ν := by
  unfold orientedCornerPlaq rawCornerLoop
  split_ifs <;> simp [cubeEdge_local x U V h]

lemma continuous_orientedCornerPlaq {N : Fin 4 → ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    Continuous (fun U : Link4D N → G ↦ orientedCornerPlaq U x ε μ ν) := by
  unfold orientedCornerPlaq rawCornerLoop
  by_cases h : (ε μ).xor (ε ν) = true
  · simp only [h, ↓reduceIte]
    exact (((continuous_cubeEdge x ε ν).mul (continuous_cubeEdge x _ μ)).mul
      (continuous_cubeEdge x _ ν)).mul (continuous_cubeEdge x _ μ)
  · simp only [h, ↓reduceIte]
    exact (((continuous_cubeEdge x ε μ).mul (continuous_cubeEdge x _ ν)).mul
      (continuous_cubeEdge x _ μ)).mul (continuous_cubeEdge x _ ν)

/-- **Exact `SignedPerm4` transformation law of `orientedCornerPlaq` across all 384 elements.** -/
theorem orientedCornerPlaq_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) (μ ν : Fin 4) :
    orientedCornerPlaq (actConf g h U) (actCell g h x) (actCorner g ε) μ ν =
      if (g.neg μ).xor (g.neg ν) then
        (orientedCornerPlaq U x ε (g.perm μ) (g.perm ν))⁻¹
      else
        orientedCornerPlaq U x ε (g.perm μ) (g.perm ν) := by
  unfold orientedCornerPlaq
  simp only [actCorner_apply, rawCornerLoop_actConf]
  cases g.neg μ <;> cases g.neg ν <;> cases ε (g.perm μ) <;> cases ε (g.perm ν) <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  all_goals first
    | rfl
    | exact rawCornerLoop_swap U x ε (g.perm μ) (g.perm ν)
    | (rw [rawCornerLoop_swap U x ε (g.perm μ) (g.perm ν), inv_inv])

/-- Explicit parallel-transport conjugacy relating all 4 corners of a 2-face `(μ < ν)` to
    `plaquetteHolonomy4D` at the base corner `ε₀ = Function.update (Function.update ε μ false) ν false`. -/
lemma orientedCornerPlaq_eq_conj_plaquetteHolonomy4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool)
    {μ ν : Fin 4} (hab : μ < ν) :
    let ε₀ := Function.update (Function.update ε μ false) ν false
    let y := cubeShiftSite x ε₀
    let P := plaquetteHolonomy4D U (y, ⟨(μ, ν), hab⟩)
    let e₁ := U (y, μ)
    let e₂ := U (shiftSite4D y μ, ν)
    let e₄ := U (y, ν)
    orientedCornerPlaq U x ε μ ν =
      if ε μ then
        if ε ν then (e₁ * e₂)⁻¹ * P * (e₁ * e₂)
        else e₁⁻¹ * P * e₁
      else
        if ε ν then e₄⁻¹ * P * e₄
        else P := by
  have hne : μ ≠ ν := ne_of_lt hab
  set ε₀ : Fin 4 → Bool := Function.update (Function.update ε μ false) ν false
  have hε₀_μ : ε₀ μ = false := by simp [ε₀, hne]
  have hε₀_ν : ε₀ ν = false := by simp [ε₀]
  let ε₁₀ : Fin 4 → Bool := flipCorner ε₀ μ
  let ε₀₁ : Fin 4 → Bool := flipCorner ε₀ ν
  let ε₁₁ : Fin 4 → Bool := flipCorner (flipCorner ε₀ μ) ν
  have h10_μ : ε₁₀ μ = true := by simp [ε₁₀, hε₀_μ]
  have h10_ν : ε₁₀ ν = false := by simp [ε₁₀, flipCorner, Ne.symm hne, hε₀_ν]
  have h01_μ : ε₀₁ μ = false := by simp [ε₀₁, flipCorner, hne, hε₀_μ]
  have h01_ν : ε₀₁ ν = true := by simp [ε₀₁, hε₀_ν]
  have h11_μ : ε₁₁ μ = true := by simp [ε₁₁, flipCorner, hne, hε₀_μ]
  have h11_ν : ε₁₁ ν = true := by simp [ε₁₁, flipCorner, Ne.symm hne, hε₀_ν]
  have hε_cases :
      (ε μ = false ∧ ε ν = false ∧ ε = ε₀) ∨
      (ε μ = true ∧ ε ν = false ∧ ε = ε₁₀) ∨
      (ε μ = false ∧ ε ν = true ∧ ε = ε₀₁) ∨
      (ε μ = true ∧ ε ν = true ∧ ε = ε₁₁) := by
    cases hμ : ε μ <;> cases hν : ε ν
    · refine Or.inl ⟨rfl, rfl, ?_⟩
      funext κ
      by_cases h1 : κ = ν
      · subst h1; simp [ε₀, hν]
      · by_cases h2 : κ = μ
        · subst h2; simp [ε₀, h1, hμ]
        · simp [ε₀, h1, h2]
    · refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
      funext κ
      by_cases h1 : κ = ν
      · subst h1; simp [ε₀₁, flipCorner, ε₀, hν]
      · by_cases h2 : κ = μ
        · subst h2; simp [ε₀₁, flipCorner, ε₀, h1, hμ]
        · simp [ε₀₁, flipCorner, ε₀, h1, h2]
    · refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
      funext κ
      by_cases h1 : κ = μ
      · subst h1; simp [ε₁₀, flipCorner, ε₀, hne, hμ]
      · by_cases h2 : κ = ν
        · subst h2; simp [ε₁₀, flipCorner, ε₀, h1, hν]
        · simp [ε₁₀, flipCorner, ε₀, h1, h2]
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))
      funext κ
      by_cases h1 : κ = ν
      · subst h1; rw [h11_ν, hν]
      · by_cases h2 : κ = μ
        · subst h2; rw [h11_μ, hμ]
        · simp [ε₁₁, flipCorner, ε₀, h1, h2]
  have hy_μ : cubeShiftSite x ε₁₀ = shiftSite4D (cubeShiftSite x ε₀) μ :=
    (shiftSite4D_cubeShiftSite_of_false x hε₀_μ).symm
  have hy_ν : cubeShiftSite x ε₀₁ = shiftSite4D (cubeShiftSite x ε₀) ν :=
    (shiftSite4D_cubeShiftSite_of_false x hε₀_ν).symm
  have hfl_11_μ : flipCorner ε₁₁ μ = ε₀₁ := flipCorner_three_of_ne ε₀ hne
  have hfl_11_ν : flipCorner ε₁₁ ν = ε₁₀ := by simp [ε₁₁, ε₁₀]
  have hfl_01_μ : flipCorner ε₀₁ μ = ε₁₁ := (flipCorner_comm ε₀ hne).symm
  rcases hε_cases with ⟨hμ, hν, heq⟩ | ⟨hμ, hν, heq⟩ | ⟨hμ, hν, heq⟩ | ⟨hμ, hν, heq⟩
  · simp only [hμ, hν, Bool.false_eq_true, ↓reduceIte]
    rw [heq]
    unfold orientedCornerPlaq rawCornerLoop plaquetteHolonomy4D cubeEdge
    simp only [hε₀_μ, hε₀_ν, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
    change U (cubeShiftSite x ε₀, μ) *
        (if ε₁₀ ν then _ else U (cubeShiftSite x ε₁₀, ν)) *
        (if ε₁₁ μ then (U (cubeShiftSite x (flipCorner ε₁₁ μ), μ))⁻¹ else _) *
        (if (flipCorner ε₁₁ μ) ν then (U (cubeShiftSite x (flipCorner (flipCorner ε₁₁ μ) ν), ν))⁻¹ else _) = _
    simp only [h10_ν, h11_μ, hfl_11_μ, h01_ν, ε₀₁, flipCorner_involutive, Bool.false_eq_true,
      ↓reduceIte, hy_μ, hy_ν]
  · simp only [hμ, hν, Bool.false_eq_true, ↓reduceIte]
    rw [heq]
    unfold orientedCornerPlaq rawCornerLoop plaquetteHolonomy4D cubeEdge
    simp only [h10_μ, h10_ν, Bool.true_xor, Bool.not_false, ↓reduceIte]
    have hf1 : flipCorner ε₁₀ ν = ε₁₁ := rfl
    have hf2 : flipCorner ε₁₁ μ = ε₀₁ := hfl_11_μ
    have hf3 : flipCorner ε₀₁ ν = ε₀ := flipCorner_involutive ε₀ ν
    simp only [hf1, hf2, hf3, h11_μ, h01_ν, hε₀_μ, hfl_11_ν, Bool.false_eq_true, ↓reduceIte,
      hy_μ, hy_ν]
    group
  · simp only [hμ, hν, Bool.false_eq_true, ↓reduceIte]
    rw [heq]
    unfold orientedCornerPlaq rawCornerLoop plaquetteHolonomy4D cubeEdge
    simp only [h01_μ, h01_ν, Bool.false_xor, ↓reduceIte]
    have hf1 : flipCorner ε₀₁ ν = ε₀ := flipCorner_involutive ε₀ ν
    have hf2 : flipCorner ε₀ μ = ε₁₀ := rfl
    have hf3 : flipCorner ε₁₀ ν = ε₁₁ := rfl
    simp only [hf1, hf2, hf3, hε₀_μ, h10_ν, h11_μ, hfl_11_μ, Bool.false_eq_true, ↓reduceIte,
      hy_μ, hy_ν]
    group
  · simp only [hμ, hν, ↓reduceIte]
    rw [heq]
    unfold orientedCornerPlaq rawCornerLoop plaquetteHolonomy4D cubeEdge
    simp only [h11_μ, h11_ν, Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
    have hf1 : flipCorner ε₁₁ μ = ε₀₁ := hfl_11_μ
    have hf2 : flipCorner ε₀₁ ν = ε₀ := flipCorner_involutive ε₀ ν
    have hf3 : flipCorner ε₀ μ = ε₁₀ := rfl
    simp only [hf1, hf2, hf3, h01_ν, hε₀_μ, h10_ν, Bool.false_eq_true, ↓reduceIte, hy_μ, hy_ν]
    group

/-- Abstract group helper: if every `(μ < ν)` 2-face on `[x, x + 1]⁴` has holonomy `g₀` and every
    link value in `U` commutes with `g₀`, then `orientedCornerPlaq U x ε μ ν = g₀` at all 16 corners. -/
lemma orientedCornerPlaq_eq_of_const_comm {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) {μ ν : Fin 4} (hab : μ < ν) (g₀ : G)
    (hP : ∀ η : Fin 4 → Bool, η μ = false → η ν = false →
      plaquetteHolonomy4D U (cubeShiftSite x η, ⟨(μ, ν), hab⟩) = g₀)
    (hcomm : ∀ e : Link4D N, (U e)⁻¹ * g₀ * U e = g₀)
    (ε : Fin 4 → Bool) :
    orientedCornerPlaq U x ε μ ν = g₀ := by
  have hne : μ ≠ ν := ne_of_lt hab
  rw [orientedCornerPlaq_eq_conj_plaquetteHolonomy4D U x ε hab]
  rw [hP _ (by simp [hne]) (by simp)]
  cases ε μ <;> cases ε ν <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hcomm _
  · exact hcomm _
  · set y := cubeShiftSite x (Function.update (Function.update ε μ false) ν false)
    calc (U (y, μ) * U (shiftSite4D y μ, ν))⁻¹ * g₀ * (U (y, μ) * U (shiftSite4D y μ, ν))
        = (U (shiftSite4D y μ, ν))⁻¹ * ((U (y, μ))⁻¹ * g₀ * U (y, μ)) * U (shiftSite4D y μ, ν) := by
            group
      _ = g₀ := by rw [hcomm, hcomm]

lemma orientedCornerPlaq_eq_one_of_flat_plane {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (U : Link4D N → G) (x : Site4D N) {μ ν : Fin 4} (hab : μ < ν)
    (hP : ∀ η : Fin 4 → Bool, η μ = false → η ν = false →
      plaquetteHolonomy4D U (cubeShiftSite x η, ⟨(μ, ν), hab⟩) = 1)
    (ε : Fin 4 → Bool) :
    orientedCornerPlaq U x ε μ ν = 1 :=
  orientedCornerPlaq_eq_of_const_comm U x hab 1 hP (fun _ ↦ by group) ε

/-- For every conjugation-invariant class function `s`, `s(orientedCornerPlaq U x ε μ ν)` equals
    `s(plaquetteHolonomy4D U)` on the unique `(μ < ν)` 2-face touching corner `ε`. -/
theorem s_orientedCornerPlaq_eq_plaquetteHolonomy4D {N : Fin 4 → ℕ} {G : Type*} [Group G]
    (s : G → ℝ) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) {μ ν : Fin 4} (hab : μ < ν) :
    s (orientedCornerPlaq U x ε μ ν) =
      s (plaquetteHolonomy4D U
        (cubeShiftSite x (Function.update (Function.update ε μ false) ν false), ⟨(μ, ν), hab⟩)) := by
  rw [orientedCornerPlaq_eq_conj_plaquetteHolonomy4D U x ε hab]
  cases hμ : ε μ <;> cases hν : ε ν <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h := hs_conj (U (cubeShiftSite x (Function.update (Function.update ε μ false) ν false), ν))⁻¹
      (plaquetteHolonomy4D U (cubeShiftSite x (Function.update (Function.update ε μ false) ν false), ⟨(μ, ν), hab⟩))
    rwa [inv_inv] at h
  · have h := hs_conj (U (cubeShiftSite x (Function.update (Function.update ε μ false) ν false), μ))⁻¹
      (plaquetteHolonomy4D U (cubeShiftSite x (Function.update (Function.update ε μ false) ν false), ⟨(μ, ν), hab⟩))
    rwa [inv_inv] at h
  · set y := cubeShiftSite x (Function.update (Function.update ε μ false) ν false)
    have h := hs_conj (U (y, μ) * U (shiftSite4D y μ, ν))⁻¹
      (plaquetteHolonomy4D U (y, ⟨(μ, ν), hab⟩))
    rwa [inv_inv] at h

/-- **Bilinear curvature pairing `Δ_s(A, B) = s(A⁻¹ * B) - s(A * B)`:**
    continuum expansion `2 a⁴ Tr(F_{μν} F_{ρσ}) + O(a⁶)` using solely the real Wilson plaquette
    character `s : G → ℝ`. -/
def curvBilinear {G : Type*} [Group G] (s : G → ℝ) (A B : G) : ℝ :=
  s (A⁻¹ * B) - s (A * B)

@[simp] lemma curvBilinear_one_left {G : Type*} [Group G] (s : G → ℝ) (B : G) :
    curvBilinear s 1 B = 0 := by
  simp [curvBilinear]

lemma curvBilinear_one_right {G : Type*} [Group G] (s : G → ℝ)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (A : G) :
    curvBilinear s A 1 = 0 := by
  simp [curvBilinear, hs_inv]

lemma curvBilinear_inv_left {G : Type*} [Group G] (s : G → ℝ) (A B : G) :
    curvBilinear s A⁻¹ B = -curvBilinear s A B := by
  simp only [curvBilinear, inv_inv]
  ring

lemma curvBilinear_inv_right {G : Type*} [Group G] (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (A B : G) :
    curvBilinear s A B⁻¹ = -curvBilinear s A B := by
  unfold curvBilinear
  have h1 : s (A⁻¹ * B⁻¹) = s (A * B) := by
    have hi : A⁻¹ * B⁻¹ = (B * A)⁻¹ := by group
    rw [hi, hs_inv, ← hs_conj A (B * A)]
    group
  have h2 : s (A * B⁻¹) = s (A⁻¹ * B) := by
    have hi : A * B⁻¹ = (B * A⁻¹)⁻¹ := by group
    rw [hi, hs_inv, ← hs_conj A⁻¹ (B * A⁻¹)]
    group
  rw [h1, h2]
  ring

lemma curvBilinear_comm {G : Type*} [Group G] (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (A B : G) :
    curvBilinear s B A = curvBilinear s A B := by
  unfold curvBilinear
  have h1 : s (B⁻¹ * A) = s (A⁻¹ * B) := by
    have hi : B⁻¹ * A = (A⁻¹ * B)⁻¹ := by group
    rw [hi, hs_inv]
  have h2 : s (B * A) = s (A * B) := by
    rw [← hs_conj A (B * A)]
    group
  rw [h1, h2]

lemma curvBilinear_conj {G : Type*} [Group G] (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (g A B : G) :
    curvBilinear s (g * A * g⁻¹) (g * B * g⁻¹) = curvBilinear s A B := by
  unfold curvBilinear
  have h1 : (g * A * g⁻¹)⁻¹ * (g * B * g⁻¹) = g * (A⁻¹ * B) * g⁻¹ := by group
  have h2 : (g * A * g⁻¹) * (g * B * g⁻¹) = g * (A * B) * g⁻¹ := by group
  rw [h1, h2, hs_conj, hs_conj]

lemma curvBilinear_condInv {G : Type*} [Group G] (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (b₁ b₂ : Bool) (A B : G) :
    curvBilinear s (if b₁ then A⁻¹ else A) (if b₂ then B⁻¹ else B) =
      (if b₁ then (-1 : ℝ) else 1) * (if b₂ then (-1 : ℝ) else 1) * curvBilinear s A B := by
  cases b₁ <;> cases b₂ <;>
    simp [curvBilinear_inv_left, curvBilinear_inv_right s hs_conj hs_inv]

lemma abs_curvBilinear_le {G : Type*} [Group G] (s : G → ℝ)
    (habs : ∀ u : G, |s u| ≤ s 1) (A B : G) :
    |curvBilinear s A B| ≤ 2 * s 1 := by
  unfold curvBilinear
  have h1 := habs (A⁻¹ * B)
  have h2 := habs (A * B)
  linarith [abs_sub (s (A⁻¹ * B)) (s (A * B))]

/-! ## Section 3. Parity-Odd Dual-Plaquette Pseudoscalar Density `plaqDualPseudoscalarField` (`0^{-+}`) -/

section PseudoscalarAndStress

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Single-corner 4D Levi-Civita dual-plaquette combination
    `Δ_s(W_{01}, W_{23}) - Δ_s(W_{02}, W_{13}) + Δ_s(W_{03}, W_{12})`. -/
def cornerDualDensity (s : G → ℝ) {N : Fin 4 → ℕ}
    (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool) : ℝ :=
  curvBilinear s (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3) -
  curvBilinear s (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3) +
  curvBilinear s (orientedCornerPlaq U x ε 0 3) (orientedCornerPlaq U x ε 1 2)

/-- **PARITY-ODD DUAL-PLAQUETTE TOPOLOGICAL PSEUDOSCALAR DENSITY (`plaqDualPseudoscalarField`, `0^{-+}`):**
    Symmetrized over all 16 corners of the unit 4-cube `[x, x + 1]⁴` with 4D Levi-Civita signs
    `(+1, -1, +1)` on complementary plane pairs `(01, 23)`, `(02, 13)`, `(03, 12)` and normalized
    by `96 * s 1` so `|plaqDualPseudoscalarField| ≤ 1`. -/
def plaqDualPseudoscalarField (s : G → ℝ) {N : Fin 4 → ℕ}
    (x : Site4D N) (U : Link4D N → G) : ℝ :=
  (∑ ε : Fin 4 → Bool, cornerDualDensity s U x ε) / (96 * s 1)

@[simp] theorem plaqDualPseudoscalarField_flat (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N) :
    plaqDualPseudoscalarField s x (fun _ : Link4D N ↦ (1 : G)) = 0 := by
  simp [plaqDualPseudoscalarField, cornerDualDensity]

theorem abs_plaqDualPseudoscalarField_le (s : G → ℝ)
    (habs : ∀ u : G, |s u| ≤ s 1) (hs1 : 0 < s 1)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    |plaqDualPseudoscalarField s x U| ≤ 1 := by
  unfold plaqDualPseudoscalarField
  have hpos : 0 < 96 * s 1 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  have hcorner : ∀ ε : Fin 4 → Bool, |cornerDualDensity s U x ε| ≤ 6 * s 1 := fun ε ↦ by
    unfold cornerDualDensity
    have b1 := abs_curvBilinear_le s habs
      (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3)
    have b2 := abs_curvBilinear_le s habs
      (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3)
    have b3 := abs_curvBilinear_le s habs
      (orientedCornerPlaq U x ε 0 3) (orientedCornerPlaq U x ε 1 2)
    have t1 := abs_add_le
      (curvBilinear s (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3) -
        curvBilinear s (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3))
      (curvBilinear s (orientedCornerPlaq U x ε 0 3) (orientedCornerPlaq U x ε 1 2))
    have t2 := abs_sub
      (curvBilinear s (orientedCornerPlaq U x ε 0 1) (orientedCornerPlaq U x ε 2 3))
      (curvBilinear s (orientedCornerPlaq U x ε 0 2) (orientedCornerPlaq U x ε 1 3))
    linarith
  calc
    |∑ ε : Fin 4 → Bool, cornerDualDensity s U x ε|
      ≤ ∑ ε : Fin 4 → Bool, |cornerDualDensity s U x ε| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ε : Fin 4 → Bool, 6 * s 1 := Finset.sum_le_sum fun ε _ ↦ hcorner ε
    _ = 96 * s 1 := by
        have hcard : Fintype.card (Fin 4 → Bool) = 16 := by decide
        rw [Finset.sum_const, Finset.card_univ, hcard]
        ring

theorem continuous_plaqDualPseudoscalarField {s : G → ℝ} (hs : Continuous s)
    {N : Fin 4 → ℕ} (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ plaqDualPseudoscalarField s x U) := by
  have hcb : ∀ (ε : Fin 4 → Bool) (a b c d : Fin 4),
      Continuous (fun U : Link4D N → G ↦
        curvBilinear s (orientedCornerPlaq U x ε a b) (orientedCornerPlaq U x ε c d)) :=
    fun ε a b c d ↦
      (hs.comp (((continuous_orientedCornerPlaq x ε a b).inv).mul
        (continuous_orientedCornerPlaq x ε c d))).sub
      (hs.comp ((continuous_orientedCornerPlaq x ε a b).mul
        (continuous_orientedCornerPlaq x ε c d)))
  unfold plaqDualPseudoscalarField cornerDualDensity
  exact (continuous_finsetSum _ fun ε _ ↦
    ((hcb ε 0 1 2 3).sub (hcb ε 0 2 1 3)).add (hcb ε 0 3 1 2)).div_const _

theorem plaqDualPseudoscalarField_shift (s : G → ℝ) {N : Fin 4 → ℕ}
    (x v : Site4D N) (U : Link4D N → G) :
    plaqDualPseudoscalarField s (x + v) (shiftConfig v U) = plaqDualPseudoscalarField s x U := by
  unfold plaqDualPseudoscalarField cornerDualDensity
  simp only [orientedCornerPlaq_shiftConfig]

theorem plaqDualPseudoscalarField_gaugeTransform (s : G → ℝ)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    {N : Fin 4 → ℕ} (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqDualPseudoscalarField s x (gaugeTransform4D g U) = plaqDualPseudoscalarField s x U := by
  unfold plaqDualPseudoscalarField cornerDualDensity
  simp only [orientedCornerPlaq_gaugeTransform, curvBilinear_conj s hs_conj]

/-- Exact local gauge invariance of `plaqDualPseudoscalarField` for any `CompactNonAbelianGaugeCarrier`
    in the `GroundedYangMills4D` link-gauge form. -/
theorem plaqDualPseudoscalarField_gauge_inv {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {N : Fin 4 → ℕ} (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqDualPseudoscalarField C.wilsonPlaq x
        (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      plaqDualPseudoscalarField C.wilsonPlaq x U := by
  have hfun : (fun e : Link4D N ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      gaugeTransform4D g U := by
    funext e
    simp only [gaugeTransform4D, shiftSite4D_eq_add_single]
  rw [hfun]
  exact plaqDualPseudoscalarField_gaugeTransform C.wilsonPlaq C.wilsonPlaq_conj x g U

theorem plaqDualPseudoscalarField_local (s : G → ℝ) {N : Fin 4 → ℕ} (x : Site4D N)
    (U V : Link4D N → G) (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    plaqDualPseudoscalarField s x U = plaqDualPseudoscalarField s x V := by
  unfold plaqDualPseudoscalarField cornerDualDensity
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  simp only [orientedCornerPlaq_local x U V h]

/-- **`plaqDualPseudoscalarField` satisfies `LatticeFieldBlock` with locality radius `r_loc = 1`.** -/
theorem latticeFieldBlock_plaqDualPseudoscalar
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ) (ha : Tendsto a_lat atTop (𝓝 0)) :
    LatticeFieldBlock (G := G) N_lat a_lat
      (fun m x U ↦ plaqDualPseudoscalarField L.carrier.wilsonPlaq x U) (fun _ ↦ 1) := by
  refine ⟨fun m x g U ↦ plaqDualPseudoscalarField_gauge_inv L.carrier x g U,
    fun m x v U ↦ plaqDualPseudoscalarField_shift _ x v U, ?_,
    fun m x U V h ↦ plaqDualPseudoscalarField_local _ x U V h,
    fun m x ↦ continuous_plaqDualPseudoscalarField L.carrier.continuous_wilsonPlaq x⟩
  simpa using ha

private lemma cornerDualDensity_perm_axes (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (U : Link4D N → G) (x : Site4D N) (ε : Fin 4 → Bool)
    (σ : Equiv.Perm (Fin 4)) :
    (curvBilinear s (orientedCornerPlaq U x ε (σ 0) (σ 1)) (orientedCornerPlaq U x ε (σ 2) (σ 3)) -
      curvBilinear s (orientedCornerPlaq U x ε (σ 0) (σ 2)) (orientedCornerPlaq U x ε (σ 1) (σ 3)) +
      curvBilinear s (orientedCornerPlaq U x ε (σ 0) (σ 3)) (orientedCornerPlaq U x ε (σ 1) (σ 2))) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * cornerDualDensity s U x ε := by
  let D : Equiv.Perm (Fin 4) → ℝ := fun τ ↦
    curvBilinear s (orientedCornerPlaq U x ε (τ 0) (τ 1)) (orientedCornerPlaq U x ε (τ 2) (τ 3)) -
    curvBilinear s (orientedCornerPlaq U x ε (τ 0) (τ 2)) (orientedCornerPlaq U x ε (τ 1) (τ 3)) +
    curvBilinear s (orientedCornerPlaq U x ε (τ 0) (τ 3)) (orientedCornerPlaq U x ε (τ 1) (τ 2))
  have hswap : ∀ (i j : Fin 4) (τ : Equiv.Perm (Fin 4)),
      D (τ * Equiv.swap i j) =
        ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : ℝ) * D τ := by
    intro i j τ
    by_cases hij : i = j
    · subst hij
      have h1 : Equiv.swap i i = (1 : Equiv.Perm (Fin 4)) := Equiv.swap_self i
      rw [h1, mul_one, Equiv.Perm.sign_one]
      simp
    · rw [Equiv.Perm.sign_swap hij]
      have hneg1 : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by norm_num
      rw [hneg1]
      let B (a b c d : Fin 4) : ℝ :=
        curvBilinear s (orientedCornerPlaq U x ε (τ a) (τ b))
          (orientedCornerPlaq U x ε (τ c) (τ d))
      have hB_def : ∀ a b c d : Fin 4,
          curvBilinear s (orientedCornerPlaq U x ε (τ a) (τ b))
            (orientedCornerPlaq U x ε (τ c) (τ d)) = B a b c d := fun _ _ _ _ ↦ rfl
      have hsl : ∀ a b c d : Fin 4, B b a c d = -B a b c d := fun a b c d ↦ by
        dsimp only [B]
        rw [orientedCornerPlaq_swap U x ε (τ a) (τ b), curvBilinear_inv_left]
      have hsr : ∀ a b c d : Fin 4, B a b d c = -B a b c d := fun a b c d ↦ by
        dsimp only [B]
        rw [orientedCornerPlaq_swap U x ε (τ c) (τ d), curvBilinear_inv_right s hs_conj hs_inv]
      have hcm : ∀ a b c d : Fin 4, B c d a b = B a b c d := fun a b c d ↦
        curvBilinear_comm s hs_conj hs_inv _ _
      have hsr01 : ∀ a b, B a b 1 0 = -B a b 0 1 := fun a b ↦ hsr a b 0 1
      have hsr02 : ∀ a b, B a b 2 0 = -B a b 0 2 := fun a b ↦ hsr a b 0 2
      have hsr03 : ∀ a b, B a b 3 0 = -B a b 0 3 := fun a b ↦ hsr a b 0 3
      have hsr12 : ∀ a b, B a b 2 1 = -B a b 1 2 := fun a b ↦ hsr a b 1 2
      have hsr13 : ∀ a b, B a b 3 1 = -B a b 1 3 := fun a b ↦ hsr a b 1 3
      have hsr23 : ∀ a b, B a b 3 2 = -B a b 2 3 := fun a b ↦ hsr a b 2 3
      have hcm1 : ∀ b d, B 1 d 0 b = B 0 b 1 d := fun b d ↦ hcm 0 b 1 d
      have hcm2 : ∀ b d, B 2 d 0 b = B 0 b 2 d := fun b d ↦ hcm 0 b 2 d
      have hcm3 : ∀ b d, B 3 d 0 b = B 0 b 3 d := fun b d ↦ hcm 0 b 3 d
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
        first | exact (hij rfl).elim |
          (dsimp only [D, Equiv.Perm.mul_apply]
           simp only [Equiv.swap_apply_def, ↓reduceIte,
             show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
             show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 0 by decide,
             show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
             show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
             show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
             show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, hB_def]
           simp only [hsl 0 1, hsl 0 2, hsl 0 3, hsl 1 2, hsl 1 3, hsl 2 3,
             hsr01, hsr02, hsr03, hsr12, hsr13, hsr23, hcm1, hcm2, hcm3]
           ring)
  obtain ⟨a, b, c, hσ⟩ := perm_fin4_eq_three_swaps σ
  change D σ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * D 1
  have hrew : σ = ((1 * Equiv.swap 0 a) * Equiv.swap 1 b) * Equiv.swap 2 c := by
    rw [one_mul, mul_assoc, hσ]
  rw [hrew, hswap, hswap, hswap]
  simp only [map_mul, map_one, Units.val_mul, Units.val_one, Int.cast_mul, Int.cast_one]
  ring

/-- **FULL 384-ELEMENT HYPEROCTAHEDRAL PSEUDOSCALAR LAW (`plaqDualPseudoscalarField_actConf`):**
    Under EVERY `g : SignedPerm4` between compatible lattices `N, N'`, `plaqDualPseudoscalarField`
    transforms by the orthogonal determinant `signedPermDet g ∈ {+1, -1}`. -/
theorem plaqDualPseudoscalarField_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D N) (U : Link4D N → G) :
    plaqDualPseudoscalarField s (actCell g h x) (actConf g h U) =
      signedPermDet g * plaqDualPseudoscalarField s x U := by
  unfold plaqDualPseudoscalarField
  rw [← mul_div_assoc]
  congr 1
  rw [← Equiv.sum_comp (actCornerEquiv g)
    (fun η : Fin 4 → Bool ↦ cornerDualDensity s (actConf g h U) (actCell g h x) η),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  change cornerDualDensity s (actConf g h U) (actCell g h x) (actCorner g ε) = _
  have hsign_prod :
      (if (g.neg 0).xor (g.neg 1) then (-1 : ℝ) else 1) *
        (if (g.neg 2).xor (g.neg 3) then (-1 : ℝ) else 1) =
        ∏ μ : Fin 4, axisSign g μ ∧
      (if (g.neg 0).xor (g.neg 2) then (-1 : ℝ) else 1) *
        (if (g.neg 1).xor (g.neg 3) then (-1 : ℝ) else 1) =
        ∏ μ : Fin 4, axisSign g μ ∧
      (if (g.neg 0).xor (g.neg 3) then (-1 : ℝ) else 1) *
        (if (g.neg 1).xor (g.neg 2) then (-1 : ℝ) else 1) =
        ∏ μ : Fin 4, axisSign g μ := by
    simp only [Fin.prod_univ_four, axisSign]
    cases g.neg 0 <;> cases g.neg 1 <;> cases g.neg 2 <;> cases g.neg 3 <;> simp
  unfold cornerDualDensity
  simp only [orientedCornerPlaq_actConf, curvBilinear_condInv s hs_conj hs_inv]
  rw [hsign_prod.1, hsign_prod.2.1, hsign_prod.2.2]
  have hpull :
      (∏ μ : Fin 4, axisSign g μ) *
        curvBilinear s (orientedCornerPlaq U x ε (g.perm 0) (g.perm 1))
          (orientedCornerPlaq U x ε (g.perm 2) (g.perm 3)) -
      (∏ μ : Fin 4, axisSign g μ) *
        curvBilinear s (orientedCornerPlaq U x ε (g.perm 0) (g.perm 2))
          (orientedCornerPlaq U x ε (g.perm 1) (g.perm 3)) +
      (∏ μ : Fin 4, axisSign g μ) *
        curvBilinear s (orientedCornerPlaq U x ε (g.perm 0) (g.perm 3))
          (orientedCornerPlaq U x ε (g.perm 1) (g.perm 2)) =
      (∏ μ : Fin 4, axisSign g μ) *
        (curvBilinear s (orientedCornerPlaq U x ε (g.perm 0) (g.perm 1))
          (orientedCornerPlaq U x ε (g.perm 2) (g.perm 3)) -
        curvBilinear s (orientedCornerPlaq U x ε (g.perm 0) (g.perm 2))
          (orientedCornerPlaq U x ε (g.perm 1) (g.perm 3)) +
        curvBilinear s (orientedCornerPlaq U x ε (g.perm 0) (g.perm 3))
          (orientedCornerPlaq U x ε (g.perm 1) (g.perm 2))) := by ring
  rw [hpull, cornerDualDensity_perm_axes s hs_conj hs_inv U x ε g.perm]
  unfold signedPermDet cornerDualDensity
  ring

/-- Isotropic-torus (`cube4 L`) 384-element `SignedPerm4` pseudoscalar transformation law. -/
theorem plaqDualPseudoscalarField_actConfIso {L : ℕ} (g : SignedPerm4) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqDualPseudoscalarField s (actCellIso g x) (actConfIso G g U) =
      signedPermDet g * plaqDualPseudoscalarField s x U :=
  plaqDualPseudoscalarField_actConf g (cube4Compat L g) s hs_conj hs_inv x U

/-- **EXACT PARITY ODDNESS (`plaqDualPseudoscalarField_reflAxis_neg`):**
    Under ANY single coordinate reflection `SignedPerm4.reflAxis μ` (`μ : Fin 4`),
    `plaqDualPseudoscalarField` flips sign (`= -plaqDualPseudoscalarField`). -/
theorem plaqDualPseudoscalarField_reflAxis_neg {L : ℕ} (μ : Fin 4) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqDualPseudoscalarField s (cellReflAxis μ x) (actConfIso G (reflAxis μ) U) =
      -plaqDualPseudoscalarField s x U := by
  rw [← actCellIso_reflAxis μ x, plaqDualPseudoscalarField_actConfIso (reflAxis μ) s hs_conj hs_inv]
  simp

/-- Axis-permutation sign equivariance of `plaqDualPseudoscalarField` (`ofPerm σ`). -/
theorem plaqDualPseudoscalarField_ofPerm {L : ℕ} (σ : Equiv.Perm (Fin 4)) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqDualPseudoscalarField s (actSite (ofPerm σ) (cube4Compat L (ofPerm σ)) x)
        (actConfIso G (ofPerm σ) U) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * plaqDualPseudoscalarField s x U := by
  rw [← actCellIso_ofPerm σ x, plaqDualPseudoscalarField_actConfIso (ofPerm σ) s hs_conj hs_inv,
    signedPermDet_ofPerm]

/-- Normalised hypercube plane plaquette average in plane `(μ, ν)` (`0` when `μ = ν`; average of
    `s(orientedCornerPlaq U x ε μ ν) / s(1)` across all 16 corners of `[x, x + 1]⁴` when `μ ≠ ν`). -/
def cubePlanePlaqAvg (s : G → ℝ) {N : Fin 4 → ℕ}
    (x : Site4D N) (U : Link4D N → G) (μ ν : Fin 4) : ℝ :=
  if μ = ν then 0
  else (∑ ε : Fin 4 → Bool, s (orientedCornerPlaq U x ε μ ν)) / (16 * s 1)

@[simp] lemma cubePlanePlaqAvg_diag (s : G → ℝ) {N : Fin 4 → ℕ}
    (x : Site4D N) (U : Link4D N → G) (μ : Fin 4) :
    cubePlanePlaqAvg s x U μ μ = 0 := by
  simp [cubePlanePlaqAvg]

lemma cubePlanePlaqAvg_symm (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) (μ ν : Fin 4) :
    cubePlanePlaqAvg s x U μ ν = cubePlanePlaqAvg s x U ν μ := by
  by_cases h : μ = ν
  · subst h; rfl
  · have h' : ν ≠ μ := Ne.symm h
    unfold cubePlanePlaqAvg
    simp only [h, h', ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [orientedCornerPlaq_swap, hs_inv]

/-- For `μ < ν`, `cubePlanePlaqAvg` equals the average of `s(plaquetteHolonomy4D) / s(1)` over the
    4 boundary 2-faces of `[x, x + 1]⁴` in plane `(μ, ν)`. -/
lemma cubePlanePlaqAvg_eq_four_faces (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) {μ ν : Fin 4} (hab : μ < ν) :
    cubePlanePlaqAvg s x U μ ν =
      (∑ f : { η : Fin 4 → Bool // η μ = false ∧ η ν = false },
        s (plaquetteHolonomy4D U (cubeShiftSite x f.1, ⟨(μ, ν), hab⟩))) / (4 * s 1) := by
  have hne : μ ≠ ν := ne_of_lt hab
  unfold cubePlanePlaqAvg
  simp only [hne, ↓reduceIte]
  let eqv : (Fin 4 → Bool) ≃
      { η : Fin 4 → Bool // η μ = false ∧ η ν = false } × (Bool × Bool) := {
    toFun := fun ε ↦
      (⟨Function.update (Function.update ε μ false) ν false,
        ⟨by simp [hne], by simp⟩⟩, (ε μ, ε ν))
    invFun := fun p ↦ Function.update (Function.update p.1.1 μ p.2.1) ν p.2.2
    left_inv := fun ε ↦ by
      funext κ
      by_cases h1 : κ = ν
      · subst h1; simp
      · by_cases h2 : κ = μ
        · subst h2; simp [h1]
        · simp [h1, h2]
    right_inv := fun ⟨⟨η, hμ, hν⟩, b₁, b₂⟩ ↦ by
      refine Prod.ext (Subtype.ext ?_) ?_
      · funext κ
        by_cases h1 : κ = ν
        · subst h1; simp [hν]
        · by_cases h2 : κ = μ
          · subst h2; simp [h1, hμ]
          · simp [h1, h2]
      · simp [hne]
  }
  have hsum : (∑ ε : Fin 4 → Bool, s (orientedCornerPlaq U x ε μ ν)) =
      4 * ∑ f : { η : Fin 4 → Bool // η μ = false ∧ η ν = false },
        s (plaquetteHolonomy4D U (cubeShiftSite x f.1, ⟨(μ, ν), hab⟩)) := by
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
    have hcard : Fintype.card (Bool × Bool) = 4 := by decide
    have dinner : ∀ f : { η : Fin 4 → Bool // η μ = false ∧ η ν = false },
        (∑ b : Bool × Bool, s (orientedCornerPlaq U x (eqv.symm (f, b)) μ ν)) =
          4 * s (plaquetteHolonomy4D U (cubeShiftSite x f.1, ⟨(μ, ν), hab⟩)) := by
      intro f
      have hconst : ∀ b : Bool × Bool,
          s (orientedCornerPlaq U x (eqv.symm (f, b)) μ ν) =
            s (plaquetteHolonomy4D U (cubeShiftSite x f.1, ⟨(μ, ν), hab⟩)) := by
        intro b
        rw [s_orientedCornerPlaq_eq_plaquetteHolonomy4D s hs_conj U x (eqv.symm (f, b)) hab]
        have hf_eq : Function.update (Function.update (eqv.symm (f, b)) μ false) ν false = f.1 :=
          congrArg (fun q ↦ q.1.1) (eqv.apply_symm_apply (f, b))
        rw [hf_eq]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
    simp_rw [dinner, ← Finset.mul_sum]
  rw [hsum]
  ring

/-- **EXACT BRIDGE TO `plaqCubeCellField` (`sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField`):**
    The total ordered-plane sum of `cubePlanePlaqAvg` equals `12 * plaqCubeCellField s x U`,
    tying `plaqStressTensorField` directly to the `0^{++}` hypercube cell observable. -/
theorem sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    (∑ μ : Fin 4, ∑ ν : Fin 4, cubePlanePlaqAvg s x U μ ν) = 12 * plaqCubeCellField s x U := by
  let faceTerm (pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }) : ℝ :=
    ∑ f : { η : Fin 4 → Bool // η pq.1.1 = false ∧ η pq.1.2 = false },
      s (plaquetteHolonomy4D U (cubeShiftSite x f.1, pq))
  have hcube_sum : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, faceTerm pq) =
      ∑ cf : CubeFace4D, s (plaquetteHolonomy4D U (cubeShiftSite x cf.1.1, cf.1.2)) := by
    let ceqv : (Σ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        { η : Fin 4 → Bool // η pq.1.1 = false ∧ η pq.1.2 = false }) ≃ CubeFace4D := {
      toFun := fun ⟨pq, η⟩ ↦ ⟨(η.1, pq), η.2⟩
      invFun := fun ⟨⟨η, pq⟩, h⟩ ↦ ⟨pq, ⟨η, h⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
    }
    rw [← ceqv.sum_comp]
    exact (Fintype.sum_sigma (f := fun p : (Σ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
        { η : Fin 4 → Bool // η pq.1.1 = false ∧ η pq.1.2 = false }) ↦
      s (plaquetteHolonomy4D U (cubeShiftSite x p.2.1, p.1)))).symm
  have hlt_eq : ∀ (a b : Fin 4) (hab : a < b),
      cubePlanePlaqAvg s x U a b = faceTerm ⟨(a, b), hab⟩ / (4 * s 1) :=
    fun a b hab ↦ cubePlanePlaqAvg_eq_four_faces s hs_conj x U hab
  have hsym := cubePlanePlaqAvg_symm s hs_inv x U
  have h12 : (∑ μ : Fin 4, ∑ ν : Fin 4, cubePlanePlaqAvg s x U μ ν) =
      2 * (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, faceTerm pq) / (4 * s 1) := by
    have h6 : (∑ pq : { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, faceTerm pq) =
        faceTerm ⟨(0, 1), by decide⟩ + faceTerm ⟨(0, 2), by decide⟩ +
        faceTerm ⟨(0, 3), by decide⟩ + faceTerm ⟨(1, 2), by decide⟩ +
        faceTerm ⟨(1, 3), by decide⟩ + faceTerm ⟨(2, 3), by decide⟩ := by
      let peqv : Fin 6 ≃ { pq : Fin 4 × Fin 4 // pq.1 < pq.2 } := {
        toFun := ![⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
          ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩]
        invFun := fun pq ↦
          if pq.1.1 = 0 then
            if pq.1.2 = 1 then 0 else if pq.1.2 = 2 then 1 else 2
          else if pq.1.1 = 1 then
            if pq.1.2 = 2 then 3 else 4
          else 5
        left_inv := fun k ↦ by fin_cases k <;> decide
        right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
          revert hab
          fin_cases a <;> fin_cases b <;> decide
      }
      rw [← peqv.sum_comp]
      simp only [Fin.sum_univ_six]
      rfl
    simp only [Fin.sum_univ_four]
    simp only [cubePlanePlaqAvg_diag,
      hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2,
      hlt_eq 0 1 (by decide), hlt_eq 0 2 (by decide), hlt_eq 0 3 (by decide),
      hlt_eq 1 2 (by decide), hlt_eq 1 3 (by decide), hlt_eq 2 3 (by decide), h6]
    ring
  rw [h12, hcube_sum]
  unfold plaqCubeCellField
  ring

lemma cubePlanePlaqAvg_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (s : G → ℝ) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D N) (U : Link4D N → G) (μ ν : Fin 4) :
    cubePlanePlaqAvg s (actCell g h x) (actConf g h U) μ ν =
      cubePlanePlaqAvg s x U (g.perm μ) (g.perm ν) := by
  by_cases hμν : μ = ν
  · subst hμν
    simp [cubePlanePlaqAvg]
  · have hp : g.perm μ ≠ g.perm ν := fun e ↦ hμν (g.perm.injective e)
    unfold cubePlanePlaqAvg
    simp only [hμν, hp, ↓reduceIte]
    congr 1
    rw [← Equiv.sum_comp (actCornerEquiv g)
      (fun η : Fin 4 → Bool ↦ s (orientedCornerPlaq (actConf g h U) (actCell g h x) η μ ν))]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    change s (orientedCornerPlaq (actConf g h U) (actCell g h x) (actCorner g ε) μ ν) = _
    rw [orientedCornerPlaq_actConf]
    split_ifs
    · exact hs_inv _
    · rfl

private lemma plaqCubeCellField_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D N) (U : Link4D N → G) :
    plaqCubeCellField s (actCell g h x) (actConf g h U) = plaqCubeCellField s x U := by
  have h1 := sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField s hs_conj hs_inv
    (actCell g h x) (actConf g h U)
  have h2 := sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField s hs_conj hs_inv x U
  have hsum : (∑ μ : Fin 4, ∑ ν : Fin 4,
      cubePlanePlaqAvg s (actCell g h x) (actConf g h U) μ ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, cubePlanePlaqAvg s x U μ ν := by
    simp only [cubePlanePlaqAvg_actConf g h s hs_inv]
    rw [Equiv.sum_comp g.perm (fun μ ↦ ∑ ν : Fin 4, cubePlanePlaqAvg s x U μ (g.perm ν))]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    exact Equiv.sum_comp g.perm (fun ν ↦ cubePlanePlaqAvg s x U μ ν)
  linarith

/-- **FULL 384-ELEMENT HYPEROCTAHEDRAL INVARIANCE OF `plaqCubeCellField` (`plaqCubeCellField_actConfIso`):**
    The `0^{++}` scalar `plaqCubeCellField` is invariant under ALL 384 signed permutations
    `(actCellIso g, actConfIso G g)` on `cube4 L`. -/
theorem plaqCubeCellField_actConfIso {L : ℕ} (g : SignedPerm4) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqCubeCellField s (actCellIso g x) (actConfIso G g U) = plaqCubeCellField s x U :=
  plaqCubeCellField_actConf g (cube4Compat L g) s hs_conj hs_inv x U

/-- **EXACT PARITY EVENNESS OF `plaqCubeCellField` (`plaqCubeCellField_reflAxis_even`):**
    Under ANY single coordinate reflection `SignedPerm4.reflAxis μ` (`μ : Fin 4`),
    `plaqCubeCellField` is parity-even (`= +plaqCubeCellField`), contrasting with
    `plaqDualPseudoscalarField_reflAxis_neg`. -/
theorem plaqCubeCellField_reflAxis_even {L : ℕ} (μ : Fin 4) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqCubeCellField s (cellReflAxis μ x) (actConfIso G (reflAxis μ) U) =
      plaqCubeCellField s x U := by
  rw [← actCellIso_reflAxis μ x]
  exact plaqCubeCellField_actConfIso (reflAxis μ) s hs_conj hs_inv x U

/-- **VACUUM VANISHING OF THE `0^{-+}` PSEUDOSCALAR (`ymExpect4D_pseudoscalar_eq_zero`):**
    At every coupling `β : ℝ`, box side `L` (`[NeZero L]`), and site `x`,
    `⟨plaqDualPseudoscalarField x⟩_{β, L} = 0`. -/
theorem ymExpect4D_pseudoscalar_eq_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) (L : ℕ) [NeZero L] (x : Site4D (cube4 L)) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqDualPseudoscalarField C.wilsonPlaq x U) = 0 := by
  set E := ymExpect4D G C.wilsonPlaq β (cube4 L)
    (fun U ↦ plaqDualPseudoscalarField C.wilsonPlaq x U)
  have hrefl : E = ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqDualPseudoscalarField C.wilsonPlaq x (actConfIso G (reflAxis 0) U)) :=
    (ymExpect4D_actConfIso G (reflAxis 0) C.wilsonPlaq_conj C.wilsonPlaq_inv β _).symm
  have hpt : (fun U : Link4D (cube4 L) → G ↦
      plaqDualPseudoscalarField C.wilsonPlaq x (actConfIso G (reflAxis 0) U)) =
      fun U ↦ -plaqDualPseudoscalarField C.wilsonPlaq (cellReflAxis 0 x) U := by
    funext U
    have h := plaqDualPseudoscalarField_reflAxis_neg (L := L) 0 C.wilsonPlaq
      C.wilsonPlaq_conj C.wilsonPlaq_inv (cellReflAxis 0 x) U
    rw [cellReflAxis_involutive] at h
    linarith
  rw [hpt, ymExpect4D_neg] at hrefl
  have hsh := ymExpect4D_site_const (G := G) (N := cube4 L) C.wilsonPlaq β
    (plaqDualPseudoscalarField C.wilsonPlaq) (plaqDualPseudoscalarField_shift C.wilsonPlaq)
  have hsame : ymExpect4D G C.wilsonPlaq β (cube4 L)
      (plaqDualPseudoscalarField C.wilsonPlaq (cellReflAxis 0 x)) = E :=
    (hsh (cellReflAxis 0 x)).trans (hsh x).symm
  linarith

/-- **MASTER `SignedPerm4` SELECTION RULE FOR `⟨0^{++}(x) 0^{-+}(y)⟩`
    (`ymExpect4D_scalar_mul_pseudoscalar_actConfIso`):**
    For EVERY `g : SignedPerm4`, coupling `β : ℝ`, side `L` (`[NeZero L]`), and sites `x, y`,
    `⟨Φ_{0++}(x) Φ_{0-+}(y)⟩ = signedPermDet g * ⟨Φ_{0++}(0) Φ_{0-+}(actSite g (y - x))⟩`. -/
theorem ymExpect4D_scalar_mul_pseudoscalar_actConfIso {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (g : SignedPerm4) (x y : Site4D (cube4 L)) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        plaqDualPseudoscalarField C.wilsonPlaq y U) =
      signedPermDet g * ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ plaqCubeCellField C.wilsonPlaq 0 U *
          plaqDualPseudoscalarField C.wilsonPlaq (actSite g (cube4Compat L g) (y - x)) U) := by
  have hsh1 : ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U * plaqDualPseudoscalarField C.wilsonPlaq y U) =
      ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ plaqCubeCellField C.wilsonPlaq 0 U *
          plaqDualPseudoscalarField C.wilsonPlaq (y - x) U) := by
    rw [← ymExpect4D_shiftConfig (G := G) (N := cube4 L) C.wilsonPlaq β (-x)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq 0 U *
        plaqDualPseudoscalarField C.wilsonPlaq (y - x) U)]
    congr 1
    funext U
    have hx : (0 : Site4D (cube4 L)) = x + (-x) := by abel
    have hy : y - x = y + (-x) := sub_eq_add_neg y x
    rw [hx, hy, plaqCubeCellField_shift, plaqDualPseudoscalarField_shift]
  rw [hsh1]
  have hact : ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq (0 : Site4D (cube4 L)) U *
        plaqDualPseudoscalarField C.wilsonPlaq (y - x) U) =
      ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ plaqCubeCellField C.wilsonPlaq (0 : Site4D (cube4 L))
            (actConf g⁻¹ (cube4Compat L g⁻¹) U) *
          plaqDualPseudoscalarField C.wilsonPlaq (y - x)
            (actConf g⁻¹ (cube4Compat L g⁻¹) U)) :=
    ymExpect4D_actConf G g⁻¹ (cube4Compat L g⁻¹) C.wilsonPlaq_conj C.wilsonPlaq_inv β _
  rw [hact]
  have hpt : (fun U : Link4D (cube4 L) → G ↦
      plaqCubeCellField C.wilsonPlaq (0 : Site4D (cube4 L))
          (actConf g⁻¹ (cube4Compat L g⁻¹) U) *
        plaqDualPseudoscalarField C.wilsonPlaq (y - x)
          (actConf g⁻¹ (cube4Compat L g⁻¹) U)) =
      fun U ↦ signedPermDet g *
        (plaqCubeCellField C.wilsonPlaq (actCellIso g 0) U *
          plaqDualPseudoscalarField C.wilsonPlaq (actCellIso g (y - x)) U) := by
    funext U
    have hc1 := plaqCubeCellField_actConf g⁻¹ (cube4Compat L g⁻¹) C.wilsonPlaq C.wilsonPlaq_conj
      C.wilsonPlaq_inv (actCellIso g 0) U
    have hc2 := plaqDualPseudoscalarField_actConf g⁻¹ (cube4Compat L g⁻¹) C.wilsonPlaq
      C.wilsonPlaq_conj C.wilsonPlaq_inv (actCellIso g (y - x)) U
    have hi1 : actCell g⁻¹ (cube4Compat L g⁻¹) (actCellIso g 0) = 0 :=
      actCellIso_inv_left g 0
    have hi2 : actCell g⁻¹ (cube4Compat L g⁻¹) (actCellIso g (y - x)) = y - x :=
      actCellIso_inv_left g (y - x)
    rw [hi1] at hc1
    rw [hi2] at hc2
    rw [hc1, hc2, signedPermDet_inv]
    ring
  rw [hpt, ymExpect4D_const_mul]
  congr 1
  rw [← ymExpect4D_shiftConfig (G := G) (N := cube4 L) C.wilsonPlaq β (-actCellIso g 0)
    (fun U ↦ plaqCubeCellField C.wilsonPlaq 0 U *
      plaqDualPseudoscalarField C.wilsonPlaq (actSite g (cube4Compat L g) (y - x)) U)]
  congr 1
  funext U
  have hzv : actSite g (cube4Compat L g) (y - x) =
      actCellIso g (y - x) + (-actCellIso g 0) := by
    calc actSite g (cube4Compat L g) (y - x)
        = actSite g (cube4Compat L g) ((y - x) - 0) := by rw [sub_zero]
      _ = actCellIso g (y - x) - actCellIso g 0 := (actCellIso_sub_eq_actSite g 0 (y - x)).symm
      _ = actCellIso g (y - x) + (-actCellIso g 0) := sub_eq_add_neg _ _
  have hs1 : plaqCubeCellField C.wilsonPlaq (0 : Site4D (cube4 L))
      (shiftConfig (-actCellIso g 0) U) =
      plaqCubeCellField C.wilsonPlaq (actCellIso g 0) U := by
    have h := plaqCubeCellField_shift C.wilsonPlaq (actCellIso g 0) (-actCellIso g 0) U
    rwa [add_neg_cancel] at h
  have hs2 : plaqDualPseudoscalarField C.wilsonPlaq
      (actSite g (cube4Compat L g) (y - x)) (shiftConfig (-actCellIso g 0) U) =
      plaqDualPseudoscalarField C.wilsonPlaq (actCellIso g (y - x)) U := by
    rw [hzv, plaqDualPseudoscalarField_shift]
  rw [hs1, hs2]

/-- **EXACT `0^{++} ⊥ 0^{-+}` ORTHOGONALITY FROM ANY IMPROPER STABILIZER
    (`ymExpect4D_scalar_mul_pseudoscalar_of_improper_stab`):**
    Whenever `y - x` is fixed by ANY improper signed permutation `g : SignedPerm4`
    (`signedPermDet g = -1`), `⟨plaqCubeCellField x * plaqDualPseudoscalarField y⟩_{β, L} = 0`. -/
theorem ymExpect4D_scalar_mul_pseudoscalar_of_improper_stab {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    {x y : Site4D (cube4 L)} {g : SignedPerm4}
    (hdet : signedPermDet g = -1) (hstab : actSite g (cube4Compat L g) (y - x) = y - x) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        plaqDualPseudoscalarField C.wilsonPlaq y U) = 0 := by
  have h1 := ymExpect4D_scalar_mul_pseudoscalar_actConfIso C β L 1 x y
  simp only [signedPermDet_one, one_mul, actSite_one] at h1
  have hg := ymExpect4D_scalar_mul_pseudoscalar_actConfIso C β L g x y
  rw [hdet, hstab] at hg
  linarith

/-- **EXACT `0^{++} ⊥ 0^{-+}` HAAR PATH-INTEGRAL ORTHOGONALITY ON REFLECTION HYPERPLANES
    (`ymExpect4D_scalar_mul_pseudoscalar_eq_zero`):**
    For EVERY `β : ℝ`, `L : ℕ` (`[NeZero L]`), and sites `x, y` sharing any reflection-fixed
    coordinate (`∃ μ : Fin 4, 2 * (y μ - x μ) = 0`, which includes `x = y`, all axis separations,
    all Euclidean time separations `y = Function.update x 0 t`, all 2D planes, and all 3D
    coordinate hyperplanes `x μ = y μ`),
    `ymExpect4D G C.wilsonPlaq β (cube4 L) (plaqCubeCellField x * plaqDualPseudoscalarField y) = 0`. -/
theorem ymExpect4D_scalar_mul_pseudoscalar_eq_zero {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (x y : Site4D (cube4 L)) (hsep : ∃ μ : Fin 4, 2 * (y μ - x μ) = 0) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        plaqDualPseudoscalarField C.wilsonPlaq y U) = 0 := by
  rcases hsep with ⟨μ, hμ⟩
  refine ymExpect4D_scalar_mul_pseudoscalar_of_improper_stab C β L
    (signedPermDet_reflAxis μ) ?_
  rw [actSite_reflAxis μ (cube4Compat L (reflAxis μ))]
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [reflSiteAxis, Function.update_self, Pi.sub_apply]
    calc -(y ν - x ν) = -(y ν - x ν) + 2 * (y ν - x ν) := by rw [hμ, add_zero]
      _ = y ν - x ν := by ring
  · simp [reflSiteAxis, hν]

/-- Coordinate-coincidence specialization (`∃ μ, x μ = y μ`, covering Euclidean time correlators). -/
theorem ymExpect4D_scalar_mul_pseudoscalar_of_coord_eq {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (x y : Site4D (cube4 L)) (hcoord : ∃ μ : Fin 4, x μ = y μ) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        plaqDualPseudoscalarField C.wilsonPlaq y U) = 0 := by
  rcases hcoord with ⟨μ, hμ⟩
  exact ymExpect4D_scalar_mul_pseudoscalar_eq_zero C β L x y ⟨μ, by rw [hμ, sub_self, mul_zero]⟩

/-- Coincident-site local operator orthogonality `⟨0^{++}(x) 0^{-+}(x)⟩_{β, L} = 0`. -/
theorem ymExpect4D_scalar_mul_pseudoscalar_same_site_eq_zero {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        plaqDualPseudoscalarField C.wilsonPlaq x U) = 0 :=
  ymExpect4D_scalar_mul_pseudoscalar_of_coord_eq C β L x x ⟨0, rfl⟩

private lemma actSite_ofPerm_cube4 {L : ℕ} (σ : Equiv.Perm (Fin 4))
    (v : Site4D (cube4 L)) (κ : Fin 4) :
    actSite (ofPerm σ) (cube4Compat L (ofPerm σ)) v κ = v (σ κ) := rfl

private lemma actSite_cube4_mul {L : ℕ} (g k : SignedPerm4) (v : Site4D (cube4 L)) :
    actSite (g * k) (cube4Compat L (g * k)) v =
      actSite g (cube4Compat L g) (actSite k (cube4Compat L k) v) :=
  actSite_mul g k (cube4Compat L k) (cube4Compat L g) v

/-- **SHARP `L = 9` HYPEROCTAHEDRAL IMPROPER-STABILIZER THRESHOLD
    (`b4_improper_stabilizer_threshold_nine`):**
    1. On EVERY isotropic 4-torus `cube4 L` with `1 ≤ L ≤ 8`, EVERY vector `v : Site4D (cube4 L)`
       admits an improper hyperoctahedral stabilizer `g : SignedPerm4` (`signedPermDet g = -1`,
       `actSite g (cube4Compat L g) v = v`).
    2. At `L = 9`, the generic vector `b4AnisoSite9 = (1, 2, 3, 4) ∈ Site4D (cube4 9)` has ZERO
       improper stabilizers among all 384 elements of `SignedPerm4`, witnessing the exact
       finite-lattice `B_4 ⊊ O(4)` Vandermonde anisotropy threshold. -/
theorem b4_improper_stabilizer_threshold_nine :
    (∀ (L : ℕ) [NeZero L], L ≤ 8 → ∀ v : Site4D (cube4 L),
      ∃ g : SignedPerm4, signedPermDet g = -1 ∧ actSite g (cube4Compat L g) v = v) ∧
    (∀ g : SignedPerm4, signedPermDet g = -1 →
      actSite g (cube4Compat 9 g) b4AnisoSite9 ≠ b4AnisoSite9) := by
  constructor
  · intro L _ hL v
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    let w : Fin 4 → ZMod L := v
    by_cases hself : ∃ μ : Fin 4, v μ = -v μ
    · rcases hself with ⟨μ, hμ⟩
      refine ⟨reflAxis μ, signedPermDet_reflAxis μ, ?_⟩
      rw [actSite_reflAxis μ (cube4Compat L (reflAxis μ))]
      funext ν
      by_cases hν : ν = μ
      · subst hν; simp [reflSiteAxis, hμ.symm]
      · simp [reflSiteAxis, hν]
    · push Not at hself
      have hbounds : ∀ μ : Fin 4,
          1 ≤ min (w μ).val (L - (w μ).val) ∧ min (w μ).val (L - (w μ).val) ≤ 3 := by
        intro μ
        have hv_lt : (w μ).val < L := ZMod.val_lt (w μ)
        have hv_ne0 : (w μ).val ≠ 0 := by
          intro hz
          apply hself μ
          have hv0 : w μ = 0 := by
            rw [← ZMod.natCast_zmod_val (w μ), hz, Nat.cast_zero]
          change w μ = -w μ
          simp [hv0]
        have hv_ne_half : 2 * (w μ).val ≠ L := by
          intro hhalf
          apply hself μ
          have h2z : w μ + w μ = 0 := by
            have hc : (((w μ).val + (w μ).val : ℕ) : ZMod L) = (L : ZMod L) :=
              congrArg Nat.cast (by omega : (w μ).val + (w μ).val = L)
            rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self] at hc
            exact hc
          change w μ = -w μ
          calc w μ = w μ + w μ - w μ := by ring
            _ = -w μ := by rw [h2z, zero_sub]
        exact ⟨by omega, by omega⟩
      let f : Fin 4 → Fin 3 := fun μ ↦ ⟨min (w μ).val (L - (w μ).val) - 1, by
        have := (hbounds μ).1; have := (hbounds μ).2; omega⟩
      obtain ⟨μ, ν, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
      have hmin_eq : min (w μ).val (L - (w μ).val) = min (w ν).val (L - (w ν).val) := by
        have hval := congrArg Fin.val hfeq
        dsimp only [f] at hval
        have b1 := (hbounds μ).1
        have b2 := (hbounds ν).1
        omega
      have hvμ_lt : (w μ).val < L := ZMod.val_lt (w μ)
      have hvν_lt : (w ν).val < L := ZMod.val_lt (w ν)
      have heq_or_neg : v μ = v ν ∨ v μ = -v ν := by
        by_cases hval_eq : (w μ).val = (w ν).val
        · left
          change w μ = w ν
          rw [← ZMod.natCast_zmod_val (w μ), ← ZMod.natCast_zmod_val (w ν), hval_eq]
        · right
          change w μ = -w ν
          have hsum : (w μ).val + (w ν).val = L := by omega
          have hcast : (((w μ).val + (w ν).val : ℕ) : ZMod L) = (L : ZMod L) :=
            congrArg Nat.cast hsum
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self] at hcast
          exact eq_neg_iff_add_eq_zero.mpr hcast
      rcases heq_or_neg with heq | hneg
      · refine ⟨ofPerm (Equiv.swap μ ν), ?_, ?_⟩
        · rw [signedPermDet_ofPerm, Equiv.Perm.sign_swap hne]
          norm_num
        · funext κ
          rw [actSite_ofPerm_cube4]
          by_cases hκμ : κ = μ
          · subst hκμ; rw [Equiv.swap_apply_left]; exact heq.symm
          · by_cases hκν : κ = ν
            · subst hκν; rw [Equiv.swap_apply_right]; exact heq
            · rw [Equiv.swap_apply_of_ne_of_ne hκμ hκν]
      · refine ⟨reflAxis μ * reflAxis ν * ofPerm (Equiv.swap μ ν), ?_, ?_⟩
        · rw [signedPermDet_mul, signedPermDet_mul, signedPermDet_reflAxis,
            signedPermDet_reflAxis, signedPermDet_ofPerm, Equiv.Perm.sign_swap hne]
          norm_num
        · rw [actSite_cube4_mul, actSite_cube4_mul,
            actSite_reflAxis μ (cube4Compat L (reflAxis μ)),
            actSite_reflAxis ν (cube4Compat L (reflAxis ν))]
          funext κ
          by_cases hκμ : κ = μ
          · subst hκμ
            simp only [reflSiteAxis, Function.update_self, Function.update_of_ne hne,
              actSite_ofPerm_cube4]
            change -w ((Equiv.swap κ ν) κ) = w κ
            rw [Equiv.swap_apply_left]
            exact hneg.symm
          · by_cases hκν : κ = ν
            · subst hκν
              simp only [reflSiteAxis, Function.update_of_ne (Ne.symm hne),
                Function.update_self, actSite_ofPerm_cube4]
              change -w ((Equiv.swap μ κ) κ) = w κ
              rw [Equiv.swap_apply_right]
              have hn : w μ = -w κ := hneg
              rw [hn, neg_neg]
            · simp only [reflSiteAxis, Function.update_of_ne hκμ, Function.update_of_ne hκν,
                actSite_ofPerm_cube4]
              change w ((Equiv.swap μ ν) κ) = w κ
              rw [Equiv.swap_apply_of_ne_of_ne hκμ hκν]
  · have hcheck : ∀ g : SignedPerm4,
        ((Equiv.Perm.sign g.perm : ℤ) *
            ∏ μ : Fin 4, (if g.neg μ then (-1 : ℤ) else 1)) = -1 →
          actSite g (cube4Compat 9 g) b4AnisoSite9 ≠ b4AnisoSite9 := by
      decide +kernel
    intro g hdet hstab
    apply hcheck g
    · have hprod : (((∏ μ : Fin 4, (if g.neg μ then (-1 : ℤ) else 1) : ℤ) : ℝ)) =
          ∏ μ : Fin 4, axisSign g μ := by
        simp only [Fin.prod_univ_four, axisSign]
        cases g.neg 0 <;> cases g.neg 1 <;> cases g.neg 2 <;> cases g.neg 3 <;> norm_num
      have hcast : (((Equiv.Perm.sign g.perm : ℤ) *
          ∏ μ : Fin 4, (if g.neg μ then (-1 : ℤ) else 1) : ℤ) : ℝ) = signedPermDet g := by
        rw [Int.cast_mul, hprod]
        rfl
      exact_mod_cast hcast.trans hdet
    · exact hstab

/-- **UNCONDITIONAL ALL-SITE `0^{++} ⊥ 0^{-+}` ORTHOGONALITY ON `cube4 L` FOR `L ≤ 8`
    (`ymExpect4D_scalar_mul_pseudoscalar_all_sites_of_le_eight`):**
    On every isotropic 4-torus `cube4 L` with `L ≤ 8` (`[NeZero L]`),
    `⟨plaqCubeCellField x * plaqDualPseudoscalarField y⟩_{β, L} = 0` for ALL `x, y` without restriction. -/
theorem ymExpect4D_scalar_mul_pseudoscalar_all_sites_of_le_eight {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L] (hL : L ≤ 8)
    (x y : Site4D (cube4 L)) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        plaqDualPseudoscalarField C.wilsonPlaq y U) = 0 := by
  obtain ⟨g, hdet, hstab⟩ := b4_improper_stabilizer_threshold_nine.1 L hL (y - x)
  exact ymExpect4D_scalar_mul_pseudoscalar_of_improper_stab C β L hdet hstab

/-- **ZERO-MOMENTUM TIME-SLICE GLUEBALL ORTHOGONALITY (`ymExpect4D_scalar_mul_pseudoscalar_timeSlice_eq_zero`):**
    For EVERY `β : ℝ`, EVERY `L : ℕ` (`[NeZero L]`, arbitrarily large!), EVERY site `x`, and EVERY
    Euclidean time slice `t : ZMod L`, the Jaffe–Witten zero-spatial-momentum `0^{++}` vs `0^{-+}`
    two-point correlator vanishes identically:
    `⟨plaqCubeCellField x * ∑_{y ∈ timeSliceSites L t} plaqDualPseudoscalarField y⟩_{β, L} = 0`. -/
theorem ymExpect4D_scalar_mul_pseudoscalar_timeSlice_eq_zero {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) (t : ZMod L) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        ∑ y ∈ timeSliceSites L t, plaqDualPseudoscalarField C.wilsonPlaq y U) = 0 := by
  set S_t : Finset (Site4D (cube4 L)) := timeSliceSites L t
  set I := ymExpect4D G C.wilsonPlaq β (cube4 L)
    (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
      ∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y U)
  have hrefl : I = ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x (actConfIso G (reflAxis 1) U) *
        ∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y (actConfIso G (reflAxis 1) U)) :=
    (ymExpect4D_actConfIso G (reflAxis 1) C.wilsonPlaq_conj C.wilsonPlaq_inv β _).symm
  have hrefl_sum : ∀ U : Link4D (cube4 L) → G,
      (∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq (cellReflAxis 1 y) U) =
        ∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y U := by
    intro U
    refine Finset.sum_bij (fun y _ ↦ cellReflAxis 1 y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [S_t, mem_timeSliceSites] at hy ⊢
      simpa [cellReflAxis] using hy
    · intro y₁ _ y₂ _ heq
      exact (cellReflAxisEquiv 1).injective heq
    · intro z hz
      refine ⟨cellReflAxis 1 z, ?_, cellReflAxis_involutive 1 z⟩
      simp only [S_t, mem_timeSliceSites] at hz ⊢
      simpa [cellReflAxis] using hz
    · intro _ _
      rfl
  have hpt : (fun U : Link4D (cube4 L) → G ↦
      plaqCubeCellField C.wilsonPlaq x (actConfIso G (reflAxis 1) U) *
        ∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y (actConfIso G (reflAxis 1) U)) =
      fun U ↦ -(plaqCubeCellField C.wilsonPlaq (cellReflAxis 1 x) U *
        ∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y U) := by
    funext U
    have hx := plaqCubeCellField_reflAxis_even (L := L) 1 C.wilsonPlaq C.wilsonPlaq_conj
      C.wilsonPlaq_inv (cellReflAxis 1 x) U
    rw [cellReflAxis_involutive] at hx
    have hsum : (∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y (actConfIso G (reflAxis 1) U)) =
        -∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y U := by
      rw [← hrefl_sum U, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hy := plaqDualPseudoscalarField_reflAxis_neg (L := L) 1 C.wilsonPlaq
        C.wilsonPlaq_conj C.wilsonPlaq_inv (cellReflAxis 1 y) U
      rw [cellReflAxis_involutive] at hy
      linarith
    rw [hx, hsum]
    ring
  rw [hpt, ymExpect4D_neg] at hrefl
  let v : Site4D (cube4 L) := x - cellReflAxis 1 x
  have hv0 : (v 0 : ZMod L) = 0 := by
    simp [v, cellReflAxis]
  have hsh := ymExpect4D_shiftConfig (G := G) (N := cube4 L) C.wilsonPlaq β v
    (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
      ∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y U)
  have hshift_eq : (fun U : Link4D (cube4 L) → G ↦
      plaqCubeCellField C.wilsonPlaq x (shiftConfig v U) *
        ∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y (shiftConfig v U)) =
      fun U ↦ plaqCubeCellField C.wilsonPlaq (cellReflAxis 1 x) U *
        ∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y U := by
    funext U
    have hx_sub : cellReflAxis 1 x + v = x := by
      dsimp only [v]
      abel
    have h1 : plaqCubeCellField C.wilsonPlaq x (shiftConfig v U) =
        plaqCubeCellField C.wilsonPlaq (cellReflAxis 1 x) U := by
      calc plaqCubeCellField C.wilsonPlaq x (shiftConfig v U)
          = plaqCubeCellField C.wilsonPlaq (cellReflAxis 1 x + v) (shiftConfig v U) := by
              rw [hx_sub]
        _ = plaqCubeCellField C.wilsonPlaq (cellReflAxis 1 x) U :=
              plaqCubeCellField_shift _ _ _ _
    have hsum_sh : (∑ y ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq y (shiftConfig v U)) =
        ∑ z ∈ S_t, plaqDualPseudoscalarField C.wilsonPlaq z U := by
      refine Finset.sum_bij (fun y _ ↦ y - v) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [S_t, mem_timeSliceSites] at hy ⊢
        have hy' : @id (ZMod L) (y 0) = t := hy
        have hv0' : @id (ZMod L) (v 0) = 0 := hv0
        have hdiff : @id (ZMod L) ((y - v) 0) = @id (ZMod L) (y 0) - @id (ZMod L) (v 0) := rfl
        rw [hy', hv0', sub_zero] at hdiff
        exact hdiff
      · intro y₁ _ y₂ _ heq
        exact sub_left_inj.mp heq
      · intro z hz
        refine ⟨z + v, ?_, add_sub_cancel_right z v⟩
        simp only [S_t, mem_timeSliceSites] at hz ⊢
        have hz' : @id (ZMod L) (z 0) = t := hz
        have hv0' : @id (ZMod L) (v 0) = 0 := hv0
        have hsum0 : @id (ZMod L) ((z + v) 0) = @id (ZMod L) (z 0) + @id (ZMod L) (v 0) := rfl
        rw [hz', hv0', add_zero] at hsum0
        exact hsum0
      · intro y _
        have hy_add : (y - v) + v = y := sub_add_cancel y v
        rw [← plaqDualPseudoscalarField_shift C.wilsonPlaq (y - v) v U, hy_add]
    rw [h1, hsum_sh]
  rw [hshift_eq] at hsh
  linarith

/-- Full 4-torus integrated orthogonality `⟨plaqCubeCellField x * ∑_y plaqDualPseudoscalarField y⟩ = 0`. -/
theorem ymExpect4D_scalar_mul_pseudoscalar_torusSum_eq_zero {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        ∑ y : Site4D (cube4 L), plaqDualPseudoscalarField C.wilsonPlaq y U) = 0 := by
  have hpart : ∀ U : Link4D (cube4 L) → G,
      plaqCubeCellField C.wilsonPlaq x U *
          (∑ y : Site4D (cube4 L), plaqDualPseudoscalarField C.wilsonPlaq y U) =
        ∑ t : ZMod L, (plaqCubeCellField C.wilsonPlaq x U *
          ∑ y ∈ timeSliceSites L t, plaqDualPseudoscalarField C.wilsonPlaq y U) := by
    intro U
    rw [← Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
      (g := fun y : Site4D (cube4 L) ↦ (y 0 : ZMod L)) (fun _ _ ↦ Finset.mem_univ _)]
    congr 1
  have hlin : ∀ (S : Finset (ZMod L)),
      ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ ∑ t ∈ S, (plaqCubeCellField C.wilsonPlaq x U *
          ∑ y ∈ timeSliceSites L t, plaqDualPseudoscalarField C.wilsonPlaq y U)) =
        ∑ t ∈ S, ymExpect4D G C.wilsonPlaq β (cube4 L)
          (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
            ∑ y ∈ timeSliceSites L t, plaqDualPseudoscalarField C.wilsonPlaq y U) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G C.continuous_wilsonPlaq β (cube4 L) 0
    | @insert t₀ S ht₀ ih =>
      have hfn : (fun U : Link4D (cube4 L) → G ↦ ∑ t ∈ insert t₀ S,
          (plaqCubeCellField C.wilsonPlaq x U *
            ∑ y ∈ timeSliceSites L t, plaqDualPseudoscalarField C.wilsonPlaq y U)) =
          fun U ↦ (plaqCubeCellField C.wilsonPlaq x U *
            ∑ y ∈ timeSliceSites L t₀, plaqDualPseudoscalarField C.wilsonPlaq y U) +
            ∑ t ∈ S, (plaqCubeCellField C.wilsonPlaq x U *
              ∑ y ∈ timeSliceSites L t, plaqDualPseudoscalarField C.wilsonPlaq y U) := by
        funext U
        exact Finset.sum_insert ht₀
      have hcont_term : ∀ t : ZMod L, Continuous (fun U : Link4D (cube4 L) → G ↦
          plaqCubeCellField C.wilsonPlaq x U *
            ∑ y ∈ timeSliceSites L t, plaqDualPseudoscalarField C.wilsonPlaq y U) := fun t ↦
        (continuous_plaqCubeCellField C.continuous_wilsonPlaq x).mul
          (continuous_finsetSum _ fun y _ ↦
            continuous_plaqDualPseudoscalarField C.continuous_wilsonPlaq y)
      rw [hfn, Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β (cube4 L)
        (hcont_term t₀) (continuous_finsetSum S fun t _ ↦ hcont_term t), ih, Finset.sum_insert ht₀]
  have hfun : (fun U : Link4D (cube4 L) → G ↦
      plaqCubeCellField C.wilsonPlaq x U *
        ∑ y : Site4D (cube4 L), plaqDualPseudoscalarField C.wilsonPlaq y U) =
      fun U ↦ ∑ t ∈ Finset.univ, (plaqCubeCellField C.wilsonPlaq x U *
        ∑ y ∈ timeSliceSites L t, plaqDualPseudoscalarField C.wilsonPlaq y U) := funext hpart
  rw [hfun, hlin Finset.univ]
  exact Finset.sum_eq_zero fun t _ ↦ ymExpect4D_scalar_mul_pseudoscalar_timeSlice_eq_zero C β L x t

/-! ## Section 4. Symmetric Traceless 4D Lattice Stress-Energy Tensor `plaqStressTensorField μ ν` (`2^{++}`) -/

/-- **SYMMETRIC TRACELESS 4D LATTICE STRESS-ENERGY TENSOR (`plaqStressTensorField μ ν`, `2^{++}`):**
    - Diagonal `T_{μμ}(x, U)`: sum of `cubePlanePlaqAvg` in planes containing `μ` minus `(1 / 4)` of
      the total ordered-plane sum across all `4 × 3 = 12` oriented planes;
    - Off-diagonal `T_{μν}(x, U)` (`μ ≠ ν`): corner-symmetrized clover bilinear
      `∑_ε ∑_α Δ_s(W_{μα}, W_{να}) / (64 * s 1)`. -/
def plaqStressTensorField (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) : ℝ :=
  if μ = ν then
    (∑ α : Fin 4, cubePlanePlaqAvg s x U μ α) -
      (1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg s x U α β
  else
    (∑ ε : Fin 4 → Bool, ∑ α : Fin 4,
      curvBilinear s (orientedCornerPlaq U x ε μ α) (orientedCornerPlaq U x ε ν α)) /
      (64 * s 1)

@[simp] theorem plaqStressTensorField_flat (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) :
    plaqStressTensorField s μ ν x (fun _ : Link4D N ↦ (1 : G)) = 0 := by
  by_cases h : μ = ν
  · subst h
    set c : ℝ := (∑ _ : Fin 4 → Bool, s (1 : G)) / (16 * s 1)
    have hc : ∀ α β : Fin 4,
        cubePlanePlaqAvg s x (fun _ : Link4D N ↦ (1 : G)) α β =
          if α = β then 0 else c := by
      intro α β
      by_cases hab : α = β
      · subst hab; simp [cubePlanePlaqAvg]
      · unfold cubePlanePlaqAvg
        simp [hab, c]
    unfold plaqStressTensorField
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
      (simp only [↓reduceIte, Fin.sum_univ_four, hc,
         show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
         show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 0 by decide,
         show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
         show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide,
         show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 0 by decide,
         show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]; ring)
  · unfold plaqStressTensorField
    simp [h]

theorem continuous_plaqStressTensorField {s : G → ℝ} (hs : Continuous s)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) :
    Continuous (fun U : Link4D N → G ↦ plaqStressTensorField s μ ν x U) := by
  have havg : ∀ α β : Fin 4, Continuous (fun U : Link4D N → G ↦ cubePlanePlaqAvg s x U α β) := by
    intro α β
    unfold cubePlanePlaqAvg
    by_cases h : α = β
    · simp only [h, ↓reduceIte]; exact continuous_const
    · simp only [h, ↓reduceIte]
      exact (continuous_finsetSum _ fun ε _ ↦
        hs.comp (continuous_orientedCornerPlaq x ε α β)).div_const _
  unfold plaqStressTensorField
  by_cases h : μ = ν
  · simp only [h, ↓reduceIte]
    exact (continuous_finsetSum _ fun α _ ↦ havg ν α).sub
      (continuous_const.mul (continuous_finsetSum _ fun α _ ↦
        continuous_finsetSum _ fun β _ ↦ havg α β))
  · simp only [h, ↓reduceIte]
    refine (continuous_finsetSum _ fun ε _ ↦ continuous_finsetSum _ fun α _ ↦ ?_).div_const _
    exact (hs.comp (((continuous_orientedCornerPlaq x ε μ α).inv).mul
      (continuous_orientedCornerPlaq x ε ν α))).sub
      (hs.comp ((continuous_orientedCornerPlaq x ε μ α).mul
        (continuous_orientedCornerPlaq x ε ν α)))

theorem plaqStressTensorField_shift (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x v : Site4D N) (U : Link4D N → G) :
    plaqStressTensorField s μ ν (x + v) (shiftConfig v U) = plaqStressTensorField s μ ν x U := by
  unfold plaqStressTensorField cubePlanePlaqAvg
  simp only [orientedCornerPlaq_shiftConfig]

theorem plaqStressTensorField_gaugeTransform (s : G → ℝ)
    (hs_conj : ∀ h u : G, s (h * u * h⁻¹) = s u)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqStressTensorField s μ ν x (gaugeTransform4D g U) = plaqStressTensorField s μ ν x U := by
  unfold plaqStressTensorField cubePlanePlaqAvg
  simp only [orientedCornerPlaq_gaugeTransform, hs_conj, curvBilinear_conj s hs_conj]

theorem plaqStressTensorField_gauge_inv {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) (g : Site4D N → G) (U : Link4D N → G) :
    plaqStressTensorField C.wilsonPlaq μ ν x
        (fun e ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      plaqStressTensorField C.wilsonPlaq μ ν x U := by
  have hfun : (fun e : Link4D N ↦ g e.1 * U e * (g (e.1 + Pi.single e.2 1))⁻¹) =
      gaugeTransform4D g U := by
    funext e
    simp only [gaugeTransform4D, shiftSite4D_eq_add_single]
  rw [hfun]
  exact plaqStressTensorField_gaugeTransform C.wilsonPlaq C.wilsonPlaq_conj μ ν x g U

theorem plaqStressTensorField_local (s : G → ℝ) {N : Fin 4 → ℕ}
    (μ ν : Fin 4) (x : Site4D N) (U V : Link4D N → G)
    (h : ∀ e : Link4D N, SiteNear4D N 1 x e.1 → U e = V e) :
    plaqStressTensorField s μ ν x U = plaqStressTensorField s μ ν x V := by
  have havg : ∀ α β : Fin 4, cubePlanePlaqAvg s x U α β = cubePlanePlaqAvg s x V α β := by
    intro α β
    unfold cubePlanePlaqAvg
    split_ifs
    · rfl
    · congr 1
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [orientedCornerPlaq_local x U V h]
  unfold plaqStressTensorField
  split_ifs
  · simp only [havg]
  · congr 1
    refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [orientedCornerPlaq_local x U V h]

/-- **`plaqStressTensorField μ ν` satisfies `LatticeFieldBlock` with locality radius `r_loc = 1`.** -/
theorem latticeFieldBlock_plaqStressTensor
    (L : Aperanton.ClayYangMillsDefs.IsCompactConnectedSimpleLieGroup G)
    (μ ν : Fin 4) (N_lat : ℕ → ℕ) (a_lat : ℕ → ℝ) (ha : Tendsto a_lat atTop (𝓝 0)) :
    LatticeFieldBlock (G := G) N_lat a_lat
      (fun m x U ↦ plaqStressTensorField L.carrier.wilsonPlaq μ ν x U) (fun _ ↦ 1) := by
  refine ⟨fun m x g U ↦ plaqStressTensorField_gauge_inv L.carrier μ ν x g U,
    fun m x v U ↦ plaqStressTensorField_shift _ μ ν x v U, ?_,
    fun m x U V h ↦ plaqStressTensorField_local _ μ ν x U V h,
    fun m x ↦ continuous_plaqStressTensorField L.carrier.continuous_wilsonPlaq μ ν x⟩
  simpa using ha

/-- **EXACT SYMMETRY (`plaqStressTensorField_symm`):**
    `T_{μν}(x, U) = T_{νμ}(x, U)` for all `μ, ν : Fin 4`, sites `x`, and link fields `U`. -/
theorem plaqStressTensorField_symm (s : G → ℝ)
    (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    {N : Fin 4 → ℕ} (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorField s μ ν x U = plaqStressTensorField s ν μ x U := by
  by_cases h : μ = ν
  · subst h; rfl
  · have h' : ν ≠ μ := Ne.symm h
    unfold plaqStressTensorField
    simp only [h, h', ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    exact curvBilinear_comm s hs_conj hs_inv _ _

/-- **EXACT CLASSICAL 4D TRACE-FREENESS (`sum_diag_plaqStressTensorField_eq_zero`):**
    `∑ μ : Fin 4, T_{μμ}(x, U) = 0` POINTWISE at every site `x` and every gauge configuration `U`,
    reflecting classical scale/conformal invariance of 4D Yang–Mills theory. -/
theorem sum_diag_plaqStressTensorField_eq_zero (s : G → ℝ)
    {N : Fin 4 → ℕ} (x : Site4D N) (U : Link4D N → G) :
    (∑ μ : Fin 4, plaqStressTensorField s μ μ x U) = 0 := by
  simp only [plaqStressTensorField, ↓reduceIte]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- **FULL 384-ELEMENT HYPEROCTAHEDRAL RANK-2 TENSOR LAW (`plaqStressTensorField_actConf`):**
    Under EVERY `g : SignedPerm4` between compatible lattices `N, N'`,
    `T_{μν}(actCell g x, actConf g U) = axisSign g μ * axisSign g ν * T_{(g.perm μ)(g.perm ν)}(x, U)`. -/
theorem plaqStressTensorField_actConf (g : SignedPerm4) {N N' : Fin 4 → ℕ}
    (h : ∀ μ, N (g.perm μ) = N' μ) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (μ ν : Fin 4) (x : Site4D N) (U : Link4D N → G) :
    plaqStressTensorField s μ ν (actCell g h x) (actConf g h U) =
      axisSign g μ * axisSign g ν * plaqStressTensorField s (g.perm μ) (g.perm ν) x U := by
  by_cases hμν : μ = ν
  · subst hμν
    rw [axisSign_mul_self, one_mul]
    unfold plaqStressTensorField
    simp only [↓reduceIte, cubePlanePlaqAvg_actConf g h s hs_inv]
    have h1 : (∑ α : Fin 4, cubePlanePlaqAvg s x U (g.perm μ) (g.perm α)) =
        ∑ α : Fin 4, cubePlanePlaqAvg s x U (g.perm μ) α :=
      Equiv.sum_comp g.perm (fun α ↦ cubePlanePlaqAvg s x U (g.perm μ) α)
    have h2 : (∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg s x U (g.perm α) (g.perm β)) =
        ∑ α : Fin 4, ∑ β : Fin 4, cubePlanePlaqAvg s x U α β := by
      rw [Equiv.sum_comp g.perm (fun α ↦ ∑ β : Fin 4, cubePlanePlaqAvg s x U α (g.perm β))]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      exact Equiv.sum_comp g.perm (fun β ↦ cubePlanePlaqAvg s x U α β)
    rw [h1, h2]
  · have hp : g.perm μ ≠ g.perm ν := fun e ↦ hμν (g.perm.injective e)
    unfold plaqStressTensorField
    simp only [hμν, hp, ↓reduceIte]
    rw [← mul_div_assoc]
    congr 1
    rw [← Equiv.sum_comp (actCornerEquiv g)
      (fun η : Fin 4 → Bool ↦ ∑ α : Fin 4,
        curvBilinear s (orientedCornerPlaq (actConf g h U) (actCell g h x) η μ α)
          (orientedCornerPlaq (actConf g h U) (actCell g h x) η ν α)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    change (∑ α : Fin 4, curvBilinear s
        (orientedCornerPlaq (actConf g h U) (actCell g h x) (actCorner g ε) μ α)
        (orientedCornerPlaq (actConf g h U) (actCell g h x) (actCorner g ε) ν α)) = _
    rw [Finset.mul_sum, ← Equiv.sum_comp g.perm
      (fun β : Fin 4 ↦ axisSign g μ * axisSign g ν *
        curvBilinear s (orientedCornerPlaq U x ε (g.perm μ) β)
          (orientedCornerPlaq U x ε (g.perm ν) β))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change curvBilinear s
        (orientedCornerPlaq (actConf g h U) (actCell g h x) (actCorner g ε) μ α)
        (orientedCornerPlaq (actConf g h U) (actCell g h x) (actCorner g ε) ν α) =
      axisSign g μ * axisSign g ν *
        curvBilinear s (orientedCornerPlaq U x ε (g.perm μ) (g.perm α))
          (orientedCornerPlaq U x ε (g.perm ν) (g.perm α))
    rw [orientedCornerPlaq_actConf, orientedCornerPlaq_actConf,
      curvBilinear_condInv s hs_conj hs_inv]
    congr 1
    unfold axisSign
    cases g.neg μ <;> cases g.neg ν <;> cases g.neg α <;> simp

theorem plaqStressTensorField_actConfIso {L : ℕ} (g : SignedPerm4) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (μ ν : Fin 4) (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    plaqStressTensorField s μ ν (actCellIso g x) (actConfIso G g U) =
      axisSign g μ * axisSign g ν * plaqStressTensorField s (g.perm μ) (g.perm ν) x U :=
  plaqStressTensorField_actConf g (cube4Compat L g) s hs_conj hs_inv μ ν x U

/-- **MATRIX ORTHOGONAL CONGRUENCE LAW (`plaqStressTensorField_matrix_actConfIso`):**
    `T(actCellIso g x, actConfIso G g U) = (toMatrix g) * T(x, U) * (toMatrix g)ᵀ` for all 384
    signed permutations `g : SignedPerm4`. -/
theorem plaqStressTensorField_matrix_actConfIso {L : ℕ} (g : SignedPerm4) (s : G → ℝ)
    (hs_conj : ∀ h₀ u : G, s (h₀ * u * h₀⁻¹) = s u) (hs_inv : ∀ u : G, s u⁻¹ = s u)
    (x : Site4D (cube4 L)) (U : Link4D (cube4 L) → G) :
    (Matrix.of fun μ ν ↦ plaqStressTensorField s μ ν (actCellIso g x) (actConfIso G g U)) =
      SignedPerm4.toMatrix g *
        (Matrix.of fun μ ν ↦ plaqStressTensorField s μ ν x U) *
        (SignedPerm4.toMatrix g).transpose := by
  ext μ ν
  simp only [Matrix.of_apply, plaqStressTensorField_actConfIso g s hs_conj hs_inv,
    Matrix.mul_apply, Matrix.transpose_apply, toMatrix_apply]
  have h1 : ∀ α : Fin 4,
      (∑ β : Fin 4,
        (if g.perm μ = β then if g.neg μ then (-1 : ℝ) else 1 else 0) *
          plaqStressTensorField s β α x U) =
        axisSign g μ * plaqStressTensorField s (g.perm μ) α x U := by
    intro α
    simp [axisSign]
  simp_rw [h1]
  have h2 : (∑ α : Fin 4,
      axisSign g μ * plaqStressTensorField s (g.perm μ) α x U *
        (if g.perm ν = α then if g.neg ν then (-1 : ℝ) else 1 else 0)) =
      axisSign g μ * plaqStressTensorField s (g.perm μ) (g.perm ν) x U * axisSign g ν := by
    simp [axisSign]
  rw [h2]
  ring

/-- **ISOTROPIC VACUUM ZERO ONE-POINT EXPECTATION (`ymExpect4D_diag_stress_eq_zero`):**
    By axis-permutation invariance of `ymExpect4D` on `cube4 L` combined with classical
    trace-freeness `∑ μ, T_{μμ} = 0`, `⟨T_{μμ}(x)⟩_{β, L} = 0` for EVERY `μ : Fin 4`,
    `β : ℝ`, `L : ℕ` (`[NeZero L]`), and site `x`. -/
theorem ymExpect4D_diag_stress_eq_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) (L : ℕ) [NeZero L] (x : Site4D (cube4 L)) (μ : Fin 4) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqStressTensorField C.wilsonPlaq μ μ x U) = 0 := by
  have hperm_eq : ∀ κ : Fin 4,
      ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ plaqStressTensorField C.wilsonPlaq κ κ x U) =
      ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ plaqStressTensorField C.wilsonPlaq 0 0 x U) := by
    intro κ
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 κ
    have hact : ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ plaqStressTensorField C.wilsonPlaq 0 0 x U) =
        ymExpect4D G C.wilsonPlaq β (cube4 L)
          (fun U ↦ plaqStressTensorField C.wilsonPlaq 0 0 x (actConfIso G (ofPerm σ) U)) :=
      (ymExpect4D_actConfIso G (ofPerm σ) C.wilsonPlaq_conj C.wilsonPlaq_inv β _).symm
    rw [hact]
    have hpt : (fun U : Link4D (cube4 L) → G ↦
        plaqStressTensorField C.wilsonPlaq 0 0 x (actConfIso G (ofPerm σ) U)) =
        fun U ↦ plaqStressTensorField C.wilsonPlaq κ κ (actCellIso (ofPerm σ)⁻¹ x) U := by
      funext U
      have hc := plaqStressTensorField_actConfIso (L := L) (ofPerm σ) C.wilsonPlaq
        C.wilsonPlaq_conj C.wilsonPlaq_inv 0 0 (actCellIso (ofPerm σ)⁻¹ x) U
      rw [actCellIso_inv_right] at hc
      simp only [axisSign_ofPerm, one_mul, ofPerm_perm, Equiv.swap_apply_left] at hc
      exact hc
    rw [hpt]
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 L) C.wilsonPlaq β
      (plaqStressTensorField C.wilsonPlaq κ κ) (plaqStressTensorField_shift C.wilsonPlaq κ κ)
    exact ((hsh (actCellIso (ofPerm σ)⁻¹ x)).trans (hsh x).symm).symm
  let f (κ : Fin 4) (U : Link4D (cube4 L) → G) : ℝ :=
    plaqStressTensorField C.wilsonPlaq κ κ x U
  have hcont : ∀ κ : Fin 4, Continuous (f κ) :=
    fun κ ↦ continuous_plaqStressTensorField C.continuous_wilsonPlaq κ κ x
  have h01_cont : Continuous (fun U ↦ f 0 U + f 1 U) := (hcont 0).add (hcont 1)
  have h23_cont : Continuous (fun U ↦ f 2 U + f 3 U) := (hcont 2).add (hcont 3)
  have hsum0 : ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ (f 0 U + f 1 U) + (f 2 U + f 3 U)) = 0 := by
    have hpt : (fun U : Link4D (cube4 L) → G ↦ (f 0 U + f 1 U) + (f 2 U + f 3 U)) =
        fun _ ↦ 0 := by
      funext U
      dsimp only [f]
      have htr := sum_diag_plaqStressTensorField_eq_zero C.wilsonPlaq x U
      rw [Fin.sum_univ_four] at htr
      linarith
    rw [hpt]
    exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G C.continuous_wilsonPlaq β (cube4 L) 0
  rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β (cube4 L)
      h01_cont h23_cont,
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β (cube4 L)
      (hcont 0) (hcont 1),
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β (cube4 L)
      (hcont 2) (hcont 3)] at hsum0
  dsimp only [f] at hsum0
  rw [hperm_eq 1, hperm_eq 2, hperm_eq 3] at hsum0
  rw [hperm_eq μ]
  linarith

/-- Off-diagonal stress-energy components also vanish in the vacuum by single-axis reflection
    oddness (`reflAxis μ`), so `⟨T_{μν}(x)⟩_{β, L} = 0` for ALL 16 components `(μ, ν)`. -/
theorem ymExpect4D_stress_eq_zero {d : ℕ} (C : CompactNonAbelianGaugeCarrier G d)
    (β : ℝ) (L : ℕ) [NeZero L] (x : Site4D (cube4 L)) (μ ν : Fin 4) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqStressTensorField C.wilsonPlaq μ ν x U) = 0 := by
  by_cases h : μ = ν
  · subst h
    exact ymExpect4D_diag_stress_eq_zero C β L x μ
  · set E := ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqStressTensorField C.wilsonPlaq μ ν x U)
    have hrefl : E = ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ plaqStressTensorField C.wilsonPlaq μ ν x (actConfIso G (reflAxis μ) U)) :=
      (ymExpect4D_actConfIso G (reflAxis μ) C.wilsonPlaq_conj C.wilsonPlaq_inv β _).symm
    have hpt : (fun U : Link4D (cube4 L) → G ↦
        plaqStressTensorField C.wilsonPlaq μ ν x (actConfIso G (reflAxis μ) U)) =
        fun U ↦ -plaqStressTensorField C.wilsonPlaq μ ν (cellReflAxis μ x) U := by
      funext U
      have hc := plaqStressTensorField_actConfIso (L := L) (reflAxis μ) C.wilsonPlaq
        C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν (cellReflAxis μ x) U
      rw [actCellIso_reflAxis, cellReflAxis_involutive] at hc
      simp only [axisSign_reflAxis, ↓reduceIte, Ne.symm h, reflAxis_perm,
        Equiv.Perm.one_apply] at hc
      linarith
    rw [hpt, ymExpect4D_neg] at hrefl
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 L) C.wilsonPlaq β
      (plaqStressTensorField C.wilsonPlaq μ ν) (plaqStressTensorField_shift C.wilsonPlaq μ ν)
    have hsame : ymExpect4D G C.wilsonPlaq β (cube4 L)
        (plaqStressTensorField C.wilsonPlaq μ ν (cellReflAxis μ x)) = E :=
      (hsh (cellReflAxis μ x)).trans (hsh x).symm
    linarith

/-- **EXACT `0^{++} ⊥ 2^{++}` HAAR PATH-INTEGRAL ORTHOGONALITY (`ymExpect4D_scalar_mul_stress_same_site_eq_zero`):**
    At every site `x`, coupling `β : ℝ`, box side `L` (`[NeZero L]`), and indices `μ, ν : Fin 4`,
    `⟨plaqCubeCellField x * plaqStressTensorField μ ν x⟩_{β, L} = 0`. -/
theorem ymExpect4D_scalar_mul_stress_same_site_eq_zero {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) (μ ν : Fin 4) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        plaqStressTensorField C.wilsonPlaq μ ν x U) = 0 := by
  have hprod_shift : ∀ (α γ : Fin 4) (z v : Site4D (cube4 L)) (U : Link4D (cube4 L) → G),
      plaqCubeCellField C.wilsonPlaq (z + v) (shiftConfig v U) *
          plaqStressTensorField C.wilsonPlaq α γ (z + v) (shiftConfig v U) =
        plaqCubeCellField C.wilsonPlaq z U * plaqStressTensorField C.wilsonPlaq α γ z U :=
    fun α γ z v U ↦ by rw [plaqCubeCellField_shift, plaqStressTensorField_shift]
  by_cases h : μ = ν
  · subst h
    have hperm_eq : ∀ κ : Fin 4,
        ymExpect4D G C.wilsonPlaq β (cube4 L)
          (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
            plaqStressTensorField C.wilsonPlaq κ κ x U) =
        ymExpect4D G C.wilsonPlaq β (cube4 L)
          (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
            plaqStressTensorField C.wilsonPlaq 0 0 x U) := by
      intro κ
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 κ
      have hact : ymExpect4D G C.wilsonPlaq β (cube4 L)
          (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
            plaqStressTensorField C.wilsonPlaq 0 0 x U) =
          ymExpect4D G C.wilsonPlaq β (cube4 L)
            (fun U ↦ plaqCubeCellField C.wilsonPlaq x (actConfIso G (ofPerm σ) U) *
              plaqStressTensorField C.wilsonPlaq 0 0 x (actConfIso G (ofPerm σ) U)) :=
        (ymExpect4D_actConfIso G (ofPerm σ) C.wilsonPlaq_conj C.wilsonPlaq_inv β _).symm
      rw [hact]
      have hpt : (fun U : Link4D (cube4 L) → G ↦
          plaqCubeCellField C.wilsonPlaq x (actConfIso G (ofPerm σ) U) *
            plaqStressTensorField C.wilsonPlaq 0 0 x (actConfIso G (ofPerm σ) U)) =
          fun U ↦ plaqCubeCellField C.wilsonPlaq (actCellIso (ofPerm σ)⁻¹ x) U *
            plaqStressTensorField C.wilsonPlaq κ κ (actCellIso (ofPerm σ)⁻¹ x) U := by
        funext U
        have hc1 := plaqCubeCellField_actConfIso (L := L) (ofPerm σ) C.wilsonPlaq
          C.wilsonPlaq_conj C.wilsonPlaq_inv (actCellIso (ofPerm σ)⁻¹ x) U
        have hc2 := plaqStressTensorField_actConfIso (L := L) (ofPerm σ) C.wilsonPlaq
          C.wilsonPlaq_conj C.wilsonPlaq_inv 0 0 (actCellIso (ofPerm σ)⁻¹ x) U
        rw [actCellIso_inv_right] at hc1 hc2
        simp only [axisSign_ofPerm, one_mul, ofPerm_perm] at hc2
        dsimp only [σ] at hc2
        rw [Equiv.swap_apply_left] at hc2
        rw [hc1, hc2]
      rw [hpt]
      have hsh := ymExpect4D_site_const (G := G) (N := cube4 L) C.wilsonPlaq β
        (fun z U ↦ plaqCubeCellField C.wilsonPlaq z U *
          plaqStressTensorField C.wilsonPlaq κ κ z U)
        (hprod_shift κ κ)
      exact ((hsh (actCellIso (ofPerm σ)⁻¹ x)).trans (hsh x).symm).symm
    let g (κ : Fin 4) (U : Link4D (cube4 L) → G) : ℝ :=
      plaqCubeCellField C.wilsonPlaq x U * plaqStressTensorField C.wilsonPlaq κ κ x U
    have hcont : ∀ κ : Fin 4, Continuous (g κ) := fun κ ↦
      (continuous_plaqCubeCellField C.continuous_wilsonPlaq x).mul
        (continuous_plaqStressTensorField C.continuous_wilsonPlaq κ κ x)
    have h01_cont : Continuous (fun U ↦ g 0 U + g 1 U) := (hcont 0).add (hcont 1)
    have h23_cont : Continuous (fun U ↦ g 2 U + g 3 U) := (hcont 2).add (hcont 3)
    have hsum0 : ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ (g 0 U + g 1 U) + (g 2 U + g 3 U)) = 0 := by
      have hpt : (fun U : Link4D (cube4 L) → G ↦ (g 0 U + g 1 U) + (g 2 U + g 3 U)) =
          fun _ ↦ 0 := by
        funext U
        dsimp only [g]
        have htr := sum_diag_plaqStressTensorField_eq_zero C.wilsonPlaq x U
        rw [Fin.sum_univ_four] at htr
        linear_combination (plaqCubeCellField C.wilsonPlaq x U) * htr
      rw [hpt]
      exact Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G C.continuous_wilsonPlaq β (cube4 L) 0
    rw [Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β (cube4 L)
        h01_cont h23_cont,
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β (cube4 L)
        (hcont 0) (hcont 1),
      Aperanton.WilsonTimeSymmetries4D.ymExpect4D_add G C.continuous_wilsonPlaq β (cube4 L)
        (hcont 2) (hcont 3)] at hsum0
    dsimp only [g] at hsum0
    rw [hperm_eq 1, hperm_eq 2, hperm_eq 3] at hsum0
    rw [hperm_eq μ]
    linarith
  · set E := ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqCubeCellField C.wilsonPlaq x U *
        plaqStressTensorField C.wilsonPlaq μ ν x U)
    have hrefl : E = ymExpect4D G C.wilsonPlaq β (cube4 L)
        (fun U ↦ plaqCubeCellField C.wilsonPlaq x (actConfIso G (reflAxis μ) U) *
          plaqStressTensorField C.wilsonPlaq μ ν x (actConfIso G (reflAxis μ) U)) :=
      (ymExpect4D_actConfIso G (reflAxis μ) C.wilsonPlaq_conj C.wilsonPlaq_inv β _).symm
    have hpt : (fun U : Link4D (cube4 L) → G ↦
        plaqCubeCellField C.wilsonPlaq x (actConfIso G (reflAxis μ) U) *
          plaqStressTensorField C.wilsonPlaq μ ν x (actConfIso G (reflAxis μ) U)) =
        fun U ↦ -(plaqCubeCellField C.wilsonPlaq (cellReflAxis μ x) U *
          plaqStressTensorField C.wilsonPlaq μ ν (cellReflAxis μ x) U) := by
      funext U
      have hc1 := plaqCubeCellField_reflAxis_even (L := L) μ C.wilsonPlaq C.wilsonPlaq_conj
        C.wilsonPlaq_inv (cellReflAxis μ x) U
      have hc2 := plaqStressTensorField_actConfIso (L := L) (reflAxis μ) C.wilsonPlaq
        C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν (cellReflAxis μ x) U
      rw [actCellIso_reflAxis] at hc2
      rw [cellReflAxis_involutive] at hc1 hc2
      simp only [axisSign_reflAxis, ↓reduceIte, Ne.symm h, reflAxis_perm,
        Equiv.Perm.one_apply] at hc2
      rw [hc1, hc2]
      ring
    rw [hpt, ymExpect4D_neg] at hrefl
    have hsh := ymExpect4D_site_const (G := G) (N := cube4 L) C.wilsonPlaq β
      (fun z U ↦ plaqCubeCellField C.wilsonPlaq z U *
        plaqStressTensorField C.wilsonPlaq μ ν z U)
      (hprod_shift μ ν)
    have hsame := (hsh (cellReflAxis μ x)).trans (hsh x).symm
    linarith

/-- **EXACT `0^{-+} ⊥ 2^{++}` HAAR PATH-INTEGRAL ORTHOGONALITY
    (`ymExpect4D_pseudoscalar_mul_stress_same_site_eq_zero`):**
    At every site `x`, coupling `β : ℝ`, box side `L` (`[NeZero L]`), and indices `μ, ν : Fin 4`,
    `⟨plaqDualPseudoscalarField x * plaqStressTensorField μ ν x⟩_{β, L} = 0`
    (choosing a reflection axis `κ ∉ {μ, ν}`, along which `T_{μν}` is parity-even while
    `plaqDualPseudoscalarField` is parity-odd). -/
theorem ymExpect4D_pseudoscalar_mul_stress_same_site_eq_zero {d : ℕ}
    (C : CompactNonAbelianGaugeCarrier G d) (β : ℝ) (L : ℕ) [NeZero L]
    (x : Site4D (cube4 L)) (μ ν : Fin 4) :
    ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqDualPseudoscalarField C.wilsonPlaq x U *
        plaqStressTensorField C.wilsonPlaq μ ν x U) = 0 := by
  obtain ⟨κ, hκμ, hκν⟩ : ∃ κ : Fin 4, κ ≠ μ ∧ κ ≠ ν := by
    fin_cases μ <;> fin_cases ν <;>
      first | exact ⟨0, by decide, by decide⟩ |
              exact ⟨1, by decide, by decide⟩ |
              exact ⟨2, by decide, by decide⟩
  set E := ymExpect4D G C.wilsonPlaq β (cube4 L)
    (fun U ↦ plaqDualPseudoscalarField C.wilsonPlaq x U *
      plaqStressTensorField C.wilsonPlaq μ ν x U)
  have hrefl : E = ymExpect4D G C.wilsonPlaq β (cube4 L)
      (fun U ↦ plaqDualPseudoscalarField C.wilsonPlaq x (actConfIso G (reflAxis κ) U) *
        plaqStressTensorField C.wilsonPlaq μ ν x (actConfIso G (reflAxis κ) U)) :=
    (ymExpect4D_actConfIso G (reflAxis κ) C.wilsonPlaq_conj C.wilsonPlaq_inv β _).symm
  have hpt : (fun U : Link4D (cube4 L) → G ↦
      plaqDualPseudoscalarField C.wilsonPlaq x (actConfIso G (reflAxis κ) U) *
        plaqStressTensorField C.wilsonPlaq μ ν x (actConfIso G (reflAxis κ) U)) =
      fun U ↦ -(plaqDualPseudoscalarField C.wilsonPlaq (cellReflAxis κ x) U *
        plaqStressTensorField C.wilsonPlaq μ ν (cellReflAxis κ x) U) := by
    funext U
    have hc1 := plaqDualPseudoscalarField_reflAxis_neg (L := L) κ C.wilsonPlaq C.wilsonPlaq_conj
      C.wilsonPlaq_inv (cellReflAxis κ x) U
    have hc2 := plaqStressTensorField_actConfIso (L := L) (reflAxis κ) C.wilsonPlaq
      C.wilsonPlaq_conj C.wilsonPlaq_inv μ ν (cellReflAxis κ x) U
    rw [actCellIso_reflAxis] at hc2
    rw [cellReflAxis_involutive] at hc1 hc2
    simp only [axisSign_reflAxis, Ne.symm hκμ, Ne.symm hκν, ↓reduceIte, reflAxis_perm,
      Equiv.Perm.one_apply, one_mul] at hc2
    have hc1' : plaqDualPseudoscalarField C.wilsonPlaq x (actConfIso G (reflAxis κ) U) =
        -plaqDualPseudoscalarField C.wilsonPlaq (cellReflAxis κ x) U := by linarith
    rw [hc1', hc2]
    ring
  rw [hpt, ymExpect4D_neg] at hrefl
  have hsh := ymExpect4D_site_const (G := G) (N := cube4 L) C.wilsonPlaq β
    (fun z U ↦ plaqDualPseudoscalarField C.wilsonPlaq z U *
      plaqStressTensorField C.wilsonPlaq μ ν z U)
    (fun z v U ↦ by rw [plaqDualPseudoscalarField_shift, plaqStressTensorField_shift])
  have hsame := (hsh (cellReflAxis κ x)).trans (hsh x).symm
  linarith

end PseudoscalarAndStress

/-! ## Section 5. Concrete `SU2Group` Non-Triviality Witnesses (`2 ≤ L`, Including `cube4 2`) -/

private lemma zmod_zero_ne_one {L : ℕ} (hL : 2 ≤ L) : (0 : ZMod L) ≠ (1 : ZMod L) := by
  haveI : NeZero L := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma su2_wilsonPlaq_one : su2GaugeCarrier.wilsonPlaq 1 = 2 := by
  simpa using wilsonPlaq_one su2GaugeCarrier

private lemma su2_wilsonPlaq_negOne :
    su2GaugeCarrier.wilsonPlaq Aperanton.ClayYangMillsDefs.su2NegOne = -2 := by
  change (Matrix.trace Aperanton.ClayYangMillsDefs.su2NegOne.1.1).re = -2
  rw [Aperanton.ClayYangMillsDefs.su2NegOne_val]
  simp [Matrix.trace, Fin.sum_univ_two]

private lemma su2DiagI_sq_eq_negOne :
    Aperanton.LatticeGaugeModel4D.su2DiagI * Aperanton.LatticeGaugeModel4D.su2DiagI =
      Aperanton.ClayYangMillsDefs.su2NegOne := by
  rw [su2_ext_iff]
  change Aperanton.LatticeGaugeModel4D.su2DiagI.1.1 *
      Aperanton.LatticeGaugeModel4D.su2DiagI.1.1 =
    Aperanton.ClayYangMillsDefs.su2NegOne.1.1
  rw [Aperanton.ClayYangMillsDefs.su2NegOne_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Aperanton.LatticeGaugeModel4D.su2DiagI, matrix_mul_fin2]

private lemma curvBilinear_su2DiagI_self :
    curvBilinear su2GaugeCarrier.wilsonPlaq
      Aperanton.LatticeGaugeModel4D.su2DiagI
      Aperanton.LatticeGaugeModel4D.su2DiagI = 4 := by
  unfold curvBilinear
  rw [inv_mul_cancel, su2DiagI_sq_eq_negOne, su2_wilsonPlaq_one, su2_wilsonPlaq_negOne]
  norm_num

/-- **Concrete `SU(2)` Self-Dual Instanton/Toron Link Configuration (`su2DualWitnessConfig`):**
    Excites orthogonal planes `(0, 1)` and `(2, 3)` at site `0` with `su2DiagI = diag(i, -i)`. -/
def su2DualWitnessConfig {L : ℕ} (e : Link4D (cube4 L)) : SU2Group :=
  if e.2 = 1 then
    if (e.1 0 : ZMod L) = 1 then Aperanton.LatticeGaugeModel4D.su2DiagI else 1
  else if e.2 = 3 then
    if (e.1 2 : ZMod L) = 1 then Aperanton.LatticeGaugeModel4D.su2DiagI else 1
  else 1

private lemma su2DualWitnessConfig_comm_diagI {L : ℕ} (e : Link4D (cube4 L)) :
    (su2DualWitnessConfig e)⁻¹ * Aperanton.LatticeGaugeModel4D.su2DiagI * su2DualWitnessConfig e =
      Aperanton.LatticeGaugeModel4D.su2DiagI := by
  unfold su2DualWitnessConfig
  split_ifs <;> group

/-- **EXACT `SU(2)` NON-TRIVIALITY OF `plaqDualPseudoscalarField`
    (`plaqDualPseudoscalarField_su2DualWitnessConfig`):**
    For every `L ≥ 2` (in particular `L = 2` on `cube4 2`),
    `plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq 0 su2DualWitnessConfig = 1 / 3 ≠ 0`. -/
theorem plaqDualPseudoscalarField_su2DualWitnessConfig (L : ℕ) (hL : 2 ≤ L) :
    plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq
        (0 : Site4D (cube4 L)) (su2DualWitnessConfig (L := L)) = 1 / 3 ∧
      plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq
        (0 : Site4D (cube4 L)) (su2DualWitnessConfig (L := L)) ≠ 0 := by
  have h01_ne : (0 : ZMod L) ≠ 1 := zmod_zero_ne_one hL
  have hplaq_01 : ∀ η : Fin 4 → Bool, η 0 = false → η 1 = false →
      plaquetteHolonomy4D (su2DualWitnessConfig (L := L))
          (cubeShiftSite 0 η, ⟨(0, 1), by decide⟩) =
        Aperanton.LatticeGaugeModel4D.su2DiagI := by
    intro η h0 _
    have hs0 : (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 L)) η) 0 0 : ZMod L) = 1 := by
      simp [shiftSite4D, cubeShiftSite, h0]
    have hc0_ne : (cubeShiftSite (0 : Site4D (cube4 L)) η 0 : ZMod L) ≠ 1 := by
      have hc0 : (cubeShiftSite (0 : Site4D (cube4 L)) η 0 : ZMod L) = 0 := by
        simp [cubeShiftSite, h0]
      rw [hc0]
      exact h01_ne
    unfold plaquetteHolonomy4D su2DualWitnessConfig
    dsimp only
    simp only [show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 3 by decide, ↓reduceIte]
    split_ifs <;> first | contradiction | group
  have hplaq_23 : ∀ η : Fin 4 → Bool, η 2 = false → η 3 = false →
      plaquetteHolonomy4D (su2DualWitnessConfig (L := L))
          (cubeShiftSite 0 η, ⟨(2, 3), by decide⟩) =
        Aperanton.LatticeGaugeModel4D.su2DiagI := by
    intro η h2 _
    have hs2 : (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 L)) η) 2 2 : ZMod L) = 1 := by
      simp [shiftSite4D, cubeShiftSite, h2]
    have hc2_ne : (cubeShiftSite (0 : Site4D (cube4 L)) η 2 : ZMod L) ≠ 1 := by
      have hc2 : (cubeShiftSite (0 : Site4D (cube4 L)) η 2 : ZMod L) = 0 := by
        simp [cubeShiftSite, h2]
      rw [hc2]
      exact h01_ne
    unfold plaquetteHolonomy4D su2DualWitnessConfig
    dsimp only
    simp only [show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 1 by decide, ↓reduceIte]
    split_ifs <;> first | contradiction | group
  have hplaq_02 : ∀ η : Fin 4 → Bool, η 0 = false → η 2 = false →
      plaquetteHolonomy4D (su2DualWitnessConfig (L := L))
        (cubeShiftSite 0 η, ⟨(0, 2), by decide⟩) = 1 := by
    intro η _ _
    unfold plaquetteHolonomy4D su2DualWitnessConfig
    simp
  have hplaq_03 : ∀ η : Fin 4 → Bool, η 0 = false → η 3 = false →
      plaquetteHolonomy4D (su2DualWitnessConfig (L := L))
        (cubeShiftSite 0 η, ⟨(0, 3), by decide⟩) = 1 := by
    intro η _ _
    unfold plaquetteHolonomy4D su2DualWitnessConfig
    simp [shiftSite4D]
  have hplaq_12 : ∀ η : Fin 4 → Bool, η 1 = false → η 2 = false →
      plaquetteHolonomy4D (su2DualWitnessConfig (L := L))
        (cubeShiftSite 0 η, ⟨(1, 2), by decide⟩) = 1 := by
    intro η _ _
    unfold plaquetteHolonomy4D su2DualWitnessConfig
    simp [shiftSite4D]
  have hplaq_13 : ∀ η : Fin 4 → Bool, η 1 = false → η 3 = false →
      plaquetteHolonomy4D (su2DualWitnessConfig (L := L))
        (cubeShiftSite 0 η, ⟨(1, 3), by decide⟩) = 1 := by
    intro η _ _
    unfold plaquetteHolonomy4D su2DualWitnessConfig
    simp only [show (1 : Fin 4) = 1 from rfl, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) = 3 from rfl, ↓reduceIte, shiftSite4D,
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1)]
    by_cases hq1 : (cubeShiftSite (0 : Site4D (cube4 L)) η 0 : ZMod L) = 1 <;>
      by_cases hq3 : (cubeShiftSite (0 : Site4D (cube4 L)) η 2 : ZMod L) = 1 <;>
      simp only [hq1, hq3, ↓reduceIte] <;> group
  have hW_01 : ∀ ε : Fin 4 → Bool,
      orientedCornerPlaq (su2DualWitnessConfig (L := L)) 0 ε 0 1 =
        Aperanton.LatticeGaugeModel4D.su2DiagI :=
    orientedCornerPlaq_eq_of_const_comm _ 0 (by decide) _ hplaq_01 su2DualWitnessConfig_comm_diagI
  have hW_23 : ∀ ε : Fin 4 → Bool,
      orientedCornerPlaq (su2DualWitnessConfig (L := L)) 0 ε 2 3 =
        Aperanton.LatticeGaugeModel4D.su2DiagI :=
    orientedCornerPlaq_eq_of_const_comm _ 0 (by decide) _ hplaq_23 su2DualWitnessConfig_comm_diagI
  have hW_02 : ∀ ε : Fin 4 → Bool,
      orientedCornerPlaq (su2DualWitnessConfig (L := L)) 0 ε 0 2 = 1 :=
    orientedCornerPlaq_eq_one_of_flat_plane _ 0 (by decide) hplaq_02
  have hW_03 : ∀ ε : Fin 4 → Bool,
      orientedCornerPlaq (su2DualWitnessConfig (L := L)) 0 ε 0 3 = 1 :=
    orientedCornerPlaq_eq_one_of_flat_plane _ 0 (by decide) hplaq_03
  have hW_12 : ∀ ε : Fin 4 → Bool,
      orientedCornerPlaq (su2DualWitnessConfig (L := L)) 0 ε 1 2 = 1 :=
    orientedCornerPlaq_eq_one_of_flat_plane _ 0 (by decide) hplaq_12
  have hW_13 : ∀ ε : Fin 4 → Bool,
      orientedCornerPlaq (su2DualWitnessConfig (L := L)) 0 ε 1 3 = 1 :=
    orientedCornerPlaq_eq_one_of_flat_plane _ 0 (by decide) hplaq_13
  have hcorner : ∀ ε : Fin 4 → Bool,
      cornerDualDensity su2GaugeCarrier.wilsonPlaq (su2DualWitnessConfig (L := L)) 0 ε = 4 := by
    intro ε
    unfold cornerDualDensity
    rw [hW_01 ε, hW_23 ε, hW_02 ε, hW_13 ε, hW_03 ε, hW_12 ε,
      curvBilinear_su2DiagI_self, curvBilinear_one_left]
    ring
  have hval : plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq
      0 (su2DualWitnessConfig (L := L)) = 1 / 3 := by
    unfold plaqDualPseudoscalarField
    have hcard : Fintype.card (Fin 4 → Bool) = 16 := by decide
    simp_rw [hcorner, Finset.sum_const, Finset.card_univ, hcard, su2_wilsonPlaq_one]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Explicit `cube4 2` non-triviality corollary matching brief Item 1. -/
theorem plaqDualPseudoscalarField_su2_cube4_two_ne_zero :
    plaqDualPseudoscalarField su2GaugeCarrier.wilsonPlaq
      (0 : Site4D (cube4 2)) (su2DualWitnessConfig (L := 2)) ≠ 0 :=
  (plaqDualPseudoscalarField_su2DualWitnessConfig 2 le_rfl).2

/-- **Concrete `SU(2)` Anisotropic Link Configuration (`su2AnisoWitnessConfig`):**
    Sets the single timelike link `(0, 0)` to `su2NegOne = -I_2` and all other links to `1`. -/
def su2AnisoWitnessConfig {L : ℕ} (e : Link4D (cube4 L)) : SU2Group :=
  if (∀ μ : Fin 4, (e.1 μ : ZMod L) = 0) ∧ e.2 = 0 then
    Aperanton.ClayYangMillsDefs.su2NegOne
  else 1

/-- **EXACT `SU(2)` DIAGONAL STRESS-TENSOR WITNESS (`plaqStressTensorField_su2AnisoWitnessConfig`):**
    For every `L ≥ 2`, `T_{00}(0, su2AnisoWitnessConfig) = -3 / 4 ≠ 0` and
    `T_{11} = T_{22} = T_{33} = 1 / 4` (summing to `0`). -/
theorem plaqStressTensorField_su2AnisoWitnessConfig (L : ℕ) (hL : 2 ≤ L) :
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 0
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) = -3 / 4 ∧
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq 1 1
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) = 1 / 4 ∧
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq 2 2
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) = 1 / 4 ∧
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq 3 3
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) = 1 / 4 ∧
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 0
        (0 : Site4D (cube4 L)) (su2AnisoWitnessConfig (L := L)) ≠ 0 := by
  have h10_ne : (1 : ZMod L) ≠ 0 := (zmod_zero_ne_one hL).symm
  have hsh_ne0 : ∀ (η : Fin 4 → Bool) {b : Fin 4}, b ≠ 0 → η b = false →
      ¬ ∀ μ : Fin 4, (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 L)) η) b μ : ZMod L) = 0 := by
    intro η b _ hηb hall
    have hval : (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 L)) η) b b : ZMod L) = 0 := hall b
    simp only [shiftSite4D, Function.update_self, cubeShiftSite, Pi.zero_apply, hηb,
      Bool.false_eq_true, ↓reduceIte, zero_add] at hval
    exact h10_ne hval
  have hcs_eq0_iff : ∀ η : Fin 4 → Bool,
      (∀ μ : Fin 4, (cubeShiftSite (0 : Site4D (cube4 L)) η μ : ZMod L) = 0) ↔
        η = fun _ ↦ false := by
    intro η
    constructor
    · intro hall
      funext κ
      have hk : (cubeShiftSite (0 : Site4D (cube4 L)) η κ : ZMod L) = 0 := hall κ
      by_cases hη : η κ = true
      · simp only [cubeShiftSite, Pi.zero_apply, hη, ↓reduceIte, zero_add] at hk
        exact (h10_ne hk).elim
      · exact Bool.eq_false_iff.mpr hη
    · rintro rfl μ
      simp [cubeShiftSite]
  have havg_0b : ∀ {b : Fin 4} (hab : 0 < b),
      cubePlanePlaqAvg su2GaugeCarrier.wilsonPlaq 0 (su2AnisoWitnessConfig (L := L)) 0 b = 1 / 2 := by
    intro b hab
    have hb0 : b ≠ 0 := ne_of_gt hab
    rw [cubePlanePlaqAvg_eq_four_faces su2GaugeCarrier.wilsonPlaq
      su2GaugeCarrier.wilsonPlaq_conj 0 _ hab]
    let f0 : { η : Fin 4 → Bool // η 0 = false ∧ η b = false } :=
      ⟨fun _ ↦ false, ⟨rfl, rfl⟩⟩
    have hhol : ∀ f : { η : Fin 4 → Bool // η 0 = false ∧ η b = false },
        su2GaugeCarrier.wilsonPlaq
          (plaquetteHolonomy4D (su2AnisoWitnessConfig (L := L))
            (cubeShiftSite 0 f.1, ⟨(0, b), hab⟩)) =
          if f = f0 then -2 else 2 := by
      intro f
      have hf_eq_iff :
          (∀ μ : Fin 4, (cubeShiftSite (0 : Site4D (cube4 L)) f.1 μ : ZMod L) = 0) ↔ f = f0 :=
        (hcs_eq0_iff f.1).trans ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      have hne_sh := hsh_ne0 f.1 hb0 f.2.2
      unfold plaquetteHolonomy4D su2AnisoWitnessConfig
      simp only [show (0 : Fin 4) = 0 from rfl, hb0, and_true, and_false, ↓reduceIte, hne_sh]
      by_cases hf : f = f0
      · have hcs0 := hf_eq_iff.mpr hf
        simp only [hcs0, implies_true, ↓reduceIte]
        simp only [hf, ↓reduceIte, mul_one, inv_one, su2_wilsonPlaq_negOne]
      · have hcs_ne : ¬ ∀ μ : Fin 4, (cubeShiftSite (0 : Site4D (cube4 L)) f.1 μ : ZMod L) = 0 :=
          fun hc ↦ hf (hf_eq_iff.mp hc)
        simp only [hcs_ne, ↓reduceIte]
        simp only [hf, ↓reduceIte, mul_one, inv_one, su2_wilsonPlaq_one]
    have hcard : Fintype.card { η : Fin 4 → Bool // η 0 = false ∧ η b = false } = 4 := by
      fin_cases b <;> first | exact (lt_irrefl 0 hab).elim | decide
    have hsum : (∑ f : { η : Fin 4 → Bool // η 0 = false ∧ η b = false },
        su2GaugeCarrier.wilsonPlaq
          (plaquetteHolonomy4D (su2AnisoWitnessConfig (L := L))
            (cubeShiftSite 0 f.1, ⟨(0, b), hab⟩))) = 4 := by
      simp_rw [hhol]
      have hsplit : (∑ f : { η : Fin 4 → Bool // η 0 = false ∧ η b = false },
          (if f = f0 then (-2 : ℝ) else 2)) =
          ∑ f : { η : Fin 4 → Bool // η 0 = false ∧ η b = false },
            ((2 : ℝ) + if f = f0 then (-4 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : f = f0 <;> simp [hf] <;> norm_num
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      norm_num
    rw [hsum, su2_wilsonPlaq_one]
    norm_num
  have havg_sp : ∀ {a b : Fin 4} (ha : a ≠ 0) (hab : a < b),
      cubePlanePlaqAvg su2GaugeCarrier.wilsonPlaq 0 (su2AnisoWitnessConfig (L := L)) a b = 1 := by
    intro a b ha hab
    have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hab)
    rw [cubePlanePlaqAvg_eq_four_faces su2GaugeCarrier.wilsonPlaq
      su2GaugeCarrier.wilsonPlaq_conj 0 _ hab]
    have hhol : ∀ f : { η : Fin 4 → Bool // η a = false ∧ η b = false },
        su2GaugeCarrier.wilsonPlaq
          (plaquetteHolonomy4D (su2AnisoWitnessConfig (L := L))
             (cubeShiftSite 0 f.1, ⟨(a, b), hab⟩)) = 2 := by
      intro f
      unfold plaquetteHolonomy4D su2AnisoWitnessConfig
      simp [ha, hb0, su2_wilsonPlaq_one]
    have hcard : Fintype.card { η : Fin 4 → Bool // η a = false ∧ η b = false } = 4 := by
      clear hhol
      revert ha hab
      fin_cases a <;> fin_cases b <;> decide
    simp_rw [hhol, Finset.sum_const, Finset.card_univ, hcard, su2_wilsonPlaq_one]
    norm_num
  have hsym := cubePlanePlaqAvg_symm su2GaugeCarrier.wilsonPlaq
    su2GaugeCarrier.wilsonPlaq_inv 0 (su2AnisoWitnessConfig (L := L))
  have ha01 := havg_0b (by decide : (0 : Fin 4) < 1)
  have ha02 := havg_0b (by decide : (0 : Fin 4) < 2)
  have ha03 := havg_0b (by decide : (0 : Fin 4) < 3)
  have ha12 := havg_sp (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) < 2)
  have ha13 := havg_sp (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) < 3)
  have ha23 := havg_sp (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) < 3)
  have ht0 : plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 0 0
      (su2AnisoWitnessConfig (L := L)) = -3 / 4 := by
    unfold plaqStressTensorField
    simp only [↓reduceIte, Fin.sum_univ_four]
    simp only [cubePlanePlaqAvg_diag,
      hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2,
      ha01, ha02, ha03, ha12, ha13, ha23]
    norm_num
  have ht1 : plaqStressTensorField su2GaugeCarrier.wilsonPlaq 1 1 0
      (su2AnisoWitnessConfig (L := L)) = 1 / 4 := by
    unfold plaqStressTensorField
    simp only [↓reduceIte, Fin.sum_univ_four]
    simp only [cubePlanePlaqAvg_diag,
      hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2,
      ha01, ha02, ha03, ha12, ha13, ha23]
    norm_num
  have ht2 : plaqStressTensorField su2GaugeCarrier.wilsonPlaq 2 2 0
      (su2AnisoWitnessConfig (L := L)) = 1 / 4 := by
    unfold plaqStressTensorField
    simp only [↓reduceIte, Fin.sum_univ_four]
    simp only [cubePlanePlaqAvg_diag,
      hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2,
      ha01, ha02, ha03, ha12, ha13, ha23]
    norm_num
  have ht3 : plaqStressTensorField su2GaugeCarrier.wilsonPlaq 3 3 0
      (su2AnisoWitnessConfig (L := L)) = 1 / 4 := by
    unfold plaqStressTensorField
    simp only [↓reduceIte, Fin.sum_univ_four]
    simp only [cubePlanePlaqAvg_diag,
      hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2,
      ha01, ha02, ha03, ha12, ha13, ha23]
    norm_num
  exact ⟨ht0, ht1, ht2, ht3, by rw [ht0]; norm_num⟩

/-- **Concrete `SU(2)` Off-Diagonal Shear Link Configuration (`su2ShearWitnessConfig`):**
    Excites `(0, 2)` and `(1, 2)` planes coherently with `su2DiagI` so `T_{01}(0, U_shear) = 1 / 2 ≠ 0`. -/
def su2ShearWitnessConfig {L : ℕ} (e : Link4D (cube4 L)) : SU2Group :=
  if e.2 = 2 then
    (if (e.1 0 : ZMod L) = 1 then Aperanton.LatticeGaugeModel4D.su2DiagI else 1) *
      (if (e.1 1 : ZMod L) = 1 then Aperanton.LatticeGaugeModel4D.su2DiagI else 1)
  else 1

private lemma su2ShearWitnessConfig_comm_diagI {L : ℕ} (e : Link4D (cube4 L)) :
    (su2ShearWitnessConfig e)⁻¹ * Aperanton.LatticeGaugeModel4D.su2DiagI * su2ShearWitnessConfig e =
      Aperanton.LatticeGaugeModel4D.su2DiagI := by
  unfold su2ShearWitnessConfig
  split_ifs <;> group

/-- **EXACT `SU(2)` OFF-DIAGONAL STRESS-TENSOR WITNESS (`plaqStressTensorField_su2ShearWitnessConfig`):**
    For every `L ≥ 2`, `T_{01}(0, su2ShearWitnessConfig) = 1 / 2 ≠ 0`. -/
theorem plaqStressTensorField_su2ShearWitnessConfig (L : ℕ) (hL : 2 ≤ L) :
    plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 1
        (0 : Site4D (cube4 L)) (su2ShearWitnessConfig (L := L)) = 1 / 2 ∧
      plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 1
        (0 : Site4D (cube4 L)) (su2ShearWitnessConfig (L := L)) ≠ 0 := by
  have h01_ne : (0 : ZMod L) ≠ 1 := zmod_zero_ne_one hL
  have hplaq_02 : ∀ η : Fin 4 → Bool, η 0 = false → η 2 = false →
      plaquetteHolonomy4D (su2ShearWitnessConfig (L := L))
          (cubeShiftSite 0 η, ⟨(0, 2), by decide⟩) =
        Aperanton.LatticeGaugeModel4D.su2DiagI := by
    intro η h0 _
    have hs0 : (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 L)) η) 0 0 : ZMod L) = 1 := by
      simp [shiftSite4D, cubeShiftSite, h0]
    have hs1 : (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 L)) η) 0 1 : ZMod L) =
        (cubeShiftSite (0 : Site4D (cube4 L)) η 1 : ZMod L) := by
      simp [shiftSite4D]
    have hc0_ne : (cubeShiftSite (0 : Site4D (cube4 L)) η 0 : ZMod L) ≠ 1 := by
      have hc0 : (cubeShiftSite (0 : Site4D (cube4 L)) η 0 : ZMod L) = 0 := by
        simp [cubeShiftSite, h0]
      rw [hc0]
      exact h01_ne
    unfold plaquetteHolonomy4D su2ShearWitnessConfig
    dsimp only
    simp only [show (0 : Fin 4) ≠ 2 by decide, ↓reduceIte]
    split_ifs <;> (try rw [hs1] at *) <;> first | contradiction | group
  have hplaq_12 : ∀ η : Fin 4 → Bool, η 1 = false → η 2 = false →
      plaquetteHolonomy4D (su2ShearWitnessConfig (L := L))
          (cubeShiftSite 0 η, ⟨(1, 2), by decide⟩) =
        Aperanton.LatticeGaugeModel4D.su2DiagI := by
    intro η h1 _
    have hs1 : (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 L)) η) 1 1 : ZMod L) = 1 := by
      simp [shiftSite4D, cubeShiftSite, h1]
    have hs0 : (shiftSite4D (cubeShiftSite (0 : Site4D (cube4 L)) η) 1 0 : ZMod L) =
        (cubeShiftSite (0 : Site4D (cube4 L)) η 0 : ZMod L) := by
      simp [shiftSite4D]
    have hc1_ne : (cubeShiftSite (0 : Site4D (cube4 L)) η 1 : ZMod L) ≠ 1 := by
      have hc1 : (cubeShiftSite (0 : Site4D (cube4 L)) η 1 : ZMod L) = 0 := by
        simp [cubeShiftSite, h1]
      rw [hc1]
      exact h01_ne
    unfold plaquetteHolonomy4D su2ShearWitnessConfig
    dsimp only
    simp only [show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte]
    split_ifs <;> (try rw [hs0] at *) <;> first | contradiction | group
  have hplaq_03 : ∀ η : Fin 4 → Bool, η 0 = false → η 3 = false →
      plaquetteHolonomy4D (su2ShearWitnessConfig (L := L))
        (cubeShiftSite 0 η, ⟨(0, 3), by decide⟩) = 1 := by
    intro η _ _
    unfold plaquetteHolonomy4D su2ShearWitnessConfig
    simp
  have hW_02 : ∀ ε : Fin 4 → Bool,
      orientedCornerPlaq (su2ShearWitnessConfig (L := L)) 0 ε 0 2 =
        Aperanton.LatticeGaugeModel4D.su2DiagI :=
    orientedCornerPlaq_eq_of_const_comm _ 0 (by decide) _ hplaq_02 su2ShearWitnessConfig_comm_diagI
  have hW_12 : ∀ ε : Fin 4 → Bool,
      orientedCornerPlaq (su2ShearWitnessConfig (L := L)) 0 ε 1 2 =
        Aperanton.LatticeGaugeModel4D.su2DiagI :=
    orientedCornerPlaq_eq_of_const_comm _ 0 (by decide) _ hplaq_12 su2ShearWitnessConfig_comm_diagI
  have hW_03 : ∀ ε : Fin 4 → Bool,
      orientedCornerPlaq (su2ShearWitnessConfig (L := L)) 0 ε 0 3 = 1 :=
    orientedCornerPlaq_eq_one_of_flat_plane _ 0 (by decide) hplaq_03
  have hval : plaqStressTensorField su2GaugeCarrier.wilsonPlaq 0 1 0
      (su2ShearWitnessConfig (L := L)) = 1 / 2 := by
    unfold plaqStressTensorField
    simp only [show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte, Fin.sum_univ_four,
      orientedCornerPlaq_self, curvBilinear_one_left,
      curvBilinear_one_right _ su2GaugeCarrier.wilsonPlaq_inv]
    have hinner : ∀ ε : Fin 4 → Bool,
        (0 : ℝ) + 0 +
          curvBilinear su2GaugeCarrier.wilsonPlaq
            (orientedCornerPlaq (su2ShearWitnessConfig (L := L)) 0 ε 0 2)
            (orientedCornerPlaq (su2ShearWitnessConfig (L := L)) 0 ε 1 2) +
          curvBilinear su2GaugeCarrier.wilsonPlaq
            (orientedCornerPlaq (su2ShearWitnessConfig (L := L)) 0 ε 0 3)
            (orientedCornerPlaq (su2ShearWitnessConfig (L := L)) 0 ε 1 3) = 4 := by
      intro ε
      rw [hW_02 ε, hW_12 ε, hW_03 ε, curvBilinear_su2DiagI_self, curvBilinear_one_left]
      ring
    have hcard : Fintype.card (Fin 4 → Bool) = 16 := by decide
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard, su2_wilsonPlaq_one]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end

end Aperanton.GaugeCurvatureDualAndStress4D

#print axioms Aperanton.GaugeCurvatureDualAndStress4D.actCell_one
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.actCell_mul
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.actCell_inv_left
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.actCell_inv_right
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.actCell_ofPerm
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.actCell_reflAxis
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.actCellIso_sub_eq_actSite
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.cubeShiftSite_actCell_actCorner
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.signedPermDet_mul
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.toMatrix_det_eq_signedPermDet
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.cubeEdge_actConf
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.orientedCornerPlaq_actConf
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.s_orientedCornerPlaq_eq_plaquetteHolonomy4D
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_flat
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.abs_plaqDualPseudoscalarField_le
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.continuous_plaqDualPseudoscalarField
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_shift
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_gaugeTransform
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_gauge_inv
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_local
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.latticeFieldBlock_plaqDualPseudoscalar
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_actConf
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_actConfIso
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_reflAxis_neg
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_ofPerm
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqCubeCellField_actConfIso
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqCubeCellField_reflAxis_even
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_pseudoscalar_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_scalar_mul_pseudoscalar_actConfIso
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_scalar_mul_pseudoscalar_of_improper_stab
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_scalar_mul_pseudoscalar_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_scalar_mul_pseudoscalar_of_coord_eq
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_scalar_mul_pseudoscalar_same_site_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.b4_improper_stabilizer_threshold_nine
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_scalar_mul_pseudoscalar_all_sites_of_le_eight
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_scalar_mul_pseudoscalar_timeSlice_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_scalar_mul_pseudoscalar_torusSum_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.sum_cubePlanePlaqAvg_eq_twelve_plaqCubeCellField
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_flat
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.continuous_plaqStressTensorField
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_shift
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_gaugeTransform
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_gauge_inv
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_local
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.latticeFieldBlock_plaqStressTensor
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_symm
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.sum_diag_plaqStressTensorField_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_actConf
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_actConfIso
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_matrix_actConfIso
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_diag_stress_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_stress_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_scalar_mul_stress_same_site_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.ymExpect4D_pseudoscalar_mul_stress_same_site_eq_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_su2DualWitnessConfig
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqDualPseudoscalarField_su2_cube4_two_ne_zero
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_su2AnisoWitnessConfig
#print axioms Aperanton.GaugeCurvatureDualAndStress4D.plaqStressTensorField_su2ShearWitnessConfig
