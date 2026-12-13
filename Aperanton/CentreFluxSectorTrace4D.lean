/-
  Aperanton/CentreFluxSectorTrace4D.lean -- THE CENTRE TWIST INSIDE THE KERNEL'S TRACE: THE SECTORS
  OF THE ELECTRIC FLUX ARE TRACES OF BLOCKS OF THE TRANSFER MATRIX, AND THE FLUX IS UNDER THE DEFECT.

  The page: DOCS/III-THE-SLOPE-DEFECT-PLAN-AT-THE-DESK-THE-ENERGY-DEFECT-LEMMA-NEEDS-A-LEVEL-COUNT.md,
  the section staked on 2026-11-17 at 09:52 EST (commit 5a67c60ffb; cited as section 32 by the
  correction 32.0, commit 35e89f7575), nodes ST1 to ST8.

  THE OBSERVATION.  A slice mode of the kernel's polynomial model is a product, over the links of
  the slice, of products of matrix coefficients of the representation and of constants
  (`polyModeFn`).  If `R.ρ c = η • 1` with `η` real, then
  `polyModeFn γ (c * g) = modeSign η γ * polyModeFn γ g`: every slice mode is an eigenvector of the
  shift of the slice by a centre twist.  The twist of the time plaquettes of one time step is that
  shift applied to one of the two slices of the step, so it enters the trace formula as a diagonal
  matrix of signs.

  ST1.  `baseSign`, `modeSign`, `sliceSign`; `baseModeFn_scalar_mul`, `polyModeFn_scalar_mul`.
  ST2.  `sliceShift`; `measurePreserving_sliceShift`, `halfSpat3D_sliceShift`,
        `rawSliceFeat_sliceShift`, `avgSliceFeat_sliceShift`.
  ST3.  `gramSlice_sign` (an entry of the transfer matrix between two modes of different signs is
        zero) and `diagonal_sliceSign_mul_gramSlice` (the sign matrix commutes with it).
  ST4.  `twPolyPartition_eq_trace`: the truncated partition function twisted on the time step
        leaving the slice `0` is `tr (diagonal (sliceSign η) * gramSlice ^ L)`.
  ST5.  `tendsto_twPolyPartition`: the truncation tends to the twisted partition function.
  ST6.  `Zt_le_of_sign`: a twist of sign type does not raise the partition function, on EVERY
        time side.
  ST7.  `sectorWeight` (the weight of a slice mode in a sector is `0` or `1`),
        `polySector_eq_trace`, `sector_nonneg_of_sign` (every time side),
        `sector_double_le_sq` (the sector at the doubled time is under its square).
  ST8.  On the kernel's boxes: `neutral_defect_nonneg`, `log_one_add_fluxSum_le_swapDefect4D`
        (THE FLUX IS UNDER THE DEFECT), `fluxSum_le_of_cold`, `flux_bracket_le_swapDefect4D`.

  The technique is the kernel's own (the trace formula of `SliceInsertionTrace4D`, the positivity of
  the transfer matrix) with the classical observation that a centre twist is diagonal in a basis of
  matrix coefficients (`W = 0`).

  WHAT THIS IS NOT.  No ratio of sectors is shown small at a coupling above the kernel's cold
  range: ST8 bounds the flux by the defect and does not bound the defect.  Nothing is said of a
  twist whose central character on `R` is not real.  `(UNB)` is not proved.  The four-dimensional
  continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.CentreFluxBounds4D
import Aperanton.SliceInsertionTrace4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open Filter Topology MeasureTheory Matrix

namespace Aperanton.CentreFluxSectorTrace4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceInsertionTrace4D
open Aperanton.CentreFluxSwapSplit4D Aperanton.CentreFluxBounds4D

noncomputable section

/-! ## Part 1. The signs of the modes (ST1) -/

section Signs

/-- The sign of a base mode: `η` at a matrix coefficient, `1` at a constant. -/
def baseSign {d : ℕ} (η : ℝ) : BaseMode d → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => η

lemma baseSign_one {d : ℕ} (α : BaseMode d) : baseSign (1 : ℝ) α = 1 := by
  rcases α with _ | _ | _ <;> rfl

lemma baseSign_mul {d : ℕ} (η η' : ℝ) (α : BaseMode d) :
    baseSign (η * η') α = baseSign η α * baseSign η' α := by
  rcases α with _ | _ | _
  · show (1 : ℝ) = 1 * 1
    ring
  · show (1 : ℝ) = 1 * 1
    ring
  · rfl

lemma baseSign_mul_self {d : ℕ} {η : ℝ} (hη : η = 1 ∨ η = -1) (α : BaseMode d) :
    baseSign η α * baseSign η α = 1 := by
  rcases α with _ | _ | _
  · show (1 : ℝ) * 1 = 1
    ring
  · show (1 : ℝ) * 1 = 1
    ring
  · show η * η = 1
    rcases hη with h | h <;> rw [h] <;> ring

/-- The sign of a mode: the product of the signs of its factors. -/
def modeSign {d K : ℕ} (η : ℝ) (γ : PolyMode d K) : ℝ :=
  ∏ r : Fin γ.deg.1, baseSign η (γ.modes r)

lemma modeSign_one {d K : ℕ} (γ : PolyMode d K) : modeSign (1 : ℝ) γ = 1 :=
  Finset.prod_eq_one fun r _ ↦ baseSign_one _

lemma modeSign_mul {d K : ℕ} (η η' : ℝ) (γ : PolyMode d K) :
    modeSign (η * η') γ = modeSign η γ * modeSign η' γ := by
  unfold modeSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ baseSign_mul η η' _

lemma modeSign_mul_self {d K : ℕ} {η : ℝ} (hη : η = 1 ∨ η = -1) (γ : PolyMode d K) :
    modeSign η γ * modeSign η γ = 1 := by
  unfold modeSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun r _ ↦ baseSign_mul_self hη _

/-- **K-ST3**: the mode of degree one with one matrix coefficient has the sign `η`. -/
lemma modeSign_single {d K : ℕ} (hK : 1 < K + 1) (η : ℝ)
    (x : (Fin d × Fin d) ⊕ (Fin d × Fin d)) :
    modeSign η (⟨⟨1, hK⟩, fun _ ↦ Sum.inr (Sum.inr x)⟩ : PolyMode d K) = η := by
  unfold modeSign
  simp only [Fin.prod_univ_one]
  rfl

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- A base mode is an eigenvector of the left multiplication by an element that the
representation sends to a real scalar. -/
lemma baseModeFn_scalar_mul {d : ℕ} (R : ContUnitaryRep G d) {c : G} {η : ℝ}
    (hc : R.ρ c = ((η : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) (α : BaseMode d) (g : G) :
    baseModeFn G R α (c * g) = baseSign η α * baseModeFn G R α g := by
  have hρ : R.ρ (c * g) = ((η : ℝ) : ℂ) • R.ρ g := by
    rw [R.ρ_mul, hc, Matrix.smul_mul, Matrix.one_mul]
  rcases α with _ | _ | ij | ij
  · show (1 : ℝ) = 1 * 1
    ring
  · show (1 : ℝ) = 1 * 1
    ring
  · show (R.ρ (c * g) ij.1 ij.2).re = η * (R.ρ g ij.1 ij.2).re
    rw [hρ, Matrix.smul_apply, smul_eq_mul]
    simp [Complex.mul_re]
  · show (R.ρ (c * g) ij.1 ij.2).im = η * (R.ρ g ij.1 ij.2).im
    rw [hρ, Matrix.smul_apply, smul_eq_mul]
    simp [Complex.mul_im]

/-- **ST1**: a mode is an eigenvector, with its sign. -/
lemma polyModeFn_scalar_mul {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {c : G} {η : ℝ}
    (hc : R.ρ c = ((η : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) (γ : PolyMode d K) (g : G) :
    polyModeFn G R β γ (c * g) = modeSign η γ * polyModeFn G R β γ g := by
  unfold polyModeFn modeSign
  simp_rw [baseModeFn_scalar_mul G R hc]
  rw [Finset.prod_mul_distrib]
  ring

end Signs

/-! ## Part 2. The shift of a slice by a centre twist (ST2) -/

section Shift

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- The element a twist puts on a link of the slice: `z (b+1)` on the links `(x, b)` with
`x b = 0`, and `1` on the others. -/
def sheetElt (z : Fin 4 → G) (e : Link3D Ms) : G :=
  if e.1 e.2 = 0 then z (Fin.succ e.2) else 1

/-- The sign of a link of the slice. -/
def sheetSign (η : Fin 3 → ℝ) (e : Link3D Ms) : ℝ :=
  if e.1 e.2 = 0 then η e.2 else 1

/-- The shift of a slice by a twist. -/
def sliceShift (z : Fin 4 → G) (V : Link3D Ms → G) : Link3D Ms → G :=
  fun e ↦ sheetElt G z e * V e

/-- The sign of a slice mode. -/
def sliceSign {d K : ℕ} (η : Fin 3 → ℝ) (Γ : SliceMode Ms d K) : ℝ :=
  ∏ e : Link3D Ms, modeSign (sheetSign η e) (Γ e)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (Ms a)] in
lemma sheetElt_mem_center {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) (e : Link3D Ms) :
    sheetElt G z e ∈ Subgroup.center G := by
  unfold sheetElt
  split_ifs
  · exact hz e.2
  · exact Subgroup.one_mem _

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (Ms a)] in
lemma ρ_sheetElt {d : ℕ} (R : ContUnitaryRep G d) {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (e : Link3D Ms) :
    R.ρ (sheetElt G z e) = ((sheetSign η e : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  unfold sheetElt sheetSign
  split_ifs
  · exact hρ e.2
  · rw [R.ρ_one, Complex.ofReal_one, one_smul]

omit [∀ a, NeZero (Ms a)] in
lemma sheetSign_pm {η : Fin 3 → ℝ} (hη : ∀ b, η b = 1 ∨ η b = -1) (e : Link3D Ms) :
    sheetSign η e = 1 ∨ sheetSign η e = -1 := by
  unfold sheetSign
  split_ifs
  · exact hη e.2
  · exact Or.inl rfl

omit [∀ a, NeZero (Ms a)] in
lemma sheetSign_one (e : Link3D Ms) : sheetSign (fun _ ↦ (1 : ℝ)) e = 1 := by
  unfold sheetSign
  split_ifs <;> rfl

omit [∀ a, NeZero (Ms a)] in
lemma sheetSign_mul (η η' : Fin 3 → ℝ) (e : Link3D Ms) :
    sheetSign (fun b ↦ η b * η' b) e = sheetSign η e * sheetSign η' e := by
  unfold sheetSign
  split_ifs
  · rfl
  · ring

/-- **K-ST1**: at the trivial signs every slice mode has the sign `1`. -/
lemma sliceSign_one {d K : ℕ} (Γ : SliceMode Ms d K) :
    sliceSign (fun _ ↦ (1 : ℝ)) Γ = 1 := by
  unfold sliceSign
  refine Finset.prod_eq_one fun e _ ↦ ?_
  rw [sheetSign_one, modeSign_one]

lemma sliceSign_mul {d K : ℕ} (η η' : Fin 3 → ℝ) (Γ : SliceMode Ms d K) :
    sliceSign (fun b ↦ η b * η' b) Γ = sliceSign η Γ * sliceSign η' Γ := by
  unfold sliceSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [sheetSign_mul, modeSign_mul]

lemma sliceSign_mul_self {d K : ℕ} {η : Fin 3 → ℝ} (hη : ∀ b, η b = 1 ∨ η b = -1)
    (Γ : SliceMode Ms d K) : sliceSign η Γ * sliceSign η Γ = 1 := by
  unfold sliceSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun e _ ↦ modeSign_mul_self (sheetSign_pm hη e) _

lemma abs_sliceSign_le_one {d K : ℕ} {η : Fin 3 → ℝ} (hη : ∀ b, η b = 1 ∨ η b = -1)
    (Γ : SliceMode Ms d K) : |sliceSign η Γ| ≤ 1 := by
  have h := sliceSign_mul_self hη Γ
  have h2 : |sliceSign η Γ| * |sliceSign η Γ| = 1 := by rw [← abs_mul, h, abs_one]
  by_contra hlt
  push Not at hlt
  nlinarith [abs_nonneg (sliceSign η Γ)]

/-- **K-ST2**: the mode of degree zero on every link has the sign `1`. -/
lemma sliceSign_default {d K : ℕ} (η : Fin 3 → ℝ) :
    sliceSign η (fun _ ↦ default : SliceMode Ms d K) = 1 := by
  unfold sliceSign
  refine Finset.prod_eq_one fun e _ ↦ ?_
  show (∏ r : Fin (0 : ℕ), baseSign (sheetSign η e) ((default : PolyMode d K).modes r)) = 1
  exact Fin.prod_univ_zero _

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (Ms a)] in
lemma sheetElt_shift_of_ne (z : Fin 4 → G) (x : Site3D Ms) {a b : Fin 3} (hne : a ≠ b) :
    sheetElt G z ((shiftSite3D x b, a) : Link3D Ms) = sheetElt G z ((x, a) : Link3D Ms) := by
  show (if Function.update x b (x b + 1) a = 0 then z (Fin.succ a) else 1) =
    (if x a = 0 then z (Fin.succ a) else 1)
  rw [Function.update_of_ne hne]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (Ms a)] in
/-- The shift of a slice by a central twist does not change a spatial plaquette. -/
lemma plaquetteHolonomy3D_sliceShift {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) (V : Link3D Ms → G)
    (p : Plaquette3D Ms) :
    plaquetteHolonomy3D (sliceShift G z V) p = plaquetteHolonomy3D V p := by
  rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
  have hne : a ≠ b := ne_of_lt hab
  show sheetElt G z ((x, a) : Link3D Ms) * V (x, a) *
      (sheetElt G z ((shiftSite3D x a, b) : Link3D Ms) * V (shiftSite3D x a, b)) *
      (sheetElt G z ((shiftSite3D x b, a) : Link3D Ms) * V (shiftSite3D x b, a))⁻¹ *
      (sheetElt G z ((x, b) : Link3D Ms) * V (x, b))⁻¹ =
    V (x, a) * V (shiftSite3D x a, b) * (V (shiftSite3D x b, a))⁻¹ * (V (x, b))⁻¹
  rw [sheetElt_shift_of_ne G z x hne.symm, sheetElt_shift_of_ne G z x hne]
  have ha := sheetElt_mem_center G hz ((x, a) : Link3D Ms)
  have hb := sheetElt_mem_center G hz ((x, b) : Link3D Ms)
  rw [central_holonomy_identity hb ha hb]
  have hcomm : sheetElt G z ((x, a) : Link3D Ms) * sheetElt G z ((x, b) : Link3D Ms) *
      (sheetElt G z ((x, a) : Link3D Ms))⁻¹ * (sheetElt G z ((x, b) : Link3D Ms))⁻¹ = 1 := by
    rw [central_comm ha (sheetElt G z ((x, b) : Link3D Ms))]
    group
  rw [hcomm, one_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [∀ a, NeZero (Ms a)] in
/-- A gauge transformation commutes with the shift by a central twist. -/
lemma gauge3D_sliceShift {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (g : Site3D Ms → G) (V : Link3D Ms → G) :
    gauge3D g (sliceShift G z V) = sliceShift G z (gauge3D g V) := by
  funext e
  have hc := sheetElt_mem_center G hz e
  show g e.1 * (sheetElt G z e * V e) * (g (shiftSite3D e.1 e.2))⁻¹ =
    sheetElt G z e * (g e.1 * V e * (g (shiftSite3D e.1 e.2))⁻¹)
  rw [← mul_assoc (g e.1), ← central_comm hc (g e.1)]
  group

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma halfSpat3D_sliceShift {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) (V : Link3D Ms → G) :
    halfSpat3D G R β K (sliceShift G z V) = halfSpat3D G R β K V := by
  unfold halfSpat3D spatWeight3D
  simp_rw [plaquetteHolonomy3D_sliceShift G hz]

/-- **ST2**: a slice mode is an eigenvector of the shift, with its sign. -/
lemma rawSliceFeat_sliceShift {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {z : Fin 4 → G}
    {η : Fin 3 → ℝ} (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (Γ : SliceMode Ms d K) (V : Link3D Ms → G) :
    rawSliceFeat G R β Γ (sliceShift G z V) = sliceSign η Γ * rawSliceFeat G R β Γ V := by
  unfold rawSliceFeat sliceSign
  rw [halfSpat3D_sliceShift G R β K hz]
  have h : ∀ e : Link3D Ms, polyModeFn G R β (Γ e) (sliceShift G z V e) =
      modeSign (sheetSign η e) (Γ e) * polyModeFn G R β (Γ e) (V e) := fun e ↦
    polyModeFn_scalar_mul G R β (ρ_sheetElt G R hρ e) (Γ e) (V e)
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  ring

lemma avgSliceFeat_sliceShift {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {z : Fin 4 → G}
    {η : Fin 3 → ℝ} (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (Γ : SliceMode Ms d K) (V : Link3D Ms → G) :
    avgSliceFeat G R β Γ (sliceShift G z V) = sliceSign η Γ * avgSliceFeat G R β Γ V := by
  unfold avgSliceFeat
  simp_rw [gauge3D_sliceShift G hz, rawSliceFeat_sliceShift G R β hz hρ]
  rw [integral_const_mul]

omit [T2Space G] [SecondCountableTopology G] in
/-- The shift of a slice preserves its Haar measure. -/
lemma measurePreserving_sliceShift (z : Fin 4 → G) :
    MeasurePreserving (sliceShift G z : (Link3D Ms → G) → (Link3D Ms → G))
      (sliceHaar3D G Ms) (sliceHaar3D G Ms) := by
  have hf : ∀ e : Link3D Ms,
      MeasurePreserving (fun u : G ↦ sheetElt G z e * u) (probHaar G) (probHaar G) :=
    fun e ↦ ⟨measurable_const_mul _, probHaar_mul_left G _⟩
  exact MeasureTheory.measurePreserving_pi (fun _ : Link3D Ms ↦ probHaar G)
    (fun _ : Link3D Ms ↦ probHaar G) hf

end Shift

/-! ## Part 3. The transfer matrix in blocks (ST3) -/

section Blocks

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)]

/-- **ST3, THE BLOCKS**: an entry of the transfer matrix between two slice modes of different
signs is zero. -/
theorem gramSlice_sign {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {z : Fin 4 → G}
    {η : Fin 3 → ℝ} (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (Γ Δ : SliceMode Ms d K) :
    gramSlice G Ms R β Γ Δ = sliceSign η Γ * sliceSign η Δ * gramSlice G Ms R β Γ Δ := by
  have hmp := measurePreserving_sliceShift G (Ms := Ms) z
  have hcont : Continuous (fun V : Link3D Ms → G ↦
      avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V) :=
    (continuous_avgSliceFeat G R β Γ).mul (continuous_avgSliceFeat G R β Δ)
  have hmap := integral_map (μ := sliceHaar3D G Ms) hmp.measurable.aemeasurable
    (f := fun V : Link3D Ms → G ↦ avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V)
    (by rw [hmp.map_eq]; exact hcont.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  simp_rw [avgSliceFeat_sliceShift G R β hz hρ] at hmap
  show (∫ V : Link3D Ms → G, avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V
      ∂(sliceHaar3D G Ms)) =
    sliceSign η Γ * sliceSign η Δ *
      ∫ V : Link3D Ms → G, avgSliceFeat G R β Γ V * avgSliceFeat G R β Δ V ∂(sliceHaar3D G Ms)
  rw [← integral_const_mul]
  refine hmap.trans (integral_congr_ae (Filter.Eventually.of_forall fun V ↦ ?_))
  dsimp only
  ring

/-- The sign matrix commutes with the transfer matrix, entry by entry. -/
lemma sliceSign_mul_gramSlice {d K : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {z : Fin 4 → G}
    {η : Fin 3 → ℝ} (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ b, η b = 1 ∨ η b = -1) (Γ Δ : SliceMode Ms d K) :
    sliceSign η Γ * gramSlice G Ms R β Γ Δ = gramSlice G Ms R β Γ Δ * sliceSign η Δ := by
  have h := gramSlice_sign G R β hz hρ Γ Δ
  have hΓ := sliceSign_mul_self hη Γ
  calc sliceSign η Γ * gramSlice G Ms R β Γ Δ
      = sliceSign η Γ * (sliceSign η Γ * sliceSign η Δ * gramSlice G Ms R β Γ Δ) := by rw [← h]
    _ = (sliceSign η Γ * sliceSign η Γ) * (sliceSign η Δ * gramSlice G Ms R β Γ Δ) := by ring
    _ = gramSlice G Ms R β Γ Δ * sliceSign η Δ := by rw [hΓ]; ring

/-- **ST3**: the diagonal matrix of the signs commutes with the transfer matrix. -/
theorem diagonal_sliceSign_mul_gramSlice {d K : ℕ} [DecidableEq (SliceMode Ms d K)]
    (R : ContUnitaryRep G d) (β : ℝ) {z : Fin 4 → G}
    {η : Fin 3 → ℝ} (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ b, η b = 1 ∨ η b = -1) :
    Matrix.diagonal (sliceSign (Ms := Ms) (d := d) (K := K) η) * gramSlice G Ms R β (K := K) =
      gramSlice G Ms R β (K := K) * Matrix.diagonal (sliceSign (Ms := Ms) (d := d) (K := K) η) := by
  ext Γ Δ
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact sliceSign_mul_gramSlice G R β hz hρ hη Γ Δ

/-- The transfer matrix is positive semidefinite. -/
lemma gramSlice_posSemidef {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) : (gramSlice G Ms R β (K := K)).PosSemidef := by
  classical
  exact (gramSlice_isHermitian G Ms R β (K := K)).posSemidef_iff_eigenvalues_nonneg.mpr
    (fun i ↦ gramSlice_eigenvalues_nonneg G Ms R β i)

end Blocks

/-! ## Part 4. The twist inside the trace (ST4) -/

section TwistedTrace

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The polynomial Boltzmann weight twisted by a plaquette field. -/
def twPolyBoltzmann {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (K : ℕ) (ζ : Plaquette4D N → G) (U : Link4D N → G) : ℝ :=
  ∏ p : Plaquette4D N, wPoly G R β K (ζ p * plaquetteHolonomy4D U p)

lemma continuous_twPolyBoltzmann {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {d : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (ζ : Plaquette4D N → G) :
    Continuous (twPolyBoltzmann G R β K ζ : (Link4D N → G) → ℝ) := by
  unfold twPolyBoltzmann
  refine continuous_finsetProd Finset.univ fun p _ ↦ ?_
  exact (continuous_wPoly G R β K).comp
    (continuous_const.mul (continuous_plaquetteHolonomy4D G p))

/-- The truncated partition function twisted by a plaquette field. -/
def twPolyPartition {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) : ℝ :=
  ∫ U : Link4D N → G, twPolyBoltzmann G R β K ζ U ∂(linkHaar4D G N)

/-- The element a twist of the time step leaving the slice `0` puts on the time plaquette over a
link of the slice `t`. -/
def stepElt {L : ℕ} {Ms : Fin 3 → ℕ} (z : Fin 4 → G) (t : ZMod L) (e : Link3D Ms) : G :=
  if t = 0 ∧ e.1 e.2 = 0 then z (Fin.succ e.2) else 1

/-- The sign of the time plaquette over a link of the slice `t`. -/
def stepEta {L : ℕ} {Ms : Fin 3 → ℕ} (η : Fin 3 → ℝ) (t : ZMod L) (e : Link3D Ms) : ℝ :=
  if t = 0 ∧ e.1 e.2 = 0 then η e.2 else 1

/-- The sign weight of the time step `t` on a slice mode. -/
def stepSign {L : ℕ} {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} (η : Fin 3 → ℝ)
    (t : ZMod L) (Γ : SliceMode Ms d K) : ℝ :=
  if t = 0 then sliceSign η Γ else 1

lemma stepElt_mem_center {L : ℕ} {Ms : Fin 3 → ℕ} {z : Fin 4 → G}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G) (t : ZMod L) (e : Link3D Ms) :
    stepElt G z t e ∈ Subgroup.center G := by
  unfold stepElt
  split_ifs
  · exact hz e.2
  · exact Subgroup.one_mem _

lemma ρ_stepElt {L : ℕ} {Ms : Fin 3 → ℕ} {d : ℕ} (R : ContUnitaryRep G d) {z : Fin 4 → G}
    {η : Fin 3 → ℝ}
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (t : ZMod L) (e : Link3D Ms) :
    R.ρ (stepElt G z t e) = ((stepEta η t e : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  unfold stepElt stepEta
  split_ifs
  · exact hρ e.2
  · rw [R.ρ_one, Complex.ofReal_one, one_smul]

lemma prod_modeSign_stepEta {L : ℕ} {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    (η : Fin 3 → ℝ) (t : ZMod L) (Γ : SliceMode Ms d K) :
    ∏ e : Link3D Ms, modeSign (stepEta η t e) (Γ e) = stepSign η t Γ := by
  unfold stepSign
  split_ifs with ht
  · subst ht
    unfold sliceSign
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    unfold stepEta sheetSign
    simp
  · refine Finset.prod_eq_one fun e _ ↦ ?_
    have h1 : stepEta η t e = 1 := by
      unfold stepEta
      simp [ht]
    rw [h1, modeSign_one]

/-- The twisted polynomial Boltzmann weight in the slice variables: the weight of
`polyBoltzmann_sliceSplit` with the sign of the slice mode on the time step leaving the
slice `0`. -/
lemma twPolyBoltzmann_sliceSplit {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (T : ZMod L → Site3D Ms → G) (S : ZMod L → Link3D Ms → G) :
    twPolyBoltzmann G R β K (timeTwist 0 z) (sliceSplit G L Ms (T, S)) =
      ∏ t : ZMod L,
        (∑ Γ : SliceMode Ms d K, stepSign η t Γ *
          (rawSliceFeat G R β Γ (S (t + 1)) *
            rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t)))) := by
  unfold twPolyBoltzmann
  rw [← (plaqSplitEquiv L Ms).prod_comp]
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  have htemp : ∀ t : ZMod L,
      (∏ e : Link3D Ms,
        wPoly G R β K (timeTwist 0 z (plaqSplitEquiv L Ms (Sum.inl (t, e))) *
          plaquetteHolonomy4D (sliceSplit G L Ms (T, S))
            (plaqSplitEquiv L Ms (Sum.inl (t, e))))) =
      ∏ e : Link3D Ms, wPoly G R β K
        (stepElt G z t e * S (t + 1) e * (gauge3D (T t)⁻¹ (S t) e)⁻¹) := by
    intro t
    refine Finset.prod_congr rfl fun ⟨x, a⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inl, timeTwist_apply]
    have htw : (if (0 : Fin 4) = 0 ∧ consSite4D t x 0 = 0 ∧ consSite4D t x (Fin.succ a) = 0
        then z (Fin.succ a) else 1) = stepElt G z t ((x, a) : Link3D Ms) := by
      unfold stepElt
      by_cases ht : t = 0
      · by_cases hx : x a = 0
        · have h1 : (0 : Fin 4) = 0 ∧ consSite4D t x 0 = 0 ∧
              consSite4D t x (Fin.succ a) = 0 := ⟨rfl, ht, hx⟩
          have h2 : t = 0 ∧ ((x, a) : Link3D Ms).1 ((x, a) : Link3D Ms).2 = 0 := ⟨ht, hx⟩
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h1 : ¬ ((0 : Fin 4) = 0 ∧ consSite4D t x 0 = 0 ∧
              consSite4D t x (Fin.succ a) = 0) := fun h ↦ hx h.2.2
          have h2 : ¬ (t = 0 ∧ ((x, a) : Link3D Ms).1 ((x, a) : Link3D Ms).2 = 0) :=
            fun h ↦ hx h.2
          rw [ite_eq_right h1, ite_eq_right h2]
      · have h1 : ¬ ((0 : Fin 4) = 0 ∧ consSite4D t x 0 = 0 ∧
            consSite4D t x (Fin.succ a) = 0) := fun h ↦ ht h.2.1
        have h2 : ¬ (t = 0 ∧ ((x, a) : Link3D Ms).1 ((x, a) : Link3D Ms).2 = 0) :=
          fun h ↦ ht h.1
        rw [ite_eq_right h1, ite_eq_right h2]
    rw [htw]
    dsimp only [plaquetteHolonomy4D]
    rw [shiftSite4D_cons_zero, shiftSite4D_cons_succ,
      sliceSplit_zero, sliceSplit_succ, sliceSplit_zero, sliceSplit_succ]
    have hcc := stepElt_mem_center G hz t ((x, a) : Link3D Ms)
    have hgrp : stepElt G z t ((x, a) : Link3D Ms) *
          (T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹) =
        (T t x) * (stepElt G z t ((x, a) : Link3D Ms) * S (t + 1) (x, a) *
          (gauge3D (T t)⁻¹ (S t) (x, a))⁻¹) * (T t x)⁻¹ := by
      have h1 := central_comm hcc (T t x)
      calc stepElt G z t ((x, a) : Link3D Ms) *
            (T t x * S (t + 1) (x, a) * (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹)
          = (stepElt G z t ((x, a) : Link3D Ms) * T t x) * S (t + 1) (x, a) *
              (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ := by group
        _ = (T t x * stepElt G z t ((x, a) : Link3D Ms)) * S (t + 1) (x, a) *
              (T t (shiftSite3D x a))⁻¹ * (S t (x, a))⁻¹ := by rw [h1]
        _ = (T t x) * (stepElt G z t ((x, a) : Link3D Ms) * S (t + 1) (x, a) *
              (gauge3D (T t)⁻¹ (S t) (x, a))⁻¹) * (T t x)⁻¹ := by
            dsimp [gauge3D]
            group
    rw [hgrp, wPoly_conj]
  have hspat : ∀ t : ZMod L,
      (∏ p3 : Plaquette3D Ms,
        wPoly G R β K (timeTwist 0 z (plaqSplitEquiv L Ms (Sum.inr (t, p3))) *
          plaquetteHolonomy4D (sliceSplit G L Ms (T, S))
            (plaqSplitEquiv L Ms (Sum.inr (t, p3))))) =
      halfSpat3D G R β K (S t) * halfSpat3D G R β K (S t) := by
    intro t
    rw [halfSpat3D_sq G R hβ K (S t)]
    unfold spatWeight3D
    refine Finset.prod_congr rfl fun ⟨x, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ ?_
    rw [plaqSplitEquiv_inr, timeTwist_apply]
    simp only [Fin.succ_ne_zero, false_and, ite_false, one_mul]
    dsimp only [plaquetteHolonomy4D, plaquetteHolonomy3D]
    rw [shiftSite4D_cons_succ, shiftSite4D_cons_succ,
      sliceSplit_succ, sliceSplit_succ, sliceSplit_succ, sliceSplit_succ]
  simp_rw [htemp, hspat, Finset.prod_mul_distrib]
  have hshift_half : (∏ t : ZMod L, halfSpat3D G R β K (S t)) =
      ∏ t : ZMod L, halfSpat3D G R β K (S (t + 1)) := by
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
    rfl
  conv_lhs =>
    arg 2
    arg 1
    rw [hshift_half]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hinv_half : halfSpat3D G R β K (S t) =
      halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t)) :=
    (halfSpat3D_gauge3D G R β K (T t)⁻¹ (S t)).symm
  rw [hinv_half]
  have hpm : ∀ (e : Link3D Ms) (γ : PolyMode d K),
      polyModeFn G R β γ (stepElt G z t e * S (t + 1) e) =
        modeSign (stepEta η t e) γ * polyModeFn G R β γ (S (t + 1) e) := fun e γ ↦
    polyModeFn_scalar_mul G R β (ρ_stepElt G R hρ t e) γ (S (t + 1) e)
  simp_rw [wPoly_mul_inv_eq_sum G R hβ, hpm]
  calc (∏ e : Link3D Ms, ∑ γ : PolyMode d K,
          modeSign (stepEta η t e) γ * polyModeFn G R β γ (S (t + 1) e) *
            polyModeFn G R β γ (gauge3D (T t)⁻¹ (S t) e)) *
        (halfSpat3D G R β K (S (t + 1)) * halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t)))
      = (∑ Γ : SliceMode Ms d K, ∏ e : Link3D Ms,
          (modeSign (stepEta η t e) (Γ e) * polyModeFn G R β (Γ e) (S (t + 1) e) *
            polyModeFn G R β (Γ e) (gauge3D (T t)⁻¹ (S t) e))) *
        (halfSpat3D G R β K (S (t + 1)) * halfSpat3D G R β K (gauge3D (T t)⁻¹ (S t))) := by
          rw [Fintype.prod_sum]
    _ = ∑ Γ : SliceMode Ms d K, stepSign η t Γ *
          (rawSliceFeat G R β Γ (S (t + 1)) *
            rawSliceFeat G R β Γ (gauge3D (T t)⁻¹ (S t))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Γ _ ↦ ?_
          unfold rawSliceFeat
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_modeSign_stepEta]
          ring

/-- The integral over the time-like links of the twisted weight. -/
lemma integral_timelike_twPolyBoltzmann {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (S : ZMod L → Link3D Ms → G) :
    (∫ T : ZMod L → Site3D Ms → G,
      twPolyBoltzmann G R β K (timeTwist 0 z) (sliceSplit G L Ms (T, S))
      ∂(Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms)) =
    ∑ Γ : ZMod L → SliceMode Ms d K,
      ∏ t : ZMod L, (stepSign η (t - 1) (Γ (t - 1)) *
        (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t))) := by
  classical
  simp_rw [twPolyBoltzmann_sliceSplit G R hβ L Ms hz hρ _ S]
  have hcont_fac : ∀ t : ZMod L, Continuous (fun g : Site3D Ms → G ↦
      ∑ Γ : SliceMode Ms d K, stepSign η t Γ *
        (rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t)))) :=
    fun t ↦ continuous_finsetSum _ fun Γ _ ↦ continuous_const.mul
      (continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
        ((continuous_gauge3D_pair G).comp (continuous_inv.prodMk continuous_const))))
  rw [integral_fintype_pi_prod (siteHaar3D G Ms) _ hcont_fac]
  have hslice_int : ∀ t : ZMod L,
      (∫ g : Site3D Ms → G,
        (∑ Γ : SliceMode Ms d K, stepSign η t Γ *
          (rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t))))
        ∂(siteHaar3D G Ms)) =
      ∑ Γ : SliceMode Ms d K, stepSign η t Γ *
        (rawSliceFeat G R β Γ (S (t + 1)) * avgSliceFeat G R β Γ (S t)) := by
    intro t
    have hint_g : ∀ Γ : SliceMode Ms d K,
        Integrable (fun g : Site3D Ms → G ↦ stepSign η t Γ *
          (rawSliceFeat G R β Γ (S (t + 1)) * rawSliceFeat G R β Γ (gauge3D g⁻¹ (S t))))
          (siteHaar3D G Ms) := fun Γ ↦
      (continuous_const.mul (continuous_const.mul ((continuous_rawSliceFeat G R β Γ).comp
        ((continuous_gauge3D_pair G).comp
          (continuous_inv.prodMk continuous_const))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_g Γ)]
    refine Finset.sum_congr rfl fun Γ _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    congr 2
    let meInv : (Site3D Ms → G) ≃ᵐ (Site3D Ms → G) :=
      (Homeomorph.inv (Site3D Ms → G)).toMeasurableEquiv
    have hmpInv := measurePreserving_siteHaar3D_inv G (M := Ms)
    have hmap_eq : Measure.map meInv (siteHaar3D G Ms) = siteHaar3D G Ms := hmpInv.map_eq
    unfold avgSliceFeat
    conv_rhs => rw [← hmap_eq, meInv.measurableEmbedding.integral_map]
    rfl
  simp_rw [hslice_int]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  have hsplit : ∀ t : ZMod L, stepSign η t (Γ t) *
      (rawSliceFeat G R β (Γ t) (S (t + 1)) * avgSliceFeat G R β (Γ t) (S t)) =
      (stepSign η t (Γ t) * rawSliceFeat G R β (Γ t) (S (t + 1))) *
        avgSliceFeat G R β (Γ t) (S t) := fun t ↦ by ring
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  have hreidx : (∏ t : ZMod L, stepSign η t (Γ t) * rawSliceFeat G R β (Γ t) (S (t + 1))) =
      ∏ t : ZMod L, stepSign η (t - 1) (Γ (t - 1)) *
        rawSliceFeat G R β (Γ (t - 1)) (S t) := by
    rw [← Equiv.prod_comp (Equiv.subRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [hreidx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ by ring

/-- The ordered product of `m + 1` matrices from its first factor. -/
lemma chainProd_succ' {I : Type*} [Fintype I] [DecidableEq I] (M : ℕ → Matrix I I ℝ) :
    ∀ m : ℕ, chainProd M (m + 1) = M 0 * chainProd (fun k ↦ M (k + 1)) m
  | 0 => by simp [chainProd]
  | m + 1 => by
    rw [chainProd_succ M (m + 1), chainProd_succ' M m,
      chainProd_succ (fun k ↦ M (k + 1)) m, Matrix.mul_assoc]

/-- **ST4, THE TWIST INSIDE THE TRACE**: the truncated partition function twisted on the time
step leaving the slice `0` is the trace of the sign matrix times a power of the transfer
matrix. -/
theorem twPolyPartition_eq_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :
    twPolyPartition G R β K (cons4 L Ms) (timeTwist 0 z) =
      (Matrix.diagonal (sliceSign (Ms := Ms) (d := d) (K := K) η) *
        (gramSlice G Ms R β (K := K)) ^ L).trace := by
  let μT : Measure (ZMod L → Site3D Ms → G) := Measure.pi fun _ : ZMod L ↦ siteHaar3D G Ms
  let μS : Measure (ZMod L → Link3D Ms → G) := Measure.pi fun _ : ZMod L ↦ sliceHaar3D G Ms
  have : IsProbabilityMeasure μT := by dsimp [μT]; infer_instance
  have : IsProbabilityMeasure μS := by dsimp [μS]; infer_instance
  let F : (ZMod L → Site3D Ms → G) × (ZMod L → Link3D Ms → G) → ℝ := fun p ↦
    twPolyBoltzmann G R β K (timeTwist 0 z) (sliceSplit G L Ms p)
  have hmp := measurePreserving_sliceSplit G L Ms
  have e0 : twPolyPartition G R β K (cons4 L Ms) (timeTwist 0 z) = ∫ p, F p ∂(μT.prod μS) := by
    unfold twPolyPartition
    rw [← hmp.map_eq, (sliceSplit G L Ms).measurableEmbedding.integral_map]
  have hFcont : Continuous F :=
    (continuous_twPolyBoltzmann G R β K _).comp (continuous_sliceSplit G L Ms)
  have hFint : Integrable F (μT.prod μS) :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : ∫ p, F p ∂(μT.prod μS) = ∫ S, ∫ T, F (T, S) ∂μT ∂μS :=
    MeasureTheory.integral_prod_symm F hFint
  have e2 : (fun S : ZMod L → Link3D Ms → G ↦ ∫ T, F (T, S) ∂μT) =
      fun S ↦ ∑ Γ : ZMod L → SliceMode Ms d K,
        ∏ t : ZMod L, (stepSign η (t - 1) (Γ (t - 1)) *
          (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t))) := by
    funext S
    exact integral_timelike_twPolyBoltzmann G R hβ L Ms hz hρ S
  rw [e0, e1, e2]
  have hint_S : ∀ Γ : ZMod L → SliceMode Ms d K,
      Integrable (fun S : ZMod L → Link3D Ms → G ↦
        ∏ t : ZMod L, (stepSign η (t - 1) (Γ (t - 1)) *
          (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t)))) μS :=
    fun Γ ↦
    (continuous_finsetProd _ fun t _ ↦ continuous_const.mul
      (((continuous_rawSliceFeat G R β (Γ (t - 1))).comp (continuous_apply t)).mul
        ((continuous_avgSliceFeat G R β (Γ t)).comp
          (continuous_apply t)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun Γ _ ↦ hint_S Γ)]
  have hS_eval : ∀ Γ : ZMod L → SliceMode Ms d K,
      (∫ S : ZMod L → Link3D Ms → G,
        (∏ t : ZMod L, (stepSign η (t - 1) (Γ (t - 1)) *
          (rawSliceFeat G R β (Γ (t - 1)) (S t) * avgSliceFeat G R β (Γ t) (S t)))) ∂μS) =
      ∏ t : ZMod L,
        (Matrix.diagonal (stepSign (Ms := Ms) (d := d) (K := K) η t) *
          gramSlice G Ms R β (K := K)) (Γ t) (Γ (t + 1)) := by
    intro Γ
    rw [integral_fintype_pi_prod (sliceHaar3D G Ms)
      (fun t V ↦ stepSign η (t - 1) (Γ (t - 1)) *
        (rawSliceFeat G R β (Γ (t - 1)) V * avgSliceFeat G R β (Γ t) V))
      (fun t ↦ continuous_const.mul ((continuous_rawSliceFeat G R β (Γ (t - 1))).mul
        (continuous_avgSliceFeat G R β (Γ t))))]
    simp_rw [integral_const_mul, integral_raw_mul_avg_eq_gramSlice G Ms R β]
    rw [← Equiv.prod_comp (Equiv.addRight (1 : ZMod L))]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp
    rw [add_sub_cancel_right, Matrix.diagonal_mul]
  simp_rw [hS_eval]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  rw [cycleSum_eq_trace_chainProd
    (fun t : ZMod (m + 1) ↦ Matrix.diagonal (stepSign (Ms := Ms) (d := d) (K := K) η t) *
      gramSlice G Ms R β (K := K))]
  rw [chainProd_succ']
  beta_reduce
  have h0 : Matrix.diagonal (stepSign (Ms := Ms) (d := d) (K := K) η
      (((0 : ℕ) : ZMod (m + 1)))) =
      Matrix.diagonal (sliceSign (Ms := Ms) (d := d) (K := K) η) := by
    have hfun : stepSign (Ms := Ms) (d := d) (K := K) η (((0 : ℕ) : ZMod (m + 1))) =
        sliceSign (Ms := Ms) (d := d) (K := K) η := by
      funext Γ
      unfold stepSign
      simp
    rw [hfun]
  have hrest : chainProd (fun k : ℕ ↦ Matrix.diagonal
        (stepSign (Ms := Ms) (d := d) (K := K) η (((k + 1 : ℕ)) : ZMod (m + 1))) *
        gramSlice G Ms R β (K := K)) m =
      (gramSlice G Ms R β (K := K)) ^ m := by
    rw [← chainProd_const]
    apply chainProd_congr
    intro j hj
    have hne : (((j + 1 : ℕ)) : ZMod (m + 1)) ≠ 0 := by
      intro h0'
      have hdvd := (ZMod.natCast_eq_zero_iff (j + 1) (m + 1)).mp h0'
      have := Nat.le_of_dvd (Nat.succ_pos j) hdvd
      omega
    have hone : stepSign (Ms := Ms) (d := d) (K := K) η (((j + 1 : ℕ)) : ZMod (m + 1)) =
        fun _ ↦ 1 := by
      funext Γ
      unfold stepSign
      rw [ite_eq_right hne]
    rw [hone, Matrix.diagonal_one, Matrix.one_mul]
  rw [h0, hrest, Matrix.mul_assoc, ← pow_succ']

end TwistedTrace

/-! ## Part 5. The limit of the truncation (ST5) -/

section Limit

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **ST5**: the truncated twisted partition function tends to the twisted partition function,
with the factor of the shift of the plaquette function. -/
lemma tendsto_twPolyPartition {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (ζ : Plaquette4D N → G) :
    Tendsto (fun K : ℕ ↦ twPolyPartition G R β K N ζ) atTop
      (𝓝 (Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
        twPartition G (charPlaq G R) β N ζ)) := by
  set B : ℝ := (Real.exp (β * (2 * (d : ℝ) + 1))) ^ (Fintype.card (Plaquette4D N))
  have hmeas : ∀ K : ℕ, AEStronglyMeasurable
      (twPolyBoltzmann G R β K ζ : (Link4D N → G) → ℝ) (linkHaar4D G N) := fun K ↦
    (continuous_twPolyBoltzmann G R β K ζ).aestronglyMeasurable
  have hbound : ∀ K : ℕ, ∀ᵐ U ∂(linkHaar4D G N), ‖twPolyBoltzmann G R β K ζ U‖ ≤ B := by
    intro K
    refine Filter.Eventually.of_forall fun U ↦ ?_
    have hnn : 0 ≤ twPolyBoltzmann G R β K ζ U :=
      Finset.prod_nonneg fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1
    rw [Real.norm_of_nonneg hnn]
    calc twPolyBoltzmann G R β K ζ U
        ≤ ∏ _p : Plaquette4D N, Real.exp (β * (2 * (d : ℝ) + 1)) :=
          prod_le_prod_real Finset.univ
            (fun p ↦ wPoly G R β K (ζ p * plaquetteHolonomy4D U p))
            (fun _ ↦ Real.exp (β * (2 * (d : ℝ) + 1)))
            (fun p _ ↦ le_trans zero_le_one (wPoly_bounds G R hβ K _).1)
            (fun p _ ↦ (wPoly_bounds G R hβ K _).2)
      _ = B := by simp [B]
  have hlim_pt : ∀ᵐ U ∂(linkHaar4D G N),
      Tendsto (fun K : ℕ ↦ twPolyBoltzmann G R β K ζ U) atTop
        (𝓝 (Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
          twBoltzmann (charPlaq G R) β ζ U)) := by
    refine Filter.Eventually.of_forall fun U ↦ ?_
    have hprod := tendsto_finsetProd (Finset.univ : Finset (Plaquette4D N))
      (fun p _ ↦ tendsto_wPoly G R β (ζ p * plaquetteHolonomy4D U p))
    have heq : (∏ p : Plaquette4D N,
        Real.exp (β * shiftedChar G R (ζ p * plaquetteHolonomy4D U p))) =
        Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
          twBoltzmann (charPlaq G R) β ζ U := by
      rw [← Real.exp_sum]
      unfold twBoltzmann shiftedChar
      rw [← Real.exp_add]
      congr 1
      have hlin : (∑ p : Plaquette4D N,
          β * ((d : ℝ) + 1 + charPlaq G R (ζ p * plaquetteHolonomy4D U p))) =
          (∑ _p : Plaquette4D N, β * ((d : ℝ) + 1)) +
            β * ∑ p : Plaquette4D N, charPlaq G R (ζ p * plaquetteHolonomy4D U p) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hlin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rwa [heq] at hprod
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    hmeas (integrable_const B) hbound hlim_pt
  simpa [twPolyPartition, twPartition, integral_const_mul] using hdom

end Limit

/-! ## Part 6. Every time side (ST6) and the sectors as traces of blocks (ST7) -/

section Matrices

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma trace_diagonal_mul (w : I → ℝ) (A : Matrix I I ℝ) :
    (Matrix.diagonal w * A).trace = ∑ i, w i * A i i := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]

omit [DecidableEq I] in
/-- The trace of the square of a positive semidefinite matrix is at most the square of its
trace. -/
lemma trace_mul_self_le_sq_trace {B : Matrix I I ℝ} (hB : B.PosSemidef) :
    (B * B).trace ≤ B.trace ^ 2 := by
  classical
  have hH := hB.isHermitian
  have h2 := Aperanton.trace_pow_eq_sum_eigenvalues_pow B hH 2
  have h1 := Aperanton.trace_pow_eq_sum_eigenvalues_pow B hH 1
  rw [pow_two] at h2
  simp only [pow_one] at h1
  rw [h2, h1]
  exact SwapDefectSpine.sum_sq_le_sq_sum Finset.univ hH.eigenvalues
    (fun i _ ↦ hB.eigenvalues_nonneg i)

/-- A power of a block: for an idempotent diagonal matrix that commutes with `A`. -/
lemma diagonal_mul_pow_of_commute {w : I → ℝ} {A : Matrix I I ℝ}
    (hw : ∀ i, w i * w i = w i)
    (hc : Matrix.diagonal w * A = A * Matrix.diagonal w) :
    ∀ n : ℕ, (Matrix.diagonal w * A) ^ (n + 1) = Matrix.diagonal w * A ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have hD : Matrix.diagonal w * Matrix.diagonal w = Matrix.diagonal w := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact hw i
    have hcomm : Commute (Matrix.diagonal w) A := hc
    have hpow : Matrix.diagonal w * A ^ (n + 1) = A ^ (n + 1) * Matrix.diagonal w :=
      (hcomm.pow_right (n + 1)).eq
    calc (Matrix.diagonal w * A) ^ (n + 1 + 1)
        = (Matrix.diagonal w * A) ^ (n + 1) * (Matrix.diagonal w * A) := pow_succ _ _
      _ = (Matrix.diagonal w * A ^ (n + 1)) * (Matrix.diagonal w * A) := by
          rw [diagonal_mul_pow_of_commute hw hc n]
      _ = Matrix.diagonal w * (A ^ (n + 1) * Matrix.diagonal w) * A := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal w * (Matrix.diagonal w * A ^ (n + 1)) * A := by rw [hpow]
      _ = (Matrix.diagonal w * Matrix.diagonal w) * (A ^ (n + 1) * A) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal w * A ^ (n + 1 + 1) := by rw [hD, ← pow_succ]

/-- A block of a positive semidefinite matrix is positive semidefinite. -/
lemma posSemidef_diagonal_mul {w : I → ℝ} {A : Matrix I I ℝ} (hA : A.PosSemidef)
    (hw : ∀ i, w i * w i = w i)
    (hc : Matrix.diagonal w * A = A * Matrix.diagonal w) :
    (Matrix.diagonal w * A).PosSemidef := by
  have hD : Matrix.diagonal w * Matrix.diagonal w = Matrix.diagonal w := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact hw i
  have hstar : star w = w := by
    funext i
    simp
  have h : Matrix.diagonal w * A = Matrix.diagonal w * A * (Matrix.diagonal w)ᴴ := by
    rw [Matrix.diagonal_conjTranspose, hstar, Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hD]
  rw [h]
  exact hA.mul_mul_conjTranspose_same _

/-- **THE DOUBLING OF A BLOCK**: the trace of a block at the doubled power is at most the square
of its trace. -/
lemma trace_diagonal_mul_pow_double_le {w : I → ℝ} {A : Matrix I I ℝ} (hA : A.PosSemidef)
    (hw : ∀ i, w i * w i = w i)
    (hc : Matrix.diagonal w * A = A * Matrix.diagonal w) (n : ℕ) :
    (Matrix.diagonal w * A ^ (2 * (n + 1))).trace ≤
      ((Matrix.diagonal w * A ^ (n + 1)).trace) ^ 2 := by
  have hpsd : (Matrix.diagonal w * A).PosSemidef := posSemidef_diagonal_mul hA hw hc
  have h1 := diagonal_mul_pow_of_commute hw hc n
  have h2 : (Matrix.diagonal w * A) ^ (2 * (n + 1)) =
      Matrix.diagonal w * A ^ (2 * (n + 1)) := by
    have h := diagonal_mul_pow_of_commute hw hc (2 * n + 1)
    have h2m : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    rwa [h2m] at h
  rw [← h1, ← h2, two_mul, pow_add]
  exact trace_mul_self_le_sq_trace (hpsd.pow (n + 1))

end Matrices

section EverySide

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

lemma polyPartition4D_eq_trace_pow_side {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] :
    polyPartition4D G R β K (cons4 L Ms) = ((gramSlice G Ms R β (K := K)) ^ L).trace := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  exact polyPartition4D_eq_trace_pow G R hβ m Ms

/-- The truncated twisted partition function is under the truncated partition function, on
every time side. -/
lemma twPolyPartition_le_polyPartition4D {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ b, η b = 1 ∨ η b = -1) :
    twPolyPartition G R β K (cons4 L Ms) (timeTwist 0 z) ≤
      polyPartition4D G R β K (cons4 L Ms) := by
  classical
  rw [twPolyPartition_eq_trace G R hβ L Ms hz hρ, polyPartition4D_eq_trace_pow_side G R hβ L Ms,
    trace_diagonal_mul]
  unfold Matrix.trace
  refine Finset.sum_le_sum fun Γ _ ↦ ?_
  rw [Matrix.diag_apply]
  have hd : 0 ≤ ((gramSlice G Ms R β (K := K)) ^ L) Γ Γ :=
    ((gramSlice_posSemidef G R β).pow L).diag_nonneg
  have hs : sliceSign η Γ ≤ 1 := (abs_le.mp (abs_sliceSign_le_one hη Γ)).2
  calc sliceSign η Γ * ((gramSlice G Ms R β (K := K)) ^ L) Γ Γ
      ≤ 1 * ((gramSlice G Ms R β (K := K)) ^ L) Γ Γ := mul_le_mul_of_nonneg_right hs hd
    _ = ((gramSlice G Ms R β (K := K)) ^ L) Γ Γ := one_mul _

/-- **ST6, EVERY TIME SIDE**: a twist of sign type does not raise the partition function, at
every coupling `β ≥ 0` and every time side. -/
theorem Zt_le_of_sign {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)] {z : Fin 4 → G} {η : Fin 3 → ℝ}
    (hz : ∀ b : Fin 3, z (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ b : Fin 3, R.ρ (z (Fin.succ b)) = ((η b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ b, η b = 1 ∨ η b = -1) :
    Zt G (charPlaq G R) β (cons4 L Ms) z ≤
      wilsonPartition4D G (charPlaq G R) β (cons4 L Ms) := by
  have h1 := tendsto_twPolyPartition G R hβ (cons4 L Ms) (timeTwist 0 z)
  have h2 := tendsto_polyPartition4D G R hβ (cons4 L Ms)
  have hle := le_of_tendsto_of_tendsto' h1 h2
    (fun K ↦ twPolyPartition_le_polyPartition4D G R (K := K) hβ L Ms hz hρ hη)
  exact le_of_mul_le_mul_left hle (Real.exp_pos _)

end EverySide

section SectorTrace

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The weight of a slice mode in the sector of the character `ψ`. -/
def sectorWeight {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} (η : A → Fin 3 → ℝ)
    (ψ : AddChar A ℂ) (Γ : SliceMode Ms d K) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re * sliceSign (η a) Γ

/-- The truncated sector of the character `ψ`. -/
def polySector {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K : ℕ) (N : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (ψ : AddChar A ℂ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ *
    ∑ a : A, (ψ a).re * twPolyPartition G R β K N (timeTwist 0 (τ a))

omit [Fintype A] in
lemma eta_zero {η : A → Fin 3 → ℝ} (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (b : Fin 3) : η 0 b = 1 := by
  have h := hmul 0 0 b
  rw [add_zero] at h
  rcases hη 0 b with h1 | h1
  · exact h1
  · rw [h1] at h
    norm_num at h

omit [Fintype A] in
lemma sliceSign_add {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} {η : A → Fin 3 → ℝ}
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (a a' : A) (Γ : SliceMode Ms d K) :
    sliceSign (η (a + a')) Γ = sliceSign (η a) Γ * sliceSign (η a') Γ := by
  rw [← sliceSign_mul]
  congr 1
  funext b
  exact hmul a a' b

omit [Fintype A] in
lemma sliceSign_zero {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} {η : A → Fin 3 → ℝ}
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (Γ : SliceMode Ms d K) :
    sliceSign (η 0) Γ = 1 := by
  have h : η 0 = fun _ ↦ (1 : ℝ) := funext fun b ↦ eta_zero hη hmul b
  rw [h, sliceSign_one]

/-- The character of the signs of a slice mode. -/
def signChar {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} (η : A → Fin 3 → ℝ)
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (Γ : SliceMode Ms d K) : AddChar A ℂ where
  toFun a := ((sliceSign (η a) Γ : ℝ) : ℂ)
  map_zero_eq_one' := by rw [sliceSign_zero hη hmul, Complex.ofReal_one]
  map_add_eq_mul' a a' := by rw [sliceSign_add hmul, Complex.ofReal_mul]

open Classical in
/-- **ST7**: the weight of a slice mode in a sector is `1` or `0`. -/
lemma sectorWeight_eq {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} {η : A → Fin 3 → ℝ}
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ)
    (Γ : SliceMode Ms d K) :
    sectorWeight η ψ Γ = if ψ + signChar η hη hmul Γ = 0 then 1 else 0 := by
  have hsum : (∑ a : A, (ψ a).re * sliceSign (η a) Γ) =
      (∑ a : A, (ψ + signChar η hη hmul Γ) a).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [AddChar.add_apply]
    show (ψ a).re * sliceSign (η a) Γ = (ψ a * ((sliceSign (η a) Γ : ℝ) : ℂ)).re
    simp [Complex.mul_re]
  unfold sectorWeight
  rw [hsum, AddChar.sum_eq_ite]
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs with h
  · simp [hcard]
  · simp

lemma sectorWeight_nonneg {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ} {η : A → Fin 3 → ℝ}
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ)
    (Γ : SliceMode Ms d K) : 0 ≤ sectorWeight η ψ Γ := by
  classical
  rw [sectorWeight_eq hη hmul]
  split_ifs <;> norm_num

lemma sectorWeight_mul_self {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    {η : A → Fin 3 → ℝ} (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ)
    (Γ : SliceMode Ms d K) : sectorWeight η ψ Γ * sectorWeight η ψ Γ = sectorWeight η ψ Γ := by
  classical
  rw [sectorWeight_eq hη hmul]
  split_ifs <;> norm_num

/-- The weight of a sector commutes with the transfer matrix, entry by entry. -/
lemma sectorWeight_mul_gramSlice {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {d K : ℕ}
    (R : ContUnitaryRep G d) (β : ℝ) {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1) (ψ : AddChar A ℂ) (Γ Δ : SliceMode Ms d K) :
    sectorWeight η ψ Γ * gramSlice G Ms R β Γ Δ =
      gramSlice G Ms R β Γ Δ * sectorWeight η ψ Δ := by
  have hL : sectorWeight η ψ Γ * gramSlice G Ms R β Γ Δ =
      (Fintype.card A : ℝ)⁻¹ *
        ∑ a : A, (ψ a).re * (sliceSign (η a) Γ * gramSlice G Ms R β Γ Δ) := by
    unfold sectorWeight
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ mul_assoc _ _ _
  have hR : gramSlice G Ms R β Γ Δ * sectorWeight η ψ Δ =
      (Fintype.card A : ℝ)⁻¹ *
        ∑ a : A, (ψ a).re * (gramSlice G Ms R β Γ Δ * sliceSign (η a) Δ) := by
    unfold sectorWeight
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ mul_left_comm _ _ _
  rw [hL, hR]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sliceSign_mul_gramSlice G R β (hτc a) (hρ a) (hη a) Γ Δ]

/-- **ST7, THE SECTORS ARE TRACES**: the truncated sector is the trace of its weight times a
power of the transfer matrix. -/
lemma polySector_eq_trace {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    [DecidableEq (SliceMode Ms d K)] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (ψ : AddChar A ℂ) :
    polySector G R β K (cons4 L Ms) τ ψ =
      (Matrix.diagonal (sectorWeight (Ms := Ms) (d := d) (K := K) η ψ) *
        (gramSlice G Ms R β (K := K)) ^ L).trace := by
  unfold polySector
  have h : ∀ a : A, twPolyPartition G R β K (cons4 L Ms) (timeTwist 0 (τ a)) =
      ∑ Γ : SliceMode Ms d K,
        sliceSign (η a) Γ * ((gramSlice G Ms R β (K := K)) ^ L) Γ Γ := fun a ↦ by
    rw [twPolyPartition_eq_trace G R hβ L Ms (hτc a) (hρ a), trace_diagonal_mul]
  simp_rw [h]
  rw [trace_diagonal_mul]
  calc (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re *
          ∑ Γ : SliceMode Ms d K, sliceSign (η a) Γ * ((gramSlice G Ms R β (K := K)) ^ L) Γ Γ
      = (Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∑ Γ : SliceMode Ms d K,
          (ψ a).re * sliceSign (η a) Γ * ((gramSlice G Ms R β (K := K)) ^ L) Γ Γ := by
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Γ _ ↦ (mul_assoc _ _ _).symm
    _ = (Fintype.card A : ℝ)⁻¹ * ∑ Γ : SliceMode Ms d K, ∑ a : A,
          (ψ a).re * sliceSign (η a) Γ * ((gramSlice G Ms R β (K := K)) ^ L) Γ Γ := by
        rw [Finset.sum_comm]
    _ = ∑ Γ : SliceMode Ms d K, sectorWeight η ψ Γ *
          ((gramSlice G Ms R β (K := K)) ^ L) Γ Γ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Γ _ ↦ ?_
        unfold sectorWeight
        rw [mul_assoc, Finset.sum_mul]

/-- The truncated sector is not negative, on every time side. -/
lemma polySector_nonneg {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    0 ≤ polySector G R β K (cons4 L Ms) τ ψ := by
  classical
  rw [polySector_eq_trace G R hβ L Ms hτc hρ ψ, trace_diagonal_mul]
  refine Finset.sum_nonneg fun Γ _ ↦ mul_nonneg (sectorWeight_nonneg hη hmul ψ Γ) ?_
  exact ((gramSlice_posSemidef G R β).pow L).diag_nonneg

/-- The truncated sector at the doubled time is at most its square. -/
lemma polySector_double_le_sq {d K : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    polySector G R β K (cons4 L2 Ms) τ ψ ≤ (polySector G R β K (cons4 L Ms) τ ψ) ^ 2 := by
  classical
  subst h2
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  rw [polySector_eq_trace G R hβ (2 * (m + 1)) Ms hτc hρ ψ,
    polySector_eq_trace G R hβ (m + 1) Ms hτc hρ ψ]
  refine trace_diagonal_mul_pow_double_le (gramSlice_posSemidef G R β)
    (sectorWeight_mul_self hη hmul ψ) ?_ m
  ext Γ Δ
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  exact sectorWeight_mul_gramSlice G R β hτc hρ hη ψ Γ Δ

/-- The truncated sector tends to the sector, with the factor of the shift. -/
lemma tendsto_polySector {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (τ : A → Fin 4 → G) (ψ : AddChar A ℂ) :
    Tendsto (fun K : ℕ ↦ polySector G R β K N τ ψ) atTop
      (𝓝 (Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
        sector G (charPlaq G R) β N τ ψ)) := by
  have h : ∀ a : A, Tendsto
      (fun K : ℕ ↦ (ψ a).re * twPolyPartition G R β K N (timeTwist 0 (τ a))) atTop
      (𝓝 ((ψ a).re * (Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
        Zt G (charPlaq G R) β N (τ a)))) := fun a ↦
    (tendsto_twPolyPartition G R hβ N (timeTwist 0 (τ a))).const_mul _
  have hs := tendsto_finsetSum (Finset.univ : Finset A) (fun a _ ↦ h a)
  have ht := hs.const_mul ((Fintype.card A : ℝ)⁻¹)
  have hval : Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
        sector G (charPlaq G R) β N τ ψ =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, (ψ a).re *
        (Real.exp ((Fintype.card (Plaquette4D N) : ℝ) * (β * ((d : ℝ) + 1))) *
          Zt G (charPlaq G R) β N (τ a)) := by
    unfold sector
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ mul_left_comm _ _ _
  rw [hval]
  exact ht

/-- **ST7**: a sector is not negative, at every coupling `β ≥ 0` and on every time side. -/
theorem sector_nonneg_of_sign {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    0 ≤ sector G (charPlaq G R) β (cons4 L Ms) τ ψ := by
  have h := tendsto_polySector G R hβ (cons4 L Ms) τ ψ
  have hnn := ge_of_tendsto' h
    (fun K ↦ polySector_nonneg G R (K := K) hβ L Ms hτc hρ hη hmul ψ)
  exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hnn

/-- **ST7, THE DOUBLING**: the sector at the doubled time is at most the square of the sector,
over the same slice, at every coupling `β ≥ 0`. -/
theorem sector_double_le_sq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {L2 : ℕ} [NeZero L2] (h2 : L2 = 2 * L)
    (Ms : Fin 3 → ℕ) [∀ a, NeZero (Ms a)]
    {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (cons4 L2 Ms) τ ψ ≤
      (sector G (charPlaq G R) β (cons4 L Ms) τ ψ) ^ 2 := by
  have hc : (Fintype.card (Plaquette4D (cons4 L2 Ms)) : ℝ) =
      2 * (Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) := by
    rw [card_plaquette4D, card_plaquette4D]
    simp only [Fin.prod_univ_succ, cons4_zero, cons4_succ]
    rw [h2]
    push_cast
    ring
  have h1 := tendsto_polySector G R hβ (cons4 L Ms) τ ψ
  have h2' := tendsto_polySector G R hβ (cons4 L2 Ms) τ ψ
  have hle := le_of_tendsto_of_tendsto' h2' (h1.pow 2)
    (fun K ↦ polySector_double_le_sq G R (K := K) hβ L h2 Ms hτc hρ hη hmul ψ)
  have he : Real.exp ((Fintype.card (Plaquette4D (cons4 L2 Ms)) : ℝ) * (β * ((d : ℝ) + 1))) =
      (Real.exp ((Fintype.card (Plaquette4D (cons4 L Ms)) : ℝ) * (β * ((d : ℝ) + 1)))) ^ 2 := by
    rw [hc, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he, mul_pow] at hle
  exact le_of_mul_le_mul_left hle (pow_pos (Real.exp_pos _) 2)

end SectorTrace

/-! ## Part 7. On the kernel's boxes (ST8) -/

section Boxes

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {A : Type*} [AddCommGroup A] [Fintype A]

lemma boxHalf4D_eq_cons4 (L : ℕ) : boxHalf4D L = cons4 L (fun _ ↦ 2 * L) := by
  funext μ
  fin_cases μ <;> first | rfl | simp [boxHalf4D, cons4]

lemma boxFull4D_eq_cons4 (L : ℕ) : boxFull4D L = cons4 (2 * L) (fun _ ↦ 2 * L) := by
  funext μ
  fin_cases μ <;> first | rfl | simp [boxFull4D, cons4]

omit [T2Space G] [SecondCountableTopology G] in
lemma sector_congr_sides {N₁ N₂ : Fin 4 → ℕ} [h1 : ∀ μ, NeZero (N₁ μ)]
    [h2 : ∀ μ, NeZero (N₂ μ)] (h : N₁ = N₂) (s : G → ℝ) (β : ℝ) (τ : A → Fin 4 → G)
    (ψ : AddChar A ℂ) : sector G s β N₁ τ ψ = sector G s β N₂ τ ψ := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  rfl

/-- A sector of the half box is not negative, at every side. -/
theorem sector_boxHalf_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    0 ≤ sector G (charPlaq G R) β (boxHalf4D L) τ ψ := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
    fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  rw [sector_congr_sides G (boxHalf4D_eq_cons4 L) (charPlaq G R) β τ ψ]
  exact sector_nonneg_of_sign G R hβ L (fun _ ↦ 2 * L) hτc hρ hη hmul ψ

/-- A sector of the full box is at most the square of the sector of the half box. -/
theorem sector_boxFull_le_sq {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) (ψ : AddChar A ℂ) :
    sector G (charPlaq G R) β (boxFull4D L) τ ψ ≤
      (sector G (charPlaq G R) β (boxHalf4D L) τ ψ) ^ 2 := by
  have : NeZero (2 * L) := ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  have : ∀ a : Fin 3, NeZero ((fun _ : Fin 3 ↦ 2 * L) a) :=
    fun _ ↦ ⟨mul_ne_zero two_ne_zero (NeZero.ne L)⟩
  rw [sector_congr_sides G (boxFull4D_eq_cons4 L) (charPlaq G R) β τ ψ,
    sector_congr_sides G (boxHalf4D_eq_cons4 L) (charPlaq G R) β τ ψ]
  exact sector_double_le_sq G R hβ L rfl (fun _ ↦ 2 * L) hτc hρ hη hmul ψ

/-- **ST8**: the neutral defect is not negative. -/
theorem neutral_defect_nonneg {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    0 ≤ 2 * Real.log (sector G (charPlaq G R) β (boxHalf4D L) τ 0) -
      Real.log (sector G (charPlaq G R) β (boxFull4D L) τ 0) := by
  have hs := continuous_charPlaq G R
  have hpos_f := sector_zero_pos G hs β (boxFull4D L) τ
  have hle := sector_boxFull_le_sq G R hβ L hτc hρ hη hmul (0 : AddChar A ℂ)
  have hlog := Real.log_le_log hpos_f hle
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- **ST8, THE FLUX IS UNDER THE DEFECT**: the logarithm of one plus the sum of the flux ratios
of the half box is at most the swap defect, at every coupling `β ≥ 0` and every side. -/
theorem log_one_add_fluxSum_le_swapDefect4D {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ}
    (hβ : 0 ≤ β) (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    Real.log (1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ) ≤
      swapDefect4D G (charPlaq G R) β L := by
  have hs := continuous_charPlaq G R
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hdef : swapDefect4D G (charPlaq G R) β L =
      2 * Real.log (wilsonPartition4D G (charPlaq G R) β (boxHalf4D L)) -
        Real.log (wilsonPartition4D G (charPlaq G R) β (boxFull4D L)) :=
    swapDefect4D_of_nonneg G (charPlaq G R) hβ hL
  have hZh := wilsonPartition4D_eq_sector_mul G hs β (boxHalf4D L) τ hτ0
  have hs0 := sector_zero_pos G hs β (boxHalf4D L) τ
  have hF := one_add_fluxSum_pos G hs β (boxHalf4D L) τ hτ0
  have hZf_pos := wilsonPartition4D_pos G hs β (boxFull4D L)
  have hZh_pos := wilsonPartition4D_pos G hs β (boxHalf4D L)
  have hZf_le : wilsonPartition4D G (charPlaq G R) β (boxFull4D L) ≤
      sector G (charPlaq G R) β (boxHalf4D L) τ 0 *
        wilsonPartition4D G (charPlaq G R) β (boxHalf4D L) := by
    rw [← sum_sector G (charPlaq G R) β (boxFull4D L) τ hτ0,
      ← sum_sector G (charPlaq G R) β (boxHalf4D L) τ hτ0, Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ _ ↦ ?_
    have h1 := sector_boxFull_le_sq G R hβ L hτc hρ hη hmul ψ
    have h2 := sector_boxHalf_nonneg G R hβ L hτc hρ hη hmul ψ
    have h3 := (abs_le.mp (abs_sector_le_sector_zero G hs β (boxHalf4D L) τ ψ)).2
    calc sector G (charPlaq G R) β (boxFull4D L) τ ψ
        ≤ (sector G (charPlaq G R) β (boxHalf4D L) τ ψ) ^ 2 := h1
      _ = sector G (charPlaq G R) β (boxHalf4D L) τ ψ *
            sector G (charPlaq G R) β (boxHalf4D L) τ ψ := sq _
      _ ≤ sector G (charPlaq G R) β (boxHalf4D L) τ 0 *
            sector G (charPlaq G R) β (boxHalf4D L) τ ψ := mul_le_mul_of_nonneg_right h3 h2
  have hlogf : Real.log (wilsonPartition4D G (charPlaq G R) β (boxFull4D L)) ≤
      Real.log (sector G (charPlaq G R) β (boxHalf4D L) τ 0) +
        Real.log (wilsonPartition4D G (charPlaq G R) β (boxHalf4D L)) := by
    rw [← Real.log_mul hs0.ne' hZh_pos.ne']
    exact Real.log_le_log hZf_pos hZf_le
  have hlogh : Real.log (wilsonPartition4D G (charPlaq G R) β (boxHalf4D L)) =
      Real.log (sector G (charPlaq G R) β (boxHalf4D L) τ 0) +
        Real.log (1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ) := by
    conv_lhs => rw [hZh]
    exact Real.log_mul hs0.ne' hF.ne'
  rw [hdef]
  linarith

/-- **ST8**: in a cold box the sum of the flux ratios of the half box is at most
`exp (1/80) - 1`. -/
theorem fluxSum_le_of_cold {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hcold : swapDefect4D G (charPlaq G R) β L ≤ 1 / 80) :
    fluxSum G (charPlaq G R) β (boxHalf4D L) τ ≤ Real.exp (1 / 80) - 1 := by
  have h := log_one_add_fluxSum_le_swapDefect4D G R hβ L hτ0 hτc hρ hη hmul
  have hF := one_add_fluxSum_pos G (continuous_charPlaq G R) β (boxHalf4D L) τ hτ0
  have h2 : 1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ ≤ Real.exp (1 / 80) :=
    (Real.log_le_iff_le_exp hF).mp (h.trans hcold)
  linarith

open Classical in
/-- **ST8**: in a cold box every flux ratio of the half box is at most `exp (1/80) - 1`. -/
theorem ratio_le_of_cold {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b)
    (hcold : swapDefect4D G (charPlaq G R) β L ≤ 1 / 80) (ψ : AddChar A ℂ) (hψ : ψ ≠ 0) :
    sector G (charPlaq G R) β (boxHalf4D L) τ ψ /
      sector G (charPlaq G R) β (boxHalf4D L) τ 0 ≤ Real.exp (1 / 80) - 1 := by
  have hs := continuous_charPlaq G R
  have hs0 := sector_zero_pos G hs β (boxHalf4D L) τ
  have hF := fluxSum_le_of_cold G R hβ L hτ0 hτc hρ hη hmul hcold
  have hterm : sector G (charPlaq G R) β (boxHalf4D L) τ ψ /
      sector G (charPlaq G R) β (boxHalf4D L) τ 0 ≤
      fluxSum G (charPlaq G R) β (boxHalf4D L) τ := by
    unfold fluxSum
    exact Finset.single_le_sum
      (f := fun φ : AddChar A ℂ ↦ sector G (charPlaq G R) β (boxHalf4D L) τ φ /
        sector G (charPlaq G R) β (boxHalf4D L) τ 0)
      (fun φ _ ↦ div_nonneg (sector_boxHalf_nonneg G R hβ L hτc hρ hη hmul φ) hs0.le)
      (Finset.mem_erase.mpr ⟨hψ, Finset.mem_univ ψ⟩)
  exact hterm.trans hF

/-- **ST8**: the bracket of the flux ratios is at most the swap defect. -/
theorem flux_bracket_le_swapDefect4D {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (L : ℕ) [NeZero L] {τ : A → Fin 4 → G} {η : A → Fin 3 → ℝ}
    (hτ0 : τ 0 = 1)
    (hτc : ∀ a (b : Fin 3), τ a (Fin.succ b) ∈ Subgroup.center G)
    (hρ : ∀ a (b : Fin 3), R.ρ (τ a (Fin.succ b)) =
      ((η a b : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
    (hη : ∀ a b, η a b = 1 ∨ η a b = -1)
    (hmul : ∀ a a' b, η (a + a') b = η a b * η a' b) :
    2 * Real.log (1 + fluxSum G (charPlaq G R) β (boxHalf4D L) τ) -
        Real.log (1 + fluxSum G (charPlaq G R) β (boxFull4D L) τ) ≤
      swapDefect4D G (charPlaq G R) β L := by
  have h := swapDefect4D_eq_neutral_add_flux G (continuous_charPlaq G R) hβ L τ hτ0
  have h0 := neutral_defect_nonneg G R hβ L hτc hρ hη hmul
  linarith

end Boxes

end

end Aperanton.CentreFluxSectorTrace4D

#print axioms Aperanton.CentreFluxSectorTrace4D.polyModeFn_scalar_mul
#print axioms Aperanton.CentreFluxSectorTrace4D.gramSlice_sign
#print axioms Aperanton.CentreFluxSectorTrace4D.diagonal_sliceSign_mul_gramSlice
#print axioms Aperanton.CentreFluxSectorTrace4D.twPolyPartition_eq_trace
#print axioms Aperanton.CentreFluxSectorTrace4D.tendsto_twPolyPartition
#print axioms Aperanton.CentreFluxSectorTrace4D.Zt_le_of_sign
#print axioms Aperanton.CentreFluxSectorTrace4D.sectorWeight_eq
#print axioms Aperanton.CentreFluxSectorTrace4D.polySector_eq_trace
#print axioms Aperanton.CentreFluxSectorTrace4D.sector_nonneg_of_sign
#print axioms Aperanton.CentreFluxSectorTrace4D.sector_double_le_sq
#print axioms Aperanton.CentreFluxSectorTrace4D.neutral_defect_nonneg
#print axioms Aperanton.CentreFluxSectorTrace4D.log_one_add_fluxSum_le_swapDefect4D
#print axioms Aperanton.CentreFluxSectorTrace4D.fluxSum_le_of_cold
#print axioms Aperanton.CentreFluxSectorTrace4D.ratio_le_of_cold
#print axioms Aperanton.CentreFluxSectorTrace4D.flux_bracket_le_swapDefect4D
