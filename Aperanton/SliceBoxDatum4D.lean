/-
  Aperanton/SliceBoxDatum4D.lean -- THE DATUM OF THE BOX FIELDS OF THE VOLUME: ITS GAP, AND THE
  STRONGLY CONTINUOUS UNITARY GROUP OF THE TRANSLATIONS OF THE SPACE ON ITS
  OSTERWALDER-SCHRADER SPACE.

  `SliceVolumeSpace4D.evV_box_translate` is an invariance of expectations.  Here it is carried to
  the Hilbert space.

  What is proved, for every gauge carrier, every schedule, every `M ≠ 0` and `a_UV > 0`.
   1. `IsTimeFixing`, `fixOp`: for ANY time-axis datum, an algebra map of the observables that
      preserves the expectation, commutes with the time reflection and the time translations and
      maps the observables of positive time to themselves acts on the Osterwalder-Schrader space
      by an operator that preserves the inner product and the vacuum and commutes with the
      semigroup, with the evolution on the closed right half plane and with the real-time
      evolution (lane A7's `osSymmOp`, read on a `TimeAxisDatum`).
   2. `boxDatum`: the polynomials in the box fields of the volume, with the expectation of the
      volume, are a `TimeAxisDatum`, with no hypothesis.  `boxDatum_gap`: with cold rungs of the
      base `M` it has `OSHasMassGap` with `(13/80)/(M a_UV)`.  `su2_boxDatum_gap`: for SU(2)
      along the last cold couplings of the base, with no hypothesis.  THE CONTROL:
      `su2_boxDatum_gap_zero_schedule`, `su2_boxDatum_trivial_zero_schedule`.
   3. `boxShift_isTimeFixing`, `boxShiftSymmetry`: the translation of every box by a real vector
      `s : Fin 3 → ℝ` is such a symmetry; the group `ℝ³` acts.
   4. `boxU`: its operators.  `inner_boxU` (they preserve the inner product), `boxU_zero`,
      `boxU_add` (a representation of `ℝ³`), `boxU_mul_neg`, `boxU_neg_mul` (so each is unitary),
      `boxU_vacuum`, `boxU_commute_semigroup`, `boxU_commute_osEvolve`,
      `boxU_commute_osRealTime`.
   5. `boxU_continuous`: the representation is strongly continuous (`boxU_tendsto` at the zero of
      `ℝ³`, `boxU_tendsto_at` at every vector).  From `vrep_boxShift_lip`: the lattice images
      of an observable move by at most a constant times `|s₀| + |s₁| + |s₂|` plus the spacing,
      with ONE constant on every torus `2^r M`.

  What is NOT proved.  The generators (this Mathlib has no theorem of Stone), the joint spectrum
  of the energy and the momenta, the cubic group, any rotation, a boost.  A nonzero connected
  correlation: by the control the statements 2 to 5 hold on the zero schedule too.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceVolumeSpace4D
import Aperanton.OSRealTimeSymmetries

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Aperanton.SliceBoxDatum4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D
open Aperanton.ClayYangMillsDefs Aperanton.LastColdCoupling Aperanton.SliceGapAlongLastCold
open Aperanton.SliceGapEveryVolume Aperanton.SliceVolumeDatum4D Aperanton.SliceVolumeSpace4D
open Aperanton.SliceSpaceShift4D Aperanton.OSRealTime

noncomputable section

/-! ## Part 1. The symmetries of a time-axis datum that fix the time -/

section TimeFixing

variable (𝔗 : TimeAxisDatum)

/-- **A SYMMETRY OF A TIME-AXIS DATUM THAT FIXES THE TIME.** -/
structure IsTimeFixing (σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs) : Prop where
  ev_eq : ∀ a : 𝔗.Obs, 𝔗.ev (σ a) = 𝔗.ev a
  refl_comm : ∀ a : 𝔗.Obs, σ (𝔗.refl a) = 𝔗.refl (σ a)
  trans_comm : ∀ (t : ℝ) (a : 𝔗.Obs), σ (𝔗.trans t a) = 𝔗.trans t (σ a)
  pos : ∀ a ∈ 𝔗.Pos, σ a ∈ 𝔗.Pos

variable {𝔗}

/-- Its action on the observables of positive time. -/
def fixPos {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) : 𝔗.Pos →ₗ[ℝ] 𝔗.Pos where
  toFun x := ⟨σ (x : 𝔗.Obs), h.pos _ x.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' c x := by
    apply Subtype.ext
    simp

theorem fixPos_coe {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) (x : 𝔗.Pos) :
    ((fixPos h x : 𝔗.Pos) : 𝔗.Obs) = σ (x : 𝔗.Obs) := rfl

theorem fixPos_form {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) (x y : 𝔗.Pos) :
    𝔗.toOSData.S (fixPos h x) (fixPos h y) = 𝔗.toOSData.S x y := by
  show 𝔗.rpForm (fixPos h x) (fixPos h y) = 𝔗.rpForm x y
  rw [TimeAxisDatum.rpForm_apply, TimeAxisDatum.rpForm_apply, fixPos_coe, fixPos_coe,
    ← h.refl_comm, ← map_mul, h.ev_eq]

theorem fixPos_shift {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) {t : ℝ} (ht : 0 ≤ t)
    (x : 𝔗.Pos) : fixPos h (𝔗.toOSData.shift t x) = 𝔗.toOSData.shift t (fixPos h x) := by
  apply Subtype.ext
  show σ ((𝔗.posShift t x : 𝔗.Pos) : 𝔗.Obs) = ((𝔗.posShift t (fixPos h x) : 𝔗.Pos) : 𝔗.Obs)
  rw [𝔗.posShift_coe ht, 𝔗.posShift_coe ht, fixPos_coe]
  exact h.trans_comm t _

theorem fixPos_u0 {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) :
    fixPos h 𝔗.toOSData.u0 = 𝔗.toOSData.u0 := by
  apply Subtype.ext
  show σ ((1 : 𝔗.Pos) : 𝔗.Obs) = ((1 : 𝔗.Pos) : 𝔗.Obs)
  simp

/-- **THE OPERATOR OF A TIME-FIXING SYMMETRY ON THE OSTERWALDER-SCHRADER SPACE.** -/
def fixOp {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) :
    OSHilbert 𝔗.toOSData →L[ℝ] OSHilbert 𝔗.toOSData :=
  osSymmOp 𝔗.toOSData (fixPos h) (fixPos_form h)

theorem fixOp_embed {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) (x : 𝔗.Pos) :
    fixOp h (osEmbed 𝔗.toOSData x) = osEmbed 𝔗.toOSData (fixPos h x) :=
  osSymmOp_embed _ _ _ x

/-- It preserves the inner product. -/
theorem inner_fixOp {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ)
    (φ ψ : OSHilbert 𝔗.toOSData) : ⟪fixOp h φ, fixOp h ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ :=
  inner_osSymmOp _ _ _ φ ψ

theorem norm_fixOp {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) (ψ : OSHilbert 𝔗.toOSData) :
    ‖fixOp h ψ‖ = ‖ψ‖ :=
  norm_osSymmOp _ _ _ ψ

/-- It fixes the vacuum. -/
theorem fixOp_vacuum {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) :
    fixOp h (osVacuum 𝔗.toOSData) = osVacuum 𝔗.toOSData :=
  osSymmOp_vacuum _ _ _ (fixPos_u0 h)

/-- The operator of a composite is the product of the operators. -/
theorem fixOp_comp {σ τ ρ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (hσ : IsTimeFixing 𝔗 σ) (hτ : IsTimeFixing 𝔗 τ)
    (hρ : IsTimeFixing 𝔗 ρ) (hcomp : ∀ a : 𝔗.Obs, ρ a = σ (τ a)) :
    fixOp hρ = fixOp hσ * fixOp hτ := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change fixOp hρ (osEmbed 𝔗.toOSData x) = fixOp hσ (fixOp hτ (osEmbed 𝔗.toOSData x))
    rw [fixOp_embed, fixOp_embed, fixOp_embed]
    congr 1
    exact Subtype.ext (hcomp _)

/-- The operator of the identity is the identity. -/
theorem fixOp_eq_one {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ)
    (hid : ∀ a : 𝔗.Obs, σ a = a) : fixOp h = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  induction ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih q =>
    refine Quotient.inductionOn' q fun x ↦ ?_
    change fixOp h (osEmbed 𝔗.toOSData x) = osEmbed 𝔗.toOSData x
    rw [fixOp_embed]
    congr 1
    exact Subtype.ext (hid _)

theorem fixOp_commute_semigroup {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) {t : ℝ}
    (ht : 0 ≤ t) :
    fixOp h * osSemigroup 𝔗.toOSData t = osSemigroup 𝔗.toOSData t * fixOp h :=
  osSymmOp_semigroup _ _ _ (fun ht x ↦ fixPos_shift h ht x) ht

theorem fixOp_commute_osEvolve {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) {z : ℂ}
    (hz : 0 ≤ z.re) :
    Cx.map (fixOp h) * osEvolve 𝔗.toOSData z = osEvolve 𝔗.toOSData z * Cx.map (fixOp h) :=
  osSymmOp_commute_osEvolve _ _ _ (fun ht x ↦ fixPos_shift h ht x) hz

theorem fixOp_commute_osRealTime {σ : 𝔗.Obs →ₐ[ℝ] 𝔗.Obs} (h : IsTimeFixing 𝔗 σ) (t : ℝ) :
    Cx.map (fixOp h) * osRealTime 𝔗.toOSData t = osRealTime 𝔗.toOSData t * Cx.map (fixOp h) :=
  osSymmOp_commute_osRealTime _ _ _ (fun ht x ↦ fixPos_shift h ht x) t

end TimeFixing

/-! ## Part 2. The algebra of the box fields of the volume -/

section BoxAlgebra

variable {G : Type} [Group G] [TopologicalSpace G] {M : ℕ} {a_UV : ℝ}

/-- The box field translated in time by `t`. -/
def bxShift (t : ℝ) (D : VBoxSym G M) : VBoxSym G M := { D with loc := D.loc.shift t }

/-- The box field reflected in time. -/
def bxRefl (D : VBoxSym G M) : VBoxSym G M := { D with loc := D.loc.refl }

/-- A box field of positive time. -/
def bxIsPos (D : VBoxSym G M) : Prop := D.loc.IsPos

lemma bxShift_zero (D : VBoxSym G M) : bxShift 0 D = D := by
  cases D
  simp [bxShift, VolSym.shift_zero]

lemma bxShift_shift (s t : ℝ) (D : VBoxSym G M) : bxShift s (bxShift t D) = bxShift (s + t) D := by
  cases D
  simp [bxShift, VolSym.shift_shift]

lemma bxRefl_refl (D : VBoxSym G M) : bxRefl (bxRefl D) = D := by
  cases D
  simp [bxRefl, VolSym.refl_refl]

lemma bxRefl_shift (t : ℝ) (D : VBoxSym G M) : bxRefl (bxShift t D) = bxShift (-t) (bxRefl D) := by
  cases D
  simp [bxRefl, bxShift, VolSym.refl_shift]

lemma bxIsPos_shift {t : ℝ} (ht : 0 ≤ t) {D : VBoxSym G M} (hD : bxIsPos D) :
    bxIsPos (bxShift t D) :=
  VolSym.isPos_shift ht hD

lemma sym_bxShift (ha : 0 < a_UV) (t : ℝ) (D : VBoxSym G M) :
    (bxShift t D).sym ha = (D.sym ha).shift t := rfl

lemma sym_bxRefl (ha : 0 < a_UV) (D : VBoxSym G M) : (bxRefl D).sym ha = (D.sym ha).refl := rfl

lemma shiftBox_zero (D : VBoxSym G M) : D.shiftBox 0 = D := by
  cases D with
  | mk loc b w hw =>
    show (⟨loc, fun i ↦ b i + (0 : Fin 3 → ℝ) i, w, hw⟩ : VBoxSym G M) = ⟨loc, b, w, hw⟩
    have hb : (fun i ↦ b i + (0 : Fin 3 → ℝ) i) = b := by
      funext i
      simp
    rw [hb]

lemma shiftBox_shiftBox (s s' : Fin 3 → ℝ) (D : VBoxSym G M) :
    (D.shiftBox s').shiftBox s = D.shiftBox (s + s') := by
  cases D with
  | mk loc b w hw =>
    show (⟨loc, fun i ↦ b i + s' i + s i, w, hw⟩ : VBoxSym G M) =
      ⟨loc, fun i ↦ b i + (s + s') i, w, hw⟩
    have hb : (fun i ↦ b i + s' i + s i) = fun i ↦ b i + (s + s') i := by
      funext i
      simp only [Pi.add_apply]
      ring
    rw [hb]

/-- The algebra of the box fields of the volume: the polynomials in them. -/
abbrev BObs (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) : Type :=
  MvPolynomial (VBoxSym G M) ℝ

/-- A polynomial in box fields, read as an observable of the volume. -/
def boxι (ha : 0 < a_UV) : BObs G M →ₐ[ℝ] VObs G M :=
  MvPolynomial.rename (fun D : VBoxSym G M ↦ D.sym ha)

/-- The time translation. -/
def transB (t : ℝ) : BObs G M →ₐ[ℝ] BObs G M := MvPolynomial.rename (bxShift t)

/-- The time reflection. -/
def reflB : BObs G M →ₐ[ℝ] BObs G M := MvPolynomial.rename bxRefl

/-- The translation of every box by the real vector `s`. -/
def boxShift (s : Fin 3 → ℝ) : BObs G M →ₐ[ℝ] BObs G M :=
  MvPolynomial.rename (VBoxSym.shiftBox s)

/-- The polynomials in the box fields of positive time. -/
def posB (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) : Subalgebra ℝ (BObs G M) :=
  MvPolynomial.supported ℝ {D : VBoxSym G M | bxIsPos D}

lemma transB_zero (p : BObs G M) : transB 0 p = p := by
  have h : (bxShift (0 : ℝ) : VBoxSym G M → VBoxSym G M) = id := funext bxShift_zero
  simp [transB, h]

lemma transB_add (s t : ℝ) (p : BObs G M) : transB (s + t) p = transB s (transB t p) := by
  have h : (bxShift s : VBoxSym G M → VBoxSym G M) ∘ bxShift t = bxShift (s + t) :=
    funext (bxShift_shift s t)
  simp only [transB, MvPolynomial.rename_rename, h]

lemma reflB_reflB (p : BObs G M) : reflB (reflB p) = p := by
  have h : (bxRefl : VBoxSym G M → VBoxSym G M) ∘ bxRefl = id := funext bxRefl_refl
  simp [reflB, MvPolynomial.rename_rename, h]

lemma reflB_transB (t : ℝ) (p : BObs G M) : reflB (transB t p) = transB (-t) (reflB p) := by
  have h : (bxRefl : VBoxSym G M → VBoxSym G M) ∘ bxShift t = bxShift (-t) ∘ bxRefl :=
    funext (bxRefl_shift t)
  simp only [reflB, transB, MvPolynomial.rename_rename, h]

lemma transB_mem_posB {t : ℝ} (ht : 0 ≤ t) {p : BObs G M} (hp : p ∈ posB G M) :
    transB t p ∈ posB G M := by
  classical
  unfold posB at hp ⊢
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro D hD
  have h1 := MvPolynomial.vars_rename (bxShift t) p hD
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp h1
  exact bxIsPos_shift ht (hp hE)

lemma boxι_transB (ha : 0 < a_UV) (t : ℝ) (x : BObs G M) :
    boxι ha (transB t x) = transV t (boxι ha x) := by
  simp only [boxι, transB, transV, MvPolynomial.rename_rename]
  rfl

lemma boxι_reflB (ha : 0 < a_UV) (x : BObs G M) : boxι ha (reflB x) = reflV (boxι ha x) := by
  simp only [boxι, reflB, reflV, MvPolynomial.rename_rename]
  rfl

lemma boxι_mem_posV (ha : 0 < a_UV) {x : BObs G M} (hx : x ∈ posB G M) :
    boxι ha x ∈ posV G M := by
  classical
  unfold posB at hx
  unfold posV
  rw [MvPolynomial.mem_supported] at hx ⊢
  intro σ hσ
  have h1 := MvPolynomial.vars_rename (fun D : VBoxSym G M ↦ D.sym ha) x hσ
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h1
  exact hx hD

lemma boxShift_zero (x : BObs G M) : boxShift (0 : Fin 3 → ℝ) x = x := by
  have h : (VBoxSym.shiftBox (0 : Fin 3 → ℝ) : VBoxSym G M → VBoxSym G M) = id :=
    funext shiftBox_zero
  simp [boxShift, h]

lemma boxShift_add (s s' : Fin 3 → ℝ) (x : BObs G M) :
    boxShift (s + s') x = boxShift s (boxShift s' x) := by
  have h : (VBoxSym.shiftBox s : VBoxSym G M → VBoxSym G M) ∘ VBoxSym.shiftBox s' =
      VBoxSym.shiftBox (s + s') := funext (shiftBox_shiftBox s s')
  simp only [boxShift, MvPolynomial.rename_rename, h]

lemma boxShift_transB (s : Fin 3 → ℝ) (t : ℝ) (x : BObs G M) :
    boxShift s (transB t x) = transB t (boxShift s x) := by
  simp only [boxShift, transB, MvPolynomial.rename_rename]
  rfl

lemma boxShift_reflB (s : Fin 3 → ℝ) (x : BObs G M) :
    boxShift s (reflB x) = reflB (boxShift s x) := by
  simp only [boxShift, reflB, MvPolynomial.rename_rename]
  rfl

lemma boxShift_mem_posB (s : Fin 3 → ℝ) {x : BObs G M} (hx : x ∈ posB G M) :
    boxShift s x ∈ posB G M := by
  classical
  unfold posB at hx ⊢
  rw [MvPolynomial.mem_supported] at hx ⊢
  intro D hD
  have h1 := MvPolynomial.vars_rename (VBoxSym.shiftBox s) x hD
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp h1
  have hE' : bxIsPos E := hx hE
  exact hE'

lemma boxShift_X (s : Fin 3 → ℝ) (D : VBoxSym G M) :
    boxShift s (MvPolynomial.X D : BObs G M) = MvPolynomial.X (D.shiftBox s) := by
  simp [boxShift]

lemma boxι_X (ha : 0 < a_UV) (D : VBoxSym G M) :
    boxι ha (MvPolynomial.X D : BObs G M) = MvPolynomial.X (D.sym ha) := by
  simp [boxι]

lemma vproj_X (r : ℕ) (σ : VolSym G M) :
    vproj r (MvPolynomial.X σ : VObs G M) = MvPolynomial.X (σ.at r) := by
  simp [vproj]

end BoxAlgebra

/-! ## Part 3. The datum of the box fields, its gap, and the control -/

section Datum

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- The expectation of a polynomial in box fields. -/
def evB (ha : 0 < a_UV) : BObs G M →ₗ[ℝ] ℝ :=
  (evV C β M ha).comp (boxι (G := G) (M := M) ha).toLinearMap

lemma evB_apply (ha : 0 < a_UV) (x : BObs G M) :
    evB C β M ha x = evV C β M ha (boxι ha x) := rfl

/-- **THE DATUM OF THE BOX FIELDS OF THE VOLUME**, a `TimeAxisDatum` with no hypothesis. -/
def boxDatum (ha : 0 < a_UV) : TimeAxisDatum where
  Obs := BObs G M
  ev := evB C β M ha
  ev_one := by
    rw [evB_apply, map_one]
    exact evV_one C β M ha
  ev_sq_nonneg := fun x ↦ by
    rw [evB_apply, map_mul]
    exact evV_sq_nonneg C β M ha _
  refl := reflB
  refl_refl := reflB_reflB
  ev_refl := fun x ↦ by
    rw [evB_apply, evB_apply, boxι_reflB]
    exact evV_refl C β M ha _
  trans := transB
  trans_zero := transB_zero
  trans_add := transB_add
  ev_trans := fun t x ↦ by
    rw [evB_apply, evB_apply, boxι_transB]
    exact evV_trans C β M ha t _
  refl_trans := reflB_transB
  Pos := posB G M
  trans_pos := fun _ ht _ hp ↦ transB_mem_posB ht hp
  rp := fun x hp ↦ by
    rw [evB_apply, map_mul, boxι_reflB]
    exact evV_rp C β M ha (boxι_mem_posV ha hp)

/-- **THE GAP OF THE DATUM OF THE BOX FIELDS.** -/
theorem boxDatum_gap (ha : 0 < a_UV)
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β m) (rungN M m) ≤ 1 / 80) :
    OSHasMassGap (boxDatum C β M ha).toOSData ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hΔ : (0 : ℝ) < (13 / 80 : ℝ) / ((M : ℝ) * a_UV) := by positivity
  have key : ∀ x : BObs G M, x ∈ posB G M → ∀ t : ℝ, 0 ≤ t →
      |evB C β M ha (reflB x * transB t x) - (evB C β M ha x) ^ 2| ≤
        (evB C β M ha (reflB x * x) - (evB C β M ha x) ^ 2) *
          Real.exp (-((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) * t) := by
    intro x hx t ht
    have h := contraction_of_gap (volDatum C β M ha) (volDatum_gap C β M ha hcold)
      (boxι_mem_posV ha hx) ht
    rw [evB_apply, evB_apply, evB_apply, map_mul (boxι (G := G) (M := M) ha),
      map_mul (boxι (G := G) (M := M) ha), boxι_reflB, boxι_transB]
    exact h
  exact gap_of_contraction (boxDatum C β M ha) hΔ key

end Datum

/-- **FOR SU(2), WITH NO HYPOTHESIS**: the datum of the box fields along the last cold couplings
of the base `M` has the gap `(13/80)/(M a_UV)`. -/
theorem su2_boxDatum_gap (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap (boxDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  boxDatum_gap su2GaugeCarrier (lastColdSchedule M) M ha
    (fun m ↦ cold_along_lastColdSchedule (NeZero.pos M) m)

/-- THE CONTROL, first half: the same gap statement along the zero schedule. -/
theorem su2_boxDatum_gap_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap (boxDatum su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha).toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  boxDatum_gap su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha
    (fun m ↦ by
      rw [swapDefect4D_beta_zero]
      norm_num)

/-- THE CONTROL, second half: along the zero schedule the box fields carry no connected
correlation across a positive time. -/
theorem su2_boxDatum_trivial_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    {x : BObs SU2Group M} (hx : x ∈ posB SU2Group M) {t : ℝ} (ht : 0 < t) :
    evB su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (reflB x * transB t x) =
      (evB su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha x) ^ 2 := by
  rw [evB_apply, evB_apply, map_mul, boxι_reflB, boxι_transB]
  exact su2_volDatum_trivial_zero_schedule M ha (boxι_mem_posV ha hx) ht

/-! ## Part 4. The translations of the space: the symmetry and its operators -/

section Translations

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

theorem evB_boxShift (ha : 0 < a_UV) (s : Fin 3 → ℝ) (x : BObs G M) :
    evB C β M ha (boxShift s x) = evB C β M ha x := by
  rw [evB_apply, evB_apply]
  have e : boxι ha (boxShift s x) =
      MvPolynomial.rename (fun D : VBoxSym G M ↦ (D.shiftBox s).sym ha) x := by
    simp only [boxι, boxShift, MvPolynomial.rename_rename]
    rfl
  rw [e]
  exact evV_box_translate C β M ha s x

/-- **THE TRANSLATION OF THE BOXES BY A REAL VECTOR IS A SYMMETRY THAT FIXES THE TIME.** -/
theorem boxShift_isTimeFixing (ha : 0 < a_UV) (s : Fin 3 → ℝ) :
    IsTimeFixing (boxDatum C β M ha) (boxShift s) where
  ev_eq := fun x ↦ evB_boxShift C β M ha s x
  refl_comm := fun x ↦ boxShift_reflB s x
  trans_comm := fun t x ↦ boxShift_transB s t x
  pos := fun x hx ↦ boxShift_mem_posB s hx

/-- The group `ℝ³` acting on the datum of the box fields, in the kernel's own structure. -/
def boxShiftSymmetry (ha : 0 < a_UV) :
    (boxDatum C β M ha).Symmetry (Multiplicative (Fin 3 → ℝ)) where
  act := fun v ↦ boxShift (Multiplicative.toAdd v)
  act_one := fun (a : BObs G M) ↦ boxShift_zero a
  act_mul := fun g h (a : BObs G M) ↦
    boxShift_add (Multiplicative.toAdd g) (Multiplicative.toAdd h) a
  ev_act := fun g (a : BObs G M) ↦ evB_boxShift C β M ha (Multiplicative.toAdd g) a

/-- **THE OPERATOR OF THE TRANSLATION BY `s` ON THE OSTERWALDER-SCHRADER SPACE.** -/
def boxU (ha : 0 < a_UV) (s : Fin 3 → ℝ) :
    OSHilbert (boxDatum C β M ha).toOSData →L[ℝ] OSHilbert (boxDatum C β M ha).toOSData :=
  fixOp (boxShift_isTimeFixing C β M ha s)

theorem boxU_embed (ha : 0 < a_UV) (s : Fin 3 → ℝ) (x : (boxDatum C β M ha).Pos) :
    boxU C β M ha s (osEmbed (boxDatum C β M ha).toOSData x) =
      osEmbed (boxDatum C β M ha).toOSData (fixPos (boxShift_isTimeFixing C β M ha s) x) :=
  fixOp_embed _ x

/-- It preserves the inner product. -/
theorem inner_boxU (ha : 0 < a_UV) (s : Fin 3 → ℝ)
    (φ ψ : OSHilbert (boxDatum C β M ha).toOSData) :
    ⟪boxU C β M ha s φ, boxU C β M ha s ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ :=
  inner_fixOp _ φ ψ

theorem norm_boxU (ha : 0 < a_UV) (s : Fin 3 → ℝ) (ψ : OSHilbert (boxDatum C β M ha).toOSData) :
    ‖boxU C β M ha s ψ‖ = ‖ψ‖ :=
  norm_fixOp _ ψ

theorem dist_boxU (ha : 0 < a_UV) (s : Fin 3 → ℝ)
    (φ ψ : OSHilbert (boxDatum C β M ha).toOSData) :
    dist (boxU C β M ha s φ) (boxU C β M ha s ψ) = dist φ ψ := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_boxU]

theorem boxU_zero (ha : 0 < a_UV) : boxU C β M ha 0 = 1 :=
  fixOp_eq_one _ (fun a ↦ boxShift_zero a)

/-- **A REPRESENTATION OF `ℝ³`.** -/
theorem boxU_add (ha : 0 < a_UV) (s s' : Fin 3 → ℝ) :
    boxU C β M ha (s + s') = boxU C β M ha s * boxU C β M ha s' :=
  fixOp_comp _ _ _ (fun a ↦ boxShift_add s s' a)

theorem boxU_mul_neg (ha : 0 < a_UV) (s : Fin 3 → ℝ) :
    boxU C β M ha s * boxU C β M ha (-s) = 1 := by
  rw [← boxU_add, add_neg_cancel, boxU_zero]

theorem boxU_neg_mul (ha : 0 < a_UV) (s : Fin 3 → ℝ) :
    boxU C β M ha (-s) * boxU C β M ha s = 1 := by
  rw [← boxU_add, neg_add_cancel, boxU_zero]

/-- It fixes the vacuum. -/
theorem boxU_vacuum (ha : 0 < a_UV) (s : Fin 3 → ℝ) :
    boxU C β M ha s (osVacuum (boxDatum C β M ha).toOSData) =
      osVacuum (boxDatum C β M ha).toOSData :=
  fixOp_vacuum _

/-- It commutes with the semigroup of the Euclidean time. -/
theorem boxU_commute_semigroup (ha : 0 < a_UV) (s : Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    boxU C β M ha s * osSemigroup (boxDatum C β M ha).toOSData t =
      osSemigroup (boxDatum C β M ha).toOSData t * boxU C β M ha s :=
  fixOp_commute_semigroup _ ht

/-- It commutes with the evolution on the closed right half plane. -/
theorem boxU_commute_osEvolve (ha : 0 < a_UV) (s : Fin 3 → ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    Cx.map (boxU C β M ha s) * osEvolve (boxDatum C β M ha).toOSData z =
      osEvolve (boxDatum C β M ha).toOSData z * Cx.map (boxU C β M ha s) :=
  fixOp_commute_osEvolve _ hz

/-- It commutes with the real-time evolution. -/
theorem boxU_commute_osRealTime (ha : 0 < a_UV) (s : Fin 3 → ℝ) (t : ℝ) :
    Cx.map (boxU C β M ha s) * osRealTime (boxDatum C β M ha).toOSData t =
      osRealTime (boxDatum C β M ha).toOSData t * Cx.map (boxU C β M ha s) :=
  fixOp_commute_osRealTime _ t

end Translations

/-! ## Part 5. The strong continuity of the translations -/

/-- The size of a translation vector. -/
def sNorm (s : Fin 3 → ℝ) : ℝ := |s 0| + |s 1| + |s 2|

lemma sNorm_nonneg (s : Fin 3 → ℝ) : 0 ≤ sNorm s := by
  unfold sNorm
  positivity

lemma tendsto_sNorm : Tendsto sNorm (𝓝 0) (𝓝 0) := by
  have hc : Continuous fun s : Fin 3 → ℝ ↦ |s 0| + |s 1| + |s 2| :=
    ((continuous_apply 0).abs.add (continuous_apply 1).abs).add (continuous_apply 2).abs
  have h := hc.tendsto 0
  show Tendsto (fun s : Fin 3 → ℝ ↦ |s 0| + |s 1| + |s 2|) (𝓝 0) (𝓝 0)
  simpa using h

/-- The surface constant of a box of half-widths `w` for a field bounded by `B`. -/
def bsurf (A : ℝ) (w : Fin 3 → ℝ) (B : ℝ) : ℝ :=
  2 * ((2 * w 1 + A) * ((2 * w 2 + A) * B)) +
    (2 * w 0 + A) * (2 * ((2 * w 2 + A) * B)) +
    (2 * w 0 + A) * ((2 * w 1 + A) * (2 * B))

lemma bsurf_nonneg {A : ℝ} (hA : 0 ≤ A) {w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i) {B : ℝ}
    (hB : 0 ≤ B) : 0 ≤ bsurf A w B := by
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  unfold bsurf
  positivity

/-- The three terms of `boxSum_sub_le`, bounded by the surface constant times the displacement
widened by the spacing. -/
lemma three_bound_lip {a A w0 w1 w2 B d0 d1 d2 : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hB : 0 ≤ B)
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) :
    2 * ((2 * w1 + a) * ((2 * w2 + a) * B)) * (d0 + a) +
      (2 * w0 + a) * (2 * ((2 * w2 + a) * B) * (d1 + a)) +
      (2 * w0 + a) * ((2 * w1 + a) * (2 * B * (d2 + a))) ≤
    (2 * ((2 * w1 + A) * ((2 * w2 + A) * B)) +
      (2 * w0 + A) * (2 * ((2 * w2 + A) * B)) +
      (2 * w0 + A) * ((2 * w1 + A) * (2 * B))) * (d0 + d1 + d2 + a) := by
  have hA : 0 < A := lt_of_lt_of_le ha haA
  have e2 : (2 * w2 + a) * B ≤ (2 * w2 + A) * B :=
    mul_le_mul_of_nonneg_right (by linarith) hB
  have n2 : 0 ≤ (2 * w2 + a) * B := mul_nonneg (by linarith) hB
  have N2 : 0 ≤ (2 * w2 + A) * B := mul_nonneg (by linarith) hB
  have e1 : (2 * w1 + a) * ((2 * w2 + a) * B) ≤ (2 * w1 + A) * ((2 * w2 + A) * B) :=
    mul_le_mul (by linarith) e2 n2 (by linarith)
  have N1 : 0 ≤ (2 * w1 + A) * ((2 * w2 + A) * B) := mul_nonneg (by linarith) N2
  have t0 : 2 * ((2 * w1 + a) * ((2 * w2 + a) * B)) * (d0 + a) ≤
      2 * ((2 * w1 + A) * ((2 * w2 + A) * B)) * (d0 + d1 + d2 + a) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have i1 : 2 * ((2 * w2 + a) * B) * (d1 + a) ≤
      2 * ((2 * w2 + A) * B) * (d0 + d1 + d2 + a) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have ni1 : 0 ≤ 2 * ((2 * w2 + a) * B) * (d1 + a) :=
    mul_nonneg (by linarith) (by linarith)
  have t1 : (2 * w0 + a) * (2 * ((2 * w2 + a) * B) * (d1 + a)) ≤
      (2 * w0 + A) * (2 * ((2 * w2 + A) * B) * (d0 + d1 + d2 + a)) :=
    mul_le_mul (by linarith) i1 ni1 (by linarith)
  have i2 : 2 * B * (d2 + a) ≤ 2 * B * (d0 + d1 + d2 + a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have ni2 : 0 ≤ 2 * B * (d2 + a) := mul_nonneg (by linarith) (by linarith)
  have m2 : (2 * w1 + a) * (2 * B * (d2 + a)) ≤
      (2 * w1 + A) * (2 * B * (d0 + d1 + d2 + a)) :=
    mul_le_mul (by linarith) i2 ni2 (by linarith)
  have nm2 : 0 ≤ (2 * w1 + a) * (2 * B * (d2 + a)) := mul_nonneg (by linarith) ni2
  have t2 : (2 * w0 + a) * ((2 * w1 + a) * (2 * B * (d2 + a))) ≤
      (2 * w0 + A) * ((2 * w1 + A) * (2 * B * (d0 + d1 + d2 + a))) :=
    mul_le_mul (by linarith) m2 nm2 (by linarith)
  have e : (2 * ((2 * w1 + A) * ((2 * w2 + A) * B)) +
      (2 * w0 + A) * (2 * ((2 * w2 + A) * B)) +
      (2 * w0 + A) * ((2 * w1 + A) * (2 * B))) * (d0 + d1 + d2 + a) =
      2 * ((2 * w1 + A) * ((2 * w2 + A) * B)) * (d0 + d1 + d2 + a) +
      (2 * w0 + A) * (2 * ((2 * w2 + A) * B) * (d0 + d1 + d2 + a)) +
      (2 * w0 + A) * ((2 * w1 + A) * (2 * B * (d0 + d1 + d2 + a))) := by ring
  rw [e]
  exact add_le_add (add_le_add t0 t1) t2

section Lipschitz

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- The slice function of a box field moves by at most the surface constant times the
displacement widened by the spacing. -/
lemma abs_fn_shiftBox_sub_fn_le (ha : 0 < a_UV) (D : BoxSym G M) (s : Fin 3 → ℝ) (m : ℕ)
    (V : Link3D (spatSides M m) → G) :
    |(D.shiftBox s).fn a_UV m V - D.fn a_UV m V| ≤
      bsurf a_UV D.w D.loc.B * (sNorm s + spacing a_UV m) := by
  have ham := spacing_pos ha m
  have hle := spacing_le ha m
  have hB0 := D.loc.B_nonneg
  have h0 := D.hw 0
  have h1 := D.hw 1
  have h2 := D.hw 2
  have hsub := boxSum_sub_le ham (b := fun i ↦ D.b i + s i) (b' := D.b) D.hw
    (g := fun n₀ n₁ n₂ ↦ D.loc.f m (sliceShift (siteOf (spatSides M m) n₀ n₁ n₂) V))
    (fun n₀ n₁ n₂ ↦ D.loc.f_bound m _)
  have hfin := le_trans hsub (three_bound_lip ham hle h0 h1 h2 hB0
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
  have hd : ∀ i : Fin 3, |D.b i + s i - D.b i| = |s i| := fun i ↦ by
    rw [add_sub_cancel_left]
  simp only [hd] at hfin
  unfold bsurf sNorm
  exact hfin

/-- **THE LATTICE IMAGES OF AN OBSERVABLE MOVE BY AT MOST A CONSTANT TIMES THE DISPLACEMENT
WIDENED BY THE SPACING, WITH ONE CONSTANT ON EVERY TORUS.** -/
theorem vrep_boxShift_lip (ha : 0 < a_UV) (y : BObs G M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Fin 3 → ℝ) (r m k : ℕ)
      (U : Link4D (latN (2 ^ r * M) m k) → G),
      |rep a_UV (2 ^ r * M) m k (vproj r (boxι ha (boxShift s y))) U -
        rep a_UV (2 ^ r * M) m k (vproj r (boxι ha y)) U| ≤
        K * (sNorm s + spacing a_UV m) := by
  refine MvPolynomial.induction_on (motive := fun y : BObs G M ↦
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (s : Fin 3 → ℝ) (r m k : ℕ)
      (U : Link4D (latN (2 ^ r * M) m k) → G),
      |rep a_UV (2 ^ r * M) m k (vproj r (boxι ha (boxShift s y))) U -
        rep a_UV (2 ^ r * M) m k (vproj r (boxι ha y)) U| ≤
        K * (sNorm s + spacing a_UV m)) y ?_ ?_ ?_
  · intro a
    refine ⟨0, le_refl 0, fun s r m k U ↦ ?_⟩
    have e1 : boxShift s (MvPolynomial.C a : BObs G M) = MvPolynomial.C a := by
      simp [boxShift]
    rw [e1, sub_self, abs_zero, zero_mul]
  · rintro p q ⟨K₁, hK₁, hk₁⟩ ⟨K₂, hK₂, hk₂⟩
    refine ⟨K₁ + K₂, add_nonneg hK₁ hK₂, fun s r m k U ↦ ?_⟩
    have h1 := hk₁ s r m k U
    have h2 := hk₂ s r m k U
    simp only [map_add, Pi.add_apply]
    rw [add_mul]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  · rintro p D ⟨K₁, hK₁, hk₁⟩
    obtain ⟨Bp, hBp, hbp⟩ := vrep_bound (G := G) (M := M) ha (boxι ha p)
    have hh := D.loc.hh
    have hbd0 : 0 ≤ (2 * D.loc.h + a_UV) * (D.sym ha).B :=
      mul_nonneg (by linarith) (D.sym ha).B_nonneg
    have hsurf0 : 0 ≤ bsurf a_UV D.w D.loc.B := bsurf_nonneg ha.le D.hw D.loc.B_nonneg
    refine ⟨K₁ * ((2 * D.loc.h + a_UV) * (D.sym ha).B) +
        Bp * ((2 * D.loc.h + a_UV) * bsurf a_UV D.w D.loc.B), ?_, fun s r m k U ↦ ?_⟩
    · exact add_nonneg (mul_nonneg hK₁ hbd0)
        (mul_nonneg hBp (mul_nonneg (by linarith) hsurf0))
    · have e1 : rep a_UV (2 ^ r * M) m k
            (vproj r (boxι ha (boxShift s (p * MvPolynomial.X D)))) U =
          rep a_UV (2 ^ r * M) m k (vproj r (boxι ha (boxShift s p))) U *
            genFn a_UV (2 ^ r * M) m k (((D.shiftBox s).sym ha).at r) U := by
        rw [map_mul, boxShift_X, map_mul, boxι_X, map_mul, vproj_X, rep_mul, rep_X]
      have e2 : rep a_UV (2 ^ r * M) m k (vproj r (boxι ha (p * MvPolynomial.X D))) U =
          rep a_UV (2 ^ r * M) m k (vproj r (boxι ha p)) U *
            genFn a_UV (2 ^ r * M) m k ((D.sym ha).at r) U := by
        rw [map_mul, boxι_X, map_mul, vproj_X, rep_mul, rep_X]
      rw [e1, e2]
      have hη0 : 0 ≤ sNorm s + spacing a_UV m :=
        add_nonneg (sNorm_nonneg s) (spacing_pos ha m).le
      have hP := hk₁ s r m k U
      have hPb := hbp r m k U
      have hG : |genFn a_UV (2 ^ r * M) m k (((D.shiftBox s).sym ha).at r) U| ≤
          (2 * D.loc.h + a_UV) * (D.sym ha).B :=
        abs_genFn_le (M := 2 ^ r * M) (m := m) (k := k) ha (((D.shiftBox s).sym ha).at r) U
      have hGd : |genFn a_UV (2 ^ r * M) m k (((D.shiftBox s).sym ha).at r) U -
          genFn a_UV (2 ^ r * M) m k ((D.sym ha).at r) U| ≤
          (2 * D.loc.h + a_UV) * (bsurf a_UV D.w D.loc.B * (sNorm s + spacing a_UV m)) :=
        abs_genFn_sub_le (M := 2 ^ r * M) ha
          (σ := ((D.shiftBox s).sym ha).at r) (τ := (D.sym ha).at r) rfl rfl m k
          (fun V ↦ abs_fn_shiftBox_sub_fn_le (2 ^ r * M) ha (D.at r) s m V) U
      have key : rep a_UV (2 ^ r * M) m k (vproj r (boxι ha (boxShift s p))) U *
            genFn a_UV (2 ^ r * M) m k (((D.shiftBox s).sym ha).at r) U -
          rep a_UV (2 ^ r * M) m k (vproj r (boxι ha p)) U *
            genFn a_UV (2 ^ r * M) m k ((D.sym ha).at r) U =
          (rep a_UV (2 ^ r * M) m k (vproj r (boxι ha (boxShift s p))) U -
            rep a_UV (2 ^ r * M) m k (vproj r (boxι ha p)) U) *
            genFn a_UV (2 ^ r * M) m k (((D.shiftBox s).sym ha).at r) U +
          rep a_UV (2 ^ r * M) m k (vproj r (boxι ha p)) U *
            (genFn a_UV (2 ^ r * M) m k (((D.shiftBox s).sym ha).at r) U -
              genFn a_UV (2 ^ r * M) m k ((D.sym ha).at r) U) := by ring
      rw [key]
      have hA := mul_le_mul hP hG (abs_nonneg _) (mul_nonneg hK₁ hη0)
      have hBd := mul_le_mul hPb hGd (abs_nonneg _) hBp
      rw [← abs_mul] at hA hBd
      have hsum := (abs_add_le _ _).trans (add_le_add hA hBd)
      have e : K₁ * (sNorm s + spacing a_UV m) * ((2 * D.loc.h + a_UV) * (D.sym ha).B) +
          Bp * ((2 * D.loc.h + a_UV) * (bsurf a_UV D.w D.loc.B * (sNorm s + spacing a_UV m))) =
          (K₁ * ((2 * D.loc.h + a_UV) * (D.sym ha).B) +
            Bp * ((2 * D.loc.h + a_UV) * bsurf a_UV D.w D.loc.B)) *
            (sNorm s + spacing a_UV m) := by ring
      rw [e] at hsum
      exact hsum

/-- **THE EXPECTATION MOVES BY AT MOST A CONSTANT TIMES THE DISPLACEMENT.** -/
theorem evB_mul_boxShift_sub_le (ha : 0 < a_UV) (z y : BObs G M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : Fin 3 → ℝ,
      |evB C β M ha (z * boxShift s y) - evB C β M ha (z * y)| ≤ K * sNorm s := by
  obtain ⟨Bz, hBz, hbz⟩ := vrep_bound (G := G) (M := M) ha (boxι ha z)
  obtain ⟨Ky, hKy, hky⟩ := vrep_boxShift_lip (G := G) M ha y
  refine ⟨Bz * Ky, mul_nonneg hBz hKy, fun s ↦ ?_⟩
  have hr : ∀ r : ℕ, |ev C β (2 ^ r * M) ha (vproj r (boxι ha (z * boxShift s y))) -
      ev C β (2 ^ r * M) ha (vproj r (boxι ha (z * y)))| ≤ Bz * Ky * sNorm s := by
    intro r
    have hm : ∀ m : ℕ, |evLat C β (2 ^ r * M) ha m (vproj r (boxι ha (z * boxShift s y))) -
        evLat C β (2 ^ r * M) ha m (vproj r (boxι ha (z * y)))| ≤
        Bz * Ky * (sNorm s + spacing a_UV m) := by
      intro m
      refine abs_evLat_sub_le C β (2 ^ r * M) ha m _ _ fun k U ↦ ?_
      have e1 : rep a_UV (2 ^ r * M) m k (vproj r (boxι ha (z * boxShift s y))) U =
          rep a_UV (2 ^ r * M) m k (vproj r (boxι ha z)) U *
            rep a_UV (2 ^ r * M) m k (vproj r (boxι ha (boxShift s y))) U := by
        rw [map_mul, map_mul, rep_mul]
      have e2 : rep a_UV (2 ^ r * M) m k (vproj r (boxι ha (z * y))) U =
          rep a_UV (2 ^ r * M) m k (vproj r (boxι ha z)) U *
            rep a_UV (2 ^ r * M) m k (vproj r (boxι ha y)) U := by
        rw [map_mul, map_mul, rep_mul]
      rw [e1, e2, ← mul_sub, abs_mul]
      have h := mul_le_mul (hbz r m k U) (hky s r m k U) (abs_nonneg _) hBz
      have e : Bz * (Ky * (sNorm s + spacing a_UV m)) =
          Bz * Ky * (sNorm s + spacing a_UV m) := by ring
      rw [e] at h
      exact h
    have h1 := tendsto_evLat C β (2 ^ r * M) ha (vproj r (boxι ha (z * boxShift s y)))
    have h2 := tendsto_evLat C β (2 ^ r * M) ha (vproj r (boxι ha (z * y)))
    have hL := (h1.sub h2).abs
    have hg : Tendsto (fun m : ℕ ↦ Bz * Ky * (sNorm s + spacing a_UV m))
        ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
        (𝓝 (Bz * Ky * (sNorm s + 0))) :=
      (((tendsto_spacing a_UV).mono_left hyperfilter_le_atTop).const_add (sNorm s)).const_mul
        (Bz * Ky)
    have hfin := le_of_tendsto_of_tendsto' hL hg hm
    rwa [add_zero] at hfin
  have hV1 := tendsto_evVseq C β M ha (boxι ha (z * boxShift s y))
  have hV2 := tendsto_evVseq C β M ha (boxι ha (z * y))
  exact le_of_tendsto' (hV1.sub hV2).abs hr

/-- The square of the distance a translation moves an embedded vector. -/
theorem norm_boxU_embed_sub_sq (ha : 0 < a_UV) (s : Fin 3 → ℝ) (x : BObs G M)
    (hx : x ∈ posB G M) :
    ‖boxU C β M ha s (osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩) -
        osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩‖ ^ 2 =
      2 * (evB C β M ha (x * reflB x) - evB C β M ha (x * boxShift s (reflB x))) := by
  have hin : ⟪boxU C β M ha s (osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩),
      osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩⟫_ℝ =
      evB C β M ha (x * boxShift s (reflB x)) := by
    rw [boxU_embed, osEmbed_inner]
    show (boxDatum C β M ha).rpForm _ _ = _
    rw [TimeAxisDatum.rpForm_apply]
    show evB C β M ha (reflB (boxShift s x) * x) = _
    rw [← boxShift_reflB, mul_comm]
  have hnn : ‖osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩‖ ^ 2 =
      evB C β M ha (x * reflB x) := by
    rw [osEmbed_norm_sq]
    show (boxDatum C β M ha).rpForm _ _ = _
    rw [TimeAxisDatum.rpForm_apply]
    show evB C β M ha (reflB x * x) = _
    rw [mul_comm]
  rw [norm_sub_sq_real, norm_boxU, hin, hnn]
  ring

/-- The translations move every embedded vector continuously. -/
theorem boxU_embed_tendsto (ha : 0 < a_UV) (x : BObs G M) (hx : x ∈ posB G M) :
    Tendsto (fun s : Fin 3 → ℝ ↦
      boxU C β M ha s (osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩)) (𝓝 0)
      (𝓝 (osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩)) := by
  obtain ⟨K, hK, hk⟩ := evB_mul_boxShift_sub_le C β M ha x (reflB x)
  have hsq : ∀ s : Fin 3 → ℝ,
      ‖boxU C β M ha s (osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩) -
        osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩‖ ^ 2 ≤ 2 * (K * sNorm s) := by
    intro s
    rw [norm_boxU_embed_sub_sq]
    have h := hk s
    rw [abs_le] at h
    linarith [h.1]
  have h2 : Tendsto (fun s : Fin 3 → ℝ ↦
      ‖boxU C β M ha s (osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩) -
        osEmbed (boxDatum C β M ha).toOSData ⟨x, hx⟩‖ ^ 2) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero (fun s ↦ sq_nonneg _) hsq ?_
    have h := (tendsto_sNorm.const_mul K).const_mul 2
    simpa using h
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact Tendsto.congr (fun s ↦ Real.sqrt_sq (norm_nonneg _)) h3

/-- The translations move every vector continuously at the zero of `ℝ³`. -/
theorem boxU_tendsto (ha : 0 < a_UV) (ψ : OSHilbert (boxDatum C β M ha).toOSData) :
    Tendsto (fun s : Fin 3 → ℝ ↦ boxU C β M ha s ψ) (𝓝 0) (𝓝 ψ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨q, hq⟩ := (UniformSpace.Completion.denseRange_coe
    (α := OSQuot (boxDatum C β M ha).toOSData)).exists_dist_lt ψ hε3
  revert hq
  refine Quotient.inductionOn' q fun x hq ↦ ?_
  change dist ψ (osEmbed (boxDatum C β M ha).toOSData x) < ε / 3 at hq
  obtain ⟨xb, hxb⟩ := x
  have ht := boxU_embed_tendsto C β M ha xb hxb
  rw [Metric.tendsto_nhds] at ht
  filter_upwards [ht (ε / 3) hε3] with s hs
  have h4 := dist_triangle4 (boxU C β M ha s ψ)
    (boxU C β M ha s (osEmbed (boxDatum C β M ha).toOSData ⟨xb, hxb⟩))
    (osEmbed (boxDatum C β M ha).toOSData ⟨xb, hxb⟩) ψ
  rw [dist_boxU] at h4
  have hc : dist (osEmbed (boxDatum C β M ha).toOSData ⟨xb, hxb⟩) ψ < ε / 3 := by
    rw [dist_comm]
    exact hq
  linarith

/-- **STRONG CONTINUITY AT EVERY VECTOR OF `ℝ³`.** -/
theorem boxU_tendsto_at (ha : 0 < a_UV) (s₀ : Fin 3 → ℝ)
    (ψ : OSHilbert (boxDatum C β M ha).toOSData) :
    Tendsto (fun s : Fin 3 → ℝ ↦ boxU C β M ha s ψ) (𝓝 s₀) (𝓝 (boxU C β M ha s₀ ψ)) := by
  have hc : Continuous fun s : Fin 3 → ℝ ↦ s - s₀ := continuous_id.sub continuous_const
  have hsub : Tendsto (fun s : Fin 3 → ℝ ↦ s - s₀) (𝓝 s₀) (𝓝 0) := by
    have h := hc.tendsto s₀
    rwa [sub_self] at h
  have h1 := (boxU_tendsto C β M ha ψ).comp hsub
  have h2 := ((boxU C β M ha s₀).continuous.tendsto ψ).comp h1
  refine Tendsto.congr (fun s ↦ ?_) h2
  show boxU C β M ha s₀ (boxU C β M ha (s - s₀) ψ) = boxU C β M ha s ψ
  have e : s₀ + (s - s₀) = s := by abel
  have e2 : boxU C β M ha s₀ (boxU C β M ha (s - s₀) ψ) =
      (boxU C β M ha s₀ * boxU C β M ha (s - s₀)) ψ := rfl
  rw [e2, ← boxU_add, e]

/-- **THE REPRESENTATION OF `ℝ³` IS STRONGLY CONTINUOUS.** -/
theorem boxU_continuous (ha : 0 < a_UV) (ψ : OSHilbert (boxDatum C β M ha).toOSData) :
    Continuous fun s : Fin 3 → ℝ ↦ boxU C β M ha s ψ :=
  continuous_iff_continuousAt.mpr fun s₀ ↦ boxU_tendsto_at C β M ha s₀ ψ

/-- **THE EXPECTATION IS CONTINUOUS IN THE TRANSLATION VECTOR.** -/
theorem continuous_evB_mul_boxShift (ha : 0 < a_UV) (z y : BObs G M) :
    Continuous fun s : Fin 3 → ℝ ↦ evB C β M ha (z * boxShift s y) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  obtain ⟨K, hK, hk⟩ := evB_mul_boxShift_sub_le C β M ha z (boxShift s₀ y)
  have hc : Continuous fun s : Fin 3 → ℝ ↦ s - s₀ := continuous_id.sub continuous_const
  have hsub : Tendsto (fun s : Fin 3 → ℝ ↦ s - s₀) (𝓝 s₀) (𝓝 0) := by
    have h := hc.tendsto s₀
    rwa [sub_self] at h
  have hg : Tendsto (fun s : Fin 3 → ℝ ↦ K * sNorm (s - s₀)) (𝓝 s₀) (𝓝 0) := by
    have h := (tendsto_sNorm.comp hsub).const_mul K
    simpa using h
  show Tendsto (fun s : Fin 3 → ℝ ↦ evB C β M ha (z * boxShift s y)) (𝓝 s₀)
    (𝓝 (evB C β M ha (z * boxShift s₀ y)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun s ↦ dist_nonneg) (fun s ↦ ?_) hg
  rw [Real.dist_eq]
  have h := hk (s - s₀)
  have e : boxShift (s - s₀) (boxShift s₀ y) = boxShift s y := by
    rw [← boxShift_add, sub_add_cancel]
  rwa [e] at h

end Lipschitz

end

end Aperanton.SliceBoxDatum4D

#print axioms Aperanton.SliceBoxDatum4D.fixOp_commute_osRealTime
#print axioms Aperanton.SliceBoxDatum4D.boxDatum
#print axioms Aperanton.SliceBoxDatum4D.boxDatum_gap
#print axioms Aperanton.SliceBoxDatum4D.su2_boxDatum_gap
#print axioms Aperanton.SliceBoxDatum4D.su2_boxDatum_gap_zero_schedule
#print axioms Aperanton.SliceBoxDatum4D.su2_boxDatum_trivial_zero_schedule
#print axioms Aperanton.SliceBoxDatum4D.boxShiftSymmetry
#print axioms Aperanton.SliceBoxDatum4D.inner_boxU
#print axioms Aperanton.SliceBoxDatum4D.boxU_add
#print axioms Aperanton.SliceBoxDatum4D.boxU_mul_neg
#print axioms Aperanton.SliceBoxDatum4D.boxU_vacuum
#print axioms Aperanton.SliceBoxDatum4D.boxU_commute_osRealTime
#print axioms Aperanton.SliceBoxDatum4D.vrep_boxShift_lip
#print axioms Aperanton.SliceBoxDatum4D.boxU_tendsto
#print axioms Aperanton.SliceBoxDatum4D.boxU_continuous
#print axioms Aperanton.SliceBoxDatum4D.continuous_evB_mul_boxShift
