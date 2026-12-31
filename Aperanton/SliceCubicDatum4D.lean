/-
  Aperanton/SliceCubicDatum4D.lean -- THE CUBIC GROUP OF SPACE IS A SYMMETRY OF THE LIMIT DATUM OF
  WILSON EXPECTATIONS: its 48 elements act on the observables of the volume, leave the
  expectation invariant, and act on the Osterwalder-Schrader space by unitary operators that fix
  the vacuum and commute with the evolution.

  The lattice ingredient is lane G1's `ymExpect4D_actConf` (the Wilson expectation is invariant
  under every signed permutation of the axes between compatible lattices); the passage to the
  slices is `SliceCubicAction4D.sliceAt_actConf`.

  What is proved, for every gauge carrier, every schedule, every `M ≠ 0` and `a_UV > 0`:
   1. `cubicSym`, `cubicVSym`: the action of `axis0Fix` on the slice symbols and on the symbols
      of the volume (each slice function is composed with the action on the slice).
   2. `rep_cubic`, `evLatK_cubic`, `evLat_cubic`, `ev_cubic`: the lattice images, the lattice
      states and the continuum expectation of the datum on one torus are invariant.
   3. `evV_cubic`: the expectation of the volume is invariant.
   4. `cubicAlgV`, `cubicAlgV_one`, `cubicAlgV_mul`, `cubicV_isTimeFixing`, `cubicSymmetry`: the
      group `axis0Fix` acts on the datum of the volume by symmetries that fix the time.
   5. `cubicU`: its operators on the Osterwalder-Schrader space; `inner_cubicU`, `cubicU_one`,
      `cubicU_mul`, `cubicU_mul_inv` (a unitary representation of the group of 48 elements),
      `cubicU_vacuum`, `cubicU_commute_semigroup`, `cubicU_commute_osEvolve`,
      `cubicU_commute_osRealTime`.

  What is NOT proved.  Any rotation that is not one of these 48; the action on the box fields
  (where a box is carried to its image); a nonzero connected correlation: every statement here
  holds for every schedule, the zero schedule included.  The four-dimensional continuum gap is
  not proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceCubicAction4D
import Aperanton.SliceTimeContinuity4D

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

namespace Aperanton.SliceCubicDatum4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D
open Aperanton.ClayYangMillsDefs Aperanton.SliceGapEveryVolume Aperanton.SliceVolumeDatum4D
open Aperanton.SliceBoxDatum4D Aperanton.OSRealTime Aperanton.SliceTimeContinuity4D
open Aperanton.SliceCubicAction4D Aperanton.LatticeGroup4D Aperanton.LatticeGroup4D.SignedPerm4

noncomputable section

/-! ## Part 1. The action on the symbols -/

section Symbols

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : ℕ}

/-- **THE SLICE SYMBOL TRANSFORMED BY AN ELEMENT OF THE CUBIC GROUP OF SPACE.** -/
def cubicSym (g : axis0Fix) (σ : SliceSym G M) : SliceSym G M where
  c := σ.c
  h := σ.h
  hh := σ.hh
  f := fun m V ↦ σ.f m (sliceAct (S := 2 * rungN M m) g V)
  f_cont := fun m ↦ (σ.f_cont m).comp (continuous_sliceAct (S := 2 * rungN M m) g)
  f_gauge := fun m γ V ↦
    (congrArg (σ.f m) (sliceAct_gauge3D (S := 2 * rungN M m) g γ V)).trans (σ.f_gauge m _ _)
  B := σ.B
  f_bound := fun m V ↦ σ.f_bound m _

lemma cubicSym_shift (g : axis0Fix) (t : ℝ) (σ : SliceSym G M) :
    cubicSym g (σ.shift t) = (cubicSym g σ).shift t := rfl

lemma cubicSym_refl (g : axis0Fix) (σ : SliceSym G M) :
    cubicSym g σ.refl = (cubicSym g σ).refl := rfl

/-- The symbol of the volume transformed by an element of the cubic group of space. -/
def cubicVSym (g : axis0Fix) (σ : VolSym G M) : VolSym G M where
  c := σ.c
  h := σ.h
  hh := σ.hh
  f := fun r m V ↦ σ.f r m (sliceAct (S := 2 * rungN (2 ^ r * M) m) g V)
  f_cont := fun r m ↦
    (σ.f_cont r m).comp (continuous_sliceAct (S := 2 * rungN (2 ^ r * M) m) g)
  f_gauge := fun r m γ V ↦
    (congrArg (σ.f r m) (sliceAct_gauge3D (S := 2 * rungN (2 ^ r * M) m) g γ V)).trans
      (σ.f_gauge r m _ _)
  B := σ.B
  f_bound := fun r m V ↦ σ.f_bound r m _

lemma cubicVSym_at (g : axis0Fix) (σ : VolSym G M) (r : ℕ) :
    (cubicVSym g σ).at r = cubicSym g (σ.at r) := rfl

lemma cubicVSym_shift (g : axis0Fix) (t : ℝ) (σ : VolSym G M) :
    cubicVSym g (σ.shift t) = (cubicVSym g σ).shift t := rfl

lemma cubicVSym_refl (g : axis0Fix) (σ : VolSym G M) :
    cubicVSym g σ.refl = (cubicVSym g σ).refl := rfl

/-- Two symbols of the volume with the same window, bound and slice functions are equal. -/
lemma volSym_ext : ∀ {σ τ : VolSym G M}, σ.c = τ.c → σ.h = τ.h → σ.B = τ.B → σ.f = τ.f → σ = τ
  | ⟨c, h, hh, f, fc, fg, B, fb⟩, ⟨c', h', hh', f', fc', fg', B', fb'⟩, hc, hh2, hB, hf => by
    obtain rfl : c = c' := hc
    obtain rfl : h = h' := hh2
    obtain rfl : B = B' := hB
    obtain rfl : f = f' := hf
    rfl

lemma cubicVSym_one (σ : VolSym G M) : cubicVSym 1 σ = σ :=
  volSym_ext rfl rfl rfl (funext fun r ↦ funext fun m ↦ funext fun V ↦
    congrArg (σ.f r m) (sliceAct_one (S := 2 * rungN (2 ^ r * M) m) V))

lemma cubicVSym_cubicVSym (g k : axis0Fix) (σ : VolSym G M) :
    cubicVSym k (cubicVSym g σ) = cubicVSym (g * k) σ :=
  volSym_ext rfl rfl rfl (funext fun r ↦ funext fun m ↦ funext fun V ↦
    congrArg (σ.f r m) (sliceAct_mul (S := 2 * rungN (2 ^ r * M) m) g k V).symm)

/-- The configuration of the lattice of a rung transformed by `g`. -/
def cubicConf (g : axis0Fix) (m k : ℕ) (U : Link4D (latN M m k) → G) :
    Link4D (latN M m k) → G :=
  actConf g.1 (consCompat g (2 * (k + 1)) (2 * rungN M m)) U

lemma sliceAt_cubicConf (g : axis0Fix) (m k : ℕ) (t : ZMod (2 * (k + 1)))
    (U : Link4D (latN M m k) → G) :
    sliceAt t (cubicConf g m k U) = sliceAct (S := 2 * rungN M m) g (sliceAt t U) :=
  sliceAt_actConf g (2 * (k + 1)) (2 * rungN M m) t U

/-- The lattice image of the transformed symbol is the lattice image of the symbol at the
transformed configuration. -/
lemma genFn_cubicSym (a_UV : ℝ) (m k : ℕ) (g : axis0Fix) (σ : SliceSym G M)
    (U : Link4D (latN M m k) → G) :
    genFn a_UV M m k (cubicSym g σ) U = genFn a_UV M m k σ (cubicConf g m k U) := by
  have hfun : (fun n : ℤ ↦ σ.f m (sliceAct (S := 2 * rungN M m) g
        (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U))) =
      fun n : ℤ ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) (cubicConf g m k U)) :=
    funext fun n ↦ congrArg (σ.f m) (sliceAt_cubicConf g m k _ U).symm
  show spacing a_UV m * wsum (spacing a_UV m) σ.c σ.h
      (fun n : ℤ ↦ σ.f m (sliceAct (S := 2 * rungN M m) g
        (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U))) =
    spacing a_UV m * wsum (spacing a_UV m) σ.c σ.h
      (fun n : ℤ ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) (cubicConf g m k U)))
  rw [hfun]

/-- **THE LATTICE IMAGE OF THE TRANSFORMED OBSERVABLE.** -/
theorem rep_cubic (a_UV : ℝ) (m k : ℕ) (g : axis0Fix) (p : Obs G M)
    (U : Link4D (latN M m k) → G) :
    rep a_UV M m k (MvPolynomial.rename (cubicSym g) p) U =
      rep a_UV M m k p (cubicConf g m k U) := by
  refine MvPolynomial.induction_on (motive := fun p : Obs G M ↦
    rep a_UV M m k (MvPolynomial.rename (cubicSym g) p) U =
      rep a_UV M m k p (cubicConf g m k U)) p ?_ ?_ ?_
  · intro a
    simp [rep_C]
  · intro p q hp hq
    rw [map_add, rep_add, rep_add, hp, hq]
  · intro p σ hp
    rw [map_mul, rep_mul, rep_mul, hp, MvPolynomial.rename_X, rep_X, rep_X, genFn_cubicSym]

end Symbols

/-! ## Part 2. The expectations are invariant -/

section Expectations

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

theorem evLatK_cubic (m k : ℕ) (g : axis0Fix) (x : Obs G M) :
    evLatK C a_UV β M m k (MvPolynomial.rename (cubicSym g) x) = evLatK C a_UV β M m k x := by
  rw [evLatK_apply, evLatK_apply]
  have h : rep a_UV M m k (MvPolynomial.rename (cubicSym g) x) =
      fun U ↦ rep a_UV M m k x (cubicConf g m k U) :=
    funext fun U ↦ rep_cubic a_UV m k g x U
  rw [h]
  exact (ymExpect4D_actConf G g.1 (consCompat g (2 * (k + 1)) (2 * rungN M m))
    C.wilsonPlaq_conj C.wilsonPlaq_inv (max (β m) 0) (rep a_UV M m k x)).symm

theorem evLat_cubic (ha : 0 < a_UV) (m : ℕ) (g : axis0Fix) (x : Obs G M) :
    evLat C β M ha m (MvPolynomial.rename (cubicSym g) x) = evLat C β M ha m x :=
  hypLim_congr _ _ fun k ↦ evLatK_cubic C β M m k g x

/-- **THE CONTINUUM EXPECTATION ON ONE TORUS IS INVARIANT UNDER THE CUBIC GROUP OF SPACE.** -/
theorem ev_cubic (ha : 0 < a_UV) (g : axis0Fix) (x : Obs G M) :
    ev C β M ha (MvPolynomial.rename (cubicSym g) x) = ev C β M ha x :=
  hypLim_congr _ _ fun m ↦ evLat_cubic C β M ha m g x

/-- **THE EXPECTATION OF THE VOLUME IS INVARIANT UNDER THE CUBIC GROUP OF SPACE.** -/
theorem evV_cubic (ha : 0 < a_UV) (g : axis0Fix) (x : VObs G M) :
    evV C β M ha (MvPolynomial.rename (cubicVSym g) x) = evV C β M ha x := by
  refine hypLim_congr _ _ fun r ↦ ?_
  show evVseq C β M ha r _ = evVseq C β M ha r _
  rw [evVseq_apply, evVseq_apply]
  have e : vproj r (MvPolynomial.rename (cubicVSym g) x) =
      MvPolynomial.rename (cubicSym g) (vproj r x) := by
    unfold vproj
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    rfl
  rw [e]
  exact ev_cubic C β (2 ^ r * M) ha g _

end Expectations

/-! ## Part 3. The group acts on the datum of the volume -/

section Algebra

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M : ℕ}

/-- The action of `g` on the observables of the volume. -/
def cubicAlgV (g : axis0Fix) : VObs G M →ₐ[ℝ] VObs G M := MvPolynomial.rename (cubicVSym g⁻¹)

theorem cubicAlgV_one (p : VObs G M) : cubicAlgV (1 : axis0Fix) p = p := by
  have h : (cubicVSym (1 : axis0Fix) : VolSym G M → VolSym G M) = id := funext cubicVSym_one
  unfold cubicAlgV
  rw [inv_one, h]
  simp

theorem cubicAlgV_mul (g k : axis0Fix) (p : VObs G M) :
    cubicAlgV (g * k) p = cubicAlgV g (cubicAlgV k p) := by
  have h : (cubicVSym g⁻¹ : VolSym G M → VolSym G M) ∘ cubicVSym k⁻¹ =
      cubicVSym (g * k)⁻¹ := by
    funext σ
    show cubicVSym g⁻¹ (cubicVSym k⁻¹ σ) = cubicVSym (g * k)⁻¹ σ
    rw [cubicVSym_cubicVSym, mul_inv_rev]
  simp only [cubicAlgV, MvPolynomial.rename_rename, h]

theorem cubicAlgV_transV (g : axis0Fix) (t : ℝ) (p : VObs G M) :
    cubicAlgV g (transV t p) = transV t (cubicAlgV g p) := by
  simp only [cubicAlgV, transV, MvPolynomial.rename_rename]
  rfl

theorem cubicAlgV_reflV (g : axis0Fix) (p : VObs G M) :
    cubicAlgV g (reflV p) = reflV (cubicAlgV g p) := by
  simp only [cubicAlgV, reflV, MvPolynomial.rename_rename]
  rfl

theorem cubicAlgV_mem_posV (g : axis0Fix) {p : VObs G M} (hp : p ∈ posV G M) :
    cubicAlgV g p ∈ posV G M := by
  classical
  unfold posV at hp ⊢
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro σ hσ
  have h1 := MvPolynomial.vars_rename (cubicVSym g⁻¹) p hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h1
  have h2 : τ.IsPos := hp hτ
  exact h2

end Algebra

section Datum

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- **AN ELEMENT OF THE CUBIC GROUP OF SPACE IS A SYMMETRY OF THE DATUM OF THE VOLUME THAT FIXES
THE TIME.** -/
theorem cubicV_isTimeFixing (ha : 0 < a_UV) (g : axis0Fix) :
    IsTimeFixing (volDatum C β M ha) (cubicAlgV g) where
  ev_eq := fun x ↦ evV_cubic C β M ha g⁻¹ x
  refl_comm := fun x ↦ cubicAlgV_reflV g x
  trans_comm := fun t x ↦ cubicAlgV_transV g t x
  pos := fun x hx ↦ cubicAlgV_mem_posV g hx

/-- The cubic group of space acting on the datum of the volume, in the kernel's own structure. -/
def cubicSymmetry (ha : 0 < a_UV) : (volDatum C β M ha).Symmetry axis0Fix where
  act := fun g ↦ cubicAlgV g
  act_one := fun (a : VObs G M) ↦ cubicAlgV_one a
  act_mul := fun g k (a : VObs G M) ↦ cubicAlgV_mul g k a
  ev_act := fun g (a : VObs G M) ↦ evV_cubic C β M ha g⁻¹ a

/-- **THE OPERATOR OF AN ELEMENT OF THE CUBIC GROUP ON THE OSTERWALDER-SCHRADER SPACE.** -/
def cubicU (ha : 0 < a_UV) (g : axis0Fix) :
    OSHilbert (volDatum C β M ha).toOSData →L[ℝ] OSHilbert (volDatum C β M ha).toOSData :=
  fixOp (cubicV_isTimeFixing C β M ha g)

theorem inner_cubicU (ha : 0 < a_UV) (g : axis0Fix)
    (φ ψ : OSHilbert (volDatum C β M ha).toOSData) :
    ⟪cubicU C β M ha g φ, cubicU C β M ha g ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ :=
  inner_fixOp _ φ ψ

theorem norm_cubicU (ha : 0 < a_UV) (g : axis0Fix)
    (ψ : OSHilbert (volDatum C β M ha).toOSData) : ‖cubicU C β M ha g ψ‖ = ‖ψ‖ :=
  norm_fixOp _ ψ

theorem cubicU_one (ha : 0 < a_UV) : cubicU C β M ha 1 = 1 :=
  fixOp_eq_one _ (fun a ↦ cubicAlgV_one a)

/-- **A REPRESENTATION OF THE GROUP OF 48 ELEMENTS.** -/
theorem cubicU_mul (ha : 0 < a_UV) (g k : axis0Fix) :
    cubicU C β M ha (g * k) = cubicU C β M ha g * cubicU C β M ha k :=
  fixOp_comp _ _ _ (fun a ↦ cubicAlgV_mul g k a)

theorem cubicU_mul_inv (ha : 0 < a_UV) (g : axis0Fix) :
    cubicU C β M ha g * cubicU C β M ha g⁻¹ = 1 := by
  rw [← cubicU_mul, mul_inv_cancel, cubicU_one]

theorem cubicU_inv_mul (ha : 0 < a_UV) (g : axis0Fix) :
    cubicU C β M ha g⁻¹ * cubicU C β M ha g = 1 := by
  rw [← cubicU_mul, inv_mul_cancel, cubicU_one]

theorem cubicU_vacuum (ha : 0 < a_UV) (g : axis0Fix) :
    cubicU C β M ha g (osVacuum (volDatum C β M ha).toOSData) =
      osVacuum (volDatum C β M ha).toOSData :=
  fixOp_vacuum _

theorem cubicU_commute_semigroup (ha : 0 < a_UV) (g : axis0Fix) {t : ℝ} (ht : 0 ≤ t) :
    cubicU C β M ha g * osSemigroup (volDatum C β M ha).toOSData t =
      osSemigroup (volDatum C β M ha).toOSData t * cubicU C β M ha g :=
  fixOp_commute_semigroup _ ht

theorem cubicU_commute_osEvolve (ha : 0 < a_UV) (g : axis0Fix) {z : ℂ} (hz : 0 ≤ z.re) :
    Cx.map (cubicU C β M ha g) * osEvolve (volDatum C β M ha).toOSData z =
      osEvolve (volDatum C β M ha).toOSData z * Cx.map (cubicU C β M ha g) :=
  fixOp_commute_osEvolve _ hz

theorem cubicU_commute_osRealTime (ha : 0 < a_UV) (g : axis0Fix) (t : ℝ) :
    Cx.map (cubicU C β M ha g) * osRealTime (volDatum C β M ha).toOSData t =
      osRealTime (volDatum C β M ha).toOSData t * Cx.map (cubicU C β M ha g) :=
  fixOp_commute_osRealTime _ t

end Datum

end

end Aperanton.SliceCubicDatum4D

#print axioms Aperanton.SliceCubicDatum4D.rep_cubic
#print axioms Aperanton.SliceCubicDatum4D.ev_cubic
#print axioms Aperanton.SliceCubicDatum4D.evV_cubic
#print axioms Aperanton.SliceCubicDatum4D.cubicV_isTimeFixing
#print axioms Aperanton.SliceCubicDatum4D.cubicSymmetry
#print axioms Aperanton.SliceCubicDatum4D.inner_cubicU
#print axioms Aperanton.SliceCubicDatum4D.cubicU_mul
#print axioms Aperanton.SliceCubicDatum4D.cubicU_vacuum
#print axioms Aperanton.SliceCubicDatum4D.cubicU_commute_osRealTime
