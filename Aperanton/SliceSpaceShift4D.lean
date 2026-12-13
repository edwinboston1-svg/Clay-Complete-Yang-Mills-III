/-
  Aperanton/SliceSpaceShift4D.lean -- lane B1, statement 1: THE LATTICE TRANSLATIONS OF SPACE ON THE
  DATUM OF THE TIME-SLICE FIELDS.

  Lane A5's datum `SliceFieldDatum4D.sliceDatum C β M ha` lives on the time axis over the spatial
  torus of the rungs and carries the time translations and the time reflection.  Here it is given
  the translations of the spatial torus of every rung, for EVERY base side `M` (a variable).

  For a family `v` that gives, at each rung `m`, a site `v m` of the spatial torus of the rung:
    * `sliceShift w V`: the slice `V` translated by the site `w` (`(x, a) ↦ V (x + w, a)`);
    * `spaceShift v σ`: the symbol `σ` with each slice function composed with the translation of
      the slice by `v m`;
    * `spaceShiftAlg v = MvPolynomial.rename (spaceShift v)`: the algebra map of the observables.
  PROVED, for every compact gauge carrier, every schedule, every base side `M ≠ 0`, `a_UV > 0`:
    1. `ev_spaceShift`: `ev (MvPolynomial.rename (spaceShift v) x) = ev x` for every observable `x`;
       the same for the lattice states `evLat m` and at every time extent (`evLatK`);
    2. `spaceShiftAlg_transAlg`, `spaceShiftAlg_reflAlg`: the map commutes with the time
       translations and with the time reflection;
    3. `spaceShiftAlg_mem_posAlg`, `spaceShiftAlg_mem_posAlg_iff`: it preserves the observables of
       positive time;
    4. `spaceShiftAlg_zero`, `spaceShiftAlg_add`, `spaceShiftAlg_neg_cancel`: the maps form a group
       of automorphisms;
    5. `rep_spaceShiftAlg`: on every lattice the image of the translated observable is the image of
       the observable at the configuration translated in space (`confShift`), and
       `ymExpect4D_confShift`: the Wilson expectation is invariant under that translation (lane
       A6's `Peristrophe.ymExpect4D_shiftConfig`).

  Scope.  The translation is by a site of the torus of each rung, with no relation asked between
  the rungs: it is a lattice translation.  The translations by a real vector are in
  `Aperanton/SliceBoxFields4D.lean`.  The cubic group is lane B2's.  Nothing here is a rotation.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceFieldDatum4D
import Aperanton.LatticeSchwingerO4

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.SliceSpaceShift4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D

noncomputable section

/-! ## Part 1. The translations of a slice -/

section Slices

lemma shiftSite3D_add {Ms : Fin 3 → ℕ} (x w : Site3D Ms) (a : Fin 3) :
    shiftSite3D (x + w) a = shiftSite3D x a + w := by
  funext b
  by_cases h : b = a
  · subst h
    simp only [shiftSite3D, Function.update_self, Pi.add_apply]
    ring
  · simp only [shiftSite3D, Function.update_of_ne h, Pi.add_apply]

/-- The slice translated by the site `w` of its torus: the link `(x, a)` of the translated slice
is the link `(x + w, a)` of the slice. -/
def sliceShift {Ms : Fin 3 → ℕ} {G : Type*} (w : Site3D Ms) (V : Link3D Ms → G) :
    Link3D Ms → G :=
  fun e ↦ V (e.1 + w, e.2)

lemma sliceShift_apply {Ms : Fin 3 → ℕ} {G : Type*} (w : Site3D Ms) (V : Link3D Ms → G)
    (x : Site3D Ms) (a : Fin 3) : sliceShift w V (x, a) = V (x + w, a) := rfl

lemma sliceShift_zero {Ms : Fin 3 → ℕ} {G : Type*} (V : Link3D Ms → G) :
    sliceShift (0 : Site3D Ms) V = V := by
  funext e
  show V (e.1 + 0, e.2) = V e
  rw [add_zero]

lemma sliceShift_sliceShift {Ms : Fin 3 → ℕ} {G : Type*} (w w' : Site3D Ms)
    (V : Link3D Ms → G) : sliceShift w (sliceShift w' V) = sliceShift (w + w') V := by
  funext e
  show V (e.1 + w + w', e.2) = V (e.1 + (w + w'), e.2)
  rw [add_assoc]

lemma continuous_sliceShift {Ms : Fin 3 → ℕ} {G : Type*} [TopologicalSpace G] (w : Site3D Ms) :
    Continuous (sliceShift w : (Link3D Ms → G) → (Link3D Ms → G)) :=
  continuous_pi fun e ↦ continuous_apply (e.1 + w, e.2)

/-- The translation of a slice carries a gauge transformation to the translated gauge
transformation. -/
lemma sliceShift_gauge3D {Ms : Fin 3 → ℕ} {G : Type*} [Group G] (w : Site3D Ms)
    (g : Site3D Ms → G) (V : Link3D Ms → G) :
    sliceShift w (gauge3D g V) = gauge3D (fun x ↦ g (x + w)) (sliceShift w V) := by
  funext e
  show g (e.1 + w) * V (e.1 + w, e.2) * (g (shiftSite3D (e.1 + w) e.2))⁻¹ =
    g (e.1 + w) * V (e.1 + w, e.2) * (g (shiftSite3D e.1 e.2 + w))⁻¹
  rw [shiftSite3D_add]

end Slices

/-! ## Part 2. The configuration translated in space, and the Wilson expectation -/

section Configurations

lemma consSite4D_add_space {L : ℕ} {Ms : Fin 3 → ℕ} (t : ZMod L) (x w : Site3D Ms) :
    consSite4D t x + consSite4D (0 : ZMod L) w = consSite4D t (x + w) := by
  funext μ
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · show t + (0 : ZMod L) = t
    exact add_zero t
  · rfl

/-- The configuration translated in space by the site `w` of the spatial torus: the link
`(z, μ)` of the translated configuration is the link `(z + (0, w), μ)` of the configuration. -/
def confShift {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} (w : Site3D Ms)
    (U : Link4D (cons4 L Ms) → G) : Link4D (cons4 L Ms) → G :=
  fun e ↦ U (e.1 + consSite4D (0 : ZMod L) w, e.2)

/-- The slices of the configuration translated in space are the translated slices. -/
lemma sliceAt_confShift {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} (w : Site3D Ms) (t : ZMod L)
    (U : Link4D (cons4 L Ms) → G) :
    sliceAt t (confShift w U) = sliceShift w (sliceAt t U) := by
  funext e
  show U (consSite4D t e.1 + consSite4D (0 : ZMod L) w, Fin.succ e.2) =
    U (consSite4D t (e.1 + w), Fin.succ e.2)
  rw [consSite4D_add_space]

lemma confShift_eq_shiftConfig {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [MeasurableSpace G]
    (w : Site3D Ms) (U : Link4D (cons4 L Ms) → G) :
    confShift w U =
      Aperanton.Peristrophe.shiftConfig (-(consSite4D (0 : ZMod L) w)) U := by
  funext e
  have h := Aperanton.Peristrophe.shiftConfig_apply (-(consSite4D (0 : ZMod L) w)) U
    (e.1 + consSite4D (0 : ZMod L) w) e.2
  rw [add_neg_cancel_right] at h
  exact h.symm

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE WILSON EXPECTATION IS INVARIANT UNDER THE TRANSLATIONS OF SPACE**, on every lattice
`cons4 L Ms`, at every coupling and for every single-plaquette function (lane A6's
`ymExpect4D_shiftConfig`, read on the spatial sites). -/
theorem ymExpect4D_confShift (s : G → ℝ) (β : ℝ) (L : ℕ) [NeZero L] (Ms : Fin 3 → ℕ)
    [∀ a, NeZero (Ms a)] (w : Site3D Ms) (F : (Link4D (cons4 L Ms) → G) → ℝ) :
    ymExpect4D G s β (cons4 L Ms) (fun U ↦ F (confShift w U)) =
      ymExpect4D G s β (cons4 L Ms) F := by
  have h := Aperanton.Peristrophe.ymExpect4D_shiftConfig (G := G) (N := cons4 L Ms) s β
    (-(consSite4D (0 : ZMod L) w)) F
  have hfun : (fun U : Link4D (cons4 L Ms) → G ↦ F (confShift w U)) =
      fun U ↦ F (Aperanton.Peristrophe.shiftConfig (-(consSite4D (0 : ZMod L) w)) U) := by
    funext U
    rw [confShift_eq_shiftConfig]
  rw [hfun]
  exact h

end Configurations

/-! ## Part 3. The lattice translations of the symbols and of the observables -/

section Symbols

variable {G : Type} [Group G] [TopologicalSpace G] {M : ℕ}

/-- **THE SYMBOL TRANSLATED IN SPACE** by the site `v m` of the spatial torus of each rung `m`:
each slice function is composed with the translation of the slice by `v m`. -/
def spaceShift (v : (m : ℕ) → Site3D (spatSides M m)) (σ : SliceSym G M) : SliceSym G M where
  c := σ.c
  h := σ.h
  hh := σ.hh
  f := fun m V ↦ σ.f m (sliceShift (v m) V)
  f_cont := fun m ↦ (σ.f_cont m).comp (continuous_sliceShift (v m))
  f_gauge := fun m g V ↦ by
    rw [sliceShift_gauge3D]
    exact σ.f_gauge m _ _
  B := σ.B
  f_bound := fun m V ↦ σ.f_bound m _

lemma spaceShift_f (v : (m : ℕ) → Site3D (spatSides M m)) (σ : SliceSym G M) (m : ℕ)
    (V : Link3D (spatSides M m) → G) :
    (spaceShift v σ).f m V = σ.f m (sliceShift (v m) V) := rfl

lemma spaceShift_shift (v : (m : ℕ) → Site3D (spatSides M m)) (t : ℝ) (σ : SliceSym G M) :
    spaceShift v (σ.shift t) = (spaceShift v σ).shift t := rfl

lemma spaceShift_refl (v : (m : ℕ) → Site3D (spatSides M m)) (σ : SliceSym G M) :
    spaceShift v σ.refl = (spaceShift v σ).refl := rfl

lemma spaceShift_isPos_iff (v : (m : ℕ) → Site3D (spatSides M m)) (σ : SliceSym G M) :
    (spaceShift v σ).IsPos ↔ σ.IsPos := Iff.rfl

lemma spaceShift_zero (σ : SliceSym G M) :
    spaceShift (fun m ↦ (0 : Site3D (spatSides M m))) σ = σ := by
  cases σ
  simp only [spaceShift, sliceShift_zero]

lemma spaceShift_spaceShift (v v' : (m : ℕ) → Site3D (spatSides M m)) (σ : SliceSym G M) :
    spaceShift v (spaceShift v' σ) = spaceShift (fun m ↦ v' m + v m) σ := by
  cases σ
  simp only [spaceShift, sliceShift_sliceShift]

/-- The translation of the observables: the algebra map that renames every symbol by its
translate. -/
def spaceShiftAlg (v : (m : ℕ) → Site3D (spatSides M m)) : Obs G M →ₐ[ℝ] Obs G M :=
  MvPolynomial.rename (spaceShift v)

lemma spaceShiftAlg_apply (v : (m : ℕ) → Site3D (spatSides M m)) (p : Obs G M) :
    spaceShiftAlg v p = MvPolynomial.rename (spaceShift v) p := rfl

lemma spaceShiftAlg_X (v : (m : ℕ) → Site3D (spatSides M m)) (σ : SliceSym G M) :
    spaceShiftAlg v (MvPolynomial.X σ : Obs G M) = MvPolynomial.X (spaceShift v σ) := by
  simp [spaceShiftAlg]

/-- The translation by the site `0` at every rung is the identity. -/
theorem spaceShiftAlg_zero (p : Obs G M) :
    spaceShiftAlg (fun m ↦ (0 : Site3D (spatSides M m))) p = p := by
  have h : (spaceShift (fun m ↦ (0 : Site3D (spatSides M m))) : SliceSym G M → SliceSym G M) =
      id := funext spaceShift_zero
  simp [spaceShiftAlg, h]

/-- The translations compose by the addition of the sites. -/
theorem spaceShiftAlg_add (v v' : (m : ℕ) → Site3D (spatSides M m)) (p : Obs G M) :
    spaceShiftAlg v (spaceShiftAlg v' p) = spaceShiftAlg (fun m ↦ v' m + v m) p := by
  have h : (spaceShift v : SliceSym G M → SliceSym G M) ∘ spaceShift v' =
      spaceShift (fun m ↦ v' m + v m) := funext (spaceShift_spaceShift v v')
  simp only [spaceShiftAlg, MvPolynomial.rename_rename, h]

/-- The translation by `-v` undoes the translation by `v`: the translations are automorphisms. -/
theorem spaceShiftAlg_neg_cancel (v : (m : ℕ) → Site3D (spatSides M m)) (p : Obs G M) :
    spaceShiftAlg (fun m ↦ -v m) (spaceShiftAlg v p) = p := by
  rw [spaceShiftAlg_add]
  have h : (fun m ↦ v m + -v m) = fun m ↦ (0 : Site3D (spatSides M m)) :=
    funext fun m ↦ add_neg_cancel (v m)
  rw [h, spaceShiftAlg_zero]

/-- **THE LATTICE TRANSLATIONS OF SPACE COMMUTE WITH THE TIME TRANSLATIONS.** -/
theorem spaceShiftAlg_transAlg (v : (m : ℕ) → Site3D (spatSides M m)) (t : ℝ) (p : Obs G M) :
    spaceShiftAlg v (transAlg t p) = transAlg t (spaceShiftAlg v p) := by
  have h : (spaceShift v : SliceSym G M → SliceSym G M) ∘ SliceSym.shift t =
      SliceSym.shift t ∘ spaceShift v := funext (spaceShift_shift v t)
  simp only [spaceShiftAlg, transAlg, MvPolynomial.rename_rename, h]

/-- **THE LATTICE TRANSLATIONS OF SPACE COMMUTE WITH THE TIME REFLECTION.** -/
theorem spaceShiftAlg_reflAlg (v : (m : ℕ) → Site3D (spatSides M m)) (p : Obs G M) :
    spaceShiftAlg v (reflAlg p) = reflAlg (spaceShiftAlg v p) := by
  have h : (spaceShift v : SliceSym G M → SliceSym G M) ∘ SliceSym.refl =
      SliceSym.refl ∘ spaceShift v := funext (spaceShift_refl v)
  simp only [spaceShiftAlg, reflAlg, MvPolynomial.rename_rename, h]

/-- **THE LATTICE TRANSLATIONS OF SPACE PRESERVE THE OBSERVABLES OF POSITIVE TIME.** -/
theorem spaceShiftAlg_mem_posAlg (v : (m : ℕ) → Site3D (spatSides M m)) {p : Obs G M}
    (hp : p ∈ posAlg G M) : spaceShiftAlg v p ∈ posAlg G M := by
  classical
  unfold posAlg at hp ⊢
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro σ hσ
  have h1 := MvPolynomial.vars_rename (spaceShift v) p hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h1
  have h2 : τ.IsPos := hp hτ
  exact h2

/-- An observable is of positive time if and only if its translate is. -/
theorem spaceShiftAlg_mem_posAlg_iff (v : (m : ℕ) → Site3D (spatSides M m)) (p : Obs G M) :
    spaceShiftAlg v p ∈ posAlg G M ↔ p ∈ posAlg G M := by
  refine ⟨fun h ↦ ?_, spaceShiftAlg_mem_posAlg v⟩
  have h2 := spaceShiftAlg_mem_posAlg (fun m ↦ -v m) h
  rwa [spaceShiftAlg_neg_cancel] at h2

/-! ### The lattice images -/

/-- The lattice image of the translated symbol is the lattice image of the symbol at the
configuration translated in space. -/
lemma genFn_spaceShift (a_UV : ℝ) (m k : ℕ) (v : (m : ℕ) → Site3D (spatSides M m))
    (σ : SliceSym G M) (U : Link4D (latN M m k) → G) :
    genFn a_UV M m k (spaceShift v σ) U = genFn a_UV M m k σ (confShift (v m) U) := by
  show spacing a_UV m * wsum (spacing a_UV m) σ.c σ.h
      (fun n ↦ σ.f m (sliceShift (v m) (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U))) =
    spacing a_UV m * wsum (spacing a_UV m) σ.c σ.h
      (fun n ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) (confShift (v m) U)))
  simp only [sliceAt_confShift]

/-- **THE LATTICE IMAGE OF THE TRANSLATED OBSERVABLE** is the lattice image of the observable at
the configuration translated in space, at every rung and every time extent. -/
theorem rep_spaceShiftAlg (a_UV : ℝ) (m k : ℕ) (v : (m : ℕ) → Site3D (spatSides M m))
    (p : Obs G M) (U : Link4D (latN M m k) → G) :
    rep a_UV M m k (spaceShiftAlg v p) U = rep a_UV M m k p (confShift (v m) U) := by
  refine MvPolynomial.induction_on (motive := fun p ↦
    rep a_UV M m k (spaceShiftAlg v p) U = rep a_UV M m k p (confShift (v m) U)) p ?_ ?_ ?_
  · intro a
    simp [spaceShiftAlg, rep_C]
  · intro p q hp hq
    rw [map_add, rep_add, rep_add, hp, hq]
  · intro p σ hp
    rw [map_mul, rep_mul, rep_mul, hp, spaceShiftAlg_X, rep_X, rep_X, genFn_spaceShift]

end Symbols

/-! ## Part 4. The expectations are invariant -/

section Expectations

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- The Wilson expectation of the lattice image, at every rung and every time extent, is
invariant under the lattice translations of space. -/
theorem evLatK_spaceShift (m k : ℕ) (v : (m : ℕ) → Site3D (spatSides M m)) (x : Obs G M) :
    evLatK C a_UV β M m k (MvPolynomial.rename (spaceShift v) x) = evLatK C a_UV β M m k x := by
  rw [evLatK_apply, evLatK_apply]
  have h : rep a_UV M m k (MvPolynomial.rename (spaceShift v) x) =
      fun U ↦ rep a_UV M m k x (confShift (v m) U) :=
    funext fun U ↦ rep_spaceShiftAlg a_UV m k v x U
  rw [h]
  exact ymExpect4D_confShift G C.wilsonPlaq (max (β m) 0) (2 * (k + 1)) (spatSides M m) (v m) _

/-- The lattice state of every rung is invariant under the lattice translations of space. -/
theorem evLat_spaceShift (ha : 0 < a_UV) (m : ℕ) (v : (m : ℕ) → Site3D (spatSides M m))
    (x : Obs G M) :
    evLat C β M ha m (MvPolynomial.rename (spaceShift v) x) = evLat C β M ha m x :=
  hypLim_congr _ _ fun k ↦ evLatK_spaceShift C β M m k v x

/-- **STATEMENT 1: THE CONTINUUM EXPECTATION IS INVARIANT UNDER THE LATTICE TRANSLATIONS OF
SPACE**, for every family `v` of sites of the spatial tori of the rungs and every observable. -/
theorem ev_spaceShift (ha : 0 < a_UV) (v : (m : ℕ) → Site3D (spatSides M m)) (x : Obs G M) :
    ev C β M ha (MvPolynomial.rename (spaceShift v) x) = ev C β M ha x :=
  hypLim_congr _ _ fun m ↦ evLat_spaceShift C β M ha m v x

/-- The lattice translations of space as a symmetry of the datum of the time-slice fields, in the
kernel's own structure: the group is the product over the rungs of the groups of the sites. -/
def spaceShiftSymmetry (ha : 0 < a_UV) :
    (sliceDatum C β M ha).Symmetry (Multiplicative ((m : ℕ) → Site3D (spatSides M m))) where
  act := fun v ↦ spaceShiftAlg (Multiplicative.toAdd v)
  act_one := fun (a : Obs G M) ↦ spaceShiftAlg_zero a
  act_mul := fun g h (a : Obs G M) ↦ by
    have e := spaceShiftAlg_add (G := G) (Multiplicative.toAdd g) (Multiplicative.toAdd h) a
    have hfun : (fun m ↦ Multiplicative.toAdd h m + Multiplicative.toAdd g m) =
        Multiplicative.toAdd (g * h) := by
      funext m
      show Multiplicative.toAdd h m + Multiplicative.toAdd g m =
        Multiplicative.toAdd g m + Multiplicative.toAdd h m
      exact add_comm _ _
    rw [hfun] at e
    exact e.symm
  ev_act := fun g (a : Obs G M) ↦ ev_spaceShift C β M ha (Multiplicative.toAdd g) a

end Expectations

end

end Aperanton.SliceSpaceShift4D

#print axioms Aperanton.SliceSpaceShift4D.sliceShift_gauge3D
#print axioms Aperanton.SliceSpaceShift4D.sliceAt_confShift
#print axioms Aperanton.SliceSpaceShift4D.ymExpect4D_confShift
#print axioms Aperanton.SliceSpaceShift4D.spaceShiftAlg_add
#print axioms Aperanton.SliceSpaceShift4D.spaceShiftAlg_neg_cancel
#print axioms Aperanton.SliceSpaceShift4D.spaceShiftAlg_transAlg
#print axioms Aperanton.SliceSpaceShift4D.spaceShiftAlg_reflAlg
#print axioms Aperanton.SliceSpaceShift4D.spaceShiftAlg_mem_posAlg
#print axioms Aperanton.SliceSpaceShift4D.spaceShiftAlg_mem_posAlg_iff
#print axioms Aperanton.SliceSpaceShift4D.rep_spaceShiftAlg
#print axioms Aperanton.SliceSpaceShift4D.evLatK_spaceShift
#print axioms Aperanton.SliceSpaceShift4D.evLat_spaceShift
#print axioms Aperanton.SliceSpaceShift4D.ev_spaceShift
#print axioms Aperanton.SliceSpaceShift4D.spaceShiftSymmetry
