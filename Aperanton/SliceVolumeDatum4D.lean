/-
  Aperanton/SliceVolumeDatum4D.lean -- THE LIMIT IN THE SPATIAL VOLUME OF THE DATUM OF THE
  TIME-SLICE FIELDS, AND ITS GAP.

  Lane A5's datum `SliceFieldDatum4D.sliceDatum C β M ha` lives on the time axis over the
  three-torus of the physical side `2 M a_UV`.  At the base side `2^r M` it lives on the torus
  `2^r` times larger, and `SliceGapEveryVolume.slice_gap_every_volume` gives every one of them the
  gap `(13/80)/(M a_UV)` when the rungs of the base `M` are cold.  This module takes the limit in
  `r`.

  The observables.  A SYMBOL OF THE VOLUME (`VolSym`) is a time window and, for every volume
  level `r` and every rung `m`, a continuous gauge-invariant function of the slice of the torus
  `2^r M` at the rung `m`, bounded uniformly in `r` and `m`.  A local field read on every torus is
  one such family.  `VObs` is the polynomial algebra in these symbols; `vproj r` reads an
  observable on the torus `2^r M`.

  The expectation.  `evV` is the limit along the hyperfilter in `r` of the expectations
  `ev C β (2^r M) ha ∘ vproj r` of lane A5.  The order of the limits is: the time extent, then
  the spacing, then the spatial volume.

  What is proved, for every gauge carrier, every schedule, every `M ≠ 0`, `a_UV > 0`.
   0. `gap_iff_contraction`: for ANY time-axis datum, `OSHasMassGap 𝔗.toOSData Δ` holds if and
      only if `0 < Δ` and, for every observable `x` of positive time and every `t ≥ 0`,
        `|ev (θx · τ_t x) − (ev x)²| ≤ (ev (θx · x) − (ev x)²) · exp(−Δ t)`.
      The gap is a statement about expectations, so it passes to limits of expectations.
   1. `volDatum`: a `TimeAxisDatum` (normalisation, positivity, reflection invariance,
      invariance under every real time translation, reflection positivity), with no hypothesis.
      `tendsto_evVseq`: its expectation is the limit of the expectations on the tori.
   2. `volDatum_gap`: if the rungs of the base `M` are cold, `OSHasMassGap` with the gap
      `(13/80)/(M a_UV)`.  `su2_volDatum_gap`: for SU(2) along `lastColdSchedule M`, no hypothesis.
   3. THE CONTROL: `su2_volDatum_gap_zero_schedule`, `su2_volDatum_trivial_zero_schedule`: the
      same gap statement along the zero schedule, where the datum has no connected correlation
      across a positive time.

  What is NOT proved.  No nonzero connected correlation of `volDatum` is proved at any schedule;
  by the control the gap statement alone certifies no theory.  The space translations are not in
  this module: on the symbols of this module a translation of the space by a real vector has no
  meaning; it has one on the box fields of lane B1, whose statements at the base `2^r M` pass to
  this limit.  No rotation.  The schedule is not proved to tend to infinity.  The
  four-dimensional continuum gap is not proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceGapEveryVolume

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Aperanton.SliceVolumeDatum4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D
open Aperanton.ClayYangMillsDefs Aperanton.LastColdCoupling Aperanton.SliceGapAlongLastCold
open Aperanton.SliceGapEveryVolume

noncomputable section

/-! ## Part 0. The gap of an OS datum, read on the expectations -/

section Gap

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **FROM THE GAP TO THE EXPECTATIONS.**  On an `OSData` with the gap `Δ`, the connected
two-point function of every vector is nonnegative and at most its value at time zero times
`exp(−Δ t)`. -/
theorem os_conn_bound_of_gap (D : OSData E) {Δ : ℝ} (h : OSHasMassGap D Δ) (x : E) {t : ℝ}
    (ht : 0 ≤ t) :
    |D.S x (D.shift t x) - (D.S x D.u0) ^ 2| ≤
      (D.S x x - (D.S x D.u0) ^ 2) * Real.exp (-Δ * t) := by
  have hu0x : D.S D.u0 x = D.S x D.u0 := D.S_symm D.u0 x
  have hSu0s : D.S D.u0 (D.shift t x) = D.S x D.u0 := by
    have h1 := D.shift_symm ht D.u0 x
    rw [D.shift_u0 ht] at h1
    rw [← h1, hu0x]
  let y : E := x - (D.S x D.u0) • D.u0
  have hsy : D.shift t y = D.shift t x - (D.S x D.u0) • D.u0 := by
    show D.shift t (x - (D.S x D.u0) • D.u0) = _
    rw [map_sub, map_smul, D.shift_u0 ht]
  have hq : D.S y (D.shift t y) = D.S x (D.shift t x) - (D.S x D.u0) ^ 2 := by
    rw [hsy]
    show D.S (x - (D.S x D.u0) • D.u0) (D.shift t x - (D.S x D.u0) • D.u0) = _
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hSu0s, D.S_u0]
    ring
  have hn : D.S y y = D.S x x - (D.S x D.u0) ^ 2 := by
    show D.S (x - (D.S x D.u0) • D.u0) (x - (D.S x D.u0) • D.u0) = _
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hu0x, D.S_u0]
    ring
  have hperp : ⟪osVacuum D, osEmbed D y⟫ = 0 := by
    rw [osVacuum, osEmbed_inner]
    show D.S D.u0 (x - (D.S x D.u0) • D.u0) = 0
    simp only [map_sub, map_smul, smul_eq_mul, hu0x, D.S_u0]
    ring
  have hgap := (h.2.1 ht (osEmbed D y) hperp).2
  rw [osSemigroup_embed D ht, osEmbed_inner, osEmbed_norm_sq, hq, hn] at hgap
  have hnonneg : 0 ≤ D.S x (D.shift t x) - (D.S x D.u0) ^ 2 := by
    rw [← hq]
    have ht2 : 0 ≤ t / 2 := by linarith
    have e : D.shift t y = D.shift (t / 2) (D.shift (t / 2) y) := by
      have h2 := D.shift_add ht2 ht2 y
      rwa [add_halves] at h2
    rw [e, ← D.shift_symm ht2]
    exact D.S_nonneg _
  rw [abs_of_nonneg hnonneg, mul_comm]
  exact hgap

end Gap

/-- The same on a time-axis datum, in its own words. -/
theorem contraction_of_gap (𝔗 : TimeAxisDatum) {Δ : ℝ} (h : OSHasMassGap 𝔗.toOSData Δ)
    {x : 𝔗.Obs} (hx : x ∈ 𝔗.Pos) {t : ℝ} (ht : 0 ≤ t) :
    |𝔗.ev (𝔗.refl x * 𝔗.trans t x) - (𝔗.ev x) ^ 2| ≤
      (𝔗.ev (𝔗.refl x * x) - (𝔗.ev x) ^ 2) * Real.exp (-Δ * t) := by
  have h0 := os_conn_bound_of_gap 𝔗.toOSData h (⟨x, hx⟩ : 𝔗.Pos) ht
  have e1 : 𝔗.toOSData.S ⟨x, hx⟩ (𝔗.toOSData.shift t ⟨x, hx⟩) =
      𝔗.ev (𝔗.refl x * 𝔗.trans t x) := by
    show 𝔗.rpForm ⟨x, hx⟩ (𝔗.posShift t ⟨x, hx⟩) = _
    rw [TimeAxisDatum.rpForm_apply, 𝔗.posShift_coe ht]
  have e2 : 𝔗.toOSData.S ⟨x, hx⟩ 𝔗.toOSData.u0 = 𝔗.ev x := by
    show 𝔗.rpForm ⟨x, hx⟩ 1 = _
    rw [TimeAxisDatum.rpForm_apply]
    simp [𝔗.ev_refl]
  have e3 : 𝔗.toOSData.S ⟨x, hx⟩ ⟨x, hx⟩ = 𝔗.ev (𝔗.refl x * x) := by
    show 𝔗.rpForm ⟨x, hx⟩ ⟨x, hx⟩ = _
    rw [TimeAxisDatum.rpForm_apply]
  rw [e1, e2, e3] at h0
  exact h0

/-- **FROM THE EXPECTATIONS TO THE GAP** (`os_semigroup_mass_gap`, `os_vacuum_unique`). -/
theorem gap_of_contraction (𝔗 : TimeAxisDatum) {Δ : ℝ} (hΔ : 0 < Δ)
    (h : ∀ x ∈ 𝔗.Pos, ∀ t : ℝ, 0 ≤ t →
      |𝔗.ev (𝔗.refl x * 𝔗.trans t x) - (𝔗.ev x) ^ 2| ≤
        (𝔗.ev (𝔗.refl x * x) - (𝔗.ev x) ^ 2) * Real.exp (-Δ * t)) :
    OSHasMassGap 𝔗.toOSData Δ := by
  let K : 𝔗.Pos → ℝ := fun x ↦ 𝔗.ev (𝔗.refl (x : 𝔗.Obs) * (x : 𝔗.Obs)) - (𝔗.ev (x : 𝔗.Obs)) ^ 2
  have hcl : ∀ (x : 𝔗.Pos) {t : ℝ}, 0 ≤ t →
      |𝔗.toOSData.S x (𝔗.toOSData.shift t x) - (𝔗.toOSData.S x 𝔗.toOSData.u0) ^ 2| ≤
        K x * Real.exp (-Δ * t) := by
    intro x t ht
    have e1 : 𝔗.toOSData.S x (𝔗.toOSData.shift t x) =
        𝔗.ev (𝔗.refl (x : 𝔗.Obs) * 𝔗.trans t (x : 𝔗.Obs)) := by
      show 𝔗.rpForm x (𝔗.posShift t x) = _
      rw [TimeAxisDatum.rpForm_apply, 𝔗.posShift_coe ht]
    have e2 : 𝔗.toOSData.S x 𝔗.toOSData.u0 = 𝔗.ev (x : 𝔗.Obs) := by
      show 𝔗.rpForm x 1 = _
      rw [TimeAxisDatum.rpForm_apply]
      simp [𝔗.ev_refl]
    rw [e1, e2]
    exact h x x.2 t ht
  exact ⟨hΔ, os_semigroup_mass_gap 𝔗.toOSData hΔ K hcl,
    fun ψ ↦ os_vacuum_unique 𝔗.toOSData hΔ K hcl ψ⟩

/-- **THE GAP IS A STATEMENT ABOUT EXPECTATIONS.** -/
theorem gap_iff_contraction (𝔗 : TimeAxisDatum) (Δ : ℝ) :
    OSHasMassGap 𝔗.toOSData Δ ↔
      0 < Δ ∧ ∀ x ∈ 𝔗.Pos, ∀ t : ℝ, 0 ≤ t →
        |𝔗.ev (𝔗.refl x * 𝔗.trans t x) - (𝔗.ev x) ^ 2| ≤
          (𝔗.ev (𝔗.refl x * x) - (𝔗.ev x) ^ 2) * Real.exp (-Δ * t) :=
  ⟨fun h ↦ ⟨h.1, fun _ hx _ ht ↦ contraction_of_gap 𝔗 h hx ht⟩,
    fun h ↦ gap_of_contraction 𝔗 h.1 h.2⟩

/-! ## Part 1. The symbols of the volume and their algebra -/

/-- **A SYMBOL OF THE VOLUME**: a time window `[c - h, c + h]` and, for every volume level `r`
and every rung `m`, a continuous gauge-invariant function of the slice of the torus `2^r M` at
the rung `m`, bounded by `B` uniformly in `r` and `m`. -/
structure VolSym (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) where
  c : ℝ
  h : ℝ
  hh : 0 ≤ h
  f : (r m : ℕ) → (Link3D (spatSides (2 ^ r * M) m) → G) → ℝ
  f_cont : ∀ r m : ℕ, Continuous (f r m)
  f_gauge : ∀ (r m : ℕ) (g : Site3D (spatSides (2 ^ r * M) m) → G)
    (V : Link3D (spatSides (2 ^ r * M) m) → G), f r m (gauge3D g V) = f r m V
  B : ℝ
  f_bound : ∀ (r m : ℕ) (V : Link3D (spatSides (2 ^ r * M) m) → G), |f r m V| ≤ B

section Symbols

variable {G : Type} [Group G] [TopologicalSpace G] {M : ℕ}

/-- The symbol read on the torus `2^r M`: a symbol of lane A5 at that base side. -/
def VolSym.at (σ : VolSym G M) (r : ℕ) : SliceSym G (2 ^ r * M) where
  c := σ.c
  h := σ.h
  hh := σ.hh
  f := σ.f r
  f_cont := σ.f_cont r
  f_gauge := σ.f_gauge r
  B := σ.B
  f_bound := σ.f_bound r

/-- The symbol translated in time by `t`. -/
def VolSym.shift (t : ℝ) (σ : VolSym G M) : VolSym G M :=
  { σ with c := σ.c + t }

/-- The symbol reflected in time. -/
def VolSym.refl (σ : VolSym G M) : VolSym G M :=
  { σ with c := -σ.c }

/-- A symbol of positive time. -/
def VolSym.IsPos (σ : VolSym G M) : Prop := 0 ≤ σ.c - σ.h

lemma VolSym.B_nonneg (σ : VolSym G M) : 0 ≤ σ.B :=
  le_trans (abs_nonneg _) (σ.f_bound 0 0 (fun _ ↦ 1))

lemma VolSym.shift_zero (σ : VolSym G M) : σ.shift 0 = σ := by
  cases σ
  simp [VolSym.shift]

lemma VolSym.shift_shift (s t : ℝ) (σ : VolSym G M) :
    (σ.shift t).shift s = σ.shift (s + t) := by
  cases σ
  simp only [VolSym.shift, VolSym.mk.injEq, and_true]
  ring

lemma VolSym.refl_refl (σ : VolSym G M) : σ.refl.refl = σ := by
  cases σ
  simp [VolSym.refl]

lemma VolSym.refl_shift (t : ℝ) (σ : VolSym G M) :
    (σ.shift t).refl = σ.refl.shift (-t) := by
  cases σ
  simp only [VolSym.shift, VolSym.refl, VolSym.mk.injEq, and_true]
  ring

lemma VolSym.isPos_shift {t : ℝ} (ht : 0 ≤ t) {σ : VolSym G M} (hσ : σ.IsPos) :
    (σ.shift t).IsPos := by
  unfold VolSym.IsPos at hσ ⊢
  show 0 ≤ σ.c + t - σ.h
  linarith

lemma VolSym.at_shift (t : ℝ) (σ : VolSym G M) (r : ℕ) :
    (σ.shift t).at r = (σ.at r).shift t := rfl

lemma VolSym.at_refl (σ : VolSym G M) (r : ℕ) : σ.refl.at r = (σ.at r).refl := rfl

/-- The algebra of the observables of the volume: the polynomials in its symbols. -/
abbrev VObs (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) : Type :=
  MvPolynomial (VolSym G M) ℝ

/-- An observable of the volume read on the torus `2^r M`. -/
def vproj (r : ℕ) : VObs G M →ₐ[ℝ] Obs G (2 ^ r * M) :=
  MvPolynomial.rename (fun σ : VolSym G M ↦ σ.at r)

/-- The time translation. -/
def transV (t : ℝ) : VObs G M →ₐ[ℝ] VObs G M := MvPolynomial.rename (VolSym.shift t)

/-- The time reflection. -/
def reflV : VObs G M →ₐ[ℝ] VObs G M := MvPolynomial.rename VolSym.refl

lemma transV_zero (p : VObs G M) : transV 0 p = p := by
  have h : (VolSym.shift (0 : ℝ) : VolSym G M → VolSym G M) = id :=
    funext VolSym.shift_zero
  simp [transV, h]

lemma transV_add (s t : ℝ) (p : VObs G M) : transV (s + t) p = transV s (transV t p) := by
  have h : (VolSym.shift s : VolSym G M → VolSym G M) ∘ VolSym.shift t =
      VolSym.shift (s + t) := funext (VolSym.shift_shift s t)
  simp only [transV, MvPolynomial.rename_rename, h]

lemma reflV_reflV (p : VObs G M) : reflV (reflV p) = p := by
  have h : (VolSym.refl : VolSym G M → VolSym G M) ∘ VolSym.refl = id :=
    funext VolSym.refl_refl
  simp [reflV, MvPolynomial.rename_rename, h]

lemma reflV_transV (t : ℝ) (p : VObs G M) :
    reflV (transV t p) = transV (-t) (reflV p) := by
  have h : (VolSym.refl : VolSym G M → VolSym G M) ∘ VolSym.shift t =
      VolSym.shift (-t) ∘ VolSym.refl := funext (VolSym.refl_shift t)
  simp only [reflV, transV, MvPolynomial.rename_rename, h]

/-- The observables of positive time. -/
def posV (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) : Subalgebra ℝ (VObs G M) :=
  MvPolynomial.supported ℝ {σ : VolSym G M | σ.IsPos}

lemma transV_mem_posV {t : ℝ} (ht : 0 ≤ t) {p : VObs G M} (hp : p ∈ posV G M) :
    transV t p ∈ posV G M := by
  classical
  unfold posV at hp ⊢
  rw [MvPolynomial.mem_supported] at hp ⊢
  intro σ hσ
  have h1 := MvPolynomial.vars_rename (VolSym.shift t) p hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h1
  exact VolSym.isPos_shift ht (hp hτ)

lemma vproj_transV (r : ℕ) (t : ℝ) (x : VObs G M) :
    vproj r (transV t x) = transAlg t (vproj r x) := by
  simp only [vproj, transV, transAlg, MvPolynomial.rename_rename]
  rfl

lemma vproj_reflV (r : ℕ) (x : VObs G M) : vproj r (reflV x) = reflAlg (vproj r x) := by
  simp only [vproj, reflV, reflAlg, MvPolynomial.rename_rename]
  rfl

lemma vproj_mem_pos (r : ℕ) {x : VObs G M} (hx : x ∈ posV G M) :
    vproj r x ∈ posAlg G (2 ^ r * M) := by
  classical
  unfold posV at hx
  unfold posAlg
  rw [MvPolynomial.mem_supported] at hx ⊢
  intro σ hσ
  have h1 := MvPolynomial.vars_rename (fun τ : VolSym G M ↦ τ.at r) x hσ
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp h1
  exact hx hτ

/-- **THE UNIFORM BOUND IN THE VOLUME**: the lattice images of an observable of the volume are
bounded by one constant on every torus, at every rung and every time extent. -/
theorem vrep_bound {a_UV : ℝ} (ha : 0 < a_UV) (x : VObs G M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r m k : ℕ) (U : Link4D (latN (2 ^ r * M) m k) → G),
      |rep a_UV (2 ^ r * M) m k (vproj r x) U| ≤ B := by
  refine MvPolynomial.induction_on (motive := fun x : VObs G M ↦ ∃ B : ℝ, 0 ≤ B ∧
      ∀ (r m k : ℕ) (U : Link4D (latN (2 ^ r * M) m k) → G),
        |rep a_UV (2 ^ r * M) m k (vproj r x) U| ≤ B) x ?_ ?_ ?_
  · intro a
    refine ⟨|a|, abs_nonneg a, fun r m k U ↦ ?_⟩
    simp [vproj, rep_C]
  · rintro p q ⟨B₁, hB₁, hb₁⟩ ⟨B₂, hB₂, hb₂⟩
    refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun r m k U ↦ ?_⟩
    rw [map_add, rep_add]
    exact (abs_add_le _ _).trans (add_le_add (hb₁ r m k U) (hb₂ r m k U))
  · rintro p σ ⟨B₁, hB₁, hb₁⟩
    have hg0 : 0 ≤ (2 * σ.h + a_UV) * σ.B :=
      mul_nonneg (by linarith [σ.hh]) σ.B_nonneg
    refine ⟨B₁ * ((2 * σ.h + a_UV) * σ.B), mul_nonneg hB₁ hg0, fun r m k U ↦ ?_⟩
    have hX : vproj r (MvPolynomial.X σ : VObs G M) = MvPolynomial.X (σ.at r) := by
      simp [vproj]
    rw [map_mul, hX, rep_mul, rep_X, abs_mul]
    exact mul_le_mul (hb₁ r m k U)
      (abs_genFn_le (M := 2 ^ r * M) (m := m) (k := k) ha (σ.at r) U) (abs_nonneg _) hB₁

end Symbols

/-! ## Part 2. The expectation of the volume and the datum -/

section Volume

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- The expectation of the observables of the volume on the torus `2^r M`. -/
def evVseq (ha : 0 < a_UV) (r : ℕ) : VObs G M →ₗ[ℝ] ℝ :=
  (ev C β (2 ^ r * M) ha).comp (vproj (G := G) (M := M) r).toLinearMap

lemma evVseq_apply (ha : 0 < a_UV) (r : ℕ) (x : VObs G M) :
    evVseq C β M ha r x = ev C β (2 ^ r * M) ha (vproj r x) := rfl

lemma evVseq_bdd (ha : 0 < a_UV) (x : VObs G M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ, |evVseq C β M ha r x| ≤ B := by
  obtain ⟨B, hB, hb⟩ := vrep_bound (G := G) (M := M) ha x
  refine ⟨B, hB, fun r ↦ ?_⟩
  rw [evVseq_apply]
  refine hypLim_abs_le _ _ (Filter.Eventually.of_forall fun m ↦ ?_)
  exact abs_evLat_le C β (2 ^ r * M) ha m (vproj r x) (hb r m)

/-- **THE EXPECTATION OF THE VOLUME**: the limit along the hyperfilter, in the volume level, of
lane A5's expectations on the tori `2^r M`. -/
def evV (ha : 0 < a_UV) : VObs G M →ₗ[ℝ] ℝ :=
  hypLim (fun r ↦ evVseq C β M ha r) (evVseq_bdd C β M ha)

/-- The expectations on the tori converge to the expectation of the volume. -/
theorem tendsto_evVseq (ha : 0 < a_UV) (x : VObs G M) :
    Tendsto (fun r : ℕ ↦ ev C β (2 ^ r * M) ha (vproj r x))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 (evV C β M ha x)) :=
  hypLim_tendsto (fun r ↦ evVseq C β M ha r) (evVseq_bdd C β M ha) x

theorem evV_one (ha : 0 < a_UV) : evV C β M ha 1 = 1 := by
  have h : ∀ r : ℕ, evVseq C β M ha r 1 = 1 := by
    intro r
    rw [evVseq_apply, map_one]
    exact ev_one C β (2 ^ r * M) ha
  apply le_antisymm
  · exact hypLim_le _ _ (Filter.Eventually.of_forall fun r ↦ (h r).le)
  · exact hypLim_ge _ _ (Filter.Eventually.of_forall fun r ↦ (h r).ge)

theorem evV_sq_nonneg (ha : 0 < a_UV) (x : VObs G M) : 0 ≤ evV C β M ha (x * x) := by
  refine hypLim_ge _ _ (Filter.Eventually.of_forall fun r ↦ ?_)
  show 0 ≤ evVseq C β M ha r (x * x)
  rw [evVseq_apply, map_mul]
  exact ev_sq_nonneg C β (2 ^ r * M) ha _

theorem evV_refl (ha : 0 < a_UV) (x : VObs G M) :
    evV C β M ha (reflV x) = evV C β M ha x := by
  refine hypLim_congr _ _ fun r ↦ ?_
  show evVseq C β M ha r (reflV x) = evVseq C β M ha r x
  rw [evVseq_apply, evVseq_apply, vproj_reflV]
  exact ev_refl C β (2 ^ r * M) ha _

theorem evV_trans (ha : 0 < a_UV) (t : ℝ) (x : VObs G M) :
    evV C β M ha (transV t x) = evV C β M ha x := by
  refine hypLim_congr _ _ fun r ↦ ?_
  show evVseq C β M ha r (transV t x) = evVseq C β M ha r x
  rw [evVseq_apply, evVseq_apply, vproj_transV]
  exact ev_trans C β (2 ^ r * M) ha t _

theorem evV_rp (ha : 0 < a_UV) {x : VObs G M} (hx : x ∈ posV G M) :
    0 ≤ evV C β M ha (reflV x * x) := by
  refine hypLim_ge _ _ (Filter.Eventually.of_forall fun r ↦ ?_)
  show 0 ≤ evVseq C β M ha r (reflV x * x)
  rw [evVseq_apply, map_mul, vproj_reflV]
  exact ev_rp C β (2 ^ r * M) ha (vproj_mem_pos r hx)

/-- **THE DATUM OF THE VOLUME**: the limit in the spatial volume of the data of the time-slice
fields, a `TimeAxisDatum` with no hypothesis. -/
def volDatum (ha : 0 < a_UV) : TimeAxisDatum where
  Obs := VObs G M
  ev := evV C β M ha
  ev_one := evV_one C β M ha
  ev_sq_nonneg := evV_sq_nonneg C β M ha
  refl := reflV
  refl_refl := reflV_reflV
  ev_refl := evV_refl C β M ha
  trans := transV
  trans_zero := transV_zero
  trans_add := transV_add
  ev_trans := evV_trans C β M ha
  refl_trans := reflV_transV
  Pos := posV G M
  trans_pos := fun _ ht _ hp ↦ transV_mem_posV ht hp
  rp := fun _ hp ↦ evV_rp C β M ha hp

/-- **THE GAP OF THE VOLUME.**  If the rungs of the base `M` are cold along `β`, the datum of the
volume has the gap `(13/80)/(M a_UV)`. -/
theorem volDatum_gap (ha : 0 < a_UV)
    (hcold : ∀ m : ℕ, swapDefect4D G C.wilsonPlaq (β m) (rungN M m) ≤ 1 / 80) :
    OSHasMassGap (volDatum C β M ha).toOSData ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hΔ : (0 : ℝ) < (13 / 80 : ℝ) / ((M : ℝ) * a_UV) := by positivity
  have key : ∀ x : VObs G M, x ∈ posV G M → ∀ t : ℝ, 0 ≤ t →
      |evV C β M ha (reflV x * transV t x) - (evV C β M ha x) ^ 2| ≤
        (evV C β M ha (reflV x * x) - (evV C β M ha x) ^ 2) *
          Real.exp (-((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) * t) := by
    intro x hx t ht
    have hr : ∀ r : ℕ,
        |ev C β (2 ^ r * M) ha (reflAlg (vproj r x) * transAlg t (vproj r x)) -
            (ev C β (2 ^ r * M) ha (vproj r x)) ^ 2| ≤
          (ev C β (2 ^ r * M) ha (reflAlg (vproj r x) * vproj r x) -
            (ev C β (2 ^ r * M) ha (vproj r x)) ^ 2) *
            Real.exp (-((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) * t) := by
      intro r
      exact contraction_of_gap (sliceDatum C β (2 ^ r * M) ha)
        (slice_gap_every_volume C β M ha r hcold) (vproj_mem_pos r hx) ht
    have h1 := tendsto_evVseq C β M ha (reflV x * transV t x)
    have h2 := tendsto_evVseq C β M ha x
    have h3 := tendsto_evVseq C β M ha (reflV x * x)
    simp only [map_mul, vproj_reflV, vproj_transV] at h1 h3
    have hL := (h1.sub (h2.pow 2)).abs
    have hR := (h3.sub (h2.pow 2)).mul_const
      (Real.exp (-((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) * t))
    exact le_of_tendsto_of_tendsto' hL hR hr
  exact gap_of_contraction (volDatum C β M ha) hΔ key

end Volume

/-! ## Part 3. SU(2) along the last cold couplings of the base, and the control -/

/-- **FOR SU(2), WITH NO HYPOTHESIS**: the datum of the volume along the last cold couplings of
the base `M` has the gap `(13/80)/(M a_UV)`. -/
theorem su2_volDatum_gap (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap (volDatum su2GaugeCarrier (lastColdSchedule M) M ha).toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  volDatum_gap su2GaugeCarrier (lastColdSchedule M) M ha
    (fun m ↦ cold_along_lastColdSchedule (NeZero.pos M) m)

/-- THE CONTROL, first half: the same gap statement along the zero schedule. -/
theorem su2_volDatum_gap_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV) :
    OSHasMassGap (volDatum su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha).toOSData
      ((13 / 80 : ℝ) / ((M : ℝ) * a_UV)) :=
  volDatum_gap su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha
    (fun m ↦ by
      rw [swapDefect4D_beta_zero]
      norm_num)

/-- THE CONTROL, second half: along the zero schedule the datum of the volume carries no
connected correlation across a positive time. -/
theorem su2_volDatum_trivial_zero_schedule (M : ℕ) [NeZero M] {a_UV : ℝ} (ha : 0 < a_UV)
    {x : VObs SU2Group M} (hx : x ∈ posV SU2Group M) {t : ℝ} (ht : 0 < t) :
    evV su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (reflV x * transV t x) =
      (evV su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha x) ^ 2 := by
  have hr : ∀ r : ℕ,
      ev su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) (2 ^ r * M) ha
          (reflAlg (vproj r x) * transAlg t (vproj r x)) =
        (ev su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) (2 ^ r * M) ha (vproj r x)) ^ 2 :=
    fun r ↦ su2_slice_trivial_every_volume_zero_schedule M ha r (vproj_mem_pos r hx) ht
  have h1 := tendsto_evVseq su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha (reflV x * transV t x)
  have h2 := tendsto_evVseq su2GaugeCarrier (fun _ : ℕ ↦ (0 : ℝ)) M ha x
  simp only [map_mul, vproj_reflV, vproj_transV, hr] at h1
  exact tendsto_nhds_unique h1 (h2.pow 2)

end

end Aperanton.SliceVolumeDatum4D

#print axioms Aperanton.SliceVolumeDatum4D.gap_iff_contraction
#print axioms Aperanton.SliceVolumeDatum4D.vrep_bound
#print axioms Aperanton.SliceVolumeDatum4D.volDatum
#print axioms Aperanton.SliceVolumeDatum4D.volDatum_gap
#print axioms Aperanton.SliceVolumeDatum4D.su2_volDatum_gap
#print axioms Aperanton.SliceVolumeDatum4D.su2_volDatum_gap_zero_schedule
#print axioms Aperanton.SliceVolumeDatum4D.su2_volDatum_trivial_zero_schedule
