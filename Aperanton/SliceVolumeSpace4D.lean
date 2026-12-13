/-
  Aperanton/SliceVolumeSpace4D.lean -- THE TRANSLATIONS OF THE SPACE BY EVERY REAL VECTOR, ON THE
  BOX FIELDS OF THE DATUM OF THE TIME-SLICE FIELDS AND OF ITS LIMIT IN THE VOLUME.

  Lane B1 (`SliceSpaceShift4D.ev_spaceShift`) proved that lane A5's expectation is invariant under
  the lattice translations of the space, applied to all the symbols of an observable at once.  A
  real vector has no action on a general symbol.  It has one on a BOX FIELD.

  A box field (`BoxSym`) is a local slice field (a symbol of lane A5: a time window and, for every
  rung, a continuous gauge-invariant bounded function of the slice) and a box of the space in
  physical units, by a centre `b` and half-widths `w`.  Its symbol (`BoxSym.sym`) reads the local
  field at every lattice point of the box, by translation of the slice, with the weight `a_m³`.
  The observables of the box fields are the polynomials in the box fields; a real vector `s`
  translates every box (`BoxSym.shiftBox s`).

  What is proved, for every gauge carrier, every schedule, every `M ≠ 0` and `a_UV > 0`.
   1. `ev_rename_eq_of_close`: two families of symbols with the same windows whose slice functions
      differ by a quantity that tends to `0` with the rung give the same expectation on every
      polynomial.  (A principle of coherence across the rungs, used once below.)
   2. `boxSum_abs_le`, `boxSum_sub_le`, `boxSum_shift`: the sum over the lattice points of a box
      is bounded by the volume, moves by the surface times the displacement, and is carried
      exactly by a lattice vector.
   3. `ev_box_translate`: lane A5's expectation is invariant under the translation of all the
      boxes of an observable by ANY real vector `s : Fin 3 → ℝ`.
   4. `evV_box_translate`: the same for the expectation of the volume of
      `SliceVolumeDatum4D`, on the box fields of the volume (`VBoxSym`).

  What is NOT proved.  The cubic group and any rotation; the unitary operators of these
  translations on the Osterwalder-Schrader space and their continuity in `s`; a nonzero connected
  correlation.  On the torus a box that is wider than the period counts its points with their
  multiplicity; nothing here asks the box to fit.  The four-dimensional continuum gap is not
  proved.  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.SliceVolumeDatum4D
import Aperanton.SliceSpaceShift4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open Filter Topology MeasureTheory

namespace Aperanton.SliceVolumeSpace4D

open Aperanton Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D Aperanton.SliceFieldState4D
open Aperanton.SliceSpaceShift4D Aperanton.SliceVolumeDatum4D Aperanton.SliceGapEveryVolume

noncomputable section

/-! ## Part 1. Symbols that agree in the limit of the rungs give one expectation -/

section Close

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

lemma abs_genFn_sub_le (ha : 0 < a_UV) {σ τ : SliceSym G M} (hc : σ.c = τ.c) (hh : σ.h = τ.h)
    (m k : ℕ) {e : ℝ} (he : ∀ V : Link3D (spatSides M m) → G, |σ.f m V - τ.f m V| ≤ e)
    (U : Link4D (latN M m k) → G) :
    |genFn a_UV M m k σ U - genFn a_UV M m k τ U| ≤ (2 * σ.h + a_UV) * e := by
  have ham := spacing_pos ha m
  have he0 : 0 ≤ e := le_trans (abs_nonneg _) (he (fun _ ↦ 1))
  have hdiff : genFn a_UV M m k σ U - genFn a_UV M m k τ U =
      spacing a_UV m * wsum (spacing a_UV m) σ.c σ.h
        (fun n ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U) -
          τ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)) := by
    unfold genFn wsum
    rw [← hc, ← hh, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff]
  have h1 := abs_mul_wsum_le (c := σ.c) ham σ.hh
    (fun n ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U) -
      τ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)) (fun n ↦ he _)
  have h2 := spacing_le ha m
  refine le_trans h1 ?_
  apply mul_le_mul_of_nonneg_right _ he0
  linarith

/-- The lattice images of a polynomial under two families of symbols that are close. -/
theorem rep_rename_close (ha : 0 < a_UV) {ι : Type*} (θ θ' : ι → SliceSym G M)
    (hc : ∀ i, (θ i).c = (θ' i).c) (hh : ∀ i, (θ i).h = (θ' i).h)
    (ε : ι → ℕ → ℝ) (hε : ∀ i, Tendsto (ε i) atTop (𝓝 0))
    (hclose : ∀ (i : ι) (m : ℕ) (V : Link3D (spatSides M m) → G),
      |(θ i).f m V - (θ' i).f m V| ≤ ε i m)
    (p : MvPolynomial ι ℝ) :
    ∃ (e : ℕ → ℝ) (B : ℝ), Tendsto e atTop (𝓝 0) ∧ 0 ≤ B ∧
      (∀ (m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (MvPolynomial.rename θ' p) U| ≤ B) ∧
      (∀ (m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (MvPolynomial.rename θ p) U -
          rep a_UV M m k (MvPolynomial.rename θ' p) U| ≤ e m) := by
  refine MvPolynomial.induction_on (motive := fun p : MvPolynomial ι ℝ ↦
      ∃ (e : ℕ → ℝ) (B : ℝ), Tendsto e atTop (𝓝 0) ∧ 0 ≤ B ∧
      (∀ (m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (MvPolynomial.rename θ' p) U| ≤ B) ∧
      (∀ (m k : ℕ) (U : Link4D (latN M m k) → G),
        |rep a_UV M m k (MvPolynomial.rename θ p) U -
          rep a_UV M m k (MvPolynomial.rename θ' p) U| ≤ e m)) p ?_ ?_ ?_
  · intro a
    refine ⟨fun _ ↦ 0, |a|, tendsto_const_nhds, abs_nonneg a, fun m k U ↦ ?_, fun m k U ↦ ?_⟩
    · simp [rep_C]
    · simp [rep_C]
  · rintro p q ⟨e₁, B₁, he₁, hB₁, hb₁, hd₁⟩ ⟨e₂, B₂, he₂, hB₂, hb₂, hd₂⟩
    refine ⟨fun m ↦ e₁ m + e₂ m, B₁ + B₂, ?_, add_nonneg hB₁ hB₂, fun m k U ↦ ?_,
      fun m k U ↦ ?_⟩
    · simpa using he₁.add he₂
    · rw [map_add, rep_add]
      exact (abs_add_le _ _).trans (add_le_add (hb₁ m k U) (hb₂ m k U))
    · rw [map_add (MvPolynomial.rename θ), map_add (MvPolynomial.rename θ'), rep_add, rep_add]
      have h1 := hd₁ m k U
      have h2 := hd₂ m k U
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
  · rintro p i ⟨e₁, B₁, he₁, hB₁, hb₁, hd₁⟩
    have hg0 : 0 ≤ (2 * (θ i).h + a_UV) * (θ i).B :=
      mul_nonneg (by linarith [(θ i).hh]) (θ i).B_nonneg
    have hg0' : 0 ≤ (2 * (θ' i).h + a_UV) * (θ' i).B :=
      mul_nonneg (by linarith [(θ' i).hh]) (θ' i).B_nonneg
    refine ⟨fun m ↦ e₁ m * ((2 * (θ i).h + a_UV) * (θ i).B) +
        B₁ * ((2 * (θ i).h + a_UV) * ε i m),
      B₁ * ((2 * (θ' i).h + a_UV) * (θ' i).B), ?_, mul_nonneg hB₁ hg0', fun m k U ↦ ?_,
      fun m k U ↦ ?_⟩
    · have h1 := he₁.mul_const ((2 * (θ i).h + a_UV) * (θ i).B)
      have h2 := (((hε i).const_mul (2 * (θ i).h + a_UV)).const_mul B₁)
      simpa using h1.add h2
    · rw [map_mul, MvPolynomial.rename_X, rep_mul, rep_X, abs_mul]
      exact mul_le_mul (hb₁ m k U)
        (abs_genFn_le (M := M) (m := m) (k := k) ha (θ' i) U) (abs_nonneg _) hB₁
    · rw [map_mul (MvPolynomial.rename θ), map_mul (MvPolynomial.rename θ'),
        MvPolynomial.rename_X, MvPolynomial.rename_X, rep_mul, rep_mul, rep_X, rep_X]
      have he0 : 0 ≤ e₁ m := le_trans (abs_nonneg _) (hd₁ m 0 (fun _ ↦ 1))
      have hG := abs_genFn_le (M := M) (m := m) (k := k) ha (θ i) U
      have hGd := abs_genFn_sub_le (M := M) ha (hc i) (hh i) m k (hclose i m) U
      have hP := hb₁ m k U
      have hPd := hd₁ m k U
      have key : rep a_UV M m k (MvPolynomial.rename θ p) U * genFn a_UV M m k (θ i) U -
          rep a_UV M m k (MvPolynomial.rename θ' p) U * genFn a_UV M m k (θ' i) U =
          (rep a_UV M m k (MvPolynomial.rename θ p) U -
            rep a_UV M m k (MvPolynomial.rename θ' p) U) * genFn a_UV M m k (θ i) U +
          rep a_UV M m k (MvPolynomial.rename θ' p) U *
            (genFn a_UV M m k (θ i) U - genFn a_UV M m k (θ' i) U) := by ring
      rw [key]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul hPd hG (abs_nonneg _) he0
      · rw [abs_mul]
        exact mul_le_mul hP hGd (abs_nonneg _) hB₁

/-- **SYMBOLS THAT AGREE IN THE LIMIT OF THE RUNGS GIVE ONE EXPECTATION.** -/
theorem ev_rename_eq_of_close (ha : 0 < a_UV) {ι : Type*} (θ θ' : ι → SliceSym G M)
    (hc : ∀ i, (θ i).c = (θ' i).c) (hh : ∀ i, (θ i).h = (θ' i).h)
    (ε : ι → ℕ → ℝ) (hε : ∀ i, Tendsto (ε i) atTop (𝓝 0))
    (hclose : ∀ (i : ι) (m : ℕ) (V : Link3D (spatSides M m) → G),
      |(θ i).f m V - (θ' i).f m V| ≤ ε i m)
    (p : MvPolynomial ι ℝ) :
    ev C β M ha (MvPolynomial.rename θ p) = ev C β M ha (MvPolynomial.rename θ' p) := by
  obtain ⟨e, B, he, hB, hb, hd⟩ :=
    rep_rename_close (G := G) (M := M) ha θ θ' hc hh ε hε hclose p
  refine hypLim_eq_of_tendsto_sub _ _ ?_
  have hbound : ∀ m : ℕ, |evLat C β M ha m (MvPolynomial.rename θ p) -
      evLat C β M ha m (MvPolynomial.rename θ' p)| ≤ e m := fun m ↦
    abs_evLat_sub_le C β M ha m _ _ (fun k U ↦ hd m k U)
  exact squeeze_zero_norm (fun m ↦ by rw [Real.norm_eq_abs]; exact hbound m) he

end Close

/-! ## Part 2. Sums over the lattice points of a box -/

section BoxSums

lemma mul_wsum_sub (a c h : ℝ) (F F' : ℤ → ℝ) :
    a * wsum a c h F - a * wsum a c h F' = a * wsum a c h (fun n ↦ F n - F' n) := by
  unfold wsum
  rw [← mul_sub, ← Finset.sum_sub_distrib]

lemma abs_mul_wsum_sub_fun_le {a c h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) {F F' : ℤ → ℝ} {D : ℝ}
    (hD : ∀ n, |F n - F' n| ≤ D) :
    |a * wsum a c h F - a * wsum a c h F'| ≤ (2 * h + a) * D := by
  rw [mul_wsum_sub]
  exact abs_mul_wsum_le ha hh _ hD

/-- The sum of `g` over the lattice points of the box of centre `b` and half-widths `w`, with the
weight `a³`. -/
def boxSum (a : ℝ) (b w : Fin 3 → ℝ) (g : ℤ → ℤ → ℤ → ℝ) : ℝ :=
  a * wsum a (b 0) (w 0) (fun n₀ ↦
    a * wsum a (b 1) (w 1) (fun n₁ ↦
      a * wsum a (b 2) (w 2) (fun n₂ ↦ g n₀ n₁ n₂)))

/-- The sum over a box is bounded by the volume of the box, widened by the spacing. -/
theorem boxSum_abs_le {a : ℝ} (ha : 0 < a) {b w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    {g : ℤ → ℤ → ℤ → ℝ} {B : ℝ} (hB : ∀ n₀ n₁ n₂, |g n₀ n₁ n₂| ≤ B) :
    |boxSum a b w g| ≤ (2 * w 0 + a) * ((2 * w 1 + a) * ((2 * w 2 + a) * B)) := by
  unfold boxSum
  refine abs_mul_wsum_le ha (hw 0) _ fun n₀ ↦ ?_
  refine abs_mul_wsum_le ha (hw 1) _ fun n₁ ↦ ?_
  exact abs_mul_wsum_le ha (hw 2) _ fun n₂ ↦ hB n₀ n₁ n₂

/-- The sum over a box moves by at most the surface of the box times the displacement, widened
by the spacing. -/
theorem boxSum_sub_le {a : ℝ} (ha : 0 < a) {b b' w : Fin 3 → ℝ} (hw : ∀ i, 0 ≤ w i)
    {g : ℤ → ℤ → ℤ → ℝ} {B : ℝ} (hB : ∀ n₀ n₁ n₂, |g n₀ n₁ n₂| ≤ B) :
    |boxSum a b w g - boxSum a b' w g| ≤
      2 * ((2 * w 1 + a) * ((2 * w 2 + a) * B)) * (|b 0 - b' 0| + a) +
      (2 * w 0 + a) * (2 * ((2 * w 2 + a) * B) * (|b 1 - b' 1| + a)) +
      (2 * w 0 + a) * ((2 * w 1 + a) * (2 * B * (|b 2 - b' 2| + a))) := by
  -- the three intermediate sums
  set S₁ : ℝ := a * wsum a (b' 0) (w 0) (fun n₀ ↦
    a * wsum a (b 1) (w 1) (fun n₁ ↦
      a * wsum a (b 2) (w 2) (fun n₂ ↦ g n₀ n₁ n₂))) with hS₁
  set S₂ : ℝ := a * wsum a (b' 0) (w 0) (fun n₀ ↦
    a * wsum a (b' 1) (w 1) (fun n₁ ↦
      a * wsum a (b 2) (w 2) (fun n₂ ↦ g n₀ n₁ n₂))) with hS₂
  have h01 : |boxSum a b w g - S₁| ≤
      2 * ((2 * w 1 + a) * ((2 * w 2 + a) * B)) * (|b 0 - b' 0| + a) := by
    unfold boxSum
    refine abs_mul_wsum_sub_le ha (hw 0) _ fun n₀ ↦ ?_
    refine abs_mul_wsum_le ha (hw 1) _ fun n₁ ↦ ?_
    exact abs_mul_wsum_le ha (hw 2) _ fun n₂ ↦ hB n₀ n₁ n₂
  have h12 : |S₁ - S₂| ≤
      (2 * w 0 + a) * (2 * ((2 * w 2 + a) * B) * (|b 1 - b' 1| + a)) := by
    rw [hS₁, hS₂]
    refine abs_mul_wsum_sub_fun_le ha (hw 0) fun n₀ ↦ ?_
    refine abs_mul_wsum_sub_le ha (hw 1) _ fun n₁ ↦ ?_
    exact abs_mul_wsum_le ha (hw 2) _ fun n₂ ↦ hB n₀ n₁ n₂
  have h23 : |S₂ - boxSum a b' w g| ≤
      (2 * w 0 + a) * ((2 * w 1 + a) * (2 * B * (|b 2 - b' 2| + a))) := by
    rw [hS₂]
    unfold boxSum
    refine abs_mul_wsum_sub_fun_le ha (hw 0) fun n₀ ↦ ?_
    refine abs_mul_wsum_sub_fun_le ha (hw 1) fun n₁ ↦ ?_
    exact abs_mul_wsum_sub_le ha (hw 2) _ fun n₂ ↦ hB n₀ n₁ n₂
  have e : boxSum a b w g - boxSum a b' w g =
      (boxSum a b w g - S₁) + (S₁ - S₂) + (S₂ - boxSum a b' w g) := by ring
  rw [e]
  exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h01 h12) h23)

/-- A lattice vector carries the sum over a box exactly. -/
theorem boxSum_shift {a : ℝ} (ha : 0 < a) (b w : Fin 3 → ℝ) (g : ℤ → ℤ → ℤ → ℝ) (j : Fin 3 → ℤ) :
    boxSum a (fun i ↦ b i + a * (j i : ℝ)) w g =
      boxSum a b w (fun n₀ n₁ n₂ ↦ g (n₀ + j 0) (n₁ + j 1) (n₂ + j 2)) := by
  unfold boxSum
  simp only [wsum_shift ha]

/-- The three terms of `boxSum_sub_le` at displacements at most the spacing `a ≤ A`. -/
lemma three_bound {a A w0 w1 w2 B d0 d1 d2 : ℝ} (ha : 0 < a) (haA : a ≤ A)
    (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hB : 0 ≤ B)
    (hd0 : d0 ≤ a) (hd1 : d1 ≤ a) (hd2 : d2 ≤ a)
    (hd0' : 0 ≤ d0) (hd1' : 0 ≤ d1) (hd2' : 0 ≤ d2) :
    2 * ((2 * w1 + a) * ((2 * w2 + a) * B)) * (d0 + a) +
      (2 * w0 + a) * (2 * ((2 * w2 + a) * B) * (d1 + a)) +
      (2 * w0 + a) * ((2 * w1 + a) * (2 * B * (d2 + a))) ≤
    (2 * ((2 * w1 + A) * ((2 * w2 + A) * B)) * 2 +
      (2 * w0 + A) * (2 * ((2 * w2 + A) * B) * 2) +
      (2 * w0 + A) * ((2 * w1 + A) * (2 * B * 2))) * a := by
  have hA : 0 < A := lt_of_lt_of_le ha haA
  have e2 : (2 * w2 + a) * B ≤ (2 * w2 + A) * B :=
    mul_le_mul_of_nonneg_right (by linarith) hB
  have n2 : 0 ≤ (2 * w2 + a) * B := mul_nonneg (by linarith) hB
  have N2 : 0 ≤ (2 * w2 + A) * B := mul_nonneg (by linarith) hB
  have e1 : (2 * w1 + a) * ((2 * w2 + a) * B) ≤ (2 * w1 + A) * ((2 * w2 + A) * B) :=
    mul_le_mul (by linarith) e2 n2 (by linarith)
  have N1 : 0 ≤ (2 * w1 + A) * ((2 * w2 + A) * B) := mul_nonneg (by linarith) N2
  have t0 : 2 * ((2 * w1 + a) * ((2 * w2 + a) * B)) * (d0 + a) ≤
      2 * ((2 * w1 + A) * ((2 * w2 + A) * B)) * (2 * a) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have i1 : 2 * ((2 * w2 + a) * B) * (d1 + a) ≤ 2 * ((2 * w2 + A) * B) * (2 * a) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have ni1 : 0 ≤ 2 * ((2 * w2 + a) * B) * (d1 + a) :=
    mul_nonneg (by linarith) (by linarith)
  have t1 : (2 * w0 + a) * (2 * ((2 * w2 + a) * B) * (d1 + a)) ≤
      (2 * w0 + A) * (2 * ((2 * w2 + A) * B) * (2 * a)) :=
    mul_le_mul (by linarith) i1 ni1 (by linarith)
  have i2 : 2 * B * (d2 + a) ≤ 2 * B * (2 * a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have ni2 : 0 ≤ 2 * B * (d2 + a) := mul_nonneg (by linarith) (by linarith)
  have m2 : (2 * w1 + a) * (2 * B * (d2 + a)) ≤ (2 * w1 + A) * (2 * B * (2 * a)) :=
    mul_le_mul (by linarith) i2 ni2 (by linarith)
  have nm2 : 0 ≤ (2 * w1 + a) * (2 * B * (d2 + a)) := mul_nonneg (by linarith) ni2
  have t2 : (2 * w0 + a) * ((2 * w1 + a) * (2 * B * (d2 + a))) ≤
      (2 * w0 + A) * ((2 * w1 + A) * (2 * B * (2 * a))) :=
    mul_le_mul (by linarith) m2 nm2 (by linarith)
  have e : (2 * ((2 * w1 + A) * ((2 * w2 + A) * B)) * 2 +
      (2 * w0 + A) * (2 * ((2 * w2 + A) * B) * 2) +
      (2 * w0 + A) * ((2 * w1 + A) * (2 * B * 2))) * a =
      2 * ((2 * w1 + A) * ((2 * w2 + A) * B)) * (2 * a) +
      (2 * w0 + A) * (2 * ((2 * w2 + A) * B) * (2 * a)) +
      (2 * w0 + A) * ((2 * w1 + A) * (2 * B * (2 * a))) := by ring
  rw [e]
  exact add_le_add (add_le_add t0 t1) t2

end BoxSums

/-! ## Part 3. The box fields -/

/-- The site of a torus given by three integers. -/
def siteOf (Ms : Fin 3 → ℕ) (n₀ n₁ n₂ : ℤ) : Site3D Ms :=
  fun i ↦ ((![n₀, n₁, n₂] i : ℤ) : ZMod (Ms i))

lemma siteOf_add (Ms : Fin 3 → ℕ) (n₀ n₁ n₂ j₀ j₁ j₂ : ℤ) :
    siteOf Ms (n₀ + j₀) (n₁ + j₁) (n₂ + j₂) = siteOf Ms n₀ n₁ n₂ + siteOf Ms j₀ j₁ j₂ := by
  funext i
  fin_cases i <;> simp [siteOf]

/-- **A BOX FIELD**: a local slice field and a box of the space in physical units. -/
structure BoxSym (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) where
  loc : SliceSym G M
  b : Fin 3 → ℝ
  w : Fin 3 → ℝ
  hw : ∀ i, 0 ≤ w i

section BoxFields

variable {G : Type} [Group G] [TopologicalSpace G] {M : ℕ} {a_UV : ℝ}

/-- The box translated by the real vector `s`. -/
def BoxSym.shiftBox (s : Fin 3 → ℝ) (D : BoxSym G M) : BoxSym G M :=
  { D with b := fun i ↦ D.b i + s i }

/-- The slice function of a box field at the rung `m`. -/
def BoxSym.fn (a_UV : ℝ) (D : BoxSym G M) (m : ℕ) (V : Link3D (spatSides M m) → G) : ℝ :=
  boxSum (spacing a_UV m) D.b D.w
    (fun n₀ n₁ n₂ ↦ D.loc.f m (sliceShift (siteOf (spatSides M m) n₀ n₁ n₂) V))

/-- The bound of the slice functions of a box field. -/
def BoxSym.bd (a_UV : ℝ) (D : BoxSym G M) : ℝ :=
  (2 * D.w 0 + a_UV) * ((2 * D.w 1 + a_UV) * ((2 * D.w 2 + a_UV) * D.loc.B))

lemma BoxSym.abs_fn_le (ha : 0 < a_UV) (D : BoxSym G M) (m : ℕ)
    (V : Link3D (spatSides M m) → G) : |D.fn a_UV m V| ≤ D.bd a_UV := by
  have ham := spacing_pos ha m
  have hle := spacing_le ha m
  have hB0 := D.loc.B_nonneg
  have h0 := D.hw 0
  have h1 := D.hw 1
  have h2 := D.hw 2
  refine le_trans (boxSum_abs_le ham D.hw (fun n₀ n₁ n₂ ↦ D.loc.f_bound m _)) ?_
  unfold BoxSym.bd
  have e2 : (2 * D.w 2 + spacing a_UV m) * D.loc.B ≤ (2 * D.w 2 + a_UV) * D.loc.B :=
    mul_le_mul_of_nonneg_right (by linarith) hB0
  have e1 : (2 * D.w 1 + spacing a_UV m) * ((2 * D.w 2 + spacing a_UV m) * D.loc.B) ≤
      (2 * D.w 1 + a_UV) * ((2 * D.w 2 + a_UV) * D.loc.B) :=
    mul_le_mul (by linarith) e2 (by positivity) (by linarith)
  exact mul_le_mul (by linarith) e1 (by positivity) (by linarith)

/-- **THE SYMBOL OF A BOX FIELD.** -/
def BoxSym.sym (ha : 0 < a_UV) (D : BoxSym G M) : SliceSym G M where
  c := D.loc.c
  h := D.loc.h
  hh := D.loc.hh
  f := D.fn a_UV
  f_cont := fun m ↦ by
    unfold BoxSym.fn boxSum wsum
    exact continuous_const.mul (continuous_finsetSum _ fun n₀ _ ↦
      continuous_const.mul (continuous_finsetSum _ fun n₁ _ ↦
        continuous_const.mul (continuous_finsetSum _ fun n₂ _ ↦
          (D.loc.f_cont m).comp (continuous_sliceShift _))))
  f_gauge := fun m g V ↦ by
    unfold BoxSym.fn
    simp only [sliceShift_gauge3D, D.loc.f_gauge m]
  B := D.bd a_UV
  f_bound := fun m V ↦ D.abs_fn_le ha m V

/-- The integer vector nearest below `s` at the rung `m`. -/
def latVec (a_UV : ℝ) (s : Fin 3 → ℝ) (m : ℕ) : Fin 3 → ℤ :=
  fun i ↦ ⌊s i / spacing a_UV m⌋

lemma abs_latVec_sub_le (ha : 0 < a_UV) (s : Fin 3 → ℝ) (m : ℕ) (i : Fin 3) :
    |spacing a_UV m * (latVec a_UV s m i : ℝ) - s i| ≤ spacing a_UV m := by
  have ham := spacing_pos ha m
  have h1 : ((latVec a_UV s m i : ℤ) : ℝ) ≤ s i / spacing a_UV m := Int.floor_le _
  have h2 : s i / spacing a_UV m < ((latVec a_UV s m i : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : spacing a_UV m * (latVec a_UV s m i : ℝ) ≤ s i := by
    have := (le_div_iff₀ ham).mp h1
    linarith
  have h4 : s i < spacing a_UV m * (latVec a_UV s m i : ℝ) + spacing a_UV m := by
    have := (div_lt_iff₀ ham).mp h2
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- The site of the spatial torus of the rung `m` nearest below `s`. -/
def latSite (a_UV : ℝ) (M : ℕ) (s : Fin 3 → ℝ) (m : ℕ) : Site3D (spatSides M m) :=
  siteOf (spatSides M m) (latVec a_UV s m 0) (latVec a_UV s m 1) (latVec a_UV s m 2)

/-- The lattice translation of the symbol of a box field is the symbol of the box translated by
the lattice vector. -/
lemma BoxSym.fn_sliceShift (ha : 0 < a_UV) (D : BoxSym G M) (s : Fin 3 → ℝ) (m : ℕ)
    (V : Link3D (spatSides M m) → G) :
    D.fn a_UV m (sliceShift (latSite a_UV M s m) V) =
      boxSum (spacing a_UV m) (fun i ↦ D.b i + spacing a_UV m * (latVec a_UV s m i : ℝ)) D.w
        (fun n₀ n₁ n₂ ↦ D.loc.f m (sliceShift (siteOf (spatSides M m) n₀ n₁ n₂) V)) := by
  rw [boxSum_shift (spacing_pos ha m)]
  unfold BoxSym.fn latSite
  simp only [sliceShift_sliceShift, siteOf_add]

/-- The error of the translation by a real vector against the lattice translation. -/
def BoxSym.err (a_UV : ℝ) (D : BoxSym G M) (m : ℕ) : ℝ :=
  (2 * ((2 * D.w 1 + a_UV) * ((2 * D.w 2 + a_UV) * D.loc.B)) * 2 +
    (2 * D.w 0 + a_UV) * (2 * ((2 * D.w 2 + a_UV) * D.loc.B) * 2) +
    (2 * D.w 0 + a_UV) * ((2 * D.w 1 + a_UV) * (2 * D.loc.B * 2))) * spacing a_UV m

lemma BoxSym.tendsto_err (a_UV : ℝ) (D : BoxSym G M) :
    Tendsto (D.err a_UV) atTop (𝓝 0) := by
  unfold BoxSym.err
  simpa using (tendsto_spacing a_UV).const_mul
    (2 * ((2 * D.w 1 + a_UV) * ((2 * D.w 2 + a_UV) * D.loc.B)) * 2 +
      (2 * D.w 0 + a_UV) * (2 * ((2 * D.w 2 + a_UV) * D.loc.B) * 2) +
      (2 * D.w 0 + a_UV) * ((2 * D.w 1 + a_UV) * (2 * D.loc.B * 2)))

/-- The symbol of the box translated by `s` and the lattice translate of the symbol of the box
differ, at the rung `m`, by at most the error. -/
lemma BoxSym.abs_fn_shiftBox_sub_le (ha : 0 < a_UV) (D : BoxSym G M) (s : Fin 3 → ℝ) (m : ℕ)
    (V : Link3D (spatSides M m) → G) :
    |(D.shiftBox s).fn a_UV m V - D.fn a_UV m (sliceShift (latSite a_UV M s m) V)| ≤
      D.err a_UV m := by
  have ham := spacing_pos ha m
  have hle := spacing_le ha m
  have hB0 := D.loc.B_nonneg
  have h0 := D.hw 0
  have h1 := D.hw 1
  have h2 := D.hw 2
  rw [D.fn_sliceShift ha s m V]
  have hsub := boxSum_sub_le ham (b := fun i ↦ D.b i + s i)
    (b' := fun i ↦ D.b i + spacing a_UV m * (latVec a_UV s m i : ℝ)) D.hw
    (g := fun n₀ n₁ n₂ ↦ D.loc.f m (sliceShift (siteOf (spatSides M m) n₀ n₁ n₂) V))
    (fun n₀ n₁ n₂ ↦ D.loc.f_bound m _)
  have hd : ∀ i : Fin 3, |(D.b i + s i) - (D.b i + spacing a_UV m * (latVec a_UV s m i : ℝ))| ≤
      spacing a_UV m := by
    intro i
    have h := abs_latVec_sub_le ha s m i
    have e : (D.b i + s i) - (D.b i + spacing a_UV m * (latVec a_UV s m i : ℝ)) =
        -(spacing a_UV m * (latVec a_UV s m i : ℝ) - s i) := by ring
    rw [e, abs_neg]
    exact h
  have hd0 := hd 0
  have hd1 := hd 1
  have hd2 := hd 2
  refine le_trans hsub ?_
  unfold BoxSym.err
  exact three_bound ham hle h0 h1 h2 hB0 hd0 hd1 hd2 (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

end BoxFields

/-! ## Part 4. The expectation is invariant under every real translation of the boxes -/

section Translate

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- **THE EXPECTATION IS INVARIANT UNDER THE TRANSLATION OF ALL THE BOXES BY ANY REAL VECTOR.** -/
theorem ev_box_translate (ha : 0 < a_UV) (s : Fin 3 → ℝ) (y : MvPolynomial (BoxSym G M) ℝ) :
    ev C β M ha (MvPolynomial.rename (fun D : BoxSym G M ↦ (D.shiftBox s).sym ha) y) =
      ev C β M ha (MvPolynomial.rename (fun D : BoxSym G M ↦ D.sym ha) y) := by
  have h1 := ev_rename_eq_of_close C β M ha
    (fun D : BoxSym G M ↦ (D.shiftBox s).sym ha)
    (fun D : BoxSym G M ↦ spaceShift (latSite a_UV M s) (D.sym ha))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun D ↦ D.err a_UV) (fun D ↦ D.tendsto_err a_UV)
    (fun D m V ↦ D.abs_fn_shiftBox_sub_le ha s m V) y
  rw [h1]
  have h2 : MvPolynomial.rename (fun D : BoxSym G M ↦ spaceShift (latSite a_UV M s) (D.sym ha)) y =
      MvPolynomial.rename (spaceShift (latSite a_UV M s))
        (MvPolynomial.rename (fun D : BoxSym G M ↦ D.sym ha) y) := by
    rw [MvPolynomial.rename_rename]
    rfl
  rw [h2]
  exact ev_spaceShift C β M ha (latSite a_UV M s) _

end Translate

/-! ## Part 5. The box fields of the volume -/

/-- **A BOX FIELD OF THE VOLUME**: a local slice field on every torus `2^r M` and one box. -/
structure VBoxSym (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) where
  loc : VolSym G M
  b : Fin 3 → ℝ
  w : Fin 3 → ℝ
  hw : ∀ i, 0 ≤ w i

section VolumeBoxes

variable {G : Type} [Group G] [TopologicalSpace G] {M : ℕ} {a_UV : ℝ}

/-- The box field of the volume read on the torus `2^r M`. -/
def VBoxSym.at (D : VBoxSym G M) (r : ℕ) : BoxSym G (2 ^ r * M) :=
  ⟨D.loc.at r, D.b, D.w, D.hw⟩

/-- The box translated by the real vector `s`. -/
def VBoxSym.shiftBox (s : Fin 3 → ℝ) (D : VBoxSym G M) : VBoxSym G M :=
  { D with b := fun i ↦ D.b i + s i }

/-- **THE SYMBOL OF A BOX FIELD OF THE VOLUME.** -/
def VBoxSym.sym (ha : 0 < a_UV) (D : VBoxSym G M) : VolSym G M where
  c := D.loc.c
  h := D.loc.h
  hh := D.loc.hh
  f := fun r ↦ ((D.at r).sym ha).f
  f_cont := fun r ↦ ((D.at r).sym ha).f_cont
  f_gauge := fun r ↦ ((D.at r).sym ha).f_gauge
  B := (2 * D.w 0 + a_UV) * ((2 * D.w 1 + a_UV) * ((2 * D.w 2 + a_UV) * D.loc.B))
  f_bound := fun r ↦ ((D.at r).sym ha).f_bound

lemma VBoxSym.sym_at (ha : 0 < a_UV) (D : VBoxSym G M) (r : ℕ) :
    (D.sym ha).at r = (D.at r).sym ha := rfl

lemma VBoxSym.shiftBox_at (s : Fin 3 → ℝ) (D : VBoxSym G M) (r : ℕ) :
    (D.shiftBox s).at r = (D.at r).shiftBox s := rfl

end VolumeBoxes

section VolumeTranslate

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- **THE EXPECTATION OF THE VOLUME IS INVARIANT UNDER THE TRANSLATION OF ALL THE BOXES BY ANY
REAL VECTOR.** -/
theorem evV_box_translate (ha : 0 < a_UV) (s : Fin 3 → ℝ)
    (y : MvPolynomial (VBoxSym G M) ℝ) :
    evV C β M ha (MvPolynomial.rename (fun D : VBoxSym G M ↦ (D.shiftBox s).sym ha) y) =
      evV C β M ha (MvPolynomial.rename (fun D : VBoxSym G M ↦ D.sym ha) y) := by
  refine hypLim_congr _ _ fun r ↦ ?_
  show evVseq C β M ha r _ = evVseq C β M ha r _
  rw [evVseq_apply, evVseq_apply]
  have e1 : vproj r (MvPolynomial.rename (fun D : VBoxSym G M ↦ (D.shiftBox s).sym ha) y) =
      MvPolynomial.rename (fun E : BoxSym G (2 ^ r * M) ↦ (E.shiftBox s).sym ha)
        (MvPolynomial.rename (fun D : VBoxSym G M ↦ D.at r) y) := by
    unfold vproj
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    rfl
  have e2 : vproj r (MvPolynomial.rename (fun D : VBoxSym G M ↦ D.sym ha) y) =
      MvPolynomial.rename (fun E : BoxSym G (2 ^ r * M) ↦ E.sym ha)
        (MvPolynomial.rename (fun D : VBoxSym G M ↦ D.at r) y) := by
    unfold vproj
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
    rfl
  rw [e1, e2]
  exact ev_box_translate C β (2 ^ r * M) ha s _

end VolumeTranslate

end

end Aperanton.SliceVolumeSpace4D

#print axioms Aperanton.SliceVolumeSpace4D.ev_rename_eq_of_close
#print axioms Aperanton.SliceVolumeSpace4D.boxSum_sub_le
#print axioms Aperanton.SliceVolumeSpace4D.boxSum_shift
#print axioms Aperanton.SliceVolumeSpace4D.ev_box_translate
#print axioms Aperanton.SliceVolumeSpace4D.evV_box_translate
