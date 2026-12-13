/-
  Aperanton/SliceFieldState4D.lean -- `I-STATE` for the datum of the time-slice fields, and the
  representation scheme of a compact gauge carrier with lattice expectations that are Wilson
  expectations.

  `SliceFieldDatum4D` builds, for a gauge carrier `C` of a compact group `G`, a spacing
  `a_UV > 0`, any coupling schedule `β` and a base side `M ≠ 0`, the time-axis datum `sliceDatum`
  and the lattice states `evLat m` (limits in the time extent of Wilson expectations on the
  spatial torus of the rung, at the coupling `max (β m) 0`), with `I-E1` along the hyperfilter.

  Here the clause `InterfaceStateT.hcluster` is proved for that datum
  (`interfaceStateT_sliceDatum`): on a rung whose box is at the bar,
  `swapDefect4D G C.wilsonPlaq (β m) (rungN M m) ≤ 1/80`,

      | evLat m (θx · τ_{a_m R} x) - (evLat m x)² |  ≤  Ksup x · (68 A)^(R / N_m)

  for every observable `x` of positive time and every `R`, `Ksup x = 2 W²` with `W` a weight of
  the lattice images of `x` that does not depend on the rung. The proof is
  `WilsonSlabCluster4D.wilson_slabSum_cluster` at every time extent and the limit in the time
  extent. With `SliceFieldDatum4D.interfaceE1Along_sliceDatum` this gives a closed term of the
  kernel's `RepresentationScheme` (`sliceScheme`; for SU(2), `su2SliceScheme`).
-/
import Aperanton.SliceFieldDatum4D
import Aperanton.WilsonSlabCluster4D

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
set_option linter.unusedDecidableInType false

open Filter Topology MeasureTheory

namespace Aperanton.SliceFieldState4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D Aperanton.W4Bridge
open Aperanton.WilsonTimeSymmetries4D Aperanton.SliceFieldDatum4D Aperanton.WilsonSlabCluster4D

noncomputable section

/-! ## Part 0. Two numbers and one instance -/

instance instNeZeroRungN (M m : ℕ) [NeZero M] : NeZero (rungN M m) :=
  ⟨by
    have hM : M ≠ 0 := NeZero.ne M
    simp [rungN, hM]⟩

lemma exp_mul_one_sub_le (A : ℝ) : Real.exp A * (1 - A) ≤ 1 := by
  have h2 : 1 - A ≤ Real.exp (-A) := by
    have := Real.add_one_le_exp (-A)
    linarith
  have h3 : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc Real.exp A * (1 - A) ≤ Real.exp A * Real.exp (-A) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos A).le
    _ = 1 := h3

lemma exp_le_of_le_eightieth {A : ℝ} (h1 : A ≤ 1 / 80) : Real.exp A ≤ 80 / 79 := by
  have h4 := exp_mul_one_sub_le A
  have h5 : Real.exp A * (79 / 80) ≤ Real.exp A * (1 - A) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos A).le
  linarith

/-- `e^A - 1 ≤ 68 A` on `[0, 1/80]`. -/
lemma exp_sub_one_le {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1 / 80) : Real.exp A - 1 ≤ 68 * A := by
  have h4 := exp_mul_one_sub_le A
  have h5 := exp_le_of_le_eightieth h1
  have h6 : A * Real.exp A ≤ A * (80 / 79) := mul_le_mul_of_nonneg_left h5 h0
  nlinarith [h4, h6, h0]

lemma lt_log_two_of_le_eightieth {A : ℝ} (h1 : A ≤ 1 / 80) : A < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)]
  have h5 := exp_le_of_le_eightieth h1
  linarith

/-- The free stretch behind the two slabs grows with the time extent. -/
lemma tendsto_free_stretch (s r N : ℕ) (hN : 0 < N) :
    Tendsto (fun k : ℕ ↦ (2 * (k + 1) - (s + r + s) + 1) / N) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨s + r + s + b * N, fun k hk ↦ ?_⟩
  rw [Nat.le_div_iff_mul_le hN]
  generalize b * N = q at hk ⊢
  omega

/-! ## Part 1. The kernel's swap defect at a rung is the axis-0 defect of the lattices of the
rung -/

section Defect

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}

lemma boxHalf4D_rung (M m : ℕ) :
    boxHalf4D (rungN M m) = cons4 (rungN M m) (spatSides M m) := by
  funext μ
  refine Fin.cases rfl (fun a ↦ ?_) μ
  fin_cases a <;> rfl

lemma boxFull4D_rung (M m : ℕ) :
    boxFull4D (rungN M m) = cons4 (2 * rungN M m) (spatSides M m) := by
  funext μ
  refine Fin.cases rfl (fun a ↦ ?_) μ
  fin_cases a <;> rfl

lemma swapDefect4D_rung (C : CompactNonAbelianGaugeCarrier G d) (b : ℝ) (M m : ℕ) [NeZero M] :
    swapDefect4D G C.wilsonPlaq b (rungN M m) =
      exactAxis0Defect G C.rep (max b 0) (rungN M m) (spatSides M m) := by
  have hN : 0 < rungN M m := NeZero.pos _
  have hN2 : NeZero (2 * rungN M m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne _)⟩
  have e1 := wilsonPartition4D_congr_sides G (s := C.wilsonPlaq) (β := max b 0)
    (boxHalf4D_rung M m)
  have e2 := wilsonPartition4D_congr_sides G (s := C.wilsonPlaq) (β := max b 0)
    (boxFull4D_rung M m)
  unfold swapDefect4D exactAxis0Defect
  rw [dite_eq_left hN, e1, e2]
  rfl

end Defect

/-! ## Part 2. The lattice images of the observables of positive time are combinations of slabs -/

section Slabs

variable {G : Type} [Group G] [TopologicalSpace G] {a_UV : ℝ} {M : ℕ}

/-- The slice observable of a symbol at the rung `m`. -/
def symObs (σ : SliceSym G M) (m : ℕ) : SliceObs G (spatSides M m) where
  toFun := σ.f m
  cont := σ.f_cont m
  gauge := σ.f_gauge m
  B := σ.B
  bound := σ.f_bound m

/-- The number of the slices of a window times the spacing is at most `2h + a`. -/
lemma mul_card_win_le {a c h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    a * ((Finset.Ico ⌈(c - h) / a⌉ (⌊(c + h) / a⌋ + 1)).card : ℝ) ≤ 2 * h + a := by
  have huv := win_ends (c := c) ha hh
  have hcard : ((Finset.Ico ⌈(c - h) / a⌉ (⌊(c + h) / a⌋ + 1)).card : ℝ) =
      ((⌊(c + h) / a⌋ + 1 : ℤ) : ℝ) - (⌈(c - h) / a⌉ : ℝ) := by
    rw [Int.card_Ico]
    have h0 : 0 ≤ ⌊(c + h) / a⌋ + 1 - ⌈(c - h) / a⌉ := by omega
    have h1 : (((⌊(c + h) / a⌋ + 1 - ⌈(c - h) / a⌉).toNat : ℕ) : ℤ) =
        ⌊(c + h) / a⌋ + 1 - ⌈(c - h) / a⌉ := Int.toNat_of_nonneg h0
    have h2 : (((⌊(c + h) / a⌋ + 1 - ⌈(c - h) / a⌉).toNat : ℕ) : ℝ) =
        ((⌊(c + h) / a⌋ + 1 - ⌈(c - h) / a⌉ : ℤ) : ℝ) := by exact_mod_cast h1
    rw [h2]
    push_cast
    ring
  rw [hcard]
  have hp : (c - h) / a ≤ (⌈(c - h) / a⌉ : ℝ) := Int.le_ceil _
  have hq : (⌊(c + h) / a⌋ : ℝ) ≤ (c + h) / a := Int.floor_le _
  have hdiff : (c + h) / a - (c - h) / a = 2 * h / a := by
    field_simp
    ring
  have hcnt : ((⌊(c + h) / a⌋ + 1 : ℤ) : ℝ) - (⌈(c - h) / a⌉ : ℝ) ≤ 2 * h / a + 1 := by
    push_cast
    linarith
  calc a * (((⌊(c + h) / a⌋ + 1 : ℤ) : ℝ) - (⌈(c - h) / a⌉ : ℝ))
      ≤ a * (2 * h / a + 1) := mul_le_mul_of_nonneg_left hcnt ha.le
    _ = 2 * h + a := by field_simp

/-- **THE LATTICE IMAGE OF A SYMBOL OF POSITIVE TIME IS A COMBINATION OF SLABS** from the slice
`0`, of the weight `(2h + a_UV) B`, on `s` slices as soon as `s` exceeds the last slice of its
window. -/
lemma isSlabSum_genFn (ha : 0 < a_UV) (σ : SliceSym G M) (hσ : σ.IsPos) (m k s : ℕ)
    (hs : ⌊(σ.c + σ.h) / spacing a_UV m⌋ < (s : ℤ)) :
    IsSlabSum (L := 2 * (k + 1)) (0 : ZMod (2 * (k + 1))) s ((2 * σ.h + a_UV) * σ.B)
      (genFn a_UV M m k σ) := by
  have ham := spacing_pos ha m
  have hlo : 0 ≤ ⌈(σ.c - σ.h) / spacing a_UV m⌉ :=
    Int.ceil_nonneg (div_nonneg hσ ham.le)
  have hterm : ∀ n ∈ Finset.Ico ⌈(σ.c - σ.h) / spacing a_UV m⌉
        (⌊(σ.c + σ.h) / spacing a_UV m⌋ + 1),
      IsSlabSum (L := 2 * (k + 1)) (0 : ZMod (2 * (k + 1))) s σ.B
        (fun U : Link4D (latN M m k) → G ↦
          σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have hn0 : 0 ≤ n := le_trans hlo hn.1
    have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
    have hns : n.toNat < s := by omega
    have h := IsSlabSum.slice (L := 2 * (k + 1)) (0 : ZMod (2 * (k + 1))) hns (symObs σ m)
    refine h.congr rfl ?_
    funext U
    have e : (0 : ZMod (2 * (k + 1))) + ((n.toNat : ℕ) : ZMod (2 * (k + 1))) =
        ((n : ℤ) : ZMod (2 * (k + 1))) := by
      rw [zero_add, ← Int.cast_natCast, hcast]
    show σ.f m (sliceAt ((0 : ZMod (2 * (k + 1))) + ((n.toNat : ℕ) : ZMod (2 * (k + 1)))) U) =
      σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U)
    rw [e]
  have hsum := IsSlabSum.sum
    (Finset.Ico ⌈(σ.c - σ.h) / spacing a_UV m⌉ (⌊(σ.c + σ.h) / spacing a_UV m⌋ + 1))
    (fun _ ↦ σ.B)
    (fun n (U : Link4D (latN M m k) → G) ↦ σ.f m (sliceAt ((n : ℤ) : ZMod (2 * (k + 1))) U))
    hterm
  have hsm := IsSlabSum.smul (spacing a_UV m) hsum
  refine (IsSlabSum.mono hsm ?_).congr rfl ?_
  · rw [Finset.sum_const, nsmul_eq_mul, abs_of_pos ham, ← mul_assoc]
    have h1 := mul_card_win_le (c := σ.c) ham σ.hh
    have h2 := spacing_le ha m
    exact mul_le_mul_of_nonneg_right (by linarith) σ.B_nonneg
  · rfl

/-- **THE LATTICE IMAGES OF AN OBSERVABLE OF POSITIVE TIME ARE COMBINATIONS OF SLABS FROM THE
SLICE `0`, WITH ONE WEIGHT AT EVERY RUNG AND EVERY TIME EXTENT.** -/
theorem isSlabSum_rep (ha : 0 < a_UV) {x : Obs G M} (hx : x ∈ posAlg G M) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ m : ℕ, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ,
      IsSlabSum (L := 2 * (k + 1)) (0 : ZMod (2 * (k + 1))) s W (rep a_UV M m k x) := by
  unfold posAlg at hx
  rw [MvPolynomial.supported_eq_adjoin_X] at hx
  refine Algebra.adjoin_induction
    (p := fun x _ ↦ ∃ W : ℝ, 0 ≤ W ∧ ∀ m : ℕ, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ,
      IsSlabSum (L := 2 * (k + 1)) (0 : ZMod (2 * (k + 1))) s W (rep a_UV M m k x))
    ?_ ?_ ?_ ?_ hx
  · rintro x ⟨σ, hσ, rfl⟩
    refine ⟨(2 * σ.h + a_UV) * σ.B,
      mul_nonneg (by linarith [σ.hh]) σ.B_nonneg, fun m ↦ ?_⟩
    refine ⟨(⌊(σ.c + σ.h) / spacing a_UV m⌋ + 1).toNat, fun s hs k ↦ ?_⟩
    rw [rep_X]
    refine isSlabSum_genFn ha σ hσ m k s ?_
    have h1 := Int.self_le_toNat (⌊(σ.c + σ.h) / spacing a_UV m⌋ + 1)
    omega
  · intro r
    refine ⟨|r|, abs_nonneg r, fun m ↦ ⟨0, fun s _ k ↦ ?_⟩⟩
    have h : rep a_UV M m k ((algebraMap ℝ (Obs G M)) r) =
        fun _ : Link4D (latN M m k) → G ↦ r := by
      funext U
      have h' : (algebraMap ℝ (Obs G M)) r = MvPolynomial.C r := rfl
      rw [h', rep_C]
    rw [h]
    exact IsSlabSum.const _ s r
  · rintro x y _ _ ⟨W₁, hW₁, h₁⟩ ⟨W₂, hW₂, h₂⟩
    refine ⟨W₁ + W₂, add_nonneg hW₁ hW₂, fun m ↦ ?_⟩
    obtain ⟨s₁, hs₁⟩ := h₁ m
    obtain ⟨s₂, hs₂⟩ := h₂ m
    refine ⟨max s₁ s₂, fun s hs k ↦ ?_⟩
    have h : rep a_UV M m k (x + y) = fun U ↦ rep a_UV M m k x U + rep a_UV M m k y U :=
      funext fun U ↦ rep_add a_UV M m k x y U
    rw [h]
    exact IsSlabSum.add (hs₁ s (le_trans (le_max_left _ _) hs) k)
      (hs₂ s (le_trans (le_max_right _ _) hs) k)
  · rintro x y _ _ ⟨W₁, hW₁, h₁⟩ ⟨W₂, hW₂, h₂⟩
    refine ⟨W₁ * W₂, mul_nonneg hW₁ hW₂, fun m ↦ ?_⟩
    obtain ⟨s₁, hs₁⟩ := h₁ m
    obtain ⟨s₂, hs₂⟩ := h₂ m
    refine ⟨max s₁ s₂, fun s hs k ↦ ?_⟩
    have h : rep a_UV M m k (x * y) = fun U ↦ rep a_UV M m k x U * rep a_UV M m k y U :=
      funext fun U ↦ rep_mul a_UV M m k x y U
    rw [h]
    exact IsSlabSum.mul (hs₁ s (le_trans (le_max_left _ _) hs) k)
      (hs₂ s (le_trans (le_max_right _ _) hs) k)

open Classical in
/-- The constant of the cluster bound of an observable: `2 W²`, `W` a weight of its lattice images
(`isSlabSum_rep`); `0` off the observables of positive time. It does not depend on the rung. -/
def Ksup (ha : 0 < a_UV) (x : Obs G M) (_m : ℕ) : ℝ :=
  if hx : x ∈ posAlg G M then
    2 * (Classical.choose (isSlabSum_rep (G := G) (M := M) ha hx)) ^ 2
  else 0

lemma Ksup_of_mem (ha : 0 < a_UV) {x : Obs G M} (hx : x ∈ posAlg G M) (m : ℕ) :
    Ksup ha x m = 2 * (Classical.choose (isSlabSum_rep (G := G) (M := M) ha hx)) ^ 2 := by
  unfold Ksup
  exact dite_eq_left hx

end Slabs

/-! ## Part 3. `I-STATE` -/

section State

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- **THE LATTICE STATE OF A RUNG AT THE BAR CLUSTERS AT THE RATE OF ITS SWAP DEFECT.** -/
theorem evLat_cluster (ha : 0 < a_UV) {x : Obs G M} {W : ℝ}
    (hW : ∀ m : ℕ, ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ,
      IsSlabSum (L := 2 * (k + 1)) (0 : ZMod (2 * (k + 1))) s W (rep a_UV M m k x))
    (m R : ℕ) (hcold : swapDefect4D G C.wilsonPlaq (β m) (rungN M m) ≤ 1 / 80) :
    |evLat C β M ha m (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * (R : ℝ)) x) -
        (evLat C β M ha m x) ^ 2| ≤
      2 * W ^ 2 * (68 * swapDefect4D G C.wilsonPlaq (β m) (rungN M m)) ^
        ((R : ℝ) / (rungN M m : ℝ)) := by
  rw [swapDefect4D_rung C (β m) M m] at hcold ⊢
  obtain ⟨s₀, hs₀⟩ := hW m
  have hs1 : 1 ≤ max s₀ 1 := le_max_right _ _
  have hF : ∀ k : ℕ, IsSlabSum (L := 2 * (k + 1)) (0 : ZMod (2 * (k + 1))) (max s₀ 1) W
      (rep a_UV M m k x) := fun k ↦ hs₀ (max s₀ 1) (le_max_left _ _) k
  have hW0 : 0 ≤ W := (hF 0).weight_nonneg
  have hb : 0 ≤ max (β m) 0 := le_max_right _ _
  have hA0 : 0 ≤ exactAxis0Defect G C.rep (max (β m) 0) (rungN M m) (spatSides M m) :=
    (exactAxis0Defect_bounds G C.rep hb (rungN M m) (NeZero.pos _) (spatSides M m)).1
  have hη68 := exp_sub_one_le hA0 hcold
  have hAlog := lt_log_two_of_le_eightieth hcold
  have hη0 : 0 ≤ Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
      (spatSides M m)) - 1 := by
    have h := Real.add_one_le_exp
      (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m) (spatSides M m))
    linarith
  have hη1 : Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
      (spatSides M m)) - 1 < 1 := by
    have h := Real.exp_lt_exp.mpr hAlog
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  -- the uniform bound of the lattice images
  have hbx : ∀ (k : ℕ) (U : Link4D (latN M m k) → G), |rep a_UV M m k x U| ≤ W :=
    fun k U ↦ (hF k).abs_le U
  -- the lattice image of the two-point observable
  have hrep : ∀ (j k : ℕ),
      rep a_UV M m k (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * (j : ℝ)) x) =
        fun U ↦ rep a_UV M m k x (reflLinkConfig0 U) *
          rep a_UV M m k x (shift0Conf (j : ℤ) U) := by
    intro j k
    funext U
    have ht : a_UV / (13 : ℝ) ^ m * (j : ℝ) = spacing a_UV m * ((j : ℤ) : ℝ) := by
      rw [Int.cast_natCast]
      rfl
    rw [rep_mul, rep_reflAlg M m k ha, ht, rep_transAlg_lattice M m k ha]
  rcases Nat.eq_zero_or_pos R with hR0 | hRpos
  · -- no separation: the bound of the observables
    subst hR0
    have h1 : |evLat C β M ha m
        (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * ((0 : ℕ) : ℝ)) x)| ≤ W ^ 2 := by
      refine abs_evLat_le C β M ha m _ fun k U ↦ ?_
      rw [hrep 0 k]
      show |rep a_UV M m k x (reflLinkConfig0 U) *
        rep a_UV M m k x (shift0Conf ((0 : ℕ) : ℤ) U)| ≤ W ^ 2
      rw [abs_mul, sq]
      exact mul_le_mul (hbx k _) (hbx k _) (abs_nonneg _) hW0
    have h2 : |evLat C β M ha m x| ≤ W := abs_evLat_le C β M ha m x hbx
    have h3 : (evLat C β M ha m x) ^ 2 ≤ W ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h4 : (0 : ℝ) ≤ (evLat C β M ha m x) ^ 2 := sq_nonneg _
    have hexp : ((0 : ℕ) : ℝ) / (rungN M m : ℝ) = 0 := by simp
    rw [hexp, Real.rpow_zero, mul_one]
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  · obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 := ⟨R - 1, by omega⟩
    -- the bound at every large time extent
    have hk : ∀ᶠ k : ℕ in atTop,
        |evLatK C a_UV β M m k
            (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * ((r + 1 : ℕ) : ℝ)) x) -
          (evLatK C a_UV β M m k x) ^ 2| ≤
        W * W *
          ((Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m) (spatSides M m)) - 1) ^
              (((r + 1 : ℕ) : ℝ) / (rungN M m : ℝ)) +
            6 * (Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
              (spatSides M m)) - 1) ^
                ((2 * (k + 1) - (max s₀ 1 + r + max s₀ 1) + 1) / rungN M m)) := by
      refine (Filter.eventually_ge_atTop (max s₀ 1 + r + max s₀ 1 + rungN M m)).mono
        fun k hk ↦ ?_
      have h₁ := (hF k).refl
      have h₂ := (hF k).shift ((r + 1 : ℕ) : ℤ)
      have hpos : (0 : ZMod (2 * (k + 1))) + ((((r + 1 : ℕ) : ℤ)) : ZMod (2 * (k + 1))) =
          (-(0 + ((max s₀ 1 : ℕ) : ZMod (2 * (k + 1)))) + 1) +
            ((max s₀ 1 + r : ℕ) : ZMod (2 * (k + 1))) := by
        push_cast
        ring
      rw [hpos] at h₂
      have hcl := wilson_slabSum_cluster G C.rep hb (spatSides M m) (rungN M m) (2 * (k + 1))
        hAlog (-(0 + ((max s₀ 1 : ℕ) : ZMod (2 * (k + 1)))) + 1) hs1 hs1 r
        (2 * (k + 1) - (max s₀ 1 + r + max s₀ 1)) (by omega) (by omega) h₁ h₂
      have hr1 : ymExpect4D G (charPlaq G C.rep) (max (β m) 0)
          (cons4 (2 * (k + 1)) (spatSides M m))
          (fun U ↦ rep a_UV M m k x (reflLinkConfig0 U)) =
          ymExpect4D G (charPlaq G C.rep) (max (β m) 0)
            (cons4 (2 * (k + 1)) (spatSides M m)) (rep a_UV M m k x) :=
        ymExpect4D_reflLinkConfig0 G (charPlaq_conj G C.rep) (charPlaq_inv G C.rep) _ _ _
      have hr2 : ymExpect4D G (charPlaq G C.rep) (max (β m) 0)
          (cons4 (2 * (k + 1)) (spatSides M m))
          (fun U ↦ rep a_UV M m k x (shift0Conf ((r + 1 : ℕ) : ℤ) U)) =
          ymExpect4D G (charPlaq G C.rep) (max (β m) 0)
            (cons4 (2 * (k + 1)) (spatSides M m)) (rep a_UV M m k x) :=
        ymExpect4D_shift0Conf G _ _ _ _ _
      rw [hr1, hr2] at hcl
      rw [evLatK_apply, evLatK_apply, hrep (r + 1) k, sq]
      exact hcl
    -- the limit in the time extent
    have t1 := hypLim_tendsto (fun k ↦ evLatK C a_UV β M m k) (evLatK_bdd C β M ha m)
      (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * ((r + 1 : ℕ) : ℝ)) x)
    have t2 := hypLim_tendsto (fun k ↦ evLatK C a_UV β M m k) (evLatK_bdd C β M ha m) x
    have tL := (t1.sub (t2.pow 2)).abs
    have te := tendsto_free_stretch (max s₀ 1) r (rungN M m) (NeZero.pos _)
    have tpow : Tendsto (fun k : ℕ ↦
        (Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m) (spatSides M m)) - 1) ^
          ((2 * (k + 1) - (max s₀ 1 + r + max s₀ 1) + 1) / rungN M m)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hη0 hη1).comp te
    have tR : Tendsto (fun k : ℕ ↦ W * W *
        ((Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m) (spatSides M m)) - 1) ^
            (((r + 1 : ℕ) : ℝ) / (rungN M m : ℝ)) +
          6 * (Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
            (spatSides M m)) - 1) ^
              ((2 * (k + 1) - (max s₀ 1 + r + max s₀ 1) + 1) / rungN M m))) atTop
        (𝓝 (W * W *
          ((Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
            (spatSides M m)) - 1) ^ (((r + 1 : ℕ) : ℝ) / (rungN M m : ℝ)) + 6 * 0))) :=
      (tendsto_const_nhds.add (tpow.const_mul 6)).const_mul (W * W)
    have hfin := le_of_tendsto_of_tendsto tL (tR.mono_left hyperfilter_le_atTop)
      (hk.filter_mono hyperfilter_le_atTop)
    have hc0 : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (rungN M m : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hmono := Real.rpow_le_rpow hη0 hη68 hc0
    have h68nn : 0 ≤ (68 * exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
        (spatSides M m)) ^ (((r + 1 : ℕ) : ℝ) / (rungN M m : ℝ)) :=
      Real.rpow_nonneg (by linarith) _
    calc |evLat C β M ha m
            (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * ((r + 1 : ℕ) : ℝ)) x) -
          (evLat C β M ha m x) ^ 2|
        ≤ W * W *
          ((Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
            (spatSides M m)) - 1) ^ (((r + 1 : ℕ) : ℝ) / (rungN M m : ℝ)) + 6 * 0) := hfin
      _ = W ^ 2 * (Real.exp (exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
            (spatSides M m)) - 1) ^ (((r + 1 : ℕ) : ℝ) / (rungN M m : ℝ)) := by ring
      _ ≤ W ^ 2 * (68 * exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
            (spatSides M m)) ^ (((r + 1 : ℕ) : ℝ) / (rungN M m : ℝ)) :=
          mul_le_mul_of_nonneg_left hmono (sq_nonneg W)
      _ ≤ 2 * W ^ 2 * (68 * exactAxis0Defect G C.rep (max (β m) 0) (rungN M m)
            (spatSides M m)) ^ (((r + 1 : ℕ) : ℝ) / (rungN M m : ℝ)) := by
          nlinarith [mul_nonneg (sq_nonneg W) h68nn]

/-- The cluster bound with the constant `Ksup`. -/
theorem evLat_cluster_Ksup (ha : 0 < a_UV) {x : Obs G M} (hx : x ∈ posAlg G M) (m R : ℕ)
    (hcold : swapDefect4D G C.wilsonPlaq (β m) (rungN M m) ≤ 1 / 80) :
    |evLat C β M ha m (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * (R : ℝ)) x) -
        (evLat C β M ha m x) ^ 2| ≤
      Ksup ha x m * (68 * swapDefect4D G C.wilsonPlaq (β m) (rungN M m)) ^
        ((R : ℝ) / (rungN M m : ℝ)) := by
  rw [Ksup_of_mem ha hx m]
  exact evLat_cluster C β M ha
    (Classical.choose_spec (isSlabSum_rep (G := G) (M := M) ha hx)).2 m R hcold

/-- **`I-STATE` FOR THE DATUM OF THE TIME-SLICE FIELDS**: for every gauge carrier, every spacing
`a_UV > 0`, every coupling schedule and every base side, with no hypothesis. -/
theorem interfaceStateT_sliceDatum (ha : 0 < a_UV) :
    InterfaceStateT (swapDefect4D G C.wilsonPlaq) a_UV β M (sliceDatum C β M ha)
      (evLat C β M ha) (Ksup ha) :=
  ⟨fun _ hx m R hcold ↦ evLat_cluster_Ksup C β M ha hx m R hcold⟩

/-- **THE REPRESENTATION SCHEME OF THE TIME-SLICE FIELDS**: a closed term of the kernel's
`RepresentationScheme` for the swap defect of the carrier, for every spacing `a_UV > 0`, every
coupling schedule `β` and every base side `M ≠ 0`. Its lattice states are limits, in the time
extent, of Wilson expectations at the coupling `max (β m) 0` on the spatial torus of the rung. -/
def sliceScheme (ha : 0 < a_UV) :
    RepresentationScheme (swapDefect4D G C.wilsonPlaq) a_UV β M where
  l := ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
  hl_neBot := (Filter.hyperfilter ℕ).neBot
  hl_atTop := hyperfilter_le_atTop
  datum := sliceDatum C β M ha
  evLat := evLat C β M ha
  Ksup := Ksup ha
  state := interfaceStateT_sliceDatum C β M ha
  e1Along := interfaceE1Along_sliceDatum C β M ha (Ksup ha)
    (fun x _ ↦ ⟨Ksup ha x 0, fun _ ↦ le_refl _⟩)

/-- The lattice states of the scheme are the limits of the Wilson expectations. -/
theorem sliceScheme_evLat (ha : 0 < a_UV) (m : ℕ) (x : Obs G M) :
    Tendsto (fun k : ℕ ↦ ymExpect4D G C.wilsonPlaq (max (β m) 0) (latN M m k)
        (rep a_UV M m k x)) ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)
      (𝓝 ((sliceScheme C β M ha).evLat m x)) :=
  hypLim_tendsto (fun k ↦ evLatK C a_UV β M m k) (evLatK_bdd C β M ha m) x

/-- **THE FENCE: WHERE THE RUNG DEFECTS TEND TO ZERO THE DATUM IS TRIVIAL AT POSITIVE TIME.**
If the swap defects of the rungs tend to `0` along the hyperfilter (for instance at every schedule
`β ≤ 0`, where they are `0`), then for every observable `x` of positive time and every `t > 0`
the reflected two-point function at the time `t` is the square of the expectation: the
construction carries no connected correlation across a positive time. -/
theorem ev_trivial_of_defect_tendsto_zero (ha : 0 < a_UV)
    (hdef : Tendsto (fun m : ℕ ↦ swapDefect4D G C.wilsonPlaq (β m) (rungN M m))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0))
    {x : Obs G M} (hx : x ∈ posAlg G M) {t : ℝ} (ht : 0 < t) :
    ev C β M ha (reflAlg x * transAlg t x) = (ev C β M ha x) ^ 2 := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → ℕ, ∀ m : ℕ, R m = ⌈t / spacing a_UV m⌉₊ := ⟨_, fun _ ↦ rfl⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (NeZero.pos M)
  have he₀ : 0 < t / (a_UV * (M : ℝ)) := div_pos ht (mul_pos ha hMpos)
  -- the lattice separations `a_m R_m` tend to `t`
  have hceil : ∀ m : ℕ, t / spacing a_UV m ≤ (R m : ℝ) ∧ (R m : ℝ) < t / spacing a_UV m + 1 := by
    intro m
    have h0 : 0 ≤ t / spacing a_UV m := div_nonneg ht.le (spacing_pos ha m).le
    rw [hRdef m]
    exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one h0⟩
  have hbd : ∀ m : ℕ, t ≤ a_UV / (13 : ℝ) ^ m * (R m : ℝ) ∧
      a_UV / (13 : ℝ) ^ m * (R m : ℝ) ≤ t + spacing a_UV m := by
    intro m
    have ham := spacing_pos ha m
    have e : spacing a_UV m * (t / spacing a_UV m) = t := by field_simp
    show t ≤ spacing a_UV m * (R m : ℝ) ∧ spacing a_UV m * (R m : ℝ) ≤ t + spacing a_UV m
    constructor
    · have h := mul_le_mul_of_nonneg_left (hceil m).1 ham.le
      linarith
    · have h := mul_le_mul_of_nonneg_left (hceil m).2.le ham.le
      rw [mul_add, e, mul_one] at h
      exact h
  have hRt : Tendsto (fun m : ℕ ↦ a_UV / (13 : ℝ) ^ m * (R m : ℝ))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 t) := by
    have hup : Tendsto (fun m : ℕ ↦ t + spacing a_UV m)
        ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 t) := by
      have h := ((tendsto_spacing a_UV).mono_left hyperfilter_le_atTop).const_add t
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun m ↦ (hbd m).1) (fun m ↦ (hbd m).2)
  -- the exponents are bounded below
  have he : ∀ m : ℕ, t / (a_UV * (M : ℝ)) ≤ (R m : ℝ) / (rungN M m : ℝ) := by
    intro m
    have hNpos : (0 : ℝ) < (rungN M m : ℝ) := by exact_mod_cast (NeZero.pos (rungN M m))
    have h13 : (0 : ℝ) < (13 : ℝ) ^ m := by positivity
    have e : t / (a_UV * (M : ℝ)) = (t / spacing a_UV m) / (rungN M m : ℝ) := by
      unfold spacing rungN
      push_cast
      field_simp
    rw [e]
    exact (div_le_div_iff_of_pos_right hNpos).mpr (hceil m).1
  have h1 := tendsto_evLat_shift C β M ha x t R hRt
  have h2 := (tendsto_evLat C β M ha x).pow 2
  have h3 := h1.sub h2
  have t68 : Tendsto (fun m : ℕ ↦ 68 * swapDefect4D G C.wilsonPlaq (β m) (rungN M m))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
    simpa using hdef.const_mul 68
  have tpow : Tendsto (fun m : ℕ ↦
      (68 * swapDefect4D G C.wilsonPlaq (β m) (rungN M m)) ^ (t / (a_UV * (M : ℝ))))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (t / (a_UV * (M : ℝ))) (Or.inr he₀.le)).tendsto
    rw [Real.zero_rpow he₀.ne'] at hc
    exact hc.comp t68
  have tK : Tendsto (fun m : ℕ ↦ Ksup ha x 0 *
      (68 * swapDefect4D G C.wilsonPlaq (β m) (rungN M m)) ^ (t / (a_UV * (M : ℝ))))
      ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) (𝓝 0) := by
    simpa using tpow.const_mul (Ksup ha x 0)
  have hK0 : 0 ≤ Ksup ha x 0 := by
    rw [Ksup_of_mem ha hx 0]
    positivity
  have hev : ∀ᶠ m : ℕ in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ‖evLat C β M ha m (reflAlg x * transAlg (a_UV / (13 : ℝ) ^ m * (R m : ℝ)) x) -
        (evLat C β M ha m x) ^ 2‖ ≤ Ksup ha x 0 *
          (68 * swapDefect4D G C.wilsonPlaq (β m) (rungN M m)) ^ (t / (a_UV * (M : ℝ))) := by
    refine ((tendsto_order.1 hdef).2 (1 / 80) (by norm_num)).mono fun m hm ↦ ?_
    rw [Real.norm_eq_abs]
    have hA0 := (C.interfaceICrit_swapDefect4D).hA_nonneg (β m) (rungN M m)
    have hb := evLat_cluster_Ksup C β M ha hx m (R m) hm.le
    have hpw : (68 * swapDefect4D G C.wilsonPlaq (β m) (rungN M m)) ^
          ((R m : ℝ) / (rungN M m : ℝ)) ≤
        (68 * swapDefect4D G C.wilsonPlaq (β m) (rungN M m)) ^ (t / (a_UV * (M : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_ge' (by linarith) (by linarith) he₀.le (he m)
    exact le_trans hb (mul_le_mul_of_nonneg_left hpw hK0)
  have h4 := squeeze_zero_norm' hev tK
  have h5 := tendsto_nhds_unique h3 h4
  linarith

end State

/-! ## Part 4. SU(2) -/

/-- **THE REPRESENTATION SCHEME OF SU(2)** for the swap defect of its fundamental Wilson action,
at every spacing `a_UV > 0`, every coupling schedule and every base side `M ≠ 0`. -/
def su2SliceScheme {a_UV : ℝ} (ha : 0 < a_UV) (β : ℕ → ℝ) (M : ℕ) [NeZero M] :
    RepresentationScheme (swapDefect4D SU2Group su2GaugeCarrier.wilsonPlaq) a_UV β M :=
  sliceScheme su2GaugeCarrier β M ha

/-! ## Part 5. The whole sequence of the rungs: the full algebra of symbols has no limit -/

section NoLimit

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {d : ℕ}
  (C : CompactNonAbelianGaugeCarrier G d) {a_UV : ℝ} (β : ℕ → ℝ) (M : ℕ) [NeZero M]

/-- The symbol of the window `[0, 2]` whose slice function at the rung `m` is the constant
`(-1)^m`: a rule that assigns a slice observable to every rung with no relation between the
rungs. -/
def oscSym (G : Type) [Group G] [TopologicalSpace G] (M : ℕ) : SliceSym G M where
  c := 1
  h := 1
  hh := zero_le_one
  f := fun m _ ↦ (-1 : ℝ) ^ m
  f_cont := fun _ ↦ continuous_const
  f_gauge := fun _ _ _ ↦ rfl
  B := 1
  f_bound := fun m _ ↦ by simp

/-- The spacing of the rung times the number of the slices of the window `[0, 2]`. -/
def oscP (a_UV : ℝ) (m : ℕ) : ℝ :=
  spacing a_UV m *
    ((Finset.Ico ⌈((1 : ℝ) - 1) / spacing a_UV m⌉
      (⌊((1 : ℝ) + 1) / spacing a_UV m⌋ + 1)).card : ℝ)

lemma two_le_oscP (ha : 0 < a_UV) (m : ℕ) : 2 ≤ oscP a_UV m := by
  have ham := spacing_pos ha m
  unfold oscP
  have hlo : ⌈((1 : ℝ) - 1) / spacing a_UV m⌉ = 0 := by simp
  rw [hlo, Int.card_Ico]
  have hfl : (0 : ℤ) ≤ ⌊((1 : ℝ) + 1) / spacing a_UV m⌋ :=
    Int.floor_nonneg.mpr (div_nonneg (by norm_num) ham.le)
  have h1 : (((⌊((1 : ℝ) + 1) / spacing a_UV m⌋ + 1 - 0).toNat : ℕ) : ℝ) =
      (⌊((1 : ℝ) + 1) / spacing a_UV m⌋ : ℝ) + 1 := by
    have h0 : (((⌊((1 : ℝ) + 1) / spacing a_UV m⌋ + 1 - 0).toNat : ℕ) : ℤ) =
        ⌊((1 : ℝ) + 1) / spacing a_UV m⌋ + 1 - 0 := Int.toNat_of_nonneg (by omega)
    have h2 : (((⌊((1 : ℝ) + 1) / spacing a_UV m⌋ + 1 - 0).toNat : ℕ) : ℝ) =
        ((⌊((1 : ℝ) + 1) / spacing a_UV m⌋ + 1 - 0 : ℤ) : ℝ) := by exact_mod_cast h0
    rw [h2]
    push_cast
    ring
  rw [h1]
  have h3 : ((1 : ℝ) + 1) / spacing a_UV m < (⌊((1 : ℝ) + 1) / spacing a_UV m⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have h4 : spacing a_UV m * (((1 : ℝ) + 1) / spacing a_UV m) = 2 := by
    field_simp <;> norm_num
  have h5 := mul_lt_mul_of_pos_left h3 ham
  linarith

/-- The lattice state of the rung `m` at the oscillating symbol. -/
lemma evLat_oscSym (ha : 0 < a_UV) (m : ℕ) :
    evLat C β M ha m (MvPolynomial.X (oscSym G M)) = (-1 : ℝ) ^ m * oscP a_UV m := by
  have hrep : ∀ k : ℕ, rep a_UV M m k (MvPolynomial.X (oscSym G M)) =
      fun _ : Link4D (latN M m k) → G ↦ (-1 : ℝ) ^ m * oscP a_UV m := by
    intro k
    rw [rep_X]
    funext U
    show spacing a_UV m *
        ∑ _n ∈ Finset.Ico ⌈((1 : ℝ) - 1) / spacing a_UV m⌉
          (⌊((1 : ℝ) + 1) / spacing a_UV m⌋ + 1), (-1 : ℝ) ^ m =
      (-1 : ℝ) ^ m * (spacing a_UV m *
        ((Finset.Ico ⌈((1 : ℝ) - 1) / spacing a_UV m⌉
          (⌊((1 : ℝ) + 1) / spacing a_UV m⌋ + 1)).card : ℝ))
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hK : ∀ k : ℕ, evLatK C a_UV β M m k (MvPolynomial.X (oscSym G M)) =
      (-1 : ℝ) ^ m * oscP a_UV m := by
    intro k
    rw [evLatK_apply, hrep k]
    exact ymExpect4D_const G C.continuous_wilsonPlaq _ _ _
  apply le_antisymm
  · exact hypLim_le _ _ (Filter.Eventually.of_forall fun k ↦ (hK k).le)
  · exact hypLim_ge _ _ (Filter.Eventually.of_forall fun k ↦ (hK k).ge)

/-- **THE LATTICE STATES OF THE FULL ALGEBRA OF SYMBOLS HAVE NO LIMIT ALONG THE WHOLE SEQUENCE OF
THE RUNGS**, at any coupling schedule: at the oscillating symbol they alternate in sign with a
modulus at least `2`. -/
theorem not_tendsto_evLat_oscSym (ha : 0 < a_UV) :
    ¬ ∃ y : ℝ, Tendsto (fun m : ℕ ↦ evLat C β M ha m (MvPolynomial.X (oscSym G M))) atTop
      (𝓝 y) := by
  rintro ⟨y, hy⟩
  have hy' : Tendsto (fun m : ℕ ↦ evLat C β M ha (m + 1) (MvPolynomial.X (oscSym G M))) atTop
      (𝓝 y) := hy.comp (tendsto_add_atTop_nat 1)
  have hprod := hy.mul hy'
  have hle : ∀ m : ℕ, evLat C β M ha m (MvPolynomial.X (oscSym G M)) *
      evLat C β M ha (m + 1) (MvPolynomial.X (oscSym G M)) ≤ -4 := by
    intro m
    rw [evLat_oscSym C β M ha m, evLat_oscSym C β M ha (m + 1)]
    have h1 := two_le_oscP ha m
    have h2 := two_le_oscP ha (m + 1)
    have hs : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ (m + 1)) = -1 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      norm_num
    have e : (-1 : ℝ) ^ m * oscP a_UV m * ((-1 : ℝ) ^ (m + 1) * oscP a_UV (m + 1)) =
        -(oscP a_UV m * oscP a_UV (m + 1)) := by
      calc (-1 : ℝ) ^ m * oscP a_UV m * ((-1 : ℝ) ^ (m + 1) * oscP a_UV (m + 1))
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1)) * (oscP a_UV m * oscP a_UV (m + 1)) := by ring
        _ = -(oscP a_UV m * oscP a_UV (m + 1)) := by
            rw [hs]
            ring
    rw [e]
    nlinarith
  have hlim : y * y ≤ -4 := le_of_tendsto' hprod hle
  nlinarith [mul_self_nonneg y]

/-- **NO `I-E1` ALONG THE WHOLE SEQUENCE FOR THIS DATUM**: for no constant `K` does the kernel's
`InterfaceE1Along` hold along `atTop` for the datum of the full algebra of symbols and its
lattice states. A statement without subsequences needs a family of symbols that is coherent
across the rungs. -/
theorem not_interfaceE1Along_atTop (ha : 0 < a_UV) (K : Obs G M → ℕ → ℝ) :
    ¬ InterfaceE1Along atTop a_UV (sliceDatum C β M ha) (evLat C β M ha) K := by
  intro h
  exact not_tendsto_evLat_oscSym C β M ha
    ⟨_, h.hlim (MvPolynomial.X (oscSym G M) : Obs G M)⟩

end NoLimit

end

#print axioms Aperanton.SliceFieldState4D.isSlabSum_rep
#print axioms Aperanton.SliceFieldState4D.evLat_cluster
#print axioms Aperanton.SliceFieldState4D.interfaceStateT_sliceDatum
#print axioms Aperanton.SliceFieldState4D.sliceScheme
#print axioms Aperanton.SliceFieldState4D.sliceScheme_evLat
#print axioms Aperanton.SliceFieldState4D.ev_trivial_of_defect_tendsto_zero
#print axioms Aperanton.SliceFieldState4D.su2SliceScheme
#print axioms Aperanton.SliceFieldState4D.not_tendsto_evLat_oscSym
#print axioms Aperanton.SliceFieldState4D.not_interfaceE1Along_atTop

end Aperanton.SliceFieldState4D
