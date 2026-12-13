/-
  Aperanton/LayerReflectionConfig4D.lean

  THE REFLECTION THROUGH A LAYER, FOR FUNCTIONS OF THE CONFIGURATION

  The Clay spec page, section 107, rows LC1 to LC8 (staked alone, 2da8a2c36b, 2026-11-19 07:34 EST,
  before any line of this file).  For the record's 5.1 (ii) and nothing else: rows H2 (at the even
  lags) and H5c of the chain of the slope page's 77.3, and input 4 of Claim F.

  WHAT IT PROVES.  `layerRefl U = reflLinkConfig0 (shift0Conf (-1) U)` is the reflection of a
  configuration through the layer of time-like links below the slice `0`.  On a box
  `N = cons4 (2 * (m + 1)) Ms` with `0 < m`, for a continuous class function `s` with continuous
  features and for continuous functions of the configuration that READ THE HALF (`ReadsHalf m`:
  no link of the kernel's `isNegHalfLink m`, at the parameter `m` and not `m + 1`) and are
  INVARIANT AT THE TWO ENDS (`EndInv m`: the gauge transformations at the sites of the times
  `0` and `m`):

    (i)   `layer_refl_var_nonneg`:       0 ≤ E[F∘θ · F] - E[F]²                       (0 ≤ β)
    (ii)  `layer_refl_cov_sq_le`:        (E[F∘θ · H] - E[F] E[H])² ≤ (…F…) (…H…)     (0 ≤ β)
    (iii) `layer_refl_plaq_cov_sq_le`:   (E[F · s(U_p)] - E[F] E[s(U_p)])² ≤ G₁ (E[F∘θ · F] - E[F]²)
          for a plaquette `p` of space based at the time `0`, `0 < β`, with
          `G₁ = (Σ λ²) · shiftConst 4 β (4 Bd) · exp (4 β Bd)`, under a four-link expansion of `s`.

  For the real part of the character of a continuous unitary representation the features are
  written out (`charFeat`, `charPlaq_feat`), so (i) and (ii) hold for it with no hypothesis on
  features (`layer_refl_var_nonneg_char`, `layer_refl_cov_sq_le_char`).

  HOW.  `LayerReflectionForm4D` proves the three statements for functions of a BLOCK.  This module
  is the passage: a function that reads the half is a function of the first block (`halfFn`), its
  mirror is that function of the reversed second block (`halfFn_layerRefl`, the row LF7 of 101),
  and the invariance at the two ends is the invariance of that function at the bottom slice of a
  block and of its reversal (`botInv_halfFn`, `botInv_halfFn_rev`).  Every one of these four steps
  compares two configurations through ONE lemma, `eq_off_negHalf`: two configurations with the
  same slices `0, …, m` and the same time-like links between them agree outside the negative half.
  The covariance forms follow from the raw positivity as seat `iii-44`'s RS2 and RS3 follow from
  the site reflection: the same proofs, with the reflection changed.

  WHAT IT REFUSES.  It takes no gap, no cold box and no limit as a hypothesis.  It does not prove
  that a given field reads the half (for the cube field: `CubeFieldHalfSupport4D`), nor the
  four-link expansion of a character (`LayerReflectionChar4D`), nor inputs 3a and 3b, nor (V).
  It shortens no statement of the record's 5.1.  The four-dimensional continuum gap is not proved.
-/
import Aperanton.LayerReflectionForm4D
import Aperanton.OneStepReflection4D
import Aperanton.SlabPolynomialAlgebra4D

set_option linter.style.header false
set_option linter.style.setOption false

namespace Aperanton.LayerReflectionConfig4D

open Aperanton.LatticeGaugeModel4D Aperanton.ContinuumRungBridge4D
open Aperanton.WilsonTimeSymmetries4D Aperanton.LayerBlockSplit4D
open Aperanton.PositiveFormShift Aperanton.LayerReflectionForm4D

noncomputable section

/-! ## Part 1. The reflection through a layer (LC1) -/

/-- The reflection of a configuration through the layer of time-like links below the slice `0`:
the slice `t` becomes the slice `-1 - t` and the time-like links are inverted. -/
def layerRefl {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G) : Link4D N → G :=
  reflLinkConfig0 (shift0Conf (-1) U)

lemma layerRefl_def {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G) :
    layerRefl U = reflLinkConfig0 (shift0Conf (-1) U) := rfl

/-- The same map with the time shift outside the site reflection. -/
lemma layerRefl_eq_shift {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G) :
    layerRefl U = shift0Conf 1 (reflLinkConfig0 U) :=
  (SlabPolynomialAlgebra4D.shift0Conf_reflLinkConfig0 1 U).symm

/-- **LC1.** The reflection through a layer is an involution. -/
theorem layerRefl_layerRefl {N : Fin 4 → ℕ} {G : Type*} [Group G] (U : Link4D N → G) :
    layerRefl (layerRefl U) = U := by
  unfold layerRefl
  rw [SlabPolynomialAlgebra4D.shift0Conf_reflLinkConfig0, reflLinkConfig0_involutive,
    SlabPolynomialCluster4D.shift0Conf_shift0Conf, neg_add_cancel,
    SlabPolynomialCluster4D.shift0Conf_zero]

/-- **LC1.** The reflection through a layer is continuous. -/
lemma continuous_layerRefl {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {N : Fin 4 → ℕ} : Continuous (layerRefl : (Link4D N → G) → (Link4D N → G)) :=
  (continuous_reflLinkConfig0 G).comp (SlabPolynomialCluster4D.continuous_shift0Conf G (-1))

/-- **LC1.** The expectation does not see the reflection through a layer, for a class function
that does not see the inversion. -/
theorem ymExpect4D_layerRefl {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (F : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ F (layerRefl U)) = ymExpect4D G s β N F :=
  (ymExpect4D_shift0Conf G s β N (-1) (fun V ↦ F (reflLinkConfig0 V))).trans
    (ymExpect4D_reflLinkConfig0 G hconj hinv β N F)

/-- **LC1.** The reflected form is symmetric, for every two functions of the configuration. -/
theorem layer_refl_form_symm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (F H : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ H (layerRefl U) * F U) =
      ymExpect4D G s β N (fun U ↦ F (layerRefl U) * H U) := by
  have h := ymExpect4D_layerRefl hconj hinv β
    (fun V : Link4D N → G ↦ H (layerRefl V) * F V)
  rw [← h]
  congr 1
  funext U
  rw [layerRefl_layerRefl, mul_comm]

/-- **LC1.** The same symmetry with the mirror moved from one factor to the other. -/
theorem layer_refl_form_swap {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ}
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    (F H : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ F (layerRefl U) * H U) =
      ymExpect4D G s β N (fun U ↦ F U * H (layerRefl U)) := by
  rw [layer_refl_form_symm hconj hinv β H F]
  congr 1
  funext U
  exact mul_comm _ _

/-! ## Part 2. Time-like links and slices under the three maps (LC2) -/

/-- The time-like links of a time-shifted configuration. -/
lemma timeAt_shift0Conf {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} (j : ℤ) (t : ZMod L)
    (U : Link4D (cons4 L Ms) → G) :
    timeAt t (shift0Conf j U) = timeAt (t + (j : ZMod L)) U := by
  funext y
  simp only [timeAt, shift0Conf, shift0Site_consSite4D]

/-- The time-like links of a site-reflected configuration.  The base site of the mirror of a
time-like link is the kernel's `SlabPolynomialCluster4D.update_consSite4D_neg`. -/
lemma timeAt_reflLinkConfig0 {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G] (t : ZMod L)
    (W : Link4D (cons4 L Ms) → G) (y : Site3D Ms) :
    timeAt t (reflLinkConfig0 W) y = (timeAt (-t - 1) W y)⁻¹ := by
  have h1 : reflLinkConfig0 W ((consSite4D t y, 0) : Link4D (cons4 L Ms)) =
      (W (reflLinkPerm0 ((consSite4D t y, 0) : Link4D (cons4 L Ms))))⁻¹ := by
    unfold reflLinkConfig0
    exact ite_eq_left rfl
  have h2 : reflLinkPerm0 ((consSite4D t y, 0) : Link4D (cons4 L Ms)) =
      (consSite4D (-t - 1) y, 0) :=
    (reflLinkPerm0_apply _).trans ((ite_eq_left rfl).trans
      (congrArg (fun z : Site4D (cons4 L Ms) ↦ ((z, 0) : Link4D (cons4 L Ms)))
        (SlabPolynomialCluster4D.update_consSite4D_neg t y)))
  change reflLinkConfig0 W ((consSite4D t y, 0) : Link4D (cons4 L Ms)) =
    (W ((consSite4D (-t - 1) y, 0) : Link4D (cons4 L Ms)))⁻¹
  rw [h1, h2]

/-- The slices of a gauge-transformed configuration. -/
lemma sliceAt_gaugeTransform4D {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G]
    (g : Site4D (cons4 L Ms) → G) (t : ZMod L) (U : Link4D (cons4 L Ms) → G) :
    sliceAt t (gaugeTransform4D g U) =
      gauge3D (fun y ↦ g (consSite4D t y)) (sliceAt t U) := by
  funext e
  change g (consSite4D t e.1) * U (consSite4D t e.1, Fin.succ e.2) *
      (g (shiftSite4D (consSite4D t e.1) (Fin.succ e.2)))⁻¹ =
    g (consSite4D t e.1) * U (consSite4D t e.1, Fin.succ e.2) *
      (g (consSite4D t (shiftSite3D e.1 e.2)))⁻¹
  rw [shiftSite4D_cons_succ]

/-- The time-like links of a gauge-transformed configuration. -/
lemma timeAt_gaugeTransform4D {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G]
    (g : Site4D (cons4 L Ms) → G) (t : ZMod L) (U : Link4D (cons4 L Ms) → G) (y : Site3D Ms) :
    timeAt t (gaugeTransform4D g U) y =
      g (consSite4D t y) * timeAt t U y * (g (consSite4D (t + 1) y))⁻¹ := by
  change g (consSite4D t y) * U (consSite4D t y, 0) *
      (g (shiftSite4D (consSite4D t y) 0))⁻¹ =
    g (consSite4D t y) * U (consSite4D t y, 0) * (g (consSite4D (t + 1) y))⁻¹
  rw [shiftSite4D_cons_zero]

/-- The slices of a configuration reflected through the layer. -/
lemma sliceAt_layerRefl {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G] (t : ZMod L)
    (U : Link4D (cons4 L Ms) → G) :
    sliceAt t (layerRefl U) = sliceAt (-t + ((-1 : ℤ) : ZMod L)) U := by
  unfold layerRefl
  rw [sliceAt_reflLinkConfig0, sliceAt_shift0Conf]

/-- The time-like links of a configuration reflected through the layer. -/
lemma timeAt_layerRefl {L : ℕ} {Ms : Fin 3 → ℕ} {G : Type*} [Group G] (t : ZMod L)
    (U : Link4D (cons4 L Ms) → G) (y : Site3D Ms) :
    timeAt t (layerRefl U) y = (timeAt (-t - 1 + ((-1 : ℤ) : ZMod L)) U y)⁻¹ := by
  unfold layerRefl
  rw [timeAt_reflLinkConfig0, timeAt_shift0Conf]

/-! ## Part 3. The times of the two halves under the reflection, and agreement outside the
negative half (LC3) -/

/-- The first time of the first half is the time `0`. -/
lemma timeLo_zero (m : ℕ) : timeLo m 0 = 0 := by
  unfold timeLo
  have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
  rw [h0, Nat.cast_zero]

/-- The mirror of the time `j` of the first half is the time `m - j` of the second. -/
lemma neg_timeLo (m : ℕ) (j : Fin (m + 1)) :
    -(timeLo m j) + ((-1 : ℤ) : ZMod (2 * (m + 1))) = timeHi m j.rev := by
  have hsum : timeHi m j.rev + timeLo m j + 1 = 0 := by
    have hj := j.isLt
    have hnat : m + 1 + (j.rev : ℕ) + (j : ℕ) + 1 = 2 * (m + 1) := by
      simp only [Fin.val_rev]
      omega
    have h := congrArg (Nat.cast (R := ZMod (2 * (m + 1)))) hnat
    rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hc : ((-1 : ℤ) : ZMod (2 * (m + 1))) = -1 := by simp
  linear_combination (-1 : ZMod (2 * (m + 1))) * hsum + hc

/-- The mirror of the layer above the time `j` of the first half is the layer above the time
`m - 1 - j` of the second. -/
lemma neg_timeLo_castSucc (m : ℕ) (j : Fin m) :
    -(timeLo m j.castSucc) - 1 + ((-1 : ℤ) : ZMod (2 * (m + 1))) = timeHi m j.rev.castSucc := by
  have hsum : timeHi m j.rev.castSucc + timeLo m j.castSucc + 2 = 0 := by
    have hj := j.isLt
    have hnat : m + 1 + ((j.rev.castSucc : Fin (m + 1)) : ℕ) +
        ((j.castSucc : Fin (m + 1)) : ℕ) + 2 = 2 * (m + 1) := by
      simp only [Fin.val_castSucc, Fin.val_rev]
      omega
    have h := congrArg (Nat.cast (R := ZMod (2 * (m + 1)))) hnat
    rw [ZMod.natCast_self, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat] at h
    exact h
  have hc : ((-1 : ℤ) : ZMod (2 * (m + 1))) = -1 := by simp
  linear_combination (-1 : ZMod (2 * (m + 1))) * hsum + hc

/-- The time of a site of a slice of the first half, as a number. -/
lemma val_time_lo {Ms : Fin 3 → ℕ} (m : ℕ) (j : Fin (m + 1)) (y : Site3D Ms) :
    ((consSite4D (timeLo m j) y : Site4D (cons4 (2 * (m + 1)) Ms)) 0).val = j.val :=
  timeLo_val m j

/-- The time of a site of a slice of the second half, as a number. -/
lemma val_time_hi {Ms : Fin 3 → ℕ} (m : ℕ) (j : Fin (m + 1)) (y : Site3D Ms) :
    ((consSite4D (timeHi m j) y : Site4D (cons4 (2 * (m + 1)) Ms)) 0).val = m + 1 + j.val :=
  timeHi_val m j

/-- A link with a time side is in the negative half at depth `q` iff its time is at least
`q`. -/
lemma isNegHalfLink_time_iff {N : Fin 4 → ℕ} (q : ℕ) (z : Site4D N) :
    isNegHalfLink q ((z, 0) : Link4D N) ↔ q ≤ (z 0).val := by
  unfold isNegHalfLink
  exact Iff.of_eq (ite_eq_left rfl)

/-- A link of space is in the negative half at depth `q` iff its time is above `q`. -/
lemma isNegHalfLink_space_iff {N : Fin 4 → ℕ} (q : ℕ) (z : Site4D N) {μ : Fin 4}
    (hμ : μ ≠ 0) : isNegHalfLink q ((z, μ) : Link4D N) ↔ q < (z 0).val := by
  unfold isNegHalfLink
  exact Iff.of_eq (ite_eq_right hμ)

/-- **LC3.** On the torus of time extent `2 (m + 1)`: two configurations with the same slices of
the first block and the same time-like links between them agree at every link outside the
negative half at depth `m`.  The six kinds of links of two blocks, once. -/
lemma eq_off_negHalf {G : Type*} {Ms : Fin 3 → ℕ} {m : ℕ}
    {U V : Link4D (cons4 (2 * (m + 1)) Ms) → G}
    (hS : ∀ j : Fin (m + 1), sliceAt (timeLo m j) U = sliceAt (timeLo m j) V)
    (hI : ∀ j : Fin m, timeAt (timeLo m j.castSucc) U = timeAt (timeLo m j.castSucc) V)
    (e : Link4D (cons4 (2 * (m + 1)) Ms)) (he : ¬ isNegHalfLink m e) : U e = V e := by
  obtain ⟨i, rfl⟩ := (blockLinkEquiv Ms m).surjective e
  rcases i with (⟨j, e'⟩ | ⟨j, y⟩ | y) | (⟨j, e'⟩ | ⟨j, y⟩ | y)
  · rw [blockLinkEquiv_fst_slice]
    exact congrFun (hS j) e'
  · rw [blockLinkEquiv_fst_inner]
    exact congrFun (hI j) y
  · refine absurd ?_ he
    rw [blockLinkEquiv_fst_cut]
    exact (isNegHalfLink_time_iff m _).mpr
      ((val_time_lo m (Fin.last m) y).trans (Fin.val_last m)).ge
  · refine absurd ?_ he
    rw [blockLinkEquiv_snd_slice]
    refine (isNegHalfLink_space_iff m _ (Fin.succ_ne_zero _)).mpr ?_
    have h := val_time_hi m j e'.1
    omega
  · refine absurd ?_ he
    rw [blockLinkEquiv_snd_inner]
    refine (isNegHalfLink_time_iff m _).mpr ?_
    have h := val_time_hi m j.castSucc y
    omega
  · refine absurd ?_ he
    rw [blockLinkEquiv_snd_cut]
    refine (isNegHalfLink_time_iff m _).mpr ?_
    have h := val_time_hi m (Fin.last m) y
    omega

/-! ## Part 4. The two hypotheses on a function of the configuration -/

/-- A function of the configuration **reads the half** at depth `q`: it takes the same value on
two configurations that agree at every link outside the negative half at depth `q`.  Those links
are the links with a time side based at the times `0, …, q - 1` and the links of space at the
times `0, …, q`.  It is the kernel's `OneStep4D.DependsOn` at that set of links, so the calculus
of `DependsOn` (constants, sums, products, plaquettes) applies to it as it stands. -/
abbrev ReadsHalf {N : Fin 4 → ℕ} {G : Type*} [Group G] (q : ℕ) (F : (Link4D N → G) → ℝ) :
    Prop :=
  OneStep4D.DependsOn (fun e : Link4D N ↦ ¬ isNegHalfLink q e) F

/-- A function of the configuration is **invariant at the two ends** at depth `q`: it does not
see a gauge transformation that is trivial at every site whose time is neither `0` nor `q`.
The time of a site is read as a number (`ZMod.val`), as the kernel's `isNegHalfLink` reads
it. -/
def EndInv {N : Fin 4 → ℕ} {G : Type*} [Group G] (q : ℕ) (F : (Link4D N → G) → ℝ) : Prop :=
  ∀ g : Site4D N → G, (∀ z : Site4D N, (z 0).val ≠ 0 → (z 0).val ≠ q → g z = 1) →
    ∀ U : Link4D N → G, F (gaugeTransform4D g U) = F U

lemma ReadsHalf.sub_const {N : Fin 4 → ℕ} {G : Type*} [Group G] {q : ℕ}
    {F : (Link4D N → G) → ℝ}
    (h : ReadsHalf q F) (c : ℝ) : ReadsHalf q (fun U ↦ F U - c) := fun U V hUV ↦
  congrArg (fun t : ℝ ↦ t - c) (h U V hUV)

lemma ReadsHalf.lin {N : Fin 4 → ℕ} {G : Type*} [Group G] {q : ℕ} {F H : (Link4D N → G) → ℝ}
    (hF : ReadsHalf q F) (hH : ReadsHalf q H) (c d t : ℝ) :
    ReadsHalf q (fun U ↦ (F U - c) + t * (H U - d)) := fun U V hUV ↦ by
  change (F U - c) + t * (H U - d) = (F V - c) + t * (H V - d)
  rw [hF U V hUV, hH U V hUV]

lemma EndInv.sub_const {N : Fin 4 → ℕ} {G : Type*} [Group G] {q : ℕ}
    {F : (Link4D N → G) → ℝ} (h : EndInv q F) (c : ℝ) : EndInv q (fun U ↦ F U - c) :=
  fun g hg U ↦ congrArg (fun t : ℝ ↦ t - c) (h g hg U)

lemma EndInv.lin {N : Fin 4 → ℕ} {G : Type*} [Group G] {q : ℕ} {F H : (Link4D N → G) → ℝ}
    (hF : EndInv q F) (hH : EndInv q H) (c d t : ℝ) :
    EndInv q (fun U ↦ (F U - c) + t * (H U - d)) := fun g hg U ↦ by
  change (F (gaugeTransform4D g U) - c) + t * (H (gaugeTransform4D g U) - d) =
    (F U - c) + t * (H U - d)
  rw [hF g hg U, hH g hg U]

/-- A function invariant under every gauge transformation is invariant at the two ends. -/
lemma EndInv.of_gauge_inv {N : Fin 4 → ℕ} {G : Type*} [Group G] {F : (Link4D N → G) → ℝ}
    (h : ∀ (g : Site4D N → G) (U : Link4D N → G), F (gaugeTransform4D g U) = F U) (q : ℕ) :
    EndInv q F := fun g _ U ↦ h g U

/-! ## Part 5. A function of the configuration as a function of a block (LC4, LF7) -/

/-- A gauge transformation of a slice by a function that is pointwise another one. -/
lemma gauge3D_of_eq {M : Fin 3 → ℕ} {H : Type*} [Group H] {g g' : Site3D M → H}
    (h : ∀ y, g y = g' y) (V : Link3D M → H) : gauge3D g V = gauge3D g' V := by
  rw [funext h]

/-- A gauge transformation of a slice by a function that is pointwise trivial. -/
lemma gauge3D_of_eq_one {M : Fin 3 → ℕ} {H : Type*} [Group H] {g : Site3D M → H}
    (h : ∀ y, g y = 1) (V : Link3D M → H) : gauge3D g V = V := by
  funext e
  simp only [gauge3D, h, one_mul, inv_one, mul_one]

/-- The gauge function supported on the slice `j₀` of the first half.  The time of a site is
compared as a number: an equation between a time of the box `cons4 L Ms` and a time of the
circle `ZMod L` has its two sides in types that are equal only after `cons4` is unfolded, and
the instance search does not unfold it. -/
def sliceGauge {G : Type*} [Group G] {Ms : Fin 3 → ℕ} {m : ℕ} (j₀ : Fin (m + 1))
    (h : Site3D Ms → G) : Site4D (cons4 (2 * (m + 1)) Ms) → G :=
  fun z ↦ if (z 0).val = j₀.val then h (Fin.tail z) else 1

lemma sliceGauge_of_ne {G : Type*} [Group G] {Ms : Fin 3 → ℕ} {m : ℕ} {j₀ : Fin (m + 1)}
    {h : Site3D Ms → G} {z : Site4D (cons4 (2 * (m + 1)) Ms)} (hz : (z 0).val ≠ j₀.val) :
    sliceGauge j₀ h z = 1 := by
  unfold sliceGauge
  exact ite_eq_right hz

lemma sliceGauge_cons_self {G : Type*} [Group G] {Ms : Fin 3 → ℕ} {m : ℕ} (j₀ : Fin (m + 1))
    (h : Site3D Ms → G) (y : Site3D Ms) :
    sliceGauge j₀ h (consSite4D (timeLo m j₀) y) = h y := by
  unfold sliceGauge
  exact (ite_eq_left (val_time_lo m j₀ y)).trans (congrArg h (tail_consSite4D _ y))

lemma sliceGauge_cons_ne {G : Type*} [Group G] {Ms : Fin 3 → ℕ} {m : ℕ} {j₀ j : Fin (m + 1)}
    (hj : j ≠ j₀) (h : Site3D Ms → G) (y : Site3D Ms) :
    sliceGauge j₀ h (consSite4D (timeLo m j) y) = 1 :=
  sliceGauge_of_ne (fun hc ↦ hj (Fin.ext ((val_time_lo m j y).symm.trans hc)))

/-- The function of the first block read off a function of the configuration: the second block
is set to the identity. -/
def halfFn {G : Type*} [Group G] [MeasurableSpace G] {Ms : Fin 3 → ℕ} {m : ℕ}
    (F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ) (x : Block G Ms m) : ℝ :=
  F (blockEquiv G Ms m (x, fun _ ↦ 1))

lemma continuous_halfFn {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {Ms : Fin 3 → ℕ} {m : ℕ} {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ}
    (hF : Continuous F) : Continuous (halfFn F : Block G Ms m → ℝ) := by
  have h1 : Continuous (fun x : Block G Ms m ↦
      ((x, fun _ ↦ 1) : Block G Ms m × Block G Ms m)) :=
    continuous_id.prodMk continuous_const
  exact hF.comp ((continuous_blockEquiv G Ms m).comp h1)

/-- A function that reads the half reads the first block only. -/
lemma halfFn_eq {G : Type*} [Group G] [MeasurableSpace G] {Ms : Fin 3 → ℕ} {m : ℕ}
    {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ} (hFs : ReadsHalf m F)
    (x x' : Block G Ms m) : F (blockEquiv G Ms m (x, x')) = halfFn F x := by
  change F (blockEquiv G Ms m (x, x')) = F (blockEquiv G Ms m (x, fun _ ↦ 1))
  refine hFs _ _ (eq_off_negHalf (fun j ↦ ?_) (fun j ↦ ?_))
  · rw [sliceAt_blockEquiv_lo, sliceAt_blockEquiv_lo]
  · rw [timeAt_blockEquiv_lo_inner, timeAt_blockEquiv_lo_inner]

/-- **LF7.** The mirror of a function that reads the half is that function of the reversed
second block. -/
lemma halfFn_layerRefl {G : Type*} [Group G] [MeasurableSpace G] {Ms : Fin 3 → ℕ} {m : ℕ}
    {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ} (hFs : ReadsHalf m F)
    (x x' : Block G Ms m) :
    F (layerRefl (blockEquiv G Ms m (x, x'))) = halfFn F (revBlock x') := by
  change F (layerRefl (blockEquiv G Ms m (x, x'))) =
    F (blockEquiv G Ms m (revBlock x', fun _ ↦ 1))
  refine hFs _ _ (eq_off_negHalf (fun j ↦ ?_) (fun j ↦ ?_))
  · rw [sliceAt_layerRefl, neg_timeLo, sliceAt_blockEquiv_hi, sliceAt_blockEquiv_lo,
      bS_revBlock]
  · funext y
    rw [timeAt_layerRefl, neg_timeLo_castSucc, timeAt_blockEquiv_hi_inner,
      timeAt_blockEquiv_lo_inner]
    rfl

/-- **LF7.** A function that reads the half and is invariant at the two ends gives a function
of a block that does not see the gauge transformations of its bottom slice. -/
lemma botInv_halfFn {G : Type*} [Group G] [MeasurableSpace G] {Ms : Fin 3 → ℕ} {m : ℕ}
    (hm : 0 < m) {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ} (hFs : ReadsHalf m F)
    (hFg : EndInv m F) : BotInv hm (halfFn F) := by
  intro g x
  have hg : F (gaugeTransform4D (sliceGauge (0 : Fin (m + 1)) g)
      (blockEquiv G Ms m (x, fun _ ↦ 1))) = F (blockEquiv G Ms m (x, fun _ ↦ 1)) :=
    hFg _ (fun z hz0 _ ↦ sliceGauge_of_ne (fun hc ↦ hz0 hc)) _
  change F (blockEquiv G Ms m (gaugeBot hm g x, fun _ ↦ 1)) =
    F (blockEquiv G Ms m (x, fun _ ↦ 1))
  refine Eq.trans (hFs _ _ (eq_off_negHalf (fun j ↦ ?_) (fun j ↦ ?_))) hg
  · rw [sliceAt_blockEquiv_lo, sliceAt_gaugeTransform4D, sliceAt_blockEquiv_lo]
    by_cases hj : j = 0
    · subst hj
      exact (bS_gaugeBot_zero hm g x).trans
        (gauge3D_of_eq (fun y ↦ (sliceGauge_cons_self (0 : Fin (m + 1)) g y).symm) (bS x 0))
    · exact (bS_gaugeBot_of_ne hm g x hj).trans
        (gauge3D_of_eq_one (fun y ↦ sliceGauge_cons_ne hj g y) (bS x j)).symm
  · funext y
    rw [timeAt_blockEquiv_lo_inner, timeAt_gaugeTransform4D, timeAt_blockEquiv_lo_inner,
      timeLo_castSucc_add_one, sliceGauge_cons_ne (Fin.succ_ne_zero j) g y, inv_one, mul_one]
    by_cases hj : j = ⟨0, hm⟩
    · subst hj
      have h0 : (⟨0, hm⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := rfl
      rw [h0, sliceGauge_cons_self]
      exact congrFun (bI_gaugeBot_zero hm g x) y
    · have hc : j.castSucc ≠ (0 : Fin (m + 1)) := fun h ↦ by
        have hv : (j.castSucc : ℕ) = ((0 : Fin (m + 1)) : ℕ) := congrArg Fin.val h
        have hv' : (j : ℕ) = ((⟨0, hm⟩ : Fin m) : ℕ) := hv
        exact hj (Fin.ext hv')
      rw [sliceGauge_cons_ne hc g y, one_mul]
      exact congrFun (bI_gaugeBot_of_ne hm g x hj) y

/-- **LF7.** The same at the top slice: the composition with the reversal does not see the
gauge transformations of the bottom slice. -/
lemma botInv_halfFn_rev {G : Type*} [Group G] [MeasurableSpace G] {Ms : Fin 3 → ℕ} {m : ℕ}
    (hm : 0 < m) {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ} (hFs : ReadsHalf m F)
    (hFg : EndInv m F) : BotInv hm (fun x ↦ halfFn F (revBlock x)) := by
  intro g x
  have hg : F (gaugeTransform4D (sliceGauge (Fin.last m) g)
      (blockEquiv G Ms m (revBlock x, fun _ ↦ 1))) =
      F (blockEquiv G Ms m (revBlock x, fun _ ↦ 1)) :=
    hFg _ (fun z _ hzm ↦ sliceGauge_of_ne (fun hc ↦ hzm (hc.trans (Fin.val_last m)))) _
  change F (blockEquiv G Ms m (revBlock (gaugeBot hm g x), fun _ ↦ 1)) =
    F (blockEquiv G Ms m (revBlock x, fun _ ↦ 1))
  refine Eq.trans (hFs _ _ (eq_off_negHalf (fun j ↦ ?_) (fun j ↦ ?_))) hg
  · rw [sliceAt_blockEquiv_lo, sliceAt_gaugeTransform4D, sliceAt_blockEquiv_lo, bS_revBlock,
      bS_revBlock]
    by_cases hj : j = Fin.last m
    · subst hj
      rw [Fin.rev_last]
      exact (bS_gaugeBot_zero hm g x).trans
        (gauge3D_of_eq (fun y ↦ (sliceGauge_cons_self (Fin.last m) g y).symm) (bS x 0))
    · have hr : j.rev ≠ 0 := fun h ↦ hj (by
        have h1 := congrArg Fin.rev h
        rwa [Fin.rev_rev, Fin.rev_zero] at h1)
      exact (bS_gaugeBot_of_ne hm g x hr).trans
        (gauge3D_of_eq_one (fun y ↦ sliceGauge_cons_ne hj g y) (bS x j.rev)).symm
  · funext y
    rw [timeAt_blockEquiv_lo_inner, timeAt_gaugeTransform4D, timeAt_blockEquiv_lo_inner,
      timeLo_castSucc_add_one, sliceGauge_cons_ne (Fin.castSucc_ne_last j) g y, one_mul]
    have hjlt := j.isLt
    by_cases hs : j.succ = Fin.last m
    · have h1 : (j : ℕ) + 1 = m := by
        have h2 := congrArg Fin.val hs
        rwa [Fin.val_succ, Fin.val_last] at h2
      have hr : j.rev = ⟨0, hm⟩ := Fin.ext (by
        change (j.rev : ℕ) = 0
        rw [Fin.val_rev]
        omega)
      have hL : bI (revBlock (gaugeBot hm g x)) j y = (g y * bI x ⟨0, hm⟩ y)⁻¹ := by
        change (bI (gaugeBot hm g x) j.rev y)⁻¹ = (g y * bI x ⟨0, hm⟩ y)⁻¹
        rw [hr]
        exact congrArg (fun u : G ↦ u⁻¹) (congrFun (bI_gaugeBot_zero hm g x) y)
      have hR : bI (revBlock x) j y = (bI x ⟨0, hm⟩ y)⁻¹ := by
        change (bI x j.rev y)⁻¹ = (bI x ⟨0, hm⟩ y)⁻¹
        rw [hr]
      rw [hs, sliceGauge_cons_self, hL, hR, mul_inv_rev]
    · have hr : j.rev ≠ ⟨0, hm⟩ := fun h ↦ hs (Fin.ext (by
        have h1 : (j.rev : ℕ) = ((⟨0, hm⟩ : Fin m) : ℕ) := congrArg Fin.val h
        have h2 : (j.rev : ℕ) = 0 := h1
        rw [Fin.val_rev] at h2
        rw [Fin.val_succ, Fin.val_last]
        omega))
      rw [sliceGauge_cons_ne hs g y, inv_one, mul_one]
      change (bI (gaugeBot hm g x) j.rev y)⁻¹ = (bI x j.rev y)⁻¹
      rw [bI_gaugeBot_of_ne hm g x hr]

/-! ## Part 6. The positivity of the reflection through a layer (LC5) -/

/-- The positivity of the reflection through a layer on the torus of time extent `2 (m + 1)`. -/
theorem layer_refl_pos_cons {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ} (hm : 0 < m) {s : G → ℝ}
    (hs : Continuous s) (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J]
    {b : J → G → ℝ} (hb : ∀ j, Continuous (b j))
    (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u) {β : ℝ} (hβ : 0 ≤ β)
    {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ} (hF : Continuous F)
    (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    0 ≤ ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) (fun U ↦ F (layerRefl U) * F U) :=
  ymExpect4D_layer_nonneg hs hconj hb hfeat hβ hm (continuous_halfFn hF)
    (botInv_halfFn hm hFs hFg) (botInv_halfFn_rev hm hFs hFg)
    (fun x x' ↦ by
      rw [halfFn_eq hFs x x', halfFn_layerRefl hFs x x']
      exact mul_comm _ _)

/-- **The positivity of the reflection through a layer.**  On a box `N = cons4 (2 (m + 1)) Ms`
with `0 < m`, for a continuous class function with continuous features and `0 ≤ β`: for a
continuous function of the configuration that reads the half and is invariant at the two ends,
the expectation of the product of its mirror and itself is not negative. -/
theorem layer_refl_pos {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [inst : ∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ} {m : ℕ}
    (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hb : ∀ j, Continuous (b j)) (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u)
    {β : ℝ} (hβ : 0 ≤ β) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    0 ≤ ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) := by
  subst hN
  have : ∀ a, NeZero (Ms a) := fun a ↦ inst (Fin.succ a)
  exact layer_refl_pos_cons hm hs hconj hb hfeat hβ hF hFs hFg

/-- The expectation of the product of the centred mirror and the centred function. -/
lemma expect_centred_refl {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) (hinv : ∀ u : G, s u⁻¹ = s u) (β : ℝ)
    {F : (Link4D N → G) → ℝ} (hF : Continuous F) {c W : ℝ}
    (hc : c = ymExpect4D G s β N F)
    (hW : W = ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U)) :
    ymExpect4D G s β N (fun U ↦ (F (layerRefl U) - c) * (F U - c)) = W - c ^ 2 := by
  have hone : Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) := continuous_const
  have E1 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ (1 : ℝ)) = 1 :=
    ymExpect4D_const G hs β N 1
  have hFθ : Continuous (fun U : Link4D N → G ↦ F (layerRefl U)) :=
    hF.comp continuous_layerRefl
  have cFθF : Continuous (fun U : Link4D N → G ↦ F (layerRefl U) * F U) := hFθ.mul hF
  have eFθ : ymExpect4D G s β N (fun U ↦ F (layerRefl U)) = c := by
    rw [ymExpect4D_layerRefl hconj hinv β F, hc]
  have h : (fun U : Link4D N → G ↦ (F (layerRefl U) - c) * (F U - c)) =
      fun U ↦ 1 * (F (layerRefl U) * F U) + (-c) * F (layerRefl U) +
        (-c) * F U + c * c * 1 := by
    funext U
    ring
  rw [h, OneStep4D.expect_lin4 hs β cFθF hFθ hF hone, E1, eFθ, ← hc, ← hW]
  ring

/-- **(i) of the slope page's 77.4.**  The reflected variance of the layer reflection is not
negative. -/
theorem layer_refl_var_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ}
    {m : ℕ} (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hb : ∀ j, Continuous (b j)) (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u)
    {β : ℝ} (hβ : 0 ≤ β) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    0 ≤ ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) - ymExpect4D G s β N F ^ 2 := by
  have hinv : ∀ u : G, s u⁻¹ = s u := feat_inv hfeat
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ymExpect4D G s β N F := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) :=
    ⟨_, rfl⟩
  rw [← hW, ← hc]
  have hrp : 0 ≤ ymExpect4D G s β N (fun U ↦ (F (layerRefl U) - c) * (F U - c)) :=
    layer_refl_pos hN hm hs hconj hb hfeat hβ (hF.sub continuous_const) (hFs.sub_const c)
      (hFg.sub_const c)
  rw [expect_centred_refl hs hconj hinv β hF hc hW] at hrp
  exact hrp

/-- **(ii) of the slope page's 77.4.**  The Schwarz inequality of the layer reflection, in its
covariance form, with the mirror on the first factor. -/
theorem layer_refl_cov_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ}
    {m : ℕ} (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hb : ∀ j, Continuous (b j)) (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u)
    {β : ℝ} (hβ : 0 ≤ β) {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H)
    (hFs : ReadsHalf m F) (hFg : EndInv m F) (hHs : ReadsHalf m H) (hHg : EndInv m H) :
    (ymExpect4D G s β N (fun U ↦ F (layerRefl U) * H U) -
        ymExpect4D G s β N F * ymExpect4D G s β N H) ^ 2 ≤
      (ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) - ymExpect4D G s β N F ^ 2) *
        (ymExpect4D G s β N (fun U ↦ H (layerRefl U) * H U) -
          ymExpect4D G s β N H ^ 2) := by
  have hinv : ∀ u : G, s u⁻¹ = s u := feat_inv hfeat
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ymExpect4D G s β N F := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ymExpect4D G s β N H := ⟨_, rfl⟩
  obtain ⟨WF, hWF⟩ : ∃ W : ℝ, W = ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) :=
    ⟨_, rfl⟩
  obtain ⟨WH, hWH⟩ : ∃ W : ℝ, W = ymExpect4D G s β N (fun U ↦ H (layerRefl U) * H U) :=
    ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ymExpect4D G s β N (fun U ↦ F (layerRefl U) * H U) :=
    ⟨_, rfl⟩
  rw [← hX, ← hc, ← hd, ← hWF, ← hWH]
  have hone : Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) := continuous_const
  have E1 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ (1 : ℝ)) = 1 :=
    ymExpect4D_const G hs β N 1
  have hFθ : Continuous (fun U : Link4D N → G ↦ F (layerRefl U)) :=
    hF.comp continuous_layerRefl
  have hHθ : Continuous (fun U : Link4D N → G ↦ H (layerRefl U)) :=
    hH.comp continuous_layerRefl
  have cFθH : Continuous (fun U : Link4D N → G ↦ F (layerRefl U) * H U) := hFθ.mul hH
  have cHθF : Continuous (fun U : Link4D N → G ↦ H (layerRefl U) * F U) := hHθ.mul hF
  have cF' : Continuous (fun U : Link4D N → G ↦ F U - c) := hF.sub continuous_const
  have cH' : Continuous (fun U : Link4D N → G ↦ H U - d) := hH.sub continuous_const
  have cFθ' : Continuous (fun U : Link4D N → G ↦ F (layerRefl U) - c) :=
    hFθ.sub continuous_const
  have cHθ' : Continuous (fun U : Link4D N → G ↦ H (layerRefl U) - d) :=
    hHθ.sub continuous_const
  have cA : Continuous (fun U : Link4D N → G ↦ (F (layerRefl U) - c) * (F U - c)) :=
    cFθ'.mul cF'
  have cB : Continuous (fun U : Link4D N → G ↦ (F (layerRefl U) - c) * (H U - d)) :=
    cFθ'.mul cH'
  have cB' : Continuous (fun U : Link4D N → G ↦ (H (layerRefl U) - d) * (F U - c)) :=
    cHθ'.mul cF'
  have cC : Continuous (fun U : Link4D N → G ↦ (H (layerRefl U) - d) * (H U - d)) :=
    cHθ'.mul cH'
  have eFθ : ymExpect4D G s β N (fun U ↦ F (layerRefl U)) = c := by
    rw [ymExpect4D_layerRefl hconj hinv β F, hc]
  have eHθ : ymExpect4D G s β N (fun U ↦ H (layerRefl U)) = d := by
    rw [ymExpect4D_layerRefl hconj hinv β H, hd]
  have eX' : ymExpect4D G s β N (fun U ↦ H (layerRefl U) * F U) = X := by
    rw [layer_refl_form_symm hconj hinv β F H]
    exact hX.symm
  have eA : ymExpect4D G s β N (fun U ↦ (F (layerRefl U) - c) * (F U - c)) = WF - c ^ 2 :=
    expect_centred_refl hs hconj hinv β hF hc hWF
  have eC : ymExpect4D G s β N (fun U ↦ (H (layerRefl U) - d) * (H U - d)) = WH - d ^ 2 :=
    expect_centred_refl hs hconj hinv β hH hd hWH
  have eB : ymExpect4D G s β N (fun U ↦ (F (layerRefl U) - c) * (H U - d)) = X - c * d := by
    have h : (fun U : Link4D N → G ↦ (F (layerRefl U) - c) * (H U - d)) =
        fun U ↦ 1 * (F (layerRefl U) * H U) + (-d) * F (layerRefl U) +
          (-c) * H U + c * d * 1 := by
      funext U
      ring
    rw [h, OneStep4D.expect_lin4 hs β cFθH hFθ hH hone, E1, eFθ, ← hd, ← hX]
    ring
  have eB' : ymExpect4D G s β N (fun U ↦ (H (layerRefl U) - d) * (F U - c)) = X - c * d := by
    have h : (fun U : Link4D N → G ↦ (H (layerRefl U) - d) * (F U - c)) =
        fun U ↦ 1 * (H (layerRefl U) * F U) + (-c) * H (layerRefl U) +
          (-d) * F U + c * d * 1 := by
      funext U
      ring
    rw [h, OneStep4D.expect_lin4 hs β cHθF hHθ hF hone, E1, eX', eHθ, ← hc]
    ring
  have hq : ∀ t : ℝ, 0 ≤ (WH - d ^ 2) * (t * t) + 2 * (X - c * d) * t + (WF - c ^ 2) := by
    intro t
    have hΦ : Continuous (fun U : Link4D N → G ↦ (F U - c) + t * (H U - d)) :=
      cF'.add (continuous_const.mul cH')
    have hrp : 0 ≤ ymExpect4D G s β N (fun U ↦
        ((F (layerRefl U) - c) + t * (H (layerRefl U) - d)) *
          ((F U - c) + t * (H U - d))) :=
      layer_refl_pos hN hm hs hconj hb hfeat hβ hΦ (hFs.lin hHs c d t) (hFg.lin hHg c d t)
    have h : (fun U : Link4D N → G ↦
        ((F (layerRefl U) - c) + t * (H (layerRefl U) - d)) *
          ((F U - c) + t * (H U - d))) =
        fun U ↦ 1 * ((F (layerRefl U) - c) * (F U - c)) +
          t * ((F (layerRefl U) - c) * (H U - d)) +
          t * ((H (layerRefl U) - d) * (F U - c)) +
          t ^ 2 * ((H (layerRefl U) - d) * (H U - d)) := by
      funext U
      ring
    rw [h, OneStep4D.expect_lin4 hs β cA cB cB' cC, eA, eB, eB', eC] at hrp
    have e : (WH - d ^ 2) * (t * t) + 2 * (X - c * d) * t + (WF - c ^ 2) =
        1 * (WF - c ^ 2) + t * (X - c * d) + t * (X - c * d) + t ^ 2 * (WH - d ^ 2) := by
      ring
    rw [e]
    exact hrp
  have hdis := discrim_le_zero hq
  unfold discrim at hdis
  nlinarith [hdis]

/-! ## Part 7. The four links of a plaquette of space, and input 4 (LC7) -/

/-- The four links of a plaquette of space, in the order of its holonomy. -/
def slicePlaqLinks {M : Fin 3 → ℕ} (q : Plaquette3D M) : Fin 4 → Link3D M :=
  ![(q.1, q.2.1.1), (shiftSite3D q.1 q.2.1.1, q.2.1.2), (shiftSite3D q.1 q.2.1.2, q.2.1.1),
    (q.1, q.2.1.2)]

/-- The holonomy of a plaquette of space on its four links. -/
lemma plaquetteHolonomy3D_links {M : Fin 3 → ℕ} {H : Type*} [Group H] (V : Link3D M → H)
    (q : Plaquette3D M) :
    plaquetteHolonomy3D V q = V (slicePlaqLinks q 0) * V (slicePlaqLinks q 1) *
      (V (slicePlaqLinks q 2))⁻¹ * (V (slicePlaqLinks q 3))⁻¹ := rfl

/-- Four pairwise distinct values make an injective family. -/
lemma injective_vec4 {α : Type*} {e0 e1 e2 e3 : α} (h01 : e0 ≠ e1) (h02 : e0 ≠ e2)
    (h03 : e0 ≠ e3) (h12 : e1 ≠ e2) (h13 : e1 ≠ e3) (h23 : e2 ≠ e3) :
    Function.Injective ![e0, e1, e2, e3] := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h h01
    | exact absurd h h02
    | exact absurd h h03
    | exact absurd h h12
    | exact absurd h h13
    | exact absurd h h23
    | exact absurd h.symm h01
    | exact absurd h.symm h02
    | exact absurd h.symm h03
    | exact absurd h.symm h12
    | exact absurd h.symm h13
    | exact absurd h.symm h23

/-- On a side of length at least two a step moves the site. -/
lemma shiftSite3D_ne {M : Fin 3 → ℕ} (a : Fin 3) (h2 : 2 ≤ M a) (y : Site3D M) :
    shiftSite3D y a ≠ y := by
  intro h
  have h1 : y a + 1 = y a := by
    have h3 := congrFun h a
    unfold shiftSite3D at h3
    rwa [Function.update_self] at h3
  have h0 : (1 : ZMod (M a)) = 0 := by
    have h3 : y a + 1 = y a + 0 := by
      rw [add_zero]
      exact h1
    exact add_left_cancel h3
  have hv : ((1 : ℕ) : ZMod (M a)).val = 1 := ZMod.val_natCast_of_lt (by omega)
  rw [Nat.cast_one, h0, ZMod.val_zero] at hv
  exact absurd hv (by norm_num)

/-- On a box with every side at least two, the four links of a plaquette of space are
distinct. -/
lemma slicePlaqLinks_injective {M : Fin 3 → ℕ} (h2 : ∀ a, 2 ≤ M a) (q : Plaquette3D M) :
    Function.Injective (slicePlaqLinks q) := by
  have hab : q.2.1.1 ≠ q.2.1.2 := ne_of_lt q.2.2
  have hsa := shiftSite3D_ne q.2.1.1 (h2 _) q.1
  have hsb := shiftSite3D_ne q.2.1.2 (h2 _) q.1
  unfold slicePlaqLinks
  refine injective_vec4 ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun h ↦ hab (congrArg Prod.snd h)
  · exact fun h ↦ hsb (congrArg Prod.fst h).symm
  · exact fun h ↦ hab (congrArg Prod.snd h)
  · exact fun h ↦ hab (congrArg Prod.snd h).symm
  · exact fun h ↦ hsa (congrArg Prod.fst h)
  · exact fun h ↦ hab (congrArg Prod.snd h)

/-- Input 4 on the torus of time extent `2 (m + 1)`, for the expectations. -/
theorem layer_refl_plaq_sq_le_cons {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Ms : Fin 3 → ℕ} [∀ a, NeZero (Ms a)] {m : ℕ}
    (hm : 0 < m) (h2 : ∀ a, 2 ≤ Ms a) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hb : ∀ j, Continuous (b j)) (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u)
    {Bd : ℝ} (hsB : ∀ g : G, |s g| ≤ Bd) {β : ℝ} (hβ : 0 < β) {I : Type*} [Fintype I]
    {ι : I → Fin 4 → J} (hι : Function.Injective ι) (lam : I → ℝ)
    (hplaq : ∀ u : Fin 4 → G,
      s (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹) = ∑ a, lam a * ∏ i, b (ι a i) (u i))
    (q : Plaquette3D Ms) {F : (Link4D (cons4 (2 * (m + 1)) Ms) → G) → ℝ}
    (hF : Continuous F) (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    ymExpect4D G s β (cons4 (2 * (m + 1)) Ms)
        (fun U ↦ F U * s (plaquetteHolonomy3D (sliceAt (timeLo m 0) U) q)) ^ 2 ≤
      ((∑ a, lam a ^ 2) * shiftConst 4 β (4 * Bd) * Real.exp (β * (4 * Bd))) *
        ymExpect4D G s β (cons4 (2 * (m + 1)) Ms) (fun U ↦ F (layerRefl U) * F U) :=
  ymExpect4D_layer_shift hs hconj hb hfeat hsB hβ hm (slicePlaqLinks_injective h2 q) hι lam
    (continuous_halfFn hF) (botInv_halfFn hm hFs hFg) (botInv_halfFn_rev hm hFs hFg)
    (Mo := fun x ↦ s (plaquetteHolonomy3D (bS x 0) q))
    (fun g x ↦ by
      change s (plaquetteHolonomy3D (bS (gaugeBot hm g x) 0) q) =
        s (plaquetteHolonomy3D (bS x 0) q)
      rw [bS_gaugeBot_zero, plaquetteHolonomy3D_gauge3D, hconj])
    (fun x ↦ (congrArg s (plaquetteHolonomy3D_links (bS x 0) q)).trans
      (hplaq fun i ↦ bS x 0 (slicePlaqLinks q i)))
    (fun x x' ↦ by
      rw [halfFn_eq hFs x x', sliceAt_blockEquiv_lo])
    (fun x x' ↦ by
      rw [halfFn_eq hFs x x', halfFn_layerRefl hFs x x']
      exact mul_comm _ _)

/-- **Input 4, for the expectations.**  On a box `N = cons4 (2 (m + 1)) Ms` with `0 < m` and
every side of space at least two, for a plaquette `p` of space based at the time `0`. -/
theorem layer_refl_plaq_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [inst : ∀ μ, NeZero (N μ)]
    {Ms : Fin 3 → ℕ} {m : ℕ} (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m)
    (h2 : ∀ μ : Fin 4, μ ≠ 0 → 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hb : ∀ j, Continuous (b j)) (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u)
    {Bd : ℝ} (hsB : ∀ g : G, |s g| ≤ Bd) {β : ℝ} (hβ : 0 < β) {I : Type*} [Fintype I]
    {ι : I → Fin 4 → J} (hι : Function.Injective ι) (lam : I → ℝ)
    (hplaq : ∀ u : Fin 4 → G,
      s (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹) = ∑ a, lam a * ∏ i, b (ι a i) (u i))
    (p : Plaquette4D N) (hp0 : p.1 0 = 0) (hp1 : p.2.1.1 ≠ 0) {F : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    ymExpect4D G s β N (fun U ↦ F U * s (plaquetteHolonomy4D U p)) ^ 2 ≤
      ((∑ a, lam a ^ 2) * shiftConst 4 β (4 * Bd) * Real.exp (β * (4 * Bd))) *
        ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) := by
  subst hN
  have : ∀ a, NeZero (Ms a) := fun a ↦ inst (Fin.succ a)
  obtain ⟨w, rfl⟩ := (plaqSplitEquiv (2 * (m + 1)) Ms).surjective p
  rcases w with ⟨_, _, _⟩ | ⟨t, y, ab⟩
  · exact (hp1 rfl).elim
  · have ht : t = timeLo m 0 := hp0.trans (timeLo_zero m).symm
    subst ht
    have hhol : ∀ U : Link4D (cons4 (2 * (m + 1)) Ms) → G,
        plaquetteHolonomy4D U
            (plaqSplitEquiv (2 * (m + 1)) Ms (Sum.inr (timeLo m 0, (y, ab)))) =
          plaquetteHolonomy3D (sliceAt (timeLo m 0) U) (y, ab) :=
      fun U ↦ PlaquetteWordTrace4D.hol_inr G U (timeLo m 0) (y, ab)
    simp only [hhol]
    exact layer_refl_plaq_sq_le_cons hm (fun a ↦ h2 (Fin.succ a) (Fin.succ_ne_zero a)) hs
      hconj hb hfeat hsB hβ hι lam hplaq (y, ab) hF hFs hFg

/-- **(iii) of the slope page's 77.4, input 4 of Claim F.**  The square of the covariance of a
function that reads the half with a plaquette of space of the slice `0` is at most a constant
times its reflected variance.  The constant is free of the box. -/
theorem layer_refl_plaq_cov_sq_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]
    {Ms : Fin 3 → ℕ} {m : ℕ} (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m)
    (h2 : ∀ μ : Fin 4, μ ≠ 0 → 2 ≤ N μ) {s : G → ℝ} (hs : Continuous s)
    (hconj : ∀ a u : G, s (a * u * a⁻¹) = s u) {J : Type*} [Fintype J] {b : J → G → ℝ}
    (hb : ∀ j, Continuous (b j)) (hfeat : ∀ g u : G, s (g * u⁻¹) = ∑ j, b j g * b j u)
    {Bd : ℝ} (hsB : ∀ g : G, |s g| ≤ Bd) {β : ℝ} (hβ : 0 < β) {I : Type*} [Fintype I]
    {ι : I → Fin 4 → J} (hι : Function.Injective ι) (lam : I → ℝ)
    (hplaq : ∀ u : Fin 4 → G,
      s (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹) = ∑ a, lam a * ∏ i, b (ι a i) (u i))
    (p : Plaquette4D N) (hp0 : p.1 0 = 0) (hp1 : p.2.1.1 ≠ 0) {F : (Link4D N → G) → ℝ}
    (hF : Continuous F) (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    (ymExpect4D G s β N (fun U ↦ F U * s (plaquetteHolonomy4D U p)) -
        ymExpect4D G s β N F * ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p))) ^ 2 ≤
      ((∑ a, lam a ^ 2) * shiftConst 4 β (4 * Bd) * Real.exp (β * (4 * Bd))) *
        (ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) - ymExpect4D G s β N F ^ 2) := by
  have hinv : ∀ u : G, s u⁻¹ = s u := feat_inv hfeat
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ymExpect4D G s β N F := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ymExpect4D G s β N (fun U ↦ F (layerRefl U) * F U) :=
    ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ,
      X = ymExpect4D G s β N (fun U ↦ F U * s (plaquetteHolonomy4D U p)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ymExpect4D G s β N (fun U ↦ s (plaquetteHolonomy4D U p)) :=
    ⟨_, rfl⟩
  rw [← hX, ← hc, ← hr, ← hW]
  have hone : Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) := continuous_const
  have hP : Continuous (fun U : Link4D N → G ↦ s (plaquetteHolonomy4D U p)) :=
    hs.comp (continuous_plaquetteHolonomy4D G p)
  have cFP : Continuous (fun U : Link4D N → G ↦ F U * s (plaquetteHolonomy4D U p)) :=
    hF.mul hP
  have eH : ymExpect4D G s β N (fun U ↦ (F U - c) * s (plaquetteHolonomy4D U p)) =
      X - c * r := by
    have h : (fun U : Link4D N → G ↦ (F U - c) * s (plaquetteHolonomy4D U p)) =
        fun U ↦ 1 * (F U * s (plaquetteHolonomy4D U p)) +
          (-c) * s (plaquetteHolonomy4D U p) + 0 * F U + 0 * 1 := by
      funext U
      ring
    rw [h, OneStep4D.expect_lin4 hs β cFP hP hF hone, ← hX, ← hr]
    ring
  have key : ymExpect4D G s β N (fun U ↦ (F U - c) * s (plaquetteHolonomy4D U p)) ^ 2 ≤
      ((∑ a, lam a ^ 2) * shiftConst 4 β (4 * Bd) * Real.exp (β * (4 * Bd))) *
        ymExpect4D G s β N (fun U ↦ (F (layerRefl U) - c) * (F U - c)) :=
    layer_refl_plaq_sq_le hN hm h2 hs hconj hb hfeat hsB hβ hι lam hplaq p hp0 hp1
      (hF.sub continuous_const) (hFs.sub_const c) (hFg.sub_const c)
  rw [eH, expect_centred_refl hs hconj hinv β hF hc hW] at key
  exact key

/-! ## Part 8. The features of a character (LC8, the first half of LF6) -/

/-- The features of the character of a unitary representation: the real parts (`false`) and the
imaginary parts (`true`) of its entries. -/
def charFeat {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ} (R : ContUnitaryRep G d)
    (k : (Fin d × Fin d) × Bool) (g : G) : ℝ :=
  bif k.2 then (R.ρ g k.1.1 k.1.2).im else (R.ρ g k.1.1 k.1.2).re

lemma charFeat_true {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (i j : Fin d) (g : G) :
    charFeat R ((i, j), true) g = (R.ρ g i j).im := rfl

lemma charFeat_false {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (i j : Fin d) (g : G) :
    charFeat R ((i, j), false) g = (R.ρ g i j).re := rfl

/-- The features of a character are continuous. -/
lemma continuous_charFeat {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (k : (Fin d × Fin d) × Bool) : Continuous (charFeat R k) := by
  rcases k with ⟨⟨i, j⟩, t⟩
  cases t
  · change Continuous (fun g : G ↦ (R.ρ g i j).re)
    exact Complex.continuous_re.comp (R.ρ_cont i j)
  · change Continuous (fun g : G ↦ (R.ρ g i j).im)
    exact Complex.continuous_im.comp (R.ρ_cont i j)

/-- **The two-point identity of a character.**  The real part of the character at `g u⁻¹` is the
sum over the features of the products of the feature at `g` and at `u`. -/
theorem charPlaq_feat {G : Type*} [Group G] [TopologicalSpace G] {d : ℕ}
    (R : ContUnitaryRep G d) (g u : G) :
    charPlaq G R (g * u⁻¹) = ∑ k, charFeat R k g * charFeat R k u := by
  have hL : charPlaq G R (g * u⁻¹) = ∑ i, ∑ j, (R.ρ g i j * star (R.ρ u i j)).re := by
    unfold charPlaq ContUnitaryRep.char Matrix.trace
    rw [R.ρ_mul, R.ρ_inv]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [hL]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, charFeat_true, charFeat_false]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **(i) for a character.** -/
theorem layer_refl_var_nonneg_char {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ}
    {m : ℕ} (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hFs : ReadsHalf m F) (hFg : EndInv m F) :
    0 ≤ ymExpect4D G (charPlaq G R) β N (fun U ↦ F (layerRefl U) * F U) -
      ymExpect4D G (charPlaq G R) β N F ^ 2 :=
  layer_refl_var_nonneg hN hm (continuous_charPlaq G R) (charPlaq_conj G R)
    (continuous_charFeat R) (charPlaq_feat R) hβ hF hFs hFg

/-- **(ii) for a character.** -/
theorem layer_refl_cov_sq_le_char {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)] {Ms : Fin 3 → ℕ}
    {m : ℕ} (hN : N = cons4 (2 * (m + 1)) Ms) (hm : 0 < m) {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) {F H : (Link4D N → G) → ℝ} (hF : Continuous F) (hH : Continuous H)
    (hFs : ReadsHalf m F) (hFg : EndInv m F) (hHs : ReadsHalf m H) (hHg : EndInv m H) :
    (ymExpect4D G (charPlaq G R) β N (fun U ↦ F (layerRefl U) * H U) -
        ymExpect4D G (charPlaq G R) β N F * ymExpect4D G (charPlaq G R) β N H) ^ 2 ≤
      (ymExpect4D G (charPlaq G R) β N (fun U ↦ F (layerRefl U) * F U) -
          ymExpect4D G (charPlaq G R) β N F ^ 2) *
        (ymExpect4D G (charPlaq G R) β N (fun U ↦ H (layerRefl U) * H U) -
          ymExpect4D G (charPlaq G R) β N H ^ 2) :=
  layer_refl_cov_sq_le hN hm (continuous_charPlaq G R) (charPlaq_conj G R)
    (continuous_charFeat R) (charPlaq_feat R) hβ hF hH hFs hFg hHs hHg

end

end Aperanton.LayerReflectionConfig4D

#print axioms Aperanton.LayerReflectionConfig4D.layerRefl_layerRefl
#print axioms Aperanton.LayerReflectionConfig4D.ymExpect4D_layerRefl
#print axioms Aperanton.LayerReflectionConfig4D.layer_refl_form_swap
#print axioms Aperanton.LayerReflectionConfig4D.eq_off_negHalf
#print axioms Aperanton.LayerReflectionConfig4D.halfFn_layerRefl
#print axioms Aperanton.LayerReflectionConfig4D.botInv_halfFn
#print axioms Aperanton.LayerReflectionConfig4D.botInv_halfFn_rev
#print axioms Aperanton.LayerReflectionConfig4D.layer_refl_pos
#print axioms Aperanton.LayerReflectionConfig4D.layer_refl_var_nonneg
#print axioms Aperanton.LayerReflectionConfig4D.layer_refl_cov_sq_le
#print axioms Aperanton.LayerReflectionConfig4D.layer_refl_plaq_sq_le
#print axioms Aperanton.LayerReflectionConfig4D.layer_refl_plaq_cov_sq_le
#print axioms Aperanton.LayerReflectionConfig4D.charPlaq_feat
#print axioms Aperanton.LayerReflectionConfig4D.layer_refl_var_nonneg_char
#print axioms Aperanton.LayerReflectionConfig4D.layer_refl_cov_sq_le_char
