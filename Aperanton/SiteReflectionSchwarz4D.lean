/-
  Aperanton/SiteReflectionSchwarz4D.lean -- THE CAUCHY–SCHWARZ INEQUALITY OF THE SITE REFLECTION FOR
  TWO CONTINUOUS FUNCTIONS THAT DO NOT READ THE NEGATIVE HALF, IN ITS COVARIANCE FORM; AND THE CUBE
  FIELD AT A CELL OF TIME `0 ≤ k < n` DOES NOT READ THE NEGATIVE HALF.

  The page: DOCS/III-THE-YANG-MILLS-RECORD-OF-2026-11-18-WHAT-THE-KERNEL-HOLDS-AND-WHAT-IS-LEFT-TO-PROVE.md,
  section 14.2 (staked before this module, commit 1668e50559), rows RS1 to RS6.

  Part 1.  RS1 `site_refl_form_symm`: the reflected form is symmetric, for every two functions.
           RS2 `site_refl_var_nonneg`: the reflected variance of a continuous function that does
             not read the negative half is not negative.
           RS3 `site_refl_cov_sq_le`: for two such functions,
             `(⟨(F∘θ) H⟩ - ⟨F⟩⟨H⟩)² ≤ (⟨(F∘θ) F⟩ - ⟨F⟩²) (⟨(H∘θ) H⟩ - ⟨H⟩²)`.
  Part 2.  RS4 `not_isNegHalfLink_of_time`: a link whose base site has the time `m`,
             `0 ≤ m ≤ n`, with a time side only if `m < n`, is not in the negative half.
           RS5 `plaqCubeCellField_posHalf`: the cube field at a cell of time `k`, `0 ≤ k < n`,
             does not read the negative half.
  Part 3.  RS6 `cubeComb_cov_sq_le`: RS3 for two finite combinations of cube fields at cells of
             times in `[0, n)`.

  It is `OneStepReflection4D.rp_pos_of_cov_ne_zero` with its second function freed: that theorem
  proves the same quadratic for a function of the slice that is its own reflection.  This module
  imports it for `expect_lin4` and writes no linearity of its own.  The kernel's lemma of the kind
  of RS5 asks a symmetric radius (`ClaySpecCellReflection4D.not_isNegHalfLink_of_near`); the cube
  field reads no link below its own cell, and RS5 says so.

  Every statement holds at every coupling, on every lattice of even time side, for every compact
  group.  No cold box, no gap and no limit is a hypothesis of any of them.

  What is NOT in this module.  The reading of the three covariances of RS6 as the lags one, two
  and three of one layer field (the consumer's).  Any input of the claim of the slope page's
  section 69; the floor of the lattice variance.  The four-dimensional continuum gap is not
  proved.
  No proof holes, no added postulates, no kernel-bypass evaluators.
-/
import Aperanton.OneStepReflection4D
import Aperanton.ContinuumO4Restoration4D

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.style.show false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open Filter Topology MeasureTheory

namespace Aperanton.SiteReflectionSchwarz4D

open Aperanton Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumRungBridge4D Aperanton.WilsonTimeSymmetries4D
open Aperanton.ContinuumO4Restoration4D

noncomputable section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-! ## Part 1. The Cauchy–Schwarz inequality of the site reflection -/

/-- **RS1. THE REFLECTED FORM IS SYMMETRIC**, for every two functions of the configuration. -/
theorem site_refl_form_symm {s : G → ℝ} (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) (F H : (Link4D N → G) → ℝ) :
    ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * F U) =
      ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * H U) := by
  have h := ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N
    (fun V : Link4D N → G ↦ H (reflLinkConfig0 V) * F V)
  rw [← h]
  congr 1
  funext U
  show H (reflLinkConfig0 (reflLinkConfig0 U)) * F (reflLinkConfig0 U) =
    F (reflLinkConfig0 U) * H U
  rw [reflLinkConfig0_involutive, mul_comm]

/-- **RS2. THE REFLECTED VARIANCE IS NOT NEGATIVE**, for a continuous function that does not read
the negative half. -/
theorem site_refl_var_nonneg {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {F : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hF_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      F U = F V) :
    0 ≤ ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) -
      ymExpect4D G s β N F ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ymExpect4D G s β N F := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) :=
    ⟨_, rfl⟩
  rw [← hW, ← hc]
  have hone : Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) := continuous_const
  have E1 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ (1 : ℝ)) = 1 :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1
  have hFθ : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U)) :=
    hF.comp (continuous_reflLinkConfig0 G)
  have cFθF : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U) * F U) := hFθ.mul hF
  have cF' : Continuous (fun U : Link4D N → G ↦ F U - c) := hF.sub continuous_const
  have eFθ : ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U)) = c := by
    rw [ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N F, hc]
  have ec : ymExpect4D G s β N (fun U ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) =
      W - c ^ 2 := by
    have h : (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) =
        fun U ↦ 1 * (F (reflLinkConfig0 U) * F U) + (-c) * F (reflLinkConfig0 U) +
          (-c) * F U + c * c * 1 := by
      funext U
      ring
    rw [h, Aperanton.OneStep4D.expect_lin4 hs β cFθF hFθ hF hone, E1, eFθ, ← hc, ← hW]
    ring
  have hrp : 0 ≤ ymExpect4D G s β N (fun U ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) :=
    ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β cF'
      (fun U V h ↦ by rw [hF_supp U V h])
  rw [ec] at hrp
  exact hrp

/-- **RS3. THE CAUCHY–SCHWARZ INEQUALITY OF THE SITE REFLECTION, IN ITS COVARIANCE FORM.**  For two
continuous functions that do not read the negative half, the square of the covariance of the
mirror of the first with the second is at most the product of their two reflected variances. -/
theorem site_refl_cov_sq_le {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {F H : (Link4D N → G) → ℝ} (hF : Continuous F)
    (hH : Continuous H)
    (hF_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      F U = F V)
    (hH_supp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
      H U = H V) :
    (ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * H U) -
        ymExpect4D G s β N F * ymExpect4D G s β N H) ^ 2 ≤
      (ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) - ymExpect4D G s β N F ^ 2) *
        (ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * H U) -
          ymExpect4D G s β N H ^ 2) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ymExpect4D G s β N F := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ymExpect4D G s β N H := ⟨_, rfl⟩
  obtain ⟨WF, hWF⟩ : ∃ W : ℝ, W = ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * F U) :=
    ⟨_, rfl⟩
  obtain ⟨WH, hWH⟩ : ∃ W : ℝ, W = ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * H U) :=
    ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U) * H U) :=
    ⟨_, rfl⟩
  rw [← hX, ← hc, ← hd, ← hWF, ← hWH]
  have hone : Continuous (fun _ : Link4D N → G ↦ (1 : ℝ)) := continuous_const
  have E1 : ymExpect4D G s β N (fun _ : Link4D N → G ↦ (1 : ℝ)) = 1 :=
    Aperanton.WilsonTimeSymmetries4D.ymExpect4D_const G hs β N 1
  have hFθ : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U)) :=
    hF.comp (continuous_reflLinkConfig0 G)
  have hHθ : Continuous (fun U : Link4D N → G ↦ H (reflLinkConfig0 U)) :=
    hH.comp (continuous_reflLinkConfig0 G)
  have cFθF : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U) * F U) := hFθ.mul hF
  have cHθH : Continuous (fun U : Link4D N → G ↦ H (reflLinkConfig0 U) * H U) := hHθ.mul hH
  have cFθH : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U) * H U) := hFθ.mul hH
  have cHθF : Continuous (fun U : Link4D N → G ↦ H (reflLinkConfig0 U) * F U) := hHθ.mul hF
  have cF' : Continuous (fun U : Link4D N → G ↦ F U - c) := hF.sub continuous_const
  have cH' : Continuous (fun U : Link4D N → G ↦ H U - d) := hH.sub continuous_const
  have cFθ' : Continuous (fun U : Link4D N → G ↦ F (reflLinkConfig0 U) - c) :=
    hFθ.sub continuous_const
  have cHθ' : Continuous (fun U : Link4D N → G ↦ H (reflLinkConfig0 U) - d) :=
    hHθ.sub continuous_const
  have cA : Continuous (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) :=
    cFθ'.mul cF'
  have cB : Continuous (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) - c) * (H U - d)) :=
    cFθ'.mul cH'
  have cB' : Continuous (fun U : Link4D N → G ↦ (H (reflLinkConfig0 U) - d) * (F U - c)) :=
    cHθ'.mul cF'
  have cC : Continuous (fun U : Link4D N → G ↦ (H (reflLinkConfig0 U) - d) * (H U - d)) :=
    cHθ'.mul cH'
  have eFθ : ymExpect4D G s β N (fun U ↦ F (reflLinkConfig0 U)) = c := by
    rw [ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N F, hc]
  have eHθ : ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U)) = d := by
    rw [ymExpect4D_reflLinkConfig0 G hs_conj hs_inv β N H, hd]
  have eX' : ymExpect4D G s β N (fun U ↦ H (reflLinkConfig0 U) * F U) = X := by
    rw [site_refl_form_symm hs_conj hs_inv β F H]
    exact hX.symm
  have eA : ymExpect4D G s β N (fun U ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) =
      WF - c ^ 2 := by
    have h : (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) - c) * (F U - c)) =
        fun U ↦ 1 * (F (reflLinkConfig0 U) * F U) + (-c) * F (reflLinkConfig0 U) +
          (-c) * F U + c * c * 1 := by
      funext U
      ring
    rw [h, Aperanton.OneStep4D.expect_lin4 hs β cFθF hFθ hF hone, E1, eFθ, ← hc, ← hWF]
    ring
  have eC : ymExpect4D G s β N (fun U ↦ (H (reflLinkConfig0 U) - d) * (H U - d)) =
      WH - d ^ 2 := by
    have h : (fun U : Link4D N → G ↦ (H (reflLinkConfig0 U) - d) * (H U - d)) =
        fun U ↦ 1 * (H (reflLinkConfig0 U) * H U) + (-d) * H (reflLinkConfig0 U) +
          (-d) * H U + d * d * 1 := by
      funext U
      ring
    rw [h, Aperanton.OneStep4D.expect_lin4 hs β cHθH hHθ hH hone, E1, eHθ, ← hd, ← hWH]
    ring
  have eB : ymExpect4D G s β N (fun U ↦ (F (reflLinkConfig0 U) - c) * (H U - d)) =
      X - c * d := by
    have h : (fun U : Link4D N → G ↦ (F (reflLinkConfig0 U) - c) * (H U - d)) =
        fun U ↦ 1 * (F (reflLinkConfig0 U) * H U) + (-d) * F (reflLinkConfig0 U) +
          (-c) * H U + c * d * 1 := by
      funext U
      ring
    rw [h, Aperanton.OneStep4D.expect_lin4 hs β cFθH hFθ hH hone, E1, eFθ, ← hd, ← hX]
    ring
  have eB' : ymExpect4D G s β N (fun U ↦ (H (reflLinkConfig0 U) - d) * (F U - c)) =
      X - c * d := by
    have h : (fun U : Link4D N → G ↦ (H (reflLinkConfig0 U) - d) * (F U - c)) =
        fun U ↦ 1 * (H (reflLinkConfig0 U) * F U) + (-c) * H (reflLinkConfig0 U) +
          (-d) * F U + c * d * 1 := by
      funext U
      ring
    rw [h, Aperanton.OneStep4D.expect_lin4 hs β cHθF hHθ hF hone, E1, eX', eHθ, ← hc]
    ring
  have hq : ∀ t : ℝ, 0 ≤ (WH - d ^ 2) * (t * t) + 2 * (X - c * d) * t + (WF - c ^ 2) := by
    intro t
    have hΦ : Continuous (fun U : Link4D N → G ↦ (F U - c) + t * (H U - d)) :=
      cF'.add (continuous_const.mul cH')
    have hsupp : ∀ U V : Link4D N → G, (∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) →
        (F U - c) + t * (H U - d) = (F V - c) + t * (H V - d) := fun U V h ↦ by
      rw [hF_supp U V h, hH_supp U V h]
    have hrp : 0 ≤ ymExpect4D G s β N (fun U ↦
        ((F (reflLinkConfig0 U) - c) + t * (H (reflLinkConfig0 U) - d)) *
          ((F U - c) + t * (H U - d))) :=
      ymExpect4D_site_reflection_positive G hN0 hn hs hs_conj hs_inv β hΦ hsupp
    have h : (fun U : Link4D N → G ↦
        ((F (reflLinkConfig0 U) - c) + t * (H (reflLinkConfig0 U) - d)) *
          ((F U - c) + t * (H U - d))) =
        fun U ↦ 1 * ((F (reflLinkConfig0 U) - c) * (F U - c)) +
          t * ((F (reflLinkConfig0 U) - c) * (H U - d)) +
          t * ((H (reflLinkConfig0 U) - d) * (F U - c)) +
          t ^ 2 * ((H (reflLinkConfig0 U) - d) * (H U - d)) := by
      funext U
      ring
    rw [h, Aperanton.OneStep4D.expect_lin4 hs β cA cB cB' cC, eA, eB, eB', eC] at hrp
    have e : (WH - d ^ 2) * (t * t) + 2 * (X - c * d) * t + (WF - c ^ 2) =
        1 * (WF - c ^ 2) + t * (X - c * d) + t * (X - c * d) + t ^ 2 * (WH - d ^ 2) := by
      ring
    rw [e]
    exact hrp
  have hdis := discrim_le_zero hq
  unfold discrim at hdis
  nlinarith [hdis]

/-! ## Part 2. The cube field of a cell of time `0 ≤ k < n` does not read the negative half -/

/-- **RS4.** A link whose base site has the time `m`, `0 ≤ m ≤ n`, and which has a time side only
if `m < n`, is not in the negative half of the torus of the time side `2 n`. -/
lemma not_isNegHalfLink_of_time {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {e : Link4D N} {m : ℤ}
    (hm0 : 0 ≤ m) (hmn : m ≤ n) (hm : e.1 0 = ((m : ℤ) : ZMod (N 0)))
    (htl : e.2 = 0 → m < n) : ¬ isNegHalfLink n e := by
  have hn' : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hval : ((e.1 0).val : ℤ) = m := by
    rw [hm, ZMod.val_intCast]
    apply Int.emod_eq_of_lt
    · exact hm0
    · rw [hN0]
      push_cast
      linarith
  unfold isNegHalfLink
  split_ifs with h0
  · intro hcon
    have h : (n : ℤ) ≤ ((e.1 0).val : ℤ) := by exact_mod_cast hcon
    have h' : m < n := htl h0
    linarith
  · intro hcon
    have h : (n : ℤ) < ((e.1 0).val : ℤ) := by exact_mod_cast hcon
    linarith

/-- The time of a corner of the cube over a site of time `k`. -/
private lemma cubeShiftSite_time {x : Site4D N} {k : ℤ} (hx : x 0 = ((k : ℤ) : ZMod (N 0)))
    (ε : Fin 4 → Bool) :
    cubeShiftSite x ε 0 = ((k + (if ε 0 then 1 else 0) : ℤ) : ZMod (N 0)) := by
  rw [cubeShiftSite_apply, hx]
  by_cases h : ε 0 = true
  · simp [h]
  · simp [h]

/-- **RS5. THE CUBE FIELD AT A CELL OF TIME `0 ≤ k < n` DOES NOT READ THE NEGATIVE HALF.**  The
cube over the site `x` reads the links of space of the slices `k` and `k + 1` and the links with a
time side based at the slice `k`, and no other. -/
theorem plaqCubeCellField_posHalf (s : G → ℝ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {x : Site4D N} {k : ℤ} (hk0 : 0 ≤ k) (hkn : k < n) (hx : x 0 = ((k : ℤ) : ZMod (N 0)))
    (U V : Link4D N → G) (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    plaqCubeCellField s x U = plaqCubeCellField s x V := by
  have hkn' : k + 1 ≤ (n : ℤ) := by omega
  unfold plaqCubeCellField
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  congr 1
  rcases f with ⟨⟨ε, ⟨⟨a, b⟩, hab⟩⟩, ha, hb⟩
  have ha' : ε a = false := ha
  have hab' : a < b := hab
  have hb0 : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) hab')
  have hy := cubeShiftSite_time hx ε
  have hj0 : (0 : ℤ) ≤ (if ε 0 then 1 else 0) := by split_ifs <;> norm_num
  have hj1 : (if ε 0 then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
  simp only [plaquetteHolonomy4D]
  by_cases ha0 : a = 0
  · subst ha0
    have hy0 : cubeShiftSite x ε 0 = ((k : ℤ) : ZMod (N 0)) := by
      rw [cubeShiftSite_apply, hx]
      simp [ha']
    have ht2 : shiftSite4D (cubeShiftSite x ε) 0 0 = ((k + 1 : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D
      rw [Function.update_self, hy0, Int.cast_add, Int.cast_one]
    have ht3 : shiftSite4D (cubeShiftSite x ε) b 0 = ((k : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D
      rw [Function.update_of_ne (Ne.symm hb0), hy0]
    have h1 : ¬ isNegHalfLink n ((cubeShiftSite x ε, (0 : Fin 4)) : Link4D N) :=
      not_isNegHalfLink_of_time hN0 hn (m := k) hk0 hkn.le hy0 (fun _ ↦ hkn)
    have h2 : ¬ isNegHalfLink n ((shiftSite4D (cubeShiftSite x ε) 0, b) : Link4D N) :=
      not_isNegHalfLink_of_time hN0 hn (m := k + 1) (by linarith) hkn' ht2
        (fun h ↦ absurd h hb0)
    have h3 : ¬ isNegHalfLink n ((shiftSite4D (cubeShiftSite x ε) b, (0 : Fin 4)) : Link4D N) :=
      not_isNegHalfLink_of_time hN0 hn (m := k) hk0 hkn.le ht3 (fun _ ↦ hkn)
    have h4 : ¬ isNegHalfLink n ((cubeShiftSite x ε, b) : Link4D N) :=
      not_isNegHalfLink_of_time hN0 hn (m := k) hk0 hkn.le hy0 (fun h ↦ absurd h hb0)
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
  · have ht2 : shiftSite4D (cubeShiftSite x ε) a 0 =
        ((k + (if ε 0 then 1 else 0) : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D
      rw [Function.update_of_ne (Ne.symm ha0), hy]
    have ht3 : shiftSite4D (cubeShiftSite x ε) b 0 =
        ((k + (if ε 0 then 1 else 0) : ℤ) : ZMod (N 0)) := by
      unfold shiftSite4D
      rw [Function.update_of_ne (Ne.symm hb0), hy]
    have h1 : ¬ isNegHalfLink n ((cubeShiftSite x ε, a) : Link4D N) :=
      not_isNegHalfLink_of_time hN0 hn (m := k + (if ε 0 then 1 else 0)) (by linarith)
        (by linarith) hy (fun h ↦ absurd h ha0)
    have h2 : ¬ isNegHalfLink n ((shiftSite4D (cubeShiftSite x ε) a, b) : Link4D N) :=
      not_isNegHalfLink_of_time hN0 hn (m := k + (if ε 0 then 1 else 0)) (by linarith)
        (by linarith) ht2 (fun h ↦ absurd h hb0)
    have h3 : ¬ isNegHalfLink n ((shiftSite4D (cubeShiftSite x ε) b, a) : Link4D N) :=
      not_isNegHalfLink_of_time hN0 hn (m := k + (if ε 0 then 1 else 0)) (by linarith)
        (by linarith) ht3 (fun h ↦ absurd h ha0)
    have h4 : ¬ isNegHalfLink n ((cubeShiftSite x ε, b) : Link4D N) :=
      not_isNegHalfLink_of_time hN0 hn (m := k + (if ε 0 then 1 else 0)) (by linarith)
        (by linarith) hy (fun h ↦ absurd h hb0)
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

/-! ## Part 3. Finite combinations of cube fields -/

/-- A finite combination of cube fields. -/
def cubeComb (s : G → ℝ) {ι : Type} [Fintype ι] (c : ι → ℝ) (y : ι → Site4D N)
    (U : Link4D N → G) : ℝ :=
  ∑ i, c i * plaqCubeCellField s (y i) U

lemma continuous_cubeComb {s : G → ℝ} (hs : Continuous s) {ι : Type} [Fintype ι] (c : ι → ℝ)
    (y : ι → Site4D N) : Continuous (fun U : Link4D N → G ↦ cubeComb s c y U) := by
  show Continuous (fun U : Link4D N → G ↦ ∑ i, c i * plaqCubeCellField s (y i) U)
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (continuous_plaqCubeCellField hs (y i))

/-- A combination of cube fields at cells of times in `[0, n)` does not read the negative half. -/
theorem cubeComb_posHalf (s : G → ℝ) {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n)
    {ι : Type} [Fintype ι] (c : ι → ℝ) (y : ι → Site4D N)
    (hy : ∀ i, ∃ k : ℤ, 0 ≤ k ∧ k < n ∧ y i 0 = ((k : ℤ) : ZMod (N 0)))
    (U V : Link4D N → G) (hUV : ∀ e : Link4D N, ¬ isNegHalfLink n e → U e = V e) :
    cubeComb s c y U = cubeComb s c y V := by
  show ∑ i, c i * plaqCubeCellField s (y i) U = ∑ i, c i * plaqCubeCellField s (y i) V
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨k, hk0, hkn, hk⟩ := hy i
  rw [plaqCubeCellField_posHalf s hN0 hn hk0 hkn hk U V hUV]

/-- **RS6. THE CAUCHY–SCHWARZ INEQUALITY OF THE SITE REFLECTION FOR TWO COMBINATIONS OF CUBE
FIELDS** at cells of times in `[0, n)`.  With the first combination at the cells of time `1` and
the second at the cells of time `0`, the left side is the covariance of two layers with one empty
layer between them, and the right side the product of the covariances at three and at one. -/
theorem cubeComb_cov_sq_le {n : ℕ} (hN0 : N 0 = 2 * n) (hn : 0 < n) {s : G → ℝ}
    (hs : Continuous s) (hs_conj : ∀ g u : G, s (g * u * g⁻¹) = s u)
    (hs_inv : ∀ u : G, s u⁻¹ = s u) (β : ℝ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → ℝ) (y : ι → Site4D N) (c' : κ → ℝ) (y' : κ → Site4D N)
    (hy : ∀ i, ∃ k : ℤ, 0 ≤ k ∧ k < n ∧ y i 0 = ((k : ℤ) : ZMod (N 0)))
    (hy' : ∀ i, ∃ k : ℤ, 0 ≤ k ∧ k < n ∧ y' i 0 = ((k : ℤ) : ZMod (N 0))) :
    (ymExpect4D G s β N (fun U ↦ cubeComb s c y (reflLinkConfig0 U) * cubeComb s c' y' U) -
        ymExpect4D G s β N (fun U ↦ cubeComb s c y U) *
          ymExpect4D G s β N (fun U ↦ cubeComb s c' y' U)) ^ 2 ≤
      (ymExpect4D G s β N (fun U ↦ cubeComb s c y (reflLinkConfig0 U) * cubeComb s c y U) -
          ymExpect4D G s β N (fun U ↦ cubeComb s c y U) ^ 2) *
        (ymExpect4D G s β N (fun U ↦ cubeComb s c' y' (reflLinkConfig0 U) * cubeComb s c' y' U) -
          ymExpect4D G s β N (fun U ↦ cubeComb s c' y' U) ^ 2) :=
  site_refl_cov_sq_le (F := fun U ↦ cubeComb s c y U) (H := fun U ↦ cubeComb s c' y' U)
    hN0 hn hs hs_conj hs_inv β (continuous_cubeComb hs c y) (continuous_cubeComb hs c' y')
    (cubeComb_posHalf s hN0 hn c y hy) (cubeComb_posHalf s hN0 hn c' y' hy')

end

end Aperanton.SiteReflectionSchwarz4D

#print axioms Aperanton.SiteReflectionSchwarz4D.site_refl_form_symm
#print axioms Aperanton.SiteReflectionSchwarz4D.site_refl_var_nonneg
#print axioms Aperanton.SiteReflectionSchwarz4D.site_refl_cov_sq_le
#print axioms Aperanton.SiteReflectionSchwarz4D.not_isNegHalfLink_of_time
#print axioms Aperanton.SiteReflectionSchwarz4D.plaqCubeCellField_posHalf
#print axioms Aperanton.SiteReflectionSchwarz4D.cubeComb_posHalf
#print axioms Aperanton.SiteReflectionSchwarz4D.cubeComb_cov_sq_le
