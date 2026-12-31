/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D

/-!
# The two layers of a retained Wilson collar

The law is the unrestricted periodic SU(2) Wilson probability. Both normalized
redraws retain the exterior of the same ball. The first layer of a retained
even record is exposed last. At that reveal the charge of the next even
record has zero increment. The odd posterior at the present record still
has an increment, with a prescribed sign in the square.

The companion paper is Signed Wilson posterior errors on a two-layer collar.
This file concerns the finite-volume conditional projections and the signed
tests. No level-independent mixing or exterior estimate is assumed.
-/

namespace Aperanton.SignedPosteriorErrorsOnATwoLayerWilsonCollar4D

open MeasureTheory
open Aperanton Aperanton.Peristrophe Aperanton.LatticeGaugeModel4D
open Aperanton.ContinuumO4Restoration4D Aperanton.RescaledOffDiagShellBound4D
open Aperanton.UVCompositeOperatorLocalization4D Aperanton.RegionConditionalExpectation4D
open Aperanton.FirstRetainedContributionToTheWilsonShellGains4D
  (shell shell_continuous shell_eq cont)
open Aperanton.AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D
open Aperanton.PropagationOfLocalReflectionsInWilsonAnnuli4D
open Aperanton.CompressedWilsonHeatOnTheMovingCollar4D (exterior_shell_pair)
open Aperanton.TheQuadraticForceTestForDissipationInAWilsonShell4D (full)
open Aperanton.SU2StapledNormalizer4D (chi)

set_option autoImplicit false
noncomputable section

abbrev Obs (M : ℕ) := ContinuousMap (Link4D (cube4 M) → SU2Group) ℝ

variable {M : ℕ} [NeZero M] {s r a b R : ℕ}
local notation "Ω" => (Link4D (cube4 M) → SU2Group)
local notation "Link" => Link4D (cube4 M)

section Form
variable (β : ℝ)

def dot (f g : Obs M) : ℝ := pair β f g

def energy (f : Obs M) : ℝ := dot β f f

theorem symmetry (f g : Obs M) : dot β f g = dot β g f := pair_comm β f g

theorem left_add (f g k : Obs M) :
    dot β (f + g) k = dot β f k + dot β g k :=
  pair_add β f.continuous g.continuous k.continuous

theorem right_add (f g k : Obs M) :
    dot β f (g + k) = dot β f g + dot β f k := by
  rw [symmetry, left_add, symmetry β g, symmetry β k]

theorem left_sub (f g k : Obs M) :
    dot β (f - g) k = dot β f k - dot β g k :=
  pair_sub β f.continuous g.continuous k.continuous

theorem right_sub (f g k : Obs M) :
    dot β f (g - k) = dot β f g - dot β f k := by
  rw [symmetry, left_sub, symmetry β g, symmetry β k]

theorem left_scale (z : ℝ) (f g : Obs M) :
    dot β (z • f) g = z * dot β f g := pair_scale β z f g

theorem right_scale (z : ℝ) (f g : Obs M) :
    dot β f (z • g) = z * dot β f g := by
  rw [symmetry, left_scale, symmetry β g]

theorem left_zero (f : Obs M) : dot β 0 f = 0 := by
  simpa using left_scale β 0 f f

theorem right_zero (f : Obs M) : dot β f 0 = 0 := by
  rw [symmetry, left_zero]

theorem energy_nonneg (f : Obs M) : 0 ≤ energy β f := norm_nn β f

theorem energy_scale (z : ℝ) (f : Obs M) :
    energy β (z • f) = z ^ 2 * energy β f := norm_scale β z f

theorem energy_sub (f g : Obs M) :
    energy β (f - g) = energy β f + energy β g - 2 * dot β f g :=
  norm_sub β f.continuous g.continuous

theorem energy_add (f g : Obs M) :
    energy β (f + g) = energy β f + energy β g + 2 * dot β f g :=
  norm_add β f.continuous g.continuous

theorem energy_zero : energy β (0 : Obs M) = 0 := left_zero β 0

/-- The genuine finite Wilson density is positive on the full support of
product Haar, so continuous conditional identities hold at every record. -/
theorem eq_zero_of_energy {f : Obs M} (hf : energy β f = 0) : f = 0 := by
  ext U
  change f U = 0
  by_contra hn
  have hμ : (linkHaar4D SU2Group (cube4 M)).IsOpenPosMeasure := by
    unfold linkHaar4D
    infer_instance
  have hc : Continuous (fun V : Ω ↦ wilsonBoltzmann4D chi β V * (f V * f V)) :=
    (continuous_wilsonBoltzmann4D SU2Group cont β).mul (f.continuous.mul f.continuous)
  have hp : 0 < ∫ V : Ω, wilsonBoltzmann4D chi β V * (f V * f V)
      ∂(linkHaar4D SU2Group (cube4 M)) :=
    integral_pos_of_integrable_nonneg_nonzero (x := U) hc
      (integrable_continuous_linkHaar4D SU2Group hc)
      (fun V ↦ mul_nonneg (wilsonBoltzmann4D_pos _ _ V).le (mul_self_nonneg _))
      (mul_ne_zero (wilsonBoltzmann4D_pos _ _ U).ne' (mul_ne_zero hn hn))
  unfold energy dot pair at hf
  rw [full (f := fun U ↦ f U * f U) β (f.continuous.mul f.continuous)] at hf
  exact (div_pos hp (wilsonPartition4D_pos SU2Group cont β (cube4 M))).ne' hf

theorem dot_ext {f g : Obs M} (h : ∀ k, dot β f k = dot β g k) : f = g := by
  apply sub_eq_zero.mp
  apply eq_zero_of_energy β
  rw [energy, left_sub, h, sub_self]

/-- A division-free version also valid at a zero vector. -/
theorem dot_sq (f g : Obs M) : dot β f g ^ 2 ≤ energy β f * energy β g := by
  rcases (energy_nonneg β g).eq_or_lt with hg | hg
  · rw [eq_zero_of_energy β hg.symm, right_zero, energy_zero]
    simp
  have h := energy_nonneg β (energy β g • f - dot β f g • g)
  rw [energy_sub, energy_scale, energy_scale, left_scale, right_scale] at h
  apply le_of_mul_le_mul_left _ hg
  linarith only [h]

/-- Wilson conditional expectation with its original region evidence. -/
def mean (D : Link → Prop) (f : Obs M) : Obs M :=
  ⟨update β D f, update_cts β D f.continuous⟩

theorem move_mean (D : Link → Prop) (f g : Obs M) :
    dot β (mean β D f) g = dot β f (mean β D g) :=
  update_swap β D f.continuous g.continuous

def draw (D : Link → Prop) : Obs M →ₗ[ℝ] Obs M where
  toFun := mean β D
  map_add' := by
    intro f g
    apply dot_ext β
    intro k
    rw [move_mean, left_add, left_add, move_mean, move_mean]
  map_smul' := by
    intro c f
    change mean β D (c • f) = c • mean β D f
    apply dot_ext β
    intro k
    rw [move_mean, left_scale, left_scale, move_mean]

theorem swap_draw (D : Link → Prop) (f g : Obs M) :
    dot β (draw β D f) g = dot β f (draw β D g) := move_mean β D f g

theorem reads_draw (D : Link → Prop) (f : Obs M) :
    fixedBy D (draw β D f) := fixed_update β D f

theorem draw_fixes {D : Link → Prop} {f : Obs M} (h : fixedBy D f) :
    draw β D f = f := by
  apply dot_ext β
  intro k
  rw [swap_draw, symmetry, symmetry β f]
  exact projection β D k.continuous f.continuous h

omit [NeZero M] in
theorem fewer_links {D E : Link → Prop} (h : ∀ e, D e → E e)
    {f : Obs M} (hf : fixedBy E f) : fixedBy D f :=
  fun U V he ↦ hf U V fun e hn ↦ he e fun hd ↦ hn (h e hd)

theorem absorb_right {D E : Link → Prop} (h : ∀ e, D e → E e) (f : Obs M) :
    draw β D (draw β E f) = draw β E f :=
  draw_fixes β (fewer_links h (reads_draw β _ _))

theorem absorb_left {D E : Link → Prop} (h : ∀ e, D e → E e) (f : Obs M) :
    draw β E (draw β D f) = draw β E f := by
  apply dot_ext β
  intro k
  rw [swap_draw, swap_draw, absorb_right β h, swap_draw β E]

theorem draw_twice (D : Link → Prop) (f : Obs M) :
    draw β D (draw β D f) = draw β D f :=
  draw_fixes β (reads_draw β D f)

theorem draw_diag (D : Link → Prop) (f : Obs M) :
    dot β (draw β D f) f = energy β (draw β D f) := by
  rw [energy, swap_draw β D f (draw β D f), draw_twice, symmetry]

theorem draw_cost (D : Link → Prop) (f : Obs M) :
    energy β (f - draw β D f) = energy β f - energy β (draw β D f) := by
  rw [energy_sub, symmetry, draw_diag]
  ring

theorem draw_le (D : Link → Prop) (f : Obs M) :
    energy β (draw β D f) ≤ energy β f :=
  sub_nonneg.mp ((energy_nonneg β (f - draw β D f)).trans_eq (draw_cost β D f))

theorem residual_orthogonal {D : Link → Prop} {g : Obs M} (hg : fixedBy D g) (f : Obs M) :
    dot β (f - draw β D f) g = 0 := by
  rw [left_sub, swap_draw, draw_fixes β hg, sub_self]

theorem best_approximation {D : Link → Prop} {g : Obs M} (hg : fixedBy D g) (f : Obs M) :
    energy β (f - g) =
      energy β (f - draw β D f) + energy β (draw β D f - g) := by
  have h : fixedBy D (⇑(draw β D f - g)) := by
    intro U V he
    exact congrArg₂ (· - ·) (reads_draw β D f U V he) (hg U V he)
  calc
    _ = energy β ((f - draw β D f) + (draw β D f - g)) := by rw [sub_add_sub_cancel]
    _ = _ := by rw [energy_add, residual_orthogonal β h, mul_zero, add_zero]

end Form

/-! ## Single-layer locality on a periodic torus -/

def rad (M : ℕ) (e : Link4D (cube4 M)) : ℕ := torusInfDist M 0 e.1

theorem shifted_pair (y : Site4D (cube4 M)) (i j : Fin 4) (hne : i ≠ j) :
    torusInfDist M (shiftSite4D y i) (shiftSite4D y j) ≤ 1 := by
  unfold torusInfDist
  refine Finset.sup_le fun k _ ↦ ?_
  by_cases h : k = i
  · subst k
    have e : shiftSite4D y j i = y i := Function.update_of_ne hne _ _
    rw [e]
    have ht := torusInfDist_shiftSite4D_le_one y i
    rw [torusInfDist_symm] at ht
    exact (Finset.le_sup (f := fun l : Fin 4 ↦
      torusCoordDist M (shiftSite4D y i l) (y l)) (Finset.mem_univ i)).trans ht
  · have e : shiftSite4D y i k = y k := Function.update_of_ne h _ _
    rw [e]
    exact (Finset.le_sup (f := fun l : Fin 4 ↦ torusCoordDist M (y l) (shiftSite4D y j l))
      (Finset.mem_univ k)).trans (torusInfDist_shiftSite4D_le_one y j)

set_option maxHeartbeats 1000000 in
-- Four possible incident links each give four distance comparisons.
/-- All four links of a face have base points within one step of each other. -/
theorem face_step {D E : Link → Prop}
    (h : ∀ e f, D e → rad M f ≤ rad M e + 1 → rad M e ≤ rad M f + 1 → E f)
    (p : Plaquette4D (cube4 M)) (hp : plaqReads D p) : plaqInside E p := by
  rcases p with ⟨y, ⟨⟨i, j⟩, hij⟩⟩
  have ha := neighbour y i
  have hb := neighbour y j
  have ht := torusInfDist_triangle 0 (shiftSite4D y i) (shiftSite4D y j)
  have hu := torusInfDist_triangle 0 (shiftSite4D y j) (shiftSite4D y i)
  have hv := shifted_pair y i j (ne_of_lt hij)
  have hw := shifted_pair y j i (ne_of_lt hij).symm
  simp only [plaqReads] at hp
  simp only [plaqInside]
  rcases hp with hp | hp | hp | hp <;>
    refine ⟨h _ _ hp ?_ ?_, h _ _ hp ?_ ?_, h _ _ hp ?_ ?_, h _ _ hp ?_ ?_⟩ <;>
    simp only [rad] <;> omega

def cubeMean (M : ℕ) [NeZero M] (β : ℝ) (r : ℕ) : Obs M :=
  ⟨shell M β r, shell_continuous M β r⟩

/-- The centered predictor is determined by the single layer r+1, including
links based on the negative faces. No choice of a boundary gauge is used. -/
theorem one_layer (β : ℝ) (hr : 1 ≤ r) (U V : Ω)
    (h : ∀ e, rad M e = r + 1 → U e = V e) :
    cubeMean M β r U = cubeMean M β r V := by
  change shell M β r U = shell M β r V
  rw [shell_eq, shell_eq]
  apply congrArg (· - _)
  have hp : ∀ p : Plaquette4D (cube4 M), plaqReads (ballLinkPred M r 0) p →
      plaqInside (ballLinkPred M (r+1) 0) p := by
    apply face_step
    intro e f he hf _
    change rad M e ≤ r at he
    change rad M f ≤ r+1
    omega
  apply regionCondExpect_congr_closure SU2Group chi β (ballLinkPred M r 0) hp
  · intro A B he
    exact plaqCubeCellField_local chi 0 A B fun e he' ↦
      he e ((siteNear4D_imp_torusInfDist_le he').trans (by omega : 1 ≤ r+1))
  · intro e he hn
    apply h e
    change rad M e ≤ r+1 at he
    change ¬rad M e ≤ r at hn
    omega

theorem layer_fixed (β : ℝ) (hr : 1 ≤ r) {D : Link → Prop}
    (hD : ∀ e, rad M e = r + 1 → ¬ D e) :
    fixedBy D (cubeMean M β r) :=
  fun U V he ↦ one_layer β hr U V fun e hn ↦ he e (hD e hn)

theorem cube_dot (M : ℕ) [NeZero M] (β : ℝ) (h : a ≤ b) :
    dot β (cubeMean M β a) (cubeMean M β b) = mass M β b :=
  shell_pair M β h

theorem cube_energy (M : ℕ) [NeZero M] (β : ℝ) (a : ℕ) :
    energy β (cubeMean M β a) = mass M β a := shell_norm M β a

def dropSq (M : ℕ) [NeZero M] (β : ℝ) (a b : ℕ) :=
  energy β (cubeMean M β a - cubeMean M β b)

theorem drop_value (M : ℕ) [NeZero M] (β : ℝ) (h : a ≤ b) :
    dropSq M β a b = mass M β a - mass M β b := by
  rw [dropSq, energy_sub, cube_energy, cube_energy, cube_dot M β h]
  ring

theorem drop_add (M : ℕ) [NeZero M] (β : ℝ) (ha : a ≤ b) (hb : b ≤ r) :
    dropSq M β a r = dropSq M β a b + dropSq M β b r := by
  rw [drop_value M β (ha.trans hb), drop_value M β ha, drop_value M β hb]
  ring

/-- The degree-zero cube has the same pairing at every later record. -/
theorem redraw_cube (β : ℝ) (ha : a ≤ b) (hb : 1 ≤ b) {D : Link → Prop}
    (hD : ∀ e, rad M e ≤ b → D e) (hn : ∀ e, rad M e = b + 1 → ¬D e) :
    draw β D (cubeMean M β a) = cubeMean M β b := by
  have hm := layer_fixed β hb hn
  apply dot_ext β
  intro k
  have hf (j : ℕ) (hj : j ≤ b) : fixedBy (ballLinkPred M j 0) (draw β D k) := by
    apply fewer_links _ (reads_draw β D k)
    exact fun e he ↦ hD e (Nat.le_trans he hj)
  rw [swap_draw, ← draw_fixes β hm, swap_draw β D (cubeMean M β b)]
  exact (exterior_shell_pair β a (draw β D k).continuous (hf a ha)).trans
    (exterior_shell_pair β b (draw β D k).continuous (hf b le_rfl)).symm

/-- A redraw can be computed on just the relevant component, provided
the smaller result already reads only the links retained by the larger. -/
theorem local_draw (β : ℝ) {D E : Link → Prop} (h : ∀ e, D e → E e)
    {f : Obs M} (hf : fixedBy E (draw β D f)) :
    draw β E f = draw β D f := by
  rw [← absorb_left β h f, draw_fixes β hf]

theorem closure_read (β : ℝ) {D E : Link → Prop}
    (h : ∀ e f, D e → rad M f ≤ rad M e + 1 → rad M e ≤ rad M f + 1 → E f)
    {f : Obs M} (hf : ∀ U V : Ω, (∀ e, E e → U e = V e) → f U = f V)
    (U V : Ω) (he : ∀ e, E e → ¬D e → U e = V e) :
    draw β D f U = draw β D f V := by
  classical
  exact regionCondExpect_congr_closure SU2Group chi β D (face_step h) hf he

/-- The original parity mask is clipped only at the fixed exterior. -/
def pinned (M : ℕ) [NeZero M] (s R i : ℕ) (e : Link4D (cube4 M)) : Prop :=
  mask M s i e ∧ rad M e ≤ R

def window (M r R : ℕ) (e : Link4D (cube4 M)) : Prop :=
  r < rad M e ∧ rad M e ≤ r+2 ∧ rad M e ≤ R

/-- A prefix of retained even records in outside-to-inside order. -/
def hidden (M : ℕ) [NeZero M] (s R a : ℕ) (e : Link4D (cube4 M)) : Prop :=
  pinned M s R 0 e ∨ (rad M e ≤ a ∧ rad M e ≤ R)

def evenSite (s r : ℕ) : Prop := ∃ k : ℕ, r = s + 4*k

theorem next_site (h : evenSite s r) : evenSite s (r+4) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1, by omega⟩

theorem retained_even (h : evenSite s r) (e : Link) (hl : r < rad M e)
    (hu : rad M e ≤ r + 2) : ¬pinned M s R 0 e := by
  obtain ⟨k,hk⟩ := h
  intro hd
  apply hd.1
  exact ⟨2*k, by omega, by change s + 2*(2*k) < rad M e; omega,
    by change rad M e ≤ s + 2*(2*k)+2; omega⟩

theorem retained_odd (h : evenSite s r) (e : Link) (hl : r + 2 < rad M e)
    (hu : rad M e ≤ r + 4) : ¬pinned M s R 1 e := by
  obtain ⟨k,hk⟩ := h
  intro hd
  apply hd.1
  exact ⟨2*k+1, by omega, by change s + 2*(2*k+1) < rad M e; omega,
    by change rad M e ≤ s + 2*(2*k+1)+2; omega⟩

theorem refresh_even (h : evenSite s r) (e : Link) (he : window M r R e) :
    pinned M s R 1 e := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨hl,hu,hR⟩ := he
  refine ⟨?_, hR⟩
  rintro ⟨j,hj,h₁,h₂⟩
  change s + 2*j < rad M e at h₁
  change rad M e ≤ s + 2*j+2 at h₂
  omega

theorem refresh_odd (h : evenSite s r) (e : Link) (hl : r + 2 < rad M e)
    (hu : rad M e ≤ r + 4) (hR : rad M e ≤ R) : pinned M s R 0 e := by
  obtain ⟨k,hk⟩ := h
  refine ⟨?_, hR⟩
  rintro ⟨j,hj,h₁,h₂⟩
  change s + 2*j < rad M e at h₁
  change rad M e ≤ s + 2*j+2 at h₂
  omega

theorem hidden_mono (h : a ≤ b) (e : Link) (he : hidden M s R a e) :
    hidden M s R b e :=
  he.imp_right fun h' ↦ ⟨h'.1.trans h,h'.2⟩

theorem hidden_layer (hs : evenSite s r) (ha : r ≤ a) (hb : a ≤ r + 1)
    (e : Link) (he : rad M e = a + 1) : ¬hidden M s R a e := by
  rintro (h|h)
  · exact retained_even hs e (by omega) (by omega) h
  · omega

/-- The actual odd posterior uses the whole next and previous odd contacts.
This identity also handles a component ending at the pinned exterior. -/
theorem odd_window (β : ℝ) (hs : evenSite s r) (hr : 1 ≤ r) (hsr : s < r) :
    draw β (pinned M s R 1) (cubeMean M β r) =
    draw β (window M r R) (cubeMean M β r) := by
  apply local_draw β (refresh_even hs)
  intro U V he
  apply closure_read β (E := fun e ↦ r ≤ rad M e ∧ rad M e ≤ r+3)
  · intro e f hd h₁ h₂
    unfold window at hd
    omega
  · intro X Y hxy
    exact one_layer β hr X Y fun e hx ↦ hxy e (by omega)
  intro e hE hn
  apply he e
  intro hp
  have hR := hp.2
  by_cases h : rad M e = r
  · obtain ⟨k,hk⟩ := hs
    have hprev : evenSite s (r-4) := ⟨k-1, by omega⟩
    exact retained_odd hprev e (by omega) (by omega) hp
  · by_cases h' : rad M e ≤ r+2
    · exact hn ⟨by omega,h',hR⟩
    exact retained_odd hs e (by omega) (by omega) hp

/-- An observable supported strictly outside a layer cannot detect the
extra reveal immediately inside the layer when the separator is held. -/
theorem outside_draw (β : ℝ) {D : Link → Prop} {f : Obs M}
    (hf : fixedBy (ballLinkPred M (a + 1) 0) f)
    (hD : ∀ e, rad M e = a + 1 → ¬D e) :
    fixedBy (ballLinkPred M a 0) (draw β D f) := by
  let C : Link → Prop := fun e ↦ D e ∧ a+1 < rad M e
  have loc (U V : Ω) (h : ∀ e, a < rad M e → ¬C e → U e = V e) :
      draw β C f U = draw β C f V := by
    refine closure_read β (E := fun e ↦ a < rad M e) ?_ ?_ U V h
    · intro e g he _ h'
      change D e ∧ a+1 < rad M e at he
      omega
    · intro X Y hxy
      exact hf X Y fun e hn ↦ hxy e (by change ¬rad M e ≤ a+1 at hn; omega)
  have he : fixedBy D (draw β C f) := by
    intro U V huv
    apply loc
    intro e hl hn
    apply huv e
    intro hd
    by_cases hb : rad M e = a+1
    · exact hD e hb hd
    exact hn ⟨hd, by omega⟩
  rw [local_draw β (fun e (h : C e) ↦ h.1) he]
  intro U V huv
  exact loc U V fun e hl _ ↦ huv e (not_le.mpr hl)

/-! ## Orthogonal increments of the actual even record -/

omit [NeZero M] in
theorem join_fixed {D E : Link → Prop} {f : Obs M} (hd : fixedBy D f) (he : fixedBy E f) :
    fixedBy (fun e ↦ D e ∨ E e) f := by
  classical
  intro U V huv
  let W : Ω := fun e ↦ if D e then V e else U e
  refine (hd U W (fun e hn ↦ (ite_eq_right hn).symm)).trans (he W V ?_)
  intro e hn
  by_cases h : D e
  · exact ite_eq_left h
  · exact (ite_eq_right h).trans (huv e (not_or.mpr ⟨h,hn⟩))

def inc (M : ℕ) [NeZero M] (β : ℝ) (s R a b : ℕ) : Obs M →ₗ[ℝ] Obs M :=
  draw β (hidden M s R a) - draw β (hidden M s R b)

theorem inc_apply (β : ℝ) (f : Obs M) :
    inc M β s R a b f =
      draw β (hidden M s R a) f - draw β (hidden M s R b) f := rfl

theorem inc_swap (β : ℝ) (f g : Obs M) :
    dot β (inc M β s R a b f) g = dot β f (inc M β s R a b g) := by
  rw [inc_apply, inc_apply, left_sub, right_sub, swap_draw, swap_draw]

theorem inc_split (β : ℝ) (k : ℕ) (f : Obs M) :
    inc M β s R a b f = inc M β s R a k f + inc M β s R k b f :=
  (sub_add_sub_cancel _ _ _).symm

theorem inc_twice (β : ℝ) (hab : a ≤ b) (f : Obs M) :
    inc M β s R a b (inc M β s R a b f) = inc M β s R a b f := by
  rw [inc_apply, inc_apply, map_sub, map_sub, draw_twice, draw_twice,
    absorb_left β (hidden_mono hab), absorb_right β (hidden_mono hab), sub_self, sub_zero]

theorem inc_diag (β : ℝ) (hab : a ≤ b) (f : Obs M) :
    dot β (inc M β s R a b f) f = energy β (inc M β s R a b f) := by
  rw [energy, inc_swap β f (inc M β s R a b f), inc_twice β hab, symmetry]

theorem inc_le (β : ℝ) (hab : a ≤ b) (f : Obs M) :
    energy β (inc M β s R a b f) ≤ energy β f := by
  have h := energy_nonneg β (f - inc M β s R a b f)
  rw [energy_sub, symmetry, inc_diag β hab] at h
  linarith only [h]

theorem inc_orthogonal (β : ℝ) {i j : ℕ} (hab : a ≤ b) (hbi : b ≤ i)
    (hij : i ≤ j) (f g : Obs M) :
    dot β (inc M β s R a b f) (inc M β s R i j g) = 0 := by
  rw [inc_swap, inc_apply, inc_apply, map_sub, map_sub,
    absorb_right β (hidden_mono (hab.trans hbi)),
    absorb_right β (hidden_mono ((hab.trans hbi).trans hij)),
    absorb_right β (hidden_mono hbi), absorb_right β (hidden_mono (hbi.trans hij)),
    sub_self, right_zero]

theorem split_energy (β : ℝ) (ha : a ≤ r) (hb : r ≤ b) (f : Obs M) :
    energy β (inc M β s R a b f) =
    energy β (inc M β s R a r f) + energy β (inc M β s R r b f) := by
  rw [inc_split β r, energy_add, inc_orthogonal β ha le_rfl hb, mul_zero, add_zero]

theorem inc_even (β : ℝ) (f : Obs M) :
    inc M β s R a b (draw β (pinned M s R 0) f) = inc M β s R a b f := by
  rw [inc_apply, inc_apply, absorb_left β (D := pinned M s R 0)
    (E := hidden M s R a) (fun _ h ↦ Or.inl h),
    absorb_left β (D := pinned M s R 0)
    (E := hidden M s R b) (fun _ h ↦ Or.inl h)]

theorem inc_away (β : ℝ) (hab : a ≤ b)
    (hh : ∀ e : Link, rad M e = b+1 → ¬hidden M s R a e)
    {f : Obs M} (hf : fixedBy (ballLinkPred M (b+1) 0) f) :
    inc M β s R a b f = 0 := by
  have h : fixedBy (hidden M s R b) (draw β (hidden M s R a) f) := by
    refine fewer_links ?_ (join_fixed (reads_draw β _ _) (outside_draw β hf hh))
    intro e he
    exact he.elim (fun hp ↦ Or.inl (Or.inl hp)) (fun hp ↦ Or.inr hp.1)
  rw [inc_apply, local_draw β (hidden_mono hab) h, sub_self]

theorem inc_cube (β : ℝ) (hs : evenSite s r) (hr : 1 ≤ r) (hrR : r < R)
    (ha : a ≤ r) :
    inc M β s R r (r+1) (cubeMean M β a) =
      cubeMean M β r - cubeMean M β (r+1) := by
  rw [inc_apply, redraw_cube β ha hr _ (hidden_layer hs le_rfl (by omega)),
    redraw_cube β (by omega : a ≤ r+1) (by omega) _
      (hidden_layer hs (by omega) le_rfl)]
  · exact fun _ h ↦ Or.inr ⟨h, by omega⟩
  · exact fun _ h ↦ Or.inr ⟨h, by omega⟩

theorem inc_later (β : ℝ) (hs : evenSite s r)
    (ha : r < a) :
    inc M β s R r (r+1) (cubeMean M β a) = 0 := by
  by_cases h : a = r+1
  · subst a
    have hfixed := layer_fixed (M := M) β (by omega : 1 ≤ r+1)
      (hidden_layer (R := R) hs (by omega) le_rfl)
    rw [inc_apply, draw_fixes β (fewer_links (hidden_mono (by omega : r ≤ r+1)) hfixed),
      draw_fixes β hfixed, sub_self]
  · apply inc_away β (by omega)
    · intro e he hp
      exact hidden_layer hs (by omega : r ≤ r+1) le_rfl e he
        (hidden_mono (by omega : r ≤ r+1) e hp)
    apply layer_fixed β (by omega)
    intro e he
    change ¬rad M e ≤ r+1+1
    omega

theorem odd_far (β : ℝ) (ha : evenSite s a) (hs : s < a) (hb : b < a) :
    fixedBy (ballLinkPred M b 0) (draw β (pinned M s R 1) (cubeMean M β a)) := by
  rw [odd_window β ha (by omega) hs]
  intro U V huv
  apply closure_read β (E := fun e ↦ a ≤ rad M e ∧ rad M e ≤ a+3)
  · intro e f he h₁ h₂
    unfold window at he
    omega
  · intro X Y hxy
    exact one_layer β (by omega) X Y fun e he ↦ hxy e (by omega)
  intro e he _
  apply huv
  change ¬rad M e ≤ b
  omega

def noise (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) : Obs M :=
  cubeMean M β r - draw β (pinned M s R 1) (cubeMean M β r)

def charge (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) : Obs M :=
  draw β (pinned M s R 0) (noise M β s R r)

def cost (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) : ℝ :=
  energy β (noise M β s R r)

theorem cost_diag (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r) (hr : 1 ≤ r) :
    dot β (charge M β s R r) (cubeMean M β r) = cost M β s R r := by
  have h : fixedBy (pinned M s R 0) (cubeMean M β r) :=
    layer_fixed β hr (fun e he ↦ retained_even hs e (by omega) (by omega))
  rw [charge, swap_draw, draw_fixes β h, noise, left_sub, draw_diag, cost, noise, draw_cost]
  rfl

theorem charge_le (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) :
    energy β (charge M β s R r) ≤ cost M β s R r := draw_le β _ _

theorem earlier_erased (β : ℝ) (ha : evenSite s a) (hs : s < a) (hb : a + 2 ≤ b) :
    draw β (hidden M s R b) (charge M β s R a) = 0 := by
  have sub : ∀ e : Link, window M a R e → hidden M s R b e := by
    intro e he
    exact Or.inr ⟨he.2.1.trans hb, he.2.2⟩
  rw [charge, absorb_left β (D := pinned M s R 0)
    (E := hidden M s R b) (fun _ h ↦ Or.inl h), noise, map_sub,
    odd_window β ha (by omega) hs, absorb_left β sub, sub_self]

/-- No future even charge has an inner increment at the present record. -/
theorem later_erased (β : ℝ) (hr : evenSite s r) (ha : evenSite s a) (h : r + 2 < a) :
    inc M β s R r (r+1) (charge M β s R a) = 0 := by
  have hsa : s < a := by obtain ⟨k,hk⟩ := hr; omega
  rw [charge, inc_even]
  apply inc_away β (by omega)
  · intro e he hp
    exact hidden_layer hr (by omega : r ≤ r+1) le_rfl e he
      (hidden_mono (by omega : r ≤ r+1) e hp)
  intro U V huv
  have hfixed : fixedBy (ballLinkPred M (r+1+1) 0) (cubeMean M β a) := by
    apply layer_fixed β (by omega)
    intro e he
    change ¬rad M e ≤ r+1+1
    omega
  exact congrArg₂ (· - ·) (hfixed U V huv) (odd_far β ha hsa h U V huv)

theorem other_inner (β : ℝ) (hr : evenSite s r) (ha : evenSite s a) (hsa : s < a)
    (hne : a ≠ r) :
    inc M β s R r (r+1) (charge M β s R a) = 0 := by
  have h : a+2 ≤ r ∨ r+2 < a := by
    obtain ⟨k,hk⟩ := hr
    obtain ⟨l,hl⟩ := ha
    omega
  rcases h with h|h
  · rw [inc_apply, earlier_erased β ha hsa h, earlier_erased β ha hsa (by omega), sub_self]
  exact later_erased β hr ha h

/-! ## Fits to the two actual odd readings, with the signed discrepancy -/

def fit (M : ℕ) [NeZero M] (β : ℝ) (a b : ℕ) (t : ℝ) : Obs M :=
  (1-t) • cubeMean M β a + t • cubeMean M β b

def discrepancy (M : ℕ) [NeZero M] (β : ℝ) (s R r a b : ℕ) (t : ℝ) : Obs M :=
  draw β (pinned M s R 1) (cubeMean M β r) - fit M β a b t

def bridge (d u : ℝ) := d*u/(d+u)

theorem fit_energy (M : ℕ) [NeZero M] (β t : ℝ) (ha : a ≤ r) (hb : r ≤ b) :
    energy β (cubeMean M β r - fit M β a b t) =
    (1-t)^2 * dropSq M β a r + t^2 * dropSq M β r b := by
  rw [drop_value M β ha, drop_value M β hb, fit, energy_sub, energy_add,
    energy_scale, energy_scale, left_scale, right_scale, right_add, right_scale, right_scale,
    cube_energy, cube_energy, cube_energy, cube_dot M β (ha.trans hb),
    symmetry β (cubeMean M β r) (cubeMean M β a), cube_dot M β ha, cube_dot M β hb]
  ring

theorem fit_read (β t : ℝ) {D : Link → Prop}
    (ha : fixedBy D (cubeMean M β a)) (hb : fixedBy D (cubeMean M β b)) :
    fixedBy D (fit M β a b t) := by
  intro U V he
  change (1-t) * cubeMean M β a U + t * cubeMean M β b U =
    (1-t) * cubeMean M β a V + t * cubeMean M β b V
  rw [ha U V he, hb U V he]

theorem bridge_min {d u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) :
    (1-d/(d+u))^2*d + (d/(d+u))^2*u = bridge d u := by
  unfold bridge
  rcases (add_nonneg hd hu).eq_or_lt with h|h
  · have hd' : d = 0 := by linarith
    have hu' : u = 0 := by linarith
    simp [hd', hu']
  field_simp
  ring

/-- Equation (17), for any two flanking odd readings. -/
theorem cost_and_error (β : ℝ) (ha : a ≤ r) (hb : r ≤ b)
    (h₁ : fixedBy (pinned M s R 1) (cubeMean M β a))
    (h₂ : fixedBy (pinned M s R 1) (cubeMean M β b)) :
    let d := dropSq M β a r
    let u := dropSq M β r b
    cost M β s R r + energy β (discrepancy M β s R r a b (d/(d+u))) = bridge d u := by
  intro d u
  have he := best_approximation β (fit_read β (d/(d+u)) h₁ h₂) (cubeMean M β r)
  rw [fit_energy M β _ ha hb] at he
  exact he.symm.trans (bridge_min (energy_nonneg β _) (energy_nonneg β _))

def nearWeight (M : ℕ) [NeZero M] (β : ℝ) (R r : ℕ) :=
  let d := dropSq M β (r-1) r
  d / (d + dropSq M β r (min (r+2) R))

def nearError (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) :=
  discrepancy M β s R r (r-1) (min (r+2) R) (nearWeight M β R r)

theorem odd_interval (hs : evenSite s r) (hsr : s < r) {e : Link}
    (hl : r - 2 < rad M e) (hu : rad M e ≤ r) : ¬ pinned M s R 1 e := by
  obtain ⟨k,hk⟩ := hs
  have hprev : evenSite s (r-4) := ⟨k-1, by omega⟩
  exact retained_odd hprev e (by omega) (by omega)

theorem next_odd_read (β : ℝ) (hs : evenSite s r) (hrR : r < R) :
    fixedBy (pinned M s R 1) (cubeMean M β (min (r+2) R)) := by
  apply layer_fixed β (by omega)
  intro e he hp
  have hR := hp.2
  exact retained_odd hs e (by omega) (by omega) hp

theorem near_identity (M : ℕ) [NeZero M] (β : ℝ)
    (hs : evenSite s r) (hsr : s < r) (hrR : r < R) :
    cost M β s R r + energy β (nearError M β s R r) =
      bridge (dropSq M β (r-1) r) (dropSq M β r (min (r+2) R)) := by
  have hr : 4 ≤ r := by obtain ⟨k,hk⟩ := hs; omega
  have h : fixedBy (pinned M s R 1) (cubeMean M β (r-1)) :=
    layer_fixed β (by omega) fun _ he ↦ odd_interval hs hsr (by omega) (by omega)
  exact cost_and_error β (by omega) (by omega) h (next_odd_read β hs hrR)

def oldError (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) :=
  let v := dropSq M β (r-2) r
  let u := dropSq M β r (min (r+2) R)
  discrepancy M β s R r (r-2) (min (r+2) R) (v/(v+u))

theorem old_identity (M : ℕ) [NeZero M] (β : ℝ)
    (hs : evenSite s r) (hsr : s < r) (hrR : r < R) :
    cost M β s R r + energy β (oldError M β s R r) =
      bridge (dropSq M β (r-2) r) (dropSq M β r (min (r+2) R)) := by
  have hr : 4 ≤ r := by obtain ⟨k,hk⟩ := hs; omega
  have h : fixedBy (pinned M s R 1) (cubeMean M β (r-2)) :=
    layer_fixed β (by omega) fun _ he ↦ odd_interval hs hsr (by omega) (by omega)
  exact cost_and_error β (by omega) (by omega) h (next_odd_read β hs hrR)

theorem bridge_difference (d v u : ℝ) (hv : 0 < v + u) (hd : 0 < d + u) :
    bridge v u - bridge d u = u^2*(v-d)/((v+u)*(d+u)) := by
  unfold bridge
  field_simp
  ring

/-- The cost lost by using the first layer in place of the last layer of the
previous odd component. The remaining near error is retained exactly. -/
theorem old_minus_near (M : ℕ) [NeZero M] (β : ℝ)
    (hs : evenSite s r) (hsr : s < r) (hrR : r < R)
    (hu : 0 < dropSq M β r (min (r + 2) R)) :
    let v := dropSq M β (r-2) r
    let d := dropSq M β (r-1) r
    let u := dropSq M β r (min (r+2) R)
    energy β (oldError M β s R r) - energy β (nearError M β s R r) =
      u^2 * (v-d) / ((v+u)*(d+u)) := by
  intro v d u
  have hv : 0 ≤ v := energy_nonneg β _
  have hd : 0 ≤ d := energy_nonneg β _
  rw [← bridge_difference d v u (add_pos_of_nonneg_of_pos hv hu)
    (add_pos_of_nonneg_of_pos hd hu)]
  dsimp only [v, d, u]
  rw [← old_identity M β hs hsr hrR, ← near_identity M β hs hsr hrR]
  ring

theorem old_error_floor (M : ℕ) [NeZero M] (β : ℝ)
    (hs : evenSite s r) (hsr : s < r) (hrR : r < R)
    (hu : 0 < dropSq M β r (min (r + 2) R)) :
    let v := dropSq M β (r-2) r
    let d := dropSq M β (r-1) r
    let u := dropSq M β r (min (r+2) R)
    u^2 * (v-d) / ((v+u)*(d+u)) ≤ energy β (oldError M β s R r) := by
  intro v d u
  exact (old_minus_near M β hs hsr hrR hu).symm.le.trans
    (sub_le_self _ (energy_nonneg β _))

def innerPart (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) := inc M β s R r (r+1)

def theta (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) :=
  energy β (innerPart M β s R r (charge M β s R r))

/-- The inner half of the signed posterior interaction, equation (19). -/
theorem inner_signed (M : ℕ) [NeZero M] (β : ℝ)
    (hs : evenSite s r) (hsr : s < r) (hrR : r < R) :
    innerPart M β s R r (charge M β s R r) =
      nearWeight M β R r • (cubeMean M β r - cubeMean M β (r+1)) -
      innerPart M β s R r (nearError M β s R r) := by
  have hr : 1 ≤ r := by omega
  rw [innerPart, charge, inc_even, noise, map_sub, nearError, discrepancy, map_sub,
    fit, map_add, map_smul, map_smul, inc_cube β hs hr hrR le_rfl,
    inc_cube β hs hr hrR (by omega : r-1 ≤ r), inc_later β hs
      (by omega : r < min (r+2) R)]
  module

theorem theta_signed (M : ℕ) [NeZero M] (β : ℝ)
    (hs : evenSite s r) (hsr : s < r) (hrR : r < R) :
    let t := nearWeight M β R r
    let f := cubeMean M β r - cubeMean M β (r+1)
    let g := innerPart M β s R r (nearError M β s R r)
    theta M β s R r = t^2 * dropSq M β r (r+1) + energy β g - 2*t*dot β f g := by
  intro t f g
  rw [theta, inner_signed M β hs hsr hrR, energy_sub, energy_scale, left_scale]
  change t^2 * energy β f + energy β g - 2*(t*dot β f g) =
    t^2 * energy β f + energy β g - 2*t*dot β f g
  ring

theorem reverse_square (β t : ℝ) (f g : Obs M) :
    t^2 * energy β f ≤ 2 * energy β (t • f - g) + 2 * energy β g := by
  have h := energy_nonneg β (t • f - (2 : ℝ) • g)
  rw [energy_sub, energy_scale, energy_scale, left_scale, right_scale] at h
  rw [energy_sub, energy_scale, left_scale]
  linarith only [h]

/-- Division-free necessary condition. At equal unit drops the price
r/36 in the near fit forces at least r/36 in the projected defect. -/
theorem inner_price (M : ℕ) [NeZero M] (β : ℝ)
    (hs : evenSite s r) (hsr : s < r) (hrR : r < R) :
    nearWeight M β R r ^ 2 * dropSq M β r (r+1) ≤
    2 * theta M β s R r + 2 * energy β (nearError M β s R r) := by
  rw [theta, inner_signed M β hs hsr hrR]
  refine (reverse_square β _ _ _).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (inc_le β (by omega : r ≤ r+1) _) (by norm_num)

theorem equal_drop_obstruction (M : ℕ) [NeZero M] (β : ℝ)
    (hs : evenSite s r) (hsr : s < r) (hrR : r < R) {x : ℝ} (hx : 0 < x)
    (hd : dropSq M β (r - 1) r = x)
    (ha : dropSq M β r (r + 1) = x)
    (hb : dropSq M β (r + 1) (min (r + 2) R) = x)
    (he : energy β (nearError M β s R r) ≤ x / 36) :
    x/36 ≤ theta M β s R r ∧ cost M β s R r ≤ 24 * theta M β s R r := by
  have hu : dropSq M β r (min (r+2) R) = x+x := by
    rw [drop_add M β (by omega : r ≤ r+1) (by omega : r+1 ≤ min (r+2) R), ha, hb]
  have ht : nearWeight M β R r = 1/3 := by
    simp only [nearWeight, hd, hu]
    field_simp
    ring
  have hp := inner_price M β hs hsr hrR
  rw [ht, ha] at hp
  have hc := near_identity M β hs hsr hrR
  have hq : bridge x (x+x) = 2*x/3 := by
    unfold bridge
    field_simp
    ring
  rw [hd, hu, hq] at hc
  constructor <;> linarith only [hp, he, hc, energy_nonneg β (nearError M β s R r)]

/-! ## Arbitrary signed rows of the original collars -/

def IsRow (s R : ℕ) (I : Finset ℕ) : Prop :=
  ∀ r ∈ I, evenSite s r ∧ s < r ∧ r ≤ R

def row (M : ℕ) [NeZero M] (β : ℝ) (s R : ℕ) (I : Finset ℕ) (z : ℕ → ℝ) : Obs M :=
  ∑ r ∈ I, z r • charge M β s R r

def trial (M : ℕ) [NeZero M] (β : ℝ) (I : Finset ℕ) (z : ℕ → ℝ) : Obs M :=
  ∑ r ∈ I, z r • cubeMean M β r

def load (M : ℕ) [NeZero M] (β : ℝ) (s R : ℕ) (I : Finset ℕ) (z : ℕ → ℝ) :=
  ∑ r ∈ I, z r * cost M β s R r

def penalty (M : ℕ) [NeZero M] (β : ℝ) (s R : ℕ) (I : Finset ℕ) (z : ℕ → ℝ) :=
  ∑ r ∈ I, (z r)^2 * cost M β s R r

theorem dot_sum (β : ℝ) (I : Finset ℕ) (f : ℕ → Obs M) (g : Obs M) :
    dot β (∑ r ∈ I, f r) g = ∑ r ∈ I, dot β (f r) g := by
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, left_zero]
  | @insert i I hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, left_add, ih]

theorem sum_dot (β : ℝ) (I : Finset ℕ) (f : Obs M) (g : ℕ → Obs M) :
    dot β f (∑ r ∈ I, g r) = ∑ r ∈ I, dot β f (g r) := by
  rw [symmetry, dot_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ symmetry β _ _

theorem separated_charge (M : ℕ) [NeZero M] (β : ℝ)
    (hr : evenSite s r) (hsr : s < r) (ha : evenSite s a) (hsa : s < a)
    (hne : a ≠ r) :
    dot β (charge M β s R r) (cubeMean M β a) = 0 := by
  have hp : fixedBy (pinned M s R 0) (cubeMean M β a) :=
    layer_fixed β (by omega) fun e h ↦ retained_even ha e (by omega) (by omega)
  have hw : fixedBy (window M r R) (cubeMean M β a) := by
    apply layer_fixed β (by omega)
    intro e he hn
    obtain ⟨k,hk⟩ := hr
    obtain ⟨l,hl⟩ := ha
    unfold window at hn
    omega
  rw [charge, swap_draw, draw_fixes β hp, noise, odd_window β hr (by omega) hsr]
  exact residual_orthogonal β hw _

theorem inner_row (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ} (hi : IsRow s R I)
    (z : ℕ → ℝ) (hr : r ∈ I) :
    innerPart M β s R r (row M β s R I z) =
    z r • innerPart M β s R r (charge M β s R r) := by
  rw [row, map_sum, Finset.sum_eq_single_of_mem r hr]
  · rw [map_smul]
  intro a ha hne
  rw [map_smul, innerPart, other_inner β (hi r hr).1 (hi a ha).1
    (hi a ha).2.1 hne, smul_zero]

/-- Only one summand contributes on the inner reveal of each record,
regardless of the signs or sizes of any other trial weights. -/
theorem inner_row_signed (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ} (hi : IsRow s R I)
    (z : ℕ → ℝ) (hr : r ∈ I) (hrR : r < R) :
    innerPart M β s R r (row M β s R I z) =
    z r • (nearWeight M β R r • (cubeMean M β r - cubeMean M β (r+1)) -
      innerPart M β s R r (nearError M β s R r)) := by
  obtain ⟨h₁,h₂,_⟩ := hi r hr
  rw [inner_row M β hi z hr, inner_signed M β h₁ h₂ hrR]

theorem inner_bessel (β : ℝ) (s R : ℕ) (I : Finset ℕ) (f : Obs M) :
    ∑ r ∈ I, energy β (innerPart M β s R r f) ≤ energy β f := by
  let g (r : ℕ) := innerPart M β s R r f
  have cross (i j : ℕ) (h : i ≠ j) : dot β (g i) (g j) = 0 := by
    rcases lt_or_gt_of_ne h with hij | hij
    · exact inc_orthogonal β (by omega : i ≤ i+1) hij (by omega : j ≤ j+1) f f
    rw [symmetry]
    exact inc_orthogonal β (by omega : j ≤ j+1) hij (by omega : i ≤ i+1) f f
  have hp : dot β (∑ r ∈ I, g r) f = ∑ r ∈ I, energy β (g r) := by
    rw [dot_sum]
    exact Finset.sum_congr rfl fun r _ ↦ inc_diag β (by omega : r ≤ r+1) f
  have hn : energy β (∑ r ∈ I, g r) = ∑ r ∈ I, energy β (g r) := by
    rw [energy, dot_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [sum_dot, Finset.sum_eq_single_of_mem r hr]
    · rfl
    exact fun i _ h ↦ cross r i (Ne.symm h)
  have he := energy_nonneg β ((∑ r ∈ I, g r) - f)
  rw [energy_sub, hp, hn] at he
  change ∑ r ∈ I, energy β (g r) ≤ energy β f
  linarith only [he]

theorem inner_obstruction (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ}
    (hi : IsRow s R I) (z : ℕ → ℝ) :
    ∑ r ∈ I, (z r)^2 * theta M β s R r ≤ energy β (row M β s R I z) := by
  refine le_trans (le_of_eq ?_) (inner_bessel β s R I (row M β s R I z))
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [inner_row M β hi z hr, energy_scale, theta]

/-- The local diagonal test behind (21), with zero costs allowed. -/
theorem local_dual {c q α t z : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (ha : 0 < α) :
    2*t*(z*c) ≤ z^2*q + α*(z^2*c) + t^2*(c^2/(q+α*c)) := by
  rcases hc.eq_or_lt with h|h
  · rw [← h]
    simpa using mul_nonneg (sq_nonneg z) hq
  have hd : 0 < q+α*c := by positivity
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul, mul_assoc (t^2), div_mul_cancel₀ _ hd.ne']
  linarith only [sq_nonneg (z*(q+α*c)-t*c)]

def obstruction (M : ℕ) [NeZero M] (β : ℝ) (s R : ℕ) (I : Finset ℕ) (α : ℝ) :=
  ∑ r ∈ I, cost M β s R r ^ 2 / (theta M β s R r + α * cost M β s R r)

def formCost (M : ℕ) [NeZero M] (β : ℝ) (s R : ℕ) (I : Finset ℕ) (z : ℕ → ℝ) (α : ℝ) :=
  energy β (row M β s R I z) + α * penalty M β s R I z

theorem real_duality {x a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 2*t*x ≤ b + t^2*a) : x^2 ≤ b*a := by
  rcases ha.eq_or_lt with h₀|h₀
  · rw [← h₀]
    have he : x = 0 := by
      by_contra hx
      have hh := h ((b+1)/(2*x))
      rw [← h₀] at hh
      have hq : 2*((b+1)/(2*x))*x = b+1 := by field_simp
      rw [hq] at hh
      linarith
    rw [he]
    simp
  have ht := mul_le_mul_of_nonneg_right (h (x/a)) h₀.le
  have hx : x/a * a = x := div_mul_cancel₀ _ h₀.ne'
  rw [add_mul] at ht
  have h₁ : 2*(x/a)*x*a = 2*x^2 := by
    linear_combination 2*x*hx
  have h₂ : (x/a)^2*a*a = x^2 := by
    rw [mul_assoc, ← sq, ← mul_pow, hx]
  rw [h₁, h₂] at ht
  linarith only [ht]

/-- All-vector obstruction on the physical forcing vector. There is no
replacement of an off-diagonal pairing by an absolute correlation. -/
theorem row_obstruction (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ}
    (hi : IsRow s R I) (z : ℕ → ℝ) {α : ℝ} (ha : 0 < α) :
    load M β s R I z ^ 2 ≤ formCost M β s R I z α * obstruction M β s R I α := by
  have hc (r : ℕ) : 0 ≤ cost M β s R r := energy_nonneg β _
  have hq (r : ℕ) : 0 ≤ theta M β s R r := energy_nonneg β _
  have hn : 0 ≤ obstruction M β s R I α := by
    apply Finset.sum_nonneg
    intro r _
    exact div_nonneg (sq_nonneg _) (add_nonneg (hq r) (mul_nonneg ha.le (hc r)))
  apply real_duality hn
  intro t
  have hw := Finset.sum_le_sum (s := I) fun r _ ↦
    local_dual (t := t) (z := z r) (hc r) (hq r) ha
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hw
  exact hw.trans (add_le_add (add_le_add (inner_obstruction M β hi z) le_rfl) le_rfl)

/-! ## A finite two-head proof at all integer times

The cost with 1/n on the one-step term follows by completing a square
at each lag. In particular there is no assumption on the bottom spectrum.
-/

def bath (M : ℕ) [NeZero M] (β : ℝ) (s R : ℕ) : Obs M →ₗ[ℝ] Obs M :=
  (draw β (pinned M s R 0)).comp
    ((draw β (pinned M s R 1)).comp (draw β (pinned M s R 0)))

def defect (M : ℕ) [NeZero M] (β : ℝ) (s R : ℕ) : Obs M →ₗ[ℝ] Obs M :=
  LinearMap.id - bath M β s R

section Path
variable (β : ℝ) (s R : ℕ)

theorem bath_apply (f : Obs M) : bath M β s R f =
    draw β (pinned M s R 0) (draw β (pinned M s R 1) (draw β (pinned M s R 0) f)) := rfl

theorem defect_apply (f : Obs M) : defect M β s R f = f - bath M β s R f := rfl

theorem bath_swap (f g : Obs M) : dot β (bath M β s R f) g = dot β f (bath M β s R g) := by
  rw [bath_apply, swap_draw, swap_draw, swap_draw, bath_apply]

theorem bath_diag (f : Obs M) : dot β f (bath M β s R f) =
    energy β (draw β (pinned M s R 1) (draw β (pinned M s R 0) f)) := by
  rw [symmetry, bath_apply, swap_draw, draw_diag]

theorem bath_pos (f : Obs M) : 0 ≤ dot β f (bath M β s R f) := by
  rw [bath_diag]
  exact energy_nonneg β _

theorem bath_top (f : Obs M) : dot β f (bath M β s R f) ≤ energy β f := by
  rw [bath_diag]
  exact (draw_le β _ _).trans (draw_le β _ _)

theorem bath_square (f : Obs M) : energy β (bath M β s R f) ≤ dot β f (bath M β s R f) := by
  rw [bath_diag, bath_apply]
  exact draw_le β _ _

def path (M : ℕ) [NeZero M] (β : ℝ) (s R : ℕ) : ℕ → Obs M →ₗ[ℝ] Obs M
  | 0 => LinearMap.id
  | k+1 => (path M β s R k).comp (bath M β s R)

theorem path_zero (f : Obs M) : path M β s R 0 f = f := rfl

theorem path_step (k : ℕ) (f : Obs M) :
    path M β s R (k+1) f = path M β s R k (bath M β s R f) := rfl

theorem path_step_left (k : ℕ) (f : Obs M) :
    path M β s R (k+1) f = bath M β s R (path M β s R k f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [path_step β s R (k+1), ih, path_step β s R k f]

theorem path_swap (k : ℕ) (f g : Obs M) :
    dot β (path M β s R k f) g = dot β f (path M β s R k g) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [path_step, ih, bath_swap, ← path_step_left]

/-- Both heads have one common initial field. -/
theorem heads (i j : ℕ) (f g : Obs M) :
    dot β (path M β s R i f) (path M β s R j g) =
    dot β f (path M β s R (i+j) g) := by
  induction i generalizing j with
  | zero => rw [Nat.zero_add, path_zero]
  | succ i ih =>
    rw [path_step_left, bath_swap, ← path_step_left, ih, show i+1+j = i+(j+1) by omega]

def lagForm (k : ℕ) (f g : Obs M) := dot β f (path M β s R k g)

def decay (k : ℕ) (f g : Obs M) :=
  lagForm β s R k f g - lagForm β s R (k+1) f g

theorem lag_symm (k : ℕ) (f g : Obs M) :
    lagForm β s R k f g = lagForm β s R k g f := by
  rw [lagForm, lagForm, symmetry, path_swap]

theorem lag_pos (k : ℕ) (f : Obs M) : 0 ≤ lagForm β s R k f f := by
  rcases Nat.even_or_odd' k with ⟨i,h|h⟩
  · rw [h, two_mul, lagForm, ← heads]
    exact energy_nonneg β _
  rw [h, show 2*i+1 = i+(i+1) by omega, lagForm, ← heads, path_step_left]
  exact bath_pos β s R _

theorem decay_pos (k : ℕ) (f : Obs M) : 0 ≤ decay β s R k f f := by
  rcases Nat.even_or_odd' k with ⟨i,h|h⟩
  · rw [decay, h, lagForm, lagForm, show 2*i+1 = i+(i+1) by omega,
      two_mul, ← heads, ← heads, path_step_left]
    exact sub_nonneg.mpr (bath_top β s R _)
  rw [decay, h, lagForm, lagForm, show 2*i+1+1 = (i+1)+(i+1) by omega,
    show 2*i+1 = i+(i+1) by omega, ← heads β s R i (i+1),
    ← heads β s R (i+1) (i+1), path_step_left β s R i]
  exact sub_nonneg.mpr (bath_square β s R _)

theorem lag_defect (k : ℕ) (f g : Obs M) :
    lagForm β s R k f (defect M β s R g) = decay β s R k f g := by
  rw [lagForm, defect_apply, map_sub, right_sub, decay, lagForm, lagForm, path_step]

theorem decay_symm (k : ℕ) (f g : Obs M) : decay β s R k f g = decay β s R k g f := by
  rw [decay, decay, lag_symm β s R k f g, lag_symm β s R (k+1) f g]

theorem decay_sub (k : ℕ) (f g h : Obs M) :
    decay β s R k (f-g) h = decay β s R k f h - decay β s R k g h := by
  simp only [decay, lagForm, left_sub]
  ring

theorem decay_scale (k : ℕ) (t : ℝ) (f g : Obs M) :
    decay β s R k (t • f) g = t * decay β s R k f g := by
  simp only [decay, lagForm, left_scale]
  ring

theorem decay_defect (k : ℕ) (f g : Obs M) :
    decay β s R k f (defect M β s R g) =
      decay β s R k f g - decay β s R (k+1) f g := by
  rw [decay, lag_defect, lag_defect]

theorem decay_next (k : ℕ) (f : Obs M) :
    decay β s R k f f - decay β s R (k+1) f f =
      lagForm β s R k (defect M β s R f) (defect M β s R f) := by
  rw [lag_defect, decay_symm β s R k (defect M β s R f) f, decay_defect]

theorem decay_anti (f : Obs M) : Antitone (fun k ↦ decay β s R k f f) := by
  apply antitone_nat_of_succ_le
  intro k
  exact sub_nonneg.mp ((lag_pos β s R k (defect M β s R f)).trans_eq
    (decay_next β s R k f).symm)

theorem time_upper (n : ℕ) (g : Obs M) :
    energy β g - lagForm β s R n g g ≤ (n : ℝ) * decay β s R 0 g g := by
  induction n with
  | zero => simp only [lagForm, path_zero, energy, sub_self, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
    have h : decay β s R n g g ≤ decay β s R 0 g g := decay_anti β s R g (Nat.zero_le n)
    have he : lagForm β s R n g g - lagForm β s R (n+1) g g = decay β s R n g g := rfl
    rw [Nat.cast_succ]
    linarith only [ih, h, he]

theorem decay_quadratic (k : ℕ) (t : ℝ) (g f : Obs M) :
    let d := defect M β s R f
    0 ≤ decay β s R k g g - 2 * (t+1) * decay β s R k g f +
        2*t*decay β s R (k+1) g f + decay β s R k f f +
        2*t*lagForm β s R k d d +
        t^2*(lagForm β s R k d d - lagForm β s R (k+1) d d) := by
  intro d
  have h := decay_pos β s R k (g - f - t • d)
  have hgf : decay β s R k g d = decay β s R k g f - decay β s R (k+1) g f :=
    decay_defect β s R k g f
  have hfd : decay β s R k f d = lagForm β s R k d d :=
    (decay_defect β s R k f f).trans (decay_next β s R k f)
  have hdd : decay β s R k d d =
      lagForm β s R k d d - lagForm β s R (k+1) d d := rfl
  rw [decay_sub, decay_sub, decay_scale, decay_symm β s R k g (g-f-t • d),
    decay_symm β s R k f (g-f-t • d), decay_symm β s R k d (g-f-t • d)] at h
  simp only [decay_sub, decay_scale] at h
  rw [decay_symm β s R k f g, decay_symm β s R k d g, decay_symm β s R k d f,
    hgf, hfd, hdd] at h
  linarith only [h]

/-- The dual denominator is obtained by n completed squares on the
original chain, including a nonnegative last decrement. -/
theorem lag_dual (n k : ℕ) (g f : Obs M) :
    2*(n : ℝ)*decay β s R k g f ≤
      lagForm β s R k g g - lagForm β s R (k+n) g g +
      (n : ℝ)^2 * lagForm β s R k (defect M β s R f) (defect M β s R f) +
      (n : ℝ) * decay β s R k f f := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hs := decay_quadratic β s R k (n : ℝ) g f
    have hp := mul_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)
      (lag_pos β s R k (defect M β s R f))
    have he := congrArg (fun t : ℝ ↦ (n : ℝ)*t) (decay_next β s R k f)
    have hg : decay β s R k g g =
        lagForm β s R k g g - lagForm β s R (k+1) g g := rfl
    rw [Nat.cast_succ, show k + n.succ = (k+1)+n by omega]
    dsimp only at hs he
    linarith only [ih (k+1), hs, hp, he, hg]

theorem signed_test (n : ℕ) (hn : 0 < n) (g f : Obs M) :
    decay β s R 0 g f ^ 2 ≤
    (energy β g - lagForm β s R n g g) *
      (energy β (defect M β s R f) + (n : ℝ)⁻¹ * decay β s R 0 f f) := by
  have hu : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := decay_pos β s R 0 f
  apply real_duality (add_nonneg (energy_nonneg β _) (mul_nonneg (inv_nonneg.mpr hu.le) hd))
  intro t
  have h := lag_dual β s R n 0 g ((t/(n : ℝ)) • f)
  rw [Nat.zero_add, map_smul, decay_symm β s R 0 g, decay_scale, decay_symm β s R 0 f g,
    decay_scale, decay_symm β s R 0 f, decay_scale] at h
  change 2*(n : ℝ)*(t/n * decay β s R 0 g f) ≤
    energy β g - lagForm β s R n g g +
    (n : ℝ)^2 * energy β ((t/(n : ℝ)) • defect M β s R f) +
    (n : ℝ)*(t/n*(t/n * decay β s R 0 f f)) at h
  rw [energy_scale] at h
  field_simp at h ⊢
  linarith only [h]

end Path

/-! ## From the actual trial to the terminal loss -/

theorem defect_cube (M : ℕ) [NeZero M] (β : ℝ) (hs : evenSite s r) (hr : 1 ≤ r) :
    defect M β s R (cubeMean M β r) = charge M β s R r := by
  have hp : fixedBy (pinned M s R 0) (cubeMean M β r) :=
    layer_fixed β hr fun e he ↦ retained_even hs e (by omega) (by omega)
  rw [defect_apply, bath_apply, charge, noise, map_sub, draw_fixes β hp]

theorem row_defect (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ}
    (hi : IsRow s R I) (z : ℕ → ℝ) :
    defect M β s R (trial M β I z) = row M β s R I z := by
  rw [trial, map_sum, row]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hs,h,_⟩ := hi r hr
  rw [map_smul, defect_cube M β hs (by omega)]

theorem row_dot_cube (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ}
    (hi : IsRow s R I) (z : ℕ → ℝ) (hr : r ∈ I) :
    dot β (row M β s R I z) (cubeMean M β r) = z r * cost M β s R r := by
  rw [row, dot_sum, Finset.sum_eq_single_of_mem r hr]
  · obtain ⟨hs,h,_⟩ := hi r hr
    rw [left_scale, cost_diag M β hs (by omega)]
  intro a ha hne
  rw [left_scale, separated_charge M β (hi a ha).1 (hi a ha).2.1
    (hi r hr).1 (hi r hr).2.1 hne.symm, mul_zero]

theorem trial_price (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ}
    (hi : IsRow s R I) (z : ℕ → ℝ) :
    decay β s R 0 (trial M β I z) (trial M β I z) = penalty M β s R I z := by
  rw [← lag_defect, lagForm, path_zero, row_defect M β hi, symmetry, trial, sum_dot, penalty]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [right_scale, row_dot_cube M β hi z hr]
  ring

/-- The inner input supplied to the trial must be retained and depend
only on the inner side of each tested collar. -/
def InnerInput (s R : ℕ) (I : Finset ℕ) (u : Obs M) : Prop :=
  fixedBy (pinned M s R 0) u ∧ ∀ r ∈ I, inside r u

theorem inner_charge (β : ℝ) {I : Finset ℕ} (hi : IsRow s R I)
    {u : Obs M} (hu : InnerInput s R I u) (hr : r ∈ I) :
    dot β (charge M β s R r) u = 0 := by
  obtain ⟨hs,h,_⟩ := hi r hr
  have hw : fixedBy (window M r R) u := by
    intro U V he
    apply hu.2 r hr
    intro e hl
    exact he e fun hw ↦ (not_lt.mpr hl) hw.1
  rw [charge, swap_draw, draw_fixes β hu.1, noise, odd_window β hs (by omega) h]
  exact residual_orthogonal β hw _

def predictor (β : ℝ) (I : Finset ℕ) (u : Obs M) :=
  u - trial M β I (fun _ ↦ (I.card : ℝ)⁻¹)

theorem forcing (β : ℝ) {I : Finset ℕ} (hi : IsRow s R I)
    {u : Obs M} (hu : InnerInput s R I u) (z : ℕ → ℝ) :
    decay β s R 0 (predictor β I u) (trial M β I z) =
      -((I.card : ℝ)⁻¹ * load M β s R I z) := by
  have hz : dot β (row M β s R I z) u = 0 := by
    rw [row, dot_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [left_scale, inner_charge β hi hu hr, mul_zero]
  rw [← lag_defect, lagForm, path_zero, row_defect M β hi, symmetry, predictor,
    right_sub, hz, zero_sub, trial, sum_dot, load, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [right_scale, row_dot_cube M β hi z hr]

theorem predictor_noise (β : ℝ) {I : Finset ℕ} (hi : IsRow s R I)
    {u : Obs M} (hu : InnerInput s R I u) :
    decay β s R 0 (predictor β I u) (predictor β I u) =
      decay β s R 0 u u + ((I.card : ℝ)⁻¹)^2 * (∑ r ∈ I, cost M β s R r) := by
  let w : ℕ → ℝ := fun _ ↦ (I.card : ℝ)⁻¹
  have hz : decay β s R 0 u (trial M β I w) = 0 := by
    rw [← lag_defect, lagForm, path_zero, row_defect M β hi, symmetry, row, dot_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [left_scale, inner_charge β hi hu hr, mul_zero]
  have hp : penalty M β s R I w = ((I.card : ℝ)⁻¹)^2 * ∑ r ∈ I, cost M β s R r := by
    rw [Finset.mul_sum]
    rfl
  change decay β s R 0 (u - trial M β I w) (u - trial M β I w) = _
  rw [decay_sub, decay_symm β s R 0 u, decay_symm β s R 0 (trial M β I w),
    decay_sub, decay_sub, decay_symm β s R 0 (trial M β I w) u,
    hz, trial_price M β hi, hp]
  ring

/-- Actual two-head loss. Each head takes t cycles from the shared field. -/
def twoLoss (β : ℝ) (s R t : ℕ) (g : Obs M) :=
  energy β g - energy β (path M β s R t g)

theorem twoLoss_eq (β : ℝ) (s R t : ℕ) (g : Obs M) :
    twoLoss β s R t g = energy β g - lagForm β s R (t+t) g g := by
  rw [twoLoss, lagForm, ← heads]
  rfl

theorem twoLoss_upper (β : ℝ) (s R t : ℕ) (g : Obs M) :
    twoLoss β s R t g ≤ (2*(t : ℝ)) * decay β s R 0 g g := by
  rw [twoLoss_eq, two_mul, ← Nat.cast_add]
  exact time_upper β s R _ g

/-- The denominator in equation (16) at t cycles on each head. -/
theorem two_head_certificate (β : ℝ) {I : Finset ℕ} (hi : IsRow s R I)
    {u : Obs M} (hu : InnerInput s R I u) (z : ℕ → ℝ) {t : ℕ} (ht : 0 < t) :
    ((I.card : ℝ)⁻¹ * load M β s R I z)^2 ≤
    twoLoss β s R t (predictor β I u) * formCost M β s R I z (2*(t : ℝ))⁻¹ := by
  have H := signed_test β s R (t+t) (by omega) (predictor β I u) (trial M β I z)
  rw [forcing β hi hu, neg_sq, row_defect M β hi z, trial_price M β hi z, Nat.cast_add,
    ← two_mul (t : ℝ)] at H
  rw [twoLoss_eq]
  exact H

/-- A normalized trial paying A V/K² proves V ≤ 2 A t times the
one-step energy. No inference of the trial budget is made. -/
theorem relaxation_of_budget (β : ℝ) {I : Finset ℕ} (hi : IsRow s R I)
    (hI : 0 < I.card) {u : Obs M} (hu : InnerInput s R I u)
    (z : ℕ → ℝ) {t : ℕ} (ht : 0 < t) {A : ℝ} (hA : 0 ≤ A)
    (hload : load M β s R I z = energy β (predictor β I u))
    (hpay : formCost M β s R I z (2 * (t : ℝ))⁻¹ ≤
      A * energy β (predictor β I u) * ((I.card : ℝ)⁻¹) ^ 2) :
    energy β (predictor β I u) ≤ A * (2*(t : ℝ) * decay β s R 0 (predictor β I u)
      (predictor β I u)) := by
  let g := predictor β I u
  have h := two_head_certificate β hi hu z ht
  rw [hload, mul_pow] at h
  have hz : 0 ≤ formCost M β s R I z (2*(t : ℝ))⁻¹ := by
    refine add_nonneg (energy_nonneg β _) (mul_nonneg (by positivity) ?_)
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (sq_nonneg _) (energy_nonneg β _)
  have hy : 0 ≤ 2*(t : ℝ) * decay β s R 0 g g :=
    mul_nonneg (by positivity) (decay_pos β s R _ _)
  rcases (energy_nonneg β g).eq_or_lt with he|he
  · exact he.ge.trans (mul_nonneg hA hy)
  have hv := h.trans (mul_le_mul (twoLoss_upper β s R t g) hpay hz hy)
  have hc : (0 : ℝ) < I.card := by exact_mod_cast hI
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos (inv_pos.mpr hc)) he)
  change ((I.card : ℝ)⁻¹)^2 * energy β g ^ 2 ≤
    2*(t : ℝ)*decay β s R 0 g g *
      (A * energy β g * ((I.card : ℝ)⁻¹)^2) at hv
  change _ * energy β g ≤ _ * (A * (2*(t : ℝ) * decay β s R 0 g g))
  linarith only [hv]

/-! ## Full two-layer records and the tridiagonal energy -/

def edge (M : ℕ) [NeZero M] (β : ℝ) (s R r : ℕ) := inc M β s R r (r+4)

theorem hidden_cube (β : ℝ) (hs : evenSite s r) (hr : 1 ≤ r)
    (hR : 1 ≤ R) (ha : a ≤ min r R) :
    draw β (hidden M s R r) (cubeMean M β a) = cubeMean M β (min r R) := by
  apply redraw_cube β ha (by omega)
  · exact fun _ h ↦ Or.inr ⟨by omega, by omega⟩
  intro e he hp
  rcases hp with hp|hp
  · by_cases h : r ≤ R
    · exact retained_even hs e (by omega) (by omega) hp
    have := hp.2
    omega
  omega

theorem record_cube (β : ℝ) (hs : evenSite s r) (hr : 1 ≤ r) (hrR : r ≤ R)
    (ha : a ≤ r) :
    edge M β s R r (cubeMean M β a) =
    cubeMean M β r - cubeMean M β (min (r+4) R) := by
  rw [edge, inc_apply, hidden_cube β hs hr (by omega : 1 ≤ R) (by omega : a ≤ min r R),
    hidden_cube β (next_site hs) (by omega) (by omega : 1 ≤ R) (by omega : a ≤ min (r+4) R),
    min_eq_left hrR]

theorem record_next_cube (β : ℝ) (hs : evenSite s r) :
    edge M β s R r (cubeMean M β (r+4)) = 0 := by
  have hf : fixedBy (hidden M s R (r+4)) (cubeMean M β (r+4)) :=
    layer_fixed β (by omega) (hidden_layer (next_site hs) le_rfl (by omega))
  rw [edge, inc_apply, draw_fixes β (fewer_links (hidden_mono (by omega : r ≤ r+4)) hf),
    draw_fixes β hf, sub_self]

theorem noise_far (β : ℝ) (ha : evenSite s a) (hsa : s < a) (hb : b < a) :
    fixedBy (ballLinkPred M b 0) (noise M β s R a) := by
  have hfixed : fixedBy (ballLinkPred M b 0) (cubeMean M β a) := by
    apply layer_fixed β (by omega)
    intro e he
    change ¬rad M e ≤ b
    omega
  intro U V huv
  exact congrArg₂ (· - ·) (hfixed U V huv) (odd_far β ha hsa hb U V huv)

theorem other_edge (β : ℝ) (hr : evenSite s r) (ha : evenSite s a) (hsa : s < a)
    (hne : a ≠ r) (hne' : a ≠ r + 4) :
    edge M β s R r (charge M β s R a) = 0 := by
  have h : a+2 ≤ r ∨ r+4+1 < a := by
    obtain ⟨k,hk⟩ := hr
    obtain ⟨l,hl⟩ := ha
    omega
  rcases h with h|h
  · rw [edge, inc_apply, earlier_erased β ha hsa h, earlier_erased β ha hsa (by omega), sub_self]
  rw [edge, charge, inc_even]
  apply inc_away β (by omega) _ (noise_far β ha hsa h)
  intro e he hp
  exact hidden_layer (next_site hr) le_rfl (by omega) e he
    (hidden_mono (by omega : r ≤ r+4) e hp)

/-- The zero extension retains both endpoint contributions. -/
def atSite (I : Finset ℕ) (z : ℕ → ℝ) (r : ℕ) : ℝ := if r ∈ I then z r else 0

omit [NeZero M] in
theorem delta_sum (I : Finset ℕ) (z : ℕ → ℝ) (f : ℕ → Obs M) (r : ℕ) :
    (∑ a ∈ I, if a = r then z a • f a else 0) = atSite I z r • f r := by
  by_cases hr : r ∈ I <;> simp [atSite, hr]

theorem edge_row (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ}
    (hi : IsRow s R I) (z : ℕ → ℝ) (hr : evenSite s r) :
    edge M β s R r (row M β s R I z) =
    atSite I z r • edge M β s R r (charge M β s R r) +
    atSite I z (r+4) • edge M β s R r (charge M β s R (r+4)) := by
  let f := fun a ↦ edge M β s R r (charge M β s R a)
  change edge M β s R r (row M β s R I z) =
    atSite I z r • f r + atSite I z (r+4) • f (r+4)
  rw [row, map_sum, ← delta_sum I z f r, ← delta_sum I z f (r+4), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [map_smul]
  change z a • f a = _
  by_cases he : a = r
  · rw [ite_eq_left he, ite_eq_right (by omega : a ≠ r+4), add_zero]
  by_cases hn : a = r+4
  · rw [ite_eq_right he, ite_eq_left hn, zero_add]
  rw [ite_eq_right he, ite_eq_right hn, show f a = 0 from
    other_edge β hr (hi a ha).1 (hi a ha).2.1 he hn, smul_zero, add_zero]

def response (M : ℕ) [NeZero M] (β : ℝ) (s R r a : ℕ) :=
  edge M β s R r (draw β (pinned M s R 1) (cubeMean M β a))

def jump (M : ℕ) [NeZero M] (β : ℝ) (R r : ℕ) :=
  cubeMean M β r - cubeMean M β (min (r+4) R)

/-- The assembled two responses in (13). -/
theorem edge_signed (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ}
    (hi : IsRow s R I) (z : ℕ → ℝ) (hs : evenSite s r) (hr : 1 ≤ r) (hrR : r ≤ R) :
    edge M β s R r (row M β s R I z) =
      atSite I z r • (jump M β R r - response M β s R r r) -
      atSite I z (r+4) • response M β s R r (r+4) := by
  have hp (a : ℕ) : edge M β s R r (charge M β s R a) =
      edge M β s R r (cubeMean M β a) - response M β s R r a := by
    rw [edge, charge, inc_even, noise, map_sub]
    rfl
  rw [edge_row M β hi z hs, hp, hp, record_cube β hs hr hrR le_rfl,
    record_next_cube β hs, zero_sub, smul_neg, ← sub_eq_add_neg]
  rfl

/-- With the earlier odd posterior subtracted, the second charge enters
the interaction with a minus sign. -/
theorem edge_cross (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ}
    (hi : IsRow s R I) (z : ℕ → ℝ) (hs : evenSite s r) (hr : 1 ≤ r) (hrR : r ≤ R) :
    let f := jump M β R r - response M β s R r r
    let g := response M β s R r (r+4)
    let x := atSite I z r
    let y := atSite I z (r+4)
    energy β (edge M β s R r (row M β s R I z)) =
      x^2 * energy β f + y^2 * energy β g - 2*x*y*dot β f g := by
  intro f g x y
  rw [edge_signed M β hi z hs hr hrR, energy_sub, energy_scale, energy_scale,
    left_scale, right_scale]
  change x^2 * energy β f + y^2 * energy β g - 2*(x*(y*dot β f g)) = _
  ring

theorem record_energy (β : ℝ) (s R a n : ℕ) (f : Obs M) :
    energy β (inc M β s R a (a+4*n) f) =
      ∑ j ∈ Finset.range n, energy β (edge M β s R (a+4*j) f) := by
  induction n with
  | zero => simp [inc_apply, energy_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, split_energy β (by omega : a ≤ a+4*n)
      (by omega : a+4*n ≤ a+4*(n+1)), ih, show a+4*(n+1) = a+4*n+4 by omega]
    rfl

theorem start_charge (β : ℝ) (ha : evenSite s a) (hr : evenSite s r) (har : a + 1 < r) :
    draw β (hidden M s R a) (charge M β s R r) = charge M β s R r := by
  have hsr : s < r := by obtain ⟨k,hk⟩ := ha; omega
  have hf := noise_far (M := M) (R := R) β hr hsr har
  have sep : ∀ e : Link, rad M e = a+1 → ¬pinned M s R 0 e :=
    fun e he ↦ retained_even ha e (by omega) (by omega)
  apply draw_fixes
  refine fewer_links ?_ (join_fixed (reads_draw β (pinned M s R 0) (noise M β s R r))
    (outside_draw β hf sep))
  exact fun _ h ↦ h.imp_right And.left

theorem end_charge (β : ℝ) (hr : evenSite s r) (hsr : s < r) (hR : R ≤ b) :
    draw β (hidden M s R b) (charge M β s R r) = 0 := by
  have hsub : ∀ e : Link, window M r R e → hidden M s R b e :=
    fun _ he ↦ Or.inr ⟨he.2.2.trans hR, he.2.2⟩
  rw [charge, absorb_left β (D := pinned M s R 0)
    (E := hidden M s R b) (fun _ h ↦ Or.inl h), noise, map_sub,
    odd_window β hr (by omega) hsr, absorb_left β hsub, sub_self]

/-- Start at d-4 and include the last truncated record. This identity
holds even for a sparse collection of tested radii. -/
theorem row_energy (M : ℕ) [NeZero M] (β : ℝ) {I : Finset ℕ}
    (hi : IsRow s R I) (z : ℕ → ℝ) (ha : evenSite s a) (hmin : ∀ r ∈ I, a + 1 < r)
    {n : ℕ} (hmax : R ≤ a + 4 * n) :
    energy β (row M β s R I z) =
      ∑ j ∈ Finset.range n, energy β (edge M β s R (a+4*j) (row M β s R I z)) := by
  rw [← record_energy]
  have h₁ : draw β (hidden M s R a) (row M β s R I z) = row M β s R I z := by
    rw [row, map_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [map_smul, start_charge β ha (hi r hr).1 (hmin r hr)]
  have h₂ : draw β (hidden M s R (a+4*n)) (row M β s R I z) = 0 := by
    rw [row, map_sum]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [map_smul, end_charge β (hi r hr).1 (hi r hr).2.1 hmax, smul_zero]
  rw [inc_apply, h₁, h₂, sub_zero]

/-! ## The schedule and the inner support of the actual polynomial -/

def depth (m R : ℕ) := (R/2 - m)/4
def first (m R : ℕ) := m + 4 * depth m R + 4
def count (m R : ℕ) := 1 + (R - first m R)/4
def cuts (m R : ℕ) := (Finset.range (count m R)).image (fun i ↦ first m R + 4*i)

theorem count_cuts (m R : ℕ) : (cuts m R).card = count m R := by
  have h : Function.Injective (fun i : ℕ ↦ first m R + 4*i) := by
    intro i j h
    dsimp only at h
    omega
  rw [cuts, Finset.card_image_of_injective _ h, Finset.card_range]

theorem cuts_pos (m R : ℕ) : 0 < (cuts m R).card := by
  rw [count_cuts, count]
  omega

theorem first_bounds {m : ℕ} (hm : m ≤ R / 2) (hR : 8 ≤ R) :
    R/2 < first m R ∧ first m R ≤ R/2 + 4 ∧ first m R ≤ R ∧
      R ≤ first m R - 4 + 4 * (count m R + 1) := by
  unfold count first depth
  omega

theorem cuts_row {m : ℕ} (hs : evenSite s m) (hm : m ≤ R / 2) (hR : 8 ≤ R) :
    IsRow s R (cuts m R) := by
  intro r hr
  obtain ⟨k,hk⟩ := hs
  have hb := first_bounds hm hR
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  rw [Finset.mem_range, count] at hi
  unfold first at *
  exact ⟨⟨k + depth m R + 1 + i, by omega⟩, by omega, by omega⟩

theorem cuts_energy (M : ℕ) [NeZero M] (β : ℝ) {m : ℕ} (hs : evenSite s m)
    (hm : m ≤ R / 2) (hR : 8 ≤ R) (z : ℕ → ℝ) :
    energy β (row M β s R (cuts m R) z) =
      ∑ j ∈ Finset.range (count m R + 1),
        energy β (edge M β s R (first m R - 4 + 4*j) (row M β s R (cuts m R) z)) := by
  refine row_energy M β (cuts_row hs hm hR) z ?_ ?_ (first_bounds hm hR).2.2.2
  · obtain ⟨k,hk⟩ := hs
    exact ⟨k + depth m R, by unfold first; omega⟩
  intro r hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
  unfold first
  omega

theorem terminal_zero (M : ℕ) [NeZero M] (β : ℝ) (s : ℕ) (hr : 1 ≤ r) (hc : R ≤ r) :
    charge M β s R r = 0 ∧ cost M β s R r = 0 := by
  have hf : fixedBy (pinned M s R 1) (cubeMean M β r) := by
    apply layer_fixed β hr
    intro e he hd
    have := hd.2
    omega
  rw [charge, cost, noise, draw_fixes β hf, sub_self, map_zero, energy_zero]
  exact ⟨rfl,rfl⟩

theorem draw_inside (β : ℝ) {D : Link → Prop} {f : Obs M} (hs : separator D a)
    (hf : inside a f) : inside (a+2) (draw β D f) := by
  have hx : fixedBy D (draw β (clipped D a) f) := clip_fixed β hs hf
  rw [local_draw β (fun _ he ↦ he.1) hx]
  intro U V he
  exact localized β D hf U V fun e h _ ↦ he e h

theorem bath_inside (β : ℝ) (hr : evenSite s r) {f : Obs M}
    (he : fixedBy (pinned M s R 0) f) (hf : inside (r + 2) f) :
    inside (r+4+2) (bath M β s R f) := by
  have h₁ : separator (pinned M s R 1) (r+2) :=
    fun e hl hu ↦ retained_odd hr e hl hu
  have h₂ : separator (pinned M s R 0) (r+4) :=
    fun e hl hu ↦ retained_even (next_site hr) e hl hu
  rw [bath_apply, draw_fixes β he]
  exact draw_inside β h₂ (draw_inside β h₁ hf)

theorem input_path (M : ℕ) [NeZero M] (β : ℝ) {m : ℕ} (hs : evenSite s m)
    (hm : 1 ≤ m) (n : ℕ) :
    fixedBy (pinned M s R 0) (path M β s R n (cubeMean M β m)) ∧
    inside (m+4*n+2) (path M β s R n (cubeMean M β m)) := by
  induction n with
  | zero =>
    rw [path_zero]
    refine ⟨layer_fixed β hm (fun e h ↦ retained_even hs e (by omega) (by omega)), ?_⟩
    intro U V he
    exact one_layer β hm U V fun e h ↦ he e (by change rad M e ≤ _; omega)
  | succ n ih =>
    have ha : evenSite s (m+4*n) := by
      obtain ⟨k,hk⟩ := hs
      exact ⟨k+n,by omega⟩
    rw [path_step_left, show m+4*(n+1)+2=m+4*n+4+2 by omega]
    refine ⟨?_, bath_inside β ha ih.1 ih.2⟩
    rw [bath_apply]
    exact reads_draw β _ _

/-- Real signed coefficients in powers of the actual cycle. -/
def filtered (M : ℕ) [NeZero M] (β : ℝ) (s R m a : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ Finset.range (depth m R + 1), w i • path M β s R i (cubeMean M β a)

theorem filtered_input (M : ℕ) [NeZero M] (β : ℝ) {m : ℕ} (hs : evenSite s a)
    (ha : 1 ≤ a) (ham : a ≤ m) (w : ℕ → ℝ) :
    InnerInput s R (cuts m R) (filtered M β s R m a w) := by
  have hin (U V : Link4D (cube4 M) → SU2Group)
      (h : ∀ i ∈ Finset.range (depth m R + 1),
        path M β s R i (cubeMean M β a) U = path M β s R i (cubeMean M β a) V) :
      filtered M β s R m a w U = filtered M β s R m a w V := by
    simp only [filtered, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [h i hi]
  constructor
  · intro U V he
    exact hin U V fun i _ ↦ (input_path M β hs ha i).1 U V he
  intro r hr U V he
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hr
  apply hin
  intro i hi
  rw [Finset.mem_range] at hi
  apply (input_path M β hs ha i).2
  intro e hd
  apply he
  unfold first
  omega

/-- The paper's time, cuts and the two possible inner starts. Here a
may be s or m, or any intermediate even start. -/
theorem physical_test (M : ℕ) [NeZero M] (β : ℝ) {m : ℕ}
    (hs : evenSite s m) (ha : evenSite s a) (ha₁ : 1 ≤ a) (ham : a ≤ m)
    (hm : m ≤ R / 2) (hR : 8 ≤ R) (w z : ℕ → ℝ) :
    let I := cuts m R
    let g := predictor β I (filtered M β s R m a w)
    (((count m R : ℕ) : ℝ)⁻¹ * load M β s R I z)^2 ≤
      twoLoss β s R (R^2) g * formCost M β s R I z (2*((R^2 : ℕ) : ℝ))⁻¹ := by
  intro I g
  rw [← count_cuts]
  exact two_head_certificate β (cuts_row hs hm hR)
    (filtered_input M β ha ha₁ ham w) z (by positivity)

end

end Aperanton.SignedPosteriorErrorsOnATwoLayerWilsonCollar4D
