/-
Copyright (c) 2026 Edwin Boston III. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edwin Boston III
-/
import Aperanton.FifteenDoublesOfABoxAndTheBarOneTenth4D

/-!
# The second mirror of the crossed box, and the endless world of one cold box
(`Aperanton.SecondMirrorOfTheCrossedBoxAndTheEndlessWorld4D`)

Of the fifteen crossings of two copies of a box, the one through the wall of the time and the wall
of the length at once has a mirror that the straight box lacks: the exchange of time and length. On
the straight box this exchange leaves the places of its second wall not where they are
(`Anaklasis.second_set_moved`), and Wilson's weight is not positive in it. On the crossed box the
second wall is there: it is the diagonal of the second copy (`crossedDiagonal`). And a cold box
cannot tell how it is glued. So the endless world of a cold box has both mirrors, and a world with
both mirrors has a cone of light and is round.

## What it proves

1. **A mirror for links** (`LinkMirror.integral_act_mul`, `LinkMirror.square_nonneg`,
   `LinkMirror.cauchy`). What looks only at one side of a mirror, times its image, has a mean that
   is a square.
2. **The seam cannot be seen** (`seam_unseen`, `crossing_unseen`). For every compact group, every
   continuous unitary representation, every `β` and every size: two copies of a box, crossed in any
   way through the walls of their sides, and the same two copies crossed through the wall of the
   time as well, show the same means of what looks only at half of the strokes, up to
   `B (√(2 D) + D)`. `1 - D` is the total of the second in units of the first.
3. **A cold box cannot tell how it is glued** (`two_gluings`, `crossing_and_kept`,
   `cold_box_cannot_tell`). In the number of the library: if `swapDefect4D` of the box is `A` and at
   most `1/10`, the difference is at most `9/5 · B · √A`.
4. **The second mirror** (`Diagonal.positive`, `crossedDiagonal`, `second_mirror`). For every
   compact group and every `β ≥ 0`, Wilson's weight on the crossed box is positive in the mirror
   that exchanges time and length, at every size. The straight box has this mirror up to
   `9/5 · b² · √A` (`second_mirror_of_straight`, `second_mirror_of_cold_box`).
5. **One cold box settles the endless world** (`levels_each`, `lost_on_the_way`, `double_side`,
   `one_rung`, `endless_world`, `no_direction_is_time`, `endless_second_mirror`). From one box of an
   even side with `A ≤ 1/10`: the means of all that lies in a corner of the lattice settle down
   along the doublings, the crossed boxes settle down at the same values, the limit is the same when
   the four directions are exchanged in any way, and it has the second mirror exactly.
6. **Nothing outruns the light** (`momentum_le_energy`, `nothing_outruns_light`). A function of time
   and length that is a sum over levels in the mirror of the time and in the mirror an eighth of the
   circle from it, and that a quarter turn and left and right leave as it is, has no level with more
   momentum than energy.
7. **The round world** (`round_of_levels`, `round_of_two_mirrors`, `eighth_power_is_the_edge`). If
   such a function rises towards the origin more slowly than the eighth power of the distance, it
   depends on the distance alone. At the eighth power itself this is false: the wave of eight arms
   `cos (8 a) / r ^ 8` has both mirrors, the quarter turn and left and right, and is not round.
8. **The open step in its smallest form** (`cold_beyond_every_bound_of_steps`). From one box at the
   bar `1/10`: if a step of one fixed length along the dial, with the box doubled, never adds more
   than `1/38` to what is kept, there are cold boxes beyond every bound.

## What it does not prove

* That any box is cold at a large setting. Points 3 and 5 take one cold box, point 8 a step of one
  fixed length; neither is shown here.
* That a function which is positive in a mirror is a sum over levels. This is a theorem of analysis
  (Bernstein, Widder, Bochner; in this use Osterwalder and Schrader). `Levels` is the hypothesis in
  that form.
* That functions of three and more points are round. Points 6 and 7 are about functions of one
  separation.
* The four-dimensional continuum Yang–Mills mass gap is not proved.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Finset

namespace Aperanton.SecondMirror4D

open Aperanton.LatticeGaugeModel4D Aperanton.FifteenDoubles4D

noncomputable section

/-! ## A mirror for links -/

section Links

variable {E : Type*}

/-- **A MIRROR FOR LINKS.** `im e` is the link that is seen where `e` is, `flip e` says that it is
read backwards, `pos e` that `e` lies before the mirror. A link lies in the mirror and is its own
image, or it lies before the mirror and its image behind, or the other way round. -/
structure LinkMirror (E : Type*) where
  im : E → E
  flip : E → Prop
  pos : E → Prop
  im_im : ∀ e, im (im e) = e
  flip_im : ∀ e, flip (im e) ↔ flip e
  lies : ∀ e, (im e = e ∧ ¬ flip e ∧ ¬ pos e) ∨ (pos e ∧ ¬ pos (im e)) ∨ (¬ pos e ∧ pos (im e))

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

open Classical in
/-- the field as it is seen in the mirror -/
def LinkMirror.act {G : Type*} [Group G] (m : LinkMirror E) (U : E → G) : E → G := fun e ↦
  if m.flip e then (U (m.im e))⁻¹ else U (m.im e)

/-- `F` looks only at links before the mirror and in it. -/
def LinkMirror.Sees {G : Type*} (m : LinkMirror E) (F : (E → G) → ℝ) : Prop :=
  ∀ U V : E → G, (∀ e, m.pos e ∨ m.im e = e → U e = V e) → F U = F V

open Classical in
/-- `U`, with the links before the mirror taken from `V` -/
def LinkMirror.mix {G : Type*} (m : LinkMirror E) (U V : E → G) : E → G := fun e ↦
  if m.pos e then V e else U e

open Classical in
/-- One field out of three: in the mirror the first, before it the second, behind it the image of
the third. -/
def LinkMirror.join {G : Type*} [Group G] (m : LinkMirror E)
    (p : (E → G) × ((E → G) × (E → G))) : E → G := fun e ↦
  if m.pos e then p.2.1 e
  else if m.pos (m.im e) then (if m.flip e then (p.2.2 (m.im e))⁻¹ else p.2.2 (m.im e))
  else p.1 e

lemma LinkMirror.fixed_not_pos (m : LinkMirror E) {e : E} (h : m.im e = e) : ¬ m.pos e := by
  rcases m.lies e with h1 | h1 | h1
  · exact h1.2.2
  · intro _; exact h1.2 (by rw [h]; exact h1.1)
  · exact h1.1

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G] in
lemma LinkMirror.act_act (m : LinkMirror E) (U : E → G) : m.act (m.act U) = U := by
  funext e
  unfold LinkMirror.act
  by_cases h : m.flip e
  · have h' : m.flip (m.im e) := (m.flip_im e).mpr h
    simp [h, h', m.im_im]
  · have h' : ¬ m.flip (m.im e) := fun h1 ↦ h ((m.flip_im e).mp h1)
    simp [h, h', m.im_im]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G] in
/-- What looks only at this side sees, in the joined field, the first and the second. -/
lemma LinkMirror.sees_join (m : LinkMirror E) {H : (E → G) → ℝ} (hH : m.Sees H)
    (p : (E → G) × ((E → G) × (E → G))) : H (m.join p) = H (m.mix p.1 p.2.1) := by
  refine hH _ _ fun e he ↦ ?_
  unfold LinkMirror.join LinkMirror.mix
  rcases he with he | he
  · simp [he]
  · have h1 := m.fixed_not_pos he
    have h2 : ¬ m.pos (m.im e) := by rw [he]; exact h1
    simp [h1, h2]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace G] in
/-- In the mirror it sees the first and the third. -/
lemma LinkMirror.sees_act_join (m : LinkMirror E) {H : (E → G) → ℝ} (hH : m.Sees H)
    (p : (E → G) × ((E → G) × (E → G))) : H (m.act (m.join p)) = H (m.mix p.1 p.2.2) := by
  refine hH _ _ fun e he ↦ ?_
  unfold LinkMirror.act LinkMirror.join LinkMirror.mix
  rcases he with he | he
  · have h1 : ¬ m.pos (m.im e) := by
      rcases m.lies e with h | h | h
      · exact absurd he h.2.2
      · exact h.2
      · exact absurd he h.1
    have h2 := m.flip_im e
    by_cases hf : m.flip e
    · simp [he, h1, m.im_im, hf, h2.mpr hf]
    · have h3 : ¬ m.flip (m.im e) := fun h ↦ hf (h2.mp h)
      simp [he, h1, m.im_im, hf, h3]
  · have h1 := m.fixed_not_pos he
    have h3 : ¬ m.flip e := by
      rcases m.lies e with h | h | h
      · exact h.2.1
      · exact absurd h.1 h1
      · exact absurd h.2 (by rw [he]; exact h1)
    simp [he, h1, h3]

variable [Fintype E]

omit [T2Space G] [SecondCountableTopology G] in
/-- the joined field is a field with every link free -/
lemma LinkMirror.measurePreserving_join (m : LinkMirror E) :
    MeasurePreserving (m.join (G := G))
      ((Measure.pi fun _ : E ↦ probHaar G).prod
        ((Measure.pi fun _ : E ↦ probHaar G).prod (Measure.pi fun _ : E ↦ probHaar G)))
      (Measure.pi fun _ : E ↦ probHaar G) := by
  classical
  have hmeas : Measurable (m.join (G := G)) := by
    refine Measurable.of_eval fun e ↦ ?_
    unfold LinkMirror.join
    split_ifs
    · exact (measurable_pi_apply e).comp (measurable_fst.comp measurable_snd)
    · exact ((measurable_pi_apply (m.im e)).comp (measurable_snd.comp measurable_snd)).inv
    · exact (measurable_pi_apply (m.im e)).comp (measurable_snd.comp measurable_snd)
    · exact (measurable_pi_apply e).comp measurable_fst
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let A : E → Set G := fun e ↦
    if m.pos e then Set.univ else if m.pos (m.im e) then Set.univ else s e
  let B : E → Set G := fun e ↦ if m.pos e then s e else Set.univ
  let C : E → Set G := fun e ↦
    if m.pos e then (if m.flip e then (s (m.im e))⁻¹ else s (m.im e)) else Set.univ
  have hpre : m.join (G := G) ⁻¹' Set.univ.pi s
      = (Set.univ.pi A) ×ˢ ((Set.univ.pi B) ×ˢ (Set.univ.pi C)) := by
    ext ⟨U, V, W⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
      · by_cases h1 : m.pos e
        · simp [A, h1]
        · by_cases h2 : m.pos (m.im e)
          · simp [A, h1, h2]
          · have := h e
            simpa [LinkMirror.join, A, h1, h2] using this
      · by_cases h1 : m.pos e
        · have := h e
          simpa [LinkMirror.join, B, h1] using this
        · simp [B, h1]
      · by_cases h1 : m.pos e
        · have h2 : ¬ m.pos (m.im e) := by
            rcases m.lies e with h | h | h
            · exact absurd h1 h.2.2
            · exact h.2
            · exact absurd h1 h.1
          have := h (m.im e)
          by_cases hf : m.flip e
          · have hf' := (m.flip_im e).mpr hf
            simpa [LinkMirror.join, C, h1, h2, m.im_im, hf, hf'] using this
          · have hf' : ¬ m.flip (m.im e) := fun h ↦ hf ((m.flip_im e).mp h)
            simpa [LinkMirror.join, C, h1, h2, m.im_im, hf, hf'] using this
        · simp [C, h1]
    · rintro ⟨hA, hB, hC⟩ e
      unfold LinkMirror.join
      by_cases h1 : m.pos e
      · have := hB e
        simpa [B, h1] using this
      · by_cases h2 : m.pos (m.im e)
        · have := hC (m.im e)
          by_cases hf : m.flip e
          · have hf' := (m.flip_im e).mpr hf
            simpa [C, h1, h2, m.im_im, hf, hf'] using this
          · have hf' : ¬ m.flip (m.im e) := fun h ↦ hf ((m.flip_im e).mp h)
            simpa [C, h1, h2, m.im_im, hf, hf'] using this
        · have := hA e
          simpa [A, h1, h2] using this
  rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have hC : ∏ e, probHaar G (C e) = ∏ e, (if m.pos (m.im e) then probHaar G (s e) else 1) := by
    let σ : E ≃ E := ⟨m.im, m.im, m.im_im, m.im_im⟩
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    change probHaar G (C (m.im e)) = _
    by_cases h1 : m.pos (m.im e)
    · by_cases hf : m.flip (m.im e)
      · simp only [C, h1, hf, ite_true, m.im_im]
        exact Measure.measure_inv _ _
      · simp only [C, h1, hf, ite_true, ite_false, m.im_im]
    · simp only [C, h1, ite_false, measure_univ]
  rw [hC, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rcases m.lies e with ⟨h1, _, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h4 : ¬ m.pos (m.im e) := by rw [h1]; exact h3
    simp [A, B, h3, h4]
  · simp [A, B, h1, h2]
  · simp [A, B, h1, h2]

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [Fintype E] in
lemma LinkMirror.continuous_act (m : LinkMirror E) : Continuous (m.act (G := G)) := by
  classical
  refine continuous_pi fun e ↦ ?_
  unfold LinkMirror.act
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [Fintype E] [Group G] [IsTopologicalGroup G] in
lemma LinkMirror.continuous_mix (m : LinkMirror E) :
    Continuous fun p : (E → G) × (E → G) ↦ m.mix p.1 p.2 := by
  classical
  refine continuous_pi fun e ↦ ?_
  unfold LinkMirror.mix
  split_ifs
  · exact (continuous_apply _).comp continuous_snd
  · exact (continuous_apply _).comp continuous_fst

omit [T2Space G] in
/-- **THE MIRROR MAKES A SQUARE.** Two functions that look only at this side, one of them read in
the mirror: the mean of the product is the mean, over what lies in the mirror, of the product of
their two means. -/
theorem LinkMirror.integral_act_mul (m : LinkMirror E) {F H : (E → G) → ℝ} (hF : Continuous F)
    (hH : Continuous H) (sF : m.Sees F) (sH : m.Sees H) :
    ∫ U, F (m.act U) * H U ∂(Measure.pi fun _ : E ↦ probHaar G)
      = ∫ U, (∫ V, F (m.mix U V) ∂(Measure.pi fun _ : E ↦ probHaar G))
          * (∫ V, H (m.mix U V) ∂(Measure.pi fun _ : E ↦ probHaar G))
          ∂(Measure.pi fun _ : E ↦ probHaar G) := by
  set μ : Measure (E → G) := Measure.pi fun _ : E ↦ probHaar G with hμ
  have hmp := m.measurePreserving_join G
  rw [← hμ] at hmp
  have hc : Continuous fun U : E → G ↦ F (m.act U) * H U :=
    (hF.comp (m.continuous_act G)).mul hH
  have hstep : ∫ U, F (m.act U) * H U ∂μ
      = ∫ p, H (m.mix p.1 p.2.1) * F (m.mix p.1 p.2.2) ∂(μ.prod (μ.prod μ)) := by
    have e1 : ∫ U, F (m.act U) * H U ∂μ
        = ∫ U, F (m.act U) * H U ∂(Measure.map m.join (μ.prod (μ.prod μ))) := by rw [hmp.map_eq]
    rw [e1, integral_map hmp.measurable.aemeasurable hc.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only
    rw [m.sees_act_join G sF, m.sees_join G sH, mul_comm]
  have hc2 : Continuous fun p : (E → G) × ((E → G) × (E → G)) ↦
      H (m.mix p.1 p.2.1) * F (m.mix p.1 p.2.2) := by
    refine (hH.comp ((m.continuous_mix G).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd)))).mul (hF.comp ((m.continuous_mix G).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  rw [hstep, integral_prod _ (hc2.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only
  rw [integral_prod_mul (fun V ↦ H (m.mix U V)) (fun V ↦ F (m.mix U V)), mul_comm]

omit [T2Space G] in
/-- What looks only at this side, times its own image, has a mean that is not negative. -/
theorem LinkMirror.square_nonneg (m : LinkMirror E) {H : (E → G) → ℝ} (hH : Continuous H)
    (sH : m.Sees H) :
    0 ≤ ∫ U, H (m.act U) * H U ∂(Measure.pi fun _ : E ↦ probHaar G) := by
  rw [m.integral_act_mul G hH hH sH sH]
  exact integral_nonneg fun U ↦ mul_self_nonneg _

omit [T2Space G] in
/-- It does not matter which of the two is read in the mirror. -/
theorem LinkMirror.integral_act_symm (m : LinkMirror E) {F H : (E → G) → ℝ} (hF : Continuous F)
    (hH : Continuous H) (sF : m.Sees F) (sH : m.Sees H) :
    ∫ U, F (m.act U) * H U ∂(Measure.pi fun _ : E ↦ probHaar G)
      = ∫ U, H (m.act U) * F U ∂(Measure.pi fun _ : E ↦ probHaar G) := by
  rw [m.integral_act_mul G hF hH sF sH, m.integral_act_mul G hH hF sH sF]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ mul_comm _ _)

omit [T2Space G] in
/-- **THE INEQUALITY OF THE TWO SIDES.** -/
theorem LinkMirror.cauchy (m : LinkMirror E) {F H : (E → G) → ℝ} (hF : Continuous F)
    (hH : Continuous H) (sF : m.Sees F) (sH : m.Sees H) :
    (∫ U, F (m.act U) * H U ∂(Measure.pi fun _ : E ↦ probHaar G)) ^ 2
      ≤ (∫ U, F (m.act U) * F U ∂(Measure.pi fun _ : E ↦ probHaar G))
        * ∫ U, H (m.act U) * H U ∂(Measure.pi fun _ : E ↦ probHaar G) := by
  set μ : Measure (E → G) := Measure.pi fun _ : E ↦ probHaar G with hμ
  have hint : ∀ {A B : (E → G) → ℝ}, Continuous A → Continuous B →
      Integrable (fun U ↦ A (m.act U) * B U) μ := fun hA hB ↦
    ((hA.comp (m.continuous_act G)).mul hB).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hq : ∀ c : ℝ, 0 ≤ (∫ U, H (m.act U) * H U ∂μ) * (c * c)
      + (2 * ∫ U, F (m.act U) * H U ∂μ) * c + ∫ U, F (m.act U) * F U ∂μ := by
    intro c
    have h1 := m.square_nonneg G (H := fun U ↦ F U + c * H U) (hF.add (continuous_const.mul hH))
      (fun U V h ↦ by simp only; rw [sF U V h, sH U V h])
    rw [← hμ] at h1
    have e1 : ∀ U, (F (m.act U) + c * H (m.act U)) * (F U + c * H U)
        = F (m.act U) * F U + c * (F (m.act U) * H U) + c * (H (m.act U) * F U)
          + c * c * (H (m.act U) * H U) := fun U ↦ by ring
    simp_rw [e1] at h1
    have i1 := hint hF hF
    have i2 := (hint hF hH).const_mul c
    have i3 := (hint hH hF).const_mul c
    have i4 := (hint hH hH).const_mul (c * c)
    have j2 : Integrable (fun U ↦ F (m.act U) * F U + c * (F (m.act U) * H U)) μ := i1.add i2
    have j3 : Integrable (fun U ↦ F (m.act U) * F U + c * (F (m.act U) * H U)
      + c * (H (m.act U) * F U)) μ := j2.add i3
    rw [integral_add j3 i4, integral_add j2 i3, integral_add i1 i2, integral_const_mul,
      integral_const_mul, integral_const_mul] at h1
    have e2 := m.integral_act_symm G hH hF sH sF
    rw [← hμ] at e2
    rw [e2] at h1
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

end Links

/-! ## A box of time and slice, and the seam where it closes -/

section Seam

/-- The moves of a box: a clock of `L` strokes over a slice `S` with the three moves `r`. As the
clock closes, the places of the slice are moved by `g`. For `g = id` the box is straight. -/
def seam {S : Type*} (L : ℕ) (r : Fin 3 → S → S) (g : S → S) (μ : Fin 4) (z : ZMod L × S) :
    ZMod L × S :=
  Fin.cases (motive := fun _ ↦ ZMod L × S) (z.1 + 1, if z.1 + 1 = 0 then g z.2 else z.2)
    (fun a ↦ (z.1, r a z.2)) μ

lemma seam_zero {S : Type*} (L : ℕ) (r : Fin 3 → S → S) (g : S → S) (t : ZMod L) (x : S) :
    seam L r g 0 (t, x) = (t + 1, if t + 1 = 0 then g x else x) := rfl

lemma seam_id {S : Type*} (L : ℕ) (r : Fin 3 → S → S) (t : ZMod L) (x : S) :
    seam L r id 0 (t, x) = (t + 1, x) := by rw [seam_zero]; simp

lemma seam_succ {S : Type*} (L : ℕ) (r : Fin 3 → S → S) (g : S → S) (a : Fin 3) (t : ZMod L)
    (x : S) : seam L r g a.succ (t, x) = (t, r a x) := rfl

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Wilson's weight of a field, for places with four moves. -/
def wave {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (mv : Fin 4 → V → V)
    (U : V × Fin 4 → G) : ℝ :=
  Real.exp (β * ∑ p : V × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
    charPlaq G R (FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2))

/-- the total of the box -/
def whole {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (mv : Fin 4 → V → V) :
    ℝ := ∫ U : V × Fin 4 → G, wave G R β mv U ∂(Measure.pi fun _ ↦ probHaar G)

/-- the mean of `F` in the box -/
def mean {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (mv : Fin 4 → V → V)
    (F : (V × Fin 4 → G) → ℝ) : ℝ :=
  (∫ U : V × Fin 4 → G, F U * wave G R β mv U ∂(Measure.pi fun _ ↦ probHaar G)) / whole G R β mv

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
lemma wave_pos {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (mv : Fin 4 → V → V) (U : V × Fin 4 → G) : 0 < wave G R β mv U := Real.exp_pos _

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_hol {V : Type*} (mv : Fin 4 → V → V) (x : V) (μ ν : Fin 4) :
    Continuous fun U : V × Fin 4 → G ↦ FifteenDoubles4D.hol mv U x μ ν :=
  (((continuous_apply (x, μ)).mul (continuous_apply (mv μ x, ν))).mul
    (continuous_apply (mv ν x, μ)).inv).mul (continuous_apply (x, ν)).inv

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma continuous_wave {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (mv : Fin 4 → V → V) : Continuous (wave G R β mv) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    (continuous_charPlaq G R).comp (continuous_hol G mv p.1 p.2.1.1 p.2.1.2)))

omit [T2Space G] in
lemma whole_pos {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ)
    (mv : Fin 4 → V → V) : 0 < whole G R β mv := by
  unfold whole
  exact (continuous_wave G R β mv).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun U ↦ (wave_pos G R β mv U).le)
    (x := 1) (wave_pos G R β mv 1).ne'

/-- A sum over the squares: those with a side in time, and those without. -/
lemma sum_planes {V : Type*} [Fintype V] (f : V → Fin 4 → Fin 4 → ℝ) :
    ∑ p : V × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f p.1 p.2.1.1 p.2.1.2
      = ∑ z, (∑ a : Fin 3, f z 0 a.succ
        + ∑ ab : { ab : Fin 3 × Fin 3 // ab.1 < ab.2 }, f z ab.1.1.succ ab.1.2.succ) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← planeSplitEquiv.sum_comp, Fintype.sum_sum_type]
  rfl

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A square that is walked the other way round, from another corner, has the same character. -/
lemma char_back {d : ℕ} (R : ContUnitaryRep G d) (A B C D : G) :
    charPlaq G R (A⁻¹ * D * (C⁻¹)⁻¹ * B⁻¹) = charPlaq G R (A * B * C⁻¹ * D⁻¹) := by
  rw [← charPlaq_inv]
  have h : (A⁻¹ * D * (C⁻¹)⁻¹ * B⁻¹)⁻¹ = A⁻¹ * (A * B * C⁻¹ * D⁻¹) * A⁻¹⁻¹ := by group
  rw [h, charPlaq_conj]

/-! ### The clock -/

lemma val_neg_sub_one {L : ℕ} [NeZero L] (t : ZMod L) : (-t - 1).val = L - 1 - t.val := by
  have h1 : t.val < L := ZMod.val_lt t
  have h2 : ((L - 1 - t.val : ℕ) : ZMod L) = -t - 1 := by
    have h4 : (L - 1 - t.val) + t.val + 1 = L := by omega
    have h3 : (((L - 1 - t.val) + t.val + 1 : ℕ) : ZMod L) = 0 := by rw [h4, ZMod.natCast_self]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h3
    linear_combination h3
  rw [← h2, ZMod.val_cast_of_lt (by omega)]

lemma val_neg_eq {L : ℕ} [NeZero L] (t : ZMod L) :
    (-t).val = if t.val = 0 then 0 else L - t.val := by
  rw [ZMod.neg_val]
  by_cases h : t = 0
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (fun h1 ↦ h ((ZMod.val_eq_zero t).mp h1))]

lemma val_succ_eq {L : ℕ} [NeZero L] (t : ZMod L) (h : t.val + 1 < L) :
    (t + 1).val = t.val + 1 := by
  have h2 : ((t.val + 1 : ℕ) : ZMod L) = t + 1 := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [← h2, ZMod.val_cast_of_lt h]

lemma neg_eq_self_iff {n : ℕ} [NeZero n] [NeZero (2 * n)] (t : ZMod (2 * n)) :
    -t = t ↔ t.val = 0 ∨ t.val = n := by
  have h1 : t.val < 2 * n := ZMod.val_lt t
  have hn := NeZero.ne n
  constructor
  · intro h
    have h2 := val_neg_eq t
    rw [h] at h2
    split_ifs at h2 with h3
    · exact Or.inl h3
    · right; omega
  · intro h
    apply ZMod.val_injective
    rw [val_neg_eq]
    rcases h with h | h
    · simp [h]
    · rw [ite_eq_right (by omega)]; omega

open Classical in
/-- **THE MIRROR OF TIME**, for a clock of `2 n` strokes. It leaves the slices at the strokes `0`
and `n` as they are, and reads the links along the time backwards. -/
def clockMirror (n : ℕ) [NeZero n] [NeZero (2 * n)] (S : Type*) :
    LinkMirror ((ZMod (2 * n) × S) × Fin 4) where
  im e := if e.2 = 0 then ((-e.1.1 - 1, e.1.2), 0) else ((-e.1.1, e.1.2), e.2)
  flip e := e.2 = 0
  pos e := if e.2 = 0 then e.1.1.val < n else 0 < e.1.1.val ∧ e.1.1.val < n
  im_im e := by
    rcases e with ⟨⟨t, x⟩, μ⟩
    by_cases h : μ = 0
    · subst h; simp
    · simp [h]
  flip_im e := by
    rcases e with ⟨⟨t, x⟩, μ⟩
    by_cases h : μ = 0
    · subst h; simp
    · simp [h]
  lies e := by
    rcases e with ⟨⟨t, x⟩, μ⟩
    have h1 : t.val < 2 * n := ZMod.val_lt t
    have hn := Nat.pos_of_ne_zero (NeZero.ne n)
    by_cases h : μ = 0
    · subst h
      simp only [ite_true, val_neg_sub_one]
      by_cases h2 : t.val < n
      · exact Or.inr (Or.inl ⟨h2, by omega⟩)
      · exact Or.inr (Or.inr ⟨h2, by omega⟩)
    · simp only [h, ite_false, val_neg_eq, Prod.mk.injEq, and_true, not_false_eq_true, true_and,
        neg_eq_self_iff]
      by_cases h2 : t.val = 0
      · exact Or.inl ⟨Or.inl h2, by omega⟩
      · rw [ite_eq_right h2]
        by_cases h3 : t.val = n
        · exact Or.inl ⟨Or.inr h3, by omega⟩
        · by_cases h4 : t.val < n
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

end Seam

/-! ## A cold box cannot tell how it is closed -/

section SeamLaw

variable {S : Type*} [Fintype S]
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
variable {n : ℕ} [NeZero n] [NeZero (2 * n)]

omit [Fintype S] in
lemma clock_act_zero {G : Type*} [Group G] (U : (ZMod (2 * n) × S) × Fin 4 → G) (t : ZMod (2 * n))
    (x : S) : (clockMirror n S).act U ((t, x), 0) = (U ((-t - 1, x), 0))⁻¹ := by
  simp [LinkMirror.act, clockMirror]

omit [Fintype S] in
lemma clock_act_succ {G : Type*} [Group G] (U : (ZMod (2 * n) × S) × Fin 4 → G) (t : ZMod (2 * n))
    (x : S) (a : Fin 3) : (clockMirror n S).act U ((t, x), a.succ) = U ((-t, x), a.succ) := by
  simp [LinkMirror.act, clockMirror]

omit [Fintype S] in
/-- What this side of the mirror of time holds: the links along the time that start at a stroke
under `n`, and the links of the slices at the strokes `0` to `n`. -/
lemma clock_near {G : Type*} {U V : (ZMod (2 * n) × S) × Fin 4 → G}
    (h : ∀ e, (clockMirror n S).pos e ∨ (clockMirror n S).im e = e → U e = V e) :
    (∀ (t : ZMod (2 * n)) x, t.val < n → U ((t, x), 0) = V ((t, x), 0)) ∧
      ∀ (t : ZMod (2 * n)) x (a : Fin 3), t.val ≤ n → U ((t, x), a.succ) = V ((t, x), a.succ) := by
  refine ⟨fun t x ht ↦ h _ (Or.inl ?_), fun t x a ht ↦ h _ ?_⟩
  · simpa [clockMirror] using ht
  · by_cases h1 : t.val = 0 ∨ t.val = n
    · right
      simpa [clockMirror] using (neg_eq_self_iff t).mpr h1
    · left
      push Not at h1
      simp only [clockMirror, Fin.succ_ne_zero, ite_false]
      omega

/-- the share of this side in a square with a side in time -/
def shareT (n : ℕ) (t : ZMod (2 * n)) : ℝ := if t.val < n then 1 else 0

/-- its share in a square of a slice -/
def shareS (n : ℕ) (t : ZMod (2 * n)) : ℝ :=
  if t.val = 0 ∨ t.val = n then 1 / 2 else if t.val < n then 1 else 0

omit [NeZero n] in
lemma shareT_add (t : ZMod (2 * n)) : shareT n (-t - 1) + shareT n t = 1 := by
  have h1 : t.val < 2 * n := ZMod.val_lt t
  unfold shareT
  rw [val_neg_sub_one]
  by_cases h : t.val < n
  · rw [ite_eq_left h, ite_eq_right (by omega)]; norm_num
  · rw [ite_eq_right h, ite_eq_left (by omega)]; norm_num

lemma shareS_add (t : ZMod (2 * n)) : shareS n (-t) + shareS n t = 1 := by
  have h1 : t.val < 2 * n := ZMod.val_lt t
  have hn := NeZero.ne n
  unfold shareS
  by_cases h : t.val = 0 ∨ t.val = n
  · rw [(neg_eq_self_iff t).mpr h, ite_eq_left h]; norm_num
  · rw [ite_eq_right h, val_neg_eq]
    push Not at h
    rw [ite_eq_right h.1, ite_eq_right (by omega)]
    by_cases h2 : t.val < n
    · rw [ite_eq_right (by omega), ite_eq_left h2]; norm_num
    · rw [ite_eq_left (by omega), ite_eq_right h2]; norm_num

/-- the squares at the place `z` with a side in time -/
def sqT {d : ℕ} (R : ContUnitaryRep G d) (L : ℕ) (r : Fin 3 → S → S) (g : S → S)
    (U : (ZMod L × S) × Fin 4 → G) (z : ZMod L × S) (a : Fin 3) : ℝ :=
  charPlaq G R (FifteenDoubles4D.hol (seam L r g) U z 0 a.succ)

/-- the squares at the place `z` in its slice -/
def sqS {d : ℕ} (R : ContUnitaryRep G d) (L : ℕ) (r : Fin 3 → S → S)
    (U : (ZMod L × S) × Fin 4 → G) (z : ZMod L × S) : ℝ :=
  ∑ ab : { ab : Fin 3 × Fin 3 // ab.1 < ab.2 },
    charPlaq G R (FifteenDoubles4D.hol (seam L r id) U z ab.1.1.succ ab.1.2.succ)

/-- what lies on this side of the mirror of time -/
def halfSum {d : ℕ} (R : ContUnitaryRep G d) (n : ℕ) [NeZero (2 * n)] (r : Fin 3 → S → S)
    (U : (ZMod (2 * n) × S) × Fin 4 → G) : ℝ :=
  ∑ z : ZMod (2 * n) × S, (shareT n z.1 * ∑ a : Fin 3, sqT G R (2 * n) r id U z a
    + shareS n z.1 * sqS G R (2 * n) r U z)

/-- by how much the closing stroke of the box moved by `g` differs from that of the straight one -/
def seamSum {d : ℕ} (R : ContUnitaryRep G d) (L : ℕ) (r : Fin 3 → S → S) (g : S → S)
    (U : (ZMod L × S) × Fin 4 → G) : ℝ :=
  ∑ x : S, ∑ a : Fin 3, (sqT G R L r g U (-1, x) a - sqT G R L r id U (-1, x) a)

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [NeZero (2 * n)] [NeZero n] in
lemma wave_eq_sq {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L] (r : Fin 3 → S → S)
    (g : S → S) (U : (ZMod L × S) × Fin 4 → G) :
    wave G R β (seam L r g) U
      = Real.exp (β * ∑ z, (∑ a : Fin 3, sqT G R L r g U z a + sqS G R L r U z)) := by
  unfold wave
  rw [sum_planes (f := fun z μ ν ↦ charPlaq G R (FifteenDoubles4D.hol (seam L r g) U z μ ν))]
  rfl

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Fintype S] in
lemma sqT_act {d : ℕ} (R : ContUnitaryRep G d) (r : Fin 3 → S → S)
    (U : (ZMod (2 * n) × S) × Fin 4 → G) (t : ZMod (2 * n)) (x : S) (a : Fin 3) :
    sqT G R (2 * n) r id ((clockMirror n S).act U) (t, x) a
      = sqT G R (2 * n) r id U (-t - 1, x) a := by
  unfold sqT FifteenDoubles4D.hol
  simp only [seam_id, seam_succ, clock_act_zero, clock_act_succ]
  have h1 : -(t + 1) = -t - 1 := by ring
  have h2 : -t - 1 + 1 = -t := by ring
  rw [h1, h2, char_back]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [Fintype S] in
lemma sqS_act {d : ℕ} (R : ContUnitaryRep G d) (r : Fin 3 → S → S)
    (U : (ZMod (2 * n) × S) × Fin 4 → G) (t : ZMod (2 * n)) (x : S) :
    sqS G R (2 * n) r ((clockMirror n S).act U) (t, x) = sqS G R (2 * n) r U (-t, x) := by
  unfold sqS FifteenDoubles4D.hol
  simp only [seam_succ, clock_act_succ]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **THE STRAIGHT BOX IS THIS SIDE TIMES ITS IMAGE.** -/
lemma wave_split {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (r : Fin 3 → S → S)
    (U : (ZMod (2 * n) × S) × Fin 4 → G) :
    wave G R β (seam (2 * n) r id) U
      = Real.exp (β * halfSum G R n r ((clockMirror n S).act U))
        * Real.exp (β * halfSum G R n r U) := by
  rw [wave_eq_sq, ← Real.exp_add, ← mul_add]
  congr 2
  have e1 : halfSum G R n r ((clockMirror n S).act U)
      = ∑ z : ZMod (2 * n) × S, shareT n (-z.1 - 1) * ∑ a : Fin 3, sqT G R (2 * n) r id U z a
        + ∑ z : ZMod (2 * n) × S, shareS n (-z.1) * sqS G R (2 * n) r U z := by
    unfold halfSum
    rw [Finset.sum_add_distrib]
    let σ : ZMod (2 * n) × S ≃ ZMod (2 * n) × S :=
      ⟨fun z ↦ (-z.1 - 1, z.2), fun z ↦ (-z.1 - 1, z.2), fun z ↦ by simp, fun z ↦ by simp⟩
    let τ : ZMod (2 * n) × S ≃ ZMod (2 * n) × S :=
      ⟨fun z ↦ (-z.1, z.2), fun z ↦ (-z.1, z.2), fun z ↦ by simp, fun z ↦ by simp⟩
    congr 1
    · rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change shareT n (-z.1 - 1) * ∑ a, sqT G R (2 * n) r id _ (-z.1 - 1, z.2) a = _
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sqT_act]
      have : -(-z.1 - 1) - 1 = z.1 := by ring
      rw [this]
    · rw [← Equiv.sum_comp τ]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change shareS n (-z.1) * sqS G R (2 * n) r _ (-z.1, z.2) = _
      rw [sqS_act, neg_neg]
  rw [e1]
  unfold halfSum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e2 : ∑ z : ZMod (2 * n) × S, ∑ a : Fin 3, sqT G R (2 * n) r id U z a
      = ∑ z : ZMod (2 * n) × S, shareT n (-z.1 - 1) * ∑ a : Fin 3, sqT G R (2 * n) r id U z a
        + ∑ z : ZMod (2 * n) × S, shareT n z.1 * ∑ a : Fin 3, sqT G R (2 * n) r id U z a := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← add_mul, shareT_add, one_mul]
  have e3 : ∑ z : ZMod (2 * n) × S, sqS G R (2 * n) r U z
      = ∑ z : ZMod (2 * n) × S, shareS n (-z.1) * sqS G R (2 * n) r U z
        + ∑ z : ZMod (2 * n) × S, shareS n z.1 * sqS G R (2 * n) r U z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← add_mul, shareS_add, one_mul]
  rw [e2, e3]; ring

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
lemma halfSum_sees {d : ℕ} (R : ContUnitaryRep G d) (r : Fin 3 → S → S) :
    (clockMirror n S).Sees (halfSum G R n r) := by
  intro U V h
  obtain ⟨h0, hS⟩ := clock_near h
  unfold halfSum
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rcases z with ⟨t, x⟩
  have ht : t.val < 2 * n := ZMod.val_lt t
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  congr 1
  · unfold shareT
    by_cases h1 : t.val < n
    · congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have h2 : (t + 1).val = t.val + 1 := val_succ_eq t (by omega)
      unfold sqT FifteenDoubles4D.hol
      simp only [seam_id, seam_succ]
      rw [h0 t x h1, h0 t (r a x) h1, hS t x a h1.le, hS (t + 1) x a (by omega)]
    · simp [h1]
  · unfold shareS
    by_cases h1 : t.val ≤ n
    · congr 1
      unfold sqS FifteenDoubles4D.hol
      simp only [seam_succ]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [hS t x _ h1, hS t x _ h1, hS t _ _ h1, hS t _ _ h1]
    · dsimp only
      rw [ite_eq_right (show ¬ (t.val = 0 ∨ t.val = n) by omega),
        ite_eq_right (show ¬ t.val < n by omega)]
      simp

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- The box that is moved as it closes is the straight one, with its closing stroke changed. -/
lemma wave_seam {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (L : ℕ) [NeZero L] (r : Fin 3 → S → S)
    (g : S → S) (U : (ZMod L × S) × Fin 4 → G) :
    wave G R β (seam L r g) U
      = Real.exp (β * seamSum G R L r g U) * wave G R β (seam L r id) U := by
  rw [wave_eq_sq, wave_eq_sq, ← Real.exp_add, ← mul_add]
  congr 2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← add_assoc]
  congr 1
  have h : ∑ z, ∑ a : Fin 3, sqT G R L r g U z a - ∑ z, ∑ a : Fin 3, sqT G R L r id U z a
      = seamSum G R L r g U := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single (-1 : ZMod L)]
    · rfl
    · intro t _ ht
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
      have h1 : t + 1 ≠ 0 := fun h ↦ ht (eq_neg_of_add_eq_zero_left h)
      have h2 : seam L r g 0 (t, x) = seam L r id 0 (t, x) := by simp [seam_zero, h1]
      unfold sqT FifteenDoubles4D.hol
      rw [h2]; simp only [seam_succ, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h
  linarith

omit [Fintype S] in
/-- the links of the slice at the stroke `0`, moved by `g` -/
def turnLinks (L : ℕ) (g : S ≃ S) : ((ZMod L × S) × Fin 4) ≃ ((ZMod L × S) × Fin 4) where
  toFun e := if e.1.1 = 0 ∧ e.2 ≠ 0 then ((e.1.1, g e.1.2), e.2) else e
  invFun e := if e.1.1 = 0 ∧ e.2 ≠ 0 then ((e.1.1, g.symm e.1.2), e.2) else e
  left_inv e := by
    rcases e with ⟨⟨t, x⟩, μ⟩
    by_cases h : t = 0 ∧ μ ≠ 0
    · simp only [h, and_self, ite_true, Equiv.symm_apply_apply, not_false_eq_true, ne_eq]
    · simp only [h, ite_false]
  right_inv e := by
    rcases e with ⟨⟨t, x⟩, μ⟩
    by_cases h : t = 0 ∧ μ ≠ 0
    · simp only [h, and_self, ite_true, Equiv.apply_symm_apply, not_false_eq_true, ne_eq]
    · simp only [h, ite_false]

omit [Fintype S] in
lemma turnLinks_zero {G : Type*} (L : ℕ) (g : S ≃ S) (U : (ZMod L × S) × Fin 4 → G) (t : ZMod L)
    (x : S) : (U ∘ turnLinks L g) ((t, x), 0) = U ((t, x), 0) := by simp [turnLinks]

omit [Fintype S] in
lemma turnLinks_succ {G : Type*} (L : ℕ) (g : S ≃ S) (U : (ZMod L × S) × Fin 4 → G) (t : ZMod L)
    (x : S) (a : Fin 3) : (U ∘ turnLinks L g) ((t, x), a.succ)
      = U ((t, if t = 0 then g x else x), a.succ) := by
  by_cases h : t = 0
  · subst h; simp [turnLinks]
  · simp [turnLinks, h]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- To change the closing stroke and the one after it is to move the links of one slice. -/
lemma wave_turnLinks {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (r : Fin 3 → S → S) (g : S ≃ S)
    (hg : ∀ a x, g (r a x) = r a (g x)) (U : (ZMod (2 * n) × S) × Fin 4 → G) :
    Real.exp (β * seamSum G R (2 * n) r g ((clockMirror n S).act U))
        * (Real.exp (β * seamSum G R (2 * n) r g U) * wave G R β (seam (2 * n) r id) U)
      = wave G R β (seam (2 * n) r id) (U ∘ turnLinks (2 * n) g) := by
  have h2 : 2 ≤ 2 * n := by have := NeZero.ne (2 * n); omega
  have h10 : (1 : ZMod (2 * n)) ≠ 0 := by
    have : Fact (1 < 2 * n) := ⟨by omega⟩
    exact one_ne_zero
  have hm10 : (-1 : ZMod (2 * n)) ≠ 0 := neg_ne_zero.mpr h10
  rw [wave_eq_sq, wave_eq_sq, ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
  congr 2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- the slices
  have eS : ∑ z, sqS G R (2 * n) r (U ∘ turnLinks (2 * n) g) z = ∑ z, sqS G R (2 * n) r U z := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t = 0
    · subst ht
      rw [← Equiv.sum_comp g (fun x ↦ sqS G R (2 * n) r U (0, x))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold sqS FifteenDoubles4D.hol
      simp only [seam_succ, turnLinks_succ, ite_true, hg]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold sqS FifteenDoubles4D.hol
      simp only [seam_succ, turnLinks_succ, ht, ite_false]
  -- the squares with a side in time
  have eT : ∑ z, ∑ a : Fin 3, sqT G R (2 * n) r id (U ∘ turnLinks (2 * n) g) z a
      - ∑ z, ∑ a : Fin 3, sqT G R (2 * n) r id U z a
      = seamSum G R (2 * n) r g U + seamSum G R (2 * n) r g ((clockMirror n S).act U) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-1 : ZMod (2 * n))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨hm10.symm, Finset.mem_univ (0 : ZMod (2 * n))⟩)]
    have e0 : ∑ t ∈ (Finset.univ.erase (-1 : ZMod (2 * n))).erase 0, ∑ x, ∑ a : Fin 3,
        (sqT G R (2 * n) r id (U ∘ turnLinks (2 * n) g) (t, x) a - sqT G R (2 * n) r id U (t, x) a)
        = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun x _ ↦
        Finset.sum_eq_zero fun a _ ↦ ?_
      have h0 : t ≠ 0 := Finset.ne_of_mem_erase ht
      have h1 : t ≠ -1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      have h3 : t + 1 ≠ 0 := fun h ↦ h1 (eq_neg_of_add_eq_zero_left h)
      unfold sqT FifteenDoubles4D.hol
      simp only [seam_id, seam_succ, turnLinks_zero, turnLinks_succ, h0, h3, ite_false, sub_self]
    rw [e0, add_zero]
    congr 1
    · unfold seamSum
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      unfold sqT FifteenDoubles4D.hol
      simp only [seam_zero, seam_succ, turnLinks_zero, turnLinks_succ, hm10, ite_false,
        neg_add_cancel, ite_true, id_eq]
    · unfold seamSum
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have e1 : (-(-1) - 1 : ZMod (2 * n)) = 0 := by ring
      congr 1
      · unfold sqT FifteenDoubles4D.hol
        simp only [seam_zero, seam_succ, turnLinks_zero, turnLinks_succ, h10, ite_false,
          neg_add_cancel, ite_true, clock_act_zero, clock_act_succ, zero_add, neg_zero, neg_neg,
          sub_self, id_eq]
        rw [char_back]
      · rw [sqT_act, e1]
  rw [eS]
  linarith

omit [T2Space G] in
/-- **WHAT THE SEAM CHANGES.** Let `F` look only at the strokes `0` to `n` of a clock of `2 n`
strokes, and let nothing in `F` be larger than `M`. The slice may be of any kind, and `g` any way to
move its places that goes with its moves. Then the means of `F` in the straight box and in the box
that is moved by `g` as it closes differ by at most `M (√(2 D) + D)`, where `1 - D` is the total of
the second box in units of the first. -/
theorem seam_unseen {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (r : Fin 3 → S → S) (g : S ≃ S)
    (hg : ∀ a x, g (r a x) = r a (g x)) {F : ((ZMod (2 * n) × S) × Fin 4 → G) → ℝ}
    (hF : Continuous F) (sF : (clockMirror n S).Sees F) {M : ℝ} (hM : ∀ U, |F U| ≤ M) :
    whole G R β (seam (2 * n) r g) ≤ whole G R β (seam (2 * n) r id) ∧
    |mean G R β (seam (2 * n) r id) F - mean G R β (seam (2 * n) r g) F|
      ≤ M * (Real.sqrt (2 * (1 - whole G R β (seam (2 * n) r g) / whole G R β (seam (2 * n) r id)))
        + (1 - whole G R β (seam (2 * n) r g) / whole G R β (seam (2 * n) r id))) := by
  set m := clockMirror n S with hm
  set μ : Measure ((ZMod (2 * n) × S) × Fin 4 → G) := Measure.pi fun _ ↦ probHaar G with hμ
  set W := wave G R β (seam (2 * n) r id) with hW
  set Z := whole G R β (seam (2 * n) r id) with hZ
  set Zg := whole G R β (seam (2 * n) r g) with hZg
  have hZ0 : 0 < Z := whole_pos G R β _
  have hZg0 : 0 < Zg := whole_pos G R β _
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have h2n : 1 < 2 * n := by omega
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  let near : ((ZMod (2 * n) × S) × Fin 4 → G) → ℝ := fun U ↦ Real.exp (β * halfSum G R n r U)
  have cS : ∀ (g' : S → S), Continuous fun U ↦ seamSum G R (2 * n) r g' U := fun g' ↦
    continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun a _ ↦
      ((continuous_charPlaq G R).comp (continuous_hol G _ _ _ _)).sub
        ((continuous_charPlaq G R).comp (continuous_hol G _ _ _ _))
  have cnear : Continuous near := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun z _ ↦ ?_))
    exact (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      (continuous_charPlaq G R).comp (continuous_hol G _ _ _ _))).add
      (continuous_const.mul (continuous_finsetSum _ fun ab _ ↦
        (continuous_charPlaq G R).comp (continuous_hol G _ _ _ _)))
  have snear : m.Sees near := fun U V h ↦ by simp only [near]; rw [halfSum_sees G R r U V h]
  let Q : ((ZMod (2 * n) × S) × Fin 4 → G) → ℝ := fun U ↦
    Real.exp (β * seamSum G R (2 * n) r g (m.act U))
  have cQ : Continuous Q :=
    Real.continuous_exp.comp (continuous_const.mul ((cS g).comp (m.continuous_act G)))
  have sQ : m.Sees Q := by
    intro U V h
    obtain ⟨h0, hS⟩ := clock_near h
    simp only [Q]
    congr 2
    unfold seamSum
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have v0 : (0 : ZMod (2 * n)).val = 0 := ZMod.val_zero
    have v1 : (1 : ZMod (2 * n)).val = 1 := by
      have : Fact (1 < 2 * n) := ⟨h2n⟩
      exact ZMod.val_one _
    unfold sqT FifteenDoubles4D.hol
    simp only [hm, seam_zero, seam_succ, neg_add_cancel, ite_true, clock_act_zero, clock_act_succ,
      neg_neg, neg_zero, sub_self, id_eq]
    rw [h0 0 x (by omega), h0 0 (r a x) (by omega), hS 0 _ a (by omega), hS 1 x a (by omega),
      hS 0 x a (by omega)]
  have act2 : ∀ U, m.act (m.act U) = U := fun U ↦ m.act_act G U
  -- the pairing of this side with its image, in the straight box
  have pair : ∀ A B : ((ZMod (2 * n) × S) × Fin 4 → G) → ℝ, ∀ U,
      (A (m.act U) * near (m.act U)) * (B U * near U) = A (m.act U) * B U * W U := by
    intro A B U
    rw [hW, wave_split]; simp only [near, hm]; ring
  have hint : ∀ {A : ((ZMod (2 * n) × S) × Fin 4 → G) → ℝ}, Continuous A → Integrable A μ :=
    fun hA ↦ hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cW : Continuous W := continuous_wave G R β _
  have iZg : ∀ A : ((ZMod (2 * n) × S) × Fin 4 → G) → ℝ,
      ∫ U, Q (m.act U) * A U * W U ∂μ = ∫ U, A U * wave G R β (seam (2 * n) r g) U ∂μ := by
    intro A
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only [Q]
    rw [act2, wave_seam G R β (2 * n) r g U]; ring
  have iQQ : ∫ U, Q (m.act U) * Q U * W U ∂μ = Z := by
    have h1 := integral_move G (turnLinks (2 * n) g) W
    rw [hZ]; unfold whole
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only [Q]
    rw [act2, hW, ← wave_turnLinks G R β r g hg U]; ring
  have iQ1 : ∫ U, Q (m.act U) * 1 * W U ∂μ = Zg := by
    rw [iZg]; simp only [one_mul]; rfl
  have i1Q : ∫ U, 1 * Q U * W U ∂μ = Zg := by
    have h := m.integral_act_symm G (F := fun U ↦ 1 * near U) (H := fun U ↦ Q U * near U)
      (continuous_const.mul cnear) (cQ.mul cnear) (fun U V h ↦ by simp only; rw [snear U V h])
      (fun U V h ↦ by simp only; rw [snear U V h, sQ U V h])
    rw [← iQ1]
    have e1 := fun U ↦ pair (fun _ ↦ 1) Q U
    have e2 := fun U ↦ pair Q (fun _ ↦ 1) U
    simp_rw [e1, e2] at h
    exact h
  have key := m.cauchy G (F := fun U ↦ (1 - Q U) * near U) (H := fun U ↦ F U * near U)
    ((continuous_const.sub cQ).mul cnear) (hF.mul cnear)
    (fun U V h ↦ by simp only; rw [snear U V h, sQ U V h])
    (fun U V h ↦ by simp only; rw [snear U V h, sF U V h])
  have p1 := fun U ↦ pair (fun U ↦ 1 - Q U) F U
  have p2 := fun U ↦ pair (fun U ↦ 1 - Q U) (fun U ↦ 1 - Q U) U
  have p3 := fun U ↦ pair F F U
  simp_rw [p1, p2, p3] at key
  rw [← hμ] at key
  have cQa : Continuous fun U ↦ Q (m.act U) := cQ.comp (m.continuous_act G)
  have cFa : Continuous fun U ↦ F (m.act U) := hF.comp (m.continuous_act G)
  have k1 : ∫ U, (1 - Q (m.act U)) * F U * W U ∂μ
      = ∫ U, F U * W U ∂μ - ∫ U, F U * wave G R β (seam (2 * n) r g) U ∂μ := by
    have a1 : Integrable (fun U ↦ F U * W U) μ := hint (hF.mul cW)
    have a2 : Integrable (fun U ↦ Q (m.act U) * F U * W U) μ := hint ((cQa.mul hF).mul cW)
    rw [← iZg F, ← integral_sub a1 a2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by ring)
  have k2 : ∫ U, (1 - Q (m.act U)) * (1 - Q U) * W U ∂μ = 2 * (Z - Zg) := by
    have e : ∀ U, (1 - Q (m.act U)) * (1 - Q U) * W U
        = W U - Q (m.act U) * 1 * W U - 1 * Q U * W U + Q (m.act U) * Q U * W U := fun U ↦ by ring
    simp_rw [e]
    have j1 : Integrable (fun U ↦ W U) μ := hint cW
    have j2 : Integrable (fun U ↦ Q (m.act U) * 1 * W U) μ :=
      hint ((cQa.mul continuous_const).mul cW)
    have j3 : Integrable (fun U ↦ 1 * Q U * W U) μ := hint ((continuous_const.mul cQ).mul cW)
    have j4 : Integrable (fun U ↦ Q (m.act U) * Q U * W U) μ := hint ((cQa.mul cQ).mul cW)
    have j5 : Integrable (fun U ↦ W U - Q (m.act U) * 1 * W U) μ := j1.sub j2
    have j6 : Integrable (fun U ↦ W U - Q (m.act U) * 1 * W U - 1 * Q U * W U) μ := j5.sub j3
    rw [integral_add j6 j4, integral_sub j5 j3, integral_sub j1 j2, iQ1, i1Q, iQQ]
    have : ∫ U, W U ∂μ = Z := rfl
    rw [this]; ring
  have k3 : ∫ U, F (m.act U) * F U * W U ∂μ ≤ M ^ 2 * Z := by
    have : M ^ 2 * Z = ∫ U, M ^ 2 * W U ∂μ := by rw [integral_const_mul]; rfl
    rw [this]
    refine integral_mono (hint ((cFa.mul hF).mul cW)) (hint (continuous_const.mul cW)) fun U ↦ ?_
    simp only
    refine mul_le_mul_of_nonneg_right ?_ (wave_pos G R β _ U).le
    calc F (m.act U) * F U ≤ |F (m.act U) * F U| := le_abs_self _
      _ = |F (m.act U)| * |F U| := abs_mul _ _
      _ ≤ M * M := mul_le_mul (hM _) (hM _) (abs_nonneg _) hM0
      _ = M ^ 2 := by ring
  rw [k1, k2] at key
  have hle : Zg ≤ Z := by
    have h0 := m.square_nonneg G (H := fun U ↦ (1 - Q U) * near U)
      ((continuous_const.sub cQ).mul cnear) (fun U V h ↦ by simp only; rw [snear U V h, sQ U V h])
    simp_rw [p2] at h0
    rw [← hμ, k2] at h0
    linarith
  refine ⟨hle, ?_⟩
  set N0 := ∫ U, F U * W U ∂μ with hN0
  set Ng := ∫ U, F U * wave G R β (seam (2 * n) r g) U ∂μ with hNg
  have hNgb : |Ng| ≤ M * Zg := by
    have e : M * Zg = ∫ U, M * wave G R β (seam (2 * n) r g) U ∂μ := by
      rw [integral_const_mul]; rfl
    rw [e]
    refine (abs_integral_le_integral_abs).trans (integral_mono
      (hint (hF.mul (continuous_wave G R β _)).abs) (hint (continuous_const.mul
        (continuous_wave G R β _))) fun U ↦ ?_)
    simp only
    rw [abs_mul, abs_of_pos (wave_pos G R β _ U)]
    exact mul_le_mul_of_nonneg_right (hM U) (wave_pos G R β _ U).le
  set D := 1 - Zg / Z with hD
  have hD0 : 0 ≤ D := by
    have : Zg / Z ≤ 1 := (div_le_one hZ0).mpr hle
    linarith
  have hZD : Z - Zg = D * Z := by rw [hD]; field_simp
  have hsq : (N0 - Ng) ^ 2 ≤ (M * Real.sqrt (2 * D) * Z) ^ 2 := by
    have h1 : (N0 - Ng) ^ 2 ≤ 2 * (Z - Zg) * (M ^ 2 * Z) :=
      key.trans (mul_le_mul_of_nonneg_left k3 (by linarith))
    have h2 : (M * Real.sqrt (2 * D) * Z) ^ 2 = M ^ 2 * (Real.sqrt (2 * D) ^ 2) * Z ^ 2 := by ring
    rw [h2, Real.sq_sqrt (by linarith)]
    calc _ ≤ _ := h1
      _ = _ := by rw [hZD]; ring
  have habs : |N0 - Ng| ≤ M * Real.sqrt (2 * D) * Z :=
    abs_le_of_sq_le_sq hsq (by positivity)
  have e1 : mean G R β (seam (2 * n) r id) F - mean G R β (seam (2 * n) r g) F
      = (N0 - Ng) / Z + (Ng / Zg) * (Zg / Z - 1) := by
    change N0 / Z - Ng / Zg = _
    field_simp
    ring
  rw [e1]
  have h3 : |(N0 - Ng) / Z| ≤ M * Real.sqrt (2 * D) := by
    rw [abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]; exact habs
  have h4 : |(Ng / Zg) * (Zg / Z - 1)| ≤ M * D := by
    rw [abs_mul]
    have h5 : |Ng / Zg| ≤ M := by rw [abs_div, abs_of_pos hZg0, div_le_iff₀ hZg0]; exact hNgb
    have h6 : |Zg / Z - 1| = D := by rw [abs_sub_comm, abs_of_nonneg hD0]
    rw [h6]; exact mul_le_mul_of_nonneg_right h5 hD0
  calc |(N0 - Ng) / Z + (Ng / Zg) * (Zg / Z - 1)|
      ≤ |(N0 - Ng) / Z| + |(Ng / Zg) * (Zg / Z - 1)| := abs_add_le _ _
    _ ≤ M * Real.sqrt (2 * D) + M * D := add_le_add h3 h4
    _ = _ := by ring

end SeamLaw

/-! ## The mirror that exchanges time and length -/

section Diag

/-- **A BOX WITH A DIAGONAL.** `dif` says by how much the time of a place is ahead of its length,
counted round a circle of `2 N` strokes; `sw` exchanges time and length. The places where the two
agree, and those where they are half a circle apart, are left where they are: these are the two
walls of the mirror. -/
structure Diagonal {V : Type*} (mv : Fin 4 → V → V) (N : ℕ) where
  dif : V → ZMod (2 * N)
  sw : V → V
  sw_sw : ∀ z, sw (sw z) = z
  dif_sw : ∀ z, dif (sw z) = -dif z
  sw_mv : ∀ μ z, sw (mv μ z) = mv (Equiv.swap (0 : Fin 4) 1 μ) (sw z)
  dif_mv : ∀ μ z, dif (mv μ z) = dif z + (if μ = 0 then 1 else if μ = 1 then -1 else 0)
  walls : ∀ z, (dif z).val = 0 ∨ (dif z).val = N → sw z = z

variable {V : Type*} {mv : Fin 4 → V → V} {N : ℕ} [NeZero N] [NeZero (2 * N)]

/-- The mirror on the links. No link is read backwards. -/
def Diagonal.mirror (D : Diagonal mv N) : LinkMirror (V × Fin 4) where
  im e := (D.sw e.1, Equiv.swap (0 : Fin 4) 1 e.2)
  flip _ := False
  pos e := (e.2 = 0 ∧ (D.dif e.1).val < N) ∨
    (e.2 = 1 ∧ 0 < (D.dif e.1).val ∧ (D.dif e.1).val ≤ N) ∨
    (e.2 ≠ 0 ∧ e.2 ≠ 1 ∧ 0 < (D.dif e.1).val ∧ (D.dif e.1).val < N)
  im_im e := by simp [D.sw_sw]
  flip_im e := Iff.rfl
  lies e := by
    rcases e with ⟨z, μ⟩
    have h1 : (D.dif z).val < 2 * N := ZMod.val_lt _
    have hN := Nat.pos_of_ne_zero (NeZero.ne N)
    have h2 : ((D.dif z).val = 0 ∧ (-D.dif z).val = 0) ∨
        (0 < (D.dif z).val ∧ (-D.dif z).val = 2 * N - (D.dif z).val) := by
      rw [val_neg_eq]
      by_cases h : (D.dif z).val = 0
      · exact Or.inl ⟨h, by rw [ite_eq_left h]⟩
      · exact Or.inr ⟨by omega, by rw [ite_eq_right h]⟩
    have h3 := D.walls z
    simp only [D.dif_sw, Prod.mk.injEq, not_false_eq_true, true_and]
    generalize (D.dif z).val = a at h1 h2 h3 ⊢
    generalize (-D.dif z).val = b at h2 ⊢
    have s0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
    have s1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
    have s2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    have s3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
    have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by revert μ; decide
    rcases hμ with rfl | rfl | rfl | rfl
    · have e1 : (1 : Fin 4) ≠ 0 := by decide
      have e2 : (0 : Fin 4) ≠ 1 := by decide
      simp only [s0, e1, e2, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and,
        or_false, false_or, and_false]
      omega
    · have e1 : (1 : Fin 4) ≠ 0 := by decide
      have e2 : (0 : Fin 4) ≠ 1 := by decide
      simp only [s1, e1, e2, ne_eq, not_true_eq_false, not_false_eq_true, true_and, false_and,
        or_false, false_or, and_false]
      omega
    · have e1 : (2 : Fin 4) ≠ 0 := by decide
      have e2 : (2 : Fin 4) ≠ 1 := by decide
      simp only [s2, e1, e2, ne_eq, not_false_eq_true, true_and, false_and, false_or, and_true]
      by_cases h4 : a = 0 ∨ a = N
      · exact Or.inl ⟨h3 h4, by omega⟩
      · right; omega
    · have e1 : (3 : Fin 4) ≠ 0 := by decide
      have e2 : (3 : Fin 4) ≠ 1 := by decide
      simp only [s3, e1, e2, ne_eq, not_false_eq_true, true_and, false_and, false_or, and_true]
      by_cases h4 : a = 0 ∨ a = N
      · exact Or.inl ⟨h3 h4, by omega⟩
      · right; omega

lemma Diagonal.act_apply {G : Type*} [Group G] (D : Diagonal mv N) (U : V × Fin 4 → G) (z : V)
    (μ : Fin 4) : D.mirror.act U (z, μ) = U (D.sw z, Equiv.swap (0 : Fin 4) 1 μ) := by
  simp [LinkMirror.act, Diagonal.mirror]

/-- A square, seen in the mirror. -/
lemma Diagonal.hol_act {G : Type*} [Group G] (D : Diagonal mv N) (U : V × Fin 4 → G) (z : V)
    (μ ν : Fin 4) : FifteenDoubles4D.hol mv (D.mirror.act U) z μ ν
      = FifteenDoubles4D.hol mv U (D.sw z) (Equiv.swap (0 : Fin 4) 1 μ)
        (Equiv.swap (0 : Fin 4) 1 ν) := by
  unfold FifteenDoubles4D.hol
  simp only [D.act_apply, D.sw_mv]

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the character of a square -/
def sqc {d : ℕ} (R : ContUnitaryRep G d) (mv : Fin 4 → V → V) (U : V × Fin 4 → G) (z : V)
    (μ ν : Fin 4) : ℝ := charPlaq G R (FifteenDoubles4D.hol mv U z μ ν)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma sqc_comm {d : ℕ} (R : ContUnitaryRep G d) (U : V × Fin 4 → G) (z : V) (μ ν : Fin 4) :
    sqc G R mv U z μ ν = sqc G R mv U z ν μ := by
  unfold sqc
  rw [FifteenDoubles4D.hol_inv mv U z ν μ, charPlaq_inv]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma Diagonal.sqc_act {d : ℕ} (R : ContUnitaryRep G d) (D : Diagonal mv N) (U : V × Fin 4 → G)
    (z : V) (μ ν : Fin 4) : sqc G R mv (D.mirror.act U) z μ ν
      = sqc G R mv U (D.sw z) (Equiv.swap (0 : Fin 4) 1 μ) (Equiv.swap (0 : Fin 4) 1 ν) := by
  unfold sqc; rw [D.hol_act]

/-- the six squares at every place -/
lemma sum_six [Fintype V] (f : V → Fin 4 → Fin 4 → ℝ) :
    ∑ p : V × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }, f p.1 p.2.1.1 p.2.1.2
      = ∑ z, (f z 0 1 + (f z 0 2 + f z 0 3) + (f z 1 2 + f z 1 3) + f z 2 3) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h : (Finset.univ : Finset { pq : Fin 4 × Fin 4 // pq.1 < pq.2 })
      = {⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩, ⟨(1, 2), by decide⟩,
        ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
  rw [h]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

end Diag

/-! ## Wilson's weight is positive in the mirror that exchanges time and length -/

section DiagLaw

/-- the share of this side in a square along time and length -/
def sh01 (N a : ℕ) : ℝ := if 0 < a ∧ a < N then 1 else 0
/-- in a square along the time and another direction -/
def sh0 (N a : ℕ) : ℝ := if a < N then 1 else 0
/-- in a square along the length and another direction -/
def sh1 (N a : ℕ) : ℝ := if 0 < a ∧ a ≤ N then 1 else 0
/-- in a square along the two other directions -/
def sh2 (N a : ℕ) : ℝ := if a = 0 ∨ a = N then 1 / 2 else if a < N then 1 else 0
/-- the squares that the mirror cuts in two -/
def cut (N a : ℕ) : ℝ := if a = 0 ∨ a = N then 1 else 0

lemma shares {N a b : ℕ} (hN : 0 < N) (h1 : a < 2 * N)
    (h2 : (a = 0 ∧ b = 0) ∨ (0 < a ∧ b = 2 * N - a)) :
    sh01 N b + sh01 N a + cut N a = 1 ∧ sh0 N b + sh1 N a = 1 ∧ sh1 N b + sh0 N a = 1 ∧
      sh2 N b + sh2 N a = 1 := by
  unfold sh01 sh0 sh1 sh2 cut
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | (exfalso; omega) | norm_num

lemma val_pred_eq {L : ℕ} [NeZero L] (t : ZMod L) (h : 0 < t.val) :
    (t + -1).val = t.val - 1 := by
  have h1 : t.val < L := ZMod.val_lt t
  have h2 : ((t.val - 1 : ℕ) : ZMod L) = t + -1 := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, Nat.cast_one, sub_eq_add_neg]
  rw [← h2, ZMod.val_cast_of_lt (by omega)]

variable {V : Type*} {mv : Fin 4 → V → V} {N : ℕ} [NeZero N] [NeZero (2 * N)]

/-- What this side of the mirror holds. -/
lemma Diagonal.near {G : Type*} (D : Diagonal mv N) {U W : V × Fin 4 → G}
    (h : ∀ e, D.mirror.pos e ∨ D.mirror.im e = e → U e = W e) :
    (∀ z, (D.dif z).val < N → U (z, 0) = W (z, 0)) ∧
    (∀ z, 0 < (D.dif z).val → (D.dif z).val ≤ N → U (z, 1) = W (z, 1)) ∧
    (∀ z, (D.dif z).val ≤ N → U (z, 2) = W (z, 2)) ∧
    ∀ z, (D.dif z).val ≤ N → U (z, 3) = W (z, 3) := by
  have key : ∀ (c : Fin 4) (z : V), c ≠ 0 → c ≠ 1 → Equiv.swap (0 : Fin 4) 1 c = c →
      (D.dif z).val ≤ N → U (z, c) = W (z, c) := by
    intro c z h0 h1 hs hz
    refine h _ ?_
    by_cases h4 : (D.dif z).val = 0 ∨ (D.dif z).val = N
    · right; simp only [Diagonal.mirror, D.walls z h4, hs]
    · left
      have h5 : 0 < (D.dif z).val ∧ (D.dif z).val < N := by omega
      exact Or.inr (Or.inr ⟨h0, h1, h5.1, h5.2⟩)
  refine ⟨fun z hz ↦ h _ (Or.inl (Or.inl ⟨rfl, hz⟩)),
    fun z h1 h2 ↦ h _ (Or.inl (Or.inr (Or.inl ⟨rfl, h1, h2⟩))),
    fun z hz ↦ key 2 z (by decide) (by decide) (by decide) hz,
    fun z hz ↦ key 3 z (by decide) (by decide) (by decide) hz⟩

omit [NeZero N] in
lemma Diagonal.val_zero (D : Diagonal mv N) (z : V) (h : (D.dif z).val < N) :
    (D.dif (mv 0 z)).val = (D.dif z).val + 1 := by
  rw [D.dif_mv]; simp only [ite_true]; exact val_succ_eq _ (by omega)

omit [NeZero N] in
lemma Diagonal.val_one (D : Diagonal mv N) (z : V) (h : 0 < (D.dif z).val) :
    (D.dif (mv 1 z)).val = (D.dif z).val - 1 := by
  rw [D.dif_mv]
  have e1 : (1 : Fin 4) ≠ 0 := by decide
  simp only [e1, ite_false, ite_true]; exact val_pred_eq _ h

omit [NeZero N] [NeZero (2 * N)] in
lemma Diagonal.val_rest (D : Diagonal mv N) (z : V) {c : Fin 4} (h0 : c ≠ 0) (h1 : c ≠ 1) :
    (D.dif (mv c z)).val = (D.dif z).val := by
  rw [D.dif_mv]; simp only [h0, h1, ite_false, add_zero]

variable [Fintype V]
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- what lies on this side of the mirror -/
def Diagonal.halfD {d : ℕ} (R : ContUnitaryRep G d) (D : Diagonal mv N) (U : V × Fin 4 → G) : ℝ :=
  ∑ z, (sh01 N (D.dif z).val * sqc G R mv U z 0 1
    + sh0 N (D.dif z).val * (sqc G R mv U z 0 2 + sqc G R mv U z 0 3)
    + sh1 N (D.dif z).val * (sqc G R mv U z 1 2 + sqc G R mv U z 1 3)
    + sh2 N (D.dif z).val * sqc G R mv U z 2 3)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- **THE BOX IS THIS SIDE, TIMES ITS IMAGE, TIMES THE SQUARES THAT THE MIRROR CUTS.** -/
lemma Diagonal.wave_split {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (D : Diagonal mv N)
    (U : V × Fin 4 → G) :
    wave G R β mv U = Real.exp (β * D.halfD G R (D.mirror.act U)) * Real.exp (β * D.halfD G R U)
      * Real.exp (β * ∑ z, cut N (D.dif z).val * sqc G R mv U z 0 1) := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have s0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have s1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have s2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have s3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  let σ : V ≃ V := ⟨D.sw, D.sw, D.sw_sw, D.sw_sw⟩
  have e1 : D.halfD G R (D.mirror.act U)
      = ∑ z, (sh01 N (-D.dif z).val * sqc G R mv U z 0 1
        + sh0 N (-D.dif z).val * (sqc G R mv U z 1 2 + sqc G R mv U z 1 3)
        + sh1 N (-D.dif z).val * (sqc G R mv U z 0 2 + sqc G R mv U z 0 3)
        + sh2 N (-D.dif z).val * sqc G R mv U z 2 3) := by
    unfold Diagonal.halfD
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change sh01 N (D.dif (D.sw z)).val * sqc G R mv (D.mirror.act U) (D.sw z) 0 1
      + sh0 N (D.dif (D.sw z)).val * (sqc G R mv (D.mirror.act U) (D.sw z) 0 2
        + sqc G R mv (D.mirror.act U) (D.sw z) 0 3)
      + sh1 N (D.dif (D.sw z)).val * (sqc G R mv (D.mirror.act U) (D.sw z) 1 2
        + sqc G R mv (D.mirror.act U) (D.sw z) 1 3)
      + sh2 N (D.dif (D.sw z)).val * sqc G R mv (D.mirror.act U) (D.sw z) 2 3 = _
    simp only [D.sqc_act G R, s0, s1, s2, s3, D.sw_sw, D.dif_sw]
    rw [sqc_comm G R (mv := mv) U z 1 0]
  have e0 : wave G R β mv U = Real.exp (β * ∑ p : V × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 },
    sqc G R mv U p.1 p.2.1.1 p.2.1.2) := rfl
  rw [e0, sum_six (f := fun z μ ν ↦ sqc G R mv U z μ ν), ← Real.exp_add, ← Real.exp_add, ← mul_add,
    ← mul_add, e1]
  congr 2
  unfold Diagonal.halfD
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h2 : ((D.dif z).val = 0 ∧ (-D.dif z).val = 0) ∨
      (0 < (D.dif z).val ∧ (-D.dif z).val = 2 * N - (D.dif z).val) := by
    rw [val_neg_eq]
    by_cases h : (D.dif z).val = 0
    · exact Or.inl ⟨h, by rw [ite_eq_left h]⟩
    · exact Or.inr ⟨by omega, by rw [ite_eq_right h]⟩
  obtain ⟨h3, h4, h5, h6⟩ := shares hN (ZMod.val_lt (D.dif z)) h2
  linear_combination (-(sqc G R mv U z 0 1)) * h3
    + (-(sqc G R mv U z 1 2 + sqc G R mv U z 1 3)) * h4
    + (-(sqc G R mv U z 0 2 + sqc G R mv U z 0 3)) * h5 + (-(sqc G R mv U z 2 3)) * h6

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
lemma Diagonal.halfD_sees {d : ℕ} (R : ContUnitaryRep G d) (D : Diagonal mv N) :
    D.mirror.Sees (D.halfD G R) := by
  intro U W h
  obtain ⟨u0, u1, u2, u3⟩ := D.near h
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have n20 : (2 : Fin 4) ≠ 0 := by decide
  have n21 : (2 : Fin 4) ≠ 1 := by decide
  have n30 : (3 : Fin 4) ≠ 0 := by decide
  have n31 : (3 : Fin 4) ≠ 1 := by decide
  unfold Diagonal.halfD
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have r2 := D.val_rest z n20 n21
  have r3 := D.val_rest z n30 n31
  congr 1
  · congr 1
    · congr 1
      · unfold sh01
        by_cases ha : 0 < (D.dif z).val ∧ (D.dif z).val < N
        · have v0 := D.val_zero z ha.2
          have v1 := D.val_one z ha.1
          congr 1
          unfold sqc FifteenDoubles4D.hol
          rw [u0 z ha.2, u1 _ (by omega) (by omega), u0 (mv 1 z) (by omega), u1 z ha.1 ha.2.le]
        · rw [ite_eq_right ha, zero_mul, zero_mul]
      · unfold sh0
        by_cases ha : (D.dif z).val < N
        · have v0 := D.val_zero z ha
          congr 1
          unfold sqc FifteenDoubles4D.hol
          rw [u0 z ha, u2 (mv 0 z) (by omega), u0 (mv 2 z) (by omega), u2 z ha.le,
            u3 (mv 0 z) (by omega), u0 (mv 3 z) (by omega), u3 z ha.le]
        · rw [ite_eq_right ha, zero_mul, zero_mul]
    · unfold sh1
      by_cases ha : 0 < (D.dif z).val ∧ (D.dif z).val ≤ N
      · have v1 := D.val_one z ha.1
        congr 1
        unfold sqc FifteenDoubles4D.hol
        rw [u1 z ha.1 ha.2, u2 (mv 1 z) (by omega), u1 (mv 2 z) (by omega) (by omega), u2 z ha.2,
          u3 (mv 1 z) (by omega), u1 (mv 3 z) (by omega) (by omega), u3 z ha.2]
      · rw [ite_eq_right ha, zero_mul, zero_mul]
  · unfold sh2
    by_cases ha : (D.dif z).val ≤ N
    · congr 1
      unfold sqc FifteenDoubles4D.hol
      rw [u2 z ha, u3 (mv 2 z) (by omega), u2 (mv 3 z) (by omega), u3 z ha]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- the two links of a square that is cut which lie on this side -/
def Diagonal.corner {G : Type*} [Group G] (D : Diagonal mv N) (z : V) (U : V × Fin 4 → G) : G :=
  if (D.dif z).val = 0 then U (z, 0) * U (mv 0 z, 1) else U (z, 1) * U (mv 1 z, 0)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [Fintype V] in
/-- A square that the mirror cuts is its half on this side times the image of the same half. -/
lemma Diagonal.sqc_cut {d : ℕ} (R : ContUnitaryRep G d) (D : Diagonal mv N) (U : V × Fin 4 → G)
    (z : V) (hz : (D.dif z).val = 0 ∨ (D.dif z).val = N) :
    sqc G R mv U z 0 1
      = charPlaq G R (D.corner z U * (D.corner z (D.mirror.act U))⁻¹) := by
  have s0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have s1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have hw := D.walls z hz
  unfold sqc FifteenDoubles4D.hol Diagonal.corner
  by_cases h0 : (D.dif z).val = 0
  · simp only [h0, ite_true, D.act_apply, s0, s1, hw, D.sw_mv]
    congr 1; group
  · simp only [h0, ite_false, D.act_apply, s0, s1, hw, D.sw_mv]
    rw [← charPlaq_inv]
    congr 1; group

omit [Fintype V] in
lemma Diagonal.corner_sees {G : Type*} [Group G] (D : Diagonal mv N) {U W : V × Fin 4 → G}
    (h : ∀ e, D.mirror.pos e ∨ D.mirror.im e = e → U e = W e) (z : V)
    (hz : (D.dif z).val = 0 ∨ (D.dif z).val = N) : D.corner z U = D.corner z W := by
  obtain ⟨u0, u1, u2, u3⟩ := D.near h
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  unfold Diagonal.corner
  by_cases h0 : (D.dif z).val = 0
  · have v0 := D.val_zero z (by omega)
    simp only [h0, ite_true]
    rw [u0 z (by omega), u1 (mv 0 z) (by omega) (by omega)]
  · have v1 := D.val_one z (by omega)
    simp only [h0, ite_false]
    rw [u1 z (by omega) (by omega), u0 (mv 1 z) (by omega)]

omit [T2Space G] in
/-- **THE SECOND MIRROR.** For every compact group, every continuous unitary representation and
every setting `β` that is not negative: on a box with a diagonal, what looks only at one side of the
diagonal, times its own image, has a mean that is not negative. -/
theorem Diagonal.positive {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (D : Diagonal mv N) {F : (V × Fin 4 → G) → ℝ} (hF : Continuous F) (sF : D.mirror.Sees F) :
    0 ≤ ∫ U, F (D.mirror.act U) * F U * wave G R β mv U
      ∂(Measure.pi fun _ : V × Fin 4 ↦ probHaar G) := by
  classical
  set m := D.mirror with hm
  set μ : Measure (V × Fin 4 → G) := Measure.pi fun _ ↦ probHaar G with hμ
  let ι : Type _ := { z : V // (D.dif z).val = 0 ∨ (D.dif z).val = N }
  let near : (V × Fin 4 → G) → ℝ := fun U ↦ Real.exp (β * D.halfD G R U)
  have csq : ∀ z μ ν, Continuous fun U ↦ sqc G R mv U z μ ν := fun z μ ν ↦
    (continuous_charPlaq G R).comp (continuous_hol G _ _ _ _)
  have cnear : Continuous near := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun z _ ↦ ?_))
    exact (((continuous_const.mul (csq _ _ _)).add (continuous_const.mul ((csq _ _ _).add
      (csq _ _ _)))).add (continuous_const.mul ((csq _ _ _).add (csq _ _ _)))).add
      (continuous_const.mul (csq _ _ _))
  have snear : m.Sees near := fun U W h ↦ by simp only [near]; rw [D.halfD_sees G R U W h]
  have ccor : ∀ z, Continuous fun U : V × Fin 4 → G ↦ D.corner z U := by
    intro z
    unfold Diagonal.corner
    split_ifs
    · exact (continuous_apply _).mul (continuous_apply _)
    · exact (continuous_apply _).mul (continuous_apply _)
  have cact : Continuous (m.act (G := G)) := m.continuous_act G
  have hint : ∀ {A : (V × Fin 4 → G) → ℝ}, Continuous A → Integrable A μ :=
    fun hA ↦ hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let base : (V × Fin 4 → G) → ℝ := fun U ↦ F (m.act U) * F U * (near (m.act U) * near U)
  have cbase : Continuous base :=
    ((hF.comp cact).mul hF).mul ((cnear.comp cact).mul cnear)
  let P : ℕ → (V × Fin 4 → G) → ℝ := fun K U ↦
    ∏ z : ι, wPoly G R β K (D.corner z.1 U * (D.corner z.1 (m.act U))⁻¹)
  have cP : ∀ K, Continuous (P K) := fun K ↦ continuous_finsetProd _ fun z _ ↦
    (continuous_wPoly G R β K).comp ((ccor z.1).mul ((ccor z.1).comp cact).inv)
  -- every cut-off weight gives a sum of squares
  have hK : ∀ K, 0 ≤ ∫ U, base U * P K U ∂μ := by
    intro K
    let H : (ι → PolyMode d K) → (V × Fin 4 → G) → ℝ := fun Γ U ↦
      F U * near U * ∏ z : ι, polyModeFn G R β (Γ z) (D.corner z.1 U)
    have cH : ∀ Γ, Continuous (H Γ) := fun Γ ↦ (hF.mul cnear).mul
      (continuous_finsetProd _ fun z _ ↦ (continuous_polyModeFn G R β (Γ z)).comp (ccor z.1))
    have sH : ∀ Γ, m.Sees (H Γ) := by
      intro Γ U W h
      simp only [H]
      rw [sF U W h, snear U W h]
      congr 1
      exact Finset.prod_congr rfl fun z _ ↦ by rw [D.corner_sees h z.1 z.2]
    have e : ∀ U, base U * P K U = ∑ Γ : ι → PolyMode d K, H Γ (m.act U) * H Γ U := by
      intro U
      have e1 : P K U = ∑ Γ : ι → PolyMode d K, ∏ z : ι,
          (polyModeFn G R β (Γ z) (D.corner z.1 U)
            * polyModeFn G R β (Γ z) (D.corner z.1 (m.act U))) := by
        simp only [P]
        rw [← Fintype.prod_sum (f := fun (z : ι) (γ : PolyMode d K) ↦
          polyModeFn G R β γ (D.corner z.1 U) * polyModeFn G R β γ (D.corner z.1 (m.act U)))]
        exact Finset.prod_congr rfl fun z _ ↦ wPoly_mul_inv_eq_sum G R hβ _ _
      rw [e1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      simp only [base, H]; ring
    simp_rw [e]
    have iH : ∀ Γ ∈ (Finset.univ : Finset (ι → PolyMode d K)),
        Integrable (fun U ↦ H Γ (m.act U) * H Γ U) μ :=
      fun Γ _ ↦ hint (((cH Γ).comp cact).mul (cH Γ))
    rw [integral_finsetSum _ iH]
    exact Finset.sum_nonneg fun Γ _ ↦ m.square_nonneg G (cH Γ) (sH Γ)
  -- the cut-off is taken away
  let C : ℝ := Real.exp (β * ((d : ℝ) + 1)) ^ Fintype.card ι
  have hC : 0 < C := pow_pos (Real.exp_pos _) _
  have hlim : ∀ U, Tendsto (fun K ↦ base U * P K U) atTop
      (𝓝 (C * (F (m.act U) * F U * wave G R β mv U))) := by
    intro U
    have e2 : C * (F (m.act U) * F U * wave G R β mv U)
        = base U * ∏ z : ι, Real.exp (β * shiftedChar G R
          (D.corner z.1 U * (D.corner z.1 (m.act U))⁻¹)) := by
      have e3 : ∏ z : ι, Real.exp (β * shiftedChar G R
          (D.corner z.1 U * (D.corner z.1 (m.act U))⁻¹))
          = C * Real.exp (β * ∑ z, cut N (D.dif z).val * sqc G R mv U z 0 1) := by
        have e4 : ∑ z, cut N (D.dif z).val * sqc G R mv U z 0 1
            = ∑ z : ι, sqc G R mv U z.1 0 1 := by
          have e6 : ∀ z, cut N (D.dif z).val * sqc G R mv U z 0 1
              = if (D.dif z).val = 0 ∨ (D.dif z).val = N then sqc G R mv U z 0 1 else 0 := by
            intro z; unfold cut; split_ifs <;> ring
          rw [Finset.sum_congr rfl fun z _ ↦ e6 z, ← Finset.sum_filter]
          exact Finset.sum_subtype _ (fun z ↦ by simp) _
        rw [e4]
        have e5 : ∀ z : ι, Real.exp (β * shiftedChar G R
            (D.corner z.1 U * (D.corner z.1 (m.act U))⁻¹))
            = Real.exp (β * ((d : ℝ) + 1)) * Real.exp (β * sqc G R mv U z.1 0 1) := by
          intro z
          rw [← Real.exp_add, D.sqc_cut G R U z.1 z.2]
          congr 1
          unfold shiftedChar; ring
        rw [Finset.prod_congr rfl fun z _ ↦ e5 z, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, ← Real.exp_sum, Finset.mul_sum]
      rw [e3, D.wave_split G R β U]
      simp only [base, near]; ring
    rw [e2]
    exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun z _ ↦ tendsto_wPoly G R β _)
  have hbound : ∀ K U, ‖base U * P K U‖
      ≤ |base U| * Real.exp (β * (2 * (d : ℝ) + 1)) ^ Fintype.card ι := by
    intro K U
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : 0 ≤ P K U := Finset.prod_nonneg fun z _ ↦
      zero_le_one.trans (wPoly_bounds G R hβ K _).1
    rw [abs_of_nonneg h1, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun z _ ↦ zero_le_one.trans (wPoly_bounds G R hβ K _).1)
      fun z _ ↦ (wPoly_bounds G R hβ K _).2
  have hT := tendsto_integral_of_dominated_convergence
    (fun U ↦ |base U| * Real.exp (β * (2 * (d : ℝ) + 1)) ^ Fintype.card ι)
    (fun K ↦ (cbase.mul (cP K)).aestronglyMeasurable)
    ((hint cbase.abs).mul_const _) (fun K ↦ Filter.Eventually.of_forall fun U ↦ hbound K U)
    (Filter.Eventually.of_forall fun U ↦ hlim U)
  have h0 := ge_of_tendsto' hT hK
  rw [integral_const_mul] at h0
  exact nonneg_of_mul_nonneg_right h0 hC

end DiagLaw

/-! ## The box that is crossed through time and length at once has the second mirror -/

section CrossedDiagonal

/-- the sides of a box whose time is as long as its first side -/
def dia (L A B : ℕ) : Fin 4 → ℕ := ![L, L, A, B]

/-- the crossing through the wall of the time and the wall of the length, both at once -/
def both : Fin 4 → ZMod 2 := ![1, 1, 0, 0]

/-- the crossing through the wall of the length alone -/
def lengthOnly : Fin 4 → ZMod 2 := ![0, 1, 0, 0]

/-- time and length exchanged -/
def swPlace {L A B : ℕ} (x : Site4D (dia L A B)) : Site4D (dia L A B) := fun μ ↦
  match μ with
  | 0 => (x 1 : ZMod L)
  | 1 => (x 0 : ZMod L)
  | 2 => x 2
  | 3 => x 3

/-- By how much the time is ahead of the length. The second copy lies `L` strokes further on. -/
def ahead {L A B : ℕ} (z : Site4D (dia L A B) × ZMod 2) : ZMod (2 * L) :=
  ((ZMod.val (n := L) (z.1 0) : ℤ) - (ZMod.val (n := L) (z.1 1) : ℤ) + L * (z.2.val : ℤ) : ℤ)

lemma ahead_eq {L A B : ℕ} (z : Site4D (dia L A B) × ZMod 2) (a b : ZMod L) (c : ZMod 2)
    (h0 : z.1 0 = a) (h1 : z.1 1 = b) (h2 : z.2 = c) :
    ahead z = (((a.val : ℤ) - (b.val : ℤ) + L * (c.val : ℤ) : ℤ) : ZMod (2 * L)) := by
  subst h0 h1 h2; rfl

lemma fin4_cases (μ : Fin 4) : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by revert μ; decide

lemma two_mul_cast (L : ℕ) (k : ℤ) : ((2 * (L : ℤ) * k : ℤ) : ZMod (2 * L)) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨k, by push_cast; ring⟩

lemma val_add_one_two (c : ZMod 2) : ∃ k : ℤ, ((c + 1).val : ℤ) = c.val + 1 - 2 * k := by
  rcases zmod2_cases c with rfl | rfl
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

lemma val_step {L : ℕ} [NeZero L] (t : ZMod L) :
    (t + 1 = 0 ∧ (t + 1).val = 0 ∧ t.val + 1 = L) ∨ (t + 1 ≠ 0 ∧ (t + 1).val = t.val + 1) := by
  have h1 : t.val < L := ZMod.val_lt t
  by_cases h : t.val + 1 < L
  · right
    have h2 := val_succ_eq t h
    refine ⟨fun h3 ↦ ?_, h2⟩
    rw [h3, ZMod.val_zero] at h2; omega
  · left
    have h2 : t.val + 1 = L := by omega
    have h3 : t + 1 = 0 := by
      have h4 : ((t.val + 1 : ℕ) : ZMod L) = 0 := by rw [h2, ZMod.natCast_self]
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h4; exact h4
    exact ⟨h3, by rw [h3, ZMod.val_zero], h2⟩

lemma shift_same {N : Fin 4 → ℕ} (x : Site4D N) (μ : Fin 4) : shiftSite4D x μ μ = x μ + 1 := by
  simp [shiftSite4D]

lemma shift_ne {N : Fin 4 → ℕ} (x : Site4D N) {μ ν : Fin 4} (h : ν ≠ μ) :
    shiftSite4D x μ ν = x ν := by simp [shiftSite4D, h]

/-- **THE CROSSED BOX HAS A DIAGONAL.** In the box that two copies make when they are crossed
through the wall of the time and the wall of the length at once, the exchange of time and length
leaves two sets of places where they are: the diagonal of the first copy, and the diagonal of the
second. In one copy alone the second of these walls is missing. -/
def crossedDiagonal (L A B : ℕ) [NeZero L] [NeZero (2 * L)] :
    Diagonal (crossed (dia L A B) both) L where
  dif := ahead
  sw z := (swPlace z.1, z.2)
  sw_sw z := by
    refine Prod.ext ?_ rfl
    funext μ
    rcases fin4_cases μ with rfl | rfl | rfl | rfl <;> rfl
  dif_sw z := by
    rw [ahead_eq (swPlace z.1, z.2) (z.1 1) (z.1 0) z.2 rfl rfl rfl,
      ahead_eq z (z.1 0) (z.1 1) z.2 rfl rfl rfl, ← Int.cast_neg, ← sub_eq_zero, ← Int.cast_sub]
    have : ((ZMod.val (n := L) (z.1 1) : ℤ) - (ZMod.val (n := L) (z.1 0) : ℤ)
        + L * (z.2.val : ℤ)) - -((ZMod.val (n := L) (z.1 0) : ℤ) - (ZMod.val (n := L) (z.1 1) : ℤ)
        + L * (z.2.val : ℤ)) = 2 * (L : ℤ) * z.2.val := by ring
    rw [this]; exact two_mul_cast L _
  sw_mv μ z := by
    rcases z with ⟨x, c⟩
    have s0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
    have s1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
    have s2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    have s3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · rw [s0]
      refine Prod.ext ?_ rfl
      funext ν
      rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> rfl
    · rw [s1]
      refine Prod.ext ?_ rfl
      funext ν
      rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> rfl
    · rw [s2]
      refine Prod.ext ?_ rfl
      funext ν
      rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> rfl
    · rw [s3]
      refine Prod.ext ?_ rfl
      funext ν
      rcases fin4_cases ν with rfl | rfl | rfl | rfl <;> rfl
  dif_mv μ z := by
    rcases z with ⟨x, c⟩
    obtain ⟨a, ha⟩ : ∃ a : ZMod L, x 0 = a := ⟨x 0, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ZMod L, x 1 = b := ⟨x 1, rfl⟩
    rw [ahead_eq (x, c) a b c ha hb rfl]
    obtain ⟨k, hk⟩ := val_add_one_two c
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · -- a step in time
      have a1 : (crossed (dia L A B) both 0 (x, c)).1 0 = (a + 1 : ZMod L) := by rw [← ha]; rfl
      have a2 : (crossed (dia L A B) both 0 (x, c)).1 1 = b := by rw [← hb]; rfl
      simp only [ite_true]
      rcases val_step a with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · have a3 : (crossed (dia L A B) both 0 (x, c)).2 = c + 1 := by
          rw [crossed_snd]; exact ite_eq_left (by rw [← ha] at h1; exact h1)
        have em : ((((a.val : ℤ) - (b.val : ℤ) + L * (c.val : ℤ) : ℤ) : ZMod (2 * L)) + 1)
            = (((a.val : ℤ) - (b.val : ℤ) + L * (c.val : ℤ) + 1 : ℤ) : ZMod (2 * L)) := by
          rw [Int.cast_add _ (1 : ℤ), Int.cast_one]
        rw [ahead_eq _ _ _ _ a1 a2 a3, h2, em, ← sub_eq_zero, ← Int.cast_sub]
        have : (((0 : ℕ) : ℤ) - (b.val : ℤ) + L * ((c + 1).val : ℤ))
            - ((a.val : ℤ) - (b.val : ℤ) + L * (c.val : ℤ) + 1) = 2 * (L : ℤ) * (-k) := by
          rw [hk]
          have h4 : (a.val : ℤ) + 1 = L := by exact_mod_cast h3
          push_cast
          linear_combination (-1 : ℤ) * h4
        rw [this]; exact two_mul_cast L _
      · have a3 : (crossed (dia L A B) both 0 (x, c)).2 = c := by
          rw [crossed_snd]; exact ite_eq_right (by rw [← ha] at h1; exact h1)
        rw [ahead_eq _ _ _ _ a1 a2 a3, h2]
        push_cast; ring
    · -- a step in length
      have e10 : (1 : Fin 4) ≠ 0 := by decide
      have a1 : (crossed (dia L A B) both 1 (x, c)).1 0 = a := by rw [← ha]; rfl
      have a2 : (crossed (dia L A B) both 1 (x, c)).1 1 = (b + 1 : ZMod L) := by rw [← hb]; rfl
      simp only [e10, ite_false, ite_true]
      rcases val_step b with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · have a3 : (crossed (dia L A B) both 1 (x, c)).2 = c + 1 := by
          rw [crossed_snd]; exact ite_eq_left (by rw [← hb] at h1; exact h1)
        have em : ((((a.val : ℤ) - (b.val : ℤ) + L * (c.val : ℤ) : ℤ) : ZMod (2 * L)) + -1)
            = (((a.val : ℤ) - (b.val : ℤ) + L * (c.val : ℤ) + -1 : ℤ) : ZMod (2 * L)) := by
          rw [Int.cast_add _ (-1 : ℤ), Int.cast_neg, Int.cast_one]
        rw [ahead_eq _ _ _ _ a1 a2 a3, h2, em, ← sub_eq_zero, ← Int.cast_sub]
        have : ((a.val : ℤ) - ((0 : ℕ) : ℤ) + L * ((c + 1).val : ℤ))
            - ((a.val : ℤ) - (b.val : ℤ) + L * (c.val : ℤ) + -1) = 2 * (L : ℤ) * (1 - k) := by
          rw [hk]
          have h4 : (b.val : ℤ) + 1 = L := by exact_mod_cast h3
          push_cast
          linear_combination h4
        rw [this]; exact two_mul_cast L _
      · have a3 : (crossed (dia L A B) both 1 (x, c)).2 = c := by
          rw [crossed_snd]; exact ite_eq_right (by rw [← hb] at h1; exact h1)
        rw [ahead_eq _ _ _ _ a1 a2 a3, h2]
        push_cast; ring
    · have e1 : (2 : Fin 4) ≠ 0 := by decide
      have e2 : (2 : Fin 4) ≠ 1 := by decide
      have a1 : (crossed (dia L A B) both 2 (x, c)).1 0 = a := by rw [← ha]; rfl
      have a2 : (crossed (dia L A B) both 2 (x, c)).1 1 = b := by rw [← hb]; rfl
      have a3 : (crossed (dia L A B) both 2 (x, c)).2 = c := by
        rw [crossed_snd]
        have : both 2 = 0 := rfl
        rw [this, add_zero, ite_self]
      simp only [e1, e2, ite_false, add_zero]
      rw [ahead_eq _ _ _ _ a1 a2 a3]
    · have e1 : (3 : Fin 4) ≠ 0 := by decide
      have e2 : (3 : Fin 4) ≠ 1 := by decide
      have a1 : (crossed (dia L A B) both 3 (x, c)).1 0 = a := by rw [← ha]; rfl
      have a2 : (crossed (dia L A B) both 3 (x, c)).1 1 = b := by rw [← hb]; rfl
      have a3 : (crossed (dia L A B) both 3 (x, c)).2 = c := by
        rw [crossed_snd]
        have : both 3 = 0 := rfl
        rw [this, add_zero, ite_self]
      simp only [e1, e2, ite_false, add_zero]
      rw [ahead_eq _ _ _ _ a1 a2 a3]
  walls z hz := by
    rcases z with ⟨x, c⟩
    obtain ⟨a, ha⟩ : ∃ a : ZMod L, x 0 = a := ⟨x 0, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ZMod L, x 1 = b := ⟨x 1, rfl⟩
    rw [ahead_eq (x, c) a b c ha hb rfl] at hz
    have la : a.val < L := ZMod.val_lt a
    have lb : b.val < L := ZMod.val_lt b
    have hc : c.val < 2 := ZMod.val_lt c
    set K : ℤ := (a.val : ℤ) - (b.val : ℤ) + L * (c.val : ℤ) with hK
    have key : (2 * L : ℤ) ∣ K ∨ (2 * L : ℤ) ∣ K - L := by
      rcases hz with h | h
      · left
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * L)).mp ((ZMod.val_eq_zero _).mp h)
        push_cast at this; exact this
      · right
        have h1 : (K : ZMod (2 * L)) = ((L : ℕ) : ZMod (2 * L)) := by
          rw [← ZMod.natCast_zmod_val (K : ZMod (2 * L)), h]
        have h3 : ((K - L : ℤ) : ZMod (2 * L)) = 0 := by
          rw [Int.cast_sub, h1]; push_cast; ring
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * L)).mp h3
        push_cast at this; exact this
    have heq : a.val = b.val := by
      have hL : (0 : ℤ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
      have hc' : c.val = 0 ∨ c.val = 1 := by omega
      have la' : (a.val : ℤ) < L := by exact_mod_cast la
      have lb' : (b.val : ℤ) < L := by exact_mod_cast lb
      have la0 : (0 : ℤ) ≤ a.val := Int.natCast_nonneg _
      have lb0 : (0 : ℤ) ≤ b.val := Int.natCast_nonneg _
      have small : ∀ k : ℤ, (a.val : ℤ) - b.val = 2 * L * k → a.val = b.val := by
        intro k hk
        have h1 : k = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h5 | h5
          · have : k ≤ -1 := by omega
            nlinarith
          · have : 1 ≤ k := by omega
            nlinarith
        rw [h1, mul_zero] at hk; omega
      have odd : ∀ k : ℤ, (a.val : ℤ) - b.val = 2 * L * k + L → a.val = b.val := by
        intro k hk
        exfalso
        have h5 : -1 < k := by by_contra hneg; push Not at hneg; nlinarith
        have h6 : k < 0 := by by_contra hneg; push Not at hneg; nlinarith
        omega
      rcases key with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rcases hc' with h | h <;> rw [hK, h] at hk <;>
        push_cast at hk
      · exact small k (by linarith)
      · exact odd (k - 1) (by linarith)
      · exact odd k (by linarith)
      · exact small k (by linarith)
    have hx : (x 0 : ZMod L) = (x 1 : ZMod L) := by
      rw [ha, hb]; exact ZMod.val_injective L heq
    refine Prod.ext ?_ rfl
    funext μ
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · exact hx.symm
    · exact hx
    · rfl
    · rfl

end CrossedDiagonal

/-! ## The crossing of the time cannot be seen -/

section CrossingUnseen

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- a field, with its places and its four directions named anew -/
def renamed {G : Type*} {V V' : Type*} (e : V ≃ V') (σ : Equiv.Perm (Fin 4)) (U : V × Fin 4 → G) :
    V' × Fin 4 → G := fun p ↦ U (e.symm p.1, σ.symm p.2)

omit [T2Space G] [SecondCountableTopology G] in
/-- Totals and means know neither the names of the places nor which move is called time. -/
lemma integral_renamed {V V' : Type*} [Fintype V] [Fintype V'] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (e : V ≃ V') (σ : Equiv.Perm (Fin 4))
    (h : ∀ μ x, e (mv μ x) = mv' (σ μ) (e x)) (F : (V' × Fin 4 → G) → ℝ) :
    ∫ U, F U * wave G R β mv' U ∂(Measure.pi fun _ : V' × Fin 4 ↦ probHaar G)
      = ∫ U, F (renamed e σ U) * wave G R β mv U ∂(Measure.pi fun _ : V × Fin 4 ↦ probHaar G) := by
  let e4 : V × Fin 4 ≃ V' × Fin 4 := e.prodCongr σ
  let me : (V × Fin 4 → G) ≃ᵐ (V' × Fin 4 → G) := MeasurableEquiv.piCongrLeft (fun _ ↦ G) e4
  have hmp : MeasurePreserving me (Measure.pi fun _ : V × Fin 4 ↦ probHaar G)
      (Measure.pi fun _ : V' × Fin 4 ↦ probHaar G) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) e4
  have hme : ∀ U, me U = renamed e σ U := by
    intro U
    funext p
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ ↦ G) e4 U (e4.symm p)
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  have hh : ∀ (U : V × Fin 4 → G) x μ ν, FifteenDoubles4D.hol mv' (renamed e σ U) (e x) (σ μ) (σ ν)
      = FifteenDoubles4D.hol mv U x μ ν := by
    intro U x μ ν
    unfold FifteenDoubles4D.hol renamed
    simp only [← h, Equiv.symm_apply_apply]
  have hw : ∀ U, wave G R β mv' (renamed e σ U) = wave G R β mv U := by
    intro U
    unfold wave
    congr 2
    rw [← Equiv.sum_comp (e.prodCongr (permPlane4D σ))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨x, ⟨⟨a, b⟩, hab⟩⟩
    by_cases hlt : σ a < σ b
    · have he : (e.prodCongr (permPlane4D σ)) (x, ⟨(a, b), hab⟩) = (e x, ⟨(σ a, σ b), hlt⟩) := by
        simp [permPlane4D, hlt]
      rw [he]; dsimp only; rw [hh]
    · have hgt : σ b < σ a := lt_of_le_of_ne (not_lt.mp hlt)
        (fun heq ↦ (ne_of_lt hab) (σ.injective heq.symm))
      have he : (e.prodCongr (permPlane4D σ)) (x, ⟨(a, b), hab⟩) = (e x, ⟨(σ b, σ a), hgt⟩) := by
        simp [permPlane4D, hlt]
      rw [he]; dsimp only; rw [hh, FifteenDoubles4D.hol_inv mv U x a b, charPlaq_inv]
  rw [← hmp.map_eq, me.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ by simp only [hme, hw])

omit [T2Space G] [SecondCountableTopology G] in
lemma whole_renamed {V V' : Type*} [Fintype V] [Fintype V'] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (e : V ≃ V') (σ : Equiv.Perm (Fin 4))
    (h : ∀ μ x, e (mv μ x) = mv' (σ μ) (e x)) : whole G R β mv' = whole G R β mv := by
  have h1 := integral_renamed G R β mv mv' e σ h (fun _ ↦ 1)
  simp only [one_mul] at h1
  exact h1

omit [T2Space G] [SecondCountableTopology G] in
lemma mean_renamed {V V' : Type*} [Fintype V] [Fintype V'] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (e : V ≃ V') (σ : Equiv.Perm (Fin 4))
    (h : ∀ μ x, e (mv μ x) = mv' (σ μ) (e x)) (F : (V' × Fin 4 → G) → ℝ) :
    mean G R β mv' F = mean G R β mv (fun U ↦ F (renamed e σ U)) := by
  unfold mean
  rw [integral_renamed G R β mv mv' e σ h F, whole_renamed G R β mv mv' e σ h]

/-- the moves along the three sides of two copies of a slice, crossed along `f` -/
def sideMoves (M : Fin 3 → ℕ) (f : Fin 3 → ZMod 2) (a : Fin 3) (z : Site3D M × ZMod 2) :
    Site3D M × ZMod 2 := (shiftSite3D z.1 a, if z.1 a + 1 = 0 then z.2 + f a else z.2)

/-- the two copies, exchanged -/
def otherCopy (M : Fin 3 → ℕ) : (Site3D M × ZMod 2) ≃ (Site3D M × ZMod 2) :=
  (Equiv.refl _).prodCongr (Equiv.addRight 1)

/-- time first, then the slice with its two copies -/
def clockFirst (L : ℕ) (M : Fin 3 → ℕ) :
    (ZMod L × (Site3D M × ZMod 2)) ≃ (Site4D (cons4 L M) × ZMod 2) where
  toFun p := (consSite4D p.1 p.2.1, p.2.2)
  invFun z := (z.1 0, (Fin.tail z.1, z.2))
  left_inv p := by simp
  right_inv z := Prod.ext (consSite4D_self_tail z.1) rfl

lemma clockFirst_straight (L : ℕ) (M : Fin 3 → ℕ) (f : Fin 3 → ZMod 2) (μ : Fin 4)
    (p : ZMod L × (Site3D M × ZMod 2)) :
    clockFirst L M (seam L (sideMoves M f) id μ p)
      = crossed (cons4 L M) (Fin.cons 0 f) μ (clockFirst L M p) := by
  rcases p with ⟨t, x, c⟩
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · rw [seam_id]
    refine Prod.ext (shiftSite4D_cons_zero t x).symm ?_
    change c = if t + 1 = 0 then c + 0 else c
    rw [add_zero, ite_self]
  · rw [seam_succ]
    exact Prod.ext (shiftSite4D_cons_succ t x a).symm rfl

lemma clockFirst_crossed (L : ℕ) (M : Fin 3 → ℕ) (f : Fin 3 → ZMod 2) (μ : Fin 4)
    (p : ZMod L × (Site3D M × ZMod 2)) :
    clockFirst L M (seam L (sideMoves M f) (otherCopy M) μ p)
      = crossed (cons4 L M) (Fin.cons 1 f) μ (clockFirst L M p) := by
  rcases p with ⟨t, x, c⟩
  refine Fin.cases ?_ (fun a ↦ ?_) μ
  · rw [seam_zero]
    by_cases h : t + 1 = 0
    · rw [ite_eq_left h]
      refine Prod.ext (shiftSite4D_cons_zero t x).symm ?_
      change c + 1 = if t + 1 = 0 then c + 1 else c
      rw [ite_eq_left h]
    · rw [ite_eq_right h]
      refine Prod.ext (shiftSite4D_cons_zero t x).symm ?_
      change c = if t + 1 = 0 then c + 1 else c
      rw [ite_eq_right h]
  · rw [seam_succ]
    exact Prod.ext (shiftSite4D_cons_succ t x a).symm rfl

/-- `F` looks only at the strokes `0` to `n` of the time. -/
def Early {G : Type*} (n : ℕ) {M : Fin 3 → ℕ}
    (F : ((Site4D (cons4 (2 * n) M) × ZMod 2) × Fin 4 → G) → ℝ) : Prop :=
  ∀ U W : (Site4D (cons4 (2 * n) M) × ZMod 2) × Fin 4 → G,
    (∀ z, ZMod.val (n := 2 * n) (z.1 0) < n → U (z, 0) = W (z, 0)) →
    (∀ z (a : Fin 3), ZMod.val (n := 2 * n) (z.1 0) ≤ n → U (z, a.succ) = W (z, a.succ)) →
    F U = F W

omit [T2Space G] in
/-- **THE CROSSING OF THE TIME CANNOT BE SEEN.** Two copies of a box, crossed in any way through the
three walls of its sides, and the same two copies crossed through the wall of the time as well. For
every compact group, every setting and every size: what looks only at half of the strokes has the
same mean in both, up to `B (√(2 D) + D)`, where `1 - D` is the total of the second in units of the
first and `B` bounds what is looked at. -/
theorem crossing_unseen {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (n : ℕ) [NeZero n]
    [NeZero (2 * n)] (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] (f : Fin 3 → ZMod 2)
    {F : ((Site4D (cons4 (2 * n) M) × ZMod 2) × Fin 4 → G) → ℝ} (hF : Continuous F)
    (eF : Early n F) {B : ℝ} (hB : ∀ U, |F U| ≤ B) :
    whole G R β (crossed (cons4 (2 * n) M) (Fin.cons 1 f))
        ≤ whole G R β (crossed (cons4 (2 * n) M) (Fin.cons 0 f)) ∧
    |mean G R β (crossed (cons4 (2 * n) M) (Fin.cons 0 f)) F
        - mean G R β (crossed (cons4 (2 * n) M) (Fin.cons 1 f)) F|
      ≤ B * (Real.sqrt (2 * (1 - whole G R β (crossed (cons4 (2 * n) M) (Fin.cons 1 f))
            / whole G R β (crossed (cons4 (2 * n) M) (Fin.cons 0 f))))
        + (1 - whole G R β (crossed (cons4 (2 * n) M) (Fin.cons 1 f))
            / whole G R β (crossed (cons4 (2 * n) M) (Fin.cons 0 f)))) := by
  classical
  have h0 := clockFirst_straight (2 * n) M f
  have h1 := clockFirst_crossed (2 * n) M f
  rw [whole_renamed G R β _ _ (clockFirst (2 * n) M) 1 h0,
    whole_renamed G R β _ _ (clockFirst (2 * n) M) 1 h1,
    mean_renamed G R β _ _ (clockFirst (2 * n) M) 1 h0,
    mean_renamed G R β _ _ (clockFirst (2 * n) M) 1 h1]
  refine seam_unseen G R β (sideMoves M f) (otherCopy M) (fun a x ↦ ?_) ?_ ?_ fun U ↦ hB _
  · refine Prod.ext rfl ?_
    change (if x.1 a + 1 = 0 then x.2 + f a else x.2) + 1
      = if x.1 a + 1 = 0 then x.2 + 1 + f a else x.2 + 1
    split_ifs <;> ring
  · refine hF.comp (continuous_pi fun p ↦ ?_)
    exact continuous_apply _
  · intro U W h
    obtain ⟨u0, uS⟩ := clock_near h
    refine eF _ _ (fun z hz ↦ ?_) (fun z a hz ↦ ?_)
    · exact u0 _ _ hz
    · exact uS _ _ _ hz

end CrossingUnseen

/-! ## The second mirror in the box as it is -/

section SecondMirror

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

instance instNeZeroDia (L A B : ℕ) [hL : NeZero L] [hA : NeZero A] [hB : NeZero B] (μ : Fin 4) :
    NeZero (dia L A B μ) := by
  rcases fin4_cases μ with rfl | rfl | rfl | rfl
  · exact hL
  · exact hL
  · exact hA
  · exact hB

instance instNeZeroThree (L A B : ℕ) [hL : NeZero L] [hA : NeZero A] [hB : NeZero B] (a : Fin 3) :
    NeZero ((![L, A, B] : Fin 3 → ℕ) a) := by
  fin_cases a
  · exact hL
  · exact hA
  · exact hB

omit [T2Space G] in
/-- In the box that is crossed through time and length at once, the second mirror holds at every
size, for every compact group and every setting `β` that is not negative. -/
theorem second_mirror {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L A B : ℕ) [NeZero L]
    [NeZero (2 * L)] [NeZero A] [NeZero B]
    {F : ((Site4D (dia L A B) × ZMod 2) × Fin 4 → G) → ℝ} (hF : Continuous F)
    (sF : (crossedDiagonal L A B).mirror.Sees F) :
    0 ≤ mean G R β (crossed (dia L A B) both)
      (fun U ↦ F ((crossedDiagonal L A B).mirror.act U) * F U) :=
  div_nonneg ((crossedDiagonal L A B).positive G R hβ hF sF) (whole_pos G R β _).le

omit [T2Space G] in
/-- **THE STRAIGHT BOX HAS THE SECOND MIRROR, UP TO WHAT IT KEEPS.** The box whose first side is two
copies long, and not crossed in time: what looks only at one side of the diagonal, times its image,
has there a mean that is at least `- b² (√(2 D) + D)`, as long as the two together look only at half
of the strokes. `1 - D` is the total of the crossed box in units of the straight one. -/
theorem second_mirror_of_straight {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (n A B : ℕ) [NeZero n] [NeZero (2 * n)] [NeZero (2 * (2 * n))] [NeZero A] [NeZero B]
    {F : ((Site4D (dia (2 * n) A B) × ZMod 2) × Fin 4 → G) → ℝ} (hF : Continuous F)
    (sF : (crossedDiagonal (2 * n) A B).mirror.Sees F)
    (eF : Early (M := ![2 * n, A, B]) n
      (fun U ↦ F ((crossedDiagonal (2 * n) A B).mirror.act U) * F U))
    {b : ℝ} (hb : ∀ U, |F U| ≤ b) :
    -(b ^ 2 * (Real.sqrt (2 * (1 - whole G R β (crossed (dia (2 * n) A B) both)
          / whole G R β (crossed (dia (2 * n) A B) lengthOnly)))
        + (1 - whole G R β (crossed (dia (2 * n) A B) both)
          / whole G R β (crossed (dia (2 * n) A B) lengthOnly))))
      ≤ mean G R β (crossed (dia (2 * n) A B) lengthOnly)
        (fun U ↦ F ((crossedDiagonal (2 * n) A B).mirror.act U) * F U) := by
  have h0 := second_mirror G R hβ (2 * n) A B hF sF
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have h1 := (crossing_unseen G R β n ![2 * n, A, B] ![1, 0, 0]
    (F := fun U ↦ F ((crossedDiagonal (2 * n) A B).mirror.act U) * F U)
    ((hF.comp ((crossedDiagonal (2 * n) A B).mirror.continuous_act G)).mul hF) eF (B := b ^ 2)
    (fun U ↦ by
      rw [abs_mul, pow_two]
      exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hb0)).2
  have h2 := (abs_le.mp h1).1
  have e1 : mean G R β (crossed (cons4 (2 * n) ![2 * n, A, B]) (Fin.cons 1 ![1, 0, 0]))
      (fun U ↦ F ((crossedDiagonal (2 * n) A B).mirror.act U) * F U)
      = mean G R β (crossed (dia (2 * n) A B) both)
      (fun U ↦ F ((crossedDiagonal (2 * n) A B).mirror.act U) * F U) := rfl
  rw [e1] at h2
  have e2 : mean G R β (crossed (cons4 (2 * n) ![2 * n, A, B]) (Fin.cons 0 ![1, 0, 0]))
      (fun U ↦ F ((crossedDiagonal (2 * n) A B).mirror.act U) * F U)
      = mean G R β (crossed (dia (2 * n) A B) lengthOnly)
      (fun U ↦ F ((crossedDiagonal (2 * n) A B).mirror.act U) * F U) := rfl
  rw [e2] at h2
  have e3 : whole G R β (crossed (cons4 (2 * n) ![2 * n, A, B]) (Fin.cons 1 ![1, 0, 0]))
      = whole G R β (crossed (dia (2 * n) A B) both) := rfl
  have e4 : whole G R β (crossed (cons4 (2 * n) ![2 * n, A, B]) (Fin.cons 0 ![1, 0, 0]))
      = whole G R β (crossed (dia (2 * n) A B) lengthOnly) := rfl
  rw [e3, e4] at h2
  linarith

end SecondMirror

/-! ## The two gluings and what the box keeps -/

section Gluings

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the squares of a box -/
abbrev Squares (V : Type*) : Type _ := V × { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }

omit [T2Space G] in
/-- The cut-off totals go to the total, times one number for every square. -/
lemma tendsto_total {V : Type*} [Fintype V] {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β)
    (mv : Fin 4 → V → V) : Tendsto (fun K ↦ total G R β K mv) atTop
      (𝓝 (Real.exp (β * ((d : ℝ) + 1)) ^ Fintype.card (Squares V) * whole G R β mv)) := by
  have hlim : ∀ U : V × Fin 4 → G, Tendsto (fun K ↦ boxWeight G R β K mv U) atTop
      (𝓝 (Real.exp (β * ((d : ℝ) + 1)) ^ Fintype.card (Squares V) * wave G R β mv U)) := by
    intro U
    have e : Real.exp (β * ((d : ℝ) + 1)) ^ Fintype.card (Squares V) * wave G R β mv U
        = ∏ p : Squares V, Real.exp (β * shiftedChar G R
          (FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2)) := by
      unfold wave shiftedChar
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact tendsto_finsetProd _ fun p _ ↦ tendsto_wPoly G R β _
  have hT := tendsto_integral_of_dominated_convergence
    (μ := Measure.pi fun _ : V × Fin 4 ↦ probHaar G)
    (fun _ ↦ Real.exp (β * (2 * (d : ℝ) + 1)) ^ Fintype.card (Squares V))
    (fun K ↦ (continuous_boxWeight G R β K mv).aestronglyMeasurable) (integrable_const _)
    (fun K ↦ Filter.Eventually.of_forall fun U ↦ by
      unfold boxWeight
      have h1 : ∀ p : Squares V, 0 ≤ wPoly G R β K
          (FifteenDoubles4D.hol mv U p.1 p.2.1.1 p.2.1.2) := fun p ↦
        zero_le_one.trans (wPoly_bounds G R hβ K _).1
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun p _ ↦ h1 p), ← Finset.card_univ,
        ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun p _ ↦ h1 p) fun p _ ↦ (wPoly_bounds G R hβ K _).2)
    (Filter.Eventually.of_forall hlim)
  rw [integral_const_mul] at hT
  exact hT

omit [T2Space G] in
lemma whole_eq_of_total {V V' : Type*} [Fintype V] [Fintype V'] {d : ℕ} (R : ContUnitaryRep G d)
    {β : ℝ} (hβ : 0 ≤ β) (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V')
    (hc : Fintype.card V = Fintype.card V') (h : ∀ K, total G R β K mv = total G R β K mv') :
    whole G R β mv = whole G R β mv' := by
  have h1 := tendsto_total G R hβ mv
  have h2 := tendsto_total G R hβ mv'
  have hc2 : Fintype.card (Squares V) = Fintype.card (Squares V') := by
    rw [Fintype.card_prod, Fintype.card_prod, hc]
  simp_rw [h] at h1
  rw [hc2] at h1
  exact mul_left_cancel₀ (pow_pos (Real.exp_pos _) _).ne' (tendsto_nhds_unique h1 h2)

/-- the half turn along the first side -/
def firstHalf (N : ℕ) : Fin 3 → ℤ := half (fun _ ↦ N) (FifteenDoubles4D.ext (fun _ : Fin 1 ↦ 1))

lemma firstHalf_zero (N : ℕ) : firstHalf N 0 = N := by simp [firstHalf, half, FifteenDoubles4D.ext]
lemma firstHalf_one (N : ℕ) : firstHalf N 1 = 0 := by simp [firstHalf, half, FifteenDoubles4D.ext]
lemma firstHalf_two (N : ℕ) : firstHalf N 2 = 0 := by simp [firstHalf, half, FifteenDoubles4D.ext]

omit [T2Space G] [SecondCountableTopology G] in
/-- The box that is crossed through time and length at once is the box of one copy's time over the
doubled slice, moved by half its first side as the time closes. -/
lemma total_both {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K N : ℕ) [NeZero N] [NeZero (2 * N)] :
    total G R β K (crossed (dia N (2 * N) (2 * N)) both)
      = tot G R β K N (fun _ ↦ 2 * N) (firstHalf N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hf : both ≠ 0 := by intro h; have := congrFun h 0; exact absurd this (by decide)
  unfold tot
  refine total_eq_of_reach G R β K _ _ (reachCrossed _ both) (reachSite N (fun _ ↦ 2 * N) _)
    (reachCrossed_surjective _ both hf) (reachSite_surjective N _ _)
    (reachCrossed_step _ both) (reachSite_step hN _ _) (Equiv.refl _) fun w w' ↦ ?_
  rw [reachCrossed_eq_iff, reachSite_eq_iff hN]
  have hsum : ∀ q : Fin 4 → ℤ, ∑ μ, both μ * ((q μ : ℤ) : ZMod 2) = ((q 0 + q 1 : ℤ) : ZMod 2) := by
    intro q
    rw [Fin.sum_univ_four]
    have b0 : both 0 = 1 := rfl
    have b1 : both 1 = 1 := rfl
    have b2 : both 2 = 0 := rfl
    have b3 : both 3 = 0 := rfl
    rw [b0, b1, b2, b3]; push_cast; ring
  have d0 : (dia N (2 * N) (2 * N) 0 : ℕ) = N := rfl
  have d1 : (dia N (2 * N) (2 * N) 1 : ℕ) = N := rfl
  have d2 : (dia N (2 * N) (2 * N) 2 : ℕ) = 2 * N := rfl
  have d3 : (dia N (2 * N) (2 * N) 3 : ℕ) = 2 * N := rfl
  constructor
  · rintro ⟨q, hq, h0⟩
    rw [hsum] at h0
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    have h1 := hq 0; have h2 := hq 1; have h3 := hq 2; have h4 := hq 3
    rw [d0] at h1; rw [d1] at h2; rw [d2] at h3; rw [d3] at h4
    push_cast at hc h3 h4
    refine ⟨q 0, h1, fun a ↦ ?_⟩
    fin_cases a
    · refine ⟨c, ?_⟩
      change (w 1 - w' 1) + firstHalf N 0 * q 0 = _
      rw [firstHalf_zero, h2]; push_cast; linear_combination (N : ℤ) * hc
    · refine ⟨q 2, ?_⟩
      change (w 2 - w' 2) + firstHalf N 1 * q 0 = _
      rw [firstHalf_one, h3]; push_cast; ring
    · refine ⟨q 3, ?_⟩
      change (w 3 - w' 3) + firstHalf N 2 * q 0 = _
      rw [firstHalf_two, h4]; push_cast; ring
  · rintro ⟨q, hq, ha⟩
    obtain ⟨c1, h1⟩ := ha 0
    obtain ⟨c2, h2⟩ := ha 1
    obtain ⟨c3, h3⟩ := ha 2
    rw [firstHalf_zero] at h1
    rw [firstHalf_one] at h2
    rw [firstHalf_two] at h3
    change (w 1 - w' 1) + _ = _ at h1
    change (w 2 - w' 2) + _ = _ at h2
    change (w 3 - w' 3) + _ = _ at h3
    change w 0 - w' 0 = _ at hq
    push_cast at h1 h2 h3
    refine ⟨![q, 2 * c1 - q, c2, c3], fun μ ↦ ?_, ?_⟩
    · rcases fin4_cases μ with rfl | rfl | rfl | rfl
      · rw [d0]; exact hq
      · rw [d1]; change _ = (N : ℤ) * (2 * c1 - q); linear_combination h1
      · rw [d2]; change _ = ((2 * N : ℕ) : ℤ) * c2; push_cast; linear_combination h2
      · rw [d3]; change _ = ((2 * N : ℕ) : ℤ) * c3; push_cast; linear_combination h3
    · rw [hsum]
      change ((q + (2 * c1 - q) : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨c1, by push_cast; ring⟩

omit [T2Space G] [SecondCountableTopology G] in
/-- Two copies that are crossed through the wall of the length alone are the straight box. -/
lemma total_lengthOnly {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (K N : ℕ) [NeZero N]
    [NeZero (2 * N)] : total G R β K (crossed (dia N (2 * N) (2 * N)) lengthOnly)
      = tot G R β K N (fun _ ↦ 2 * N) 0 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hf : lengthOnly ≠ 0 := by intro h; have := congrFun h 1; exact absurd this (by decide)
  unfold tot
  refine total_eq_of_reach G R β K _ _ (reachCrossed _ lengthOnly)
    (reachSite N (fun _ ↦ 2 * N) _)
    (reachCrossed_surjective _ lengthOnly hf) (reachSite_surjective N _ _)
    (reachCrossed_step _ lengthOnly) (reachSite_step hN _ _) (Equiv.refl _) fun w w' ↦ ?_
  rw [reachCrossed_eq_iff, reachSite_eq_iff hN]
  have hsum : ∀ q : Fin 4 → ℤ, ∑ μ, lengthOnly μ * ((q μ : ℤ) : ZMod 2)
      = ((q 1 : ℤ) : ZMod 2) := by
    intro q
    rw [Fin.sum_univ_four]
    have b0 : lengthOnly 0 = 0 := rfl
    have b1 : lengthOnly 1 = 1 := rfl
    have b2 : lengthOnly 2 = 0 := rfl
    have b3 : lengthOnly 3 = 0 := rfl
    rw [b0, b1, b2, b3]; ring
  have d0 : (dia N (2 * N) (2 * N) 0 : ℕ) = N := rfl
  have d1 : (dia N (2 * N) (2 * N) 1 : ℕ) = N := rfl
  have d2 : (dia N (2 * N) (2 * N) 2 : ℕ) = 2 * N := rfl
  have d3 : (dia N (2 * N) (2 * N) 3 : ℕ) = 2 * N := rfl
  constructor
  · rintro ⟨q, hq, h0⟩
    rw [hsum] at h0
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
    have h1 := hq 0; have h2 := hq 1; have h3 := hq 2; have h4 := hq 3
    rw [d0] at h1; rw [d1] at h2; rw [d2] at h3; rw [d3] at h4
    push_cast at hc h3 h4
    refine ⟨q 0, h1, fun a ↦ ?_⟩
    rw [Pi.zero_apply, zero_mul, add_zero]
    fin_cases a
    · exact ⟨c, by change w 1 - w' 1 = _; rw [h2, hc]; push_cast; ring⟩
    · exact ⟨q 2, by change w 2 - w' 2 = _; rw [h3]; push_cast; ring⟩
    · exact ⟨q 3, by change w 3 - w' 3 = _; rw [h4]; push_cast; ring⟩
  · rintro ⟨q, hq, ha⟩
    simp only [Pi.zero_apply, zero_mul, add_zero] at ha
    obtain ⟨c1, h1⟩ := ha 0
    obtain ⟨c2, h2⟩ := ha 1
    obtain ⟨c3, h3⟩ := ha 2
    change (w 1 - w' 1) = _ at h1
    change (w 2 - w' 2) = _ at h2
    change (w 3 - w' 3) = _ at h3
    change w 0 - w' 0 = _ at hq
    push_cast at h1 h2 h3
    refine ⟨![q, 2 * c1, c2, c3], fun μ ↦ ?_, ?_⟩
    · rcases fin4_cases μ with rfl | rfl | rfl | rfl
      · rw [d0]; exact hq
      · rw [d1]; change _ = (N : ℤ) * (2 * c1); linear_combination h1
      · rw [d2]; change _ = ((2 * N : ℕ) : ℤ) * c2; push_cast; linear_combination h2
      · rw [d3]; change _ = ((2 * N : ℕ) : ℤ) * c3; push_cast; linear_combination h3
    · rw [hsum]
      change ((2 * c1 : ℤ) : ZMod 2) = 0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨c1, by push_cast; ring⟩

/-- Twice the total of the doubled box is at most the square of the straight one and the square of
the crossed one together, for the waves that are cut off at a degree. -/
lemma tot_two_gluings {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (K N : ℕ) [NeZero N]
    [NeZero (2 * N)] : 2 * tot G R β K (2 * N) (fun _ ↦ 2 * N) 0
      ≤ tot G R β K N (fun _ ↦ 2 * N) 0 ^ 2 + tot G R β K N (fun _ ↦ 2 * N) (firstHalf N) ^ 2 := by
  obtain ⟨lam, h0, hlam⟩ := box_levels G K R hβ (fun _ ↦ N)
  have h1 := halves (n := 1) (fun j ↦ lam j ^ N) (fun j ↦ pow_nonneg (h0 j) N)
    (fun j ↦ first (by norm_num : 1 ≤ 3) j.1)
  have hu : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {0, fun _ ↦ 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton] at h1
  have e0 : ∑ j, ch (first (by norm_num : 1 ≤ 3) j.1) 0 * lam j ^ N
      = tot G R β K N (fun _ ↦ 2 * N) 0 := by
    rw [← half_zero (fun _ ↦ N), hlam N 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, ch_zero_right]
  have e1 : ∑ j, ch (first (by norm_num : 1 ≤ 3) j.1) (fun _ ↦ 1) * lam j ^ N
      = tot G R β K N (fun _ ↦ 2 * N) (firstHalf N) := by
    unfold firstHalf
    rw [hlam N _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_ext]
  have e2 : ∑ j, (lam j ^ N) ^ 2 = tot G R β K (2 * N) (fun _ ↦ 2 * N) 0 := by
    rw [← half_zero (fun _ ↦ N), hlam (2 * N) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul, ← pow_mul, mul_comm N 2]
  rw [e0, e1, e2] at h1
  simpa using h1

/-- the box of the library, `L` strokes long over the slice of the sides `M` -/
def box (L : ℕ) (M : Fin 3 → ℕ) : Fin 4 → Site4D (cons4 L M) → Site4D (cons4 L M) :=
  fun μ x ↦ shiftSite4D x μ

lemma whole_turned_zero {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L]
    (M : Fin 3 → ℕ) [∀ a, NeZero (M a)] :
    whole G R β (turned L M (turn M 0)) = whole G R β (box L M) :=
  whole_eq_of_total G R hβ _ _ rfl fun K ↦ tot_zero_eq_poly G K R hβ L M

lemma card_site (M : Fin 4 → ℕ) [∀ μ, NeZero (M μ)] : Fintype.card (Site4D M) = ∏ μ, M μ := by
  unfold Site4D
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun μ _ ↦ ZMod.card _

lemma card_dia (N : ℕ) [NeZero N] [NeZero (2 * N)] :
    Fintype.card (Site4D (dia N (2 * N) (2 * N)) × ZMod 2)
      = Fintype.card (Site4D (cons4 N (fun _ : Fin 3 ↦ 2 * N))) := by
  rw [Fintype.card_prod]
  rw [card_site, card_site, Fin.prod_univ_four, Fin.prod_univ_four, ZMod.card]
  change N * N * (2 * N) * (2 * N) * 2 = N * (2 * N) * (2 * N) * (2 * N)
  ring

/-- **THE TWO GLUINGS.** Twice the total of the box doubled in time is at most the square of the
total of the straight box and the square of the total of the box that is crossed through time and
length at once, together. -/
theorem two_gluings {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    [NeZero (2 * N)] :
    whole G R β (crossed (dia N (2 * N) (2 * N)) lengthOnly) = whole G R β (box N (fun _ ↦ 2 * N)) ∧
    2 * whole G R β (box (2 * N) (fun _ ↦ 2 * N))
      ≤ whole G R β (box N (fun _ ↦ 2 * N)) ^ 2
        + whole G R β (crossed (dia N (2 * N) (2 * N)) both) ^ 2 := by
  have e1 : whole G R β (crossed (dia N (2 * N) (2 * N)) lengthOnly)
      = whole G R β (box N (fun _ ↦ 2 * N)) := by
    rw [← whole_turned_zero G R hβ N (fun _ ↦ 2 * N)]
    exact whole_eq_of_total G R hβ _ _ (card_dia N) fun K ↦ total_lengthOnly G R β K N
  have e2 : whole G R β (crossed (dia N (2 * N) (2 * N)) both)
      = whole G R β (turned N (fun _ ↦ 2 * N) (turn (fun _ ↦ 2 * N) (firstHalf N))) :=
    whole_eq_of_total G R hβ _ _ (card_dia N) fun K ↦ total_both G R β K N
  refine ⟨e1, ?_⟩
  rw [e2, ← whole_turned_zero G R hβ N (fun _ ↦ 2 * N),
    ← whole_turned_zero G R hβ (2 * N) (fun _ ↦ 2 * N)]
  set c := Real.exp (β * ((d : ℝ) + 1)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  set k := Fintype.card (Squares (Site4D (cons4 N (fun _ : Fin 3 ↦ 2 * N)))) with hk
  have hk2 : Fintype.card (Squares (Site4D (cons4 (2 * N) (fun _ : Fin 3 ↦ 2 * N)))) = 2 * k := by
    rw [hk, Fintype.card_prod, Fintype.card_prod]
    rw [card_site, card_site, Fin.prod_univ_four, Fin.prod_univ_four]
    change 2 * N * (2 * N) * (2 * N) * (2 * N) * _ = 2 * (N * (2 * N) * (2 * N) * (2 * N) * _)
    ring
  have t1 := tendsto_total G R hβ (turned N (fun _ ↦ 2 * N) (turn (fun _ ↦ 2 * N) 0))
  have t2 := tendsto_total G R hβ
    (turned N (fun _ ↦ 2 * N) (turn (fun _ ↦ 2 * N) (firstHalf N)))
  have t3 := tendsto_total G R hβ (turned (2 * N) (fun _ ↦ 2 * N) (turn (fun _ ↦ 2 * N) 0))
  rw [← hc] at t1 t2 t3
  rw [← hk] at t1 t2
  rw [hk2] at t3
  have h := le_of_tendsto_of_tendsto' (t3.const_mul 2) ((t1.pow 2).add (t2.pow 2))
    fun K ↦ tot_two_gluings G R hβ K N
  have hp : 0 < c ^ (2 * k) := pow_pos hc0 _
  refine le_of_mul_le_mul_left ?_ hp
  calc _ = 2 * (c ^ (2 * k) * whole G R β (turned (2 * N) (fun _ ↦ 2 * N)
        (turn (fun _ ↦ 2 * N) 0))) := by ring
    _ ≤ _ := h
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2]; ring

lemma exp_two_log {z : ℝ} (hz : 0 < z) : Real.exp (2 * Real.log z) = z ^ 2 := by
  rw [two_mul, Real.exp_add, Real.exp_log hz, pow_two]

/-- **WHAT THE CROSSING COSTS, IN WHAT THE BOX KEEPS.** Let `ρ` be the total of the box crossed
through time and length at once, in units of the straight one. Then `2 e^(-A) ≤ 1 + ρ²`, where `A`
is what the box keeps. -/
theorem crossing_and_kept {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    [NeZero (2 * N)] : 2 * Real.exp (-kept G R β N)
      ≤ 1 + (whole G R β (crossed (dia N (2 * N) (2 * N)) both)
        / whole G R β (crossed (dia N (2 * N) (2 * N)) lengthOnly)) ^ 2 := by
  obtain ⟨e1, h1⟩ := two_gluings G R hβ N
  have z1 : 0 < whole G R β (box N (fun _ ↦ 2 * N)) := whole_pos G R β _
  have z2 : 0 < whole G R β (box (2 * N) (fun _ ↦ 2 * N)) := whole_pos G R β _
  have hk : kept G R β N = 2 * Real.log (whole G R β (box N (fun _ ↦ 2 * N)))
      - Real.log (whole G R β (box (2 * N) (fun _ ↦ 2 * N))) := by
    unfold kept
    rw [swapDefect4D_eq_exact G R β N, max_eq_left hβ]
    rfl
  have he : Real.exp (-kept G R β N) = whole G R β (box (2 * N) (fun _ ↦ 2 * N))
      / whole G R β (box N (fun _ ↦ 2 * N)) ^ 2 := by
    rw [hk, neg_sub, Real.exp_sub, Real.exp_log z2, exp_two_log z1]
  rw [he, e1, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), add_mul, one_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact h1

/-- the numbers of the seam -/
lemma seam_numbers {A ρ : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 10) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (h : 2 * Real.exp (-A) ≤ 1 + ρ ^ 2) :
    1 - ρ ≤ 17 / 16 * A ∧ Real.sqrt (2 * (1 - ρ)) + (1 - ρ) ≤ 9 / 5 * Real.sqrt A := by
  have h1 : 1 - A ≤ Real.exp (-A) := by have := Real.add_one_le_exp (-A); linarith
  have h2 : 1 - ρ ≤ 17 / 16 * A := by
    have h3 : (1 - ρ) - (1 - ρ) ^ 2 / 2 ≤ A := by nlinarith
    have h4 : 1 - ρ ≤ 2 * A := by nlinarith
    nlinarith
  refine ⟨h2, ?_⟩
  have hs0 := Real.sqrt_nonneg A
  have hs := Real.sq_sqrt hA0
  have h5 : Real.sqrt (2 * (1 - ρ)) ≤ 1458 / 1000 * Real.sqrt A := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, hs]; nlinarith
  have h6 : Real.sqrt A ≤ 317 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have h7 : 1 - ρ ≤ 17 / 16 * (317 / 1000) * Real.sqrt A := by
    refine h2.trans ?_
    nlinarith
  linarith

/-- **A COLD BOX CANNOT TELL HOW IT IS GLUED.** For every compact group and every setting `β` that
is not negative, let the box of the side `2 n` keep at most a tenth. Then whatever looks only at
half of its strokes has the same mean in the straight box and in the box crossed through time and
length at once, up to `9/5` times its bound times the root of what the box keeps. -/
theorem cold_box_cannot_tell {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    [NeZero n] [NeZero (2 * n)] [NeZero (2 * (2 * n))] (hA : kept G R β (2 * n) ≤ 1 / 10)
    {F : ((Site4D (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) × ZMod 2) × Fin 4 → G) → ℝ}
    (hF : Continuous F) (eF : Early (M := ![2 * n, 2 * (2 * n), 2 * (2 * n)]) n F) {B : ℝ}
    (hB : ∀ U, |F U| ≤ B) :
    |mean G R β (crossed (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) lengthOnly) F
        - mean G R β (crossed (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) both) F|
      ≤ 9 / 5 * B * Real.sqrt (kept G R β (2 * n)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  obtain ⟨h1, h2⟩ := crossing_unseen G R β n ![2 * n, 2 * (2 * n), 2 * (2 * n)] ![1, 0, 0] hF eF hB
  have z0 := whole_pos G R β (crossed (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) lengthOnly)
  have z1 := whole_pos G R β (crossed (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) both)
  have h3 := crossing_and_kept G R hβ (2 * n)
  have h4 := (seam_numbers (kept_nonneg G R β (2 * n)) hA (div_pos z1 z0) ((div_le_one z0).mpr h1)
    h3).2
  refine h2.trans ?_
  calc _ ≤ B * (9 / 5 * Real.sqrt (kept G R β (2 * n))) := mul_le_mul_of_nonneg_left h4 hB0
    _ = _ := by ring

/-- **THE SECOND MIRROR IN THE BOX AS IT IS.** Under the same bar the straight box itself has the
mirror that exchanges time and length, up to `9/5` times the square of the bound times the root of
what it keeps. -/
theorem second_mirror_of_cold_box {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    [NeZero n] [NeZero (2 * n)] [NeZero (2 * (2 * n))] (hA : kept G R β (2 * n) ≤ 1 / 10)
    {F : ((Site4D (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) × ZMod 2) × Fin 4 → G) → ℝ}
    (hF : Continuous F)
    (sF : (crossedDiagonal (2 * n) (2 * (2 * n)) (2 * (2 * n))).mirror.Sees F)
    (eF : Early (M := ![2 * n, 2 * (2 * n), 2 * (2 * n)]) n
      (fun U ↦ F ((crossedDiagonal (2 * n) (2 * (2 * n)) (2 * (2 * n))).mirror.act U) * F U))
    {b : ℝ} (hb : ∀ U, |F U| ≤ b) :
    -(9 / 5 * b ^ 2 * Real.sqrt (kept G R β (2 * n)))
      ≤ mean G R β (crossed (dia (2 * n) (2 * (2 * n)) (2 * (2 * n))) lengthOnly)
        (fun U ↦ F ((crossedDiagonal (2 * n) (2 * (2 * n)) (2 * (2 * n))).mirror.act U) * F U) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 1)
  have h0 := second_mirror G R hβ (2 * n) (2 * (2 * n)) (2 * (2 * n)) hF sF
  have h1 := cold_box_cannot_tell G R hβ n hA
    (F := fun U ↦ F ((crossedDiagonal (2 * n) (2 * (2 * n)) (2 * (2 * n))).mirror.act U) * F U)
    ((hF.comp ((crossedDiagonal (2 * n) (2 * (2 * n)) (2 * (2 * n))).mirror.continuous_act G)).mul
      hF) eF (B := b ^ 2) (fun U ↦ by
        rw [abs_mul, pow_two]
        exact mul_le_mul (hb _) (hb _) (abs_nonneg _) hb0)
  have h2 := (abs_le.mp h1).1
  linarith

end Gluings

/-! ## The endless world, read from a corner -/

section Endless

/-- the links of the endless lattice -/
abbrev EndlessLinks : Type := (Fin 4 → ℤ) × Fin 4

/-- `Φ` looks only at the links that start in the cube from `0` to `r`. -/
def Within {G : Type*} (r : ℕ) (Φ : (EndlessLinks → G) → ℝ) : Prop :=
  ∀ U W : EndlessLinks → G, (∀ e : EndlessLinks, (∀ ν, 0 ≤ e.1 ν ∧ e.1 ν ≤ r) → U e = W e) →
    Φ U = Φ W

/-- the field of a box, read along all walks -/
def unrolled {G V : Type*} (c : (Fin 4 → ℤ) → V) (U : V × Fin 4 → G) : EndlessLinks → G :=
  fun e ↦ U (c e.1, e.2)

/-- the place of the straight box that a walk from its corner reaches -/
def place (N : Fin 4 → ℕ) (w : Fin 4 → ℤ) : Site4D N := fun ν ↦ ((w ν : ℤ) : ZMod (N ν))

lemma place_step (N : Fin 4 → ℕ) (μ : Fin 4) (w : Fin 4 → ℤ) :
    place N (w + Pi.single μ 1) = shiftSite4D (place N w) μ := by
  funext κ
  simp only [shiftSite4D, place]
  by_cases hκ : κ = μ
  · subst hκ; rw [Function.update_self]; simp
  · rw [Function.update_of_ne hκ]; simp [hκ, place]

lemma place_surjective (N : Fin 4 → ℕ) : Function.Surjective (place N) := by
  intro x
  have hx : ∀ μ, ∃ c : ℤ, ((c : ℤ) : ZMod (N μ)) = x μ := fun μ ↦ ZMod.intCast_surjective (x μ)
  choose c hc using hx
  exact ⟨c, funext hc⟩

lemma place_eq_iff (N : Fin 4 → ℕ) (w w' : Fin 4 → ℤ) :
    place N w = place N w' ↔ ∀ ν, (N ν : ℤ) ∣ w ν - w' ν := by
  constructor
  · intro h ν
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (congrFun h ν)
    rw [← neg_sub]; exact (dvd_neg).mpr this
  · intro h
    funext ν
    simp only [place]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← neg_sub]; exact (dvd_neg).mpr (h ν)

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] [SecondCountableTopology G] in
/-- Two boxes in which the same walks come home have the same total and the same means. -/
lemma same_of_reach {V V' : Type*} [Fintype V] [Fintype V'] {d : ℕ} (R : ContUnitaryRep G d)
    (β : ℝ) (mv : Fin 4 → V → V) (mv' : Fin 4 → V' → V') (c : (Fin 4 → ℤ) → V)
    (c' : (Fin 4 → ℤ) → V') (hc : Function.Surjective c) (hc' : Function.Surjective c')
    (hs : ∀ μ w, c (w + Pi.single μ 1) = mv μ (c w))
    (hs' : ∀ μ w, c' (w + Pi.single μ 1) = mv' μ (c' w)) (σ : Equiv.Perm (Fin 4))
    (hker : ∀ w w', c w = c w' ↔ c' (w ∘ σ.symm) = c' (w' ∘ σ.symm)) :
    whole G R β mv' = whole G R β mv ∧ ∀ Φ : (EndlessLinks → G) → ℝ,
      mean G R β mv' (fun U ↦ Φ (fun e ↦ U (c' (e.1 ∘ σ.symm), σ e.2)))
        = mean G R β mv (fun U ↦ Φ (unrolled c U)) := by
  let f0 : V → V' := fun x ↦ c' ((Function.surjInv hc x) ∘ σ.symm)
  have hf0 : ∀ w, f0 (c w) = c' (w ∘ σ.symm) := fun w ↦
    (hker _ _).mp (Function.surjInv_eq hc _)
  have hinj : Function.Injective f0 := by
    intro x y hxy
    obtain ⟨w, rfl⟩ := hc x
    obtain ⟨w', rfl⟩ := hc y
    rw [hf0, hf0] at hxy
    exact (hker _ _).mpr hxy
  have hsur : Function.Surjective f0 := by
    intro y
    obtain ⟨w, rfl⟩ := hc' y
    refine ⟨c (w ∘ σ), ?_⟩
    rw [hf0]
    congr 1
    funext a; simp
  let f : V ≃ V' := Equiv.ofBijective f0 ⟨hinj, hsur⟩
  have hf : ∀ μ x, f (mv μ x) = mv' (σ μ) (f x) := by
    intro μ x
    obtain ⟨w, rfl⟩ := hc x
    change f0 (mv μ (c w)) = mv' (σ μ) (f0 (c w))
    rw [← hs, hf0, hf0, ← hs']
    congr 1
    funext a
    simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply]
    congr 2
    rw [Equiv.symm_apply_eq]
  refine ⟨whole_renamed G R β mv mv' f σ hf, fun Φ ↦ ?_⟩
  rw [mean_renamed G R β mv mv' f σ hf]
  congr 1
  funext U
  congr 1
  funext e
  simp only [renamed, unrolled, Equiv.symm_apply_apply]
  congr 2
  rw [Equiv.symm_apply_eq]
  exact (hf0 _).symm

/-- the moves of the straight box -/
def straight (N : Fin 4 → ℕ) : Fin 4 → Site4D N → Site4D N := fun μ x ↦ shiftSite4D x μ

/-- the mean of `Φ` in the straight box of the sides `N`, read from its corner -/
def boxMean {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (Φ : (EndlessLinks → G) → ℝ) : ℝ :=
  mean G R β (straight N) (fun U ↦ Φ (unrolled (place N) U))

/-- its total -/
def boxWhole {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  whole G R β (straight N)

omit [T2Space G] [SecondCountableTopology G] in
lemma box_congr {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) {N N' : Fin 4 → ℕ}
    [h1 : ∀ μ, NeZero (N μ)] [h2 : ∀ μ, NeZero (N' μ)] (h : N = N')
    (Φ : (EndlessLinks → G) → ℝ) :
    boxMean G R β N Φ = boxMean G R β N' Φ ∧ boxWhole G R β N = boxWhole G R β N' := by
  subst h
  have hh : h1 = h2 := Subsingleton.elim _ _
  subst hh
  exact ⟨rfl, rfl⟩

/-- `Φ` with the four directions exchanged -/
def exchanged {G : Type*} (σ : Equiv.Perm (Fin 4)) (Φ : (EndlessLinks → G) → ℝ) :
    (EndlessLinks → G) → ℝ := fun W ↦ Φ (fun e ↦ W (e.1 ∘ σ.symm, σ e.2))

omit [T2Space G] [SecondCountableTopology G] in
/-- The means do not know which side is called time. -/
lemma box_exchanged {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N N' : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (σ : Equiv.Perm (Fin 4)) (h : ∀ ν, N' (σ ν) = N ν) :
    boxWhole G R β N' = boxWhole G R β N ∧ ∀ Φ : (EndlessLinks → G) → ℝ,
      boxMean G R β N' (exchanged σ Φ) = boxMean G R β N Φ := by
  refine same_of_reach G R β (straight N) (straight N') (place N) (place N') (place_surjective N)
    (place_surjective N') (place_step N) (place_step N') σ fun w w' ↦ ?_
  rw [place_eq_iff, place_eq_iff]
  constructor
  · intro h1 κ
    have h2 := h1 (σ.symm κ)
    have h3 := h (σ.symm κ)
    rw [Equiv.apply_symm_apply] at h3
    rw [← h3] at h2
    exact h2
  · intro h1 ν
    have h2 := h1 (σ ν)
    rw [h] at h2
    simpa using h2

/-! ### Two copies that are apart -/

/-- the field on one of two copies -/
def copy {G V : Type*} (c : ZMod 2) (U : (V × ZMod 2) × Fin 4 → G) : V × Fin 4 → G :=
  fun p ↦ U ((p.1, c), p.2)

/-- the links of two copies, as the links of the one and the links of the other -/
def twoCopies (V : Type*) : (V × Fin 4) ⊕ (V × Fin 4) ≃ (V × ZMod 2) × Fin 4 where
  toFun
    | Sum.inl p => ((p.1, 0), p.2)
    | Sum.inr p => ((p.1, 1), p.2)
  invFun q := if q.1.2 = 0 then Sum.inl (q.1.1, q.2) else Sum.inr (q.1.1, q.2)
  left_inv s := by rcases s with p | p <;> simp
  right_inv q := by
    rcases q with ⟨⟨x, c⟩, μ⟩
    rcases zmod2_cases c with rfl | rfl <;> simp

omit [T2Space G] [SecondCountableTopology G] in
lemma integral_two_copies {V : Type*} [Fintype V] (A B : (V × Fin 4 → G) → ℝ) :
    ∫ U : (V × ZMod 2) × Fin 4 → G, A (copy 0 U) * B (copy 1 U)
        ∂(Measure.pi fun _ ↦ probHaar G)
      = (∫ U, A U ∂(Measure.pi fun _ ↦ probHaar G))
        * ∫ U, B U ∂(Measure.pi fun _ ↦ probHaar G) := by
  let eS : (V × Fin 4 → G) × (V × Fin 4 → G) ≃ᵐ ((V × Fin 4) ⊕ (V × Fin 4) → G) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ G)).symm
  let eL : ((V × Fin 4) ⊕ (V × Fin 4) → G) ≃ᵐ ((V × ZMod 2) × Fin 4 → G) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ G) (twoCopies V)
  have h1 : MeasurePreserving eS ((Measure.pi fun _ : V × Fin 4 ↦ probHaar G).prod
      (Measure.pi fun _ : V × Fin 4 ↦ probHaar G))
      (Measure.pi fun _ : (V × Fin 4) ⊕ (V × Fin 4) ↦ probHaar G) :=
    MeasureTheory.measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ probHaar G)
  have h2 : MeasurePreserving eL (Measure.pi fun _ : (V × Fin 4) ⊕ (V × Fin 4) ↦ probHaar G)
      (Measure.pi fun _ : (V × ZMod 2) × Fin 4 ↦ probHaar G) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ probHaar G) (twoCopies V)
  have h3 : MeasurePreserving (eS.trans eL) ((Measure.pi fun _ : V × Fin 4 ↦ probHaar G).prod
      (Measure.pi fun _ : V × Fin 4 ↦ probHaar G))
      (Measure.pi fun _ : (V × ZMod 2) × Fin 4 ↦ probHaar G) := h2.comp h1
  have c0 : ∀ p : (V × Fin 4 → G) × (V × Fin 4 → G), copy 0 ((eS.trans eL) p) = p.1 := by
    intro p; funext q
    have := Equiv.piCongrLeft_apply_apply (fun _ ↦ G) (twoCopies V) (eS p) (Sum.inl q)
    exact this
  have c1 : ∀ p : (V × Fin 4 → G) × (V × Fin 4 → G), copy 1 ((eS.trans eL) p) = p.2 := by
    intro p; funext q
    have := Equiv.piCongrLeft_apply_apply (fun _ ↦ G) (twoCopies V) (eS p) (Sum.inr q)
    exact this
  rw [← h3.map_eq, (eS.trans eL).measurableEmbedding.integral_map]
  simp_rw [c0, c1]
  exact integral_prod_mul A B

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
lemma wave_apart {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)]
    (U : (Site4D N × ZMod 2) × Fin 4 → G) :
    wave G R β (crossed N 0) U
      = wave G R β (straight N) (copy 0 U) * wave G R β (straight N) (copy 1 U) := by
  have hm : ∀ μ z, crossed N 0 μ z = (shiftSite4D z.1 μ, z.2) := by
    intro μ z; simp [crossed]
  have hh : ∀ x c μ ν, FifteenDoubles4D.hol (crossed N 0) U (x, c) μ ν
      = FifteenDoubles4D.hol (straight N) (copy c U) x μ ν := by
    intro x c μ ν
    unfold FifteenDoubles4D.hol copy straight
    simp only [hm]
  unfold wave
  rw [← Real.exp_add, ← mul_add]
  congr 2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  simp_rw [hu, Finset.sum_insert (show (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) by decide),
    Finset.sum_singleton, hh]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]

omit [T2Space G] in
lemma apart {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    whole G R β (crossed N 0) = boxWhole G R β N ^ 2 ∧
    ∀ A : (Site4D N × Fin 4 → G) → ℝ,
      mean G R β (crossed N 0) (fun U ↦ A (copy 0 U)) = mean G R β (straight N) A := by
  have h1 : ∀ A : (Site4D N × Fin 4 → G) → ℝ,
      ∫ U, A (copy 0 U) * wave G R β (crossed N 0) U ∂(Measure.pi fun _ ↦ probHaar G)
        = (∫ U, A U * wave G R β (straight N) U ∂(Measure.pi fun _ ↦ probHaar G))
          * boxWhole G R β N := by
    intro A
    unfold boxWhole whole
    rw [← integral_two_copies G (fun U ↦ A U * wave G R β (straight N) U)
      (fun U ↦ wave G R β (straight N) U)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only
    rw [wave_apart]; ring
  have h2 : whole G R β (crossed N 0) = boxWhole G R β N ^ 2 := by
    have := h1 (fun _ ↦ 1)
    simp only [one_mul] at this
    rw [pow_two]; exact this
  refine ⟨h2, fun A ↦ ?_⟩
  have h3 : 0 < boxWhole G R β N := whole_pos G R β _
  unfold mean
  rw [h1, h2]
  change _ = _ / boxWhole G R β N
  field_simp

end Endless

/-! ## Doubling a side changes nothing that can be seen in a cold box -/

section Doubling

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the bound of the seam, as a function of what is lost -/
def seamBound (D : ℝ) : ℝ := Real.sqrt (2 * D) + D

lemma seamBound_mono {a b : ℝ} (h : a ≤ b) : seamBound a ≤ seamBound b := by
  unfold seamBound
  exact add_le_add (Real.sqrt_le_sqrt (by linarith)) h

/-- Two copies crossed through one wall are the box with that side doubled: the same walks come
home. -/
lemma one_wall_ker (N N' : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (ν : Fin 4) (h1 : N' ν = 2 * N ν)
    (h2 : ∀ μ, μ ≠ ν → N' μ = N μ) (w w' : Fin 4 → ℤ) :
    reachCrossed N (Pi.single ν 1) w = reachCrossed N (Pi.single ν 1) w'
      ↔ place N' w = place N' w' := by
  rw [reachCrossed_eq_iff, place_eq_iff]
  have hs : ∀ q : Fin 4 → ℤ, ∑ μ, (Pi.single ν 1 : Fin 4 → ZMod 2) μ * ((q μ : ℤ) : ZMod 2)
      = ((q ν : ℤ) : ZMod 2) := by
    intro q
    rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hμ; simp [hμ]
    · intro h; exact absurd (Finset.mem_univ ν) h
  simp_rw [hs]
  constructor
  · rintro ⟨q, hq, h0⟩ μ
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (q ν) 2).mp h0
    by_cases hμ : μ = ν
    · subst hμ
      rw [h1, hq, hc]; exact ⟨c, by push_cast; ring⟩
    · rw [h2 μ hμ, hq]; exact ⟨q μ, rfl⟩
  · intro h
    choose c hc using h
    refine ⟨fun μ ↦ if μ = ν then 2 * c μ else c μ, fun μ ↦ ?_, ?_⟩
    · by_cases hμ : μ = ν
      · subst hμ
        have := hc μ
        rw [h1] at this; push_cast at this
        simp only [ite_true]; linear_combination this
      · have := hc μ
        rw [h2 μ hμ] at this
        simp only [hμ, ite_false]; exact this
    · simp only [ite_true]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨c ν, by push_cast; ring⟩

/-- what is seen of `Φ` on two copies: it is read on the first -/
def seen {G : Type*} (N : Fin 4 → ℕ) (Φ : (EndlessLinks → G) → ℝ) :
    ((Site4D N × ZMod 2) × Fin 4 → G) → ℝ :=
  fun U ↦ Φ (fun e ↦ U ((place N e.1, 0), e.2))

/-- A walk that stays under every side does not change the copy. -/
lemma seen_eq {G : Type*} (N : Fin 4 → ℕ) (f : Fin 4 → ZMod 2) {r : ℕ} (hr : ∀ ν, r < N ν)
    {Φ : (EndlessLinks → G) → ℝ} (hΦ : Within r Φ) (U : (Site4D N × ZMod 2) × Fin 4 → G) :
    seen N Φ U = Φ (unrolled (reachCrossed N f) U) := by
  refine hΦ _ _ fun e he ↦ ?_
  unfold unrolled
  congr 2
  refine Prod.ext rfl ?_
  symm
  change ∑ μ, f μ * ((e.1 μ / N μ : ℤ) : ZMod 2) = 0
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have h1 : e.1 μ / N μ = 0 := Int.ediv_eq_zero_of_lt (he μ).1
    (lt_of_le_of_lt (he μ).2 (by exact_mod_cast hr μ))
  rw [h1]; simp

omit [T2Space G] [SecondCountableTopology G] in
/-- The means of two copies crossed through one wall are those of the box with that side doubled. -/
lemma one_wall_mean {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N N' : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (ν : Fin 4) (h1 : N' ν = 2 * N ν)
    (h2 : ∀ μ, μ ≠ ν → N' μ = N μ) :
    boxWhole G R β N' = whole G R β (crossed N (Pi.single ν 1)) ∧
    ∀ {r : ℕ}, (∀ κ, r < N κ) → ∀ {Φ : (EndlessLinks → G) → ℝ}, Within r Φ →
      boxMean G R β N' Φ = mean G R β (crossed N (Pi.single ν 1)) (seen N Φ) := by
  have hf : (Pi.single ν 1 : Fin 4 → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h ν
    simp at this
  obtain ⟨a, b⟩ := same_of_reach G R β (crossed N (Pi.single ν 1)) (straight N') (reachCrossed N _)
    (place N') (reachCrossed_surjective N _ hf) (place_surjective N') (reachCrossed_step N _)
    (place_step N') 1 (fun w w' ↦ one_wall_ker N N' ν h1 h2 w w')
  refine ⟨a, fun {r} hr {Φ} hΦ ↦ ?_⟩
  have := b Φ
  rw [show (fun U ↦ Φ (unrolled (reachCrossed N (Pi.single ν 1)) U))
    = (seen N Φ : ((Site4D N × ZMod 2) × Fin 4 → G) → ℝ) from
      funext fun U ↦ (seen_eq N _ hr hΦ U).symm] at this
  exact this

/-- What looks only at a corner that is smaller than half of the time looks only at half of the
strokes. -/
lemma early_seen {G : Type*} (n : ℕ) [NeZero n] (M : Fin 3 → ℕ) {r : ℕ} (hr : r < n)
    {Φ : (EndlessLinks → G) → ℝ} (hΦ : Within r Φ) : Early n (seen (cons4 (2 * n) M) Φ) := by
  intro U W h0 hS
  refine hΦ _ _ fun e he ↦ ?_
  rcases e with ⟨w, μ⟩
  have h5 : 0 ≤ w 0 ∧ w 0 ≤ r := he 0
  have h2 : ZMod.val (n := 2 * n) (place (cons4 (2 * n) M) w 0) < n := by
    have h3 : (place (cons4 (2 * n) M) w 0 : ZMod (2 * n))
        = (((w 0).toNat : ℕ) : ZMod (2 * n)) := by
      change ((w 0 : ℤ) : ZMod (2 * n)) = _
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h5.1]
    have h4 : (w 0).toNat < n := by omega
    rw [h3, ZMod.val_cast_of_lt (by omega)]
    exact h4
  revert h2
  refine Fin.cases (fun h2 ↦ ?_) (fun a h2 ↦ ?_) μ
  · exact h0 (place _ w, 0) h2
  · exact hS (place _ w, 0) a h2.le

omit [T2Space G] in
/-- **DOUBLING THE TIME.** Two copies of a box that are apart, and the box of twice the time: what
lies in a corner has the same means in both, up to the bound of the seam. -/
theorem double_time {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (n : ℕ) [NeZero n] (M : Fin 3 → ℕ)
    [∀ a, NeZero (M a)] {r : ℕ} (hr : r < n) (hM : ∀ a, r < M a) {Φ : (EndlessLinks → G) → ℝ}
    (cΦ : Continuous Φ) (hΦ : Within r Φ) {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) :
    |boxMean G R β (cons4 (2 * n) M) Φ - boxMean G R β (cons4 (2 * (2 * n)) M) Φ|
      ≤ B * seamBound (1 - boxWhole G R β (cons4 (2 * (2 * n)) M)
        / boxWhole G R β (cons4 (2 * n) M) ^ 2) := by
  have hN : ∀ κ, r < cons4 (2 * n) M κ := by
    refine Fin.cases ?_ hM
    change r < 2 * n; omega
  have e0 : (Fin.cons 0 0 : Fin 4 → ZMod 2) = 0 := by
    funext κ; refine Fin.cases rfl (fun a ↦ rfl) κ
  have e1 : (Fin.cons 1 0 : Fin 4 → ZMod 2) = Pi.single 0 1 := by
    funext κ; refine Fin.cases (by simp) (fun a ↦ ?_) κ
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero a)]; rfl
  have cs : Continuous (seen (cons4 (2 * n) M) Φ) :=
    cΦ.comp (continuous_pi fun e ↦ continuous_apply _)
  have key := (crossing_unseen G R β n M 0 cs (early_seen n M hr hΦ) fun U ↦ hB _).2
  rw [e0, e1] at key
  obtain ⟨a1, a2⟩ := apart G R β (cons4 (2 * n) M)
  obtain ⟨b1, b2⟩ := one_wall_mean G R β (cons4 (2 * n) M) (cons4 (2 * (2 * n)) M) 0 rfl
    (fun μ hμ ↦ by
      obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hμ
      rfl)
  have a3 : mean G R β (crossed (cons4 (2 * n) M) 0) (seen (cons4 (2 * n) M) Φ)
      = boxMean G R β (cons4 (2 * n) M) Φ :=
    a2 (fun U ↦ Φ (unrolled (place (cons4 (2 * n) M)) U))
  rw [a1, a3, ← b1, ← b2 hN hΦ] at key
  exact key

omit [T2Space G] in
/-- **DOUBLING ANY SIDE.** The same for each of the four sides. -/
theorem double_side {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N N' : Fin 4 → ℕ)
    [∀ μ, NeZero (N μ)] [∀ μ, NeZero (N' μ)] (ν : Fin 4) (n : ℕ) [NeZero n] (h0 : N ν = 2 * n)
    (h1 : N' ν = 2 * (2 * n)) (h2 : ∀ μ, μ ≠ ν → N' μ = N μ) {r : ℕ} (hr : r < n)
    (hN : ∀ κ, r < N κ) {Φ : (EndlessLinks → G) → ℝ} (cΦ : Continuous Φ) (hΦ : Within r Φ) {B : ℝ}
    (hB : ∀ U, |Φ U| ≤ B) :
    |boxMean G R β N Φ - boxMean G R β N' Φ|
      ≤ B * seamBound (1 - boxWhole G R β N' / boxWhole G R β N ^ 2) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 ν
  let M : Fin 3 → ℕ := fun a ↦ N (σ a.succ)
  have iM : ∀ a, NeZero (M a) := fun a ↦ inferInstanceAs (NeZero (N _))
  have hσ : ∀ κ, σ (σ κ) = κ := fun κ ↦ Equiv.swap_apply_self 0 ν κ
  have e1 : ∀ κ, cons4 (2 * n) M (σ κ) = N κ := by
    intro κ
    have : ∀ κ', cons4 (2 * n) M κ' = N (σ κ') := by
      refine Fin.cases ?_ fun a ↦ rfl
      change 2 * n = N (σ 0)
      rw [← h0]; exact congrArg N (Equiv.swap_apply_left 0 ν).symm
    rw [this, hσ]
  have e2 : ∀ κ, cons4 (2 * (2 * n)) M (σ κ) = N' κ := by
    intro κ
    have : ∀ κ', cons4 (2 * (2 * n)) M κ' = N' (σ κ') := by
      refine Fin.cases ?_ fun a ↦ ?_
      · change 2 * (2 * n) = N' (σ 0)
        rw [← h1]; exact congrArg N' (Equiv.swap_apply_left 0 ν).symm
      · change N (σ a.succ) = N' (σ a.succ)
        refine (h2 _ fun h ↦ ?_).symm
        have h3 := congrArg σ h
        rw [hσ, show σ ν = 0 from Equiv.swap_apply_right 0 ν] at h3
        exact Fin.succ_ne_zero a h3
    rw [this, hσ]
  obtain ⟨a1, a2⟩ := box_exchanged G R β N (cons4 (2 * n) M) σ e1
  obtain ⟨b1, b2⟩ := box_exchanged G R β N' (cons4 (2 * (2 * n)) M) σ e2
  have key := double_time G R β n M hr (fun a ↦ hN _) (Φ := exchanged σ Φ)
    (cΦ.comp (continuous_pi fun e ↦ continuous_apply _)) ?_ (B := B) fun U ↦ hB _
  · rw [a1, a2, b1, b2] at key; exact key
  · intro U W h
    refine hΦ _ _ fun e he ↦ h _ fun κ ↦ ?_
    exact he (σ.symm κ)

end Doubling

/-! ## What every doubling on the way loses -/

section OnTheWay

lemma top_share {J : Type*} [Fintype J] (x : J → ℝ) {j0 : J} {q : ℝ} (h0 : 0 < x j0) (hq : 0 ≤ q)
    (h : ∑ j, x j ^ 2 = x j0 ^ 2 * (1 + q)) :
    (1 - 2 * q) * (∑ j, x j ^ 2) ^ 2 ≤ ∑ j, x j ^ 4 := by
  have h1 : x j0 ^ 4 ≤ ∑ j, x j ^ 4 :=
    Finset.single_le_sum (f := fun j ↦ x j ^ 4) (fun j _ ↦ by positivity) (Finset.mem_univ j0)
  refine le_trans ?_ h1
  rw [h]
  have h2 : (1 - 2 * q) * (1 + q) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hq hq, pow_nonneg hq 3]
  calc (1 - 2 * q) * (x j0 ^ 2 * (1 + q)) ^ 2 = x j0 ^ 4 * ((1 - 2 * q) * (1 + q) ^ 2) := by ring
    _ ≤ x j0 ^ 4 * 1 := by gcongr
    _ = _ := mul_one _

lemma share_bound {J : Type*} [Fintype J] (x : J → ℝ) {j0 : J} {q a A : ℝ} (h0 : 0 < x j0)
    (h1 : 0 ≤ q) (h2 : ∑ j, x j ^ 2 = x j0 ^ 2 * (1 + q)) (h3 : q ≤ 562 / 100 * a ^ 2)
    (t4 : (189 / 100 * a) ^ 2 ≤ A ^ 2) :
    (1 - 4 * A ^ 2) * (∑ j, x j ^ 2) ^ 2 ≤ ∑ j, x j ^ 4 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (top_share x h0 h1 h2)
  nlinarith

set_option maxHeartbeats 1000000 in
-- two doublings with their numbers in one piece: more steps than the default allows
/-- **WHAT EVERY DOUBLING LOSES, FOR LEVELS.** Under the bar of the doubling law, each of the three
doublings of a side loses at most four times the square of what the first box keeps. -/
theorem levels_each {J0 J1 J2 : Type*} [Fintype J0] [Fintype J1] [Fintype J2]
    (x0 : J0 → ℝ) (x1 : J1 → ℝ) (x2 : J2 → ℝ)
    (p0 : ∀ j, 0 ≤ x0 j) (p1 : ∀ j, 0 ≤ x1 j) (p2 : ∀ j, 0 ≤ x2 j)
    (e1 : J1 → Fin 1 → ZMod 2) (e2 : J2 → Fin 2 → ZMod 2)
    (hpos : 0 < ∑ j, x0 j)
    (sq1 : ∑ j, x1 j ^ 2 = ∑ i, x0 i ^ 4) (sq2 : ∑ j, x2 j ^ 2 = ∑ i, x1 i ^ 4)
    (l1 : ∑ j, x1 j ≤ (∑ i, x0 i) ^ 2) (l2 : ∑ j, x2 j ≤ (∑ i, x1 i) ^ 2)
    (s1 : ∀ h : Fin 1 → ZMod 2, h ≠ 0 → ∃ s : J0 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x0 i ^ 2 ∧ ∑ j, ch (e1 j) h * x1 j = ∑ i, s i * x0 i ^ 2)
    (s2 : ∀ h : Fin 2 → ZMod 2, h ≠ 0 → ∃ s : J1 → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      0 < ∑ i, s i * x1 i ^ 2 ∧ ∑ j, ch (e2 j) h * x2 j = ∑ i, s i * x1 i ^ 2)
    {A : ℝ} (hAdef : A = 2 * Real.log (∑ j, x0 j) - Real.log (∑ j, x0 j ^ 2)) (hA : A ≤ 21 / 200) :
    (1 - 4 * A ^ 2) * (∑ j, x0 j ^ 2) ^ 2 ≤ ∑ j, x0 j ^ 4 ∧
    (1 - 4 * A ^ 2) * (∑ j, x1 j ^ 2) ^ 2 ≤ ∑ j, x1 j ^ 4 ∧
    (1 - 4 * A ^ 2) * (∑ j, x2 j ^ 2) ^ 2 ≤ ∑ j, x2 j ^ 4 := by
  classical
  have hne : (univ : Finset J0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hpos; simp at hpos
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image univ x0 hne
  have hl0 : 0 < x0 i0 := by
    by_contra hneg; push Not at hneg
    have : ∑ j, x0 j ≤ 0 := Finset.sum_nonpos fun j hj => (hi0 j hj).trans hneg
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (∑ j, x0 j) / x0 i0 - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (∑ j, x0 j ^ 2) / x0 i0 ^ 2 - 1 := ⟨_, rfl⟩
  have sa : ∑ j, x0 j = x0 i0 * (1 + a) := by rw [ha]; field_simp; ring
  have sq : ∑ j, x0 j ^ 2 = x0 i0 ^ 2 * (1 + q) := by rw [hq]; field_simp; ring
  have ta : ∑ j ∈ univ.erase i0, x0 j = x0 i0 * a := by
    have := under_top x0 i0; rw [sa] at this; linarith
  have tq : ∑ j ∈ univ.erase i0, x0 j ^ 2 = x0 i0 ^ 2 * q := by
    have := under_top (fun j => x0 j ^ 2) i0; rw [sq] at this; linarith
  have ha0 : 0 ≤ a := by
    have h1 : 0 ≤ x0 i0 * a := by rw [← ta]; exact Finset.sum_nonneg fun j _ => p0 j
    exact nonneg_of_mul_nonneg_right h1 hl0
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ x0 i0 ^ 2 * q := by rw [← tq]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hqa : q ≤ a := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 * (x0 i0 * a) := by
      rw [← tq, ← ta, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (hi0 j (mem_univ j)) (p0 j)
    have h2 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a := by
      linarith [(by ring : x0 i0 * (x0 i0 * a) = x0 i0 ^ 2 * a)]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hqa2 : q ≤ a ^ 2 := by
    have h1 : x0 i0 ^ 2 * q ≤ x0 i0 ^ 2 * a ^ 2 := by
      rw [← tq]
      refine (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => p0 j).trans (le_of_eq ?_)
      rw [ta]; ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hAe : A = 2 * Real.log (1 + a) - Real.log (1 + q) := by
    rw [hAdef, sa, sq, Real.log_mul hl0.ne' (by linarith),
      Real.log_mul (by positivity) (by linarith), Real.log_pow]
    push_cast; ring
  obtain ⟨haM, hAa⟩ := start ha0 hq0 hqa hqa2 hAe hA
  have haM2 : a ^ 2 ≤ (557 / 10000) ^ 2 := by gcongr
  obtain ⟨j1, hj1, R1, q1, sR1, sq1', hR1, hq1, hqR1, h11, h12⟩ :=
    one_step x1 x0 p1 p0 e1 sq1 l1 s1 i0 hl0 (ρ := 1 * a) (κ := 1 * a ^ 2) (by linarith)
      (by rw [sa]; linarith) (by rw [sq]; gcongr; linarith) (by nlinarith)
      (by
        have : (1 + 1 * a) ^ 4 ≤ (1 + 1 * (557 / 10000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  obtain ⟨w1, v1⟩ := num_step (N := 2 ^ 1) (r := 1) (c := 1) (rr := 213 / 100) (cc := 228 / 100)
    (Q := 1 / 4) (M := 557 / 10000) (by norm_num) (by norm_num) (by norm_num) ha0 haM hR1 hq1 hqR1
    h11 h12 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨j2, hj2, R2, q2, sR2, sq2', hR2, hq2, hqR2, h21, h22⟩ :=
    one_step x2 x1 p2 p1 e2 sq2 l2 s2 j1 hj1 (ρ := 213 / 100 * a) (κ := 228 / 100 * a ^ 2)
      (by positivity) (by rw [sR1]; gcongr) (by rw [sq1']; gcongr) (by nlinarith)
      (by
        have : (1 + 213 / 100 * a) ^ 4 ≤ (1 + 213 / 100 * (557 / 10000 : ℝ)) ^ 4 := by gcongr
        exact this.trans (by norm_num))
  obtain ⟨w2, v2⟩ := num_step (N := 2 ^ 2) (r := 213 / 100) (c := 228 / 100) (rr := 472 / 100)
    (cc := 562 / 100) (Q := 3 / 5) (M := 557 / 10000) (by norm_num) (by norm_num) (by norm_num)
    ha0 haM hR2 hq2 hqR2 h21 h22 rfl rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have t4 : (189 / 100 * a) ^ 2 ≤ A ^ 2 := by gcongr
  have a2 : 0 ≤ a ^ 2 := sq_nonneg a
  exact ⟨share_bound x0 hl0 hq0 sq (by linarith) t4, share_bound x1 hj1 hq1 sq1' (by linarith) t4,
    share_bound x2 hj2 hq2 sq2' w2 t4⟩

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- The same for the waves that are cut off at a degree. -/
theorem tot_each {d : ℕ} (K : ℕ) (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    {A : ℝ} (hAdef : A = 2 * Real.log (tot G R β K N (fun a ↦ 2 * hs 0 N a) 0)
      - Real.log (tot G R β K (2 * N) (fun a ↦ 2 * hs 0 N a) 0)) (hA : A ≤ 21 / 200)
    (k : ℕ) (hk : k < 3) :
    (1 - 4 * A ^ 2) * tot G R β K (2 * N) (fun a ↦ 2 * hs k N a) 0 ^ 2
      ≤ tot G R β K (2 * N) (fun a ↦ 2 * hs (k + 1) N a) 0 := by
  classical
  have key : ∀ k : ℕ, ∃ lam : (Fin 3 → ZMod 2) × SliceMode (fun a ↦ 2 * hs k N a) d K → ℝ,
      (∀ j, 0 ≤ lam j) ∧ ∀ (L : ℕ) [NeZero L] (h : Fin 3 → ZMod 2),
        tot G R β K L (fun a ↦ 2 * hs k N a) (half (hs k N) h) = ∑ j, ch j.1 h * lam j ^ L :=
    fun k ↦ box_levels G K R hβ (hs k N)
  choose lam h0 hlam using key
  have s1 : ∀ k, ∑ j, lam k j ^ N = tot G R β K N (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k N 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul]
  have s2 : ∀ k, ∑ j, (lam k j ^ N) ^ 2 = tot G R β K (2 * N) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * N) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_zero_right, one_mul, ← pow_mul, mul_comm N 2]
  have s4 : ∀ k, ∑ j, (lam k j ^ N) ^ 4 = tot G R β K (2 * (2 * N)) (fun a ↦ 2 * hs k N a) 0 := by
    intro k
    rw [← half_zero (hs k N), hlam k (2 * (2 * N)) 0]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [ch_zero_right, one_mul, ← pow_mul]; congr 1; ring
  have sk : ∀ (k : ℕ) (hk : k < 3) (hk1 : k + 1 ≤ 3) (h : Fin (k + 1) → ZMod 2), h ≠ 0 →
      ∃ s : (Fin 3 → ZMod 2) × SliceMode (fun a ↦ 2 * hs k N a) d K → ℝ,
        (∀ i, s i = 1 ∨ s i = -1) ∧ 0 < ∑ i, s i * (lam k i ^ N) ^ 2 ∧
        ∑ j, ch (first hk1 j.1) h * lam (k + 1) j ^ N = ∑ i, s i * (lam k i ^ N) ^ 2 := by
    intro k hk hk1 h hh
    obtain ⟨g, hg⟩ := turned_down G R β K N k hk h hh
    have e1 : ∑ i, ch i.1 g * (lam k i ^ N) ^ 2
        = tot G R β K (2 * N) (fun a ↦ 2 * hs k N a) (half (hs k N) g) := by
      rw [hlam k (2 * N) g]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm N 2]
    refine ⟨fun i ↦ ch i.1 g, fun i ↦ ch_eq _ _, ?_, ?_⟩
    · rw [e1]; exact tot_pos G K R hβ _ _ _
    · rw [e1, ← hg, hlam (k + 1) N (FifteenDoubles4D.ext h)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ch_ext]
  have p : ∀ k j, 0 ≤ lam k j ^ N := fun k j ↦ pow_nonneg (h0 k j) N
  obtain ⟨m0, m1, m2⟩ := levels_each (fun j ↦ lam 0 j ^ N) (fun j ↦ lam 1 j ^ N)
    (fun j ↦ lam 2 j ^ N) (p 0) (p 1) (p 2)
    (fun j ↦ first (by norm_num : 0 + 1 ≤ 3) j.1) (fun j ↦ first (by norm_num : 1 + 1 ≤ 3) j.1)
    (by rw [s1]; exact tot_pos G K R hβ _ _ _)
    (by rw [s2, s4]; exact tot_slice_sq G R β K N 0 (by norm_num))
    (by rw [s2, s4]; exact tot_slice_sq G R β K N 1 (by norm_num))
    (by rw [s1, s1]; exact tot_slice_lin G R hβ K N 0 (by norm_num))
    (by rw [s1, s1]; exact tot_slice_lin G R hβ K N 1 (by norm_num))
    (sk 0 (by norm_num) (by norm_num)) (sk 1 (by norm_num) (by norm_num))
    (A := A) (by rw [s1, s2]; exact hAdef) hA
  rw [s2, s4] at m0 m1 m2
  have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · rw [← tot_slice_sq G R β K N 0 (by norm_num)] at m0; exact m0
  · rw [← tot_slice_sq G R β K N 1 (by norm_num)] at m1; exact m1
  · rw [← tot_slice_sq G R β K N 2 (by norm_num)] at m2; exact m2

/-- the box on the way whose first `k` sides are doubled -/
def onTheWay (k N : ℕ) : Fin 4 → ℕ := cons4 (2 * N) (fun a ↦ 2 * hs k N a)

instance instNeZeroOnTheWay (k N : ℕ) [NeZero N] (μ : Fin 4) : NeZero (onTheWay k N μ) := by
  unfold onTheWay; infer_instance

lemma card_onTheWay (k N : ℕ) [NeZero N] (hk : k < 3) :
    Fintype.card (Squares (Site4D (onTheWay (k + 1) N)))
      = 2 * Fintype.card (Squares (Site4D (onTheWay k N))) := by
  rw [Fintype.card_prod, Fintype.card_prod, card_site, card_site, Fin.prod_univ_four,
    Fin.prod_univ_four]
  have e : ∀ j, onTheWay j N 0 = 2 * N ∧ onTheWay j N 1 = 2 * hs j N 0 ∧
      onTheWay j N 2 = 2 * hs j N 1 ∧ onTheWay j N 3 = 2 * hs j N 2 := fun j ↦ ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨a0, a1, a2, a3⟩ := e (k + 1)
  obtain ⟨b0, b1, b2, b3⟩ := e k
  rw [a0, a1, a2, a3, b0, b1, b2, b3]
  have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> simp [hs] <;> ring

/-- **WHAT EVERY DOUBLING LOSES.** In a box that keeps at most a tenth: the doubling of the time
loses at most what the box keeps, and each of the three doublings of a side after it at most four
times the square of that. -/
theorem lost_on_the_way {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) [NeZero N]
    (hA : kept G R β N ≤ 1 / 10) :
    1 - boxWhole G R β (onTheWay 0 N) / boxWhole G R β (cons4 N (fun _ ↦ 2 * N)) ^ 2
      ≤ kept G R β N ∧
    ∀ k, k < 3 → 1 - boxWhole G R β (onTheWay (k + 1) N) / boxWhole G R β (onTheWay k N) ^ 2
      ≤ 4 * kept G R β N ^ 2 := by
  have e0 : (fun a ↦ 2 * hs 0 N a) = fun _ : Fin 3 ↦ 2 * N := by funext a; simp [hs]
  constructor
  · have z1 : 0 < boxWhole G R β (cons4 N (fun _ ↦ 2 * N)) := whole_pos G R β _
    have z2 : 0 < boxWhole G R β (cons4 (2 * N) (fun _ ↦ 2 * N)) := whole_pos G R β _
    have hw : boxWhole G R β (onTheWay 0 N) = boxWhole G R β (cons4 (2 * N) (fun _ ↦ 2 * N)) :=
      (box_congr G R β (by unfold onTheWay; rw [e0]) (fun _ ↦ 0)).2
    have hk : kept G R β N = 2 * Real.log (boxWhole G R β (cons4 N (fun _ ↦ 2 * N)))
        - Real.log (boxWhole G R β (cons4 (2 * N) (fun _ ↦ 2 * N))) := by
      unfold kept
      rw [swapDefect4D_eq_exact G R β N, max_eq_left hβ]
      rfl
    have he : Real.exp (-kept G R β N) = boxWhole G R β (onTheWay 0 N)
        / boxWhole G R β (cons4 N (fun _ ↦ 2 * N)) ^ 2 := by
      rw [hw, hk, neg_sub, Real.exp_sub, Real.exp_log z2, exp_two_log z1]
    rw [← he]
    have := Real.add_one_le_exp (-kept G R β N); linarith
  · intro k hk
    have z1 : 0 < boxWhole G R β (onTheWay k N) := whole_pos G R β _
    set c := Real.exp (β * ((d : ℝ) + 1)) with hc
    have hc0 : 0 < c := Real.exp_pos _
    set m := Fintype.card (Squares (Site4D (onTheWay k N))) with hm
    have t1 := tendsto_total G R hβ
      (turned (2 * N) (fun a ↦ 2 * hs k N a) (turn (fun a ↦ 2 * hs k N a) 0))
    have t2 := tendsto_total G R hβ
      (turned (2 * N) (fun a ↦ 2 * hs (k + 1) N a) (turn (fun a ↦ 2 * hs (k + 1) N a) 0))
    rw [whole_turned_zero G R hβ, ← hc] at t1 t2
    have c1 : Fintype.card (Squares (Site4D (cons4 (2 * N) fun a ↦ 2 * hs k N a))) = m := rfl
    have c2 : Fintype.card (Squares (Site4D (cons4 (2 * N) fun a ↦ 2 * hs (k + 1) N a))) = 2 * m :=
      card_onTheWay k N hk
    rw [c1] at t1; rw [c2] at t2
    have t3 := tendsto_polyAxis0Defect G R hβ N (fun _ ↦ 2 * N)
    rw [← max_eq_left hβ, ← swapDefect4D_eq_exact G R β N, max_eq_left hβ] at t3
    have h1 : (1 - 4 * kept G R β N ^ 2) * (c ^ m * whole G R β (box (2 * N)
        fun a ↦ 2 * hs k N a)) ^ 2 ≤ c ^ (2 * m) * whole G R β (box (2 * N)
        fun a ↦ 2 * hs (k + 1) N a) := by
      refine le_of_tendsto_of_tendsto ((((t3.pow 2).const_mul 4).const_sub 1).mul (t1.pow 2)) t2 ?_
      filter_upwards [t3.eventually_lt_const
        (show swapDefect4D G (charPlaq G R) β N < 21 / 200 from lt_of_le_of_lt hA (by norm_num))]
        with K hK
      refine tot_each G K R hβ N ?_ hK.le k hk
      rw [tot_congr G R β K N e0, tot_congr G R β K (2 * N) e0]
      simp only [tot_zero_eq_poly G K R hβ]
      rfl
    have h2 : (1 - 4 * kept G R β N ^ 2) * boxWhole G R β (onTheWay k N) ^ 2
        ≤ boxWhole G R β (onTheWay (k + 1) N) := by
      have hp : 0 < c ^ (2 * m) := pow_pos hc0 _
      refine le_of_mul_le_mul_left ?_ hp
      calc _ = (1 - 4 * kept G R β N ^ 2) * (c ^ m * whole G R β (box (2 * N)
            fun a ↦ 2 * hs k N a)) ^ 2 := by
            change c ^ (2 * m) * ((1 - 4 * kept G R β N ^ 2) * whole G R β (box (2 * N)
              fun a ↦ 2 * hs k N a) ^ 2) = _
            rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
        _ ≤ _ := h1
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    exact h2

end OnTheWay

/-! ## One cold box settles the endless world -/

section World

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- the box whose time is `N` strokes long and whose sides are twice that -/
def cold (N : ℕ) : Fin 4 → ℕ := cons4 N (fun _ ↦ 2 * N)

instance instNeZeroCold (N : ℕ) [NeZero N] (μ : Fin 4) : NeZero (cold N μ) := by
  unfold cold; infer_instance

lemma rung_numbers {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 10) :
    seamBound A + 3 * seamBound (4 * A ^ 2) ≤ 5 * Real.sqrt A := by
  have hs0 := Real.sqrt_nonneg A
  have hs := Real.sq_sqrt hA0
  have h6 : Real.sqrt A ≤ 317 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have h1 : Real.sqrt (2 * A) ≤ 1415 / 1000 * Real.sqrt A := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hs]; nlinarith
  have h2 : Real.sqrt (2 * (4 * A ^ 2)) ≤ 2829 / 1000 * A := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg A]
  have h3 : A ≤ 317 / 1000 * Real.sqrt A := by nlinarith
  unfold seamBound
  nlinarith

/-- From the box that is half as long in time to the cube. -/
lemma to_the_cube {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n]
    (hA : kept G R β (2 * n) ≤ 1 / 10) {r : ℕ} (hr : r < n) {Φ : (EndlessLinks → G) → ℝ}
    (cΦ : Continuous Φ) (hΦ : Within r Φ) {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) :
    |boxMean G R β (cold (2 * n)) Φ - boxMean G R β (onTheWay 0 (2 * n)) Φ|
      ≤ B * seamBound (kept G R β (2 * n)) := by
  refine (double_side G R β (cold (2 * n)) (onTheWay 0 (2 * n)) 0 n rfl rfl ?_ hr ?_ cΦ hΦ
    hB).trans (mul_le_mul_of_nonneg_left (seamBound_mono (lost_on_the_way G R hβ (2 * n) hA).1)
      ((abs_nonneg _).trans (hB 1)))
  · intro μ hμ
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hμ
    change 2 * hs 0 (2 * n) a = 2 * (2 * n)
    simp [hs]
  · refine Fin.cases ?_ fun a ↦ ?_
    · change r < 2 * n; omega
    · change r < 2 * (2 * n); omega

/-- **ONE RUNG.** Let the box keep at most a tenth. Doubled in every direction, it shows the same
means of all that lies in a corner of it, up to five times the bound times the root of what it
keeps. -/
theorem one_rung {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n]
    (hA : kept G R β (2 * n) ≤ 1 / 10) {r : ℕ} (hr : r < n) {Φ : (EndlessLinks → G) → ℝ}
    (cΦ : Continuous Φ) (hΦ : Within r Φ) {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) :
    |boxMean G R β (cold (2 * n)) Φ - boxMean G R β (cold (2 * (2 * n))) Φ|
      ≤ 5 * B * Real.sqrt (kept G R β (2 * n)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  set A := kept G R β (2 * n) with hAd
  have hA0 : 0 ≤ A := kept_nonneg G R β _
  have dk := (lost_on_the_way G R hβ (2 * n) hA).2
  rw [← hAd] at dk
  have s0 := to_the_cube G R hβ n hA hr cΦ hΦ hB
  rw [← hAd] at s0
  have sk : ∀ k, k < 3 → |boxMean G R β (onTheWay k (2 * n)) Φ
      - boxMean G R β (onTheWay (k + 1) (2 * n)) Φ| ≤ B * seamBound (4 * A ^ 2) := by
    intro k hk
    have h1 : ∀ j a, 2 * n ≤ hs j (2 * n) a := by intro j a; unfold hs; split_ifs <;> omega
    refine (double_side G R β (onTheWay k (2 * n)) (onTheWay (k + 1) (2 * n))
      (⟨k, hk⟩ : Fin 3).succ (2 * n) ?_ ?_ ?_ (by omega) ?_ cΦ hΦ hB).trans
      (mul_le_mul_of_nonneg_left (seamBound_mono (dk k hk)) hB0)
    · change 2 * hs k (2 * n) ⟨k, hk⟩ = _; rw [hs_self]
    · change 2 * hs (k + 1) (2 * n) ⟨k, hk⟩ = _; rw [hs_succ_self]
    · refine Fin.cases (fun _ ↦ rfl) fun a ha ↦ ?_
      change 2 * hs (k + 1) (2 * n) a = 2 * hs k (2 * n) a
      rw [hs_succ_ne k (2 * n) hk a fun h ↦ ha (by rw [h])]
    · refine Fin.cases ?_ fun a ↦ ?_
      · change r < 2 * (2 * n); omega
      · change r < 2 * hs k (2 * n) a; have := h1 k a; omega
  have e3 : boxMean G R β (onTheWay 3 (2 * n)) Φ = boxMean G R β (cold (2 * (2 * n))) Φ := by
    refine (box_congr G R β ?_ Φ).1
    unfold onTheWay cold
    congr 1; funext a; simp [hs]
  have t1 := sk 0 (by norm_num); have t2 := sk 1 (by norm_num); have t3 := sk 2 (by norm_num)
  norm_num at t1 t2 t3
  rw [e3] at t3
  calc |boxMean G R β (cold (2 * n)) Φ - boxMean G R β (cold (2 * (2 * n))) Φ|
      = |(boxMean G R β (cold (2 * n)) Φ - boxMean G R β (onTheWay 0 (2 * n)) Φ)
        + (boxMean G R β (onTheWay 0 (2 * n)) Φ - boxMean G R β (onTheWay 1 (2 * n)) Φ)
        + (boxMean G R β (onTheWay 1 (2 * n)) Φ - boxMean G R β (onTheWay 2 (2 * n)) Φ)
        + (boxMean G R β (onTheWay 2 (2 * n)) Φ - boxMean G R β (cold (2 * (2 * n))) Φ)| := by
          congr 1; ring
    _ ≤ B * seamBound A + B * seamBound (4 * A ^ 2) + B * seamBound (4 * A ^ 2)
        + B * seamBound (4 * A ^ 2) :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add s0 t1)) t2)) t3)
    _ = B * (seamBound A + 3 * seamBound (4 * A ^ 2)) := by ring
    _ ≤ B * (5 * Real.sqrt A) := mul_le_mul_of_nonneg_left (rung_numbers hA0 hA) hB0
    _ = _ := by ring

lemma kept_fades {d : ℕ} (R : ContUnitaryRep G d) (β : ℝ) (N : ℕ) (hA : kept G R β N ≤ 1 / 10)
    (k : ℕ) : kept G R β (2 ^ k * N) ≤ 1 / 10 * (19 / 20) ^ k := by
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    have h0 := kept_nonneg G R β (2 ^ k * N)
    have h1 : kept G R β (2 ^ k * N) ≤ 1 / 10 := (kept_squares G R β N hA k).1
    have h2 := swapDefect4D_double_le G R β (2 ^ k * N) (lt_of_le_of_lt h1 (by norm_num))
    rw [← mul_assoc, ← pow_succ'] at h2
    refine le_trans h2 ?_
    change 19 / 2 * kept G R β (2 ^ k * N) ^ 2 ≤ _
    have h3 : 19 / 2 * kept G R β (2 ^ k * N) ^ 2 ≤ 19 / 20 * kept G R β (2 ^ k * N) := by nlinarith
    calc _ ≤ _ := h3
      _ ≤ 19 / 20 * (1 / 10 * (19 / 20) ^ k) := by gcongr
      _ = _ := by ring

/-- **ONE COLD BOX SETTLES THE ENDLESS WORLD.** For every compact group and every setting `β` that
is not negative, let one box of an even side keep at most a tenth. Then for all that can be looked
at in a corner of the lattice the means of the boxes that are doubled again and again settle down,
and the boxes that are crossed through time and length at once settle down at the same values. -/
theorem endless_world {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) [NeZero n]
    (hA : kept G R β (2 * n) ≤ 1 / 10) {r : ℕ} {Φ : (EndlessLinks → G) → ℝ}
    (cΦ : Continuous Φ) (hΦ : Within r Φ) {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) :
    ∃ E : ℝ, Tendsto (fun k : ℕ ↦ boxMean G R β (cold (2 * (2 ^ k * n))) Φ) atTop (𝓝 E) ∧
      Tendsto (fun k : ℕ ↦ mean G R β (crossed (dia (2 * (2 ^ k * n)) (2 * (2 * (2 ^ k * n)))
        (2 * (2 * (2 ^ k * n)))) both) (seen _ Φ)) atTop (𝓝 E) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  have e1 : ∀ k : ℕ, 2 * (2 ^ k * n) = 2 ^ k * (2 * n) := fun k ↦ by ring
  have hk1 : ∀ k : ℕ, kept G R β (2 * (2 ^ k * n)) ≤ 1 / 10 := fun k ↦ by
    rw [e1]; exact (kept_squares G R β (2 * n) hA k).1
  have hk2 : ∀ k : ℕ, Real.sqrt (kept G R β (2 * (2 ^ k * n)))
      ≤ Real.sqrt (1 / 10) * Real.sqrt (19 / 20) ^ k := by
    intro k
    rw [Real.sqrt_le_left (by positivity), mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), e1]
    exact kept_fades G R β (2 * n) hA k
  have hρ1 : Real.sqrt (19 / 20) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  have hlarge : ∀ k : ℕ, r < 2 ^ (k + r) * n := by
    intro k
    have h1 : r < 2 ^ r := Nat.lt_two_pow_self
    have h2 : 2 ^ r ≤ 2 ^ (k + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    calc r < 2 ^ (k + r) := by omega
      _ ≤ 2 ^ (k + r) * n := Nat.le_mul_of_pos_right _ h3
  let f : ℕ → ℝ := fun k ↦ boxMean G R β (cold (2 * (2 ^ (k + r) * n))) Φ
  have hf : ∀ k, dist (f k) (f (k + 1)) ≤ 5 * B * Real.sqrt (1 / 10) * Real.sqrt (19 / 20) ^ k := by
    intro k
    have h1 := one_rung G R hβ (2 ^ (k + r) * n) (hk1 (k + r)) (hlarge k) cΦ hΦ hB
    have h2 : boxMean G R β (cold (2 * (2 * (2 ^ (k + r) * n)))) Φ = f (k + 1) := by
      refine (box_congr G R β ?_ Φ).1
      congr 1; rw [show k + 1 + r = (k + r) + 1 by ring, pow_succ]; ring
    rw [h2] at h1
    rw [Real.dist_eq]
    refine h1.trans ?_
    have h3 := hk2 (k + r)
    have h4 : Real.sqrt (19 / 20) ^ (k + r) ≤ Real.sqrt (19 / 20) ^ k :=
      pow_le_pow_of_le_one (Real.sqrt_nonneg _) hρ1.le (by omega)
    calc 5 * B * Real.sqrt (kept G R β (2 * (2 ^ (k + r) * n)))
        ≤ 5 * B * (Real.sqrt (1 / 10) * Real.sqrt (19 / 20) ^ (k + r)) := by gcongr
      _ ≤ 5 * B * (Real.sqrt (1 / 10) * Real.sqrt (19 / 20) ^ k) := by gcongr
      _ = _ := by ring
  obtain ⟨E, hE⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hρ1 hf)
  have hE1 : Tendsto (fun k : ℕ ↦ boxMean G R β (cold (2 * (2 ^ k * n))) Φ) atTop (𝓝 E) :=
    (tendsto_add_atTop_iff_nat r).mp hE
  refine ⟨E, hE1, ?_⟩
  -- the crossed boxes
  have hd : ∀ k : ℕ, |boxMean G R β (cold (2 * (2 ^ (k + r) * n))) Φ
      - mean G R β (crossed (dia (2 * (2 ^ (k + r) * n)) (2 * (2 * (2 ^ (k + r) * n)))
        (2 * (2 * (2 ^ (k + r) * n)))) both) (seen _ Φ)|
      ≤ 9 / 5 * B * (Real.sqrt (1 / 10) * Real.sqrt (19 / 20) ^ (k + r)) := by
    intro k
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (k + r) * n := ⟨_, rfl⟩
    have h3 := hk2 (k + r)
    have hl := hlarge k
    have h1' := hk1 (k + r)
    have im : NeZero m := by rw [hm]; infer_instance
    have key : |boxMean G R β (cold (2 * m)) Φ
        - mean G R β (crossed (dia (2 * m) (2 * (2 * m)) (2 * (2 * m))) both) (seen _ Φ)|
        ≤ 9 / 5 * B * Real.sqrt (kept G R β (2 * m)) := by
      rw [← hm] at hl h1'
      have cs : Continuous (seen (dia (2 * m) (2 * (2 * m)) (2 * (2 * m))) Φ) :=
        cΦ.comp (continuous_pi fun e ↦ continuous_apply _)
      have h4 := cold_box_cannot_tell G R hβ m h1' cs
        (early_seen m ![2 * m, 2 * (2 * m), 2 * (2 * m)] hl hΦ) fun U ↦ hB _
      have el : lengthOnly = Pi.single 1 1 := by funext μ; fin_cases μ <;> rfl
      have h5 := (one_wall_mean G R β (dia (2 * m) (2 * (2 * m)) (2 * (2 * m))) (cold (2 * m)) 1
        rfl (fun μ hμ ↦ by
          rcases fin4_cases μ with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd rfl hμ
          · rfl
          · rfl)).2 (r := r) (fun κ ↦ by
            rcases fin4_cases κ with rfl | rfl | rfl | rfl
            · change r < 2 * m; omega
            · change r < 2 * m; omega
            · change r < 2 * (2 * m); omega
            · change r < 2 * (2 * m); omega) hΦ
      rw [el, ← h5] at h4
      exact h4
    subst hm
    refine key.trans ?_
    gcongr
  have hz : Tendsto (fun k : ℕ ↦ 9 / 5 * B * (Real.sqrt (1 / 10) * Real.sqrt (19 / 20) ^ (k + r)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat r).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg (19 / 20)) hρ1)
    have h2 := (h1.const_mul (Real.sqrt (1 / 10))).const_mul (9 / 5 * B)
    rw [mul_zero, mul_zero] at h2
    exact h2
  have h5 := squeeze_zero_norm (fun k ↦ (by rw [Real.norm_eq_abs]; exact hd k)) hz
  rw [← tendsto_add_atTop_iff_nat r]
  have h6 := hE.sub h5
  rw [sub_zero] at h6
  refine h6.congr fun k ↦ ?_
  simp only [f]; ring

/-- **NO DIRECTION IS TIME.** Under the same one condition the endless world shows the same when its
four directions are exchanged in any way. The boxes that lead to it are half as long in time as
they are in their sides. The endless world does not know which side that was. -/
theorem no_direction_is_time {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    [NeZero n] (hA : kept G R β (2 * n) ≤ 1 / 10) {r : ℕ} {Φ : (EndlessLinks → G) → ℝ}
    (cΦ : Continuous Φ) (hΦ : Within r Φ) {B : ℝ} (hB : ∀ U, |Φ U| ≤ B)
    (σ : Equiv.Perm (Fin 4)) :
    ∃ E : ℝ, Tendsto (fun k : ℕ ↦ boxMean G R β (cold (2 * (2 ^ k * n))) Φ) atTop (𝓝 E) ∧
      Tendsto (fun k : ℕ ↦ boxMean G R β (cold (2 * (2 ^ k * n))) (exchanged σ Φ)) atTop
        (𝓝 E) := by
  have cΦ' : Continuous (exchanged σ Φ) := cΦ.comp (continuous_pi fun e ↦ continuous_apply _)
  have hΦ' : Within r (exchanged σ Φ) := fun U W h ↦ hΦ _ _ fun e he ↦ h _ fun ν ↦ he _
  have cube : ∀ (m : ℕ) (ν : Fin 4), onTheWay 0 m ν = 2 * m := fun m ↦
    Fin.cases rfl fun a ↦ by change 2 * hs 0 m a = 2 * m; simp [hs]
  have hk : ∀ k : ℕ, kept G R β (2 * (2 ^ k * n)) ≤ 1 / 10 * (19 / 20) ^ k := fun k ↦ by
    rw [show 2 * (2 ^ k * n) = 2 ^ k * (2 * n) by ring]; exact kept_fades G R β (2 * n) hA k
  have hz : Tendsto (fun k : ℕ ↦ 2 * (B * seamBound (1 / 10 * (19 / 20 : ℝ) ^ k))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 19 / 20 by norm_num)
      (by norm_num)).const_mul (1 / 10)
    have h2 : Continuous fun D ↦ 2 * (B * seamBound D) := by unfold seamBound; fun_prop
    have h3 := (h2.tendsto _).comp h1
    rw [show 2 * (B * seamBound (1 / 10 * (0 : ℝ))) = 0 by simp [seamBound]] at h3
    exact h3
  obtain ⟨E, hE, -⟩ := endless_world G R hβ n hA cΦ hΦ hB
  refine ⟨E, hE, ?_⟩
  have hd : ∀ᶠ k : ℕ in atTop, ‖boxMean G R β (cold (2 * (2 ^ k * n))) (exchanged σ Φ)
      - boxMean G R β (cold (2 * (2 ^ k * n))) Φ‖
        ≤ 2 * (B * seamBound (1 / 10 * (19 / 20 : ℝ) ^ k)) := by
    filter_upwards [eventually_ge_atTop r] with k hkr
    have h1 : kept G R β (2 * (2 ^ k * n)) ≤ 1 / 10 := (hk k).trans (by
      have : ((19 : ℝ) / 20) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)
    have hr : r < 2 ^ k * n := by
      have h2 : k < 2 ^ k := Nat.lt_two_pow_self
      have h3 : 2 ^ k ≤ 2 ^ k * n := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne n))
      omega
    have a1 := to_the_cube G R hβ (2 ^ k * n) h1 hr cΦ' hΦ' fun U ↦ hB _
    have a2 := to_the_cube G R hβ (2 ^ k * n) h1 hr cΦ hΦ hB
    rw [(box_exchanged G R β (onTheWay 0 (2 * (2 ^ k * n))) (onTheWay 0 (2 * (2 ^ k * n))) σ
      fun ν ↦ by rw [cube, cube]).2 Φ] at a1
    have a3 : B * seamBound (kept G R β (2 * (2 ^ k * n)))
        ≤ B * seamBound (1 / 10 * (19 / 20 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left (seamBound_mono (hk k)) ((abs_nonneg _).trans (hB 1))
    rw [Real.norm_eq_abs, abs_le]
    rw [abs_le] at a1 a2
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h5 := (squeeze_zero_norm' hd hz).add hE
  rw [zero_add] at h5
  exact h5.congr fun k ↦ by ring

/-- `Φ` looks only at links on the side of the diagonal where the time is ahead of the length. -/
def TimeAhead {G : Type*} (Φ : (EndlessLinks → G) → ℝ) : Prop :=
  ∀ U W : EndlessLinks → G,
    (∀ e : EndlessLinks, e.1 1 ≤ e.1 0 → (e.2 = 1 → e.1 1 < e.1 0) → U e = W e) → Φ U = Φ W

lemma swPlace_place (L A B : ℕ) (w : Fin 4 → ℤ) :
    swPlace (place (dia L A B) w) = place (dia L A B) (w ∘ (Equiv.swap (0 : Fin 4) 1).symm) := by
  funext μ
  rcases fin4_cases μ with rfl | rfl | rfl | rfl <;> rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma seen_act (L A B : ℕ) [NeZero L] [NeZero (2 * L)] (Φ : (EndlessLinks → G) → ℝ)
    (U : (Site4D (dia L A B) × ZMod 2) × Fin 4 → G) :
    seen (dia L A B) Φ ((crossedDiagonal L A B).mirror.act U)
      = seen (dia L A B) (exchanged (Equiv.swap 0 1) Φ) U := by
  unfold seen exchanged
  congr 1
  funext e
  rw [Diagonal.act_apply]
  change U ((swPlace (place (dia L A B) e.1), 0), Equiv.swap (0 : Fin 4) 1 e.2) = _
  rw [swPlace_place]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
lemma seen_sees (L A B : ℕ) [NeZero L] [NeZero (2 * L)] {r : ℕ} (hr : r < L)
    {Φ : (EndlessLinks → G) → ℝ} (hΦ : Within r Φ) (aΦ : TimeAhead Φ) :
    (crossedDiagonal L A B).mirror.Sees (seen (dia L A B) Φ) := by
  classical
  intro U W h
  -- the links in the corner and on this side agree
  have hag : ∀ e : EndlessLinks, (∀ ν, 0 ≤ e.1 ν ∧ e.1 ν ≤ r) → e.1 1 ≤ e.1 0 →
      (e.2 = 1 → e.1 1 < e.1 0) →
      U ((place (dia L A B) e.1, 0), e.2) = W ((place (dia L A B) e.1, 0), e.2) := by
    rintro ⟨w, μ⟩ he h1 h2
    refine h _ ?_
    change w 1 ≤ w 0 at h1
    change μ = 1 → w 1 < w 0 at h2
    have b0 : 0 ≤ w 0 ∧ w 0 ≤ r := he 0
    have b1 : 0 ≤ w 1 ∧ w 1 ≤ r := he 1
    have v : ∀ κ : ℤ, 0 ≤ κ → κ ≤ r → ((κ : ZMod L).val : ℤ) = κ := by
      intro κ k1 k2
      have : (κ : ZMod L) = ((κ.toNat : ℕ) : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg k1]
      rw [this, ZMod.val_cast_of_lt (by omega), Int.toNat_of_nonneg k1]
    have hd : ahead (place (dia L A B) w, (0 : ZMod 2))
        = (((w 0 - w 1).toNat : ℕ) : ZMod (2 * L)) := by
      have h6 : (((w 0 - w 1).toNat : ℕ) : ZMod (2 * L)) = ((w 0 - w 1 : ℤ) : ZMod (2 * L)) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [ahead_eq (place (dia L A B) w, (0 : ZMod 2)) ((w 0 : ℤ) : ZMod L) ((w 1 : ℤ) : ZMod L) 0
        rfl rfl rfl, v _ b0.1 b0.2, v _ b1.1 b1.2, h6]
      congr 1
      simp
    have hv : ((crossedDiagonal L A B).dif (place (dia L A B) w, 0)).val = (w 0 - w 1).toNat := by
      change (ahead (place (dia L A B) w, (0 : ZMod 2))).val = _
      rw [hd, ZMod.val_cast_of_lt (by omega)]
    rcases fin4_cases μ with rfl | rfl | rfl | rfl
    · left; left
      refine ⟨rfl, ?_⟩
      change ((crossedDiagonal L A B).dif (place (dia L A B) w, 0)).val < L
      rw [hv]; omega
    · left; right; left
      have := h2 rfl
      refine ⟨rfl, ?_, ?_⟩
      · change 0 < ((crossedDiagonal L A B).dif (place (dia L A B) w, 0)).val
        rw [hv]; omega
      · change ((crossedDiagonal L A B).dif (place (dia L A B) w, 0)).val ≤ L
        rw [hv]; omega
    · by_cases h3 : w 0 = w 1
      · right
        have h4 := (crossedDiagonal L A B).walls (place (dia L A B) w, 0)
          (Or.inl (by rw [hv]; omega))
        exact Prod.ext h4 rfl
      · left; right; right
        refine ⟨show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, ?_, ?_⟩
        · change 0 < ((crossedDiagonal L A B).dif (place (dia L A B) w, 0)).val
          rw [hv]; omega
        · change ((crossedDiagonal L A B).dif (place (dia L A B) w, 0)).val < L
          rw [hv]; omega
    · by_cases h3 : w 0 = w 1
      · right
        have h4 := (crossedDiagonal L A B).walls (place (dia L A B) w, 0)
          (Or.inl (by rw [hv]; omega))
        exact Prod.ext h4 rfl
      · left; right; right
        refine ⟨show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, ?_, ?_⟩
        · change 0 < ((crossedDiagonal L A B).dif (place (dia L A B) w, 0)).val
          rw [hv]; omega
        · change ((crossedDiagonal L A B).dif (place (dia L A B) w, 0)).val < L
          rw [hv]; omega
  -- so the two fields may be exchanged first outside the corner, then behind the diagonal
  let X : EndlessLinks → G := fun e ↦ if ∀ ν, 0 ≤ e.1 ν ∧ e.1 ν ≤ r then
    U ((place (dia L A B) e.1, 0), e.2) else W ((place (dia L A B) e.1, 0), e.2)
  have e1 : seen (dia L A B) Φ U = Φ X := hΦ _ _ fun e he ↦ by simp only [X]; rw [ite_eq_left he]
  have e2 : Φ X = seen (dia L A B) Φ W := by
    refine aΦ _ _ fun e h1 h2 ↦ ?_
    simp only [X]
    by_cases he : ∀ ν, 0 ≤ e.1 ν ∧ e.1 ν ≤ r
    · rw [ite_eq_left he]; exact hag e he h1 h2
    · rw [ite_eq_right he]
  rw [e1, e2]

/-- **THE SECOND MIRROR OF THE ENDLESS WORLD.** Under the same one condition the endless world has
the mirror that exchanges time and length, exactly: what looks only at the side where the time is
ahead, times its image, has a mean that is not negative. -/
theorem endless_second_mirror {d : ℕ} (R : ContUnitaryRep G d) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ)
    [NeZero n] (hA : kept G R β (2 * n) ≤ 1 / 10) {r : ℕ} {Φ : (EndlessLinks → G) → ℝ}
    (cΦ : Continuous Φ) (hΦ : Within r Φ) (aΦ : TimeAhead Φ) {B : ℝ} (hB : ∀ U, |Φ U| ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ Tendsto (fun k : ℕ ↦ boxMean G R β (cold (2 * (2 ^ k * n)))
      (fun W ↦ exchanged (Equiv.swap 0 1) Φ W * Φ W)) atTop (𝓝 E) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 1)
  have cx : Continuous (exchanged (Equiv.swap (0 : Fin 4) 1) Φ) :=
    cΦ.comp (continuous_pi fun e ↦ continuous_apply _)
  have wx : Within r (exchanged (Equiv.swap (0 : Fin 4) 1) Φ) := fun U W h ↦
    hΦ _ _ fun e he ↦ h _ fun κ ↦ he _
  obtain ⟨E, h1, h2⟩ := endless_world G R hβ n hA
    (Φ := fun W ↦ exchanged (Equiv.swap 0 1) Φ W * Φ W) (cx.mul cΦ)
    (fun U W h ↦ by simp only; rw [wx U W h, hΦ U W h]) (B := B ^ 2) (fun U ↦ by
      rw [abs_mul, pow_two]; exact mul_le_mul (hB _) (hB _) (abs_nonneg _) hB0)
  refine ⟨E, ?_, h1⟩
  refine ge_of_tendsto h2 ?_
  filter_upwards [Filter.eventually_ge_atTop r] with k hk
  have hl : r < 2 * (2 ^ k * n) := by
    have h1 : r < 2 ^ r := Nat.lt_two_pow_self
    have h2 : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h3 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have h4 : 2 ^ k ≤ 2 ^ k * n := Nat.le_mul_of_pos_right _ h3
    omega
  have h3 := second_mirror G R hβ (2 * (2 ^ k * n)) (2 * (2 * (2 ^ k * n)))
    (2 * (2 * (2 ^ k * n))) (F := seen _ Φ)
    (cΦ.comp (continuous_pi fun e ↦ continuous_apply _)) (seen_sees G _ _ _ hl hΦ aΦ)
  simp_rw [seen_act] at h3
  exact h3

end World

/-! ## A world with two mirrors: the levels, and the turning by an angle that is not real -/

section Spin

/-- **THE LEVELS OF A MIRROR.** A function `S` of the time and the length that is positive in the
mirror of the time is a sum over levels `(ω, q)`, energies `ω` that are not negative and momenta
`q`: `S t x = ∫ e^(-ω t + i q x)` for `t > 0`. -/
structure Levels (S : ℝ → ℝ → ℝ) (ρ : Measure (ℝ × ℝ)) : Prop where
  up : ∀ᵐ w ∂ρ, 0 ≤ w.1
  fin : ∀ ε : ℝ, 0 < ε → Integrable (fun w : ℝ × ℝ ↦ Real.exp (-(ε * w.1))) ρ
  reads : ∀ t : ℝ, 0 < t → ∀ x : ℝ,
    (S t x : ℂ) = ∫ w, Complex.exp (-(w.1 * t : ℝ) + (w.2 * x : ℝ) * Complex.I) ∂ρ

/-- the function `S`, turned by an eighth of the circle -/
def eighth (S : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := fun t x ↦
  S ((t - x) / Real.sqrt 2) ((t + x) / Real.sqrt 2)

/-- one level, read at the distance `r` and at the angle `z`, which need not be real -/
def turnE (r : ℝ) (w : ℝ × ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(r * w.1 : ℝ) * Complex.cos z + (r * w.2 : ℝ) * Complex.I * Complex.sin z)

/-- the sum of the levels, read at the distance `r` and at the angle `z` -/
def turnS (ρ : Measure (ℝ × ℝ)) (r : ℝ) (z : ℂ) : ℂ := ∫ w, turnE r w z ∂ρ

lemma norm_turnE (r : ℝ) (w : ℝ × ℝ) (z : ℂ) :
    ‖turnE r w z‖
      = Real.exp (-(r * Real.cos z.re * (w.1 * Real.cosh z.im + w.2 * Real.sinh z.im))) := by
  unfold turnE
  rw [Complex.norm_exp]
  congr 1
  have hz : z = z.re + z.im * Complex.I := (Complex.re_add_im z).symm
  have hc : Complex.cos z = (Real.cos z.re * Real.cosh z.im : ℝ)
      - (Real.sin z.re * Real.sinh z.im : ℝ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [Complex.cos_add_mul_I]; push_cast; ring
  have hs : Complex.sin z = (Real.sin z.re * Real.cosh z.im : ℝ)
      + (Real.cos z.re * Real.sinh z.im : ℝ) * Complex.I := by
    conv_lhs => rw [hz]
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [hc, hs]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.neg_im, Complex.sub_im,
    Complex.add_im]
  ring

/-- the rate at which the levels fade at the angle `z` -/
def rate (r : ℝ) (z : ℂ) : ℝ := r * Real.cos z.re * Real.exp (-|z.im|)

lemma cosh_sinh_low {ω q y : ℝ} (hq : |q| ≤ ω) :
    ω * Real.exp (-|y|) ≤ ω * Real.cosh y + q * Real.sinh y := by
  have hω : 0 ≤ ω := (abs_nonneg _).trans hq
  have h1 : Real.cosh y = Real.cosh |y| := (Real.cosh_abs y).symm
  have h2 : |q * Real.sinh y| ≤ ω * Real.sinh |y| := by
    rw [abs_mul, Real.abs_sinh]
    exact mul_le_mul_of_nonneg_right hq (Real.sinh_nonneg_iff.mpr (abs_nonneg y))
  have h3 := (abs_le.mp h2).1
  have h4 : Real.exp (-|y|) = Real.cosh |y| - Real.sinh |y| := by
    rw [Real.cosh_sub_sinh]
  rw [h1, h4]; nlinarith

lemma norm_turnE_le {r : ℝ} (hr : 0 ≤ r) {w : ℝ × ℝ} (hw : |w.2| ≤ w.1) {z : ℂ}
    (hz : 0 ≤ Real.cos z.re) : ‖turnE r w z‖ ≤ Real.exp (-(rate r z * w.1)) := by
  rw [norm_turnE, Real.exp_le_exp]
  have h := cosh_sinh_low (y := z.im) hw
  unfold rate
  have h1 : 0 ≤ r * Real.cos z.re := mul_nonneg hr hz
  nlinarith [mul_le_mul_of_nonneg_left h h1]

/-- the strip of angles that this side of the mirror allows -/
def halfTurn : Set ℂ := {z : ℂ | |z.re| < Real.pi / 2}

lemma cos_pos_of_halfTurn {z : ℂ} (hz : z ∈ halfTurn) : 0 < Real.cos z.re :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp hz)

lemma isOpen_halfTurn : IsOpen halfTurn :=
  isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const

lemma continuous_rate (r : ℝ) : Continuous (rate r) := by
  unfold rate
  exact (continuous_const.mul (Real.continuous_cos.comp Complex.continuous_re)).mul
    (Real.continuous_exp.comp (continuous_abs.comp Complex.continuous_im).neg)

lemma measurable_turnE (r : ℝ) (z : ℂ) : Measurable fun w ↦ turnE r w z := by
  unfold turnE
  fun_prop

/-- **THE ANGLE MAY LEAVE THE REAL LINE.** If no level carries more momentum than energy, the sum of
the levels is analytic in the angle, on the whole strip of half a turn. -/
theorem differentiableOn_turnS {ρ : Measure (ℝ × ℝ)} (hcone : ∀ᵐ w ∂ρ, |w.2| ≤ w.1)
    (hfin : ∀ ε : ℝ, 0 < ε → Integrable (fun w : ℝ × ℝ ↦ Real.exp (-(ε * w.1))) ρ) {r : ℝ}
    (hr : 0 < r) : DifferentiableOn ℂ (turnS ρ r) halfTurn := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hκ : 0 < rate r z₀ :=
    mul_pos (mul_pos hr (cos_pos_of_halfTurn hz₀)) (Real.exp_pos _)
  set κ := rate r z₀ with hκdef
  set B := ‖Complex.sin z₀‖ + ‖Complex.cos z₀‖ + 1 with hB
  let s : Set ℂ := {z | κ / 2 < rate r z} ∩ {z | ‖Complex.sin z‖ + ‖Complex.cos z‖ < B} ∩ halfTurn
  have hs : s ∈ 𝓝 z₀ := by
    refine IsOpen.mem_nhds (((isOpen_lt continuous_const (continuous_rate r)).inter
      (isOpen_lt (Complex.continuous_sin.norm.add Complex.continuous_cos.norm)
        continuous_const)).inter isOpen_halfTurn) ⟨⟨?_, ?_⟩, hz₀⟩
    · change κ / 2 < rate r z₀; linarith
    · change _ < B; rw [hB]; linarith
  let F' : ℂ → ℝ × ℝ → ℂ := fun z w ↦ turnE r w z *
    ((r * w.1 : ℝ) * Complex.sin z + (r * w.2 : ℝ) * Complex.I * Complex.cos z)
  have hd : ∀ (w : ℝ × ℝ) (z : ℂ), HasDerivAt (fun z ↦ turnE r w z) (F' z w) z := by
    intro w z
    unfold turnE
    have h1 : HasDerivAt (fun z ↦ -(r * w.1 : ℝ) * Complex.cos z
        + (r * w.2 : ℝ) * Complex.I * Complex.sin z)
        (-(r * w.1 : ℝ) * (-Complex.sin z) + (r * w.2 : ℝ) * Complex.I * Complex.cos z) z :=
      ((Complex.hasDerivAt_cos z).const_mul _).add ((Complex.hasDerivAt_sin z).const_mul _)
    have h2 := h1.cexp
    convert h2 using 1
    simp only [F', turnE]; ring
  have hint : Integrable (fun w ↦ turnE r w z₀) ρ := by
    refine (hfin κ hκ).mono' (measurable_turnE r z₀).aestronglyMeasurable ?_
    filter_upwards [hcone] with w hw
    exact norm_turnE_le hr.le hw (cos_pos_of_halfTurn hz₀).le
  have hmeas' : ∀ z, Measurable fun w ↦ F' z w := by
    intro z
    simp only [F']
    refine (measurable_turnE r z).mul ?_
    fun_prop
  have hbound : ∀ᵐ w ∂ρ, ∀ z ∈ s, ‖F' z w‖
      ≤ (r * B * (4 / κ)) * Real.exp (-(κ / 4 * w.1)) := by
    filter_upwards [hcone] with w hw z hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    change κ / 2 < rate r z at h1
    change _ < B at h2
    have hω : 0 ≤ w.1 := (abs_nonneg _).trans hw
    have e1 : ‖turnE r w z‖ ≤ Real.exp (-(κ / 2 * w.1)) := by
      refine (norm_turnE_le hr.le hw (cos_pos_of_halfTurn h3).le).trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have e2 : ‖((r * w.1 : ℝ) : ℂ) * Complex.sin z
        + ((r * w.2 : ℝ) : ℂ) * Complex.I * Complex.cos z‖ ≤ r * w.1 * B := by
      have a1 : ‖((r * w.1 : ℝ) : ℂ) * Complex.sin z‖ = r * w.1 * ‖Complex.sin z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have a2 : ‖((r * w.2 : ℝ) : ℂ) * Complex.I * Complex.cos z‖ ≤ r * w.1 * ‖Complex.cos z‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_mul, abs_of_pos hr]
        have := norm_nonneg (Complex.cos z)
        gcongr
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ r * w.1 * ‖Complex.sin z‖ + r * w.1 * ‖Complex.cos z‖ := by rw [a1]; gcongr
        _ = r * w.1 * (‖Complex.sin z‖ + ‖Complex.cos z‖) := by ring
        _ ≤ _ := by gcongr
    have hB0 : 0 ≤ B := by positivity
    have e3 : w.1 * Real.exp (-(κ / 2 * w.1)) ≤ 4 / κ * Real.exp (-(κ / 4 * w.1)) := by
      have a3 : κ / 4 * w.1 ≤ Real.exp (κ / 4 * w.1) := by
        have := Real.add_one_le_exp (κ / 4 * w.1); linarith
      have a4 : Real.exp (-(κ / 2 * w.1))
          = Real.exp (-(κ / 4 * w.1)) * Real.exp (-(κ / 4 * w.1)) := by
        rw [← Real.exp_add]; congr 1; ring
      have a5 : κ / 4 * w.1 * Real.exp (-(κ / 4 * w.1)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact a3
      have a6 := (Real.exp_pos (-(κ / 4 * w.1))).le
      rw [a4]
      calc w.1 * (Real.exp (-(κ / 4 * w.1)) * Real.exp (-(κ / 4 * w.1)))
          = 4 / κ * (κ / 4 * w.1 * Real.exp (-(κ / 4 * w.1))) * Real.exp (-(κ / 4 * w.1)) := by
            field_simp
        _ ≤ 4 / κ * 1 * Real.exp (-(κ / 4 * w.1)) := by gcongr
        _ = _ := by ring
    calc ‖F' z w‖ = ‖turnE r w z‖ * ‖((r * w.1 : ℝ) : ℂ) * Complex.sin z
          + ((r * w.2 : ℝ) : ℂ) * Complex.I * Complex.cos z‖ := norm_mul _ _
      _ ≤ Real.exp (-(κ / 2 * w.1)) * (r * w.1 * B) :=
          mul_le_mul e1 e2 (norm_nonneg _) (Real.exp_pos _).le
      _ = r * B * (w.1 * Real.exp (-(κ / 2 * w.1))) := by ring
      _ ≤ r * B * (4 / κ * Real.exp (-(κ / 4 * w.1))) := by gcongr
      _ = _ := by ring
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ρ) (F := fun z w ↦ turnE r w z)
    (F' := F') hs (Filter.Eventually.of_forall fun z ↦ (measurable_turnE r z).aestronglyMeasurable)
    hint (hmeas' z₀).aestronglyMeasurable hbound ((hfin (κ / 4) (by positivity)).const_mul _)
    (Filter.Eventually.of_forall fun w z _ ↦ hd w z)
  exact this.2.differentiableAt

/-- At a real angle it is the function itself. -/
lemma turnS_real {S : ℝ → ℝ → ℝ} {ρ : Measure (ℝ × ℝ)} (h : Levels S ρ) {r θ : ℝ} (hr : 0 < r)
    (hθ : |θ| < Real.pi / 2) : turnS ρ r θ = (S (r * Real.cos θ) (r * Real.sin θ) : ℂ) := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  rw [h.reads _ (mul_pos hr hc)]
  unfold turnS turnE
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only
  congr 1
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- At a purely imaginary angle it is a number that is not negative. -/
lemma turnS_imag (ρ : Measure (ℝ × ℝ)) (r y : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧ turnS ρ r (y * Complex.I) = a := by
  refine ⟨∫ w, Real.exp (-(r * (w.1 * Real.cosh y + w.2 * Real.sinh y))) ∂ρ,
    integral_nonneg fun w ↦ (Real.exp_pos _).le, ?_⟩
  unfold turnS
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [turnE]
  rw [Complex.cos_mul_I, Complex.sin_mul_I, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((r : ℂ) * w.2 * Complex.sinh y) * Complex.I_mul_I

/-- How large it can be. -/
lemma norm_turnS_le {S : ℝ → ℝ → ℝ} {ρ : Measure (ℝ × ℝ)} (h : Levels S ρ)
    (hcone : ∀ᵐ w ∂ρ, |w.2| ≤ w.1) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ halfTurn) :
    ‖turnS ρ r z‖ ≤ S (rate r z) 0 := by
  have hκ : 0 < rate r z := mul_pos (mul_pos hr (cos_pos_of_halfTurn hz)) (Real.exp_pos _)
  have e : S (rate r z) 0 = ∫ w, Real.exp (-(rate r z * w.1)) ∂ρ := by
    have h1 := h.reads (rate r z) hκ 0
    have h2 : (S (rate r z) 0 : ℂ) = ((∫ w, Real.exp (-(rate r z * w.1)) ∂ρ : ℝ) : ℂ) := by
      rw [h1, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    exact_mod_cast h2
  rw [e]
  refine norm_integral_le_of_norm_le (h.fin _ hκ) ?_
  filter_upwards [hcone] with w hw
  exact norm_turnE_le hr.le hw (cos_pos_of_halfTurn hz).le

end Spin

/-! ## Two mirrors make the world round -/

section Round

lemma levels_anti {S : ℝ → ℝ → ℝ} {ρ : Measure (ℝ × ℝ)} (h : Levels S ρ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : S b 0 ≤ S a 0 := by
  have e : ∀ t : ℝ, 0 < t → S t 0 = ∫ w, Real.exp (-(t * w.1)) ∂ρ := by
    intro t ht
    have h2 : (S t 0 : ℂ) = ((∫ w, Real.exp (-(t * w.1)) ∂ρ : ℝ) : ℂ) := by
      rw [h.reads t ht 0, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    exact_mod_cast h2
  rw [e a ha, e b (ha.trans_le hab)]
  refine integral_mono_ae (h.fin b (ha.trans_le hab)) (h.fin a ha) ?_
  filter_upwards [h.up] with w hw
  exact Real.exp_le_exp.mpr (by nlinarith)

lemma convex_strip (a b : ℝ) : IsPreconnected {z : ℂ | a < z.re ∧ z.re < b} := by
  have h : {z : ℂ | a < z.re ∧ z.re < b} = Complex.re ⁻¹' (Set.Ioo a b) := by
    ext z; simp [Set.mem_Ioo]
  rw [h]
  exact ((convex_Ioo a b).is_linear_preimage Complex.reLm.isLinear).isPreconnected

lemma isOpen_strip (a b : ℝ) : IsOpen {z : ℂ | a < z.re ∧ z.re < b} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- Two functions that are analytic on a strip and agree on its real points agree on the strip. -/
lemma eq_on_strip {f g : ℂ → ℂ} {a b : ℝ} (_hab : a < b)
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re ∧ z.re < b})
    (hg : DifferentiableOn ℂ g {z : ℂ | a < z.re ∧ z.re < b})
    (h : ∀ θ : ℝ, a < θ → θ < b → f θ = g θ) {z : ℂ} (hz1 : a < z.re) (hz2 : z.re < b) :
    f z = g z := by
  have ho := isOpen_strip a b
  set c := (a + b) / 2 with hc
  have hc1 : a < c := by rw [hc]; linarith
  have hc2 : c < b := by rw [hc]; linarith
  have hfr : ∃ᶠ w in 𝓝[≠] (c : ℂ), f w = g w := by
    have h1 : Tendsto (fun n : ℕ ↦ ((c + (b - c) / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop
        (𝓝[≠] (c : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · have h2 : Tendsto (fun n : ℕ ↦ c + (b - c) / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 c) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((b - c) / 2)
          simpa using this.const_add c
        exact (Complex.continuous_ofReal.tendsto c).comp h2
      · intro h3
        have h4 : c + (b - c) / 2 * (1 / ((n : ℝ) + 1)) = c :=
          Complex.ofReal_injective (Set.mem_singleton_iff.mp h3)
        have h5 : 0 < (b - c) / 2 * (1 / ((n : ℝ) + 1)) :=
          mul_pos (by linarith) (by positivity)
        linarith
    refine h1.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ ?_))
    have h5 : 0 < (b - c) / 2 * (1 / ((n : ℝ) + 1)) := mul_pos (by linarith) (by positivity)
    have h6 : (1 / ((n : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    refine h _ (by linarith) ?_
    have : (b - c) / 2 * (1 / ((n : ℝ) + 1)) ≤ (b - c) / 2 * 1 := by gcongr
    linarith
  exact (hf.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd ho)
    (convex_strip a b) (show (c : ℂ) ∈ {z : ℂ | a < z.re ∧ z.re < b} by
      simp [hc1, hc2]) hfr ⟨hz1, hz2⟩

/-- Two waves of opposite signs that are never larger than one fixed number are none. -/
lemma no_wave {a b c : ℂ} (h : ∀ y : ℝ, ‖a * Real.exp (4 * y) + b * Real.exp (-(4 * y))‖ ≤ ‖c‖) :
    a = 0 := by
  have h1 : ∀ y : ℝ, ‖a‖ ≤ (‖c‖ + ‖b‖ * Real.exp (-(4 * y))) * Real.exp (-(4 * y)) := by
    intro y
    have h2 := h y
    have h3 : ‖a‖ * Real.exp (4 * y) ≤ ‖c‖ + ‖b‖ * Real.exp (-(4 * y)) := by
      have e1 : ‖a * Real.exp (4 * y)‖ = ‖a‖ * Real.exp (4 * y) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have e2 : ‖b * Real.exp (-(4 * y))‖ = ‖b‖ * Real.exp (-(4 * y)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h4 := norm_sub_le (a * Real.exp (4 * y) + b * Real.exp (-(4 * y)))
        (b * Real.exp (-(4 * y)))
      rw [add_sub_cancel_right, e1, e2] at h4
      linarith
    have h5 : Real.exp (4 * y) * Real.exp (-(4 * y)) = 1 := by rw [← Real.exp_add]; simp
    calc ‖a‖ = ‖a‖ * Real.exp (4 * y) * Real.exp (-(4 * y)) := by rw [mul_assoc, h5, mul_one]
      _ ≤ _ := by gcongr
  have h2 : Tendsto (fun y : ℝ ↦ Real.exp (-(4 * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
  have h3 : Tendsto (fun y : ℝ ↦ (‖c‖ + ‖b‖ * Real.exp (-(4 * y))) * Real.exp (-(4 * y))) atTop
      (𝓝 ((‖c‖ + ‖b‖ * 0) * 0)) := ((h2.const_mul _).const_add _).mul h2
  rw [mul_zero] at h3
  exact norm_le_zero_iff.mp (ge_of_tendsto' h3 h1)

set_option maxHeartbeats 1000000 in
-- one argument on one strip, kept in one piece: more steps than the default allows
/-- **TWO MIRRORS MAKE THE WORLD ROUND.** Let `S` be a function of the time and the length that is a
sum over levels in the mirror of the time and in the mirror that lies an eighth of the circle from
it, let no level carry more momentum than energy, let a quarter turn change nothing, and let `S`
rise towards the origin more slowly than the eighth power of the distance. Then `S` depends on the
distance alone. -/
theorem round_of_levels {S : ℝ → ℝ → ℝ} {ρ₁ ρ₂ : Measure (ℝ × ℝ)} (h1 : Levels S ρ₁)
    (h2 : Levels (eighth S) ρ₂) (c1 : ∀ᵐ w ∂ρ₁, |w.2| ≤ w.1) (c2 : ∀ᵐ w ∂ρ₂, |w.2| ≤ w.1)
    (turn : ∀ t x, S (-x) t = S t x) {C p : ℝ} (hp : p < 8)
    (rise : ∀ t : ℝ, 0 < t → t ≤ 1 → S t 0 ≤ C * t ^ (-p)) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    S (r * Real.cos θ) (r * Real.sin θ) = S r 0 := by
  have hπ := Real.pi_pos
  set Φ := turnS ρ₁ r with hΦ
  set Ψ := turnS ρ₂ r with hΨ
  have dΦ : DifferentiableOn ℂ Φ halfTurn := differentiableOn_turnS c1 h1.fin hr
  have dΨ : DifferentiableOn ℂ Ψ halfTurn := differentiableOn_turnS c2 h2.fin hr
  -- a quarter turn
  have quarter : ∀ z : ℂ, -(Real.pi / 2) < z.re → z.re < 0 → Φ (z + (Real.pi / 2 : ℝ)) = Φ z := by
    intro z hz1 hz2
    refine eq_on_strip (f := fun z ↦ Φ (z + (Real.pi / 2 : ℝ))) (g := Φ)
      (a := -(Real.pi / 2)) (b := 0) (by linarith) ?_ (dΦ.mono ?_) ?_ hz1 hz2
    · refine dΦ.comp (differentiableOn_id.add_const _) fun w hw ↦ ?_
      change |(w + ((Real.pi / 2 : ℝ) : ℂ)).re| < Real.pi / 2
      rw [Complex.add_re, Complex.ofReal_re, abs_lt]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · intro w hw
      change |w.re| < Real.pi / 2
      rw [abs_lt]; exact ⟨hw.1, by linarith [hw.2]⟩
    · intro θ h3 h4
      have e : ((θ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ)) = ((θ + Real.pi / 2 : ℝ) : ℂ) := by
        push_cast; ring
      simp only [hΦ]
      rw [e, turnS_real h1 hr (abs_lt.mpr ⟨by linarith, by linarith⟩),
        turnS_real h1 hr (abs_lt.mpr ⟨by linarith, by linarith⟩), Real.cos_add_pi_div_two,
        Real.sin_add_pi_div_two, mul_neg, turn]
  -- an eighth
  have eighthTurn : ∀ y : ℝ, Φ (((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I) = Ψ (y * Complex.I) := by
    intro y
    have key := eq_on_strip (f := Φ) (g := fun z ↦ Ψ (z - (Real.pi / 4 : ℝ)))
      (a := -(Real.pi / 4)) (b := Real.pi / 2) (by linarith) (dΦ.mono ?_) ?_ ?_
      (z := ((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I) (by simp; linarith) (by simp; linarith)
    · rw [key]; simp
    · intro w hw
      change |w.re| < Real.pi / 2
      rw [abs_lt]; exact ⟨by linarith [hw.1], hw.2⟩
    · refine dΨ.comp (differentiableOn_id.sub_const _) fun w hw ↦ ?_
      change |(w - ((Real.pi / 4 : ℝ) : ℂ)).re| < Real.pi / 2
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · intro θ h3 h4
      have e : ((θ : ℂ) - ((Real.pi / 4 : ℝ) : ℂ)) = ((θ - Real.pi / 4 : ℝ) : ℂ) := by
        push_cast; ring
      simp only [hΦ, hΨ]
      rw [e, turnS_real h1 hr (abs_lt.mpr ⟨by linarith, h4⟩),
        turnS_real h2 hr (abs_lt.mpr ⟨by linarith, by linarith⟩)]
      have s2 : Real.sqrt 2 ≠ 0 := by positivity
      have a1 : (r * Real.cos (θ - Real.pi / 4) - r * Real.sin (θ - Real.pi / 4)) / Real.sqrt 2
          = r * Real.cos θ := by
        rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, div_eq_iff s2]
        ring
      have a2 : (r * Real.cos (θ - Real.pi / 4) + r * Real.sin (θ - Real.pi / 4)) / Real.sqrt 2
          = r * Real.sin θ := by
        rw [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, div_eq_iff s2]
        ring
      unfold eighth
      rw [a1, a2]
  -- the waves on the strip
  let W : ℤ → ℂ → ℂ := fun l z ↦ Φ z * Complex.exp (-(4 * l * z * Complex.I))
  let J : ℤ → ℝ → ℂ := fun l y ↦ ∫ x in (-(Real.pi / 4))..(Real.pi / 4), W l (x + y * Complex.I)
  have dW : ∀ l, DifferentiableOn ℂ (W l) halfTurn := fun l ↦
    dΦ.mul (by fun_prop)
  have hsides : ∀ (l : ℤ) (y : ℝ), W l (((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I)
      = W l (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) := by
    intro l y
    have h3 := quarter (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) (by simp; linarith)
      (by simp; linarith)
    have e1 : (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) + ((Real.pi / 2 : ℝ) : ℂ)
        = ((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I := by push_cast; ring
    rw [e1] at h3
    simp only [W]
    rw [h3]
    congr 1
    have e2 : -(4 * (l : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I) * Complex.I)
        = -(4 * (l : ℂ) * (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) * Complex.I)
          + ((-l : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hJ : ∀ (l : ℤ) (y : ℝ), J l y = J l 0 := by
    intro l y
    have h3 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (W l)
      (((-(Real.pi / 4) : ℝ) : ℂ)) (((Real.pi / 4 : ℝ) : ℂ) + y * Complex.I) ((dW l).mono ?_)
    · simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_self, add_zero,
        zero_add] at h3
      have h4 : (∫ t : ℝ in (0 : ℝ)..y, W l (((Real.pi / 4 : ℝ) : ℂ) + t * Complex.I))
          = ∫ t : ℝ in (0 : ℝ)..y, W l (((-(Real.pi / 4) : ℝ) : ℂ) + t * Complex.I) :=
        intervalIntegral.integral_congr fun t _ ↦ hsides l t
      rw [h4] at h3
      simp only [J]
      linear_combination -h3
    · intro w hw
      have h5 := hw.1
      simp only [Set.mem_preimage, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero] at h5
      rw [Set.uIcc_of_le (by linarith)] at h5
      change |w.re| < Real.pi / 2
      rw [abs_lt]; exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  -- how high the waves can be
  set κ₀ := r * Real.cos (Real.pi / 4) with hκ₀
  have hκ : 0 < κ₀ := mul_pos hr (by rw [Real.cos_pi_div_four]; positivity)
  have hC : 0 ≤ C := by
    have h3 := (norm_nonneg _).trans (norm_turnS_le h1 c1 one_pos (z := 0)
      (by change |(0 : ℂ).re| < _; rw [Complex.zero_re, abs_zero]; linarith))
    have h4 : rate 1 0 = 1 := by simp [rate]
    rw [h4] at h3
    have h5 := rise 1 one_pos le_rfl
    rw [Real.one_rpow, mul_one] at h5
    exact h3.trans h5
  have hhigh : ∀ x y : ℝ, |x| ≤ Real.pi / 4 → κ₀ * Real.exp (-|y|) ≤ 1 →
      ‖Φ (x + y * Complex.I)‖ ≤ C * κ₀ ^ (-p) * Real.exp (p * |y|) := by
    intro x y hx hy
    have hre : ((x : ℂ) + y * Complex.I).re = x := by simp
    have him : ((x : ℂ) + y * Complex.I).im = y := by simp
    have hz : (x : ℂ) + y * Complex.I ∈ halfTurn := by
      change |((x : ℂ) + y * Complex.I).re| < Real.pi / 2
      rw [hre]; linarith
    have hpos : 0 < κ₀ * Real.exp (-|y|) := mul_pos hκ (Real.exp_pos _)
    have hle : κ₀ * Real.exp (-|y|) ≤ rate r (x + y * Complex.I) := by
      unfold rate
      rw [hre, him, hκ₀]
      have : Real.cos (Real.pi / 4) ≤ Real.cos x := by
        rw [← Real.cos_abs x]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith) hx
      gcongr
    calc _ ≤ S (rate r (x + y * Complex.I)) 0 := norm_turnS_le h1 c1 hr hz
      _ ≤ S (κ₀ * Real.exp (-|y|)) 0 := levels_anti h1 hpos hle
      _ ≤ C * (κ₀ * Real.exp (-|y|)) ^ (-p) := rise _ hpos hy
      _ = _ := by
        rw [Real.mul_rpow hκ.le (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc]
        congr 2; ring
  have hsmall : ∀ (l : ℤ) (y : ℝ), κ₀ * Real.exp (-|y|) ≤ 1 →
      ‖J l 0‖ ≤ C * κ₀ ^ (-p) * Real.exp (p * |y| + 4 * l * y) * (Real.pi / 2) := by
    intro l y hy
    rw [← hJ l y]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(Real.pi / 4))
      (b := Real.pi / 4) (f := fun x : ℝ ↦ W l (x + y * Complex.I))
      (C := C * κ₀ ^ (-p) * Real.exp (p * |y| + 4 * l * y)) fun x hx ↦ ?_
    · have e : |Real.pi / 4 - -(Real.pi / 4)| = Real.pi / 2 := by
        rw [abs_of_pos (by linarith)]; ring
      rw [e] at h3; exact h3
    · rw [Set.uIoc_of_le (by linarith)] at hx
      have h4 := hhigh x y (abs_le.mpr ⟨hx.1.le, hx.2⟩) hy
      simp only [W]
      rw [norm_mul, Complex.norm_exp]
      have e : (-(4 * (l : ℂ) * ((x : ℂ) + y * Complex.I) * Complex.I)).re = 4 * l * y := by
        simp only [Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
          Complex.intCast_im]
        norm_num
      rw [e, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  have hnone : ∀ l : ℤ, l ∉ ({-1, 0, 1} : Finset ℤ) → J l 0 = 0 := by
    intro l hl
    have hl2 : l ≤ -2 ∨ 2 ≤ l := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      omega
    have h3 : ∀ Y : ℝ, 0 ≤ Y → Real.log κ₀ ≤ Y →
        ‖J l 0‖ ≤ C * κ₀ ^ (-p) * (Real.pi / 2) * Real.exp ((p - 8) * Y) := by
      intro Y hY0 hY
      have h4 : κ₀ * Real.exp (-Y) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact (Real.log_le_iff_le_exp hκ).mp hY
      have hK : 0 ≤ C * κ₀ ^ (-p) := mul_nonneg hC (Real.rpow_nonneg hκ.le _)
      rcases hl2 with hl2 | hl2
      · have h5 := hsmall l Y (by rw [abs_of_nonneg hY0]; exact h4)
        rw [abs_of_nonneg hY0] at h5
        have h6 : (l : ℝ) ≤ -2 := by exact_mod_cast hl2
        have h7 : p * Y + 4 * l * Y ≤ (p - 8) * Y := by nlinarith
        have h8 := Real.exp_le_exp.mpr h7
        calc _ ≤ _ := h5
          _ ≤ C * κ₀ ^ (-p) * Real.exp ((p - 8) * Y) * (Real.pi / 2) := by gcongr
          _ = _ := by ring
      · have h5 := hsmall l (-Y) (by rw [abs_neg, abs_of_nonneg hY0]; exact h4)
        rw [abs_neg, abs_of_nonneg hY0] at h5
        have h6 : (2 : ℝ) ≤ l := by exact_mod_cast hl2
        have h7 : p * Y + 4 * l * (-Y) ≤ (p - 8) * Y := by nlinarith
        have h8 := Real.exp_le_exp.mpr h7
        calc _ ≤ _ := h5
          _ ≤ C * κ₀ ^ (-p) * Real.exp ((p - 8) * Y) * (Real.pi / 2) := by gcongr
          _ = _ := by ring
    have h4 : Tendsto (fun Y : ℝ ↦ C * κ₀ ^ (-p) * (Real.pi / 2) * Real.exp ((p - 8) * Y)) atTop
        (𝓝 (C * κ₀ ^ (-p) * (Real.pi / 2) * 0)) :=
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))).const_mul _
    rw [mul_zero] at h4
    refine norm_le_zero_iff.mp (ge_of_tendsto h4 ?_)
    filter_upwards [Filter.eventually_ge_atTop (max 0 (Real.log κ₀))] with Y hY
    exact h3 Y ((le_max_left _ _).trans hY) ((le_max_right _ _).trans hY)
  -- so three waves are all there is
  have hT : Fact (0 < Real.pi / 2) := ⟨by linarith⟩
  let A : ℤ → ℂ := fun l ↦ ((1 / (Real.pi / 2) : ℝ) : ℂ) * J l 0
  have series : ∀ x y : ℝ, -(Real.pi / 4) ≤ x → x < Real.pi / 4 → Φ (x + y * Complex.I)
      = A (-1) * Real.exp (4 * y) * Complex.exp (-(4 * x * Complex.I)) + A 0
        + A 1 * Real.exp (-(4 * y)) * Complex.exp (4 * x * Complex.I) := by
    intro x y hx1 hx2
    let f : ℝ → ℂ := fun x ↦ Φ (x + y * Complex.I)
    have hend : -(Real.pi / 4) + Real.pi / 2 = Real.pi / 4 := by ring
    have hf : f (-(Real.pi / 4)) = f (-(Real.pi / 4) + Real.pi / 2) := by
      have h3 := quarter (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) (by simp; linarith)
        (by simp; linarith)
      simp only [f]
      rw [← h3]; congr 1; push_cast; ring
    have hc : ContinuousOn f (Set.Icc (-(Real.pi / 4)) (-(Real.pi / 4) + Real.pi / 2)) := by
      refine dΦ.continuousOn.comp (by fun_prop) fun x hx ↦ ?_
      rw [hend] at hx
      change |((x : ℂ) + y * Complex.I).re| < _
      have : ((x : ℂ) + y * Complex.I).re = x := by simp
      rw [this, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    let g : C(AddCircle (Real.pi / 2), ℂ) :=
      ⟨AddCircle.liftIco (Real.pi / 2) (-(Real.pi / 4)) f, AddCircle.liftIco_continuous hf hc⟩
    have hcoef : ∀ l : ℤ, fourierCoeff g l = A l * Real.exp (-(4 * l * y)) := by
      intro l
      change fourierCoeff (AddCircle.liftIco (Real.pi / 2) (-(Real.pi / 4)) f) l = _
      rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral, add_sub_cancel_left, hend]
      simp only [A]
      rw [← hJ l y, Complex.real_smul, mul_assoc]
      congr 1
      simp only [J]
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [f, W, smul_eq_mul]
      rw [fourier_coe_apply, Complex.ofReal_exp]
      have hexp : ∀ a b c d : ℂ, a = c + d →
          Complex.exp a * b = b * Complex.exp c * Complex.exp d := by
        intro a b c d h; rw [h, Complex.exp_add]; ring
      refine hexp _ _ _ _ ?_
      have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]; ring
    have hzero : ∀ l : ℤ, l ∉ ({-1, 0, 1} : Finset ℤ) → fourierCoeff g l = 0 := by
      intro l hl
      rw [hcoef]; simp only [A]; rw [hnone l hl]; ring
    have hsum := has_pointwise_sum_fourier_series_of_summable
      (summable_of_ne_finset_zero (s := {-1, 0, 1}) hzero) (x : AddCircle (Real.pi / 2))
    have hsum2 : HasSum (fun l ↦ fourierCoeff g l • fourier l (x : AddCircle (Real.pi / 2)))
        (∑ l ∈ ({-1, 0, 1} : Finset ℤ), fourierCoeff g l
          • fourier l (x : AddCircle (Real.pi / 2))) :=
      hasSum_sum_of_ne_finset_zero fun l hl ↦ by rw [hzero l hl, zero_smul]
    have h4 := hsum.unique hsum2
    have h5 : g (x : AddCircle (Real.pi / 2)) = f x := by
      change AddCircle.liftIco (Real.pi / 2) (-(Real.pi / 4)) f (x : AddCircle (Real.pi / 2)) = f x
      exact AddCircle.liftIco_coe_apply ⟨hx1, by rw [hend]; exact hx2⟩
    rw [h5] at h4
    rw [show Φ (x + y * Complex.I) = f x from rfl, h4,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hcoef, fourier_coe_apply, smul_eq_mul]
    have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have q1 : 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * x / ((Real.pi / 2 : ℝ) : ℂ)
        = -(4 * x * Complex.I) := by push_cast; field_simp; ring
    have q0 : 2 * (Real.pi : ℂ) * Complex.I * ((0 : ℤ) : ℂ) * x / ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
      push_cast; ring
    have q2 : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * x / ((Real.pi / 2 : ℝ) : ℂ)
        = 4 * x * Complex.I := by push_cast; field_simp; ring
    rw [q1, q0, q2]
    have t1 : -(4 * ((-1 : ℤ) : ℝ) * y) = 4 * y := by push_cast; ring
    have t0 : -(4 * ((0 : ℤ) : ℝ) * y) = 0 := by push_cast; ring
    have t2 : -(4 * ((1 : ℤ) : ℝ) * y) = -(4 * y) := by push_cast; ring
    rw [t1, t0, t2, Complex.exp_zero, Real.exp_zero]
    push_cast; ring
  -- and the two mirrors leave only the one that does not turn
  have wave : ∀ y : ℝ, ‖A (-1) * Real.exp (4 * y) + A 1 * Real.exp (-(4 * y))‖ ≤ ‖A 0‖ := by
    intro y
    obtain ⟨a, ha, ea⟩ := turnS_imag ρ₁ r y
    obtain ⟨b, hb, eb⟩ := turnS_imag ρ₂ r y
    have s1 := series 0 y (by linarith) (by linarith)
    have s2 := series (-(Real.pi / 4)) y le_rfl (by linarith)
    have e1 : Φ (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) = b := by
      have h3 := quarter (((-(Real.pi / 4) : ℝ) : ℂ) + y * Complex.I) (by simp; linarith)
        (by simp; linarith)
      rw [← h3, ← eb, ← hΨ, ← eighthTurn y]
      congr 1; push_cast; ring
    rw [e1] at s2
    have e2 : Φ (((0 : ℝ) : ℂ) + y * Complex.I) = a := by
      rw [Complex.ofReal_zero, zero_add]; exact ea
    rw [e2] at s1
    have x1 : Complex.exp (-(4 * ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I)) = -1 := by
      have : -(4 * ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    have x2 : Complex.exp (4 * ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) = -1 := by
      have : 4 * ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [x1, x2] at s2
    have x3 : Complex.exp (-(4 * ((0 : ℝ) : ℂ) * Complex.I)) = 1 := by simp
    have x4 : Complex.exp (4 * ((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
    rw [x3, x4] at s1
    have f1 : A (-1) * Real.exp (4 * y) + A 1 * Real.exp (-(4 * y)) = (((a - b) / 2 : ℝ) : ℂ) := by
      push_cast at s1 s2 ⊢; linear_combination (-(1 : ℂ) / 2) * s1 + (1 / 2 : ℂ) * s2
    have f2 : A 0 = (((a + b) / 2 : ℝ) : ℂ) := by
      push_cast at s1 s2 ⊢; linear_combination (-(1 : ℂ) / 2) * s1 - (1 / 2 : ℂ) * s2
    rw [f1, f2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (a + b) / 2 by linarith), abs_le]
    constructor <;> linarith
  have z1 : A (-1) = 0 := no_wave wave
  have z2 : A 1 = 0 := by
    refine no_wave (b := A (-1)) (c := A 0) fun y ↦ ?_
    have h3 := wave (-y)
    have e1 : 4 * -y = -(4 * y) := by ring
    rw [e1, neg_neg, add_comm] at h3
    exact h3
  -- the function itself
  have flat : ∀ θ : ℝ, -(Real.pi / 4) ≤ θ → θ < Real.pi / 4 →
      (S (r * Real.cos θ) (r * Real.sin θ) : ℂ) = A 0 := by
    intro θ h3 h4
    rw [← turnS_real h1 hr (abs_lt.mpr ⟨by linarith, by linarith⟩)]
    have h5 := series θ 0 h3 h4
    rw [Complex.ofReal_zero, zero_mul, add_zero, z1, z2] at h5
    rw [← hΦ, h5]; ring
  have per : Function.Periodic (fun θ ↦ S (r * Real.cos θ) (r * Real.sin θ)) (Real.pi / 2) := by
    intro θ
    simp only
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg, turn]
  have hmem := toIcoMod_mem_Ico hT.out (-(Real.pi / 4)) θ
  have hmod : toIcoMod hT.out (-(Real.pi / 4)) θ
      = θ - toIcoDiv hT.out (-(Real.pi / 4)) θ • (Real.pi / 2) := rfl
  have h3 := per.sub_zsmul_eq (toIcoDiv hT.out (-(Real.pi / 4)) θ) (x := θ)
  rw [← hmod] at h3
  have h4 := flat _ hmem.1 (by have := hmem.2; linarith)
  have h5 := flat 0 (by linarith) (by linarith)
  rw [Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h5
  rw [← h3]
  exact_mod_cast h4.trans h5.symm

end Round

/-! ## Two mirrors, and nothing outruns the light -/

section Cone

/-- the half line on which the test fields live -/
def halfLine : Measure ℝ := volume.restrict (Set.Ioi 0)

instance : SFinite halfLine := by unfold halfLine; infer_instance

/-- `u ^ (-i F)` summed against a fading wave of the rate `s`, which need not be real -/
def powerSum (F : ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ, (u : ℂ) ^ (-(F : ℂ) * Complex.I) * Complex.exp (-(s * u)) ∂halfLine

lemma norm_unit_power (F : ℝ) {u : ℝ} (hu : 0 < u) : ‖(u : ℂ) ^ (-(F : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  have : (-(F : ℂ) * Complex.I).re = 0 := by simp
  rw [this, Real.rpow_zero]

lemma integrable_fade {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ ↦ Real.exp (-(c * u))) halfLine := by
  have := exp_neg_integrableOn_Ioi 0 hc
  simpa [halfLine, IntegrableOn, neg_mul] using this

lemma measurable_unit_power (F : ℝ) : Measurable fun u : ℝ ↦ (u : ℂ) ^ (-(F : ℂ) * Complex.I) :=
  Complex.measurable_ofReal.pow_const _

lemma norm_fade {s : ℂ} (u : ℝ) : ‖Complex.exp (-(s * u))‖ = Real.exp (-(s.re * u)) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- The sum, worked out: a power of the rate. -/
lemma powerSum_eq (F : ℝ) {s : ℂ} (hs : 0 < s.re) :
    powerSum F s = (1 / s) ^ (1 - (F : ℂ) * Complex.I) * Complex.Gamma (1 - F * Complex.I) := by
  refine eq_on_strip (f := powerSum F)
    (g := fun s ↦ (1 / s) ^ (1 - (F : ℂ) * Complex.I) * Complex.Gamma (1 - F * Complex.I))
    (a := 0) (b := s.re + 1) (by linarith) ?_ ?_ ?_ hs (by linarith)
  · -- the sum is analytic in the rate
    intro s₀ hs₀
    refine DifferentiableAt.differentiableWithinAt ?_
    have hκ : 0 < s₀.re := hs₀.1
    set κ := s₀.re with hκdef
    have hnb : {s : ℂ | κ / 2 < s.re} ∈ 𝓝 s₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by change κ / 2 < s₀.re; linarith)
    have hF : ∀ s : ℂ, AEStronglyMeasurable
        (fun u : ℝ ↦ (u : ℂ) ^ (-(F : ℂ) * Complex.I) * Complex.exp (-(s * u))) halfLine := by
      intro s
      exact ((measurable_unit_power F).mul (by fun_prop)).aestronglyMeasurable
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := halfLine)
      (F := fun (s : ℂ) (u : ℝ) ↦ (u : ℂ) ^ (-(F : ℂ) * Complex.I) * Complex.exp (-(s * u)))
      (F' := fun (s : ℂ) (u : ℝ) ↦ (u : ℂ) ^ (-(F : ℂ) * Complex.I)
        * (Complex.exp (-(s * u)) * (-(u : ℂ))))
      (bound := fun u ↦ 4 / κ * Real.exp (-(κ / 4 * u)))
      hnb (Filter.Eventually.of_forall hF) ?_ ?_ ?_
      ((integrable_fade (by positivity)).const_mul _) ?_
    · exact this.2.differentiableAt
    · refine (integrable_fade hκ).mono' (hF s₀) ?_
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
      rw [norm_mul, norm_unit_power F hu, one_mul, norm_fade]
    · exact ((measurable_unit_power F).mul (by fun_prop)).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu s hs1 ↦ ?_
      have hu0 : (0 : ℝ) < u := hu
      change κ / 2 < s.re at hs1
      rw [norm_mul, norm_unit_power F hu, one_mul, norm_mul, norm_fade, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hu0.le]
      have a1 : Real.exp (-(s.re * u)) ≤ Real.exp (-(κ / 2 * u)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have a3 : κ / 4 * u ≤ Real.exp (κ / 4 * u) := by
        have := Real.add_one_le_exp (κ / 4 * u); linarith
      have a4 : Real.exp (-(κ / 2 * u)) = Real.exp (-(κ / 4 * u)) * Real.exp (-(κ / 4 * u)) := by
        rw [← Real.exp_add]; congr 1; ring
      have a5 : κ / 4 * u * Real.exp (-(κ / 4 * u)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact a3
      have a6 := (Real.exp_pos (-(κ / 4 * u))).le
      calc Real.exp (-(s.re * u)) * u ≤ Real.exp (-(κ / 2 * u)) * u := by gcongr
        _ = 4 / κ * (κ / 4 * u * Real.exp (-(κ / 4 * u))) * Real.exp (-(κ / 4 * u)) := by
          rw [a4]; field_simp
        _ ≤ 4 / κ * 1 * Real.exp (-(κ / 4 * u)) := by gcongr
        _ = _ := by ring
    · refine Filter.Eventually.of_forall fun u s _ ↦ ?_
      have h1 : HasDerivAt (fun s : ℂ ↦ -(s * u)) (-((1 : ℂ) * u)) s :=
        ((hasDerivAt_id s).mul_const (u : ℂ)).neg
      rw [one_mul] at h1
      exact h1.cexp.const_mul _
  · -- so is the power
    intro s₀ hs₀
    refine DifferentiableAt.differentiableWithinAt ?_
    have h0 : s₀ ≠ 0 := by intro h; have := hs₀.1; rw [h] at this; simp at this
    refine DifferentiableAt.mul_const ?_ _
    refine DifferentiableAt.cpow_const ((differentiableAt_const _).div differentiableAt_id h0) ?_
    rw [Complex.mem_slitPlane_iff]
    left
    rw [one_div, Complex.inv_re]
    exact div_pos hs₀.1 (Complex.normSq_pos.mpr h0)
  · intro θ h1 _
    have h2 := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := 1 - (F : ℂ) * Complex.I) (r := θ)
      (by simp) h1
    have e : (1 - (F : ℂ) * Complex.I - 1) = -(F : ℂ) * Complex.I := by ring
    rw [e] at h2
    exact h2

/-- How large the sum is: the power of an imaginary order turns an angle into a size. -/
lemma norm_powerSum (F : ℝ) {s : ℂ} (hs : 0 < s.re) :
    ‖powerSum F s‖ = ‖s‖⁻¹ * Real.exp (-(F * s.arg)) * ‖Complex.Gamma (1 - F * Complex.I)‖ := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have harg : s.arg ≠ Real.pi := by
    intro h
    have h1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
    rw [h, abs_of_pos Real.pi_pos] at h1
    linarith [Real.pi_pos]
  rw [powerSum_eq F hs, norm_mul, Complex.norm_cpow_of_ne_zero (one_div_ne_zero h0), one_div,
    norm_inv, Complex.arg_inv, ite_eq_right harg]
  have e1 : (1 - (F : ℂ) * Complex.I).re = 1 := by simp
  have e2 : (1 - (F : ℂ) * Complex.I).im = -F := by simp
  rw [e1, e2, Real.rpow_one, div_eq_mul_inv, ← Real.exp_neg]
  congr 3; ring

/-- A test field on both sides of a sum over levels: the sums may be exchanged. -/
lemma pairing {ρ : Measure (ℝ × ℝ)} [SFinite ρ] {E z z' : ℝ × ℝ → ℂ} (hE : Integrable E ρ)
    (mz : Measurable z) (mz' : Measurable z') (hz : ∀ᵐ w ∂ρ, 0 ≤ (z w).re)
    (hz' : ∀ᵐ w ∂ρ, 0 ≤ (z' w).re) (F : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ p : ℝ × ℝ, ((p.1 : ℂ) ^ (-(F : ℂ) * Complex.I) * Complex.exp (-((ε : ℂ) * p.1)))
        * ((p.2 : ℂ) ^ (-((-F : ℝ) : ℂ) * Complex.I) * Complex.exp (-((ε : ℂ) * p.2)))
        * (∫ w, E w * Complex.exp (-(z w * p.1)) * Complex.exp (-(z' w * p.2)) ∂ρ)
        ∂(halfLine.prod halfLine)
      = ∫ w, E w * (powerSum F (ε + z w) * powerSum (-F) (ε + z' w)) ∂ρ := by
  let a : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-(F : ℂ) * Complex.I) * Complex.exp (-((ε : ℂ) * u))
  let b : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-((-F : ℝ) : ℂ) * Complex.I) * Complex.exp (-((ε : ℂ) * u))
  have ma : Measurable a := (measurable_unit_power F).mul (by fun_prop)
  have mb : Measurable b := (measurable_unit_power (-F)).mul (by fun_prop)
  have na : ∀ᵐ u ∂halfLine, ‖a u‖ = Real.exp (-(ε * u)) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
    simp only [a]
    rw [norm_mul, norm_unit_power F hu, one_mul, norm_fade, Complex.ofReal_re]
  have nb : ∀ᵐ u ∂halfLine, ‖b u‖ = Real.exp (-(ε * u)) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
    simp only [b]
    rw [norm_mul, norm_unit_power (-F) hu, one_mul, norm_fade, Complex.ofReal_re]
  have ia : Integrable a halfLine := (integrable_fade hε).mono' ma.aestronglyMeasurable
    (na.mono fun u hu ↦ hu.le)
  have ib : Integrable b halfLine := (integrable_fade hε).mono' mb.aestronglyMeasurable
    (nb.mono fun u hu ↦ hu.le)
  let k : ℝ × ℝ → ℝ × ℝ → ℂ := fun p w ↦
    (a p.1 * b p.2) * (E w * Complex.exp (-(z w * p.1)) * Complex.exp (-(z' w * p.2)))
  have hpos1 : ∀ᵐ p ∂(halfLine.prod halfLine), 0 < p.1 ∧ 0 < p.2 := by
    have h1 : ∀ᵐ u ∂halfLine, 0 < u := (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hu
    exact (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h1)
  have ik : Integrable (Function.uncurry k) ((halfLine.prod halfLine).prod ρ) := by
    have i1 : Integrable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (a q.1.1 * b q.1.2) * E q.2)
        ((halfLine.prod halfLine).prod ρ) := (ia.mul_prod ib).mul_prod hE
    refine i1.mono ?_ ?_
    · refine AEStronglyMeasurable.mul ?_
        (AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) ?_)
      · exact ((ma.comp (measurable_fst.comp measurable_fst)).mul
          (mb.comp (measurable_snd.comp measurable_fst))).aestronglyMeasurable
      · exact hE.aestronglyMeasurable.comp_snd
      · have : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ Complex.exp (-(z q.2 * q.1.1)) := by fun_prop
        exact this.aestronglyMeasurable
      · have : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ Complex.exp (-(z' q.2 * q.1.2)) := by fun_prop
        exact this.aestronglyMeasurable
    · have h1 : ∀ᵐ q ∂((halfLine.prod halfLine).prod ρ), 0 < q.1.1 ∧ 0 < q.1.2 :=
        Measure.quasiMeasurePreserving_fst.ae hpos1
      have h2 : ∀ᵐ q ∂((halfLine.prod halfLine).prod ρ), 0 ≤ (z q.2).re ∧ 0 ≤ (z' q.2).re :=
        Measure.quasiMeasurePreserving_snd.ae (hz.and hz')
      filter_upwards [h1, h2] with q hq1 hq2
      have n1 : ‖E q.2 * Complex.exp (-(z q.2 * q.1.1)) * Complex.exp (-(z' q.2 * q.1.2))‖
          = ‖E q.2‖ * Real.exp (-((z q.2).re * q.1.1)) * Real.exp (-((z' q.2).re * q.1.2)) := by
        rw [norm_mul, norm_mul, norm_fade, norm_fade]
      have n2 : ‖Function.uncurry k q‖ = ‖a q.1.1 * b q.1.2‖
          * (‖E q.2‖ * Real.exp (-((z q.2).re * q.1.1)) * Real.exp (-((z' q.2).re * q.1.2))) := by
        rw [← n1, ← norm_mul]; rfl
      rw [n2, norm_mul (a q.1.1 * b q.1.2) (E q.2)]
      have e1 : Real.exp (-((z q.2).re * q.1.1)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hq2.1 hq1.1.le]
      have e2 : Real.exp (-((z' q.2).re * q.1.2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hq2.2 hq1.2.le]
      have e3 := norm_nonneg (E q.2)
      have e4 := (Real.exp_pos (-((z q.2).re * q.1.1))).le
      have e5 := (Real.exp_pos (-((z' q.2).re * q.1.2))).le
      gcongr
      calc ‖E q.2‖ * Real.exp (-((z q.2).re * q.1.1)) * Real.exp (-((z' q.2).re * q.1.2))
          ≤ ‖E q.2‖ * 1 * 1 := by gcongr
        _ = _ := by ring
  have e1 : ∫ p : ℝ × ℝ, a p.1 * b p.2 * (∫ w, E w * Complex.exp (-(z w * p.1))
        * Complex.exp (-(z' w * p.2)) ∂ρ) ∂(halfLine.prod halfLine)
      = ∫ p, (∫ w, k p w ∂ρ) ∂(halfLine.prod halfLine) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [k]
    rw [integral_const_mul]
  change ∫ p : ℝ × ℝ, a p.1 * b p.2 * _ ∂(halfLine.prod halfLine) = _
  rw [e1, integral_integral_swap ik]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only
  have e2 : ∀ p : ℝ × ℝ, k p w
      = E w * ((a p.1 * Complex.exp (-(z w * p.1))) * (b p.2 * Complex.exp (-(z' w * p.2)))) :=
    fun p ↦ by simp only [k]; ring
  simp_rw [e2]
  rw [integral_const_mul, integral_prod_mul (fun u : ℝ ↦ a u * Complex.exp (-(z w * u)))
    (fun u : ℝ ↦ b u * Complex.exp (-(z' w * u)))]
  congr 2
  · unfold powerSum
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [a]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  · unfold powerSum
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    simp only [b]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- A weight whose sum stays bounded while a power on it grows lies where the power does not
grow. -/
lemma null_of_growth {ρ : Measure (ℝ × ℝ)} {g φ : ℝ × ℝ → ℝ} (mφ : Measurable φ)
    (hg : ∀ᵐ w ∂ρ, 0 < g w) {K : ℝ}
    (hb : ∀ n : ℕ, Integrable (fun w ↦ g w * Real.exp (2 * n * φ w)) ρ ∧
      ∫ w, g w * Real.exp (2 * n * φ w) ∂ρ ≤ K) : ∀ᵐ w ∂ρ, φ w ≤ 0 := by
  have ig : Integrable g ρ := by
    have := (hb 0).1
    simpa using this
  have key : ∀ δ : ℝ, 0 < δ → ρ {w | δ ≤ φ w} = 0 := by
    intro δ hδ
    set A : Set (ℝ × ℝ) := {w | δ ≤ φ w} with hA
    have mA : MeasurableSet A := measurableSet_le measurable_const mφ
    have h1 : ∀ n : ℕ, ∫ w in A, g w ∂ρ ≤ K * Real.exp (-(2 * δ)) ^ n := by
      intro n
      obtain ⟨i1, i2⟩ := hb n
      have h2 : Real.exp (2 * n * δ) * ∫ w in A, g w ∂ρ ≤ K := by
        rw [← integral_const_mul]
        refine le_trans (setIntegral_mono_on_ae (ig.integrableOn.const_mul _) i1.integrableOn mA ?_)
          ((setIntegral_le_integral i1 ?_).trans i2)
        · filter_upwards [hg] with w hw hwA
          have h3 : Real.exp (2 * n * δ) ≤ Real.exp (2 * n * φ w) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwA (by positivity))
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left h3 hw.le
        · filter_upwards [hg] with w hw
          exact mul_nonneg hw.le (Real.exp_pos _).le
      have e1 : Real.exp (-(2 * δ)) ^ n = Real.exp (-(2 * n * δ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [e1, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact h2
    have h2 : Tendsto (fun n : ℕ ↦ K * Real.exp (-(2 * δ)) ^ n) atTop (𝓝 (K * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (by rw [Real.exp_lt_one_iff]; linarith)).const_mul K
    rw [mul_zero] at h2
    have h3 : ∫ w in A, g w ∂ρ ≤ 0 := ge_of_tendsto' h2 h1
    have h4 : 0 ≤ᵐ[ρ.restrict A] g := ae_restrict_of_ae (hg.mono fun w hw ↦ hw.le)
    have h5 := (integral_eq_zero_iff_of_nonneg_ae h4 ig.integrableOn).mp
      (le_antisymm h3 (integral_nonneg_of_ae h4))
    have h6 : ∀ᵐ w ∂(ρ.restrict A), False := by
      filter_upwards [h5, ae_restrict_of_ae hg] with w e1 e2
      rw [e1] at e2; simp at e2
    rw [ae_iff] at h6
    simpa using h6
  have h7 : ∀ᵐ w ∂ρ, ∀ k : ℕ, ¬ (1 / ((k : ℝ) + 1) ≤ φ w) := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    simpa using key (1 / ((k : ℝ) + 1)) (by positivity)
  filter_upwards [h7] with w hw
  by_contra hneg
  push Not at hneg
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hneg
  exact hw k hk.le

lemma powerSum_conj (F : ℝ) (s : ℂ) :
    powerSum (-F) ((starRingEnd ℂ) s) = (starRingEnd ℂ) (powerSum F s) := by
  unfold powerSum
  rw [← integral_conj]
  refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_)
  have hu0 : (0 : ℝ) < u := hu
  simp only
  rw [map_mul, ← Complex.exp_conj]
  congr 1
  · have h1 := Complex.cpow_conj (u : ℂ) (-(F : ℂ) * Complex.I)
      (by rw [Complex.arg_ofReal_of_nonneg hu0.le]; exact Real.pi_pos.ne)
    rw [Complex.conj_ofReal] at h1
    rw [← h1]; congr 1; simp
  · congr 1; simp

/-- the angle of a level that carries more momentum than energy -/
lemma arg_of_fast {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    (((a : ℝ) : ℂ) - ((b : ℝ) : ℂ) * Complex.I).arg < -(Real.pi / 4) := by
  have hre : (((a : ℝ) : ℂ) - ((b : ℝ) : ℂ) * Complex.I).re = a := by simp
  have him : (((a : ℝ) : ℂ) - ((b : ℝ) : ℂ) * Complex.I).im = -b := by simp
  rw [Complex.arg_of_re_nonneg (by rw [hre]; exact ha.le), him]
  have hπ := Real.pi_pos
  rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩, Real.sin_neg, Real.sin_pi_div_four]
  have hn : ‖((a : ℝ) : ℂ) - ((b : ℝ) : ℂ) * Complex.I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]; congr 1; ring
  have h0 : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [hn, neg_div, neg_lt_neg_iff, lt_div_iff₀ h0]
  have h1 : Real.sqrt (a ^ 2 + b ^ 2) < Real.sqrt 2 * b := by
    rw [Real.sqrt_lt' (by have := ha.trans hb; positivity), mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : 0 < Real.sqrt 2 := by positivity
  nlinarith

set_option maxHeartbeats 800000 in
-- one test field read through both mirrors, kept in one piece: more steps than the default allows
/-- One side of the cone. -/
lemma momentum_le_energy {S : ℝ → ℝ → ℝ} {ρ₁ ρ₂ : Measure (ℝ × ℝ)} [SFinite ρ₁] [SFinite ρ₂]
    (h1 : Levels S ρ₁) (h2 : Levels (eighth S) ρ₂) : ∀ᵐ w ∂ρ₁, w.2 ≤ w.1 := by
  have s20 : 0 < Real.sqrt 2 := by positivity
  have s22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have s2c : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s20.ne'
  have main : ∀ ε : ℝ, 0 < ε → ∀ᵐ w ∂ρ₁, w.2 ≤ w.1 + 2 * ε := by
    intro ε hε
    let r : ℝ × ℝ → ℂ := fun w ↦ (ε : ℂ) + ((w.1 : ℂ) - w.2 * Complex.I) / 2
    have hr : ∀ w : ℝ × ℝ, r w = ((ε + w.1 / 2 : ℝ) : ℂ) - ((w.2 / 2 : ℝ) : ℂ) * Complex.I := by
      intro w; simp only [r]; push_cast; ring
    have hrre : ∀ w : ℝ × ℝ, (r w).re = ε + w.1 / 2 := by intro w; rw [hr]; simp
    have mr : Measurable r := by simp only [r]; fun_prop
    let g : ℝ × ℝ → ℝ := fun w ↦ Real.exp (-w.1) * (‖r w‖⁻¹ * ‖r w‖⁻¹)
    let φ : ℝ × ℝ → ℝ := fun w ↦ -(r w).arg - Real.pi / 4
    have mφ : Measurable φ := (Complex.measurable_arg.comp mr).neg.sub_const _
    have mg : Measurable g := by
      refine Measurable.mul (by fun_prop) ?_
      exact (mr.norm.inv).mul mr.norm.inv
    have hrn : ∀ᵐ w ∂ρ₁, ε ≤ ‖r w‖ := by
      filter_upwards [h1.up] with w hw
      calc ε ≤ (r w).re := by rw [hrre]; linarith
        _ ≤ ‖r w‖ := Complex.re_le_norm _
    have hg : ∀ᵐ w ∂ρ₁, 0 < g w := by
      filter_upwards [hrn] with w hw
      have : 0 < ‖r w‖ := hε.trans_le hw
      simp only [g]; positivity
    set K := ε⁻¹ * ε⁻¹ * ∫ w, Real.exp (-(1 / Real.sqrt 2 * w.1)) ∂ρ₂ with hK
    have hb : ∀ n : ℕ, Integrable (fun w ↦ g w * Real.exp (2 * n * φ w)) ρ₁ ∧
        ∫ w, g w * Real.exp (2 * n * φ w) ∂ρ₁ ≤ K := by
      intro n
      obtain ⟨F, hF⟩ : ∃ F : ℝ, F = n := ⟨_, rfl⟩
      have hF0 : 0 ≤ F := by rw [hF]; exact Nat.cast_nonneg n
      rw [← hF]
      -- the two readings of one test field
      let z₁ : ℝ × ℝ → ℂ := fun w ↦ ((w.1 : ℂ) - w.2 * Complex.I) / 2
      let z₁' : ℝ × ℝ → ℂ := fun w ↦ ((w.1 : ℂ) + w.2 * Complex.I) / 2
      let z₂ : ℝ × ℝ → ℂ := fun w ↦ ((w.1 / Real.sqrt 2 : ℝ) : ℂ)
      let z₂' : ℝ × ℝ → ℂ := fun w ↦ ((w.2 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
      let E₁ : ℝ × ℝ → ℂ := fun w ↦ ((Real.exp (-(1 * w.1)) : ℝ) : ℂ)
      let E₂ : ℝ × ℝ → ℂ := fun w ↦ Complex.exp (-(z₂ w + z₂' w))
      have nE₂ : ∀ w, ‖E₂ w‖ = Real.exp (-(1 / Real.sqrt 2 * w.1)) := by
        intro w
        simp only [E₂, z₂, z₂']
        rw [Complex.norm_exp]; congr 1; simp; ring
      have iE₁ : Integrable E₁ ρ₁ := (h1.fin 1 one_pos).ofReal
      have iE₂ : Integrable E₂ ρ₂ := by
        refine (h2.fin (1 / Real.sqrt 2) (by positivity)).mono' ?_
          (Filter.Eventually.of_forall fun w ↦ (nE₂ w).le)
        have : Measurable E₂ := by simp only [E₂, z₂, z₂']; fun_prop
        exact this.aestronglyMeasurable
      have p1 := pairing (z := z₁) (z' := z₁') iE₁ (by simp only [z₁]; fun_prop)
        (by simp only [z₁']; fun_prop) (h1.up.mono fun w hw ↦ by simp [z₁]; linarith)
        (h1.up.mono fun w hw ↦ by simp [z₁']; linarith) F hε
      have p2 := pairing (z := z₂) (z' := z₂') iE₂ (by simp only [z₂]; fun_prop)
        (by simp only [z₂']; fun_prop)
        (h2.up.mono fun w hw ↦ by simp only [z₂, Complex.ofReal_re]; positivity)
        (h2.up.mono fun w hw ↦ by simp [z₂']) F hε
      have hpos : ∀ᵐ p ∂(halfLine.prod halfLine), 0 < p.1 ∧ 0 < p.2 := by
        have h1 : ∀ᵐ u ∂halfLine, 0 < u := (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ hu
        exact (Measure.quasiMeasurePreserving_fst.ae h1).and
          (Measure.quasiMeasurePreserving_snd.ae h1)
      have same : ∀ᵐ p ∂(halfLine.prod halfLine),
          (∫ w, E₁ w * Complex.exp (-(z₁ w * p.1)) * Complex.exp (-(z₁' w * p.2)) ∂ρ₁)
            = ∫ w, E₂ w * Complex.exp (-(z₂ w * p.1)) * Complex.exp (-(z₂' w * p.2)) ∂ρ₂ := by
        filter_upwards [hpos] with p hp
        have r1 := h1.reads ((p.1 + p.2) / 2 + 1) (by linarith [hp.1, hp.2]) ((p.1 - p.2) / 2)
        have r2 := h2.reads ((p.1 + 1) / Real.sqrt 2) (div_pos (by linarith [hp.1]) s20)
          (-(p.2 + 1) / Real.sqrt 2)
        have e1 : eighth S ((p.1 + 1) / Real.sqrt 2) (-(p.2 + 1) / Real.sqrt 2)
            = S ((p.1 + p.2) / 2 + 1) ((p.1 - p.2) / 2) := by
          unfold eighth
          have a1 : ((p.1 + 1) / Real.sqrt 2 - -(p.2 + 1) / Real.sqrt 2) / Real.sqrt 2
              = (p.1 + p.2) / 2 + 1 := by
            rw [← sub_div, div_div, s22]; ring
          have a2 : ((p.1 + 1) / Real.sqrt 2 + -(p.2 + 1) / Real.sqrt 2) / Real.sqrt 2
              = (p.1 - p.2) / 2 := by
            rw [← add_div, div_div, s22]; ring
          rw [a1, a2]
        rw [e1, r1] at r2
        calc _ = ∫ w : ℝ × ℝ, Complex.exp (-((w.1 * ((p.1 + p.2) / 2 + 1) : ℝ) : ℂ)
              + ((w.2 * ((p.1 - p.2) / 2) : ℝ) : ℂ) * Complex.I) ∂ρ₁ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
              simp only [E₁, z₁, z₁']
              rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
              congr 1; push_cast; ring
          _ = _ := r2
          _ = _ := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
              simp only [E₂, z₂, z₂']
              rw [← Complex.exp_add, ← Complex.exp_add]
              congr 1; push_cast; field_simp; ring
      have hI : ∫ w, E₁ w * (powerSum F (ε + z₁ w) * powerSum (-F) (ε + z₁' w)) ∂ρ₁
          = ∫ w, E₂ w * (powerSum F (ε + z₂ w) * powerSum (-F) (ε + z₂' w)) ∂ρ₂ := by
        rw [← p1, ← p2]
        refine integral_congr_ae ?_
        filter_upwards [same] with p hp
        rw [hp]
      -- the first reading is a square
      set γ := ‖Complex.Gamma (1 - F * Complex.I)‖ with hγ
      have hγ0 : 0 < γ := by
        rw [hγ, norm_pos_iff]
        refine Complex.Gamma_ne_zero_of_re_pos ?_
        simp
      have hγ' : ‖Complex.Gamma (1 - ((-F : ℝ) : ℂ) * Complex.I)‖ = γ := by
        have : (1 - ((-F : ℝ) : ℂ) * Complex.I)
            = (starRingEnd ℂ) (1 - (F : ℂ) * Complex.I) := by simp
        rw [this, Complex.Gamma_conj, Complex.norm_conj]
      have left : ∀ᵐ w ∂ρ₁, E₁ w * (powerSum F (ε + z₁ w) * powerSum (-F) (ε + z₁' w))
          = ((γ ^ 2 * Real.exp (F * (Real.pi / 2)) * (g w * Real.exp (2 * F * φ w)) : ℝ) : ℂ) := by
        filter_upwards [h1.up] with w hw
        have e1 : (ε : ℂ) + z₁' w = (starRingEnd ℂ) (r w) := by
          rw [hr, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
          simp only [z₁']; push_cast; ring
        have e2 : (ε : ℂ) + z₁ w = r w := rfl
        rw [e1, e2, powerSum_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          norm_powerSum F (by rw [hrre]; linarith)]
        simp only [E₁, g, φ]
        rw [← Complex.ofReal_mul]
        congr 1
        have e3 : Real.exp (2 * F * (-(r w).arg - Real.pi / 4))
            = Real.exp (-(F * (r w).arg)) * Real.exp (-(F * (r w).arg))
              * Real.exp (-(F * (Real.pi / 2))) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have e4 : Real.exp (F * (Real.pi / 2)) * Real.exp (-(F * (Real.pi / 2))) = 1 := by
          rw [← Real.exp_add]; simp
        rw [e3, one_mul]
        linear_combination (-(γ ^ 2 * Real.exp (-w.1) * (‖r w‖⁻¹ * ‖r w‖⁻¹)
          * Real.exp (-(F * (r w).arg)) * Real.exp (-(F * (r w).arg)))) * e4
      -- the second reading is not large
      have right : ∀ᵐ w ∂ρ₂, ‖E₂ w * (powerSum F (ε + z₂ w) * powerSum (-F) (ε + z₂' w))‖
          ≤ γ ^ 2 * Real.exp (F * (Real.pi / 2)) * (ε⁻¹ * ε⁻¹)
            * Real.exp (-(1 / Real.sqrt 2 * w.1)) := by
        filter_upwards [h2.up] with w hw
        have hw2 : 0 ≤ w.1 / Real.sqrt 2 := by positivity
        have q1 : (ε : ℂ) + z₂ w = ((ε + w.1 / Real.sqrt 2 : ℝ) : ℂ) := by simp [z₂]
        have n1 : ‖powerSum F (ε + z₂ w)‖ ≤ ε⁻¹ * γ := by
          rw [q1, norm_powerSum F (by rw [Complex.ofReal_re]; linarith),
            Complex.arg_ofReal_of_nonneg (by linarith), mul_zero, neg_zero, Real.exp_zero, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          gcongr; linarith
        have n2 : ‖powerSum (-F) (ε + z₂' w)‖ ≤ ε⁻¹ * Real.exp (F * (Real.pi / 2)) * γ := by
          have hre : ((ε : ℂ) + z₂' w).re = ε := by simp [z₂']
          rw [norm_powerSum (-F) (by rw [hre]; exact hε), hγ']
          have b1 : ε ≤ ‖(ε : ℂ) + z₂' w‖ := by
            calc ε = ((ε : ℂ) + z₂' w).re := hre.symm
              _ ≤ _ := Complex.re_le_norm _
          have b2 : -(-F * ((ε : ℂ) + z₂' w).arg) ≤ F * (Real.pi / 2) := by
            have := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
              (show 0 ≤ ((ε : ℂ) + z₂' w).re by rw [hre]; exact hε.le))).2
            nlinarith
          have b3 := Real.exp_le_exp.mpr b2
          have b4 : ‖(ε : ℂ) + z₂' w‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε b1
          gcongr
        rw [norm_mul, norm_mul, nE₂]
        calc _ ≤ Real.exp (-(1 / Real.sqrt 2 * w.1)) * ((ε⁻¹ * γ)
              * (ε⁻¹ * Real.exp (F * (Real.pi / 2)) * γ)) := by gcongr
          _ = _ := by ring
      have iK : Integrable (fun w ↦ g w * Real.exp (2 * F * φ w)) ρ₁ := by
        refine ((h1.fin 1 one_pos).const_mul (ε⁻¹ * ε⁻¹ * Real.exp (2 * F))).mono'
          (mg.mul (by fun_prop)).aestronglyMeasurable ?_
        filter_upwards [hrn, h1.up, hg] with w hw hw1 hgw
        rw [Real.norm_of_nonneg (mul_nonneg hgw.le (Real.exp_pos _).le)]
        have b1 : ‖r w‖⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hw
        have b2 : φ w ≤ 1 := by
          have := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr
            (show 0 ≤ (r w).re by rw [hrre]; linarith))).1
          simp only [φ]; linarith [Real.pi_le_four]
        have b3 : Real.exp (2 * F * φ w) ≤ Real.exp (2 * F) :=
          Real.exp_le_exp.mpr (by nlinarith)
        simp only [g]
        calc _ ≤ Real.exp (-w.1) * (ε⁻¹ * ε⁻¹) * Real.exp (2 * F) := by gcongr
          _ = _ := by rw [one_mul]; ring
      refine ⟨iK, ?_⟩
      have h3 : γ ^ 2 * Real.exp (F * (Real.pi / 2)) * ∫ w, g w * Real.exp (2 * F * φ w) ∂ρ₁
          ≤ γ ^ 2 * Real.exp (F * (Real.pi / 2)) * K := by
        have a1 : ((γ ^ 2 * Real.exp (F * (Real.pi / 2))
            * ∫ w, g w * Real.exp (2 * F * φ w) ∂ρ₁ : ℝ) : ℂ)
            = ∫ w, E₁ w * (powerSum F (ε + z₁ w) * powerSum (-F) (ε + z₁' w)) ∂ρ₁ := by
          rw [integral_congr_ae left, integral_complex_ofReal, integral_const_mul]
        have a2 : ‖∫ w, E₂ w * (powerSum F (ε + z₂ w) * powerSum (-F) (ε + z₂' w)) ∂ρ₂‖
            ≤ ∫ w, γ ^ 2 * Real.exp (F * (Real.pi / 2)) * (ε⁻¹ * ε⁻¹)
              * Real.exp (-(1 / Real.sqrt 2 * w.1)) ∂ρ₂ :=
          norm_integral_le_of_norm_le ((h2.fin (1 / Real.sqrt 2) (by positivity)).const_mul _) right
        rw [← hI, ← a1, Complex.norm_real, integral_const_mul] at a2
        refine (le_abs_self _).trans (a2.trans (le_of_eq ?_))
        rw [hK]; ring
      exact le_of_mul_le_mul_left h3 (by positivity)
    filter_upwards [null_of_growth mφ hg hb, h1.up] with w hw hw1
    by_contra hneg
    push Not at hneg
    have h3 := arg_of_fast (a := ε + w.1 / 2) (b := w.2 / 2) (by linarith) (by linarith)
    rw [← hr] at h3
    simp only [φ] at hw
    linarith
  have h7 : ∀ᵐ w ∂ρ₁, ∀ k : ℕ, w.2 ≤ w.1 + 2 * (1 / ((k : ℝ) + 1)) := by
    rw [ae_all_iff]
    intro k
    exact main _ (by positivity)
  filter_upwards [h7] with w hw
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ / 2 by linarith)
  linarith [hw k]

end Cone

/-! ## The cone of the light, and the round world, from the two mirrors alone -/

section Light

lemma eighth_eighth {S : ℝ → ℝ → ℝ} (turn : ∀ t x, S (-x) t = S t x) (t x : ℝ) :
    eighth (eighth S) t x = S t x := by
  have s22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold eighth
  have a1 : ((t - x) / Real.sqrt 2 - (t + x) / Real.sqrt 2) / Real.sqrt 2 = -x := by
    rw [← sub_div, div_div, s22]; ring
  have a2 : ((t - x) / Real.sqrt 2 + (t + x) / Real.sqrt 2) / Real.sqrt 2 = t := by
    rw [← add_div, div_div, s22]; ring
  rw [a1, a2, turn]

/-- the levels with their momenta turned round -/
lemma levels_flip {S : ℝ → ℝ → ℝ} {ρ : Measure (ℝ × ℝ)} (h : Levels S ρ)
    (even : ∀ t x, S t (-x) = S t x) :
    Levels S (ρ.map fun w : ℝ × ℝ ↦ (w.1, -w.2)) := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have he : (fun w : ℝ × ℝ ↦ (w.1, -w.2)) = e := rfl
  rw [he]
  refine ⟨?_, fun ε hε ↦ ?_, fun t ht x ↦ ?_⟩
  · rw [e.measurableEmbedding.ae_map_iff]; exact h.up
  · rw [e.measurableEmbedding.integrable_map_iff]; exact h.fin ε hε
  · rw [e.measurableEmbedding.integral_map, ← even, h.reads t ht (-x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only
    congr 1
    change _ = -((w.1 * t : ℝ) : ℂ) + ((-w.2 * x : ℝ) : ℂ) * Complex.I
    push_cast; ring

/-- **NOTHING OUTRUNS THE LIGHT.** Let `S` be a sum over levels in the mirror of the time and in
the mirror that lies an eighth of the circle from it, and let a quarter turn and the exchange of
left and right change nothing. Then no level carries more momentum than energy, in the one mirror
or in the other. -/
theorem nothing_outruns_light {S : ℝ → ℝ → ℝ} {ρ₁ ρ₂ : Measure (ℝ × ℝ)} [SFinite ρ₁] [SFinite ρ₂]
    (h1 : Levels S ρ₁) (h2 : Levels (eighth S) ρ₂) (turn : ∀ t x, S (-x) t = S t x)
    (even : ∀ t x, S t (-x) = S t x) :
    (∀ᵐ w ∂ρ₁, |w.2| ≤ w.1) ∧ ∀ᵐ w ∂ρ₂, |w.2| ≤ w.1 := by
  have both_sides : ∀ {T : ℝ → ℝ → ℝ} {σ₁ σ₂ : Measure (ℝ × ℝ)} [SFinite σ₁] [SFinite σ₂],
      Levels T σ₁ → Levels (eighth T) σ₂ → (∀ t x, T t (-x) = T t x) →
        ∀ᵐ w ∂σ₁, |w.2| ≤ w.1 := by
    intro T σ₁ σ₂ _ _ k1 k2 ev
    have a1 := momentum_le_energy k1 k2
    have a2 := momentum_le_energy (levels_flip k1 ev) k2
    let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
    have he : (fun w : ℝ × ℝ ↦ (w.1, -w.2)) = e := rfl
    rw [he, e.measurableEmbedding.ae_map_iff] at a2
    filter_upwards [a1, a2] with w b1 b2
    change -w.2 ≤ w.1 at b2
    exact abs_le.mpr ⟨by linarith, b1⟩
  have swap : ∀ t x, S x t = S t x := by
    intro t x
    have a := turn t (-x)
    rw [neg_neg] at a
    rw [a, even]
  refine ⟨both_sides h1 h2 even, ?_⟩
  have h3 : Levels (eighth (eighth S)) ρ₁ := by
    have e : eighth (eighth S) = S := by funext t x; exact eighth_eighth turn t x
    rw [e]; exact h1
  refine both_sides h2 h3 fun t x ↦ ?_
  unfold eighth
  rw [swap, sub_neg_eq_add, ← sub_eq_add_neg]

/-- **THE ROUND WORLD.** A function of the time and the length that is a sum over levels in both
mirrors, that a quarter turn and the exchange of left and right leave as it is, and that rises
towards the origin more slowly than the eighth power of the distance, depends on the distance
alone. The speed of light, the same in every direction, is not put in: it comes out. -/
theorem round_of_two_mirrors {S : ℝ → ℝ → ℝ} {ρ₁ ρ₂ : Measure (ℝ × ℝ)} [SFinite ρ₁] [SFinite ρ₂]
    (h1 : Levels S ρ₁) (h2 : Levels (eighth S) ρ₂) (turn : ∀ t x, S (-x) t = S t x)
    (even : ∀ t x, S t (-x) = S t x) {C p : ℝ} (hp : p < 8)
    (rise : ∀ t : ℝ, 0 < t → t ≤ 1 → S t 0 ≤ C * t ^ (-p)) {t x t' x' : ℝ}
    (h0 : 0 < t ^ 2 + x ^ 2) (h : t ^ 2 + x ^ 2 = t' ^ 2 + x' ^ 2) : S t x = S t' x' := by
  obtain ⟨c1, c2⟩ := nothing_outruns_light h1 h2 turn even
  have key : ∀ a b : ℝ, 0 < a ^ 2 + b ^ 2 → S a b = S (Real.sqrt (a ^ 2 + b ^ 2)) 0 := by
    intro a b hab
    have hz : ((a : ℂ) + b * Complex.I) ≠ 0 := by
      intro hz
      have r1 : a = 0 := by simpa using congrArg Complex.re hz
      have r2 : b = 0 := by simpa using congrArg Complex.im hz
      rw [r1, r2] at hab
      norm_num at hab
    have hn : ‖(a : ℂ) + b * Complex.I‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
    have e1 := Complex.norm_mul_cos_arg ((a : ℂ) + b * Complex.I)
    have e2 := Complex.norm_mul_sin_arg ((a : ℂ) + b * Complex.I)
    rw [hn] at e1 e2
    have r1 : ((a : ℂ) + b * Complex.I).re = a := by simp
    have r2 : ((a : ℂ) + b * Complex.I).im = b := by simp
    rw [r1] at e1; rw [r2] at e2
    have k := round_of_levels h1 h2 c1 c2 turn hp rise (Real.sqrt_pos.mpr hab)
      ((a : ℂ) + b * Complex.I).arg
    rw [e1, e2] at k
    exact k
  rw [key t x h0, key t' x' (h ▸ h0), h]

end Light

/-! ## A step to the right may lose one part in thirty-eight -/

section Steps

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **THE OPEN STEP, IN ITS SMALLEST FORM.** Let one box keep at most a tenth at a setting `y₀`. Let
there be one length `h > 0` of a step, so that from every setting `y ≥ y₀` and every box that keeps
at most `1/38` there one can go at least `h` further along the dial and find the doubled box with no
more than `1/38` added to what is kept. Then there are cold boxes beyond every bound. No law of the
dial is asked for, no sum of the losses, and nothing about their signs. -/
theorem cold_beyond_every_bound_of_steps {d : ℕ} (R : ContUnitaryRep G d) {y₀ h : ℝ} (hh : 0 < h)
    {N₀ : ℕ} (hN₀ : 0 < N₀) (h0 : kept G R y₀ N₀ ≤ 1 / 10)
    (step : ∀ y N, y₀ ≤ y → N₀ ≤ N → kept G R y N ≤ 1 / 38 →
      ∃ y', y + h ≤ y' ∧ kept G R y' (2 * N) ≤ kept G R y N + 1 / 38) (B : ℝ) :
    ∃ y, B ≤ y ∧ ∃ N : ℕ, 0 < N ∧ swapDefect4D G (charPlaq G R) y N ≤ 1 / 80 := by
  have chain : ∀ k : ℕ, ∃ y N, y₀ + k * h ≤ y ∧ N₀ ≤ N ∧ kept G R y N ≤ 1 / 38 := by
    intro k
    induction k with
    | zero =>
      have t := forgets_of_le_tenth G R y₀ N₀ h0
      obtain ⟨j, hj⟩ := (t.eventually_lt_const (show (0 : ℝ) < 1 / 38 by norm_num)).exists
      refine ⟨y₀, 2 ^ j * N₀, by simp, ?_, hj.le⟩
      exact Nat.le_mul_of_pos_left N₀ (by positivity)
    | succ k ih =>
      obtain ⟨y, N, h1, h2, h3⟩ := ih
      have hy : y₀ ≤ y := by
        have : (0 : ℝ) ≤ k * h := by positivity
        linarith
      obtain ⟨y', h4, h5⟩ := step y N hy h2 h3
      have h6 := kept_nonneg G R y' (2 * N)
      have h7 : kept G R y' (2 * N) ≤ 1 / 19 := by linarith
      have h8 := swapDefect4D_double_le G R y' (2 * N) (lt_of_le_of_lt h7 (by norm_num))
      refine ⟨y', 2 * (2 * N), ?_, by omega, h8.trans ?_⟩
      · push_cast; linarith
      · change 19 / 2 * kept G R y' (2 * N) ^ 2 ≤ 1 / 38
        nlinarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((B - y₀) / h)
  obtain ⟨y, N, h1, h2, h3⟩ := chain k
  refine ⟨y, ?_, 64 * N, by omega, cold_of_tenth G R y N (h3.trans (by norm_num))⟩
  rw [div_le_iff₀ hh] at hk
  linarith

end Steps

/-! ## The eighth power itself is too much -/

section Edge

lemma norm_pow_fade_le {κ : ℝ} (hκ : 0 < κ) (k : ℕ) {s : ℂ} (hs : κ / 2 < s.re) {u : ℝ}
    (hu : 0 < u) : ‖(u : ℂ) ^ k * Complex.exp (-(s * u))‖
      ≤ k.factorial * (4 / κ) ^ k * Real.exp (-(κ / 4 * u)) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le, norm_fade]
  have a1 : Real.exp (-(s.re * u)) ≤ Real.exp (-(κ / 4 * u)) * Real.exp (-(κ / 4 * u)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have a2 := Real.pow_div_factorial_le_exp (κ / 4 * u) (by positivity) k
  have a3 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ a3] at a2
  have a4 : u ^ k = (4 / κ) ^ k * (κ / 4 * u) ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have a5 : Real.exp (κ / 4 * u) * Real.exp (-(κ / 4 * u)) = 1 := by
    rw [← Real.exp_add]; simp
  have a6 := (Real.exp_pos (-(κ / 4 * u))).le
  calc u ^ k * Real.exp (-(s.re * u))
      ≤ ((4 / κ) ^ k * (Real.exp (κ / 4 * u) * k.factorial))
        * (Real.exp (-(κ / 4 * u)) * Real.exp (-(κ / 4 * u))) := by rw [a4]; gcongr
    _ = k.factorial * (4 / κ) ^ k * (Real.exp (κ / 4 * u) * Real.exp (-(κ / 4 * u)))
        * Real.exp (-(κ / 4 * u)) := by ring
    _ = _ := by rw [a5, mul_one]

lemma integrable_pow_fade (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun u : ℝ ↦ (u : ℂ) ^ n * Complex.exp (-(s * u))) halfLine := by
  refine ((integrable_fade (show 0 < s.re / 4 by positivity)).const_mul
    (n.factorial * (4 / s.re) ^ n)).mono' (show Measurable _ by fun_prop).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
    norm_pow_fade_le hs n (by linarith) hu

/-- the powers against a fading wave whose rate need not be real -/
lemma integral_pow_fade (n : ℕ) : ∀ {s : ℂ}, 0 < s.re →
    ∫ u : ℝ, (u : ℂ) ^ n * Complex.exp (-(s * u)) ∂halfLine = n.factorial / s ^ (n + 1) := by
  induction n with
  | zero =>
    intro s hs
    have h := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, halfLine]
    rw [h, neg_div_neg_eq]
  | succ n ih =>
    intro s₀ hs₀
    set κ := s₀.re with hκdef
    have hnb : {s : ℂ | κ / 2 < s.re} ∈ 𝓝 s₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by change κ / 2 < s₀.re; linarith)
    have hm : ∀ (k : ℕ) (s : ℂ), AEStronglyMeasurable
        (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (-(s * u))) halfLine := fun k s ↦
      (show Measurable _ by fun_prop).aestronglyMeasurable
    have hb := fun (k : ℕ) (s : ℂ) (hs : κ / 2 < s.re) (u : ℝ) (hu : 0 < u) ↦
      norm_pow_fade_le hs₀ k hs hu
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := halfLine)
      (F := fun (s : ℂ) (u : ℝ) ↦ (u : ℂ) ^ n * Complex.exp (-(s * u)))
      (F' := fun (s : ℂ) (u : ℝ) ↦ -((u : ℂ) ^ (n + 1) * Complex.exp (-(s * u))))
      (bound := fun u ↦ (n + 1).factorial * (4 / κ) ^ (n + 1) * Real.exp (-(κ / 4 * u)))
      hnb (Filter.Eventually.of_forall (hm n)) ?_ (hm (n + 1) s₀).neg ?_
      ((integrable_fade (by positivity)).const_mul _) ?_
    · have h1 := key.2
      have h2 : HasDerivAt (fun s : ℂ ↦ (n.factorial : ℂ) / s ^ (n + 1))
          (-((n + 1).factorial / s₀ ^ (n + 1 + 1) : ℂ)) s₀ := by
        have h0 : s₀ ≠ 0 := by intro h; rw [h] at hκdef; simp [hκdef] at hs₀
        have h3 := (hasDerivAt_pow (n + 1) s₀).fun_inv (pow_ne_zero _ h0)
        have h4 := h3.const_mul (n.factorial : ℂ)
        have e : (fun s : ℂ ↦ (n.factorial : ℂ) / s ^ (n + 1))
            = fun y ↦ (n.factorial : ℂ) * (y ^ (n + 1))⁻¹ := by funext y; rw [div_eq_mul_inv]
        rw [e]
        convert h4 using 1
        rw [Nat.factorial_succ]
        push_cast
        field_simp
        ring
      have h5 : (fun s : ℂ ↦ ∫ u : ℝ, (u : ℂ) ^ n * Complex.exp (-(s * u)) ∂halfLine)
          =ᶠ[𝓝 s₀] fun s ↦ (n.factorial : ℂ) / s ^ (n + 1) := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀] with s hs
        exact ih hs
      have h6 := h1.unique (h2.congr_of_eventuallyEq h5)
      rw [integral_neg] at h6
      exact neg_injective h6
    · exact integrable_pow_fade n hs₀
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu s hs ↦ ?_
      rw [norm_neg]; exact hb (n + 1) s hs u hu
    · refine Filter.Eventually.of_forall fun u s _ ↦ ?_
      have h1 : HasDerivAt (fun s : ℂ ↦ -(s * u)) (-((1 : ℂ) * u)) s :=
        ((hasDerivAt_id s).mul_const (u : ℂ)).neg
      rw [one_mul] at h1
      have h2 := h1.cexp.const_mul ((u : ℂ) ^ n)
      convert h2 using 1
      ring

/-- the wave of eight arms: `cos (8 a) / r ^ 8` at the distance `r` and the angle `a` -/
def eightArms (t x : ℝ) : ℝ := ((((t : ℂ) - x * Complex.I) ^ 8)⁻¹).re

/-- its levels: all of them on the edge of the cone of light, with the weight of the seventh power
of the energy -/
def eightLevels : Measure (ℝ × ℝ) :=
  ((halfLine.withDensity fun u ↦ ENNReal.ofReal (u ^ 7 / 10080)).map fun u ↦ (u, u))
    + ((halfLine.withDensity fun u ↦ ENNReal.ofReal (u ^ 7 / 10080)).map fun u ↦ (u, -u))

lemma eight_reads (f : ℝ × ℝ → ℂ) (hf : Continuous f)
    (h1 : Integrable (fun u : ℝ ↦ (u : ℂ) ^ 7 * f (u, u)) halfLine)
    (h2 : Integrable (fun u : ℝ ↦ (u : ℂ) ^ 7 * f (u, -u)) halfLine) :
    Integrable f eightLevels ∧ ∫ w, f w ∂eightLevels
      = (1 / 10080 : ℂ) * ∫ u : ℝ, (u : ℂ) ^ 7 * f (u, u) ∂halfLine
        + (1 / 10080 : ℂ) * ∫ u : ℝ, (u : ℂ) ^ 7 * f (u, -u) ∂halfLine := by
  have hd : Measurable fun u : ℝ ↦ ENNReal.ofReal (u ^ 7 / 10080) := by fun_prop
  have hfin : ∀ᵐ u ∂halfLine, ENNReal.ofReal (u ^ 7 / 10080) < ⊤ :=
    Filter.Eventually.of_forall fun u ↦ ENNReal.ofReal_lt_top
  have one : ∀ (g : ℝ → ℝ × ℝ), Continuous g →
      Integrable (fun u : ℝ ↦ (u : ℂ) ^ 7 * f (g u)) halfLine →
      Integrable f ((halfLine.withDensity fun u ↦ ENNReal.ofReal (u ^ 7 / 10080)).map g) ∧
      ∫ w, f w ∂((halfLine.withDensity fun u ↦ ENNReal.ofReal (u ^ 7 / 10080)).map g)
        = (1 / 10080 : ℂ) * ∫ u : ℝ, (u : ℂ) ^ 7 * f (g u) ∂halfLine := by
    intro g hg hi
    have e : ∀ᵐ u ∂halfLine, (ENNReal.ofReal (u ^ 7 / 10080)).toReal • f (g u)
        = (1 / 10080 : ℂ) * ((u : ℂ) ^ 7 * f (g u)) := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
      have hu0 : (0 : ℝ) < u := hu
      rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
      push_cast; ring
    constructor
    · rw [integrable_map_measure hf.aestronglyMeasurable hg.measurable.aemeasurable,
        integrable_withDensity_iff_integrable_smul' hd hfin]
      exact (hi.const_mul (1 / 10080 : ℂ)).congr (e.mono fun u hu ↦ hu.symm)
    · rw [integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hd hfin, integral_congr_ae e,
        integral_const_mul]
  obtain ⟨a1, a2⟩ := one (fun u ↦ (u, u)) (by fun_prop) h1
  obtain ⟨b1, b2⟩ := one (fun u ↦ (u, -u)) (by fun_prop) h2
  exact ⟨a1.add_measure b1, by rw [eightLevels, integral_add_measure a1 b1, a2, b2]⟩

lemma eightArms_eighth : eighth eightArms = eightArms := by
  funext t x
  have s2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have s0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h] at s2; norm_num at s2
  unfold eighth eightArms
  congr 2
  have e1 : ((((t - x) / Real.sqrt 2 : ℝ) : ℂ) - (((t + x) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)
      = (1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) * ((t : ℂ) - x * Complex.I) := by
    push_cast
    field_simp
    linear_combination (-(x : ℂ)) * Complex.I_mul_I
  have e2 : ((1 - Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ)) ^ 8 = 1 := by
    rw [div_pow]
    have a1 : (1 - Complex.I) ^ 8 = 16 := by
      have : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
        linear_combination Complex.I_mul_I
      calc (1 - Complex.I) ^ 8 = ((1 - Complex.I) ^ 2) ^ 4 := by ring
        _ = 16 * (Complex.I ^ 2) ^ 2 := by rw [this]; ring
        _ = 16 := by rw [Complex.I_sq]; norm_num
    have a2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 8 = 16 := by
      calc ((Real.sqrt 2 : ℝ) : ℂ) ^ 8 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 4 := by ring
        _ = 16 := by rw [s2]; norm_num
    rw [a1, a2]; norm_num
  rw [e1, mul_pow, e2, one_mul]

lemma eightArms_levels : Levels eightArms eightLevels := by
  have near0 : ∀ (g : ℝ → ℝ × ℝ), Measurable g → (∀ u, (g u).1 = u) →
      ∀ᵐ w ∂((halfLine.withDensity fun u ↦ ENNReal.ofReal (u ^ 7 / 10080)).map g), 0 ≤ w.1 := by
    intro g hg h1
    rw [ae_map_iff hg.aemeasurable (measurableSet_le measurable_const measurable_fst)]
    refine (withDensity_absolutelyContinuous halfLine _).ae_le ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by rw [h1]; exact (le_of_lt hu)
  refine ⟨?_, fun ε hε ↦ ?_, fun t ht x ↦ ?_⟩
  · unfold eightLevels
    rw [ae_add_measure_iff]
    exact ⟨near0 _ (by fun_prop) fun _ ↦ rfl, near0 _ (by fun_prop) fun _ ↦ rfl⟩
  · have hs : 0 < ((ε : ℝ) : ℂ).re := by simpa using hε
    have hi := integrable_pow_fade 7 hs
    have h1 := (eight_reads (fun w ↦ Complex.exp (-((ε : ℂ) * w.1))) (by fun_prop) hi hi).1
    refine (h1.re).congr (Filter.Eventually.of_forall fun w ↦ ?_)
    simp only
    rw [show -((ε : ℂ) * (w.1 : ℂ)) = ((-(ε * w.1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    rfl
  · have s1 : 0 < ((t : ℂ) - x * Complex.I).re := by simpa using ht
    have s2 : 0 < ((t : ℂ) + x * Complex.I).re := by simpa using ht
    have e1 : ∀ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) + ((u * x : ℝ) : ℂ) * Complex.I)
        = Complex.exp (-(((t : ℂ) - x * Complex.I) * u)) := by
      intro u; congr 1; push_cast; ring
    have e2 : ∀ u : ℝ, Complex.exp (-((u * t : ℝ) : ℂ) + ((-u * x : ℝ) : ℂ) * Complex.I)
        = Complex.exp (-(((t : ℂ) + x * Complex.I) * u)) := by
      intro u; congr 1; push_cast; ring
    have h := (eight_reads (fun w ↦ Complex.exp (-((w.1 * t : ℝ) : ℂ)
      + ((w.2 * x : ℝ) : ℂ) * Complex.I)) (by fun_prop)
      (by simp_rw [e1]; exact integrable_pow_fade 7 s1)
      (by simp_rw [e2]; exact integrable_pow_fade 7 s2)).2
    rw [h]
    simp_rw [e1, e2]
    rw [integral_pow_fade 7 s1, integral_pow_fade 7 s2]
    have hf : (Nat.factorial 7 : ℂ) = 5040 := by norm_num [Nat.factorial]
    rw [hf]
    unfold eightArms
    rw [Complex.re_eq_add_conj]
    have hc : (starRingEnd ℂ) ((((t : ℂ) - x * Complex.I) ^ 8)⁻¹)
        = (((t : ℂ) + x * Complex.I) ^ 8)⁻¹ := by
      rw [map_inv₀, map_pow]; congr 2; simp
    rw [hc]
    norm_num
    ring

/-- **THE EIGHTH POWER IS THE EDGE.** The wave of eight arms is a sum over levels in both mirrors, a
quarter turn and the exchange of left and right leave it as it is, and it rises exactly as the
eighth power of the distance. It is not round. So the bar of `round_of_two_mirrors` cannot be moved
to the eighth power itself. -/
theorem eighth_power_is_the_edge :
    Levels eightArms eightLevels ∧ Levels (eighth eightArms) eightLevels ∧
    (∀ t x, eightArms (-x) t = eightArms t x) ∧ (∀ t x, eightArms t (-x) = eightArms t x) ∧
    (∀ t : ℝ, 0 < t → eightArms t 0 = t ^ (-8 : ℝ)) ∧
    ∃ t x t' x' : ℝ, 0 < t ^ 2 + x ^ 2 ∧ t ^ 2 + x ^ 2 = t' ^ 2 + x' ^ 2 ∧
      eightArms t x ≠ eightArms t' x' := by
  refine ⟨eightArms_levels, by rw [eightArms_eighth]; exact eightArms_levels, fun t x ↦ ?_,
    fun t x ↦ ?_, fun t ht ↦ ?_, 1, 0, Real.cos (Real.pi / 8), Real.sin (Real.pi / 8), by norm_num,
    by rw [Real.cos_sq_add_sin_sq]; norm_num, ?_⟩
  · unfold eightArms
    congr 2
    have e : (((-x : ℝ) : ℂ) - (t : ℂ) * Complex.I) = -Complex.I * ((t : ℂ) - x * Complex.I) := by
      push_cast; linear_combination (-(x : ℂ)) * Complex.I_mul_I
    rw [e, mul_pow]
    have : (-Complex.I) ^ 8 = 1 := by
      calc (-Complex.I) ^ 8 = (Complex.I ^ 2) ^ 4 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num
    rw [this, one_mul]
  · unfold eightArms
    have e : ((t : ℂ) - ((-x : ℝ) : ℂ) * Complex.I)
        = (starRingEnd ℂ) ((t : ℂ) - x * Complex.I) := by simp
    rw [e, ← map_pow, ← map_inv₀, Complex.conj_re]
  · unfold eightArms
    have e : (((t : ℂ) - ((0 : ℝ) : ℂ) * Complex.I) ^ 8)⁻¹ = (((t ^ 8)⁻¹ : ℝ) : ℂ) := by
      push_cast; simp
    rw [e, Complex.ofReal_re, Real.rpow_neg ht.le]
    norm_cast
  · unfold eightArms
    have e : ((Real.cos (Real.pi / 8) : ℝ) : ℂ) - ((Real.sin (Real.pi / 8) : ℝ) : ℂ) * Complex.I
        = Complex.exp (((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    have e8 : ((8 : ℕ) : ℂ) * (((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I)
        = -(Real.pi * Complex.I) := by push_cast; ring
    rw [e, ← Complex.exp_nat_mul, e8, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

end Edge

end

end Aperanton.SecondMirror4D
