/-
  Aperanton/TimeFollowsFromSpace4D.lean

  TIME FOLLOWS FROM SPACE, AND THE SECOND HALF OF GRAVITY FROM THE FIRST.

  III's theorem `einstein_commutes_hodgeE_iff` has the bend of a four-space in three blocks: `A` for
  the planes that have time in them, `B` for the planes of space, `C` for the one against the other.
  It says that the two SU(2) halves agree just when `A = B` and `C` is symmetric. This module reads
  that as a law of time, and draws from it what can be drawn:

    1. `second_half_of_first`, `halves_of_first`: the second half is in the first.
    2. `halves_agree_iff_ten_ways`: that space has one bend whichever way time points is the same as
       that the halves agree; and ten ways are enough. `time_of_one_turn`: ONE way is enough, in a
       world whose axes may be exchanged and turned by III's one turn, of cosine 3/5 and sine 4/5,
       which is what `o4_invariant_of_one_turn_at_short_separations` asks of the wave.
    3. `time_from_space`, `time_from_space_real`: with matter in it, time is bent as the space
       across from it, less a half of k (rho + p). So a push pulls as well: with rho + 3 p.
       `star_law`, `nothing_is_lost`: how a star is drawn, and that nothing of what falls in is
       lost.
    4. `round_and_at_rest`, `hole_and_its_clocks`: what is round and at rest has one form left to
       it, g = 1 - 2 M / r - L r^2 / 3, and clocks that go as the root of that: time is slowed by
       just as much as length is stretched. `halves_fit`, `strength_of_half`,
       `hole_from_the_first_half`: the same from one SU(2) field alone, that is the first half of
       such a world and closes on itself.
    5. `wave_makes_space_and_time`: one SU(2) wave on all the turns, whose amplitude moves, makes
       the space, the time, and with it the other half; and the halves agree. `size_is_real_iff`,
       `other_half_is_the_mirror`, `time_counts_against_space`: real time can begin half way and
       nowhere else, and there the second half is the first one in the mirror.

    6. `no_way_to_reduce`: heat, bending, clocks, rings and the balance of the star have the
       strength of gravity only beside the weight, so it cannot be had from them, however they are
       put together. `strength_is_a_count`: a count gives it. If a star falls shut when it holds n
       smallest parts of the weight m, then G m m / (h c) goes as n to the power -2/3;
       `why_two_thirds`: that is 1 - 1/3, for gravity adds up over all of them, and what they hold
       against it only along each of the three ways of space.

    7. `time_from_light`: the same as 3 from nine rays of light alone, that are drawn together by
       what they go through; the law of space is not put in there. `gravity_from_the_heat_of_edges`:
       and that follows if at every edge the heat that crosses it pays for what it hides, by `eta`
       for each bit of its area; the strength of gravity is then 1 / (4 h eta). This road is
       Jacobson's (1995).

    8. `heat_pays_iff_warm`: that the heat pays need not be put in: it is so for what is warm, and
       only for that. `gravity_from_warm_edges`: so Einstein's equation, with time, follows if every
       edge is warm and what it hides does not change by a small step. `edge_hides_the_flux`,
       `edge_hides_as_its_area`: an edge through III's links hides at least the logarithm of 2 j + 1
       for each flux of spin j that goes through it, for the frame at a cut is free (Gauss' law, and
       Schur's lemma as III has it): so what it hides grows with its area, and is never less than
       nothing. `wave_edge_hides`: that for the turns SU(2) themselves, with flux of spin one half
       or none. `gravity_draws`, `lattice_no_finer`: so gravity that comes in this way draws, is no
       stronger than that allows, and sets how fine the lattice can be.

    9. `edge_is_warm`: why an edge is warm. Where all looks the same from every side, once round an
       edge is as if nothing had been done, and what is as before after a full turn is as warm as 1
       / 2 pi, or h a / 2 pi for one who goes faster and faster by `a`.
       `gravity_from_the_full_turn`: the whole road in one theorem: from the full turn, and that
       what is hidden does not change by a small step, Einstein's equation, and time. One number is
       left to be told, how much each bit of an edge hides. `hole_pays`: and the hole does as every
       small edge does: it is as warm as h / (8 pi G M), it hides 4 pi G M M / h, and what falls in
       pays for that.

   10. `no_way_is_special`, `only_one_law`, `the_law_is_einsteins`: a lattice that can bend has only
       one law for its large bends. A rule that tells from the bend how much there is, twice as much
       from twice the bend, and the same after every quarter turn of the lattice, has two numbers in
       it; and if nothing is ever lost, however the world may move, one of them is nought. What is
       left is the law of space, and with it Einstein's equation, but for one number: how stiff
       space is, 1 / (8 pi G).

   11. `mass_is_light_that_crosses`, `one_way_weighs_nothing`, `from_all_sides_weighs_all`: many
       rays weigh together by how much their ways differ, two and two. Light that all goes one way
       weighs nothing, however much there is of it; light that comes from all sides weighs all that
       it is. `no_one_sees_less`, `one_way_is_as_red_as_one_likes`: what it weighs is so for all who
       look on, and its tone is not: so there can be too much of it in too small a place only where
       light crosses light.

   12. `stiffness_is_what_is_hidden`: to open an edge from once round to n times costs - log tr rho
       ^ n, and from n = 1 on that grows by just what the edge hides, whatever the wave is. So if a
       bend is made of the turns themselves, and pieces that are cut fit together again, the
       stiffness of space against it and what the edge hides are one number.

   13. `spaceOfKnowing`: a crowd is a space. If it is told how much any two of it know of each
       other, all each of itself and never more, as much the one of the other as the other of it,
       and through a third at least what that one passes on, then less knowing is a distance: where
       things are can be read off from who knows whom. `known_through`: along any one way III's wave
       has just that. `gap_is_the_ruler`: and what is no longer known grows there by the gap for
       each step, so the unit by which the wave measures its own space is one over the gap.

   14. `whole_is_no_easier`: what hangs together goes through a wall no more easily than all its
       parts one after the other: their odds are multiplied, so whatever is added makes it harder.
       `redundant_cannot_tunnel`, `it_adds_up`: and every wave that has gone by, and can tell here
       from there, takes its share of what is left of the way over, until that is less than any
       number there is. `in_step_passes`: what no wave can tell apart loses nothing by that, however
       many there are. So it is not the many that stays where it is, but the many that is told
       apart. (With friction in place of the waves this is Caldeira's and Leggett's, 1981.)
       `far_is_what_stops`: and that is 13 again: what makes it far from here to there, and what
       keeps one from going over, are one number.

   15. `memory_is_hidden`: what a box still remembers from its one end to the other, that is III's
       doubling defect 2 log Z(t) - log Z(2 t), is no more than its entropy, and no less than that
       of the box twice as high: the two run out together, or neither does. `light_never_runs_out`,
       `light_keeps_some`: where each wave costs the less the bigger the box is, as with light, it
       is the same in every box, and more than nothing. `with_a_gap_it_runs_out`: where each costs
       `m` or more for every step, it goes to nothing as the box is made higher. That colour has
       such an `m`, at every coupling, is not proved here: it is the question itself.

   16. The first meeting. `one_flow_shows_nothing`: what one flow of time tells alone is nothing,
       for no one can tell where in its turn a wave is. `forth_times_back_shows`: the least that
       shows is a flow forth times a flow back. `forth_meets_back`, `it_is_somewhere`: how likely a
       thing is anywhere on its way is the flow that comes forth from where it set out times the
       flow that comes back from where it ends (Schroedinger 1931). `meeting_is_a_square`,
       `forth_look_and_back`: and where the way back is the way forth in the mirror, as in III's
       step of time, that is a square, never less than nothing: Born's rule.

   17. The food chain. `closed_does_not_show`: what holds a thing together, and closes, is not seen
       from outside. `trip_is_a_square`, `pull_is_all_the_trips`: but it stirs what is next to it,
       and the stir goes out and comes back, and meets itself: a square again, as in 16. So
       `still_it_pulls`: what is closed is drawn all the same (as London had it for atoms, 1930);
       and `no_more_than_the_square_over_the_gap`. `food_chain`: and so on, rung over rung: on each
       the whole is less than its parts, and what was won below is kept. `weight_wins_in_the_end`:
       only weight never closes, so at the top there is gravity.

   18. Why colour forgets, on the hierarchy (Migdal 1975, Kadanoff 1976), where a block of the side
       `b` is `b^(d-2)` sheets of `b^2` squares. `sphere_has_less_room`: the turns of colour by one
       angle have less room for their axis than flat turns would, sin phi <= phi exp(- phi^2 / 6).
       `colour_sheets_spread`, `light_sheets_only_stiffen`: so sheets of colour on each other are
       wider than their stiffness makes them, a sixth for each sheet after the first, and sheets of
       light are not. `colour_falls_in_four`, `colour_comes_under_every_floor`, `light_never_moves`,
       `colour_rises_in_five`: by the rule of the zoom to this order, in four dimensions colour's
       dial falls by (1 - 1/b^2) / 6 at every zoom, an eighth for b = 2, whatever it was; light's
       stays; in five dimensions colour's rises. `grid_from_hierarchy`: a box remembers no more than
       the hierarchy and half of what its blocks tell each other sideways, added up.

  What is taken and not proved: for 3, that the space across from every way of time is bent by as
  much as there is in it, `k` times over. By 10 that is no law of its own: it follows if what there
  is is told by the bend itself and not by its powers (which are as much smaller as the lattice's
  step is against the bend), by one rule for all who look on, and nothing is lost. How strong it is,
  `k`, is measured, and does not follow from anything here. For `star_law`, what the planes of an
  evenly full closed world are bent by. For 7, that an edge is warm for one who goes faster and
  faster (Unruh 1976). For 9 that is not taken, but that once round an edge all is as before, for
  the wave's own state and not only near by (Bisognano and Wichmann 1975 have it for fields in the
  open; III has it at short separations); that what goes over an edge brings the heat a (rho + p);
  that what is hidden is the most that can be, so that no small step changes it (Jacobson 2015); and
  that each bit of an edge hides the same `eta`. Here it is proved to hide at least the flux, but
  not how much it is in all. That number is what the strength of gravity is. For 17, that on each
  rung things close, and that there is a gap there: for the lowest rung that is the question of 15,
  which is not proved here. Where a pull that has not closed yet comes in, as the electric one does
  at the atom and gravity does at the star, it does so by itself, and not as what is left over from
  the rung below. For 18, that squares in a row add their widths, as heat does on the sphere of the
  turns, and the weights to the first order near the turn that does nothing. With Wilson's own
  weights the statement for the hierarchy is Ito's (1985) and Mueller's and Schiemann's (1985,
  1988), light among them: on the hierarchy light forgets too, far more slowly, and on the grid it
  does not (Guth 1980, Froehlich and Spencer 1982). So the hierarchy is not the grid. III's
  `swapDefect4D_le_convLog_of_le_moveCurv` sets the one against the other, up to half the curvature
  along the move; no bound of that curvature is proved, here or there. THAT IS THE OPEN STEP, and
  cold boxes at unbounded couplings are not proved in this module.
  Of what is proved, that the halves agree just when a space is as Einstein has it
  is Singer's and Thorpe's (1969), and that an empty round space at rest is the hole is
  Schwarzschild's (1916) and Birkhoff's (1923).

  ENTERED ON THE FAST PATH (the order of 2026-12-22): the module is built in the library and its
  line stands in the root file, without its probe and its forged claim for now. PROBE AND FORGED
  CLAIM OWED: the probe (`#print axioms`) and the forged claim of this module were not run.

  The field it works towards: the cold boxes at unbounded couplings, the statement `UnboundedCold`
  of the module `UnboundedColdCouplings4D` for the reading `swapDefect4D`. Section 15 holds that
  reading in the form of the levels of a box, `left`, between the entropy of the box at its height
  and at twice its height; sections 8, 9, 11 and 12 hold what an edge hides, the full turn, the
  weight of crossing light and the stiffness, on finite matrices and finite sums. No statement of
  this module names `swapDefect4D`.

  The lines were set again at 100 characters and five linter options were added below; no
  statement and no proof was changed.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import Aperanton.NympheusisUnification

set_option linter.style.header false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.style.maxHeartbeats false

namespace Aperanton.TimeFromSpace

open Matrix BigOperators Aperanton.Nympheusis

/-! ## 1. The second half is in the first -/

section Halves
variable {R : Type*} [CommRing R]

theorem hodgeE_transpose : (hodgeE R).transpose = hodgeE R := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hodgeE, Matrix.transpose_apply]

/-- `(1 - ⋆) K (1 + ⋆) = 0` says that the bend of the first half stays in the three planes of the
first half. For a bend that is symmetric in its pairs the second half does the same then: the one
statement is the other, read across. -/
theorem second_half_of_first (K : Matrix (Fin 6) (Fin 6) R) (hK : K.transpose = K) :
    (1 - hodgeE R) * K * (1 + hodgeE R) = 0 ↔ (1 + hodgeE R) * K * (1 - hodgeE R) = 0 := by
  have t₁ : ((1 - hodgeE R) * K * (1 + hodgeE R)).transpose = (1 + hodgeE R) * K * (1 - hodgeE R) :=
      by
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_add,
        Matrix.transpose_one,
      hodgeE_transpose, hK, Matrix.mul_assoc]
  constructor
  · intro h; rw [← t₁, h, Matrix.transpose_zero]
  · intro h; rw [← Matrix.transpose_transpose ((1 - hodgeE R) * K * (1 + hodgeE R)), t₁, h,
      Matrix.transpose_zero]

end Halves

/-- ... and so the first half alone is all of it: it closes on itself just when the two halves
agree. -/
theorem halves_of_first (K : Matrix (Fin 6) (Fin 6) ℝ) (hK : K.transpose = K) :
    (1 - hodgeE ℝ) * K * (1 + hodgeE ℝ) = 0 ↔ K * hodgeE ℝ = hodgeE ℝ * K := by
  have sq := hodgeE_sq ℝ
  constructor
  · intro h
    have h' := (second_half_of_first K hK).1 h
    have e₁ : K + K * hodgeE ℝ - hodgeE ℝ * K - hodgeE ℝ * K * hodgeE ℝ = 0 := by
      rw [← h]; noncomm_ring
    have e₂ : K - K * hodgeE ℝ + hodgeE ℝ * K - hodgeE ℝ * K * hodgeE ℝ = 0 := by
      rw [← h']; noncomm_ring
    have e₃ : (2 : ℝ) • (K * hodgeE ℝ - hodgeE ℝ * K) = 0 := by
      rw [two_smul]
      calc K * hodgeE ℝ - hodgeE ℝ * K + (K * hodgeE ℝ - hodgeE ℝ * K)
          = (K + K * hodgeE ℝ - hodgeE ℝ * K - hodgeE ℝ * K * hodgeE ℝ)
            - (K - K * hodgeE ℝ + hodgeE ℝ * K - hodgeE ℝ * K * hodgeE ℝ) := by abel
        _ = 0 := by rw [e₁, e₂, sub_zero]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e₃).resolve_left two_ne_zero)
  · intro h
    calc (1 - hodgeE ℝ) * K * (1 + hodgeE ℝ)
        = K + K * hodgeE ℝ - hodgeE ℝ * K - hodgeE ℝ * (K * hodgeE ℝ) := by noncomm_ring
      _ = 0 := by rw [h, ← Matrix.mul_assoc, sq, Matrix.one_mul]; abel

/-! ## 2. One space whichever way time points -/

section Ways
variable {R : Type*} [CommRing R]

/-- The plane `u ∧ v` of two directions, in III's order of the planes `(01, 02, 03, 23, 31, 12)`. -/
def plane (u v : Fin 4 → R) : Fin 6 → R :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
    u 2 * v 3 - u 3 * v 2, u 3 * v 1 - u 1 * v 3, u 1 * v 2 - u 2 * v 1]

/-- How much such a plane is bent. -/
def bend (K : Matrix (Fin 6) (Fin 6) R) (w : Fin 6 → R) : R := w ⬝ᵥ K.mulVec w

/-- How much the space is bent that lies across from the direction `u`: the three planes together
that do not hold `u`. If time points along `u`, that is what one finds who measures space alone. -/
def spaceAcross (K : Matrix (Fin 6) (Fin 6) R) (u : Fin 4 → R) : R :=
  ∑ a : Fin 4, bend K ((hodgeE R).mulVec (plane u (Pi.single a 1)))

theorem spaceAcross_curvBlock (A B C : Matrix (Fin 3) (Fin 3) R) (u : Fin 4 → R) :
    spaceAcross (curvBlock A B C) u =
      (B 0 0 + B 1 1 + B 2 2) * u 0 ^ 2 + (A 1 1 + A 2 2 + B 0 0) * u 1 ^ 2
      + (A 0 0 + A 2 2 + B 1 1) * u 2 ^ 2 + (A 0 0 + A 1 1 + B 2 2) * u 3 ^ 2
      - 2 * (C 1 2 - C 2 1) * (u 0 * u 1) + 2 * (C 0 2 - C 2 0) * (u 0 * u 2) - 2 * (C 0 1 - C 1 0)
          * (u 0 * u 3)
      + (B 0 1 + B 1 0 - A 0 1 - A 1 0) * (u 1 * u 2) + (B 0 2 + B 2 0 - A 0 2 - A 2 0) *
          (u 1 * u 3)
      + (B 1 2 + B 2 1 - A 1 2 - A 2 1) * (u 2 * u 3) := by
  simp [spaceAcross, bend, plane, curvBlock, hodgeE, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.single_apply]
  ring

end Ways

/-- The ten ways that are enough: the four axes, and the six that one turn of cosine 3/5 and sine
4/5 makes of two of them. -/
noncomputable def way : Fin 10 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
    ![3 / 5, 4 / 5, 0, 0], ![3 / 5, 0, 4 / 5, 0], ![3 / 5, 0, 0, 4 / 5],
    ![0, 3 / 5, 4 / 5, 0], ![0, 3 / 5, 0, 4 / 5], ![0, 0, 3 / 5, 4 / 5]]

theorem way_unit (n : Fin 10) : way n ⬝ᵥ way n = 1 := by
  fin_cases n <;> norm_num [way, dotProduct, Fin.sum_univ_succ]

private theorem symm_entries {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A.transpose = A) :
    A 1 0 = A 0 1 ∧ A 2 0 = A 0 2 ∧ A 2 1 = A 1 2 :=
  ⟨congr_fun (congr_fun h 0) 1, congr_fun (congr_fun h 0) 2, congr_fun (congr_fun h 1) 2⟩

/-- **TIME FROM SPACE.** There is matter `ρ` that pushes with `p`, and `k` is how strongly space is
bent by it. If the space across from time is bent by as much as there is in it, and that is so for
each of the ten ways in which time may point, then nothing is left open about time: it is bent as
the space across from it is, less a half of `k (ρ + p)`; and all of it together pulls with `ρ + 3
p`. -/
theorem time_from_space {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) {k ρ p : ℝ}
    (law : ∀ n, spaceAcross (curvBlock A B C) (way n) =
      k * (ρ * way n 0 ^ 2 - p * (way n 1 ^ 2 + way n 2 ^ 2 + way n 3 ^ 2))) :
    A = B - (k / 2 * (ρ + p)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ C = C.transpose ∧
      A.trace = -(k / 2) * (ρ + 3 * p) ∧ B.trace = k * ρ := by
  obtain ⟨a₁, a₂, a₃⟩ := symm_entries hA
  obtain ⟨b₁, b₂, b₃⟩ := symm_entries hB
  simp only [spaceAcross_curvBlock] at law
  have l0 := law 0; have l1 := law 1; have l2 := law 2; have l3 := law 3; have l4 := law 4
  have l5 := law 5; have l6 := law 6; have l7 := law 7; have l8 := law 8; have l9 := law 9
  simp [way] at l0 l1 l2 l3 l4 l5 l6 l7 l8 l9
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · simp [Matrix.trace, Fin.sum_univ_succ]; linarith
  · simp [Matrix.trace, Fin.sum_univ_succ]; linarith

/-- ... and then the law holds whichever way time points, not in ten ways alone. -/
theorem spaceAcross_every_way {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) {k ρ p : ℝ}
    (law : ∀ n, spaceAcross (curvBlock A B C) (way n) =
      k * (ρ * way n 0 ^ 2 - p * (way n 1 ^ 2 + way n 2 ^ 2 + way n 3 ^ 2))) (u : Fin 4 → ℝ) :
    spaceAcross (curvBlock A B C) u = k * (ρ * u 0 ^ 2 - p * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2)) := by
  obtain ⟨hAB, hC, hAt, hBt⟩ := time_from_space hA hB law
  obtain ⟨b₁, b₂, b₃⟩ := symm_entries hB
  have c01 : C 0 1 = C 1 0 := congr_fun (congr_fun hC 0) 1
  have c02 : C 0 2 = C 2 0 := congr_fun (congr_fun hC 0) 2
  have c12 : C 1 2 = C 2 1 := congr_fun (congr_fun hC 1) 2
  have e : ∀ i j, A i j = B i j - (k / 2 * (ρ + p)) * (if i = j then 1 else 0) := by
    intro i j; rw [hAB]; simp [Matrix.one_apply]
  have hBt' : B 0 0 + B 1 1 + B 2 2 = k * ρ := by
    rw [← hBt]; simp [Matrix.trace, Fin.sum_univ_succ]; ring
  rw [spaceAcross_curvBlock]
  simp only [e, c01, c02, c12, b₁, b₂, b₃]
  norm_num [Fin.ext_iff]
  linear_combination (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) * hBt'

/-- **SPACE CHECKS OUT WHICHEVER WAY TIME POINTS, JUST WHEN THE TWO HALVES AGREE.** With nothing in
it but what is the same all over, `L`: that the space across from each of the ten ways has the bend
`L` is III's condition on the two halves [`einstein_commutes_hodgeE_iff`], and that all of space has
that bend. -/
theorem halves_agree_iff_ten_ways {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) (L : ℝ) :
    (∀ n, spaceAcross (curvBlock A B C) (way n) = L) ↔
      curvBlock A B C * hodgeE ℝ = hodgeE ℝ * curvBlock A B C ∧ B.trace = L := by
  rw [einstein_commutes_hodgeE_iff]
  constructor
  · intro h
    have law : ∀ n, spaceAcross (curvBlock A B C) (way n) =
        1 * (L * way n 0 ^ 2 - (-L) * (way n 1 ^ 2 + way n 2 ^ 2 + way n 3 ^ 2)) := by
      intro n
      have u := way_unit n
      simp only [dotProduct, Fin.sum_univ_succ, Fin.isValue] at u
      simp at u
      rw [h n]
      linear_combination (-L) * u
    obtain ⟨h₁, h₂, -, h₄⟩ := time_from_space hA hB law
    refine ⟨⟨?_, h₂⟩, by simpa using h₄⟩
    rw [h₁]; simp
  · rintro ⟨⟨hAB, hC⟩, hL⟩ n
    have u := way_unit n
    simp only [dotProduct, Fin.sum_univ_succ, Fin.isValue] at u
    simp at u
    obtain ⟨b₁, b₂, b₃⟩ := symm_entries hB
    have c01 : C 0 1 = C 1 0 := congr_fun (congr_fun hC 0) 1
    have c02 : C 0 2 = C 2 0 := congr_fun (congr_fun hC 0) 2
    have c12 : C 1 2 = C 2 1 := congr_fun (congr_fun hC 1) 2
    have hL' : B 0 0 + B 1 1 + B 2 2 = L := by
      rw [← hL]; simp [Matrix.trace, Fin.sum_univ_succ]; ring
    rw [spaceAcross_curvBlock, hAB, c01, c02, c12, b₁, b₂, b₃]
    linear_combination (way n 0 ^ 2 + way n 1 ^ 2 + way n 2 ^ 2 + way n 3 ^ 2) * hL' + L * u

/-- So where nothing is, each plane that has time in it is bent as the plane of space across from
it. -/
theorem time_is_bent_as_the_space_across {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) {L : ℝ}
    (h : ∀ n, spaceAcross (curvBlock A B C) (way n) = L) : A = B :=
  ((einstein_commutes_hodgeE_iff A B C).1 ((halves_agree_iff_ten_ways hA hB L).1 h).1).1

/-! ## One way of time is enough, and one turn -/

/-- The two axes that span each of III's six planes. -/
def one₂ : Fin 6 → Fin 4 := ![0, 0, 0, 2, 3, 1]
def other₂ : Fin 6 → Fin 4 := ![1, 2, 3, 3, 1, 2]

/-- How a turn of the four directions carries the planes. -/
def planes (T : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun m n => plane (fun a => T a (one₂ n)) (fun a => T a (other₂ n)) m

/-- The same bend, told by axes that are turned so. -/
def turned (T : Matrix (Fin 4) (Fin 4) ℝ) (K : Matrix (Fin 6) (Fin 6) ℝ) : Matrix (Fin 6) (Fin 6) ℝ
    :=
  (planes T).transpose * K * planes T

theorem planes_plane (T : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ) :
    (planes T).mulVec (plane u v) = plane (T.mulVec u) (T.mulVec v) := by
  ext m
  fin_cases m <;> simp [planes, plane, one₂, other₂, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

theorem bend_turned (T : Matrix (Fin 4) (Fin 4) ℝ) (K : Matrix (Fin 6) (Fin 6) ℝ) (w : Fin 6 → ℝ) :
    bend (turned T K) w = bend K ((planes T).mulVec w) := by
  simp only [bend, turned]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]

/-- Where a turn keeps lengths, and takes the plane across from a plane to the one across from where
that goes, or to that the other way round, the space across is carried with the direction. -/
theorem spaceAcross_turned {T : Matrix (Fin 4) (Fin 4) ℝ} (hT : T * T.transpose = 1) {s : ℝ}
    (hs : s * s = 1)
    (hstar : planes T * hodgeE ℝ = s • (hodgeE ℝ * planes T)) (K : Matrix (Fin 6) (Fin 6) ℝ)
        (u : Fin 4 → ℝ) :
    spaceAcross (turned T K) u = spaceAcross K (T.mulVec u) := by
  -- What is asked of the direction that a plane is spanned with is a form of two of them.
  set F : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun b c =>
    (hodgeE ℝ).mulVec (plane (T.mulVec u) (Pi.single b 1)) ⬝ᵥ K.mulVec ((hodgeE ℝ).mulVec
        (plane (T.mulVec u) (Pi.single c 1))) with hF
  have split : ∀ v : Fin 4 → ℝ, plane (T.mulVec u) v = ∑ b, v b • plane (T.mulVec u) (Pi.single b 1)
      := by
    intro v
    ext m
    fin_cases m <;> simp [plane, Fin.sum_univ_succ, Pi.single_apply] <;> ring
  have form : ∀ v : Fin 4 → ℝ, bend K ((hodgeE ℝ).mulVec (plane (T.mulVec u) v)) = ∑ b, ∑ c, v b * F
      b c * v c := by
    intro v
    rw [split v, bend]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hF, Matrix.of_apply]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have left : spaceAcross (turned T K) u = ∑ a, bend K ((hodgeE ℝ).mulVec
      (plane (T.mulVec u) (T.mulVec (Pi.single a 1)))) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [bend_turned, Matrix.mulVec_mulVec, hstar, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        planes_plane]
    simp only [bend, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, hs, one_mul]
  have T' : ∀ b c, ∑ a, T b a * T c a = if b = c then 1 else 0 := by
    intro b c
    have := congr_fun (congr_fun hT b) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [left]
  have right : spaceAcross K (T.mulVec u) = ∑ b, F b b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [bend, hF]
  rw [right]
  calc ∑ a, bend K ((hodgeE ℝ).mulVec (plane (T.mulVec u) (T.mulVec (Pi.single a 1))))
      = ∑ a, ∑ b, ∑ c, T b a * F b c * T c a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [form]
        simp [Matrix.mulVec_single]
    _ = ∑ b, ∑ c, F b c * ∑ a, T b a * T c a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = ∑ b, F b b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [T']

/-- The exchanges of an axis with the next. -/
def swaps (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0,
      0, 1],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]] i

/-- III's one turn: of cosine 3/5 and sine 4/5, in the plane of the first two axes. -/
noncomputable def oneTurn : Matrix (Fin 4) (Fin 4) ℝ := !![3 / 5, -(4 / 5), 0, 0; 4 / 5, 3 / 5, 0,
    0; 0, 0, 1, 0; 0, 0, 0, 1]

set_option maxHeartbeats 1600000 in
theorem spaceAcross_swaps (i : Fin 3) (K : Matrix (Fin 6) (Fin 6) ℝ) (u : Fin 4 → ℝ) :
    spaceAcross (turned (swaps i) K) u = spaceAcross K ((swaps i).mulVec u) := by
  refine spaceAcross_turned (s := -1) ?_ (by norm_num) ?_ K u
  · ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [swaps, Matrix.mul_apply,
        Fin.sum_univ_succ]
  · ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [swaps, planes, plane, one₂, other₂, hodgeE, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
theorem spaceAcross_oneTurn (K : Matrix (Fin 6) (Fin 6) ℝ) (u : Fin 4 → ℝ) :
    spaceAcross (turned oneTurn K) u = spaceAcross K (oneTurn.mulVec u) := by
  refine spaceAcross_turned (s := 1) ?_ (by norm_num) ?_ K u
  · ext a b
    fin_cases a <;> fin_cases b <;> norm_num [oneTurn, Matrix.mul_apply, Fin.sum_univ_succ]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [oneTurn, planes, plane, one₂, other₂, hodgeE, Matrix.mul_apply, Fin.sum_univ_succ]


/-- **ONE WAY OF TIME AND ONE TURN.** A world whose bends are told alike by all the axes, whichever
is exchanged for the next, and by axes that are turned by III's one turn: that is what
`o4_invariant_of_one_turn_at_short_separations` asks of the wave. If in it the space across from the
first axis alone checks out, so that all of it has the bend `L`, then the two halves agree in all of
it: and each plane that has time in it is bent as the plane of space across from it. -/
theorem time_of_one_turn {W : Set (Matrix (Fin 6) (Fin 6) ℝ)} (pairs : ∀ K ∈ W, K.transpose = K)
    (exchanged : ∀ K ∈ W, ∀ i, turned (swaps i) K ∈ W) (one_turn : ∀ K ∈ W, turned oneTurn K ∈ W)
        {L : ℝ}
    (space : ∀ K ∈ W, spaceAcross K ![1, 0, 0, 0] = L) : ∀ K ∈ W, K * hodgeE ℝ = hodgeE ℝ * K := by
  -- What holds for a way of time in all of the world holds for the ways that the exchanges and the
  -- turn make of it.
  have swap : ∀ i (u : Fin 4 → ℝ), (∀ K ∈ W, spaceAcross K u = L) → ∀ K ∈ W, spaceAcross K
      ((swaps i).mulVec u) = L := by
    intro i u h K hK
    rw [← spaceAcross_swaps]
    exact h _ (exchanged K hK i)
  have turn : ∀ (u : Fin 4 → ℝ), (∀ K ∈ W, spaceAcross K u = L) → ∀ K ∈ W, spaceAcross K
      (oneTurn.mulVec u) = L := by
    intro u h K hK
    rw [← spaceAcross_oneTurn]
    exact h _ (one_turn K hK)
  have s0 : ∀ a b c d : ℝ, (swaps 0).mulVec ![a, b, c, d] = ![b, a, c, d] := by
    intro a b c d; ext n; fin_cases n <;> simp [swaps, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have s1 : ∀ a b c d : ℝ, (swaps 1).mulVec ![a, b, c, d] = ![a, c, b, d] := by
    intro a b c d; ext n; fin_cases n <;> simp [swaps, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have s2 : ∀ a b c d : ℝ, (swaps 2).mulVec ![a, b, c, d] = ![a, b, d, c] := by
    intro a b c d; ext n; fin_cases n <;> simp [swaps, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have q0 : oneTurn.mulVec ![1, 0, 0, 0] = ![3 / 5, 4 / 5, 0, 0] := by
    ext n; fin_cases n <;> simp [oneTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have w1 : ∀ K ∈ W, spaceAcross K ![0, 1, 0, 0] = L := by have := swap 0 _ space; rwa [s0] at this
  have w2 : ∀ K ∈ W, spaceAcross K ![0, 0, 1, 0] = L := by have := swap 1 _ w1; rwa [s1] at this
  have w3 : ∀ K ∈ W, spaceAcross K ![0, 0, 0, 1] = L := by have := swap 2 _ w2; rwa [s2] at this
  have w4 : ∀ K ∈ W, spaceAcross K ![3 / 5, 4 / 5, 0, 0] = L := by
    have := turn _ space; rwa [q0] at this
  have w5 : ∀ K ∈ W, spaceAcross K ![3 / 5, 0, 4 / 5, 0] = L := by
    have := swap 1 _ w4; rwa [s1] at this
  have w6 : ∀ K ∈ W, spaceAcross K ![3 / 5, 0, 0, 4 / 5] = L := by
    have := swap 2 _ w5; rwa [s2] at this
  have w7 : ∀ K ∈ W, spaceAcross K ![0, 3 / 5, 4 / 5, 0] = L := by
    have := swap 0 _ w5; rwa [s0] at this
  have w8 : ∀ K ∈ W, spaceAcross K ![0, 3 / 5, 0, 4 / 5] = L := by
    have := swap 0 _ w6; rwa [s0] at this
  have w9 : ∀ K ∈ W, spaceAcross K ![0, 0, 3 / 5, 4 / 5] = L := by
    have := swap 1 _ w8; rwa [s1] at this
  intro K hK
  -- A bend that is symmetric in its pairs is told by III's three blocks.
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => K (Fin.castAdd 3 i) (Fin.castAdd 3 j)
      with hA
  set B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => K (Fin.natAdd 3 i) (Fin.natAdd 3 j) with
      hB
  set C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => K (Fin.castAdd 3 i) (Fin.natAdd 3 j) with
      hC
  have sym : ∀ i j, K i j = K j i := fun i j => (congr_fun (congr_fun (pairs K hK) i) j).symm
  have blocks : K = curvBlock A B C := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [curvBlock, hA, hB, hC, Fin.castAdd, Fin.natAdd,
        Fin.castLE] <;> exact sym _ _
  have sA : A.transpose = A := by ext i j; exact sym _ _
  have sB : B.transpose = B := by ext i j; exact sym _ _
  rw [blocks]
  refine ((halves_agree_iff_ten_ways sA sB L).1 ?_).1
  intro n
  rw [← blocks]
  fin_cases n
  exacts [space K hK, w1 K hK, w2 K hK, w3 K hK, w4 K hK, w5 K hK, w6 K hK, w7 K hK, w8 K hK, w9 K
      hK]

/-! ## 3. The same in real time -/

section Real
variable {R : Type*} [CommRing R]

/-- The bend of a space with real time in it, one index up and one down: what is told of time
against space changes its sign from the one side to the other. -/
def curvBlockL (A B C : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun i j =>
    if h1 : i.val < 3 then
      if h2 : j.val < 3 then A ⟨i.val, h1⟩ ⟨j.val, h2⟩
      else C ⟨i.val, h1⟩ ⟨j.val - 3, by omega⟩
    else
      if h2 : j.val < 3 then -C ⟨j.val, h2⟩ ⟨i.val - 3, by omega⟩
      else B ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩

/-- III's theorem with the star of real time, whose square is -1 [`hodgeL_sq`]: the halves agree
just when time is bent as the space across from it. -/
theorem commutes_hodgeL_iff (A B C : Matrix (Fin 3) (Fin 3) R) :
    curvBlockL A B C * hodgeL R = hodgeL R * curvBlockL A B C ↔ A = B ∧ C = C.transpose := by
  constructor
  · intro h
    have entry : ∀ i j : Fin 6,
        (∑ k : Fin 6, curvBlockL A B C i k * hodgeL R k j) = (∑ k : Fin 6, hodgeL R i k * curvBlockL
            A B C k j) := by
      intro i j
      simpa [Matrix.mul_apply] using congr_fun (congr_fun h i) j
    constructor
    · ext a b
      fin_cases a <;> fin_cases b
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 0 3
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 0 4
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 0 5
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 1 3
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 1 4
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 1 5
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 2 3
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 2 4
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 2 5
    · ext a b
      fin_cases a <;> fin_cases b
      · rfl
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 0 1
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 0 2
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 1 0
      · rfl
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 1 2
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 2 0
      · simpa [curvBlockL, hodgeL, Fin.sum_univ_six] using entry 2 1
      · rfl
  · rintro ⟨rfl, hC⟩
    have h01 : C 0 1 = C 1 0 := congr_fun (congr_fun hC 0) 1
    have h02 : C 0 2 = C 2 0 := congr_fun (congr_fun hC 0) 2
    have h12 : C 1 2 = C 2 1 := congr_fun (congr_fun hC 1) 2
    ext i j
    change (∑ k : Fin 6, curvBlockL A A C i k * hodgeL R k j) = (∑ k : Fin 6, hodgeL R i k *
        curvBlockL A A C k j)
    fin_cases i <;> fin_cases j <;> simp [curvBlockL, hodgeL, Fin.sum_univ_six, h01, h02, h12]

/-- Which sign a direction has in real time, and a plane: what holds time counts less than nothing.
-/
def signs : Fin 4 → R := ![-1, 1, 1, 1]
def signs₂ : Fin 6 → R := ![-1, -1, -1, 1, 1, 1]

/-- How much the space is bent that one finds who goes with the speed that `u` has. -/
def spaceFor (K : Matrix (Fin 6) (Fin 6) R) (u : Fin 4 → R) : R :=
  ∑ a : Fin 4, signs a * ∑ i, (hodgeL R).mulVec (plane u (Pi.single a 1)) i * signs₂ i *
    K.mulVec ((hodgeL R).mulVec (plane u (Pi.single a 1))) i

theorem spaceFor_curvBlockL (A B C : Matrix (Fin 3) (Fin 3) R) (u : Fin 4 → R) :
    spaceFor (curvBlockL A B C) u =
      (B 0 0 + B 1 1 + B 2 2) * u 0 ^ 2 - (A 1 1 + A 2 2 + B 0 0) * u 1 ^ 2
      - (A 0 0 + A 2 2 + B 1 1) * u 2 ^ 2 - (A 0 0 + A 1 1 + B 2 2) * u 3 ^ 2
      - 2 * (C 1 2 - C 2 1) * (u 0 * u 1) + 2 * (C 0 2 - C 2 0) * (u 0 * u 2) - 2 * (C 0 1 - C 1 0)
          * (u 0 * u 3)
      - (B 0 1 + B 1 0 - A 0 1 - A 1 0) * (u 1 * u 2) - (B 0 2 + B 2 0 - A 0 2 - A 2 0) *
          (u 1 * u 3)
      - (B 1 2 + B 2 1 - A 1 2 - A 2 1) * (u 2 * u 3) := by
  simp [spaceFor, signs, signs₂, plane, curvBlockL, hodgeL, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Pi.single_apply]
  ring

end Real

/-- Ten who look on: one at rest, six who go at three fifths of the speed of light along an axis,
there or back, and three who go aslant. -/
noncomputable def looksOn : Fin 10 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![5 / 4, 3 / 4, 0, 0], ![5 / 4, -3 / 4, 0, 0], ![5 / 4, 0, 3 / 4, 0],
      ![5 / 4, 0, -3 / 4, 0],
    ![5 / 4, 0, 0, 3 / 4], ![5 / 4, 0, 0, -3 / 4], ![9 / 7, 4 / 7, 4 / 7, 0],
        ![9 / 7, 4 / 7, 0, 4 / 7], ![9 / 7, 0, 4 / 7, 4 / 7]]

/-- Each of them goes slower than light, by a time of his own that is told in the same measure. -/
theorem looksOn_unit (n : Fin 10) : looksOn n 0 ^ 2 - (looksOn n 1 ^ 2 + looksOn n 2 ^ 2 + looksOn n
    3 ^ 2) = 1 := by
  fin_cases n <;> norm_num [looksOn]

set_option maxHeartbeats 800000 in
/-- **TIME FROM SPACE, IN REAL TIME.** If ten who look on, each at his own speed, find space bent by
as much as there is in it for him, then time is bent as the space across from it, less a half of `k
(ρ + p)`; and what is there pulls with `ρ + 3 p`. -/
theorem time_from_space_real {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) {k ρ p : ℝ}
    (law : ∀ n, spaceFor (curvBlockL A B C) (looksOn n) =
      k * (ρ * looksOn n 0 ^ 2 + p * (looksOn n 1 ^ 2 + looksOn n 2 ^ 2 + looksOn n 3 ^ 2))) :
    A = B - (k / 2 * (ρ + p)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ C = C.transpose ∧
      A.trace = -(k / 2) * (ρ + 3 * p) ∧ B.trace = k * ρ := by
  obtain ⟨a₁, a₂, a₃⟩ := symm_entries hA
  obtain ⟨b₁, b₂, b₃⟩ := symm_entries hB
  simp only [spaceFor_curvBlockL] at law
  have l0 := law 0; have l1 := law 1; have l2 := law 2; have l3 := law 3; have l4 := law 4
  have l5 := law 5; have l6 := law 6; have l7 := law 7; have l8 := law 8; have l9 := law 9
  simp [looksOn] at l0 l1 l2 l3 l4 l5 l6 l7 l8 l9
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · simp [Matrix.trace, Fin.sum_univ_succ]; linarith
  · simp [Matrix.trace, Fin.sum_univ_succ]; linarith

/-- Light pushes with a third of what there is of it, for its stress has no trace: so it pulls twice
as hard as as much matter that does not push. -/
theorem light_pulls_twice {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) {k ρ : ℝ}
    (law : ∀ n, spaceFor (curvBlockL A B C) (looksOn n) =
      k * (ρ * looksOn n 0 ^ 2 + ρ / 3 * (looksOn n 1 ^ 2 + looksOn n 2 ^ 2 + looksOn n 3 ^ 2))) :
    A.trace = 2 * (-(k / 2) * ρ) := by
  rw [(time_from_space_real hA hB law).2.2.1]; ring

/-- **THE STAR.** What is evenly full and stays so is a part of a three-sphere, of such a size `a`;
by its own time that goes by `a₁`, and is drawn by `a₂`. Its planes of time are bent by `a₂ / a`,
and those of space by `(1 + a₁ a₁) / (a a)`. Then the ten who look on tell both: how large it is, by
what it holds; and how it is drawn: by what it holds and three times its push. -/
theorem star_law {a a₁ a₂ k ρ p : ℝ} (a0 : 0 < a)
    (law : ∀ n, spaceFor (curvBlockL ((a₂ / a) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (((1 + a₁ ^ 2) / a ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0) (looksOn n) =
      k * (ρ * looksOn n 0 ^ 2 + p * (looksOn n 1 ^ 2 + looksOn n 2 ^ 2 + looksOn n 3 ^ 2))) :
    a₂ = -(k / 6) * (ρ + 3 * p) * a ∧ 1 + a₁ ^ 2 = k * ρ * a ^ 2 / 3 := by
  obtain ⟨-, -, hA, hB⟩ := time_from_space_real (by simp) (by simp) law
  simp [Matrix.trace_smul, Matrix.trace_one] at hA hB
  constructor
  · field_simp at hA
    linarith
  · field_simp at hB
    linarith

/-- ... and so nothing of what falls in is lost: what there is of it grows by what comes nearer, and
by the work of the push. That is not put in; it follows from the two. -/
theorem nothing_is_lost {a a₁ a₂ ρ ρ₁ p : ℝ → ℝ} {k t : ℝ} (hk : k ≠ 0) (a0 : 0 < a t)
    (ha : HasDerivAt a (a₁ t) t) (ha₁ : HasDerivAt a₁ (a₂ t) t) (hρ : HasDerivAt ρ (ρ₁ t) t)
    (drawn : a₂ t = -(k / 6) * (ρ t + 3 * p t) * a t) (large : ∀ᶠ s in nhds t, 1 + a₁ s ^ 2 = k * ρ
        s * a s ^ 2 / 3) :
    ρ₁ t = -3 * (a₁ t / a t) * (ρ t + p t) := by
  have l : HasDerivAt (fun s => 1 + a₁ s ^ 2) (2 * a₁ t * a₂ t) t := by
    refine ((ha₁.pow 2).const_add 1).congr_deriv ?_
    norm_num
  have r : HasDerivAt (fun s => k * ρ s * a s ^ 2 / 3) ((k * ρ₁ t * a t ^ 2 + k * ρ t *
      (2 * a t * a₁ t)) / 3) t := by
    refine (((hρ.const_mul k).mul (ha.pow 2)).div_const 3).congr_deriv ?_
    norm_num
  have e := (l.congr_of_eventuallyEq (large.mono fun s hs => hs.symm)).unique r
  rw [drawn] at e
  field_simp
  have : k * a t * (ρ₁ t * a t + 3 * a₁ t * (ρ t + p t)) = 0 := by linear_combination (-3) * e
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hk a0.ne')
  · linarith

/-! ## 4. What is round and at rest: the hole, and its clocks -/

/-- How the planes are bent that hold time, where a length straight out is stretched as `1 / √g`,
and a clock goes `N` times as fast as one far off: straight out, and to the two sides. `N₂` is how
`N` changes twice over, by the length itself. -/
noncomputable def timePlanes (g N N₁ N₂ r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-(N₂ / N), -(g * N₁ / (r * N)), -(g * N₁ / (r * N))]

/-- How the planes of space are bent there: the one across from straight out, and the two that hold
that. -/
noncomputable def spacePlanes (g g₁ r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(1 - g) / r ^ 2, -(g₁ / (2 * r)), -(g₁ / (2 * r))]

/-- **TIME IS SLOWED BY AS MUCH AS LENGTH IS STRETCHED.** Where all is round and at rest and the two
halves agree, a clock goes as the root of `g`. -/
theorem clocks_go_as_the_root {g g₁ N N₁ N₂ : ℝ → ℝ} {R₀ : ℝ} (hR : 0 ≤ R₀)
    (hg : ∀ r, R₀ < r → HasDerivAt g (g₁ r) r) (hN : ∀ r, R₀ < r → HasDerivAt N (N₁ r) r)
    (pg : ∀ r, R₀ < r → 0 < g r) (pN : ∀ r, R₀ < r → 0 < N r)
    (halves : ∀ r, R₀ < r → curvBlock (timePlanes (g r) (N r) (N₁ r) (N₂ r) r)
        (spacePlanes (g r) (g₁ r) r) 0 * hodgeE ℝ =
      hodgeE ℝ * curvBlock (timePlanes (g r) (N r) (N₁ r) (N₂ r) r) (spacePlanes (g r) (g₁ r) r) 0)
          :
    ∃ c, 0 < c ∧ ∀ r, R₀ < r → N r = c * Real.sqrt (g r) := by
  have key : ∀ r, R₀ < r → 2 * g r * N₁ r = g₁ r * N r := by
    intro r hr
    have r0 : 0 < r := lt_of_le_of_lt hR hr
    have h := congr_fun (congr_fun ((einstein_commutes_hodgeE_iff _ _ _).1 (halves r hr)).1 1) 1
    simp [timePlanes, spacePlanes] at h
    have := (pN r hr).ne'
    field_simp at h
    linarith
  have hq : ∀ r ∈ Set.Ioi R₀, HasDerivAt (fun r => N r / Real.sqrt (g r)) 0 r := by
    intro r hr
    have p := pg r hr
    have s : 0 < Real.sqrt (g r) := Real.sqrt_pos.2 p
    have d := (hN r hr).div ((hg r hr).sqrt p.ne') s.ne'
    convert d using 1
    have e : Real.sqrt (g r) * Real.sqrt (g r) = g r := Real.mul_self_sqrt p.le
    field_simp
    have k := key r hr
    have e2 : Real.sqrt (g r) ^ 2 = g r := by rw [sq, e]
    rw [e2]
    linarith
  have const : ∀ r, R₀ < r → N r / Real.sqrt (g r) = N (R₀ + 1) / Real.sqrt (g (R₀ + 1)) := by
    intro r hr
    exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (fun x hx => (hq x hx).differentiableAt.differentiableWithinAt) (fun x hx =>
          (hq x hx).deriv) hr
      (show R₀ < R₀ + 1 by linarith)
  have h1 : R₀ < R₀ + 1 := by linarith
  refine ⟨N (R₀ + 1) / Real.sqrt (g (R₀ + 1)), div_pos (pN _ h1) (Real.sqrt_pos.2 (pg _ h1)), ?_⟩
  intro r hr
  rw [← const r hr, div_mul_cancel₀ _ (Real.sqrt_pos.2 (pg r hr)).ne']

/-- **WHAT IS ROUND AND AT REST.** The two halves leave it one form: a length straight out is
stretched by one over the root of `g = 1 - 2 M / r - L r r / 3`, and a clock goes as that root. No
law of time is put in, and none of space: that the halves agree is all. -/
theorem round_and_at_rest {g g₁ N N₁ N₁₁ : ℝ → ℝ} {R₀ : ℝ} (hR : 0 ≤ R₀)
    (hg : ∀ r, R₀ < r → HasDerivAt g (g₁ r) r) (hN : ∀ r, R₀ < r → HasDerivAt N (N₁ r) r)
    (hN₁ : ∀ r, R₀ < r → HasDerivAt N₁ (N₁₁ r) r)
    (pg : ∀ r, R₀ < r → 0 < g r) (pN : ∀ r, R₀ < r → 0 < N r)
    (halves : ∀ r, R₀ < r →
      curvBlock (timePlanes (g r) (N r) (N₁ r) (g r * N₁₁ r + g₁ r / 2 * N₁ r) r)
          (spacePlanes (g r) (g₁ r) r) 0 * hodgeE ℝ =
        hodgeE ℝ * curvBlock (timePlanes (g r) (N r) (N₁ r) (g r * N₁₁ r + g₁ r / 2 * N₁ r) r)
            (spacePlanes (g r) (g₁ r) r) 0) :
    ∃ M L c : ℝ, 0 < c ∧ ∀ r, R₀ < r → g r = 1 - 2 * M / r - L * r ^ 2 / 3 ∧ N r = c * Real.sqrt
        (g r) := by
  obtain ⟨c, hc, clocks⟩ := clocks_go_as_the_root hR hg hN pg pN halves
  -- The two sides of the planes: straight out, and to the side.
  have aside : ∀ r, R₀ < r → g₁ r = 2 * g r * N₁ r / N r := by
    intro r hr
    have r0 : 0 < r := lt_of_le_of_lt hR hr
    have h := congr_fun (congr_fun ((einstein_commutes_hodgeE_iff _ _ _).1 (halves r hr)).1 1) 1
    simp [timePlanes, spacePlanes] at h
    have n0 := (pN r hr).ne'
    field_simp at h
    field_simp
    linarith
  have out : ∀ r, R₀ < r → g r * N₁₁ r + g₁ r / 2 * N₁ r = N r * (g r - 1) / r ^ 2 := by
    intro r hr
    have r0 : 0 < r := lt_of_le_of_lt hR hr
    have h := congr_fun (congr_fun ((einstein_commutes_hodgeE_iff _ _ _).1 (halves r hr)).1 0) 0
    simp [timePlanes, spacePlanes] at h
    have n0 := (pN r hr).ne'
    field_simp at h
    field_simp
    linarith
  -- So g changes twice over by 2 (g - 1) / r^2.
  have twice : ∀ r, R₀ < r → HasDerivAt g₁ (2 * (g r - 1) / r ^ 2) r := by
    intro r hr
    have r0 : 0 < r := lt_of_le_of_lt hR hr
    have n0 := (pN r hr).ne'
    have d := (((hg r hr).const_mul 2).mul (hN₁ r hr)).div (hN r hr) n0
    have same : (fun r => 2 * g r * N₁ r / N r) =ᶠ[nhds r] g₁ := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx using (aside x hx).symm
    refine (d.congr_of_eventuallyEq same.symm).congr_deriv ?_
    have o := out r hr
    have a := aside r hr
    simp only [Pi.mul_apply] at *
    rw [a] at o ⊢
    field_simp at o ⊢
    linear_combination o
  -- Two things stay as they are all the way out.
  have one : ∀ r ∈ Set.Ioi R₀, HasDerivAt (fun r => (r * g₁ r + (g r - 1)) / r ^ 2) 0 r := by
    intro r hr
    have r0 : 0 < r := lt_of_le_of_lt hR hr
    have d := ((((hasDerivAt_id r).mul (twice r hr)).add ((hg r hr).sub_const 1)).div
        ((hasDerivAt_id r).pow 2)
      (pow_ne_zero 2 r0.ne'))
    refine d.congr_deriv ?_
    simp only [id, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  have two : ∀ r ∈ Set.Ioi R₀, HasDerivAt (fun r => r * (2 * (g r - 1) - r * g₁ r)) 0 r := by
    intro r hr
    have r0 : 0 < r := lt_of_le_of_lt hR hr
    have d := (hasDerivAt_id r).mul ((((hg r hr).sub_const 1).const_mul 2).sub
        ((hasDerivAt_id r).mul (twice r hr)))
    refine d.congr_deriv ?_
    simp only [id, Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring
  have h1 : R₀ < R₀ + 1 := by linarith
  have stays : ∀ {f : ℝ → ℝ}, (∀ r ∈ Set.Ioi R₀, HasDerivAt f 0 r) → ∀ r, R₀ < r → f r = f (R₀ + 1)
      := by
    intro f hf r hr
    exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi
      (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt) (fun x hx =>
          (hf x hx).deriv) hr h1
  refine ⟨-((R₀ + 1) * (2 * (g (R₀ + 1) - 1) - (R₀ + 1) * g₁ (R₀ + 1))) / 6,
    -(((R₀ + 1) * g₁ (R₀ + 1) + (g (R₀ + 1) - 1)) / (R₀ + 1) ^ 2), c, hc, ?_⟩
  intro r hr
  have r0 : 0 < r := lt_of_le_of_lt hR hr
  refine ⟨?_, clocks r hr⟩
  have e₁ := stays one r hr
  have e₂ := stays two r hr
  rw [← e₁, ← e₂]
  field_simp
  ring

/-- **THE HOLE AND ITS CLOCKS.** If far off lengths and clocks are as they are where nothing is, one
number is left, a length `M`; and near by a clock goes `√(1 - 2 M / r)` times as fast, for a length
straight out is stretched there by one over that. -/
theorem hole_and_its_clocks {g g₁ N N₁ N₁₁ : ℝ → ℝ} {R₀ : ℝ} (hR : 0 ≤ R₀)
    (hg : ∀ r, R₀ < r → HasDerivAt g (g₁ r) r) (hN : ∀ r, R₀ < r → HasDerivAt N (N₁ r) r)
    (hN₁ : ∀ r, R₀ < r → HasDerivAt N₁ (N₁₁ r) r)
    (pg : ∀ r, R₀ < r → 0 < g r) (pN : ∀ r, R₀ < r → 0 < N r)
    (halves : ∀ r, R₀ < r →
      curvBlock (timePlanes (g r) (N r) (N₁ r) (g r * N₁₁ r + g₁ r / 2 * N₁ r) r)
          (spacePlanes (g r) (g₁ r) r) 0 * hodgeE ℝ =
        hodgeE ℝ * curvBlock (timePlanes (g r) (N r) (N₁ r) (g r * N₁₁ r + g₁ r / 2 * N₁ r) r)
            (spacePlanes (g r) (g₁ r) r) 0)
    (far_g : Filter.Tendsto g Filter.atTop (nhds 1)) (far_N : Filter.Tendsto N Filter.atTop
        (nhds 1)) :
    ∃ M : ℝ, ∀ r, R₀ < r → g r = 1 - 2 * M / r ∧ N r = Real.sqrt (1 - 2 * M / r) := by
  obtain ⟨M, L, c, -, form⟩ := round_and_at_rest hR hg hN hN₁ pg pN halves
  have away : ∀ᶠ r : ℝ in Filter.atTop, R₀ < r := Filter.eventually_gt_atTop R₀
  have t₁ : Filter.Tendsto (fun r : ℝ => 2 * M / r) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
  have t₂ : Filter.Tendsto (fun r : ℝ => 3 / r ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop two_ne_zero)
  have hL : L = 0 := by
    have t : Filter.Tendsto (fun r : ℝ => (1 - 2 * M / r - g r) * (3 / r ^ 2)) Filter.atTop
        (nhds ((1 - 0 - 1) * 0)) :=
      ((tendsto_const_nhds.sub t₁).sub far_g).mul t₂
    have same : (fun r : ℝ => (1 - 2 * M / r - g r) * (3 / r ^ 2)) =ᶠ[Filter.atTop] fun _ => L := by
      filter_upwards [away, Filter.eventually_gt_atTop (0 : ℝ)] with r hr r0
      rw [(form r hr).1]
      field_simp
      ring
    have := tendsto_nhds_unique (t.congr' same) tendsto_const_nhds
    linarith
  have hc : c = 1 := by
    have t : Filter.Tendsto (fun r : ℝ => c * Real.sqrt (g r)) Filter.atTop (nhds (c * Real.sqrt 1))
        :=
      ((Real.continuous_sqrt.tendsto 1).comp far_g).const_mul c
    have same : (fun r : ℝ => c * Real.sqrt (g r)) =ᶠ[Filter.atTop] N := by
      filter_upwards [away] with r hr using ((form r hr).2).symm
    have := tendsto_nhds_unique (t.congr' same) far_N
    simpa using this
  refine ⟨M, fun r hr => ?_⟩
  have e : g r = 1 - 2 * M / r := by rw [(form r hr).1, hL]; ring
  exact ⟨e, by rw [(form r hr).2, hc, one_mul, e]⟩

/-- And the bend of that is III's: -2 straight out for each 1 to the two sides, so many times `M /
r^3` [`schwarzschildWeyl`]. -/
theorem hole_bend {M r : ℝ} (r0 : 0 < r) :
    spacePlanes (1 - 2 * M / r) (2 * M / r ^ 2) r = -(M / r ^ 3) • schwarzschildWeyl.map
        (Int.cast : ℤ → ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spacePlanes, schwarzschildWeyl] <;> field_simp

/-- One who goes round on a ring has a clock that is slower still, for he moves: `√(1 - 3 M / r)`,
which stands still where light goes round. -/
theorem clock_on_a_ring {M r : ℝ} (r0 : 0 < r) (h : 2 * M < r) :
    Real.sqrt (1 - 2 * M / r) * Real.sqrt (1 - M / r / (1 - 2 * M / r)) = Real.sqrt (1 - 3 * M / r)
        := by
  have p : 0 < 1 - 2 * M / r := by rw [sub_pos, div_lt_one r0]; exact h
  rw [← Real.sqrt_mul p.le]
  congr 1
  field_simp
  ring

/-! ## The first half as an SU(2) field: from the lengths and clocks themselves -/

/-- How a thing changes along one of the four coordinates: time, how far out, and the two angles. -/
noncomputable def along (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun s => f (Function.update x μ s)) (x μ)

/-- The strength of an SU(2) field: how it turns from place to place, and how its three parts act on
one another. -/
noncomputable def strength (A : Fin 3 → Fin 4 → (Fin 4 → ℝ) → ℝ) (i : Fin 3) (μ ν : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  along μ (A i ν) x - along ν (A i μ) x - (A (i + 1) μ x * A (i + 2) ν x - A (i + 1) ν x * A (i + 2)
      μ x)

/-- What a world that is round and at rest measures with, along each coordinate: a clock `N`, a
length straight out `1 / h`, and the two ways round. -/
noncomputable def measures (h N : ℝ → ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun x => N (x 1) * 1, fun x => 1 / h (x 1) * 1, fun x => x 1 * 1, fun x => x 1 * Real.sin (x 2)]

/-- The two halves of what turns there, each an SU(2) field: the first for `s = 1`, the second for
`s = -1`. `N₁` is how `N` changes on the way out. -/
noncomputable def half (s : ℝ) (h N₁ : ℝ → ℝ) : Fin 3 → Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![![fun x => s * (h (x 1) * N₁ (x 1)) * 1, fun _ => 0, fun _ => 0, fun x => -1 * Real.cos (x 2)],
    ![fun _ => 0, fun _ => 0, fun _ => 0, fun x => h (x 1) * Real.sin (x 2)],
    ![fun _ => 0, fun _ => 0, fun x => -h (x 1) * 1, fun _ => 0]]

theorem along_zero (μ : Fin 4) (x : Fin 4 → ℝ) : along μ (fun _ => 0) x = 0 := by simp [along]

theorem along_out {p q : ℝ → ℝ} {p' : ℝ} {x : Fin 4 → ℝ} (hp : HasDerivAt p p' (x 1)) :
    along 1 (fun x => p (x 1) * q (x 2)) x = p' * q (x 2) := by
  have e : (fun s => p (Function.update x 1 s 1) * q (Function.update x 1 s 2)) = fun s => p s * q
      (x 2) := by
    funext s; simp
  simp only [along]
  rw [e]
  exact (hp.mul_const _).deriv

theorem along_down {p q : ℝ → ℝ} {q' : ℝ} {x : Fin 4 → ℝ} (hq : HasDerivAt q q' (x 2)) :
    along 2 (fun x => p (x 1) * q (x 2)) x = p (x 1) * q' := by
  have e : (fun s => p (Function.update x 2 s 1) * q (Function.update x 2 s 2)) = fun s => p (x 1) *
      q s := by
    funext s; simp
  simp only [along]
  rw [e]
  exact (hq.const_mul _).deriv

theorem along_time (p q : ℝ → ℝ) (x : Fin 4 → ℝ) : along 0 (fun x => p (x 1) * q (x 2)) x = 0 := by
  have e : (fun s => p (Function.update x 0 s 1) * q (Function.update x 0 s 2)) = fun _ => p (x 1) *
      q (x 2) := by
    funext s; simp
  simp only [along]
  rw [e, deriv_const]

theorem along_round (p q : ℝ → ℝ) (x : Fin 4 → ℝ) : along 3 (fun x => p (x 1) * q (x 2)) x = 0 := by
  have e : (fun s => p (Function.update x 3 s 1) * q (Function.update x 3 s 2)) = fun _ => p (x 1) *
      q (x 2) := by
    funext s; simp
  simp only [along]
  rw [e, deriv_const]

/-- What turns, told by the two halves: time against space by a half of what they differ by, and
space against space by a half of both. -/
noncomputable def turns (h N₁ : ℝ → ℝ) (a b μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  let t := fun i : Fin 3 => (half 1 h N₁ i μ x - half (-1) h N₁ i μ x) / 2
  let s := fun i : Fin 3 => (half 1 h N₁ i μ x + half (-1) h N₁ i μ x) / 2
  (!![0, t 0, t 1, t 2; -t 0, 0, s 2, -s 1; -t 1, -s 2, 0, s 0; -t 2, s 1, -s 0, 0] : Matrix (Fin 4)
      (Fin 4) ℝ) a b

/-- How much of the measure `a` there is along the coordinate `μ`. -/
noncomputable def frame (h N : ℝ → ℝ) (a μ : Fin 4) : (Fin 4 → ℝ) → ℝ :=
    if a = μ then measures h N a else fun _ => 0

/-- The two halves are the ones of this world and of no other: what turns by them keeps all its
measures, so that nothing is left over when one goes round a small way [Cartan]. -/
theorem halves_fit {h h₁ N N₁ : ℝ → ℝ} {x : Fin 4 → ℝ} (hh : HasDerivAt h (h₁ (x 1)) (x 1))
    (hN : HasDerivAt N (N₁ (x 1)) (x 1))
    (h0 : h (x 1) ≠ 0) (a μ ν : Fin 4) :
    along μ (frame h N a ν) x - along ν (frame h N a μ) x
      + ∑ b, (turns h N₁ a b μ x * frame h N b ν x - turns h N₁ a b ν x * frame h N b μ x) = 0 := by
  have d1 : HasDerivAt (fun r => 1 / h r) (-(h₁ (x 1)) / h (x 1) ^ 2) (x 1) := by
    have e : (fun r => 1 / h r) = h⁻¹ := by funext r; simp
    rw [e]
    exact hh.inv h0
  have o0 := along_out (q := fun _ => 1) hN
  have o1 := along_out (q := fun _ => 1) d1
  have o2 := along_out (q := fun _ => 1) (hasDerivAt_id' (x 1))
  have o3 := along_out (q := Real.sin) (hasDerivAt_id' (x 1))
  have u0 := along_down (p := N) (hasDerivAt_const (x 2) (1 : ℝ))
  have u1 := along_down (p := fun r => 1 / h r) (hasDerivAt_const (x 2) (1 : ℝ))
  have u2 := along_down (p := fun r => r) (hasDerivAt_const (x 2) (1 : ℝ))
  have u3 := along_down (p := fun r => r) (Real.hasDerivAt_sin (x 2))
  have t0 := along_time N (fun _ => 1) x
  have t1 := along_time (fun r => 1 / h r) (fun _ => 1) x
  have t2 := along_time (fun r => r) (fun _ => 1) x
  have t3 := along_time (fun r => r) Real.sin x
  have r0 := along_round N (fun _ => 1) x
  have r1 := along_round (fun r => 1 / h r) (fun _ => 1) x
  have r2 := along_round (fun r => r) (fun _ => 1) x
  have r3 := along_round (fun r => r) Real.sin x
  fin_cases a <;> fin_cases μ <;> fin_cases ν <;>
    simp [frame, measures, turns, half, Fin.sum_univ_succ, along_zero] at * <;>
    simp_all <;> field_simp <;> ring

/-- The strength of a half as the world has it: for each plane, by the lengths and the clock that
measure it. -/
noncomputable def strengthIn (s : ℝ) (h N N₁ : ℝ → ℝ) (i : Fin 3) (x : Fin 4 → ℝ) (m : Fin 6) : ℝ :=
  strength (half s h N₁) i (one₂ m) (other₂ m) x / (measures h N (one₂ m) x * measures h N
      (other₂ m) x)

/-- **THE STRENGTH OF THE HALVES IS THE BEND OF THE PLANES.** The field strength of the first half
has in the planes of time what these are bent by, and in the planes across from them what those are;
and the second half has the same with the other sign for time. So `timePlanes` and `spacePlanes` are
no more taken, but proved. -/
theorem strength_of_half {h h₁ N N₁ N₁₁ : ℝ → ℝ} {x : Fin 4 → ℝ} (s : ℝ)
    (hh : HasDerivAt h (h₁ (x 1)) (x 1))
    (hN₁ : HasDerivAt N₁ (N₁₁ (x 1)) (x 1)) (h0 : h (x 1) ≠ 0) (n0 : N (x 1) ≠ 0) (r0 : x 1 ≠ 0)
        (s0 : Real.sin (x 2) ≠ 0)
    (i : Fin 3) (m : Fin 6) :
    strengthIn s h N N₁ i x m =
      if m.val = i.val then
        s * timePlanes (h (x 1) ^ 2) (N (x 1)) (N₁ (x 1)) (h (x 1) ^ 2 * N₁₁ (x 1) + 2 * h (x 1) *
            h₁ (x 1) / 2 * N₁ (x 1)) (x 1) i i
      else if m.val = i.val + 3 then spacePlanes (h (x 1) ^ 2) (2 * h (x 1) * h₁ (x 1)) (x 1) i i
      else 0 := by
  have d0 : HasDerivAt (fun r => s * (h r * N₁ r)) (s * (h₁ (x 1) * N₁ (x 1) + h (x 1) * N₁₁ (x 1)))
      (x 1) := (hh.mul hN₁).const_mul s
  have d2 : HasDerivAt (fun r => -h r) (-h₁ (x 1)) (x 1) := hh.neg
  have o0 := along_out (q := fun _ => 1) d0
  have o1 := along_out (q := Real.cos) (hasDerivAt_const (x 1) (-1 : ℝ))
  have o2 := along_out (q := Real.sin) hh
  have o3 := along_out (q := fun _ => 1) d2
  have u0 := along_down (p := fun r => s * (h r * N₁ r)) (hasDerivAt_const (x 2) (1 : ℝ))
  have u1 := along_down (p := fun _ => (-1 : ℝ)) (Real.hasDerivAt_cos (x 2))
  have u2 := along_down (p := h) (Real.hasDerivAt_sin (x 2))
  have u3 := along_down (p := fun r => -h r) (hasDerivAt_const (x 2) (1 : ℝ))
  have t0 := along_time (fun r => s * (h r * N₁ r)) (fun _ => 1) x
  have t1 := along_time (fun _ => (-1 : ℝ)) Real.cos x
  have t2 := along_time h Real.sin x
  have t3 := along_time (fun r => -h r) (fun _ => 1) x
  have r0' := along_round (fun r => s * (h r * N₁ r)) (fun _ => 1) x
  have r1 := along_round (fun _ => (-1 : ℝ)) Real.cos x
  have r2 := along_round h Real.sin x
  have r3 := along_round (fun r => -h r) (fun _ => 1) x
  have cs : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    rw [← Real.sin_sq_add_cos_sq (x 2)]; ring
  fin_cases i <;> fin_cases m <;>
    simp [strengthIn, strength, measures, half, one₂, other₂, timePlanes, spacePlanes,
        along_zero] at * <;>
    (try simp_all) <;> (try field_simp)
  ring

/-- **FROM HALF OF GRAVITY TO THE HOLE AND ITS TIME.** Let one SU(2) field be the first half of a
world that is round and at rest: lengths straight out `1 / h`, a clock `N`, and nothing more is
known of the two. If that half closes on itself, so that its strength is the same in each plane of
time as in the plane across from it, then the world is the hole (in a space that may bend evenly by
`L` as well), and its clocks go as `h`: time is slowed by just as much as length is stretched. -/
theorem hole_from_the_first_half {h h₁ N N₁ N₁₁ : ℝ → ℝ} {R₀ : ℝ} (hR : 0 ≤ R₀)
    (hh : ∀ r, R₀ < r → HasDerivAt h (h₁ r) r) (hN : ∀ r, R₀ < r → HasDerivAt N (N₁ r) r)
    (hN₁ : ∀ r, R₀ < r → HasDerivAt N₁ (N₁₁ r) r) (ph : ∀ r, R₀ < r → 0 < h r)
        (pN : ∀ r, R₀ < r → 0 < N r)
    (closes : ∀ r, R₀ < r → ∀ i, (hodgeE ℝ).mulVec (strengthIn 1 h N N₁ i ![0, r, Real.pi / 2, 0]) =
      strengthIn 1 h N N₁ i ![0, r, Real.pi / 2, 0]) :
    ∃ M L c : ℝ, 0 < c ∧ ∀ r, R₀ < r → h r ^ 2 = 1 - 2 * M / r - L * r ^ 2 / 3 ∧ N r = c * h r := by
  have squares : ∀ r, R₀ < r → HasDerivAt (fun r => h r ^ 2) (2 * h r * h₁ r) r := by
    intro r hr
    have := (hh r hr).pow 2
    refine this.congr_deriv ?_
    norm_num
  have agree : ∀ r, R₀ < r →
      timePlanes (h r ^ 2) (N r) (N₁ r) (h r ^ 2 * N₁₁ r + 2 * h r * h₁ r / 2 * N₁
          r) r = spacePlanes (h r ^ 2) (2 * h r * h₁ r) r := by
    intro r hr
    have r0 : 0 < r := lt_of_le_of_lt hR hr
    have each : ∀ i : Fin 3, timePlanes (h r ^ 2) (N r) (N₁ r)
        (h r ^ 2 * N₁₁ r + 2 * h r * h₁ r / 2 * N₁ r) r i i =
        spacePlanes (h r ^ 2) (2 * h r * h₁ r) r i i := by
      intro i
      have form := strength_of_half (x := ![0, r, Real.pi / 2, 0]) 1 (hh r hr) (hN₁ r hr)
          (ph r hr).ne' (pN r hr).ne' r0.ne'
        (by simp) i
      have c := congr_fun (closes r hr i) (Fin.castAdd 3 i)
      have m : (hodgeE ℝ).mulVec (strengthIn 1 h N N₁ i ![0, r, Real.pi / 2, 0]) (Fin.castAdd 3 i) =
          strengthIn 1 h N N₁ i ![0, r, Real.pi / 2, 0] (Fin.natAdd 3 i) := by
        fin_cases i <;> simp [hodgeE, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      rw [m, form, form] at c
      simp at c
      rw [← c]
    ext i j
    by_cases e : i = j
    · subst e; exact each i
    · simp [timePlanes, spacePlanes, Matrix.diagonal_apply_ne _ e]
  obtain ⟨M, L, c, hc, all⟩ := round_and_at_rest (g := fun r => h r ^ 2)
      (g₁ := fun r => 2 * h r * h₁ r) hR squares hN hN₁
    (fun r hr => pow_pos (ph r hr) 2) pN (fun r hr => (einstein_commutes_hodgeE_iff _ _ _).2
        ⟨agree r hr, by simp⟩)
  refine ⟨M, L, c, hc, fun r hr => ⟨(all r hr).1, ?_⟩⟩
  rw [(all r hr).2, Real.sqrt_sq (ph r hr).le]

/-! ## 5. The simplest world: one SU(2) wave on all the turns makes space, and time, and the other
half -/

/-- The three two-forms of one SU(2) wave on the three-sphere of all the turns, that is the same
everywhere there and has the amplitude `c`: by how much it moves, twice `c₁`, in the planes that
hold time; and by how much it is twisted, `4 c (1 - c)`, in those of the turns. It rests at `c = 0`,
and at `c = 1`, one whole turn farther on. -/
def wave (c c₁ : ℝ) (i : Fin 3) (m : Fin 6) : ℝ :=
  if m.val = i.val then 2 * c₁ else if m.val = i.val + 3 then 4 * c * (1 - c) else 0

/-- A space-time in which all the turns are as large as `a` and a clock goes as `N`. -/
def made (N a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![N, a, a, a]

/-- The wave's three forms are the three that make a space [`plebanski_simplicity_gram`], and of
which one it is: that in which as much time goes by as it moves, against its twist. -/
theorem wave_spans {c c₁ k N a : ℝ} :
    (∀ i m, wave c c₁ i m = k * plebanskiSigma (made N a) i m) ↔ 2 * c₁ = k * (N * a) ∧ 4 * c *
        (1 - c) = k * (a * a) := by
  constructor
  · intro h
    have h₁ := h 0 0
    have h₂ := h 0 3
    simp [wave, made, plebanskiSigma, twoFormRow] at h₁ h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩ i m
    fin_cases i <;> fin_cases m <;> simp [wave, made, plebanskiSigma, twoFormRow, h₁, h₂]

/-- **ONE WAVE MAKES SPACE AND TIME.** Let the amplitude `c` of the wave move in any way between its
two rests, told by any label. The space and the time that its three forms make are such that the
first half of what turns in them is the wave itself, and the second half is what it still has to go,
`1 - c`: the two are one whole turn. And the halves agree: it is a space-time as III's theorem has
it. -/
theorem wave_makes_space_and_time {c c₁ : ℝ → ℝ} {k : ℝ} (hk : 0 < k) {t : ℝ}
    (hc : HasDerivAt c (c₁ t) t)
    (h0 : 0 < c t) (h1 : c t < 1) (moves : c₁ t ≠ 0) :
    ∃ a N : ℝ → ℝ, ∃ a₁ : ℝ,
      (0 < a t ∧ ∀ i m, wave (c t) (c₁ t) i m = k * plebanskiSigma (made (N t) (a t)) i m) ∧
      HasDerivAt a a₁ t ∧
      ((1 - a₁ / N t) / 2 = c t ∧ (1 + a₁ / N t) / 2 = 1 - c t) ∧
      curvBlock ((2 * c₁ t / (N t * a t)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
          (((1 - (a₁ / N t) ^ 2) / a t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 * hodgeE ℝ =
        hodgeE ℝ * curvBlock ((2 * c₁ t / (N t * a t)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
            (((1 - (a₁ / N t) ^ 2) / a t ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 := by
  have q : 0 < 4 * c t * (1 - c t) / k := by
    have : 0 < 1 - c t := by linarith
    positivity
  set b := Real.sqrt (4 * c t * (1 - c t) / k) with hb
  have b0 : 0 < b := Real.sqrt_pos.2 q
  have bb : b * b = 4 * c t * (1 - c t) / k := Real.mul_self_sqrt q.le
  have bk : k * (b * b) = 4 * c t * (1 - c t) := by rw [bb]; field_simp
  have n0 : 2 * c₁ t / (k * b) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero moves)
      (mul_pos hk b0).ne'
  have da : HasDerivAt (fun t => Real.sqrt (4 * c t * (1 - c t) / k))
      ((1 - 2 * c t) * (2 * c₁ t / (k * b))) t := by
    have d := (((hc.const_mul 4).mul (hc.const_sub 1)).div_const k).sqrt q.ne'
    refine d.congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [← hb]
    field_simp
    ring
  have ratio : (1 - 2 * c t) * (2 * c₁ t / (k * b)) / (2 * c₁ t / (k * b)) = 1 - 2 * c t :=
      mul_div_cancel_right₀ _ n0
  refine ⟨fun t => Real.sqrt (4 * c t * (1 - c t) / k), fun t => 2 * c₁ t /
      (k * Real.sqrt (4 * c t * (1 - c t) / k)),
    (1 - 2 * c t) * (2 * c₁ t / (k * b)), ⟨b0, wave_spans.2 ⟨?_, ?_⟩⟩, da, ⟨?_, ?_⟩, ?_⟩
  · simp only [← hb]; field_simp
  · simp only [← hb]; rw [bk]
  · simp only [← hb]; rw [ratio]; ring
  · simp only [← hb]; rw [ratio]; ring
  · refine (einstein_commutes_hodgeE_iff _ _ _).2 ⟨?_, by simp⟩
    simp only [← hb]
    rw [ratio]
    congr 1
    have b2 : b ^ 2 = 4 * c t * (1 - c t) / k := by rw [sq, bb]
    have cc : 4 * c t * (1 - c t) ≠ 0 := by
      have : 0 < 1 - c t := by linarith
      positivity
    rw [b2]
    field_simp
    ring

/-- **WHERE REAL TIME CAN BEGIN.** The size of space, `4 z (1 - z)` for an amplitude `z`, is a real
number on two lines alone: that from the one rest to the other; and the one that crosses it in the
middle, half way. So the wave can turn off into the other direction there and nowhere else ... -/
theorem size_is_real_iff (z : ℂ) : (4 * z * (1 - z)).im = 0 ↔ z.im = 0 ∨ z.re = 1 / 2 := by
  have e : (4 * z * (1 - z)).im = 4 * z.im * (1 - 2 * z.re) := by
    simp [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
  rw [e]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> ring

/-- ... and there the second half, `1 - z`, is the first one in the mirror ... -/
theorem other_half_is_the_mirror {z : ℂ} (h : z.re = 1 / 2) : 1 - z = (starRingEnd ℂ) z := by
  apply Complex.ext
  · simp [h]; norm_num
  · simp

/-- ... and the time that goes by has a square that is less than nothing: it is real time, and what
goes along it counts against what goes along space. -/
theorem time_counts_against_space {v v₁ k a : ℝ} (hk : 0 < k) (ha : 0 < a) (moves : v₁ ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (2 * (Complex.I * v₁) / (k * a)) ^ 2 = -(s : ℂ) ∧
      (4 * (1 / 2 + Complex.I * v) * (1 - (1 / 2 + Complex.I * v)) : ℂ) = ((1 + 4 * v ^ 2 : ℝ) : ℂ)
          := by
  refine ⟨(2 * v₁ / (k * a)) ^ 2, by positivity, ?_, ?_⟩
  · have e : (2 * (Complex.I * v₁) / (k * a) : ℂ) ^ 2 = Complex.I ^ 2 * (2 * v₁ / (k * a)) ^ 2 := by
      ring
    rw [e, Complex.I_sq]
    push_cast
    ring
  · push_cast
    linear_combination (-4 * (v : ℂ) ^ 2) * Complex.I_sq

/-! ## 6. How strong gravity is: what tells it, and what does not -/

/-- What has been told of a hole and of the star that made it, for a strength `G` of gravity and a
weight `M`: how fast a clock goes there; how far light is bent that passes by at `b`; how fast a
ring goes round; how large the dark is; how warm the hole is [Hawking]; how much light holds the
star up [Eddington]; and how large it stands, so many times `x` its own length. -/
noncomputable def told (c ħ k κ x r b G M : ℝ) : Fin 7 → ℝ :=
  ![Real.sqrt (1 - 2 * (G * M) / (c ^ 2 * r)), 4 * (G * M) / (c ^ 2 * b), Real.sqrt (G * M / r ^ 3),
      3 * Real.sqrt 3 * (G * M) / c ^ 2,
    ħ * c ^ 3 / (8 * Real.pi * k * (G * M)), 4 * Real.pi * c * (G * M) / κ, x * (G * M) / c ^ 2]

/-- In all of it the strength stands beside the weight and never by itself: twice the strength with
half the weight is the same hole. -/
theorem told_the_same {c ħ k κ x r b G M G' M' : ℝ} (h : G * M = G' * M') : told c ħ k κ x r b G M =
    told c ħ k κ x r b G' M' := by
  simp only [told, h]

/-- **SO IT CANNOT BE HAD FROM THESE**, in whatever way they are put together: there is no way to
reduce heat, bending, clocks, rings and the balance of the star that would give the strength for
every hole. -/
theorem no_way_to_reduce (c ħ k κ x r b : ℝ) :
    ¬ ∃ F : (Fin 7 → ℝ) → ℝ, ∀ G M : ℝ, 0 < G → 0 < M → F (told c ħ k κ x r b G M) = G := by
  rintro ⟨F, h⟩
  have one := h 1 2 one_pos two_pos
  have two := h 2 1 two_pos one_pos
  rw [told_the_same (show (1 : ℝ) * 2 = 2 * 1 by norm_num)] at one
  linarith

/-- **A COUNT GIVES IT.** What breaks the tie is a number of things, for a number is not weighed. If
a star falls shut when it holds `K (ħ c / (G m m))^(3/2)` of its smallest parts, each of the weight
`m`, and it holds `n` of them, then the strength is `(K / n)^(2/3)` of `ħ c / (m m)`, and no other.
So gravity is so weak because it takes so many. -/
theorem strength_is_a_count {ħ c m K n G : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hm : 0 < m) (hK : 0 < K)
    (hG : 0 < G)
    (falls : n = K * (ħ * c / (G * m ^ 2)) ^ (3 / 2 : ℝ)) : G = ħ * c / m ^ 2 * (K / n) ^
        (2 / 3 : ℝ) := by
  have q : 0 < ħ * c / (G * m ^ 2) := by positivity
  have p : 0 < (ħ * c / (G * m ^ 2)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos q _
  have e : K / n = ((ħ * c / (G * m ^ 2)) ^ (3 / 2 : ℝ))⁻¹ := by rw [falls]; field_simp
  have t : (K / n) ^ (2 / 3 : ℝ) = (ħ * c / (G * m ^ 2))⁻¹ := by
    rw [e, Real.inv_rpow p.le, ← Real.rpow_mul q.le]
    norm_num
  rw [t]
  field_simp

/-- **WHY THE POWER IS TWO THIRDS.** Gravity adds up over all the `n` parts of a star. What holds
each of them up against it is that it has its own place: `n` of them that share a ball of the size
`R` in `d` ways of space stand `n^(1/d)` in a row, and so each has the push `ħ c n^(1/d) / R`. The
size goes out of it; and what is left of `n` is the power `1 - 1/d`. In three ways of space that is
two thirds. -/
theorem why_two_thirds {ħ c G m n R d : ℝ} (hG : 0 < G) (hm : 0 < m) (hn : 0 < n) (hR : 0 < R)
    (hd : d ≠ 0) :
    ħ * c * n ^ (1 / d) / R = G * m ^ 2 * n / R ↔ n ^ (1 - 1 / d) = ħ * c / (G * m ^ 2) := by
  have p : 0 < n ^ (1 / d) := Real.rpow_pos_of_pos hn _
  have s : n ^ (1 - 1 / d) * n ^ (1 / d) = n := by
    rw [← Real.rpow_add hn]; norm_num
  have g : G * m ^ 2 ≠ 0 := (mul_pos hG (pow_pos hm 2)).ne'
  constructor
  · intro h
    have h' : ħ * c * n ^ (1 / d) = G * m ^ 2 * n := by
      have := (div_left_inj' hR.ne').1 h
      exact this
    rw [eq_div_iff g]
    have : n ^ (1 - 1 / d) * (G * m ^ 2) * n ^ (1 / d) = ħ * c * n ^ (1 / d) := by
      rw [h']
      calc n ^ (1 - 1 / d) * (G * m ^ 2) * n ^ (1 / d) = G * m ^ 2 * (n ^ (1 - 1 / d) * n ^ (1 / d))
            := by
            ring
        _ = G * m ^ 2 * n := by rw [s]
    exact mul_right_cancel₀ p.ne' this
  · intro h
    rw [eq_div_iff g] at h
    congr 1
    calc ħ * c * n ^ (1 / d) = n ^ (1 - 1 / d) * (G * m ^ 2) * n ^ (1 / d) := by rw [h]
      _ = G * m ^ 2 * (n ^ (1 - 1 / d) * n ^ (1 / d)) := by ring
      _ = G * m ^ 2 * n := by rw [s]

/-! ## 7. Another road: from light alone, and from the heat of edges -/

/-- How strongly the bend draws light together that goes straight on in the direction `n`: as much
as the two planes across its way are drawn in. In III's blocks for real time. -/
def draws (A B C : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) : ℝ :=
  B.trace - A.trace + n ⬝ᵥ (A - B).mulVec n
    - 2 * (n 0 * (C 1 2 - C 2 1) + n 1 * (C 2 0 - C 0 2) + n 2 * (C 0 1 - C 1 0))

/-- Nine rays of light: there and back along each axis, and one that goes aslant between each two,
by III's turn of cosine 3/5 and sine 4/5. -/
noncomputable def ray : Fin 9 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1], ![3 / 5, 4 / 5, 0],
      ![3 / 5, 0, 4 / 5], ![0, 3 / 5, 4 / 5]]

/-- **TIME FROM LIGHT ALONE.** If each of nine rays is drawn together by as much as there is of what
it goes through, `ρ + p` for one that goes through matter at rest, then time is bent as the space
across from it, less a half of `k (ρ + p)`. That is what `time_from_space` has; but here the law of
space is not put in. What is left open is one number, the same everywhere, by which all of space may
be bent besides [Einstein's Λ]. -/
theorem time_from_light {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) {k ρ p : ℝ}
    (law : ∀ i, draws A B C (ray i) = k * (ρ + p)) :
    A = B - (k / 2 * (ρ + p)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ C = C.transpose := by
  have a₁ : A 1 0 = A 0 1 := congr_fun (congr_fun hA 0) 1
  have a₂ : A 2 0 = A 0 2 := congr_fun (congr_fun hA 0) 2
  have a₃ : A 2 1 = A 1 2 := congr_fun (congr_fun hA 1) 2
  have b₁ : B 1 0 = B 0 1 := congr_fun (congr_fun hB 0) 1
  have b₂ : B 2 0 = B 0 2 := congr_fun (congr_fun hB 0) 2
  have b₃ : B 2 1 = B 1 2 := congr_fun (congr_fun hB 1) 2
  have form : ∀ n : Fin 3 → ℝ, draws A B C n = (B 0 0 + B 1 1 + B 2 2) - (A 0 0 + A 1 1 + A 2 2)
      + (A 0 0 - B 0 0) * n 0 ^ 2 + (A 1 1 - B 1 1) * n 1 ^ 2 + (A 2 2 - B 2 2) * n 2 ^ 2
      + 2 * (A 0 1 - B 0 1) * (n 0 * n 1) + 2 * (A 0 2 - B 0 2) * (n 0 * n 2) + 2 * (A 1 2 - B 1
          2) * (n 1 * n 2)
      - 2 * (n 0 * (C 1 2 - C 2 1) + n 1 * (C 2 0 - C 0 2) + n 2 * (C 0 1 - C 1 0)) := by
    intro n
    simp [draws, Matrix.trace, dotProduct, Matrix.mulVec, Fin.sum_univ_succ, a₁, a₂, a₃, b₁, b₂, b₃]
    ring
  simp only [form] at law
  have l0 := law 0; have l1 := law 1; have l2 := law 2; have l3 := law 3; have l4 := law 4
  have l5 := law 5; have l6 := law 6; have l7 := law 7; have l8 := law 8
  simp [ray] at l0 l1 l2 l3 l4 l5 l6 l7 l8
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- **THE HEAT OF EDGES.** One who goes faster and faster, by `a`, has behind him an edge from which
nothing comes to him, and it is as warm as `ħ a / 2π` [Unruh]. What goes over that edge with a ray
of light carries the heat `a (ρ + p)` for each bit of its way; and the ray is drawn together, by
`draws`, so that the edge grows less and hides less: by `η` for each bit of its area. If the heat
pays for what is hidden, at every edge, then Einstein's equation holds [Jacobson], and time follows
as before. And it tells how strong gravity is: `8 π G = 2 π / (ħ η)`, one over four times what each
bit of an edge hides. -/
theorem gravity_from_the_heat_of_edges {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) {ħ η ρ p : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (a : Fin 9 → ℝ) (ha : ∀ i, a i ≠ 0)
    (pays : ∀ i, a i * (ρ + p) = ħ * a i / (2 * Real.pi) * (η * draws A B C (ray i))) :
    ∃ G : ℝ, G = 1 / (4 * ħ * η) ∧ A = B - (8 * Real.pi * G / 2 * (ρ + p)) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ C = C.transpose := by
  refine ⟨_, rfl, time_from_light hA hB (k := 8 * Real.pi * (1 / (4 * ħ * η))) (fun i => ?_)⟩
  have p' := pays i
  have h := ha i
  have π0 := Real.pi_pos.ne'
  field_simp at p' ⊢
  linarith

/-! ## 8. What an edge hides -/

open scoped ComplexOrder

section Heat
variable {ι : Type*} [Fintype ι]

/-- How much is hidden of a thing of which it is known only how likely each of its ways to be is. -/
noncomputable def hidden (p : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (p i)

/-- How likely each way to be is for what is as warm as `T`, if `E` tells what each of them costs
[Boltzmann]. -/
noncomputable def warmAs (E : ι → ℝ) (T : ℝ) (i : ι) : ℝ :=
    Real.exp (-(E i) / T) / ∑ j, Real.exp (-(E j) / T)

theorem warmAs_pos [Nonempty ι] (E : ι → ℝ) (T : ℝ) (i : ι) : 0 < warmAs E T i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

theorem sum_warmAs [Nonempty ι] (E : ι → ℝ) (T : ℝ) : ∑ i, warmAs E T i = 1 := by
  unfold warmAs
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

/-- How what is hidden changes with a small change of how likely each way is. -/
theorem hidden_changes {p : ι → ℝ} (hp : ∀ i, 0 < p i) {δ : ι → ℝ} (hδ : ∑ i, δ i = 0) :
    HasDerivAt (fun t : ℝ => hidden fun i => p i + t * δ i) (∑ i, δ i * -Real.log (p i)) 0 := by
  have h : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt (fun t : ℝ => Real.negMulLog (p i + t * δ i))
      ((-Real.log (p i) - 1) * δ i) 0 := by
    intro i _
    have l : HasDerivAt (fun t : ℝ => p i + t * δ i) (δ i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ i)).const_add (p i)
    have at0 : p i + 0 * δ i = p i := by ring
    have o : HasDerivAt Real.negMulLog (-Real.log (p i) - 1) (p i + 0 * δ i) := by
      rw [at0]; exact Real.hasDerivAt_negMulLog (hp i).ne'
    exact o.comp 0 l
  have s := HasDerivAt.fun_sum h
  have e : ∑ i, (-Real.log (p i) - 1) * δ i = ∑ i, δ i * -Real.log (p i) := by
    have : ∑ i, (-Real.log (p i) - 1) * δ i = ∑ i, δ i * -Real.log (p i) - ∑ i, δ i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hδ, sub_zero]
  rw [e] at s
  exact s

/-- **THE HEAT PAYS JUST WHERE IT IS WARM.** Let a thing have some ways to be, and `E` tell what
each costs. Whatever small change is made in how likely they are, the heat that it takes is `T`
times what it hides more: that is so if the thing is as warm as `T`, and only then. So of the three
things that the road by heat takes, one follows from another: at an edge that is warm the heat that
goes over it pays for what it hides. -/
theorem heat_pays_iff_warm [Nonempty ι] (E : ι → ℝ) {T : ℝ} {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (one : ∑ i, p i = 1) :
    (∀ δ : ι → ℝ, ∑ i, δ i = 0 → HasDerivAt (fun t : ℝ => hidden fun i => p i + t * δ i)
        ((∑ i, δ i * E i) / T) 0) ↔ p = warmAs E T := by
  classical
  constructor
  · intro h
    -- Whatever goes from one way to another: so what `-log p - E / T` is at the one it is at the
    -- other.
    have same : ∀ i j, -Real.log (p i) - E i / T = -Real.log (p j) - E j / T := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      have z : ∑ k, (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : ι → ℝ) k = 0 := by
        simp [Finset.sum_sub_distrib]
      have u := (h _ z).unique (hidden_changes hp z)
      have s₁ : ∑ k, (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : ι → ℝ) k * E k = E i - E j := by
        simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]
      have s₂ : ∑ k, (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ) : ι → ℝ) k * -Real.log (p k) =
          -Real.log (p i) + Real.log (p j) := by
        simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul]
        ring
      rw [s₁, s₂, sub_div] at u
      linarith
    obtain ⟨o⟩ := ‹Nonempty ι›
    have is : ∀ i, p i = Real.exp (-(E i) / T) * Real.exp (Real.log (p o) + E o / T) := by
      intro i
      rw [← Real.exp_add]
      have : -(E i) / T + (Real.log (p o) + E o / T) = Real.log (p i) := by
        have := same i o
        rw [neg_div]; linarith
      rw [this, Real.exp_log (hp i)]
    have all : (∑ j, Real.exp (-(E j) / T)) * Real.exp (Real.log (p o) + E o / T) = 1 := by
      rw [Finset.sum_mul, ← one]; exact Finset.sum_congr rfl fun i _ => (is i).symm
    funext i
    have pos : 0 < ∑ j, Real.exp (-(E j) / T) := Finset.sum_pos (fun _ _ => Real.exp_pos _)
        ⟨o, Finset.mem_univ o⟩
    rw [is i, warmAs, eq_div_iff pos.ne', mul_assoc, mul_comm (Real.exp (Real.log (p o) + E o / T)),
        all, mul_one]
  · intro e δ hδ
    have c := hidden_changes hp hδ
    have w : ∑ i, δ i * -Real.log (p i) = (∑ i, δ i * E i) / T := by
      have l : ∀ i, -Real.log (p i) = E i / T + Real.log (∑ j, Real.exp (-(E j) / T)) := by
        intro i
        have pos : 0 < ∑ j, Real.exp (-(E j) / T) := Finset.sum_pos (fun _ _ => Real.exp_pos _)
            Finset.univ_nonempty
        rw [e, warmAs, Real.log_div (Real.exp_pos _).ne' pos.ne', Real.log_exp, neg_div]; ring
      calc ∑ i, δ i * -Real.log (p i) = ∑ i, (δ i * E i / T + δ i * Real.log
            (∑ j, Real.exp (-(E j) / T))) :=
            Finset.sum_congr rfl fun i _ => by rw [l i]; ring
        _ = (∑ i, δ i * E i) / T := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hδ, zero_mul, add_zero, ← Finset.sum_div]
    rw [w] at c
    exact c

end Heat

section Edge

/-- How much is hidden of a thing of which `ρ` tells all that is known: by how likely each of its
own ways is [von Neumann]. -/
noncomputable def hides {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (h : ρ.IsHermitian) : ℝ := hidden h.eigenvalues

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem entry_by_ways {ρ : Matrix n n ℂ} (h : ρ.IsHermitian) (a b : n) :
    ρ a b = ∑ i, (h.eigenvalues i : ℂ) * (h.eigenvectorBasis i a * star (h.eigenvectorBasis i b)) :=
        by
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Function.comp_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.coe_algebraMap, RCLike.star_def]
  ring_nf

theorem way_is_one {ρ : Matrix n n ℂ} (h : ρ.IsHermitian) (i : n) : ∑ a, ‖h.eigenvectorBasis i a‖ ^
    2 = 1 := by
  have := h.eigenvectorBasis.orthonormal.1 i
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
  exact this

theorem star_dot_self {κ : Type*} [Fintype κ] (u : κ → ℂ) : star u ⬝ᵥ u = ((∑ k, ‖u k‖ ^ 2 : ℝ) : ℂ)
    := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- What is nowhere negative is nowhere more than all of it. -/
theorem no_more_than_all {κ : Type*} [Fintype κ] [DecidableEq κ] {σ : Matrix κ κ ℂ}
    (pos : σ.PosSemidef) (u : κ → ℂ) :
    (star u ⬝ᵥ σ *ᵥ u).re ≤ σ.trace.re * ∑ k, ‖u k‖ ^ 2 := by
  have h := pos.isHermitian
  set U : Matrix κ κ ℂ := (h.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have one : U * star U = 1 := Unitary.coe_mul_star_self (h.eigenvectorUnitary : Matrix.unitaryGroup
      κ ℂ)
  set c : κ → ℂ := (star U) *ᵥ u with hc
  have sc : star c = star u ᵥ* U := by
    rw [hc, Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose, star_star]
  have e : star u ⬝ᵥ σ *ᵥ u = star c ⬝ᵥ (diagonal (fun i => (h.eigenvalues i : ℂ)) *ᵥ c) := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← sc]
    rfl
  have m : ∑ k, ‖c k‖ ^ 2 = ∑ k, ‖u k‖ ^ 2 := by
    have : ((∑ k, ‖c k‖ ^ 2 : ℝ) : ℂ) = ((∑ k, ‖u k‖ ^ 2 : ℝ) : ℂ) := by
      rw [← star_dot_self, ← star_dot_self, sc, hc, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          one, Matrix.vecMul_one]
    exact_mod_cast this
  have r : (star u ⬝ᵥ σ *ᵥ u).re = ∑ i, h.eigenvalues i * ‖c i‖ ^ 2 := by
    have : star u ⬝ᵥ σ *ᵥ u = ((∑ i, h.eigenvalues i * ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [e]
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Complex.ofReal_sum,
          Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
      ring
    rw [this, Complex.ofReal_re]
  have t : σ.trace.re = ∑ i, h.eigenvalues i := by
    rw [h.trace_eq_sum_eigenvalues]
    simp
  rw [r, t, ← m, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ‖c k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)) (pos.eigenvalues_nonneg i)

/-- What no turn of any of the links changes is the same in every way that the links may point, and
joins none of these to another: Schur's lemma, one link after the other. -/
theorem same_every_way {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [Fintype L]
    [DecidableEq L] {d : L → ℕ} (R : ∀ l, ContUnitaryRep G (d l))
        (irr : ∀ l, (R l).IsSchurIrreducible)
    (f : (∀ l, Fin (d l)) → (∀ l, Fin (d l)) → ℂ)
    (turns : ∀ l g x y, ∑ a, (R l).ρ g (x l) a * f (Function.update x l a) y = ∑ b, f x
        (Function.update y l b) * (R l).ρ g b (y l)) :
    ∃ c, ∀ x y, f x y = if x = y then c else 0 := by
  have at_ : ∀ l x y, ∃ c : ℂ, ∀ a b, f (Function.update x l a) (Function.update y l b) = if a = b
      then c else 0 := by
    intro l x y
    obtain ⟨c, hc⟩ := irr l (Matrix.of fun a b => f (Function.update x l a) (Function.update y l b))
        (by
      intro g
      ext a b
      have := turns l g (Function.update x l a) (Function.update y l b)
      simpa [Matrix.mul_apply] using this)
    refine ⟨c, fun a b => ?_⟩
    have := congr_fun (congr_fun hc a) b
    simpa [Matrix.one_apply] using this
  by_cases ne : Nonempty (∀ l, Fin (d l))
  · obtain ⟨z⟩ := ne
    refine ⟨f z z, fun x y => ?_⟩
    split_ifs with hxy
    · subst hxy
      -- From one way to the other, one link after the other.
      have go : ∀ s : Finset L, f (s.piecewise x z) (s.piecewise x z) = f z z := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert l s hl ih =>
          rw [Finset.piecewise_insert]
          obtain ⟨c, hc⟩ := at_ l (s.piecewise x z) (s.piecewise x z)
          have a := hc (x l) (x l)
          have b := hc (s.piecewise x z l) (s.piecewise x z l)
          rw [Function.update_eq_self] at b
          simp only [ite_true] at a b
          rw [a, ← b, ih]
      simpa using go Finset.univ
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp hxy
      obtain ⟨c, hc⟩ := at_ l x y
      have := hc (x l) (y l)
      rwa [Function.update_eq_self, Function.update_eq_self, ite_eq_right hl] at this
  · exact ⟨0, fun x => (ne ⟨x⟩).elim⟩

/-! What an edge cuts are links, and through each of them goes flux: so much of it as its spin
tells, and that has `2 j + 1` ways to point. `𝒥` tells which spins go through all the links
together, `d J l` how many ways the one at the link `l` has then, and `κ J` what else there is on
this side. -/
variable {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [Fintype L] [DecidableEq L]
    {𝒥 : Type*} [Fintype 𝒥] [DecidableEq 𝒥]
  {d : 𝒥 → L → ℕ} {κ : 𝒥 → Type*} [∀ J, Fintype (κ J)] [∀ J, DecidableEq (κ J)]

/-- All the ways that this side of an edge may be. -/
abbrev Side (d : 𝒥 → L → ℕ) (κ : 𝒥 → Type*) : Type _ := Σ J, ((∀ l, Fin (d J l)) × κ J)

/-- How likely it is that just these spins go through the links. -/
noncomputable def chance (ρ : Matrix (Side d κ) (Side d κ) ℂ) (J : 𝒥) : ℝ :=
    ∑ x : (∀ l, Fin (d J l)) × κ J, (ρ ⟨J, x⟩ ⟨J, x⟩).re

/-- That the frame at the cut of a link may be turned, and nothing on this side tells how it is
turned: what is known of this side goes with every such turn [Gauss' law]. -/
def FrameIsFree (R : ∀ J l, ContUnitaryRep G (d J l)) (ρ : Matrix (Side d κ) (Side d κ) ℂ) : Prop :=
  ∀ (l : L) (g : G) (J J' : 𝒥) (x : ∀ l, Fin (d J l)) (k : κ J) (y : ∀ l, Fin (d J' l)) (k' : κ J'),
    ∑ a, (R J l).ρ g (x l) a * ρ ⟨J, (Function.update x l a, k)⟩ ⟨J', (y, k')⟩ = ∑ b, ρ ⟨J, (x, k)⟩
        ⟨J', (Function.update y l b, k')⟩ * (R J' l).ρ g b (y l)

/-- That two of them differ in kind at some link: nothing goes from the one to the other with every
turn there. -/
def DifferInKind (R : ∀ J l, ContUnitaryRep G (d J l)) : Prop :=
  ∀ J J', J ≠ J' → ∃ l, ∀ M : Matrix (Fin (d J l)) (Fin (d J' l)) ℂ,
      (∀ g, (R J l).ρ g * M = M * (R J' l).ρ g) → M = 0

theorem chance_nonneg {ρ : Matrix (Side d κ) (Side d κ) ℂ} (pos : ρ.PosSemidef) (J : 𝒥) : 0 ≤ chance
    ρ J :=
  Finset.sum_nonneg fun _ _ => (Complex.le_def.mp pos.diag_nonneg).1

theorem sum_chance {ρ : Matrix (Side d κ) (Side d κ) ℂ} (one : ρ.trace = 1) : ∑ J, chance ρ J = 1 :=
    by
  have : (ρ.trace).re = 1 := by rw [one]; simp
  rw [← this, Matrix.trace, Complex.re_sum, Fintype.sum_sigma]
  rfl

/-- How much of one of its own ways lies where just these spins go through. -/
noncomputable def part_ {ρ : Matrix (Side d κ) (Side d κ) ℂ} (h : ρ.IsHermitian) (i : Side d κ)
    (J : 𝒥) : ℝ := ∑ x : (∀ l, Fin (d J l)) × κ J, ‖h.eigenvectorBasis i ⟨J, x⟩‖ ^ 2

theorem sum_part {ρ : Matrix (Side d κ) (Side d κ) ℂ} (h : ρ.IsHermitian) (i : Side d κ) : ∑ J,
    part_ h i J = 1 := by
  rw [← way_is_one h i, Fintype.sum_sigma]
  rfl

theorem part_nonneg {ρ : Matrix (Side d κ) (Side d κ) ℂ} (h : ρ.IsHermitian) (i : Side d κ) (J : 𝒥)
    : 0 ≤ part_ h i J :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sum_ways {ρ : Matrix (Side d κ) (Side d κ) ℂ} (h : ρ.IsHermitian) (J : 𝒥) : ∑ i,
    h.eigenvalues i * part_ h i J = chance ρ J := by
  unfold part_ chance
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ρ ⟨J, x⟩ ⟨J, x⟩ = ((∑ i, h.eigenvalues i * ‖h.eigenvectorBasis i ⟨J, x⟩‖ ^ 2 : ℝ) : ℂ) :=
      by
    rw [entry_by_ways h]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  rw [this, Complex.ofReal_re]

/-- None of its own ways is more likely than all the ways of the flux together make it: that is
spread evenly over them. -/
theorem way_at_most {R : ∀ J l, ContUnitaryRep G (d J l)} (irr : ∀ J l, (R J l).IsSchurIrreducible)
    (kinds : DifferInKind R)
    {ρ : Matrix (Side d κ) (Side d κ) ℂ} (pos : ρ.PosSemidef) (free : FrameIsFree R ρ)
        (i : Side d κ) (J : 𝒥) :
    pos.isHermitian.eigenvalues i * part_ pos.isHermitian i J * (∏ l, d J l : ℕ) ≤ chance ρ J *
        part_ pos.isHermitian i J := by
  set h := pos.isHermitian
  set v := h.eigenvectorBasis i with hv
  -- What is known of it does not join spins of two kinds.
  have apart : ∀ J' (x : ∀ l, Fin (d J l)) (k : κ J) (y : ∀ l, Fin (d J' l)) (k' : κ J'), J ≠ J' → ρ
      ⟨J, (x, k)⟩ ⟨J', (y, k')⟩ = 0 := by
    intro J' x k y k' hJ
    obtain ⟨l, hl⟩ := kinds J J' hJ
    have := hl (Matrix.of fun a b => ρ ⟨J, (Function.update x l a, k)⟩
        ⟨J', (Function.update y l b, k')⟩) (by
      intro g
      ext a b
      have := free l g J J' (Function.update x l a) k (Function.update y l b) k'
      simpa [Matrix.mul_apply] using this)
    have := congr_fun (congr_fun this (x l)) (y l)
    simpa using this
  -- And in one kind it is the same whichever way the flux points.
  have same : ∀ k k', ∃ c, ∀ x y, ρ ⟨J, (x, k)⟩ ⟨J, (y, k')⟩ = if x = y then c else 0 := fun k k' =>
    same_every_way (R J) (irr J) (fun x y => ρ ⟨J, (x, k)⟩ ⟨J, (y, k')⟩) (fun l g x y => free l g J
        J x k y k')
  choose σ hσ using same
  by_cases ne : Nonempty (∀ l, Fin (d J l))
  swap
  · have z : (∏ l, d J l : ℕ) = 0 := by
      by_contra hz
      exact ne ⟨fun l => ⟨0, Nat.pos_of_ne_zero fun h0 => hz
          (Finset.prod_eq_zero (Finset.mem_univ l) h0)⟩⟩
    rw [z, Nat.cast_zero, mul_zero]
    exact mul_nonneg (chance_nonneg pos J) (part_nonneg h i J)
  obtain ⟨z⟩ := ne
  set S : Matrix (κ J) (κ J) ℂ := Matrix.of σ with hS
  have Sis : S = ρ.submatrix (fun k => ⟨J, (z, k)⟩) (fun k => ⟨J, (z, k)⟩) := by
    ext k k'
    simp [hS, hσ]
  have Spos : S.PosSemidef := by rw [Sis]; exact pos.submatrix _
  have card : (Fintype.card (∀ l, Fin (d J l)) : ℝ) = (∏ l, d J l : ℕ) := by
    simp [Fintype.card_pi]
  have ch : chance ρ J = (∏ l, d J l : ℕ) * S.trace.re := by
    rw [chance, Fintype.sum_prod_type, ← card]
    have : ∀ x : (∀ l, Fin (d J l)), ∑ k, (ρ ⟨J, (x, k)⟩ ⟨J, (x, k)⟩).re = S.trace.re := by
      intro x
      rw [Matrix.trace, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ => by simp [hσ, hS]
    simp [this, Finset.sum_const, nsmul_eq_mul]
  -- One of its own ways, where just these spins go through: for each way that the flux points.
  have own : ∀ x k, (h.eigenvalues i : ℂ) * v ⟨J, (x, k)⟩ = (S *ᵥ fun k' => v ⟨J, (x, k')⟩) k := by
    intro x k
    have e := congr_fun (h.mulVec_eigenvectorBasis i) ⟨J, (x, k)⟩
    have l : (ρ *ᵥ ⇑(h.eigenvectorBasis i)) ⟨J, (x, k)⟩ = (S *ᵥ fun k' => v ⟨J, (x, k')⟩) k := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Fintype.sum_sigma, Finset.sum_eq_single J]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · exact Finset.sum_congr rfl fun k' _ => by simp [hσ, hS, hv]
        · intro y _ hy
          exact Finset.sum_eq_zero fun k' _ => by simp [hσ, Ne.symm hy]
        · simp
      · intro J' _ hJ
        exact Finset.sum_eq_zero fun x' _ => by rw [apart J' x k x'.1 x'.2 (Ne.symm hJ), zero_mul]
      · simp
    rw [← l, e]
    simp [hv]
  have less : ∀ x : (∀ l, Fin (d J l)), h.eigenvalues i * ∑ k, ‖v ⟨J, (x, k)⟩‖ ^ 2 ≤ S.trace.re * ∑
      k, ‖v ⟨J, (x, k)⟩‖ ^ 2 := by
    intro x
    have a := no_more_than_all Spos fun k => v ⟨J, (x, k)⟩
    have b : (star (fun k => v ⟨J, (x, k)⟩) ⬝ᵥ S *ᵥ fun k => v ⟨J, (x, k)⟩) =
        ((h.eigenvalues i * ∑ k, ‖v ⟨J, (x, k)⟩‖ ^ 2 : ℝ) : ℂ) := by
      have : (S *ᵥ fun k => v ⟨J, (x, k)⟩) = (h.eigenvalues i : ℂ) • fun k => v ⟨J, (x, k)⟩ := by
        funext k; rw [← own x k]; rfl
      rw [this, dotProduct_smul, star_dot_self, smul_eq_mul, Complex.ofReal_mul]
    rw [b, Complex.ofReal_re] at a
    exact a
  have all : h.eigenvalues i * part_ h i J ≤ S.trace.re * part_ h i J := by
    rw [part_, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => less x
  rw [ch]
  have D0 : (0 : ℝ) ≤ (∏ l, d J l : ℕ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right all D0]

/-- **AN EDGE HIDES AT LEAST THE FLUX THAT GOES THROUGH IT.** Where a link is cut, both sides know
how much flux goes through; and which way that points neither can tell without the other, for the
frame there is free. So of each link the logarithm of `2 j + 1` is hidden, whatever else there is,
for the spin that goes through it, as likely as that is; and that adds up over all the links, as the
area does. It is never less than nothing: so gravity that comes by the heat of edges draws, and does
not push. -/
theorem edge_hides_the_flux {R : ∀ J l, ContUnitaryRep G (d J l)}
    (irr : ∀ J l, (R J l).IsSchurIrreducible) (kinds : DifferInKind R)
    {ρ : Matrix (Side d κ) (Side d κ) ℂ} (pos : ρ.PosSemidef) (one : ρ.trace = 1)
        (free : FrameIsFree R ρ) :
    ∑ J, chance ρ J * ∑ l, Real.log (d J l) ≤ hides pos.isHermitian := by
  set h := pos.isHermitian
  have most : ∀ J, chance ρ J ≤ 1 := fun J => by
    rw [← sum_chance one]
    exact Finset.single_le_sum (f := chance ρ) (fun J _ => chance_nonneg pos J) (Finset.mem_univ J)
  have each : ∀ i J, h.eigenvalues i * part_ h i J * ∑ l, Real.log (d J l) ≤ part_ h i J *
      Real.negMulLog (h.eigenvalues i) := by
    intro i J
    rcases (part_nonneg h i J).eq_or_lt with w | w
    · rw [← w]; simp
    rcases (pos.eigenvalues_nonneg i).eq_or_lt with e | e
    · rw [show h.eigenvalues i = 0 from e.symm]; simp
    have ne : ∀ l, d J l ≠ 0 := by
      intro l h0
      have : part_ h i J = 0 := by
        rw [part_, Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun x _ => by exact absurd (x l).2 (by simp [h0])
      exact w.ne' this
    have D : (0 : ℝ) < (∏ l, d J l : ℕ) := Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => ne l))
    have m : h.eigenvalues i * (∏ l, d J l : ℕ) ≤ 1 := by
      have a := way_at_most irr kinds pos free i J
      have : h.eigenvalues i * (∏ l, d J l : ℕ) * part_ h i J ≤ chance ρ J * part_ h i J := by
        nlinarith [a]
      exact (le_of_mul_le_mul_right this w).trans (most J)
    have lg : ∑ l, Real.log (d J l) = Real.log (∏ l, d J l : ℕ) := by
      rw [Nat.cast_prod, Real.log_prod fun l _ => Nat.cast_ne_zero.mpr (ne l)]
    have s : Real.log (h.eigenvalues i) + Real.log (∏ l, d J l : ℕ) ≤ 0 := by
      rw [← Real.log_mul e.ne' D.ne']
      exact Real.log_nonpos (mul_pos e D).le m
    rw [lg, Real.negMulLog]
    have we : 0 < part_ h i J * h.eigenvalues i := mul_pos w e
    nlinarith [mul_le_mul_of_nonneg_left s we.le]
  calc ∑ J, chance ρ J * ∑ l, Real.log (d J l) = ∑ J, ∑ i, h.eigenvalues i * part_ h i J * ∑ l,
        Real.log (d J l) := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [← sum_ways h J, Finset.sum_mul]
    _ ≤ ∑ J, ∑ i, part_ h i J * Real.negMulLog (h.eigenvalues i) :=
        Finset.sum_le_sum fun J _ => Finset.sum_le_sum fun i _ => each i J
    _ = hides h := by
        rw [Finset.sum_comm, hides, hidden]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, sum_part h i, one_mul]

/-- **SO WHAT IT HIDES GROWS WITH ITS AREA.** If flux goes through each of its links with a chance
of at least `q`, then it hides at least `q log 2` for each of them. -/
theorem edge_hides_as_its_area {R : ∀ J l, ContUnitaryRep G (d J l)}
    (irr : ∀ J l, (R J l).IsSchurIrreducible) (kinds : DifferInKind R)
    {ρ : Matrix (Side d κ) (Side d κ) ℂ} (pos : ρ.PosSemidef) (one : ρ.trace = 1)
        (free : FrameIsFree R ρ) {q : ℝ}
    (flows : ∀ l, q ≤ ∑ J, if 2 ≤ d J l then chance ρ J else 0) :
    Fintype.card L * (q * Real.log 2) ≤ hides pos.isHermitian := by
  refine le_trans ?_ (edge_hides_the_flux irr kinds pos one free)
  have : ∀ l, q * Real.log 2 ≤ ∑ J, chance ρ J * Real.log (d J l) := by
    intro l
    refine (mul_le_mul_of_nonneg_right (flows l) (Real.log_nonneg one_le_two)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun J _ => ?_
    split_ifs with h2
    · exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by exact_mod_cast h2))
        (chance_nonneg pos J)
    · rw [zero_mul]
      exact mul_nonneg (chance_nonneg pos J) (Real.log_natCast_nonneg _)
  calc (Fintype.card L : ℝ) * (q * Real.log 2) = ∑ _l : L, q * Real.log 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l, ∑ J, chance ρ J * Real.log (d J l) := Finset.sum_le_sum fun l _ => this l
    _ = ∑ J, chance ρ J * ∑ l, Real.log (d J l) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun J _ => by rw [Finset.mul_sum]

end Edge

section Warm

/-- **GRAVITY FROM WARM EDGES.** Let each of nine edges be as warm as `ħ a / 2π`, for one who goes
faster and faster by `a` [Unruh]; and let what goes over it bring the heat `a (ρ + p)`. If what is
hidden there does not change by a small step, what the wave hides and what the edge's own area hides
taken together, `η` for each bit of it, then Einstein's equation holds, and time follows from space.
That the heat pays is not put in here: it follows from that the edge is warm (`heat_pays_iff_warm`).
-/
theorem gravity_from_warm_edges {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) {ħ η ρ p : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (a : Fin 9 → ℝ) (ha : ∀ i, a i ≠ 0) {ι : Fin 9 → Type*} [∀ i, Fintype (ι i)]
        [∀ i, Nonempty (ι i)] (E δ : ∀ i, ι i → ℝ) (hδ : ∀ i, ∑ w, δ i w = 0)
    (heat : ∀ i, ∑ w, δ i w * E i w = a i * (ρ + p))
    (still : ∀ i, HasDerivAt (fun t : ℝ => hidden (fun w => warmAs (E i) (ħ * a i / (2 * Real.pi)) w
        + t * δ i w) - t * (η * draws A B C (ray i))) 0 0) :
    ∃ G : ℝ, G = 1 / (4 * ħ * η) ∧ A = B - (8 * Real.pi * G / 2 * (ρ + p)) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ C = C.transpose := by
  refine gravity_from_the_heat_of_edges hA hB hħ hη a ha fun i => ?_
  have T0 : ħ * a i / (2 * Real.pi) ≠ 0 := div_ne_zero (mul_ne_zero hħ.ne' (ha i)) (by positivity)
  have w := (heat_pays_iff_warm (E i) (T := ħ * a i / (2 * Real.pi)) (warmAs_pos (E i) _)
      (sum_warmAs (E i) _)).mpr rfl (δ i) (hδ i)
  have s : HasDerivAt (fun t : ℝ => hidden (fun w => warmAs (E i) (ħ * a i / (2 * Real.pi)) w + t *
      δ i w)) (η * draws A B C (ray i)) 0 := by
    have s := (still i).add ((hasDerivAt_id (0 : ℝ)).mul_const (η * draws A B C (ray i)))
    rw [zero_add, one_mul] at s
    refine s.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp
  have u := w.unique s
  rw [heat i] at u
  rw [div_eq_iff T0] at u
  rw [u]; ring

/-- **GRAVITY DRAWS, AND IS NO STRONGER THAN THE FLUX ALLOWS.** If an edge hides `η` for each bit of
its area, and cuts `n` links there, through each of which flux goes with a chance of at least `q`
(`edge_hides_as_its_area`), then gravity has the right sign, and is at most `1 / (4 ħ n q log 2)`.
-/
theorem gravity_draws {ħ η n q : ℝ} (hħ : 0 < ħ) (hn : 0 < n) (hq : 0 < q)
    (flux : n * (q * Real.log 2) ≤ η) :
    0 < 1 / (4 * ħ * η) ∧ 1 / (4 * ħ * η) ≤ 1 / (4 * ħ * (n * (q * Real.log 2))) := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  have f : 0 < n * (q * Real.log 2) := by positivity
  have e : 0 < η := f.trans_le flux
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left flux (by positivity))⟩

/-- And the other way round: if gravity is as strong as `G`, then a lattice whose links lie `s`
apart is no finer than `4 q log 2` times the square of Planck's length, `ħ G`. -/
theorem lattice_no_finer {ħ η G s q : ℝ} (hħ : 0 < ħ) (hs : 0 < s) (hq : 0 < q)
    (is : G = 1 / (4 * ħ * η)) (flux : 1 / s ^ 2 * (q * Real.log 2) ≤ η) :
    4 * q * Real.log 2 * (ħ * G) ≤ s ^ 2 := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  have f : 0 < 1 / s ^ 2 * (q * Real.log 2) := by positivity
  have e : 0 < η := f.trans_le flux
  have g : ħ * G * (4 * η) = 1 := by rw [is]; field_simp
  have b : q * Real.log 2 ≤ η * s ^ 2 := by
    have := mul_le_mul_of_nonneg_right flux (sq_nonneg s)
    have c : 1 / s ^ 2 * (q * Real.log 2) * s ^ 2 = q * Real.log 2 := by field_simp
    linarith
  have G0 : 0 < ħ * G := by rw [is]; positivity
  nlinarith [mul_le_mul_of_nonneg_left b (mul_pos (by norm_num : (0 : ℝ) < 4) G0).le]

end Warm

section Spin

/-- The turns that III's wave is made of. -/
abbrev Turns := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- In how many ways flux may point: two for that of spin one half, and one for none. -/
def wide (b : Bool) : ℕ := cond b 2 1

/-- A quarter turn about the one axis, twice as far for a spin; and one about another. -/
noncomputable def turnZ : Turns := ⟨!![Complex.I, 0; 0, -Complex.I], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]⟩

noncomputable def turnY : Turns := ⟨!![0, 1; -1, 0], by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]⟩

/-- How flux of spin one half goes with the turns: as they are; and none goes with none of them. -/
noncomputable def fluxOf : ∀ b : Bool, ContUnitaryRep Turns (wide b)
  | true =>
    { ρ := fun g => (g.1 : Matrix (Fin 2) (Fin 2) ℂ)
      ρ_one := rfl
      ρ_mul := fun _ _ => rfl
      ρ_unitary := fun g => Matrix.mem_unitaryGroup_iff.mp
          (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
      ρ_cont := fun i j => (continuous_apply j).comp ((continuous_apply i).comp
          continuous_subtype_val) }
  | false =>
    { ρ := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)
      ρ_one := rfl
      ρ_mul := fun _ _ => (Matrix.one_mul _).symm
      ρ_unitary := fun _ =>
          (by simp : (1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = 1)
      ρ_cont := fun _ _ => continuous_const }

theorem number_of_two (M : Matrix (Fin 2) (Fin 2) ℂ) (z : turnZ.1 * M = M * turnZ.1)
    (y : turnY.1 * M = M * turnY.1) : ∃ c : ℂ, M = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have z01 := congr_fun (congr_fun z 0) 1
  have z10 := congr_fun (congr_fun z 1) 0
  have y01 := congr_fun (congr_fun y 0) 1
  simp [turnZ, turnY, Matrix.mul_apply, Fin.sum_univ_two] at z01 z10 y01
  have I0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have a : M 0 1 = 0 := by
    have : (2 * Complex.I) * M 0 1 = 0 := by linear_combination z01
    simpa [I0] using this
  have b : M 1 0 = 0 := by
    have : (2 * Complex.I) * M 1 0 = 0 := by linear_combination -z10
    simpa [I0] using this
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, y01]

theorem number_of_one (M : Matrix (Fin 1) (Fin 1) ℂ) : ∃ c : ℂ, M = c •
    (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i; fin_cases j; simp

theorem none_from_none (M : Matrix (Fin 1) (Fin 2) ℂ) (z : (1 : Matrix (Fin 1) (Fin 1) ℂ) * M = M *
    turnZ.1) : M = 0 := by
  have ni : (Complex.I : ℂ) - 1 ≠ 0 := fun h => by simpa using congr_arg Complex.re h
  have nj : (-Complex.I : ℂ) - 1 ≠ 0 := fun h => by simpa using congr_arg Complex.re h
  have a := congr_fun (congr_fun z 0) 0
  have b := congr_fun (congr_fun z 0) 1
  simp [turnZ, Matrix.mul_apply, Fin.sum_univ_two] at a b
  ext i j
  fin_cases i; fin_cases j
  · exact (mul_eq_zero.mp (show M 0 0 * (Complex.I - 1) = 0 by linear_combination -a)).resolve_right
      ni
  · exact (mul_eq_zero.mp (show M 0 1 * (-Complex.I - 1) = 0
      by linear_combination -b)).resolve_right nj

theorem none_to_none (M : Matrix (Fin 2) (Fin 1) ℂ) (z : turnZ.1 * M = M *
    (1 : Matrix (Fin 1) (Fin 1) ℂ)) : M = 0 := by
  have ni : (Complex.I : ℂ) - 1 ≠ 0 := fun h => by simpa using congr_arg Complex.re h
  have nj : (-Complex.I : ℂ) - 1 ≠ 0 := fun h => by simpa using congr_arg Complex.re h
  have a := congr_fun (congr_fun z 0) 0
  have b := congr_fun (congr_fun z 1) 0
  simp [turnZ, Matrix.mul_apply, Fin.sum_univ_two] at a b
  ext i j
  fin_cases j; fin_cases i
  · exact (mul_eq_zero.mp (show M 0 0 * (Complex.I - 1) = 0 by linear_combination a)).resolve_right
      ni
  · exact (mul_eq_zero.mp (show M 1 0 * (-Complex.I - 1) = 0 by linear_combination b)).resolve_right
      nj

theorem flux_is_whole : ∀ b, (fluxOf b).IsSchurIrreducible
  | true => fun M h => number_of_two M (h turnZ) (h turnY)
  | false => fun M _ => number_of_one M

theorem no_way_between : ∀ b b' : Bool, b ≠ b' → ∀ M : Matrix (Fin (wide b)) (Fin (wide b')) ℂ,
    (∀ g, (fluxOf b).ρ g * M = M * (fluxOf b').ρ g) → M = 0
  | true, true, h => absurd rfl h
  | false, false, h => absurd rfl h
  | true, false, _ => fun M h => none_to_none M (h turnZ)
  | false, true, _ => fun M h => none_from_none M (h turnZ)

theorem flux_or_none {L : Type*} : DifferInKind fun (J : L → Bool) l => fluxOf (J l) :=
    fun J J' hJ =>
  let ⟨l, hl⟩ := Function.ne_iff.mp hJ
  ⟨l, no_way_between (J l) (J' l) hl⟩

/-- **III'S OWN WAVE.** The wave is made of the turns SU(2), and what goes through its links is flux
of spin one half, or none, where the dial is low. If flux goes through each of the links that an
edge cuts with a chance of at least `q`, the edge hides at least `q log 2` for each of them. -/
theorem wave_edge_hides {L : Type*} [Fintype L] [DecidableEq L] {κ : (L → Bool) → Type*}
    [∀ J, Fintype (κ J)] [∀ J, DecidableEq (κ J)]
    {ρ : Matrix (Side (fun (J : L → Bool) l => wide (J l)) κ)
        (Side (fun (J : L → Bool) l => wide (J l)) κ) ℂ}
    (pos : ρ.PosSemidef) (one : ρ.trace = 1) (free : FrameIsFree
        (fun (J : L → Bool) l => fluxOf (J l)) ρ) {q : ℝ}
    (flows : ∀ l, q ≤ ∑ J : L → Bool, if J l then chance ρ J else 0) :
    Fintype.card L * (q * Real.log 2) ≤ hides pos.isHermitian := by
  refine edge_hides_as_its_area (R := fun (J : L → Bool) l => fluxOf (J l))
      (fun J l => flux_is_whole (J l)) flux_or_none pos one free fun l => (flows l).trans
          (le_of_eq ?_)
  refine Finset.sum_congr rfl fun J _ => ?_
  cases J l <;> simp [wide]

end Spin

/-! ## 9. Once round -/

section Turned
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- What goes with everything is a number. -/
theorem number_of_all [Nonempty ι] {S : Matrix ι ι ℂ} (h : ∀ B : Matrix ι ι ℂ, B * S = S * B) : ∃ c
    : ℂ, S = c • (1 : Matrix ι ι ℂ) := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  refine ⟨S o o, ?_⟩
  ext i j
  have e := congr_fun (congr_fun (h (Matrix.single i o 1)) i) j
  have f := congr_fun (congr_fun (h (Matrix.single o i 1)) o) j
  simp [Matrix.mul_apply, Matrix.single_apply] at e f
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij
    simpa using f
  · simp only [hij, ite_false]
    have := congr_fun (congr_fun (h (Matrix.single i i 1)) i) j
    simpa [Matrix.mul_apply, Matrix.single_apply, hij, Ne.symm hij] using this

/-- **ROUND ONCE, AND ALL IS BACK.** Let `T` take what lies on this side of an edge once all the way
round it. Where all looks the same from every side, that is as if nothing had been done, and only
what came first comes last now. Then what is known of this side is `T` itself, and nothing else. -/
theorem side_is_the_full_turn [Nonempty ι] {T T' ρ : Matrix ι ι ℂ} (back : T * T' = 1)
    (one : ρ.trace = 1)
    (round_ : ∀ A B : Matrix ι ι ℂ, (ρ * A * (T * B * T')).trace = (ρ * B * A).trace) : ∃ c : ℂ, ρ =
        c • T ∧ c * T.trace = 1 := by
  have back' : T' * T = 1 := mul_eq_one_comm.mp back
  have eq : ∀ B, T * B * T' * ρ = ρ * B := by
    intro B
    ext i j
    have := round_ (Matrix.single j i 1) B
    have l : (ρ * Matrix.single j i 1 * (T * B * T')).trace = (T * B * T' * ρ) i j := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_single]
      simp
    have r : (ρ * B * Matrix.single j i 1).trace = (ρ * B) i j := by
      rw [Matrix.trace_mul_single]
      simp
    rw [l, r] at this
    exact this
  obtain ⟨c, hc⟩ := number_of_all (S := T' * ρ) fun B => by
    have := congr_arg (fun M => T' * M) (eq B)
    simp only [← Matrix.mul_assoc, back', Matrix.one_mul] at this
    rw [← Matrix.mul_assoc, this]
  refine ⟨c, ?_, ?_⟩
  · have := congr_arg (fun M => T * M) hc
    simpa [← Matrix.mul_assoc, back] using this
  · have := congr_arg (fun M => T * M) hc
    have : ρ = c • T := by simpa [← Matrix.mul_assoc, back] using this
    rw [← one, this, Matrix.trace_smul, smul_eq_mul]

/-- **AN EDGE IS WARM.** Let `k` tell how much each way to be on this side goes when all is turned
about the edge, and let once round be as if nothing had been done. Then this side is as warm as `ħ a
/ 2π` for one who goes faster and faster by `a`: for he stays at one distance from the edge, `1 /
a`, and what each way to be costs him is `ħ a k`. So the second of the three things that the road by
heat takes comes from this, that the wave looks the same from every side, as
`o4_invariant_of_one_turn_at_short_separations` has it [Unruh; Bisognano and Wichmann]. -/
theorem edge_is_warm [Nonempty ι] (k : ι → ℝ) {ħ a : ℝ} (hħ : ħ ≠ 0) (ha : a ≠ 0) {ρ : Matrix ι ι ℂ}
    (one : ρ.trace = 1)
    (round_ : ∀ A B : Matrix ι ι ℂ, (ρ * A * (diagonal (fun w =>
        ((Real.exp (-(2 * Real.pi * k w)) : ℝ) : ℂ)) * B * diagonal
            (fun w => ((Real.exp (2 * Real.pi * k w) : ℝ) : ℂ)))).trace = (ρ * B * A).trace) :
    ρ = diagonal fun w => ((warmAs (fun w => ħ * a * k w) (ħ * a / (2 * Real.pi)) w : ℝ) : ℂ) := by
  have back : diagonal (fun w => ((Real.exp (-(2 * Real.pi * k w)) : ℝ) : ℂ)) * diagonal
      (fun w => ((Real.exp (2 * Real.pi * k w) : ℝ) : ℂ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext w
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  obtain ⟨c, hc, hT⟩ := side_is_the_full_turn back one round_
  have e : ∀ w, -(ħ * a * k w) / (ħ * a / (2 * Real.pi)) = -(2 * Real.pi * k w) := by
    intro w
    have := Real.pi_pos.ne'
    field_simp
  have pos : 0 < ∑ w, Real.exp (-(2 * Real.pi * k w)) := Finset.sum_pos (fun _ _ => Real.exp_pos _)
      Finset.univ_nonempty
  have t : (diagonal (fun w => ((Real.exp (-(2 * Real.pi * k w)) : ℝ) : ℂ))).trace =
      ((∑ w, Real.exp (-(2 * Real.pi * k w)) : ℝ) : ℂ) := by
    simp [Matrix.trace_diagonal]
  rw [t] at hT
  have ci : c = (((∑ w, Real.exp (-(2 * Real.pi * k w)))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_left hT
  rw [hc, ci]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, warmAs, e]
    rw [← Complex.ofReal_mul, div_eq_inv_mul]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- **GRAVITY FROM ONCE ROUND.** All of it together. At each of nine edges let once round be as if
nothing had been done; let what goes over it bring the heat `a (ρ + p)`; and let what is hidden
there not change by a small step, what the wave hides and what the edge's own area hides taken
together. Then Einstein's equation holds, and time follows from space. That an edge is warm, and
that the heat pays, is not put in: the one follows from the full turn (`edge_is_warm`), the other
from that (`heat_pays_iff_warm`). What is left to be told is one number, `η`, how much each bit of
an edge hides; that is how strong gravity is. -/
theorem gravity_from_the_full_turn {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A)
    (hB : B.transpose = B) {ħ η ρ p : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (a : Fin 9 → ℝ) (ha : ∀ i, a i ≠ 0) {ι : Fin 9 → Type*} [∀ i, Fintype (ι i)]
        [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
    (k δ : ∀ i, ι i → ℝ) (side : ∀ i, Matrix (ι i) (ι i) ℂ) (one : ∀ i, (side i).trace = 1)
    (round_ : ∀ i, ∀ X Y : Matrix (ι i) (ι i) ℂ, (side i * X *
        (diagonal (fun w => ((Real.exp (-(2 * Real.pi * k i w)) : ℝ) : ℂ)) * Y * diagonal
            (fun w => ((Real.exp (2 * Real.pi * k i w) : ℝ) : ℂ)))).trace = (side i * Y * X).trace)
    (hδ : ∀ i, ∑ w, δ i w = 0) (heat : ∀ i, ∑ w, δ i w * (ħ * a i * k i w) = a i * (ρ + p))
    (still : ∀ i, HasDerivAt (fun t : ℝ => hidden (fun w => (side i w w).re + t * δ i w) - t *
        (η * draws A B C (ray i))) 0 0) :
    ∃ G : ℝ, G = 1 / (4 * ħ * η) ∧ A = B - (8 * Real.pi * G / 2 * (ρ + p)) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ C = C.transpose := by
  refine gravity_from_warm_edges hA hB hħ hη a ha (fun i w => ħ * a i * k i w) δ hδ heat fun i => ?_
  have e : ∀ w, (side i w w).re = warmAs (fun w => ħ * a i * k i w) (ħ * a i / (2 * Real.pi)) w :=
      by
    intro w
    rw [edge_is_warm (k i) hħ.ne' (ha i) (one i) (round_ i), Matrix.diagonal_apply_eq,
        Complex.ofReal_re]
  have s := still i
  simp only [e] at s
  exact s

end Turned

/-- **THE HOLE PAYS AS EVERY EDGE DOES.** The hole of the weight `M` has a rim of the area `4 π (2 G
M)²`, and one who stays there is drawn, as it is told from far off, by `1 / (4 G M)`. If each bit of
its rim hides `η`, as each bit of every edge does, and `G` is what follows from that, then the hole
is as warm as `ħ / (8 π G M)` [Hawking], hides `4 π G M² / ħ` [Bekenstein], and whatever falls in
pays for what is hidden then with all its weight. -/
theorem hole_pays {ħ η M G T : ℝ} (hħ : 0 < ħ) (hη : 0 < η) (hM : 0 < M) (is : G = 1 / (4 * ħ * η))
    (warm : T = ħ * (1 / (4 * G * M)) / (2 * Real.pi)) :
    T = ħ / (8 * Real.pi * G * M) ∧ η * (4 * Real.pi * (2 * G * M) ^ 2) = 4 * Real.pi * G * M ^ 2 /
        ħ ∧
      HasDerivAt (fun m : ℝ => η * (4 * Real.pi * (2 * G * m) ^ 2)) (1 / T) M := by
  have π0 := Real.pi_pos
  have G0 : 0 < G := by rw [is]; positivity
  have e : η = 1 / (4 * ħ * G) := by rw [is]; field_simp
  have t : T = ħ / (8 * Real.pi * G * M) := by rw [warm]; field_simp; ring
  refine ⟨t, ?_, ?_⟩
  · rw [e]; field_simp; ring
  · have d : HasDerivAt (fun m : ℝ => η * (4 * Real.pi * (2 * G * m) ^ 2))
      (η * (4 * Real.pi * (2 * (2 * G * M) * (2 * G)))) M := by
      have l : HasDerivAt (fun m : ℝ => 2 * G * m) (2 * G) M := by
        simpa using (hasDerivAt_id M).const_mul (2 * G)
      have q := l.pow 2
      simpa using (q.const_mul (4 * Real.pi)).const_mul η
    convert d using 1
    rw [t, e]
    field_simp
    ring

/-! ## 10. There is only one law -/

section Only

/-- The quarter turns of space about its three axes: the turns that a lattice has. -/
def quarter : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ :=
  ![!![1, 0, 0; 0, 0, -1; 0, 1, 0], !![0, 0, 1; 0, 1, 0; -1, 0, 0], !![0, -1, 0; 1, 0, 0; 0, 0, 1]]

/-- **NO WAY IS SPECIAL.** A rule that tells one number from a bend, twice as much from twice the
bend, and the same after any quarter turn of a lattice, tells nothing but how much it is bent in
all. So the turns that a lattice has are enough for this, and no others need be asked for. -/
theorem no_way_is_special (f : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ)
    (same : ∀ (k : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℝ), f (quarter k * M * (quarter k).transpose)
        = f M) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    f M = f 1 / 3 * M.trace := by
  have sum : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, f M = ∑ i, ∑ j, M i j * f (Matrix.single i j 1) := by
    intro M
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  generalize hg : (fun i j => f (Matrix.single i j 1) : Fin 3 → Fin 3 → ℝ) = g at *
  have sum' : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, f M = ∑ i, ∑ j, M i j * g i j := by
    intro M; rw [sum M, ← hg]
  have rel : ∀ (k : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℝ), ∑ i, ∑ j,
      (quarter k * M * (quarter k).transpose) i j * g i j = ∑ i, ∑ j, M i j * g i j := by
    intro k M
    rw [← sum', ← sum', same]
  have e01 := rel 0 !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  have e02 := rel 0 !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  have e10 := rel 0 !![0, 0, 0; 1, 0, 0; 0, 0, 0]
  have e20 := rel 0 !![0, 0, 0; 0, 0, 0; 1, 0, 0]
  have e12 := rel 2 !![0, 0, 0; 0, 0, 1; 0, 0, 0]
  have e21 := rel 2 !![0, 0, 0; 0, 0, 0; 0, 1, 0]
  have e11 := rel 0 !![0, 0, 0; 0, 1, 0; 0, 0, 0]
  have e00 := rel 2 !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  simp [quarter, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_succ] at e01 e02 e10 e20 e12 e21 e11 e00
  have z01 : g 0 1 = 0 := by linarith
  have z02 : g 0 2 = 0 := by linarith
  have z10 : g 1 0 = 0 := by linarith
  have z20 : g 2 0 = 0 := by linarith
  have z12 : g 1 2 = 0 := by linarith
  have z21 : g 2 1 = 0 := by linarith
  have one := sum' 1
  have all := sum' M
  simp [Fin.sum_univ_succ, Matrix.one_apply, z01, z02, z10, z20, z12, z21] at one all
  rw [all, one, Matrix.trace_fin_three]
  have g1 : g 1 1 = g 0 0 := by linarith
  have g2 : g 2 2 = g 0 0 := by linarith
  rw [g1, g2]
  ring

/-- How much there is, as the bend tells it to one who is at rest: `α` times what the planes of time
are bent in all, and `β` times what those of space are. By `no_way_is_special` there is no other
rule that is told by the bend itself and by nothing else, and has no way that is special. -/
def toldBy (α β : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := α * A.trace + β * B.trace

/-- The planes of time and of space of a world that is evenly full and stays so, as large as `a`,
where that goes by `a₁` and is drawn by `a₂` (`star_law`). -/
noncomputable def timeOf (a a₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := (a₂ / a) • 1
noncomputable def spaceOf (a a₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := ((1 + a₁ ^ 2) / a ^ 2) • 1

/-- **THERE IS ONLY ONE LAW.** Let the bend tell how much there is, by one of these rules; and let
it tell how hard that pushes, by any rule whatever, `push`. If nothing is ever lost, however such a
world may move, then the planes of time have no say in how much there is: `α = 0`, and what there is
is `β` times what the space across is bent. That was the law of space, which had to be taken before
(`time_from_space`). -/
theorem only_one_law {α β : ℝ} {push : ℝ → ℝ → ℝ}
    (kept : ∀ (a a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ), 0 < a t → (∀ s, HasDerivAt a (a₁ s) s) →
        (∀ s, HasDerivAt a₁ (a₂ s) s) → (∀ s, HasDerivAt a₂ (a₃ s) s) →
      HasDerivAt (fun s => toldBy α β (timeOf (a s) (a₂ s)) (spaceOf (a s) (a₁ s)))
        (-3 * (a₁ t / a t) * (toldBy α β (timeOf (a t) (a₂ t)) (spaceOf (a t) (a₁ t)) + push
            (a₂ t / a t) ((1 + a₁ t ^ 2) / a t ^ 2))) t) :
    α = 0 := by
  -- Two worlds that are as large at one moment, go as fast and are drawn as hard; but the one will
  -- be drawn harder in the next.
  have world : ∀ c : ℝ, 3 * α * c - 12 * β = -3 * (6 * β + push 0 2) := by
    intro c
    have h₀ : ∀ s : ℝ, HasDerivAt (fun s => 1 + s + c * s ^ 3 / 6) (1 + c * s ^ 2 / 2) s := by
      intro s
      refine (((hasDerivAt_id s).const_add 1).add (((hasDerivAt_pow 3 s).const_mul c).div_const
          6)).congr_deriv ?_
      norm_num; ring
    have h₁ : ∀ s : ℝ, HasDerivAt (fun s => 1 + c * s ^ 2 / 2) (c * s) s := by
      intro s
      refine ((((hasDerivAt_pow 2 s).const_mul c).div_const 2).const_add 1).congr_deriv ?_
      norm_num; ring
    have h₂ : ∀ s : ℝ, HasDerivAt (fun s => c * s) c s := by
      intro s
      simpa using (hasDerivAt_id s).const_mul c
    have k := kept _ _ _ (fun _ => c) 0 (by norm_num) h₀ h₁ h₂
    have a0 : (1 : ℝ) + 0 + c * 0 ^ 3 / 6 ≠ 0 := by norm_num
    have d : HasDerivAt (fun s => toldBy α β (timeOf (1 + s + c * s ^ 3 / 6) (c * s))
        (spaceOf (1 + s + c * s ^ 3 / 6) (1 + c * s ^ 2 / 2))) (3 * α * c - 12 * β) 0 := by
      have e : (fun s : ℝ => toldBy α β (timeOf (1 + s + c * s ^ 3 / 6) (c * s))
          (spaceOf (1 + s + c * s ^ 3 / 6) (1 + c * s ^ 2 / 2))) =
          fun s => α * (3 * (c * s / (1 + s + c * s ^ 3 / 6))) + β * (3 *
              ((1 + (1 + c * s ^ 2 / 2) ^ 2) / (1 + s + c * s ^ 3 / 6) ^ 2)) := by
        funext s
        simp only [toldBy, timeOf, spaceOf, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
            smul_eq_mul]
        push_cast
        ring
      rw [e]
      refine ((((h₂ 0).div (h₀ 0) a0).const_mul 3).const_mul α |>.add
          (((((((h₁ 0).pow 2).const_add 1).div ((h₀ 0).pow 2) (pow_ne_zero 2 a0))).const_mul
              3).const_mul β)).congr_deriv ?_
      norm_num
      ring
    have u := d.unique k
    rw [u]
    simp only [toldBy, timeOf, spaceOf, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul]
    norm_num
    ring_nf
  have w₀ := world 0
  have w₁ := world 1
  linarith

/-- **AND IT IS EINSTEIN'S.** If each who looks on is told how much there is by the same rule, from
the bend as he has it (all the planes together are bent by the same for each of them, `A.trace +
B.trace`), and nothing is ever lost, then time is bent as the space across from it, less `(ρ + p) /
2 β`; and what is there pulls with `ρ + 3 p`. Nothing is left open but the one number `β`: how stiff
space is, `1 / (8 π G)`. So a lattice that can bend has only one law for its large bends, whatever
it is made of [for all bends, not only the evenly full ones, that is Vermeil's, Weyl's and Cartan's;
and Lovelock's]. -/
theorem the_law_is_einsteins {α β : ℝ} {push : ℝ → ℝ → ℝ} (hβ : β ≠ 0)
    (kept : ∀ (a a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ), 0 < a t → (∀ s, HasDerivAt a (a₁ s) s) →
        (∀ s, HasDerivAt a₁ (a₂ s) s) → (∀ s, HasDerivAt a₂ (a₃ s) s) →
      HasDerivAt (fun s => toldBy α β (timeOf (a s) (a₂ s)) (spaceOf (a s) (a₁ s)))
        (-3 * (a₁ t / a t) * (toldBy α β (timeOf (a t) (a₂ t)) (spaceOf (a t) (a₁ t)) + push
            (a₂ t / a t) ((1 + a₁ t ^ 2) / a t ^ 2))) t)
    {A B C : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose = A) (hB : B.transpose = B) {ρ p : ℝ}
    (same : ∀ n, ρ * looksOn n 0 ^ 2 + p * (looksOn n 1 ^ 2 + looksOn n 2 ^ 2 + looksOn n 3 ^ 2) =
      α * (A.trace + B.trace - spaceFor (curvBlockL A B C) (looksOn n)) + β * spaceFor
          (curvBlockL A B C) (looksOn n)) :
    A = B - (1 / β / 2 * (ρ + p)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ C = C.transpose ∧
      A.trace = -(1 / β / 2) * (ρ + 3 * p) ∧ B.trace = 1 / β * ρ := by
  have h := only_one_law kept
  refine time_from_space_real hA hB fun n => ?_
  have s := same n
  rw [h, zero_mul, zero_add] at s
  rw [s]
  field_simp

end Only

/-! ## 11. Mass is light that crosses light -/

section Mass
variable {ι : Type*} [Fintype ι]

/-- How much light there is in all, and how much of it goes each way. Each ray has the energy `e i`,
and goes the way `n i`. -/
noncomputable def goesOn (e : ι → ℝ) (n : ι → Fin 3 → ℝ) (a : Fin 3) : ℝ := ∑ i, e i * n i a

/-- The square of what many rays weigh together: of all their energy, less what goes on. -/
noncomputable def weighs (e : ι → ℝ) (n : ι → Fin 3 → ℝ) : ℝ :=
    (∑ i, e i) ^ 2 - ∑ a, goesOn e n a ^ 2

/-- **MASS IS LIGHT THAT CROSSES LIGHT.** No ray weighs anything. What many weigh together is only
by how much their ways differ, two and two. -/
theorem mass_is_light_that_crosses (e : ι → ℝ) (n : ι → Fin 3 → ℝ) (one : ∀ i, ∑ a, n i a ^ 2 = 1) :
    weighs e n = 1 / 2 * ∑ i, ∑ j, e i * e j * ∑ a, (n i a - n j a) ^ 2 := by
  have sq : ∀ i j, ∑ a, (n i a - n j a) ^ 2 = 2 - 2 * ∑ a, n i a * n j a := by
    intro i j
    have : ∑ a, (n i a - n j a) ^ 2 = ∑ a, n i a ^ 2 + ∑ a, n j a ^ 2 - 2 * ∑ a, n i a * n j a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, one, one]; ring
  have l : ∑ i, ∑ j, e i * e j * ∑ a, (n i a - n j a) ^ 2 = 2 * (∑ i, e i) ^ 2 - 2 * ∑ a, goesOn e n
      a ^ 2 := by
    simp only [sq, mul_sub]
    have r : ∀ a, goesOn e n a ^ 2 = ∑ i, ∑ j, (e i * n i a) * (e j * n j a) :=
        fun a => by rw [goesOn, pow_two, Finset.sum_mul_sum]
    have p : ∑ i, ∑ j, e i * e j * (2 * ∑ a, n i a * n j a) = 2 * ∑ a, goesOn e n a ^ 2 := by
      calc ∑ i, ∑ j, e i * e j * (2 * ∑ a, n i a * n j a) = ∑ i, ∑ j, ∑ a, 2 *
            ((e i * n i a) * (e j * n j a)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ i, ∑ a, ∑ j, 2 * ((e i * n i a) * (e j * n j a)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ j, 2 * ((e i * n i a) * (e j * n j a)) := Finset.sum_comm
        _ = 2 * ∑ a, goesOn e n a ^ 2 := by simp only [r, Finset.mul_sum]
    have q : ∑ i, ∑ j, e i * e j * 2 = 2 * (∑ i, e i) ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Finset.sum_sub_distrib, p, q]
  rw [weighs, l]; ring

/-- Light that all goes one way weighs nothing, however much there is of it and however high its
tone: so it never makes a hole. And if it weighs nothing, it all goes one way. -/
theorem one_way_weighs_nothing {e : ι → ℝ} {n : ι → Fin 3 → ℝ} (one : ∀ i, ∑ a, n i a ^ 2 = 1)
    (some_ : ∀ i, 0 < e i) :
    weighs e n = 0 ↔ ∀ i j, n i = n j := by
  rw [mass_is_light_that_crosses e n one]
  have pos : ∀ i j, 0 ≤ e i * e j * ∑ a, (n i a - n j a) ^ 2 :=
      fun i j => mul_nonneg (mul_pos (some_ i) (some_ j)).le
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · intro h i j
    have z : ∑ i, ∑ j, e i * e j * ∑ a, (n i a - n j a) ^ 2 = 0 := by linarith
    have zi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => pos i j).mp
        z i (Finset.mem_univ i)
    have zj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => pos i j).mp zi j (Finset.mem_univ j)
    have s := (mul_eq_zero.mp zj).resolve_left (mul_pos (some_ i) (some_ j)).ne'
    funext a
    have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp s a (Finset.mem_univ a)
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  · intro h
    have : ∀ i j, e i * e j * ∑ a, (n i a - n j a) ^ 2 = 0 := fun i j => by rw [h i j]; simp
    simp [this]

/-- And light that comes from all sides as strongly weighs all that it is. -/
theorem from_all_sides_weighs_all {e : ι → ℝ} {n : ι → Fin 3 → ℝ} (all : ∀ a, goesOn e n a = 0) :
    weighs e n = (∑ i, e i) ^ 2 := by
  simp [weighs, all]

/-- How much of it there is for one who goes by at `u`, by his own time: `u₀` tells how much slower
that goes. -/
noncomputable def seenBy (e : ι → ℝ) (n : ι → Fin 3 → ℝ) (u₀ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
    ∑ i, e i * (u₀ - ∑ a, u a * n i a)

theorem seenBy_eq (e : ι → ℝ) (n : ι → Fin 3 → ℝ) (u₀ : ℝ) (u : Fin 3 → ℝ) : seenBy e n u₀ u = u₀ *
    ∑ i, e i - ∑ a, u a * goesOn e n a := by
  simp only [seenBy, goesOn, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

/-- **NO ONE SEES LESS THAN WHAT IT WEIGHS.** However one goes, one finds at least as much of it as
that: so what light weighs is so for all, and its tone is not. -/
theorem no_one_sees_less {e : ι → ℝ} {n : ι → Fin 3 → ℝ} (one : ∀ i, ∑ a, n i a ^ 2 = 1)
    (some_ : ∀ i, 0 ≤ e i) {u₀ : ℝ} {u : Fin 3 → ℝ} (u0 : 0 < u₀) (goes : u₀ ^ 2 = 1 + ∑ a, u a ^ 2)
        :
    Real.sqrt (weighs e n) ≤ seenBy e n u₀ u := by
  rw [seenBy_eq]
  set E := ∑ i, e i with hE
  set S := ∑ a, u a * goesOn e n a with hS
  set P := ∑ a, goesOn e n a ^ 2 with hP
  set U := ∑ a, u a ^ 2 with hU
  have E0 : 0 ≤ E := Finset.sum_nonneg fun i _ => some_ i
  have U0 : 0 ≤ U := Finset.sum_nonneg fun a _ => sq_nonneg _
  have P0 : 0 ≤ P := Finset.sum_nonneg fun a _ => sq_nonneg _
  have cs : S ^ 2 ≤ U * P := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have w0 : 0 ≤ E ^ 2 - P := by
    have : weighs e n = E ^ 2 - P := rfl
    rw [← this, mass_is_light_that_crosses e n one]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (some_ i) (some_ j)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have big : S ≤ u₀ * E := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg u0.le E0) |>.2
    calc S ^ 2 ≤ U * P := cs
      _ ≤ u₀ ^ 2 * E ^ 2 := by nlinarith
      _ = (u₀ * E) ^ 2 := by ring
  have key : E ^ 2 - P ≤ (u₀ * E - S) ^ 2 := by
    rcases U0.eq_or_lt with h | h
    · have : S ^ 2 ≤ 0 := by rw [← h, zero_mul] at cs; exact cs
      have S0 : S = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
      rw [S0, sub_zero, mul_pow, goes, ← h]; nlinarith
    · have id : U * (u₀ * E - S) ^ 2 - U * (E ^ 2 - P) = (U * E - u₀ * S) ^ 2 + (U * P - S ^ 2) :=
        by
        linear_combination (U * E ^ 2 - S ^ 2) * goes
      have : U * (E ^ 2 - P) ≤ U * (u₀ * E - S) ^ 2 := by linarith [sq_nonneg (U * E - u₀ * S)]
      exact le_of_mul_le_mul_left this h
  calc Real.sqrt (weighs e n) ≤ Real.sqrt ((u₀ * E - S) ^ 2) := Real.sqrt_le_sqrt key
    _ = u₀ * E - S := Real.sqrt_sq (by linarith)

/-- **BUT ONE WAY LIGHT IS AS RED AS ONE LIKES.** Go after it fast enough, and there is as little
left of it as one will. So there is no such thing as too much of it in too small a place, but only
where light crosses light. -/
theorem one_way_is_as_red_as_one_likes {e : ι → ℝ} {n : ι → Fin 3 → ℝ} {w : Fin 3 → ℝ}
    (unit : ∑ a, w a ^ 2 = 1) (one : ∀ i, n i = w) (some_ : ∀ i, 0 ≤ e i) {ε : ℝ} (hε : 0 < ε) :
    ∃ (u₀ : ℝ) (u : Fin 3 → ℝ), 0 < u₀ ∧ u₀ ^ 2 = 1 + ∑ a, u a ^ 2 ∧ seenBy e n u₀ u < ε := by
  set E := ∑ i, e i with hE
  have E0 : 0 ≤ E := Finset.sum_nonneg fun i _ => some_ i
  set U := E / ε + 1 with hU
  have U1 : 0 < U := by positivity
  have r : 0 < 1 + U ^ 2 := by positivity
  have s := Real.sq_sqrt r.le
  have s0 := Real.sqrt_pos.mpr r
  refine ⟨Real.sqrt (1 + U ^ 2), fun a => U * w a, s0, ?_, ?_⟩
  · rw [s]
    simp only [mul_pow, ← Finset.mul_sum, unit, mul_one]
  · have is : seenBy e n (Real.sqrt (1 + U ^ 2)) (fun a => U * w a) = E *
      (Real.sqrt (1 + U ^ 2) - U) := by
      have : ∀ i, ∑ a, U * w a * n i a = U := by
        intro i
        rw [one i]
        calc ∑ a, U * w a * w a = U * ∑ a, w a ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = U := by rw [unit, mul_one]
      simp only [seenBy, this, ← Finset.sum_mul, hE]
    rw [is]
    have sU : U < Real.sqrt (1 + U ^ 2) := by
      rw [Real.lt_sqrt U1.le]; linarith
    have d : (Real.sqrt (1 + U ^ 2) - U) * (Real.sqrt (1 + U ^ 2) + U) = 1 := by nlinarith
    have m : (Real.sqrt (1 + U ^ 2) - U) * U < 1 := by nlinarith [sub_pos.mpr sU]
    have e' : E = (U - 1) * ε := by rw [hU]; field_simp; ring
    have p : 0 < Real.sqrt (1 + U ^ 2) - U := sub_pos.mpr sU
    rw [e']
    nlinarith

end Mass

/-! ## 12. The stiffness is what is hidden -/

/-- **THE STIFFNESS IS WHAT IS HIDDEN.** Once round an edge is `ρ`, as `p` tells it; so `n` times
round is `ρ` to the power `n`, for one turn goes on where the last one ended. To open the edge from
once round to `n` times costs `-log tr ρ ^ n`. And how fast that grows from `n = 1` on is just what
the edge hides. In Einstein's law it is the area over `4 G`: so the two are the same number,
whatever the wave is, if a bend is made of the turns themselves and pieces that are cut fit together
again. -/
theorem stiffness_is_what_is_hidden {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (one : ∑ i, p i = 1) :
    HasDerivAt (fun n : ℝ => -Real.log (∑ i, p i ^ n)) (hidden p) 1 := by
  have d : HasDerivAt (fun n : ℝ => ∑ i, p i ^ n) (∑ i, p i * Real.log (p i)) 1 := by
    have h : ∀ i ∈ (Finset.univ : Finset ι), HasDerivAt (fun n : ℝ => p i ^ n)
        (p i * Real.log (p i)) 1 := by
      intro i _
      have := (hasDerivAt_id (1 : ℝ)).const_rpow (hp i)
      simpa [mul_comm] using this
    exact HasDerivAt.fun_sum h
  have s : ∑ i, p i ^ (1 : ℝ) = 1 := by simpa using one
  have l := (d.log (by rw [s]; exact one_ne_zero)).neg
  rw [s, div_one] at l
  refine l.congr_deriv ?_
  simp [hidden, Real.negMulLog, Finset.sum_neg_distrib]

/-! ## 13. A crowd is a space -/

section Near

/-- **A CROWD IS A SPACE.** Let `K x y` tell how much two of a crowd know of each other: all, each
of itself, and never more; as much the one of the other as the other of it; and through a third they
know at least as much as is passed on by it. Then less knowing is a distance, `-log K`, by all that
is asked of one. So where things are need not be told beforehand: it can be read off from who knows
whom. -/
@[reducible] noncomputable def spaceOfKnowing {X : Type*} (K : X → X → ℝ) (pos : ∀ x y, 0 < K x y)
    (self : ∀ x, K x x = 1) (_most : ∀ x y, K x y ≤ 1) (both : ∀ x y, K x y = K y x)
    (through : ∀ x y z, K x y * K y z ≤ K x z) : PseudoMetricSpace X where
  dist x y := -Real.log (K x y)
  dist_self x := by simp [self]
  dist_comm x y := by simp [both x y]
  dist_triangle x y z := by
    have h := Real.log_le_log (mul_pos (pos x y) (pos y z)) (through x y z)
    rw [Real.log_mul (pos x y).ne' (pos y z).ne'] at h
    linarith

/-- ... and if each knows none but itself wholly, no two are in one place. -/
theorem two_places {X : Type*} {K : X → X → ℝ} (pos : ∀ x y, 0 < K x y)
    (only : ∀ x y, K x y = 1 → x = y) {x y : X} (h : -Real.log (K x y) = 0) : x = y := by
  refine only x y ?_
  have : Real.log (K x y) = 0 := by linarith
  rcases Real.log_eq_zero.mp this with h | h | h
  · exact absurd h (pos x y).ne'
  · exact h
  · linarith [pos x y]

variable {ι : Type*} [Fintype ι]

/-- How much is still known of a thing so far on, or so long after: `p i` tells how much of it goes
by the level `i`, and `x i` how much of that is left by each step [the levels of III's step of time,
none of which is negative]. -/
noncomputable def known (p x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, p i * x i ^ t

theorem known_zero {p x : ι → ℝ} (all : ∑ i, p i = 1) : known p x 0 = 1 := by simp [known, all]

theorem known_pos {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (all : ∑ i, p i = 1) (hx : ∀ i, 0 < x i) (t : ℝ)
    : 0 < known p x t := by
  obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset ι), 0 < p i := by
    by_contra h
    push Not at h
    have : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i hi => h i hi
    linarith
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hp j) (Real.rpow_pos_of_pos (hx j) t).le)
      ⟨i, Finset.mem_univ i, mul_pos hi (Real.rpow_pos_of_pos (hx i) t)⟩

/-- **WHAT IS PASSED ON.** Along any one way III's wave has just what a space asks: so far and then
so far again it knows at least as much as is passed on from the one to the next. -/
theorem known_through {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (all : ∑ i, p i = 1) (hx : ∀ i, 0 < x i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    known p x s * known p x t ≤ known p x (s + t) := by
  have mono : ∀ i j, 0 ≤ (x i ^ s - x j ^ s) * (x i ^ t - x j ^ t) := by
    intro i j
    rcases le_total (x i) (x j) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow (hx i).le h hs))
        (sub_nonpos.mpr (Real.rpow_le_rpow (hx i).le h ht))
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hx j).le h hs))
        (sub_nonneg.mpr (Real.rpow_le_rpow (hx j).le h ht))
  have tot : 0 ≤ ∑ i, ∑ j, p i * p j * ((x i ^ s - x j ^ s) * (x i ^ t - x j ^ t)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i)
        (hp j)) (mono i j)
  have e : ∑ i, ∑ j, p i * p j * ((x i ^ s - x j ^ s) * (x i ^ t - x j ^ t)) = 2 * known p x (s + t)
      - 2 * (known p x s * known p x t) := by
    have a : ∀ i j, p i * p j * ((x i ^ s - x j ^ s) * (x i ^ t - x j ^ t)) =
        (p i * x i ^ (s + t)) * p j + p i * (p j * x j ^ (s + t)) - (p i * x i ^ s) * (p j * x j ^
            t) - (p i * x i ^ t) * (p j * x j ^ s) := by
      intro i j
      rw [Real.rpow_add (hx i), Real.rpow_add (hx j)]; ring
    simp only [a, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ←
        Finset.sum_mul, all]
    simp only [known]; ring
  linarith

/-- **THE GAP IS THE RULER.** Let `m` be the gap: the level that is left longest leaves `exp (-m)`
by each step. Then what is no longer known grows with how far it is, `m` for each step, and by no
more than a fixed amount besides: `m t ≤ -log known t ≤ m t - log (p o)`. So the crowd measures its
own space, and the unit is one over the gap. -/
theorem gap_is_the_ruler {p x : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (all : ∑ i, p i = 1) (hx : ∀ i, 0 < x i)
    {o : ι} (ho : 0 < p o) (longest : ∀ i, x i ≤ x o) {m : ℝ} (gap : x o = Real.exp (-m)) {t : ℝ}
        (ht : 0 ≤ t) :
    m * t ≤ -Real.log (known p x t) ∧ -Real.log (known p x t) ≤ m * t - Real.log (p o) := by
  have k0 := known_pos hp all hx t
  have xo : x o ^ t = Real.exp (-(m * t)) := by rw [gap, ← Real.exp_mul]; ring_nf
  constructor
  · have : known p x t ≤ Real.exp (-(m * t)) := by
      calc known p x t ≤ ∑ i, p i * x o ^ t := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx i).le (longest i) ht) (hp i)
        _ = Real.exp (-(m * t)) := by rw [← Finset.sum_mul, all, one_mul, xo]
    have := Real.log_le_log k0 this
    rw [Real.log_exp] at this
    linarith
  · have : p o * Real.exp (-(m * t)) ≤ known p x t := by
      rw [← xo]
      exact Finset.single_le_sum (f := fun i => p i * x i ^ t)
          (fun i _ => mul_nonneg (hp i) (Real.rpow_pos_of_pos (hx i) t).le) (Finset.mem_univ o)
    have := Real.log_le_log (mul_pos ho (Real.exp_pos _)) this
    rw [Real.log_mul ho.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    linarith

end Near

/-! ## 14. What is redundant cannot tunnel -/

section Redundant
open scoped ComplexConjugate

/-- **WHAT HANGS TOGETHER GOES THROUGH NO MORE EASILY THAN ALL ITS PARTS, ONE AFTER THE OTHER.** The
chance to go through a wall falls with the root of what a thing weighs times how high the wall is
for it. A body weighs what its parts weigh together, and the wall is for it as high as for its parts
together. So the odds of its parts are multiplied, at the least: whatever is added makes it harder.
-/
theorem whole_is_no_easier {ι : Type*} (s : Finset ι) {m V : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hV : ∀ i, 0 ≤ V i) {w : ℝ} (hw : 0 ≤ w) :
    Real.exp (-(w * Real.sqrt ((∑ i ∈ s, m i) * ∑ i ∈ s, V i))) ≤ ∏ i ∈ s, Real.exp
        (-(w * Real.sqrt (m i * V i))) := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hw))
  rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ => hm i)]
  calc ∑ i ∈ s, Real.sqrt (m i * V i) = ∑ i ∈ s, Real.sqrt (m i) * Real.sqrt (V i) :=
        Finset.sum_congr rfl fun i _ => Real.sqrt_mul (hm i) _
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le s hm hV

/-- ... and for `n` parts that are all alike it is just that: the odds of one, `n` times over. -/
theorem whole_of_like_parts (n : ℕ) {m V : ℝ} (w : ℝ) :
    Real.exp (-(w * Real.sqrt ((n * m) * (n * V)))) = Real.exp (-(w * Real.sqrt (m * V))) ^ n := by
  rw [← Real.exp_nat_mul]
  have : (n * m) * (n * V) = (n : ℝ) ^ 2 * (m * V) := by ring
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n)]
  ring_nf

/-- How far two waves are alike: one if they are the same, nought if nothing is. -/
def alike {κ : Type*} [Fintype κ] (a b : κ → ℂ) : ℂ := ∑ s, conj (a s) * b s

variable {n : Type*} [Fintype n] [DecidableEq n] {κ : n → Type*} [∀ k, Fintype (κ k)]

/-- Many waves together, each with its own ways to be: how they are when they have all gone by one
thing. -/
def seen (e : ∀ k, κ k → ℂ) (σ : ∀ k, κ k) : ℂ := ∏ k, e k (σ k)

/-- Many together are as far alike as each with its own, one times the other. -/
theorem alike_seen (a b : ∀ k, κ k → ℂ) : alike (seen a) (seen b) = ∏ k, alike (a k) (b k) := by
  simp only [alike, seen, map_prod, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- A thing goes from here to there by `T`, that moves the thing and nothing else; the waves that
went by it are as they were, and would be otherwise if it had been there. This is what is left of
`T`. -/
def goes (T : ℂ) (there here : ∀ k, κ k → ℂ) : ℂ := ∑ σ, conj (seen there σ) * (T * seen here σ)

theorem goes_eq (T : ℂ) (there here : ∀ k, κ k → ℂ) : goes T there here = T * ∏ k, alike (there k)
    (here k) := by
  rw [← alike_seen, alike, goes, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- **WHAT IS REDUNDANT CANNOT TUNNEL.** Let each wave that goes by tell here from there by some
little, so that what it is after the one and after the other is alike by no more than `c`. Then of
the way from here to there no more is left than `c` to the power of how many went by. -/
theorem redundant_cannot_tunnel (T : ℂ) {there here : ∀ k, κ k → ℂ} {c : ℝ}
    (tells : ∀ k, ‖alike (there k) (here k)‖ ≤ c) :
    ‖goes T there here‖ ≤ ‖T‖ * c ^ Fintype.card n := by
  rw [goes_eq, norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg T)
  calc ∏ k, ‖alike (there k) (here k)‖ ≤ ∏ _k : n, c := Finset.prod_le_prod₀
        (fun _ _ => norm_nonneg _) fun k _ => tells k
    _ = c ^ Fintype.card n := by simp

/-- ... so it is less than any number there is, once enough of them went by: it adds up. -/
theorem it_adds_up (T : ℂ) {c : ℝ} (c0 : 0 ≤ c) (c1 : c < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (n : Type) [Fintype n] [DecidableEq n] (κ : n → Type) [∀ k, Fintype (κ k)]
        (there here : ∀ k, κ k → ℂ), N ≤ Fintype.card n →
      (∀ k, ‖alike (there k) (here k)‖ ≤ c) → ‖goes T there here‖ < ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (‖T‖ + 1) by positivity) c1
  refine ⟨N, fun n _ _ κ _ there here hn tells => (redundant_cannot_tunnel T tells).trans_lt ?_⟩
  have p : c ^ Fintype.card n ≤ c ^ N := pow_le_pow_of_le_one c0 c1.le hn
  have q : c ^ Fintype.card n < ε / (‖T‖ + 1) := p.trans_lt hN
  rw [lt_div_iff₀ (by positivity)] at q
  nlinarith [norm_nonneg T, pow_nonneg c0 (Fintype.card n)]

/-- **WHAT IS IN STEP PASSES.** And if no wave can tell here from there, nothing is lost, however
many there are: then the many are as one. -/
theorem in_step_passes (T : ℂ) {there here : ∀ k, κ k → ℂ}
    (same : ∀ k, ‖alike (there k) (here k)‖ = 1) : ‖goes T there here‖ = ‖T‖ := by
  rw [goes_eq, norm_mul, norm_prod, Finset.prod_eq_one fun k _ => same k, mul_one]

/-- **HOW FAR IT IS, IS WHAT KEEPS ONE FROM GOING.** By 13 less knowing is a distance: it is far
from here to there by `-log` of how far here and there are alike. Every wave that went by adds its
own to that, and what is left of the way over is `exp` of less that distance: so what makes it far,
and what keeps one from tunneling, are one number. -/
theorem far_is_what_stops (T : ℂ) {there here : ∀ k, κ k → ℂ}
    (some : ∀ k, alike (there k) (here k) ≠ 0) :
    ‖goes T there here‖ = ‖T‖ * Real.exp (-∑ k, -Real.log ‖alike (there k) (here k)‖) := by
  rw [goes_eq, norm_mul, norm_prod, Finset.sum_neg_distrib, neg_neg, Real.exp_sum]
  congr 1
  exact Finset.prod_congr rfl fun k _ => (Real.exp_log (norm_pos_iff.mpr (some k))).symm

end Redundant

/-! ## 15. What a box remembers is what it hides -/

section Memory
open Filter Topology
variable {ι : Type*} [Fintype ι]

/-- All the ways a box can be, each as much as is left of it after the height `t`: `x i` is what is
left of the level `i` by one step. -/
noncomputable def ways (x : ι → ℝ) (t : ℝ) : ℝ := ∑ i, x i ^ t

/-- How often the box is in the level `i`, when it is `t` steps round. The higher it is, the colder.
-/
noncomputable def often (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ := x i ^ t / ways x t

/-- How much a box of the height `t` still remembers from its one end to the other [III's doubling
defect]: nought if it is in one level only. -/
noncomputable def left (x : ι → ℝ) (t : ℝ) : ℝ := 2 * Real.log (ways x t) - Real.log
    (ways x (2 * t))

theorem ways_pos [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (t : ℝ) : 0 < ways x t :=
  Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hx i) t) Finset.univ_nonempty

theorem often_pos [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (t : ℝ) (i : ι) : 0 < often x t i :=
  div_pos (Real.rpow_pos_of_pos (hx i) t) (ways_pos hx t)

theorem sum_often [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (t : ℝ) : ∑ i, often x t i = 1 := by
  unfold often
  rw [← Finset.sum_div]
  exact div_self (ways_pos hx t).ne'

theorem log_often [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (t : ℝ) (i : ι) : Real.log
    (often x t i) = t * Real.log (x i) - Real.log (ways x t) := by
  rw [often, Real.log_div (Real.rpow_pos_of_pos (hx i) t).ne' (ways_pos hx t).ne', Real.log_rpow
      (hx i)]

/-- One who goes by the wrong odds is never better off [Gibbs]. -/
theorem wrong_odds {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (one : ∑ i, p i = 1)
    (one' : ∑ i, q i = 1) :
    0 ≤ ∑ i, p i * (Real.log (p i) - Real.log (q i)) := by
  have h : ∀ i, p i - q i ≤ p i * (Real.log (p i) - Real.log (q i)) := by
    intro i
    have := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    rw [Real.log_div (hq i).ne' (hp i).ne'] at this
    have e : p i * (q i / p i - 1) = q i - p i := by field_simp [(hp i).ne']
    nlinarith [mul_le_mul_of_nonneg_left this (hp i).le]
  calc (0 : ℝ) = ∑ i, (p i - q i) := by rw [Finset.sum_sub_distrib, one, one', sub_self]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

/-- **WHAT A BOX REMEMBERS IS WHAT IT HIDES.** What a box still remembers from its one end to the
other is no more than its entropy, and no less than the entropy it has when it is twice as high,
that is half as warm. So the two run out together, or neither does. -/
theorem memory_is_hidden [Nonempty ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) (t : ℝ) :
    hidden (often x (2 * t)) ≤ left x t ∧ left x t ≤ hidden (often x t) := by
  have p := sum_often hx t
  have q := sum_often hx (2 * t)
  have g := wrong_odds (often_pos hx t) (often_pos hx (2 * t)) p q
  have g' := wrong_odds (often_pos hx (2 * t)) (often_pos hx t) q p
  have hid : ∀ s, hidden (often x s) = Real.log (ways x s) - s * ∑ i, often x s i * Real.log (x i)
      := by
    intro s
    have : ∀ i, Real.negMulLog (often x s i) = often x s i * Real.log (ways x s) - s *
        (often x s i * Real.log (x i)) := by
      intro i; rw [Real.negMulLog, log_often hx]; ring
    simp only [hidden, this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_often
        hx s, one_mul]
  have e : ∑ i, often x t i * (Real.log (often x t i) - Real.log (often x (2 * t) i)) = Real.log
      (ways x (2 * t)) - Real.log (ways x t) - t * ∑ i, often x t i * Real.log (x i) := by
    have : ∀ i, often x t i * (Real.log (often x t i) - Real.log (often x (2 * t) i)) = often x t i
        * (Real.log (ways x (2 * t)) - Real.log (ways x t)) - t * (often x t i * Real.log (x i)) :=
            by
      intro i; rw [log_often hx, log_often hx]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, p, one_mul]
  have e' : ∑ i, often x (2 * t) i * (Real.log (often x (2 * t) i) - Real.log (often x t i)) = t * ∑
      i, often x (2 * t) i * Real.log (x i) - (Real.log (ways x (2 * t)) - Real.log (ways x t)) :=
          by
    have : ∀ i, often x (2 * t) i * (Real.log (often x (2 * t) i) - Real.log (often x t i)) = t *
        (often x (2 * t) i * Real.log (x i)) - often x (2 * t) i *
            (Real.log (ways x (2 * t)) - Real.log (ways x t)) := by
      intro i; rw [log_often hx, log_often hx]; ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, q, one_mul]
  rw [e] at g
  rw [e'] at g'
  constructor
  · rw [hid, left]; linarith
  · rw [hid, left]; linarith

/-- **LIGHT NEVER RUNS OUT.** Let the waves in a box be as long as the box lets them, so that in a
box `N` times as big each costs an `N`th: `c i / N`. Then a box as high as it is wide remembers the
same, however big it is. -/
theorem light_never_runs_out (c : ι → ℝ) {N : ℝ} (hN : 0 < N) : left
    (fun i => Real.exp (-(c i / N))) N = left (fun i => Real.exp (-c i)) 1 := by
  have h : ∀ s : ℝ, ways (fun i => Real.exp (-(c i / N))) (s * N) = ways (fun i => Real.exp (-c i))
      s := by
    intro s
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_mul, ← Real.exp_mul]
    congr 1
    field_simp
  have a := h 1
  have b := h 2
  rw [one_mul] at a
  rw [left, left, a, b, mul_one]

/-- ... and that is more than nothing, if it can be in more than one level. -/
theorem light_keeps_some {x : ι → ℝ} (hx : ∀ i, 0 < x i) {i j : ι} (hij : i ≠ j) (t : ℝ) : 0 < left
    x t := by
  classical
  have : Nonempty ι := ⟨i⟩
  have w := ways_pos hx t
  have w' := ways_pos hx (2 * t)
  have sq : ways x (2 * t) < ways x t ^ 2 := by
    have e : ∀ k, x k ^ (2 * t) = x k ^ t * x k ^ t := fun k =>
        by rw [two_mul, Real.rpow_add (hx k)]
    have : ways x t ^ 2 = ∑ k, x k ^ t * ways x t := by rw [sq, ← Finset.sum_mul]; rfl
    rw [this, ways]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rw [e]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => x k ^ t)
          (fun k _ => (Real.rpow_pos_of_pos (hx k) t).le) (Finset.mem_univ k))
              (Real.rpow_pos_of_pos (hx k) t).le
    · rw [e]
      refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos (hx i) t)
      exact Finset.single_lt_sum (f := fun k => x k ^ t) hij.symm (Finset.mem_univ i)
          (Finset.mem_univ j) (Real.rpow_pos_of_pos (hx j) t) fun k _ _ =>
              (Real.rpow_pos_of_pos (hx k) t).le
  have := Real.log_lt_log w' sq
  rw [Real.log_pow] at this
  rw [left]
  push_cast at this
  linarith

/-- **WITH A GAP IT RUNS OUT.** But if there is one level that stays, and every other costs `m` or
more for each step, then less and less is left the higher the box, until there is nothing. -/
theorem with_a_gap_it_runs_out {x : ι → ℝ} (hx : ∀ i, 0 < x i) {o : ι} (stays : x o = 1) {m : ℝ}
    (hm : 0 < m) (gap : ∀ i, i ≠ o → x i ≤ Real.exp (-m)) :
    Tendsto (left x) atTop (𝓝 0) := by
  have small : Real.exp (-m) < 1 := by
    have := Real.exp_lt_exp.mpr (show -m < 0 by linarith)
    rwa [Real.exp_zero] at this
  have one : Tendsto (ways x) atTop (𝓝 1) := by
    classical
    have h : ∀ i, Tendsto (fun t : ℝ => x i ^ t) atTop (𝓝 (if i = o then 1 else 0)) := by
      intro i
      by_cases hi : i = o
      · subst hi; simp [stays]
      · rw [ite_eq_right hi]
        exact tendsto_rpow_atTop_of_base_lt_one (x i) (by linarith [hx i])
            ((gap i hi).trans_lt small)
    have := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => h i
    rw [Finset.sum_ite_eq' Finset.univ o, ite_eq_left (Finset.mem_univ o)] at this
    exact this
  have two : Tendsto (fun t : ℝ => ways x (2 * t)) atTop (𝓝 1) :=
      one.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have l₁ := (one.log one_ne_zero).const_mul 2
  have l₂ := two.log one_ne_zero
  have := l₁.sub l₂
  rw [Real.log_one, mul_zero, sub_zero] at this
  exact this

end Memory

/-! ## 16. The first meeting -/

section Meeting
open scoped ComplexConjugate Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **FORTH MEETS BACK.** `(T ^ n) a b` is the sum over all the ways of `n` steps from `a` to `b`,
each with the product of its steps. What goes by `i` on the way is the flow that comes forth from
`a` times the flow that comes back from `b`. -/
theorem forth_meets_back {R : Type*} [CommSemiring R] (T : Matrix ι ι R) (s t : ℕ) (a b : ι) :
    (T ^ (s + t)) a b = ∑ i, (T ^ s) a i * (T ^ t) i b := by
  rw [pow_add, Matrix.mul_apply]

/-- How likely a thing is at `i`, if it set out from `a`, `s` steps ago, and will come to `b`, `t`
steps from now: forth times back [Schrödinger 1931]. -/
noncomputable def meets (T : Matrix ι ι ℝ) (s t : ℕ) (a b i : ι) : ℝ :=
    (T ^ s) a i * (T ^ t) i b / (T ^ (s + t)) a b

/-- It is somewhere. -/
theorem it_is_somewhere {T : Matrix ι ι ℝ} {s t : ℕ} {a b : ι} (h : (T ^ (s + t)) a b ≠ 0) : ∑ i,
    meets T s t a b i = 1 := by
  simp only [meets]
  rw [← Finset.sum_div, ← forth_meets_back, div_self h]

/-- **THE MEETING IS A SQUARE.** If the way back is the way forth in the mirror, as it is for III's
step of time, then the two flows are the same where they meet: so what is there is a square, and
never less than nothing. That is Born's rule. -/
theorem meeting_is_a_square {T : Matrix ι ι ℝ} (mirror : Tᵀ = T) (s : ℕ) (a i : ι) : (T ^ s) a i *
    (T ^ s) i a = (T ^ s) a i ^ 2 := by
  have : (T ^ s) i a = (T ^ s) a i := by
    have h := congrFun (congrFun (Matrix.transpose_pow T s) a) i
    rwa [mirror, Matrix.transpose_apply] at h
  rw [this]; ring

/-- **IN REAL TIME TOO.** Go forth by `s` steps of real time, look whether it is at `i`, and go back
by as many: what comes of it is the square of the flow at `i`. -/
theorem forth_look_and_back (U : Matrix ι ι ℂ) (ψ : ι → ℂ) (s : ℕ) (i : ι) :
    star ψ ⬝ᵥ ((Uᴴ ^ s * Matrix.single i i 1 * U ^ s) *ᵥ ψ) = ((‖(U ^ s *ᵥ ψ) i‖ ^ 2 : ℝ) : ℂ) := by
  have h : Uᴴ ^ s = (U ^ s)ᴴ := (Matrix.conjTranspose_pow U s).symm
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ←
      Matrix.star_mulVec]
  have e : Matrix.single i i (1 : ℂ) *ᵥ (U ^ s *ᵥ ψ) = Pi.single i ((U ^ s *ᵥ ψ) i) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
    · simp [Matrix.mulVec, dotProduct, hj, Ne.symm hj]
  rw [e, dotProduct_single, Pi.star_apply]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rfl

/-- ... and if nothing is lost by a step, forth and back is as if nothing had been done: it is
somewhere, with certainty, at every time. -/
theorem forth_and_back_is_nothing {U : Matrix ι ι ℂ} (whole : Uᴴ * U = 1) (ψ : ι → ℂ) (s : ℕ) :
    ∑ i, ‖(U ^ s *ᵥ ψ) i‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  have p : (U ^ s)ᴴ * U ^ s = 1 := by
    induction s with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, whole,
          Matrix.one_mul, ih]
  have q : ∀ φ : ι → ℂ, star φ ⬝ᵥ φ = ((∑ i, ‖φ i‖ ^ 2 : ℝ) : ℂ) := by
    intro φ
    rw [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_conj_mul_self]
    rfl
  have : star (U ^ s *ᵥ ψ) ⬝ᵥ (U ^ s *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, p, Matrix.one_mulVec]
  rw [q, q] at this
  exact_mod_cast this

/-- **ONE FLOW ALONE SHOWS NOTHING.** No one can tell at which point of its turn a wave is. What is
the same at every point of the turn, and is told by one flow alone, is nothing. -/
theorem one_flow_shows_nothing {X : Type*} [AddCommGroup X] [Module ℂ X] {v : X}
    (free : ∀ c : ℂ, ‖c‖ = 1 → c • v = v) : v = 0 := by
  have h := free (-1) (by simp)
  rw [neg_one_smul] at h
  have h2 : (2 : ℂ) • v = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel v
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **THE FIRST THAT SHOWS IS FORTH TIMES BACK.** And with the flow back beside it the turn falls
out: so this is the least of all that there is to see. -/
theorem forth_times_back_shows (z : ℂ) {c : ℂ} (hc : ‖c‖ = 1) : conj (c * z) * (c * z) =
    ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have : conj c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]; simp
  rw [map_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  linear_combination (conj z * z) * this

end Meeting

/-! ## 17. The food chain -/

section Chain
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **WHAT IS CLOSED DOES NOT SHOW.** Let a thing look the same after a turn `S`, and let `V` be a
pull that changes its sign by that turn. Then the thing, as it is, feels nothing of `V`: whatever
holds it together is not seen from outside. -/
theorem closed_does_not_show {S V : E →ₗ[ℝ] E} (turn : ∀ x y, inner ℝ (S x) (S y) = inner ℝ x y)
    {Ω : E} (closed : S Ω = Ω) (odd : ∀ x, S (V x) = -(V (S x))) :
    inner ℝ Ω (V Ω) = 0 := by
  have h := turn Ω (V Ω)
  rw [odd, closed, inner_neg_right] at h
  linarith

/-- **A TRIP OUT AND BACK IS A SQUARE.** `v` is what the pull makes of the thing: a small stir. It
goes on for `k` steps, and is back after `k` more; and what meets there is the stir with itself. -/
theorem trip_is_a_square {T : E →ₗ[ℝ] E} (mirror : T.IsSymmetric) (v : E) (k : ℕ) : inner ℝ v
    ((T ^ (k + k)) v) = ‖(T ^ k) v‖ ^ 2 := by
  rw [pow_add, Module.End.mul_apply, ← mirror.pow k v, real_inner_self_eq_norm_sq]

/-- ... and so no trip, of whatever length, counts against it, for III's step of time, that has no
level below nothing. -/
theorem no_trip_counts_against {T : E →ₗ[ℝ] E} (mirror : T.IsSymmetric)
    (pos : ∀ x, 0 ≤ inner ℝ x (T x)) (v : E) (n : ℕ) : 0 ≤ inner ℝ v ((T ^ n) v) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [two_mul, trip_is_a_square mirror]; positivity
  · have : inner ℝ v ((T ^ (2 * k + 1)) v) = inner ℝ ((T ^ k) v) (T ((T ^ k) v)) := by
      rw [show 2 * k + 1 = k + (1 + k) by ring, pow_add, pow_add, pow_one, Module.End.mul_apply,
          Module.End.mul_apply, ← mirror.pow k v]
    rw [this]; exact pos _

/-- With a gap a stir dies out by the factor `q` at each step. -/
theorem stir_dies {T : E →ₗ[ℝ] E} (mirror : T.IsSymmetric) {Ω : E} (stays : T Ω = Ω) {q : ℝ}
    (q0 : 0 ≤ q) (gap : ∀ x, inner ℝ Ω x = 0 → ‖T x‖ ≤ q * ‖x‖) {v : E} (off : inner ℝ Ω v = 0)
        (n : ℕ) :
    inner ℝ Ω ((T ^ n) v) = 0 ∧ ‖(T ^ n) v‖ ≤ q ^ n * ‖v‖ := by
  induction n with
  | zero => simp [off]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨by rw [← mirror, stays]; exact ih.1, (gap _ ih.1).trans ?_⟩
    calc q * ‖(T ^ n) v‖ ≤ q * (q ^ n * ‖v‖) := mul_le_mul_of_nonneg_left ih.2 q0
      _ = q ^ (n + 1) * ‖v‖ := by ring

/-- **THE PULL IS ALL THE TRIPS TOGETHER.** Let `H = 1 - T` be what each step costs, and `u` the
stir with all that is left of it later on, `u - T u = v`. Lean the thing by `u`: what it costs then
is less by all the trips out and back, one after the other, `v` with `T ^ n v`, and what the pull
does to `u` itself. -/
theorem pull_is_all_the_trips {T V : E →ₗ[ℝ] E} (mirror : T.IsSymmetric) (hV : V.IsSymmetric)
    {Ω : E} (stays : T Ω = Ω)
    {q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (gap : ∀ x, inner ℝ Ω x = 0 → ‖T x‖ ≤ q * ‖x‖) {u : E}
        (off : inner ℝ Ω u = 0) (later : u - T u = V Ω) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, inner ℝ (V Ω) ((T ^ n) (V Ω))) atTop
        (𝓝 (inner ℝ (V Ω) u)) ∧
      inner ℝ (Ω - u) ((Ω - u) - T (Ω - u) + V (Ω - u)) = -(inner ℝ (V Ω) u) + inner ℝ u (V u) := by
  constructor
  · have s : ∀ N, ∑ n ∈ Finset.range N, inner ℝ (V Ω) ((T ^ n) (V Ω)) = inner ℝ (V Ω) u - inner ℝ
      (V Ω) ((T ^ N) u) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have : (T ^ n) (V Ω) = (T ^ n) u - (T ^ (n + 1)) u := by
          rw [← later, map_sub, pow_succ, Module.End.mul_apply]
        rw [this, inner_sub_right]; ring
    simp only [s]
    have z : Tendsto (fun N => inner ℝ (V Ω) ((T ^ N) u)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (stir_dies mirror stays q0 gap off N).2 (norm_nonneg _))) ?_
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const ‖u‖).const_mul ‖V Ω‖
      simpa using this
    simpa using (tendsto_const_nhds (x := inner ℝ (V Ω) u)).sub z
  · have a : (Ω - u) - T (Ω - u) + V (Ω - u) = -(V u) := by
      rw [map_sub, map_sub, stays, ← later]; abel
    have b : inner ℝ Ω (V u) = inner ℝ (V Ω) u := (hV Ω u).symm
    rw [a, inner_neg_right, inner_sub_left, b]; ring

/-- **WHAT DOES NOT SHOW STILL PULLS.** Let a thing be at its lowest, `H Ω = 0`, and let it feel
nothing of `V` as it is. If `V` stirs it at all, then with `V` there is a way for it to lie lower
than before: so what is closed is drawn all the same, whichever sign `V` has. -/
theorem still_it_pulls {H V : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (hV : V.IsSymmetric) {Ω : E}
    (low : H Ω = 0) (still : inner ℝ Ω (V Ω) = 0) (stirs : V Ω ≠ 0) :
    ∃ ψ : E, ‖ψ‖ = 1 ∧ inner ℝ ψ (H ψ + V ψ) < 0 := by
  set w := V Ω with hw
  set h := inner ℝ w (H w + V w) with hh
  have W : 0 < ‖w‖ ^ 2 := by positivity
  set s := ‖w‖ ^ 2 / (|h| + 1) with hs
  have s0 : 0 < s := by positivity
  have e : inner ℝ (Ω - s • w) (H (Ω - s • w) + V (Ω - s • w)) = -2 * s * ‖w‖ ^ 2 + s ^ 2 * h := by
    have a : inner ℝ Ω (H w) = 0 := by rw [← hH, low, inner_zero_left]
    have b : inner ℝ Ω (V w) = ‖w‖ ^ 2 := by rw [← hV, ← hw, real_inner_self_eq_norm_sq]
    have c : inner ℝ w w = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    simp only [map_sub, map_smul, low, ← hw, zero_sub, inner_add_right, inner_sub_right,
        inner_sub_left, inner_neg_right, inner_smul_left, inner_smul_right, a, b, still, c, hh,
            conj_trivial]
    ring
  have neg : -2 * s * ‖w‖ ^ 2 + s ^ 2 * h < 0 := by
    have k : s * (|h| + 1) = ‖w‖ ^ 2 := by rw [hs]; field_simp
    have k' : s * h ≤ ‖w‖ ^ 2 := by nlinarith [le_abs_self h]
    nlinarith
  have ne : Ω - s • w ≠ 0 := by
    intro z
    rw [z] at e
    simp only [map_zero, add_zero, inner_zero_left] at e
    linarith
  have n0 : 0 < ‖Ω - s • w‖ := norm_pos_iff.mpr ne
  refine ⟨(‖Ω - s • w‖)⁻¹ • (Ω - s • w), by rw [norm_smul, norm_inv, norm_norm]; field_simp, ?_⟩
  rw [map_smul, map_smul, ← smul_add, inner_smul_left, inner_smul_right, e]
  simp only [conj_trivial]
  have : 0 < (‖Ω - s • w‖)⁻¹ := inv_pos.mpr n0
  exact mul_neg_of_pos_of_neg this (mul_neg_of_pos_of_neg this neg)

/-- **BUT NO MORE THAN THE SQUARE OVER THE GAP.** Let whatever is not the thing as it is cost `Δ` or
more, the pull and all. Then the pull lowers it by no more than the square of the stir over `Δ`:
what is left over for the next rung is the square of what there was, and the gap says how little. -/
theorem no_more_than_the_square_over_the_gap {H V : E →ₗ[ℝ] E} (hH : H.IsSymmetric)
    (hV : V.IsSymmetric) {Ω : E} (one : ‖Ω‖ = 1) (low : H Ω = 0) (still : inner ℝ Ω (V Ω) = 0)
    {Δ : ℝ} (hΔ : 0 < Δ) (gap : ∀ x, inner ℝ Ω x = 0 → Δ * ‖x‖ ^ 2 ≤ inner ℝ x (H x + V x)) (ψ : E)
        :
    -(‖V Ω‖ ^ 2 / Δ) * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (H ψ + V ψ) := by
  obtain ⟨a, x, hx, rfl⟩ : ∃ (a : ℝ) (x : E), inner ℝ Ω x = 0 ∧ ψ = a • Ω + x := by
    refine ⟨inner ℝ Ω ψ, ψ - (inner ℝ Ω ψ) • Ω, ?_, by abel⟩
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, one]; ring
  have a1 : inner ℝ Ω (H x) = 0 := by rw [← hH, low, inner_zero_left]
  have a2 : inner ℝ Ω (V x) = inner ℝ (V Ω) x := (hV Ω x).symm
  have a3 : inner ℝ x (V Ω) = inner ℝ (V Ω) x := real_inner_comm _ _
  have hx' : inner ℝ x Ω = 0 := by rw [real_inner_comm]; exact hx
  have e : inner ℝ (a • Ω + x) (H (a • Ω + x) + V (a • Ω + x)) = 2 * a * inner ℝ (V Ω) x + inner ℝ x
      (H x + V x) := by
    simp only [map_add, map_smul, low, smul_zero, zero_add, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, still, a1, a2, a3, conj_trivial]
    ring
  have n : ‖a • Ω + x‖ ^ 2 = a ^ 2 + ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hx, hx',
        real_inner_self_eq_norm_sq, one, conj_trivial]
    ring
  rw [e, n]
  have cs := abs_le.mp ((abs_real_inner_le_norm (V Ω) x))
  have g := gap x hx
  have key : 0 ≤ (‖V Ω‖ ^ 2 / Δ) * a ^ 2 + 2 * a * inner ℝ (V Ω) x + Δ * ‖x‖ ^ 2 := by
    have sq : (‖V Ω‖ ^ 2 / Δ) * a ^ 2 + 2 * a * inner ℝ (V Ω) x + Δ * ‖x‖ ^ 2 =
        ((‖V Ω‖ * a) ^ 2 + 2 * Δ * a * inner ℝ (V Ω) x + (Δ * ‖x‖) ^ 2) / Δ := by
      field_simp
    rw [sq]
    refine div_nonneg ?_ hΔ.le
    have t : |2 * Δ * a * inner ℝ (V Ω) x| ≤ 2 * |‖V Ω‖ * a| * (Δ * ‖x‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hΔ, abs_two, abs_norm]
      have := abs_real_inner_le_norm (V Ω) x
      calc 2 * Δ * |a| * |inner ℝ (V Ω) x| ≤ 2 * Δ * |a| * (‖V Ω‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * (‖V Ω‖ * |a|) * (Δ * ‖x‖) := by ring
    have t' := (abs_le.mp t).1
    nlinarith [sq_nonneg (|‖V Ω‖ * a| - Δ * ‖x‖), sq_abs (‖V Ω‖ * a)]
  have p : 0 ≤ ‖V Ω‖ ^ 2 / Δ * ‖x‖ ^ 2 := by positivity
  nlinarith

/-- The lowest that a thing can lie: the least that `A` costs, of all the ways it can be. -/
noncomputable def lowest (A : E →ₗ[ℝ] E) : ℝ := sInf {r | ∃ ψ : E, ‖ψ‖ = 1 ∧ r = inner ℝ ψ (A ψ)}

/-- **ONE RUNG.** So on every rung where there is a gap, what is closed, and stirred at all, lies
lower with the others than alone; and by no more than the square of the stir over the gap. -/
theorem one_rung {H V : E →ₗ[ℝ] E} (hH : H.IsSymmetric) (hV : V.IsSymmetric) {Ω : E} (one : ‖Ω‖ = 1)
    (low : H Ω = 0) (still : inner ℝ Ω (V Ω) = 0) (stirs : V Ω ≠ 0)
    {Δ : ℝ} (hΔ : 0 < Δ) (gap : ∀ x, inner ℝ Ω x = 0 → Δ * ‖x‖ ^ 2 ≤ inner ℝ x (H x + V x)) :
    -(‖V Ω‖ ^ 2 / Δ) ≤ lowest (H + V) ∧ lowest (H + V) < 0 := by
  have floor : ∀ r ∈ {r | ∃ ψ : E, ‖ψ‖ = 1 ∧ r = inner ℝ ψ ((H + V) ψ)}, -(‖V Ω‖ ^ 2 / Δ) ≤ r := by
    rintro r ⟨ψ, h1, rfl⟩
    have := no_more_than_the_square_over_the_gap hH hV one low still hΔ gap ψ
    rwa [h1, one_pow, mul_one] at this
  obtain ⟨ψ, h1, hn⟩ := still_it_pulls hH hV low still stirs
  exact ⟨le_csInf ⟨_, Ω, one, rfl⟩ floor, (csInf_le ⟨_, floor⟩ ⟨ψ, h1, rfl⟩).trans_lt hn⟩

/-- **THE FOOD CHAIN.** Let there be rung over rung. On each, things that are closed [they look the
same after a turn `S n`, and the pull `V n` changes its sign by it] stir each other, `b n` of them
at a time; and on each there is a gap. A thing on the next rung is as much as those it is made of,
and what they lie lower by. Then on every rung the whole is less than all its parts, down to the
first: whatever was won on one rung is kept on all above it. It is one way of going on, all the way
up; and what it asks for on each rung is that there be a gap. -/
theorem food_chain {X : ℕ → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, InnerProductSpace ℝ (X n)]
    {H V S : ∀ n, X n →ₗ[ℝ] X n} (hH : ∀ n, (H n).IsSymmetric) (hV : ∀ n, (V n).IsSymmetric)
    {Ω : ∀ n, X n} (one : ∀ n, ‖Ω n‖ = 1) (low : ∀ n, H n (Ω n) = 0)
        (turn : ∀ n x y, inner ℝ (S n x) (S n y) = inner ℝ x y) (closed : ∀ n, S n (Ω n) = Ω n)
            (odd : ∀ n x, S n (V n x) = -(V n (S n x))) (stirs : ∀ n, V n (Ω n) ≠ 0)
    {Δ : ℕ → ℝ} (hΔ : ∀ n, 0 < Δ n) (gap : ∀ n x, inner ℝ (Ω n) x = 0 → Δ n * ‖x‖ ^ 2 ≤ inner ℝ x
        (H n x + V n x))
    {b : ℕ → ℝ} (hb : ∀ n, 1 ≤ b n) {M : ℕ → ℝ} (made : ∀ n, M (n + 1) = b n * M n + lowest
        (H n + V n)) (n : ℕ) :
    M (n + 1) < (∏ k ∈ Finset.range (n + 1), b k) * M 0 ∧ (∏ k ∈ Finset.range (n + 1), b k) * M 0 -
        M (n + 1) ≤ ∑ k ∈ Finset.range (n + 1), (∏ j ∈ Finset.Ico (k + 1) (n + 1), b j) *
            (‖V k (Ω k)‖ ^ 2 / Δ k) := by
  have r : ∀ k, -(‖V k (Ω k)‖ ^ 2 / Δ k) ≤ lowest (H k + V k) ∧ lowest (H k + V k) < 0 := fun k =>
    one_rung (hH k) (hV k) (one k) (low k) (closed_does_not_show (turn k) (closed k) (odd k)) (stirs
        k) (hΔ k) (gap k)
  induction n with
  | zero => have := r 0; simp [made 0]; constructor <;> linarith
  | succ n ih =>
    have := r (n + 1)
    have b1 := hb (n + 1)
    rw [made (n + 1), Finset.prod_range_succ]
    constructor
    · nlinarith [ih.1]
    · rw [Finset.sum_range_succ]
      have e : ∑ k ∈ Finset.range (n + 1), (∏ j ∈ Finset.Ico (k + 1) (n + 1 + 1), b j) *
          (‖V k (Ω k)‖ ^ 2 / Δ k) = b (n + 1) * ∑ k ∈ Finset.range (n + 1),
              (∏ j ∈ Finset.Ico (k + 1) (n + 1), b j) * (‖V k (Ω k)‖ ^ 2 / Δ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.mp hk; omega)]; ring
      rw [e, Finset.Ico_self, Finset.prod_empty, one_mul]
      have := mul_le_mul_of_nonneg_left ih.2 (by linarith : (0 : ℝ) ≤ b (n + 1))
      nlinarith

/-- **WEIGHT CANNOT BE EATEN.** What holds a rung together closes, and is not seen above it. But
weight has one sign only: it never closes, and it adds up. Gravity holds each of `n` things by `g`
times `n` to the power 2/3 (6). However small `g` is, and however strong whatever else holds them,
there is a number from which on it is the stronger: so at the top of the chain there is gravity. -/
theorem weight_wins_in_the_end {g : ℝ} (hg : 0 < g) (p : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p < g *
    (n : ℝ) ^ (2 / 3 : ℝ) := by
  have h : Tendsto (fun n : ℕ => g * (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hg
  exact Filter.eventually_atTop.mp (h.eventually_gt_atTop p)

end Chain

/-! ## 18. Why colour forgets, on the hierarchy -/

section Hierarchy
open Filter Topology

/-- **THE SPHERE HAS LESS ROOM.** The turns of colour by a half angle `φ` lie on a sphere of the
size `sin φ`, and not `φ`, as they would if the turns lay flat: there is less room for the axis of a
turn than its angle would give, and by this much at the least. Light's turns have no axis, and
nothing of the kind. -/
theorem sphere_has_less_room {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) : Real.sin φ ≤ φ * Real.exp
    (-(φ ^ 2 / 6)) := by
  have pp := Real.pi_pos
  set x := φ / Real.pi with hx
  have x0 : 0 ≤ x := div_nonneg h0 pp.le
  have x1 : x ≤ 1 := by rw [hx, div_le_one pp]; exact hπ
  have hφ : Real.pi * x = φ := by rw [hx]; field_simp
  have P := Real.tendsto_euler_sin_prod x
  have S : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
    have h := (hasSum_zeta_two.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply, Finset.sum_range_succ']
    simp
  have Q : Tendsto (fun n : ℕ => Real.pi * x * Real.exp (-(x ^ 2 * ∑ j ∈ Finset.range n, 1 /
      ((j : ℝ) + 1) ^ 2))) atTop
      (𝓝 (Real.pi * x * Real.exp (-(x ^ 2 * (Real.pi ^ 2 / 6))))) :=
    ((Real.continuous_exp.tendsto _).comp ((S.const_mul (x ^ 2)).neg)).const_mul _
  have le : ∀ n : ℕ, Real.pi * x * ∏ j ∈ Finset.range n, (1 - x ^ 2 / ((j : ℝ) + 1) ^ 2) ≤
      Real.pi * x * Real.exp (-(x ^ 2 * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2)) := by
    intro n
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg pp.le x0)
    have e : -(x ^ 2 * ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2) = ∑ j ∈ Finset.range n,
        -(x ^ 2 / ((j : ℝ) + 1) ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => Real.one_sub_le_exp_neg _
    have j1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    have : x ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by linarith)]
      nlinarith
    linarith
  have e : x ^ 2 * (Real.pi ^ 2 / 6) = φ ^ 2 / 6 := by rw [hx]; field_simp
  have := le_of_tendsto_of_tendsto' P Q le
  rwa [e, hφ] at this

/-- Colour's weight of a turn by the half angle `φ`, at the stiffness `a`: as heat spreads on the
sphere of the turns from the turn that does nothing, to the first order. -/
noncomputable def colourWeight (a φ : ℝ) : ℝ := φ / Real.sin φ * Real.exp (-(a * φ ^ 2))

/-- Light's weight: its turns lie on a circle. -/
noncomputable def lightWeight (a φ : ℝ) : ℝ := Real.exp (-(a * φ ^ 2))

/-- **SHEETS OF LIGHT ONLY STIFFEN.** `n` sheets of light on each other are one sheet, `n` times as
stiff. -/
theorem light_sheets_only_stiffen (a φ : ℝ) (n : ℕ) : lightWeight a φ ^ n = lightWeight (n * a) φ :=
    by
  unfold lightWeight
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- **SHEETS OF COLOUR SPREAD.** `n + 1` sheets of colour on each other are at least as wide as one
sheet that is `n + 1` times as stiff less a sixth for each sheet after the first: what the axis of
each has too little room for comes back as width. -/
theorem colour_sheets_spread {φ : ℝ} (h0 : 0 < φ) (hπ : φ < Real.pi) (a : ℝ) (n : ℕ) :
    colourWeight (((n + 1 : ℕ) : ℝ) * a - n / 6) φ ≤ colourWeight a φ ^ (n + 1) := by
  have s : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have q : 0 < φ / Real.sin φ := div_pos h0 s
  have r : Real.exp (φ ^ 2 / 6) ≤ φ / Real.sin φ := by
    rw [le_div_iff₀ s]
    calc Real.exp (φ ^ 2 / 6) * Real.sin φ ≤ Real.exp (φ ^ 2 / 6) * (φ * Real.exp (-(φ ^ 2 / 6))) :=
          mul_le_mul_of_nonneg_left (sphere_has_less_room h0.le hπ.le) (Real.exp_pos _).le
      _ = φ := by rw [mul_comm φ, ← mul_assoc, ← Real.exp_add]; simp
  have rn : Real.exp ((n : ℝ) * (φ ^ 2 / 6)) ≤ (φ / Real.sin φ) ^ n := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le r n
  have e : Real.exp (-((((n + 1 : ℕ) : ℝ) * a - n / 6) * φ ^ 2)) = Real.exp ((n : ℝ) * (φ ^ 2 / 6))
      * Real.exp (-(a * φ ^ 2)) ^ (n + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  unfold colourWeight
  rw [mul_pow, e, pow_succ (φ / Real.sin φ) n]
  have p : 0 ≤ Real.exp (-(a * φ ^ 2)) ^ (n + 1) := by positivity
  calc φ / Real.sin φ * (Real.exp ((n : ℝ) * (φ ^ 2 / 6)) * Real.exp (-(a * φ ^ 2)) ^ (n + 1))
      = Real.exp ((n : ℝ) * (φ ^ 2 / 6)) * (φ / Real.sin φ * Real.exp (-(a * φ ^ 2)) ^ (n + 1)) :=
          by
        ring
    _ ≤ (φ / Real.sin φ) ^ n * (φ / Real.sin φ * Real.exp (-(a * φ ^ 2)) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_right rn (mul_nonneg q.le p)
    _ = (φ / Real.sin φ) ^ n * (φ / Real.sin φ) * Real.exp (-(a * φ ^ 2)) ^ (n + 1) := by ring

/-- One zoom on the hierarchy, told in the stiffness: `p` sheets lie on each other, and `q` squares
stand in a row, whose widths add. For colour every sheet after the first gives a sixth away
(`colour_sheets_spread`). -/
noncomputable def colourZoom (p q : ℕ) (a : ℝ) : ℝ := (p * a - ((p : ℝ) - 1) / 6) / q

/-- ... and for light none does (`light_sheets_only_stiffen`). -/
noncomputable def lightZoom (p q : ℕ) (a : ℝ) : ℝ := p * a / q

/-- **IN FOUR DIMENSIONS COLOUR'S DIAL FALLS BY A FIXED AMOUNT AT EVERY ZOOM.** A block of the side
`b` is `b²` sheets of `b²` squares, so as many sheets stiffen it as squares widen it, and all that
is left is what the sheets give away: `(1 - 1/b²) / 6`, an eighth for `b = 2`, whatever the
stiffness was. -/
theorem colour_falls_in_four {b : ℕ} (hb : 0 < b) (a : ℝ) : colourZoom (b ^ 2) (b ^ 2) a = a -
    (1 - 1 / (b : ℝ) ^ 2) / 6 := by
  have : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  unfold colourZoom
  push_cast
  field_simp

/-- **LIGHT'S DIAL STAYS.** -/
theorem light_stays_in_four {b : ℕ} (hb : 0 < b) (a : ℝ) : lightZoom (b ^ 2) (b ^ 2) a = a := by
  have h : ((b ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hb 2).ne'
  exact mul_div_cancel_left₀ a h

theorem light_never_moves {b : ℕ} (hb : 0 < b) (a : ℝ) (n : ℕ) : (lightZoom (b ^ 2) (b ^ 2))^[n] a =
    a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, light_stays_in_four hb]

/-- **SO COLOUR COMES UNDER EVERY FLOOR, FROM WHEREVER IT STARTS.** -/
theorem colour_comes_under_every_floor {b : ℕ} (hb : 2 ≤ b) (a a₀ : ℝ) : ∃ n : ℕ,
    (colourZoom (b ^ 2) (b ^ 2))^[n] a ≤ a₀ := by
  have b0 : 0 < b := by omega
  have c : (1 : ℝ) / 8 ≤ (1 - 1 / (b : ℝ) ^ 2) / 6 := by
    have : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have h4 : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
    have : 1 / (b : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have it : ∀ n : ℕ, (colourZoom (b ^ 2) (b ^ 2))^[n] a = a - n * ((1 - 1 / (b : ℝ) ^ 2) / 6) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, colour_falls_in_four b0]; push_cast; ring
  obtain ⟨n, hn⟩ := exists_nat_ge (8 * (a - a₀))
  refine ⟨n, ?_⟩
  rw [it]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- **IN FIVE DIMENSIONS IT RISES.** There a block is `b³` sheets of `b²` squares: more stiffen it
than widen it, and above a fixed stiffness the dial goes up at every zoom, and never comes back. -/
theorem colour_rises_in_five {b : ℕ} (hb : 2 ≤ b) {a : ℝ} (h : (1 + 1 / (b : ℝ) + 1 / (b : ℝ) ^ 2) /
    6 < a) : a < colourZoom (b ^ 3) (b ^ 2) a := by
  have b2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have b0 : (0 : ℝ) < b := by linarith
  unfold colourZoom
  push_cast
  rw [lt_div_iff₀ (by positivity)]
  have e : (1 + 1 / (b : ℝ) + 1 / (b : ℝ) ^ 2) / 6 = ((b : ℝ) ^ 2 + b + 1) / (6 * (b : ℝ) ^ 2) := by
    field_simp
  rw [e, div_lt_iff₀ (by positivity)] at h
  nlinarith [mul_pos b0 b0]

/-- **WHAT IS LEFT.** Let `A k N` be what a box of the side `N` remembers with the weights of the
hierarchy after `k` zooms. If at every zoom the box of twice the side remembers no more than the box
of the hierarchy and half of `w k`, what its blocks tell each other sideways [III's
`swapDefect4D_le_convLog_of_le_moveCurv`, where `w` bounds the curvature along the move], then after
`n` zooms the grid remembers no more than the hierarchy and half of all that was told sideways. That
sum is what no one has bounded. -/
theorem grid_from_hierarchy {A : ℕ → ℕ → ℝ} {w : ℕ → ℝ} (bridge : ∀ k N, A k (2 * N) ≤ A (k + 1) N +
    w k / 2) (n N : ℕ) :
    A 0 (2 ^ n * N) ≤ A n N + (∑ k ∈ Finset.range n, w k) / 2 := by
  have h : ∀ n k : ℕ, A k (2 ^ n * N) ≤ A (k + n) N + (∑ j ∈ Finset.range n, w (k + j)) / 2 := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      have b := bridge k (2 ^ n * N)
      have i := ih (k + 1)
      rw [show 2 ^ (n + 1) * N = 2 * (2 ^ n * N) by ring, Finset.sum_range_succ', show k + (n + 1) =
          k + 1 + n by ring]
      have e : ∑ j ∈ Finset.range n, w (k + (j + 1)) = ∑ j ∈ Finset.range n, w (k + 1 + j) :=
          Finset.sum_congr rfl fun j _ => by rw [show k + (j + 1) = k + 1 + j by ring]
      rw [e, add_zero]
      linarith
  simpa using h n 0

end Hierarchy

end Aperanton.TimeFromSpace
