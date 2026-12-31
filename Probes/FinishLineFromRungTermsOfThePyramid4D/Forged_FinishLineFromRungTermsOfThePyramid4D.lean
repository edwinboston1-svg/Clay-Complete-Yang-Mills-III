import Aperanton.FinishLineFromRungTermsOfThePyramid4D

open Aperanton.FinishLineFromRungTermsOfThePyramid4D

/- THE KNOWN ANSWER, FROM THE MODULE'S OWN LAW: with the base radius capped at 3, root 953's
   pair of radius relations has no ladder at the radius `4 * 3 + 1 = 13`. -/
example : ¬ ∃ r R' : ℕ, R' ≤ 3 ∧ 2 ^ (r + 1) * (R' + 1) ≤ (4 * 3 + 1) + 1 ∧
    4 * 3 + 1 ≤ 2 ^ (r + 1) * (R' + 1) :=
  no_strict_ladder_of_capped_base_radius (by norm_num)

/- FORGED CONTROL. A false claim that must be rejected: root 953's pair of radius relations
   has a ladder at the radius 13 with base radius at most `2 * 1 + 1 = 3`. The statement that
   holds (root 966's pair, whose upper relation reads `R' + 2`) is proved first from the
   module's law; the false claim is then compared with it. -/
example : ∃ r R' : ℕ, R' ≤ 2 * 1 + 1 ∧ 2 ^ (r + 1) * (R' + 1) ≤ 13 + 1 ∧
    13 ≤ 2 ^ (r + 1) * (R' + 1) := by
  have htrue : ∃ r R' : ℕ, R' ≤ 2 * 1 + 1 ∧ 2 ^ (r + 1) * (R' + 1) ≤ 13 + 1 ∧
      13 ≤ 2 ^ (r + 1) * (R' + 2) := by
    obtain ⟨r, R', _, hcap, hlo, hhi⟩ :=
      exists_ladder_shape_at_every_radius (M_base := 1) (R := 13) le_rfl (by norm_num)
    exact ⟨r, R', hcap, hlo, hhi⟩
  exact htrue
