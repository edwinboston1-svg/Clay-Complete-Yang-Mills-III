/-
  Aperanton.CommutingTuplesAndFlatSectorsOfTheQuaternionGroup
  The flat sectors of finite-group gauge theory on a torus are orbits of commuting tuples. For
  every finite group the commuting pairs number |G| times the number of classes; for the
  quaternion group of order eight there are 40 commuting pairs and 176 commuting triples, so
  the flat connections of the two-torus fall into 176 / 8 = 22 orbits under conjugation.

  Source organs: STDLIB/iii/aether/strophinx.iii (the 22 flat orbits of Q8) and
  STDLIB/iii/aether/tomeus.iii (the exact spectrum that is read on them).

  Built with Lean 4.35.0 on 2026-12-10 and imported by Aperanton.lean.
-/
import Aperanton.Perron

set_option linter.style.header false

/-!
# Commuting tuples and the flat sectors of the quaternion group

A flat connection on the torus `T^n` with a finite gauge group `G` is, after gauge fixing along
a spanning tree, an `n`-tuple of pairwise commuting elements of `G`, and two tuples give the same
connection exactly when they are conjugate by one element of `G`. By the lemma that is not
Burnside's, the number of orbits of commuting `n`-tuples is the number of commuting
`(n+1)`-tuples divided by `|G|`.

* `card_commuting_pairs`: for every finite group, the commuting pairs number
  `(number of conjugacy classes) * |G|`. This is the count of flat connections on the two-torus.
* `card_quaternion`: the quaternion group `QuaternionGroup 2` has eight elements.
* `card_commuting_pairs_quaternion`: it has 40 commuting pairs, so five classes.
* `card_commuting_triples_quaternion`: it has 176 pairwise commuting triples.
* `flat_orbits_three_torus_quaternion`: `176 = 22 * 8`, so the commuting pairs fall into 22
  orbits under simultaneous conjugation: the 22 flat sectors, equal in number to the 22 types of
  the quantum double of the group.
* `flat_orbits_two_torus_quaternion`: the same statement under the name of the torus it counts.
-/

namespace Aperanton.CommutingTuplesAndFlatSectorsOfTheQuaternionGroup

/-- **Flat connections on the two-torus.** For every finite group the commuting pairs number
the class number times the order. -/
theorem card_commuting_pairs (G : Type*) [Group G] :
    Nat.card { p : G × G // Commute p.1 p.2 } = Nat.card (ConjClasses G) * Nat.card G :=
  card_comm_eq_card_conjClasses_mul_card G

/-- The quaternion group of order eight. -/
abbrev Q8 : Type := QuaternionGroup 2

/-- `Q8` has eight elements. -/
theorem card_quaternion : Fintype.card Q8 = 8 := by
  rw [QuaternionGroup.card]

set_option maxRecDepth 100000 in
/-- `Q8` has 40 commuting pairs: `40 = 5 * 8`, five classes. -/
theorem card_commuting_pairs_quaternion :
    (Finset.univ.filter fun p : Q8 × Q8 => p.1 * p.2 = p.2 * p.1).card = 40 := by
  decide

set_option maxRecDepth 1000000 in
/-- `Q8` has 176 pairwise commuting triples. -/
theorem card_commuting_triples_quaternion :
    (Finset.univ.filter fun t : Q8 × Q8 × Q8 =>
      t.1 * t.2.1 = t.2.1 * t.1 ∧ t.1 * t.2.2 = t.2.2 * t.1 ∧
        t.2.1 * t.2.2 = t.2.2 * t.2.1).card = 176 := by
  decide

/-- **The 22 flat sectors.** The commuting triples are 22 times the order of the group: by the
orbit-counting lemma the commuting pairs of `Q8` fall into 22 orbits under simultaneous
conjugation. -/
theorem flat_orbits_three_torus_quaternion :
    (Finset.univ.filter fun t : Q8 × Q8 × Q8 =>
      t.1 * t.2.1 = t.2.1 * t.1 ∧ t.1 * t.2.2 = t.2.2 * t.1 ∧
        t.2.1 * t.2.2 = t.2.2 * t.2.1).card = 22 * Fintype.card Q8 := by
  rw [card_commuting_triples_quaternion, card_quaternion]

/-- The same count under the name of the torus it belongs to: the flat connections of the
two-torus, as orbits of commuting pairs under simultaneous conjugation. -/
alias flat_orbits_two_torus_quaternion := flat_orbits_three_torus_quaternion

end Aperanton.CommutingTuplesAndFlatSectorsOfTheQuaternionGroup
