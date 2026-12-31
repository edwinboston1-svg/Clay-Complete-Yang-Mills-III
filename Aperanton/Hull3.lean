/-
  Aperanton/Hull3.lean -- THE ONE-BIG-CUBE DOMAIN'S COARSE HULL AT L = 3, AND THE SIXTEEN CORNERS,
  ABOVE THE BARE KERNEL (THE ROAD'S PLAN R25.4; THE CROSSING CAMPAIGN §33 ADDENDUM NOTE 11;
  THE PROOF Step 29; from STDLIB/build/aperanton/ladder/Hull3.lean under namespace Hull3).
  No import, no axiom, no placeholder; decide and omega the proof terms.

  Conventions (Comm. Math. Phys. 109, p. 257): small cubes of unit side with integer corners;
  a big cube of side L = 3 with index i ∈ ℤ⁴ is the closed cell ∏ [3 i_k, 3 i_k + 3];
  the domain Z is the big cube of index 0 read as its 81 small cubes, the cell [0, 3]⁴;
  its one-layer enlargement Z̃ is [-1, 4]⁴; a big cube belongs to the smallest coarse domain
  containing Z̃ iff it meets Z̃ with positive measure, i.e. iff the open intervals
  (3 i_k, 3 i_k + 3) and (-1, 4) meet in every coordinate.

  (1) hull_is_three_block: in every coordinate the admitted indices are exactly -1, 0, 1
      (the 3⁴ block), by enumeration over the indices -3 .. 3 (an index outside that range has
      its cell outside [-9, 12], disjoint from [-1, 4] a fortiori).
  (2) corner_coordinates_disjoint: on the coarse grid of the 3⁴ block (vertices with coordinates
      in {-3, 0, 3, 6}, in small units), no vertex lies in two distinct CORNER cubes of the block
      (a corner cube has every index ±1): the cube of index -1 in a coordinate contains only the
      vertices with that coordinate in {-3, 0}, the cube of index +1 only {3, 6}, and two corner
      cubes differ in some coordinate. Hence any spanning graph on the grid meeting all sixteen
      corner cubes holds sixteen distinct vertices and at least fifteen edges, and the block's
      linear size (in coarse units) is at least 15; the central cube's skeleton attains it.
  (3) printed_inequality_fails_at_L3: the inequality as printed on p. 19 of Comm. Math. Phys. 116,
      2 d_k(Z_i) ≥ L d_{k+1}(Z′_i), at d_k(Z) = d_{k+1}(Z′) = 15 and L = 3 reads 30 ≥ 45, which
      is false; and at L = 3 the domain and its hull are one shape at two scales, so the two sizes
      are equal whatever the metric and 2δ ≥ 3δ fails for every δ > 0 (extraction_form_fails_at_L3
      is the weaker form with the extraction's factors (1 - 5δ), (1 - 6δ) at δ = 1/30, times 30:
      750 ≥ 1080, false as well).
-/

namespace Hull3

/-- the coordinate test: the big cube of index i (cell [3i, 3i+3]) meets (-1, 4) with positive measure -/
def meets (i : Int) : Bool := decide (3 * i < 4) && decide (3 * i + 3 > -1)

/-- the indices tested: -3 .. 3 -/
def idx : List Int := [-3, -2, -1, 0, 1, 2, 3]

theorem hull_is_three_block :
    idx.all (fun i => meets i == (i == -1 || i == 0 || i == 1)) = true := by decide

/-- a coarse-grid vertex coordinate (small units) of the 3⁴ block's grid -/
def gridCoord : List Int := [-3, 0, 3, 6]

/-- the cube of index i (closed cell [3i, 3i+3]) contains the coordinate value v -/
def inCube (i v : Int) : Bool := decide (3 * i ≤ v) && decide (v ≤ 3 * i + 3)

/-- no grid coordinate lies in both the cube of index -1 and the cube of index +1 -/
theorem corner_coordinates_disjoint :
    gridCoord.all (fun v => !(inCube (-1) v && inCube 1 v)) = true := by decide

/-- the arithmetic of the refutation, the inequality as printed: 2·15 ≥ 3·15 is false -/
theorem printed_inequality_fails_at_L3 : ¬ ((2 * 15 : Nat) ≥ 3 * 15) := by decide

/-- the same for every positive size: at L = 3 the two sizes are equal, and 2δ ≥ 3δ fails for δ > 0 -/
theorem two_delta_lt_three_delta (δ : Nat) (h : 0 < δ) : ¬ (2 * δ ≥ 3 * δ) := by omega

/-- the extraction's weaker form, 2(1-5δ)·15 ≥ (1-6δ)·3·15 at δ = 1/30, times 30: false as well -/
theorem extraction_form_fails_at_L3 : ¬ ((2 * 25 * 15 : Nat) ≥ 24 * 3 * 15) := by decide

#print axioms hull_is_three_block
#print axioms corner_coordinates_disjoint
#print axioms printed_inequality_fails_at_L3
#print axioms two_delta_lt_three_delta
#print axioms extraction_form_fails_at_L3

end Hull3
