# The mass gap of four-dimensional Yang–Mills theory from the Wilson lattice

**Edwin Boston III**

18 December 2026

---

## 1. The construction

The whole of this paper is carried by one construction. This section says what it is: its parts
in 1.1 to 1.7, and its characteristics in 1.8 to 1.19.

The words of the construction are those of a box with four knobs. Beside each word stands the
term in common use, and the name, in `monospace`, of the definition or theorem that it denotes
in the Lean 4 library `Aperanton`. A statement printed with a Lean name is a theorem of that
library. It has been checked by the Lean kernel, and it rests on no axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. Section 1.20 lists the module in which each name stands.

### 1.1 The box

A box carries four knobs, numbered 0, 1, 2, 3. Knob `μ` has `N_μ ≥ 1` stops around its circle,
and one click past its last stop lands on its first. A **position** of the box is a setting of
the four knobs,

    x ∈ Site4D N = ℤ/N₀ℤ × ℤ/N₁ℤ × ℤ/N₂ℤ × ℤ/N₃ℤ

(a site of the periodic lattice with sides `N₀, N₁, N₂, N₃`). The four numbers of stops are
free; the knobs need not have equally many.

A **step** is one click of one knob forward from one position: a pair

    (x, μ) ∈ Link4D N = Site4D N × {0, 1, 2, 3}

(a link). The step `(x, μ)` leads from `x` to `x + e_μ`, the position with knob `μ` advanced by
one stop (`shiftSite4D`). Four steps lead forward from every position.

A **square** is a position `x` together with two different knobs `μ < ν` (a plaquette;
`Plaquette4D N`). It stands for the loop of four clicks: knob `μ` forward, knob `ν` forward,
knob `μ` back, knob `ν` back. Clicks of two different knobs commute,
`x + e_μ + e_ν = x + e_ν + e_μ` (`shiftSite4D_comm`), so after the four clicks every knob is
where it started.

The box has `N₀N₁N₂N₃` positions, `4·N₀N₁N₂N₃` steps and `6·N₀N₁N₂N₃` squares (`card_site4D`,
`card_link4D`, `card_plaquette4D`); six is the number of pairs of knobs
(`card_orientedPlanes4D`).

### 1.2 The coupler and the painted ball

Every step has its own coupler, and a coupler turns a painted ball. The turns that a coupler can
make form a group `G`. Throughout, `G` is a compact Hausdorff topological group with a countable
base of open sets, taken with its Borel sets. A step taken backward runs its turn in reverse: the
turn of the reversed step is the inverse element.

The ball is read through a **carrier**: a continuous unitary representation `ρ : G → U(d)` of
dimension `d ≥ 2` that leaves no subspace of `ℂ^d` in place except `{0}` and `ℂ^d` itself. In
the library a representation is the structure `ContUnitaryRep`, with the laws `ρ(1) = 1`,
`ρ(gh) = ρ(g)ρ(h)`, `ρ(g)ρ(g)* = 1` and the continuity of every matrix entry, and a carrier is
the structure `CompactNonAbelianGaugeCarrier`, with the fields `rep`, `two_le_dim` and
`subspace_irred`.

**Order matters.** A group with a carrier is not commutative: it has two turns `g`, `h` with
`gh ≠ hg` (`CompactNonAbelianGaugeCarrier.not_mul_comm`). A ball pinned through its top, which
can only spin about the pin (the circle group), therefore has no carrier, and neither has the
line `ℝ` nor a cyclic group. The construction does not admit them. How far two turns are from
commuting is a number: with the commutator frustration

    1 − Re Tr ρ(x y x⁻¹ y⁻¹) / d        (`commFrust`),

the total of the frustration over all pairs of turns, each coupler counted with the volume of
Section 1.10, is exactly

    1 − 1/d²        (`haar_commutator_frustration_of_subspaceIrred`),

which is `3/4` for `SU(2)` in its defining representation
(`su2_haar_commutator_frustration_eq_three_fourths`).

**The groups of this paper.** `G` is a compact connected simple Lie group in the sense of the
structure `IsCompactConnectedSimpleLieGroup G`. The structure consists of: the connectedness of
`G`; a carrier of dimension `repDim ≥ 2`; a datum that names the order of the centre, with the
centre finite and of that order; the dichotomy that a closed normal subgroup of `G` is `G` itself
or lies in the centre; and the simplicity of the quotient of `G` by its centre. The dichotomy
excludes products such as `SU(2) × SU(2)`. No field of the structure mentions a box, a setting
of the dial, a scale or a gap.

*All twenty compact connected simple Lie families, universal covers, and faithful carriers.*
The compact connected simple Lie groups fall into twenty Cartan–quotient families
(`CompactSimpleFamilyTag20`, `card_compactSimpleFamilyTag20`, `CompactSimpleGaugeFamily`):
thirteen classical families (`SU(r+1)` and its central quotients `SUNQuotientGroup`,
`SpinOddGroup`, `SONGroup` odd, `SpGroup`, `PSpGroup`, `Spin4k2Group`, `SONGroup` and
`PSOGroup` of types `D_{2k+1}` and `D_{2k}`, `Spin4kGroup`, and `SemiSpin4kGroup`) and
seven exceptional families (`G2CompactGroup`, `F4CompactGroup`, `E6ScCompactGroup`,
`E6AdCompactGroup`, `E7ScCompactGroup`, `E7AdCompactGroup`, `E8CompactGroup`). Every
family carries strictly positive dimension, dual Coxeter number, centre order, fundamental
index, Dynkin indices and one- and two-loop beta coefficients
(`all_20_families_pos_invariants_and_beta`, `centralQuotientDatum_covered_by_20_families`,
`key_families_dynkin_and_kappa_pins`).

**Proven** (`every_compactSimpleGaugeFamily_realized`,
`classical13_universal_cover_and_faithful_complete`,
`exceptional7_central_cover_and_plaquette_largeField`). Every one of the twenty constructors
`F : CompactSimpleGaugeFamily` is realised by a concrete compact Hausdorff topological group
`G_F` with its structure `IsCompactConnectedSimpleLieGroup G_F`, a faithful matrix gauge
carrier `FaithfulGaugeCarrier G_F F.faithfulRepDim` (continuous unitary representation that
is injective on `G_F`, with its positive Killing ratio `c_R`), a concrete central covering
homomorphism `π_alg : G_alg →* G_F` whose kernel has cardinality `F.pi1Order`, and a
topological universal covering group `G_sc` (`SimplyConnectedSpace G_sc`) with a continuous
surjective homomorphism `π : G_sc →* G_F` of finite central kernel. For the exceptional groups
the adjoint realisations have trivial centre and exact dimensions `14`, `52`, `78`, `133`,
`248` (`g2_dim14_killingRatio_and_rate`, `f4_dim52_killingRatio_and_rate`,
`e6Ad_dim78_killingRatio_and_rate`, `e7Ad_dim133_killingRatio_and_rate`,
`simpleLieDim_e8_eq`, `e8CompactGroup_center_card`). On the classical series the Killing
ratios are exact: `4` for `SU(2)`, `6` for `SU(3)`, `n − 2` for `SO(n)`, `2(r + 1)`
for `Sp(r)`, and exact on `Spin(4k)` (`killingRatio_su2_eq_four`, `killingRatio_su3_eq_six`,
`son_killing_ratio_eq_sub_two`, `sp_killing_ratio_eq_two_mul_succ`,
`spin4kDirac_killing_ratio`). Because the centre of `Spin(4k)` is the Klein four-group
`ℤ₂ × ℤ₂`, no irreducible representation of `Spin(4k)` is faithful
(`spin4k_klein_four_center`, `spin4k_no_faithful_irred_rep`); its faithful carrier is the
reducible Dirac representation `spin4kDiracRep` (`spin4kDiracRep_faithful_not_irred`), while
on every other simply-connected family the fundamental or half-spin carrier is already
injective. Both `SO(2)` and `SU(2) × SU(2)` are refused as compact connected simple Lie
groups (`so2_not_compactConnectedSimpleLieGroup`,
`su2Prod_not_compactConnectedSimpleLieGroup`), and `U(2)` has no faithful gauge carrier
(`u2_defining_no_faithfulGaugeCarrier`).

**Proven** (`exists_simplyConnected_universalCover_onto_group`,
`univCover_pullback_wilsonAction4D_and_ymExpect4D`,
`simplyConnectedSpace_sphere`, `sunQuot_simplyConnected_universalCover_and_ymExpect4D`,
`all20_quotient_not_simplyConnectedSpace`). Every compact connected simple Lie group `(G, L)`
possesses a compact connected simple topological universal covering group `UnivCover L`
(`SimplyConnectedSpace`, built from local exponential sheets and path-homotopy classes) with
a continuous surjective homomorphism `univProjOntoGroup L : UnivCover L →* G` whose kernel is
finite and central (`univProj_ker_le_center`, `finite_univProj_ker`,
`finite_univProjOntoGroup_ker`). The invariant volume `linkHaar4D` pushes forward along the
cover, so the Wilson action, Boltzmann wave, total `wilsonPartition4D` and every gauge-invariant
reading `ymExpect4D` pull back identically to the universal cover. Every unit sphere
`S^{d−1}` (`d ≥ 3`) and every unitary group `SUNGroup N` (`N ≥ 1`) is proved
`SimplyConnectedSpace` directly; conversely, every non-trivial central cover of a compact
connected simple group forces `¬ SimplyConnectedSpace` on the quotient by covering-space
monodromy, proved uniformly across all ten central-quotient families
(`not_simplyConnectedSpace_of_nontrivial_centralCover`,
`so3_not_simplyConnectedSpace_and_guard_refusal`,
`exceptional_adjoint_not_simplyConnectedSpace`,
`all20_ymExpect4D_faithful_closedLoop_gauge_inv`).

### 1.3 A configuration

A **configuration** of the box is one turn for every step,

    U : Link4D N → G

(a lattice gauge field). Under step-by-step multiplication the configurations form a compact
group, the product of `4·N₀N₁N₂N₃` copies of `G`.

### 1.4 The square and its mismatch

Carry the ball once around the square `p = (x, μ < ν)`. It comes back turned by

    U_p = U(x, μ) · U(x + e_μ, ν) · U(x + e_ν, μ)⁻¹ · U(x, ν)⁻¹        (`plaquetteHolonomy4D`)

(the holonomy of the plaquette). When `U_p = 1` the ball comes back upright and the square has no
mismatch. In the configuration whose every turn is the identity, every square is upright
(`plaquetteHolonomy4D_upright`).

The mismatch of a square is read by one real function `s` on `G` (the plaquette function),
applied to `U_p`. Wilson's function [1] is the real part of the trace of the carrier,

    s(u) = Re Tr ρ(u)        (`charPlaq`; `CompactNonAbelianGaugeCarrier.wilsonPlaq`).

It is continuous (`continuous_charPlaq`). It does not change when the ball is re-based,
`s(h u h⁻¹) = s(u)` (`charPlaq_conj`), nor when the loop is run backward, `s(u⁻¹) = s(u)`
(`charPlaq_inv`). It is bounded by the dimension, `|s(u)| ≤ d` (`abs_charPlaq_le_dim`), and it
takes the value `d` at the identity (`charPlaq_one_dim`). The **deficit** of a square is
`d − s(U_p)`. Call the distance of `ρ(u)` from the identity matrix, the square root of
`Σ_{i,j} |ρ(u)_{ij} − δ_{ij}|²`, the **tilt** of a ball that comes back turned by `u`. The
deficit is half the square of the tilt:

    d − s(u) = ½ Σ_{i,j} |ρ(u)_{ij} − δ_{ij}|²        (`deficit_eq_half_sum_normSq`),

and so `0 ≤ d − s(u) ≤ 2d` (`deficit_nonneg_and_le`). Half the tilt gives a quarter of the
deficit. For any two turns `g`, `h`, `2(d − s(g⁻¹h)) = Σ_{i,j} |ρ(h)_{ij} − ρ(g)_{ij}|²`
(`two_deficit_eq`).

The definitions that follow take an arbitrary function `s`. Each theorem names what it uses of
`s`: continuity; invariance under re-basing, `s(h u h⁻¹) = s(u)`; symmetry under reversal,
`s(u⁻¹) = s(u)`. Wilson's function has all three.

### 1.5 The Damping Dial and the standing wave

The box has one dial, a real number `β` (the coupling). At the setting `β` the **standing wave**
of the box is the function on configurations

    w_β(U) = exp( β · Σ_p s(U_p) )        (`wilsonAction4D`, `wilsonBoltzmann4D`)

(the Boltzmann weight of Wilson's action), where the sum runs over all the squares of the box.

(a) `w_β(U) > 0` at every configuration and at every real `β` (`wilsonBoltzmann4D_pos`).

(b) `w_0(U) = 1` at every configuration (`wilsonBoltzmann4D_beta_zero`).

(c) `w_β` is continuous in the configuration when `s` is continuous
(`continuous_wilsonBoltzmann4D`).

(d) Write `1` for the configuration whose every turn is the identity. Its wave is
`w_β(1) = exp(β · s(1) · 6·N₀N₁N₂N₃)` (`wilsonBoltzmann4D_upright`), and for every configuration

    w_β(U) / w_β(1) = exp( −β · Σ_p ( s(1) − s(U_p) ) )        (`wilsonBoltzmann4D_div_upright`).

For Wilson's function this is

    w_β(U) / w_β(1) = exp( −(β/2) · Σ_p Σ_{i,j} |ρ(U_p)_{ij} − δ_{ij}|² )
                                                        (`charBoltzmann_div_upright_eq`).

So at a positive setting of the dial the arrangement in which every square returns the ball
upright carries the full intensity, and every mismatched square damps an arrangement by the
factor `exp(−β · deficit)`: gently for a small tilt, most for the largest deficit, and never to
zero.

### 1.6 The total

The space of configurations carries one volume that no turn changes (Section 1.10). It is
written `dU`, and it gives the whole space the volume 1 (`linkHaar4D`, `linkHaar4D_univ`). The
**total** of the wave is

    Z(β; N) = ∫ w_β(U) dU        (`wilsonPartition4D`)

(the partition function): the reading of a meter that takes in the whole wave at once.

For continuous `s`, `Z(β; N) > 0` at every real `β` (`wilsonPartition4D_pos`). At the setting
zero, `Z(0; N) = 1` (`wilsonPartition4D_beta_zero`). If `|s| ≤ B` then

    exp( −|β| · B · 6·N₀N₁N₂N₃ ) ≤ Z(β; N) ≤ exp( |β| · B · 6·N₀N₁N₂N₃ )
                                                        (`wilsonPartition4D_bounds`).

### 1.7 The readings

A **pickup** is a real function `F` of the configuration (an observable). At the setting `β` it
reads

    ⟨F⟩ = ( ∫ w_β(U) F(U) dU ) / Z(β; N)        (`ymExpect4D`)

(the expectation of `F`): the total of the wave carried through `F`, divided by the total of
the wave. The pickup that is constantly 1 reads 1 (`ymExpect4D_one`), and the square of a pickup
never reads below zero (`ymExpect4D_sq_nonneg`).

### 1.8 The construction is wave-only

The construction has one primitive: the function `w_β` on the configurations of the box. The
total `Z` is formed from it by one integration, and a reading by the quotient of two such
integrations. Every later object of this paper is made from totals and readings. Nothing else
enters. There is no particle and no path of a particle, and no quantity is attached to a single
configuration other than the value of the wave there.

### 1.9 The construction is deterministic

For a group `G`, a function `s`, a setting `β` and a box `N`, the total `Z(β; N)` is one real
number, and the reading `⟨F⟩` of a pickup is one real number. Nothing in the construction is
drawn, sampled, run or counted by frequency. A theorem about the box is a statement about these
numbers.

A reading is a quotient of two totals. A pickup that does not touch a step cannot tell apart
the turns of that step; what the pickup receives is the sum, over all the arrangements of the
steps it does not touch, taken at once, of the wave carried through it. Where the words mean,
expectation, variance or moment occur in the names of the library, they name such quotients of
totals and nothing else.

### 1.10 The construction is ergodic

The wave is spread over every configuration at once, and the volume against which it is
totalled is fixed by one requirement: that no turn of a coupler change it.

*On one coupler.* The group `G` carries exactly one volume of total 1 that is unchanged when a
fixed turn `a` is applied before every turn (`probHaar`; the normalised Haar measure): a volume
of total 1 with that invariance equals it (`eq_probHaar_of_isMulLeftInvariant_prob`). From this
uniqueness alone the same volume is unchanged when a fixed turn is applied after every turn
(`probHaar_mul_right`), when every turn is reversed (`probHaar_inv`), and when the ball is
re-based (`probHaar_conj`).

*On the whole box.* The volume `dU` is the product, over the steps, of that volume
(`linkHaar4D`). It is the normalised invariant volume of the compact group of configurations
(`linkHaar4D_eq_probHaar`), and it is the only one: a volume of total 1 on the configurations of
a box that no turn of the couplers changes is `dU` (`eq_linkHaar4D_of_isMulLeftInvariant_prob`).
The turns of the couplers act on the configurations with exactly one invariant volume of total
1; the action is uniquely ergodic.

The total therefore holds no choice: no arrangement to start from, no order in which
arrangements are taken, and no weighting of one arrangement against another beyond the wave
itself. At the setting zero of the dial the wave is constant, and the box is that volume alone.

### 1.11 Every arrangement is present

By 1.5 (a) the wave is strictly positive at every configuration at every setting of the dial.
The damping is finite, and no arrangement is removed from the total at any `β`. By 1.5 (c) and
(d) the upright arrangement is surrounded by a continuum of tilted arrangements, each of which
carries the intensity that its deficits leave it.

The total weighs the damping of each arrangement against the number of arrangements. By
`wilsonPartition4D_bounds`, `|log Z(β; N)| ≤ |β| · B · 6·N₀N₁N₂N₃`: the logarithm of the total
grows at most in proportion to the number of squares.

### 1.12 The wave reads closed loops only

Re-base the ball at every position `x` by a turn `g(x)`. The configuration `U` becomes

    (g·U)(x, μ) = g(x) · U(x, μ) · g(x + e_μ)⁻¹        (`gaugeTransform4D`)

(a gauge transformation), and `g·(h·U) = (gh)·U` (`gaugeTransform4D_mul`). The turn around a
square is then seen from the new base,

    (g·U)_p = g(x) · U_p · g(x)⁻¹        (`plaquetteHolonomy4D_gaugeTransform`).

For a function `s` that re-basing does not change, the wave is unchanged,
`w_β(g·U) = w_β(U)` (`wilsonBoltzmann4D_gauge_invariant`). The volume `dU` is unchanged
(`measurePreserving_gaugeTransform4D`). So every pickup reads the same on the re-based
configurations, `⟨F(g·)⟩ = ⟨F⟩` (`ymExpect4D_gauge_invariant`). The wave knows the turns of the
couplers through closed loops, and through nothing else.

### 1.13 No reading depends on how the wave is normalised

Adding a constant `c` to `s` multiplies the wave of every configuration, and the total, by the
one factor `exp(β · c · 6·N₀N₁N₂N₃)` (`wilsonAction4D_add_const_eq`,
`wilsonPartition4D_add_const_eq`), and it changes no reading:

    ⟨F⟩ computed with s + c  =  ⟨F⟩ computed with s        (`ymExpect4D_add_const_eq`).

Whether the upright arrangement is counted as 1, as in 1.5 (d), or as `w_β(1)`, is immaterial to
every pickup. For continuous `s`, the comparison of the totals of two boxes on which this paper
rests is unaffected in the same way (`swapDefect4D_add_const_eq`): two boxes of half the length
hold exactly as many squares as the one box of the full length.

### 1.14 The symmetries of the box

*Shifts.* Move every turn of a configuration by a fixed displacement `v` of the positions,
`(τ_v U)(x + v, μ) = U(x, μ)` (`shiftConfig`). The wave is unchanged
(`wilsonBoltzmann4D_shiftConfig`), the volume is unchanged (`measurePreserving_shiftConfig`),
and every pickup reads the same on the shifted configurations (`ymExpect4D_shiftConfig`). This
holds for every function `s` and every real `β`.

*The 384 signed permutations of the knobs.* The group `SignedPerm4` permutes the four knobs and
reverses any of them; it has 384 elements (`card_signedPerm4`). An element of it carries the
configurations of a box to those of the box whose numbers of stops it matches (`actConf`). For
a function `s` unchanged by re-basing and by reversal, and for every real `β`, it preserves the
volume (`measurePreserving_actConf`), the sum of `s` over the squares and with it the wave
(`wilsonAction4D_actConf`), the total (`wilsonPartition4D_eq_of_signedPerm`) and the readings
(`ymExpect4D_actConf`). On a box with
equally many stops on every knob, all 384 are symmetries (`ymExpect4D_actConfIso`). On a box
with equally many stops on knobs 1, 2, 3, the 48 that keep knob 0 in place are symmetries
(`card_axis0Fix`, `ymExpect4D_actConfAxis0Fix`).

*The total does not know which knob is which.* For a function `s` with `s(u⁻¹) = s(u)`, every
real `β` and every permutation `σ` of the knobs,

    Z(β; N∘σ) = Z(β; N)        (`wilsonPartition4D_perm_axes`).

### 1.15 Reflection positivity

Let knob `μ` have an even number `2n` of stops, `n ≥ 1`. Reflect the box in knob `μ`: send the
stop `x_μ` to `−x_μ`, and reverse the steps of knob `μ` (`reflLinkConfigAxis μ`). Write `θU`
for the reflected configuration. Let `F` be a continuous pickup that reads one half of the box
only: the steps of knob `μ` that start at the stops `0, …, n − 1`, and the steps of the other
three knobs at the stops `0, …, n`. For a continuous function `s` unchanged by re-basing and by
reversal, and for every real `β`,

    ⟨ F(θU) · F(U) ⟩ ≥ 0        (`ymExpect4D_site_reflection_positive_axis`).

This holds for each of the four knobs. No knob is time until one is chosen, and whichever is
chosen, the positivity is there.

### 1.16 Everything is finite, and every statement is exact

The space of configurations is compact and the wave is continuous. So every continuous pickup
has a finite total (`integrable_continuous_linkHaar4D`), with no cutoff other than the box
itself and with nothing subtracted. A statement about the box is an equality or an inequality
between real numbers defined in this way. Where a bound is used in a proof, the theorem that
uses it carries the bound; no remainder is left open.

The two limits of this paper, more stops on every knob and a higher setting of the dial, are
limits of these numbers.

### 1.17 Every group at once, and two groups in one box

The definitions and theorems of this section are stated for every group `G` of 1.2 and every
function `s` of the stated kind. Each theorem is proved once, for all of these groups together.

Let every step turn two balls at once, one by a turn of `G` and one by a turn of a second group
`H`, with the function `(g, h) ↦ s₁(g) + s₂(h)` on `G × H`. Then the invariant volume of the
pair is the product of the two volumes (`probHaar_prod`), the total is the product of the two
totals (`wilsonPartition4D_prod`), the product of a pickup on the first balls and a pickup on
the second reads the product of their two readings (`ymExpect4D_prod`), and, for continuous
`s₂`, a pickup on the first balls alone reads what it reads in the box of `G` alone, whatever
`s₂` is (`ymExpect4D_prod_fst`).

### 1.18 One dial, and no length

Besides the group and its function, the construction holds two data: the setting `β` of the
dial and the numbers of stops `N₀, N₁, N₂, N₃`. It holds no length. A step is a click.

### 1.19 Checked by the kernel

Every definition named in this section is a definition of the library `Aperanton`, and every
statement printed with a Lean name is a theorem of it. The library is written in Lean 4
(toolchain `leanprover/lean4:v4.35.0`) over Mathlib (revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`). The command `#print axioms`, run on each theorem
named in this section, returns a subset of `propext`, `Classical.choice`, `Quot.sound`.

### 1.20 Where each name stands

| Names | Module of `LEAN/aperanton/Aperanton/` |
|---|---|
| `Site4D`, `Link4D`, `Plaquette4D`, `shiftSite4D`, `shiftSite4D_comm`, `card_site4D`, `card_link4D`, `card_plaquette4D`, `card_orientedPlanes4D`; `CompactNonAbelianGaugeCarrier` and its `not_mul_comm` and `wilsonPlaq`; `haar_commutator_frustration_of_subspaceIrred`, `su2_haar_commutator_frustration_eq_three_fourths`; `plaquetteHolonomy4D`, `gaugeTransform4D`, `gaugeTransform4D_mul`, `plaquetteHolonomy4D_gaugeTransform`; `wilsonAction4D`, `wilsonBoltzmann4D` and its `_pos`, `_beta_zero`, `_gauge_invariant`; `continuous_wilsonBoltzmann4D`; `linkHaar4D`, `linkHaar4D_univ`, `measurePreserving_gaugeTransform4D`, `integrable_continuous_linkHaar4D`; `wilsonPartition4D` and its `_pos`, `_beta_zero`, `_bounds`, `_perm_axes`; `ymExpect4D` and its `_one`, `_sq_nonneg`, `_gauge_invariant`; `charPlaq`, `continuous_charPlaq`, `charPlaq_conj`, `charPlaq_inv`, `abs_charPlaq_le_dim` | `LatticeGaugeModel4D` |
| `ContUnitaryRep`; `probHaar`, `eq_probHaar_of_isMulLeftInvariant_prob`, `probHaar_mul_right`, `probHaar_inv`, `probHaar_conj` | `CompactHaarPeterWeyl` |
| `commFrust` | `CentrelessAdjointFrustration` |
| `IsCompactConnectedSimpleLieGroup` | `ClayYangMillsDefs` |
| `charPlaq_one_dim`, `two_deficit_eq` | `CarrierSmallBallRate4D` |
| `plaquetteHolonomy4D_upright`, `wilsonBoltzmann4D_upright`, `wilsonBoltzmann4D_div_upright`, `deficit_eq_half_sum_normSq`, `deficit_nonneg_and_le`, `charBoltzmann_div_upright_eq`, `ymExpect4D_add_const_eq` | `StandingWaveOfTheBoxRelativeToTheUprightConfiguration4D` |
| `wilsonAction4D_add_const_eq`, `wilsonPartition4D_add_const_eq`, `swapDefect4D_add_const_eq` | `WilsonSeamAndBulkInvariance4D` |
| `linkHaar4D_eq_probHaar`, `eq_linkHaar4D_of_isMulLeftInvariant_prob`, `probHaar_prod`, `wilsonPartition4D_prod`, `ymExpect4D_prod`, `ymExpect4D_prod_fst` | `WilsonMeasureOfAProductOfTwoGaugeGroupsFactorises4D` |
| `shiftConfig`, `wilsonBoltzmann4D_shiftConfig`, `measurePreserving_shiftConfig`, `ymExpect4D_shiftConfig` | `LatticeSchwingerO4` |
| `SignedPerm4`, `card_signedPerm4`, `card_axis0Fix` | `SignedPermGroup4D` |
| `actConf`, `measurePreserving_actConf`, `wilsonAction4D_actConf`, `wilsonPartition4D_eq_of_signedPerm`, `ymExpect4D_actConf`, `ymExpect4D_actConfIso`, `ymExpect4D_actConfAxis0Fix`, `reflLinkConfigAxis`, `ymExpect4D_site_reflection_positive_axis` | `WilsonLatticeGroup4D` |
| `CompactSimpleFamilyTag20`, `card_compactSimpleFamilyTag20`, `CompactSimpleGaugeFamily`, `all_20_families_pos_invariants_and_beta`, `centralQuotientDatum_covered_by_20_families`, `key_families_dynkin_and_kappa_pins`, `FaithfulGaugeCarrier`, `killingRatio_su3_eq_six`, `son_killing_ratio_eq_sub_two`, `sp_killing_ratio_eq_two_mul_succ`, `spin4kDirac_killing_ratio`, `spin4k_klein_four_center`, `spin4k_no_faithful_irred_rep`, `spin4kDiracRep`, `spin4kDiracRep_faithful_not_irred`, `u2_defining_no_faithfulGaugeCarrier`, `SONGroup`, `SpGroup`, `Spin4kGroup` | `CompactSimpleGaugeData4D` |
| `killingRatio_su2_eq_four` | `ClayCompleteJaffeWittenTarget4D` |
| `SUNGroup` | `SUNCompactSimpleLieGroup4D` |
| `SUNQuotientGroup`, `SpinOddGroup`, `Spin4k2Group`, `PSpGroup`, `PSOGroup`, `SemiSpin4kGroup`, `classical13_universal_cover_and_faithful_complete` | `ClassicalSpAndSpinGroups4D` |
| `G2CompactGroup`, `F4CompactGroup`, `E6ScCompactGroup`, `E6AdCompactGroup`, `E7ScCompactGroup`, `E7AdCompactGroup`, `exceptional7_central_cover_and_plaquette_largeField` | `ExceptionalCompactLieGroups4D` |
| `g2_dim14_killingRatio_and_rate`, `f4_dim52_killingRatio_and_rate`, `e6Ad_dim78_killingRatio_and_rate`, `e7Ad_dim133_killingRatio_and_rate` | `AdjointCompactSimpleGroup4D` |
| `E8CompactGroup`, `e8IsCompactConnectedSimpleLieGroup`, `simpleLieDim_e8_eq`, `e8CompactGroup_center_card`, `so2_not_compactConnectedSimpleLieGroup` | `SimpleLieSharpRateAndE8Group4D` |
| `UnivCover`, `univProj_ker_le_center`, `finite_univProj_ker`, `univProjOntoGroup`, `finite_univProjOntoGroup_ker`, `exists_simplyConnected_universalCover_onto_group`, `univCover_pullback_wilsonAction4D_and_ymExpect4D` | `PathHomotopyUniversalCover4D` |
| `simplyConnectedSpace_sphere`, `not_simplyConnectedSpace_of_nontrivial_centralCover`, `so3_not_simplyConnectedSpace_and_guard_refusal`, `exceptional_adjoint_not_simplyConnectedSpace`, `sunQuot_simplyConnected_universalCover_and_ymExpect4D`, `all20_quotient_not_simplyConnectedSpace`, `su2Prod_not_compactConnectedSimpleLieGroup`, `every_compactSimpleGaugeFamily_realized`, `all20_ymExpect4D_faithful_closedLoop_gauge_inv` | `AllTwentySimpleFamiliesComplete4D` |

---

## 2. Why this construction carries a mass gap

A mass gap says how fast everything other than the undisturbed state dies out along one knob.
This section shows how the characteristics of Section 1 produce one, step by step, and then
says what each characteristic did. Every statement printed with a Lean name is again a theorem
of the library; Section 2.13 lists the modules.

### 2.1 What a mass gap is

Choose one knob as time. A mass gap is a property of data of the following kind (`OSData`), of
which the pickups that read one side of a reflection in the time knob, with the form
`(x, y) ↦ ⟨(θx) · y⟩` of 1.15, are the model: a real vector
space `E`; a symmetric form `S` on it with `S(x, x) ≥ 0`; a vector `u₀` with `S(u₀, u₀) = 1`;
and for every `t ≥ 0` a shift of `E` by `t` along the time knob, with `shift 0 = id`,
`shift (s + t) = shift s ∘ shift t`, `shift t u₀ = u₀`, `S(shift t x, y) = S(x, shift t y)`, and
`S(shift t x, shift t x)` bounded in `t` for every `x`. Such data have a completed space
`OSHilbert D`, a unit vector `osVacuum D` in it, and a semigroup `osSemigroup D t` on it.

The data `D` have the **mass gap** `Δ` (`OSHasMassGap D Δ`) when:

(i) `Δ > 0`;

(ii) for every `t ≥ 0` and every `ψ` orthogonal to the vacuum,
`‖P_t ψ‖ ≤ e^{−Δt} ‖ψ‖` and `⟨ψ, P_t ψ⟩ ≤ e^{−Δt} ‖ψ‖²`, where `P_t = osSemigroup D t`;

(iii) a vector is left in place by every `P_t`, `t > 0`, exactly when it is a multiple of the
vacuum.

Clause (iii) is the uniqueness of the vacuum. It is the ergodicity of 1.10 again, now in time.

### 2.2 The comparison of two totals

For a side `N ≥ 1` take the box with `N` stops on knob 0 and `2N` on the other three, and the
box with `2N` stops on every knob (`boxHalf4D N`, `boxFull4D N`). The **comparison** is

    A(β; N) = 2 · log Z(β; N, 2N, 2N, 2N) − log Z(β; 2N, 2N, 2N, 2N)        (`swapDefect4D`)

for `β ≥ 0` (`swapDefect4D_of_nonneg`); the definition gives a negative `β` the value at `0`.
Two copies of the box of half the length stand against the one box of the full length.

`A` is one real number, made of two totals and of nothing else. `A(0; N) = 0`
(`swapDefect4D_beta_zero`). For continuous `s` it is continuous in `β`
(`continuous_swapDefect4D`), and by 1.13 it does not see how the wave is normalised.

A box of side `N` is **cold** at the setting `β` when `A(β; N) ≤ 1/80`. The number `1/80` is the
**bar**.

### 2.3 Reflection positivity makes levels

Take knob 0 as time. The other three knobs, with `M = (M₁, M₂, M₃)` stops, make the slice.
Truncate the wave: on each square replace `exp(β (d + 1 + s))` by its Taylor polynomial of
degree `K` in `β (d + 1 + s)` (`wPoly`, `polyBoltzmann4D`; `1 ≤ d + 1 + s ≤ 2d + 1` by
`shiftedChar_bounds`). For `β ≥ 0` the truncated total of the box with `t ≥ 1` stops on knob 0
is the trace of a power:

    Z_K(β; t, M) = Tr( T^t )        (`polyPartition4D_eq_trace_pow`),

where `T` (`gramSlice`) is a real symmetric matrix on a finite set of modes of the slice
(`gramSlice_isHermitian`). Each entry of `T` is the total, over the configurations of the slice,
of a product of two functions, one for each of its two modes; so every eigenvalue of `T` is
non-negative (`gramSlice_eigenvalues_nonneg`). This is reflection positivity (1.15) in the form
of a matrix.

The eigenvalues `λ₀ ≥ λ₁ ≥ … ≥ 0` of `T` are the **levels** of the slice. They do not depend on
`t`, and `Z_K(β; t, M) = Σ_i λ_i^t` (`trace_pow_eq_sum_eigenvalues_pow`). As `K` grows the truncated totals converge to
`exp(β (d + 1) · 6·t·M₁M₂M₃) · Z(β; t, M)` (`tendsto_polyPartition4D`): the total of the wave, in
a normalisation that the comparison does not see (1.13).

### 2.4 The top level cancels, and the comparison bounds every other level

Let the top level `λ₀` be positive, and write `r_t = Σ_{i ≥ 1} (λ_i / λ₀)^t`. Then
`Z(t) = λ₀^t (1 + r_t)`, and

    2 · log Z(t) − log Z(2t) = 2 · log(1 + r_t) − log(1 + r_{2t})
                                                        (`swapDefect_vacuum_cancel`).

The top level, by far the largest number in the box, has left the comparison. Call what remains
`D`. For non-negative ratios, `r_{2t} ≤ r_t²` (`sum_sq_le_sq_sum`), and for ratios in `[0, 1]`,
`r_{2t} ≤ r_t` (`sum_sq_le_sum_of_le_one`). From these two inequalities alone,

    0 ≤ D,        1 + r_t ≤ e^D ≤ (1 + r_t)²,        r_t ≤ e^D − 1        (`theorem_A`).

So every level beneath the top one is bounded by the comparison: if `q^t ≤ r_t` for a ratio
`q > 0`, then

    −log q ≥ −log( e^D − 1 ) / t        (`theorem_A_gap`).

A small comparison is a gap. One number, read from two totals, bounds every level of the slice
beneath its top level at once, and nothing has to be known about any level by itself.

*More than one level at the top.* The display above takes one level at the top. For a
symmetric matrix the totals themselves say how many there are.

**Proven** (`history_C1_log_convex`, `history_C2_even_defect_nonneg`). Let `M` be a real
symmetric matrix on a finite set, and `Z(n) = Tr(Mⁿ)`. Then `Z(a + b)² ≤ Z(2a) · Z(2b)` for all
`a`, `b`; and for every `s`, `( (M^{2s})_{xy} )² ≤ (M^{2s})_{xx} · (M^{2s})_{yy}` at all `x`,
`y`, and `Z(4s) ≤ Z(2s)²`.

**Proven** (`history_C3_to_C7_multi_equilibrium_general`). Let `M` be a real symmetric matrix
that is not the zero matrix, on a finite set that is not empty; no condition is placed on the
signs of its entries. Then there are real numbers `L` and `d ≥ 1` such that, with

    p(n) = Z(n) · e^{−nL},        D(n) = 2 · log Z(n) − log Z(2n),

at every even `t ≥ 2`: `p(t)` falls as `t` grows through the even numbers, `p(t) ≥ d`, and
`p(t)` tends to `d`;

    p(2t) − d ≤ ( p(t) − d )²,
    D(t) = log d + 2 · log( 1 + (p(t) − d)/d ) − log( 1 + (p(2t) − d)/d );

and for every `k`,

    log p(t) = Σ_{j<k} D( 2^j · t ) / 2^{j+1} + log p( 2^k · t ) / 2^k .

The matrices with every entry positive are among these
(`history_C3_to_C7_multi_equilibrium`).

The steps. `M = U · diag(λ) · Uᵀ` with `U` orthogonal, so `Z(n) = Σ_i λ_iⁿ`. Let `ρ` be the
largest `|λ_i|`; it is positive, because `M` is not zero: were every `λ_i` zero,
`U · diag(λ) · Uᵀ` would be the zero matrix. Put `L = log ρ`, and let `d` be the number of `i`
with `|λ_i| = ρ`. At an even time `t = 2(m + 1)`,
`p(t) = Σ_i ( (λ_i / ρ)² )^{m+1}` is `d` plus a sum of powers of numbers of `[0, 1)`. That sum
falls to zero, and at the time `2t` it is a sum of the squares of its terms at the time `t`,
which is at most the square of their sum. The last display is a telescoping sum, and it holds
for every function of `n` in the place of `log p`.

`D` is the comparison of 2.2 read on the totals `Z`. By the second display it is `log d` plus
two logarithms, one at `p(t)/d` and one at `p(2t)/d`, of numbers that tend to `1`: along the
doublings of the time knob the comparison of such a matrix carries the count `d` of its levels
at the top. The identity matrix on two points has both of its levels at the top, and for it
`2 · log Z(t) − log Z(2t) = log 2` at every `t` (`two_equilibria_witness_log_two`).

### 2.5 Doubling one knob squares the comparison

For the wave itself, with Wilson's function, write

    D(L) = 2 · log Z(β; L, M) − log Z(β; 2L, M)        (`exactAxis0Defect`)

for a slice `M` and `L ≥ 1` stops on the time knob. For every compact group, every continuous
unitary representation, every `β ≥ 0`, every `L ≥ 1` and every slice `M`,

    0 ≤ D(L),    and    D(L) ≤ log 2   implies   D(2L) ≤ B♯( D(L) )
                                                        (`exactAxis0Defect_bounds`),

with `B♯(x) = 2 · log( 1 + ψ(e^x − 1)² )` and `ψ(y) = y / (1 + √(1 − y²))` (`B_sharp`, `psi`).
The law holds for every truncation by 2.3 and 2.4 (`polyAxis0Defect_bounds`), and it passes to
the wave as `K` grows.

### 2.6 The total does not know which knob is time

By 1.14 the logarithm of the total is unchanged when the numbers of stops are permuted among the
knobs (`wilsonPartition4D_perm_axes`, `symBox_log_wilsonPartition4D`). So the law of 2.5 holds
for whichever knob is doubled. Doubling the four knobs in turn, by the seven-line recursion of
four dimensions (`seven_step_4d_bound`, `F_4d_sharp`), gives the law of the whole box: for every
compact group, every continuous unitary representation, every `β` and every `N`,

    0 ≤ A(β; N),    and    A(β; N) ≤ 1/80   implies   A(β; 2N) ≤ 68 · A(β; N)²
                                                        (`interfaceICrit_swapDefect4D_char`).

Since `68 · (1/80)² = 17/1600 < 1/80` (`first_doubling_margin`), a cold box that is doubled in
every knob, at the same setting of the dial, is colder.

### 2.7 One cold box gives a gap at every larger size

Iterate 2.6 from a box of side `N` that is cold at `β`, with `A₀ = A(β; N)`. After `k`
doublings, at the same setting of the dial, the comparison of the box of side `2^k N` is at most

    (68 · A₀)^(2^k) / 68        (`theorem_E_sharp_4d`),

and it is still under the bar. By 2.4, for `A₀ > 0`, a level ratio `q > 0` of the slice of that
box, with `q^(2^k N) ≤ r_t`, obeys

    −log q ≥ log( 1 / (68 · A₀) ) / N ≥ (13/80) / N        (`theorem_E_sharp_4d_gap`),

because `log(80/68) ≥ 13/80` (`rate_const_real`). The levels beneath the top one lie at least
`(13/80)/N` below it, counted per click, however large the box has grown. The bound is set by
the side of the one cold box.

### 2.8 The box sets its own dial

Let `(G, L)` be a compact connected simple Lie group with its datum, and `N ≥ 1`. At a fixed box
a high enough setting of the dial is hot: there is `b` with `A(β; N) > 1/80` for every `β > b`
(`exists_hot_threshold_of`). The settings at which the box is cold form a closed set
(`isClosed_coldAtOf`) that contains `0` and is bounded. Its largest member is the **last cold
setting** of the box, `lastColdOf G L N`. The box is cold there (`lastColdOf_mem`), it stands
exactly at the bar,

    A( lastColdOf G L N ; N ) = 1/80        (`lastColdOf_bar`),

and it is hot at every higher setting (`hot_above_lastColdOf`). Doubling the box strictly raises
its last cold setting:

    lastColdOf G L N < lastColdOf G L (2N)        (`lastColdOf_lt_double`).

The dial is not turned by hand. Every box has its own last cold setting, fixed by the wave, and
a larger box has a higher one.

*A control: a finite group.* Put in the place of `G` a finite group `H` with at least two
elements, with the discrete topology, read by a function `s` that is strictly highest at the
unit: `s(u) < s(1)` for every `u ≠ 1`. Such a function has a gap below its top value: there is
`δ > 0` with `s(u) ≤ s(1) − δ` for every `u ≠ 1` (`finiteGroup_has_strict_plaq_gap`).
Wilson's function on a compact connected simple Lie group has none: for every `δ > 0` some
turn `g ≠ 1` has `s(g) > s(1) − δ` (`simpleLie_no_plaq_gap`).

**Proven** (`tendsto_swapDefect4D_discrete_flat_limit`, `flat_limit_ratio_eq_orbits`). For such
`H` and `s` and every side `N ≥ 1`, the comparison of the box tends to a limit as the dial is
turned up:

    A(β; N) → log( #C / #H )  as β → ∞,     log 8 ≤ log( #C / #H ),     1/80 < 2 < log 8.

Here `C` is the set of quadruples of elements of `H` that commute two by two (`CommQuad4D`),
and `#C / #H` is the number of classes, under re-basing by one element of `H`, of triples of
elements that commute two by two (`FlatOrbits3D`). The limit does not name the side. For the
group of two elements, read by the function that is `1` at the unit and `0` elsewhere
(`deltaPlaq`), it is `log 8`; for the quaternion group of eight elements it is `log 92`
(`q8_and_z2_flat_deconfinement_above_cold_bar`). So a box of a finite group is hot from some
setting on, as a box of a simple Lie group is, and its comparison then stands near one level,
the same at every side. For the simple Lie group the last cold setting moreover rises when the
box is doubled (the display above).

### 2.9 The gap, for every group, in every volume

*Cold boxes exist.* For every compact connected simple Lie group `(G, L)` with carrier of
dimension `d`, every `0 ≤ β ≤ 1/(24d)` and every side `M ≥ 13728`,

    A(β; M) + 31/2800 ≤ 1/80        (`simple_entry_box_of_oneLink`).

For a pair of compact connected simple Lie groups carrying the sum of their two actions on the
same box, every `β ≥ 0` at or below `1/(24d)` for both carriers has
`A(β; M) + 27/2800 ≤ 1/80` at every `M ≥ 13728` (`pair_entry_box_of_oneLink`), and any cold
box of side `N` at a setting gives every side `M ≥ 32 N` under the bar by `31/2800`
(`entry_box_of_cold_box`).

*Sharper strong-coupling windows for `SU(2)`: perfect decimation and the `S³` Wasserstein-1
row.* Integrating out the independent cover-link sublattice of every even box reduces the
Wilson measure on `SU(2)` to an exact decimated weight on the kept links
(`swapDefect4D_eq_decimated`, `swapDefect4D_le_decimated`).

**Proven** (`su2_cold_window_le_241`, `su2_entry_box_of_decimation`,
`keptLink_w1_polynomial_row_lt_one_at_0305`, `comparison_level_kantorovich`,
`cov_le_kantorovich`). For `SU(2)` in its defining representation:
(i) Every setting `0 ≤ β ≤ 241/2000` carries a cold box (`su2_cold_window_le_241`), and for
every margin `Δ < 1/80` there is a side `M` at which `A(β; M) + Δ ≤ 1/80` across the entire
window `0 ≤ β ≤ 241/2000` (`su2_entry_box_of_decimation`).
(ii) On the three-sphere `S³ ≅ SU(2)`, the exact meridian Wasserstein-1 transport expansion
satisfies `meridWallisRatio (k + 1) < meridWallisRatio k ≤ 1` with partial-sum Bessel
dominance `meridSeries_le_eight_ninths_besselSeries` and the sphere constant hierarchy
`8/(9π) < 29/100 < 3/8 < 4/(3π) < 2/π < 1` (`sphere_w1_constant_hierarchy`). On every even
4D box with sides at least `3`, each kept link meets `6` cover stars and each cover star meets
`18` kept links (`keptLink_coverStars_card_eq_six`, `coverLink_keptStar_card_eq_eighteen`),
and at `2 t = 305/1000` the kept-link `W₁` polynomial row obeys
`(8/(9π)) · 150 t² < 99/100 < 1`, whereas the `U(1)` ceiling exceeds `2`, the `ℤ₂` ceiling
exceeds `3`, and the five-dimensional `SU(2)` Creutz foil exceeds `8`
(`keptLink_w1_polynomial_row_lt_one_at_0305`, `su2_partition_pos_and_5d_creutz_foil`).
(iii) On any compact spin space with a bounded pseudometric, Kantorovich–Rubinstein Dobrushin
comparison yields exponential covariance decay (`comparison_level_kantorovich`,
`cov_le_kantorovich`); on `S³` the concave radial Bessel log-Hessian lies in `[0, t² ‖v‖²]`,
the direct-plaquette mixed block has norm at most `5 t²`, every chordal `1`-Lipschitz
observable has variance at most `1` under every probability measure, the `SU(2)` chordal
metric has diameter `2`, and the `SU(2)` heat-bath Turán variance is at most `1/4`
(`radial_concave_hessian_bounds`, `directPlaqMixedVec_normSq_le`,
`unitSphere_chordLip_variance_le_one`, `su2ChordDist_isBoundedPseudometric`, `variance_le`).

**Proven** (`su2ChordDist_biinvariant_and_inv`, `charPlaq_su2_lip_su2ChordDist`,
`decimated_plaq_condExp_lip_su2ChordDist`, `decimated_cov_le_kantorovich`,
`swapDefect4D_le_of_su2_krInterdep`, `su2ColdWindowUpTo_of_krInterdep`,
`su2_discrete_krInterdep_at_241`, `su2_anchor_of_krInterdep_window`,
`crossover_engine_four_way_control_separation`). The chordal distance `su2ChordDist` on
`SU(2) ≅ S³` turns the decimated kept-link lattice into a metric cold-window gateway:
(i) `su2ChordDist` is left-, right-, and inversion-invariant, and the fundamental character is
`2`-Lipschitz (`|χ u − χ v| ≤ 2 · su2ChordDist u v`). On every even 4D box with sides at least
`3` and every `t ≥ 0`, the decimated single-plaquette conditional mean obeys `LipBound su2ChordDist`
supported strictly on kept links sharing a square with the cover link, with Lipschitz constant
`8 + 64 t exp(32 t)` independent of the side (`decimated_plaq_condExp_lip_su2ChordDist`).
(ii) From any uniform `α < 1` metric interdependence family `C` obeying
`KrInterdep (probHaar SU2Group) su2ChordDist (decimatedWeight χ t) C` and `RangeOne` on the
level slice over `[0, β_max]`, follow exponential decimated covariance decay
(`decimated_cov_le_kantorovich`), and for `0 ≤ α < 1` and `β ≥ 0` the swap-defect bound

    A(β; 4j + 8)  ≤  β · 196608 · (8 + 64 β exp(32 β)) · (4j + 8)¹² · (αʲ / (1 − α))

(`swapDefect4D_le_of_su2_krInterdep`), the full cold window `SU2ColdWindowUpTo β_max`
(`su2ColdWindowUpTo_of_krInterdep`), and a side `N > 0` anchoring `dyadicLastColdSchedule` at or
above every `β_uv ≤ β_max` (`su2_anchor_of_krInterdep_window`).
(iii) On the discrete `0–1` metric `discreteDist`, total-variation `su2_decimated_interdep` on
`[0, 241/2000]` is an exact `KrInterdep` instance with row sum at most `9973/10000 < 1`, on
every even 4D box with sides at least `3` (`su2_discrete_krInterdep_at_241`). At
`t = 61/400`, for the polynomial `150 t²` of the kept-link row:
`(1/4) · 150 t² < 9/10`, with the chordal response `1/4` of the block below, and
`(8/(9π)) · 150 t² < 99/100`, with the geodesic constant; `(2/π) · 150 t² > 2` (`U(1)`),
`150 t² > 3` (`ℤ₂`), and `18 · (164/100) · (8/(9π)) > 8` (five-dimensional `SU(2)`, Creutz).
With them stand: massless Gaussian Dirichlet gaps strictly below
`heatBath4D_inverseSquare_threshold n` for all `n ≥ 1`, the `SO(3)` even-spin vanishing twist,
and the `SU(N ≥ 5)` positive secondary centre-trace wells
(`crossover_engine_four_way_control_separation`). These are inequalities of numbers and of
sums.

**Proven** (`su2Refl`, `su2AxisCoord`, `su2Refl_su2Refl`, `su2AxisCoord_su2Refl`,
`su2ChordDist_su2Refl`, `measurePreserving_su2Refl`, `su2AxisCoord_lip_su2ChordDist`,
`continuous_su2AxisCoord`, `abs_su2AxisCoord_le_one`, `abs_integral_mul_le_of_su2Refl_odd`,
`abs_integral_mul_le_of_su2Refl`, `krBounded_of_su2Refl`, `krBounded_comp_su2Refl`,
`le_of_krBounded_comp_su2Refl`, `abs_integral_axisCoord_mul_le_of_su2Refl_symm`,
`integral_su2AxisCoord_sq`, `krBounded_haar_axisCoord_tilt`, `haar_axisCoord_tilt_response_ge`,
`su2_heatBath_transverse_chordal_response`, `su2_heatBath_transverse_second_moment_le`,
`integral_su2ChordDist_one_mul_su2AxisCoord`, `chordal_response_constant_bracket`,
`not_krBounded_haar_axisCoord_tilt_chordDist_pairing`, `quarter_mul_rowPolynomial_lt_one_iff`,
`sqrt_two_div_seventyFive_bracket`, `quarter_mul_rowPolynomial_values`,
`su2_quarter_mul_rowPolynomial_reach_lt_oneLoopSlope`, `krInterdep_axisCoord_mean_shift_le`).
*The response of the Haar measure of `SU(2)` to a tilt along one coordinate, in the
Kantorovich norm of the chordal distance, is a quarter of the tilt.* For `u` in `SU(2)` put

    x_u(g)  =  χ(u⁻¹ g) / 2 ,        R_u(g)  =  −( u g⁻¹ u )

(`su2AxisCoord`, `su2Refl`). The coordinate `x_u` is continuous, lies in `[−1, 1]` and is
`1`-Lipschitz for the chordal distance (`continuous_su2AxisCoord`, `abs_su2AxisCoord_le_one`,
`su2AxisCoord_lip_su2ChordDist`). The map `R_u` is an involution that preserves the Haar
measure and changes the sign of `x_u`, and it moves `g` by the chordal distance `2 |x_u(g)|`
(`su2Refl_su2Refl`, `measurePreserving_su2Refl`, `su2AxisCoord_su2Refl`,
`su2ChordDist_su2Refl`). Below, `ψ` is a measurable function on `SU(2)` with
`|ψ(x) − ψ(y)| ≤ su2ChordDist x y` for all `x`, `y`, and every integral is against the Haar
measure.
(i) *The reflection bound.* For an integrable `f` with `f(R_u g) = −f(g)` at every `g`,

    | ∫ f ψ |  ≤  ∫ |x_u| · |f|

(`abs_integral_mul_le_of_su2Refl_odd`); for an integrable `q` of integral zero,

    | ∫ q ψ |  ≤  ∫ |x_u| · | ( q − q∘R_u ) / 2 |  +  ∫ | ( q + q∘R_u ) / 2 |

(`abs_integral_mul_le_of_su2Refl`). So for two integrable densities `p`, `p′` of one integral
the right side, with `q = p − p′`, bounds the pairing of `p − p′` with every such `ψ`
(`krBounded_of_su2Refl`; the bound of all such pairings is `KrBounded`). For an integrable `p`
and its image `p∘R_u` the bound is `∫ |x_u| · |p − p∘R_u|` (`krBounded_comp_su2Refl`); and
where `x_u · (p − p∘R_u) ≥ 0` at every `g`, every bound of that pair is at least this number
(`le_of_krBounded_comp_su2Refl`).
(ii) *The quarter.* For an integrable weight `w ≥ 0` with `w(R_u g) = w(g)` at every `g`,

    | ∫ x_u · w · ψ |  ≤  ∫ x_u² · w

(`abs_integral_axisCoord_mul_le_of_su2Refl_symm`), and `∫ x_u² = 1/4`
(`integral_su2AxisCoord_sq`). So for every `u` and every real `s`, the densities
`1 + s · x_u` and `1` have

    | ∫ ( (1 + s · x_u) − 1 ) · ψ |  ≤  |s| / 4        for every such ψ

(`krBounded_haar_axisCoord_tilt`), and every number that bounds these pairings for all such
`ψ` is at least `|s|/4` (`haar_axisCoord_tilt_response_ge`): the least bound is `|s|/4`. For a
`2 × 2` matrix `B` of the shape of a real combination of members of `SU(2)` (`QShape B`), with
`pr B g` the real part of the trace of `B g`, and a `u` with `pr B u = 0`:

    | ∫ x_u · e^{pr B} · ψ |  ≤  ∫ x_u² · e^{pr B}  ≤  (1/4) · ∫ e^{pr B}

(`su2_heatBath_transverse_chordal_response`, `su2_heatBath_transverse_second_moment_le`); the
weight `e^{pr B}` is that of a one-link law.
(iii) *The number `64/(105π)`.* The chordal distance to the unit, paired with `x_1`, gives

    ∫ su2ChordDist(1, g) · x_1(g) dg  =  − 64 / (105 π)

(`integral_su2ChordDist_one_mul_su2AxisCoord`), and `64/(105π) < 1/4 < 8/(9π)`
(`chordal_response_constant_bracket`). It is the pairing with one test function: for `s ≠ 0`
the number `|s| · 64/(105π)` does not bound the pairings of `(1 + s · x_u) − 1` with all such
`ψ` (`not_krBounded_haar_axisCoord_tilt_chordDist_pairing`).
(iv) *The polynomial of the kept-link row with the quarter.* For `t ≥ 0`,
`(1/4) · 150 t² < 1` exactly when `t < √(2/75)` (`quarter_mul_rowPolynomial_lt_one_iff`), and
`1632/10000 < √(2/75) < 1633/10000` (`sqrt_two_div_seventyFive_bracket`). The product
`(1/4) · 150 t²` is below `11/20` at `t = 241/2000` and below `9/10` at `t = 61/400`; it is
above `1` at `t = 73/400`, at `t = 37/200` and at `t = 11/(6π²)`
(`quarter_mul_rowPolynomial_values`). For a faithful carrier of `SU(2)` whose constant `c_R`
is the Killing ratio of the group, every `t ≥ 0` with `(1/4) · 150 t² < 1` has `t + 11/500`
below the one-loop slope of the carrier
(`su2_quarter_mul_rowPolynomial_reach_lt_oneLoopSlope`). These four are statements on numbers:
they name no interdependence family of the decimated weight.
(v) *One coordinate under a chordal interdependence family.* For a finite set of sites, a
weight `W` on the configurations and a family `C` with
`KrInterdep (probHaar SU2Group) su2ChordDist W C`, and two different sites `s`, `t`: when the
site `t` goes from `ω(t)` to `h`, the mean of `x_u` under the conditional law of the site `s`
moves by at most `C(s, t) · su2ChordDist(ω(t), h)` (`krInterdep_axisCoord_mean_shift_le`).

*The gap.* Fix a base side `M ≥ 1` and a positive number `a_UV`, the length of one click of the
base box. Take the ladder of boxes of the
sides `13^m M`, `m = 0, 1, 2, …` (`rungN`), each at its own last cold setting
(`lastColdScheduleOf`). The data of 2.1 are those of the fields of a time slice
(`sliceScheme`): the readings of the pickups of a slice at each rung, taken in the limit of the
number of stops on the time knob (`sliceScheme_evLat`). The group of the box is the group
`ρ(G)` of the turns of the ball, whose invariant volume and whose comparison are those of `G`
(`probHaar_map_carrierOnto`, `swapDefect4D_eq_carrierRange`). For every compact connected simple
Lie group, every `M ≥ 1` and every `a_UV > 0`, these data have the mass gap

    Δ = (13/80) / (M · a_UV)        (`general_slice_gap_along_lastCold`).

The theorem has no hypothesis. Along the ladder every box stands exactly at the bar
(`bar_along_lastColdScheduleOf`).

*Uniform exponential clustering on every larger cubic torus.* A single cold box of side `N₀`
at a setting `β > 0` fixes one rate `log 2 / (64 N₀)` across every cubic torus of side `2 N`
with `N ≥ 32 N₀`, whether or not `N` is a doubling of `N₀`.

**Proven** (`ymExpect4D_axis_slabSum_cluster_of_one_cold_box`,
`winPoly_variance_cluster_of_one_cold_box`, `energy_variance_cluster_cube`). For every
compact group with a gauge carrier, every `β > 0`, and one cold box of side `N₀`:
(i) On the cubic torus of side `2 N` with `32 · 2^k N₀ ≤ N < 64 · 2^k N₀`, along any of the
four knobs, the covariance of two slab sums at distance `d`, with at least `N − 1` free slices
on the other side of the circle, is at most
`W₁ W₂ ( (1/2)^((d + 1)/(64 N₀)) + (3/10) (1/2)^(2^k) )`.
(ii) For every polynomial `F` of a time window with constant `K`, and in particular for every
product of `n` centred sums of plaquette energies supported in a time window
(`energy_variance_cluster_cube`), the reflected pair at time shift `j` minus the square of the
mean is bounded by `(1/2)^(j/(64 N₀))` times the reflected variance at shift `0`, plus
`(3/5) K² (1/2)^(N/(64 N₀))` from the passage round the torus.

*A reading that survives one positive time.* The gap bounds every level beneath the top one
from below. A reading that keeps a correlation across one positive time bounds it from above,
and it is a state of the data other than the vacuum.

**Proven** (`general_lastCold_gap_le_of_eventually_surviving_correlation`). In the data of the
ladder of a compact connected simple Lie group, with `M ≥ 1` and `a_UV > 0`, let `x` be a
reading of the pickups of positive time whose mean in the data is zero, and let `t > 0`. Write
`x_t` for `x` moved by `t` along the time knob. Suppose that at every rung from some rung on
the reading `⟨(θx) · x⟩` of the rung is at most `B`, and the reading `⟨(θx) · x_t⟩` of the rung
is at least `ε > 0`. Then the data hold a vector orthogonal to the vacuum that is not zero,
the class of `x`, and

    (13/80) / (M · a_UV) ≤ log(B/ε) / t.

The data are the limit of the readings of the rungs along one fixed ultrafilter of rungs
(`tendsto_evLat`), and it is enough that the two bounds hold along it
(`general_lastCold_gap_le_of_surviving_correlation`). The statement holds on any data of the
kind of 2.1 (`finite_gap_of_correlation_limits`, `timeAxis_gap_le_of_correlation_limits`,
`slice_gap_le_of_surviving_correlation`): if `ψ` is orthogonal to the vacuum, `‖ψ‖² ≤ B` and
`⟨ψ, P_t ψ⟩ ≥ ε > 0` at one `t > 0`, each read as a limit, then `ψ ≠ 0`, and every mass gap
`Δ` of the data has `Δ ≤ log(B/ε)/t`. Clause (ii) of 2.1 puts `⟨ψ, P_t ψ⟩` under
`e^{−Δt} ‖ψ‖²`, and a reading that stays at `ε` puts `e^{Δt}` under `B/ε`.

*Centre-free affine bion non-degeneracy across every compact simple type.* Because the cold-box
entrance of 2.9 works directly on the faithful carrier without invoking a non-trivial centre
`Z(G)`, it closes uniformly on centreless groups (`G₂`, `F₄`, `E₈`) where finite centre-symmetry
diagnostics vanish. On the companion semiclassical and gauge–Langlands front—where establishing a
universal, centre-free spectral non-degeneracy for affine magnetic bions across all compact simple
Lie types is a desired structural goal—the extended-Dynkin root geometry supplies an exact
algebraic counterpart: for every rank `n`, comark vector `a`, dual Gram matrix `G_dual`, and
rooted spanning tree `(parent, σ)` of the affine diagram, the edge-difference matrix factors
unconditionally (`edgeMatrix_eq_diff_mul_incidence`, `diffMatrix_det`, `treeIncidence_det_of_perm`,
`universal_edgeMatrix_det`), its bion Gram determinant satisfies the universal identity
`det(Eᵀ G_dual E) = (h∨)² det G_dual` (`universal_bion_gram_det`, recovering `324` on `F₄`, `900`
on `E₈`, and `144` on branched `D₄` via `f4_recovered_from_universal`, `e8_recovered_from_universal`,
and `d4_branched_bion_det`, while collapsing to `0` when acyclicity fails,
`cycle_edgeMatrix_det_zero`), and the associated weighted affine edge form is strictly
positive-definite with an explicit coercivity floor (`weightedEdgeForm`, `weightedEdgeForm_nonneg`,
`weightedEdgeForm_pos`, `weightedEdgeForm_ge`).

### 2.10 Unconditional large-field Peierls decoupling and the spanning cut-set event

Reflection positivity (1.15) does not only order the levels of a slice: applied successively
along all four knobs, the Fröhlich–Israel–Lieb–Simon chessboard estimate decouples large
square deficits across arbitrary sets of squares on every box of four even sides, with no
cold-box hypothesis and no restriction on the group beyond its faithful carrier.

**Proven** (`simple_lie_exp_plaquette_deficit_le_evenBox`,
`simple_lie_plaquette_largeField_evenBox`,
`faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox`). Let `F` be a faithful gauge
carrier of dimension `d` on a compact group `G`, and let `N` have four even sides
`N_μ = 2 n_μ ≥ 2`. Partition the squares into `24` transverse chessboard classes
(`PlaqClass24`). For every `β ≥ 1` and every finite set `J` of squares lying in one class,

    ⟨ exp( β · Σ_{p ∈ J} ( d − s(U_p) ) ) ⟩  ≤  ( C_rate · β^(8 · dim 𝔤) )^(#J),

with a constant `C_rate` that depends on the carrier alone and not on the box `N`.

Call a position `x` **rough** at threshold `ε₀ > 0` when some square touching `x` has
deficit at least `ε₀` (`isRoughSite4D`), and **small-field** otherwise
(`isSmallFieldSite4D`). Inside a cubic collar of radius `R ≥ 1` around a position `z`, the
**spanning cut-set good event** `spanningCutSetGoodEvent4D` consists of all configurations
with no `ℓ^∞`-connected path of rough positions crossing from the inner shell to the outer
shell (`IsSpanningRoughPath4D`).

**Proven** (`spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell`,
`spanningCutSet_badEvent_expect_le_evenBox`,
`spanningCutSet_hlf_discharge_of_tendsto_atTop`,
`all20_spanningCutSet_hlfFree_hoffB_and_twoLoop_synthesis`).
(i) For every `ε₀ > 0` and `R ≥ 1`, `spanningCutSetGoodEvent4D` is open, Borel-measurable
and invariant under every re-basing; and every configuration in it carries a separating shell
of purely small-field positions isolating the interior from the exterior boundary.
(ii) On every box of four even sides, whenever
`C_rate · β^(8 · dim 𝔤) · exp(−β ε₀) ≤ (200 · exp κ)⁻¹ ^ 24`, the reading of the complement
obeys the volume-free Peierls bound

    ⟨ 1_{bad} ⟩  ≤  C_lf · exp( −κ · R ),

with universal constant `C_lf = 48 · 81 · (4 / log(100/81))⁴`. Consequently, along every
divergent sequence of settings `β_m → ∞` across all twenty compact connected simple Lie
families, the large-field tail hypothesis `hlf` holds unconditionally with zero cold-box
premise.
(iii) On iterated stapled-block towers, the same Peierls mechanism bounds joint bad-cell
weights across all square and wire classes (`iterTowerExpect4D_badCellSet_joint_weight_allClasses_le`),
rules out spanning connected bad pockets (`separatingCleanBufferShell_collar_and_cutset_of_no_spanningPocket`,
`iterTowerExpect4D_hasSpanningBadPocket_le`), and yields the endpoint-hole removal bound
(`endpointHole_badCellSet_stepSetCondExpect_le`, `goodRemainder_step_of_pocketPeierls`).
(iv) Sharp controls verify that at `ε₀ = 0` the bad event has reading `1` at every `β`, and
that constant small magnetic fields on `SU(2)` lie inside `spanningCutSetGoodEvent4D` with
zero rough sites yet keep an `R`-independent cell-field shift, refuting uniform sup-norm
bounds on the good event (`spanningCutSet_zeroThreshold_and_constField_foils_4d`).

*Dressed patch-gap Poincaré inequalities: graded Dobrushin windows, Knabe criteria, and
commutator ground floors.*

**Proven** (`dressedCutMid_heatBath_poincare_of_singleScale_gradedDobrushin`,
`window_poincare_of_gradedDobrushin`, `unboundedCold_of_step_and_gradedDobrushinWindow`,
`unboundedCold_of_profileStep_and_gradedDobrushinWindow`, `unboundedCold_of_windowRecords`).
*The graded Dobrushin window.* For any continuous range-`r₀` patch potential bounded by `B`
satisfying

    gradedKPDobrushinAlpha b β c_rect (B / ρ^r₀) ρ  ≤  1 − γ₀ ,

the dressed cut-mid measure obeys the heat-bath Poincaré inequality with gap `γ₀`
(`dressedCutMid_heatBath_poincare_of_singleScale_gradedDobrushin`,
`window_poincare_of_gradedDobrushin`), discharging the exit window and giving unbounded cold
boxes from a single-scale or profile step (`unboundedCold_of_step_and_gradedDobrushinWindow`,
`unboundedCold_of_profileStep_and_gradedDobrushinWindow`, `unboundedCold_of_windowRecords`).

**Proven** (`knabe_exactOverlap_poincare`, `knabe_heatBath_poincare_of_operatorSq`,
`sineTapered_torus_operatorSq_of_patch_gap`, `tapered_dressedCutMid_poincare_of_patch_gap`,
`knabe_dressedCutMid_poincare_of_patch_gap`, `lyapunov_drift_dirichlet_lower`,
`barta_dirichlet_ceiling_of_lyapunov_drift`, `block_tapered_typical_outside_operatorSq_tb`,
`window_dressedCutMid_poincare_of_fenced_roughSet_tb`,
`faithfulFormB_of_generalRangeExit_and_knabe_gap`).
*Knabe criteria and tapered patch gaps.* Both exact-overlap Knabe criteria and `O(m⁻²)` sine-
and parabola-tapered patch-gap operators lift frozen-boundary cube-patch spectral gaps to global
dressed cut-mid heat-bath Poincaré inequalities (`knabe_exactOverlap_poincare`,
`knabe_heatBath_poincare_of_operatorSq`, `sineTapered_torus_operatorSq_of_patch_gap`,
`tapered_dressedCutMid_poincare_of_patch_gap`, `knabe_dressedCutMid_poincare_of_patch_gap`),
while Lyapunov drift and typical-outside block averaging replace worst-case boundary gaps by
fenced rough-set averages (`lyapunov_drift_dirichlet_lower`,
`barta_dirichlet_ceiling_of_lyapunov_drift`, `block_tapered_typical_outside_operatorSq_tb`,
`window_dressedCutMid_poincare_of_fenced_roughSet_tb`).

**Proven** (`simpleLie_izComm_groundState_floor`,
`abelian_izComm_infimum_zero_and_central_zeroGap`).
*The commutator ground floor.* The two-matrix commutator Schrödinger operator has a strictly
positive inner-zone ground floor on every compact connected simple Lie group
(`simpleLie_izComm_groundState_floor`), contrasting with zero infimum on abelian groups and zero
orthogonal gap on central-boson `U(2)` (`abelian_izComm_infimum_zero_and_central_zeroGap`).

*The inverse-square criterion, the Bismut variance bound, and zero-mode ground bounds.*

**Proven** (`inverseSquare_knabe_torus_gap_general`, `heatBath4D_inverseSquare_box_criterion`,
`su2_pinnedBox_twist_le_two_kappa`, `linkHaar4D_bismut_vectorField_ward_ibp`,
`bismut_cauchySchwarz_variance_lower_and_gaussian_attainment`, `harmonicOscillator1D_lower_bound`,
`crossProduct3D_transverse_lower_bound`, `barta_radial_linear_3D_lower_bound`,
`su2ZeroMode_simon_split_and_ground_bound_4D`, `faithfulCarrier_adSq_trace_sqrt_lower_4D`,
`abelian_zeroMode_infimum_zero_and_candor_4D`).
(i) *The inverse-square criterion.* The zero-trigonometry discrete tent taper yields an exact
`1 / m²` inverse-square finite-size gap criterion on any real inner-product space for
commuting-at-distance local orthogonal projections (`inverseSquare_knabe_torus_gap_general`),
instantiated on the 4-torus with efficiency `81/256` and threshold

    thr(n)  =  16384 / ((2n + 1)(2n + 2))

(`heatBath4D_inverseSquare_box_criterion`). On pinned boxes, the `SU(2)` twist defect is bounded
by `2 κ` (`su2_pinnedBox_twist_le_two_kappa`), and finite-volume `linkHaar4D`
Bismut–Elworthy–Li vector-field integration by parts yields a sharp Cauchy–Schwarz variance
lower bound attained on Gaussians (`linkHaar4D_bismut_vectorField_ward_ibp`,
`bismut_cauchySchwarz_variance_lower_and_gaussian_attainment`).
(ii) *The zero-mode ground bounds.* On the zero-mode commutator Hamiltonian, 1D
harmonic-oscillator factorization, 3D transverse cross-product splitting, and radial Barta
vector fields (`harmonicOscillator1D_lower_bound`, `crossProduct3D_transverse_lower_bound`,
`barta_radial_linear_3D_lower_bound`) prove the nine-dimensional `SU(2)` ground bound and the
faithful-carrier adjoint trace bound

    (13/4) ∫ ψ²  ≤  su2ZeroModeEnergy9D ψ ,        (c_R / 2) ‖X‖  ≤  Σ_a √λ_a

(`su2ZeroMode_simon_split_and_ground_bound_4D`, `faithfulCarrier_adSq_trace_sqrt_lower_4D`),
with zero infimum in the abelian control (`abelian_zeroMode_infimum_zero_and_candor_4D`).

*The inverse-square threshold: its scaling, its small sides, the fenced window, and the Dirichlet
share.*

The exact scaling and crossing regimes of the inverse-square threshold
`thr(n) = 16384 / ((2n + 1)(2n + 2))` and the fenced-window patch criterion are pinned down in
the next three statements.

**Proven** (`heatBath4D_inverseSquare_threshold_bracket`,
`heatBath4D_inverseSquare_threshold_lt_of_powerLaw`,
`heatBath4D_inverseSquare_threshold_lt_of_powerLaw_side`,
`exists_side_heatBath4D_inverseSquare_threshold_lt_of_powerLaw`,
`heatBath4D_inverseSquare_threshold_lt_of_logLaw`, `lt_rpow_of_threshold_lt_powerLaw`,
`le_heatBath4D_inverseSquare_threshold_of_invSq`,
`le_heatBath4D_inverseSquare_threshold_of_powerLaw_ge_two`,
`exists_side_threshold_lt_invSq_iff`, `heatBath4D_gap_of_box_gap_powerLaw`,
`exitWindow_inverseSquareKnabe_and_pinnedTwist_bridge`).
*The scaling of the threshold.* For every `n ≥ 1`,

    (4096/3) / n²  ≤  thr(n)  <  4096 / n²

(`heatBath4D_inverseSquare_threshold_bracket`). A box gap `γ ≥ C / n^α` passes `thr(n)` as soon
as `n^(2 − α) ≥ 4096 / C` (and for `α < 2`, from `n ≥ (4096/C)^(1/(2−α))` on, giving
`‖H φ‖² / ⟨φ, H φ⟩ ≥ (81/512) C / n^α` once `n^(2 − α) ≥ 8192 / C`;
`heatBath4D_inverseSquare_threshold_lt_of_powerLaw`,
`heatBath4D_inverseSquare_threshold_lt_of_powerLaw_side`,
`exists_side_heatBath4D_inverseSquare_threshold_lt_of_powerLaw`,
`heatBath4D_gap_of_box_gap_powerLaw`), a logarithmic law `γ ≥ C log n / n²` passes `thr(n)`
from `n ≥ exp(4096/C)` on (`heatBath4D_inverseSquare_threshold_lt_of_logLaw`), any
`γ ≤ (4096/3)/n²` stays at or below `thr(n)` (`le_heatBath4D_inverseSquare_threshold_of_invSq`,
`le_heatBath4D_inverseSquare_threshold_of_powerLaw_ge_two`), and `C / n² > thr(n)` at some side
`n ≥ 1` holds if and only if `C > 4096/3` (`exists_side_threshold_lt_invSq_iff`). Equivalently,
`n = ⌈91 ξ / √c⌉ + 1` clears `thr(n)` with margin `(81/512)(c / ξ²)` whenever `γ_box ≥ c / ξ²`,
packaged alongside the sharp `1 − Z(π)/Z(0) ≤ 2 κ` pinned-box twist bound and bulk-coexistence
free-landing jump tolerance (`exitWindow_inverseSquareKnabe_and_pinnedTwist_bridge`).

**Proven** (`heatBath4D_inverseSquare_threshold_gt_on_small_sides`,
`gap_le_one_of_state_moved_by_one_projection`,
`heatBath4D_box_gap_lt_threshold_of_single_link_state`,
`sixtyFour_le_of_threshold_lt_of_le_one`, `fencedWindow_gap_pos_of_patch_floor`,
`fencedWindow_gap_pos_of_patch_floor_powerLaw`, `fencedWindow_patch_side_ge_of_gap_pos`,
`window_dressedCutMid_poincare_of_fenced_roughSet_patch_floor`).
*Small sides and the fenced window.* On small sides, `thr(n) > 90` for `1 ≤ n ≤ 6` and
`thr(n) > 1` for `1 ≤ n ≤ 63` (`heatBath4D_inverseSquare_threshold_gt_on_small_sides`). Any
box-gap constant `γ` for a finite family of symmetric idempotent projections tested against a
state moved by exactly one projection satisfies `γ ≤ 1`
(`gap_le_one_of_state_moved_by_one_projection`), so `γ < thr(n)` for every `1 ≤ n ≤ 63`
(`heatBath4D_box_gap_lt_threshold_of_single_link_state`), and every crossing with `γ ≤ 1` forces
`n ≥ 64` (`sixtyFour_le_of_threshold_lt_of_le_one`). In the fenced window of
`window_dressedCutMid_poincare_of_fenced_roughSet_tb`, the Poincaré constant is positive whenever

    (8/π²)⁴ · (1 − (16 (r₀ + 1)⁸ + 2 v) / θ) · σ_bar² · (m_patch + 1)²  >  8 π² r₀² (r₀ + 1)⁸

(giving the power-law crossing and Poincaré inequality directly;
`fencedWindow_gap_pos_of_patch_floor`, `fencedWindow_gap_pos_of_patch_floor_powerLaw`,
`window_dressedCutMid_poincare_of_fenced_roughSet_patch_floor`), and for `r₀ ≥ 2` and
`σ_bar² ≤ 1` positivity forces patch side `m_patch ≥ 2000`
(`fencedWindow_patch_side_ge_of_gap_pos`).

**Proven** (`dirichlet_gap_lt_share_of_threshold`, `threshold_lt_quotient_of_gradient_share`,
`quotient_lt_threshold_of_commutator_free_mode`, `faithfulCarrier_adSq_mulVec_self_eq_zero`,
`faithfulCarrier_adSq_det_eq_zero`, `faithfulCarrier_adSq_exists_eigenvalue_eq_zero`,
`su2ZeroMode_potential_collinear_eq_zero`).
*The Dirichlet share and the null directions of the commutator form.* For every `n ≥ 1`, the
one-dimensional Dirichlet gap lies strictly below a fixed share of the threshold,

    λ_n  =  2 − 2 cos(π/(2n + 2))  <  (1/1024) · thr(n)

(`dirichlet_gap_lt_share_of_threshold`): if a gradient share `G ≥ λ_n ‖ψ‖²` satisfies `G ≤ σ E`
with `σ thr(n) < λ_n` then `E / ‖ψ‖² > thr(n)` and `σ < 1/1024`
(`threshold_lt_quotient_of_gradient_share`), whereas any commutator-free mode (`E = G + Q` with
`Q = 0` and `G ≤ π²/(2n + 2)² ‖ψ‖²`) lies strictly below `thr(n)`
(`quotient_lt_threshold_of_commutator_free_mode`). On the commutator form,
`faithfulCarrier_adSq_matrix` sends the coefficient vector of `X` to `0`, so `det A_X = 0` and
`A_X` has an eigenvalue `0` for every `X ≠ 0` (`faithfulCarrier_adSq_mulVec_self_eq_zero`,
`faithfulCarrier_adSq_det_eq_zero`, `faithfulCarrier_adSq_exists_eigenvalue_eq_zero`), and the
`SU(2)` zero-mode commutator potential vanishes on every collinear triple `(x, s x, t x)`
(`su2ZeroMode_potential_collinear_eq_zero`).

*Bessel–Turán log-concavity, the six-staple identity, and zero-interior conditional entropy
lifts.*

**Proven** (`besselZ0_vandermonde_turan_identity`, `besselZ0_turan_pos`,
`keptLink_degree_six_regular_2pow4`, `antisymSixStaple_deficit_eq_twelve_wilson`,
`ymKL4D_nonneg`, `ymKL4D_eq_marginal_of_extInvariant`,
`ymExpect4D_indicator_exp_le_of_extInvariant_kl_bound`,
`ymExpect4D_highEntropy_cutoff_and_jointWeibull_mgf`, `universalCovering_localWindow_schur_lb`).
(i) *Turán log-concavity and the six staples.* Chu–Vandermonde identities prove strict Turán
log-concavity of the `S³` Bessel series `g₁(s) = I₁(2√s)/√s` with exact rational coefficients
`C(2N + 4, N) / ((N + 2)! (N + 3)!) > 0` (`besselZ0_vandermonde_turan_identity`,
`besselZ0_turan_pos`), exact `6`-regularity of the kept-link graph on `2⁴`
(`keptLink_degree_six_regular_2pow4`), and the exact antisymmetric six-staple identity

    36 − ‖S_c‖₄²  =  12 Σ_{k<6} (1 − cos θ_k) − 4 ( Σ_{a<3} (1 − cos θ_a) )²

(`antisymSixStaple_deficit_eq_twelve_wilson`).
(ii) *Relative entropy with no interior penalty.* On bare 4D Wilson `ymExpect4D`, relative
entropy `ymKL4D` is non-negative (`ymKL4D_nonneg`) and reduces to the pure exterior marginal KL
integral for every exterior-invariant density, with zero interior entropy penalty
(`ymKL4D_eq_marginal_of_extInvariant`), yielding exact two-way Donsker–Varadhan equivalence,
joint sum-of-Weibulls MGF bounds, and universal-covering lift of local-window Schur lower bounds
to every torus size (`ymExpect4D_indicator_exp_le_of_extInvariant_kl_bound`,
`ymExpect4D_highEntropy_cutoff_and_jointWeibull_mgf`, `universalCovering_localWindow_schur_lb`).

*Lipschitz Dobrushin covariance decay and the star-integral table of the `SU(2)` cold window.*

**Proven** (`oscBound_of_lipSite`, `lipSite_condExp`, `lipSite_sweep`, `comparison_level_lip`,
`cov_le_lip`, `meridWallisRatio_zero_one_two`, `starBound_pos`, `rate_column`,
`exact_rows_le_wall_rate`, `all_rows_le_top_rate`, `top_rate_at_sixteen`,
`su2ColdWindowUpTo_proved`, `exists_cold_box_of_window`, `anchor_of_window`).
(i) *Lipschitz interdependence.* For any bounded pseudo-metric `distG`
(`0 ≤ distG x y ≤ D_max`), Lipschitz Dobrushin interdependence `LipInterdep` with row sums
`≤ α < 1` propagates site-wise Lipschitz constants through single-site conditional expectations
and sweeps (`oscBound_of_lipSite`, `lipSite_condExp`, `lipSite_sweep`, `comparison_level_lip`)
to exponential Gibbs covariance decay at distance `R` (`cov_le_lip`), paired with the exact
Wallis-to-Bessel meridian ratios

    R_0 = 1 ,        R_1 = 16/25 ,        R_2 = 576/1225

(`meridWallisRatio_zero_one_two`).
(ii) *The star-integral table and the cold window.* The sixteen-row flux-surface gas
star-integral table (canon `T-794`, `k = 9, …, 24`) is verified entry by entry (`starBound_pos`,
`rate_column`) with exact rows `k = 9, …, 14` bounded by `1.113533`
(`exact_rows_le_wall_rate`), all rows `k = 9, …, 24` bounded by the top rate attained at
`k = 16` (`all_rows_le_top_rate`, `top_rate_at_sixteen`), and the `SU(2)` cold window

    SU2ColdWindowUpTo (241 / 2000)

(`su2ColdWindowUpTo_proved`) yielding cold boxes and UV anchors on every sub-window
(`exists_cold_box_of_window`, `anchor_of_window`).

*Piece-discharging degree bound, 4D Loomis–Whitney edge bound, contact-graph cycle exponent
`2229 / 5000 < 1 / 2`, and `SU(2)` one-loop slope clearance.*

**Proven** (`plaq_discharging_netCharge_nonpos`, `lemmaE6_component_degree_bound`,
`loomisWhitney4D_card_cube_le_prod`, `lemmaLW4_lattice4D_edge_bound`,
`contactComponent_ratio_le_6687_div_10000`, `contactCycle_total_exponent_2229_div_5000`,
`su2_coupling_convention_and_oneLoopSlope_clearance`, `all_sun_haar_contact_exponent_weld`).
(i) Zero-computer piece-discharging on four- and six-valent surface components yields the exact
degree bound `4 n₄ + 6 n₆ ≤ 12 v + 4` (`plaq_discharging_netCharge_nonpos`,
`lemmaE6_component_degree_bound`).
(ii) For every finite subset `V ⊂ ℤ⁴`, the four-dimensional Loomis–Whitney inequality gives
`|V|³ ≤ ∏_{μ < 4} |π_μ(V)|`, from which the lattice edge count obeys
`256 |V|³ ≤ (4 |V| − |E(V)|)⁴` and `|E(V)| ≤ 4 |V| − 4 |V|^{3/4}`
(`loomisWhitney4D_card_cube_le_prod`, `lemmaLW4_lattice4D_edge_bound`).
(iii) Combining both bounds through three explicit polynomial duals in `u = v^{1/4}` gives, for
every component with `v ≥ 2` and `α₆ ≤ 3/4`,
`(n₄ + n₆ − v + 1) + α₆ n₆ ≤ (6687/10000)(n₄ + 2 n₆)`. Summing over any finite collection `K` of
components with `∑_{k ∈ K} (n₄(k) + 2 n₆(k)) ≤ (2/3) F + 4/3` bounds the total contact-graph
cycle exponent strictly below `(1/2) F + 1`:

    Σ_{k ∈ K} ( (n₄(k) + n₆(k) − v(k) + 1) + α₆ n₆(k) )  ≤  (2229/5000) F + 2229/2500  <  (2229/5000) F + 1 ,

with positive slope margin `(271/5000) F` (`contactComponent_ratio_le_6687_div_10000`,
`contactCycle_total_exponent_2229_div_5000`).
(iv) Under the exact map `β_III = β_std / 2` (`betaIIIOfStandard`) on `sunFaithfulGaugeCarrier 2`,
`β_std = 3778/10000` and `3786/10000` correspond to `1889/10000` and `1893/10000`, and for every
faithful `SU(2)` carrier with Killing ratio `4`,

    recordThreshold = 73/400  <  faithfulOneLoopSlope F_su2 = 11 / (6 π²)  <  1889/10000  <  1893/10000

(`su2_coupling_convention_and_oneLoopSlope_clearance`), welded to the normalised Haar measure
`linkHaar4D (SUNGroup n) N` for all `n ≥ 2` (`all_sun_haar_contact_exponent_weld`).

### 2.11 What each characteristic did

*Wave-only* (1.8). The comparison `A` is formed from the wave and from nothing else, and the gap
is read from it (2.2, 2.4). No state had to be prepared and no excitation had to be found.

*Deterministic* (1.9). `A` is a number, and "cold" is an inequality between two numbers. The
laws of 2.5 to 2.7 turn that one inequality into inequalities for every larger box, each of them
exact.

*Ergodic* (1.10). The volume is the one invariant volume, so the total has every symmetry of the
box (1.14), and the law of one knob is the law of every knob (2.6). The same property in time is
clause (iii) of the gap.

*Reflection positivity* (1.15). The levels are non-negative (2.3). The two inequalities on which
2.4 rests are inequalities between powers of non-negative numbers.

*Every arrangement present, and everything finite* (1.11, 1.16). The comparison is continuous in
the dial and vanishes at the setting zero, so every box has a last cold setting and attains it
(2.8).

*Every group at once* (1.17). The theorem of 2.9 is one statement with one proof for every
compact connected simple Lie group. For `SU(2)`, the decimation window reaches `241/2000`, the
`S³` meridian `W₁` Kantorovich–Dobrushin contraction reaches `2t = 0.305` on every torus, the
response of the Haar measure to a tilt `1 + s · x_u` along one coordinate has the least bound
`|s|/4` in the chordal Kantorovich norm, any uniform `α < 1` chordal
`KrInterdep` family produces a cold window and `dyadicLastColdSchedule` anchor with side-independent
single-plaquette Lipschitz control, and one cold box gives a single exponential clustering rate on
every larger cubic torus in both the observable and the plaquette-energy variance forms (2.9). On
the large-field and crossover sides, chessboard reflection positivity yields unconditional
exponential Peierls decoupling on the spanning cut-set good event across all twenty simple Lie
families, together with volume-free bad-cell, bad-pocket, and endpoint-hole Peierls bounds, exact
threshold-crossing sides (`n ≥ 64` for single-projection box gaps, `m_patch ≥ 2000` for fenced
windows), zero-computer piece-discharging and 4D Loomis–Whitney contact-graph exponent bounds
(`2229/5000 < 1/2`), and `SU(2)` one-loop slope clearance (2.10).

### 2.12 Where other kinds of argument stop

Three kinds of argument stop short of 2.9, each for a reason that the box makes plain.

*Ordering the wave by powers of the dial.* Such an argument holds at low settings. The entrance
of 2.9 is of this kind, and it reaches `β ≤ 1/(24d)`. Here it supplies the first cold boxes and
is asked for nothing more: from a cold box onward the gap comes from the laws of 2.5 to 2.7,
which hold at every setting of the dial.

*Holding the box fixed and turning the dial up.* By 2.8 a fixed box is hot at a high setting of
the dial. The box that is cold at a higher setting is a larger box: the box grows with the dial,
and 2.8 says how the growth is decided, by the box's own last cold setting, which rises when the
box is doubled.

*Reading samples of arrangements.* A sample yields a reading with a spread. Coldness is an
inequality between two totals, and 2.7 carries that one inequality to every larger box. An
inequality between totals is proved from the totals.

*Dual-lattice sub-structures and non-abelian rank-four spectral bounds.* A parallel obstacle
appears in naive strong-coupling dualities and centre-blind heuristics, which either lose
discriminative invariants on centreless groups or run into alternating signs once higher-rank
recoupling enters. Bypassing both obstructions to secure centre-free algebraic invariants and
higher-rank automorphic spectral bounds—desired structural goals along the gauge–Langlands and
Standard Model unification track—is realized directly by three exact kernel results
(`AffineNodeDeletionAndRankFourBuildingHecke`): deleting a node `k` of Kac mark `a_k` from an
affine Dynkin diagram carves out a sublattice cut precisely by `a_k ∣ x_k` with determinant
`m_k c_k det C` (`inDeletedNodeLattice_iff`, `det_deletedNode`), recovering the cyclic `ℤ₆`
divisibility lattice `6 ∣ 3 x₃ + 2 x₁` inside centreless `F₄` (`f4_two_nodes_lattice`) and the
mark-6 decomposition `A₂ + A₁ + A₅` of determinant `36` inside `E₈` (`e8Deleted_blocks`,
`e8Deleted_det`); on `G₂`, Lusztig's `8 × 8` non-abelian Fourier matrix for `S₃` furnishes an
exact symmetric involution (`fourierS3_symm`, `fourierS3_sq`); and on the four-dimensional rank-4
building of `PGL₅`, the coloured Hecke degrees strictly exceed the tempered ceilings `5 q²` and
`10 q³` for every prime power `q > 1` (`lines5_sub`, `planes5_sub`, `tempered_lt_lines5`,
`tempered_lt_planes5`) even at finite places with `gcd(5, q − 1) = 1` where `Z(SL₅(𝔽_q))` is
trivial (`sl5_center_trivial`).

### 2.13 Where each name stands

| Names | Module of `LEAN/aperanton/Aperanton/` |
|---|---|
| `OSData`, `OSHilbert`, `osVacuum`, `osSemigroup` | `OSWightmanHilbert` |
| `OSHasMassGap` | `W4RetypedWeld` |
| `boxHalf4D`, `boxFull4D`, `swapDefect4D`, `swapDefect4D_of_nonneg`, `swapDefect4D_beta_zero`; `shiftedChar_bounds`, `wPoly`, `polyBoltzmann4D`, `gramSlice`, `gramSlice_isHermitian`, `gramSlice_eigenvalues_nonneg`, `polyPartition4D_eq_trace_pow`, `tendsto_polyPartition4D`, `polyAxis0Defect_bounds`, `exactAxis0Defect`, `exactAxis0Defect_bounds`; `symBox_log_wilsonPartition4D`, `interfaceICrit_swapDefect4D_char` | `LatticeGaugeModel4D` |
| `trace_pow_eq_sum_eigenvalues_pow` | `Transfer` |
| `continuous_swapDefect4D`, `CommQuad4D`, `tendsto_swapDefect4D_discrete_flat_limit` | `HotDeconfinementAndLinkGap` |
| `swapDefect_vacuum_cancel`, `sum_sq_le_sq_sum`, `sum_sq_le_sum_of_le_one`, `theorem_A`, `theorem_A_gap`, `B_sharp`, `psi`, `F_4d_sharp`, `seven_step_4d_bound`, `first_doubling_margin`, `rate_const_real` | `SwapDefectSpine` |
| `theorem_E_sharp_4d`, `theorem_E_sharp_4d_gap` | `SwapDefectChain` |
| `rungN` | `MassGapChain` |
| `exists_hot_threshold_of`, `isClosed_coldAtOf`, `lastColdOf`, `lastColdOf_mem`, `lastColdOf_bar`, `hot_above_lastColdOf`, `lastColdScheduleOf`, `bar_along_lastColdScheduleOf`, `probHaar_map_carrierOnto`, `swapDefect4D_eq_carrierRange`, `general_slice_gap_along_lastCold` | `SimpleLieMatrixReduction4D` |
| `lastColdOf_lt_double` | `FiniteCeilingCriticalPointAndBoundedCouplingUNB4D` |
| `simpleLie_no_plaq_gap`, `finiteGroup_has_strict_plaq_gap`, `deltaPlaq`, `q8_and_z2_flat_deconfinement_above_cold_bar` | `FiniteGroupColdControl4D` |
| `FlatOrbits3D`, `flat_limit_ratio_eq_orbits` | `HotOrbitAndSoftBlock4D` |
| `simple_entry_box_of_oneLink` | `FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D` |
| `su2_entry_box_of_decimation`, `entry_box_of_cold_box`, `pair_entry_box_of_oneLink` | `FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D` |
| `swapDefect4D_eq_decimated`, `swapDefect4D_le_decimated`, `su2_cold_window_le_241` | `PerfectDecimation` |
| `meridWallisRatio_pos_strictAnti_le_one`, `meridSeries_le_eight_ninths_besselSeries`, `sphere_w1_constant_hierarchy`, `keptLink_coverStars_card_eq_six`, `coverLink_keptStar_card_eq_eighteen`, `keptLink_w1_polynomial_row_lt_one_at_0305`, `su2_partition_pos_and_5d_creutz_foil` | `S3MeridianW1AndKeptDobrushinRow4D` |
| `comparison_level_kantorovich`, `cov_le_kantorovich`, `radial_concave_hessian_bounds`, `directPlaqMixedVec_normSq_le`, `unitSphere_chordLip_variance_le_one`, `su2ChordDist_isBoundedPseudometric` | `KantorovichDobrushinAndS3Hessian4D` |
| `variance_le` | `Su2HeatBathTuran` |
| `ymExpect4D_axis_slabSum_cluster_of_one_cold_box`, `winPoly_variance_cluster_of_one_cold_box` | `OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D` |
| `energy_variance_cluster_cube` | `PlaquetteEnergySumsClusterInTheVarianceFormOnEveryLargeTorus4D` |
| `simple_lie_exp_plaquette_deficit_le_evenBox`, `simple_lie_plaquette_largeField_evenBox` | `SimpleLieSharpRateAndE8Group4D` |
| `PlaqClass24`, `faithfulGaugeCarrier_multiPlaq_exp_deficit_le_evenBox`, `isRoughSite4D`, `isSmallFieldSite4D`, `IsSpanningRoughPath4D`, `spanningCutSetGoodEvent4D`, `spanningCutSetGoodEvent4D_open_gaugeInv_and_separatingShell`, `spanningCutSet_badEvent_expect_le_evenBox`, `spanningCutSet_hlf_discharge_of_tendsto_atTop`, `all20_spanningCutSet_hlfFree_hoffB_and_twoLoop_synthesis`, `spanningCutSet_zeroThreshold_and_constField_foils_4d` | `All20FamiliesSpanningCutSetAndHlfFreeHoffB4D` |
| `iterTowerExpect4D_badCellSet_joint_weight_allClasses_le` | `BadCellSetAtomInclusionAndJointPolymerWeight4D` |
| `separatingCleanBufferShell_collar_and_cutset_of_no_spanningPocket`, `iterTowerExpect4D_hasSpanningBadPocket_le` | `ConnectedBadPocketPolymerSumAndSeparatingShellCutSet4D` |
| `endpointHole_badCellSet_stepSetCondExpect_le`, `goodRemainder_step_of_pocketPeierls` | `EndpointHoleRemovalAndPuncturedEquipartitionPeierls4D` |
| `sliceScheme`, `sliceScheme_evLat` | `SliceFieldState4D` |
| `tendsto_evLat` | `SliceFieldDatum4D` |
| `finite_gap_of_correlation_limits`, `timeAxis_gap_le_of_correlation_limits`, `slice_gap_le_of_surviving_correlation` | `WilsonExcitedTrace4D` |
| `general_lastCold_gap_le_of_surviving_correlation`, `general_lastCold_gap_le_of_eventually_surviving_correlation` | `ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D` |
| `history_C1_log_convex`, `history_C2_even_defect_nonneg`, `history_C3_to_C7_multi_equilibrium` | `RemainingPillarsProved4D` |
| `history_C3_to_C7_multi_equilibrium_general`, `two_equilibria_witness_log_two` | `WeitzenbockSplitAndHaarJacobian4D` |
| `dressedCutMid_heatBath_poincare_of_singleScale_gradedDobrushin`, `window_poincare_of_gradedDobrushin`, `unboundedCold_of_step_and_gradedDobrushinWindow`, `unboundedCold_of_profileStep_and_gradedDobrushinWindow`, `unboundedCold_of_windowRecords` | `GradedDobrushinExitAndProfileStepUnboundedCold4D` |
| `sineTapered_torus_operatorSq_of_patch_gap`, `tapered_dressedCutMid_poincare_of_patch_gap`, `lyapunov_drift_dirichlet_lower`, `barta_dirichlet_ceiling_of_lyapunov_drift`, `window_dressedCutMid_poincare_of_fenced_roughSet_tb`, `block_tapered_typical_outside_operatorSq_tb` | `TaperedTypicalOutsideAndCoareaDrift4D` |
| `knabe_heatBath_poincare_of_operatorSq`, `knabe_exactOverlap_poincare`, `simpleLie_izComm_groundState_floor`, `abelian_izComm_infimum_zero_and_central_zeroGap`, `knabe_dressedCutMid_poincare_of_patch_gap`, `faithfulFormB_of_generalRangeExit_and_knabe_gap` | `KnabeHeatBathBlockAndInnerZoneCrossover4D` |
| `inverseSquare_knabe_torus_gap_general`, `heatBath4D_inverseSquare_box_criterion`, `su2_pinnedBox_twist_le_two_kappa`, `linkHaar4D_bismut_vectorField_ward_ibp`, `bismut_cauchySchwarz_variance_lower_and_gaussian_attainment` | `InverseSquareKnabeAndPinnedBoxBismutWard4D` |
| `harmonicOscillator1D_lower_bound`, `crossProduct3D_transverse_lower_bound`, `barta_radial_linear_3D_lower_bound`, `su2ZeroMode_simon_split_and_ground_bound_4D`, `faithfulCarrier_adSq_trace_sqrt_lower_4D`, `abelian_zeroMode_infimum_zero_and_candor_4D` | `ZeroModeCommutatorSimonBartaGap4D` |
| `besselZ0_vandermonde_turan_identity`, `besselZ0_turan_pos`, `keptLink_degree_six_regular_2pow4`, `antisymSixStaple_deficit_eq_twelve_wilson` | `PerfectDecimationBesselConcavityAndBCStarNematic4D` |
| `ymKL4D_nonneg`, `ymKL4D_eq_marginal_of_extInvariant`, `ymExpect4D_indicator_exp_le_of_extInvariant_kl_bound`, `ymExpect4D_highEntropy_cutoff_and_jointWeibull_mgf`, `universalCovering_localWindow_schur_lb` | `BoostTRDVZeroInteriorEntropyAndSchur4D` |
| `oscBound_of_lipSite`, `lipSite_condExp`, `lipSite_sweep`, `comparison_level_lip`, `cov_le_lip`, `meridWallisRatio_zero_one_two` | `MetricLipschitzDobrushinAndS3Meridian4D` |
| `starBound_pos`, `rate_column`, `exact_rows_le_wall_rate`, `all_rows_le_top_rate`, `top_rate_at_sixteen`, `su2ColdWindowUpTo_proved`, `exists_cold_box_of_window`, `anchor_of_window` | `FluxSurfaceGasStarTableAndColdWindowStatement4D` |
| `su2ChordDist_biinvariant_and_inv`, `charPlaq_su2_lip_su2ChordDist`, `decimated_plaq_condExp_lip_su2ChordDist`, `decimated_cov_le_kantorovich`, `swapDefect4D_le_of_su2_krInterdep`, `su2ColdWindowUpTo_of_krInterdep`, `discreteDist`, `su2_discrete_krInterdep_at_241`, `PlaqEdgeState4`, `isAdmissiblePlaqState4`, `plaqDischargingNetCharge`, `plaq_discharging_netCharge_nonpos`, `lemmaE6_component_degree_bound`, `axisProj4D`, `lat4DEdgeCount`, `loomisWhitney4D_card_cube_le_prod`, `lemmaLW4_lattice4D_edge_bound`, `contactComponent_ratio_le_6687_div_10000`, `contactCycle_total_exponent_2229_div_5000`, `betaIIIOfStandard`, `su2_coupling_convention_and_oneLoopSlope_clearance`, `all_sun_haar_contact_exponent_weld`, `su2_anchor_of_krInterdep_window`, `exitWindow_inverseSquareKnabe_and_pinnedTwist_bridge`, `crossover_engine_four_way_control_separation`, `su2Refl`, `su2AxisCoord`, `su2Refl_su2Refl`, `su2AxisCoord_su2Refl`, `su2ChordDist_su2Refl`, `measurePreserving_su2Refl`, `su2AxisCoord_lip_su2ChordDist`, `continuous_su2AxisCoord`, `abs_su2AxisCoord_le_one`, `abs_integral_mul_le_of_su2Refl_odd`, `abs_integral_mul_le_of_su2Refl`, `krBounded_of_su2Refl`, `krBounded_comp_su2Refl`, `le_of_krBounded_comp_su2Refl`, `abs_integral_axisCoord_mul_le_of_su2Refl_symm`, `integral_su2AxisCoord_sq`, `krBounded_haar_axisCoord_tilt`, `haar_axisCoord_tilt_response_ge`, `su2_heatBath_transverse_chordal_response`, `su2_heatBath_transverse_second_moment_le`, `integral_su2ChordDist_one_mul_su2AxisCoord`, `chordal_response_constant_bracket`, `not_krBounded_haar_axisCoord_tilt_chordDist_pairing`, `quarter_mul_rowPolynomial_lt_one_iff`, `sqrt_two_div_seventyFive_bracket`, `quarter_mul_rowPolynomial_values`, `su2_quarter_mul_rowPolynomial_reach_lt_oneLoopSlope`, `krInterdep_axisCoord_mean_shift_le` | `CrossoverColdWindowKantorovichEngine4D` |
| `heatBath4D_inverseSquare_threshold_bracket`, `heatBath4D_inverseSquare_threshold_lt_of_powerLaw`, `heatBath4D_inverseSquare_threshold_lt_of_powerLaw_side`, `exists_side_heatBath4D_inverseSquare_threshold_lt_of_powerLaw`, `heatBath4D_inverseSquare_threshold_lt_of_logLaw`, `lt_rpow_of_threshold_lt_powerLaw`, `le_heatBath4D_inverseSquare_threshold_of_invSq`, `le_heatBath4D_inverseSquare_threshold_of_powerLaw_ge_two`, `exists_side_threshold_lt_invSq_iff`, `heatBath4D_inverseSquare_threshold_gt_on_small_sides`, `gap_le_one_of_state_moved_by_one_projection`, `heatBath4D_box_gap_lt_threshold_of_single_link_state`, `sixtyFour_le_of_threshold_lt_of_le_one`, `heatBath4D_gap_of_box_gap_powerLaw`, `fencedWindow_gap_pos_of_patch_floor`, `fencedWindow_gap_pos_of_patch_floor_powerLaw`, `fencedWindow_patch_side_ge_of_gap_pos`, `window_dressedCutMid_poincare_of_fenced_roughSet_patch_floor`, `dirichlet_gap_lt_share_of_threshold`, `threshold_lt_quotient_of_gradient_share`, `quotient_lt_threshold_of_commutator_free_mode`, `faithfulCarrier_adSq_mulVec_self_eq_zero`, `faithfulCarrier_adSq_det_eq_zero`, `faithfulCarrier_adSq_exists_eigenvalue_eq_zero`, `su2ZeroMode_potential_collinear_eq_zero` | `MultiscaleUVRGBlockPolymerEngine4D` |
| `edgeMatrix_eq_diff_mul_incidence`, `diffMatrix_det`, `treeIncidence_det_of_perm`, `universal_edgeMatrix_det`, `universal_bion_gram_det`, `f4_recovered_from_universal`, `e8_recovered_from_universal`, `d4_branched_bion_det`, `cycle_edgeMatrix_det_zero` | `AffineNodeUniversalDet` |
| `weightedEdgeForm`, `weightedEdgeForm_nonneg`, `weightedEdgeForm_pos`, `weightedEdgeForm_ge` | `AffineNodeWeightedEdgeForm` |
| `inDeletedNodeLattice_iff`, `det_deletedNode`, `f4_two_nodes_lattice`, `e8Deleted_blocks`, `e8Deleted_det`, `fourierS3_symm`, `fourierS3_sq`, `lines5_sub`, `planes5_sub`, `tempered_lt_lines5`, `tempered_lt_planes5`, `sl5_center_trivial` | `AffineNodeDeletionAndRankFourBuildingHecke` |

---

## 3. The dial off its axis

Section 2 found, for every box, a last cold setting, and showed that it rises when the box is
doubled. This section gives the dial a second coordinate. With it the wave of a box can cancel
itself. The section builds, in order: the wave at a complex setting (3.1), the nulls of a box
(3.2), the logarithm of the total where there is no null (3.3), the comparison off the dial,
with its bound from the count of the squares and its bound without the side where one
inequality between the sizes of the two totals holds on the disc (3.4), the two constants (3.5), a cold box against the bound, at every side and along doublings
(3.6), the step by which a cold stretch of the dial grows, at every large side (3.7), and a
condition on the terms of a sum over pieces that exclude one another under which the sum has
no null (3.8). Every
statement printed with a Lean name is a theorem of the library, and the three marked "of
Mathlib" are theorems of Mathlib: each is proven, and checked by the kernel. Section 3.10 lists
the modules.

### 3.1 A complex setting of the dial

Write `S(U) = Σ_p s(U_p)` for the sum of the function `s` over the squares of a configuration
(`plaqSum`; the action at the setting one), so that the wave of 1.5 is
`w_β(U) = exp(β · S(U))` (`wilsonBoltzmann4D_eq_exp_plaqSum`). Let the dial take a complex
value `z = β + iy`. At the complex setting the wave is

    w_z(U) = exp( z · S(U) ) = w_β(U) · exp( i · y · S(U) ).

Its size is the wave at the real setting `β`. The second coordinate `y` turns the phase of
every arrangement by the angle `y · S(U)`, in proportion to its sum over the squares; `y` is
the **phase rate**. At `y = 0` all arrangements are in phase, and the wave is the positive wave
of 1.5.

The **total at a complex setting** is

    Z(z; N) = ∫ exp( z · S(U) ) dU        (`wilsonPartition4DComplex`)

(the partition function at a complex coupling). Some of the modules named in 3.2 and 3.7 write
the same integral as `complexPartition`; the two are one function
(`complexPartition_eq_wilsonPartition4DComplex`).

(a) On the dial it is the total of 1.6: `Z(β + 0·i; N) = Z(β; N)`
(`wilsonPartition4DComplex_ofReal`), and `Z(0; N) = 1` (`wilsonPartition4DComplex_zero`).

(b) Phases only take away. For continuous `s` with `|s| ≤ B`,

    |Z(z; N)| ≤ Z(Re z; N) ≤ exp( |Re z| · B · 6·N₀N₁N₂N₃ )
                                                        (`norm_wilsonPartition4DComplex_le`).

(c) For continuous `s` with `|s| ≤ B`, the total is differentiable in `z` at every complex
setting (`differentiable_wilsonPartition4DComplex`): it is an entire function of the setting.

The total at a complex setting is one complex number, formed from the wave by one integration,
as in 1.8 and 1.9.

### 3.2 The nulls of a box

A **null** of a box is a complex setting at which its total is zero (a zero of the partition
function at a complex coupling): the arrangements, each turned by its own phase, cancel
completely.

*There is no null on the dial.* At a real setting the wave is positive, and so is its total
(1.6). For a carrier more is true. Its function `s` totals to zero on a square,

    ∫ s(U_p) dU = 0        (`carrier_plaquette_mean_zero`),

for every square `(x, μ < ν)` of a box in which knob `ν` has more than one stop; and for a
continuous `s` that totals to zero on every square of a box,

    Z(β; N) ≥ 1    at every real β        (`one_le_wilsonPartition4D_of_mean_zero`).

Both boxes of the comparison of 2.2 are boxes of this kind (`boxHalf4D_snd_gt_one`,
`boxFull4D_snd_gt_one`).

*There is no null near the dial.* Let `s` be continuous with `|s| ≤ B`. Every arrangement
contributes `w_β(U) · cos(y · S(U))` to the real part of the total, and
`|S(U)| ≤ B · 6·N₀N₁N₂N₃` (`abs_plaqSum_le`). So while `|y| · B · 6·N₀N₁N₂N₃ < π/2` every
cosine is positive, and

    Re Z(β + iy; N) > 0        (`re_wilsonPartition4DComplex_pos`).

With `C` any bound of `|S|` on the box and `|y| · C ≤ π/2`,

    |Z(β + iy; N)| ≥ cos( |y| · C ) · Z(β; N)        (`cos_mul_le_norm_complexPartition`),

and for `|y| · C < π/2` the box has no null at `β + iy`
(`complexPartition_ne_zero_of_abs_im_mul_lt`). The phases must spread over a quarter turn
before the cancellation can be complete. The nulls of a box therefore lie at a height of at
least `π / (2 · B · 6·N₀N₁N₂N₃)` above and below the dial. The height falls with the number of
squares: a null can come down to the dial only along boxes that grow.

*The variance of `S` prices a null.* The quarter-turn bound uses the largest value that `|S|`
can take. Under the wave at a real setting `β` the sum `S` reads a mean `⟨S⟩`, and the pickup
`(S − ⟨S⟩)²` reads

    Var_β(S) = ⟨ (S − ⟨S⟩)² ⟩        (`actionVariance`, `ymExpect4D_sq_sub_mean`),

the variance of `S` at the setting `β`. Turn the total at `β + iy` by the fixed phase
`exp(−i · y · m)`, with `m` any real number. Its real part is then the integral of
`w_β(U) · cos( y · (S(U) − m) )` (`re_wilsonPartition4DComplex_mul_exp`), and a cosine is never
below one less half the square of its angle. So for continuous `s`, real `β` and `y`, and every
real `m`,

    |Z(β + iy; N)| ≥ Z(β; N) · ( 1 − (y² / 2) · ⟨ (S − m)² ⟩ )
                                                        (`wilsonPartition4D_mul_le_norm`).

With `m` the mean of `S` the bracket holds the variance.

**Proven** (`wilsonPartition4DComplex_ne_zero_of_sq_mul_actionVariance_lt_two`). For a
continuous `s`, a box `N` and real `β`, `y` with `y² · Var_β(S) < 2`, the box has no null at
`β + iy`.

**Proven** (`two_le_sq_mul_actionVariance_of_zero`). A null of the box at `β + iy` has
`y² · Var_β(S) ≥ 2`.

A null above the setting `β` therefore stands at a height of at least `√2` divided by the
standard deviation of `S` under the wave at `β`: the phases cancel completely only when the
phase rate times the spread of `S` under the wave reaches `√2`. Three consequences are stated in
the same module. If the variance of `S` on a box is at most `V` at the real settings within `r`
of a setting `x`, and `r² · V < 2`, the box has no null in the open disc of radius `r` about
`x` (`wilsonPartition4DComplex_ne_zero_on_ball`). With the same bound on both boxes of the
comparison of a side, neither has a null in that disc (`boxes_ne_zero_on_ball`). And since
`|S| ≤ B · 6·N₀N₁N₂N₃`, the bound at `m = 0` leaves every box free of nulls at every real `β`
while `y² · (B · 6·N₀N₁N₂N₃)² < 2` (`wilsonPartition4DComplex_ne_zero_of_sq_mul_card_lt_two`).

*A null is a zero of one quotient.* For real `β` and `y` put

    φ_β(y) = Z(β + iy; N) / Z(β; N)        (`actionCharFn`).

For continuous `s`: `φ_β(0) = 1` (`actionCharFn_zero`); `|φ_β(y)| ≤ 1`
(`norm_actionCharFn_le_one`); `Z(β + iy; N) = Z(β; N) · φ_β(y)`
(`complexPartition_eq_mul_actionCharFn`); and the box has a null at `β + iy` exactly when
`φ_β(y) = 0` (`complexPartition_ne_zero_iff_actionCharFn_ne_zero`).

### 3.3 The logarithm of the total where there is no null

**Proven** (`exists_log_on_ball`). Let `f` be differentiable at every complex number, with no
zero in the open disc of radius `ρ` about `c`. Then there is a function `g` with `g(c) = 0`,
with derivative `f′/f` at every point of the disc, and with

    f(z) = f(c) · exp( g(z) )    at every z of the disc.

The steps. The quotient `f′/f` is differentiable on the disc. On a disc every differentiable
function is the derivative of another (`DifferentiableOn.isExactOn_ball` of Mathlib); `g` is
the one that vanishes at `c`. The product `f · exp(−g)` has derivative zero on the disc, so it
keeps on the disc the value `f(c)` that it has at the centre.

**Proven** (`log_on_ball_real`). If, in addition, the centre `β₀` is real and `f` is real and
positive on the real axis, then at every real `x` of the disc

    g(x) = log f(x) − log f(β₀).

Along the real diameter the imaginary part of `g` has derivative zero, and it vanishes at the
centre.

For the total of a box these give, for continuous `s`:

**Proven** (`exists_log_wilsonPartition4DComplex`). If a box has no null in the open disc of
radius `R` about a real setting `β₀`, there is a function `Λ`, differentiable on the disc, with

    exp( Λ(z) ) = Z(z; N)  on the disc,        Λ(b) = log Z(b; N)  at every real b of the disc.

Take a side `L ≥ 1` and the two boxes of its comparison (2.2). A **pair of logarithms** on the
disc of radius `R` about `β₀` (`ZeroFreeLogPairOnBall`) is a function `Λ_h` for the box of half
the length and a function `Λ_f` for the box of the full length, each differentiable on the
disc, each with `exp Λ` equal to the total of its box on the disc, and each equal to the real
logarithm of that total at the real settings `b ≥ 0` of the disc.

**Proven** (`nonempty_zeroFreeLogPairOnBall_iff`). For continuous `s`, the disc carries a pair
of logarithms if and only if neither of the two boxes has a null in it.

### 3.4 The comparison off the dial

Let the disc of radius `R` about `β₀` carry a pair of logarithms for the side `L`. Then

    D(z) = 2 · Λ_h(z) − Λ_f(z)        (`ZeroFreeLogPairOnBall.complexDefect`)

is differentiable on the disc, and at every real setting `b ≥ 0` of the disc it is the
comparison of 2.2, `D(b) = A(b; L)` (`ZeroFreeLogPairOnBall.complexDefect_ofReal`). Where the
two boxes have no null, the comparison continues from the dial into the disc.

**Proven** (`borelCaratheodory_complexDefect_ball`). For a carrier of dimension `d`, a centre
`β₀ ≥ 0`, radii `0 ≤ r < R` and every `z` with `|z − β₀| ≤ r`,

    | D(z) − A(β₀; L) | ≤ 384 · d · L⁴ · (β₀ + R) · r / (R − r).

The steps. (i) `exp Λ_h` is the total of the box of half the length, which has `48·L⁴` squares
(`card_plaquette4D_half`). By 3.1 (b) with `B = d` (1.4), the real part of `Λ_h` is at most
`48 · d · L⁴ · (β₀ + R)` on the disc. (ii) At the centre, `Λ_h(β₀) = log Z(β₀) ≥ 0`, by 3.2.
(iii) So `Λ_h − Λ_h(β₀)` vanishes at the centre and has real part at most
`48 · d · L⁴ · (β₀ + R)` on the disc, and the Borel–Carathéodory theorem
(`Complex.borelCaratheodory_zero` of Mathlib) bounds its modulus on the closed disc of radius
`r` by twice that number times `r/(R − r)`. (iv) The same holds for `Λ_f`, with the `96·L⁴`
squares of the box of the full length (`card_plaquette4D_full`). (v) `D` holds `Λ_h` twice and
`Λ_f` once: `2 · 2 · 48 + 2 · 96 = 384`.

The bound uses the totals from above only. Nothing is asked of their size from below: the
absence of nulls is the whole hypothesis.

*One inequality from below takes the side out of the bound.* Write `Z_h` and `Z_f` for the
totals of the box of half the length and of the full length. On the dial they obey
`Z_f(b) ≤ Z_h(b)²`: this is `A(b; L) ≥ 0` (2.6). Suppose that the inequality persists off the
dial up to a factor.

**Proven** (`re_complexDefect_ge_of_norm_le`, `norm_complexDefect_sub_le_of_re_ge`). Let the
disc of radius `R > 0` about `β₀ ≥ 0` carry a pair of logarithms for the side `L`, and let `c`
be a number with `A(β₀; L) + c > 0`. If at every `z` of the disc

    | Z_f(z) | ≤ e^c · | Z_h(z) |²,

then the real part of `D` is at least `−c` on the disc, and at every `z` of the disc

    | D(z) − A(β₀; L) | ≤ 2 · (A(β₀; L) + c) · |z − β₀| / (R − |z − β₀|).

The steps. `|Z_h| = e^(Re Λ_h)` and `|Z_f| = e^(Re Λ_f)`, so the inequality says
`Re Λ_f ≤ c + 2 · Re Λ_h`, which is `Re D ≥ −c`. The function `A(β₀; L) − D` vanishes
at the centre and has real part at most `A(β₀; L) + c` on the disc, and the
Borel–Carathéodory theorem bounds its modulus. The count of the squares has not entered: the
bound holds no side.

**Proven** (`swapDefect4D_le_bar_add_of_sizes`, `swapDefect4D_le_seventy_five_of_re_ge`,
`lastColdOf_double_gain_of_sizes`). Let `(G, L)` be a compact connected simple Lie group,
`N ≥ 1`, and `b = lastColdOf G L N` the last cold setting of the box of side `N` (2.8). Let the
disc of radius `R` about `b` carry a pair of logarithms for the side `N`, with
`|Z_f(z)| ≤ e^c · |Z_h(z)|²` at every `z` of it, `c ≥ 0`. Then for `0 < w < R` and every
setting `β` of `[b, b + w]`

    A(β; N) ≤ 1/80 + ( 2 · (1/80 + c) / (R − w) ) · (β − b),

the box of side `N` reads at most `1/75` at every setting of `[b, b + R/(31 + 2400·c)]`, and

    lastColdOf G L N + R / (31 + 2400·c) ≤ lastColdOf G L (2N).

**Proven** (`lastColdOf_dyadic_ge_sum_of_sizes`, `unboundedCold_of_sizes_divergent`). Let
`M ≥ 1`, and let the hypothesis of the last statement hold at every side `2^k · M`, with a
radius `R_k > 0` and a number `c_k ≥ 0`. Then for every `k`

    lastColdOf G L M + Σ_{j<k} R_j / (31 + 2400·c_j) ≤ lastColdOf G L (2^k · M),

and if these sums grow beyond every bound, cold boxes exist beyond every setting of the dial.

**Proven** (`norm_full_le_mul_sq_norm_half`, `half_and_full_ne_zero`,
`sizes_hypothesis_near_the_dial`, `lastColdOf_double_gain_fourth_power`). Near the dial the
hypothesis holds. For a carrier of dimension `d`, a side `L ≥ 1` and a complex setting `z`
with `Re z ≥ 0` and `|Im z| · 96 · d · L⁴ ≤ 1`, neither total is zero at `z`, and

    | Z_f(z) | ≤ (64/49) · | Z_h(z) |².

So for a compact connected simple Lie group with carrier of dimension `d`, `N ≥ 1` and
`b = lastColdOf G L N`, the disc of radius `r = min( b, 1/(96 · d · N⁴) )` about `b` carries a
pair of logarithms and the inequality with `e^c = 64/49`, and

    lastColdOf G L N + r / ( 31 + 2400 · log(64/49) ) ≤ lastColdOf G L (2N).

The steps. `|Z(β + iy)| ≥ cos(|y| · C) · Z(β)` (3.2) and `cos x ≥ 1 − x²/2` give
`|Z_h(z)| ≥ (7/8) · Z_h(Re z)` (`seven_eighths_mul_le_norm`); `|Z_f(z)| ≤ Z_f(Re z)`
(3.1 (b)); and on the dial `Z_f ≤ Z_h²` (`full_le_sq_half_of_nonneg`). The radius of this
disc falls as the fourth power of the side.

### 3.5 Two constants

On a cold stretch of the dial the comparison is small. On the disc it is bounded, by 3.4. A
differentiable function that is small on one radius of a disc and bounded on the disc is small
on the opposite radius as well, by a power law.

**Proven** (`swapDefect4D_le_twoConstants_of_no_zero`). Let the carrier have dimension `d`. Let
`0 ≤ β₀ − r`, `0 < r < R` and `L ≥ 1`, and let neither of the two boxes of the side `L` have a
null in the open disc of radius `R` about `β₀`. If `A(b; L) ≤ ε` at every setting `b` of
`[β₀ − r, β₀]`, then at every setting `β₁` of `(β₀, β₀ + r)`

    A(β₁; L) ≤ ε^(1 − θ) · M^θ,

with

    θ = (4/π) · arctan √( (β₁ − β₀) / r ),    0 < θ < 1,
    M = A(β₀; L) + 384 · d · L⁴ · (β₀ + R) · r / (R − r).

The steps (`complexDefect_slitDisc_twoConstants`). (i) The map

    Φ(u) = β₀ − r · ( (e^{iπu/2} − 1) / (e^{iπu/2} + 1) )²        (`slitDiscMap`)

carries the strip `0 ≤ Re u ≤ 1` into the closed disc of radius `r` about `β₀`
(`slitDiscMap_mem_closedBall`). It carries the edge `Re u = 0` into the stretch `[β₀ − r, β₀]`
of the dial (`slitDiscMap_leftEdge_real`), and it carries the real point `θ` to `β₁`
(`slitDiscMap_real_hit`). (ii) `D ∘ Φ` is differentiable in the open strip and continuous on
the closed strip (`diffContOnCl_slitDiscMap`). On the edge `Re u = 0` it is the comparison on
the stretch, which is never negative (2.6) and is at most `ε`. On the whole strip its modulus is
at most `M`, by 3.4. (iii) Hadamard's three lines theorem
(`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'` of Mathlib) bounds
its modulus at the point `θ` by `ε^(1−θ) · M^θ`. (iv) At `θ` it is `A(β₁; L)`.

The same law for an arbitrary function is `norm_le_of_slitDisc`: a function differentiable in
the open disc of radius `R` about a real `β₀`, continuous on the closed disc, of modulus at most
`M₁` there and at most `m` on `[β₀ − R, β₀]`, has modulus at most `m^(1−t) · M₁^t` at the real
point `β₀ + R · tan²(τ/2)`, where `t = τ/(π/2)` and `0 ≤ τ ≤ π/2`.

### 3.6 A cold box against the bound

The bound `M` of 3.5 grows with the box: it holds the fourth power of the side. The comparison
of a cold box falls faster than any power of the side rises. This subsection sets the one
against the other, first at every side and then along the doublings of one box.

*At every side.* At a setting `β` where the box of side `N ≥ 1` is cold, every side
`M ≥ 32·N` has

    A(β; M) ≤ A(β; N),        A(β; M) ≤ 1/700        (`carrier_far`),

and the comparison falls geometrically in the side:

    40 · A(β; M) ≤ (1/2)^( M / (64·N) )    for every M ≥ 32·N
                                        (`forty_mul_swapDefect4D_le_half_rpow`).

The comparison of a box is a continuous function of the setting (`carrier_defect_continuous`).
So a box that is under the bar at one setting is under it at the settings near by, and on a
compact set of settings finitely many boxes serve. If every setting of a compact set `K` has a
cold box, there is one side `N*` such that every side `M ≥ N*` has `A(b; M) ≤ 1/700` at every
`b` of `K` (`uniform_side_of_isCompact`). With the rate of the box of side `N*`:

**Proven** (`compact_geometric`). Let `C` be a carrier and `K` a compact set of settings, each
of which has a cold box; the sides of these boxes may differ from setting to setting. Then
there is a number `q`, `0 < q < 1`, such that for every side `L` from some side on

    A(b; L) ≤ q^L    at every b of K.

The number is `q = (1/2)^(1/(64·N*))`. Against this decay the fourth power is nothing. For
`0 < q < 1`, `0 < θ < 1` and `c ≥ 0`,

    ( q^L )^(1 − θ) · ( 1 + c · L⁴ )^θ < 1/80    for every L from some L on
                                                        (`polynomial_loss`).

*Along the doublings of one box.* At a setting where the box of side `N` is cold, `k` doublings
at that setting give, by the law of 2.6,

    68 · A(β; 2^k N) ≤ (17/20)^(2^k)        (`dyadic_decay`),

since `68 · (1/80) = 17/20`. This is 2.7. Off the dial, the bound `M` of 3.5 for the side
`2^k N` grows by the factor `16^k`, the fourth power of the doubling. The first outruns the
second: for `0 < q < 1`, `α > 0`, `θ > 0`, `C₀ ≥ 0` and `C₁ ≥ 0`,

    ( C₀ · q^(2^n) )^α · ( 1 + C₁ · 16^n )^θ  →  0    as n → ∞
                                                        (`tendsto_doublyExp_mul_exp_zero`).

At the exponent one half the same fact is explicit. For every `K ≥ 0` there is `r₀` such that
for every `r ≥ r₀`

    (1/68) · (17/20)^(2^r) · ( 1/80 + K · (2^r)⁴ ) ≤ 1/6400
                                                        (`exists_stage_small_product`),

and `1/6400` is the square of the bar. For `0 ≤ m ≤ c`, `M₁ ≥ 0`, `m · M₁ ≤ c²` and
`0 ≤ t ≤ 1/2`, `m^(1−t) · M₁^t ≤ c` (`rpow_mul_rpow_le_of_mul_le_sq`).

### 3.7 The step

**Proven** (`cold_at_every_large_side_of_no_zero`). Let `C` be a carrier of dimension `d`. Let
every setting of a stretch `[β₀ − r, β₀]` of the dial have a cold box, with `0 ≤ β₀ − r` and
`0 < r < R`; the sides of these boxes may differ from setting to setting. Let `β₁` be a setting
of `(β₀, β₀ + r)`. Then there is a side `L₀` such that for every side `L ≥ L₀`: if neither of
the two boxes of the side `L` has a null in the open disc of radius `R` about `β₀`, the box of
side `L` is cold at `β₁`.

The steps. (i) The stretch is compact, so by 3.6 there is `q < 1` with `A(b; L) ≤ q^L` at every
setting `b` of the stretch and every large side `L`; in particular `A(β₀; L) ≤ 1`. (ii) Let `L`
be such a side whose two boxes have no null in the disc. By 3.5, with `ε = q^L` and the
exponent `θ` of 3.5,

    A(β₁; L) ≤ ( q^L )^(1−θ) · M^θ,        M ≤ 1 + c · L⁴,

where `c = 384 · d · (β₀ + R) · r / (R − r)` does not depend on `L`. (iii) By 3.6 the right
side is under `1/80` at every side `L` from some side on.

The cold stretch has grown past its end `β₀`. It reaches every setting short of `β₀ + r`, and
`r` may be any radius under `R` with `r ≤ β₀`. The growth is limited by the disc without nulls,
and by nothing else. It asks for no particular sides: every large side that keeps the disc free
of nulls is cold at `β₁`, whether that side is a power of two, a prime, or a rung of the ladder
of 2.9.

**Proven** (`exists_cold_side_on_next_segment_of_no_zero`): the step along the doublings of one
base side. Let `M ≥ 1` be a base side, and let the box of one side `2^k₀ · M` be cold at every
setting of the stretch `[β₀ − r, β₀]`, with `0 ≤ β₀ − r` and `0 < r < R`. Let `J` be an infinite
set of exponents such that, for every `k` in `J`, neither of the two boxes of the side
`2^k · M` has a null in the open disc of radius `R` about `β₀`. Then every setting `β₁` of
`(β₀, β₀ + r)` is cold at a side `2^k · M` with `k` in `J`.

The steps (`exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs`). Write
`k = k₀ + n`. (i) By 3.6, on the stretch the comparison of the side `2^k · M` is at most
`ε_n = (1/68) · (17/20)^(2^n)`. (ii) By 3.5, at `β₁`, with the exponent `θ` of 3.5,

    A(β₁; 2^k M) ≤ ε_n^(1−θ) · M_n^θ,        M_n ≤ (1/80) · ( 1 + C₁ · 16^n ),

where `C₁ = 80 · 384 · d · (2^k₀ M)⁴ · (β₀ + R) · r / (R − r)` does not depend on `n`.
(iii) By 3.6 the right side is under `1/80` for every `n` from some `n₁` on. (iv) `J` is
infinite, so it has a member `k ≥ k₀ + n₁`.

**Proven** (`exists_stage_cold_on_extended_segment`): the step along the doublings, with one
side for the whole stretch and with its constants in the open. Let `s` be continuous, with a comparison that
is never negative and obeys the doubling law of 2.6. Let the box of side `L ≥ 1` be cold at
every setting of `[β₀ − R, β₀]`, with `0 < R ≤ β₀`. Then there is `r₀` such that for every
`r ≥ r₀`: if neither of the two boxes of the side `2^r · L` has a null in the open disc of
radius `2R` about `β₀`, then the box of the side `2^r · L` is cold at every setting of

    [ β₀ − R ,  β₀ + R · tan²(π/8) ],        0 < tan(π/8) < 1
                                        (`tan_pi_div_eight_pos`, `tan_pi_div_eight_lt_one`).

The steps. With no null in the disc of radius `2R`, the logarithm of each total, taken to vanish
at the centre, has modulus at most `4 · (|β₀| + R) · C` on the closed disc of radius `R`, where
`C` bounds `|S|` on the box (`exists_log_complexPartition`; the Borel–Carathéodory theorem at
half the radius, `norm_le_two_mul_of_re_le_on_double_ball`). So the comparison of the side
`2^r L`, continued into the disc, has modulus at most `1/80 + 768 · (β₀ + R) · (2^r L)⁴ · B`
there, `B` a bound of `|s|`. On the stretch it is at most `(1/68) · (17/20)^(2^r)`
(`iterated_doubling`). The two constants at an exponent `t ≤ 1/2`
(`exists_exponent_of_slitDisc`) and the two facts of 3.6 put it under the bar on the whole of
the longer stretch (`cold_on_extended_segment_of_small_left`).

### 3.8 A total that is a sum over pieces that exclude one another

A total can be free of nulls for a reason that is read from its terms, one term at a time.
Suppose there are finitely many **pieces** `γ`. Of any two pieces it is said whether they
**exclude** one another; a piece excludes itself, and exclusion is mutual. Every piece has a
complex weight `z(γ)`. For a finite set `Λ` of pieces put

    Ξ(Λ) = Σ_I  Π_{γ ∈ I} z(γ)        (`polymerZ`),

the sum over the subsets `I` of `Λ` in which no two different pieces exclude one another
(`IsCompatSet`). The empty subset contributes `1`, and `Ξ(∅) = 1` (`polymerZ_empty`).

**Proven** (`polymerZ_deletion_contraction`). For every piece `γ` of `Λ`,

    Ξ(Λ) = Ξ( Λ without γ ) + z(γ) · Ξ( Λ without the pieces that γ excludes ).

**Proven** (`dobrushin_cluster_expansion_zero_free`). Let `0 ≤ p(γ) < 1` for every piece, and
let `Λ₀` be a finite set of pieces with

    | z(γ) | ≤ p(γ) · Π_{γ′} ( 1 − p(γ′) )    for every γ of Λ₀,

the product over the other pieces `γ′` of `Λ₀` that `γ` excludes. Then for every subset `Λ` of
`Λ₀`: `Ξ(Λ) ≠ 0`,

    Π_{γ ∈ Λ} ( 1 − p(γ) ) ≤ | Ξ(Λ) | ≤ Π_{γ ∈ Λ} ( 1 + p(γ) ),

and for every piece `γ` of `Λ`,

    | Ξ( Λ without γ ) | ≤ | Ξ(Λ) | / ( 1 − p(γ) ),        | Ξ(Λ) | ≤ ( 1 + p(γ) ) · | Ξ( Λ without γ ) | .

**Proven** (`kotecky_preiss_exponential_bounds`). Let `a(γ) > 0` for every piece, and let `Λ₀`
be a finite set of pieces with

    | z(γ) | ≤ ( 1 − e^{−a(γ)} ) · exp( −Σ_{γ′} a(γ′) )    for every γ of Λ₀,

the sum over the other pieces `γ′` of `Λ₀` that `γ` excludes. Then for every subset `Λ` of
`Λ₀`: `Ξ(Λ) ≠ 0`, and

    exp( −Σ_{γ ∈ Λ} a(γ) ) ≤ | Ξ(Λ) | ≤ exp( Σ_{γ ∈ Λ} a(γ) ).

The steps. The first statement sorts the subsets `I` by whether they hold `γ`. The second is
an induction on the number of pieces of `Λ`, on the two ratios of its last display: by the
first statement, `Ξ(Λ)/Ξ(Λ without γ)` is `1` plus `z(γ)` times a ratio of two totals of fewer
pieces, and the condition keeps the second term below `p(γ)` in size. The third is the second
with `p(γ) = 1 − e^{−a(γ)}`.

The weights are complex numbers, and nothing is asked of their phases. Where the weights are
functions of a complex setting of the dial and one of the two conditions holds at every
setting of a disc, the total has no null in the disc, and the logarithm of its size stays
between `−Σ a(γ)` and `Σ a(γ)` there.

*Centre-flux decomposition, non-Abelian vortex eaters, Ising-gauge twist monotonicity, periodic
cube doubling, and toron adjoint rigidity.*

**Proven** (`swapDefect_eq_neutral_add_flux`, `swapDefect4D_eq_neutral_add_flux`, `Zt_eq_of_blind`,
`fluxSum_eq_zero_of_blind`, `wilsonPartition4D_eq_sector_mul`, `su2_comm_eater`, `su2_eaten`,
`su2_vortexFreeEnergy_sublinear`, `tendsto_vortexFreeEnergy_of_comm`, `vortex_le_pow`,
`su2_vortex_le_pow`, `su2_swapDefect4D_le_log`, `z2_vortex_ge_exp`,
`fluxSum_eq_zero_of_center_eq_bot`, `swapDefect4D_eq_neutral_of_center_eq_bot`,
`e8_fluxSum_eq_zero`, `e8_swapDefect4D_eq_neutral`).
(i) For every compact group `G`, symmetric class function `s`, and periodic 4-torus, the twisted
partition function `z ↦ Zt z` on central twists is positive definite on even time sides and, at
every setting `β ≥ 0`, the comparison splits identically into neutral and central-flux pieces
(`swapDefect4D_eq_neutral_add_flux`). Whenever `s` is centre-blind or `G` has trivial centre—in
particular for `E₈`—every flux sum vanishes identically and, at every setting `β ≥ 0`, the
comparison equals the neutral sector defect alone.
(ii) Non-Abelian commutator pairs eat every central time twist of `SU(2)`, forcing sublinear
vortex free energy `β⁻¹ log(Z / Zt) → 0` and finite-coupling polynomial cost
`Z / Zt ≤ (72 γ √γ)^{#links}` (`γ = 16 β P`), hence logarithmic growth of `swapDefect4D` on any
fixed box; by contrast, every commutative compact group has strictly positive limit
`β⁻¹ log(Z / Zt) → δ > 0`, and `ℤ₂` pays an exponential vortex cost `c · exp β ≤ Z / Zt`.

**Proven** (`abs_walshMoment_cross_le`, `walshTwistRatio_antitoneOn`,
`isingGauge_twistRatio_antitoneOn`, `isingGauge_twistRatio_le_one`,
`periodicStepA_fluxOdds_eq`, `periodicStepB_twistRatio_eq`, `periodicCubeDouble_twistRatio_eq`,
`u1_refutes_dyadicTwistRatioStepLaw`, `su2_cold80_of_dyadicTwistStep_and_neutralCold160`,
`su2_ad_eater_simultaneous_fixed_eq_zero`, `zmod_antiperiodic_dirichlet_floor`,
`su2_eater_covariant_grad_coercive_4D`, `su2_untwisted_eater_has_nonzero_cartan_zero_mode`).
(i) In any Walsh sign system with couplings `|J′ i| ≤ J i`, every signed Walsh moment is bounded
in absolute value by its positive-coupling moment, proving that the twisted-to-plain partition
ratio of 4D `ℤ₂` lattice gauge theory is antitone in the dial `β ∈ [0, ∞)` and bounded by `1`.
(ii) Exact two-step cube doubling (`periodicStepA_fluxOdds_eq`, `periodicStepB_twistRatio_eq`,
`periodicCubeDouble_twistRatio_eq`) pairs the dyadic twist-ratio step law with neutral coldness
at `1/160` to certify a cold `SU(2)` box, while the harmonic twist ratio of `U(1)` refutes the
dyadic step law outright.
(iii) Around an `SU(2)` toron eater, adjoint conjugation by `(su2EaterP, su2Swap)` leaves zero
simultaneous invariant channel, giving a strictly positive finite-volume covariant gradient
coercivity floor on every twisted periodic 4-torus (whereas the untwisted background retains a
non-zero Cartan zero mode).

**Proven** (`one_add_fluxSum_eq_inv_avg_twistRatio`, `su2_one_add_fluxSum_eq_inv_avg_twistRatio`,
`even_freeEnergy_le_half_stiffness_mul_sq`, `v1a_four_dropped_twists_avg_le_half`,
`abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three`, `sun_frustrated_staple_barrier_ge_four`,
`su3_frustrated_staple_barrier`, `su2_negAdjoint_fails_posDef_foil`,
`coerciveClassPlaq_largeField_evenBox`, `coerciveClassPlaq_initialCutoff_l1_le`,
`coerciveClassPlaq_dobrushin_coldBase`, `card_pfaffian_zero_and_one_eq`,
`twPartition_twoPlane_le_singlePlane_and_untwisted`,
`q1_proliferation_forces_singlePlane_twistRatio_ge`,
`twistEaterSlabConfig4D_exact_zero_deficit`, `abelian_no_flat_twistEater_and_slice_holonomy`,
`su2_no_flat_q1_commutator_quadruple`, `disjunctive_route2_route4_q1_unboundedCold_weld`).
(i) On every periodic 4-torus and every finite commutative twist group `A`, exact
Walsh–Hadamard reciprocity yields `1 + fluxSum = (|A|⁻¹ ∑_{a ∈ A} Zt(τ a) / Z₀)⁻¹` (`8` twists
on `SU(2)`), paired with the second-order smooth even free-energy stiffness bound and the exact
frustrated-staple barrier `21 / 64 ≤ N cos(π / N) − ∑ cos θ_i` for every `N ≥ 4` and `1 / 4`
for `SU(3)` under odd-`π` determinant sum and `|∑ sin θ_i| ≤ 1`.
(ii) For every faithful carrier and every coercive symmetric class function `s`, Site-Plane
Reflection Positivity yields the 4D even-box chessboard large-field Peierls bound, the `k = 0`
small-field cutoff `L¹` bound, and an explicit Dobrushin strong-coupling cold window (with
`su2_negAdjoint_fails_posDef_foil` separating positive-definiteness from Site-RP).
(iii) On the `64` twist sectors (`36` with Pfaffian `q = 0`, `28` with `q = 1`), pure Site-RP
establishes `0 < Z[z₁, z₂] ≤ Z[z₁, 1] ≤ Z[0]` on every four-even torus, forcing single-plane
twist ratios toward `1` under `q = 1` proliferation; a flat zero-deficit twist-eater slab
exists on `SU(2)` (and is ruled out for every commutative group and for every `q = 1`
commutator quadruple on `SU(2)`). On simply connected groups each of three hypotheses gives
`UnboundedCold`: the Route-2 tower step with its cutoff removal and its exit gap, the `q = 1`
proliferation bridge along an unbounded sequence of settings and even sides, and a Route-4
adiabatic twisted-gap witness.

### 3.9 What the step asks

The step asks one thing of a box off the dial: that its wave, with the phases of 3.1, not total
to zero in one disc. It asks for no rate, no slope, and no size of any total from below, and it
asks this of one side at a time. The rest of it is on the dial already: the totals are bounded
above through the count of their squares (3.1), the total of a carrier is at least 1 (3.2), a
cold box that is doubled is colder (2.6), and every sufficiently larger box is colder at a
geometric rate in its side (3.6). Where a total is a sum over pieces that exclude one another,
an inequality on the size of the weight of each piece keeps the total from zero and bounds its
size from both sides (3.8).

Even this is more than the step needs. A null of the box of half the length that meets a null
of twice its order of the box of the full length cancels in the comparison and does no harm;
and the nulls that do not cancel may enter the disc, in a number that grows with the side, as
long as that number stays below a fixed multiple of `L / log L`. This form of the step, with
the nulls counted, is 4.5.

Each ingredient is a characteristic of Section 1. The wave is the only primitive (1.8): a null
is a property of the wave, and of nothing else. The total at a complex setting is one number
(1.9), and a null is one equation. The wave is positive at every arrangement (1.11), so the dial
itself holds no null. Everything is finite (1.16), so the total is differentiable at every
complex setting. And each statement of this section is proved once, for every carrier or for
every continuous `s` of the stated kind (1.17).

### 3.10 Where each name stands

| Names | Module of `LEAN/aperanton/Aperanton/` |
|---|---|
| `plaqSum`, `wilsonBoltzmann4D_eq_exp_plaqSum`, `abs_plaqSum_le` | `SwapDefectSlope4D` |
| `wilsonPartition4DComplex` and its `_ofReal`, `_zero`; `norm_wilsonPartition4DComplex_le`, `differentiable_wilsonPartition4DComplex`; `ZeroFreeLogPairOnBall` and its `complexDefect`, `complexDefect_ofReal`; `borelCaratheodory_complexDefect_ball`; `slitDiscMap` and its `_mem_closedBall`, `_leftEdge_real`, `_real_hit`; `diffContOnCl_slitDiscMap`, `complexDefect_slitDisc_twoConstants`, `tendsto_doublyExp_mul_exp_zero` | `ComplexCouplingStripTwoConstants4D` |
| `carrier_plaquette_mean_zero`, `one_le_wilsonPartition4D_of_mean_zero`, `boxHalf4D_snd_gt_one`, `boxFull4D_snd_gt_one`, `dyadic_decay`, `carrier_defect_continuous` | `ColdSetStructure4D` |
| `carrier_far` | `SwapDefectEnlargement` |
| `forty_mul_swapDefect4D_le_half_rpow` | `OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D` |
| `uniform_side_of_isCompact` | `UnboundedColdDichotomy4D` |
| `compact_geometric` | `ColdSublevelSuperExpSlopeAndFeynmanHellmann4D` |
| `card_plaquette4D_half`, `card_plaquette4D_full` | `LatticeGaugeModel4D` |
| `re_wilsonPartition4DComplex_pos`, `exists_cold_side_of_cold_anchor_and_frequent_zeroFree_discs` | `ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D` |
| `complexPartition` | `PartitionFunctionsFreeOfZerosNearTheRealCouplingsGiveColdBoxesAtUnboundedCouplings4D` |
| `norm_le_of_slitDisc` | `ComparisonContinuedToComplexCouplingsGivesColdBoxesAtUnboundedCouplings4D` |
| `cos_mul_le_norm_complexPartition`, `complexPartition_ne_zero_of_abs_im_mul_lt`; `actionCharFn` and its `_zero`, `norm_actionCharFn_le_one`, `complexPartition_eq_mul_actionCharFn`, `complexPartition_ne_zero_iff_actionCharFn_ne_zero`; `exists_log_on_ball`, `log_on_ball_real`, `norm_le_two_mul_of_re_le_on_double_ball`, `exists_log_complexPartition`; `exists_exponent_of_slitDisc`, `rpow_mul_rpow_le_of_mul_le_sq`, `iterated_doubling`, `exists_stage_small_product`, `cold_on_extended_segment_of_small_left`, `exists_stage_cold_on_extended_segment`, `tan_pi_div_eight_pos`, `tan_pi_div_eight_lt_one` | `AbsenceOfZerosOfThePartitionFunctionsAloneGivesColdBoxesAtUnboundedCouplings4D` |
| `complexPartition_eq_wilsonPartition4DComplex`, `exists_log_wilsonPartition4DComplex`, `nonempty_zeroFreeLogPairOnBall_iff` | `ColdBoxesAtUnboundedCouplingsOrZerosAccumulatingAtTheFirstCouplingThatIsNotCold4D` |
| `swapDefect4D_le_twoConstants_of_no_zero`, `exists_cold_side_on_next_segment_of_no_zero`, `polynomial_loss`, `cold_at_every_large_side_of_no_zero` | `ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D` |
| `actionVariance` | `SwapDefectAnalytic4D` |
| `re_complexDefect_ge_of_norm_le`, `norm_complexDefect_sub_le_of_re_ge`, `swapDefect4D_le_seventy_five_of_re_ge`, `swapDefect4D_le_bar_add_of_sizes`, `lastColdOf_double_gain_of_sizes`, `lastColdOf_dyadic_ge_sum_of_sizes`, `unboundedCold_of_sizes_divergent` | `SlopeAtTheBarFromTheSizesOfTheTwoTotalsOffTheDial4D` |
| `seven_eighths_mul_le_norm`, `full_le_sq_half_of_nonneg`, `norm_full_le_mul_sq_norm_half`, `half_and_full_ne_zero`, `sizes_hypothesis_near_the_dial`, `lastColdOf_double_gain_fourth_power` | `TheTwoTotalsNearTheDialAndAFourthPowerGain4D` |
| `re_wilsonPartition4DComplex_mul_exp`, `wilsonPartition4D_mul_le_norm`, `ymExpect4D_sq_sub_mean`, `wilsonPartition4DComplex_ne_zero_of_sq_mul_actionVariance_lt_two`, `two_le_sq_mul_actionVariance_of_zero`, `wilsonPartition4DComplex_ne_zero_on_ball`, `boxes_ne_zero_on_ball`, `wilsonPartition4DComplex_ne_zero_of_sq_mul_card_lt_two` | `VarianceOfTheActionKeepsTheZerosOfTheBoxTotalsOffTheRealAxisAndTheDensityReadings4D` |
| `DifferentiableOn.isExactOn_ball`, `Complex.borelCaratheodory_zero`, `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'` | Mathlib |
| `IsCompatSet`, `polymerZ`, `polymerZ_empty`, `polymerZ_deletion_contraction`, `dobrushin_cluster_expansion_zero_free`, `kotecky_preiss_exponential_bounds` | `RemainingPillarsProved4D` |
| `swapDefect_eq_neutral_add_flux`, `swapDefect4D_eq_neutral_add_flux`, `Zt_eq_of_blind`, `fluxSum_eq_zero_of_blind`, `wilsonPartition4D_eq_sector_mul` | `CentreFluxSwapSplit4D` |
| `su2_comm_eater`, `su2_eaten`, `su2_vortexFreeEnergy_sublinear`, `tendsto_vortexFreeEnergy_of_comm` | `CentreFluxEater4D` |
| `vortex_le_pow`, `su2_vortex_le_pow`, `su2_swapDefect4D_le_log`, `z2_vortex_ge_exp` | `CentreFluxEaterRate4D` |
| `fluxSum_eq_zero_of_center_eq_bot`, `swapDefect4D_eq_neutral_of_center_eq_bot`, `e8_fluxSum_eq_zero`, `e8_swapDefect4D_eq_neutral` | `CentrelessFluxVoidAndE8Group4D` |
| `abs_walshMoment_cross_le`, `walshTwistRatio_antitoneOn`, `isingGauge_twistRatio_antitoneOn`, `isingGauge_twistRatio_le_one` | `TwistRatioOfTheIsingGaugeTotalFallsWithTheDial4D` |
| `periodicStepA_fluxOdds_eq`, `periodicStepB_twistRatio_eq`, `periodicCubeDouble_twistRatio_eq`, `u1_refutes_dyadicTwistRatioStepLaw`, `su2_cold80_of_dyadicTwistStep_and_neutralCold160` | `PeriodicBoxVortexSpreadAndCoPlaneStackStep4D` |
| `su2_ad_eater_simultaneous_fixed_eq_zero`, `zmod_antiperiodic_dirichlet_floor`, `su2_eater_covariant_grad_coercive_4D`, `su2_untwisted_eater_has_nonzero_cartan_zero_mode` | `Su2ToronEaterAdjointRigidityAndAntiperiodicGap4D` |
| `one_add_fluxSum_eq_inv_avg_twistRatio`, `su2_one_add_fluxSum_eq_inv_avg_twistRatio`, `even_freeEnergy_le_half_stiffness_mul_sq`, `v1a_four_dropped_twists_avg_le_half`, `abs_sub_sin_le_one_sub_cos_of_le_two_pi_div_three`, `sun_frustrated_staple_barrier_ge_four`, `su3_frustrated_staple_barrier` | `PeriodicWalshTwistAndSUNFrustratedBarrier4D` |
| `su2_negAdjoint_fails_posDef_foil`, `coerciveClassPlaq_largeField_evenBox`, `coerciveClassPlaq_initialCutoff_l1_le`, `coerciveClassPlaq_dobrushin_coldBase`, `card_pfaffian_zero_and_one_eq`, `twPartition_twoPlane_le_singlePlane_and_untwisted`, `q1_proliferation_forces_singlePlane_twistRatio_ge`, `twistEaterSlabConfig4D_exact_zero_deficit`, `abelian_no_flat_twistEater_and_slice_holonomy`, `su2_no_flat_q1_commutator_quadruple`, `disjunctive_route2_route4_q1_unboundedCold_weld` | `AdjointRPAndPfaffianTwistDeletion4D` |

---

## 4. Cold boxes along the dial

This section follows the settings that have a cold box along the whole dial, with the step of
Section 3. It says where they begin and how far each cold box reaches (4.1), what holds on a
compact stretch of them (4.2), that the ladder of 2.9 passes every one of them, what measures
its rise and what a doubling that fails forces (4.3), where they can end (4.4), what stands at
such an end and in what number (4.5), what holds where the
nulls that survive in the comparison stay few, and what the crossing from a cold box to a
threshold asks of the means of `S` (4.6). Every statement printed with a Lean name
is a theorem of the library: proven, and checked by the kernel. Section 4.8 lists the modules.

### 4.1 The settings that have a cold box

Let `C` be a carrier of dimension `d`. A setting `β` **has a cold box** when `A(β; N) ≤ 1/80`
for some side `N ≥ 1`. The settings that have a cold box form the set `coldSet C`.

(a) *They begin at the setting zero.* For `β ≥ 0` and `L ≥ 1`,
`A(β; L) ≤ (48 · d · L⁴ · β)²` (`carrier_defect_le_sq`), and every setting `β ≤ 1/(430·d)` is
cold at the side 1 (`carrier_cold_side_one`).

(b) *The comparison moves at a bounded rate, and its square root at a rate that does not depend
on its size.* For all settings `β`, `β′` and every side `N`,
`|A(β′; N) − A(β; N)| ≤ 192 · d · N⁴ · |β′ − β|` (`carrier_defect_lipschitz`). More holds for
the square root. Write `A′(β; N)` for the slope of the comparison in the setting: twice the mean
of `S` in the box of half the length, less its mean in the box of the full length
(`defectSlope`, `hasDerivAt_swapDefect4D`). The comparison is never negative (2.6). Its slope
vanishes at the setting zero (`slope_zero`), where the mean of `S` is zero in both boxes. And
its second derivative in the setting is at most `2 · (48 · d · N⁴)²` at every setting
(`defectCurvature_le_two_mul_fortyeight_sq`).

**Proven** (`wilson_slope_and_sqrt`). For a carrier of dimension `d`, a side `N ≥ 1` and
settings `x, y ≥ 0`,

    | A′(x; N) | ≤ 2 · (48 · d · N⁴) · √A(x; N),
    | √A(y; N) − √A(x; N) | ≤ 48 · d · N⁴ · |y − x|.

The steps (`sqrt_lip_of_curvature`, with `K = 48 · d · N⁴`). A function `f ≥ 0` on `[0, ∞)`
whose second derivative is at most `2K²` lies under each of its parabolas:
`f(y) ≤ f(x) + f′(x) · (y − x) + K² · (y − x)²`. Take `y = x − f′(x)/(2K²)`. It is not negative,
because `f′(0) = 0` and `f′(t) − 2K² · t` does not increase. There
`0 ≤ f(y) ≤ f(x) − f′(x)²/(4K²)`, which is the first line. The parabola and the first line give
`f(y) ≤ ( √f(x) + K · |y − x| )²`, which is the second.

(c) *A cold box keeps its neighbours.*

**Proven** (`wider_interval`). If the box of side `N ≥ 1` is cold at a setting `b ≥ 0`, then at
every setting `x ≥ 0` with

    576 · √5 · d · N⁴ · |x − b| ≤ 1

the comparison of the side `N` is at most `1/45`, and the box of side `16·N` is cold.

The steps. At `b`, `√A(b; N) ≤ 1/√80 = 1/(4√5)`. By (b),
`√A(x; N) ≤ 1/(4√5) + 1/(12√5) = 1/(3√5)`, so `A(x; N) ≤ 1/45`. While the comparison is at
most `1/45`, the doubling law of 2.6 holds with the constant `171/4` in the place of `68`:
`A(β; 2N) ≤ (171/4) · A(β; N)²` (`swapDefect4D_double_le_sq_of_le_one_fortyfifth`). Four
doublings carry `1/45` through `19/900`, `191/10000` and `156/10000` to a value under `1/80`
(`swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`).

So the settings that have a cold box form an open set (`carrier_isOpen_coldSet`). The same
conclusion for the side `2N`, on the shorter stretch `1638400 · d · N⁴ · |β′ − β| ≤ 1`, is
`carrier_cold_persists`: there the doubling of 2.6 leaves the margin `1/80 − 17/1600 = 3/1600`
under the bar, and the rate of (b) spends it.

(d) *One cold box gives every larger one.* This is 3.6: if the box of side `N ≥ 1` is cold at
`β`, then at the same setting every side `M ≥ 32·N` has `A(β; M) ≤ A(β; N)` and
`A(β; M) ≤ 1/700` (`carrier_far`), and the comparison falls geometrically in `M`
(`forty_mul_swapDefect4D_le_half_rpow`).

(e) *On a stretch from zero, the cold boxes have bounded sides.* Every setting `β ≤ B` has a
cold box if and only if there is one bound `N_max` such that every setting `β ≤ B` is cold at a
side `N ≤ N_max` (`carrier_cold_on_Iic_iff_bounded_side`).

### 4.2 On a compact stretch of cold settings, the two boxes agree to every order

Let `K` be a compact set of settings, each of which has a cold box. By 3.6 there is `q < 1`
with `A(b; L) ≤ q^L` at every `b` of `K` and every large side `L` (`compact_geometric`). The
same decay holds for every derivative of the comparison in the setting.

**Proven** (`all_order_decay`). Let `C` be a carrier of dimension `d`, and let `K` be a compact
set of settings `b > 0`, each of which has a cold box. Then there is a number `v`, `0 < v < 1`,
such that for every side `L` from some side on, every `b` of `K` and every order `n ≥ 0`,

    | ∂ⁿA(b; L) / ∂βⁿ | ≤ n! · ( 1536 · d · L⁴ )ⁿ · v^L.

The steps. (i) The settings `b > 0` that have a cold box form an open set, by 4.1 (c). So a
closed neighbourhood of `K` of some width `δ > 0` consists of such settings, and it is compact;
by 3.6 the comparison of the side `L` is at most `q^L` on it at every large `L`. (ii) Take a
setting `b` of `K` and the radius `r = 1/(192 · d · L⁴)`. The disc of radius `2r` about `b` lies
under the height `π/(192 · d · L⁴)` of 3.2, so neither box of the side `L` has a null in it, and
it carries a pair of logarithms with no hypothesis (`trivialZeroFreeLogPair`). (iii) On the
closed disc of radius `r` the comparison continued off the dial, the `D` of 3.4, has modulus at
most `M = 1 + 384 · d · (B + 2) · L⁴`, where `B ≥ 0` bounds `K` from above; this is 3.4 with
the radii `r` and `2r`. On the real diameter of that disc it is the comparison itself, at most
`q^L` once `r ≤ δ`. (iv) A function differentiable on the closed unit disc, of modulus at most `M ≥ 1`
there and at most `e^(−t)` on the real diameter, has modulus at most `M · e^(−t/2)` on the disc
of radius `1/8`:

    | f(w) | ≤ M · e^(−t/2)    for |w| ≤ 1/8        (`diameter_bound`).

In the half disc that holds `w`, with `s = ±1` its sign, the function
`f(z) · exp( t · (−z² + 2·s·i·z) )` is at most `M · e^(−t)` on the half circle and on the
diameter, so it is at most that inside, by the maximum principle; at `w` the factor is at least
`e^(−t/2)`. (v) Cauchy's estimate on the circle of radius `r/8` about `b` bounds the `n`-th
derivative of `D` at `b` by `n! · M · e^(−t/2) / (r/8)ⁿ`, with `e^(−t) = q^L`; and the
derivatives of the comparison along the dial are the real parts of the derivatives of `D`
(`real_jet`). (vi) With `v = q^(1/4)`: `e^(−t/2) = v^L · v^L`, `M · v^L ≤ 1` at every large
`L`, and `(r/8)^(−1) = 1536 · d · L⁴`.

The derivatives of the comparison are differences of the derivatives of the two logarithms.
Write

    κₙ(b; N) = ∂ⁿ log Z(b; N) / ∂βⁿ        (`actionResponse`)

for the `n`-th derivative in the setting of the logarithm of the total of a box: the **response
of order `n`**. The response of order one is the mean of `S` under the wave at the setting `b`
(`hasDerivAt_log_wilsonPartition4D`), the response of order two is its variance, and the
response of order `n ≥ 1` is the cumulant of order `n` of `S`, since `log Z(b + t) − log Z(b)`
is the logarithm of the mean of `e^(t·S)`.

The responses of one box at one setting of the dial say how far from that setting its nulls
stand. Say that the responses of a box at a real setting `β₀` are **within the radius `R`**
(`HasCumulantRadius`) when for every `0 < r < R` there is a number `M ≥ 0` with

    | κₙ(β₀; N) | ≤ n! · M / rⁿ    at every order n ≥ 1.

**Proven** (`part_ne_zero_on_ball_iff_hasCumulantRadius`). For a carrier, a box `N`, a real
setting `β₀` and `R > 0`: the box has no null in the open disc of radius `R` about `β₀` if and
only if its responses at `β₀` are within the radius `R`.

The steps (`entire_ne_zero_iff_cumulantRadius`, for every function that is differentiable at
every complex number and real and positive on the real axis). Let the disc have no null. By
3.3 the total has a logarithm `g` on it, with `g(x) = log Z(x; N) − log Z(β₀; N)` on the real
diameter. The derivatives of `g` at the centre are its derivatives along the dial
(`iteratedDeriv_real_of_complex`), and from the order one on these are the responses. For
`r < R`, Cauchy's estimate on the circle of radius `r` bounds them by `n! · M / rⁿ`, with `M` a
bound of `|g|` on a closed disc of a radius between `r` and `R`. Conversely, let the responses
be within the radius `R`, and take `z` in the disc and `r` between `|z − β₀|` and `R`. The
bounds make the series `Σ_{n ≥ 1} κₙ · (w − β₀)ⁿ / n!` converge at every `w` within `r` of
`β₀`. Near `β₀` the total has no null, because it is positive at `β₀`; there its logarithm of
3.3 is the sum of its own Taylor series, whose coefficients are the same numbers, so
`Z(w; N) = Z(β₀; N) · exp( the sum of the series )` near `β₀`. Both sides are analytic on the
disc of radius `r`, so they agree on all of it; and the right side is never zero.

**Proven** (`response_eq`). For a carrier, a setting `b > 0`, a side `L ≥ 1` and every order
`n`,

    ∂ⁿA(b; L) / ∂βⁿ = 2 · κₙ(b; box of half the length) − κₙ(b; box of the full length).

**Proven** (`growing_orders`). Let `C` be a carrier and `K` a compact set of settings `b > 0`,
each of which has a cold box. Then there is a number `a > 0` such that for every side `L` from
some side on, every `b` of `K`, and every order `n` with `n · log L ≤ a · L`,

    | 2 · κₙ(b; box of half the length) − κₙ(b; box of the full length) | ≤ e^(−6·a·L).

The steps. With the `v` of `all_order_decay` put `a = −(log v)/12`. Take a side `L ≥ 1536 · d`
with `log L ≥ a`, and an order `n` with `n · log L ≤ a · L`. Then `n ≤ L`, so `n! ≤ Lⁿ`, and
`1536 · d · L⁴ ≤ L⁵`; the bound of `all_order_decay` is at most
`(L⁶)ⁿ · v^L = exp( 6·n·log L − 12·a·L ) ≤ e^(−6·a·L)`.

So on a compact stretch of cold settings the two boxes of the comparison agree, up to an error
that falls exponentially in the side, in the mean of `S`, in its variance, and in every cumulant
up to an order that grows like `L / log L`. One cold box at each setting of the stretch is the
whole hypothesis. The nulls enter through 3.2 alone: the disc of step (ii) shrinks with the box,
and no disc of a fixed size is asked to be free of nulls.

### 4.3 The ladder passes every setting that has a cold box

Let `(G, L)` be a compact connected simple Lie group with its carrier, and let
`lastColdOf G L N` be the last cold setting of the box of side `N` (2.8).

A setting at which the box of side `N ≥ 1` is cold is at or below the last cold setting of that
box (`le_lastColdOf`). The last cold setting does not fall when the side grows 32-fold or more:
`lastColdOf G L N ≤ lastColdOf G L M` for `M ≥ 32·N` (`lastColdOf_le_far`). Along the ladder
`13^m · M` of 2.9 it never falls (`lastColdOf_rung_monotone`). And a sixteenfold box reaches
strictly farther along the dial, by an amount that the side alone sets:

**Proven** (`last_cold_step`). For a compact connected simple Lie group whose carrier has
dimension `d`, and every side `N ≥ 1`,

    lastColdOf G L (16·N) ≥ lastColdOf G L N + 1 / ( 576 · √5 · d · N⁴ ).

The box of side `N` is cold at its last cold setting (`lastColdOf_mem`), which is positive
(`lastColdOf_pos`); by 4.1 (c) the box of side `16·N` is cold at the setting that lies
`1/(576 · √5 · d · N⁴)` beyond it.

One doubling already raises the last cold setting, and a slope of the comparison measures the
rise.

**Proven** (`lastColdOf_lt_double`, `exists_sublevel_slope_gt_inv_step`). For a compact
connected simple Lie group and every side `N ≥ 1`,

    lastColdOf G L N < lastColdOf G L (2·N),

and there is a setting `c`, with `lastColdOf G L N ≤ c ≤ lastColdOf G L (2·N)`, at which the
comparison of the side `N` is at most `1/75`, its slope `A′(c; N)` is positive, and

    lastColdOf G L (2·N) − lastColdOf G L N > 1 / ( 2400 · A′(c; N) ).

At its last cold setting the box of side `N` reads exactly the bar `1/80` (`lastColdOf_bar`,
2.8). A setting at which the side `N` reads at most `1/75` is at or below the last cold setting
of the side `2·N` (`sublevel_le_lastColdOf_double`), so at the last cold setting of the side
`2·N` the side `N` reads at least `1/75` (`one_div_seventy_five_le_at_lastColdOf_double`).
Between the two settings the comparison of the side `N` climbs from `1/80` to `1/75` or more,
a climb of at least `1/1200`, and at some setting of the way, where it still reads at most
`1/75`, its slope exceeds half the mean rate of that climb.

A doubling that fails is measured by the same slope, on the side that fails.

**Proven** (`failed_step_slope`). Let `C` be a carrier and `N ≥ 1`. Let `0 < x < y` be two
settings such that the box of side `N` is cold at `x` and the box of side `2·N` is not cold at
`y`. Then there is a setting `z`, with `x < z < y`, at which

    1/160 < A(z; 2·N) < 1/80        and        (y − x) · A′(z; 2·N) > 1/160.

While the comparison is at most `1/60`, the doubling law of 2.6 holds with the constant `40` in
the place of `68` (`swapDefect4D_double_le_sq_of_le_one_sixtieth`), so at `x` the side `2·N`
reads at most `40 · (1/80)² = 1/160`. At `y` it reads more than `1/80`. Take the first setting
of `[x, y]` at which the side `2·N` reads at least `1/80`, and the last setting before it at
which that side reads at most `1/160`. Between these two settings the reading stays strictly
inside the band from `1/160` to `1/80`; it climbs by at least `1/160` over a stretch no longer
than `y − x`; and at one setting `z` of the stretch its slope is the mean rate of that climb.
Nothing is asked of the way the comparison rises or falls in between. The slope `A′(z; 2·N)`
is the real part, at `z`, of the function `2 · Z_h′/Z_h − Z_f′/Z_f` whose poles 4.5 counts
(`response`, `response_eq_defectSlope`, `failed_step`). So a doubling can fail between two
settings only where, at a setting at which the doubled side reads between a half of the bar
and the bar, twice the mean of `S` in its box of half the length exceeds the mean of `S` in
its box of the full length by more than `1/(160 · (y − x))`.

**Proven** (`eventually_le_lastColdOf_of_mem_coldSet`,
`eventually_le_lastColdScheduleOf_of_mem_coldSet`). Let `b` be a setting that has a cold box.
Then `b ≤ lastColdOf G L N` for every side `N` from some side on; and for every base side
`M ≥ 1`, the last cold setting of the rung `13^m · M` is at or above `b` for every `m` from some
rung on.

Say that **cold boxes exist beyond every bound** when for every `B` there are a setting `β ≥ B`
and a side `N ≥ 1` with `A(β; N) ≤ 1/80` (`UnboundedCold`).

**Proven** (`unboundedCold_iff_tendsto_lastColdOf`,
`unboundedCold_iff_tendsto_lastColdScheduleOf`). Cold boxes exist beyond every bound if and only
if `lastColdOf G L N` tends to infinity with `N`; and, for a base side `M ≥ 1`, if and only if
the last cold settings of the rungs `13^m · M` tend to infinity with `m`.

**Proven** (`unboundedCold_iff_compact_ceiling_divergent_slopes`). For a compact connected
simple Lie group and a base side `M ≥ 1`: cold boxes exist beyond every bound if and only if,
for every ceiling `B > 0`, there are a set `J` of rungs and positive numbers `K_k`, `k ∈ J`,
such that

(i) on the side `2^k · M`, `k ∈ J`, at every setting `β` with
`lastColdOf G L (2^k · M) ≤ β ≤ B` at which the comparison of that side is at most `1/75`, the
slope is at most `K_k`: `A′(β; 2^k · M) ≤ K_k`;

(ii) the sums of `1 / (1200 · K_k)` over the `k ∈ J` below `n` grow beyond every bound with `n`.

The cold boxes beyond every bound are thereby one number for every rung: how steeply the
comparison of the side `2^k · M` climbs, in the band between the bar and `1/75`, beyond the
last cold setting of that side. Where the reciprocals of those slopes have a sum that
diverges, the last cold settings rise beyond every bound; and where they rise beyond every
bound, such slopes are there under every ceiling.

**Proven** (`unboundedCold_of_continuous_envelope_linear_slopes`). For a compact connected
simple Lie group and a base side `M ≥ 1`: if there is a continuous function `F` of the setting
such that, on every side `2^k · M`, at every setting `β ≥ lastColdOf G L (2^k · M)` at which
the comparison of that side is at most `1/75`,

    A′(β; 2^k · M) ≤ F(β) · (k + 1),

then cold boxes exist beyond every bound. The slope may grow with the setting in any
continuous way, and with the side as fast as the number of doublings.

*One-point slope at the last cold setting, forward curvature, vorticity envelopes, and scaling
controls.*

**Proven** (`swapDefect4D_le_taylor_of_curvature_forward`,
`swapDefect4D_double_le_bar_of_slope_and_curvature`,
`lastColdOf_add_le_double_of_slope_at_bar_and_curvature`,
`slope_or_curvature_large_of_failed_gain`,
`lastColdOf_dyadic_ge_of_slope_at_bar_and_curvature`,
`lastColdOf_test_ladders_ge_of_slope_at_bar_and_curvature`,
`unboundedCold_of_log_slope_at_bar_and_logSq_curvature`,
`unboundedCold_of_envelope_vorticityShift`). The slope need only be tested at the single last cold
setting of each side once the forward curvature `defectCurvature` (`2 Var_half(S) − Var_full(S)`)
is bounded ahead of it:
(i) For every compact group and continuous plaquette function, `N > 0`, `b > 0`, `δ ≥ 0`, and
`defectCurvature ≤ K` on `[b, b + δ]`,

    A(b + δ; N)  ≤  A(b; N) + A′(b; N) · δ + (K / 2) · δ² .

For any continuous unitary representation `R`, a cold box `(b, N)` with
`A′(b; N) · δ + (K/2) δ² ≤ 1/1200` makes `(b + δ, 2 N)` cold (`swapDefect4D_double_le_bar_of_slope_and_curvature`,
asking no property of the group beyond compactness). For a compact connected simple Lie group,
taking `b = lastColdOf G L N` gives `lastColdOf G L N + δ ≤ lastColdOf G L (2 N)`, and any
doubling that fails to gain `δ` forces `A′(b; N) · δ + (K/2) δ² > 1/1200`, hence either
`A′(b; N) · δ > 1/2400` or `K δ² > 1/1200` (`slope_or_curvature_large_of_failed_gain`).
Finitely many doublings accumulate additively (`lastColdOf_dyadic_ge_of_slope_at_bar_and_curvature`),
giving `b₂ + δ₂ + δ₄ ≤ b₈` and `b₃ + δ₃ ≤ b₆` on the ladders `2, 4, 8` and `3, 6`
(`lastColdOf_test_ladders_ge_of_slope_at_bar_and_curvature`).
(ii) For a base side `M > 0` and constants `c, κ > 0`, put `b_k = lastColdOf G L (2^k M)` and
`A₀ = max(2400 c, 35 κ)`. If `A′(b_k; 2^k M) ≤ c (k + 1)` at each rung `k` and
`defectCurvature ≤ κ² (k + 1)²` on `[b_k, b_k + 1 / (A₀ (k + 1))]`, then cold boxes exist beyond
every bound (`unboundedCold_of_log_slope_at_bar_and_logSq_curvature`). Equivalently, in the band
form for `M ≥ 2`, `β d / (4 c_K · dim 𝔤) · vorticityShift(β; 2^k M) ≤ F_env(β) · (k + 1)` on the
band `A ≤ 1/75` above `b_k` for any continuous envelope `F_env` gives `UnboundedCold`
(`unboundedCold_of_envelope_vorticityShift`).

**Proven** (`hasDerivAt_scaling_comparison_at_level`, `scalingModelDefect_le_bar_iff`,
`hasDerivAt_scalingModelDefect`, `hasDerivAt_scalingModelDefect_at_bar`, `hasDerivAt_twoLoopSpacing`,
`asympFreeModel_slope_at_bar_and_on_the_band`, `unboundedCold_asympFreeModel`,
`criticalModelDefect_le_bar_iff`, `criticalModel_isGreatest_cold`,
`not_unboundedCold_criticalModel`, `hasDerivAt_criticalModel_at_lastCold`,
`criticalModel_reciprocal_slopes_le`). For any scaling comparison `β ↦ f(N · a(β))` evaluated at
a level `N · a(β) = x` with `a(β) ≠ 0`, the derivative in the setting is `(x · f′(x)) · (a′(β)/a(β))`,
depending on the side only through `β`. Specialising to `scalingModelDefect a β N = (1/80) exp(1 − N a(β))`
(cold iff `N a(β) ≥ 1`) separates the two control regimes:
(i) For the two-loop spacing `a = twoLoopSpacing c₁` with `c₁ > 0` (`asympFreeModelDefect c₁`),
the slope at a box on the bar at a setting `y > 0` is `(1/80)(1/c₁ − (51/121)/y)`, stays at most
`1/(75 c₁)` across the band `N a(y) ≤ 1`, `A ≤ 1/75` independently of `N`, and cold boxes exist
beyond every bound (`unboundedCold_asympFreeModel`).
(ii) For a mass vanishing linearly at a critical setting `β_c`,
`criticalModelDefect β_c β N = scalingModelDefect (fun b ↦ max (β_c − b) 0) β N`, the last cold
setting of side `N > 0` is `β_c − 1/N`, its slope there is `N / 80`, the reciprocals of the slopes
along `2^k M` have partial sums at most `160 / M`, and no box is cold at or above `β_c`.

*What a hot end of the dial does to the bounds of the slope and of the curvature.* The
statements of the passage before this one conclude cold boxes beyond every bound from a bound
of the slope at the last cold settings and a bound of the curvature ahead of them. Read the
other way, they say what a hot end of the dial (4.6) forces. Below, `A′` is the slope and
`A″` the curvature of the comparison in the setting (`defectSlope`, `defectCurvature`).

**Proven** (`le_taylor_of_hasDerivAt_of_le`, `isGreatest_lastColdOf`,
`unboundedCold_of_log_slope_and_logSq_curvature_of_doubling`). The statements with the
curvature use two laws of the comparison and no other: the doubling at the level `1/75`, and
two derivatives in the setting.
(i) Let `f`, `f′`, `f″` be real functions and `δ ≥ 0`. If at every `x` of `[b, b + δ]` the
function `f` has the derivative `f′(x)`, the function `f′` has the derivative `f″(x)`, and
`f″(x) ≤ K`, then

    f(b + δ)  ≤  f(b) + f′(b) · δ + (K / 2) · δ² .

(ii) For a compact connected simple Lie group and a side `N ≥ 1`, `lastColdOf G L N` is the
greatest setting at which the box of side `N` is cold.
(iii) Let `A` be a real function of a setting and a side, and say that it is cold at a
setting `β` and a side `N` when `A(β; N) ≤ 1/80`. Let `A′` and `A″` be two more such
functions, `M ≥ 1` a base side and `b_k` a number for every rung `k`, such that: a reading
`A(β; N) ≤ 1/75` gives `A(β; 2·N) ≤ 1/80`, at every setting and every side; `b_k` is the
greatest setting at which `A` is cold at the side `2^k · M`; and at every setting `x ≥ b_k`
the function `β ↦ A(β; 2^k · M)` has the derivative `A′(x; 2^k · M)` and the function
`β ↦ A′(β; 2^k · M)` has the derivative `A″(x; 2^k · M)`. If, for two numbers `c, κ > 0` and
`A₀ = max(2400 c, 35 κ)`, at every rung `k`

    A′(b_k; 2^k · M)  ≤  c · (k + 1) ,
    A″(x; 2^k · M)  ≤  κ² · (k + 1)²        for  b_k ≤ x ≤ b_k + 1 / (A₀ · (k + 1)) ,

then `A` has cold boxes beyond every bound: for every `B` there are a setting `β ≥ B` and a
side `N ≥ 1` at which `A` is cold (`UnboundedCold`).

By (ii), the statement `unboundedCold_of_log_slope_at_bar_and_logSq_curvature` of the passage
before this one is (iii) at the comparison of a simple group; and
`swapDefect4D_le_taylor_of_curvature_forward` is (i) at the comparison of a compact group, at a
setting `b > 0` and a side `N ≥ 1`.

**Proven** (`not_unboundedCold_of_hotFrom`, `exists_hotFrom_iff_not_unboundedCold`,
`exists_isGreatest_cold_of_hotFrom`, `lastColdOf_lt_of_hotFrom`). Say that a function `A` of a
setting and a side is **hot from `β_c` on** (`HotFrom`) when `A(β; N) > 1/80` at every setting
`β ≥ β_c` and every side `N ≥ 1`. For the comparison of a carrier and a setting `β_c > 0`
these are the words by which 4.6 defines a hot end of the dial; here they are said of any
function and of any `β_c`. For a compact connected simple Lie group whose cold boxes do not
exist beyond every bound, (ii) of the statement of 4.4 on the setting `β_s` says that the
comparison is hot from `β_s` on.
(i) A function that is hot from some `β_c` on does not have cold boxes beyond every bound;
and a function is hot from some `β_c` on **if and only if** it does not have cold boxes
beyond every bound.
(ii) Let `A` be hot from `β_c` on, and let `N ≥ 1` be a side at which `A(β; N)` is continuous
in `β` and `A` is cold at some setting. Then there is a greatest setting `b` at which `A` is
cold at the side `N`, and `b < β_c`.
(iii) If the comparison of a compact connected simple Lie group is hot from `β_c` on, then
`lastColdOf G L N < β_c` at every side `N ≥ 1`.

**Proven** (`frequently_slope_or_curvature_gt_of_hotFrom`,
`swapDefect4D_frequently_slope_or_curvature_gt_of_hotFrom`,
`lastColdOf_frequently_slope_or_curvature_gt_of_hotFrom`,
`frequently_band_slope_gt_envelope_of_hotFrom`,
`frequently_vorticityShift_gt_envelope_of_hotFrom`). *With a hot end, the bounds fail at
infinitely many rungs.*
(i) Let `A`, `A′`, `A″`, `M` and `b_k` be as in
`unboundedCold_of_log_slope_and_logSq_curvature_of_doubling`, and let `A` be hot from some
`β_c` on. Then for all `c, κ > 0`, with `A₀ = max(2400 c, 35 κ)`, there are infinitely many
rungs `k` at which

    A′(b_k; 2^k · M)  >  c · (k + 1)
    or    A″(x; 2^k · M)  >  κ² · (k + 1)²    at some  x  of  [ b_k ,  b_k + 1 / (A₀ · (k + 1)) ] .

(ii) Let `G` be a compact group and `R` a continuous unitary representation of it, with `s`
the real part of its character, and let the comparison be hot from some `β_c` on. Then for
every base side `M ≥ 1` every side `2^k · M` has a greatest cold setting `b_k`, and (i) holds
at these settings with the slope and the curvature of the comparison. Nothing is asked of the
group beyond compactness: the statement holds for a commutative group as for a simple one.
(iii) Let `(G, L)` be a compact connected simple Lie group whose comparison is hot from some
`β_c` on, and `M ≥ 1` a base side. Then (i) holds at the last cold settings
`b_k = lastColdOf G L (2^k · M)`. And for every continuous function `F_env` of the setting
there are infinitely many rungs `k` with a setting `β ≥ b_k` at which

    A(β; 2^k · M)  ≤  1/75        and        A′(β; 2^k · M)  >  F_env(β) · (k + 1) ;

for `M ≥ 2`, at such a setting `β d / (4 c_K · dim 𝔤) · vorticityShift(β; 2^k · M)` exceeds
`F_env(β) · (k + 1)`, by the identity of 5.14.

The steps. If the two bounds of (i) held at every rung from a rung `k₀` on, the ladder of the
base side `2^{k₀} · M` would have them at every rung, with `c · (k₀ + 1)` and `κ · (k₀ + 1)`
in the places of `c` and `κ`, because `k₀ + j + 1 ≤ (k₀ + 1) · (j + 1)`. The function would
then have cold boxes beyond every bound, and a function that is hot from `β_c` on has none at
or above `β_c`. In (ii) the comparison of the side `2^k · M` is continuous in the setting and
is zero at the setting zero, so that side has a greatest cold setting, below `β_c`; it is
positive, and the comparison has its two derivatives from it on. The statement with `F_env`
is `unboundedCold_of_continuous_envelope_linear_slopes` read in the same way, with the
envelope `(k₀ + 1) · max(F_env, 0)`.

**Proven** (`lastColdOf_add_sum_gains_lt_of_hotFrom`, `lastColdOf_test_ladders_lt_of_hotFrom`).
*Finitely many doublings put every hot end above the sum of their gains.* Let `(G, L)` be a
compact connected simple Lie group, `M ≥ 1` a base side and `b_k = lastColdOf G L (2^k · M)`.
For every rung `k < n` let `δ_k ≥ 0` and `K_k` be numbers with `A″(x; 2^k · M) ≤ K_k` at
every setting `x` of `[b_k, b_k + δ_k]` and

    A′(b_k; 2^k · M) · δ_k + (K_k / 2) · δ_k²  ≤  1/1200 .

Then every `β_c` from which the comparison is hot has

    b_0 + δ_0 + … + δ_{n−1}  <  β_c .

On the ladders `2, 4, 8` and `3, 6`, with such numbers at the sides `2`, `4` and `3`, it has
`b₂ + δ₂ + δ₄ < β_c` and `b₃ + δ₃ < β_c`, the subscripts naming the sides. The steps: the
last cold setting of the side `2^n · M` is at least the left side, by
`lastColdOf_dyadic_ge_of_slope_at_bar_and_curvature` of the passage before this one, and the
last cold setting of every side is below `β_c`.

*Three functions with a hot end.* None of the three is the comparison of a lattice: each is a
function of a setting and a side, given by a formula.

**Proven** (`criticalModel_hotFrom`, `criticalModel_double_of_le_seventy_five`,
`criticalModel_eventually_slope_at_lastCold_gt`). The function `criticalModelDefect β_c` of
the passage before this one is hot from `β_c` on and has the doubling at the level `1/75`.
For every base side `M ≥ 1` and every real `c`, its slope at the last cold setting
`β_c − 1/(2^k · M)` of the side `2^k · M` exceeds `c · (k + 1)` at every rung from some rung
on.

**Proven** (`analyticControlLastCold_pos`, `analyticControlLastCold_lt_one`,
`analyticControlLastCold_pow`, `analyticControl_eq_of_nonneg`,
`analyticControl_isGreatest_lastCold`, `analyticControl_hotFrom_one`,
`hasDerivAt_analyticControl`, `deriv_analyticControl_at_lastCold_ge`,
`analyticControl_eventually_slope_at_lastCold_gt`,
`analyticControl_eventually_slope_at_lastCold_gt_envelope`,
`analyticControl_counterexample`). The function `analyticControl` is, at every setting
`β ≥ 0` and every side `N ≥ 1`,

    analyticControl(β; N)  =  ½ · log( 1 + β^{2N} ) .

It has the twelve laws that `SoftLaws` gathers, the doubling at the level `1/75` among them;
each of the twelve is a theorem of the library for the comparison of `SU(2)`. And it is
real-analytic in the setting at every `β > 0`.
(i) It is hot from the setting `1` on.
(ii) The greatest setting at which it is cold at the side `N ≥ 1` is

    b(N)  =  ( e^{1/40} − 1 )^{1/(2N)}        (`analyticControlLastCold`),

with `0 < b(N) < 1` and `b(N)^{2N} = e^{1/40} − 1`.
(iii) At every `β > 0` and every side `N ≥ 1` its derivative in the setting is
`N · β^{2N−1} / (1 + β^{2N})`, and at `b(N)` the derivative is at least `N / 41`.
(iv) So for every base side `M ≥ 1`, every real `c` and every continuous function `F_env` of
the setting, its slope at `b(2^k · M)`, at the side `2^k · M`, exceeds `c · (k + 1)` and
exceeds `F_env(b(2^k · M)) · (k + 1)` at every rung from some rung on.

The statement `analyticControl_counterexample` gathers, for every base side `M ≥ 1`: the
doubling at the level `1/75`, the twelve laws, the analyticity at every `β > 0`, (i), (ii) at
the sides `2^k · M`, two derivatives in the setting at every setting from `b(2^k · M)` on, the
slopes of (iv) against every real `c`, and the absence of cold boxes beyond every bound.

**Proven** (`hasDerivAt_flatBarModelDefect`, `hasDerivAt_flatBarModelSlope`,
`flatBarModel_double_of_le_seventy_five`, `flatBarModel_hotFrom`,
`flatBarModel_isGreatest_cold`, `flatBarModelSlope_at_lastCold`,
`flatBarModel_frequently_curvature_gt`). Put, for a real `β_c`,

    F(β; N)  =  1/80 + ( N · (β − β_c) + 1 )³        (`flatBarModelDefect`),

with the derivative `3 N · (N · (β − β_c) + 1)²` in the setting (`flatBarModelSlope`), whose
derivative is `6 N² · (N · (β − β_c) + 1)` (`flatBarModelCurvature`). This function has the
doubling at the level `1/75` and is hot from `β_c` on. The greatest setting at which it is
cold at the side `N ≥ 1` is `β_c − 1/N`, and its slope there is `0`, at every side. For every
base side `M ≥ 1` and all `c, κ > 0` there are infinitely many rungs `k` at which its second
derivative, at the side `2^k · M`, exceeds `κ² · (k + 1)²` at some setting `x` with

    β_c − 1/(2^k · M)  ≤  x  ≤  β_c − 1/(2^k · M) + 1 / ( max(2400 c, 35 κ) · (k + 1) ) .

*What these statements say, and what they do not.* Neither a hot end of the dial of a group
nor its absence is proved here: every statement above with a hot end takes it as its
hypothesis. The function `analyticControl` shows that a bound of the slope at the last cold
settings does not follow from the twelve laws together with analyticity in the setting: it
has them, and its slope at the last cold setting of the side `N` is at least `N / 41`. It
does not show that the bound fails for the comparison of a group: that comparison has laws
that the twelve do not hold, the identities of the slope of 5.14 among them. The third
function is negative at the setting `β_c − 3/N`, which the twelve laws exclude; it has the
two laws that the step uses, a hot end, and the slope `0` at every last cold setting. So, by
those two laws, a bound of the slope at the last cold settings with no bound of the
curvature ahead of them excludes no hot end; and bounds of the curvature at finitely many
doublings exclude one up to the last cold setting of the base side plus the sum of the gains,
and not beyond.

### 4.4 The first setting with no cold box

**Proven** (`carrier_first_noncold`). Let `C` be a carrier of dimension `d`, and let `β₁` be a
setting with no cold box. Then there is a setting `β_c ≤ β₁`, with `β_c > 1/(430·d)`, such that

(i) every setting below `β_c` has a cold box;

(ii) no box is cold at `β_c`: `A(β_c; N) > 1/80` for every side `N ≥ 1`;

(iii) if the box of side `N ≥ 1` is cold at a setting `b < β_c`, then
`1638400 · d · N⁴ · (β_c − b) > 1`.

The settings with no cold box form a closed set, by 4.1 (c), and none of them lies at or below
`1/(430·d)`, by 4.1 (a); `β_c` is the least of them. The wider stretch of 4.1 (c) sharpens
(iii):

**Proven** (`one_lt_of_cold_below_not_cold`). Let `C` be a carrier of dimension `d`. Let
`0 ≤ b ≤ x`, let the box of side `N ≥ 1` be cold at `b`, and let `x` have no cold box. Then

    576 · √5 · d · N⁴ · (x − b) > 1.

Otherwise 4.1 (c) would make the box of side `16·N` cold at `x`. So a box that is cold at the
distance `δ` below `β_c` has a side above `(576 · √5 · d · δ)^(−1/4)`: below `β_c` the cold
boxes grow without bound as `β_c` is approached.

Where the cold boxes stop for good, they stop at one setting, and the slopes of 4.3 are counted
on the way to it.

**Proven** (`sharp_critical_coupling_of_not_unboundedCold`). Let `(G, L)` be a compact
connected simple Lie group, let `M ≥ 1`, and suppose that cold boxes do not exist beyond every
bound. Then there is a setting `β_s > lastColdOf G L M` such that

(i) the last cold settings of the sides `2^k · M` rise strictly with `k` and tend to `β_s`;

(ii) at every setting `β ≥ β_s` every box is hot: `A(β; N) > 1/80` for every side `N ≥ 1`;

(iii) below `β_s` and as near to it as one likes there are settings `b` with
`A(b; N) ≤ 1/700` at every side `N` from some side on;

(iv) there are settings `c_k`, with `lastColdOf G L (2^k · M) ≤ c_k < β_s` and `c_k → β_s`, at
which the comparison of the side `2^k · M` is at most `1/75` and its slope is positive, and
for every `m`

    Σ_{k < m} 1 / ( 2400 · A′(c_k; 2^k · M) ) ≤ β_s − lastColdOf G L M.

By (ii) and (iii), `β_s` is the least upper bound of the settings that have a cold box. By
(iv), the reciprocals of the slopes along the way to it have a finite sum.

### 4.5 At the first setting with no cold box, the nulls arrive at every large side, in growing number

**Proven** (`all_sides_at_first_failure`). Let `C` be a carrier, and let `β_c > 0` be a setting
with no cold box below which every setting has one: the first setting with no cold box of 4.4.
Then for every `ε > 0` there is a side `L₀` such that for every side `L ≥ L₀` one of the two
boxes of the side `L` has a null within the distance `ε` of `β_c`.

The steps. Put `δ = min(β_c, ε)/5`, and take the centre `β₀ = β_c − δ` and the radii `r = 2δ`,
`R = 3δ`. Every setting of the stretch `[β₀ − r, β₀]` lies below `β_c` and has a cold box;
`0 ≤ β₀ − r`; and `β_c` lies in `(β₀, β₀ + r)`. Let `L₀` be the side of the step of 3.7 for the
setting `β₁ = β_c`. If at a side `L ≥ L₀` neither of the two boxes had a null in the open disc
of radius `R` about `β₀`, the step would make the box of side `L` cold at `β_c`. No box is cold
at `β_c`. So at every side `L ≥ L₀` one of the two boxes has a null in that disc, and the disc
lies within the distance `4δ < ε` of `β_c`.

The same holds in every disc that reaches a setting with no cold box from a stretch of cold
settings:

**Proven** (`all_sides_on_disc`). Let every setting of `[β₀ − r, β₀]` have a cold box, with
`0 ≤ β₀ − r` and `0 < r < R`, and let some setting of `(β₀, β₀ + r)` have no cold box. Then at
every side `L` from some side on, one of the two boxes of the side `L` has a null in the open
disc of radius `R` about `β₀`.

Along the doublings `2^k · M` of any base side `M ≥ 1` this is
`exists_first_noncold_with_zeros_at_all_large_sides`, which holds the first setting `β_c` and
its properties (i) to (iii) of 4.4 in the same statement
(`finite_sides_free_of_zeros_at_first_noncold`,
`exists_zero_at_all_large_sides_at_first_noncold`).

So the nulls come down to the dial at `β_c` at every large side: along the powers of two, along
the primes, along the rungs `13^m · M` of the ladder of 2.9, and along every other sequence of
sides. By 3.2 none of them is on the dial, and the nulls of the two boxes of a side `L` lie at a
height of at least `π/(192 · d · L⁴)`.

*Nulls that cancel, and nulls that survive.* Write `Z_h(z)` and `Z_f(z)` for the totals of the
box of half the length and of the box of the full length of the side `L`. On the dial the
comparison is the logarithm of the quotient `Z_h² / Z_f`. At a complex setting where `Z_h` has a
null of order `m` and `Z_f` a null of order `2m`, the quotient has neither a null nor a pole:
the two cancel. A null **survives** at a setting `z` when twice the order of vanishing of `Z_h`
at `z` differs from the order of vanishing of `Z_f` (`survives`). For a set `U` of complex
settings, `survivorCount C L U` is the number of the settings of `U` at which a null survives
at the side `L`; a setting is counted once, whatever the orders. Where neither box has a null
the count is zero (`survivorCount_eq_zero_of_no_zero`), and in a disc about a setting of the
dial it is finite (`survivors_finite`).

**Proven** (`survivors_at_first_failure`). Let `C` be a carrier and `β_c > 0` the first setting
with no cold box. For every `ε > 0` there are a number `c > 0` and a side `L₀` such that at
every side `L ≥ L₀` the number `k` of the nulls that survive within the distance `ε` of `β_c`
satisfies

    k · log L > c · L.

The surviving nulls near `β_c` are not one, and not a bounded number: their number grows at
least as `L / log L`.

The steps (`cold_of_few_survivors`, `survivors_of_not_cold`). Take `δ` and `β₀ = β_c − δ` as
above, and `ρ = 2δ`: every setting of `[β₀ − ρ, β₀]` is positive and has a cold box, `β_c` lies
in `(β₀, β₀ + ρ)`, and the disc of radius `2ρ` about `β₀` lies within `ε` of `β_c`.

1. *The slope with its poles taken out* (`strip_zeros`, `logDeriv_bound`, `regularized_ratio`,
   `wilson_regular`). Off the dial the slope of the comparison continues as
   `2 · Z_h′/Z_h − Z_f′/Z_f`, and at a setting `x > 0` of the dial it is the slope `A′(x; L)`
   (`wilson_logDeriv`). Its only singular points are simple poles at the surviving nulls. Let
   `Q(z)` be the product, over the nulls `a` that survive in the disc of radius `2ρ`, of
   `(z − a)/(4ρ)`. Then `Q` times the slope is differentiable on that disc, and on the closed
   disc of radius `ρ` its modulus is at most `M · L⁴`, with `M` the same for every side. The
   bound comes from the size of the totals alone: each is at least `1` at the centre (3.2) and
   at most `exp(p · L⁴)` on the disc of radius `6ρ` (3.1 (b)); taking out one null at least
   doubles the value at the centre without raising the bound on the rim, so the nulls of a
   total in the disc, counted with their orders, number at most a multiple of `L⁴`; and the
   factor that is left has no null, so its logarithm obeys the Borel–Carathéodory bound of 3.4.
2. *On the cold stretch.* There `|A′(y; L)| ≤ 1536 · d · L⁴ · v^L` with one `v < 1`, at every
   large side (4.2 at the order one), and `|Q(y)| ≤ 1`.
3. *Between two constants* (3.5, `exists_exponent_of_slitDisc`). At every setting `y` of
   `[β₀, β_c]`: `|Q(y)| · |A′(y; L)| ≤ K · L⁴ · w^L`, with one `w < 1`.
4. *On the dial the nulls keep their distance.* A null of either box of the side `L` is at
   least `1/(64 · d · L⁴)` from every setting of the dial (`real_sub_zero_ge`, from 3.2). So
   `|Q(y)| ≥ (1/(256 · ρ · d · L⁴))^k` (`weight_real_ge`), and
   `|A′(y; L)| ≤ K · L⁴ · w^L · (256 · ρ · d · L⁴)^k`.
5. *Along the dial from `β₀` to `β_c`.* With `A(β₀; L) ≤ q^L`, `q < 1` (3.6):
   `A(β_c; L) ≤ q^L + (β_c − β₀) · K · L⁴ · w^L · (256 · ρ · d · L⁴)^k`. Choose `w < w₂ < 1` and
   `c = log(w₂/w)/5`. If `k · log L ≤ c · L` and `L ≥ 256 · ρ · d`, the last factor is at most
   `L^(5k) ≤ (w₂/w)^L`, and the right side is at most `q^L + (β_c − β₀) · K · L⁴ · w₂^L`, which
   is below `1/80` at every large side. But no box is cold at `β_c`.

Each null on the way costs a factor `L⁴`, because on the dial a null may stand as near as
`L⁻⁴`; this is the logarithm in the count. Where the cold settings stop altogether, a path that
leaves the dial pays no such factor:

**Proven** (`linearly_many_survivors_of_bounded_cold`). Let `C` be a carrier whose settings
with a cold box are bounded above, and let `β_s` be their least upper bound. For every `ε > 0`
there are a number `κ > 0` and a side `L₀` such that at every side `L ≥ L₀` more than `κ · L`
nulls survive within the distance `ε` of `β_s`.

The steps (`cold_point_of_linearly_few_survivors`). Above `β_s` no setting has a cold box. Take
a stretch `[c − ρ, c + ρ]` of positive settings with cold boxes just below `β_s`, an interval
`[p, q]` of settings just above it, and `a ≥ ρ` with `[p, q]` within `a` of `c`, all so near
`β_s` that the disc of radius `12a` about `c` lies within `ε` of it. Let `Q` now be the product
of `(z − a′)/(24a)` over the nulls `a′` that survive in that disc.

1. *From the cold stretch to a disc* (`disc_of_diameter`, `annulus_bound`,
   `small_on_large_disc`, `rate_of_floor`). `Q` times the slope is at most `B = K · L⁴` on the
   closed disc of radius `6a` about `c`, and at most `B · v^L` on the diameter `[c − ρ, c + ρ]`.
   A function small on a diameter of a disc is small on the concentric disc of an eighth of the
   radius (`diameter_bound` of 4.2): at most `B · v₁^L` there, `v₁ = √v`. Between that disc and
   the disc of radius `6a`, the maximum principle for `f(z)/(z − c)^n` on the ring gives, on the
   closed disc of radius `3a` and for every whole number `n`, the bound
   `B · max( v₁^L · (24a/ρ)^n , 2^(−n) )`. With `n` the whole part of `λ · L`, for a suitable
   `λ > 0`, this is at most `2 · B · w₃^L` with one `w₃ < 1`.
2. *A path that keeps away from the nulls* (`split_pow`, `exists_far_interval`,
   `exists_far_point`, `zeros_finite`). For `k` real numbers and an interval of length `ℓ`
   there is a subinterval on which the product of the `k` distances is at least `(ℓ/32)^k`.
   Halve the interval; one half holds at most half of the numbers; on the middle half of that
   half the numbers of the other half are at least `ℓ/8` away; and the argument repeats, on an
   interval of length `ℓ/4`, against the numbers that are left. Choose in this way a setting
   `u` of `[c − ρ/2, c + ρ/2]` and a setting `v` of `[p, q]` against the real parts of the
   surviving nulls, and a height `τ` of `[a, 2a]` against their imaginary parts, each off the
   real or the imaginary part of every null of the two boxes in the disc; those are finitely
   many. On the three legs of the path, up from `u` to the height `τ`, across at that height,
   and down to `v`, neither box has a null, and `|Q| ≥ μ^k` with `μ = min(ρ, q − p)/(768a)`
   (`weight_ge_of_proj`). No power of the side enters.
3. *Along the path* (`ratio_along_segment`, `ratio_along_path`, `norm_ratio_real`,
   `path_step`). Along a leg of length `ℓ` on which neither box has a null and
   `|2 · Z_h′/Z_h − Z_f′/Z_f| ≤ D`, the modulus of `Z_h² / Z_f` grows by a factor of at most
   `exp(D · ℓ)`. At a setting `y ≥ 0` of the dial that modulus is `exp(A(y; L))`. The path is
   no longer than `6a`. So `A(v; L) ≤ A(u; L) + 6a · 2 · B · w₃^L / μ^k`.
4. *The count against the rate* (`pow_le_pow_const`, `rpow_log_div`). Choose `w₃ < w₄ < 1` and
   `κ > 0` with `(1/μ)^κ = w₄/w₃`. If `k ≤ κ · L`, then
   `A(v; L) ≤ g₀^L + 12 · a · K · L⁴ · w₄^L`, with `A(u; L) ≤ g₀^L`, `g₀ < 1` (3.6); the right
   side is below `1/80` at every large side, and the box of the side `L` is cold at `v`. But
   `v` lies above `β_s`.

*How the count is read.* Off the nulls of the two boxes, on a disc about a setting of the dial,

    2 · Z_h′/Z_h − Z_f′/Z_f  =  g(z) + Σ_a m_a / (z − a)        (`ratio_poles`, `wilson_poles`),

the sum over the nulls `a` that survive in the disc, with `g` differentiable on the disc and
`m_a` twice the order of `Z_h` at `a` less the order of `Z_f`. No `m_a` is zero: that is what
surviving means. On a circle that passes through no pole, the moments `∮ zⁿ · D(z) dz` of a
function `D = g + Σ mᵢ/(z − aᵢ)`, with `g` differentiable on the closed disc and the points
`aᵢ` inside, are `2πi · Σ mᵢ · aᵢⁿ` (`contourMoment`, `moment_formula`), and for `k` distinct
points with weights `mᵢ ≠ 0` the matrix of the moments of the orders `i + j`, `0 ≤ i, j < k`,
has rank exactly `k` (`hankel_rank`, `contour_rank`). So:

**Proven** (`survivor_rank`). Let a circle about a setting of the dial pass through no null of
the two boxes of the side `L`, and let `k` be the number of the nulls that survive inside it.
Then the matrix of the moments of the orders `i + j`, `0 ≤ i, j < k`, of
`2 · Z_h′/Z_h − Z_f′/Z_f` on the circle has rank exactly `k`.

The count is a rank. It is read from integrals of the slope around a circle, and no null has
to be found. The nulls that survive outside the circle add to the slope a part that is
differentiable on the closed disc, and such a part has all its moments zero.

### 4.6 Where the surviving nulls stay few, every setting has a cold box

The counts of 4.5 read the other way. In each statement below the radius and the sides may be
different at every setting `x`; the sides may be any infinite set of whole numbers, no two of
them related; no radius is asked to serve two settings; and nothing is asked of the size of any
total.

**Proven** (`every_coupling_of_sparse_survivors`). Let `C` be a carrier. Suppose that every
setting `x > 0` has a radius `ε > 0` such that for every `η > 0` there are infinitely many sides
`L` at which the number `k` of the nulls that survive within the distance `ε` of `x` satisfies
`k · log L ≤ η · L`. Then every setting of the dial has a cold box.

The steps. If some setting had no cold box, 4.4 would give a first one, `β_c > 0`. By 4.5, with
the radius `ε` that the hypothesis names at `β_c`, there is `c > 0` with `k · log L > c · L` at
every side from some side on. But with `η = c` infinitely many sides have `k · log L ≤ c · L`.

The hypothesis does not ask that the nulls keep away. It allows nulls within `ε` of `x` at
every side, any number of them where they cancel, and surviving nulls in a number that may
grow with the side, so long as it stays below every multiple of `L / log L` along some infinite
set of sides. A disc with no null at all is the case `k = 0`:

**Proven** (`every_coupling_of_arbitrary_frequent_sides`). Let `C` be a carrier. Suppose that
every setting `x > 0` has a radius `ε > 0` such that, for infinitely many sides `L`, neither of
the two boxes of the side `L` has a null within the distance `ε` of `x`. Then every setting of
the dial has a cold box.

The statement with a disc about another centre, along the doublings of a base side, is
`mem_coldSet_of_zeros_away_from_every_coupling`: if every setting `β* > 0` lies in
`(β₀, β₀ + r)` for some real centre `β₀` and radii `0 < r < R` with `0 ≤ β₀ − r`, some base side
`M ≥ 1` and some infinite set `J` of exponents, such that for every `k` in `J` neither of the
two boxes of the side `2^k · M` has a null in the open disc of radius `R` about `β₀`, then every
setting of the dial has a cold box.

For the reach of the cold boxes beyond every bound, less is asked: a count below every multiple
of the side itself.

**Proven** (`unboundedCold_of_linearly_sparse_survivors`). Let `C` be a carrier. Suppose that
every setting `x > 0` has a radius `ε > 0` such that for every `κ > 0` there are infinitely many
sides `L` at which at most `κ · L` nulls survive within the distance `ε` of `x`. Then cold boxes
exist at settings beyond every bound of the dial (`UnboundedCold`).

The steps. If the settings with a cold box were bounded above, their least upper bound `β_s`
would be positive (4.1), and by 4.5, with the radius `ε` that the hypothesis names at `β_s`,
there would be `κ > 0` with more than `κ · L` surviving nulls within `ε` of `β_s` at every side
from some side on. But infinitely many sides have at most `κ · L`.

The count is asked at few settings. Call a setting `x > 0` a **hot end** of the dial when no
setting `y ≥ x` has a cold box (`IsTerminalHotBoundary`). If the settings that have a cold box
are bounded above, their least upper bound is a hot end (`isTerminalHotBoundary_sSup`); and cold
boxes fail to exist at settings beyond every bound exactly when the dial has a hot end
(`not_unboundedCold_iff_exists_terminal`).

**Proven** (`unboundedCold_of_terminal_sparse_survivors`). Let `C` be a carrier. Suppose that
every hot end `x` of the dial has a radius `ε > 0` such that for every `κ > 0` there are
infinitely many sides `L` at which at most `κ · L` nulls survive within the distance `ε` of
`x`. Then cold boxes exist at settings beyond every bound of the dial.

A setting with a cold box at it or above it is asked nothing, and on a dial with no hot end the
hypothesis is empty.

The discs with no null can be read on the dial alone. By 4.2 a box has no null in a disc about
a real setting exactly when its responses at that setting are within the radius of the disc.

**Proven** (`unboundedCold_of_uniform_cumulant_radius`). Let `C` be a carrier. Suppose that
every setting `β* > 0` lies in `(β₀, β₀ + r)` for some real centre `β₀` and radii `0 < r < R`
with `0 ≤ β₀ − r`, some base side `M ≥ 1` and some infinite set `J` of exponents, such that for
every `k` in `J` the responses at `β₀` of both boxes of the side `2^k · M` are within the
radius `R`. Then cold boxes exist at settings beyond every bound of the dial.

The four hypotheses under which this paper obtains cold boxes beyond
every bound, each sufficient alone, are gathered in one statement for a compact connected
simple Lie group (`UnboundedColdCriterion4D`, `unboundedCold_of_criterion`): few surviving
nulls at the hot ends, as above; responses of both boxes within one radius at infinitely many
doublings of a base side about every setting, as just stated; discs with no null of either box
at infinitely many doublings
of a base side about every setting, as in `mem_coldSet_of_zeros_away_from_every_coupling`; and
slopes of the comparison on the doublings `2^k · M` of a base side that stay at or below a
continuous function of the setting times `k + 1`, as in
`unboundedCold_of_continuous_envelope_linear_slopes` (4.3).

With cold boxes beyond every bound, 4.3 gives the ladder its reach:

**Proven** (`tendsto_lastColdOf_of_linearly_sparse_survivors`,
`tendsto_lastColdScheduleOf_of_linearly_sparse_survivors`). Let `(G, L)` be a compact connected
simple Lie group whose carrier satisfies the hypothesis of
`unboundedCold_of_linearly_sparse_survivors`. Then the last cold setting `lastColdOf G L N`
tends to infinity with the side `N`, and for every base side `M ≥ 1` the last cold settings of
the ladder `13^m · M` of 2.9 tend to infinity with `m`. The same two conclusions hold under the
hypothesis of `every_coupling_of_sparse_survivors`
(`tendsto_lastColdOf_of_sparse_survivors`, `tendsto_lastColdScheduleOf_of_sparse_survivors`),
under the hypothesis of `every_coupling_of_arbitrary_frequent_sides`
(`tendsto_lastColdOf_of_zero_free_discs_at_frequent_sides`,
`tendsto_lastColdScheduleOf_of_zero_free_discs_at_frequent_sides`), and under the hypothesis
along the doublings of a base side (`tendsto_lastColdOf_of_zeros_away_from_every_coupling`,
`tendsto_lastColdScheduleOf_of_zeros_away_from_every_coupling`).

By 2.7, a cold box of side `N` at a setting gives the level bound `(13/80)/N` at that setting in
every doubling of the box. Under the hypothesis of `every_coupling_of_sparse_survivors` every
setting of the dial has such a box; under the hypothesis of
`unboundedCold_of_linearly_sparse_survivors` settings beyond every bound have one.

*One cold box above a threshold is the entire bounded-window anchor, and the coarse step gives
unbounded cold boxes.* The settings that have a cold box have no largest member: from any cold
box of side `N` at a setting `b`, enlarging to `32 N` drops the reading to at most `1/700`,
and continuity carries coldness strictly above `b` (`exists_coldCoupling_gt`).

**Proven** (`anchor_of_one_cold_box`, `coldSequence_of_one_cold_box_and_sandwich`,
`compactWindowColdGainHyp_iff_exists_coldCoupling_ge`,
`everyGroup_freeLanding_iff_one_cold_coupling`). Let `(G, L)` be a compact connected simple
Lie group with carrier of dimension `d`, and let `0 ≤ β_anchor ≤ 1/(24 d)` lie in the
entrance of 2.9.
(i) The free-landing hypothesis on the bounded crossover window `[β_anchor, β_uv]`
(`CompactWindowColdGainHyp`) holds **if and only if** some single setting `b ≥ β_uv` has a
cold box (`everyGroup_freeLanding_iff_one_cold_coupling`). Everything below the ultraviolet
threshold `β_uv` collapses to one inequality `swapDefect4D G L.carrier.wilsonPlaq β N ≤ 1/80`
at one side `N ≥ 1` and one setting `β ≥ β_uv`.
(ii) Paired with the two size conditions and the ultraviolet cold-tilt sandwich above `β_uv`,
that single cold box produces a cold sequence with summable two-loop steps on the base side
`N` (`coldSequence_of_one_cold_box_and_sandwich`).

**Proven** (`su2_unboundedCold_of_coarse_step`, `simple_unboundedCold_of_coarse_step`,
`simple_gap_along_lastCold_and_tendsto_of_coarse_step`). For every compact connected simple
Lie group with `c = 1/(24 d)` (and for `SU(2)` with `c = 241/2000`), suppose that for one
blocking ratio `b ≥ 1`, every setting `β_f ≥ c` and every large side `N ≥ 32 · 13728` admit
a coarse setting `β_c ∈ [β_f − c, β_f − c/2]` with `A(β_f; b N) ≤ A(β_c; N) + 7/720` (with no
summability asked of the losses). Then cold boxes exist beyond every bound (`UnboundedCold`),
the last cold settings of the ladder tend to infinity, and the time-slice datum of 2.9 carries
the mass gap `(13/80)/(M · a_UV)` along those diverging settings.

**Proven** (`unboundedCold_of_step_below_far_cold_couplings`,
`unboundedCold_of_coarse_step_below`, `simple_unboundedCold_of_coarse_step_below`,
`simple_gap_along_lastCold_and_tendsto_of_coarse_step_below`,
`simple_gap_along_lastCold_and_tendsto_of_relative_bounds`). The coarse setting of that step
may be any colder setting, and the loss may be `131/6300`. For every compact connected simple
Lie group with `c = 1/(24 d)`, one blocking ratio `b ≥ 1` and one shift `Δ > 0`, suppose that
every setting `β_f ≥ c` and every side `N ≥ 32 · 13728` admit a setting `β_c ∈ [0, β_f − Δ]`
with `A(β_f; b N) ≤ A(β_c; N) + 131/6300`. Then cold boxes exist beyond every bound, the last
cold settings of the ladder tend to infinity, and the time-slice datum of 2.9 carries the mass
gap `(13/80)/(M · a_UV)` along them. The walk takes the smaller box at thirty-two times a cold
side, where it reads at most `1/700` at every colder setting (`carrier_far`), and
`131/6300 = 1/45 − 1/700`. The setting at which the two boxes match is admitted; at `b = 2` it
lies below the window `[β_f − c, β_f − c/2]`.

The two inequalities of 6.2 give this step with `b = 2`, and with it the gap. Let `D_half` and
`D_full` be the factors of 6.2 for continuous block kernels `K_half ≥ 0`, `K_full` of unit
integral, from the two boxes of the side `2N` at the setting `β_f` to those of the side `N` at
a colder setting `0 ≤ β_c ≤ β_f − Δ`, both factors positive, and let `E_half`, `E_full` be
continuous energies of the configurations of the two boxes of the side `N`. If at every
setting `β_f ≥ c` and every side `N ≥ 32 · 13728` such a setting, such kernels and such
energies exist with

    log D_half ≤ κ_half + ε_half E_half,        κ_full − ε_full E_full ≤ log D_full,

    2 κ_half − κ_full + 2 ε_half ⟨E_half⟩ + ε_full ⟨E_full⟩ ≤ 131/6300,

the first mean taken with the coarse Boltzmann weight of the box `half N` at `β_f` and the
second with the wave of the box `full N` at `β_c`, then cold boxes exist beyond every bound,
the last cold settings tend to infinity, and the time-slice datum of 2.9 carries the mass gap
`(13/80)/(M · a_UV)` along them. The mass gap along diverging last cold settings is thereby two
inequalities on one block step, each on one box, with one fixed numerical budget.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_log_mean_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_relative_bounds_at_a_depth`,
`log_mean_loss_le_of_further_common_kernels`,
`integral_mul_log_le_integral_pushWeight_mul_log`, `pushWeight_mul_pos`). The hypothesis may be
asked after any further common block steps, in the one-sided form of 6.2, with the energies and
the means of the coarser boxes. Let `K_half`, `K_full` be continuous block kernels of unit
integral from the two boxes of the side `2N` to those of the side `N`, and `Q_half`, `Q_full`
continuous further kernels of unit integral onto coarser boxes of any shape, `Q_full ≥ 0`. On
each coarser box let `P` be the wave of the side `2N` at `β_f` carried through both kernels, `C`
the wave of the side `N` at `β_c` carried through the further kernel, and `ρ` their ratio,
`P = C · ρ`, with `ρ_full > 0` continuous. If at every setting `β_f ≥ c` and every side
`N ≥ 32 · 13728` such a setting `0 ≤ β_c ≤ β_f − Δ`, such kernels and such ratios exist with

    2 log ⟨ρ_half⟩ − ⟨log ρ_full⟩ ≤ 131/6300,

both means taken with `C`, then cold boxes exist beyond every bound, the last cold settings
tend to infinity, and the time-slice datum of 2.9 carries the mass gap `(13/80)/(M · a_UV)`
along them. No sign of `K_half`, `K_full`, `Q_half` or `ρ_half` is asked. The same three
conclusions follow from two inequalities between the weights of the coarser boxes,

    P_half ≤ e^{κ_half + ε_half E_half} · C_half,        e^{κ_full − ε_full E_full} · C_full ≤ P_full,

    2 κ_half − κ_full + 2 log ⟨e^{ε_half E_half}⟩ + ε_full ⟨E_full⟩ ≤ 131/6300,

with continuous energies `E_half`, `E_full` of the coarser boxes and both means taken with `C`.
At one bare block step the budget of the statement before is at least this one-sided loss (6.2).

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_centred_relative_bounds_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_centred_variance_at_a_depth`,
`comparison_step_le_of_relative_bounds_and_centred_exp_moment`,
`comparison_step_le_of_relative_bounds_and_centred_variance`, `log_mean_exp_centred_le`,
`exp_le_one_add_add_sq_mul_exp_abs`). The energy of the half box may be read from its mean, and
then the half box enters the budget through a constant and a variance. Let `m_half = ⟨E_half⟩`
be the mean of `E_half` under `C_half`. With the first inequality written

    P_half ≤ e^{κ_half + ε_half (E_half − m_half)} · C_half,

its constant `κ_half` is the constant of the inequality before plus `ε_half ⟨E_half⟩`, and the
three conclusions follow from

    2 κ_half − κ_full + 2 log ⟨e^{ε_half (E_half − m_half)}⟩ + ε_full ⟨E_full⟩ ≤ 131/6300.

The mean that stays is of the second order. For a weight `C ≥ 0`, a function `E` with the
mean `m` under `C` and `|E − m| ≤ c`, and every real `ε`,

    log ⟨e^{ε (E − m)}⟩  ≤  ε² · e^{|ε| c} · ⟨(E − m)²⟩,

from `e^x ≤ 1 + x + x² e^{|x|}` at every real `x`. So with `Q_half ≥ 0` and
`|E_half − m_half| ≤ c_half` the three conclusions follow from

    2 κ_half − κ_full + 2 ε_half² e^{|ε_half| c_half} ⟨(E_half − m_half)²⟩ + ε_full ⟨E_full⟩ ≤ 131/6300:

beyond its constant, the half box costs at most `2 ε_half² e^{|ε_half| c_half}` times the
variance of its energy.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_doubly_centred_relative_bounds_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_doubly_centred_variance_at_a_depth`,
`comparison_step_le_of_doubly_centred_relative_bounds`,
`comparison_step_le_of_doubly_centred_relative_bounds_and_variance`). The full box may be read
from its mean too, and then no term of the budget carries `ε_full`. Let `m_full = ⟨E_full⟩` be
the mean of `E_full` under `C_full`. With the second inequality written

    e^{κ_full − ε_full (E_full − m_full)} · C_full ≤ P_full,

the three conclusions follow from

    2 κ_half − κ_full + 2 log ⟨e^{ε_half (E_half − m_half)}⟩ ≤ 131/6300,

and, with `Q_half ≥ 0` and `|E_half − m_half| ≤ c_half`, from

    2 κ_half − κ_full + 2 ε_half² e^{|ε_half| c_half} ⟨(E_half − m_half)²⟩ ≤ 131/6300.

The first-order part of the loss is then `2 κ_half − κ_full` alone. It is twice the mean of the
logarithm of the ratio on the half box minus its mean on the full box when the two inequalities
are equalities, and it carries any gap between the two constants otherwise.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_doubly_centred_tiltVar_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_doubly_centred_range_at_a_depth`,
`comparison_step_le_of_doubly_centred_relative_bounds_and_tiltVar`,
`comparison_step_le_of_doubly_centred_relative_bounds_and_range`,
`log_mean_exp_centred_le_of_tiltVar`, `log_mean_exp_centred_le_half_sq`, `log_tiltMom_zero_le`,
`le_taylor_two_of_deriv2_le`). *Beyond its constant the half box costs `ε_half²` times a
variance along the tilt: no supremum stands in an exponent.* For a continuous weight `C ≥ 0` of
positive total on the configurations of a box and a continuous `X`, write `⟨·⟩_t` for the mean
with the weight `C e^{tX}` (`tiltMom`, `tiltMom_zero_pos`, `continuous_tiltMom_integrand`). The
derivative in `t` of the total of `X^k C e^{tX}` is the total of `X^{k+1} C e^{tX}`
(`hasDerivAt_tiltMom`), so the logarithm of the total of `C e^{tX}` has the derivative `⟨X⟩_t`
(`hasDerivAt_log_tiltMom_zero`), and `⟨X⟩_t` has the derivative

    Var_t(X)  =  ⟨X²⟩_t − ⟨X⟩_t²,

the variance of `X` under `C e^{tX}` (`tiltVar`, `hasDerivAt_tiltMean`, `var_form`). The
variance of `X − m` under `C e^{t (X − m)}` is `Var_t(X)` for every real `m`
(`tiltVar_sub_const`, `var_shift_real`), and `Var_t(X) ≤ c²` at every `t` where `|X| ≤ c`
(`tiltVar_le_sq_of_abs_le`). A function whose second derivative is at most `v` between `0` and
`ε` is at `ε` at most its value at `0` plus `ε` times its slope at `0` plus `v ε²/2`, for `ε`
of either sign. So for a continuous `E` with the mean `m` under `C` and every real `ε`,

    log ⟨e^{ε (E − m)}⟩  ≤  v ε² / 2,

the mean taken with `C`, where `v` bounds the variance of `E − m` under `C e^{t (E − m)}` for
every `t` between `0` and `ε`; and

    log ⟨e^{ε (E − m)}⟩  ≤  c² ε² / 2        where |E − m| ≤ c.

With the two inequalities of the statement before, `Q_half ≥ 0` and the two means, the three
conclusions follow from

    2 κ_half − κ_full + ε_half² · v ≤ 131/6300,

`v` a bound of the variance of `E_half − m_half` under `C_half e^{t (E_half − m_half)}` for
every `t` between `0` and `ε_half`, and from

    2 κ_half − κ_full + ε_half² c_half² ≤ 131/6300        where |E_half − m_half| ≤ c_half.

For an energy that is a sum over `n` places of terms bounded by `c₁`, `2 n c₁` bounds
`|E_half − m_half|`: the factor `e^{|ε_half| c_half}` of the statement before is then
`e^{2 |ε_half| n c₁}`, the term through the range is `4 ε_half² n² c₁²`, and a variance along
the tilt of at most `n` times a constant costs `ε_half² n` times that constant.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_tilt_mean_shift_at_a_depth`,
`comparison_step_le_of_envelopes_and_tilt_mean_shift`,
`comparison_step_le_of_envelopes_slope_and_curvature`,
`comparison_step_le_of_envelopes_and_two_exp_means`,
`comparison_step_le_of_weight_bounds_and_two_exp_means`,
`two_log_tiltMom_sub_le_of_meanShift`, `two_log_tiltMom_sub_le_of_curvature`). *With the
exponential mean kept on the full box too, the budget is the two constants and the shift of
the mean of the energy between the two tilted boxes: it has no second-order term.* Write the
two inequalities with one sign,

    P_half ≤ e^{κ_half + E_half} · C_half,        e^{κ_full + E_full} · C_full ≤ P_full,

with `Q_full ≥ 0`. Then

    A(β_f; 2N) ≤ A(β_c; N) + 2 κ_half − κ_full + 2 log ⟨e^{E_half}⟩ − log ⟨e^{E_full}⟩,

the two means with `C_half` and with `C_full`: the total of the full box is bounded below
through the exponential mean itself, where the statements before take its tangent at the mean.
For a weight `C` and an energy `E` write `⟨E⟩_t` for the mean of `E` with the weight `C e^{tE}`
(`tiltMean`; at `t = 0` it is the mean with `C`, `tiltMean_zero`, `tiltMom_zero_at_zero`,
`tiltMom_zero_at_one`). The logarithm of the total of `C e^{tE}` has the derivative `⟨E⟩_t`,
and `⟨E⟩_t` has the derivative `Var_t(E) ≥ 0`, so it does not fall as `t` rises
(`log_tiltMom_zero_hasDerivAt`, `tiltMean_hasDerivAt`, `tiltVar_nonneg`, `tiltMean_mono`). The
difference of the two logarithms above is therefore the integral over `[0, 1]` of

    2 ⟨E_half⟩_t − ⟨E_full⟩_t,

the shift of the mean of the energy between the two tilted boxes, and a function whose
derivative is at most `σ` on `[0, 1]` rises by at most `σ` from `0` to `1`
(`sub_le_of_deriv_le_on_unit`). So, with `Q_half ≥ 0` too, the three conclusions follow from

    2 ⟨E_half⟩_t − ⟨E_full⟩_t ≤ σ   for every t of [0, 1],        2 κ_half − κ_full + σ ≤ 131/6300,

and the step holds with the budget

    2 κ_half − κ_full + σ₀ + w/2,

where `2 ⟨E_half⟩_0 − ⟨E_full⟩_0 ≤ σ₀` and `2 Var_t(E_half) − Var_t(E_full) ≤ w` on `[0, 1]`:
the variances of the two boxes enter as a difference. For energies that are sums of the same
terms on the two boxes, the full box holding each term of the half box twice, the shift is the
sum over the terms of the differences of their means between the two tilted boxes.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_stapled_slope_and_curvature_below`,
`simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_below`,
`simple_gap_along_lastCold_and_tendsto_of_blocked_slope_and_curvature_below`,
`swapDefect4D_blocked_le_of_firstWeight_and_curvature`, `logPairDefect_tilt_le_of_curvature`,
`hasDerivAt_tiltPairSlope`). For the stapled kernel the budget is a difference of two means plus
half of a difference of two variances, with no bound at single configurations. Let `R_half` and
`R_full` be the logarithms of the factors `D_half`, `D_full` of 6.2 for one stapled block step
from the side `2N` at `β_f` to the side `N` at a colder setting `β_c` (`remHalf`, `remFull`),
and tilt the wave of each box at `β_c` by `e^{τ R}`, `0 ≤ τ ≤ 1`. If at every setting `β_f ≥ c`
and every side `N ≥ 32 · 13728` there are a setting `0 ≤ β_c ≤ β_f − Δ`, a sharpness of the kernel
and a number `κ`, of either sign, with

    2 Var_τ(R_half) − Var_τ(R_full) ≤ κ   (0 ≤ τ ≤ 1),        2 ⟨R_half⟩ − ⟨R_full⟩ + κ/2 ≤ 131/6300,

the two means taken with the wave at `β_c` and the variances with the tilted waves, then cold
boxes exist beyond every bound, the last cold settings tend to infinity, and the time-slice
datum of 2.9 carries the mass gap `(13/80)/(M · a_UV)` along them. Here the constants of the
two inequalities before are the means of the logarithms themselves, each box is read from its
own mean, and the full box enters the second order with the opposite sign: the comparison of
the side `2N` at `β_f` is at most the one of the side `N` at `β_c` plus the slope at tilt zero
plus half of a bound of the curvature (6.11, `swapDefect4D_le_of_tiltZeroSlopeBound`). No sum of
the losses over the steps is asked. The same holds after any numbers of stapled block steps on
the two sides, compared on one coarser side `M′` with `2^{n₀} M′ = N` and `2^{n₁} M′ = 2N`: the
slope at the first blocked weight plus half of a bound of the curvature of the tilt between the
two blocked weights is asked to be at most `131/6300` (`pairTiltSlopeAt`, `pairCurvatureAt`).
For every pair of log-weights on the two boxes and a direction on each, the curvature
`2 Var_τ(R_half) − Var_τ(R_full)` is the derivative of the slope `2 ⟨R_half⟩_τ − ⟨R_full⟩_τ`, and
a bound `κ` of it on `[0, 1]` bounds the whole tilt by the slope at zero plus `κ/2`.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_slice_terms`,
`simple_unboundedCold_of_doubled_step_below`, `comparison_step_le_of_slice_terms`,
`comparison_step_le_of_energy_bounds`, `boxFull4D_two_mul_eq_cons4`,
`exp_sub_one_le_one_div_seven_thousand`). *Where the two energies are sums of terms of single
slices, the first-order part of the loss is paid by the comparison of the colder box.* Take
the colder box at the side `2N`: let `W` be the weight of the wave at `β_c` on its box of half
the length and on its box of the full length, and let `P_half`, `P_full` be functions on these
two boxes with the totals of the two boxes of the side `4N` at `β_f`. If

    P_half ≤ e^{κ_half + E_half} · W,        e^{κ_full + E_full} · W ≤ P_full

at every configuration, with continuous energies `E_half`, `E_full`, then

    A(β_f; 4N) ≤ A(β_c; 2N) + 2 κ_half − κ_full + 2 log ⟨e^{E_half − ⟨E_half⟩}⟩ + ( 2 ⟨E_half⟩ − ⟨E_full⟩ ),

the means taken with the wave at `β_c`, each in its own box: a part of the second order on the
box of half the length, and a part of the first order, a difference of two means. Let now
`E_half = Σ_i o_i` be a sum of finitely many functions of single slices, each continuous,
unchanged by the re-basings of its slice, with `0 ≤ o_i ≤ c_i`, read at one slice of the box
of half the length; and let `E_full` be the sum of the same functions, each read at two slices
of the box of the full length. By the statement of 6.7 on the mean of a function of one slice,

    2 ⟨E_half⟩ − ⟨E_full⟩  ≤  2 · (Σ_i c_i) · (e^{A(β_c; 2N)} − 1),

so that

    A(β_f; 4N) ≤ A(β_c; 2N) + 2 κ_half − κ_full + 2 log ⟨e^{E_half − ⟨E_half⟩}⟩ + 2 (Σ_i c_i)(e^{A(β_c; 2N)} − 1).

On the walk the box of the side `N` reads at most `1/700` at every colder setting, so by the
doubling of 2.5 the box of the side `2N` reads at most `68/700² = 68/490000` there, and
`e^{68/490000} − 1 ≤ 1/7000`. Hence: if at every setting `β_f ≥ c` and every side
`N ≥ 32 · 13728` there are a setting `0 ≤ β_c ≤ β_f − Δ` and such `P_half`, `P_full`, slice terms
and constants with

    2 κ_half − κ_full + 2 log ⟨e^{E_half − ⟨E_half⟩}⟩ + (Σ_i c_i)/3500  ≤  1/50,

then cold boxes exist beyond every bound, the last cold settings tend to infinity, and the
time-slice datum of 2.9 carries the mass gap `(13/80)/(M · a_UV)` along them. No mean of an
energy stands in this budget: the first-order part costs the sum of the suprema of the slice
terms divided by `3500`, and `68/490000 + 1/50 ≤ 1/45`; with its other terms at zero the
budget admits a sum of the suprema of `70`. The walk is the one above at the ratio four: cold
boxes exist beyond every bound if at every `β_f ≥ c` and every `N ≥ 32 · 13728` some
`0 ≤ β_c ≤ β_f − Δ` has the box of the side `4N` at `β_f` at most `1/45` whenever the box of the
side `2N` at `β_c` is at most `68/490000`.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_sliceTermStep_at_a_depth`,
`simple_unboundedCold_of_deep_step_below`, `unboundedCold_of_step_below_deep_cold_couplings`,
`swapDefect4D_deep`, `swapDefect4D_le_of_sliceTermStep`, `SliceTermStep`, `deepBar`). *Asked at
a depth of the colder box, the step from slice terms has no cap on the sum of their suprema.*
On the walk the box of the side `N` reads at most `1/700` at every colder setting, and the
doubling of 2.5 taken `j` times gives the box of the side `2^j N` at most

    δ(j) = (68/700)^{2^j} / 68,

with `δ(0) = 1/700`, `δ(1) = 68/490000`, `δ(4) < 10⁻¹⁸`, `δ(6) < 10⁻⁶⁶` (`deepBar_zero`,
`deepBar_one`, `deepBar_four_lt`, `deepBar_six_lt`; `deepBar_pos`, `deepBar_le`,
`deepBar_succ`). Let `J` be any function of the side, and write `K = 2^{J(N)} N`. If at every
setting `β_f ≥ c` and every side `N ≥ 32 · 13728` there is a setting `0 ≤ β_c ≤ β_f − Δ` for which
the box of the side `4K` at `β_f` reads at most `1/45` whenever the box of the side `2K` at
`β_c` reads at most `δ(J(N) + 1)`, then cold boxes exist beyond every bound: the walk passes
from the side `N` to sixteen times the side `4K` (`deepSide`, `le_deepSide`). With the two
inequalities of the statement before at the side `2K`,

    P_half ≤ e^{κ_half + E_half} · W,        e^{κ_full + E_full} · W ≤ P_full,

`E_half` a sum of slice terms with `0 ≤ o_i ≤ c_i` and `E_full` the same terms at two slices
each, the three conclusions (cold boxes beyond every bound, last cold settings that tend to
infinity, the mass gap `(13/80)/(M · a_UV)` of the time-slice datum along them) follow from

    2 κ_half − κ_full + 2 log ⟨e^{E_half − ⟨E_half⟩}⟩ + ( 4 · Σ_i c_i + 1 ) · δ(J(N) + 1)  ≤  1/45

(`e^x − 1 ≤ 2x` on `[0, 1/2]`, `exp_sub_one_le_two_mul`). The sum of the suprema enters only
times `δ(J(N) + 1)`: at the depth `J = 5` a sum of `10⁶³` costs less than `1/200`, and a sum
that grows like a power of the side is paid by a depth of the order of the logarithm of the
logarithm of the side. The budget then asks of the two inequalities their constants and the
second-order part on the box of half the length.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_where_cold_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_at_a_depth`,
`comparison_step_le_of_twoSlice_terms`, `swapDefect4D_le_of_twoSliceTermStep`,
`TwoSliceTermStep`, `box_twoSliceFn_family_mean_shift_of_le`,
`simple_unboundedCold_of_two_deep_step_below`,
`unboundedCold_of_step_below_two_deep_cold_couplings`). *The step holds for energies that are
sums of terms on two slices, of either sign; their first-order part is paid by the reading of
the colder box of half the side, and at a depth it has no cap.* Let the energies of the two
inequalities at the side `2K` be sums of terms on two slices: `E_half` is the sum over `i` of
`Φ_i` read at a place of the half box, and `E_full` the sum of the same terms at two places of
the full box each, where each `Φ_i` is a continuous function of the configurations of two
slices, unchanged by the re-basings of each, with `|Φ_i| ≤ C_i`, read at a slice and at the
slice `n_i + 1 ≤ K` stops later (`pairAt`). No sign of the terms is asked. With

    P_half ≤ e^{κ_half + E_half} · W,        e^{κ_full + E_full} · W ≤ P_full

at every configuration, `W` the weight of the wave at the colder setting `y ≥ 0`, the hotter
setting `y′ ≥ 0`, and `a ≤ 1/40` a bound of the reading `A(y; K)` of the box of half the side,

    A(y′; 4K) ≤ A(y; 2K) + 2 κ_half − κ_full + 2 log ⟨e^{E_half − ⟨E_half⟩}⟩ + 6 · (Σ_i C_i) · ( e^{43 a} − 1 )

(`comparison_step_le_of_twoSlice_terms`, from the split of the loss of the statement on slice
terms, `comparison_step_le_of_energy_bounds`). The last term bounds the first-order part
`2 ⟨E_half⟩ − ⟨E_full⟩`: by the statement of 6.7 on the mean of a function of two slices, the
sum over the terms of the two means on the full box less twice the mean on the half box is at
most `6 · (Σ_i C_i) · (e^{43 a} − 1)` in absolute value
(`box_twoSliceFn_family_mean_shift_of_le`, from `wilson_twoSliceFn_family_mean_shift` and
`q0_4d_le_mul`). For slice terms the first-order part is paid by the comparison of the pair of
boxes itself; for terms on two slices it is paid by the reading of the box of half the side,
which the walk holds as well.

On the walk, at every colder setting the box of the side `N` reads at most `1/700`, so the box
of the side `K = 2^{J(N)} N` reads at most `δ(J(N))` and the box of the side `2K` at most
`δ(J(N) + 1)` (`swapDefect4D_deep`), and the step of the walk may assume both readings
(`unboundedCold_of_step_below_two_deep_cold_couplings`,
`simple_unboundedCold_of_two_deep_step_below`; the walk of the statement before gave its step
the second reading alone). Since `e^{43 a} − 1 ≤ 86 a` for `0 ≤ a ≤ 1/86`
(`exp_fortythree_mul_sub_one_le`), the three conclusions (cold boxes beyond every bound, last
cold settings that tend to infinity, the mass gap `(13/80)/(M · a_UV)` of the time-slice datum
along them) follow if at every setting `β_f ≥ c` and every side `N ≥ 32 · 13728` some setting
`0 ≤ β_c ≤ β_f − Δ` has the two inequalities at the side `2K` with

    2 κ_half − κ_full + 2 log ⟨e^{E_half − ⟨E_half⟩}⟩ + 516 · (Σ_i C_i) · δ(J(N)) + δ(J(N) + 1)  ≤  1/45

(`simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_at_a_depth`; the data and the
budget as one statement, `TwoSliceTermStep`, with `swapDefect4D_le_of_twoSliceTermStep`). The
inequalities are asked only where the boxes of the sides `K` and `2K` at `β_c` read at most
`δ(J(N))` and `δ(J(N) + 1)`
(`simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_where_cold_at_a_depth`). The sum of
the suprema enters only times `δ(J(N)) = (68/700)^{2^{J(N)}} / 68`: at the depth `J = 6` a sum
of `10⁶⁰` costs less than `10⁻³`. The second-order part, `2 log ⟨e^{E_half − ⟨E_half⟩}⟩`, stands
in the budget as it does for slice terms.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_slice_potential_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_slice_potential`,
`comparison_step_le_of_slice_potential_of_cold`, `comparison_step_mul_law_of_slice_potential`,
`comparison_step_le_of_slice_potential`, `one_sub_exp_neg_sliceTiltDefect_le`,
`mul_exp_neg_le_one_sub_exp_neg_sliceTiltDefect`, `abs_sliceTiltSlope_le`,
`tilted_slice_shift_abs_le`, `one_sub_exp_neg_le_mul_exp_of_deriv_le`). *Where the energy is one
function of a slice read at every slice, the step has no second-order part: the loss is a
factor on `1 − e^{−A}`.* Let `o` be a continuous function of one slice, unchanged by the
re-basings of its slice, with `0 ≤ o ≤ c_o`, and let `E` be the sum of its readings at every
slice of a box. Add `τ E` to the action of the wave at a setting `β ≥ 0`, on the box of half
the length and on the box of the full length over one slice, the half length `L` even, and let
`D(τ)` be the comparison of the two tilted boxes: twice the logarithm of the total of the first
less the logarithm of the total of the second. `D(0)` is the comparison of the wave itself. At
every `τ` the means of `o` at a slice of the full box and at a slice of the half box, each
under its tilted weight, differ by at most `c_o (e^{D(τ)} − 1)`: the tilted weights have the
transfer matrix of 6.7 with the multiplier `e^{τ o}` at the slice, of the same Gram form, and
the statement of 6.7 on the mean of a function of one slice holds for it with the comparison
of the tilted boxes on its right side. The derivative of `D` is twice the tilted mean of `E` on
the half box less its tilted mean on the full box, so

    |D′(τ)|  ≤  2 L c_o · (e^{D(τ)} − 1),

and a function with `f′ ≤ K (e^f − 1)` on `[0, T]` has `1 − e^{−f(T)} ≤ (1 − e^{−f(0)}) e^{KT}`.
Hence, for `T ≥ 0`,

    (1 − e^{−D(0)}) · e^{−2 L c_o T}  ≤  1 − e^{−D(T)}  ≤  (1 − e^{−D(0)}) · e^{2 L c_o T}.

Take the colder box at the side `2N`, with `P_half`, `P_full` of the totals of the two boxes of
the side `4N` at `β_f` and

    P_half ≤ e^{κ_half + E} · W,        e^{κ_full + E} · W ≤ P_full

at every configuration, `E` the sum of `o` over every slice of each box and `W` the weight of
the wave at `β_c`. Then `A(β_f; 4N) ≤ 2 κ_half − κ_full + D(1)`, and

    1 − e^{−( A(β_f; 4N) − (2 κ_half − κ_full) )}  ≤  ( 1 − e^{−A(β_c; 2N)} ) · e^{2 (2N) c_o};

if `A(β_c; 2N) ≤ a` and `a e^{2 (2N) c_o} ≤ 1/2`, then

    A(β_f; 4N)  ≤  2 κ_half − κ_full + 2 a e^{2 (2N) c_o}.

No mean and no variance of `E` stands in these bounds, and `2 (2N) c_o` is twice the supremum
of `E` on the box of half the length. So: if at every setting `β_f ≥ c` and every side
`N ≥ 32 · 13728` there are a setting `0 ≤ β_c ≤ β_f − Δ` and such `P_half`, `P_full`, `o` and
constants with

    (68/490000) · e^{2 (2N) c_o} ≤ 1/2,        2 κ_half − κ_full + 2 · (68/490000) · e^{2 (2N) c_o} ≤ 1/45,

then cold boxes exist beyond every bound, the last cold settings tend to infinity, and the
time-slice datum of 2.9 carries the mass gap `(13/80)/(M · a_UV)` along them. At a depth, with
`J` any function of the side, `K = 2^{J(N)} N`, the two inequalities at the side `2K` and
`δ(J(N) + 1)` in the place of `68/490000`, the same three conclusions follow from

    δ(J(N)+1) · e^{2 (2K) c_o} ≤ 1/2,        2 κ_half − κ_full + 2 δ(J(N)+1) · e^{2 (2K) c_o} ≤ 1/45.

The first of these holds when `2 (2K) c_o ≤ 2^{J(N)+1} log(700/68) + log 34`, that is for
`c_o ≤ 1.165/N` at every depth: the supremum of `E` on the box of half the length may then be
`2.33 · 2^{J(N)}`.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_deep_step_below`,
`simple_gap_along_lastCold_and_tendsto_of_effShift_and_curvature_where_cold_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_where_cold_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_sliceTermStep_where_cold_at_a_depth`,
`swapDefect4D_le_of_effShift_and_curvature`, `tiltSlope_zero_eq_effShift_sub`, `effShift`).
*In the slope at tilt zero of the stapled step the part of the wave's own action is paid at a
depth, and each budget is asked only where the colder box is deep cold.* For one stapled block
step from the side `2L` at `β_f` to the side `L` at `β_c`, the logarithm of the factor of 6.2 is

    R = log P − β_c S,

`P` the coarse Boltzmann weight of the step and `S` the sum of the readings of the squares:
`β_c S` is the action of the wave at `β_c` (`polymerRem_stapled_eq`,
`ymExpect4D_polymerRem_stapled`, `continuous_coarseEffAction_stapled`,
`continuous_wilsonAction4D_eff`). With the means taken with the wave at `β_c`, each in its own
box, the slope at tilt zero is therefore

    2 ⟨R_half⟩ − ⟨R_full⟩  =  ( 2 ⟨log P_half⟩ − ⟨log P_full⟩ )  −  β_c · A′(β_c; L),

for every continuous reading of a square, every sharpness of the kernel and all settings: the
shift of the mean of the coarse effective action between the two boxes, less `β_c` times the
slope of 4.1 of the wave's own comparison. At the side `L = 2N` and `β_c > 0` the two bounds of
6.7 hold that second part between two multiples of `e^A − 1`
(`tiltSlope_zero_le_effShift_add`, `effShift_sub_le_tiltSlope_zero`), and with a bound `κ` of
the curvature `2 Var_τ(R_half) − Var_τ(R_full)` on `[0, 1]`

    A(β_f; 4N)  ≤  A(β_c; 2N) + ( 2 ⟨log P_half⟩ − ⟨log P_full⟩ )
                   + β_c · 4N (2d+1) n₁ · ( e^{A(β_c; 2N)} − 1 ) + κ/2,

`n₁` the number of squares of one layer of the slice. On the walk at a depth, with
`K = 2^{J(N)} N`, the three conclusions (cold boxes beyond every bound, last cold settings that
tend to infinity, the mass gap `(13/80)/(M · a_UV)` of the time-slice datum along them) follow
if at every setting `β_f ≥ c` and every side `N ≥ 32 · 13728` there is a setting
`0 < β_c ≤ β_f − Δ` such that, whenever the box of the side `2K` at `β_c` reads at most
`δ(J(N) + 1)`, a sharpness and a bound `κ` of the curvature exist with

    2 ⟨log P_half⟩ − ⟨log P_full⟩ + κ/2 + ( 8 β_c K (2d+1) n₁ + 1 ) · δ(J(N) + 1)  ≤  1/45,

the step being the one from the side `4K` at `β_f` to the side `2K` at `β_c`. Here
`n₁ = 384 K³`, so the term paid at the depth is `3072 (2d+1) β_c K⁴ · δ(J(N) + 1)`: for
`d = 2`, at `N = 32 · 13728` and the depth five it is below `6 · 10⁻³⁴ β_c`, and at any side it
is below `1/1000` once `2.33 · 2^{J(N)+1} ≥ 4 log K + log β_c + 12.4`. The same premise on the
colder box stands in front of the step from slice terms and of the bound at tilt zero with
the loss `1/45 − δ(J(N) + 1)`: each asks its inequalities only at the pairs of a setting and a
side where the colder box reads at most `δ(J(N) + 1)`, and the walk form itself gives the
three conclusions.

**Proven** (`tiltSlope_zero_le_of_twoSlice_sandwich`,
`swapDefect4D_le_of_twoSlice_sandwich_and_curvature`, `StapledTwoSliceSandwich`,
`swapDefect4D_le_of_stapledTwoSliceSandwich`,
`simple_gap_along_lastCold_and_tendsto_of_stapledTwoSliceSandwich_where_cold_at_a_depth`).
*Where the factor of the stapled step lies between two exponentials of sums of terms on two
slices, the slope at tilt zero is paid by the reading of the colder box of half the side, and
the second-order part is half the curvature of the tilt.* Let `R_half`, `R_full` be the
logarithms of the factor of 6.2 of one stapled block step from the side `4N` at `β_f ≥ 0` to
the side `2N` at `β_c ≥ 0`, on the coarse half box and on the coarse full box, and suppose that
at every configuration

    R_half ≤ κ_half + E_half,        κ_full + E_full ≤ R_full,

with `E_half` the sum of terms `Φ_i` on two slices read at one place of the half box and
`E_full` the sum of the same terms at two places of the full box each, `|Φ_i| ≤ C_i`, the two
slices `n_i + 1 ≤ N` stops apart, as in the statement on terms on two slices above. These are
the two inequalities of that statement in logarithms. Then the slope at tilt zero has

    2 ⟨R_half⟩ − ⟨R_full⟩  ≤  2 κ_half − κ_full + 6 · (Σ_i C_i) · ( e^{43 r} − 1 ),

`r ≤ 1/40` a bound of the reading `A(β_c; N)` of the box of half the side
(`tiltSlope_zero_le_of_twoSlice_sandwich`): the means of the two remainders lie on the two
sides of the means of the energies, and the difference of those is the first-order part of
the statement on terms on two slices (`continuous_polymerRem_stapled`; the coarse boxes are
read as the tori with `2N` and `4N` stops over the slice `(4N, 4N, 4N)`,
`ymExpect4D_polymerRem_stapled_congr_coarse`). With a bound `w` of the curvature
`2 Var_τ(R_half) − Var_τ(R_full)` on `[0, 1]`,

    A(β_f; 4N)  ≤  A(β_c; 2N) + 2 κ_half − κ_full + 6 · (Σ_i C_i) · ( e^{43 r} − 1 ) + w/2

(`swapDefect4D_le_of_twoSlice_sandwich_and_curvature`). No term of the wave's own action
enters: the inequalities are on the remainder, where the statement before has the shift of the
mean of the coarse effective action and the term `β_c · 4N (2d+1) n₁ · (e^A − 1)`. Against the
statement on terms on two slices, the second-order part is `w/2`, in which both boxes are read
from their means, in the place of `2 log ⟨e^{E_half − ⟨E_half⟩}⟩` of the half box alone. On the
walk at a depth, with `K = 2^{J(N)} N`, the three conclusions follow if at every setting
`β_f ≥ c` and every side `N ≥ 32 · 13728` there is a setting `0 ≤ β_c ≤ β_f − Δ` such that,
whenever the boxes of the sides `K` and `2K` at `β_c` read at most `δ(J(N))` and
`δ(J(N) + 1)`, some sharpness has the two inequalities at the side `2K` and a bound `w` of the
curvature with

    2 κ_half − κ_full + 516 · (Σ_i C_i) · δ(J(N)) + w/2 + δ(J(N) + 1)  ≤  1/45

(`simple_gap_along_lastCold_and_tendsto_of_stapledTwoSliceSandwich_where_cold_at_a_depth`; the
data, the bound of the curvature and the budget as one statement, `StapledTwoSliceSandwich`,
with `swapDefect4D_le_of_stapledTwoSliceSandwich`).

**Proven** (`abs_two_mul_mean_sub_mean_of_slab_terms`, `comparison_step_le_of_slab_terms`,
`swapDefect4D_le_of_slab_sandwich_and_curvature`,
`simple_gap_along_lastCold_and_tendsto_of_slabTermStep_where_cold_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_where_cold_at_a_depth`).
*The two statements on terms on two slices hold for energies that are sums of terms of slabs
of layers, which may read the links between their slices.* At the side `2N`, let `F_i` be
finitely many continuous functions of the links of slabs of the half box, each of at most `N`
layers, unchanged by the re-basings, with `|F_i| ≤ C_i`. Let `E_half = Σ_i F_i` on the half box,
and on the full box let `E_full` be the sum of two copies of each `F_i`, carried to two slabs of
the full box as in 6.7. A square with a time side and a loop are such terms. Where the box of
the side `N` at the colder setting `y ≥ 0` reads at most `r ≤ 1/40`,

    | 2 ⟨E_half⟩ − ⟨E_full⟩ | ≤ 6 · (Σ_i C_i) · ( e^{43 r} − 1 )

(`abs_two_mul_mean_sub_mean_of_slab_terms`). With the two inequalities
`P_half ≤ e^{κ_half + E_half} W` and `e^{κ_full + E_full} W ≤ P_full` at every configuration,
`W` the weight of the wave at the colder setting `y`, the hotter setting `y′ ≥ 0`,

    A(y′; 4N) ≤ A(y; 2N) + 2 κ_half − κ_full + 2 log ⟨e^{E_half − ⟨E_half⟩}⟩
                 + 6 · (Σ_i C_i) · ( e^{43 r} − 1 )

(`comparison_step_le_of_slab_terms`; the data and the budget as one statement, `SlabTermStep`,
with `swapDefect4D_le_of_slabTermStep`), and the term `2 log ⟨e^{E_half − ⟨E_half⟩}⟩` may be
replaced by a bound of the variance of `E_half − ⟨E_half⟩` along its tilt of the weight of the
wave (`slabTermStep_of_tiltVar`). For the stapled step between settings `β_c ≥ 0` and
`β_f ≥ 0`, with `R_half ≤ κ_half + E_half` and `κ_full + E_full ≤ R_full` at every
configuration and ANY two continuous energies on the two coarse boxes, the slope at tilt zero
is at most `2 κ_half − κ_full + 2 ⟨E_half⟩ − ⟨E_full⟩`
(`tiltSlope_zero_le_of_energy_sandwich`), and the step follows with half a bound `w` of the
curvature (`swapDefect4D_le_of_energy_sandwich_and_curvature`). For sums of terms of slabs,

    A(β_f; 4N) ≤ A(β_c; 2N) + 2 κ_half − κ_full + 6 · (Σ_i C_i) · ( e^{43 r} − 1 ) + w/2

(`tiltSlope_zero_le_of_slab_sandwich`, `swapDefect4D_le_of_slab_sandwich_and_curvature`; as
one statement `StapledSlabSandwich`, with `swapDefect4D_le_of_stapledSlabSandwich`). On the
walk at a depth, with `K = 2^{J(N)} N`, the three conclusions follow from either form at the
side `2K` with `516 · (Σ_i C_i) · δ(J(N))` as the first-order part and the budget
`1/45 − δ(J(N) + 1)`, asked at a colder setting `0 ≤ β_c ≤ β_f − Δ` and only where the boxes
of the sides `K` and `2K` at `β_c` read at most `δ(J(N))` and `δ(J(N) + 1)`.

**Proven** (`comparison_step_le_of_energy_bounds_slope_and_curvature`,
`comparison_step_le_of_slab_terms_and_curvature`,
`simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_where_cold_at_a_depth`).
*On the weights of the wave and for any block step, both boxes stand in the second-order part:
the step holds with the slope at tilt zero and half a bound of the difference of the variances
of the two energies along their tilts.* Let `P_half ≤ e^{κ_half + E_half} W` and
`e^{κ_full + E_full} W ≤ P_full` at every configuration, `W` the weight of the wave at a
setting `y ≥ 0`, the hotter setting `y′ ≥ 0`, with any two continuous energies, and let `w` be
a bound, for every `t` of `[0, 1]`, of

    2 Var_t(E_half) − Var_t(E_full),

the variance of `E_half` under the weight `W e^{t E_half}` of the half box and the variance of
`E_full` under the weight `W e^{t E_full}` of the full box. Then

    A(y′; 4N) ≤ A(y; 2N) + 2 κ_half − κ_full + ( 2 ⟨E_half⟩ − ⟨E_full⟩ ) + w/2

(`comparison_step_le_of_energy_bounds_slope_and_curvature`; the mean at tilt zero is the mean
under the wave, `tiltMean_wilson_zero`). For energies that are sums of terms of slabs, as in
the statement before, the slope at tilt zero is paid by the reading `r ≤ 1/40` of the box of
the side `N` at `y`:

    A(y′; 4N) ≤ A(y; 2N) + 2 κ_half − κ_full + 6 · (Σ_i C_i) · ( e^{43 r} − 1 ) + w/2

(`comparison_step_le_of_slab_terms_and_curvature`; the data, the bound of the curvature and
the budget as one statement, `SlabTermCurvatureStep`, with
`swapDefect4D_le_of_slabTermCurvatureStep`). On the walk at a depth, with `K = 2^{J(N)} N`, the
three conclusions follow if at every setting `β_f ≥ c` and every side `N ≥ 32 · 13728` there is
a setting `0 ≤ β_c ≤ β_f − Δ` such that, whenever the boxes of the sides `K` and `2K` at `β_c`
read at most `δ(J(N))` and `δ(J(N) + 1)`, the two inequalities hold at the side `2K` for sums
of terms of slabs with

    2 κ_half − κ_full + 516 · (Σ_i C_i) · δ(J(N)) + w/2 + δ(J(N) + 1)  ≤  1/45.

On the weights of the wave the statement before has the half box alone in its second-order
part; here an energy that is a sum over the sites of the box enters through the difference of
its variances on the two boxes.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_doubly_centred_tiltVar_where_cold_at_a_depth`,
`comparison_step_le_of_doubly_centred_relative_bounds_and_tiltVar`). The same premise on the
colder box stands in front of the two inequalities with both boxes read from their means. On
the walk at a depth, with `K = 2^{J(N)} N`, the three conclusions follow if at every setting
`β_f ≥ c` and every side `N ≥ 32 · 13728` there is a setting `0 ≤ β_c ≤ β_f − Δ` such that,
whenever the box of the side `2K` at `β_c` reads at most `δ(J(N) + 1)`, the two inequalities
hold for a block step from the side `4K` at `β_f` to the side `2K` at `β_c`, with `Q_half ≥ 0`,
the two means, and

    2 κ_half − κ_full + ε_half² · v  ≤  1/45 − δ(J(N) + 1),

`v` a bound of the variance of `E_half − m_half` under `C_half e^{t (E_half − m_half)}` for
every `t` between `0` and `ε_half`.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_tilt_mean_shift_where_cold_at_a_depth`,
`comparison_step_le_of_energy_bounds_and_tilt_mean_shift`, `twoSliceTermStep_of_tiltVar`,
`sliceTermStep_of_tiltVar`, `two_log_ymExpect_exp_centred_le_of_tiltVar`). The same premise on
the colder box stands in front of the step from the shift of the mean along the tilt. On the
walk at a depth, with `K = 2^{J(N)} N`, the three conclusions follow if at every setting
`β_f ≥ c` and every side `N ≥ 32 · 13728` there is a setting `0 ≤ β_c ≤ β_f − Δ` such that,
whenever the box of the side `2K` at `β_c` reads at most `δ(J(N) + 1)`, the two inequalities
written with one sign hold for a block step from the side `4K` at `β_f` to the side `2K` at
`β_c`, with `Q_half ≥ 0`, `Q_full ≥ 0`, and

    2 ⟨E_half⟩_t − ⟨E_full⟩_t ≤ σ   on [0, 1],        2 κ_half − κ_full + σ  ≤  1/45 − δ(J(N) + 1).

With the weight `W` of the wave at `y ≥ 0` on the two boxes of the even side `2N`, `y′ ≥ 0`,
`P_half ≤ e^{κ_half + E_half} · W` and `e^{κ_full + E_full} · W ≤ P_full`, the same bound of the
shift, the means with `W e^{t E_half}` and `W e^{t E_full}`, gives

    A(y′; 4N) ≤ A(y; 2N) + 2 κ_half − κ_full + σ.

In the step from slice terms and in the step from terms on two slices the term
`2 log ⟨e^{E_half − ⟨E_half⟩}⟩` is at most `v`, a bound of the variance of `E_half` under
`W e^{t (E_half − ⟨E_half⟩)}` for every `t` between `0` and `1`: the statements `SliceTermStep`
and `TwoSliceTermStep` with a factor `σ` and a budget `b` hold where

    2 κ_half − κ_full + v + ( Σ_i c_i ) · σ  ≤  b,

and their walks at a depth apply with `v` in the place of that term.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_relative_rate_integral_where_cold_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_relative_rate_where_cold_at_a_depth`,
`simple_gap_along_lastCold_and_tendsto_of_relative_slope_where_cold_at_a_depth`,
`one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeRateAtCold`,
`exp_neg_mul_log_le_log_of_relativeSlopeRateAtCold`,
`one_sub_exp_neg_le_rpow_of_deriv_lt_rate_mul_relRate`, `deepBar_succ_rpow_le`,
`RelativeSlopeRateAtCold`, `relRate`). *The slope along the tilt of the stapled step may be asked
relative to the comparison and its logarithm; a depth then pays every rate with a bounded
integral.* For one stapled block step from the side `2L` at `β_f` to the side `L` at `β_c`, let
`D(τ)` be the comparison of the two boxes of the wave at `β_c` tilted by `e^{τ R}`: `D(0)` is
`A(β_c; L)`, `D(1)` is `A(β_f; 2L)`, and `D′(τ)` is the slope `2 ⟨R_half⟩_τ − ⟨R_full⟩_τ`. With
`u = 1 − e^{−D}` put

    θ(D)  =  (e^D − 1) · log( 1 / (1 − e^{−D}) )  =  u log(1/u) / (1 − u),

positive for `D > 0`. Suppose that at every tilt `τ` of `[0, 1)` at which `D(τ) > 0` and
`1 − e^{−D(τ)} ≤ ū`

    D′(τ)  ≤  r(τ) · θ(D(τ)),

`r` a rate, of either sign. Then for `0 < w < 1` with `1 − e^{−A(β_c; L)} ≤ w`, and every
differentiable function `I` with `I(0) = 0`, `I′ > r` on `[0, 1)` and `w^{e^{−I(τ)}} ≤ ū` on
`[0, 1)`,

    1 − e^{−A(β_f; 2L)}  ≤  w^{e^{−I(1)}},        e^{−I(1)} · log(1/w)  ≤  log( 1 / (1 − e^{−A(β_f; 2L)}) ),

the second where `A(β_f; 2L) > 0`: over the step the logarithm of `1/(1 − e^{−A})` falls by at
most the factor `e^{−I(1)}`, and `I(1)` is any number above the integral of the rate over the
tilt. The bound of the slope is `u′ ≤ r u log(1/u)`; the tilted comparison stays under
`−log(1 − w^{e^{−I(τ)}})`, which it can meet only where it is positive and `1 − e^{−D} ≤ ū`, so the
bound is asked at those tilts alone. For a comparison of the form `u = 2 e^{−m L}` the slope is
`−(m′/m) · u log(2/u)`: the rate asked is the relative speed of `m` along the tilt.

On the walk at a depth the colder box of the side `2K`, `K = 2^{J(N)} N`, reads at most
`δ(J(N) + 1) ≤ (1/46)^{2^{J(N)} + 1}`, and `δ(J(N) + 1)^{e^{−x}} ≤ 1/46` whenever
`e^x ≤ 2^{J(N)} + 1`. So: if at every setting `β_f ≥ c` and every side `N ≥ 32 · 13728` there is
a setting `0 ≤ β_c ≤ β_f − Δ` such that, whenever the box of the side `2K` at `β_c` reads at most
`δ(J(N) + 1)`, a sharpness of the kernel and a continuous rate `r ≥ 0` on `[0, 1]` exist with

    D′(τ) ≤ r(τ) · θ(D(τ))   where D(τ) > 0 and 1 − e^{−D(τ)} ≤ 1/46,        e^{∫₀¹ r} < 2^{J(N)} + 1

for the step from the side `4K` at `β_f` to the side `2K` at `β_c`, then cold boxes exist beyond
every bound, the last cold settings tend to infinity, and the time-slice datum of 2.9 carries
the mass gap `(13/80)/(M · a_UV)` along them. The same holds with any rate `r` and a
differentiable function `I` with `I(0) = 0`, `I′ > r` on `[0, 1)` and `e^{I(τ)} ≤ 2^{J(N)} + 1`
on `[0, 1]`, and with one rate `r ≥ 0`, `e^r < 2^{J(N)} + 1`: every rate below `log 2` at the
ratio four of the walk (`J = 0`), and below `log 3`, `log 5`, `log 9`, `log 17`, `log 33` at the
depths one to five. At the comparison `1/45` a slope `1/45` is `0.26` times `θ(1/45)`.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_relative_shift_where_cold_at_a_depth`,
`swapDefect4D_le_of_relative_shift`, `swapDefect4D_le_of_energy_bounds_and_relative_shift`,
`comparison_step_rpow_law_of_relative_shift`, `comparison_step_mul_law_of_tilt_mean_shift`,
`one_sub_exp_neg_envDefect_le_rpow`, `one_sub_exp_neg_envDefect_le_rpow_of_rate`,
`one_sub_exp_neg_envDefect_le_mul_exp`, `hasDerivAt_envDefect`, `envDefect`). *The relative law
holds for any two energies and any weights: the shift of the mean between the two tilted boxes
may be a rate times the relative size of the tilted comparison, and a depth pays the rate.*
Take the two inequalities written with one sign,

    P_half ≤ e^{κ_half + E_half} · C_half,        e^{κ_full + E_full} · C_full ≤ P_full,

with `Q_half ≥ 0`, `Q_full ≥ 0`, at settings `β_c ≥ 0` and `β_f ≥ 0`, and let `D(t)` be the
comparison of the two tilted weights,

    D(t)  =  2 log ∫ C_half e^{t E_half}  −  log ∫ C_full e^{t E_full}.

Then

    D(0) = A(β_c; N),      A(β_f; 2N) − (2 κ_half − κ_full) ≤ D(1),      D′(t) = 2 ⟨E_half⟩_t − ⟨E_full⟩_t

(`envDefect_zero`, `envDefect_zero_eq_swapDefect4D`; `envDefect_one`,
`comparison_step_sub_le_envDefect_one`): the tilt starts at the comparison of the colder boxes,
ends above the comparison of the hotter boxes less the two constants, and moves at the shift
of the mean of the energy between the two tilted boxes. If that shift is at most
`Λ (e^{D(t)} − 1)` on `[0, 1]`, then

    1 − e^{−( A(β_f; 2N) − (2 κ_half − κ_full) )}  ≤  ( 1 − e^{−A(β_c; N)} ) · e^{Λ}.

If `1 − e^{−A(β_c; N)} ≤ w` with `0 < w < 1`, and at every tilt `t` of `[0, 1)` at which
`D(t) > 0` and `1 − e^{−D(t)} ≤ ū`

    2 ⟨E_half⟩_t − ⟨E_full⟩_t  ≤  r · θ(D(t)),

`θ` the relative size of the statement above and `r` a rate, of either sign, then for every
`r′ > r` with `r′ ≥ 0` and `w^{e^{−r′}} ≤ ū`

    1 − e^{−( A(β_f; 2N) − (2 κ_half − κ_full) )}  ≤  w^{e^{−r′}}:

where the left side is positive, the logarithm of its reciprocal is at least
`e^{−r′} log(1/w)`, so over the step the logarithm of `1/(1 − e^{−A})`, the two constants taken
off the hotter comparison, falls by at most the factor `e^{−r′}`. With a differentiable
function `I`, `I(0) = 0`, the shift below `I′(t) · θ(D(t))` at those tilts and
`w^{e^{−I(t)}} ≤ ū` on `[0, 1)`, the tilt itself has `1 − e^{−D(1)} ≤ w^{e^{−I(1)}}`. So with
`2 κ_half − κ_full ≤ 0`, `A(β_c; N) ≤ w`, `0 < w < 1`, such an `r′` with `w^{e^{−r′}} ≤ 1/46`,
and the bound of the shift asked at the tilts where `D > 0` and `1 − e^{−D} ≤ 1/46`, the box of
the side `2N` at `β_f` reads at most `1/45`; with the weight `W` of the wave at `y ≥ 0` on the
two boxes of the even side `2N` in the place of `C_half`, `C_full`, the box of the side `4N` at
`y′ ≥ 0` reads at most `1/45`.

On the walk at a depth, with `K = 2^{J(N)} N`, the three conclusions follow if at every setting
`β_f ≥ c` and every side `N ≥ 32 · 13728` there is a setting `0 ≤ β_c ≤ β_f − Δ` such that,
whenever the box of the side `2K` at `β_c` reads at most `δ(J(N) + 1)`, the two inequalities
written with one sign hold for a block step from the side `4K` at `β_f` to the side `2K` at
`β_c`, with `Q_half ≥ 0`, `Q_full ≥ 0`, `2 κ_half − κ_full ≤ 0`, and a rate `r ≥ 0` with

    2 ⟨E_half⟩_t − ⟨E_full⟩_t ≤ r · θ(D(t))   where D(t) > 0 and 1 − e^{−D(t)} ≤ 1/46,        e^{r} < 2^{J(N)} + 1.

In the statement above the two energies are the logarithms of the factors of the stapled step
and the two inequalities are equalities; here the energies are any continuous functions on the
two coarser boxes, after any further common kernels, and the rates paid are the same: every
rate below `log 2` at the ratio four of the walk, and below `log 3`, `log 5`, `log 9`, `log 17`,
`log 33` at the depths one to five.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_two_deep_step_along_schedule`,
`simple_unboundedCold_of_two_deep_step_along_schedule`,
`unboundedCold_of_two_deep_step_along_schedule`,
`simple_gap_along_lastCold_and_tendsto_of_slabTermStep_along_schedule`,
`simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_along_schedule`,
`simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_along_schedule`,
`simple_gap_along_lastCold_and_tendsto_of_relativeShiftStep_along_schedule`). *The step of the
walk at a depth may be asked along one schedule of settings: between consecutive settings of
the schedule and at no other setting.* Let `b(0), b(1), b(2), …` be settings with
`0 ≤ b(0) ≤ c` that pass every bound, and let `J(k, N)` be any depth, a function of the stage
`k` and of the side; write `K = 2^{J(k, N)} N`. If for every stage `k` and every side
`N ≥ 32 · 13728` the box of the side `4K` at `b(k + 1)` reads at most `1/45` whenever the boxes
of the sides `K` and `2K` at `b(k)` read at most `δ(J(k, N))` and `δ(J(k, N) + 1)`, then cold
boxes exist beyond every bound, the last cold settings tend to infinity, and the time-slice
datum of 2.9 carries the mass gap `(13/80)/(M · a_UV)` along them.

The steps. Every stage has a cold side: a side `S` whose box at `b(k)` reads at most `1/80`.
At `b(0)` this is the side `13728` of the cold window. From the stage `k` to the next: the box
of the side `32 S` at `b(k)` reads at most `1/700`, the doubling of 2.5 gives the two deep
readings at `N = 32 S`, the step gives `1/45` at `b(k + 1)` at the side `4K`, and four more
doublings give `1/80` at sixteen times that side. The cold side changes from stage to stage
and no interval of settings is kept cold. The walks above ask their step at every setting
`β_f ≥ c`, with one shift `Δ`, and keep an interval of settings cold at one side; here no
setting between `b(k)` and `b(k + 1)` is read, so a setting at which no large box is cold may
lie between them, the differences `b(k + 1) − b(k)` have no lower bound, and the depth may
grow with the stage.

Between `b(k)` and `b(k + 1)`, asked only where the boxes of the sides `K` and `2K` at `b(k)`
read at most `δ(J(k, N))` and `δ(J(k, N) + 1)`, each form of the step above gives the three
conclusions where every setting `b(k)` is at least zero. For the two inequalities at the side
`2K` with sums of terms of slabs
(`SlabTermStep`, `SlabTermCurvatureStep`) and for the sandwich of the remainders of the stapled
step by terms of slabs (`StapledSlabSandwich`), the budgets are

    2 κ_half − κ_full + 2 log ⟨e^{E_half − ⟨E_half⟩}⟩ + 516 · (Σ_i C_i) · δ(J(k, N))
                 + δ(J(k, N) + 1)  ≤  1/45,
    2 κ_half − κ_full + 516 · (Σ_i C_i) · δ(J(k, N)) + w/2 + δ(J(k, N) + 1)  ≤  1/45,

the second with `w` a bound of the difference of the variances along the tilts, or of the
curvature of the stapled step. For the relative law of the statement before, on the weights of
the wave: with `P_half ≤ e^{κ_half + E_half} W` and `e^{κ_full + E_full} W ≤ P_full` at every
configuration, `W` the weight of the wave at `y ≥ 0`, the hotter setting `y′ ≥ 0`,
`2 κ_half − κ_full ≤ 0`, and a rate `r ≥ 0` with `e^r < 2^j + 1` and

    2 ⟨E_half⟩_t − ⟨E_full⟩_t ≤ r · θ(D(t))   where D(t) > 0 and 1 − e^{−D(t)} ≤ 1/46

on `[0, 1)` (as one statement `RelativeShiftStep`, at the depth `j`), a box of the side `2K` at
`y` that reads at most `δ(j + 1)` gives the box of the side `4K` at `y′` at most `1/45`
(`swapDefect4D_le_of_relativeShiftStep`); along the schedule it is asked from `b(k)` to
`b(k + 1)` at the depth `J(k, N)`.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_readShift_where_cold_at_a_depth`,
`swapDefect4D_le_of_readShift`, `one_sub_exp_neg_swapDefect4D_le_rpow_of_readShift`,
`one_sub_exp_neg_swapDefect4D_le_mul_exp_of_readShift`, `hasDerivAt_readDefect`,
`readDefect_zero`, `readDefect_one`, `integral_coarseRead`, `integral_comp_pathBlockConf`,
`map_pathBlockConf_linkHaar4D`). *The step holds along a tilt with no block kernel: the wave of
the coarse box, read on the fine box, has the total of the coarse box, and the tilt from it to
the wave of the fine box has an explicit energy.* Let `B` be the path block map, which reads a
configuration `U` of a fine box on the coarse box of half the sides: at a coarse link, the
product of the two fine links of its direction that leave the doubled site (`pathBlockConf`,
`pathBlockConf_apply`, `pathFirst`, `pathSecond`). The first fine links of different coarse
links are different, and no second fine link is a first one (`pathFirst_injective`,
`pathSecond_ne_pathFirst`); so a turn `g` of the coarse couplers is the image of the turn of
the fine couplers that is `g` on the first fine links and no turn elsewhere (`liftField`,
`liftField_pathFirst`, `liftField_pathSecond`, `pathBlockConf_liftField_mul`). The image under
`B` of the volume `dU` of the fine box is therefore a volume of total 1 on the coarse
configurations that no turn of the couplers changes, and that volume is the volume `dV` of the
coarse box (`eq_probHaar_of_isMulLeftInvariant_prob`): for every continuous `F`,

    ∫ F(B(U)) dU  =  ∫ F(V) dV.

So the weight `C(U) = e^{b S(B(U))}` on the fine box, the wave of the coarse box at the setting
`b` read through `B` (`coarseRead`; `coarseRead_pos`, `continuous_coarseRead`), has the total
of the coarse box at `b`. Put

    E(U)  =  β · S(U)  −  b · S(B(U))

(`readEnergy`, `continuous_readEnergy`). Then `e^{E} C` is the wave of the fine box at `β`
(`exp_readEnergy_mul_coarseRead`, `integral_exp_readEnergy_mul_coarseRead`), and at every tilt

    e^{tE} C  =  exp( t β · S(U) + (1 − t) b · S(B(U)) )

(`exp_tilt_readEnergy_mul_coarseRead`): the wave of the fine box with the setting `tβ` on its
squares and the setting `(1 − t) b` on the squares of side two at the doubled sites. For a side
`N` let `D(t)` be the comparison of the weights `e^{tE} C` on the two fine boxes of the side
`2N`, twice the logarithm of the total of the half box less the logarithm of the total of the
full box (`readDefect`). Then, for `b ≥ 0` and `β ≥ 0`,

    D(0) = A(b; N),        D(1) = A(β; 2N),        D′(t) = 2 ⟨E⟩_{half, t} − ⟨E⟩_{full, t},

with equality at both ends and the means under `e^{tE} C` on each box (`readShift`). The two
laws of the statement on any two energies apply to this `D`: if `D′ ≤ Λ (e^{D} − 1)` on
`[0, 1]`, then `1 − e^{−A(β; 2N)} ≤ (1 − e^{−A(b; N)}) e^{Λ}`; if `1 − e^{−A(b; N)} ≤ w`,
`0 < w < 1`, and `D′(t) ≤ r · θ(D(t))` at the tilts of `[0, 1)` where `D(t) > 0` and
`1 − e^{−D(t)} ≤ ū`, then `1 − e^{−A(β; 2N)} ≤ w^{e^{−r′}}` for every `r′ > r`, `r′ ≥ 0`, with
`w^{e^{−r′}} ≤ ū`; and with `A(b; N) ≤ w`, `w^{e^{−r′}} ≤ 1/46` and `ū = 1/46`, the box of the
side `2N` at `β` reads at most `1/45`.

On the walk at a depth, with `K = 2^{J(N)} N`, the three conclusions follow if at every setting
`β_f ≥ c` and every side `N ≥ 32 · 13728` there is a setting `0 ≤ β_c ≤ β_f − Δ` such that,
whenever the box of the side `2K` at `β_c` reads at most `δ(J(N) + 1)`, a rate `r ≥ 0` with
`e^{r} < 2^{J(N)} + 1` has

    2 ⟨E⟩_{half, t} − ⟨E⟩_{full, t}  ≤  r · θ(D(t))   where D(t) > 0 and 1 − e^{−D(t)} ≤ 1/46

on `[0, 1)`, for the tilt from the wave of the coarse boxes at `β_c`, read on the boxes of the
side `4K`, to the wave of those boxes at `β_f`. The premise holds no kernel, no remainder and
no constant: its energy is `β_f` times the sum over the squares of the fine box less `β_c`
times the sum over the squares of side two at the doubled sites.

**Proven** (`swapDefect4D_stageSide_le`, `swapDefect4D_le_of_thirtytwo_stageSide_le`,
`unboundedCold_of_step_at_the_stage_sides`, `simple_swapDefect4D_stageSide_le`,
`simple_exists_cold_side_le_two_pow`,
`simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides`,
`simple_gap_along_lastCold_and_tendsto_of_slabTermStep_at_the_stage_sides`,
`simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_at_the_stage_sides`,
`simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_at_the_stage_sides`,
`simple_gap_along_lastCold_and_tendsto_of_relativeShiftStep_at_the_stage_sides`). *Along a
schedule the cold box of every stage has a side that is a number, and the step is asked at one
box at each stage.* Let the depth `J(k)` be a function of the stage, `M₀` a base side, and put

    S(0) = M₀,        S(k + 1) = 2048 · 2^{J(k)} · S(k),

so that `S(k) = M₀ · 2048^k · 2^{J(0) + ⋯ + J(k − 1)}` (`stageSide`, `stageSide_zero`,
`stageSide_succ`, `stageSide_succ_eq`, `stageSide_eq`; `le_stageSide`). Let the box of the side
`M₀` at `b(0)` read at most `1/80`, and write `K_k = 2^{J(k)} · 32 · S(k)`. If at every stage
`k` the box of the side `4 K_k` at `b(k + 1)` reads at most `1/45` whenever the boxes of the
sides `K_k` and `2 K_k` at `b(k)` read at most `δ(J(k))` and `δ(J(k) + 1)`, then at every stage

    A(b(k); S(k)) ≤ 1/80,        A(b(k); M) ≤ 1/700 for every side M ≥ 32 · S(k).

No order of the settings `b(k)` is asked in this statement. Where they pass every bound, cold
boxes exist beyond every bound, and for every compact connected simple group, with
`M₀ = 13728` and `0 ≤ b(0) ≤ c`, the three conclusions hold. The statement on the walk along
one schedule above asked the step at every side `N ≥ 32 · 13728` and held the cold side of a
stage only as a side that exists; here the premise is one statement about three boxes at each
stage, the sides `K_k` and `2 K_k` at `b(k)` and `4 K_k` at `b(k + 1)`. The four forms of the
step (terms of slabs with the logarithm of the exponential mean, terms of slabs with the
curvature of the tilt, the sandwich of the remainders of the stapled step, and the relative law
at the depth `J(k)`) give the three conclusions when asked at that one box of each stage, where
every setting `b(k)` is at least zero.

The sides grow at most by a fixed factor at each stage: where `J(i) ≤ J̄` for `i < k`,

    S(k) ≤ M₀ · ( 2048 · 2^{J̄} )^k = M₀ · 2^{(11 + J̄) k}

(`stageSide_le_of_depth_le`, `stageSide_le_two_pow`). So with depths at most `J̄` on a schedule
`b(k) = b(0) + k Δ`, the setting `β = b(k)` has a cold box of a side at most

    13728 · 2^{(11 + J̄) (β − b(0)) / Δ} :

the side of the cold box is at most exponential in the setting, at the rate
`(11 + J̄) log 2 / Δ`.

**Proven** (`simple_gap_along_lastCold_and_tendsto_of_readShiftStep_at_the_stage_sides`,
`simple_gap_along_lastCold_and_tendsto_of_readShiftFirstOrderStep_at_the_stage_sides`,
`swapDefect4D_le_of_readShiftStep`, `swapDefect4D_le_of_readShiftFirstOrderStep`,
`swapDefect4D_le_of_readShift_first_order`). *Along a schedule the three conclusions follow
from one explicit tilt at each stage, with no block kernel.* Let `S(k)` and `K_k` be as above,
with `M₀ = 13728`. At the stage `k` take the tilt of
the statement on the coarse wave read on the fine box, from the wave of the coarse boxes of
the side `2 K_k` at `b(k)`, read on the boxes of the side `4 K_k`, to the wave of those boxes
at `b(k + 1)`: the weights

    exp( t · b(k + 1) · S(U) + (1 − t) · b(k) · S(B(U)) ),        0 ≤ t ≤ 1,

on the half and the full box of the side `4 K_k`. Let `D_k(t)` be their comparison; its
derivative is the shift of the mean `2 ⟨E⟩_{half, t} − ⟨E⟩_{full, t}` of the energy
`E(U) = b(k + 1) S(U) − b(k) S(B(U))`. Let the settings `b(k) ≥ 0` start in the cold window,
`b(0) ≤ c`, and pass every bound. If at every stage `k`, whenever the boxes of the sides `K_k`
and `2 K_k` at `b(k)` read at most `δ(J(k))` and `δ(J(k) + 1)`, a rate `r ≥ 0` with
`e^{r} < 2^{J(k)} + 1` has

    D_k′(t)  ≤  r · θ(D_k(t))   where D_k(t) > 0 and 1 − e^{−D_k(t)} ≤ 1/46

on `[0, 1)` (as one statement, `ReadShiftStep`), then the three conclusions hold. They hold as
well if, in the place of the rate, a number `Λ` with `δ(J(k) + 1) · e^{Λ} ≤ 1/46` has

    D_k′(t)  ≤  Λ · ( e^{D_k(t)} − 1 )   on [0, 1]

(`ReadShiftFirstOrderStep`); `Λ` may be as large as
`log( 1/(46 δ(J(k) + 1)) ) = 2.3315 · 2^{J(k) + 1} + 0.39`. At one box, for `b ≥ 0` and `β ≥ 0`:
a box of the side `N` at `b` that reads at most `δ(j + 1)` gives the box of the side `2N` at
`β` at most `1/45` from either statement at the depth `j`, and the first-order form gives it
with any `w` in the place of `δ(j + 1)` where `A(b; N) ≤ w` and `w e^{Λ} ≤ 1/46`. The premise
reads one family of weights at each stage: no kernel, no remainder, no setting off the
schedule and no side other than those of the stage.

**Proven** (`box_two_slab_cluster_of_le`, `carrier_two_slab_cluster_at_the_stage_sides`,
`simple_two_slab_cluster_at_the_stage_sides`). *The reading of a box bounds the correlations of
the wave across time, and along a schedule the bound holds at every stage.* On the torus of the
spatial sides `4M` and any time circle, let `F₁` be a product of bounded continuous functions
of single slices, unchanged by the re-basings, on consecutive slices, and `F₂` another such
product, with `g` free slices between the two and `g′ ≥ M − 1` free slices on the other side of
the circle; let `C₁`, `C₂` be the products of their bounds. Where the box of the side `M` reads
at most `r ≤ 1/86` at a setting `β ≥ 0`, the means under the wave at `β` have

    | ⟨F₁ F₂⟩ − ⟨F₁⟩ ⟨F₂⟩ |  ≤  C₁ C₂ · ( (86 r)^{(g + 1)/M} + 6 · (86 r)^{⌊(g′ + 1)/M⌋} )

(`box_two_slab_cluster_of_le`): the comparison of the circle of the length `M` over the slice of
the box is at most `43 r`, and `e^{43 r} − 1 ≤ 86 r`. Along a schedule of settings `b(k) ≥ 0`,
with the step asked at the one box of each stage as in the statement on the sides `S(k)`, every
side `M ≥ 32 · S(k)` reads at most `1/700` at `b(k)`, so at every stage

    | ⟨F₁ F₂⟩ − ⟨F₁⟩ ⟨F₂⟩ |  ≤  C₁ C₂ · ( (43/350)^{(g + 1)/M} + 6 · (43/350)^{⌊(g′ + 1)/M⌋} )

at the setting `b(k)`: the correlations fall by more than the factor `8` over every `M` slices
of time, at every setting of the schedule, on the tori of the spatial sides `4M` with
`M ≥ 32 · S(k)`.

**Proven** (`carrier_axis_slabSum_cluster_at_the_stage_sides`,
`simple_axis_slabSum_cluster_at_the_stage_sides`). *At every stage of a schedule the cold box
of the stage gives one rate of clustering on every larger cubic torus, along all four knobs.*
The statement of 2.9 on one cold box holds at every stage, with the side `S(k)` of the stage in
the place of `N₀`: with settings `b(k) ≥ 0` and the step asked at the one box of each stage, at
the setting `b(k)`, on the cubic torus of the side `2N` with `32 · 2^j S(k) ≤ N < 64 · 2^j S(k)`,
along any of the four knobs, the covariance of two slab sums at the distance `d`, with at least
`N − 1` free slices on the other side of the circle, is at most

    W₁ W₂ · ( (1/2)^{(d + 1)/(64 S(k))} + (3/10) · (1/2)^{2^j} ).

The rate `log 2 / (64 S(k))` names the side of the cold box of the stage and no side of the
torus. The statement before this one reads the same decay on other tori, those of the spatial
sides `4M` with any time circle, for products of functions of single slices along the time
knob, with the base `86 r` from a reading `r ≤ 1/86` of the box of the side `M`; on the cubic
tori the statements of 2.9 held it before, along every knob and with the base `e^A − 1` of the
reading `A` itself.

**Proven** (`exists_unread_link_of_square`, `pathBlockConf_linkMul_of_odd`,
`pathFirst_ne_of_odd`, `pathSecond_ne_of_odd`, `integral_hol_mul_comp_pathBlockConf`,
`integral_plaqSum_mul_comp_pathBlockConf`, `tiltMean_readEnergy_zero`, `readShift_zero`,
`readShift_zero_eq_neg_mul_deriv`, `hasDerivAt_readShift`, `swapDefect4D_le_of_readCurv`,
`swapDefect4D_le_of_readCurv_of_half_box`, `swapDefect4D_le_of_readCurvStep`,
`simple_gap_along_lastCold_and_tendsto_of_readCurvStep_at_the_stage_sides`). *The block map
does not read the fine squares: the read tilt has no first-order term of its own, and the step
along it asks one bound of a difference of two variances.* The path block map `B` reads a fine
link `(y, μ)` only where every coordinate of `y` other than the `μ`-th is even. The two
`μ`-links of a square in the plane `(μ, ν)` have `ν`-coordinates of opposite parity, the sides
of the fine box being even. So every square `p` of the fine box holds a link that `B` does not
read: the link `(y, μ)` where the `ν`-coordinate of `y` is odd, the link `(y + e_ν, μ)` where
it is even. A turn of that one link leaves `B(U)` as it is and carries the square through every
turn of the group; so for every continuous `f` on the group and every continuous `F` of the
coarse configurations

    ∫ f(U_p) F(B(U)) dU  =  ( ∫ f(g) dg ) · ( ∫ F(V) dV ).

Nothing more is asked of `f`. Under any weight that reads the fine configuration through `B`
alone, a fine square has the law of one turn drawn from the volume of the group, whatever the
weight says of the coarse configuration. For the read tilt, with the energy
`E(U) = β S(U) − b S(B(U))`, the mean at tilt zero is

    ⟨E⟩_0  =  β · n · ∫ s(g) dg  −  b · ⟨S⟩_b ,

`n` the number of the squares of the fine box and `⟨S⟩_b` the mean of `S` in the coarse box at
the setting `b`. The two fine boxes of the side `2N` hold `48 (2N)⁴` and `96 (2N)⁴` squares;
twice the first less the second is zero, and for every hotter setting `β`

    D′(0)  =  − b · A′(b; N),

minus the colder setting times the slope of the comparison of the coarse boxes in their own
setting. Let `D″(t)` be the curvature of the tilt, twice the variance of `E` on the tilted half
box less its variance on the tilted full box (`readCurv`); it is the derivative of `D′(t)`. For
`b ≥ 0` and `β ≥ 0`: if `D″(t) ≤ w` on `[0, 1]`, then

    A(β; 2N)  ≤  A(b; N) − b · A′(b; N) + w/2 ;

and for a carrier of dimension `d`, at a coarse side `2N`, the first-order term is paid by the
reading `A = A(b; 2N)` of the coarse box itself:

    A(β; 4N)  ≤  A + b · 4N (2d + 1) m · (e^A − 1) + w/2 ,

`m = 384 N³` the number of squares of a layer of the torus of the spatial sides `4N` (6.7).
Along a schedule, with `S(k)` and `K_k` as above and `M₀ = 13728`,
let the settings `b(k) ≥ 0` start in the cold
window, `b(0) ≤ c`, and pass every bound, for a compact connected simple group with carrier of
dimension `d`. If at every stage `k`, whenever the boxes of the sides `K_k` and `2 K_k` at
`b(k)` read at most `δ(J(k))` and `δ(J(k) + 1)`, one number `w` bounds the curvature of the
read tilt from `b(k)` to `b(k + 1)` on `[0, 1]`, at the coarse side `2 K_k`, with

    δ(J(k) + 1) + b(k) · 4 K_k (2d + 1) m · ( e^{δ(J(k) + 1)} − 1 ) + w/2  ≤  1/45

and `m = 384 K_k³` (as one statement, `ReadCurvStep`), then the three conclusions hold. The
premise holds no first-order term: it is one bound of a difference of two variances. At the
first stage, with `d = 2`, the first-order part `7680 K_0⁴ b(0) (e^{δ(J(0) + 1)} − 1)` is below
`1.1 · 10⁻³ b(0)` at the depth 4 and below `10⁻³⁴ b(0)` at the depth 5.

**Proven** (`le_second_order_of_second_deriv_le`,
`le_second_order_of_second_deriv_le_where_le`, `swapDefect4D_le_of_readCurv_where_cold`,
`swapDefect4D_le_of_readCurv_where_cold_of_half_box`, `readCurvStepWhereCold_of_forall`,
`swapDefect4D_le_of_readCurvStepWhereCold`,
`simple_gap_along_lastCold_and_tendsto_of_readCurvStepWhereCold_at_the_stage_sides`). *The
curvature of the read tilt is asked only at the tilts at which the two tilted boxes are still
cold.* For a function `f` on the line with two derivatives, `f(0) ≤ a` and `f′(0) ≤ s₀`: if
`f″ ≤ w` on `(0, T)`, then

    f(T)  ≤  a + s₀ T + (w/2) T² .

Let `s₀ ≥ 0`, `w ≥ 0` and a bar `B` with `a + s₀ + w/2 < B`. If `f″(t) ≤ w` at every `t` of
`[0, 1]` at which `f(t) ≤ B`, then `f(1) ≤ a + s₀ + w/2`: the points of `[0, 1]` with `f ≥ B`
would have a first one; up to it the bound of the second order holds, and it reads less than
`B` there. The sign `<` is needed: `f(t) = t³` with `a = s₀ = w = B = 0` meets every other
hypothesis, its second derivative being asked at `t = 0` alone, and has `f(1) = 1`. Along the
read tilt let `D(t)` be the comparison of the two tilted boxes, `D(0) = A(b; N)` and
`D(1) = A(β; 2N)`. For `b ≥ 0`, `β ≥ 0`, a number `s₀ ≥ 0` with `−b · A′(b; N) ≤ s₀`, `w ≥ 0`
and a bar `B` with `A(b; N) + s₀ + w/2 < B`: if `D″(t) ≤ w` at every tilt `t` of `[0, 1]` at
which `D(t) ≤ B`, then

    A(β; 2N)  ≤  A(b; N) + s₀ + w/2 ;

and for a carrier of dimension `d`, at a coarse side `2N`, with `A = A(b; 2N)`, `m = 384 N³`
and `s₀ = b · 4N (2d + 1) m · (e^A − 1)`, the same holds from `A + s₀ + w/2 < B`. Along a
schedule, for a compact connected simple group with carrier of dimension `d`, let the settings
`b(k) ≥ 0` start in the cold window, `b(0) ≤ c`, and pass every bound, with the sides `K_k` on
the base side `M₀ = 13728` and the depths `J(k)` of the block before: if at every stage `k`,
whenever the boxes of the sides `K_k` and `2 K_k` at `b(k)` read at most `δ(J(k))` and
`δ(J(k) + 1)`, one number `w ≥ 0` with

    δ(J(k) + 1) + b(k) · 4 K_k (2d + 1) m · ( e^{δ(J(k) + 1)} − 1 ) + w/2  ≤  1/45

and `m = 384 K_k³` bounds the curvature of the read tilt from `b(k)` to `b(k + 1)`, at the
coarse side `2 K_k`, at every tilt of `[0, 1]` at which the two tilted boxes read at most
`1/44` (as one statement, `ReadCurvStepWhereCold`), then the three conclusions hold. A bound at
every tilt of `[0, 1]` with `w ≥ 0` is a bound at those tilts. The two variances are asked only
of tilted weights whose two boxes read at most `1/44`; a tilt at which they read more does not
enter the premise.

**Proven** (`one_sub_exp_neg_pairDefect_le_rpow_of_weightPath`, `weightPath_mix_leg`,
`readPathStep_of_readShiftStep`, `readPathStep_of_mix_path`,
`swapDefect4D_le_of_readPathStep`,
`simple_gap_along_lastCold_and_tendsto_of_readPathStep_at_the_stage_sides`). *The relative
bound may be asked along any broken path of weights between the two ends, and the rates of its
legs add.* The statements on the read tilt ask their bound along one tilt, the straight one
from the coarse wave read on the fine boxes to the wave of those boxes; by the slope at tilt
zero above, that tilt begins as the coarse wave at a colder setting. A **leg** goes from a pair
of continuous weights `(C_half, C_full)` on the two fine boxes, not negative and of positive
totals, to the pair `(e^{X_half} C_half, e^{X_full} C_full)`, for continuous energies `X_half`
and `X_full`; along it the comparison `D(t)` of the weights `e^{tX} C` has the derivative
`2 ⟨X_half⟩_t − ⟨X_full⟩_t`. Its **rate** is a number `r′ ≥ 0` above some `r` with

    D′(t)  ≤  r · θ(D(t))   where D(t) > 0 and 1 − e^{−D(t)} ≤ 1/46

on `[0, 1)` (`LegRate`). A **path** is a finite chain of legs, each beginning at the pair at
which the one before ends, and its rate is the sum of the rates of its legs (`WeightPath`;
`pairDefect` is the comparison of a pair). Along a path of the rate `r`, for `0 < w < 1`: if
`1 − e^{−D} ≤ w` at its first pair and `w^{e^{−r}} ≤ 1/46`, then at its last pair

    1 − e^{−D}  ≤  w^{e^{−r}} .

The rates add because `(w^{e^{−r₁}})^{e^{−r₂}} = w^{e^{−(r₁ + r₂)}}`. The plane of the two
settings holds such paths. The weight

    exp( τ · S(U) + u · S(B(U)) )

on the fine box, with the setting `τ` on its squares and the setting `u` on the squares of side
two at the doubled sites (`mixWeight`; `mixWeight_pos`, `continuous_mixWeight`,
`integral_mixWeight_pos`), is the coarse wave read on the fine box at `τ = 0` and the wave of
the fine box at `u = 0` (`mixWeight_zero_right`, `mixWeight_zero_left`); and a segment of the
plane `(u, τ)` is a leg, with the energy `dτ · S(U) + du · S(B(U))` (`mixEnergy`,
`continuous_mixEnergy`, `exp_mixEnergy_mul_mixWeight`). The straight tilt is the path of one
leg, from `(b, 0)` to `(0, β)`.

For `b ≥ 0`, `β ≥ 0` and a depth `j`: if a path of a rate `r` with `e^{r} ≤ 2^j + 1` joins the
pair of the coarse waves at `b`, read on the fine boxes of the side `2N`, to the pair of the
waves of those boxes at `β` (as one statement, `ReadPathStep`), and the box of the side `N` at
`b` reads at most `δ(j + 1)`, then the box of the side `2N` at `β` reads at most `1/45`. The
relative form of the step along the read tilt gives that statement, and so does a path in the
plane of the two settings from `(b, 0)` to `(0, β)`. Along a schedule, with `S(k)` and `K_k` as
above and `M₀ = 13728`, let the settings `b(k) ≥ 0` start in the cold window, `b(0) ≤ c`, and
pass every bound.
If at every stage `k`, whenever the boxes of the sides `K_k` and `2 K_k` at `b(k)` read at most
`δ(J(k))` and `δ(J(k) + 1)`, such a path joins `b(k)` to `b(k + 1)` on the boxes of the side
`4 K_k`, with `e^{r} ≤ 2^{J(k)} + 1`, then the three conclusions hold. The corners of the path
may be any continuous positive weights of the two boxes, in the plane of the two settings or
outside it; the sum of the rates may be as large as `log(2^{J(k)} + 1)`, which is `2.83` at the
depth 4 and `3.50` at the depth 5.

**Proven** (`slope_le_of_second_deriv_le_where_pos`,
`le_second_order_of_second_deriv_le_where_rising`,
`le_second_order_of_second_deriv_le_where_le_and_rising`,
`swapDefect4D_le_of_readCurv_where_cold_and_rising`,
`swapDefect4D_le_of_readCurv_where_cold_and_rising_of_slope_nonneg`,
`swapDefect4D_le_of_readCurv_where_cold_and_rising_of_half_box`,
`readCurvStepWhereRising_of_whereCold`, `swapDefect4D_le_of_readCurvStepWhereRising`,
`simple_gap_along_lastCold_and_tendsto_of_readCurvStepWhereRising_at_the_stage_sides`). *The
curvature of the read tilt is asked only at the cold tilts at which the comparison rises.* For
a function `g` on the line with a derivative, `g(0) ≤ s₀`, `s₀ ≥ 0` and `c ≥ 0`: if `g′ ≤ c` at
the points of `(0, T)` at which `g > 0`, then `g(T) ≤ s₀ + c T`; where `g` is not positive
nothing is asked of `g′`. So for `f` with two derivatives, `f(0) ≤ a`, `f′(0) ≤ s₀`, `s₀ ≥ 0`
and `w ≥ 0`: if `f″ ≤ w` at the points of `(0, T)` at which `f′ > 0`, then

    f(T)  ≤  a + s₀ T + (w/2) T² ;

and with a bar `B`, `a + s₀ + w/2 < B`: if `f″(t) ≤ w` at every `t` of `[0, 1]` at which
`f(t) ≤ B` and `f′(t) > 0`, then `f(1) ≤ a + s₀ + w/2`. Along the read tilt, with `D(t)` the
comparison of the two tilted boxes: for `b ≥ 0`, `β ≥ 0`, a number `s₀ ≥ 0` with
`−b · A′(b; N) ≤ s₀`, `w ≥ 0` and a bar `B` with `A(b; N) + s₀ + w/2 < B`: if `D″(t) ≤ w` at
every tilt `t` of `[0, 1]` at which `D(t) ≤ B` and `D′(t) > 0`, then

    A(β; 2N)  ≤  A(b; N) + s₀ + w/2 .

Where the comparison of the coarse boxes does not fall in its own setting, `A′(b; N) ≥ 0`, the
term `s₀` is zero; for a carrier of dimension `d` at a coarse side `2N` it is
`b · 4N (2d + 1) m · (e^A − 1)` with `A = A(b; 2N)`, as before. Along a schedule, for a compact
connected simple group with carrier of dimension `d`, let the settings `b(k) ≥ 0` start in the
cold window, `b(0) ≤ c`, and pass every bound, with the sides `K_k` on the base side
`M₀ = 13728` and the depths `J(k)` as above: if at every stage `k`, whenever the boxes of the
sides `K_k` and `2 K_k` at `b(k)` read at most `δ(J(k))` and `δ(J(k) + 1)`, one number `w ≥ 0`
with

    δ(J(k) + 1) + b(k) · 4 K_k (2d + 1) m · ( e^{δ(J(k) + 1)} − 1 ) + w/2  ≤  1/45

and `m = 384 K_k³` bounds the curvature of the read tilt from `b(k)` to `b(k + 1)`, at the
coarse side `2 K_k`, at every tilt of `[0, 1]` at which the two tilted boxes read at most
`1/44` and their comparison rises (as one statement, `ReadCurvStepWhereRising`), then the three
conclusions hold. The statement asked at every cold tilt gives this one. A tilt at which the
comparison falls or stands does not enter the premise, whatever the two variances are there.

**Proven** (`firstUnread_snd`, `secondUnread_snd`, `firstUnread_fst_of_ne`,
`secondUnread_fst_of_ne`, `pathBlockConf_linkMul_firstUnread`,
`pathBlockConf_linkMul_secondUnread`, `integral_hol_linkMul_firstUnread`,
`integral_hol_linkMul_secondUnread`, `plaquetteHolonomy4D_linkMul_of_ne`,
`exists_unread_link_of_square_off_square`, `integral_hol_mul_hol_mul_comp_pathBlockConf`,
`integral_plaqSum_mul_plaqSum_mul_comp_pathBlockConf`, `tiltVar_readEnergy_zero`,
`readCurv_zero`, `sq_mul_defectCurvature_le_of_readCurv_le`,
`sq_mul_defectCurvature_le_of_readCurv_where_cold`,
`sq_mul_defectCurvature_le_of_readCurv_where_cold_and_rising`,
`sq_mul_defectCurvature_le_of_readCurvStep`,
`sq_mul_defectCurvature_le_of_readCurvStepWhereCold`). *The curvature of the read tilt at tilt
zero is the square of the colder setting times the curvature of the comparison of the coarse
boxes, for every hotter setting: two different fine squares are not correlated with each other
or with the block field.* Let the sides of the fine box be twice the sides of the coarse box. A
square `p` of the fine box at the site `y` in the plane `(μ, ν)`, `μ < ν`, holds two links that
the path block map `B` does not read, one of each of its directions (`firstUnread`,
`secondUnread`): the `μ`-link `(y, μ)` where the `ν`-coordinate of `y` is odd and
`(y + e_ν, μ)` where it is even; the `ν`-link `(y, ν)` where the `μ`-coordinate of `y` is odd
and `(y + e_μ, ν)` where it is even. The site of the first agrees with `y` in every coordinate
other than the `ν`-th, the site of the second in every coordinate other than the `μ`-th. A turn
of either link leaves `B(U)` as it is and carries the square `p` through every turn of the
group. A turn of a link that is none of the four links of a square leaves that square as it
is, and for two different squares `p ≠ q` one of the two unread links of `p` is none of the
four links of `q`: were both links of `q`, the square `q` would lie in the plane of `p`, at a
site that agrees with `y` off `ν` and off `μ`. So for continuous `f`, `g` on the group, every
continuous `F` of the coarse configurations and two squares `p ≠ q` of the fine box

    ∫ f(U_p) g(U_q) F(B(U)) dU  =  ( ∫ f(x) dx ) · ( ∫ g(x) dx ) · ( ∫ F(V) dV ) ,

and with `n` the number of the squares of the fine box

    ∫ ( Σ_p f(U_p) ) ( Σ_q g(U_q) ) F(B(U)) dU  =  ( n ∫ f g + n (n − 1) ∫ f ∫ g ) · ∫ F(V) dV .

For a continuous reading `s` of a square and any real settings `b` and `β`, under the coarse
wave at `b` read on the fine box the energy `E(U) = β S(U) − b S(B(U))` of the read tilt has at
tilt zero the variance

    Var_0(E)  =  β² · n · ( ∫ s² − ( ∫ s )² )  +  b² · Var_b(S) ,

with `Var_b(S)` the variance of `S` in the coarse box at the setting `b` (`actionVariance`).
The two fine boxes of the side `2N` hold `48 (2N)⁴` and `96 (2N)⁴` squares; twice the first
less the second is zero, and for every side `N ≥ 1`

    D″(0)  =  b² · A″(b; N) ,

with `A″` the curvature of the comparison of the coarse boxes in their own setting
(`defectCurvature`): the hotter setting `β` does not enter. With `D(0) = A(b; N)` for `b ≥ 0`
and `D′(0) = −b · A′(b; N)` from the blocks before, none of the value, the slope and the
curvature of the read tilt at tilt zero holds the hotter setting. A bound of the curvature
that is asked at tilt zero is therefore a bound at the coarse box. If `D″(t) ≤ w` at every
tilt `t` of `[0, 1]`, then `b² · A″(b; N) ≤ w`. For `b ≥ 0` and a bar `B` with `A(b; N) ≤ B`:
if `D″(t) ≤ w` at every tilt `t` of `[0, 1]` at which `D(t) ≤ B`, then `b² · A″(b; N) ≤ w`;
and if `b · A′(b; N) < 0`, the same follows from `D″(t) ≤ w` at the tilts `t` of `[0, 1]` at
which `D(t) ≤ B` and `D′(t) > 0`. For a carrier of dimension `d`, `b ≥ 0`, any real `β`, any
depth `j` and a side `N ≥ 1`, the statement `ReadCurvStep` gives

    b² · A″(b; 2N)  ≤  2/45

at the coarse box of the side `2N`, and so does the statement `ReadCurvStepWhereCold` where
that box reads at most `1/44`, `A(b; 2N) ≤ 1/44`.

**Proven** (`integral_two_fn`, `integral_four_hol_mul_comp_pathBlockConf`,
`integral_exp_four_hol_mul_comp_pathBlockConf`). *The four fine squares of a coarse square
reach the block field through the fourfold convolution of their weights.* Write
`(f ⋆ g)(x) = ∫ f(x y⁻¹) g(y) dy` for the convolution of the volume of the group (`hconv`).
For a class function `g`, any function `f` and turns `A`, `B`, `C`, `k` of the group,

    ∫ f( A (c k) B ) g( C (c k)⁻¹ ) dc  =  (g ⋆ f)( A C B ) :

a link shared by two squares, once integrated, joins them. Let the sides of the fine box be
twice the sides of the coarse box, `X` a coarse site with the doubled site `d`, and `μ < ν` a
plane. The coarse square of that plane at `X` encloses the four fine squares of the plane at
`d`, `d + e_μ`, `d + e_ν` and `d + e_μ + e_ν`. For continuous class functions `f₀₀`, `f₁₀`,
`f₀₁`, `f₁₁` on the group and every continuous `F` of the coarse configurations

    ∫ f₀₀(U_d) f₁₀(U_{d+e_μ}) f₀₁(U_{d+e_ν}) f₁₁(U_{d+e_μ+e_ν}) F(B(U)) dU
        =  ∫ ( (f₁₀ ⋆ f₀₀) ⋆ (f₁₁ ⋆ f₀₁) )(V_X) F(V) dV ,

`V_X` the coarse square of the plane at `X`. Nothing is asked of the sides beyond the
doubling. Three of the four fine links at the centre of the coarse square are integrated in
turn: each lies in two of the four squares, no coarse link reads it, and it is none of the
other links of the loop of side two. For a continuous class function `s` and a real `τ`,
with `e = e^{τ s}`,

    ∫ exp( τ · ( s(U_d) + s(U_{d+e_μ}) + s(U_{d+e_ν}) + s(U_{d+e_μ+e_ν}) ) ) F(B(U)) dU
        =  ∫ ( (e ⋆ e) ⋆ (e ⋆ e) )(V_X) F(V) dV :

the weight of a setting `τ` on the four fine squares of a coarse square is carried to that
square as its fourfold convolution.

**Proven** (`fineQuad`, `conv4`, `integral_prod_fineQuad_mul_comp_pathBlockConf`,
`integral_prod_univ_fineQuad_mul_comp_pathBlockConf`, `coarsePlaneSum`, `convLog`,
`continuous_convLog`, `convLog_conj`, `integral_exp_coarsePlaneSum_mul_coarseRead`,
`integral_exp_coarsePlaneSum`, `envDefect_coarsePlaneSum_coarseRead`,
`two_mul_log_integral_exp_coarsePlaneSum_sub_log`). *The fine squares of all the coarse
squares reach the block field together, and a weight on them is a wave of the coarse box.* Let
the sides of the fine box be twice the sides of the coarse box. For a coarse square `P`, of a
plane `μ < ν` at a coarse site with the doubled site `d`, put

    Q_f(P; U)  =  f(U_d) · f(U_{d+e_μ}) · f(U_{d+e_ν}) · f(U_{d+e_μ+e_ν}) ,

the product of a function `f` at the four fine squares that `P` encloses (`fineQuad`), and
`f^{⋆4} = (f ⋆ f) ⋆ (f ⋆ f)` (`conv4`). For a continuous class function `f`, every list `L`
of different coarse squares and every continuous `F` of the coarse configurations

    ∫ ∏_{P ∈ L} Q_f(P; U) · F(B(U)) dU  =  ∫ ∏_{P ∈ L} f^{⋆4}(V_P) · F(V) dV ,

`V_P` the square `P` of the coarse configuration `V`; the same holds with the product over
every coarse square of the box. Nothing is asked of the sides beyond the doubling. The coarse
squares are taken one at a time: the three links that are integrated for `P` end at the centre
of `P`, and no fine square of another coarse square has a corner there.

For a continuous class function `s` let `S_∥(U)` be the sum of `s` over the four fine squares
of every coarse square (`coarsePlaneSum`), and for real `τ` and `b` put

    s_{τ,b}  =  log( (e^{τ s})^{⋆4} )  +  b · s

(`convLog`); it is continuous, and a class function (`continuous_convLog`, `convLog_conj`).
For all real `τ` and `b`

    ∫ e^{τ S_∥(U)} · e^{b S(B(U))} dU  =  ∫ exp( Σ_P s_{τ,b}(V_P) ) dV :

the weight `e^{τ s}` on the fine squares of the coarse planes, beside the wave of the coarse
box at `b` read through `B` (`coarseRead`), has the total of the wave of the coarse box for the
class function `s_{τ,b}` at the setting one (`integral_exp_coarsePlaneSum_mul_coarseRead`),
and with `b = 0` the weight alone has the total for `s_{τ,0}`
(`integral_exp_coarsePlaneSum`). For a class function `s′` write `A[s′](N)` for the comparison
of the waves `exp( Σ_P s′(V_P) )` on the two boxes of the side `N`: twice the logarithm of
the total of the half box less the logarithm of the total of the full box. On the two fine
boxes of the side `2N`, for every side `N ≥ 1` and all real `τ` and `b`, let `D_∥(τ)` be the
same comparison of the weights `e^{τ S_∥} C`, with `C` the wave of the coarse box at `b` read
through `B`. Then

    D_∥(τ)  =  A[ s_{τ,b} ](N)

(`envDefect_coarsePlaneSum_coarseRead`), and with `b = 0` the comparison of the weights
`e^{τ S_∥}` on the two fine boxes of the side `2N` is `A[ s_{τ,0} ](N)`
(`two_mul_log_integral_exp_coarsePlaneSum_sub_log`): for the weight on the fine squares of the
coarse planes, the comparison at the side `2N` is a comparison at the side `N`, for the
logarithm of the fourfold convolution of that weight, at every tilt.

**Proven** (`hconv_affine`, `conv4_affine`,
`integral_prod_fineQuad_affine_mul_comp_pathBlockConf`, `hconv_charPlaq_self`,
`conv4_affine_charPlaq`, `integral_prod_fineQuad_affine_charPlaq_mul_comp_pathBlockConf`).
*For a weight of one character the fourfold convolution is in closed form: the weight
`a + b χ` on the fine squares of the coarse planes is the weight `a⁴ + (b⁴ / d³) χ` on the
coarse squares.* Let `s` be a continuous function on the group and `κ` a real number with
`s ⋆ s = κ s` and with the integral of `s` over the volume of the group equal to zero. For
all real `a`, `b`, `a′`, `b′`

    (a + b s) ⋆ (a′ + b′ s)  =  a a′ + b b′ κ · s ,        (a + b s)^{⋆4}  =  a⁴ + b⁴ κ³ · s

(`hconv_affine`, `conv4_affine`). If `s` is also a class function, then on a fine box whose
sides are twice the sides of the coarse box, for all real `a`, `b` and every continuous `F` of
the coarse configurations,

    ∫ ∏_P Q_{a + b s}(P; U) · F(B(U)) dU  =  ∫ ∏_P ( a⁴ + b⁴ κ³ · s(V_P) ) · F(V) dV ,

both products over every coarse square `P`
(`integral_prod_fineQuad_affine_mul_comp_pathBlockConf`). Let `R` be a continuous unitary
representation of the group, of dimension `d`, whose character `χ` is real. If `d ≥ 1` and
every matrix that commutes with `R` at every element of the group is a multiple of the unit,
then

    χ ⋆ χ  =  χ / d

(`hconv_charPlaq_self`). If `d ≥ 2` and no subspace other than `0` and the whole space is
carried into itself by `R`, the integral of `χ` is zero (`integral_charPlaq_eq_zero`), and
for all real `a`, `b`

    (a + b χ)^{⋆4}  =  a⁴ + (b⁴ / d³) · χ

(`conv4_affine_charPlaq`); and on a fine box whose sides are twice the sides of the coarse
box, for all real `a`, `b` and every continuous `F` of the coarse configurations,

    ∫ ∏_P Q_{a + b χ}(P; U) · F(B(U)) dU  =  ∫ ∏_P ( a⁴ + (b⁴ / d³) · χ(V_P) ) · F(V) dV

(`integral_prod_fineQuad_affine_charPlaq_mul_comp_pathBlockConf`). In the family of the
weights `1 + ε χ` the path block map carries the parameter `ε` of the fine squares of the
coarse planes to the parameter `ε⁴ / d³` of the coarse squares, for every real `ε`, with no
remainder.

**Proven** (`ymExpect4D_hol_site_const`, `continuous_coarsePlaneSum`,
`ymExpect4D_coarsePlaneSum`, `moveEnergy`, `continuous_moveEnergy`, `ymExpect4D_moveEnergy`,
`hasDerivAt_envDefect_wilson_coarsePlaneSum`, `moveDefect`, `moveShift`, `moveCurv`,
`hasDerivAt_moveDefect`, `hasDerivAt_moveShift`, `moveShift_zero`, `moveDefect_zero`,
`moveDefect_one`, `swapDefect4D_convLog_le_of_moveCurv_le`,
`swapDefect4D_le_convLog_of_le_moveCurv`,
`abs_swapDefect4D_sub_convLog_le_of_abs_moveCurv_le`). *Under the wave of the fine box the
squares of the coarse planes carry a quarter of the mean of the action, so moving the setting
onto them does not change the comparison to the first order; the two ends of the move differ
by the curvature along it.* On a torus, under the wave of a function `s` at a real setting
`β`, the mean of a function `f` of a square does not depend on the site of the square
(`ymExpect4D_hol_site_const`). Let `s` be continuous, and let the sides of the fine box be
twice the sides of the coarse box. For a continuous `f` write `S[f]` for the sum of `f` over
all the fine squares and `S_∥[f]` for its sum over the four fine squares of every coarse
square (`continuous_coarsePlaneSum`). Under the wave of the fine box at every real `β`

    ⟨ S_∥[f] ⟩  =  ¼ · ⟨ S[f] ⟩

(`ymExpect4D_coarsePlaneSum`): one fine square of four lies in a coarse plane. For a side
`N ≥ 1`, take the two fine boxes of the side `2N` with their waves at `β` and the energies
`S_∥`: the comparison of the tilted weights has, at tilt zero, the derivative

    ¼ · A′(β; 2N)

(`hasDerivAt_envDefect_wilson_coarsePlaneSum`), a quarter of the slope of the comparison in
the setting. Put

    M(U)  =  β · ( 4 S_∥(U) − S(U) )

(`moveEnergy`, `continuous_moveEnergy`): the weight `e^{tM}` times the wave at `β` has the
setting `(1 − t) β` on every fine square and `4 t β` more on the squares of the coarse planes;
at `t = 1` it has the setting `4β` on those squares and nothing on the others. Under the wave
of the fine box at `β` the mean of `M` is zero (`ymExpect4D_moveEnergy`). On the two fine
boxes of the side `2N` let `D_M(t)` be the comparison of the weights `e^{tM}` times the wave
at `β` (`moveDefect`). Its derivative at every tilt is twice the tilted mean of `M` on the
half box less its tilted mean on the full box (`moveShift`, `hasDerivAt_moveDefect`), and the
derivative of that is the same expression with the tilted variances (`moveCurv`,
`hasDerivAt_moveShift`); write `D_M′` and `D_M″` for the two. For every real `β`

    D_M′(0)  =  0

(`moveShift_zero`); for `β ≥ 0`

    D_M(0)  =  A(β; 2N)

(`moveDefect_zero`); and for a class function `s` and every real `β`

    D_M(1)  =  A[ s_{4β,0} ](N)

(`moveDefect_one`), the comparison of the coarse boxes of the side `N` for the logarithm of
the fourfold convolution of `e^{4β s}`. For a continuous class function `s`, a setting
`β ≥ 0` and a real `w`: if `D_M″ ≤ w` on `(0, 1)`, then

    A[ s_{4β,0} ](N)  ≤  A(β; 2N)  +  w / 2

(`swapDefect4D_convLog_le_of_moveCurv_le`); if `D_M″ ≥ −w` on `(0, 1)`, then

    A(β; 2N)  ≤  A[ s_{4β,0} ](N)  +  w / 2

(`swapDefect4D_le_convLog_of_le_moveCurv`); and if `|D_M″| ≤ w` on `(0, 1)`, the two
comparisons differ by at most `w / 2`
(`abs_swapDefect4D_sub_convLog_le_of_abs_moveCurv_le`). No order between the two ends is
stated: each of the three bounds asks a bound of the curvature along the move.

**Proven** (`OffPlane`, `TwoOddLink`, `twoOddLink_firstUnread`, `twoOddLink_secondUnread`,
`hol_linkMul_of_twoOdd`, `pathBlockConf_linkMul_of_twoOdd`,
`coarsePlaneSum_linkMul_of_twoOdd`, `offPlaneSet`, `offPlaneCount`, `offPlaneSum`,
`plaqSum_eq_coarsePlaneSum_add_offPlaneSum`, `card_plaquette4D_eq_add_offPlaneCount`,
`integral_hol_mul_of_offPlane`, `integral_hol_mul_hol_mul_of_offPlane`,
`integral_offPlaneSum_mul`, `integral_offPlaneSum_mul_offPlaneSum_mul`,
`tiltMean_offPlaneSum_zero`, `tiltVar_offPlaneSum_zero`, `offPlaneCount_full`,
`hasDerivAt_envDefect_offPlaneSum_zero`, `two_mul_tiltVar_offPlaneSum_zero_sub`,
`planeDefect`, `planeShift`, `planeCurv`, `planeDefect_eq_swapDefect4D`,
`hasDerivAt_planeDefect`, `hasDerivAt_planeShift`, `hasDerivAt_swapDefect4D_convLog`,
`moveShift_one`, `moveCurv_one`, `swapDefect4D_le_convLog_sub_planeShift_of_moveCurv_le`,
`swapDefect4D_convLog_le_add_planeShift_of_le_moveCurv`, `convLog_bracket_of_le_moveCurv`,
`convLog_bracket_of_moveCurv_le`). *A fine square off the coarse planes holds two links that no
square of a coarse plane holds and that the block map does not read; under every continuous
weight that the turns of those links do not change, the integral of a function of such a
square is its Haar integral times the total of the weight, and two such squares are not
correlated; and at its moved end the move has the slope and the curvature of the comparison
under the weight on the squares of the coarse planes alone.* Let the sides of the fine box be
twice the sides of the coarse box. A fine
square at the site `y` in the plane `(μ, ν)` is off the coarse planes where a coordinate of
`y` other than the `μ`-th and the `ν`-th is odd (`OffPlane`). Write `S_⊥[f]` for the sum of a
function `f` over the squares off the coarse planes and `n_⊥` for their number
(`offPlaneSet`, `offPlaneSum`, `offPlaneCount`). For every `f` and every configuration

    S[f](U)  =  S_∥[f](U)  +  S_⊥[f](U)

(`plaqSum_eq_coarsePlaneSum_add_offPlaneSum`): a fine square is one of the four fine squares
of a coarse square, or it is off the coarse planes. The number of the fine squares is four
times the number of the coarse squares plus `n_⊥` (`card_plaquette4D_eq_add_offPlaneCount`),
and for every side `N ≥ 1` the full fine box of the side `2N` has twice the `n_⊥` of the half
fine box (`offPlaneCount_full`).

Call a link doubly odd where two coordinates of its site, other than its direction, are odd
(`TwoOddLink`). The two unread links of a square off the coarse planes are doubly odd
(`twoOddLink_firstUnread`, `twoOddLink_secondUnread`). A turn of a doubly odd link leaves
every fine square that is not off the coarse planes as it is (`hol_linkMul_of_twoOdd`),
leaves the block field `B(U)` (`pathBlockConf_linkMul_of_twoOdd`), and leaves `S_∥[s]` for
every function `s` (`coarsePlaneSum_linkMul_of_twoOdd`). Let `Φ` be a continuous function
of the fine configurations that no turn of a doubly odd link changes. For a continuous `f`
and a square `p` off the coarse planes

    ∫ f(U_p) Φ(U) dU  =  ( ∫ f(x) dx ) · ∫ Φ(U) dU

(`integral_hol_mul_of_offPlane`); for continuous `f`, `g` and two squares `p ≠ q` off the
coarse planes

    ∫ f(U_p) g(U_q) Φ(U) dU  =  ( ∫ f(x) dx ) · ( ∫ g(x) dx ) · ∫ Φ(U) dU

(`integral_hol_mul_hol_mul_of_offPlane`); and for continuous `f`, `g`

    ∫ S_⊥[f] Φ dU  =  n_⊥ ∫ f · ∫ Φ dU ,
    ∫ S_⊥[f] S_⊥[g] Φ dU  =  ( n_⊥ ∫ f g + n_⊥ (n_⊥ − 1) ∫ f ∫ g ) · ∫ Φ dU

(`integral_offPlaneSum_mul`, `integral_offPlaneSum_mul_offPlaneSum_mul`). So under a
continuous weight `C` of nonzero total that no turn of a doubly odd link changes, for a
continuous `f`, the mean of `S_⊥[f]` is `n_⊥ ∫ f` and its variance is
`n_⊥ ( ∫ f² − ( ∫ f )² )` (`tiltMean_offPlaneSum_zero`, `tiltVar_offPlaneSum_zero`). On the two
fine boxes of the side `2N`, `N ≥ 1`, take two continuous weights that no turn of a doubly
odd link changes, and a continuous `f`. If the two weights are nonnegative and of positive
total, the comparison of the weights tilted by `S_⊥[f]` has the derivative zero at tilt zero
(`hasDerivAt_envDefect_offPlaneSum_zero`). If the two weights have nonzero totals, twice the
variance of `S_⊥[f]` on the half box less its variance on the full box is zero
(`two_mul_tiltVar_offPlaneSum_zero_sub`).

For a function `s` and a side `N ≥ 1` let `D_P(τ)` be the comparison of the weights
`e^{τ S_∥}` on the two fine boxes of the side `2N`, with no other weight (`planeDefect`),
`D_P′(τ)` twice the tilted mean of `S_∥` on the half box less its tilted mean on the full box
(`planeShift`), and `D_P″(τ)` the same with the tilted variances (`planeCurv`). For a
continuous `s` and every real `τ`, `D_P′(τ)` is the derivative of `D_P` at `τ` and `D_P″(τ)`
the derivative of `D_P′` at `τ` (`hasDerivAt_planeDefect`, `hasDerivAt_planeShift`). For a
continuous class function `s` and every real `τ`

    D_P(τ)  =  A[ s_{τ,0} ](N)

(`planeDefect_eq_swapDefect4D`), so the function `τ ↦ A[ s_{τ,0} ](N)` has the derivative
`D_P′(τ)` at `τ` (`hasDerivAt_swapDefect4D_convLog`). At the moved end of the move, for a
continuous `s`, every real `β` and every side `N ≥ 1`,

    D_M′(1)  =  3β · D_P′(4β) ,        D_M″(1)  =  9β² · D_P″(4β)

(`moveShift_one`, `moveCurv_one`). For a continuous class function `s`, a setting `β ≥ 0`, a
side `N ≥ 1` and a real `w`: if `D_M″ ≤ w` on `(0, 1)`, then

    A(β; 2N)  ≤  A[ s_{4β,0} ](N)  −  3β · D_P′(4β)  +  w / 2

(`swapDefect4D_le_convLog_sub_planeShift_of_moveCurv_le`), and `A[ s_{4β,0} ](N)` lies
between `A(β; 2N) + 3β · D_P′(4β) − w / 2` and `A(β; 2N) + w / 2`
(`convLog_bracket_of_moveCurv_le`); if `D_M″ ≥ −w` on `(0, 1)`, then

    A[ s_{4β,0} ](N)  ≤  A(β; 2N)  +  3β · D_P′(4β)  +  w / 2

(`swapDefect4D_convLog_le_add_planeShift_of_le_moveCurv`), and `A[ s_{4β,0} ](N)` lies
between `A(β; 2N) − w / 2` and `A(β; 2N) + 3β · D_P′(4β) + w / 2`
(`convLog_bracket_of_le_moveCurv`). Each of these bounds asks a one-sided bound of the
curvature along the move.

**Proven** (`ymExpect4D_hol_mul_site_const`, `ymExpect4D_coarsePlaneSum_mul`,
`ymExpect4D_coarsePlaneSum_mul_plaqSum`, `tiltVar_moveEnergy_zero`, `wilsonPlaneDefect`,
`wilsonPlaneShift`, `wilsonPlaneCurv`, `hasDerivAt_wilsonPlaneDefect`,
`hasDerivAt_wilsonPlaneShift`, `wilsonPlaneDefect_zero`, `wilsonPlaneShift_zero`,
`moveCurv_zero`). *Under the wave of the fine box, against every continuous function that
the translations of the torus leave, the squares of the coarse planes carry a quarter of the
mean of the sum of a continuous function over all the squares; so their cross moment with
the action is a quarter of the second moment of the action, and at Wilson's end the
curvature of the move is `β²` times sixteen times the curvature of the tilt by those squares
less twice the variance of the action on the half box less its variance on the full box.*
On a torus, under the wave of a function `s` at a real setting `β`, let `H` be a function of
the configurations that every translation of the torus leaves. For a function `f` of a
square, the mean of `f(U_p) H(U)` does not depend on the site of the square `p`
(`ymExpect4D_hol_mul_site_const`). Let the sides of the fine box be twice the sides of the
coarse box, let `s` be continuous and `β` real. For a continuous `f` and a continuous `H`
that every translation of the torus leaves

    ⟨ S_∥[f] · H ⟩  =  ¼ · ⟨ S[f] · H ⟩

(`ymExpect4D_coarsePlaneSum_mul`), and for continuous `f`, `g`

    ⟨ S_∥[f] · S[g] ⟩  =  ¼ · ⟨ S[f] · S[g] ⟩

(`ymExpect4D_coarsePlaneSum_mul_plaqSum`): the sum over all the squares is left by every
translation. So under the wave at `β` the energy `M = β · ( 4 S_∥ − S )` of the move has the
variance

    Var_β(M)  =  β² · ( 16 Var_β(S_∥) − Var_β(S) )

(`tiltVar_moveEnergy_zero`), where `Var_β(S)` is the variance of the action of the fine box
(`actionVariance`) and `Var_β(S_∥)` the variance of `S_∥[s]` under the same wave.

For a side `N ≥ 1` let `D_W(t)` be the comparison of the weights `e^{t S_∥}` times the wave
at `β` on the two fine boxes of the side `2N` (`wilsonPlaneDefect`), `D_W′(t)` twice the
tilted mean of `S_∥` on the half box less its tilted mean on the full box
(`wilsonPlaneShift`), and `D_W″(t)` the same with the tilted variances (`wilsonPlaneCurv`).
For a continuous `s`, every real `β` and every real `t`, `D_W′(t)` is the derivative of `D_W`
at `t` and `D_W″(t)` the derivative of `D_W′` at `t` (`hasDerivAt_wilsonPlaneDefect`,
`hasDerivAt_wilsonPlaneShift`). For `β ≥ 0`

    D_W(0)  =  A(β; 2N)

(`wilsonPlaneDefect_zero`), and for a continuous `s` and every real `β`

    D_W′(0)  =  ¼ · A′(β; 2N)

(`wilsonPlaneShift_zero`). At Wilson's end of the move, for a continuous `s`, every real `β`
and every side `N ≥ 1`,

    D_M″(0)  =  β² · ( 16 D_W″(0) − ( 2 Var_half(S) − Var_full(S) ) )

(`moveCurv_zero`), where `2 Var_half(S) − Var_full(S)` is twice the variance of the action on
the half fine box less its variance on the full fine box, under the waves at `β`
(`defectCurvature` at the side `2N`).

**Proven** (`LayIdx`, `laySlab`, `layCoef`, `layTime`, `layStep`, `laySlab_length`,
`meanWord_laySlab`, `layTime_lt`, `layCoef_nonneg`, `slabMono_laySlab`, `lay`,
`slabPoly_laySlab`, `lay_shift0Conf`, `lay_reflLinkConfig0`, `sum_lay`, `sum_plaqW`,
`plaqW_bounds`, `layC`, `layC_nonneg`, `lay_bounds`, `abs_lay_le`, `continuous_lay`,
`expect_affine_sq_sub`, `layMean`, `layPair`, `expect_lay`, `expect_lay_mul_lay`,
`layPair_neg`, `sq_mul_actionVariance_eq_sum_layPair`). *The variance of the action on a torus
is a sum, over the distances in time, of the covariances of two layers that are their own
mirrors.* On a torus with `L` stops on the time knob and a slice `M`, the mirror layer `Λ(τ)`
at the stop `τ` is the sum of the variables `β · (d + 1 + s)` of the squares that stand on the
links of the slice `τ` and reach the slice `τ + 1`, plus half of that sum over the squares of
the slice `τ`, plus half of it over the squares of the slice `τ + 1` (`lay`). For `L ≥ 2` the
layer at the stop `0` is the polynomial of a family of slabs of width one, with the weight `1`
on the squares that stand on links and `1/2` on the squares of each of the two slices. A shift
of the configuration by `j` stops turns `Λ(τ)` into `Λ(τ + j)`, and the reflection through
the slice `0` turns `Λ(0)` into `Λ(−1)`: the layer is its own mirror. For `β ≥ 0`,
`0 ≤ Λ(τ) ≤ C` with `C = c · β · (2d + 1)`, `c` the number of the links plus the number of
the squares of a slice (`layC`). The layers add up to the action: with `S` the sum of `s` over
the `n` squares of the torus,

    Σ_τ Λ(τ)  =  β · S  +  β · (d + 1) · n .

For every real setting `β` write `m = ⟨Λ(0)⟩` and `P(g) = ⟨Λ(0) Λ(g)⟩` for the means under
the wave at `β` (`layMean`, `layPair`). Then `⟨Λ(k)⟩ = m` and `⟨Λ(k) Λ(l)⟩ = P(l − k)` at
all stops `k`, `l`, `P(−g) = P(g)`, and

    β² · Var_β(S)  =  L · Σ_{g mod L} ( P(g) − m² ) .

**Proven** (`comb_block_transpose_mul_trace_cross`, `comb_pair_cs`, `poly_pair_cs`,
`wilson_pair_cs`, `sliceB_zero_eq`, `layerB_zero_eq`, `sliceB_single`, `layerB_single`,
`slabC_laySlab`, `sum_abs_layCoef_mul_slabC`, `meanE_laySlab`, `pairE_laySlab`,
`layMean_bounds`, `layPair_bounds`, `layPair_antipodal_le`, `layPair_cluster`). *The reflected
pairs of a family of slabs obey a Cauchy–Schwarz inequality; two mirror layers at opposite
stops of a circle are no more correlated than two nearer ones; and far apart their covariance
falls at the rate of a comparison.* For a family of slabs of one width `w` with real weights
and a setting `β ≥ 0`, write `E(x, y)` for the mean, on the torus with
`L = 2 (w + 1) + x + y` stops, of the product of the polynomial of the family reflected
through a slice and the same polynomial shifted, with `x` free slices between the two slabs
and `y` free slices on the other side of the circle (`pairE`). If
`L = 2 (u + w + 1 + v) = 2 (u′ + w + 1 + v′)`, then

    E(u + u′, v + v′)²  ≤  E(2u, 2v) · E(2u′, 2v′)

(`wilson_pair_cs`): at every truncation the three means are traces of blocks of the transfer
matrix, and the inequality is the Cauchy–Schwarz inequality of the trace of a product of two
blocks (`comb_pair_cs`, `poly_pair_cs`). For the family of the mirror layer, on a torus with
`L = 4 + x + y` stops, `E(x, y) = P(x + 2)`, the mean of the family is `m` and its constant
is `C`; for `β ≥ 0`, `0 ≤ m ≤ C` and `0 ≤ P(g) ≤ C²`. On a circle of `2N` stops, for
`β ≥ 0` and every `u` with `u + 2 ≤ N`,

    P(N)  ≤  P(2u + 2) :

the product of the two mirror layers `N` stops apart has a mean at most that of two layers
`2u + 2` stops apart. On a circle of `L = 4 + h + g′` stops over a slice `M`, let `A₀` be the
comparison of the tori with `n₀` and `2 n₀` stops over `M`. Where `0 ≤ A₀ < log 2`,
`n₀ ≤ g′ + 1` and `β ≥ 0`,

    | P(h + 2) − m² |  ≤  ( e^{A₀} − 1 )^{h/n₀} · C²  +  12 · C² · ( e^{A₀} − 1 )^{⌊(g′ + 1)/n₀⌋}

(`layPair_cluster`).

**Proven** (`hol_congr_time`, `hol_congr_space`, `lay_congr_of_slabClosed`,
`plaqW_gaugeTransform4D`, `lay_gaugeTransform4D`, `lay_pullConfig`, `box_layMean_shift`,
`box_layPair_shift`, `sum_zmod_eq_sum_range`, `sum_half_sub_sum_full_le`,
`card_link3D_and_plaquette3D_slice4`, `layC_slice4`,
`defectCurvature_eq_two_mul_actionVariance_sub`, `sq_mul_defectCurvature_le_of_le`,
`defectCurvature_le_of_le`, `readCurv_zero_le_of_le`). *The curvature of the comparison at an
even side is bounded from above by the reading of the box of half the side, and so is the
curvature of the read tilt at tilt zero.* The mirror layer at the stop `q + k` reads only the
links of the closed slab of the slices `q, …, q + w` where `k + 1 ≤ w`; it does not change
under a re-basing; and read in the configuration pulled back from a torus with another number
of stops it is the mirror layer of that torus at the stop `p + k`, where `k + 1` is below the
number of the stops. Take the slice of the spatial sides `4N`, on which
`C = 384 · N³ · β · (2d + 1)`, the half box with `2N` stops and the full box with `4N` stops,
and write `m₂`, `P₂` and `m₄`, `P₄` for the mean and the pairs of the mirror layer on the
two. Where the box of the side `N` reads at most `r ≤ 1/40` at a setting `β ≥ 0`,

    | m₄ − m₂ |  ≤  3 · C · ( e^{43 r} − 1 ) ,      | P₄(g) − P₂(g) |  ≤  3 · C² · ( e^{43 r} − 1 )   for g + 1 ≤ N

(`box_layMean_shift`, `box_layPair_shift`). For `β > 0` the curvature of the comparison of
the side `2N` in the setting is twice the variance of `S` on the half box less its variance
on the full box (`defectCurvature_eq_two_mul_actionVariance_sub`), so by the statement on the
variance

    β² · A″(β; 2N)  =  4N · ( Σ_{g mod 2N} ( P₂(g) − m₂² )  −  Σ_{g mod 4N} ( P₄(g) − m₄² ) ) .

The distances `g` and `−g` with `g + 1 ≤ N` stand in both sums and are compared between the
two boxes. On the full circle two layers at a distance `N ≤ g ≤ 3N` have at least `N − 1`
free slices on one side, and their covariances fall by the decay of the statement before with
`n₀ = N`, the comparison `A₀(β; N)` being at most `43 r`. One distance is left, `g = N` on
the half circle, with `N − 2` free slices on both sides; by the statement before, its pair is
at most a nearer one. For `β > 0`, a side `N ≥ 4` and a reading `A(β; N) ≤ r` with
`r ≤ 1/86`,

    β² · A″(β; 2N)  ≤  4N · (44N + 35) · C² · (86 r)^{(N − 4)/N} ,

    A″(β; 2N)  ≤  589824 · N⁷ · (44N + 35) · (2d + 1)² · (86 r)^{(N − 4)/N}

(`sq_mul_defectCurvature_le_of_le`, `defectCurvature_le_of_le`). The factor in front is of
the order of `N⁸`: the bound is small where the reading of the box of half the side is small
against `N⁻⁸`. With `D″(0) = b² · A″(b; 2N)` at the coarse side `2N`, for a colder setting
`b > 0`, every hotter setting `β`, `N ≥ 4` and a reading `A(b; N) ≤ r` with `r ≤ 1/86`,

    D″(0)  ≤  589824 · N⁷ · (44N + 35) · ( b · (2d + 1) )² · (86 r)^{(N − 4)/N}

(`readCurv_zero_le_of_le`).

**Proven** (`sq_layMean_le_layPair`, `neg_le_sq_mul_defectCurvature_of_le`,
`abs_sq_mul_defectCurvature_le_of_le`, `abs_defectCurvature_le_of_le`,
`abs_defectSlope_sub_le_of_le`, `abs_readCurv_zero_le_of_le`). *At an even half side the
curvature of the comparison is bounded from below by the same number, so its absolute value has
that bound, and the slope of the comparison is nearly constant where the box of half the side
stays cold.* On a circle of `L = 2 (u + 2 + v)` stops, for `β ≥ 0`, the covariance of two
mirror layers `2u + 2` stops apart is not negative,

    m²  ≤  P(2u + 2)

(`sq_layMean_le_layPair`): the two layers are a reflected pair with an even number of free
slices on each side. On the circle of `2N` stops with `N` even this is the pair at opposite
stops, `u = v = (N − 2)/2`. In the count of the statement before, the differences of the near
distances and the covariances of the far distances are bounded in absolute value, and the one
term that was bounded from above alone, the pair at opposite stops of the half circle, is not
negative. So for `β > 0`, an even side `N ≥ 4` and a reading `A(β; N) ≤ r` with `r ≤ 1/86`,

    − 4N · (44N + 35) · C² · (86 r)^{(N − 4)/N}  ≤  β² · A″(β; 2N) ,

    | β² · A″(β; 2N) |  ≤  4N · (44N + 35) · C² · (86 r)^{(N − 4)/N} ,

    | A″(β; 2N) |  ≤  589824 · N⁷ · (44N + 35) · (2d + 1)² · (86 r)^{(N − 4)/N} ,

with `C = 384 · N³ · β · (2d + 1)` (`neg_le_sq_mul_defectCurvature_of_le`,
`abs_sq_mul_defectCurvature_le_of_le`, `abs_defectCurvature_le_of_le`). On a stretch of settings
`0 < β₁ ≤ β₂` on which the box of the side `N` reads at most `r ≤ 1/86` at every setting, for
an even `N ≥ 4`, the slope of the comparison of the side `2N` moves by at most that bound times
the length of the stretch,

    | A′(β₂; 2N) − A′(β₁; 2N) |  ≤  589824 · N⁷ · (44N + 35) · (2d + 1)² · (86 r)^{(N − 4)/N} · (β₂ − β₁)

(`abs_defectSlope_sub_le_of_le`). And for a colder setting `b > 0`, every hotter setting `β`,
an even `N ≥ 4` and a reading `A(b; N) ≤ r` with `r ≤ 1/86`,

    | D″(0) |  ≤  589824 · N⁷ · (44N + 35) · ( b · (2d + 1) )² · (86 r)^{(N − 4)/N}

(`abs_readCurv_zero_le_of_le`).

The one-sided loss does not rise with the depth. Carry both coarser boxes once more, through
continuous kernels `R_half`, `R_full` of unit integral with `R_full ≥ 0`, the carried `C_full`
positive. The mean of `ρ_half` is the same at every depth, and the mean of `log ρ_full` does
not fall: for every continuous weight `C ≥ 0`, every continuous `ρ > 0` and every continuous
kernel `R ≥ 0` of unit integral, with `R F` the weight `F` carried through `R` and `R C > 0`,

    ∫ C log ρ  ≤  ∫ (R C) · log( R(C ρ) / R C ).

So the loss `2 log ⟨ρ_half⟩ − ⟨log ρ_full⟩` at the deeper boxes is at most the loss before; at
every depth it is at least `A(β_f; 2N) − A(β_c; N)` (6.2). Along a tower of common block steps
the one-sided losses fall and stay above that difference.

*The rise of the comparison between two settings, and the crossing to a threshold as one
inequality among means of `S`.* By the statement on the anchor above, everything below a
threshold `β_uv` is one cold box at one setting at or above it. From a cold box below the
threshold, that cold box is one inequality among finitely many means of `S`, all at one side.
Write `E_h(β; N)` and `E_f(β; N)` for the means of `S` under the wave at the setting `β` in
the box of half the length and in the box of the full length of the side `N`
(`meanActionHalf`, `meanActionFull`); the slope of 4.1 is
`A′(β; N) = 2 · E_h(β; N) − E_f(β; N)`.

**Proven** (`swapDefect4D_sub_le_mixed_means`, `mixed_means_le_swapDefect4D_sub`,
`swapDefect4D_sub_eq_integral_defectSlope`, `swapDefect4D_eq_integral_defectSlope`,
`swapDefect4D_sub_le_of_defectSlope_le`). For every compact group, every continuous `s`, every
side `N` and all settings `y, y′ ≥ 0`, in either order,

    (y′ − y) · ( 2 · E_h(y; N) − E_f(y′; N) )  ≤  A(y′; N) − A(y; N)
                                               ≤  (y′ − y) · ( 2 · E_h(y′; N) − E_f(y; N) ) .

For `0 ≤ y ≤ y′` the rise is the integral of the slope,

    A(y′; N) − A(y; N)  =  ∫_y^{y′} A′(t; N) dt ,        A(y; N)  =  ∫_0^y A′(t; N) dt ,

and if `A′(t; N) ≤ K` at every setting `t` of `[y, y + h]`, with `y, h ≥ 0`, then
`A(y + h; N) − A(y; N) ≤ K · h`.

The steps. The logarithm of the total of a box lies above each of its tangent lines in the
setting, and the slope of the tangent line at a setting is the mean of `S` there
(`log_wilsonPartition4D_tangent`). For the upper bound the tangent line is taken at `y′` for
the box of half the length and at `y` for the box of the full length; for the lower bound the
two settings are exchanged. No derivative of the comparison is taken, so the setting zero is
allowed.

**Proven** (`node_nonneg`, `meanSums_enclose`, `upperMeanSum_sub_lowerMeanSum`,
`lowerMeanSum_le_upperMeanSum`, `abs_meanActionHalf_le`, `abs_meanActionFull_le`,
`upperMeanSum_sub_lowerMeanSum_le`, `exists_meanSums_width_lt`,
`sub_lt_iff_exists_upperMeanSum_lt`, `lt_sub_iff_exists_lt_lowerMeanSum`,
`tendsto_upperMeanSum`, `tendsto_lowerMeanSum`, `upperMeanSum_zero_step`,
`lowerMeanSum_zero_step`, `carrier_upperMeanSum_le`). Cut a step `h ≥ 0` from a setting
`y ≥ 0` in `n ≥ 1` equal parts, with the nodes `t_i = y + i · h/n`, which are not negative,
and put

    U_n(y, h; N)  =  Σ_{i<n} (h/n) · ( 2 · E_h(t_{i+1}; N) − E_f(t_i; N) )        (`upperMeanSum`),
    V_n(y, h; N)  =  Σ_{i<n} (h/n) · ( 2 · E_h(t_i; N) − E_f(t_{i+1}; N) )        (`lowerMeanSum`).

For every compact group, every continuous `s` and every side `N`,

    V_n(y, h; N)  ≤  A(y + h; N) − A(y; N)  ≤  U_n(y, h; N) ,
    U_n − V_n  =  (h/n) · ( 2 · ( E_h(y + h; N) − E_h(y; N) ) + ( E_f(y + h; N) − E_f(y; N) ) ) .

The difference is not negative, because the means of `S` do not fall as the dial is turned
up. For `|s| ≤ B` the two means are at most `48 · B · N⁴` and `96 · B · N⁴` in absolute
value at every setting, so the difference is at most `384 · B · N⁴ · h/n`; and it is below
every `ε > 0` from some `n` on. So the two sums are exact: the rise `A(y + h; N) − A(y; N)` is
below a number `r` if and only if some `U_n` is below `r`, it is above `r` if and only if
some `V_n` is above `r`, and both sums tend to the rise as `n` grows. Over the step zero both
sums are zero. For a carrier of dimension `d`, `U_n(y, h; N) ≤ 96 · d · N⁴ · h`.

The steps. Each part of the mesh is one use of the statement before, between two neighbouring
nodes, and the rises over the parts add to the rise over the step. In `U_n − V_n` the sum
telescopes.

**Proven** (`cold_double_of_upperMeanSum_add_le`, `cold_double_of_upperMeanSum`,
`cold_double_of_base_box_and_upperMeanSum`, `cold_double_of_base_box_and_defectSlope_le`,
`cold_ladder_of_upperMeanSums`, `carrier_cold_double_of_step_le`, `onePartStep_nonneg`,
`carrier_cold_ladder_of_onePartSteps`, `sum_onePartStep`,
`lastColdOf_add_le_double_of_upperMeanSum`, `lastColdOf_dyadic_ge_of_upperMeanSums`). For every
compact group and every continuous unitary representation, with `s` the real part of its
character, and for `y, h ≥ 0` and `n ≥ 1`:
(i) *One upper sum doubles a box.* If `A(y; N) + U_n(y, h; N) ≤ 1/75`, the box of side `2·N`
is cold at `y + h`. So a cold box of side `N` at `y` with `U_n(y, h; N) ≤ 1/1200` gives a cold
box of side `2·N` at `y + h`. And a cold box of side `N₀ ≥ 1` at a setting `β₀ ≥ 0` gives, for
every side `N ≥ 32 · N₀`, a cold box of side `2·N` at `β₀ + h` as soon as
`U_n(β₀, h; N) ≤ 1/84`, or as soon as `A′(t; N) ≤ K` on `[β₀, β₀ + h]` with `K · h ≤ 1/84`.
Here `1/84 = 1/75 − 1/700`: the side `N` reads at most `1/700` at `β₀` (as in 4.1 (d)), and
a side that reads at most `1/75` at a setting has a cold double there
(`swapDefect4D_double_of_le_seventy_five`). These statements ask means of `S` at the nodes of
one side, and no variance.
(ii) *Finitely many steps add.* If the box of side `M` is cold at `y₀ ≥ 0` and, at every rung
`k < K`, one upper sum of the side `2^k · M` from `y₀ + h_0 + … + h_{k−1}` over a step
`h_k ≥ 0` is at most `1/1200`, the box of side `2^K · M` is cold at `y₀ + h_0 + … + h_{K−1}`.
For a compact connected simple Lie group, an upper sum of the side `N ≥ 1` from its last cold
setting over a step `h ≥ 0` that is at most `1/1200` gives
`lastColdOf G L N + h ≤ lastColdOf G L (2·N)`, and `K` doublings of a base side `M ≥ 1`, each
with such a sum, give `lastColdOf G L M + h_0 + … + h_{K−1} ≤ lastColdOf G L (2^K · M)`.
(iii) *The steps that ask nothing.* For a carrier of dimension `d`, a cold box of side `N` at
`y ≥ 0` and a step `h ≥ 0` with `115200 · d · N⁴ · h ≤ 1` give a cold box of side `2·N` at
`y + h`: it is the mesh of one part, with `U_1 ≤ 96 · d · N⁴ · h ≤ 1/1200`. For the doubled
side this forward stretch is longer than that of `carrier_cold_persists` (4.1 (c)); the
sixteenfold side of 4.1 (c) reaches farther. So from a cold box of side `M` at `y₀ ≥ 0`, with
the steps `δ_k = 1/(115200 · d · (2^k · M)⁴)` (`onePartStep`), for every `K`

    A( y₀ + δ_0 + … + δ_{K−1} ;  2^K · M )  ≤  1/80 ,
    δ_0 + … + δ_{K−1}  =  ( 1 − 16^{−K} ) / ( 108000 · d · M⁴ )        (d, M ≥ 1):

with no hypothesis on the wave, these doublings carry a cold box of side `M` less than
`1/(108000 · d · M⁴)` along the dial, however many are taken.

**Proven** (`exists_side_swapDefect4D_lt`, `interpolationBound_mono`,
`exists_coldCoupling_ge_of_interpolationBound`, `interpolationBound_of_coldCoupling_ge`,
`exists_coldCoupling_ge_iff_interpolationBound`, `interpolationBound_iff_of_levels`,
`interpolationBound_of_defectSlope_le`, `unboundedCold_iff_forall_interpolationBound`,
`exists_coldCoupling_ge_iff_interpolationBound_from_zero`,
`unboundedCold_iff_forall_interpolationBound_from_zero`,
`simple_exists_coldCoupling_ge_iff_interpolationBound`,
`simple_unboundedCold_iff_forall_interpolationBound`,
`su2_exists_coldCoupling_ge_iff_interpolationBound`, `su2_step_gt_of_firstSizeCondition`).
Say that the **interpolation bound** from a setting `β₀` and a side `N₀` to a threshold `β_uv`
holds at the level `r` (`CouplingInterpolationBound`) when there are a side `N ≥ 32 · N₀`, a
step `h ≥ 0` with `β_uv ≤ β₀ + h`, and a number `n ≥ 1` of parts with

    U_n(β₀, h; N)  <  r .

It is one inequality among `2n` means of `S` under the wave, in boxes of the one side `N`, at
the nodes of a mesh from `β₀` to a setting at or above `β_uv`. It passes to every lower
threshold, every smaller `N₀` and every higher level. For every compact group and every
continuous unitary representation, with `s` the real part of its character:
(i) *The crossing is the bound.* A setting with a cold box has, for every `r > 0`, a side at
which it reads below `r`. For `β₀ ≥ 0`, a cold box at a setting at or above `β_uv` gives the
interpolation bound from `β₀` to `β_uv` at every level `r > 0` and every `N₀`, and no cold box
is asked at `β₀`. If the box of side `N₀ ≥ 1` is cold at `β₀ ≥ 0`, the bound at a level
`r ≤ 1/84` gives a cold box at a setting at or above `β_uv`: the box of side `2·N` at
`β₀ + h`. So, from a cold box of side `N₀ ≥ 1` at `β₀ ≥ 0` and at every level
`0 < r ≤ 1/84`: some setting `b ≥ β_uv` has a cold box **if and only if** the interpolation
bound from `(β₀, N₀)` to `β_uv` holds at the level `r`; the bound at one such level is the
bound at every such level; and cold boxes exist beyond every bound (`UnboundedCold`) **if and
only if** the interpolation bound from `(β₀, N₀)` holds to every threshold.
(ii) *Where the cold box is not asked.* The two equivalences hold from the setting zero, with
`(β₀, N₀) = (0, 1)`, for every compact group and every continuous unitary representation. They
hold for every compact connected simple Lie group with carrier of dimension `d` from the end
of the entrance of 2.9, with `(β₀, N₀) = (1/(24 d), 429)`, a cold box, so that the sides of
the bound are `N ≥ 13728`. And for `SU(2)` there is a side `N₀ ≥ 1`, cold at the end
`241/2000` of the window of 2.9, such that for every threshold `β_uv` and every level
`0 < r ≤ 1/84` some setting `b ≥ β_uv` has a cold box if and only if the interpolation bound
from `(241/2000, N₀)` to `β_uv` holds at the level `r`.
(iii) *From a bound of the slope of one side.* For every compact group and every continuous
`s`: if `β₀ ≥ 0`, `N ≥ 32 · N₀`, `h ≥ 0`, `β_uv ≤ β₀ + h`, and `A′(t; N) ≤ K` at every setting
`t` of `[β₀, β₀ + h]` with `K · h < r`, the interpolation bound from `(β₀, N₀)` to `β_uv`
holds at the level `r`.
(iv) *The length of the step for `SU(2)`.* For a faithful carrier of `SU(2)` whose constant
`c_R` is the Killing ratio of the group, a threshold `β_uv` at or above the one-loop slope of
the carrier (the first of the two size conditions), and a step `h` with
`β_uv ≤ 241/2000 + h`:

    h  >  31/500 .

The steps. Along the doublings of a cold side the comparison falls as in 2.7, below every
`r > 0`. Let a setting `b ≥ β_uv` have a cold box. If `b ≥ β₀`, take a side `N′` at which `b`
reads below `min(r, 1/80)`; at the side `N = 32 · (N′ + N₀)` it reads no more (as in
4.1 (d)), and the comparison at `β₀` is not negative, so the rise of the side `N` from `β₀` to
`b` is below `r`, and some `U_n(β₀, b − β₀; N)` is below `r` because the upper sums are exact.
If `b < β₀`, the step zero serves, with the upper sum zero. Conversely the bound at a level
`r ≤ 1/84` is the hypothesis of (i) of the statement before, at the side `N`. For (iv): by
the one-loop slope clearance of 2.10 the one-loop slope `11/(6π²)` of such a carrier is above
`73/400`, and `73/400 − 241/2000 = 31/500`.

**Proven** (`anchor_of_interpolationBound`, `anchor_iff_interpolationBound`,
`freeLanding_iff_interpolationBound`, `sandwichRoute_of_interpolationBound`,
`groundedTheory_of_interpolationBound_and_sandwich`,
`completeTheory_of_interpolationBound_and_sandwich`,
`wall1GroundedColdRoute_of_interpolationBound`). Let `(G, L)` be a compact connected simple
Lie group, and let the box of side `N₀ ≥ 1` be cold at a setting `β₀ ≥ 0`.
(i) *The anchor and the free landing are the bound.* The interpolation bound from `(β₀, N₀)`
to `β_uv` at a level `r ≤ 1/84` gives a base side `M₀ ≥ 1` with
`β_uv ≤ dyadicLastColdSchedule G L M₀ 0`, the last cold setting of the side `M₀`. For
`0 < r ≤ 1/84` such a base side exists **if and only if** that bound holds; and for a setting
`β_anchor` that has a cold box, the free-landing hypothesis on the window `[β_anchor, β_uv]`
(`CompactWindowColdGainHyp`) holds **if and only if** that bound holds.
(ii) *With the sandwich.* Suppose the interpolation bound from `(β₀, N₀)` to `β_uv` at a level
`r ≤ 1/84` and, for a faithful carrier, the two size conditions on `β_uv` and the ultraviolet
cold-tilt sandwich above `β_uv`. Then the anchor, the two size conditions and the sandwich
stand together on one base side `M₀ ≥ 1` (`SandwichRoute`). If the carrier of the group is
injective and is that faithful carrier, and `ℓ > 0`, then with the four statements on the
fields along the cold schedules of 6.2 (`FieldStatements`) there is a grounded theory `𝒯`
with `𝒯.Δ = log(20/17)/ℓ`; and for a simply connected group, with the hypothesis on the tower
of `completeTheory_of_one_cold_box_and_sandwich` (8.5; `TowerStatement`), there follow
`GroundedYangMills4D G L`, `ClayCompleteYangMills4D G L` and `ClayCompleteFaithfulYangMills4D`.
(iii) *With the step of 8.5.* For a faithful carrier `F`: a cold box of side `N₀ ≥ 1` at
`β₀ ≥ 0`, the interpolation bound from it to the threshold `section5ThresholdOf` of 8.5 at a
level `r ≤ 1/84`, and the fixed-length step `GroundedSection5RGPolymerStep4D` give the cold
route `Wall1GroundedColdRoute4D F`.

**Proven** (`exists_band_slope_gt_of_lastColdOf_lt`,
`exists_band_slope_gt_of_not_interpolationBound`). Let `(G, L)` be a compact connected simple
Lie group, `M ≥ 1` a base side, `n ≥ 1`, and `b_k = lastColdOf G L (2^k · M)`. If
`b_n < β_uv`, there are a rung `k < n` and a setting `c`, with `b_k ≤ c < β_uv`, at which the
comparison of the side `2^k · M` is at most `1/75` and

    A′(c; 2^k · M)  >  n / ( 1200 · (β_uv − b_0) ) .

And if the interpolation bound from a setting `β₀ ≥ 0` and a side `N₀` to `β_uv` fails at one
level `r > 0`, this holds at every base side `M ≥ 1` and every `n ≥ 1`.

The steps. The last cold settings rise strictly along the doublings (4.3), so the `n` rises
from `b_0` to `b_n` are positive and their sum is below `β_uv − b_0`; at some rung `k` the
rise is below `(β_uv − b_0)/n`. A bound `K` of the slope of a side on its band, the settings
from its last cold setting on at which it reads at most `1/75`, gives its doubling the gain
`1/(1200 · K)`, the gain behind the sums of 4.3; with `K = n/(1200 · (β_uv − b_0))` the gain
is `(β_uv − b_0)/n`, so on the band of the side `2^k · M` the slope exceeds `K` at some
setting. A setting of that band is at or below `b_{k+1} ≤ b_n < β_uv` (4.3). For the last
sentence: a last cold setting at or above `β_uv` is a cold box there, and gives the
interpolation bound by (i) of the statement on the bound.

*What the crossing still asks.* With no hypothesis on the wave, the steps of this passage and
of 4.1 (c) carry a cold box of side `N` a distance of the order `1/(d · N⁴)` along the dial.
The interpolation bound from a cold box to a threshold at or above the one-loop slope of the
carrier is proved here for no group: every statement above that uses it asks it. For `SU(2)`,
from the end `241/2000` of its window, the step that it must cover is longer than `31/500`,
and over such a step the means of `S` at the nodes are bounded here only through the count of
the squares, of the order `N⁴`. The bound is not a shorter road than the cold box it stands
for: it is that cold box, written as finitely many means of `S` under the wave at one side.

*Adelic cancellation, all-place hidden zeros, and the genus-one automorphic jump.* Tracking how
zeros cancel across coupled partition factors, how composite denominators collapse into exact
splits, and where higher-genus automorphic obstructions first enter are likewise desired
structural goals of the adelic amplitudes and surface-geometry programme—an adjacent discipline
whose zero-locus geometry mirrors the surviving-null machinery of 4.5–4.6. Modeled across all
places (`ℚ_p`, `ℝ`, and the field-theory limit `𝔽₁`) via Denef's stable-tree sums
(`KampyleAdelicAmplitudes`), universal Tate reflection `Γ_v(s) Γ_v(1 − s) = 1`
(`gammaFinite_reflection`, `gammaReal_reflection`, `gammaOne_reflection`) forces the shared poles
and zeros of any two distinct places at four points to collapse strictly to the `𝔽₁` divisor `{0}`
and `{1}` (`amp4Finite_eq_gamma_prod`, `tendsto_amp4Finite_placeOne`,
`theorem_C4_common_poles_and_zeros`). At five points (`26` strata), composite denominators cancel
identically to produce exact kinematic splitting and all-place hidden zeros
(`theorem_S_five_finite`, `theorem_S_five_one`, `theorem_Z_five_finite`, `theorem_Z_five_one`). At
six points (`236` stable trees, `card_total_strata6`, `amp6Finite_pointCount`), opening a unique
triangle via Möbius star–triangle covariance (`mobius_star_triangle_jacobian`,
`edgeG_mobius_and_family`, `theorem_G_four_move_gamma_identity`, certified across all `25`
channels and `5` stars by `theoremG_convergence_witness`, `kg2_kg3_kg4_P1_matches_236_trees`,
`kf1_F1_nonsplit_classO_zero`, and `koff_OFF1_disagrees`) exposes an explicit four-dimensional
non-split zero family `F` invariant under `S₃` (`theoremG_vanishes_on_family_F`,
`planeC1_embeds_in_F`, `theoremG_slice_A_zero`, `theoremG_S3_invariance`). Passing from genus `0`
to genus `1` then triggers the first genuine automorphic cusp defect `−τ(p)` on `M_{1,11}(𝔽_p)`
(`genus1Count_indep_le_10_and_cusp_at_11`, `genus1Count_11_at_5_and_7`), whose cleared twelfth
divided difference is universally divisible by the Ramanujan prime `691`
(`clearedDivDiff_polynomial_eq_zero`, `ramanujan_691_divides_clearedDivDiff_11`).

### 4.7 What Sections 3 and 4 establish

*For every carrier, with no hypothesis.* The settings that have a cold box begin at zero and
form an open set, and a cold box of side `N` reaches the distance `1/(576 · √5 · d · N⁴)` along
the dial at sixteen times its side (4.1). On a compact stretch of cold settings the comparison
falls geometrically in the side at every large side (3.6), and every derivative of the
comparison falls with it: the two boxes agree in the mean of `S`, in its variance, and in every
cumulant up to an order that grows with the side (4.2). A box has no null in a disc about a
setting of the dial exactly when its responses at that setting, the derivatives of the
logarithm of its total, are within the radius of the disc (4.2); and a null above a setting has
a phase rate whose square, times the variance of `S` at that setting, is at least 2 (3.2). If
some setting has no cold box, there
is a first such setting `β_c`; below it the cold boxes grow without bound (4.4), and at it the
nulls come down to the dial at every large side, more than `c · L / log L` of them surviving in
the comparison within any fixed distance of `β_c` (4.5). If the cold boxes stop for good, at a
least upper bound `β_s`, more than `κ · L` nulls survive within any fixed distance of `β_s` at
every large side (4.5). The number of the surviving nulls inside a circle is the rank of the
matrix of the moments of the slope on the circle (4.5). The arrival of surviving nulls, in
these numbers, is the only thing that stops the cold boxes along the dial. For every compact
connected simple Lie group, the ladder of 2.9 passes every setting that has a cold box, and the
last cold setting rises by a definite amount whenever the side grows sixteenfold (4.3). It
rises strictly at every doubling of the side, by more than `1/(2400 · A′)` for a slope `A′` of
the comparison on the way; and cold boxes exist beyond every bound exactly when, under every
ceiling, the slopes of the comparison beyond the last cold settings have reciprocals whose sum
diverges (4.3). A doubling that fails between two settings `x < y` has, at a setting between
them at which the doubled side reads between `1/160` and `1/80`, a slope above
`1/(160 · (y − x))` (4.3). At the single last cold setting `b_k` of each side `2^k M`, a forward
curvature ceiling `K` on `[b_k, b_k + δ]` turns `A′(b_k) δ + (K/2) δ² ≤ 1/1200` into a cold
doubled box at `b_k + δ` (and `O(k + 1)` single-point slopes with `O((k + 1)²)` forward curvature
give `UnboundedCold`, contrasted explicitly on asymptotically free versus critical scaling models)
(4.3). Where the dial has a hot end, for all `c, κ > 0` there are infinitely many rungs `k`
at which the slope at `b_k` exceeds `c · (k + 1)` or the curvature exceeds `κ² · (k + 1)²` at
a setting of the stretch of length `1/(max(2400 c, 35 κ) · (k + 1))` ahead of `b_k`; and
bounds of the slope and of the curvature at finitely many doublings put every hot end above
the last cold setting of the base side plus the sum of their gains. One function of the
setting and the side that has the twelve laws of `SoftLaws` and is analytic in the setting
has a hot end and a slope of at least `N / 41` at the last cold setting of its side `N`; and
one function with the doubling at the level `1/75` and two derivatives in the setting has a
hot end and the slope `0` at every last cold setting, so by these two laws a bound of the
slope there, with no bound of the curvature ahead, excludes no hot end (4.3). If the cold
boxes stop for good, they stop at one setting `β_s`:
the last cold settings rise strictly to it, every box is hot from it on, and the reciprocals
of the slopes on the way to it have a finite sum (4.4). Between two settings the comparison of
one side rises by at most their distance times twice the mean of `S` in the box of half the
length at the upper setting less its mean in the box of the full length at the lower one, and
by at least the same with the two settings exchanged; the sums of such terms over a mesh
enclose the rise and tend to it (4.6). From a cold box of side `N₀`, some setting at or above
a threshold `β_uv` has a cold box exactly when one such upper sum, at one side of at least
`32 · N₀`, over a step that reaches `β_uv`, is below `1/84`; cold boxes exist beyond every
bound exactly when that holds for every threshold; and, for a compact connected simple Lie
group, where `n` doublings of a base side do not reach `β_uv`, the slope of the comparison
exceeds `n/(1200 · (β_uv − b_0))` at a setting of one of them, `b_0` being the last cold
setting of the base side (4.6). The upper sums are bounded here only through the count of the
squares; that bound doubles a cold box of side `N` over a forward step of
`1/(115200 · d · N⁴)` (4.6).

*For every carrier whose surviving nulls stay few, in the sense of 4.6.* If at each setting one
disc holds, at infinitely many sides, a number of surviving nulls below every multiple of
`L / log L`, every setting of the dial has a cold box. If at each setting one disc holds, at
infinitely many sides, a number of surviving nulls below every multiple of `L`, cold boxes exist
beyond every bound of the dial; this second count is needed only at the hot ends of the dial,
the settings from which on no box is cold. In both cases, for a compact connected simple Lie group, the
last cold settings of the ladder, at which the gap of 2.9 holds, rise beyond every bound. The
sides may be of any kind, the discs may differ from setting to setting, and nulls that cancel
between the two boxes are not counted. Moreover, once a coarse-scale additive-loss coldness step holds
above a threshold `B₀`—either the uniform coarse step `A(β_f; b N) ≤ A(β_c; N) + 7/720` across
the dial (4.6) or the fixed-length RG polymer step
`A(y′; 2 N) ≤ A(y; N) + C_bd · (2 C₂ / y^{3/2})` with `|y′ − T(y)| ≤ C_β / y²`
(`GroundedSection5RGPolymerStep4D`, 8.5)—one single cold box above the explicit threshold is
equivalent to unbounded cold boxes along the dial and anchors the entire diverging cold two-loop
chain (4.6, 8.5).
The uniform coarse step may be asked at any colder setting `β_c ∈ [0, β_f − Δ]`, one shift
`Δ > 0`, and with the loss `131/6300`, and two inequalities between the coarse Boltzmann weights
of one block step give it: with them the mass gap of 2.9 holds along last cold settings that
rise beyond every bound (4.6, 6.2).
For the stapled kernel that budget is the slope at tilt zero, a difference of two means of the
logarithm of the ratio under the wave of the colder setting, plus half of a bound of the
curvature of the tilt, a difference of two variances (4.6, 6.11).
Where the energies of the two inequalities are sums of terms of single slices, the first-order
part of the loss, a difference of the means of the energies of the two boxes, is at most the
sum of the suprema of the terms times `2 (e^A − 1)`, `A` the comparison of the colder box, and
at the ratio four of the walk it costs the sum of the suprema divided by `3500` (4.6, 6.7).
Asked at a depth `j` of the colder box, where its comparison is at most `(68/700)^{2^{j+1}}/68`,
the same step has no cap on that sum: the sum enters the budget only times that number, below
`10⁻⁶⁶` at the depth five (4.6).
Where the energies are sums of terms on two slices, of either sign, the first-order part is at
most six times the sum of the suprema times `e^{43 a} − 1`, `a` the reading of the colder box of
half the side; the walk holds that reading too, at most `(68/700)^{2^j}/68` at the depth `j`,
and the sum of the suprema enters the budget only times `516` of that number (4.6, 6.7).
Where the energy is one function of a slice read at every slice of each box, the step has no
second-order part: `1 − e^{−A}` of the hotter box, with the two constants taken off `A`, is at
most `1 − e^{−A}` of the colder box times `e^{2s}`, `s` the supremum of the energy on the box
of half the length; at a depth `j` that supremum may be `2.33 · 2^j` (4.6).
For the stapled kernel the slope at tilt zero is the shift of the mean of the coarse effective
action between the two boxes less the colder setting times the slope of the wave's own
comparison; that second part is paid at a depth, and each of these budgets is asked only
where the colder box reads at most `(68/700)^{2^{j+1}}/68` (4.6, 6.7).
Where the logarithm of the factor of the stapled step lies, at every configuration of the two
coarse boxes, between a constant plus a sum of terms on two slices, the slope at tilt zero is at
most the difference of the constants plus six times the sum of the suprema times `e^{43 r} − 1`,
`r` the reading of the colder box of half the side, and the second-order part of the step is
half a bound of the curvature of the tilt, with both boxes read from their means (4.6).
The same two statements hold where the energies are sums of terms of slabs of at most `N`
layers that are unchanged by the re-basings, each term of the half box with two copies on the
full box: a square with a time side or a loop is such a term, and the first-order part of the
step is again at most six times the sum of the suprema times `e^{43 r} − 1`; for any two
energies the slope at tilt zero of the stapled step is at most the difference of the constants
plus twice the mean of the energy of the half box less the mean of the energy of the full box
(4.6, 6.7).
On the weights of the wave and for any block step, the second-order part of the step may be
taken as half a bound of twice the variance of the energy of the half box less the variance of
the energy of the full box, each along its own tilt; with energies that are sums of terms of
slabs the slope at tilt zero is paid by the depth (4.6).
Along the tilt of the stapled step the slope may be asked relative to the comparison `D` of the
tilted boxes: at most a rate times `(e^D − 1) log(1/(1 − e^{−D}))` at the tilts where `D > 0` and
`1 − e^{−D} ≤ 1/46`. Then the logarithm of `1/(1 − e^{−A})` falls over the step by at most the
factor `e^{−I}`, `I` any number above the integral of the rate over the tilt, and at a depth `j`
every continuous rate `r ≥ 0` with `e^{∫ r} < 2^j + 1` is paid (4.6).
The same law holds for any two energies that bound the two coarse weights, from above on the
half box and from below on the full box, after any further common block steps, at settings
`β_c ≥ 0` and `β_f ≥ 0`: the comparison
of the two tilted weights starts at the comparison of the colder boxes, ends above the
comparison of the hotter boxes less the two constants, and moves at the shift of the mean of
the energy between the two tilted boxes; a bound of that shift by `r` times the same relative
size, `e^r < 2^j + 1`, is paid at the depth `j` (4.6).
The step of the walk at a depth may be asked along one schedule of settings that starts in the
cold window and passes every bound: between consecutive settings of the schedule alone, at a
depth that may depend on the stage. The steps from terms of slabs and the relative law of the
shift of the mean give the three conclusions in that form where every setting of the schedule
is at least zero (4.6).
The step needs no block kernel: the wave of the coarse box read on the fine box through the
path block map has the total of the coarse box, and along the tilt from it to the wave of the
fine box the comparison runs from `A(β_c; N)` to `A(β_f; 2N)` with equality at both ends, for
`β_c ≥ 0` and `β_f ≥ 0`; its
speed is the shift of the mean of `β_f S(U) − β_c S(B(U))` between the two tilted fine boxes,
and the relative law pays it at a depth (4.6).
Along a schedule the cold box of the stage `k` has the side
`M₀ · 2048^k · 2^{J(0) + ⋯ + J(k − 1)}`, and the step is asked at one box at each stage; with
depths at most `J̄` on a schedule of constant difference `Δ` the side of the cold box is at most
exponential in the setting, at the rate `(11 + J̄) log 2 / Δ` (4.6).
Along a schedule of settings `b(k) ≥ 0` the three conclusions follow from one explicit tilt at
each stage, with no block kernel: from the wave of the coarse boxes at one setting of the
schedule, read on the
boxes of twice the side, to the wave of those boxes at the next setting, with the shift of the
mean at most a rate times the relative size, `e^r < 2^j + 1` at the depth `j` of the stage, or
at most `Λ (e^{D} − 1)` with `Λ` up to `2.33 · 2^{j + 1}` (4.6).
Where a box of the side `M` reads at most `r ≤ 1/86` at a setting `β ≥ 0`, the correlations of
functions of slices that are unchanged by the re-basings fall like `(86 r)^{g/M}` in the time
distance `g` on the torus of the spatial sides `4M`; at every stage of a schedule of settings
`b(k) ≥ 0` the base is `43/350` on every such torus with `M ≥ 32 · S(k)` (4.6).
At every stage of such a schedule the cold box of the stage gives the rate `log 2 / (64 S(k))`
of clustering on every larger cubic torus, along all four knobs, by the statement of 2.9 (4.6).
The path block map does not read the fine squares: under any weight that reads the fine
configuration through it alone, a fine square has the law of one turn drawn from the volume of
the group. So the slope of the read tilt at tilt zero is `−b · A′(b; N)` for every hotter
setting, and for `b ≥ 0`, `β ≥ 0` the step along the read tilt asks one bound `w` of its
curvature, a difference of
two variances, with `w/2` under `1/45` less a first-order part that the reading of the coarse
box pays at a depth (4.6).
The bound of that curvature is asked only at the tilts at which the two tilted boxes read at
most `1/44`: the comparison along the tilt cannot reach a bar above the bound of the second
order, so a tilt at which the tilted boxes read more does not enter the premise (4.6).
The relative bound of the step, for settings `b ≥ 0` and `β ≥ 0`, may be asked along any broken
path of weights on the two fine boxes that joins the coarse wave read on them to their own wave:
the rates of the legs add, the
straight tilt is the path of one leg, the segments of the plane of the two settings are legs,
and the sum of the rates may be as large as `log(2^j + 1)` at the depth `j` (4.6).
The bound of the curvature of the read tilt is asked only at the cold tilts at which the
comparison of the two tilted boxes rises: a slope that is not positive asks nothing of its
derivative, so the tilts at which the comparison falls or stands do not enter the premise (4.6).
The curvature of the read tilt at tilt zero is `b²` times the curvature of the comparison of
the coarse boxes at the colder setting `b`, for every hotter setting: two different fine
squares are not correlated with each other or with the block field (4.6).
For class functions on the four fine squares of a coarse square, the mean of their product
under a function of the block field is the mean of their fourfold convolution at the coarse
square; with the weight `e^{τ s}` on those four squares the setting `τ` reaches the coarse
square as the fourfold convolution of that weight (4.6).
The same holds for the fine squares of any number of different coarse squares together, on a
fine box of the doubled sides: the integral of the product of a continuous class function over
them, times a continuous function of the block field, is the integral of the product of its
fourfold convolution over those coarse squares, times that function. With the weight `e^{τ s}`
of a continuous class function `s` on the fine squares of the coarse planes, beside the wave of
the coarse box at `b`, the comparison of the two fine boxes of the side `2N` is, for every side
`N ≥ 1` and all real `τ` and `b`, the comparison of the two coarse boxes of the side `N` for
the class function `log( (e^{τ s})^{⋆4} ) + b s` (4.6).
For a continuous function `s` with `s ⋆ s = κ s` and integral zero the fourfold convolution
of `a + b s` is `a⁴ + b⁴ κ³ s`, for all real `a` and `b`; the real character `χ` of a continuous
unitary representation of dimension `d ≥ 2` that carries no subspace other than `0` and the
whole space into itself is such a function, with `κ = 1/d`. So on a fine box of the doubled
sides the weight `a + b χ` on the fine squares of the coarse planes, under a continuous
function of the block field, is the weight `a⁴ + (b⁴ / d³) χ` on the coarse squares (4.6).
Under the wave of a fine box of the doubled sides, at every real setting, the mean of the sum
over the fine squares of the coarse planes is a quarter of the mean of the sum over all the
fine squares. So the tilt of the two fine boxes of the side `2N` by those squares has, at the
waves at `β`, a quarter of the slope of the comparison, and the move of the whole setting `β`
onto them, to `4β` there and nothing on the other squares, has slope zero at its start. At its
start the comparison is `A(β; 2N)` for `β ≥ 0`; at its end, for a continuous class function
`s`, it is the comparison of the coarse boxes of the side `N` for the logarithm of the fourfold
convolution of `e^{4β s}`; for `β ≥ 0` the two differ by at most half a bound of the
curvature along the move, each inequality from a one-sided bound of that curvature (4.6).
A fine square off the coarse planes holds two links that no fine square of a coarse plane
holds and that the block map does not read. So against every continuous weight that the turns
of those links do not change, the integral of a function of such a square is its Haar
integral times the total of the weight, and for two different such squares the integral of
the product is the product of the two Haar integrals times the total. On the two fine boxes
of the side `2N`, for two such weights that are nonnegative and of positive total, the tilt by
the sum over those squares has slope zero at its start, and twice the variance of that sum on
the half box less its variance on the full box is zero there. At its moved end the move of
the setting onto the squares of the coarse planes has the slope `3β` times, and the curvature
`9β²` times, the first and the second derivative, at the setting `4β` of those squares, of
the comparison under the weight on those squares alone; for a continuous class function that
comparison is the comparison of the coarse boxes for the logarithm of the fourfold
convolution. For `β ≥ 0` a one-sided bound of the curvature along the move places the
comparison at the moved end between two values read from Wilson's end and from the slope at
the moved end (4.6).
Under the wave of the fine box, against every continuous function that the translations of
the torus leave, the squares of the coarse planes carry a quarter of the mean of the sum of a
continuous function over all the squares; so their cross moment with the action is a quarter
of the second moment of the action, and the energy of the move has the variance `β²` times
sixteen times the variance of the sum over the squares of the coarse planes less the variance
of the action. The tilt of the two waves by the squares of the coarse planes starts at
`A(β; 2N)` for `β ≥ 0`, with a quarter of the slope of the comparison in the setting; and at
Wilson's end the curvature of the move is `β²` times sixteen times the curvature of that tilt
at tilt zero, less twice the variance of the action on the half box less its variance on the
full box (4.6).
For `β > 0`, a side `N ≥ 4` and a reading `A(β; N) ≤ r` with `r ≤ 1/86`, the curvature of
the comparison at the side `2N` is at most
`589824 · N⁷ · (44N + 35) · (2d + 1)² · (86 r)^{(N − 4)/N}`: the variance of the action is a
sum over the distances of two mirror layers, the near distances are compared between the half
box and the full box, the far ones fall with the reading, and the two layers at opposite stops
of the half circle are no more correlated than two nearer ones. The curvature of the read tilt
at tilt zero, at the coarse side `2N` and a colder setting `b > 0` with `A(b; N) ≤ r`, is at
most that bound times `b²` (4.6).
At an even `N` the same number bounds the curvature of the comparison from below, so
`|A″(β; 2N)|` and `|D″(0)|` have those bounds: the covariance of the two mirror layers at opposite
stops of the half circle is not negative. On a stretch of settings `0 < β₁ ≤ β₂` on which the
box of the side `N` reads at most that `r`, the slope `A′(β; 2N)` moves by at most the bound times
`β₂ − β₁` (4.6).
The two inequalities may be asked after any further common block steps, with the energies and
the means of the coarser boxes, or in the one-sided form, twice the logarithm of the mean of the
ratio on the half box less the mean of its logarithm on the full box at most `131/6300`; that
loss does not rise with the depth (4.6).
Where both boxes are read from their means, the half box enters the budget beyond its constant
through `ε_half²` times a bound of the variance of its energy along the tilt from `C_half` to
`C_half e^{ε_half (E_half − m_half)}`, or through `ε_half² c_half²` with `c_half` a bound of
`|E_half − m_half|`: no supremum stands in an exponent (4.6).
With the two inequalities written with one sign and the exponential mean kept on both boxes,
the budget is the two constants and a bound, over the tilt from `C` to `C e^{E}` on each box, of
twice the mean of the energy on the half box less its mean on the full box; the variances of
the two boxes enter only as their difference (4.6).

*What the wave did.* Cancellation is the one way a wave can fail to total, and a null is a
complete cancellation. On the dial the wave is positive and cannot cancel (3.2). Off the dial a
complete cancellation needs a quarter turn of phase across the arrangements, and so a height
that only a growing box can bring down (3.2); and it needs a phase rate whose square, times the
variance of `S` under the wave at the setting below it, reaches 2 (3.2). The comparison sets the square of the total of
one box against the total of the other, and a null whose orders in the two boxes stand as one
to two is no event in it. The reach of the cold boxes along the dial is decided by the nulls
that survive in the comparison: by their approach to the dial and by their number, and by
nothing else (4.5, 4.6).

### 4.8 Where each name stands

| Names | Module of `LEAN/aperanton/Aperanton/` |
|---|---|
| `coldSet`, `carrier_defect_le_sq`, `carrier_cold_side_one`, `carrier_defect_lipschitz`, `carrier_cold_persists`, `carrier_isOpen_coldSet`, `carrier_cold_on_Iic_iff_bounded_side`, `carrier_first_noncold` | `ColdSetStructure4D` |
| `carrier_far` | `SwapDefectEnlargement` |
| `defectSlope`, `hasDerivAt_swapDefect4D`, `hasDerivAt_log_wilsonPartition4D`, `meanActionHalf`, `meanActionFull`, `log_wilsonPartition4D_tangent`, `swapDefect4D_double_of_le_seventy_five` | `SwapDefectSlope4D` |
| `forty_mul_swapDefect4D_le_half_rpow` | `OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D` |
| `swapDefect4D_double_le_sq_of_le_one_fortyfifth`, `swapDefect4D_sixteen_le_cold_of_le_one_fortyfifth`, `swapDefect4D_double_le_sq_of_le_one_sixtieth` | `OptimalFourDimSymBoxContraction4D` |
| `defectCurvature_le_two_mul_fortyeight_sq`; `sqrt_lip_of_curvature`, `slope_zero`, `wilson_slope_and_sqrt`, `wider_interval`, `one_lt_of_cold_below_not_cold`, `last_cold_step`; `compact_geometric`, `diameter_bound`, `real_jet`, `all_order_decay`, `actionResponse`, `response_eq`, `growing_orders` | `ColdSublevelSuperExpSlopeAndFeynmanHellmann4D` |
| `trivialZeroFreeLogPair` | `ZeroFreeStripFourthPowerAndNonColdZeroAccumulation4D` |
| `le_lastColdOf`, `lastColdOf_le_far`, `lastColdOf_rung_monotone`, `lastColdOf_mem`, `lastColdOf_pos` | `SimpleLieMatrixReduction4D` |
| `UnboundedCold`, `unboundedCold_iff_tendsto_lastColdOf`, `unboundedCold_iff_tendsto_lastColdScheduleOf`, `analyticControl` | `UnboundedColdCouplings4D` |
| `SoftLaws` | `LastColdRateControl` |
| `sublevel_le_lastColdOf_double`, `one_div_seventy_five_le_at_lastColdOf_double`, `lastColdOf_lt_double`, `exists_sublevel_slope_gt_inv_step`, `unboundedCold_iff_compact_ceiling_divergent_slopes`, `unboundedCold_of_continuous_envelope_linear_slopes`, `sharp_critical_coupling_of_not_unboundedCold` | `FiniteCeilingCriticalPointAndBoundedCouplingUNB4D` |
| `finite_sides_free_of_zeros_at_first_noncold`, `exists_zero_at_all_large_sides_at_first_noncold` | `ColdBoxesAtUnboundedCouplingsOrZerosAccumulatingAtTheFirstCouplingThatIsNotCold4D` |
| `exists_exponent_of_slitDisc` | `AbsenceOfZerosOfThePartitionFunctionsAloneGivesColdBoxesAtUnboundedCouplings4D` |
| `IsTerminalHotBoundary`, `isTerminalHotBoundary_sSup`, `not_unboundedCold_iff_exists_terminal`, `unboundedCold_of_terminal_sparse_survivors`, `HasCumulantRadius`, `part_ne_zero_on_ball_iff_hasCumulantRadius`, `unboundedCold_of_uniform_cumulant_radius`, `UnboundedColdCriterion4D`, `unboundedCold_of_criterion` | `CurrentStateToMillennium4D` |
| `entire_ne_zero_iff_cumulantRadius`, `iteratedDeriv_real_of_complex` | `HardPartsProved4D` |
| `anchor_of_one_cold_box`, `coldSequence_of_one_cold_box_and_sandwich`, `exists_coldCoupling_gt`, `compactWindowColdGainHyp_iff_exists_coldCoupling_ge`, `everyGroup_freeLanding_iff_one_cold_coupling` | `OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D` |
| `swapDefect4D_sub_le_mixed_means`, `mixed_means_le_swapDefect4D_sub`, `swapDefect4D_sub_eq_integral_defectSlope`, `swapDefect4D_eq_integral_defectSlope`, `swapDefect4D_sub_le_of_defectSlope_le`, `upperMeanSum`, `lowerMeanSum`, `node_nonneg`, `meanSums_enclose`, `upperMeanSum_sub_lowerMeanSum`, `lowerMeanSum_le_upperMeanSum`, `abs_meanActionHalf_le`, `abs_meanActionFull_le`, `upperMeanSum_sub_lowerMeanSum_le`, `exists_meanSums_width_lt`, `sub_lt_iff_exists_upperMeanSum_lt`, `lt_sub_iff_exists_lt_lowerMeanSum`, `tendsto_upperMeanSum`, `tendsto_lowerMeanSum`, `upperMeanSum_zero_step`, `lowerMeanSum_zero_step`, `carrier_upperMeanSum_le`, `cold_double_of_upperMeanSum_add_le`, `cold_double_of_upperMeanSum`, `cold_double_of_base_box_and_upperMeanSum`, `cold_double_of_base_box_and_defectSlope_le`, `cold_ladder_of_upperMeanSums`, `carrier_cold_double_of_step_le`, `onePartStep`, `onePartStep_nonneg`, `carrier_cold_ladder_of_onePartSteps`, `sum_onePartStep`, `lastColdOf_add_le_double_of_upperMeanSum`, `lastColdOf_dyadic_ge_of_upperMeanSums`, `exists_side_swapDefect4D_lt`, `CouplingInterpolationBound`, `interpolationBound_mono`, `exists_coldCoupling_ge_of_interpolationBound`, `interpolationBound_of_coldCoupling_ge`, `exists_coldCoupling_ge_iff_interpolationBound`, `interpolationBound_iff_of_levels`, `interpolationBound_of_defectSlope_le`, `unboundedCold_iff_forall_interpolationBound`, `exists_coldCoupling_ge_iff_interpolationBound_from_zero`, `unboundedCold_iff_forall_interpolationBound_from_zero`, `simple_exists_coldCoupling_ge_iff_interpolationBound`, `simple_unboundedCold_iff_forall_interpolationBound`, `su2_exists_coldCoupling_ge_iff_interpolationBound`, `su2_step_gt_of_firstSizeCondition`, `anchor_of_interpolationBound`, `anchor_iff_interpolationBound`, `freeLanding_iff_interpolationBound`, `sandwichRoute_of_interpolationBound`, `groundedTheory_of_interpolationBound_and_sandwich`, `completeTheory_of_interpolationBound_and_sandwich`, `wall1GroundedColdRoute_of_interpolationBound`, `exists_band_slope_gt_of_lastColdOf_lt`, `exists_band_slope_gt_of_not_interpolationBound` | `CouplingInterpolationBoundsAndTheBridgeFromTheColdWindowToTheTwoLoopThreshold4D` |
| `SandwichRoute`, `FieldStatements`, `TowerStatement` | `ClayMasterAssembly4D` |
| `su2_unboundedCold_of_coarse_step`, `simple_unboundedCold_of_coarse_step`, `simple_gap_along_lastCold_and_tendsto_of_coarse_step` | `FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D` |
| `farSide`, `le_farSide`, `unboundedCold_of_step_below_far_cold_couplings`, `unboundedCold_of_coarse_step_below`, `simple_unboundedCold_of_coarse_step_below`, `simple_gap_along_lastCold_and_tendsto_of_coarse_step_below`, `simple_gap_along_lastCold_and_tendsto_of_relative_bounds` | `GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D` |
| `pushWeight_mul_pos`, `integral_mul_log_le_integral_pushWeight_mul_log`, `log_mean_loss_le_of_further_common_kernels`, `simple_gap_along_lastCold_and_tendsto_of_log_mean_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_relative_bounds_at_a_depth`, `exp_le_one_add_add_sq_mul_exp_abs`, `log_mean_exp_centred_le`, `comparison_step_le_of_relative_bounds_and_centred_exp_moment`, `comparison_step_le_of_relative_bounds_and_centred_variance`, `simple_gap_along_lastCold_and_tendsto_of_centred_relative_bounds_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_centred_variance_at_a_depth`, `comparison_step_le_of_doubly_centred_relative_bounds`, `comparison_step_le_of_doubly_centred_relative_bounds_and_variance`, `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_relative_bounds_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_variance_at_a_depth` | `GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D` |
| `le_taylor_two_of_deriv2_le`, `var_form`, `var_shift_real`, `tiltMom`, `tiltVar`, `continuous_tiltMom_integrand`, `hasDerivAt_tiltMom`, `tiltMom_zero_pos`, `hasDerivAt_log_tiltMom_zero`, `hasDerivAt_tiltMean`, `log_tiltMom_zero_le`, `tiltVar_le_sq_of_abs_le`, `tiltVar_sub_const`, `log_mean_exp_centred_le_of_tiltVar`, `log_mean_exp_centred_le_half_sq`, `comparison_step_le_of_doubly_centred_relative_bounds_and_tiltVar`, `comparison_step_le_of_doubly_centred_relative_bounds_and_range`, `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_tiltVar_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_range_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_doubly_centred_tiltVar_where_cold_at_a_depth` | `SecondOrderPartOfTheCentredStepThroughTheVarianceAlongTheTilt4D` |
| `sub_le_of_deriv_le_on_unit`, `tiltMean`, `tiltMom_zero_at_zero`, `tiltMom_zero_at_one`, `tiltMean_zero`, `log_tiltMom_zero_hasDerivAt`, `tiltMean_hasDerivAt`, `tiltVar_nonneg`, `tiltMean_mono`, `two_log_ymExpect_exp_centred_le_of_tiltVar`, `two_log_tiltMom_sub_le_of_meanShift`, `two_log_tiltMom_sub_le_of_curvature`, `comparison_step_le_of_weight_bounds_and_two_exp_means`, `comparison_step_le_of_envelopes_and_two_exp_means`, `comparison_step_le_of_envelopes_and_tilt_mean_shift`, `comparison_step_le_of_envelopes_slope_and_curvature`, `comparison_step_le_of_energy_bounds_and_tilt_mean_shift`, `twoSliceTermStep_of_tiltVar`, `sliceTermStep_of_tiltVar`, `simple_gap_along_lastCold_and_tendsto_of_tilt_mean_shift_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_tilt_mean_shift_where_cold_at_a_depth` | `StepFromExponentialMeansOnBothBoxesAndTheShiftOfTheMeanAlongTheTilt4D` |
| `envDefect`, `envDefect_zero`, `envDefect_one`, `hasDerivAt_envDefect`, `one_sub_exp_neg_envDefect_le_mul_exp`, `one_sub_exp_neg_envDefect_le_rpow`, `one_sub_exp_neg_envDefect_le_rpow_of_rate`, `envDefect_zero_eq_swapDefect4D`, `comparison_step_sub_le_envDefect_one`, `comparison_step_mul_law_of_tilt_mean_shift`, `comparison_step_rpow_law_of_relative_shift`, `swapDefect4D_le_of_relative_shift`, `swapDefect4D_le_of_energy_bounds_and_relative_shift`, `simple_gap_along_lastCold_and_tendsto_of_relative_shift_where_cold_at_a_depth` | `RelativeRateOfTheShiftOfTheMeanAlongTheTiltOfTwoEnergies4D` |
| `tiltPairCurvature`, `hasDerivAt_tiltPairSlope`, `tiltPairSlope_le_zero_add_of_curvature`, `logPairDefect_tilt_le_of_curvature`, `pairCurvatureAt`, `pairDefect_le_of_firstWeight_and_curvature`, `swapDefect4D_blocked_le_of_firstWeight_and_curvature`, `simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_below`, `simple_gap_along_lastCold_and_tendsto_of_stapled_slope_and_curvature_below`, `simple_gap_along_lastCold_and_tendsto_of_blocked_slope_and_curvature_below` | `GapAlongTheLastColdCouplingsFromTheSlopeAtTiltZeroAndTheCurvatureOfTheTilt4D` |
| `boxFull4D_two_mul_eq_cons4`, `comparison_step_le_of_energy_bounds`, `comparison_step_le_of_slice_terms`, `exp_sub_one_le_one_div_seven_thousand`, `simple_unboundedCold_of_doubled_step_below`, `simple_gap_along_lastCold_and_tendsto_of_slice_terms` | `StepOfTheComparisonFromSliceTermsWithTheFirstOrderPartPaid4D` |
| `deepBar`, `deepBar_zero`, `deepBar_pos`, `deepBar_le`, `deepBar_succ`, `deepBar_one`, `deepBar_four_lt`, `deepBar_six_lt`, `exp_sub_one_le_two_mul`, `deepSide`, `le_deepSide`, `swapDefect4D_deep`, `unboundedCold_of_step_below_deep_cold_couplings`, `simple_unboundedCold_of_deep_step_below`, `SliceTermStep`, `swapDefect4D_le_of_sliceTermStep`, `simple_gap_along_lastCold_and_tendsto_of_sliceTermStep_at_a_depth` | `WalkAtADepthThatIsAFunctionOfTheSideAndTheSliceTermStep4D` |
| `exp_fortythree_mul_sub_one_le`, `box_twoSliceFn_family_mean_shift_of_le`, `comparison_step_le_of_twoSlice_terms`, `unboundedCold_of_step_below_two_deep_cold_couplings`, `simple_unboundedCold_of_two_deep_step_below`, `TwoSliceTermStep`, `swapDefect4D_le_of_twoSliceTermStep`, `simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_where_cold_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_twoSliceTermStep_at_a_depth` | `StepOfTheComparisonFromTermsOnTwoSlicesWithTheFirstOrderPartPaid4D` |
| `one_sub_exp_neg_le_mul_exp_of_deriv_le`, `mul_exp_neg_le_one_sub_exp_neg_of_le_deriv`, `le_two_mul_of_one_sub_exp_neg_le`, `sliceEnergy`, `sliceTiltDefect`, `sliceTiltDefect_zero`, `tiltGram`, `tiltIns`, `poly_integral_prod_eq_trace_pow`, `poly_integral_prod_mul_eq_trace`, `tilted_slice_shift_abs_le`, `hasDerivAt_sliceTiltDefect`, `abs_sliceTiltSlope_le`, `one_sub_exp_neg_sliceTiltDefect_le`, `mul_exp_neg_le_one_sub_exp_neg_sliceTiltDefect`, `comparison_step_le_of_slice_potential`, `comparison_step_mul_law_of_slice_potential`, `comparison_step_le_of_slice_potential_of_cold`, `simple_gap_along_lastCold_and_tendsto_of_slice_potential`, `simple_gap_along_lastCold_and_tendsto_of_slice_potential_at_a_depth` | `MultiplicativeLawOfTheComparisonUnderASliceEnergyAtEverySlice4D` |
| `effShift`, `polymerRem_stapled_eq`, `continuous_coarseEffAction_stapled`, `continuous_wilsonAction4D_eff`, `ymExpect4D_polymerRem_stapled`, `tiltSlope_zero_eq_effShift_sub`, `tiltSlope_zero_le_effShift_add`, `effShift_sub_le_tiltSlope_zero`, `swapDefect4D_le_of_effShift_and_curvature`, `simple_gap_along_lastCold_and_tendsto_of_deep_step_below`, `simple_gap_along_lastCold_and_tendsto_of_sliceTermStep_where_cold_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_where_cold_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_effShift_and_curvature_where_cold_at_a_depth` | `EffectiveActionInTheSlopeAtTiltZeroAndBudgetsWhereTheColderBoxIsDeepCold4D` |
| `ymExpect4D_polymerRem_stapled_congr_coarse`, `continuous_polymerRem_stapled`, `tiltSlope_zero_le_of_twoSlice_sandwich`, `swapDefect4D_le_of_twoSlice_sandwich_and_curvature`, `StapledTwoSliceSandwich`, `swapDefect4D_le_of_stapledTwoSliceSandwich`, `simple_gap_along_lastCold_and_tendsto_of_stapledTwoSliceSandwich_where_cold_at_a_depth` | `SlopeAtTiltZeroOfTheStapledStepFromTermsOnTwoSlicesAndTheStepWithTheCurvature4D` |
| `abs_two_mul_mean_sub_mean_of_slab_terms`, `comparison_step_le_of_slab_terms`, `tiltSlope_zero_le_of_energy_sandwich`, `swapDefect4D_le_of_energy_sandwich_and_curvature`, `tiltSlope_zero_le_of_slab_sandwich`, `swapDefect4D_le_of_slab_sandwich_and_curvature`, `SlabTermStep`, `swapDefect4D_le_of_slabTermStep`, `slabTermStep_of_tiltVar`, `StapledSlabSandwich`, `swapDefect4D_le_of_stapledSlabSandwich`, `simple_gap_along_lastCold_and_tendsto_of_slabTermStep_where_cold_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_where_cold_at_a_depth` | `StepOfTheComparisonFromTermsOfSlabsWithTheFirstOrderPartPaid4D` |
| `tiltMean_wilson_zero`, `comparison_step_le_of_energy_bounds_slope_and_curvature`, `comparison_step_le_of_slab_terms_and_curvature`, `SlabTermCurvatureStep`, `swapDefect4D_le_of_slabTermCurvatureStep`, `simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_where_cold_at_a_depth` | `StepFromTermsOfSlabsWithTheCurvatureOfTheTiltOfTheTwoEnergies4D` |
| `unboundedCold_of_two_deep_step_along_schedule`, `simple_unboundedCold_of_two_deep_step_along_schedule`, `simple_gap_along_lastCold_and_tendsto_of_two_deep_step_along_schedule`, `simple_gap_along_lastCold_and_tendsto_of_slabTermStep_along_schedule`, `simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_along_schedule`, `simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_along_schedule`, `RelativeShiftStep`, `swapDefect4D_le_of_relativeShiftStep`, `simple_gap_along_lastCold_and_tendsto_of_relativeShiftStep_along_schedule` | `WalkAtADepthAlongOneScheduleOfCouplingsAndTheStepsFromTermsOfSlabs4D` |
| `pathFirst`, `pathSecond`, `pathBlockConf_apply`, `pathFirst_injective`, `pathSecond_ne_pathFirst`, `liftField`, `liftField_pathFirst`, `liftField_pathSecond`, `pathBlockConf_liftField_mul`, `coarseRead`, `readEnergy`, `coarseRead_pos`, `exp_readEnergy_mul_coarseRead`, `exp_tilt_readEnergy_mul_coarseRead`, `continuous_coarseRead`, `continuous_readEnergy`, `map_pathBlockConf_linkHaar4D`, `integral_comp_pathBlockConf`, `integral_coarseRead`, `integral_exp_readEnergy_mul_coarseRead`, `readDefect`, `readShift`, `hasDerivAt_readDefect`, `readDefect_zero`, `readDefect_one`, `one_sub_exp_neg_swapDefect4D_le_mul_exp_of_readShift`, `one_sub_exp_neg_swapDefect4D_le_rpow_of_readShift`, `swapDefect4D_le_of_readShift`, `simple_gap_along_lastCold_and_tendsto_of_readShift_where_cold_at_a_depth` | `StepAlongTheTiltFromTheCoarseWeightReadOnTheFineBoxToTheFineWeight4D` |
| `stageSide`, `stageSide_zero`, `stageSide_succ`, `stageSide_succ_eq`, `stageSide_eq`, `le_stageSide`, `stageSide_le_of_depth_le`, `stageSide_le_two_pow`, `swapDefect4D_stageSide_le`, `swapDefect4D_le_of_thirtytwo_stageSide_le`, `unboundedCold_of_step_at_the_stage_sides`, `simple_swapDefect4D_stageSide_le`, `simple_exists_cold_side_le_two_pow`, `simple_gap_along_lastCold_and_tendsto_of_step_at_the_stage_sides`, `simple_gap_along_lastCold_and_tendsto_of_slabTermStep_at_the_stage_sides`, `simple_gap_along_lastCold_and_tendsto_of_slabTermCurvatureStep_at_the_stage_sides`, `simple_gap_along_lastCold_and_tendsto_of_stapledSlabSandwich_at_the_stage_sides`, `simple_gap_along_lastCold_and_tendsto_of_relativeShiftStep_at_the_stage_sides` | `ColdSideOfEveryStageOfTheWalkAlongAScheduleAndTheStepAskedAtOneBoxAtEachStage4D` |
| `ReadShiftStep`, `ReadShiftFirstOrderStep`, `swapDefect4D_le_of_readShiftStep`, `swapDefect4D_le_of_readShift_first_order`, `swapDefect4D_le_of_readShiftFirstOrderStep`, `simple_gap_along_lastCold_and_tendsto_of_readShiftStep_at_the_stage_sides`, `simple_gap_along_lastCold_and_tendsto_of_readShiftFirstOrderStep_at_the_stage_sides` | `StepAlongTheReadTiltAtTheOneBoxOfEachStageOfASchedule4D` |
| `box_two_slab_cluster_of_le`, `carrier_two_slab_cluster_at_the_stage_sides`, `simple_two_slab_cluster_at_the_stage_sides` | `DecayOfCorrelationsFromTheReadingOfABoxAndAtEveryStageOfASchedule4D` |
| `carrier_axis_slabSum_cluster_at_the_stage_sides`, `simple_axis_slabSum_cluster_at_the_stage_sides` | `ClusteringAlongEveryAxisAtEveryStageOfAScheduleFromTheColdBoxOfTheStage4D` |
| `pathFirst_ne_of_odd`, `pathSecond_ne_of_odd`, `pathBlockConf_linkMul_of_odd`, `exists_unread_link_of_square`, `integral_hol_mul_comp_pathBlockConf`, `integral_plaqSum_mul_comp_pathBlockConf`, `tiltMean_readEnergy_zero`, `readShift_zero`, `readShift_zero_eq_neg_mul_deriv`, `readCurv`, `hasDerivAt_readShift`, `swapDefect4D_le_of_readCurv`, `swapDefect4D_le_of_readCurv_of_half_box`, `ReadCurvStep`, `swapDefect4D_le_of_readCurvStep`, `simple_gap_along_lastCold_and_tendsto_of_readCurvStep_at_the_stage_sides` | `FineSquaresUnderTheBlockFieldAndTheSlopeOfTheReadTiltAtTiltZero4D` |
| `le_second_order_of_second_deriv_le`, `le_second_order_of_second_deriv_le_where_le`, `swapDefect4D_le_of_readCurv_where_cold`, `swapDefect4D_le_of_readCurv_where_cold_of_half_box`, `ReadCurvStepWhereCold`, `readCurvStepWhereCold_of_forall`, `swapDefect4D_le_of_readCurvStepWhereCold`, `simple_gap_along_lastCold_and_tendsto_of_readCurvStepWhereCold_at_the_stage_sides` | `CurvatureOfTheReadTiltAskedOnlyAtTheColdTilts4D` |
| `pairDefect`, `LegRate`, `WeightPath`, `one_sub_exp_neg_pairDefect_le_rpow_of_weightPath`, `mixWeight`, `mixEnergy`, `mixWeight_pos`, `exp_mixEnergy_mul_mixWeight`, `mixWeight_zero_right`, `mixWeight_zero_left`, `continuous_mixEnergy`, `continuous_mixWeight`, `integral_mixWeight_pos`, `weightPath_mix_leg`, `ReadPathStep`, `readPathStep_of_readShiftStep`, `readPathStep_of_mix_path`, `swapDefect4D_le_of_readPathStep`, `simple_gap_along_lastCold_and_tendsto_of_readPathStep_at_the_stage_sides` | `StepAlongABrokenPathOfWeightsOnTheFineBoxesWithTheRatesOfItsLegsAdded4D` |
| `slope_le_of_second_deriv_le_where_pos`, `le_second_order_of_second_deriv_le_where_rising`, `le_second_order_of_second_deriv_le_where_le_and_rising`, `swapDefect4D_le_of_readCurv_where_cold_and_rising`, `swapDefect4D_le_of_readCurv_where_cold_and_rising_of_slope_nonneg`, `swapDefect4D_le_of_readCurv_where_cold_and_rising_of_half_box`, `ReadCurvStepWhereRising`, `readCurvStepWhereRising_of_whereCold`, `swapDefect4D_le_of_readCurvStepWhereRising`, `simple_gap_along_lastCold_and_tendsto_of_readCurvStepWhereRising_at_the_stage_sides` | `CurvatureOfTheReadTiltAskedOnlyWhereTheComparisonRises4D` |
| `firstUnread`, `secondUnread`, `firstUnread_snd`, `secondUnread_snd`, `firstUnread_fst_of_ne`, `secondUnread_fst_of_ne`, `pathBlockConf_linkMul_firstUnread`, `pathBlockConf_linkMul_secondUnread`, `plaquetteHolonomy4D_linkMul_of_ne`, `exists_unread_link_of_square_off_square`, `integral_hol_linkMul_firstUnread`, `integral_hol_linkMul_secondUnread`, `integral_hol_mul_hol_mul_comp_pathBlockConf`, `integral_plaqSum_mul_plaqSum_mul_comp_pathBlockConf`, `tiltVar_readEnergy_zero`, `readCurv_zero`, `sq_mul_defectCurvature_le_of_readCurv_le`, `sq_mul_defectCurvature_le_of_readCurv_where_cold`, `sq_mul_defectCurvature_le_of_readCurv_where_cold_and_rising`, `sq_mul_defectCurvature_le_of_readCurvStep`, `sq_mul_defectCurvature_le_of_readCurvStepWhereCold` | `CurvatureOfTheReadTiltAtTiltZeroAndTwoFineSquaresUnderTheBlockField4D` |
| `integral_two_fn`, `integral_four_hol_mul_comp_pathBlockConf`, `integral_exp_four_hol_mul_comp_pathBlockConf` | `FourFineSquaresOfACoarseSquareUnderTheBlockFieldAndTheirConvolution4D` |
| `LayIdx`, `laySlab`, `layCoef`, `layTime`, `layStep`, `laySlab_length`, `meanWord_laySlab`, `layTime_lt`, `layCoef_nonneg`, `slabMono_laySlab`, `lay`, `slabPoly_laySlab`, `lay_shift0Conf`, `lay_reflLinkConfig0`, `sum_lay`, `sum_plaqW`, `plaqW_bounds`, `layC`, `layC_nonneg`, `lay_bounds`, `abs_lay_le`, `continuous_lay`, `expect_affine_sq_sub`, `layMean`, `layPair`, `expect_lay`, `expect_lay_mul_lay`, `layPair_neg`, `sq_mul_actionVariance_eq_sum_layPair`, `comb_block_transpose_mul_trace_cross`, `comb_pair_cs`, `poly_pair_cs`, `wilson_pair_cs`, `sliceB_zero_eq`, `layerB_zero_eq`, `sliceB_single`, `layerB_single`, `slabC_laySlab`, `sum_abs_layCoef_mul_slabC`, `meanE_laySlab`, `pairE_laySlab`, `layMean_bounds`, `layPair_bounds`, `layPair_antipodal_le`, `layPair_cluster`, `hol_congr_time`, `hol_congr_space`, `lay_congr_of_slabClosed`, `plaqW_gaugeTransform4D`, `lay_gaugeTransform4D`, `lay_pullConfig`, `box_layMean_shift`, `box_layPair_shift`, `sum_zmod_eq_sum_range`, `sum_half_sub_sum_full_le`, `card_link3D_and_plaquette3D_slice4`, `layC_slice4`, `defectCurvature_eq_two_mul_actionVariance_sub`, `sq_mul_defectCurvature_le_of_le`, `defectCurvature_le_of_le`, `readCurv_zero_le_of_le` | `CurvatureOfTheComparisonFromTheReadingOfTheBoxOfHalfTheSide4D` |
| `sq_layMean_le_layPair`, `neg_le_sq_mul_defectCurvature_of_le`, `abs_sq_mul_defectCurvature_le_of_le`, `abs_defectCurvature_le_of_le`, `abs_defectSlope_sub_le_of_le`, `abs_readCurv_zero_le_of_le` | `CurvatureOfTheComparisonFromBelowAtAnEvenHalfSideAndItsAbsoluteValue4D` |
| `fineQuad`, `conv4`, `integral_prod_fineQuad_mul_comp_pathBlockConf`, `integral_prod_univ_fineQuad_mul_comp_pathBlockConf`, `coarsePlaneSum`, `convLog`, `continuous_convLog`, `convLog_conj`, `integral_exp_coarsePlaneSum_mul_coarseRead`, `integral_exp_coarsePlaneSum`, `envDefect_coarsePlaneSum_coarseRead`, `two_mul_log_integral_exp_coarsePlaneSum_sub_log` | `FineSquaresOfTheCoarsePlanesUnderTheBlockFieldAndTheCoarseWeightTheyCarry4D` |
| `hconv_affine`, `conv4_affine`, `integral_prod_fineQuad_affine_mul_comp_pathBlockConf`, `hconv_charPlaq_self`, `conv4_affine_charPlaq`, `integral_prod_fineQuad_affine_charPlaq_mul_comp_pathBlockConf` | `FourfoldConvolutionOfAWeightOfOneRealCharacterOnTheSquaresOfTheCoarsePlanes4D` |
| `ymExpect4D_hol_site_const`, `continuous_coarsePlaneSum`, `ymExpect4D_coarsePlaneSum`, `moveEnergy`, `continuous_moveEnergy`, `ymExpect4D_moveEnergy`, `hasDerivAt_envDefect_wilson_coarsePlaneSum`, `moveDefect`, `moveShift`, `moveCurv`, `hasDerivAt_moveDefect`, `hasDerivAt_moveShift`, `moveShift_zero`, `moveDefect_zero`, `moveDefect_one`, `swapDefect4D_convLog_le_of_moveCurv_le`, `swapDefect4D_le_convLog_of_le_moveCurv`, `abs_swapDefect4D_sub_convLog_le_of_abs_moveCurv_le` | `QuarterOfTheSlopeOnTheSquaresOfTheCoarsePlanesAndTheMoveOfTheSettingOntoThem4D` |
| `OffPlane`, `TwoOddLink`, `twoOddLink_firstUnread`, `twoOddLink_secondUnread`, `hol_linkMul_of_twoOdd`, `pathBlockConf_linkMul_of_twoOdd`, `coarsePlaneSum_linkMul_of_twoOdd`, `offPlaneSet`, `offPlaneCount`, `offPlaneSum`, `plaqSum_eq_coarsePlaneSum_add_offPlaneSum`, `card_plaquette4D_eq_add_offPlaneCount`, `integral_hol_mul_of_offPlane`, `integral_hol_mul_hol_mul_of_offPlane`, `integral_offPlaneSum_mul`, `integral_offPlaneSum_mul_offPlaneSum_mul`, `tiltMean_offPlaneSum_zero`, `tiltVar_offPlaneSum_zero`, `offPlaneCount_full`, `hasDerivAt_envDefect_offPlaneSum_zero`, `two_mul_tiltVar_offPlaneSum_zero_sub`, `planeDefect`, `planeShift`, `planeCurv`, `planeDefect_eq_swapDefect4D`, `hasDerivAt_planeDefect`, `hasDerivAt_planeShift`, `hasDerivAt_swapDefect4D_convLog`, `moveShift_one`, `moveCurv_one`, `swapDefect4D_le_convLog_sub_planeShift_of_moveCurv_le`, `swapDefect4D_convLog_le_add_planeShift_of_le_moveCurv`, `convLog_bracket_of_le_moveCurv`, `convLog_bracket_of_moveCurv_le` | `OffPlaneSquaresUnderTheWeightOnTheCoarsePlanesAndTheMovedEndOfTheMove4D` |
| `ymExpect4D_hol_mul_site_const`, `ymExpect4D_coarsePlaneSum_mul`, `ymExpect4D_coarsePlaneSum_mul_plaqSum`, `tiltVar_moveEnergy_zero`, `wilsonPlaneDefect`, `wilsonPlaneShift`, `wilsonPlaneCurv`, `hasDerivAt_wilsonPlaneDefect`, `hasDerivAt_wilsonPlaneShift`, `wilsonPlaneDefect_zero`, `wilsonPlaneShift_zero`, `moveCurv_zero` | `CurvatureOfTheMoveAtWilsonsWeightAndTheCrossMomentOfTheCoarsePlaneSquares4D` |
| `relRate`, `relRate_pos`, `barW`, `barB`, `hasDerivAt_barW_comp`, `hasDerivAt_barB_comp`, `one_sub_exp_neg_le_rpow_of_deriv_lt_rate_mul_relRate`, `one_sub_exp_neg_le_rpow_of_deriv_le_relRate`, `le_of_one_sub_exp_neg_le_one_div_46`, `RelativeSlopeRateAtCold`, `RelativeSlopeBoundAtCold`, `relativeSlopeRateAtCold_mono`, `one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeRateAtCold`, `exp_neg_mul_log_le_log_of_relativeSlopeRateAtCold`, `one_sub_exp_neg_swapDefect4D_le_rpow_of_relativeSlopeBoundAtCold`, `swapDefect4D_le_of_relativeSlopeRateAtCold`, `swapDefect4D_le_of_relativeSlopeBoundAtCold`, `deepBar_succ_rpow_le`, `simple_gap_along_lastCold_and_tendsto_of_relative_rate_where_cold_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_relative_rate_integral_where_cold_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_relative_slope_where_cold_at_a_depth` | `RelativeSlopeAlongTheTiltOfTheStapledStepAndRatesPaidByADepth4D` |
| `swapDefect4D_le_taylor_of_curvature_forward`, `swapDefect4D_double_le_bar_of_slope_and_curvature`, `lastColdOf_add_le_double_of_slope_at_bar_and_curvature`, `slope_or_curvature_large_of_failed_gain`, `lastColdOf_dyadic_ge_of_slope_at_bar_and_curvature`, `lastColdOf_test_ladders_ge_of_slope_at_bar_and_curvature`, `unboundedCold_of_log_slope_at_bar_and_logSq_curvature`, `unboundedCold_of_envelope_vorticityShift`, `hasDerivAt_scaling_comparison_at_level`, `scalingModelDefect`, `scalingModelDefect_le_bar_iff`, `hasDerivAt_scalingModelDefect`, `hasDerivAt_scalingModelDefect_at_bar`, `hasDerivAt_twoLoopSpacing`, `asympFreeModel_slope_at_bar_and_on_the_band`, `unboundedCold_asympFreeModel`, `criticalModelDefect`, `criticalModelDefect_le_bar_iff`, `criticalModel_isGreatest_cold`, `not_unboundedCold_criticalModel`, `hasDerivAt_criticalModel_at_lastCold`, `criticalModel_reciprocal_slopes_le`, `le_taylor_of_hasDerivAt_of_le`, `isGreatest_lastColdOf`, `unboundedCold_of_log_slope_and_logSq_curvature_of_doubling`, `HotFrom`, `not_unboundedCold_of_hotFrom`, `exists_hotFrom_iff_not_unboundedCold`, `exists_isGreatest_cold_of_hotFrom`, `lastColdOf_lt_of_hotFrom`, `lastColdOf_add_sum_gains_lt_of_hotFrom`, `lastColdOf_test_ladders_lt_of_hotFrom`, `frequently_slope_or_curvature_gt_of_hotFrom`, `swapDefect4D_frequently_slope_or_curvature_gt_of_hotFrom`, `lastColdOf_frequently_slope_or_curvature_gt_of_hotFrom`, `frequently_band_slope_gt_envelope_of_hotFrom`, `frequently_vorticityShift_gt_envelope_of_hotFrom`, `criticalModel_hotFrom`, `criticalModel_double_of_le_seventy_five`, `criticalModel_eventually_slope_at_lastCold_gt`, `analyticControlLastCold`, `analyticControlLastCold_pos`, `analyticControlLastCold_lt_one`, `analyticControlLastCold_pow`, `analyticControl_eq_of_nonneg`, `analyticControl_isGreatest_lastCold`, `analyticControl_hotFrom_one`, `hasDerivAt_analyticControl`, `deriv_analyticControl_at_lastCold_ge`, `analyticControl_eventually_slope_at_lastCold_gt`, `analyticControl_eventually_slope_at_lastCold_gt_envelope`, `analyticControl_counterexample`, `flatBarModelDefect`, `flatBarModelSlope`, `flatBarModelCurvature`, `hasDerivAt_flatBarModelDefect`, `hasDerivAt_flatBarModelSlope`, `flatBarModel_double_of_le_seventy_five`, `flatBarModel_hotFrom`, `flatBarModel_isGreatest_cold`, `flatBarModelSlope_at_lastCold`, `flatBarModel_frequently_curvature_gt` | `MultiscaleUVRGBlockPolymerEngine4D` |
| `exists_first_noncold_with_zeros_at_all_large_sides`, `mem_coldSet_of_zeros_away_from_every_coupling`, `eventually_le_lastColdOf_of_mem_coldSet`, `eventually_le_lastColdScheduleOf_of_mem_coldSet`, `tendsto_lastColdOf_of_zeros_away_from_every_coupling`, `tendsto_lastColdScheduleOf_of_zeros_away_from_every_coupling`; `all_sides_on_disc`, `all_sides_at_first_failure`, `every_coupling_of_arbitrary_frequent_sides`, `tendsto_lastColdOf_of_zero_free_discs_at_frequent_sides`, `tendsto_lastColdScheduleOf_of_zero_free_discs_at_frequent_sides`; the count: `survives`, `survivorCount`, `survivorCount_eq_zero_of_no_zero`, `survivors_finite`, `strip_zeros`, `logDeriv_bound`, `regularized_ratio`, `wilson_logDeriv`, `wilson_regular`, `real_sub_zero_ge`, `weight_real_ge`, `cold_of_few_survivors`, `survivors_of_not_cold`, `survivors_at_first_failure`, `every_coupling_of_sparse_survivors`, `tendsto_lastColdOf_of_sparse_survivors`, `tendsto_lastColdScheduleOf_of_sparse_survivors`; `disc_of_diameter`, `annulus_bound`, `small_on_large_disc`, `rate_of_floor`, `split_pow`, `exists_far_interval`, `exists_far_point`, `zeros_finite`, `weight_ge_of_proj`, `ratio_along_segment`, `ratio_along_path`, `norm_ratio_real`, `path_step`, `pow_le_pow_const`, `rpow_log_div`, `cold_point_of_linearly_few_survivors`, `linearly_many_survivors_of_bounded_cold`, `unboundedCold_of_linearly_sparse_survivors`, `tendsto_lastColdOf_of_linearly_sparse_survivors`, `tendsto_lastColdScheduleOf_of_linearly_sparse_survivors`; `contourMoment`, `moment_formula`, `hankel_rank`, `contour_rank`, `ratio_poles`, `wilson_poles`, `survivor_rank`; the failed doubling: `response`, `response_eq_defectSlope`, `failed_step`, `failed_step_slope` | `ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D` |
| `gammaFinite_reflection`, `gammaReal_reflection`, `gammaOne_reflection`, `amp4Finite_eq_gamma_prod`, `tendsto_amp4Finite_placeOne`, `theorem_C4_common_poles_and_zeros`, `theorem_S_five_finite`, `theorem_S_five_one`, `theorem_Z_five_finite`, `theorem_Z_five_one`, `card_total_strata6`, `amp6Finite_pointCount`, `mobius_star_triangle_jacobian`, `edgeG_mobius_and_family`, `theorem_G_four_move_gamma_identity`, `theoremG_convergence_witness`, `theoremG_vanishes_on_family_F`, `planeC1_embeds_in_F`, `theoremG_slice_A_zero`, `theoremG_S3_invariance`, `kg2_kg3_kg4_P1_matches_236_trees`, `kf1_F1_nonsplit_classO_zero`, `koff_OFF1_disagrees`, `clearedDivDiff_polynomial_eq_zero`, `ramanujan_691_divides_clearedDivDiff_11`, `genus1Count_indep_le_10_and_cusp_at_11`, `genus1Count_11_at_5_and_7` | `KampyleAdelicAmplitudes` |

---

## 5. The second order of the mismatch

Sections 3 and 4 moved the dial. This section moves the couplers. Every coupler of an arrangement
is turned a little further, and the deficit of every square is followed to the second order of
the turn. The second order is a sum of three channels, read at the corner where the square
begins (5.2), and none of them depends on how the ball is based (5.3). Over the whole box the
channels are three symmetric matrices (5.4). The third is present exactly where the order of
turns matters (5.5). Its size is the mismatch of the squares themselves (5.6), it stands at
right angles to the other two (5.7), and under a determinant it lowers the logarithm by at
least a fixed multiple of its size (5.8). On a block of the box whose squares are close to
upright, a re-basing brings every coupler of the block close to `1`, the three matrices are
within a bound of the curl matrix of the upright arrangement that does not depend on the size
of the box, and the third order leaves the bound on the logarithm (5.9). The deficit of a
square is given by its first two orders up to the cube of the further turn, and the integral
over a block with the matrix of an arrangement is compared, from both sides, with the Gaussian
integral of the upright arrangement (5.10). The whole-box cubic remainder, the Haar exponential Jacobian, the colour-preserving trace of
the third channel, the six cross-site cross-direction plaquette pairs where the third channel
stands alone, Combes–Thomas decay, and exact ladder moment bounds follow (5.11). Section 5.12
proves the exact lattice one-loop law `−(11/(3π²)) log N` on the antiperiodic box, its
Gaussian Schur telescope, and the two-loop `51/121` rung theorem. Section 5.13 develops the
curved-saddle block step, volume-free local cell polymer partition, covariant quarter-angle
nonlinear relaxation, stapled-kernel normalisation, and normalized Gaussian determinant ratio.
The statements hold at the arrangements of every group that has a faithful carrier (5.14).
Every statement printed with a Lean name is a theorem of the library: proven, and checked by
the kernel. Section 5.16 lists the modules.

### 5.1 A further turn of every coupler

In this section an arrangement is read through the carrier. It is a field of unitary `d × d`
matrices, one for every step,

    U : Link4D N → U(d)        (`Matrix.unitaryGroup (Fin d) ℂ`),

and for a configuration of turns of a group `G` with a faithful carrier `ρ`
(`FaithfulGaugeCarrier`) it is the field of the matrices `ρ(U(e))` (`carrierLinkUnitary`). A **further turn** is a field `X` of skew-Hermitian
matrices, `X(e)* = −X(e)`, one for every step, together with a real number `t`: the coupler of
the step `e` is turned on from `U(e)` to

    U(e) · exp(t X(e))        (`rightExpLinkField`).

Carry the further turns of the four steps of a square `p = (x, μ < ν)` to the corner `x` where
the square begins. With `W₁ = U(x, μ)`, `W₂ = U(x, μ) · U(x + e_μ, ν)` and
`W₄ = W₂ · U(x + e_ν, μ)⁻¹`, they become

    Y₁ = W₁ X(x, μ) W₁*,              Y₂ = W₂ X(x + e_μ, ν) W₂*,
    Y₃ = −W₂ X(x + e_ν, μ) W₂*,       Y₄ = −W₄ X(x, ν) W₄*        (`plaqBaseTransportedLinks`).

The two steps that the square runs backward enter with the opposite sign. Each `Y_k` is
skew-Hermitian (`plaqBaseTransportedLinks_skew`).

**Proven** (`plaqRightExpHolonomy_eq_leftTransport_mul`). For every arrangement `U`, every
further turn `X` and every real `t`, the ball carried around the square in the turned
arrangement comes back turned by

    exp(t Y₁) · exp(t Y₂) · exp(t Y₃) · exp(t Y₄) · U_p .

The identity holds at every `t`. No term of it is dropped.

### 5.2 The deficit of a square to the second order

The deficit of the square `p` in the turned arrangement is a function of `t`,

    f_p(t) = d − Re Tr( the turn U_p of the arrangement U · exp(tX) )        (`wilsonPlaqDeficitCurve`).

Three matrices at the corner carry its first two orders. The first is the **curl** of the
further turn around the square,

    C_p = Y₁ + Y₂ + Y₃ + Y₄        (`plaqCovCurlExact`).

The second is the sum of the commutators of the transported turns, taken in their order around
the square,

    M_p = Σ_{i<j} ( Y_i Y_j − Y_j Y_i )        (`plaqCommutatorSumExact`).

The third is the skew-Hermitian part of the turn that the ball comes back with,

    S_p = ½ ( U_p − U_p* )        (`unitarySinPart`).

Write `⟨A, B⟩ = Re Tr(A* B)` for two matrices (`frobInner`) and `‖A‖ = √⟨A, A⟩` (`frobNorm`).

**Proven** (`wilsonPlaqDeficit_hasDerivAt_first_and_second_exact`). For every arrangement,
every further turn and every square: `f_p` has a derivative at every `t`, the explicit function
`wilsonPlaqDeficitDeriv1Curve`; at `t = 0` the derivative is

    f_p′(0) = ⟨C_p, S_p⟩ ;

and the derivative of the derivative at `t = 0` is the sum of three channels,

    f_p″(0) = q_curl + q_cos + q_para,

    q_curl = ‖C_p‖²                          (`wilsonPlaqQuadCurl`),
    q_cos  = −½ ‖C_p · (U_p − 1)*‖²          (`wilsonPlaqQuadCos`),
    q_para = ⟨M_p, S_p⟩                      (`wilsonPlaqQuadPara`),

with `q_cos ≤ 0` at every arrangement (`wilsonPlaqQuadCos_nonpos`).

The **curl channel** is the square of what the further turns fail to cancel around the square.
The **cosine channel** takes away from it according to the tilt of the ball: `U_p − 1` is the
matrix whose size is the tilt of 1.4, and the channel is zero where the ball comes back
upright. The third channel pairs the commutators of the further turns with the skew part of
the turn of the ball. It is the **paramagnetic channel**.

### 5.3 The channels do not depend on the basing of the ball

A re-basing of the ball at every corner (a gauge transformation) is a field `g` of unitary
matrices on the corners. It changes the arrangement to `g(x) · U(x, μ) · g(x + e_μ)⁻¹`
(`gaugeTransform4D`) and the further turn to `g(x + e_μ) · X(x, μ) · g(x + e_μ)*`
(`gaugeTransformSkewField`).

**Proven** (`plaqCovCurlExact_and_quads_gauge_invariant`). Under every re-basing, each `Y_k`,
the curl `C_p` and the commutator sum `M_p` of a square are conjugated by the one matrix `g(x)`
of the corner where the square begins, and the three channels `q_curl`, `q_cos` and `q_para`
of the square do not change.

### 5.4 The three matrices of the box

Fix `m` skew-Hermitian matrices `T₁, …, T_m` (generators). A real number `v(e, a)` for every
step `e` and every generator `a` gives the further turn `X(e) = Σ_a v(e, a) T_a`
(`vecToSkewField`). In these coordinates the three channels, summed over the squares of the
box, are three real matrices whose rows and columns are the pairs of a step and a generator,

    H_curl,  H_cos,  H_para        (`wilsonHessMatCurl`, `wilsonHessMatCos`, `wilsonHessMatPara`),

and their sum is `H_total = H_curl + H_cos + H_para` (`wilsonHessMatTotal`), the matrix of the
second order of the total deficit of the box in the directions of the generators (the Hessian
of Wilson's action, with the sign of the deficit).

**Proven** (`wilsonHessMat_symm_and_threeTerm_split`). For every box, every arrangement and
every family of generators: the four matrices are symmetric; for every `v` the numbers
`vᵀ H_curl v`, `vᵀ H_cos v` and `vᵀ H_para v` are the sums, over the squares of the box, of the
channels `q_curl`, `q_cos` and `q_para` of the further turn that `v` gives; `vᵀ H_total v` is the
sum of all three; and `vᵀ H_cos v ≤ 0`.

Two real symmetric matrices with `vᵀ A v = vᵀ B v` for every `v` are equal
(`symm_eq_of_quad_eq`). Each of the four matrices is therefore the one symmetric matrix that
has its channel as its form.

*The curl channel over the whole box.* Read the further turn of a step at the corner where the
step begins, `X̃(x, μ) = U(x, μ) · X(x, μ) · U(x, μ)*` (`Xtilde`). At the square
`(x, μ < ν)`, four matrices at the corner are

    A₁ = X̃(x, μ),                               A₄ = X̃(x, ν),
    A₂ = U(x, μ) · X̃(x + e_μ, ν) · U(x, μ)*,     A₃ = U(x, ν) · X̃(x + e_ν, μ) · U(x, ν)*

(`plaqA1` to `plaqA4`), and `Ad Z = U_p · Z · U_p*` is the conjugation by the turn that the
ball comes back with (`adPlaq`).

**Proven** (`plaqCovCurlExact_eq_plaqCurlTrans`, `sum_wilsonPlaqQuadCurl_eq_totalCurlForm`).
For every arrangement, every further turn and every square,

    C_p = (A₁ − Ad A₃) + (A₂ − Ad A₄),

and the curl channel of the box is

    Σ_p q_curl = Σ_x Σ_{μ<ν} ‖ (A₁ − Ad A₃) + (A₂ − Ad A₄) ‖²        (`totalCurlForm`).

The steps: the four transported turns of 5.1 are `Y₁ = A₁`, `Y₂ = A₂`, `Y₃ = −Ad A₃` and
`Y₄ = −Ad A₄`, because the conjugation by `U_p` undoes the two couplers by which `A₃` and `A₄`
differ from the turns carried along the other side of the square; a sum over the squares of
the box is a sum over the corners and the pairs of knobs `μ < ν` (`sum_plaquettes`).

Three more forms of the further turn are sums over the box. With the divergence at a corner,
`div(x) = Σ_α ( X̃(x, α) − X(x − e_α, α) )` (`covDiv`):

    G = Σ_x ‖div(x)‖²                                               (`covGaugeFixForm`),
    B = Σ_x Σ_μ ‖X̃(x, μ) − X(x − e_μ, μ)‖²
          + Σ_x Σ_{μ<ν} ( ‖A₁ − Ad A₃‖² + ‖A₂ − Ad A₄‖² )           (`bochnerForm`),
    W = Σ_x Σ_{μ<ν} 2 ⟨A₁, A₄ − Ad A₄⟩                              (`weitzenbockForm`).

**Proven** (`exact_lattice_weitzenbock_bochner_split`,
`curl_channel_add_gaugeFix_eq_bochner_add_weitzenbock`). On every periodic box of four
dimensions, for every arrangement and every further turn,

    Σ_p q_curl + G = B + W .

`B` is a sum of squares (`bochnerForm_nonneg`). `W` is zero at an arrangement in which every
turn `U_p` commutes with every transported generator (`wilsonHessMatWeitz_abelian_eq_zero`),
and at the upright arrangement, where the identity reads

    Σ_p q_curl + G = Σ_μ Σ_α Σ_x ‖X(x + e_α, μ) − X(x, μ)‖²

(`flat_feynman_gauge_eq_four_scalar_laplacians`): one lattice Laplacian for each knob of the
step. In the coordinates of the generators `W` has a symmetric matrix `H_W`
(`wilsonHessMatWeitz`, `wilsonHessMatWeitz_isSymm`) whose entries between two steps of the same
knob are zero (`wilsonHessMatWeitz_lorentzOffDiag`).

**Proven** (`trace_inv_mul_wilsonHessMatWeitz_eq_zero`). For every arrangement, every family of
generators and every real matrix `K` on the pairs of a step and a generator with `det K ≠ 0`
whose entries between steps of different knobs are zero:

    Tr( K⁻¹ · H_W ) = 0 .

The inverse of a matrix that keeps the knob of the step keeps it
(`inv_lorentzBlockDiag_of_lorentzBlockDiag`), and the trace of the product of a matrix that
keeps the knob with one that always changes it is zero.

*The gradient of a function that the re-basing of the ball does not change has no divergence.*

**Proven** (`gaugeTransform4D_siteGauge_expUnitary`, `sum_frobInnerC_gaugeDirection`,
`frobInnerC_covDiv_eq_zero_of_gaugeInvariant`, `covDiv_skew`,
`covGaugeFixForm_eq_zero_of_gaugeInvariant`,
`totalCurlForm_eq_bochner_add_weitzenbock_of_gaugeInvariant`). Take an arrangement `U` of
unitary matrices on a box with every side at least 2, a position `x` and a skew-Hermitian
matrix `A`. Re-base the ball at the one position `x` by `exp(tA)`, and nowhere else. The
arrangement moves to `U · exp(t Y)`, step by step, with

    Y(e) = U(e)* · A · U(e)   on the steps that leave x,
    Y(e) = −A                 on the steps that arrive at x,
    Y(e) = 0                  on the other steps        (`gaugeDirection`).

For every field `X` of matrices on the steps,

    Σ_e ⟨X(e), Y(e)⟩  =  ⟨ div(x), A ⟩ ,

`div` the divergence of `X` above. Call `X` the gradient of a real function `φ` of the
arrangement at `U` when, along every field `Y` of skew-Hermitian matrices, the derivative at
`t = 0` of `φ(U · exp(t Y))` is `Σ_e ⟨X(e), Y(e)⟩` (`IsLinkGradient`). If `X` is the gradient of
`φ` at `U` and `φ` does not change when the ball is re-based at `x` by `exp(tA)`, for every
real `t`, then

    ⟨ div(x), A ⟩ = 0 .

If moreover `X` has skew-Hermitian values, and `φ` does not change under the re-basing at any
one position by the exponential of any skew-Hermitian matrix, then `div(x)` is itself
skew-Hermitian and is orthogonal to itself at every position:

    G = 0 ,        Σ_p q_curl = B + W .

For the gradient of a function that reads closed loops only, the curl channel is the sum of
the squares `B` and the form `W`, with no term for the fixing of a basing. No basing is fixed
in the statement or in its proof: the derivative of a constant is zero.

### 5.5 The third channel is the mark of turns that do not commute

**Proven** (`wilsonHessMatPara_linkBlockDiag_eq_zero_and_trace_zero`). On a box with every side
at least 2, for every arrangement and every family of generators: every entry of `H_para`
between two generators at one and the same step is zero; the trace of `H_para` is zero; and
`Tr(D · H_para) = 0` for every matrix `D` that has no entry between two different steps.

**Proven** (`wilsonHessMat_abelian_collapse_and_u1_instantiation`). If every matrix of the
arrangement commutes with every generator, and the generators commute with one another, then

    H_para = 0,    H_curl(U) = H_curl(1),    H_total(U) = H_curl(1) + H_cos(U),

where `1` is the upright arrangement, and `vᵀ H_total(U) v ≤ vᵀ H_curl(1) v` for every `v`. A
ball pinned through its top, the circle group, is in this case at every arrangement
(`wilsonHessMat_u1_exact_collapse`): its third channel is zero, its curl matrix does not see
the arrangement, and what is left is the cosine channel alone.

**Proven** (`su2_su3_paramagnetic_casimir_exact_vs_u1`). With the generators
`su2OrthoBasis`, `su3OrthoBasis` and `u1OrthoBasis`, each a family of skew-Hermitian matrices
with `⟨T_a, T_b⟩ = δ_ab` (`su2OrthoBasis_skew_and_orthonormal`,
`su3OrthoBasis_skew_and_orthonormal`, `u1OrthoBasis_skew_and_unit`), the sum over `a`, `b` of
`⟨T_a T_b − T_b T_a, T⟩²` against one generator `T` of the family is `4` for `SU(2)`, `6` for
`SU(3)` and `0` for the circle group.

**Proven** (`su2_su3_lattice_wilsonHessMatPara_strict_pos_vs_u1`). Take the upright arrangement
and turn one coupler by the angle `θ` about one axis (`singleLinkTwistConfig`, with
`su2CartanRot θ` or `su3CartanRot θ`). On every box with every side at least 2 and at every `θ`,
for two neighbouring steps of a square through the turned step: the entry of `H_para` between
the first generator at the one and the second generator at the other is `−sin θ`, for `SU(2)`
and for `SU(3)`; the sum of the squares of the entries of `H_para` between the two steps is
`2 sin² θ` for `SU(2)` and `3 sin² θ` for `SU(3)`; and for the circle group the same sum is `0`
at every arrangement.

*The first order in the turn of the ball.* Let `A₁`, `A₄` be skew-Hermitian matrices and `F`
any matrix, and put

    W(s) = 2 · ⟨ A₁ , A₄ − exp(sF) · A₄ · exp(−sF) ⟩,
    q(s) = ⟨ M , ½ ( exp(sF) − exp(−sF) ) ⟩,

where `M` is the sum of the commutators of 5.2 for the four matrices `A₁, A₄, −A₁, −A₄` in this
order. For a skew-Hermitian `F`, `q(s)` is the paramagnetic channel of a square whose ball
comes back turned by `exp(sF)` and whose transported turns are those four matrices; `W(s)`
pairs `A₁` with what `A₄` loses when it is carried once around that square.

**Proven** (`hasDerivAt_weitzenbock_at_identity`, `hasDerivAt_total_spin_coupling_factor_two`).
At `s = 0`,

    W′(0) = 2 · ⟨ A₁A₄ − A₄A₁ , F ⟩,        q′(0) = 2 · ⟨ A₁A₄ − A₄A₁ , F ⟩,

and so `(W + q)′(0) = 4 · ⟨ A₁A₄ − A₄A₁ , F ⟩`. Both vanish for turns that commute. To the
first order in the turn of the ball the two have the same size and the same sign, and the
commutator of the two transported turns is paired with the turn of the ball with the weight
four.

*A twist through a plane.* What turns that do not commute can do, and a ball pinned through
its top cannot, shows in the cost of a twist. For the circle group, give every square `p` of a
plane of `N₀ × N₁` squares an angle `ψ_p` with `|ψ_p| ≤ π`, and let the angles of the plane sum
to `π` up to a multiple of `2π`: half a turn in all.

**Proven** (`one_sub_cos_ge_two_div_pi_sq`, `u1_timeTwist_plane_action_ge`,
`u1_timeTwist_4D_cubic_action_ge_two`). For `|φ| ≤ π`, `1 − cos φ ≥ (2/π²) · φ²`. On such a
plane,

    Σ_p ( 1 − cos ψ_p ) ≥ 2 / (N₀ · N₁) ,

and if each of the `N²` parallel planes of a box of side `N` carries such angles, the sum of
`1 − cos ψ_p` over all of them is at least `2`. Half a turn through every plane costs the
circle group a deficit of at least two, in a box of any size.

For `SU(2)` take the two matrices

    J₁ = [ 0  i ; i  0 ],        J₂ = [ 0  1 ; −1  0 ]        (`su2J1`, `su2J2`).

**Proven** (`su2J1_unitary_and_det`, `su2J2_unitary_and_det`, `su2J1_su2J2_commutator`,
`su2_twistEater_zero_action`). Both are unitary of determinant one, and
`J₁ · J₂ · J₁* · J₂* = −1`. Let the arrangement be `J₁` on the steps of knob 0 that leave the
layer `x₀ = 0`, `J₂` on the steps of knob 1 that leave the layer `x₁ = 0`, and `1` on every
other step (`su2TwistEater`); and let the twist change the sign of the turn of the ball around
the one square of the knobs 0 and 1 at `x₀ = x₁ = 0`, in every plane (`su2TwistedPlaq`). On a
box with at least two stops on the knobs 0 and 1, every twisted square of this arrangement has
the turn `1`, and the sum of `1 − ½ Re Tr` over all squares is `0`.

The two matrices do not commute, and their commutator is the twist. The same half turn that
costs the circle group at least two costs `SU(2)` nothing.

### 5.6 The size of the third channel is the mismatch of the squares

A **frame** is a family `X₁, …, X_k` of `n × n` matrices that is an orthonormal basis of the
traceless skew-Hermitian matrices: each `X_i` is skew-Hermitian and traceless,
`⟨X_i, X_j⟩ = δ_ij`, and every traceless matrix is a complex combination of the `X_i`
(`ColorFrame`, with the fields `skew`, `traceless`, `orth`, `span`). For the square `p` let
`B_p` be the traceless part of the skew part of the turn of the ball,

    B_p = S_p − ( Tr S_p / d ) · 1        (`plaqForce`).

**Proven** (`mixed_block`). For two frames `X`, `Y` of `n × n` matrices, a traceless
skew-Hermitian matrix `B` and a complex number `z`:

    Σ_{i,j} ( ½ ⟨X_i Y_j − Y_j X_i, B + z · 1⟩ )² = (n / 2) · ⟨B, B⟩ .

The two frames need not be equal. The multiple `z · 1` of the identity does not enter the
value.

**Proven** (`plaqHessPara_sq_sum`). On a box with every side at least 2, in a frame of `d × d`
generators, for every arrangement and every square `p`: the sum of the squares of the entries of
the paramagnetic matrix of the one square `p` (`plaqHessPara`) is

    6 d · ⟨B_p, B_p⟩ .

The steps of the proof are statements of their own. The four steps of a square are four
different steps (`plaqLink`, `plaqLink_injective`). The frame, transported to the corner from
each of the four positions of the square, is a frame again (`plaqFrame`, `plaqFrame_colorFrame`).
The entry of the matrix of the square between the generator `c` at the position `a` and the
generator `c′` at a different position `b` is `± ½ ⟨F_a c · F_b c′ − F_b c′ · F_a c, S_p⟩`, with
`F_a`, `F_b` the transported frames, and the entry is zero when `a = b` (`para_entry`) or when a
step is none of the four (`para_eq_zero_of_not_link`). Each of the twelve ordered pairs of
different positions gives `(d / 2) · ⟨B_p, B_p⟩` by `mixed_block`.

**Proven** (`wilsonHessMatPara_sq_sum`). On a box with every side at least 3, for every
arrangement and every frame of `d × d` generators:

    Σ_{i,j} (H_para)_{ij}² = 6 d · Σ_p ⟨B_p, B_p⟩ .

On such a box two squares that have two different steps in common are one square
(`plaq_eq_of_two_links`), so the matrices of two different squares have no entry in common, and
the squares of the entries add over the squares of the box. On a box with a side 2, two
different squares share both of their parallel steps.

The sum on the right is taken over the squares of the box, and each term is read from the turn
with which the ball comes back around one square. The third channel of the whole box is
therefore as large as the squares are mismatched, in the part of the mismatch that no multiple
of the identity carries, and the factor is `6 d`: six for the six pairs of positions of a
square, `d` for the dimension of the carrier.

The same mismatch bounds the first order of 5.2. Let `g(e, c)` be the first order of the total
deficit of the box for the further turn of the one generator `c` at the one step `e`: the sum,
over the squares, of `⟨C_p, S_p⟩` (`wilsonGrad`), which is the derivative at `t = 0` of the
total deficit along that further turn (`hasDerivAt_totalDeficit`).

**Proven** (`wilsonGrad_sq_sum_le`). For every box, every arrangement and every frame of `d × d`
generators:

    Σ_{e,c} g(e, c)² ≤ 24 · Σ_p ⟨B_p, B_p⟩ .

A step is the step of at most six pairs of a square and a position
(`card_plaqLink_fibre_le`), which gives the factor six (`sq_sum_fibre_le`). A square has four
steps, which gives the factor four. In a frame, the squares of the products of the members with
`B_p` sum to `⟨B_p, B_p⟩` (`frame_parseval`), and the multiple of the identity in `S_p` does not
enter (`frobInner_sinPart_eq_plaqForce`).

**Proven** (`wilsonGrad_sq_sum_le_para`). On a box with every side at least 3, for every
arrangement and every frame of `d × d` generators:

    d · Σ_{e,c} g(e, c)² ≤ 4 · Σ_{i,j} (H_para)_{ij}² .

The third channel is at least as large as the first order: at an arrangement where the total
deficit has a slope along some further turn, the paramagnetic matrix is not zero.

*Generators of any group of unitary matrices.* The count of `mixed_block` does not need the
generators to span all traceless skew-Hermitian matrices. A **frame of a Lie subalgebra** with
the constant `c` (`LieSubalgebraFrame d m c`) is a family `T₁, …, T_m` of skew-Hermitian `d × d`
matrices with `⟨T_a, T_b⟩ = δ_ab`, such that every commutator `T_a T_b − T_b T_a` is a real
combination of the family, and

    Σ_{a,b} ⟨T_a T_b − T_b T_a, T_c⟩ · ⟨T_a T_b − T_b T_a, T_e⟩ = c · δ_ce .

For a matrix `S` let `π(S) = Σ_c ⟨T_c, S⟩ · T_c` be its projection on the real span of the
family (`projLie`); then `⟨π(S), π(S)⟩ = Σ_c ⟨T_c, S⟩²` (`frobNormSqC_projLie`). An orthonormal
basis of the span is a family `X_i = Σ_a O_ia · T_a` with `O` a real orthogonal matrix
(`IsOrthBasisOf`). If a unitary matrix `V` carries every `T_i` into the span under
`Z ↦ V Z V*`, the family `V T_i V*` is such a basis (`isOrthBasisOf_conj_unitary`). The
transport of the generators to the corner of a square, in 5.1, is a conjugation by a unitary
matrix; where that matrix keeps the span, the transported generators are again an orthonormal
basis of it.

**Proven** (`mixed_block_general`). For a frame of a Lie subalgebra with the constant `c`, two
orthonormal bases `X`, `Y` of its span, and any matrix `S`:

    Σ_{i,j} ( ½ ⟨X_i Y_j − Y_j X_i, S⟩ )² = (c / 4) · ⟨π(S), π(S)⟩ .

**Proven** (`plaq_para_sq_sum_general`). For four orthonormal bases `F₁, …, F₄` of the span, one
for each position of a square, and any matrix `S`: the sum, over the twelve ordered pairs of
different positions `a ≠ b`, of `Σ_{i,j} ( ½ ⟨F_a i · F_b j − F_b j · F_a i, S⟩ )²` is

    3 c · ⟨π(S), π(S)⟩ .

The frames of this subsection are the case `c = 2n`.

**Proven** (`lieSubalgebraFrame_of_colorFrame`, `sum_sq_bracket_of_colorFrame`). A frame `X` of
the traceless skew-Hermitian `n × n` matrices is a frame of a Lie subalgebra with the constant
`2n`: for every traceless skew-Hermitian `B`,

    Σ_{a,b} ⟨X_a X_b − X_b X_a, B⟩² = 2n · ⟨B, B⟩ ,

and the commutators of its members are real combinations of its members, because `Tr(A* B)` is
a real number for two skew-Hermitian matrices (`trace_conjTranspose_mul_im_eq_zero`,
`trace_conjTranspose_mul_of_colorFrame`). So for two orthonormal bases `Y`, `Z` of the real
span of such a frame and any matrix `S`,
`Σ_{i,j} ( ½ ⟨Y_i Z_j − Z_j Y_i, S⟩ )² = (n / 2) · ⟨π(S), π(S)⟩`
(`mixed_block_general_of_colorFrame`): the factor `c / 4` is the `n / 2` of `mixed_block`, and
the factor `3 c` is the `6 d` of `plaqHessPara_sq_sum`. For the generators of another group of
unitary matrices the factor is `3 c`, and in the place of `⟨B_p, B_p⟩` stands
`⟨π(S_p), π(S_p)⟩`, the part of `S_p` that lies along those generators.

The statements for the whole box hold in the same generality. Say that a unitary matrix `V`
**keeps the span** of a frame when `V T_i V*` lies in the real span of the family for every `i`
(`KeepsSpan`); a product of matrices that keep the span keeps it (`keepsSpan_mul`).

**Proven** (`plaqFrame_isOrthBasisOf`, `plaqHessPara_sq_sum_general`,
`wilsonHessMatPara_sq_sum_of_keepsSpan`, `wilsonHessMatPara_logDet_le_of_keepsSpan`). Let `F` be
a frame of a Lie subalgebra with the constant `c`, and take an arrangement in which the matrix
of every coupler, and its inverse, keep the span of `F`. Then at every square the generators
transported to its corner from each of its four steps are an orthonormal basis of the span. On a
box with every side at least 2, the sum of the squares of the entries of the paramagnetic
matrix of a square `p` is

    3 c · ⟨π(S_p), π(S_p)⟩ .

On a box with every side at least 3, the sum of the squares of the entries of `H_para` is

    3 c · Σ_p ⟨π(S_p), π(S_p)⟩ ,

and for every symmetric matrix `B` such that the forms of `B` and of `B + H_para` lie between
`c₀ > 0` and `Λ` times the sum of the squares,

    ½ ( log det (B + H_para) − log det B ) ≤ ½ Tr( B⁻¹ H_para ) − ( 3 c / (4 Λ²) ) · Σ_p ⟨π(S_p), π(S_p)⟩ .

The count of this subsection and the bound of 5.8 under a determinant are therefore statements
about the generators of every group of unitary matrices whose members keep the span of their
generators, with `3 c` in the place of `6 d` and `⟨π(S_p), π(S_p)⟩` in the place of
`⟨B_p, B_p⟩` (`wilsonHessMatPara_sq_sum_general`, `wilsonHessMatPara_logDet_le_general`, where
the hypothesis is asked of the four transported frames of each square).

Two frames besides these are written out. The three antisymmetric `3 × 3` matrices with the
entries `±1/√2` are a frame of a Lie subalgebra with the constant `1`: they are orthonormal,
`T₀ T₁ − T₁ T₀ = −(1/√2) · T₂` with its two cyclic images, and the sum in the definition is
`δ_ce` (`so3LieSubalgebraFrameFast`, `so3BasisFast_orth`, `so3BasisFast_comm_all`). The single
`1 × 1` matrix `(i)` is a frame with the constant `0`, since its only commutator is zero
(`u1LieSubalgebraFrame`). The constant is zero exactly where the count of this subsection is
zero: for a family of generators that commute.

**Proven** (`tracelessSkew`, `exists_colorFrame`, `exists_lieSubalgebraFrame_of_dim`). A frame
exists in every dimension: for every `n` there are a number `k` and matrices `X₁, …, X_k` that
are a frame of the traceless skew-Hermitian `n × n` matrices (`ColorFrame`). The traceless
skew-Hermitian matrices are a real subspace (`tracelessSkew`); a basis of it that is orthonormal
for `⟨·, ·⟩` reproduces each of its members from its inner products; and every traceless matrix
`Z` is

    Z = ½ · (Z − Z*) − (i/2) · ( i · (Z + Z*) ) ,

where `Z − Z*` and `i · (Z + Z*)` are traceless and skew-Hermitian. So every statement of this
subsection that takes a frame holds, in every dimension, for a frame that exists; and for every
`n` there is a frame of a Lie subalgebra of `n × n` matrices with the constant `2n`
(`exists_lieSubalgebraFrame_of_dim`). The frame of the Lie algebra of a group with a faithful
carrier, with the constant of the carrier, is in 5.14.

**Proven** (`sum_frobNormSq_ad_and_trace_ad_sq`). For a frame of a Lie subalgebra with the
constant `c` and an element `X = Σ_c x_c · T_c` of its real span, with `[A, B] = A B − B A`:

    Σ_a ⟨[X, T_a], [X, T_a]⟩ = c · ⟨X, X⟩ ,
    Σ_a ⟨[X, [X, T_a]], T_a⟩ = − c · ⟨X, X⟩ .

The second sum is the trace, over the span, of the map `Z ↦ [X, [X, Z]]`. The steps. For
skew-Hermitian matrices `⟨[A, B], C⟩ = ⟨[C, A], B⟩` (`frobInnerC_comm_cyclic`), so
`⟨[X, T_a], T_b⟩ = Σ_c x_c · ⟨[T_a, T_b], T_c⟩`. The commutator `[X, T_a]` lies in the span,
so its square is the sum over `b` of the squares of these numbers. Summed over `a` and `b`, the
definition of the constant gives `c · Σ_c x_c²`, and `Σ_c x_c² = ⟨X, X⟩`. The second line
follows from the first by `⟨[X, Y], Z⟩ = −⟨Y, [X, Z]⟩` (`frobInnerC_ad_skew`).

### 5.7 The third channel stands at right angles to the other two

**Proven** (`mixed_orthogonal`). For two frames `X`, `Y` of `n × n` matrices, a skew-Hermitian
matrix `B` and any matrix `S`:

    Σ_{i,j} ⟨X_i Y_j − Y_j X_i, B⟩ · ⟨X_i S, Y_j S⟩ = 0 .

The same holds for two orthonormal bases `X`, `Y` of the span of a frame of a Lie subalgebra
(5.6), and for any two matrices `B`, `S` (`mixed_orthogonal_general`): the first factor changes
its sign and the second does not when the two members of the frame are exchanged.

**Proven** (`wilsonHessMat_curlCos_para_sum`). On a box with every side at least 3, for every
arrangement and every frame of generators:

    Σ_{i,j} (H_curl + H_cos)_{ij} · (H_para)_{ij} = 0 .

Between two different steps of a square the entry of the curl and cosine matrix of the square
is `⟨F_a c, F_b c′⟩ − ½ ⟨F_a c · D, F_b c′ · D⟩`, with `D = (U_p − 1)*` (`plaqHessCurlCos`,
`curlCos_entry`). Against the entries of the paramagnetic matrix of the same square it sums to
zero by `mixed_orthogonal`, once with `S = 1` and once with `S = D` (`plaq_curlCos_para_sum`),
and the matrices of two different squares meet in no entry where the paramagnetic one is not
zero.

**Proven** (`wilsonHessMatTotal_sq_sum`). On a box with every side at least 3, for every
arrangement and every frame of `d × d` generators:

    Σ_{i,j} (H_total)_{ij}² = Σ_{i,j} (H_curl + H_cos)_{ij}² + 6 d · Σ_p ⟨B_p, B_p⟩ .

### 5.8 The channels under a determinant

The statements of this subsection are about half the logarithm of the determinant of a
symmetric matrix whose form `vᵀ H v` is at least a positive multiple of `Σ_i v_i²` (the term
of a Gaussian integral with the matrix `H`). Each statement that takes such a matrix also
concludes that its determinant is positive.

**Proven** (`posDef_trace_mul_negSemidef_le_zero`). For a symmetric matrix `H₀` with
`vᵀ H₀ v ≥ c₀ Σ_i v_i²`, `c₀ > 0`, and a matrix `A` with `vᵀ A v ≤ 0` for every `v`:
`Tr(H₀⁻¹ A) ≤ 0`.

**Proven** (`wilsonHessMat_logDet_threeChannel_upper_bound`). Let `R₀`, `R` be symmetric
matrices on the pairs of a step and a generator, and put `H₀ = H_curl(1) + R₀` and
`H₁ = H_total(U) + R`. If the forms of `H₀` and of `H₁` are at least positive multiples of
`Σ_i v_i²`, then `det H₀ > 0`, `det H₁ > 0`, `Tr(H₀⁻¹ H_cos(U)) ≤ 0`, and

    ½ ( log det H₁ − log det H₀ ) ≤ ½ Tr( H₀⁻¹ · ( (H_curl(U) − H_curl(1)) + H_para(U) + (R − R₀) ) ) .

The cosine channel has left the right side: it can only lower the logarithm. For the circle
group with `R = R₀` the right side is zero, and `½ (log det H₁ − log det H₀) ≤ 0` at every
arrangement (`wilsonHessMat_u1_logDet_nonpos`).

**Proven** (`logDet_add_le_trace_sub_sq`). For symmetric matrices `H` and `P` such that the
forms of `H` and of `H + P` lie between `c Σ_i v_i²` and `Λ Σ_i v_i²`, with `c > 0`:

    ½ ( log det (H + P) − log det H ) ≤ ½ Tr( H⁻¹ P ) − Σ_{i,j} P_{ij}² / (4 Λ²) .

The first term on the right is the first order of the left side in `P`. The second term is a
definite drop below it, in the sum of the squares of the entries of `P`. The proof takes `n`
equal steps along the segment from `H` to `H + P`. At each step the first-order bound holds
(`logDet_step_le`); the trace at the point `H + s P` is the trace at `H` less `s` times
`Tr((H + s P)⁻¹ P H⁻¹ P)` (`trace_inv_add_smul_mul`); and that last trace is at least
`Σ_{i,j} P_{ij}² / Λ²` (`trace_inv_mul_inv_mul_ge`). The `n` steps give the constant
`(n − 1) / (4 n)` in place of `1/4` (`path_sum_le`), for every `n`, and so `1/4`.

**Proven** (`wilsonHessMatPara_logDet_le`). On a box with every side at least 3, for every
arrangement, every frame of `d × d` generators and every symmetric matrix `K` such that the
forms of `K` and of `K + H_para` lie between `c Σ_i v_i²` and `Λ Σ_i v_i²`, with `c > 0`:

    ½ ( log det (K + H_para) − log det K ) ≤ ½ Tr( K⁻¹ H_para ) − ( 3 d / (2 Λ²) ) · Σ_p ⟨B_p, B_p⟩ .

Adding the third channel to any such matrix lowers half the logarithm of the determinant,
below its first-order trace, by at least `3 d / (2 Λ²)` times the mismatch of the squares in
the sense of 5.6.

### 5.9 A block of the box near the upright arrangement

The statements of 5.8 take matrices whose forms lie between two positive multiples of
`Σ_i v_i²`. This subsection gives such bounds on a block of the box on which every square is
close to upright, and it removes the third order from the bound on the logarithm.

*The upright form with a block average.* At the upright arrangement the curl channel of the box
and the form `G` of 5.4 add up to one lattice Laplacian for each knob of the step. That sum is
zero on a further turn that is the same at every corner, so it has no positive lower bound of
its own. Let every knob have an even number `2 N_μ` of stops, and cut the box into the blocks
of sixteen corners `2y + ε`, `ε ∈ {0, 1}⁴`. For a number `γ ≥ 0` the **block average** of a
further turn is

    P_γ(X) = (γ / 16) · Σ_y Σ_μ ‖ Σ_ε X(2y + ε, μ) ‖²        (`blockAvgPenalty`).

**Proven** (`flat_balaban_block_coercivity_and_ceiling`,
`block_form_bounds_the_flat_curl_and_gaugeFix_forms`). On every periodic box of four dimensions
with an even number of stops on every knob, for every `γ ≥ 0` and every further turn `X`, with
`‖X‖² = Σ_e ‖X(e)‖²`:

    min(2, γ) · ‖X‖²  ≤  Σ_p q_curl + G + P_γ(X)  ≤  (16 + γ) · ‖X‖² ,

the curl channel and `G` taken at the upright arrangement. The two constants do not depend on
the size of the box. The steps. On the sixteen corners of one block, a function `φ` with the
mean `φ̄` has

    2 · Σ_ε ‖φ(ε) − φ̄‖²  ≤  Σ over the 32 edges of the block of ‖φ(ε) − φ(ε′)‖²

(`hypercube_poincare_exact`, proved on the cube of `2ⁿ` corners by induction on `n`). The
edges inside the blocks are among the terms of the sum of the four Laplacians, and
`Σ_ε ‖φ(ε)‖² = Σ_ε ‖φ(ε) − φ̄‖² + (1/16) ‖Σ_ε φ(ε)‖²`; this gives the lower bound. For the upper
bound, `‖a − b‖² ≤ 2‖a‖² + 2‖b‖²` on each of the sixteen differences at a step, and
`‖Σ_ε φ(ε)‖² ≤ 16 Σ_ε ‖φ(ε)‖²`.

The same sum in the waves of the box: over a coarse wave number `p` there are sixteen fine wave
numbers `p + πσ`, `σ ∈ {0, 1}⁴`; the sum of the four Laplacians is diagonal on them with the
entries `Δ̂(p + πσ)`, where `Δ̂(k) = Σ_α 4 sin²(k_α / 2)` (`lapSymbol4D`), and the block
average is `γ · u u*` with `u_σ(p) = Π_α ( 1 + e^{i(p_α + πσ_α)} ) / 2`, a vector with
`Σ_σ |u_σ(p)|² = 1` (`blockVec4D_normSq_sum_eq_one`).

**Proven** (`sherman_morrison_diag_rankOne_inv`). For positive numbers `d_k`, `γ ≥ 0` and
every complex vector `u`, the matrix `diag(d) + γ · u u*` has the two-sided inverse

    diag(1/d) − ( γ / (1 + γ Σ_k |u_k|² / d_k) ) · (u/d)(u/d)* .

At `p = 0` the vector `u` is `1` at `σ = 0` and `0` at the fifteen other `σ`, the entry
`Δ̂(πσ)` is `0` at `σ = 0` and at least `4` at the others, and
`Σ_{σ ≠ 0} Δ̂(πσ)⁻² = 865 / 2304` (`blockSymbol_at_zero_decouples`).

**Proven** (`lattice_laplacian_vs_continuum_inv_sq_error`,
`lattice_spacing_O_a_sq_convergence`). For a wave number `k ≠ 0` with every `|k_α| ≤ π`, and
`|k|² = Σ_α k_α²`:

    0 ≤ Δ̂(k)⁻² − |k|⁻⁴ ≤ (π⁴ / 96) · |k|⁻² ,

and for `a > 0`, `p ≠ 0` with every `|a p_α| ≤ π`:
`0 ≤ a⁴ · Δ̂(a p)⁻² − |p|⁻⁴ ≤ (π⁴ / 96) · a² · |p|⁻²`. The steps: `0 ≤ θ² − 4 sin²(θ/2) ≤ θ⁴/12`
for every real `θ` (`four_sin_sq_half_error`), and `(4/π²) θ² ≤ 4 sin²(θ/2)` for `|θ| ≤ π`
(`four_sin_sq_half_ge_on_pi`).

*The block and its re-basing.* Let `1 ≤ R ≤ N_μ` for every knob `μ`. The **block of side `R`**
is the set of the corners all four of whose coordinates are below `R` (`inBox4D`). A square
`(x, μ < ν)` is a square of the block when `x` is in the block, `x_μ + 1 < R` and
`x_ν + 1 < R` (`plaqInBox4D`). The **axial re-basing** of an arrangement `U` is the re-basing
by the field `g`, where `g(x)` is the product of the couplers of `U` along a path of four
straight legs from the corner `0` to `x` (`axialGaugeSite4D`); write `U′` for the re-based
arrangement.

**Proven** (`axialGauge_tree_links_eq_one`, `axialGauge_preserves_plaq_frobNorm`). For every
arrangement, of any group: `U′(x, 0) = 1` wherever `x₀ + 1 < R`; `U′(x, 1) = 1` where
`x₀ = 0` and `x₁ + 1 < R`; `U′(x, 2) = 1` where `x₀ = x₁ = 0` and `x₂ + 1 < R`; and
`U′(x, 3) = 1` where `x₀ = x₁ = x₂ = 0` and `x₃ + 1 < R`. And a re-basing of an arrangement of
unitary matrices does not change `‖U_p − 1‖` for any square `p`.

**Proven** (`axialGauge_box_link_dev_le_three_R_Fbg`). Let `U` be an arrangement of unitary
matrices with `‖U_p − 1‖ ≤ F` at every square `p` of the block. After the axial re-basing,
every coupler `(x, μ)` with `x` in the block and `x_μ + 1 < R` has

    ‖U′(x, μ) − 1‖ ≤ 3 · (R − 1) · F .

The bound holds whatever the size of the box.

**Proven** (`axialGauge_box_plaq_threeChannel_perturbation_le`). At a square `p` whose four
couplers are within `M` of `1` and whose turn `U_p` is within `F` of `1`, for every further
turn `X`, with `E_p` the sum of `‖X(e)‖²` over the four steps of the square
(`plaqFluctEnergy4D`):

    | q_curl(U) − q_curl(1) | ≤ (48 M + 144 M²) · E_p,    | q_cos(U) | ≤ 2 F² · E_p,    | q_para(U) | ≤ 3 F · E_p .

**Proven** (`axialGauge_localBox_totalHessian_perturbation_le`,
`axialGauge_faithfulCarrier_localBox_hessian_envelope`). Let `‖U_p − 1‖ ≤ F` at every square
of the block, and put `M_R = 3 · (R − 1) · F`. Over any finite set `S` of squares of the block,
after the axial re-basing, for every further turn `X`,

    | Σ_{p ∈ S} ( q_curl + q_cos + q_para )(U′) − Σ_{p ∈ S} q_curl(1) |
          ≤ ( 48 M_R + 144 M_R² + 2 F² + 3 F ) · Σ_{p ∈ S} E_p .

The same holds for the arrangement `ρ(U)` of every configuration of turns of a group with a
faithful carrier.

*The matrices of the block.* Every step lies on six squares
(`plaquette_incidence_count_eq_six`). Take a family of generators with `⟨T_a, T_b⟩ = 1` for
`a = b` and `0` otherwise.

**Proven** (`wilsonHessMatCurl_flat_le_24`, `flat_wilson_plus_staple_spectral_ceiling`). For
every `v`, `vᵀ H_curl(1) v ≤ 24 Σ_i v_i²`; and if a matrix `R₀` has
`vᵀ R₀ v ≤ C Σ_i v_i²` for every `v`, then `vᵀ ( H_curl(1) + R₀ ) v ≤ (24 + C) Σ_i v_i²`.

Let `ΔH_S(U)` be the matrix, in the coordinates of 5.4, of the sum over a finite set `S` of
squares of the three channels at `U`, less the curl channel at the upright arrangement
(`wilsonBoxHessMatDiff`).

**Proven** (`wilsonBoxHessMatDiff_symm_and_opBound_of_axialGauge`). Let `‖U_p − 1‖ ≤ F` at
every square of the block and let `S` be a set of squares of the block. After the axial
re-basing the matrix `ΔH_S(U′)` is symmetric, and for every `v`

    | vᵀ ΔH_S(U′) v | ≤ 6 · ( 48 M_R + 144 M_R² + 2 F² + 3 F ) · Σ_i v_i² .

*The third order of the logarithm.*

**Proven** (`posDef_logDet_cubic_oddTaylor_prfs`). Let `H₀` and `H₁` be symmetric matrices,
the form of each between a positive multiple and a multiple of `Σ_i v_i²`, and put
`Y = H₀⁻¹ (H₁ − H₀)`. Then `det H₀ > 0`, `det H₁ > 0`, and

    ½ ( log det H₁ − log det H₀ ) ≤ ½ Tr Y − ¼ Tr Y² + (1/6) Tr Y³ .

**Proven** (`posDef_perturbation_coercive_and_cubic_dom`). Let `H₀` be symmetric with
`vᵀ H₀ v ≥ c₀ Σ_i v_i²`, `c₀ > 0`, and `Δ` symmetric with `|vᵀ Δ v| ≤ η · c₀ · Σ_i v_i²`,
`0 ≤ η < 1`. Then `vᵀ (H₀ + Δ) v ≥ (1 − η) · c₀ · Σ_i v_i²`, `Tr( (H₀⁻¹ Δ)² ) ≥ 0`, and

    | Tr( (H₀⁻¹ Δ)³ ) | ≤ η · Tr( (H₀⁻¹ Δ)² ) .

The third order is therefore at most `η/6` times the second, and it leaves the bound:

**Proven** (`wilsonBoxHessMat_axialGauge_autoSPD_cubicFree_logDet`). In the setting of the
bound on `ΔH_S(U′)`, let `H₀` be a symmetric matrix with `vᵀ H₀ v ≥ c₀ Σ_i v_i²`, `c₀ > 0`,
and suppose that

    6 · ( 48 M_R + 144 M_R² + 2 F² + 3 F ) ≤ η · c₀    with `0 ≤ η < 1`.

Put `Δ = ΔH_S(U′)` and `H₁ = H₀ + Δ`. Then `det H₀ > 0`, `det H₁ > 0`,
`vᵀ H₁ v ≥ (1 − η) · c₀ · Σ_i v_i²` for every `v`, and

    ½ ( log det H₁ − log det H₀ ) ≤ ½ Tr( H₀⁻¹ Δ ) − ( ¼ − η/6 ) · Tr( (H₀⁻¹ Δ)² ) .

The condition is on the block alone: on its side `R` and on the tilt `F` of its squares. The
size of the box does not enter it.

*An involution.* Let `Q` be an orthogonal matrix, and let `H₀`, `Δ_e`, `Δ_o` be matrices with
`Qᵀ H₀ Q = H₀`, `Qᵀ Δ_e Q = Δ_e` and `Qᵀ Δ_o Q = −Δ_o`, the determinant of `H₀` not zero.

**Proven** (`orthogonal_involution_trace_odd_eq_zero`, `orthogonal_involution_trace_sq_split`).
`Tr( H₀⁻¹ Δ_o ) = 0`, and
`Tr( (H₀⁻¹ (Δ_e + Δ_o))² ) = Tr( (H₀⁻¹ Δ_e)² ) + Tr( (H₀⁻¹ Δ_o)² )`.

**Proven** (`posDef_logDet_cubicFree_envelope_and_involution`,
`involution_strict_negative_logDet_of_even_ratio`). Let moreover `H₀`, `Δ_e`, `Δ_o` be
symmetric, the form of `H₀` between `c₀ Σ_i v_i²` and `Λ₀ Σ_i v_i²` with `c₀ > 0`, and
`|vᵀ (Δ_e + Δ_o) v| ≤ η · c₀ · Σ_i v_i²` with `0 ≤ η < 1`. Then

    ½ ( log det (H₀ + Δ_e + Δ_o) − log det H₀ )
        ≤ ½ Tr( H₀⁻¹ Δ_e ) − ( ¼ − η/6 ) · Tr( (H₀⁻¹ Δ_e)² ) − ( ¼ − η/6 ) · Σ_{i,j} (Δ_o)_{ij}² / Λ₀² .

If also `½ Tr( H₀⁻¹ Δ_e ) ≤ κ · Σ_{i,j} (Δ_o)_{ij}² / Λ₀²` with `κ < ¼ − η/6`, the left side
is at most `−( (¼ − η/6) − κ ) · Σ_{i,j} (Δ_o)_{ij}² / Λ₀²`, and it is negative whenever
`Δ_o ≠ 0`.

*Two bounds on the square of `H₀⁻¹ A`.*

**Proven** (`posDef_trace_inv_sq_mul_symm_sandwich`). For a symmetric `H₀` whose form lies
between `c₀ Σ_i v_i²` and `Λ₀ Σ_i v_i²`, `c₀ > 0`, and a symmetric `A`:

    Σ_{i,j} A_{ij}² / Λ₀² ≤ Tr( (H₀⁻¹ A)² ) ≤ Σ_{i,j} A_{ij}² / c₀² .

**Proven** (`su2_su3_paramagnetic_resolvent_sq_floor_vs_u1`,
`faithfulCarrier_flat_ceiling_and_haar_resolvent_weld`). On a box with every side at least 2,
for symmetric matrices `H₀` whose forms lie between `c₀ Σ_i v_i²` and `Λ₀ Σ_i v_i²`,
`c₀ > 0`: at the arrangement of `SU(2)` of 5.5 with one coupler turned by the angle `θ`,
`Tr( (H₀⁻¹ H_para)² ) ≥ 4 sin²θ / Λ₀²`; at that of `SU(3)`,
`Tr( (H₀⁻¹ H_para)² ) ≥ 6 sin²θ / Λ₀²`; and at every arrangement of the circle group
`Tr( (H₀⁻¹ H_para)² ) = 0`. For every group with a faithful carrier and a family of generators
as above, with `H₀ = H_curl(1) + R₀` for a symmetric `R₀` of form at most `C Σ_i v_i²`,
`C ≥ 0`, and the form
of `H₀` at least `c₀ Σ_i v_i²`, `c₀ > 0`: the form of `H₀` is at most `(24 + C) Σ_i v_i²`,
and for almost every configuration `U` in the volume of 1.10 the arrangement `ρ(U)` has
`Tr H_para = 0` and

    Σ_{i,j} (H_para)_{ij}² / (24 + C)² ≤ Tr( (H₀⁻¹ H_para)² ) ≤ Σ_{i,j} (H_para)_{ij}² / c₀² .

*A bound relative to the matrix itself.*

**Proven** (`half_log_det_add_le_trace_sub_relative_sq_mathlib`,
`block_propagator_weitzenbock_logDet_drop`). Let `K` and `P` be symmetric matrices with
`vᵀ K v > 0` and `vᵀ (K + P) v > 0` for every `v ≠ 0`, and
`vᵀ (K + P) v ≤ κ · vᵀ K v` for every `v`, with `κ ≥ 1`. Then `det K > 0`,
`det (K + P) > 0`, and

    ½ ( log det (K + P) − log det K ) ≤ ½ Tr( K⁻¹ P ) − ( 1 / (4κ) ) · Tr( (K⁻¹ P)² ) .

Nothing is asked of `P` but its size against `K`, and the drop is measured by `K⁻¹ P` itself.
If `P = P₁ + P₂` with `P₁`, `P₂` symmetric and `Tr( K⁻¹ P₁ ) = 0`, the first term on the right
is `½ Tr( K⁻¹ P₂ )`. The proof brings `K` to the unit matrix by its square root, and uses, for
each eigenvalue `1 + x` of the matrix so obtained, `log(1 + x) ≤ x − x²/(2κ)` on
`−1 < x ≤ κ − 1` (`scalar_log_one_add_le_sub_sq`).

### 5.10 From the second order to an integral over a block

The statements of 5.8 and 5.9 are about matrices. This subsection carries them to an integral.
It bounds what the deficit of a square leaves after its first two orders; it computes the
integral of which half the logarithm of a determinant is the logarithm; it compares the
integral over a block, taken with the matrix of an arrangement, with the same integral taken
with the matrix of the upright arrangement, and with the integral taken with the part of its
own matrix that joins steps of the same knob; and it lets a density stand against the volume of
the coordinates.

*What the deficit of a square leaves after its second order.*

**Proven** (`abs_taylor_cubic_remainder_le`). If a real function `f` has derivatives `f′`, `f″`,
`f‴` at every real number and `|f‴(t)| ≤ M` for `0 ≤ t ≤ 1`, then

    | f(1) − f(0) − f′(0) − ½ f″(0) | ≤ M / 6 .

**Proven** (`plaquette_exact_cubic_remainder_le`). For four skew-Hermitian `d × d` matrices
`Y₁, …, Y₄` and a unitary matrix `V`, the function

    f(t) = d − Re Tr( exp(t Y₁) · exp(t Y₂) · exp(t Y₃) · exp(t Y₄) · V )

has derivatives of the first three orders at every `t`, with
`|f‴(t)| ≤ √d · ( ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ )³` at every `t`, and

    | f(1) − f(0) − f′(0) − ½ f″(0) | ≤ ( √d / 6 ) · ( ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ )³ .

The steps. A curve of unitary matrices whose first three derivatives have norms at most `a`,
`a²`, `a³` (`SmoothUnitaryCurve`) multiplies with a second such curve, of the bound `b`, to a
curve of the bound `a + b` (`SmoothUnitaryCurve.mul`); the curve `exp(t Y)` of a skew-Hermitian
`Y` is such a curve with the bound `‖Y‖` (`SmoothUnitaryCurve.expSkew`). The norm used is the
`‖·‖` of 5.2; it does not change under multiplication by a unitary matrix
(`frobNormC_unitary_mul`), it is at most the product of the norms for a product
(`frobNormC_mul_le`), and it is `√d` for a unitary matrix (`frobNormC_of_unitary`).

By 5.1 the deficit of a square in the turned arrangement is this function, with the `Y_k` of
the square and `V = U_p`; and each `Y_k` has the norm of the further turn at the step `e_k` of
the square that it is carried from (`frobNorm_plaqBaseTransportedLinks`).

**Proven** (`wilsonPlaqDeficit_cubic_remainder_le`). For every arrangement, every further turn
`X` and every square `p` with the steps `e₁, …, e₄`:

    | f_p(1) − f_p(0) − ⟨C_p, S_p⟩ − ½ ( q_curl + q_cos + q_para ) |
          ≤ ( √d / 6 ) · ( ‖X(e₁)‖ + ‖X(e₂)‖ + ‖X(e₃)‖ + ‖X(e₄)‖ )³ .

The first two orders of 5.2 give the deficit of the square at the full further turn up to the
cube of the size of that turn on the four steps, with the constant `√d / 6`, at every
arrangement.

*The Gaussian integral of a matrix.*

**Proven** (`volume_preserving_orth_mulVec`, `integral_gaussian_matrix_posDef`). An orthogonal
`n × n` matrix preserves the volume of `ℝⁿ`. For a symmetric `n × n` matrix `H` with
`vᵀ H v > 0` for every `v ≠ 0`: `det H > 0`, the function `exp( −½ xᵀ H x )` is integrable over
`ℝⁿ`, and

    ∫ exp( −½ xᵀ H x ) dx = √( (2π)ⁿ / det H ),
    log ∫ exp( −½ xᵀ H x ) dx = (n/2) · log(2π) − ½ · log det H .

The steps. `H = U · diag(λ) · Uᵀ` with `U` orthogonal (`real_symm_spectral_decomp`), and every
`λ_i` is positive. The change of variable `x = U y` preserves the volume and makes the
integrand the product over `i` of `exp( −(λ_i / 2) · y_i² )`. The integral of a product of
functions of the single coordinates is the product of their integrals (`integral_prod_fin`),
and the factor of the coordinate `i` is `√( 2π / λ_i )`.

So half the logarithm of a determinant, the quantity of 5.8 and 5.9, is the logarithm of a
Gaussian integral with the sign changed, up to the constant `(n/2) · log(2π)`.

*An integrand that is Gaussian up to a factor, on a part of the space.*

**Proven** (`curved_laplace_integral_log_sandwich`). Let `H` be as above. Let `B` be a
measurable set of `ℝⁿ` and `R` a measurable function with

    | R(x) | ≤ ε₀ + (ε₂ / 2) · xᵀ H x    at every x of B,    0 ≤ ε₂ < 1,

and let `τ < 1` be such that

    ∫_{outside B} exp( −((1 + ε₂)/2) · xᵀ H x ) dx  ≤  τ · ∫ exp( −((1 + ε₂)/2) · xᵀ H x ) dx .

Then `I_B = ∫_B exp( −½ xᵀ H x − R(x) ) dx` is positive, and

    (n/2) log(2π) − ½ log det H − (n/2) log(1 + ε₂) − ε₀ + log(1 − τ)
        ≤  log I_B  ≤
    (n/2) log(2π) − ½ log det H − (n/2) log(1 − ε₂) + ε₀ .

The three numbers have each one meaning. `ε₀` bounds what `R` adds at the centre; `ε₂` bounds
the part of `R` that grows like the quadratic form itself; `τ` is the share of the Gaussian
weight that lies outside `B`.

*The logarithm of a determinant, from both sides.* The bound of 5.9 relative to the matrix
itself has a companion from below.

**Proven** (`half_log_det_add_relative_sandwich`). Let `K` and `P` be symmetric matrices with
`vᵀ K v > 0` for every `v ≠ 0` and

    α · vᵀ K v ≤ vᵀ (K + P) v ≤ κ · vᵀ K v    for every v,    0 < α ≤ 1 ≤ κ .

Then `det K > 0`, `det (K + P) > 0`, and

    ½ Tr( K⁻¹ P ) − ( 1 / (4α) ) · Tr( (K⁻¹ P)² )
        ≤  ½ ( log det (K + P) − log det K )  ≤
    ½ Tr( K⁻¹ P ) − ( 1 / (4κ) ) · Tr( (K⁻¹ P)² ) .

The lower side uses `x − x²/(2α) ≤ log(1 + x)` for `x ≥ α − 1` (`scalar_log_one_add_ge_sub_sq`)
at each eigenvalue, as the upper side used the bound of 5.9.

*The integral over a block against the Gaussian integral.*

**Proven** (`curved_vs_free_smallField_integral_antiScreening_sandwich`). Let `K`, `W`, `H_para`
and `H_cos` be symmetric `n × n` matrices, with `vᵀ K v > 0` for every `v ≠ 0`. Put
`P = W + H_para + H_cos`, and suppose

    α · vᵀ K v ≤ vᵀ (K + P) v ≤ κ · vᵀ K v  for every v  (0 < α ≤ 1 ≤ κ),
    Tr( K⁻¹ W ) = 0,        Tr( K⁻¹ H_cos ) ≤ 0 .

Let `B`, `R`, `ε₀`, `ε₂` and `τ` be as in the statement on `I_B`, for the matrix `K + P`. Put

    Z_B = ∫_B exp( −½ xᵀ (K + P) x − R(x) ) dx,        Z₀ = ∫ exp( −½ xᵀ K x ) dx .

Then both are positive, and

    −½ Tr( K⁻¹ H_para ) + ( 1 / (4κ) ) · Tr( (K⁻¹ P)² ) − (n/2) log(1 + ε₂) − ε₀ + log(1 − τ)
        ≤  log( Z_B / Z₀ )  ≤
    −½ Tr( K⁻¹ (H_para + H_cos) ) + ( 1 / (4α) ) · Tr( (K⁻¹ P)² ) − (n/2) log(1 − ε₂) + ε₀ .

Here `K` stands for the matrix of the upright arrangement on the block, and `P` for what the
arrangement adds to it: a part with no first-order trace, the paramagnetic matrix, and the
cosine matrix, whose trace against `K⁻¹` is never positive (5.8). The lower side says that the
integral over the block is larger than the Gaussian integral of the upright arrangement by at
least `(1/(4κ)) · Tr( (K⁻¹ P)² )` in the logarithm, apart from the first-order trace of the
paramagnetic matrix and the three numbers of the statement on `I_B`.

*The first-order trace, and a comparison that has none.* A matrix on the pairs (step,
generator) **keeps the knob** when it has no entry between steps of different knobs (5.4). For
any matrix `M` on those pairs write `M_∥` for its entries between steps of the same knob and
`M_⊥` for its entries between steps of different knobs (`sectorDiag`, `sectorOff`), so that
`M = M_∥ + M_⊥` (`sectorDiag_add_sectorOff`).

**Proven** (`trace_inv_mul_sectorOff_eq_zero`, `trace_inv_mul_eq_trace_inv_mul_sectorDiag`). If
`K` keeps the knob and `det K ≠ 0`, then for every matrix `N`

    Tr( K⁻¹ N_⊥ ) = 0,        Tr( K⁻¹ N ) = Tr( K⁻¹ N_∥ ).

So against a `K` that keeps the knob, the first-order trace of the paramagnetic matrix is the
trace of its part between steps of the same knob. The paramagnetic matrix of a square has
entries between two different steps of that square only (5.6), and two steps of one square
with the same knob are its two opposite steps. Of the six pairs of steps of a square, the four
pairs of adjacent steps therefore do not enter the first-order trace, and the two pairs of
opposite steps do. Where `K⁻¹` has no entry between two different steps at all, the whole
first-order trace is zero by 5.5.

The part between steps of different knobs can be taken out of the reference matrix altogether,
and then no first-order trace is left.

**Proven** (`half_log_det_sectorSplit_sandwich`, `half_log_det_sectorSplit_gain`,
`integral_sectorSplit_gain_sandwich`). Let `M` be a symmetric matrix with `vᵀ M_∥ v > 0` for
every `v ≠ 0` and

    α · vᵀ M_∥ v ≤ vᵀ M v ≤ κ · vᵀ M_∥ v    for every v,    0 < α ≤ 1 ≤ κ .

Then `det M_∥ > 0`, `det M > 0`, `Tr( M_∥⁻¹ M_⊥ ) = 0`, and

    ( 1 / (4κ) ) · Tr( (M_∥⁻¹ M_⊥)² )  ≤  ½ ( log det M_∥ − log det M )  ≤  ( 1 / (4α) ) · Tr( (M_∥⁻¹ M_⊥)² ) .

If moreover `c₀ · Σ_i v_i² ≤ vᵀ M_∥ v ≤ Λ₀ · Σ_i v_i²` for every `v`, with `c₀, Λ₀ > 0`, then

    ( 1 / (4κ) ) · ( Σ_{i,j} (M_⊥)_{ij}² ) / Λ₀²  ≤  ½ ( log det M_∥ − log det M ),        det M ≤ det M_∥ .

And let `B`, `R`, `ε₀`, `ε₂` and `τ` be as in the statement on `I_B`, for the matrix `M`. Put

    Z_B = ∫_B exp( −½ xᵀ M x − R(x) ) dx,        Z_∥ = ∫ exp( −½ xᵀ M_∥ x ) dx .

Then both are positive, and

    ( 1 / (4κ) ) · Tr( (M_∥⁻¹ M_⊥)² ) − (n/2) log(1 + ε₂) − ε₀ + log(1 − τ)
        ≤  log( Z_B / Z_∥ )  ≤
    ( 1 / (4α) ) · Tr( (M_∥⁻¹ M_⊥)² ) − (n/2) log(1 − ε₂) + ε₀ .

Take for `M` the whole matrix of an arrangement on a block. Its part `M_∥` holds everything
that joins steps of the same knob. Its part `M_⊥` holds the form `W` of 5.4, the entries of the
paramagnetic matrix between adjacent steps of the squares, and the entries of the cosine
matrix between steps of different knobs. The coupling between different knobs raises the
integral over the block above the Gaussian integral of the same-knob part by at least
`(1/(4κ))` times the trace of the square of that coupling carried through `M_∥⁻¹`, with no
first-order term; and the determinant of the whole matrix is at most the determinant of its
same-knob part.

*The volume of the coordinates.* The integrals of this subsection are taken with the volume
`dx` of the coordinates `x` of the further turn. A positive density `J(x)` against that volume
enters through its logarithm.

**Proven** (`curved_laplace_integral_log_sandwich_density`). Let `H`, `B` and `R` be as in the
statement on `I_B`, with `|R(x)| ≤ ε₀ + (ε₂ / 2) · xᵀ H x` at every `x` of `B`. Let `J` be a
positive measurable function with

    | log J(x) | ≤ η₀ + (η₂ / 2) · xᵀ H x    at every x of B,        0 ≤ ε₂ + η₂ < 1,

and let `τ < 1` be at least the share of the weight `exp( −((1 + ε₂ + η₂)/2) · xᵀ H x )` that
lies outside `B`. Then `I_B^J = ∫_B exp( −½ xᵀ H x − R(x) ) · J(x) dx` is positive, and

    (n/2) log(2π) − ½ log det H − (n/2) log(1 + ε₂ + η₂) − (ε₀ + η₀) + log(1 − τ)
        ≤  log I_B^J  ≤
    (n/2) log(2π) − ½ log det H − (n/2) log(1 − ε₂ − η₂) + (ε₀ + η₀) .

A density whose logarithm is bounded by a constant plus a multiple of the quadratic form adds
its two numbers to those of `R` and changes nothing else in the statement.

### 5.11 Whole-box remainders, Haar Jacobian, colour-preserving trace, six cross-direction pairs, Combes–Thomas decay, and ladder moments

*Whole-box cubic remainder and the Haar exponential Jacobian.* Summing the single-square cubic
remainder of 5.10 over all squares of a periodic box yields a volume-free bound, and the exact
Haar exponential-chart Jacobian supplies the density `J(x)` of 5.10 with its `−c_R/24`
quadratic term and strong midpoint convexity.

**Proven** (`action_taylor`, `top_step`, `top_step_curved`, `box_cubic`, `box_haar`).
(i) For any unitary arrangement `U` and skew-Hermitian further turn `X` with
`‖X(e)‖ ≤ r` at every step `e`, the sum over all squares of the box of the cubic remainder
`cubicRest U X hX p` satisfies

    | Σ_p cubicRest U X hX p |  ≤  16 √d · r · Σ_e ‖X(e)‖²,

with a constant that does not depend on the sides of the box (`box_cubic`), and the same
summed Taylor remainder controls the change of Wilson's action and of the top-rung remainder
`topRungRemainder` along a ladder (`action_taylor`, `top_step`, `top_step_curved`).
(ii) For every compact connected simple Lie group `(G, L)`, the exponential chart from the
tangent ball `lieBall` of radius `haarChartRadius ≤ 1/10` carries the normalised Haar volume
`probHaar` and `linkHaar4D` to Lebesgue measure weighted by the positive Jacobian
`haarExpJacobian` (`probHaar_expBall_eq_integral_jacobian`, `linkHaar4D_link_expBall_eq`),
obeying `log_haarExpJacobian_expansion` at each link. Summed over any finite family of links
with `‖X(e)‖ ≤ r ≤ 1/10`,

    | log( Π_e haarExpJacobian(X(e)) ) + ( killingRatio L / 24 ) · Σ_e ‖X(e)‖² |  ≤  C · r² · Σ_e ‖X(e)‖²,

with `C > 0` independent of the number of links (`box_haar`). Moreover,
`−log(haarExpJacobian)` is strictly midpoint-convex with modulus `killingRatio L / 384`,
making the gauge-fixed curved Wilson cube density strictly midpoint-convex on forest balls
(`negLog_haarExpJacobian_midpoint_convex`,
`forestBall_poincare_and_curved_wilson_cube_midpoint_convex`), and the non-tree curved Haar
fibre satisfies global Bakry–Émery coercivity with modulus `β/364 + killingRatio L / 48` across
all box sizes (`sharp_nonTree_curved_haar_bakryEmery_coercive`).

*Colour-preserving bound on `Tr(K⁻¹ H_para)` and the six cross-direction plaquette pairs.*
A matrix on the pairs `(step, generator)` is `ColorPreserving` when its entries between
different generators vanish.

**Proven** (`para_same_color`, `inv_color`, `free_color`, `plaq_trace_le`,
`inverse_para_trace_le`, `scalar_regulator_trace`). On any box with sides at least `2`,
the inverse of a colour-preserving matrix (in particular the flat curl matrix plus any
colour-preserving regulator `R`) is colour-preserving. At a square `p` whose four couplers
obey `‖U − 1‖ ≤ M`, every same-colour entry of `plaqHessPara` is bounded by
`12 M ‖T_c‖² ‖U_p − 1‖`, giving `|Tr(D · H_para)| ≤ Σ_q localTraceCost U T q D (M q)`
against `D = (H_curl(1) + R)⁻¹` for every Lie subalgebra frame.

**Proven** (`separate_sites`, `pair_injective`, `weitz_same_site`, `six_blocks`,
`off_floor`, `determinant_gain`, `su2_twist`, `u1_vanish`). On any periodic box with
sides at least `3`, each square `p` contains six ordered pairs of steps whose two links have
both **different directions** and **different base positions**. On every such pair, both any
direction-preserving matrix `K` and the Weitzenböck matrix `wilsonHessMatWeitz` vanish
identically (`weitz_same_site`), leaving the paramagnetic matrix `H_para` unopposed. For any
`LieSubalgebraFrame` `F` with constant `c_R` kept by every `U(e)` and `U(e)⁻¹`, and
`M = K + H_W + H_para` with `D = sectorDiag direction M`: on each of the six pairs the
squared entries of `sectorOff direction M` sum to `(c_R / 4) · ‖π(S_p)‖²`, whence

    (3 c_R / 2) · Σ_p ‖π(S_p)‖²  ≤  Σ_{i,j} (M_⊥)_{ij}²,

and whenever `a ≤ D ≤ b` (`a, b > 0`) and `α D ≤ M ≤ κ D` (`0 < α ≤ 1 ≤ κ`),
`Tr(D⁻¹ H_W) = 0`, `Tr(D⁻¹ M_⊥) = 0`, `det M ≤ det D`, and

    ( 3 c_R / (8 κ b²) ) · Σ_p ‖π(S_p)‖²  ≤  ½ ( log det D − log det M ),

with explicit entry `−sin θ` on a single-link `SU(2)` twist and exact vanishing `M_⊥ = 0`
on the circle group. Independently of axial gauge fixing, the Gribov-free adaptive Weitzenböck
resolvent also exhibits a strict pair-spectrum logarithmic drop
(`adaptive_weitzenbock_pair_log_strict_drop`, `adaptive_weitzenbock_spectrum_sum_drop`).

*Combes–Thomas exponential resolvent decay and exact signed-moment ladder control.*

**Proven** (`combes_thomas_exp_decay`, `combesThomas_matrix_resolvent_exp_decay`,
`dirichletResolvent_exp_decay_massive`, `dirichletResolvent_exp_decay_massless`,
`balaban_small_field_minimizer_exists_unique`). Any coercive symmetric finite-range matrix
operator obeys Combes–Thomas exponential off-diagonal decay of its inverse in graph distance,
instantiated explicitly for both massive and massless Dirichlet lattice Laplacians, and the
small-field Balaban saddle problem admits a unique minimizer.

**Proven** (`signed_error`, `defect_induction`, `cold_iff_moments`, `uv_iff_moments`,
`uniform_defect_induction`, `prescribed_accuracy`, `cold_of_finite_test`). Along any
doubling ladder, the change `A(β_f; 2^(r+1) L) − A(β_c; 2^r L)` of the comparison equals a
finite signed sum `signedSum` of `k`-mesh block-tilt moments up to `cost / (2 k²)`; the
explicit mesh `mesh (explicitCost …) δ` achieves any prescribed accuracy `δ > 0`, and
characterises both coldness of a doubled box and the ultraviolet dyadic step
`UVTwoLoopDyadicStep4D` purely by finite signed moment sums.

### 5.12 The exact lattice one-loop law `−(11/(3π²)) log N` and the two-loop `51/121` rung

For a background that is covariantly constant along one Lie-algebra direction `X`, the
fluctuation Hessian factors as `H₀ ⊗ 1 + L₁ ⊗ ad_X + L₂ ⊗ (ad_X)²`.

**Proven** (`oneLoop_logDet_difference_sub_casimir_mul_scalar_le`,
`trace_sq_factor_skew_nonpos`). Because `ad_X` is skew-symmetric, `tr(ad_X) = 0` and
`tr((ad_X)²) = −c_R ‖X‖²`; the one-loop determinant difference equals `c_R ‖X‖²` times the
single group-independent scalar lattice invariant
`T = ½ Tr(H₀⁻¹ L₂) − ¼ Tr((H₀⁻¹ L₁)²)` up to the two-vertex cubic remainder, with the
second-order term `−¼ Tr((H₀⁻¹ L₁)²)` non-negative.

Evaluating this scalar invariant for the four-dimensional `SU(2)` Wilson action in background
Feynman gauge around the abelian background `a₂(x) = ε cos(2π x₁ / N)` on the antiperiodic
`N⁴` box gives exact rational and closed-form expressions at every side.

**Proven** (`oneLoopBackgroundShift_four`, `oneLoopNeutralPart_even`,
`oneLoopBackgroundShift_eq_charged_add_neutral`, `oneLoopChargedPart_eq_six_terms`,
`wardSum_closed`).
(i) At side `N = 4`, the exact kernel value of the one-loop background shift is
`oneLoopBackgroundShift 4 = −30353 / 25088` (with charged vector sum `−98132/49`, ghost sum
`−904/49`, and neutral vector sum `−1024`).
(ii) At every even side `N = 2 M`, the neutral part equals `−1/4` identically, and the
charged part `oneLoopChargedPart (2 M)` decomposes into six closed-form momentum sums
(`wardT + freeT + redT1 + redT2 + redT3 + redT4`) with exact Ward-identity closure.

**Proven** (`abs_oneLoopChargedPart_doubling_le`, `summable_oneLoopChargedPart_doubling_base`,
`exists_abs_oneLoopChargedPart_base_add_log_sub_le`, `eleven_div_three_pi_sq_mul_log_two_eq`,
`eleven_div_three_pi_sq_eq_eight_mul_beta0Coeff`, `tendsto_oneLoopChargedPart_doubling_base`,
`tendsto_oneLoopLine_gain`, `tendsto_oneLoopLine_atTop`). Along every dyadic tower
`N_J = 2^J M` (`M ≥ 1`), the doubling increments of `oneLoopChargedPart` satisfy

    oneLoopChargedPart (2^(J+1) M) − oneLoopChargedPart (2^J M)  →  −(11 / (3 π²)) · log 2  =  −8 b₀ log 2,

with geometrically summable error, so `oneLoopChargedPart (2^J M) + (11/(3π²)) log(2^J M)`
converges geometrically to a finite limit. The line of constant one-loop reading rises by the
exact one-loop step per doubling and diverges to `+∞`.

**Proven** (`logDetJet2_telescope`, `logDetJet2_tower`). Under a Gaussian block-averaging
step with fine-to-coarse map `P` and sharpness `a ≠ 0`, the second-order `log det` jet
telescopes identically:
`logDetJet2 H = logDetJet2 (H + a P† P) + logDetJet2 (a · 1 − a² P (H + a P† P)⁻¹ P†)`,
iterating across every height `J` of a multi-scale tower.

**Proven** (`inv_add_smul_resolvent`, `sub_smul_mul_add_eq_one`, `schur_mul_propagator`,
`inv_schur_eq_propagator`, `isUnit_det_schur`, `isUnit_det_of_c0`, `constHom_mul_inv`,
`inv_coarse_eq_propagator`, `det_c0_coarse_ne_zero`, `compP`, `compPd`, `accum`, `compP_zero`,
`compP_succ`, `compPd_zero`, `compPd_succ`, `accum_zero`, `accum_succ`, `inv_tower_eq_propagator`,
`logDetJet2_tower_of_bottom`, `nsq`, `reForm`, `PosRe`, `re_star_mul_self`,
`re_star_dotProduct_self`, `re_star_dotProduct_comm`, `star_dotProduct_conjTranspose_mulVec`,
`nsq_nonneg`, `nsq_pos`, `nsq_add_le`, `reForm_add`, `reForm_smul_conjTranspose_mul`,
`reForm_nonneg_of_posRe`, `det_ne_zero_of_posRe`, `posRe_add_smul`, `rungOp`, `coarseOp`,
`schurMin`, `rungOp_mulVec_schurMin`, `coarseOp_mulVec`, `mulVec_schurMin`, `schur_form_aux`,
`reForm_coarseOp`, `posRe_coarseOp`, `reForm_rungOp_schurMin`, `reForm_coarseOp_eq_sub`,
`reForm_coarseOp_le`, `reForm_coarseOp_ge`, `map_c0_add`, `map_c0_sub`, `map_c0_mul`, `map_c0_inv`,
`map_c0_rung`, `map_c0_coarse`, `posRe_tower`, `logDetJet2_tower_of_posRe`,
`inv_tower_eq_propagator_of_posRe`).
(i) In every commutative ring, for a square `H`, maps `P`, `Pd` and `a b = 1`, with the
determinants of `H` and of `K = H + a Pd P` units: `(a · 1 − a² P K⁻¹ Pd) (b · 1 + P H⁻¹ Pd) = 1`.
In the ring of 2-jets over a field, with `H` and the rung invertible at zero amplitude and
`a ≠ 0`, the operator the coarse fluctuations are left with has the inverse
`a⁻¹ · 1 + P H⁻¹ Pd`, with every order of the background carried, and is invertible at zero
amplitude.
(ii) Down a tower with sharpnesses `a_j ≠ 0`, with `Π_J = P_{J−1} ⋯ P_0`,
`Πd_J = Pd_0 ⋯ Pd_{J−1}`, `A_0 = 0` and `A_{J+1} = a_J⁻¹ · 1 + P_J A_J Pd_J`: from the
invertibility at zero amplitude of the bottom operator and of the rungs, every operator of the
tower is invertible at zero amplitude and

    (H J)⁻¹  =  A_J  +  Π_J (H 0)⁻¹ Πd_J,

so, in characteristic zero, the telescope of `logDetJet2_tower` asks the invertibility of the
bottom operator and of the rungs only.
(iii) Over the complex numbers, for a real `a`, with `K = H + a P† P` invertible,
`S = a · 1 − a² P K⁻¹ P†` and `v = a K⁻¹ P† w`:

    Re (w† S w)  =  Re (v† H v) + a ‖w − P v‖²  =  a ‖w‖² − Re (v† K v).

Where the form of `H` has positive real part at every nonzero vector and `a > 0`, so has the
form of `S`, and `Re (w† S w) ≤ a ‖w‖²`; where `c ‖v‖² ≤ Re (v† H v)` and `‖P v‖² ≤ p ‖v‖²` at
every `v`, with `a, c, p > 0`: `a c / (c + a p) · ‖w‖² ≤ Re (w† S w)`.
(iv) With `Pd_j = P_j†` at zero amplitude, sharpnesses `a_j > 0` and a bottom operator whose
form has positive real part at zero amplitude, every operator of the tower has such a form at
zero amplitude, every rung is invertible there, and at every height `J`

    logDetJet2 (H 0)  =  Σ_{j < J} logDetJet2 (H j + a_j Pd_j P_j)  +  logDetJet2 (H J),

with the closed form of (ii) for `(H J)⁻¹`.

**Proven** (`posRe_of_eigenbasis`, `planeUs_eq_conjTranspose`, `lamReal`, `lamOf_complex_eq`,
`lamReal_pos`, `posRe_opMat_c0`, `posRe_vecOp_c0`, `posRe_ghOp_c0`, `logDetJet2_telescope_of_posRe`,
`posRe_coarse_of_posRe`, `logDetJet2_vecOp_telescope`, `logDetJet2_ghOp_telescope`,
`posRe_coarse_vecOp`, `posRe_coarse_ghOp`).
(i) A complex square matrix `M₀` with `U† M₀ U = n · diag(λ)` and `U† U = n · 1`, `n > 0` and
every `λ_j` a positive real number, has `Re (w† M₀ w) > 0` at every `w ≠ 0`.
(ii) Over the complex phases of the antiperiodic `N⁴` box the matrix of the conjugate plane
waves is the conjugate transpose of the matrix of the plane waves, and the free propagator's
denominator at the momenta `k₁, k₂, k₃, k₄` is the real number

    |1 − e^{i k₁}|² + |1 − e^{i k₂}|² + |1 − e^{i k₃}|² + |1 − e^{i k₄}|²,

positive at every side `N ≥ 1`.
(iii) At every side `N ≥ 3` and every momentum triple, the vector operator of the one-loop
instrument (charged or neutral, with or without the magnetic-moment terms) and its ghost
operator have, at zero amplitude, a form of positive real part at every nonzero vector.
(iv) For every finite coarse index type, every map `P` of jets from the instrument's
fluctuations to the coarse ones with the map back `Pd` its conjugate transpose at zero
amplitude, and every sharpness `a > 0`, with `H` the vector operator or the ghost operator at a
side `N ≥ 3`:

    logDetJet2 H  =  logDetJet2 (H + a Pd P)  +  logDetJet2 (a · 1 − a² P (H + a Pd P)⁻¹ Pd),

and the operator the coarse fluctuations are left with has a form of positive real part at
zero amplitude, so the step is taken again from it.

**Proven** (`posRe_of_floor`, `le_floor_step`, `floor_coarseOp_of_floor`, `floor_tower`,
`ceiling_tower`, `floor_rung_tower`, `window_tower`).
(i) For complex matrices with `m ‖v‖² ≤ Re (v† H v)` and `‖P v‖² ≤ p ‖v‖²` at every `v`, a
sharpness `a > 0`, `0 < p` and `0 < m ≤ a (1 − p)`: `m ‖w‖² ≤ Re (w† S w)` for
`S = a · 1 − a² P (H + a P† P)⁻¹ P†`, the operator the coarse fluctuations are left with; the
floor `a m / (m + a p)` of one step is at least `m`, and a matrix with a positive floor has a
form of positive real part.
(ii) In a tower over the complex numbers with `Pd_j = P_j†` at zero amplitude, sharpnesses
`a_j > 0`, `‖P_j v‖² ≤ p_j ‖v‖²` at zero amplitude with `p_j > 0`, `0 < m ≤ a_j (1 − p_j)` at
every step, and `m ‖v‖² ≤ Re (v† H_0 v)` at zero amplitude, at every level `j`:

    m ‖v‖²  ≤  Re (v† H_j v),     m ‖v‖²  ≤  Re (v† (H_j + a_j P_j† P_j) v),
    Re (w† H_{j+1} w)  ≤  a_j ‖w‖².

The two bounds of one level are the two bounds of the next.

**Proven** (`cube_pathReading_real`, `cube_pathReading_matrix`, `pathReadPenalty`,
`flat_pathBlock_floor`).
The path block map of the soft block step reads, on the coarse link `(y, μ)`, the product of the
two fine links of the direction `μ` that leave the doubled site; at the identity its reading
of a field `X` on the links is `X (2y, μ) + X (2y + e_μ, μ)`. On every periodic box of four
dimensions with even sides, for a field `X` of complex matrices on the links and every
`a ≥ 0`:

    min (2/17) (a/8) · ‖X‖²  ≤  Σ_{μ, α, x} ‖X (x + e_α, μ) − X (x, μ)‖²
                                  +  a Σ_{y, μ} ‖X (2y, μ) + X (2y + e_μ, μ)‖²,

with a constant that does not depend on the sides. On the sixteen corners of a block, for a
function `φ` and two different corners `ε₀`, `ε₁`, with `E` the sum over the edges of the
squared differences: `Σ φ² ≤ (17/2) E + 8 (φ ε₀ + φ ε₁)²`.

**Proven** (`c0_prod`, `jetLog2_one`, `jetLog2_prod`, `map_c0_blockDiagonal`,
`det_c0_blockDiagonal_ne_zero`, `logDetJet2_blockDiagonal`, `blockDiagonal_mulVec_apply`,
`reForm_blockDiagonal`, `posRe_blockDiagonal`, `posRe_blockDiagonal_vecOp_c0`,
`posRe_blockDiagonal_ghOp_c0`, `sum_logDetJet2_vecOp_eq_telescope`,
`sum_logDetJet2_ghOp_eq_telescope`).
(i) The second-order coefficient of a block-diagonal matrix of jets whose blocks are
invertible at zero amplitude is the sum of the coefficients of its blocks; a block-diagonal
complex matrix of blocks whose forms have positive real part has such a form.
(ii) The path block map of the soft block step reads the fine links at the even sites of the
directions across its link, so one block step joins the eight momentum triples with the phases
`(± E₂, ± E₃, ± E₄)` of the one-loop instrument. At every side `N ≥ 3`, for every finite family
of momentum triples, every finite coarse index type, every map `P` of jets from the direct sum
of the fluctuations at the triples to the coarse ones with the map back `Pd` its conjugate
transpose at zero amplitude, and every sharpness `a > 0`, with `H` the block-diagonal matrix of
the vector operators, or of the ghost operators, at the triples:

    Σ_s logDetJet2 (operator at the triple s)
        =  logDetJet2 (H + a Pd P)  +  logDetJet2 (a · 1 − a² P (H + a Pd P)⁻¹ Pd).

**Proven** (`jetAdjoint`, `map_c0_jetAdjoint`, `aliasTriple`, `pathP`, `pathPgh`,
`sum_logDetJet2_vecOp_pathBlock`, `sum_logDetJet2_ghOp_pathBlock`, `posRe_coarse_vecOp_pathBlock`).
The reading of the path block map of the soft block step in the letters of the one-loop
instrument, on the side `N = 2M`: on the coarse link of the direction `μ` at the coarse site
`X` of the direction 1 it reads, for the direction 1, the fine sites `2X` and `2X + 1` with the
coefficient `1`; for the direction 2 of the background, the fine site `2X` with the coefficient
`1 + E₂ e^{−i a₂(2X)}` on the charged field, as a 2-jet in the amplitude, and `1 + E₂` on the
neutral one; for the directions 3 and 4, the fine site `2X` with `1 + E₃` and `1 + E₄`. One
block step joins the eight triples `(n₂ + M b₂, n₃ + M b₃, n₄ + M b₄)`. With `P` this reading,
`Pd` its adjoint taken jet by jet (the conjugate transpose at zero amplitude) and `H` the
block-diagonal matrix of the vector operators, or of the ghost operators, at the eight triples,
at every `M ≥ 2` and every sharpness `a > 0`:

    Σ_{k < 8} logDetJet2 (operator at the triple k)
        =  logDetJet2 (H + a Pd P)  +  logDetJet2 (a · 1 − a² P (H + a Pd P)⁻¹ Pd);

after the step on the vector operator the coarse fluctuations are left with an operator whose
form has positive real part at zero amplitude.

**Proven** (`frobNormSqC_le_two_add`, `flat_blockSum_perturbed_floor`).
The stapled block step reads, at the identity, on the coarse link `(y, μ)`: one eighth of the
sum of the field of the direction `μ` over the sixteen sites of the block (its eight parallel
wires times the two fine links along the direction), plus the mean over its 192 paths of the
transport out at `2y` minus the transport back at `2y + 2e_μ`, a mean of differences of the
field over two steps. On every periodic box of four dimensions with even sides, for a field
`X` of complex matrices on the links, `a ≥ 0`, and every family `τ (y, μ)` of matrices with
`Σ ‖τ‖²` at most `C` times the flat form of `X`, `C > 0`:

    min 1 (min (8a) (4/C)) · ‖X‖²  ≤  Σ_{μ, α, x} ‖X (x + e_α, μ) − X (x, μ)‖²
                                        +  a Σ_{y, μ} ‖Σ_ε X (2y + ε, μ) + τ (y, μ)‖²,

with a constant that does not depend on the sides; for complex matrices `u`, `v`:
`‖u‖² ≤ 2 ‖u + v‖² + 2 ‖v‖²`.

**Proven** (`blockCoord1D_succ`, `blockSiteEquiv_step`, `sum_blockCorner_le`,
`frobNormSqC_real_smul`, `frobNormSqC_sum_le`, `frobNormSqC_sub_le`, `pathCorner`,
`transportTerm`, `stapledTransport`, `stapledReading`, `flatPart`, `sum_twoStep_le`,
`flatPart_nonneg`, `sum_stapledTransport_le`, `flat_stapled_floor`, `sum_blockMean_le`).
The stapled block step has, on the coarse link `(y, μ)`, the mean over the eight wires `η`
(the corners of the block with `η_μ = 0`) and the 24 orders `σ` of the holonomy of the path
out from `2y` to `2y + η` along the axes `σ(0), …, σ(3)`, two steps along `μ`, and the same
path back from `2y + 2e_μ + η`. At the identity its reading of a field `X` on the links is

    R(y, μ)  =  (1/8) Σ_ε X(2y + ε, μ)
                 +  (1/192) Σ_{η, σ} Σ_{k<4} [η_{σ(k)}] ( X(2y + ζ_k, σ(k)) − X(2y + 2e_μ + ζ_k, σ(k)) ),

with `ζ_k` the corner reached after the first `k` steps of the path. Each term of the second
part is a difference of one link at two neighbouring blocks, two steps of the flat form along
`μ`, and the sum over `k` at a fixed order is a sum over the directions, so on every periodic
box of four dimensions with even sides the second part `T` satisfies

    Σ_{y, μ} ‖T(y, μ)‖²  ≤  16 Σ_{μ, α, x} ‖X(x + e_α, μ) − X(x, μ)‖²,

and for `a ≥ 0`, with a constant that does not depend on the sides,

    min 1 (min (a/8) (1/256)) · ‖X‖²  ≤  Σ_{μ, α, x} ‖X(x + e_α, μ) − X(x, μ)‖²  +  a Σ_{y, μ} ‖R(y, μ)‖².

The first part of the reading has the weight one quarter:
`Σ_{y, μ} ‖(1/8) Σ_ε X(2y + ε, μ)‖² ≤ (1/4) ‖X‖²`.

**Proven** (`topC`, `topCd`, `push`, `topC_zero`, `topC_succ`, `topCd_zero`, `topCd_succ`,
`push_zero`, `push_succ`, `push_sub`, `descend`, `descend_succ`, `inv_descend`, `stepDefect`,
`inv_descend_succ_sub`, `reForm_sub`, `reForm_conj`, `map_c0_topCd`, `nsq_topC`,
`reForm_inv_top_succ_sub_le`, `tendsto_reForm_inv_top`).
Count the levels of a tower of block steps from the top: the level `0` is the coarsest, the
map `Q_k` goes from the level `k + 1` to the level `k`, `Qd_k` back, and `b_k > 0` is the
sharpness. For a propagator `Γ` at the level `k`, one step gives `b_k⁻¹ · 1 + Q_k Γ Qd_k` at
the level `k − 1`, the matrix form of the soft block step of the covariance; the propagator
at the top after all the steps is affine in `Γ`:

    push_k(Γ) − push_k(Γ′)  =  C_k (Γ − Γ′) Cd_k,      C_k = Q_0 ⋯ Q_{k−1}.

For matrices of jets whose values at zero amplitude have positive real form, with `Qd_k` the
conjugate transpose of `Q_k` at zero amplitude, the operator `T_k(H)` at the top after the
block steps from the level `k` has `T_k(H)⁻¹ = push_k(H⁻¹)`, and for operators `G_k` on the
levels, at every order of the amplitude,

    T_{J+1}(G_{J+1})⁻¹ − T_J(G_J)⁻¹  =  C_J ( b_J⁻¹ · 1 + Q_J G_{J+1}⁻¹ Qd_J − G_J⁻¹ ) Cd_J.

At zero amplitude, if `‖Q_k† w‖² ≤ r ‖w‖²` with `0 ≤ r < 1` and the form of the bracket at
every level is at most `B ‖v‖²` in absolute value, the forms of the top propagators at `w`
converge as the bottom level is taken finer, and the distance to the limit at the level `J`
is at most `B ‖w‖² r^J / (1 − r)`. For the mean over the block the two inputs are the weight
one quarter above and the bounds `−3/16 ≤ blockStep latticeCov − latticeCov ≤ 1/8` of the
block averages of the lattice Laplacian.

**Proven** (`map_c1_mul`, `map_c2_mul`, `LevelNorm`, `jn`, `jn_nonneg`, `jn_mul_le`,
`norm_entry_le`, `jn_sandwich_le`, `topInv`, `jn_topInv_succ_sub_le`, `reForm_ofReal_smul_one`,
`reForm_inv`, `reForm_step_c0`, `floor_push_c0`, `floor_topInv`, `tendsto_reForm`,
`logDetJet2_inv`, `tendsto_logDetJet2_of_components`, `exists_tendsto_of_norm_succ_sub_le`,
`tendsto_logDetJet2_top`, `exists_weight`, `tendsto_logDetJet2_top_of_bounds`).
The first and second orders of the amplitude at the top. Let `ν` be a family of bounds of the
complex matrices between the levels that is nonnegative, subadditive and submultiplicative,
and at the top level at least the norm of every entry. For a matrix of jets
`M = M₀ + M₁ η + M₂ η²` and a weight `t ≥ 0` put

    ‖M‖_t  =  ν(M₀) + t ν(M₁) + t² ν(M₂).

A product of jets mixes the orders `i` and `j` only into the order `i + j`, so
`‖A B‖_t ≤ ‖A‖_t ‖B‖_t`. With the increment of the top propagator above: if
`‖Q_k‖_t ‖Qd_k‖_t ≤ r < 1` at every level and the one-step defect has `‖·‖_t ≤ B`, then

    ‖ T_{J+1}(G_{J+1})⁻¹ − T_J(G_J)⁻¹ ‖_t  ≤  r^J B,

the three coefficient matrices of the top propagator converge, the limit `L₀` of the first
has the floor `Re (w† L₀ w) ≥ ‖w‖² / b_0`, and the second-order coefficient of the operator at
the top,

    logDetJet2 (T_J(G_J))  =  −[ Tr(Γ₀⁻¹ Γ₂) − (1/2) Tr((Γ₀⁻¹ Γ₁)²) ],     Γ = T_J(G_J)⁻¹,

converges as `J` grows. A weight exists as soon as the parts at zero amplitude contract: if
`ν` of the zero-amplitude parts of `Q_k` and `Qd_k` are at most `ρ₁` and `ρ₂` with `ρ₁ ρ₂ < 1`,
and the first and second orders of the maps and the three orders of the one-step defect are
bounded, some `t ∈ (0, 1]` meets the two conditions.

**Proven** (`walkEnd`, `walkPos`, `walkRead`, `walkEnd_fst`, `walkPos_append`, `walkEnd_append`,
`walkEnd_mul_fac`, `walkEnd_one`, `walkEnd_const`, `sum_single_mul`, `sum_walkRead_mul`, `nxt0`,
`prv0`, `nxt0_prv0`, `prv0_nxt0`, `inx`, `ipv`, `inx_ipv`, `ipv_inx`, `bd`, `bd_mul_bd`,
`sgnFac`, `cstFac`, `hlfFac`, `jexp_c0`, `jexp_true_c1`, `jexp_false_c1`, `jexp_c2`,
`jexp_false_mul_true`, `jexp_zero`, `hlf_false_mul_true`, `hlf_true_mul_false`, `hlfFac_c0`,
`sgnFac_mul_self`, `cstFac_mul`, `adjFac`, `adjFac_inv_mul`, `adjFac_one_charged`,
`adjFac_one_neutral`, `adjFac_zero`, `adjFac_two`, `adjFac_three`, `outList`, `backList`,
`stapledWalk`, `walkEnd_sgn_fwd`, `walkEnd_sgn_bwd`, `cond_iff`, `walkEnd_sgn_out`,
`walkEnd_sgn_back`, `walkEnd_sgn_stapled`, `walkEnd_const_stapled`, `wires`, `wires_card`, `avg`,
`avg_congr`, `avg_const`, `avg_add_mul`, `sum_avg_mul`, `avg_c0`, `dblPos`, `endPos`, `phE`,
`conj_phE_mul`, `pathRead`, `pathEnd`, `pathHalfP`, `pathHalfM`, `planeEnd`,
`pathHalfP_mul_pathHalfM`, `walkEnd_c0_one`, `halfMeanP`, `halfMeanM`, `halfMeanP_mul_recip`,
`halfMeanM_mul_recip`, `walkPos_stapled`, `pathEnd_eq`, `sum_pathRead_mul`, `pathWeight`,
`stapledP`, `coarseStep`, `avg_pathRead_mul`, `stapledP_mul_grad`, `walkRead_two`,
`pathRead_wire0`, `pathHalfP_c0`, `pathHalfM_c0`, `halfMeanP_c0`, `halfMeanM_c0`,
`pathWeight_c0`, `coarseStep_c0`, `sum_logDetJet2_vecOp_stapledBlock`,
`posRe_coarse_vecOp_stapledBlock`).
The stapled block map in the letters of the one-loop instrument, for SU(2) with its
two-dimensional carrier. The stapled kernel of a coarse link depends on the fine field
through the mean of the 192 path holonomies in the carrier; a mean of elements of SU(2) is a
real multiple of a group element, and the kernel is sharp at that element, the coarse link.
With the fine field written as the exponential of the fluctuation times the background, the
holonomy of a path `p` is `(1 + h_p(X)) H_p` to the first order: `h_p` reads every link of
the path at its tail with the transport of the fluctuation from the doubled site, and `H_p`
is the diagonal matrix of a phase `s_p` and its conjugate. The linear part of the coarse link
is, on the charged field,

    P X  =  S⁻¹ mean_p ( s_p⁻¹ h_p(X) ),        S = mean_q s_q⁻¹,

and on the neutral field the mean of the `h_p` with the weights
`(s_p / mean_q s_q + s_p⁻¹ / S) / 2`. In the letters of the instrument `h_p` is the reading
of a walk of covariant steps, whose factor along the direction 2 is the instrument's jet of
the background link, and `s_p` is the product of the square roots of these factors along the
path. On the covariant gradient of a function of the fine sites the reading of a walk
telescopes, and the reading of the coarse link of the direction `μ` at the coarse site `X` is

    Σ_j P[(μ, X), (j, k)] (grad λ)[j]  =  λ(2X) − T (mean_p s_p) S⁻¹ λ(end),

with `T` the transport of the plane wave along the coarse link, the same on the 192 paths:
the reading intertwines the gauge directions of the fine and of the coarse chain, and the
coarse step is a ratio of conjugate means. On the wire with no step out the reading of a path
is the row of the path block map above; at zero amplitude every weight is one. The telescope
of the block step stands on this reading: the sum of the second-order coefficients at the
eight joined triples is the number of the rung plus the coefficient of the coarse operator.

**Proven** (`fsq`, `fsq_nonneg`, `skew_entries`, `fsq_cast`, `det_eq_half_fsq`,
`mul_self_of_skew_traceless`, `centreMat`, `scale_sq`, `centreMat_conjTranspose_mul`,
`centreMat_det`, `centreMat_conj`, `condStepHol_gauge`, `transEnd`, `fwdTransPath_gauge`,
`condStepSite_apply`, `step_cond_iff`, `transEnd_apply`, `fineLiftGauge_cell`,
`fwdTransPath_blockLift`, `mat`, `mat_mul`, `mat_conjTranspose_mul`, `mat_mul_conjTranspose`,
`mat_inv`, `trace_mat_conjTranspose`, `cellMean`, `cellSkew`, `cellSkew_conjTranspose`,
`trace_cellMean_conjTranspose`, `cellSkew_trace`, `blockCentre`, `mat_blockCentre`,
`cellMean_blockLift`, `blockCentre_blockLift`, `continuous_fsq`, `continuous_centreMat`,
`continuous_mat`, `continuous_condStepHol`, `continuous_fwdTransPath`, `continuous_cellMean`,
`continuous_cellSkew`, `continuous_blockCentre`).
The block centre of SU(2). For a coarse site `y` let `A_y` be the mean, in the two-dimensional
carrier, of the 384 parallel transports from the doubled site `2y` to the sixteen corners of
its cell over the 24 orders of the four directions, and

    S_y = (A_y − A_y†) / 2,        H_y = (1 + S_y) / √(1 + ‖S_y‖² / 2).

The trace of an element of SU(2) is real, so `S_y` is skew-Hermitian and traceless; for such
a matrix `S S = −(‖S‖²/2) 1` and `det S = ‖S‖²/2`, so `H_y` is unitary of determinant one,
also where the mean of the transports vanishes. Under the lift of a coarse gauge function
`k`, constant on every cell, each transport from `2y` inside the cell of `y` is conjugated by
`k(y)`, for every order of the directions; hence

    H_y(lift k · U)  =  k(y) H_y(U) k(y)⁻¹,

and `H_y` is a continuous function of the fine field. These two properties of the block
centre are the hypotheses of the identity of the centred kernel that follows.

**Proven** (`integral_gaugeTransform4D`, `integral_centred_shift`,
`integral_centred_stapledBlockKer`, `integral_centred_stapledBlockKer_su2`).
The centred stapled kernel has the integrated weight of the stapled step. Let `H` send a fine
field to a coarse gauge function, continuously, with the block conjugation law
`H(lift k · U) = k H(U) k⁻¹` at every coarse site. For every compact group, every continuous
fine weight `W` invariant under the gauge changes of the fine field and every coarse field
`V`,

    ∫ K(U, H(U) · V) W(U) dU  =  ∫ K(U, V) W(U) dU,

with `K` the stapled block kernel `stapledBlockKer` and `H(U) · V` the coarse field
transformed by `H(U)`; the right side is the stapled step `stepStapledWeight` of `W`. The
change of variables by the lift of a coarse gauge function `k'`, with the covariance of the
kernel and the conjugation law, shows that the left side does not change when `H(U)` is
multiplied on the right by `k'`. It is therefore its own mean over `k'` under the Haar
measure of the coarse gauge functions; the two integrals are exchanged, the left translation
by `H(U)` is taken off, and the stapled step of a gauge-invariant weight is gauge-invariant
in the coarse field. For SU(2) the block centre is such a map, and the identity holds with
no hypothesis on it. The identity is for the integrated weight and for the numerator of every
continuous gauge-invariant insertion, since an insertion times `W` is again such a weight.

**Proven** (`ratio_bound`, `peak`, `peak_difference`, `peak_deriv`, `radial_response`,
`ratio_over_argument_antitone`, `log_integral_sandwich`, `chi`, `pathColumn`, `pathRadius`,
`align`, `normalizer_eq`, `radius_le_one`, `stapled_peak_expansion`, `log_kernel_expansion`,
`dispersion`, `dispersion_eq`, `radius_nonneg`, `log_kernel_dispersion`).
The stapled kernel of SU(2) at every fine field. Let `r` be the modulus of the mean of the
192 path holonomies of a coarse link in the two-dimensional carrier (`pathRadius`), `D` half
the mean over the pairs of paths `p`, `q` of `2 − Re tr(q⁻¹ p)` (`dispersion`), so that
`D = 1 − r²`, and `R(x) = I₁(x)/I₀(x)` the mean of the fundamental character under the
one-link weight (`su2CharRatio1`). The normaliser of the stapled link is the one-link
integral at the sharpness `a r`, at every fine field. The quotient `R(x)/x` decreases on the
positive half line: `x³ (x I₁² + 4 I₀ I₁ − x I₀²)` vanishes at zero and has the derivative
`2 x³ I₁²`. Hence, for `0 ≤ s ≤ t` and `0 < t`,

    R(t) (t² − s²) / (2t)  ≤  log I₀(t) − log I₀(s)  ≤  R(t) (t − s),

and for every fine field, every value `v` of the coarse link and every sharpness `a > 0`

    log K(v)  =  peak(a) − a · deficit(v) + w D + E,     w = a R(2a),     0 ≤ E ≤ w D²,

with `K` the kernel `stapledLinkKer`, `deficit(v)` the mean over the paths `p` of
`2 − Re tr(p⁻¹ v)` (`stapledPathDeficit`) and `peak(a)` the height of the one-link kernel at
its maximum; also `E ≤ w (1 − r)²`. No lower bound on `r` is asked: where the mean of the
paths vanishes the statement reads `w ≤ log N(a) ≤ 2w` for the normaliser `N(a)` of the
one-link integral. Under the cut-off `a r ≥ 1` the height of the stapled kernel is
`peak(a) + (3/2) log r + (3/(16a)) (1/r − 1)` up to `(5/(32a²)) (1/r² − 1)`, and `R(x)` is
`1 − 3/(2x) + 3/(8x²)` up to `5/(4x³)` for `x ≥ 2`: the sharpness of the stapled step and
the term of its normaliser are functions of the fine field through `r` alone.

**Proven** (`before`, `meet`, `pathCorner_eq_meet`, `weight`, `beforeW`, `card_before`,
`etaCount`, `cellCount`, `sum_paths_eq_sum_cells`, `rowB`, `rowT`, `cellCount_univ`,
`cellCount_face`, `rowR`, `sum_rowR_sq`, `cellDiff`, `sum_transportTerm_eq`, `centreTransport`,
`centredTransport`, `centredReading`, `centredReading_eq`, `centredTransport_eq_rows`,
`frobNormSqC_sum_smul_le`, `sum_rowR_div_sq`, `stepEquiv`, `sum_block_le`, `sum_cellDiff_le`,
`sum_centredTransport_dir_le`, `sum_centredTransport_le`, `flat_centred_floor`, `siteGrad`,
`cornerN`, `cornerN_zero`, `cornerN_four`, `cornerN_succ`, `blockDiff`, `transportTerm_siteGrad`,
`sum_transportTerm_siteGrad`, `sum_orders_siteGrad`, `sum_corners_siteGrad`, `sum_cube_split`,
`sum_block_siteGrad`, `stapledReading_siteGrad`, `centreTransport_siteGrad`, `cellMean`,
`centredReading_siteGrad`).
The centred stapled map at the identity. The linear part of the block centre of the cell of
`y` is the mean over the sixteen corners `η` and the 24 orders of the sum of the field along
the transport from `2y` to `η`; the reading of the centred map on the coarse link `(y, μ)`
is the stapled reading minus the difference of the linear parts of the centres of `y` and of
its neighbour along `μ`. A sum over the transports of a cell is a sum over its 64 links: the
number of pairs of a corner and an order whose transport runs through the link of the
direction `ν` at the corner `b`, with `ν` not in `b`, is `90, 22, 10, 6` for
`|b| = 0, 1, 2, 3` over the sixteen corners, and `56, 16, 8` over the eight wires of `μ` for
a link and a corner without `μ`; the orders are counted by the set `P` of the directions that
come before `ν`, `|P|! (3 − |P|)!` orders for each. With the row `r = (2 · wires − corners)/384`
of the direction `μ`,

    centred transport (y, μ)  =  Σ_{b, ν} r(b, ν) ( X(2y + b, ν) − X(2y + 2e_μ + b, ν) ),
    Σ_{b, ν} r(b, ν)²  =  37/384.

By the Cauchy–Schwarz inequality on the links of the cell and two steps along `μ` through
the middle site,

    Σ_{y, μ} ‖centred transport (y, μ)‖²  ≤  (37/96) · flat form of X,

and the floor of a block sum with a part that the flat form bounds, with the number `74/3`,
gives for `a ≥ 0`, uniformly in the box,

    min(1, a/8, 6/37) ‖X‖²  ≤  flat form of X + a Σ_{y, μ} ‖centred reading (y, μ)‖².

On the gradient `λ(x) − λ(x + e_ν)` of a function of the fine sites the terms of a transport
telescope: the stapled reading is `λ(2y) − λ(2y + 2e_μ)`, and the centred reading is the
mean of `λ` over the sixteen sites of the block of `y` minus its mean over the block of the
neighbour. On the gauge directions the centred map reads the coarse gradient of the mean of
the sixteen fine parameters of a block.

**Proven** (`sum_rowR_corner`, `sum_rowR_mul`, `rowCoef`, `sum_rowCoef_corner`,
`sum_rowCoef_mul`, `sum_sq_affine`, `cell_quadratic`, `centredAdjR`, `centredAdjR_block`,
`sum_fine_links_eq`, `sum_centredAdjR_sq_le`, `centredReadR`, `sum_pair_comm`, `duality_dir`,
`duality_shift`, `duality_trans`, `duality_left`, `duality_right`, `centred_duality`,
`sum_centredReadR_sq_le`, `sum_comm_two_two`, `centredReading_apply`, `centredReading_re`,
`centredReading_im`, `sum_centredReading_le`).
The centred reading is a contraction. With the row `r` of the centred transport of each
direction and the row of the direction itself (the weight `1/8` on the sixteen links of the
direction `μ` of a cell, written `m` here),

    m_ν · r_μ = −(1/16) δ_{μν},        r_μ · r_μ' = (17/144) δ_{μμ'} − 25/1152,

by two finite checks on the rows. For the values `a` of a coarse field on the four links of a
coarse site and four numbers `D`,

    Σ_{b, ν} ( a_ν/8 + Σ_μ r_μ(b, ν) D_μ )²
        =  (1/4) Σ a² − (1/8) Σ a D + (17/144) Σ D² − (25/1152) (Σ D)².

The adjoint of the centred reading sends a coarse field `Y` to the fine field with the value
`Y(y, ν)/8 + Σ_μ r_μ(b, ν) (Y(y, μ) − Y(y − e_μ, μ))` on the link of the direction `ν` at the
corner `b` of the block of `y`. With `D` the differences in the bracket, the form above is at
most `Σ_μ ((43/144) Y(y, μ)² + (25/144) Y(y − e_μ, μ)²)`, and the step back along `μ` is a
bijection of the coarse box, so

    ‖adjoint of Y‖²  ≤  (17/36) ‖Y‖².

The pairing of the reading of a fine field with a coarse field is the pairing of the fine
field with the adjoint of the coarse field; by the Cauchy–Schwarz inequality the reading has
the same bound, and, the rows being real, so has the reading of a field of matrices:

    Σ_{y, μ} ‖centred reading (y, μ)‖²  ≤  (17/36) ‖X‖²

on every periodic box of four dimensions with even sides. The constant is below one: at the
identity the centred reading and its adjoint are strict contractions.

**Proven** (`dev_mul_le`, `lin_mul_le`, `dev_star`, `dev_add_star_le`, `lin_star_le`,
`real_smul_eq`, `rho_mem`, `dev`, `condStepHol_dev`, `four_group_lin`, `fwdTransPath_lin`,
`staple_group_lin`, `stapledPathHolonomy_lin`, `pathAvg`, `pathAvg_add`, `pathAvg_sub`,
`pathAvg_conjTranspose`, `pathAvg_const`, `frobNorm_pathAvg_le`, `card_ends`, `card_face_ends`,
`cellLin`, `cellMean_eq`, `cellMean_lin`, `cellSkew_lin`, `frobInner_self_eq_fsq`,
`blockCentre_lin`, `centre_group_lin`, `centredPath`, `centredLinPath`, `centredPath_lin`,
`centredLin`, `linStapledAvg_eq`, `centredPathMean`, `centredPathMean_lin`, `centredLin_eq_rows`,
`stapledLinkAct_centred`, `stapledLinkAct_centredField`).
The derivative of the centred path. For a group with a continuous unitary representation and
a field whose links deviate from the unit by at most `m` in the Frobenius norm, write `d` for
the field of the deviations of the links. The deviation of a product `u v` of unitary matrices
is `(u − 1) + u (v − 1)`, and `(u − 1) + (u − 1)* = −(u − 1)* (u − 1)`; so the matrix of a
transport of a cell is the unit plus the sum of the deviations of its links up to `6 m²`, and
the matrix of a stapled path is the unit plus its linear part up to `49 m²`. For SU(2) the
mean of the 384 transports of the cell of `y` is the unit plus the linear centre `c(y)`, the
mean of the sums of the deviations along the transports, up to `6 m²`; its skew part is `c(y)`
up to `8 m²`; and the block centre `H(y)`, the unit plus the skew part divided by its norm, is

    H(y)  =  1 + c(y) + remainder,      ‖remainder‖ ≤ 16 m²,      ‖H(y) − 1‖ ≤ 4 m.

The centred path of a coarse link is the stapled path between the block centres of its two
ends, the inverse of the centre at the start, the path, the centre at the end. Its matrix,
and the mean of the 192 centred paths of the coarse link `(y, μ)`, is

    1 + ( linear stapled path − c(y) + c(y + e_μ) ) + remainder,      ‖remainder‖ ≤ 181 m²,

and the linear part of the mean is the mean of the deviations over the sixteen links of the
direction `μ` of the block, plus the mean transport along the eight wires minus the linear
centre, at the block minus at its neighbour. For a class function, the action of a coarse link
at the coarse field transformed by the block centres is the mean over the 192 centred paths of
the class function at the inverse of the path times the coarse value: the centred path is the
variable of the centred kernel.

**Proven** (`blockSite4D_eq`, `dblSite4D_eq`, `condStepSite_block`, `condStepSite_corner`,
`linFwdTrans_eq`, `linFwdTrans_sub_eq`, `cellFwdTransAvg_sub_eq`, `cellLin_sub_eq`,
`cellLongWireAvg_eq`, `centredLin_eq_centredReading`, `frobNormSqC_eq`, `sum_centredLin_le`,
`flat_centredLin_floor`, `centredLin_siteGrad`, `centredPathMean_reading`,
`centredPathMean_rows`).
The derivative of the centred path is the centred reading. On a box with doubled sides the
linear transport from the doubled site of `y` is the sum, over the steps the path takes, of
the field of the link at the corner the path has reached, and the three means of the linear
part above are the three parts of the centred reading. At every field of SU(2) whose
deviations `d` are at most `m`, the mean of the 192 centred paths of the coarse link `(y, μ)`
is

    1 + (1/8) Σ_b d(2y + b, μ) + Σ_{b, ν} r(b, ν) ( d(2y + b, ν) − d(2y + 2e_μ + b, ν) )
      + remainder,

with `‖remainder‖ ≤ 181 m²` and `r` the row of the direction `μ`, the counts over the paths
in units of `1/384`. The contraction `17/36`, the floor `min(1, a/8, 6/37)` of the rung and
the identity on the gradients are statements on the derivative of the centred path.

**Proven** (`avgC`, `avgC_congr`, `sum_avgC_mul`, `avgC_add_mul`, `avgC_c0`, `outRead`, `outEnd`,
`outPos`, `outHalfP`, `outHalfM`, `outHalfP_mul_outHalfM`, `outHalfP_c0`, `outHalfM_c0`,
`sum_outRead_mul`, `cenP`, `cenM`, `cenI`, `den`, `denc`, `cenP_c0`, `cenM_c0`, `cenI_c0`,
`den_c0`, `denc_c0`, `den_mul_recip`, `denc_mul_recip`, `cenTurn`, `cenTurnInv`,
`cenTurn_mul_inv`, `cenWeight`, `cenRow`, `cenGrad`, `sum_cenRow_mul`, `recip_c0_of_c0`,
`cenWeight_c0`, `cenTurn_c0`, `cenTurnInv_c0`, `centredStep`, `centredP`, `gaugePar`,
`centredP_mul_grad`, `centredStep_c0`, `outPlane`, `outEnd_eq`, `half_add_half`,
`gaugePar_charged`, `charged_weights`, `gaugePar_neutral`, `neutral_weights`,
`sum_logDetJet2_vecOp_centredBlock`, `posRe_coarse_vecOp_centredBlock`).
The centred block map on the one-loop instrument. On the instrument (the chain of the
direction of the background with antiperiodic ends, a triple of momenta in the other three
directions, jets of the second order in the amplitude of the background) the linear part of
the centred map at the instrument's background is a matrix of jets from the eight joined
triples of the fine chain to the coarse chain. With the fine field the exponential of a
fluctuation times the background, the transport from the doubled site of a coarse site to a
corner of its cell is, to the first order, the unit plus the reading of the links of the
transport, times the diagonal matrix of a phase `s` and its conjugate. The mean of the 384
transports has the diagonal part `m`, the mean of the phases, and the block centre at the
background is the diagonal matrix of the phase `(1 + i Im m)/√(1 + (Im m)²)` and its
conjugate. The linear part of the block centre is the mean of the readings of the transports
with the weights `conj(s)/(1 + i Im m)` on the charged field and `Re(s)/(1 + (Im m)²)` on the
neutral field. The centred map is the stapled reading turned by the block centre at the
start, minus the reading of the centre at the start, plus the reading of the centre at the
end carried back along the coarse link.

On the covariant gradient of a function `λ` of the fine sites, at every joined triple and at
every order of the amplitude,

    centred map ( gradient of λ ) (μ, X)  =  p(2X) − step · p(end of the coarse link),

where `p` is the coarse gauge parameter: `λ` at the site and its transported values at the
sixteen corners, with weights that are jets and sum to one. At zero amplitude every weight of
a transport is one and the turn is one. The telescope of the block step holds with this map
at every side at least two, for both families and every positive sharpness, and the operator
the coarse fluctuations are left with has a form of positive real part at zero amplitude.

**Proven** (`sum_walkRead_nil`, `sum_walkRead_cons_fwd`, `sum_walkRead_cons_bwd`,
`sum_walkRead_append`, `sum_walkRead_proj`, `prevSite`, `shift_prevSite`, `prevSite_shift`,
`boxWalk`, `boxEnd`, `boxWalk_nil`, `boxWalk_fwd`, `boxWalk_bwd`, `boxWalk_append`, `boxEnd_nil`,
`boxEnd_fwd`, `boxEnd_bwd`, `boxEnd_append`, `boxWalk_out`, `boxEnd_out`, `boxWalk_back`,
`boxWalk_stapled`, `linCondStep_apply`, `linFwdTrans_apply`, `linStapledPath_apply`,
`dblCoord_succ`, `transEnd_dbl`, `transEnd_dbl_shift`, `linStapledPath_eq_boxWalk`, `boxRead`,
`centredReading_apply_boxRead`, `sum_normSq_boxRead_le`, `chainPos`, `halfSign`, `planePhase`,
`sgn0`, `cst0`, `fac0`, `val_add_one`, `chainPos_shift`, `sign_step`, `pow_val_add_one`,
`planePhase_shift`, `chainPos_back`, `fac0_mul`, `planePhase_back`, `boxWalk_plane`,
`map_walkRead`, `sum_walkRead_scale`, `adjFac_c0`, `pathRead_c0`, `outRead_c0`, `chainSum`,
`sum_centredP_c0`, `sum_zmod_val`, `sum_zmod_mod`, `headTail`, `sum_chainPos`, `sum_sq_orth`,
`sum_normSq_orth`, `hadE`, `had_orth`, `had_orth_real`, `shift_bij`, `chainPos_iter`,
`planePhase_iter`, `bitShift`, `bitShift_bij`, `chainPos_bitShift`, `planePhase_bitShift`,
`normSq_planePhase`, `phE_alias`, `phE_pow`, `normSq_of_conj_mul`, `normSq_aliasUnit`,
`aliasWave`, `aliasWave_bitShift`, `normSq_aliasWave`, `aliasComb`, `aliasComb_bitShift`,
`sum_eps_normSq_aliasComb`, `sum_normSq_aliasComb`, `planeField`, `sum_normSq_planeField`,
`sum3_comm`, `dbl_shift`, `boxWalk_sum`, `boxWalk_plane_chainSum`, `val_dbl`, `chainPos_dbl`,
`chainPos_dbl_shift`, `planeEnd_c0`, `aliasSum`, `aliasEnd`, `sum_centredP_c0_alias`,
`neg_one_pow_even`, `aliasWave_dbl`, `aliasWave_dbl_shift`, `boxWalk_planeField`,
`boxRead_planeField`, `sum_normSq_boxRead_planeField`, `sum_normSq_centredP_c0_le`, `gradW`,
`planeField_shift`, `flatFeynmanForm_planeField`, `floor_centredP_c0`).
The instrument at zero amplitude reads the periodic box on plane waves. A vector `w` of the
fine instrument (a function of the direction, the site of the chain and the eight joined
triples) defines the plane field on the links of the periodic box of the side `4M`: on the
link of the direction `ν` at the site `z`, the sum over the eight triples of the plane wave
of the triple at `z` (antiperiodic over the side `2M` along the chain, the phases of the
triple along the other three directions) times the value of `w` at `ν`, the chain site of
`z` and the triple. The walks of the instrument at zero amplitude are the walks of the box
on plane fields, so with `P₀` the centred map of the instrument at zero amplitude

    centred reading of the box ( plane field of w ) (y, μ)
        =  plane wave at the doubled site of y  ·  ( P₀ w ) (μ, chain site of y),

and the forward difference of the plane field of `w` is the plane field of the covariant
forward difference of `w`. The eight plane waves of the joined triples are orthogonal on the
box: the eight shifts by one site in the three other directions keep the chain site and
multiply the wave of a triple by a sign, and the eight vectors of signs are orthogonal. So
the squared length of the plane field is `2 (4M)³` times that of `w`, and the squared length
of the reading is `2 (2M)³` times that of `P₀ w`. With the contraction and the floor of the
box, at every side `M ≥ 1`, both families and every triple,

    ‖P₀ w‖²  ≤  8 · (17/36) ‖w‖²,
    min(1, a, 6/37) ‖w‖²  ≤  Σ_α ‖∇_α w‖² + a ‖P₀ w‖²        (a ≥ 0).

The map normalised by `1/√8` has the square of its norm at most `17/36`.

**Proven** (`diffMat`, `diffMat_mulVec`, `chain_wave_step`, `diffSym`, `diffMat_mul_planeU`,
`eq_of_conj_eq`, `conj_diffMat`, `sum_star_diffSym`, `vecOp_c0_eq_sum`,
`reForm_conjTranspose_mul`, `reForm_vecOp_c0`, `sum_gradW_eq_reForm`, `floor_rungOp_centredP`).
The floor of the fluctuation operator of the centred rung. At zero amplitude the vector
operator of the instrument is the sum over the four directions of the squares of the
covariant forward differences,

    vector operator at zero amplitude  =  Σ_α D_α* D_α,

at every side at least three: the differences are diagonal on the plane waves of the chain,
which are an eigenbasis of the operator. With the floor above, the fluctuation operator of
the block step with the centred map, the direct sum of the vector operators of the eight
joined triples plus `a` times the square of the map, has at zero amplitude a form of real
part at least `min(1, a, 6/37)` times the squared length, at every side `M ≥ 2`, for both
families, both values of the switch of the spin terms and every triple.

**Proven** (`sandwich_sub_inv`, `stepDefect_eq`, `jn_topInv_succ_sub_le_growing`,
`tendsto_logDetJet2_top_growing`, `exists_weight_growing`,
`tendsto_logDetJet2_top_of_growing_bounds`).
The top of the tower under a growing bound of the defect. For a tower of block steps of
matrices of jets the one-step defect of the propagator at a level is `D = b⁻¹ + Q G'⁻¹ Qd − G⁻¹`,
with `G` the operator of the level, `G'` that of the level below, `Q` and `Qd` the map and
the map back. For invertible `G`, `G'` and every scalar `c`,

    Q G'⁻¹ Qd − G⁻¹  =  − G⁻¹ (1 − c Q Qd) − G⁻¹ (c Q G' − G Q) G'⁻¹ Qd :

the defect is the lack of normalisation of the pair of maps read through one propagator, and
the lack of intertwining of the two operators read between the two propagators. If the
weighted bound of the defect at the level `J` is at most `B g^J` and the product of the
weighted bounds of the two maps of every level is at most `r`, the increment of the
propagator at the top is at most `B (r g)^J`; for `r g < 1` the second-order coefficient in
the amplitude of the logarithm of the determinant of the operator at the top converges as
the bottom level is taken finer. The same holds from bounds order by order: the
zero-amplitude parts of the maps bounded by `ρ₁` and `ρ₂`, the higher orders of the maps
bounded, the three orders of the defect at most `β g^J`, and `ρ₁ ρ₂ g < 1`.

**Proven** (`map_c1_add`, `map_c2_add`, `map_c1_one`, `map_c2_one`, `map_c0_smul`,
`mul_mul_eq_zero_of_c0`, `freeProp`, `map_c0_freeProp`, `map_c1_freeProp`, `map_c2_freeProp`,
`map_c0_one_sub_freeProp_mul`, `map_c0_one_sub_mul_freeProp`, `map_c1_one_sub_freeProp_mul`,
`map_c2_one_sub_freeProp_mul`, `inv_eq_neumann_mul_freeProp`, `inv_eq_freeProp_mul_neumann`,
`map_c0_sandwich`, `jn_add_le`, `jn_assembly_le`, `stepDefect_eq_free`, `jn_neumann_le`,
`jn_stepDefect_le`, `tendsto_logDetJet2_top_of_free_bounds`).
The defect through the free propagators. A matrix of jets that vanishes at zero amplitude has
cube zero. So with `K` the inverse at zero amplitude of an operator `G` of jets, as a matrix
of constant jets,

    G⁻¹  =  (1 + S + S²) K          with  S  = 1 − K G,
    G⁻¹  =  K (1 + S' + S'²)        with  S' = 1 − G K,

and the orders of `1 − K G` are `0`, `−G₀⁻¹ G₁`, `−G₀⁻¹ G₂`. With `K` and `K'` for a level and
the level below, `S` for the level, `S'` for the level below and every jet `c`,

    D  =  b⁻¹ + (1 + S + S²) K (c Q Qd − 1)
             + (1 + S + S²) ( K (G Q − c Q G') K' ) (1 + S' + S'²) Qd,

an identity of matrices of jets: the two differences stand between the free propagators. At
zero amplitude `K (G Q − c Q G') K'` is `Q₀ G'₀⁻¹ − c₀ G₀⁻¹ Q₀`, the difference of the two
orders in which the map and a free propagator are applied. With weighted bounds `θ` of `S`,
`θ'` of `S'`, `α` of `K (c Q Qd − 1)`, `φ` of `K (G Q − c Q G') K'`, `q` of the map back,
`ι`, `ι'` of the two units and `β` of `b⁻¹`,

    weighted bound of D  ≤  β + (ι + θ + θ²) α + (ι + θ + θ²) φ (ι' + θ' + θ'²) q,

and the second-order coefficient at the top converges when `θ`, `θ'` and `q` are bounded in
the level, `α` and `φ` are at most a constant times `g^J`, `g ≥ 1` and `r g < 1`.

**Proven** (`energy`, `logDensity`, `density`, `cost`, `density_normalized`, `tilt_identity`,
`angular_log_mgf`, `mean_eq`, `angular_covariance`, `angular_compensation`,
`wilson_angular_mean`, `wilson_insertion`).
The angular compensation in the Wilson block. For a fine field `U` of SU(2), a sharpness `a`
and real numbers `q` on the coarse links, the stapled block kernel tilted by `t` times the
energy, the sum over the coarse links of `q` times the angular deficit of the link, is, up
to the factor `exp(cost t)`, the product of the link kernels at the sharpnesses `a − t q`,
whose Haar integral over the coarse fields is one; the cost is the sum over the links of
`peak(a r) − peak((a − t q) r)`, with `r` the modulus of the mean of the 192 paths of the
link. So the logarithm of the integral of the tilted kernel is the cost, the tilted mean of a
function is its integral against the product, and for a continuous function `F` of the
coarse field the derivative in `t` of its mean is its covariance with the energy. On one
coarse link `ℓ`, differentiating at zero,

    a · ∫ K_a(U, V) · ( angular deficit of ℓ at V(ℓ) ) dV  =  3/2 − residual(a r),

with `residual(t) = 3/2 − t (2 − 2 ρ(2t))` of the radial response, `ρ` the character ratio of
the normaliser. Under the Wilson measure of the fine field at the coupling `β`, on boxes of
even sides whose coarse sides are at least two, and for `a ≥ 2`,

    mean of | a · ∫ K_a(X, V) · ( angular deficit ) dV − (3/2 − 3/(16a)) |  ≤  2/a² + 9437184/β².

The derivative at zero of the integral of the tilted kernel against the Wilson weight of the
coarse field, the tilt on one link, is the covariance of that weight with the angular deficit
of the link under the kernel.

**Proven** (`map_c0_centred_variable_rung`, `centred_vector_step`, `floor_centred_variable_rung`).
The block step of the centred map with the variable sharpness. Let `B` be the vector
operators of the eight joined triples of the instrument on the side `2M`, `P` the centred
map, and `D` the sharpness matrix: the constant `a` times the diagonal matrix of the radius
jets of the 192 paths of the coarse links, whose value at zero amplitude is `a`, whose first
order is zero and whose second order on a coarse link is `−a/2` times the variance of the
first phase coefficients of its 192 paths. With `R` the direct sum of the `B` plus `P† D P`
and `S = D − D P R⁻¹ P† D`, at every side `M ≥ 2`, for `a > 0`, both families, both values of
the switch of the spin terms and every triple, `R` and `S` have forms of positive real part
at zero amplitude and the second-order coefficients of the logarithms of the determinants
satisfy

    Σ_k coefficient of B_k  =  coefficient of R + coefficient of S + correction,

the correction being half the sum over the coarse links of those variances: the coefficient
of `D` is counted once. At zero amplitude `R` is the fluctuation operator with the constant
sharpness `a`, and its form has real part at least `min(1, a, 6/37)` times the squared length.

**Proven** (`norm_entry_le_opNorm`, `opNorm_one_le`, `opNorm_le_of_sum_normSq_le`, `opLevelNorm`,
`opLevelNorm_apply`, `jn_opNorm_one_le`, `jn_opNorm_const_smul_one_le`,
`tendsto_logDetJet2_top_of_free_bounds_opNorm`, `opNorm_centredP_c0_le`,
`opNorm_normalised_centredP_mul_adjoint_le`).
The operator norm as the bound of the tower. The convergence at the top is stated for a
family of bounds of the matrices between the levels that is subadditive, submultiplicative
and at least the modulus of every entry at the top. The operator norm between the Euclidean
spaces of two levels is such a family: the modulus of an entry is at most the norm, the unit
matrix has the norm at most one, and a matrix that multiplies the squared length of every
vector by at most `C²` has the norm at most `C`. In it the weighted bound of the unit matrix
of jets is at most one and that of a constant jet times the unit is at most the modulus of
the constant, so the convergence at the top from the five bounds through the free
propagators holds with no bound of the units, the sharpnesses being at least a positive
number. For the centred map `P₀` of the instrument at zero amplitude, at every side `M ≥ 1`,
both families and every triple,

    ‖P₀‖  ≤  √(8 · 17/36),        ‖Q₀‖ · ‖Q₀*‖  ≤  17/36    for  Q₀ = P₀/√8.

**Proven** (`rungPartD_nonTree_haar_parity_twoLoop_cumulant`,
`rungPartD_zero_beta_and_abelian_beds`,
`rungPartD_caswellJones_51_div_121_unifies_S1_and_S6`). Combining all-orders Haar-Jacobian
determinant cancellation, two-vertex contact-plus-variance `log det` expansion, and
fluctuation-parity hyperbolic-cosine cumulant reduction establishes Rung Theorem Part (d): a
bound of the one-step effective action for positive Jacobian factors, a symmetric form with a
lower bound `c_lo > 0`, two symmetric perturbations of sizes `δ₁ + δ₂ ≤ c_lo/2` with a vanishing
first tadpole, and an odd and an even fluctuation term bounded by `1/3` and `1/4` on a symmetric
set on which the weights are integrable with a positive total. The combination also
verifies exact vanishing at `β = 0` and on commuting subalgebras, and
proves that the universal Caswell–Jones ratio `51/121` uniquely matches the dyadic increment
of the three-field step to the two-loop radial model on the log-growing moving subgrid octave
(converging to `0` under the cubic-logarithm weight at `51/121` and diverging for every other
ratio).

### 5.13 The curved-saddle block step, volume-free local polymer partition, covariant quarter-angle relaxation, and normalized Gaussian determinant

The matrix and single-step estimates above assemble into a complete seventeen-module curved
block-renormalisation architecture on faithful matrix carriers.

*(a) Curved BCH Schur saddle, doubled-cover deck cancellation, and truncated Gaussian determinant.*

**Proven** (`faithfulPlaq_bch_curv_bound`, `lieSchurSaddle_frobNorm_and_square_completion`,
`multiplicative_saddle_action_cubic_sandwich`, `faithful_multiscale_polymer_and_l1_flow_bound`,
`faithfulNonTreeSaddlePullback`, `sharp_doubled_cover_nonTreeHess_log_det_diff_le`,
`faithful_curved_saddle_integral_two_sided_sandwich`,
`deck_general_fiber_log_det_eq_and_combesThomas_le`,
`truncated_euclBall_gaussian_det_sandwich`,
`faithful_curved_saddle_closedForm_det_sandwich`,
`faithful_betaIndexed_gradedTower_unboundedCold`).
On every faithful carrier, basis-free Baker–Campbell–Hausdorff expansion completes the square
around `lieSchurSaddle` with an explicit cubic action sandwich; the exact non-tree Haar
pullback `faithfulNonTreeSaddlePullback` produces a two-sided saddle-integral sandwich; the
doubled-cover deck involution cancels bulk determinants with Combes–Thomas exponential error on
general backgrounds; and condition-free truncated-ball Gaussian determinant bounds evaluate the
closed-form saddle integral, feeding a `β_eff`-indexed first-crossing tower into the exit tube.

*(b) Symanzik `R − 8P` orthogonalisation, Banach polymer reblocking, and Gribov-free orbit
Laplacian.*

**Proven** (`curvOrthogQuad4D_eq_sum_grad_sq`, `dyadic_subdiv_plaq_marginal_eq_one`,
`dyadic_subdiv_grad_contraction_eq_quarter`, `polymerBanachNorm_reblock_le_half`,
`kp_lattice_reblock_step_unconditional`, `symanzikRect_and_patch_twoChannel_contraction`,
`faithful_twoLoopSchedule_formB_of_gradedBudgetExit`,
`iterated_fineCube_twoLoop_exit_from_bareWilson`,
`orbitCovLapQuad4D_nonneg_and_landau_neg_witness`,
`boxMomentumRenyi2Cube_cold_one_and_six_species`,
`faithful_banachPolymer_formB_and_momentumCold_weld`).
Orthogonalising the `1 × 2` rectangle curvature against eight times the plaquette curvature
gives exact dyadic scaling factors `1` (marginal plaquette) and `1/4` (irrelevant gradient
`R − 8P`). Reblocking finite-range polymer activities contracts unconditionally in the Banach
norm by `2 − √3 < 1/2` (and `16 (2 − √3)³ < 1/2` for long polymers). Where the new activities
obey a Kotecký–Preiss condition and a Peierls sum of at most `C_kp e^{−c_lf β}`, the reblocked
activities with the majorant of the new ones have a norm of at most half of the old norm plus
`C_kp e^{−c_lf β}`. The intrinsic covariant orbit Laplacian `D_U^* D_U`
is non-negative everywhere (separated from the negative-eigenvalue Landau-gauge witness
`−32 < 0`), and the full three-dimensional momentum-summed Rényi-2 box defect for six species
stands strictly below `1/80` once `M₀ m_gap ≥ 10`.

*(c) Three-zone cutoff, Symanzik rectangle domination, non-tree chart localization, and
volume-free local cell-by-cell polymer partition.*

**Proven** (`stapled_smallFieldDomain_l1_bootstrap`, `threeZone_stapled_l1_bootstrap`,
`symanzikRect_deficit_le_eight_wilsonDeficit`, `dressedExit_cutoffRemoval_to_generalRangeExit`,
`stepStapledWeight_eq_nonTreeChart_add_tail`, `coarseBlockBg_wilsonAction_eq`,
`coarseSmallFieldCutoff_eq_one_on_chartBall`,
`cellPolymerZoneWeight_partition_of_unity`,
`stepStapledWeight_eq_chart_add_exactNonChart_sum`,
`volumeFree_cellNonChart_threshold_and_measure_countkill`).
Every `1 × 2` rectangle deficit is at most `8` times the Wilson plaquette deficit; the
three-zone small-field cutoff removes the dressed cutoff cleanly back into the exit theory;
zero-Gribov local non-tree chart localization splits `stepStapledWeight` into
`stepStapledChartPart + stepStapledNonChartTail` with exact saturation
`coarseSmallFieldCutoff = 1` on the chart ball; and the exact `2^{#Site4D Nc}` local
cell-by-cell polymer partition of unity (`cellPolymerZoneWeight_partition_of_unity`) controls
multi-cell non-chart Peierls tails with **zero coarse-volume factor**.

*(d) Covariant quarter-angle nonlinear relaxation, discrete Yang–Mills EOM cancellation,
stapled-kernel normalisation, and normalized Gaussian determinant ratio.*

**Proven** (`nonAbelian_plaq2x2_quarterRoot_exact`,
`covSmoothQuarterConfig_coarse_gauge_covariant`,
`covSmoothQuarterNonTree_wilsonDeficit_relaxation_le`,
`covSmoothQuarterNonTree_symanzikRect_relaxation_and_chart_nesting`,
`wilsonDeficit_fluctuation_twoSided_expansion_noAbg`,
`wilsonCovTadpole_eq_sum_link_eom`,
`covSmoothQuarter_stapledBlockKer_cancel_eighth_le`,
`covSmoothQuarter_normalized_stapledSaddle_pullback`,
`curvedQuadHessMat_isSymm_and_quadForm_eq`,
`covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich`,
`posDef_logDet_oddTaylor_upper_bound`,
`posDef_linearTransport_half_thirdOrder_bound`,
`linearTransport_jensen_freeEnergy_upper_bound`).
Taking the coarse-gauge-covariant quarter-angle non-tree background `covSmoothQuarterNonTree`
achieves exact nonlinear saddle relaxation `4 S_W → 1 S_W` on plaquettes and
`16 S_W → 8 S_W` on Symanzik rectangles. Expanding the right-exponential fluctuation around
it cancels the linear tadpole identically by the discrete covariant Yang–Mills equation of
motion (`wilsonCovTadpole_eq_sum_link_eom`), while exact normalisation of the stapled link
kernel cancels the bare `+(a/8) S_W(V)` shift (`covSmoothQuarter_stapledBlockKer_cancel_eighth_le`).
Extracting the explicit coercive symmetric Hessian `curvedQuadHessMat` cancels all
normalisation and `(2π)^(N/2)` factors between `V` and `V₀ = 1` into a normalized
one-step determinant-ratio sandwich on constant-curvature coarse fields
(`covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich`), paired with the
all-cone odd-Taylor `log det` upper bound for two coercive symmetric matrices, the `O(Y⁴)`
half-step linear
transport estimate, and the all-`β` non-perturbative linear-transport Jensen free-energy
bound.

*(e) The coercivity of the block Hessian at the unit field, the tail of the truncated
Gaussian, and the Jacobian of a simple group.*

**Proven** (`curvedQuadHessMat_one_coercive`, `gaussTail_lt_one_iff`,
`coordinates_lt_of_gaussTail_lt_one`,
`covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_coercive`,
`haarExpJacobian_log_bound_of_simple`).
At the unit field the covariant curl of a plaquette and the mean over the 192 stapled paths
of a coarse link are the flat curl and the flat mean of the chart coordinates: the four
transports of a plaquette are the identity, and the ten signed steps of each stapled path
add to the flat sum along the path. The flat coercivity of the 49 non-tree links of every
cell (`nonTree_plaq_stapled_quadratic_coercive`) therefore carries to the Hessian of the
block integral: for `β > 0` and `a > 0`, on every torus with `Nf = 2 Nc` and for every
vector `x` of chart coordinates,

`(min (β / 46208) (a / 32) + c_R / 12) · Σ_k x_k² ≤ xᵀ H_1 x`,

with `H_1 = curvedQuadHessMat F hNf 1 β a`. The constant does not depend on the torus, and
it grows with the two couplings.

**Proven** (`coarseCurvVec_one`, `covSmoothQuarterConfig_one`, `intraBlockTreeGauge_one`,
`extendTreeOne_covSmoothQuarterNonTree_one`, `curvedQuadHessMat_reference_coercive`,
`hco_one_of_le`). The smooth background of the unit coarse field is the unit field: its
curvature vector is zero in every plane, its quarter-angle shift is zero, and its tree gauge
is one at every site. The reference matrix of the determinant-ratio sandwich is therefore the
matrix at the unit field, and the first coercivity hypothesis of the sandwich holds with
every constant `c ≤ min (β / 46208) (a / 32) + c_R / 12`, for all `β > 0` and `a > 0`, on
every torus.

The tail term `(1 − θ)^(−N/2) · exp(−(θ c / 2) r²)` of the
truncated Gaussian of a matrix with coercivity constant `c` is below one exactly when
`N · (−log (1 − θ)) < θ c r²`, where `N` is the number of coordinates and `r` the radius of
the ball, and in that case `N < c r²`. The determinant-ratio sandwich holds with any
coercivity constant `c > 0` of the two matrices `H_V` and `H_1` in the place of `c_R / 12`,
with the tail term at that `c`. For a compact connected simple Lie group with a faithful
carrier, the bound `|log J(X) + (c_R / 24) ‖X‖²| ≤ C_J ‖X‖⁴` of the Haar density `J` of the
exponential chart, which the sandwich takes, holds for `‖X‖ ≤ 1/10` with one constant `C_J`.

*(f) The coercivity of the block Hessian at a curved background, and the two coercivity
hypotheses of the sandwich.*

**Proven** (`covariant_nonTree_plaq_stapled_sum_le`,
`curvedQuadHessMat_coercive_of_intraBlock_near_one`). Let `U` be a background on the fine
torus with `‖ρ(U e) − 1‖ ≤ δ` on every link `e` inside a block, with `52 δ ≤ 1`; the links
that leave a block carry no condition, so the coarse field may be any field. For every
fluctuation field `Y` that vanishes on the tree links,

```
∑_e ‖Y e‖²  ≤  192 · ∑_ℓ ‖covStapledMeanCurl ℓ‖²  +  2691840 · ∑_p ‖covPlaqCurl p‖² ,
```

the two sums being the covariant mean over the 192 stapled paths of each coarse link and the
covariant curl of each fine plaquette at the background `U`. Hence for `β > 0` and `a > 0`

```
(min (β / 2691840) (a / 192) + c_R / 12) · ∑ x_k²  ≤  xᵀ H_U x        for every x ,
```

with `H_U = curvedQuadHessMat F hNf U β a`. This is the covariant form of the tree-gauge
coercivity of 5.13 (e). Its proof has three steps. Inside a block every link is at most three
plaquettes away from the tree, and the covariant curl of a plaquette is a sum of four
transported terms that have the norms of its four links, so every link inside a block is
bounded by three times the root `R_x` of the sum of the squared covariant curls of the
plaquettes of the block. The transported sum along a stapled path of the coarse link `(x, μ)`
is the transported fluctuation of the link that leaves the block at the offset of the path,
plus nine terms on links inside the blocks `x` and `x + μ`; and two links that leave the block
at offsets that differ in one bit are related by the plaquette between them. A transport along
links inside a block differs from the identity by at most twice its distance from one, and
this is the one place where the background enters: with `m` the largest of the eight links
that leave the block along `μ`, `m ≤ ‖mean‖ + 47 R_x + 36 R_{x+μ} + 26 δ m`, so
`m ≤ 2 ‖mean‖ + 94 R_x + 72 R_{x+μ}`.

**Proven** (`curvedQuadHessMat_smoothBackground_coercive`,
`curvedQuadHessMat_smoothBackground_coercive_of_wilsonDeficit`). On a link inside a block the
tree-fixed smooth background of a coarse field `V` is the exponential of its quarter-angle
shift, conjugated by the tree gauge, which is a product of at most four such exponentials at
each end; its distance from one is at most `27/2` times a bound `s` of the shifts. So for
`β > 0`, `a > 0` and `702 s ≤ 1` the lower bound above holds at the smooth background of `V`.
For `β > 0`, `a > 0` and a coarse field all of whose plaquettes have Wilson deficit at most
`δ_V`, with `2 √(2 δ_V)` inside the chart radius and `1053 √(2 δ_V) ≤ 1`,

```
(min (β / 2691840) (a / 192) + c_R / 12) · ∑ x_k²  ≤  xᵀ H_V x        for every x .
```

**Proven** (`covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_smallDeficit`).
Both coercivity hypotheses of the determinant-ratio sandwich hold with the constant
`c = min (β / 2691840) (a / 192) + c_R / 12`: the one at the reference matrix by (e), the one
at the matrix of `V` by the statement above. The sandwich therefore holds at that `c` from its
remaining hypotheses and `1053 √(2 δ_V) ≤ 1`, with no hypothesis on either matrix.

*(g) The stapled paths and the stapled-wire deficit under a bound of the covariant differences
of the coarse curvature.*

**Proven** (`covSmoothQuarter_stapledPath_reduction_of_gradBound`). Let `V` be a coarse field
whose covariant differences of the curvature are bounded, `‖covCurvGrad F V z α a b‖ ≤ η_g` at
every site, and whose quarter-angle shifts are at most `1/4`. For every coarse link `(x, μ)`,
every face offset `η` and every order `σ` of the transverse steps:

```
‖ρ(V(x, μ) · T_{x+μ} · V(x, μ)⁻¹) − ρ(T_x)‖  ≤  8 η_g ,

|χ(Γ⁻¹ · V(x, μ)) − χ(E · E′)|  ≤  8 η_g · ‖ρ(E · E′) − 1‖ + (8 η_g)² / 2 ,
```

where `T_x` is the forward transverse transport of the smooth quarter-angle field from the
corner of the block `x` to the offset `η`, `Γ` the stapled path of `(x, μ)` at `(η, σ)` in the
tree-fixed smooth background, `χ` the Wilson character, and `E`, `E′` the exponentials of the
two shifts along the coarse link at the offset `η`. At `η_g = 0` these are the two identities of
the constant case. The exponential of a shift at the next block, carried back by the coarse
link, is the exponential of the conjugated shift; the conjugated shift minus the shift at the
block is a combination of the covariant differences with coefficients of total size at most
one, and the exponential is Lipschitz with the constant `2` on the ball of radius `1/4`; four
factors give `8 η_g`. The stapled path times the inverse of the coarse link is the conjugate of
`E · E′` by `T_x`, times the defect of the two forward transports, and the Wilson character at
`n · Δ` differs from the one at `n` by at most `‖ρ(n) − 1‖ ‖ρ(Δ) − 1‖ + ‖ρ(Δ) − 1‖² / 2`.

**Proven** (`covSmoothQuarter_stapledWireDeficit_eighth_le_of_gradBound`). For a coarse field
`V` all of whose plaquettes have Wilson deficit at most `δ_V`, with `2 √(2 δ_V)` inside the
chart radius, `12 √(2 δ_V) ≤ 1/10`, and `‖covCurvGrad‖ ≤ η_g`, the sum over the coarse links of
the deficits of the stapled action at the tree-fixed smooth background satisfies

```
| ∑_ℓ (a d − stapledLinkAct ℓ)  −  (a / 8) · S_W(V) |
      ≤  400 a |P_c| δ_V^{3/2}  +  a |L_c| (64 η_g √(2 δ_V) + 32 η_g²) ,
```

with `S_W(V)` the sum of the Wilson deficits of the coarse plaquettes, `|P_c|` their number and
`|L_c|` the number of coarse links. The constancy of the coarse curvature is not a hypothesis
of either statement.

*(h) The rigidity of the tree gauge, and the integrand of the block integral outside the chart
set.*

**Proven** (`nonTree_sub_smoothBackground_le_of_plaq_and_stapled`,
`mem_chartSet_of_plaq_and_stapled`). Let `V` be a coarse field whose quarter-angle shifts are
at most `s ≤ 1/10`, let `a > 0`, and let `W` be a field on the non-tree links of the fine torus,
extended by one on the tree links to the field `U`. Suppose every fine plaquette holonomy of `U`
is within `ε` of one, `‖ρ(U_p) − 1‖ ≤ ε`, and every coarse link `ℓ` has stapled deficit at most
`a τ²`, `a d − stapledLinkAct ℓ (V ℓ) ≤ a τ²`. Then on every non-tree link `w`

```
‖ρ(W(w)) − ρ(U_V(w))‖  ≤  20 τ + 3 ε + (27 / 2) s ,
```

with `U_V` the tree-fixed smooth background of `V`. If in addition `0 < r_f` is at most the
chart radius and `20 τ + 3 ε + (27 / 2) s < r_f / 2`, then `U_V(w)⁻¹ · W(w)` lies in the
exponential ball of radius `r_f` at every non-tree link: `W` belongs to the chart set over which
the block integral of the sandwich is taken. A field that is one on the tree links and has
plaquette holonomies within `ε` of one is within `3 ε` of one on every link inside a block,
since such a link is at most three plaquettes away from the tree. Its stapled path of the tree
order at an offset is the product of the two links along the coarse link at that offset,
because the forward transports of the tree order are one. The deficit of the stapled action of
a coarse link is `a / 192` times the sum, over its `192` stapled paths, of half the squared
distance of the path from the coarse link variable, so each path is within `√384 τ ≤ 20 τ` of
it. The tree-fixed smooth background is within `(27 / 2) s` of one on the links inside a block
and of the coarse link variable on the links that leave a block.

**Proven** (`blockIntegrand_le_of_not_mem_chartSet`). Under the same conditions on `V`, `s`,
`τ`, `ε` and `r_f`, for `β ≥ 0` and every field `W` on the non-tree links that is outside that
chart set,

```
K_a(U, V) · exp(−β ∑_p (d − χ(U_p)))  ≤  exp(2 a d |L_c|) · exp(−min(β ε² / 2, a τ²)) ,
```

with `K_a(U, V)` the stapled block kernel, `χ` the Wilson character and `|L_c|` the number of
coarse links. The left side is the integrand of the block integral. Outside the chart set a
fine plaquette is farther than `ε` from one, and its Wilson deficit, which is half its squared
distance from one, exceeds `ε² / 2`; or a coarse link has stapled deficit above `a τ²`. The
Wilson character lies between `−d` and `d`, so the stapled action of a coarse link lies between
`−a d` and `a d`, the normalizing integral of its kernel is at least `exp(−a d)`, and its
kernel is at most `exp(2 a d)` times the exponential of minus its deficit. In (l) the
normalizing integral is bounded below by the Haar mass of a small ball at every fine field,
and the same integrand is bounded with `linkKerCap(a, r)`, a constant of the carrier times a
power of `a`, in the place of `exp(2 a d)` for each coarse link
(`blockIntegrand_le_chartComplementCap_of_not_mem_chartSet`).

*(i) The chart set of the smooth background between two chart sets of the block background,
and the complement of the chart set under the Peierls bound.*

**Proven** (`frobNorm_smoothBackground_sub_coarseBlockBg_le`,
`mem_nonTreeChartRegion_of_mem_chartSet`, `mem_chartSet_of_mem_nonTreeChartRegion`). The block
background `B_V` of a coarse field `V` is the field on the non-tree links that is one on the
links inside a block and the coarse link variable on the links that leave a block. The chart
part and the tail of (c) are the integrals of the block integrand over the chart set
`R_V(r) = nonTreeChartRegion F hNf r V` of radius `r` around `B_V` and over its complement. Let
`S_V(r)` be the chart set of radius `r` around the tree-fixed smooth background `U_V`, the set
over which the block integral of the sandwich is taken. For a coarse field `V` whose
quarter-angle shifts are at most `s ≤ 1/10`, on every non-tree link `w`

```
‖ρ(U_V(w)) − ρ(B_V(w))‖  ≤  (27 / 2) s ,
```

and, with `r_ext` the chart radius,

```
S_V(r₁) ⊆ R_V(r_w)    when  3 r₁ + 27 s < r_w ≤ r_ext ,
R_V(r_w) ⊆ S_V(r₂)    when  3 r_w + 27 s < r₂ ≤ r_ext .
```

An element of the exponential ball of radius `r ≤ 1/10` is within `(3 / 2) r` of one, because
the exponential chart is Lipschitz with the constant `3/2` there; an element within `r / 2` of
one lies in the exponential ball of radius `r`, because outside that ball the Wilson deficit is
at least `r² / 8`. The two backgrounds are compared link by link: inside a block the block
background is one and the smooth background is within `(27 / 2) s` of one; on a link that
leaves a block the block background is the coarse link variable and the smooth background is
within `(27 / 2) s` of it.

**Proven** (`setIntegral_compl_chartSet_le_stepStapledNonChartTail`,
`stepStapledChartPart_between_chartSet_integrals`). Let `W_f ≥ 0` be a continuous fine weight,
`Φ_V(W) = K_a(U, V) · W_f(U)` the block integrand at the field `U` that extends `W` by one on
the tree links, and `I_V(r)` the integral of `Φ_V` over `S_V(r)` against the Haar measure of
the non-tree links. For a coarse field `V` with shifts at most `s ≤ 1/10` and radii as above,

```
∫ over the complement of S_V(r₂) of Φ_V   ≤   T_V(r_w) ,

I_V(r₁)  ≤  C_V(r_w)  ≤  I_V(r₂) ,

I_V(r₁)  ≤  W_V  ≤  I_V(r₂) + T_V(r_w) ,
```

with `C_V(r_w)` the chart part `stepStapledChartPart`, `T_V(r_w)` the tail
`stepStapledNonChartTail` and `W_V` the weight `stepStapledWeight` of the step; the second and
the third line take `W_f` gauge invariant. The chart part of the step is the integral of the
block integrand over `R_V(r_w)`: the weight of the step is the integral over all fields on the
non-tree links, it is the chart part plus the tail, the tail is the integral over the
complement, and `R_V(r_w)` is open. The three lines are then the two inclusions.

**Proven** (`stepStapledNonChartTail_l1_le`,
`peierls_plaqAnimal_and_summedCluster_exp_le_evenBox`). For `a ≥ 0`, `0 < δ_f`,
`144 √δ_f ≤ r_w ≤ r_ext` and a continuous gauge-invariant fine weight `W_f ≥ 0`, with `χ_{δ_f}`
the small-field cutoff of the fine plaquettes,

```
∫ T_V(r_w) dV   ≤   4 |Λ_c| · m(r_w / 12)⁻¹ · exp(−a r_w² / 40) · ∫ χ_{δ_f} W_f dU ,
```

where `T_V` is the tail of the weight `χ_{δ_f} W_f`, the integrals are against the Haar
measures of the coarse and of the fine links, `|Λ_c|` is the number of coarse sites and `m(r)`
is the Haar mass of the bump of radius `r` around one (`haarBumpMass`). No condition is placed
on `V`. With the first line of the display above, the integral of the block integrand over the
complement of the chart set of the sandwich lies, at every coarse field with shifts at most
`s`, under a tail whose mean over the coarse fields carries the factor `exp(−a r_w² / 40)`. The
fine fields that the cutoff removes are those with a plaquette of Wilson deficit above `δ_f`:
on every torus with even sides, for every faithful carrier, `ε₀ > 0`, `K ≥ 1`, every coupling
`β` at or above the threshold `slrpPeierlsBetaMin d ε₀ K`, and every set `S` of plaquettes with
`k ≤ |S|`, the Wilson expectation of the event that every plaquette of `S` has deficit at least
`ε₀` satisfies

```
K^k · ⟨ 1[ every plaquette of S has deficit ≥ ε₀ ] ⟩_β   ≤   exp(−(ε₀ / 48) β k) .
```

The fine tori of the block step have even sides. Section 6.2 sums this estimate over all
sets of a fixed size in all balls of a growing radius on the two tori of the comparison.

*(j) The tail of the Gaussian outside a product of balls, the sandwich with that tail, and the
block Hessian at a background with every link near one.*

**Proven** (`det_sub_rankM_proj_ge`, `spd_gaussian_product_ball_tail_bound`). Let `H` be a real
symmetric matrix with `c ∑ x_k² ≤ xᵀ H x` for a constant `c > 0`, and `0 < θ < 1`. For every
symmetric diagonal matrix `P` with `0 ≤ xᵀ P x ≤ ∑ x_k²` and trace at most `m`,

```
(1 − θ)^m · det H   ≤   det (H − θ c P) .
```

Let the coordinates be indexed by `I × {1, …, m}`, `n = |I| m`, and let `B` be the product of
`|I|` balls of radius `r_f ≥ 0`, the set of `x` with `∑_j x_{(i,j)}² < r_f²` for every `i`. Then

```
∫ exp(−xᵀ H x / 2) dx   =   (2π)^{n/2} (det H)^{−1/2} ,

( 1 − |I| (1 − θ)^{−m/2} exp(−(θ c / 2) r_f²) ) · (2π)^{n/2} (det H)^{−1/2}
        ≤   ∫ over B of exp(−xᵀ H x / 2) dx   ≤   (2π)^{n/2} (det H)^{−1/2} .
```

The factor in front of the exponential is the number of balls times `(1 − θ)^{−m/2}`, where the
tail of (e) for one ball in all `n` coordinates has `(1 − θ)^{−n/2}`.

**Proven** (`covSmoothQuarter_normalized_effectiveAction_detRatio_rankMTail_sandwich`,
`covSmoothQuarter_rankMTail_sandwich_of_simple`). The sandwich of (f), with both coercivity
hypotheses proved, holds with the tail term

```
δ_tail  =  |I| · (1 − θ)^{−m/2} · exp(−(θ c / 2) r_f²) ,      c = min(β / 2691840, a / 192) + c_R / 12 ,
```

`I` the set of the non-tree links of the cells and `m` the dimension of the Lie algebra, from
the remaining hypotheses of (f) and `δ_tail < 1`. For a compact connected simple Lie group with
a faithful carrier there is a constant `C_J > 0` such that this sandwich holds on every torus
with `N_f = 2 N_c`, at that `C_J`, with no hypothesis on the Jacobian of the exponential chart.

**Proven** (`curvedQuadHessMat_smallLink_spectral_sandwich`,
`curvedQuadHessMat_smallLink_linearTransport_detRatio`). Let `β > 0`, `a > 0`, and let `U` be a
background on the fine torus with `‖ρ(U e) − 1‖ ≤ ε` on every link. Let `H_U` and `H_1` be the
block Hessians at `U` and at the unit field, `c₁ = min(β / 46208, a / 32) + c_R / 12` and
`η₀ = √((384 β + 320000 a) ε² / c₁)`. For every `x`,

```
| √(xᵀ H_U x) − √(xᵀ H_1 x) |  ≤  η₀ √(xᵀ H_1 x) ,

xᵀ H_U x  ≤  (1 + η₀)² xᵀ H_1 x ,          (1 − η₀)² xᵀ H_1 x  ≤  xᵀ H_U x    (η₀ ≤ 1) .
```

If `(384 β + 320000 a) ε² ≤ c₁ / 16`, then with `Y = H_1⁻¹ (H_U − H_1)` and `M = 1 − Y / 2` the
determinant of `M` is positive,

```
(1 / 2) (log det H_U − log det H_1)   ≤   −log det M + (1 / 2) tr( H_1⁻¹ (Mᵀ H_U M − H_1) ) ,
```

and the right side exceeds the left by at most `(3 / 4) tr(Y⁴)`. This is the trace bound of the
linear transport of (d) at the block Hessian.

**Proven** (`fullBlockIntegral_log_ratio_of_smallChart_and_complement`,
`fullBlockIntegral_complement_ratio_of_action_gap`). Let `I_s > 0` and `I_c ≥ 0` be the
integrals of a nonnegative integrand over a set and over its complement, at a coarse field `V`
and at the unit field. Then

```
0  ≤  log((I_s + I_c) / I_s)  ≤  I_c / I_s ,

| log( (I_s + I_c)(V) / (I_s + I_c)(1) ) − log( I_s(V) / I_s(1) ) |   ≤   max( I_c(V) / I_s(V), I_c(1) / I_s(1) ) .
```

For a probability measure `μ`, a measurable set `S`, an integrable `f ≥ 0` with integral at
least `m_in > 0` over `S` and `f ≤ M_out` on the complement of `S`, the integral of `f` is the
sum of the integrals over `S` and over its complement, and the ratio of the second to the first
is at most `M_out · μ(Sᶜ) / m_in`.

*(k) The determinant ratio and the trace terms at the block Hessian.*

**Proven** (`posDef_logDet_and_trace_bounds_of_form_sandwich`). Let `H₀` and `H` be real
symmetric matrices of size `n`, each bounded below by a positive multiple of `∑ x_k²`, with

```
lo · xᵀ H₀ x   ≤   xᵀ H x   ≤   hi · xᵀ H₀ x        for every x,        0 < lo ,
```

and `Y = H₀⁻¹ (H − H₀)`. Then

```
n · log lo   ≤   log det H − log det H₀   ≤   n · log hi ,

| tr(Y^(j+1)) |   ≤   n · max(1 − lo, hi − 1)^(j+1)        for every j ≥ 0 .
```

The symmetric inverse square root `S` of `H₀` and an orthogonal matrix carry `S H S` to a
diagonal matrix with positive entries `λ_i`. Each `λ_i` is the value of the form of `H` at a
vector at which the form of `H₀` is one, so `lo ≤ λ_i ≤ hi`; the difference of the logarithms
of the determinants is `∑ log λ_i`, and the trace of `Y^(j+1)` is `∑ (λ_i − 1)^(j+1)`.

**Proven** (`curvedQuadHessMat_smallLink_logDet_and_trace_bounds`,
`frobNorm_smoothBackground_sub_one_le_of_links_near_one`,
`curvedQuadHessMat_smoothBackground_logDet_and_trace_bounds`). Let `β > 0`, `a > 0`, and let `U`
be a background on the fine torus with `‖ρ(U e) − 1‖ ≤ ε` on every link, with
`(384 β + 320000 a) ε² < c₁`, `c₁ = min(β / 46208, a / 32) + c_R / 12`. Let
`η₀ = √((384 β + 320000 a) ε² / c₁)`, `H_1` and `H_U` the block Hessians at the unit field and
at `U`, `n` their size, and `Y = H_1⁻¹ (H_U − H_1)`. Then `η₀ < 1`,

```
2 n · log(1 − η₀)   ≤   log det H_U − log det H_1   ≤   2 n · log(1 + η₀) ,

| tr(Y^(j+1)) |   ≤   n · (3 η₀)^(j+1)        for every j ≥ 0 .
```

These are the sizes of the trace terms of the odd-Taylor bound and of the linear-transport
bound of (d) at the block Hessian: the two-sided bound of the forms of (j) holds with
`lo = (1 − η₀)²` and `hi = (1 + η₀)²`, and `1 − lo` and `hi − 1` are at most `3 η₀`. For a coarse
field `V` whose quarter-angle shifts are at most `s ≤ 1/10` and whose links are within `ε_V` of
one, every link of the tree-fixed smooth background of `V`, extended by one on the tree links,
is within `(27 / 2) s + ε_V` of one, and the two displays hold at that background with
`ε = (27 / 2) s + ε_V`. The statements of this paragraph take a bound of the distance from one
of every link of the background.

*(l) General curved-gradient pullback, large-gauge spectral transport, exact gauge invariance
of the block Hessian determinant, and the full Peierls-complement block-step log-ratio sandwich.*

**Proven** (`covSmoothQuarter_normalized_stapledSaddle_pullback_of_gradBound`,
`covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound`). The normalized
stapled-kernel saddle pullback of (d) and its exponential-volume rank-`m` product-ball
determinant-ratio sandwich of (j) hold without the covariantly-constant curvature hypothesis
`covCurvGrad = 0`. For a faithful carrier of a compact connected simple Lie group `G`, any
torus with `N_f = 2 N_c`, `β > 0`, `a ≥ 1`, and any smooth curved coarse background `V` whose
plaquette deficits are at most `δ_V` and whose covariant curvature gradient satisfies
`‖covCurvGrad F V z α p q‖_F ≤ η_g` (with `2 √(2 δ_V) < faithfulChartExtRadius F`,
`12 √(2 δ_V) + 8 η_g ≤ 1/10`, `1053 √(2 δ_V) ≤ 1`, `32 r_f ≤ 1`, `r_f ≤ haarChartRadius`,
small-field remainder sum `≤ 1/2`, and `δ_tail < 1` at `c = min(β / 2691840, a / 192) + c_R / 12`),
both coercivity hypotheses `hco_V` and `hco_1` and the exponential-chart Jacobian bound `hlog_J`
at a group-dependent constant `C_J > 0` are discharged simultaneously, giving `det H_V > 0`,
`det H_1 > 0`, `I_block(V) > 0`, `I_block(1) > 0`, and

```
(1 − δ_tail) · exp(−β S_W(V) − (E_tot_g + E_tot_1)) · (det H_1 / det H_V)^{1/2}
    ≤  I_block(V) / I_block(1)
    ≤  (1 − δ_tail)⁻¹ · exp(−β S_W(V) + (E_tot_g + E_tot_1)) · (det H_1 / det H_V)^{1/2} ,
```

where `E_tot_g` carries the explicit `η_g`-dependent stapled-kernel, Wilson-relaxation, and
linear-tadpole remainders in place of `covCurvGrad = 0`.

**Proven** (`curvedQuadHessMat_twoBg_spectral_sandwich`,
`curvedQuadHessMat_smoothBg_vs_coarseBlockBg_linearTransport_detRatio`,
`curvedQuadHessMat_smoothBg_vs_coarseBlockBg_logDet_and_trace_bounds`,
`curvedQuadHessMat_gaugeTransform_det_eq`). In this statement `β > 0` and `a > 0`, except in
its last sentence. The spectral comparison of (j) and trace bounds of (k) lift from `U₀ = 1` to
arbitrary pairs of fine backgrounds `(U, U₀)` with `‖ρ(U e) − ρ(U₀ e)‖_F ≤ ε` on every link,
`ε ≥ 0`, and coercivity `c₀ ∑ x_k² ≤ xᵀ H_{U₀} x`, `c₀ > 0`: setting
`η₀ = √((384 β + 320000 a) ε² / c₀)`, every vector `x` satisfies
`|√(xᵀ H_U x) − √(xᵀ H_{U₀} x)| ≤ η₀ √(xᵀ H_{U₀} x)`. For any coarse field `V` whose
quarter-angle shifts satisfy `s ≤ 1/10`, with **no** hypothesis that the links `V ℓ` lie near
`1`, comparing `H_V` at `extendTreeOne (covSmoothQuarterNonTree F hNf V)` against `H_B` at
`extendTreeOne (coarseBlockBg hNf V)` uses `ε = (27/2) s` and `c_V = min(β/2691840, a/192) + c_R/12`:
with `η_B = √((384 β + 320000 a) ((27/2) s)² / c_V)`, whenever `(384 β + 320000 a) ((27/2) s)² < c_V`
we have `η_B < 1`,

```
2 n · log(1 − η_B)   ≤   log det H_V − log det H_B   ≤   2 n · log(1 + η_B) ,

| tr((H_B⁻¹ (H_V − H_B))^{j+1}) |   ≤   n · (3 η_B)^{j+1}        for every j ≥ 0 ,
```

and under `≤ c_V / 16` the linear-transport bound of (d) holds between `H_V` and `H_B` with
`M_half = 1 − (1/2) H_B⁻¹ (H_V − H_B)` and remainder `(3/4) tr((H_B⁻¹ (H_V − H_B))⁴)`.
Independently, for `β ≥ 0`, `a ≥ 0`, every fine gauge transformation `g : Site4D N_f → G` and
every fine background `U`, there is an orthogonal matrix `Q` (`Qᵀ Q = 1`) with
`Qᵀ H_{g·U} Q = H_U`, so `det H_{g·U} = det H_U` exactly.

**Proven** (`stepStapledWeight_wilson_eq_chartSet_add_compl`,
`stepStapledWeight_wilson_log_ratio_le_max_compl_ratio`,
`stepStapledWeight_wilson_log_ratio_sandwich_relative`). Write
`W_full(V) = stepStapledWeight G wilsonPlaq a (exp(−β S_W)) V` for the genuine block weight of
the step, `I_block(V)` for the integral of the block integrand
`stapledBlockKer_a(extendTreeOne W, V) · exp(−β S_W(extendTreeOne W))` over the chart set
`S_cov(r_f, V)` against the probability measure `nonTreeHaar4D G N_c N_f`, and `I_comp(V)` for
its integral over the complement of the chart set. For every faithful carrier, every `a`,
every `β`, every coarse field `V` and every `r_f ≤ haarChartRadius`, tree-gauge Fubini gives

```
W_full(V)   =   I_block(V) + I_comp(V) ,          I_comp(V)  ≥  0 ,
```

and for every pair of coarse fields `V₁`, `V₂` with `I_block(V₁) > 0` and `I_block(V₂) > 0`,
both weights are strictly positive and

```
| log(W_full(V₁) / W_full(V₂)) − log(I_block(V₁) / I_block(V₂)) |
    ≤   max( I_comp(V₁) / I_block(V₁) ,  I_comp(V₂) / I_block(V₂) ) .
```

For a compact connected simple Lie group with a faithful carrier, at the constant `C_J` and
under the conditions of the chart-restricted sandwich above with
`r_f ≤ faithfulChartExtRadius F`, `W_full(V)` and `W_full(1)` are strictly positive and

```
| log(W_full(V) / W_full(1)) − (−β S_W(V) − (1/2) (log det H_V − log det H_1)) |
    ≤   (E_tot_g + E_tot_1) + (−log(1 − δ_tail))
        + max( I_comp(V) / I_block(V) ,  I_comp(1) / I_block(1) ) .
```

The complement of the chart set enters the sandwich through the two ratios of the integral
over the complement to the integral over the chart set, at `V` and at the unit field. The
display takes no `ε`, no `τ` and no bound of the shifts among its conditions.

**Proven** (`stapledLinkNorm_ge_haarBumpMass_mul_exp_stapledLinkAct`,
`stapledLinkKer_le_linkKerCap`, `stapledBlockKer_le_pow_linkKerCap`,
`haarBumpMass_ge_half_inv_pow`, `linkKerCap_le_two_mul_pow_mul_exp`,
`linkKerCap_at_inverse_scale_le`). The normalizer of a link kernel is bounded below by the
Haar mass of a small ball at every fine field. For every faithful carrier, every fine field
`U`, every coarse link `ℓ`, every `v₀` in the group, `a ≥ 0` and `r > 0`,

```
stapledLinkNorm_a(U, ℓ)   ≥   haarBumpMass(r) · exp( stapledLinkAct_a(U, ℓ, v₀) − a (√(4 d) r + r² / 2) ) ,
```

because on the ball of radius `r` around `v₀` each of the 192 terms of the stapled action
falls by at most `√(4 d) r + r² / 2`. With
`linkKerCap(a, r) = haarBumpMass(r)⁻¹ · exp(a (√(4 d) r + r² / 2))`,

```
stapledLinkKer_a(U, ℓ, v)  ≤  linkKerCap(a, r) ,          stapledBlockKer_a(U, V)  ≤  linkKerCap(a, r)^{|L_c|}
```

for every fine field `U`, every `v` and every coarse field `V`, with no condition on `U`; here
`|L_c|` is the number of coarse links. For a natural `M ≥ 1` with `32 d² < r² M²` the counting
bound of the small ball gives `haarBumpMass(r) ≥ (1/2) M^{−2 d²}`, so
`linkKerCap(a, r) ≤ 2 M^{2 d²} exp(a (√(4 d) r + r² / 2))`. At the radius
`r = 1 / (a (√(4 d) + 1))`, for `a ≥ 1` and `32 d² (a (√(4 d) + 1))² < M²`, the exponent is at
most one and

```
linkKerCap(a, 1 / (a (√(4 d) + 1)))   ≤   2 e · M^{2 d²} .
```

The cap of one link kernel is a constant of the carrier times a power of `a` with exponent
`2 d²`; it holds no factor exponential in `a`.

**Proven** (`blockIntegrand_le_chartComplementCap_of_not_mem_chartSet`,
`setIntegral_compl_chartSet_wilson_le_chartComplementCap`,
`setIntegral_compl_chartSet_wilson_le_peierls`,
`stepStapledWeight_wilson_log_ratio_sandwich_of_gradBound`). For `a > 0`, `β ≥ 0`, `ε ≥ 0`,
`τ > 0` with `12 ε ≤ τ`, every `r > 0`, a coarse field `V` whose quarter-angle shifts are at
most `s ≤ 1/10`, and `0 < r_f ≤ faithfulChartExtRadius F` with
`20 τ + 3 ε + (27/2) s < r_f / 2`, the block integrand at every field outside the chart set,
and so its integral over the complement, obey

```
I_comp(V)   ≤   linkKerCap(a, r)^{|L_c|} · exp(−β ε² / 2)
              + linkKerCap(a, r)^{|L_c| − 1} · haarBumpMass(τ / 2)⁻¹ · exp(−a τ² / 2)
            =:  chartComplementCap(a, β, ε, τ, r) .
```

The first term is the case of a fine plaquette farther than `ε` from one: there the Wilson
weight is at most `exp(−β ε² / 2)` and the block kernel is at most `linkKerCap^{|L_c|}`. The
second is the other case of the dichotomy of (h), every fine plaquette within `ε` of one and a
coarse link with stapled deficit above `a τ²`: there the normalizer of that link is at least
`haarBumpMass(τ / 2) · exp(a (d − 36 ε² − τ² / 4))`, its kernel is at most
`haarBumpMass(τ / 2)⁻¹ · exp(−a τ² / 2)`, and each of the other `|L_c| − 1` kernels is at most
`linkKerCap(a, r)`. The same integral is at most
`exp(2 a d |L_c|) · exp(−min(β ε² / 2, a τ²))` for `ε ≥ 0`, `τ ≥ 0` under the same condition
on `r_f` (`setIntegral_compl_chartSet_wilson_le_peierls`), and
`stepStapledWeight_wilson_log_ratio_sandwich_of_gradBound` is the sandwich above with that
constant divided by `I_block(V)` and by `I_block(1)` in the place of the two ratios, under
`20 τ + 3 ε + (81/4) √(2 δ_V) < r_f / 2`. In `chartComplementCap` the factor of a coarse link
is `linkKerCap(a, r)` in the place of `exp(2 a d)`.

**Proven** (`stepStapledNonChartTail_eq_sum_exactNonChartSector`,
`setIntegral_compl_chartSet_wilson_le_sum_exactNonChartSector_add_roughCap`). The complement is
split cell by cell. For a fine weight `W_cut` that is continuous, nonnegative, gauge invariant
and supported on fields with every plaquette deficit at most `2 δ_f`, with `a ≥ 0`, `δ_f > 0`
and `144 √δ_f ≤ r_w ≤ faithfulChartExtRadius F`, the tail of (i) is the sum of the exact sectors
of (c),

```
stepStapledNonChartTail[W_cut](r_w, V)   =   Σ over nonempty Ω ⊆ Site4D N_c of  stepStapledExactNonChartSector[W_cut](Ω, V) ,
```

the sector of `Ω` being the integral over the fields in which the cells of `Ω` are out of their
charts and every other cell is in its chart. For the Wilson weight itself at `β ≥ 0`, the same
`a`, `δ_f` and `r_w`, a coarse field `V` whose quarter-angle shifts are at most `s ≤ 1/10`,
`0 < r_f ≤ faithfulChartExtRadius F` with `3 r_w + 27 s < r_f`, every `r > 0`, and the cut
weight `W_cut = coarseSmallFieldCutoff(δ_f) · exp(−β S_W)`,

```
I_comp(V)   ≤   Σ over nonempty Ω of  stepStapledExactNonChartSector[W_cut](Ω, V)
              + linkKerCap(a, r)^{|L_c|} · exp(−β δ_f) ,

∫ over V of  stepStapledExactNonChartSector[W_cut](Ω, V)
    ≤   ( 4 · haarBumpMass(r_w / 12)⁻¹ · exp(−a r_w² / 40) )^{|Ω|} · ∫ W_cut ,
```

the second for every set `Ω` of coarse cells. Each cell out of its chart costs one factor
`4 · haarBumpMass(r_w / 12)⁻¹ · exp(−a r_w² / 40)`, with no factor of the coarse volume, and
the part of the Wilson weight that the cutoff removes is at most `exp(−β δ_f)` at every fine
field.

**Proven** (`covSmoothQuarter_chartIntegral_absolute_bounds_of_gradBound`,
`stepStapledWeight_wilson_log_ratio_sandwich_closedForm`). The chart integrals lie between
closed expressions, and with them the two ratios of the sandwich are closed expressions. Write
`Z_pref = freeLinkPartition(a)^{−|L_c|} · haarChartConst^{|NonTree|}`, `n = |I| · m` for the
number of fluctuation coordinates, and `G_V = (2π)^{n/2} · (det H_V)^{−1/2}`,
`G_1 = (2π)^{n/2} · (det H_1)^{−1/2}`. For a compact connected simple Lie group with a faithful
carrier, at a group-dependent constant `C_J > 0` and under the conditions of the chart-restricted
sandwich above,
`Z_pref > 0` and

```
Z_pref · exp(−β S_W(V) − E_tot_g) · (1 − δ_tail) · G_V   ≤   I_block(V)   ≤   Z_pref · exp(−β S_W(V) + E_tot_g) · G_V ,

Z_pref · exp(−E_tot_1) · (1 − δ_tail) · G_1              ≤   I_block(1)   ≤   Z_pref · exp(E_tot_1) · G_1 .
```

Write `L_V` and `L_1` for the two left sides; both are strictly positive. With
`r_f ≤ faithfulChartExtRadius F`, `ε ≥ 0`, `τ > 0`, `12 ε ≤ τ`, `r > 0`, a bound `s ≤ 1/10` of
the quarter-angle shifts of `V`, and `20 τ + 3 ε + (27/2) s < r_f / 2`,

```
| log(W_full(V) / W_full(1)) − (−β S_W(V) − (1/2) (log det H_V − log det H_1)) |
    ≤   (E_tot_g + E_tot_1) + (−log(1 − δ_tail))
        + max( chartComplementCap(a, β, ε, τ, r) / L_V ,  chartComplementCap(a, β, ε, τ, r) / L_1 ) .
```

Every term on the right is a closed expression of `a`, `β`, the radii, the Haar masses of the
two small balls, the free link partition, the chart constant and the two determinants.

**Proven** (`coarseBoltzmann4D_stapled_eq_exp_mul_stepStapledWeight_and_polymerRem`). For every
faithful carrier `F` of dimension `d`, every sharpness `a`, every fine and coarse setting `β, b`,
and every coarse configuration `V`, the stapled coarse Boltzmann weight `coarseBoltzmann4D` equals
`exp(β d |Plaquette4D N_f|) · W_full(V)`. Consequently, wherever `W_full(V) > 0` and
`W_full(1) > 0`, their log-ratios coincide identically and the shifted tilt remainder satisfies

    polymerRem(V) − polymerRem(1)  =  log(W_full(V) / W_full(1)) + b · S_W(V) ,

joining the closed-form step-weight sandwich above directly to the tilt remainder `polymerRem`.

*(m) The intra-block fibre chain, exact Schur Gaussian pushforward, Möbius cluster activities,
sharp Combes–Thomas decay, and cell-wise volume-free non-chart `L¹` bounds.*

*Intra-cell tree gauge, Walsh–Bloch curl floor, and doubled-cover log-determinant decay.*

**Proven** (`nonTree_plaq_stapled_quadratic_coercive`, `chartPullback_log_det_cancels_jacobian`,
`hasDerivAt_log_coarseBoltzmann4D_stapled_oneParam`, `nielsenHughes_spin1_minus_orbital_eq_11_div_3`,
`coverSite4D_wilsonAction4D_eq_two_mul`, `doubled_cover_log_det_diff_le`,
`nonTree_curved_haar_enhanced_coercive`, `smallField_fibre_and_peierls_swapDefect_le`,
`stapledLinkKer_bch_quadratic_wire_weld`, `torus_bloch_walsh_plancherel`,
`covariant_walsh_fiber_curl_ge_two_normSq`, `stapledBlockKer_hessian_walsh_coercive`,
`nonTreeHessMat_spectral_bounds`, `doubled_cover_nonTreeHess_log_det_diff_le`,
`simpleLie_curved_nonTreeHess_log_det_diff_le`, `concrete_nonTreeHess_bochner_swap_le`).
(i) *Intra-cell coercivity and Jacobian cancellation.* Fix a spanning tree inside each `2⁴` cell
(leaving `49` dynamical non-tree links per cell) and extend a non-tree field `W` by zero on tree
links to `W̃`. For every stapling strength `a > 0` and every coarse box `Nc` (`Nf = 2 Nc`),

    min(1 / 46208, a / 32) · Σ_w ‖W w‖²  ≤  Σ_p ‖curl(W̃)(p)‖² + a · Σ_ℓ ‖stapledAvg(W̃)(ℓ)‖²

(`nonTree_plaq_stapled_quadratic_coercive`), with constants independent of the box size. Pulling
back through the exponential chart cancels the Haar Jacobian determinant identically
(`chartPullback_log_det_cancels_jacobian`), the one-parameter stapled coarse Boltzmann weight is
differentiable in closed form (`hasDerivAt_log_coarseBoltzmann4D_stapled_oneParam`), and the
Nielsen–Hughes paramagnetic minus diamagnetic balance equals `11/3`
(`nielsenHughes_spin1_minus_orbital_eq_11_div_3`).
(ii) *Doubled-cover symmetry and cyclic log-determinant decay.* Under the 2-sheet covering
`boxFull4D L_c → boxHalf4D L_c`, the Wilson action doubles identically
(`coverSite4D_wilsonAction4D_eq_two_mul`). For any Hermitian cyclic local block operator
`Q_half = c (1 − K_half)` on `ℤ/L_c × γ` and its cover `Q_full = c (1 − K_full)` on
`ℤ/(2 L_c) × γ` with eigenvalues of `K` in `[−q, q]` (`0 ≤ q < 1`) and `c > 0`, every power
trace `Tr(K^n)` of order `n < L_c` doubles identically between the two covers, leaving only
wrapping loops of length at least `L_c`:

    |2 log det Q_half − log det Q_full|  ≤  2 |γ| q^{L_c} / (1 − q)

(`doubled_cover_log_det_diff_le`). On curved fields the Haar quadratic well enhances fibre
coercivity directly (`nonTree_curved_haar_enhanced_coercive`) and combines with Peierls control
to bound `swapDefect4D` (`smallField_fibre_and_peierls_swapDefect_le`).
(iii) *BCH wire weld and Walsh–Bloch Plancherel floor.* On the `192`-path stapled link kernel,
the quadratic BCH wire expansion cancels internal path dispersion and normalisers in density
ratios (`stapledLinkKer_bch_quadratic_wire_weld`). A 4D torus Walsh–Bloch Plancherel decomposition
(`torus_bloch_walsh_plancherel`) establishes the covariant Walsh fibre curl floor of `2 Σ_e ‖X e‖_F²`
(`covariant_walsh_fiber_curl_ge_two_normSq`), yields Walsh coercivity of the stapled block Hessian
(`stapledBlockKer_hessian_walsh_coercive`), and fixes full lower and upper spectral bounds on
`nonTreeHessMat` (`nonTreeHessMat_spectral_bounds`), delivering exponential doubled-cover
log-determinant decay on flat and curved simple-Lie `nonTreeHessMat`
(`doubled_cover_nonTreeHess_log_det_diff_le`, `simpleLie_curved_nonTreeHess_log_det_diff_le`)
together with the correlated Bochner Gaussian swap bound (`concrete_nonTreeHess_bochner_swap_le`).

*Combes–Thomas Chebyshev decay and Brascamp–Lieb variance bounds.*

**Proven** (`dressedBoltzmann4D_pullbackConfig4D_eq_sq`, `matrix_inv_exp_decay_beta_uniform`,
`nonTreeFlatHessian4D_coercive`, `nonTreeHessMat_inv_exp_decay`,
`concrete_nonTree_smallField_and_peierls_swapDefect_le`,
`stapledStepBound_of_concrete_nonTreeHess_decomp`, `concrete_nonTree_bochner_two_point_exp_decay`,
`brascampLieb_interval_var_le`, `holley_stroock_var_le`, `symm_matrix_inv_exp_decay_arcosh`,
`parity_reaches_demkoMossSmithRate`, `quadFormMat_nonTreeHessMat_ge_sharpCoercivity`,
`nonTreeHessMat_inv_sharp_decay`, `sharpSchurCoarseMat_offDiag_exp_decay`).
(i) *Dressed 2-sheet squaring, range-1 decay, and variance bounds.* Under the 2-sheet covering,
Symanzik- and patch-dressed Boltzmann weights square identically
(`dressedBoltzmann4D_pullbackConfig4D_eq_sq`). Because `nonTreeHessMat` has cell range `1` and is
uniformly coercive (`nonTreeFlatHessian4D_coercive`), exponential conjugation gives β-uniform
off-diagonal inverse decay in `cellInfDist` (`matrix_inv_exp_decay_beta_uniform`,
`nonTreeHessMat_inv_exp_decay`), yielding exponential two-point decay and concrete stapled step
and swap bounds (`concrete_nonTree_smallField_and_peierls_swapDefect_le`,
`stapledStepBound_of_concrete_nonTreeHess_decomp`, `concrete_nonTree_bochner_two_point_exp_decay`).
For a `C²` potential on `[a_lo, b_hi]` with `u′′ ≥ c_bl > 0`, and for any two densities satisfying
`m_lo w₁ ≤ w₂ ≤ M_hi w₁` (`m_lo > 0`), the Brascamp–Lieb and Holley–Stroock inequalities give

    Var_{e^{−u}}(f)  ≤  c_bl⁻¹ · ⟨(f′)²⟩_{e^{−u}} ,        Var_{w₂}(F)  ≤  (M_hi / m_lo) · Var_{w₁}(F)

(`brascampLieb_interval_var_le`, `holley_stroock_var_le`).
(ii) *Sharp `arcosh` rate reaching Demko–Moss–Smith.* For a symmetric range-`1` matrix `H` with
spectrum in `[c_lo, c_hi]` (`0 < c_lo < c_hi`), symmetric exponential conjugation with `(-1)^n`
parity splitting satisfies `(cosh κ − 1)(c_hi − c_lo) ≤ 2(c_lo − δ)` for every `0 ≤ κ` strictly
below the Chebyshev rate

    κ_DMS(c_lo, c_hi)  =  log( (√c_hi + √c_lo) / (√c_hi − √c_lo) )

(`symm_matrix_inv_exp_decay_arcosh`, `parity_reaches_demkoMossSmithRate`). Paired with the sparse
`24 + 25 a` upper bound and sharp coercivity of `nonTreeHessMat`
(`quadFormMat_nonTreeHessMat_ge_sharpCoercivity`), this gives sharp exponential off-diagonal
decay of both `nonTreeHessMat⁻¹` (`nonTreeHessMat_inv_sharp_decay`) and `sharpSchurCoarseMat`
(`sharpSchurCoarseMat_offDiag_exp_decay`).

*Schur Gaussian pushforward, Möbius cluster activities, and curved-fibre sandwiches.*

**Proven** (`schurCoarseMat_gaussian_integral_pushforward`, `schurCoarseMat_offDiag_exp_decay`,
`schurStepMat_plaquette_sandwich`, `mobiusCluster_sum_eq_log_ratio`,
`mobiusCluster_locality_and_shift`, `extractedDecomposition_exact`,
`reblockPolymerActivity_banach_contract_general`, `gaussianSchur_pinned_banach_and_wrap_bounds`,
`multicomp_schurCoarseMat_gaussian_pushforward`, `multicomp_doubled_cover_gaussZ_log_ratio_le`,
`curved_nonTree_schur_integral_two_sided_sandwich`, `schurDressedTube_oneStep_of_curved_decomp`,
`schurSaddle_sharp_sup_le`, `sharpNonTree_reblock_banach_half_contract`,
`gaussianSchur_sharp_pinned_banach_and_wrap_bounds`).
(i) *Exact Schur completion and Banach polymer reblocking.* Completing the square over the
`49 |Nc|` non-tree links produces the closed-form coarse Schur matrix `schurCoarseMat`, its exact
single- and multi-component Gaussian pushforward (`schurCoarseMat_gaussian_integral_pushforward`,
`multicomp_schurCoarseMat_gaussian_pushforward`), exponential off-diagonal decay
(`schurCoarseMat_offDiag_exp_decay`), iterated plaquette sandwiches
(`schurStepMat_plaquette_sandwich`), and doubled-cover Gaussian log-ratio decay
(`multicomp_doubled_cover_gaussZ_log_ratio_le`). Whenever the coarse field obeys `|B ℓ| ≤ r_c`,
the Schur saddle satisfies an `Nc`-uniform `ℓ^∞` bound `|φ_*(i)| ≤ C_sad(a) · r_c`
(`schurSaddle_sharp_sup_le`). At blocking radius `417`, the sharp Combes–Thomas rate satisfies
`416 · (κ_sharp / 2) ≥ log 2`, giving strict Banach reblocking half-contraction

    ‖reblock(417, K_old)‖_{κ_sharp / 2}  ≤  ½ · ‖K_old‖_{κ_sharp / 2}

(`reblockPolymerActivity_banach_contract_general`, `sharpNonTree_reblock_banach_half_contract`)
and sharp pinned Banach and wrapping bounds (`gaussianSchur_pinned_banach_and_wrap_bounds`,
`gaussianSchur_sharp_pinned_banach_and_wrap_bounds`).
(ii) *Exact Möbius cluster activities.* For every strictly positive weight `W` on `Link4D N → G`,
the Möbius inversion activities `mobiusClusterActivity W Γ V` depend only on links in `Γ`, vanish
whenever `V` is the identity on a site of `Γ` (`mobiusCluster_locality_and_shift`), and sum
identically to the log-ratio on every site subset `T` and on the whole box:

    Σ_{Γ ⊆ T} mobiusClusterActivity W Γ V  =  log(W(V|_T) / W(1)) ,        Σ_Γ mobiusClusterActivity W Γ V  =  log(W V / W 1)

(`mobiusCluster_sum_eq_log_ratio`), giving the exact extracted patch-plus-wrap decomposition
(`extractedDecomposition_exact`).
(iii) *Curved compact-group sandwich.* On the `nonTreeHaar4D` integral,
`curved_nonTree_schur_integral_two_sided_sandwich` brackets the curved blocked integral between
explicit multiples of the multi-component Schur Gaussian pushforward and transfers a curved
decomposition directly into a one-step dressed tube (`schurDressedTube_oneStep_of_curved_decomp`).

*The Schur form on the half box and on the full box of one side.*

**Proven** (`jointIntraBlockQuad_pull`, `two_mul_jointIntraBlockQuad_meanFluct_le`,
`quadFormMat_schurCoarseMat_pullField`, `two_mul_quadFormMat_schurCoarseMat_meanField_le`,
`quadFormMat_schurCoarseMat_pullField_meanField_le`, `sum_pullField_schurCoarseMat_pullField`,
`abs_two_mul_log_gaussian_blockWeight_sub_log_pullField_le`,
`gaussian_blockWeight_le_exp_mul_meanField_sq`). The coarse lattices of one block step are the
boxes `half N` and `full N` of one side `N`, and the second covers the first twice. Write
`S_half` and `S_full` for the quadratic forms of `schurCoarseMat` on the two boxes at one
sharpness `a > 0`, `B̃` for the periodic image on `full N` of a real field `B` of `half N`, and
`⟨B′⟩` for the mean of a real field `B′` of `full N` over the two sites above each site of
`half N`. Then

    S_full(B̃)  =  2 · S_half(B),        2 · S_half(⟨B′⟩)  ≤  S_full(B′)

for every `B` and every `B′`, with no decay of the fluctuations in the hypotheses, and the
periodic image of `⟨B′⟩` has at most the Schur form of `B′`. The joint quadratic action of a
fluctuation and a field, the sum of the squared curls of the fine plaquettes and `a` times the
sum of the squared departures of the field from the stapled averages, doubles at periodic
images (`jointIntraBlockQuad_pull`), and twice its value on `half N` at the means of a
fluctuation and of a field of `full N` is at most its value on `full N`
(`two_mul_jointIntraBlockQuad_meanFluct_le`): every cell value, curl, stapled path and stapled
average of a mean is the mean, and the square of the mean of two numbers is at most the mean of
their squares. The Schur form is the least value of the joint action over the fluctuations: the
periodic image of the minimiser of `half N` bounds `S_full(B̃)` from above, and the mean of the
minimiser of `full N` gives the second relation, which at `B′ = B̃` is the bound from below. So
the weight `exp(−(β/2) S)` of `full N` at a periodic image is the square of the weight of
`half N` at every `β` (`exp_schur_pullField_eq_sq`), and for `β ≥ 0` its value at any field is
at most that square at the mean (`exp_schur_le_exp_schur_meanField_sq`): among the fields of
`full N` with one mean, the periodic one carries the largest weight. In bilinear form,

    Σ_{i,j} B̃₁(i) · S_full(i, j) · B̃₂(j)  =  2 · Σ_{i,j} B₁(i) · S_half(i, j) · B₂(j),

so the Schur matrix of `half N` is the Schur matrix of `full N` summed over the lifts of its
two links. With the Gaussian totals `Z` of the fluctuations on the two boxes
(`multicomp_doubled_cover_gaussZ_log_ratio_le`), the Gaussian weight of the block step,
`W(B) = Z^d · exp(−(β/2) Σ_c S(B_c))` for `d` real components, obeys at every side `N ≥ 3` and
every `β > 0`, with `θ = nonTreeContractionFactor a` and `η_N = 784 d N³ θ^N / (1 − θ)`,

    | 2 log W_half(B) − log W_full(B̃) |  ≤  η_N,        W_full(B′)  ≤  e^{η_N} · W_half(⟨B′⟩)²

for every `B` and every `B′`. Here `0 < θ < 1` and `η_N` tends to zero as the side grows
(`nonTreeContractionFactor_bounds`, `nonTreeHess_log_det_error_tendsto_zero`). Both doublings
of 6.2 at periodic images, `W_half(B)² ≤ e^ω · W_full(B̃)` and `W_full(B̃) ≤ e^ω · W_half(B)²`,
therefore hold for this weight with `ω = η_N` (`gaussian_blockWeight_sq_le_exp_mul_pullField`,
`gaussian_blockWeight_pullField_le_exp_mul_sq`), and the weight of `full N` at a field that is
no periodic image is bounded by the weight of `half N` at its mean.

*Principal-submatrix excision, block Schur log-determinants, and inverse-kernel convexity.*

**Proven** (`excised_principal_submat_coercive_and_blockSchur_logDet`,
`integral_one_div_line_defect_eq_and_le_and_lt`, `gapEquation_line_multiplier_lt`,
`gapEquation_line_ratio_lt_of_matched_ends`). Two general matrix and kernel identities govern
excision, Schur elimination, and linear interpolation of inverse kernels:
(i) Restricting a symmetric sum `H₀ + Δ` to any small-field index subset `S` (`excisedSubmat`)
preserves symmetry, strict coercivity `(1 − η) c₀` on `S`, and `det((H₀ + Δ)_{SS}) > 0` under a
global floor `c₀ > 0` on `H₀` and an `S × S` relative bound `|vᵀ Δ_{SS} v| ≤ η c₀ ‖v‖²` (`0 ≤ η < 1`)
alone, unaffected by entries outside `S × S`. For any symmetric block matrix
`M = fromBlocks A B Bᵀ D` with coercive `D ≥ c_D I` (`c_D > 0`) and coercive `M ≥ c_M I`
(`c_M > 0`), the Schur complement `S_A = A − B D⁻¹ Bᵀ` is symmetric and positive definite, obeys
`S_A ⪯ A`, `det M = det S_A · det D`, and `log det S_A ≤ log det A`.
(ii) On any finite measure space, for measurable kernels `X, Y ≥ c > 0` and `0 ≤ t ≤ 1`,

    (1 − t) ∫ X⁻¹ + t ∫ Y⁻¹ − ∫ ((1 − t) X + t Y)⁻¹  =  ∫ t(1 − t)(X − Y)² / (X Y ((1 − t) X + t Y))  ≥  0

(strict for `0 < t < 1` whenever `μ{X ≠ Y} > 0`). Consequently, along a straight line of kernels
`(1 − t) A₀ + t A₁` whose endpoints solve the gap equation `∫ (A_i + λ_i)⁻¹ = 1` with
`A_i + λ_i ≥ c > 0` and `μ{A₀ + λ₀ ≠ A₁ + λ₁} > 0`, every interior solution `λ` satisfies
`λ < (1 − t) λ₀ + t λ₁`, and when `λ_i = m₂ Z_i` (`Z_i > 0`) share one ratio `m₂`, the interior
ratio obeys `λ / ((1 − t) Z₀ + t Z₁) < m₂`.

*Cell-wise volume-free non-chart `L¹` tails, kept coarse kernels, and Fejér Nyquist suppression.*

**Proven** (`stepStapledWeight_eq_nonTreeChart_add_tail`, `stepStapledNonChartTail_l1_le`,
`threeZone_chartBootstrap_l1_le`, `coarseBlockBg_plaquetteHolonomy_eq`,
`coarseBlockBg_symanzikRectAction_eq`, `chartSaddle_sandwich_to_threeZone_l1`,
`stepStapledMultiCellNonChartTail_l1_le`, `umcp3_multiCell_polymer_peierls_to_fine_zone_l1_le`,
`stepStapledRegionNonChartTail_l1_le`, `swapDefect4D_eq_su2FatKeptCoarse`,
`swapDefect4D_eq_unitKeptCoarse`, `fejerCellFormSq4D_bounds_and_nyquist_kill`,
`multiscale_twoLoop_polymer_epsTr_transfer_weld`).
(i) *Chart/tail split and volume-free regional tails.* The full block weight splits identically as
`stepStapledChartPart + stepStapledNonChartTail` (`stepStapledWeight_eq_nonTreeChart_add_tail`),
with global non-chart `L¹` bound

    ∫ stepStapledNonChartTail  ≤  4 |Site4D Nc| · (haarBumpMass(r_w / 12))⁻¹ · exp(−a r_w² / 40) · ∫ W_cut

(`stepStapledNonChartTail_l1_le`), together with cell-wise and region-wise volume-free non-chart
`L¹` bounds (`stepStapledMultiCellNonChartTail_l1_le`, `stepStapledRegionNonChartTail_l1_le`,
`umcp3_multiCell_polymer_peierls_to_fine_zone_l1_le`).
(ii) *Background holonomy reproduction and three-zone bootstrap.* Evaluating `coarseBlockBg`
reproduces every coarse plaquette and Symanzik `1 × 2` rectangle holonomy identically
(`coarseBlockBg_plaquetteHolonomy_eq`, `coarseBlockBg_symanzikRectAction_eq`), and any two-sided
chart-part saddle sandwich feeds directly through `chartSaddle_sandwich_to_threeZone_l1` and
`threeZone_chartBootstrap_l1_le` into the three-zone `L¹` match.
(iii) *Zero-error kept coarse kernels and Fejér Nyquist kill.* On the `L = 2` even sublattice,
both the Bessel-normalised singularity-free `SU(2)` fat-staple kernel and the universal
compact-group unit-holonomy kept kernel push `swapDefect4D` forward with zero kernel error at
every setting `β ≥ 0` (`swapDefect4D_eq_su2FatKeptCoarse`, `swapDefect4D_eq_unitKeptCoarse`).
The hypercubic Fejér fat-block form factor obeys

    0 ≤ F_L(p) ≤ 1 ,        F_L(0) = 1 ,        F_{2m+2}(π, π, π, π) = 0

(`fejerCellFormSq4D_bounds_and_nyquist_kill`), preserving IR stiffness while killing the Nyquist
corner identically for every even blocking factor and driving the `M_c⁴`-free multiscale two-loop
`ε_tr` polymer transfer weld (`multiscale_twoLoop_polymer_epsTr_transfer_weld`).

*Sharp plaquette cross-pairing and curved-fibre coercivity.*

**Proven** (`two_mul_abs_plaqCrossPairing_le_sqrt2_add_one`,
`two_mul_plaqCrossPairing_sharp_witness`, `onePlaq_sqrt_curvature_bound`,
`lattice6_plaquette_sqrt_curvature_bound`, `task6_corrected_sqrt_thresholds`,
`task6_corrected_sqrt_thresholds_with_gauge`, `task6_fibre_floor_at_one_millionth`).
For any four vectors `z₀, z₁, z₂, z₃ ∈ ℝ³` and any vector `u ∈ ℝ³` with `‖u‖² ≤ 1`, the plaquette
cross-pairing satisfies the sharp inequality

    2 · |Σ_{i < j} ⟨u, z_i × z_j⟩|  ≤  (√2 + 1) · Σ_{l = 0}³ ‖z_l‖²

(`two_mul_abs_plaqCrossPairing_le_sqrt2_add_one`), where `cot(π/8) = √2 + 1` is attained on an
explicit `ℝ[√2]` witness (`two_mul_plaqCrossPairing_sharp_witness`). Summing the six plaquettes
incident on each link yields the square-root curvature bound `6 (√2 + 1) √(2 ε_sf)`
(`onePlaq_sqrt_curvature_bound`, `lattice6_plaquette_sqrt_curvature_bound`) and preserves a
curved-fibre coercivity floor strictly above `1 / 18` at `ε_sf = 10⁻⁶` and at the gauge-rescaled
threshold `10⁻⁶ / M_gauge²` for `M_gauge ≥ 1` (`task6_corrected_sqrt_thresholds`,
`task6_corrected_sqrt_thresholds_with_gauge`, `task6_fibre_floor_at_one_millionth`).

*Log-partition rectangular differences, `k`-mesh tilt sums, and open product-ball chart sandwiches.*

**Proven** (`logZ_taylor`, `logZ_rectangle`, `fibre_weight`, `score_obs`, `tilt_score`,
`pushLog_taylor`, `pushLog_mixed`, `iterated_mixed`, `tilt_sum`, `tilt_center`, `radius_le`,
`boxSum_error`, `density_sandwich`, `chart_integral_sandwich`).
(i) Uniform log-partition Taylor and rectangular mixed-difference bounds (`logZ_taylor`,
`logZ_rectangle`) apply directly to the score-tilted fibre weight (`fibre_weight`, `score_obs`,
`tilt_score`, `pushLog_taylor`, `pushLog_mixed`) and to the logarithm of the iterated stapled
weight at every depth `r + 1` (`iterated_mixed`). Dividing the tilt interval into `k ≥ 1` equal
steps yields a finite moment sum (`tilt_sum`, `tilt_center`, `radius_le`) approximating the
top-rung remainder log-expectation to quadratic order in `1/k`:

    |log(ymExpect4D (exp ∘ T)) − boxSum_k|  ≤  radius³ / (2 k²)

(`boxSum_error`).
(ii) On any open exponential product ball `{X | ∀ e, ‖X e‖ < r}` with `r ≤ 1/10`, the full Wilson
weight times the product Haar density is bracketed pointwise and under every weighted integral by
the curved quadratic-plus-Jacobian exponent `approxLog ± radiusError · squareSum` with constants
independent of the box periods (`density_sandwich`, `chart_integral_sandwich`).

*Cosine-paramagnetic colour orthogonality and curved determinant lower bounds.*

**Proven** (`cos_on_two_links`, `cos_para_color`, `six_with_cos`, `off_floor_with_cos`,
`trace_product_nn`, `trace_cos_nonpos`, `pos_of_floor`, `determinant_with_cos`).
On any periodic box with periods at least `3`, the cosine part `C` of the curved Wilson Hessian
is colour-orthogonal to the paramagnetic part `P` on every pair of distinct links of a plaquette
(`cos_on_two_links`, `cos_para_color`), preserving the six-pair cross-direction floor for the
full curved Hessian `M = K + W + C + P` (`six_with_cos`, `off_floor_with_cos`):

    (3 c_R / 2) · Σ_p energy F U p  ≤  Σ_{i, j} (sectorOff direction M i j)² .

For every symmetric direction-preserving `K` with `a I ≤ K, M ≤ b I` (`a > 0`), `Tr(K⁻¹ W) = 0`
and `Tr(K⁻¹ C) ≤ 0` (`trace_product_nn`, `trace_cos_nonpos`, `pos_of_floor`), giving the curved
log-determinant lower bound

    (3 c_R / (8 b²)) · Σ_p energy F U p − ½ Tr(K⁻¹ P)  ≤  ½ (log det K − log det M)

(`determinant_with_cos`).

*(n) The forest interpolation of a covariance, the gas of polymers with a pinned bound, the cut
of a geometric hierarchy of cluster weights at a length of the order of the logarithm of the
side, the integral of `exp(−R)` under an involution that keeps the measure, and the expansion of
a Gaussian weight in the couplings between blocks to every depth, with the bounds of its cluster
activities by the row sums of the couplings and of the partition function of the coupled blocks,
the connected expansion of its logarithm, the comparison of the blocks of a double cover with
twice the blocks of its base, local weights near one as a gas of clusters of plaquettes, and
the closed sets of plaquettes of weights with integral one in every coordinate.*

**Proven** (`bkar_ultrametric_interp_posSemidef_and_nonPsd_foil`,
`bkar_single_root_peeling_ftc`, `bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum`,
`bkar_pinned_kp_depth_bound_volume_independent`,
`bkar_doubled_cover_short_exact_cancel_and_sfbl4_discharge`,
`bkar_massless_zero_decay_volume_divergence_foil`,
`bkar_su2_su3_u1_smallField_cluster_and_sfbl4_weld_4D`).
(i) For equivalence relations `R_j` on a finite set and weights `w_j ≥ 0` with `Σ_j w_j ≤ 1`,
write `E_R` for the matrix with the entry `1` at the pairs that `R` relates and `0` elsewhere.
Each `E_{R_j}` is positive semidefinite; the layered matrix

    (1 − Σ_j w_j) · 1 + Σ_j w_j · E_{R_j}

is positive semidefinite, has the diagonal `1` and entries in `[0, 1]`; and its entrywise
product with a positive semidefinite covariance `C` is positive semidefinite, has the diagonal
of `C`, and vanishes at every pair of distinct points that no `R_j` relates. A symmetric
`3 × 3` matrix with the diagonal `1` and entries in `[0, 1]` that is not positive semidefinite
is exhibited, so positivity is a property of the layered form and not of the range of the
entries.
(ii) If `F(0) = Z_U · Z_{Uᶜ}`, `F′(t) = Σ_{u ∈ U, w ∈ Uᶜ} D_{uw}(t)` on `[0, 1]` and every
`D_{uw}` is integrable on `[0, 1]`, then
`F(1) = Z_U · Z_{Uᶜ} + Σ_{u ∈ U, w ∈ Uᶜ} ∫₀¹ D_{uw}(t) dt`. If `Z(∅) = 1` and every nonempty
`T ⊆ S` has a point `v₀` with `Z(T) = Σ_{X ∋ v₀} A(X) · Z(T ∖ X)`, then `Z(S)` is the sum over
the partitions of `S` of the products of `A` over the parts; and with `A({b}) = Z_b > 0`,

    Z(S) / Π_{b ∈ S} Z_b  =  Σ over families of pairwise disjoint X ⊆ S with |X| ≥ 2 of  Π_X ( A(X) / Π_{b ∈ X} Z_b ) .

(iii) If for every point `b` the sum over the sets `X ∋ b` with `|X| ≥ 2` of `|K(X)| · e^{a|X|}`
is at most `a`, then at every depth the majorant of the cluster expansion at a set `X₀` is at
most `|K(X₀)| · e^{a|X₀|}`. And `Σ_{m=2}^{M} C_tree (η S)^{m−1} e^{a m} ≤ a` whenever
`η S e^{a} ≤ 1/2` and `2 C_tree (η S) e^{2a} ≤ a`. Neither bound holds a factor of the number
of points.
(iv) The full box of the side `L_c` covers the half box twice: a set of sites of the half box
has two lifts, they are disjoint, and the lift is injective. For every compact connected simple
Lie group and every `δ > 0` there is `C_peierls > 0` such that, for every side `L_c`, every
`β ≥ 1` with `8 L_c⁴ C_peierls e^{−(δ/2)β} ≤ 1/2`, and every family of local matrices `K` on a
finite set of `g` colours whose cyclic matrices at the lengths `L_c` and `2 L_c` are symmetric
with eigenvalues at most `q < 1` in absolute value: IF the logarithm of the small-field coarse
integral of the half box and of the full box is, each, minus half the logarithm of the
determinant of `c · (1 − K_cyc)` plus a sum over short clusters plus a sum over wrapping
clusters, where a lifted short cluster has the value of the cluster it lifts and the wrapping
clusters through each site sum to at most `C_rem e^{−κ L_c}` in absolute value, THEN twice the
sum over the short clusters of the half box equals the sum over the short clusters of the full
box, the wrapping sums are at most `8 L_c⁴ C_rem e^{−κ L_c}` and `16 L_c⁴ C_rem e^{−κ L_c}`, and

    swapDefect4D(β, 2 L_c)  ≤  2 g · q^{L_c} / (1 − q) + 32 L_c⁴ C_rem e^{−κ L_c} + 32 L_c⁴ C_peierls e^{−(δ/2) β} .

With `κ = 0` the sum of a constant over the sites of the full box exceeds every bound at some
side (`bkar_massless_zero_decay_volume_divergence_foil`): the decay of the wrapping clusters is
what the bound uses.

**Proven** (`kpTailCutoffLogVol`, `kpTruncatedPatchPotential`,
`kpTruncatedClusterSplit_uniform_patch_and_tail`, `kpCutoffZero_volume_collapse_foil`,
`exp_sub_one_abs_le_two_mul_abs`, `umst4c_pureExponent_weakenedStepRecord_of_kpTail`,
`umst4c_additive_wall_eliminated_by_truncated_patch`,
`kpTruncatedPatch_mandatoryCover_exitTube_projection`, `kpTruncatedPatch_hotWilson_exclusion`,
`kpTruncatedPatch_scoped_poincare_cold_bridge`, `l3Line_twoLoop_sweetSpot_step_closure_4D`,
`tcpe_su2_and_su3_anchor_and_candor`). Let

    K_*(M₀, A, ρ, ε) = max( 2, ⌈ log( 16 M₀⁴ A / (ε (1 − ρ)) + 1 ) / ( − log ρ ) ⌉ ) ,

and for cluster weights `w_k` on patches let `Φ_K = Σ_{k=1}^{K} w_k`.
(i) For `A ≥ 0`, `0 < ρ < 1`, `ε > 0`, `K_s ≥ K_*(M₀, A, ρ, ε)`, weights with
`|w_k| ≤ A ρ^k` for `1 ≤ k ≤ K_s`, and tails with `|tail_x| ≤ Σ_{K_s < k ≤ K_max} A ρ^k` at
every site of the half box and of the full box of the side `M₀`: `K_s ≥ 2`,
`|Φ_{K_s}| ≤ A ρ / (1 − ρ)` at every patch, the sum of the tails over the sites of the half box
is at most `ε` in absolute value, and over the sites of the full box at most `2 ε`. The bound
of `Φ_{K_s}` holds no factor of the side. For comparison, `8 M₀⁴ · (A ρ) ≤ ε` forces
`ρ ≤ ε / (8 A M₀⁴)`, while `16 M₀⁴ · A ρ^{K_* + 1} / (1 − ρ) ≤ ε` holds at every `0 < ρ < 1` and
every side (`kpCutoffZero_volume_collapse_foil`).
(ii) Let the theory of the two boxes be the Wilson theory at `β_bare ≥ 0` blocked along a list
of positive sharpnesses, positive on both boxes, and let its densities at the side `M₀` be
`z` and `z²` times the dressed weight at `(β_eff, c_rect)`, `|c_rect| ≤ C_rect`, of the patch
action of `Φ_{K_s}` plus the sum of the tails, with continuous gauge-invariant weights under
`|w_k| ≤ A ρ^k` and continuous tails under the bound of (i). If `K_s ≥ K_*(M₀, A, ρ, 1/2560)`,
the record of the weakened step holds with the tails in the exponent:
`WeakenedStepRecordAt G F K_s (A ρ / (1 − ρ)) C_rect (1/2560) 0 M₀ S β_eff`. If
`K_s ≥ K_*(M₀, A, ρ, 1/10240)`, it holds with the tails as an additive term bounded in mean:
`WeakenedStepRecordAt G F K_s (A ρ / (1 − ρ)) C_rect 0 (1/5120) M₀ S β_eff`. Both hold at every
`0 < ρ < 1`.
(iii) From a record of the second kind with `K_s ≥ 2` and `β_eff` in the exit window, there is
a `CoupledL1SchurTheory` with that theory of the two boxes inside
`MandatoryCoverWrappingExitTube G K_s (max |β_floor| |β_target|) C_rect (A ρ / (1 − ρ))`; and
there is `β_hot` such that the Wilson theory at every bare coupling above `β_hot` has no record
of the second kind at any coupling of the exit window.
(iv) For positive `Z_dh`, `Z_df` and `Z_Sh = Z_dh + E_h`, `Z_Sf = Z_df + E_f` with
`|E_h| ≤ η Z_dh`, `|E_f| ≤ 2 η Z_df`, `0 ≤ η ≤ 1/5120`: if `2 log Z_dh − log Z_df ≤ δ`, then
`Z_Sh > 0`, `Z_Sf > 0` and `2 log Z_Sh − log Z_Sf ≤ δ + 8 η`.
(v) For `c₁ > 0`, `β ≥ 1`, `|R₃| ≤ c₁ / 4`, and `|c₂| ≤ c₁ / 40` or `c₂ ≥ 0`:
`c₁ / 2 ≤ β − (β − c₁ − c₂ / β + R₃)`. At `M₀ = 2`, `A = 1`, `ρ = 1/2`, `ε = 1/10240` the cut
`K_*` is at least `2`, the tail bound of (i) holds, and the exclusion of (iii) holds for
`SUNGroup 3` and `SUNGroup 2` (`tcpe_su2_and_su3_anchor_and_candor`).

**Proven** (`involutionEvenOdd_symm_and_add`, `evenOdd_logCosh_symmetrization`,
`evenOdd_logCosh_jensen_le`, `real_log_cosh_nonneg_and_le_half_sq`,
`real_log_cosh_ge_half_sq_sub_twelfth_pow4`, `evenOdd_logCosh_twoLoop_cumulant_bound`,
`evenOdd_logCosh_twoLoop_beta_expansion`,
`isProbabilityMeasure_and_negPreserving_gaussianDomainMeasure`,
`gaussian_oneLoop_and_nonGaussian_effAction_upper_bound`, `measurePreserving_linkInv4D`,
`all_sun_haar_evenOdd_logCosh_jensen_weld`). Let `ι` be a map with `ι(ι(x)) = x`, and for a real
function `R` let `R_e(x) = (R(x) + R(ι x)) / 2` and `R_o(x) = (R(x) − R(ι x)) / 2`
(`involutionEvenPart`, `involutionOddPart`); then `R_e ∘ ι = R_e`, `R_o ∘ ι = −R_o` and
`R = R_e + R_o`.
(i) If `ι` keeps the measure `μ` and `exp(−R)` is integrable,

    ∫ exp(−R) dμ  =  ∫ exp( −R_e + log cosh R_o ) dμ .

For a probability measure `μ` kept by `ι`, with `exp(−R)`, `R_e` and `log cosh R_o` integrable,
`∫ exp(−R) dμ > 0` and

    − log ∫ exp(−R) dμ  ≤  ∫ R_e dμ − ∫ log cosh R_o dμ  ≤  ∫ R_e dμ .

(ii) For every real `t`: `0 ≤ log cosh t ≤ t² / 2`, with `log cosh t = 0` exactly at `t = 0`;
`t² / 2 − t⁴ / 12 ≤ log cosh t`; and `|t| − log 2 ≤ log cosh t`. So, with `R_o` measurable and
`R_o²`, `R_o⁴` integrable, `log cosh R_o` is integrable and

    − log ∫ exp(−R) dμ  ≤  ∫ R_e dμ − ½ ∫ R_o² dμ + (1/12) ∫ R_o⁴ dμ ;

and for `β > 0` and `R = β^{−1/2} C₃ + β^{−1} C₄ + R_hi` with `C₃ ∘ ι = −C₃`, `C₄ ∘ ι = C₄`,
`R_hi ∘ ι = R_hi`,

    − log ∫ exp(−R) dμ  ≤  β^{−1} ( ∫ C₄ dμ − ½ ∫ C₃² dμ ) + (12 β²)^{−1} ∫ C₃⁴ dμ + ∫ R_hi dμ .

(iii) For a symmetric real matrix `H` whose form is at least `c ‖v‖²`, `c > 0`, and a
measurable set `S` of vectors with `−v ∈ S` for every `v ∈ S` and positive Gaussian mass
`Z_S(H) = ∫_S exp(−½ vᵀ H v) dv` (`gaussianDomainZ`): the measure on `S` of density
`Z_S(H)⁻¹ exp(−½ vᵀ H v)` (`gaussianDomainMeasure`) is a probability measure kept by `v ↦ −v`,
and the Gaussian mass of the whole space and of every cube of positive radius is positive. For
two such matrices `H₀`, `H₁` and a function `R` with the integrability of (i) for the measure
`γ` of `H₁` on `S`: `− log ( Z(H₁) / Z(H₀) ) = ½ ( log det H₁ − log det H₀ )`, and

    − log ( ∫_S exp(−½ φᵀ H₁ φ − R(φ)) dφ / Z(H₀) )
        ≤  ½ ( log det H₁ − log det H₀ ) − log ( Z_S(H₁) / Z(H₁) ) + ∫ R_e dγ − ∫ log cosh R_o dγ .

(iv) The inversion of every link variable, `(ι U)(e) = U(e)⁻¹` (`linkInv4D`), is an involution
that keeps the product Haar measure of a compact group on a box
(`measurePreserving_linkInv4D`). For `SUNGroup n`, `n ≥ 2`, `β > 0`, and continuous `C₃` (odd
under the inversion), `C₄` and `R_hi` (even), the two bounds of (i) and (ii) hold for the product
Haar measure (`all_sun_haar_evenOdd_logCosh_jensen_weld`).

**Proven** (`quadFormMat_add_smul`, `abs_quadFormMat_le`, `integrable_exp_neg_mul_sum_sq`,
`hasDerivAt_integral_gaussWeight_line`, `coercive_line_nhds`, `integral_gaussWeight_line_ftc`,
`quadFormMat_eq_two_mul_cross_sum`, `integral_gaussWeight_line_ftc_cross`,
`quadFormMat_eq_add_of_block`, `integral_gaussWeight_of_block`,
`gaussWeight_first_peeling_step`). The derivative that (ii) of the first block takes as a
hypothesis, and the identity it concludes, are theorems for the integrals of this section. Let
`H` and `Δ` be real matrices on a finite set of indices, write `q_A(v) = vᵀ A v`, and let `G` be
a bounded measurable function of `v`.
(i) `q_{H + tΔ} = q_H + t · q_Δ`, and `|q_Δ(v)| ≤ ( Σ_{i,j} |Δ_ij| ) · ‖v‖²`. If
`c ‖v‖² ≤ q_{H + tΔ}(v)` for the `t` of a ball around `t₀`, with `c > 0`, then
`v ↦ G(v) · (−½ q_Δ(v)) · exp(−½ q_{H + t₀Δ}(v))` is integrable, and it is the derivative at
`t₀`:

    d/dt ∫ G(v) exp(−½ q_{H + tΔ}(v)) dv  =  ∫ G(v) · (−½ q_Δ(v)) · exp(−½ q_{H + t₀Δ}(v)) dv     at t = t₀ .

(ii) If `c ‖v‖² ≤ q_H(v)` and `c ‖v‖² ≤ q_{H + Δ}(v)`, then `(c/2) ‖v‖² ≤ q_{H + tΔ}(v)` for
every `t` within `c / (2 (M + 1))` of a point of `[0, 1]`, `M = Σ_{i,j} |Δ_ij|`; and for `c > 0`

    ∫ G exp(−½ q_{H + Δ}) dv  =  ∫ G exp(−½ q_H) dv + ∫₀¹ ∫ G(v) · (−½ q_Δ(v)) · exp(−½ q_{H + tΔ}(v)) dv dt .

(iii) If `Δ` is symmetric and its nonzero entries join a set `U` of indices to a disjoint set
`Uᶜ`, then `q_Δ(v) = 2 Σ_{u ∈ U, w ∈ Uᶜ} v_u Δ_uw v_w`, and the last term of (ii) is

    − ∫₀¹ ∫ G(v) · ( Σ_{u ∈ U, w ∈ Uᶜ} v_u Δ_uw v_w ) · exp(−½ q_{H + tΔ}(v)) dv dt .

(iv) If `H` has no entry between `U` and its complement, then `q_H(v)` is the sum of the forms
of the two diagonal blocks of `H` at the restrictions of `v` to `U` and to the complement; and
for any function `G₁` of the coordinates of `U` and any function `G₂` of the other coordinates,

    ∫ G₁ G₂ exp(−½ q_H) dv  =  ( ∫ G₁ exp(−½ q_{H_U}) ) · ( ∫ G₂ exp(−½ q_{H_{Uᶜ}}) )  =  Z_U · Z_{Uᶜ} .

(v) So for such an `H`, a symmetric `Δ` with every nonzero entry between `U` and its
complement, the two lower bounds of (ii) with `c > 0`, and a bounded measurable product
`G₁ G₂`:

    ∫ G₁ G₂ exp(−½ q_{H + Δ}) dv  =  Z_U · Z_{Uᶜ} − ∫₀¹ ∫ G₁ G₂ · ( Σ_{u ∈ U, w ∈ Uᶜ} v_u Δ_uw v_w ) · exp(−½ q_{H + tΔ}) dv dt

(`gaussWeight_first_peeling_step`). Switching on the couplings between `U` and its complement
adds, to the product of the two uncoupled integrals, one term for each coupled pair. The line
runs in the form `H` and not in its inverse, so the derivative is taken under the integral and
no integration by parts enters.

**Proven** (`one_add_pow_mul_exp_neg_le`, `polyBound_mul_form_pow`,
`integrable_gaussWeight_of_polyBound`, `abs_integral_gaussWeight_le_of_polyBound`,
`continuous_integral_gaussWeight_path`, `hasDerivAt_integral_gaussWeight_line_poly`,
`hasDerivAt_integral_gaussWeight_line_pow`, `integral_gaussWeight_line_ftc_poly`,
`integral_gaussWeight_line_ftc_cross_poly`, `gaussWeight_first_peeling_step_poly`). In (v) the
term of the coupled pairs has the integrand `G₁ G₂ · ( Σ v_u Δ_uw v_w )`, which grows like
`‖v‖²` when `G₁ G₂` is bounded. The statements of the preceding block hold for every measurable
`G` of polynomial growth, `|G(v)| ≤ B (1 + ‖v‖²)^k`, so the step applies to its own term of the
coupled pairs.
(i) For `c > 0`, `s ≥ 0` and every `n`,

    (1 + s)ⁿ · exp(−(c/2) s)  ≤  n! · (4/c)ⁿ · e^{c/4} · exp(−(c/4) s) .

If `c ‖v‖² ≤ q_K(v)` with `c > 0`, then `G · exp(−½ q_K)` is integrable, and

    | ∫ G exp(−½ q_K) dv |  ≤  B · k! (4/c)^k e^{c/4} · ∫ exp(−(c/4) ‖v‖²) dv .

Along a continuous family `x ↦ K(x)` of matrices, `x` in a first countable space, whose forms
have one lower bound `c ‖v‖²`, `c > 0`, the integral `∫ G exp(−½ q_{K(x)}) dv` is continuous in
`x`.
(ii) With `M = Σ_{i,j} |Δ_ij|`, for every `j`,
`|G(v) · (−½ q_Δ(v))^j| ≤ B (M/2)^j (1 + ‖v‖²)^{k+j}`. If `c ‖v‖² ≤ q_{H + tΔ}(v)` for the `t` of
a ball around `t₀`, with `c > 0`, then for every `j`

    d/dt ∫ G · (−½ q_Δ)^j · exp(−½ q_{H + tΔ}) dv  =  ∫ G · (−½ q_Δ)^{j+1} · exp(−½ q_{H + t₀Δ}) dv     at t = t₀ .

The integral has derivatives of every order along the line, each one the integral with the next
power of `−½ q_Δ`.
(iii) The identities (ii), (iii) and (v) of the preceding block hold for such a `G`, and for a
measurable product `G₁ G₂` of polynomial growth. The integrand
`G₁ G₂ · ( Σ_{u ∈ U, w ∈ Uᶜ} v_u Δ_uw v_w )` of the term of the coupled pairs is measurable and
at most `B (M/2) (1 + ‖v‖²)^{k+1}` in absolute value.

**Proven** (`quadFormMat_scaleCross`, `coercive_scaleCross`, `coercive_pinchId`,
`act_bound_and_continuous`, `peeling_identity`, `partFn_peel_at`, `polymerAct_singleton`,
`partFn_cluster_expansion`). The step is carried to every depth, and what it gives is the
hypothesis of the cluster identity (ii) of the first block of this part. Let a map `blk` send
every coordinate to its block, the blocks forming a finite ordered set. Give every block `b` a
measurable function `g_b` of polynomial growth of the coordinates of `b` (`BlockFactors`). Let
`H` be a symmetric matrix with `c ‖v‖² ≤ q_H(v)`, `0 < c ≤ 1`, and entries of absolute value at
most `Λ`, `Λ ≥ 1` (`Adm`). For a set `T` of blocks let `H_T` be `H` on the coordinates of `T`
and the identity on the others (`pinchId`), and put

    Z(T)  =  ∫ ( Π_{b ∈ T} g_b(v) ) · exp(−½ q_{H_T}(v)) dv  /  ∫ exp(−½ ‖v‖²) dv        (`partFn`),

so that `Z(∅) = 1`.
(i) *The scale of the entries between a set and its complement.* For a set `U` of coordinates
and a number `t`, let `K^{U,t}` keep the entries of `K` between two coordinates on one side of
`U` and multiply by `t` the entries between the two sides (`scaleCross`). Then

    q_{K^{U,t}}  =  (1 − t) · q_{K^{U,0}} + t · q_K ,

and `q_{K^{U,0}}(v)` is `q_K` at `v` with its coordinates outside `U` set to zero plus `q_K` at
`v` with its coordinates in `U` set to zero. So for `0 ≤ t ≤ 1` a lower bound `c ‖v‖²` of `q_K`
is a lower bound of `q_{K^{U,t}}`, and for `c ≤ 1` it is a lower bound of the form of the matrix
that is `K` on `U` and the identity outside. The lower bound is kept along the whole expansion
by convexity of the form in `t`.
(ii) *The activity.* `act(n, X, F, K, Y)` is defined by recursion on `n`. For `n = 0` or
`Y = ∅` it is `∫ F exp(−½ q_{K_X}) dv / ∫ exp(−½ ‖v‖²) dv` (`stopVal`). Otherwise it is

    Σ_{b ∈ Y} Σ_{u} Σ_{w} ( −K_uw ) · ∫₀¹ act( n − 1, X ∪ {b}, F · v_u v_w · g_b, K^{X,t}, Y ∖ {b} ) dt ,

`u` running over the coordinates of the blocks of the cluster `X`, `w` over the coordinates of
the block `b`, and `K^{X,t}` the matrix of (i) for the coordinates of `X`. Each link from the
cluster to a new block contributes the entry `−K_uw`, the factor `v_u v_w g_b` under the
integral, and an integral over the scale of the entries between the cluster and the rest. For
every `n`, `X`, `Y` and every measurable `F` of polynomial growth, the activity is bounded on
the matrices `K` with the bounds of `Adm`, and continuous along every continuous path
`t ↦ K(t)` of them; the integrals over `t` are integrals of continuous functions.
(iii) *The identity at every depth.* Let `X` and `R` be disjoint sets of blocks, `R` of at most
`n` blocks, `F` a measurable function of polynomial growth of the coordinates of `X`, and `K` a
matrix with the bounds of `Adm` that equals `H_R` at every pair of coordinates outside `X` and
has no entry between a coordinate of `X` and a coordinate outside `X ∪ R`. Then

    ∫ F · ( Π_{b ∈ R} g_b ) · exp(−½ q_K) dv  /  ∫ exp(−½ ‖v‖²) dv  =  Σ_{Y ⊆ R} act(n, X, F, K, Y) · Z(R ∖ Y) .

(iv) *The partition function from its least block.* The activity of a cluster `X`
(`polymerAct`) is `act` at the least block `v₀` of `X`, with `F = g_{v₀}`, the matrix `H_X`,
`Y = X ∖ {v₀}`, and `n` the number of all blocks. For a set `T` of blocks with least block `v₀`,

    Z(T)  =  Σ_{X ⊆ T, v₀ ∈ X} polymerAct(X) · Z(T ∖ X) ,

and `polymerAct({b}) = Z({b})`.
(v) *The cluster expansion.* For every set `S` of blocks with `Z({b}) > 0` for each `b` of `S`,

    Z(S)  =  Σ over the partitions P of S of  Π_{X ∈ P} polymerAct(X) ,

    Z(S) / Π_{b ∈ S} Z({b})  =  Σ over families of pairwise disjoint X ⊆ S with |X| ≥ 2 of  Π_X ( polymerAct(X) / Π_{b ∈ X} Z({b}) ) .

These are the two conclusions of the cluster identity of the first block, whose hypotheses are
`Z(∅) = 1`, the identity (iv), the value at one block, and the positivity. For the Gaussian
integrals of this section the activities are the iterated integrals of (ii), and the expansion
holds under the bounds on `H`, the growth of the `g_b`, and `Z({b}) > 0`.

**Proven** (`abs_stopVal_le_of_blockDom`, `blockDom_pairFactor`, `superR_insert_link`,
`sum_mul_linkInt`, `scaleCross_bounds`, `sum_abs_act_succ_le`, `sum_pow_card_mul_abs_act_le`,
`sum_pow_card_mul_abs_act_le_superR`, `sum_pow_card_mul_abs_act_root_le`,
`sum_pow_card_mul_abs_polymerAct_le`). The activities are bounded, summed over all the clusters
grown from one cluster, by a quantity that holds no count of the blocks. For a block `a` write
`‖v_a‖²` for the sum of the squares of the coordinates of `a` (`bsq`) and `d_a` for the number
of those coordinates. Let the factors satisfy `|g_b(v)| ≤ B_b (1 + ‖v_b‖²)^{k_b}`, and put

    C_a(n)  =  n! · (4/c)ⁿ · e^{c/4} · (2/c)^{d_a/2}        (`blockC`),        C_a(n + 1)  =  (4/c)(n + 1) · C_a(n) .

(i) *The value at which the expansion stops.* If `|F(v)| ≤ β Π_{a ∈ X} (1 + ‖v_a‖²)^{m_a}`
(`BlockDom`) and `K` has the bounds of `Adm`, then

    | ∫ F exp(−½ q_{K_X}) dv  /  ∫ exp(−½ ‖v‖²) dv |  ≤  β · Π_{a ∈ X} C_a(m_a) .

The form of `K_X` is at least `c` times the square norm of the coordinates of `X` plus the
square norm of the others. On each block of `X`, half of the decay pays for the power, by
`(1 + s)ⁿ e^{−(c/2)s} ≤ n! (4/c)ⁿ e^{c/4} e^{−(c/4)s}`. What is left is a product of functions
of the single coordinates, with the rate `c/4` on `X` and `1/2` outside, and its integral
divided by the normalisation is `(2/c)^{1/2}` to the number of the coordinates of `X`
(`integral_exp_neg_diag`, `gauss_ratio_eq`).
(ii) *A link.* If `F` is bounded on `X` with the exponents `m` and the constant `β`, then the
factor `F · v_u v_w · g_b` of a link from a coordinate `u` of the block `a` of `X` to a
coordinate `w` of a new block `b` is bounded on `X ∪ {b}` with the constant `β B_b`, the
exponent `m_a + 1` at `a`, the exponent `k_b + 1` at `b` and the exponents `m` at the other
blocks, since `|v_u| ≤ 1 + ‖v_a‖²` and `|v_w| ≤ 1 + ‖v_b‖²`.
(iii) *The bound of a cluster.* For `0 < μ < 1`, scales `0 ≤ τ_a ≤ 1` and exponents `m` put

    R(X, m, τ)  =  Π_{a ∈ X} C_a(m_a) · (1 − μ τ_a)^{−(m_a + 1)}        (`superR`),

so that `R(X, m, 0) = Π_{a ∈ X} C_a(m_a)`. After a link that leaves the block `a` at the scale
`t`, with the scale `1` at the new block `b`,

    R(X ∪ {b}, m′, τ′)  =  C_b(k_b + 1) (1 − μ)^{−(k_b + 2)} · (4/c)(m_a + 1)(1 − μ t τ_a)^{−1} · R(X, m, tτ) ,

and `d/dt R(X, m, tτ) = R(X, m, tτ) · Σ_{a ∈ X} (m_a + 1) μ τ_a (1 − μ t τ_a)^{−1}`. So

    Σ_{a ∈ X} μ τ_a · ∫₀¹ (m_a + 1)(1 − μ t τ_a)^{−1} R(X, m, tτ) dt  =  R(X, m, τ) − R(X, m, 0) .

The sum over the block that a link leaves, which grows with the cluster, is the derivative of
the bound in the scale, and the integral over the scale in the definition of the activity
turns it into a difference.
(iv) *The sum over the clusters grown from one cluster.* Let `J` be a matrix with nonnegative
entries and, with `b(w)` the block of the coordinate `w`, let for every block `a`

    Σ_{u in a} Σ_w J_uw · B_{b(w)} · C_{b(w)}(k_{b(w)} + 1) · (1 − μ)^{−(k_{b(w)} + 2)}  ≤  D        (`linkWt`).

Let `x ≥ 0` with `x (4/c) D ≤ μ`. Let `X` be a cluster, `W` a set of at most `n` blocks
disjoint from `X`, `F` measurable, of polynomial growth and bounded on `X` with the exponents
`m` and the constant `β`, and `K` a matrix with the bounds of `Adm` such that
`|K_uw| ≤ τ_{b(u)} J_uw` for `u` in `X` and `w` outside `X`, and `|K_uw| ≤ J_uw` for `u`, `w`
in two different blocks outside `X`. Then

    Σ_{Y ⊆ W} x^{|Y|} · | act(n, X, F, K, Y) |
        ≤  | stopVal(X, F, K) | + β · ( x (4/c) D / μ ) · ( R(X, m, τ) − R(X, m, 0) )  ≤  β · R(X, m, τ) .

The proof is by induction on `n`. The recursion of the activity, summed over `Y`, gives the
value at which the expansion stops plus, for each link `(b, u, w)`, `|K_uw| · x` times the
integral over the scale of the same sum for the cluster `X ∪ {b}`, the set `W ∖ {b}` and the
matrix `K^{X,t}` (`sum_abs_act_succ_le`). The two bounds on the entries hold for `K^{X,t}` and
the cluster `X ∪ {b}` with the scales `tτ` on `X` and `1` at `b` (`scaleCross_bounds`). The
induction hypothesis with (i), (ii) and the first formula of (iii) bounds the integrand; the
row sums bound the sum over `b` and `w`; and the sum over the block of `u` is the last formula
of (iii).
(v) *The clusters grown from one block.* For a matrix `H` with the bounds of `Adm` take
`J_uw = |H_uw|` for `u`, `w` in different blocks and `J_uw = 0` otherwise (`offBlock`). Then
for a block `b₀` and a set `W` of at most `n` blocks without `b₀`

    Σ_{Y ⊆ W} x^{|Y|} · | act(n, {b₀}, g_{b₀}, H, Y) |
        ≤  | Z({b₀}) | + B_{b₀} · ( x (4/c) D / μ ) · C_{b₀}(k_{b₀}) · ( (1 − μ)^{−(k_{b₀} + 1)} − 1 ) ,

and for a set `W` of blocks greater than `b₀` the same bound holds for
`Σ_{Y ⊆ W} x^{|Y|} |polymerAct({b₀} ∪ Y)|`. The right side does not depend on `W` or on the
number of the blocks; the couplings between the blocks enter it through `D`.

**Proven** (`eq_of_sum_bkarPartitions_eq`, `partFn_peel_root`, `polymerAct_eq_rootAct`,
`sum_nonempty_pow_card_mul_abs_act_root_le`, `pinned_sum_kpAct_le`, `kpMajorant_kpAct_le`). The
activity of a cluster is the same from whichever of its blocks it is grown, and the sum of the
activities of the clusters through one block satisfies the hypothesis of the criterion (iii) of
the first block of this part.
(i) *Uniqueness.* Let `A`, `A′` be two functions of the sets of blocks such that, for every
subset `T` of `S`, the sums over the partitions `P` of `T` of `Π_{X ∈ P} A(X)` and of
`Π_{X ∈ P} A′(X)` agree. Then `A = A′` on every nonempty subset of `S`: the partition of `T`
into one part gives `A(T)`, and the parts of every other partition are proper subsets of `T`.
(ii) *The partition function from any of its blocks.* For a set `T` of blocks and any block
`r` of `T`, with `n` the number of all blocks,

    Z(T)  =  Σ_{X ⊆ T, r ∈ X} A_r(X) · Z(T ∖ X) ,        A_r(X)  =  act(n, {r}, g_r, H, X ∖ {r})        (`rootAct`),

by the identity at every depth (`peeling_identity`) at the cluster `{r}`.
(iii) *The block from which a cluster is grown.* If `Z({b}) > 0` for the blocks `b` of `X`,
then `polymerAct(X) = A_r(X)` for every block `r` of `X`. The function that is `A_r` on the
sets that hold `r` and `polymerAct` on the others satisfies the hypotheses of the cluster
identity, by (ii) at the sets that hold `r` and by the identity at the least block at the
others; so its sums over the partitions are the partition functions, as are those of
`polymerAct`, and (i) applies.
(iv) *The sum through one block.* Put `K(X) = polymerAct(X) / Π_{b ∈ X} Z({b})` (`kpAct`). Let
`z > 0` with `Z({b}) ≥ z` for every block `b`, let `a` be a real number, let the row sums of
(iv) of the preceding block for `J = offBlock` be at most `D`, and let
`(e^a / z)(4/c) D ≤ μ < 1`. Then for every block `b`

    Σ_{X ∋ b, |X| ≥ 2} | K(X) | · e^{a |X|}
        ≤  (e^a / z) · B_b · ( (e^a / z)(4/c) D / μ ) · C_b(k_b) · ( (1 − μ)^{−(k_b + 1)} − 1 ) .

By (iii) every cluster through `b` is grown from `b`; `Π_{b′ ∈ X} Z({b′}) ≥ z^{|X|}`; and (v)
of the preceding block applies with `x = e^a / z` and `W` the set of all blocks but `b`.
(v) *The majorant.* If moreover `a ≥ 0` and the right side of (iv) is at most `a` for every
block `b`, then at every depth `k` and every cluster `X₀` the majorant of the criterion (iii)
of the first block of this part, for the weights `K`, is at most `|K(X₀)| · e^{a |X₀|}`
(`kpMajorant_kpAct_le`). The hypothesis of that criterion holds for the activities of the
Gaussian weight whenever the row sums `D` of the couplings between the blocks satisfy the two
inequalities, and neither inequality involves the number of the blocks. Together,
`partFn_cluster_expansion`, `pinned_sum_kpAct_le`, `kpMajorant_kpAct_le`, and
`bkar_pinned_kp_depth_bound_volume_independent` close the volume-free cluster-expansion chain
from any Gaussian block weight whose off-block coupling row sum `D` (`linkWt` at `J = offBlock`)
and single-block floor `Z({b}) ≥ z` satisfy `(e^a / z)(4/c) D ≤ μ < 1` and the bound of (iv) at
most `a`. These are statements on a Gaussian weight with block factors on a finite index set,
and on a gas of polymers on a finite set; the Wilson block step of 5.13(l) stands in none of
them, as a hypothesis or as a conclusion.

**Proven** (`ratio_bounds_of_pinned_sum`, `exp_bounds_of_pinned_sum`,
`partFn_eq_single_mul_add_sum`, `partRatio_rec`, `partRatio_bounds`,
`partFn_pos_and_exp_bounds`, `partFn_one_block_bounds`). Under the two inequalities of (iv) and
(v) of the preceding block the partition function of every set of blocks is positive and lies
within a factor `e^{±a}` for each block of the product of the partition functions of the single
blocks.
(i) *A recursion with a pinned sum.* Let `ζ`, `K` be real functions of the sets of blocks of a
finite type and `a ≥ 0`, with `ζ(∅) = 1`, with

    ζ(T)  =  ζ(T ∖ {b}) + Σ_{X ⊆ T, b ∈ X, |X| ≥ 2} K(X) · ζ(T ∖ X)        for every block b of every T ,

and with `Σ_{X ∋ b, |X| ≥ 2} |K(X)| e^{a |X|} ≤ a` for every block `b`. Then for every `T`

    ζ(T) > 0 ,      e^{−a} ζ(T ∖ {b})  ≤  ζ(T)  ≤  e^{a} ζ(T ∖ {b})   (b ∈ T) ,      e^{−a |T|}  ≤  ζ(T)  ≤  e^{a |T|} .

The proof is an induction on the number of the blocks of `T`. The lower bounds for the sets of
at most `n` blocks give `ζ(U ∖ Y) ≤ e^{a |Y|} ζ(U)` for `Y ⊆ U` and `|U| ≤ n`, one block of `Y`
at a time. With `U = T ∖ {b}` and `Y = X ∖ {b}`, each term of the sum is at most
`e^{−a} ζ(T ∖ {b}) · |K(X)| e^{a |X|}` in absolute value, so the sum is at most
`a e^{−a} ζ(T ∖ {b})`; and `a e^{−a} ≤ 1 − e^{−a}`, `1 + a e^{−a} ≤ e^{a}`.
(ii) *The recursion of the partition functions.* If `Z({b}) > 0` for every block, then for
every block `b` of `T`

    Z(T)  =  Z({b}) · Z(T ∖ {b}) + Σ_{X ⊆ T, b ∈ X, |X| ≥ 2} polymerAct(X) · Z(T ∖ X) ,

by (ii) and (iii) of the preceding block with the term of the cluster `{b}` set apart. So
`ζ(T) = Z(T) / Π_{b ∈ T} Z({b})` (`partRatio`) and `K = kpAct` satisfy the recursion of (i).
(iii) *The bounds.* With the hypotheses of (iv) and (v) of the preceding block, for every set
`T` of blocks and every block `b` of `T`,

    Z(T) > 0 ,        e^{−a |T|} Π_{b′ ∈ T} Z({b′})  ≤  Z(T)  ≤  e^{a |T|} Π_{b′ ∈ T} Z({b′}) ,
    e^{−a} Z({b}) Z(T ∖ {b})  ≤  Z(T)  ≤  e^{a} Z({b}) Z(T ∖ {b}) .

The logarithm of the partition function of the coupled blocks differs from the sum of the
logarithms of the partition functions of the single blocks by at most `a` for each block, for
every number of blocks.

**Proven** (`sum_mob_powerset`, `mob_eq_of_sum_powerset`, `mob_congr`, `mob_restrict`, `mob_mul`,
`mob_eq_zero_of_additive_split`, `mob_image`, `Dom.abs_le`, `Dom.sum`, `Dom.mul`, `Dom.smul`,
`Dom.of_hasSum`, `Dom.inv_one_add`, `Dom.log_one_add`). The coefficients of a function of the
finite sets of blocks, and the relation by which the coefficients of one function bound those
of another.
(i) *The coefficients.* For a real function `F` of the finite sets of blocks put

    F̂(X)  =  Σ_{Y ⊆ X} (−1)^{|X ∖ Y|} F(Y)        (`mob`).

Then `F(S) = Σ_{X ⊆ S} F̂(X)` for every `S`, and `F̂` is the only function with this property.
`F̂(X)` is a function of the values of `F` on the subsets of `X`; the coefficients of
`S ↦ F(S ∩ A)` are those of `F` at the subsets of `A` and zero at the other sets; and

    (F · G)^(W)  =  Σ_{X ∪ Y = W} F̂(X) · Ĝ(Y) .

If `X` is the union of two nonempty disjoint sets `X₁`, `X₂` and `F(Y) = F(Y ∩ X₁) + F(Y ∩ X₂)`
on the subsets of `X`, then `F̂(X) = 0`. If `f` is an injective map of the blocks and
`F′(f(Y)) = F(Y)` on the subsets of `X`, then the coefficient of `F′` at `f(X)` is `F̂(X)`.
(ii) *Domination.* For `λ ≥ 1` write `G ≪ F` when `|Ĝ(X)| λ^{|X|} ≤ F̂(X)` at every `X` (`Dom`).
Then `|G(S)| ≤ F(S)` at every set, and the relation passes to sums, to products, to powers, and
to multiples `c G ≪ d F` with `|c| ≤ d`; for the product, `λ^{|X ∪ Y|} ≤ λ^{|X|} λ^{|Y|}`.
(iii) *Power series.* If `v ≪ u`, `|c_n| ≤ d_n`, and the series `Σ_n c_n v(S)^{e_n}`,
`Σ_n d_n u(S)^{e_n}` converge at every set `S` to `P(S)`, `Q(S)`, then `P ≪ Q`: a coefficient is
a finite combination of values, so the bound of the partial sums passes to the limit. In
particular, when `v ≪ u` and `u < 1` at every set,

    1 / (1 + v)  ≪  1 / (1 − u) ,        log(1 + v)  ≪  −log(1 − u) .

**Proven** (`PinnedRec.ratioFn_eq`, `quotFn_insert`, `quotFn_singleton`, `dom_single`,
`dom_log_ratio`, `sum_conn_powerset`, `sum_conn_filter_mem`, `conn_image`,
`conn_eq_zero_of_mul_split`, `abs_conn_mul_pow_le`, `sum_abs_conn_le`). The connected
coefficients of the logarithm of a recursion with a pinned sum are bounded by those of a second
recursion whose activities have the opposite sign.
(i) *The connected coefficients.* Let `ζ`, `K` satisfy the recursion with the pinned sum of
`ratio_bounds_of_pinned_sum` at an exponent `a` (`PinnedRec ζ K a`), and let `Φ` be the
coefficients of `log ζ` (`conn`). Then

    log ζ(S)  =  Σ_{X ⊆ S} Φ(X) ,        Σ_{X ⊆ S, b ∈ X} Φ(X)  =  log ζ(S) − log ζ(S ∖ {b}) .

`Φ(X)` is a function of the values of `ζ` on the subsets of `X`. It is carried by an injective
map of the blocks that carries those values, and `Φ(X) = 0` when `X` is the union of two
nonempty disjoint sets `X₁`, `X₂` with `ζ > 0` and `ζ(Y) = ζ(Y ∩ X₁) ζ(Y ∩ X₂)` on the subsets
of `X`.
(ii) *The ratio as a function of the environment.* Put `q(Y, A, S) = ζ(S ∩ A) / ζ((S ∩ A) ∪ Y)`
for `Y ⊆ S` and `q(Y, A, S) = 0` otherwise (`quotFn`). For `b ∉ A` and every `S`,

    ζ((S ∩ A) ∪ {b}) / ζ(S ∩ A)  =  1 + Σ_{∅ ≠ Y ⊆ A} K(Y ∪ {b}) · q(Y, A ∖ Y, S) ,
    q(Y ∪ {y}, A, S)  =  q({y}, A, S) · q(Y, A ∪ {y}, S) .

(iii) *The second pair.* Let `ζ⁻`, `K⁻` satisfy the recursion with the pinned sum at an exponent
`a⁻`, let `λ ≥ 1`, and let `|K(X)| λ^{|X| − 1} ≤ −K⁻(X)` for every `X`. Then for every `b ∉ A`,
as functions of `S`,

    q({b}, A, ·)  ≪  λ · q⁻({b}, A, ·) ,
    1_{b ∈ S} · log( ζ((S ∩ A) ∪ {b}) / ζ(S ∩ A) )  ≪  λ · 1_{b ∈ S} · ( −log( ζ⁻((S ∩ A) ∪ {b}) / ζ⁻(S ∩ A) ) ) .

The proof is an induction on the number of the blocks of `A`: the two displays of (ii) for both
pairs, the domination of sums and products, and the two series of (iii) of the preceding
statement, where `u = 1 − ζ⁻((S ∩ A) ∪ {b}) / ζ⁻(S ∩ A) < 1` because the ratios of `ζ⁻` are at
least `e^{−a⁻}`.
(iv) *The bound.* With `Φ⁻` the connected coefficients of `ζ⁻`: for every nonempty `X`, and for
every block `b` of every set `S`,

    |Φ(X)| λ^{|X|}  ≤  λ · ( −Φ⁻(X) ) ,        Σ_{X ⊆ S, b ∈ X} |Φ(X)| λ^{|X|}  ≤  λ a⁻ .

The first follows from (iii) at `A` the set of all blocks but `b`, where the function on the
left is `log ζ(S) − log ζ(S ∖ {b})` and its coefficient at a set `X` that holds `b` is `Φ(X)`.
The second sums the first by the second display of (i) for `ζ⁻`, whose right side taken with
the opposite sign, `log ζ⁻(S ∖ {b}) − log ζ⁻(S)`, is at most `a⁻`.

**Proven** (`polymerZ_clique_removal`, `polymerZ_clustersIn_rec`, `hcZ_empty`, `hcZ_rec`,
`eq_hcZ_of_rec`, `sum_abs_conn_mul_pow_le`, `sum_abs_conn_card_ge_le`,
`partFn_connected_expansion`). The second pair exists for every choice of activities, and the
connected expansion of the logarithm of the partition function of the coupled blocks follows,
with the sums of its coefficients through one block bounded with no count of the blocks.
(i) *The gas of clusters.* In the total `Ξ` of 3.8, a set `B` of pieces of `Λ` that exclude one
another pairwise is taken out together:

    Ξ(Λ)  =  Ξ(Λ ∖ B) + Σ_{γ ∈ B} z(γ) · Ξ( Λ without the pieces that γ excludes ) .

Take for pieces the sets of at least two blocks, two of which exclude one another when they are
equal or meet, so that the families that enter the total are the families of pairwise disjoint
subsets of at least two blocks, and let `Ξ_K(T)` be the real part of the total of the pieces
inside `T` with the real activities `K` (`hcZ`). The pieces through one block exclude one
another pairwise, so `Ξ_K(∅) = 1` and `Ξ_K` satisfies the recursion at every block of every
set; and every function `ζ` with `ζ(∅) = 1` and that recursion is `Ξ_K`.
(ii) *The bound from the activities alone.* Let `ζ(∅) = 1`, let `ζ` satisfy the recursion with
the activities `K` at every block, let `λ ≥ 1`, `a⁻ ≥ 0`, and

    Σ_{X ∋ b, |X| ≥ 2} |K(X)| λ^{|X| − 1} e^{a⁻ |X|}  ≤  a⁻        for every block b.

Then for every set `S`, every block `b` of `S` and every `n`,

    Σ_{X ⊆ S, b ∈ X} |Φ(X)| λ^{|X|}  ≤  λ a⁻ ,        Σ_{X ⊆ S, b ∈ X, |X| ≥ n} |Φ(X)|  ≤  λ a⁻ / λⁿ .

The second pair of (iii) of the preceding statement is `Ξ` with the activities
`−|K(X)| λ^{|X| − 1}`.
(iii) *The coupled blocks of the Gaussian weight.* Let the hypotheses of `pinned_sum_kpAct_le`
hold at the exponent `a⁻ + log λ`, with `λ ≥ 1`, `a⁻ ≥ 0`, and let the right side of its display
be at most `a⁻` for every block. Then for every set `T` of blocks

    log Z(T)  =  Σ_{b ∈ T} log Z({b}) + Σ_{X ⊆ T} Φ(X) ,

with `Φ` the connected coefficients of `Z(T) / Π_{b ∈ T} Z({b})` (`partRatio`), and the two
bounds of (ii) hold for `Φ`.

**Proven** (`sum_le_sum_through_blocks`, `sum_abs_card_ge_le`, `log_sub_two_mul_log_eq`,
`abs_log_sub_two_mul_log_le`). The comparison of a system with its double, from the connected
coefficients.
(i) *The difference of the logarithms.* Let `ζ_h`, `ζ_f` be functions of the sets of blocks of
two finite types, with connected coefficients `Φ_h`, `Φ_f`; let `π` map the blocks of the second
type to those of the first; and let `G` be a family of sets of the second type with
`Φ_f(Y) = Φ_h(π(Y))` for every `Y` of `G`. With `n(X)` the number of the sets of `G` whose image
is `X`, and `V_h`, `V_f` the sets of all the blocks,

    log ζ_f(V_f) − 2 log ζ_h(V_h)  =  Σ_{Y ∉ G} Φ_f(Y) + Σ_X ( n(X) − 2 ) · Φ_h(X) .

(ii) *The bound.* Let `n₀ ≥ 1`. Let every set `X` of the first type have `Φ_h(X) = 0`, or
`n(X) = 2`, or at least `n₀` blocks and `n(X) ≤ 2`; let every set `Y` outside `G` have
`Φ_f(Y) = 0` or at least `n₀` blocks; and let the sums of `|Φ_h|` and of `|Φ_f|` over the sets of
at least `n₀` blocks through one block be at most `ε_h` and `ε_f`. Then

    | log ζ_f(V_f) − 2 log ζ_h(V_h) |  ≤  |V_f| · ε_f + 2 |V_h| · ε_h :

a sum of nonnegative terms over nonempty sets is at most the sum, over the blocks, of the sums
over the sets through the block. With (ii) of the preceding statement, `ε = λ a⁻ / λ^{n₀}` for
each of the two systems.

**Proven** (`partFn_union_of_uncoupled`, `partRatio_union_of_uncoupled`,
`conn_partRatio_eq_zero_of_uncoupled`). For the Gaussian weight, the partition function of two
sets of blocks with no entry of the form between their coordinates is a product, and the
connected coefficient of their union is zero.
(i) *The product.* Let `Y₁`, `Y₂` be disjoint sets of blocks with `H_uw = H_wu = 0` for every
coordinate `u` of a block of `Y₁` and every coordinate `w` of a block of `Y₂`. Then

    Z(Y₁ ∪ Y₂)  =  Z(Y₁) · Z(Y₂) ,

and the same holds for the ratio `Z(T) / Π_{b ∈ T} Z({b})`: the matrix on the blocks of
`Y₁ ∪ Y₂` has no entry between the coordinates of `Y₁` and the others, and the integral of the
product of a function of the one and a function of the others against its weight is the product
of the two integrals (`integral_gaussWeight_fullSpace_split`).
(ii) *The coefficient.* If `X` is the union of two nonempty disjoint sets of blocks with no
entry of the form between their coordinates, and the ratio is positive on the subsets of `X`,
then `Φ(X) = 0`.

**Proven** (`quadFormMat_copyMat`, `integral_copyMat`, `gaussNorm_copy`, `partFn_image_of_copy`,
`conn_partRatio_image_of_copy`, `abs_log_partFn_sub_two_mul_log_partFn_le`). The partition
functions and the connected coefficients of the blocks of a Gaussian weight are carried to one
of two copies of the coordinates.
(i) *Two copies of the coordinates.* Let the coordinates `I′` be two copies of the coordinates
`I` (`e : I ⊕ I ≃ I′`), write `w₀`, `w₁` for the parts of a vector `w` on the two copies, and
let `K ⊕ 1` be the matrix that is `K` on the first copy and the identity on the second, with no
entry between them (`copyMat`). Then for every function `F` of the vectors on `I`

    q_{K ⊕ 1}(w)  =  q_K(w₀) + |w₁|² ,        ∫ F(w₀) e^{−q_{K ⊕ 1}(w)/2} dw  =  ( ∫ F(v) e^{−q_K(v)/2} dv ) · N_I ,

with `N_I` the integral of `e^{−|v|²/2}` over the vectors on `I` (`gaussNorm`); and
`N_{I′} = N_I²`.
(ii) *The blocks.* Let `s` be an injective map of the blocks of a system on `I` to the blocks of
a system on `I′`, and `Y` a set of blocks of the first system. If the block of every coordinate
of the first copy is the image under `s` of its block, the blocks of the coordinates of the
second copy lie outside `s(Y)`, `g′_{s(b)}(w) = g_b(w₀)` for the blocks `b` of `Y`, and the
entries of the form `H′` between the coordinates of the first copy in the blocks of `Y` are
those of `H`, then

    Z′(s(Y))  =  Z(Y) ;

and under the same hypotheses on a set `X`, the connected coefficient of the ratio of the
second system at `s(X)` is that of the first system at `X`.
(iii) *Two systems.* Let the partition functions of all the blocks and of every single block of
two systems `h` and `f` be positive, and let the sum of `log Z_f({b})` over the blocks of `f` be
twice the sum of `log Z_h({b})` over the blocks of `h`. If the ratios of the two systems satisfy
the hypotheses of `abs_log_sub_two_mul_log_le` with the bounds `ε_h`, `ε_f`, then

    | log Z_f(V_f) − 2 log Z_h(V_h) |  ≤  |V_f| ε_f + 2 |V_h| ε_h .

**Proven** (`SlabCover`, `inDom_add_iff`, `SlabCover.eq_of_inDom`,
`SlabCover.eq_liftIn_or_eq_image_tau`, `SlabCover.card_filter_image_eq_two`,
`SlabCover.card_filter_image`, `mem_windowSets_of_linked`,
`card_ge_of_linked_of_notMem_windowSets`, `exists_copyEquiv`). A double cover with slabs: the
sets inside one window, the two lifts of a linked set, and the linked sets outside the windows.
*The cover.* The blocks `F` of the cover lie over the blocks `B` of the base by a map `π` onto
`B`; a map `τ` of `F` with `π ∘ τ = π` exchanges the two blocks over a block of the base, and two
blocks with one image are equal or exchanged by `τ`. Every block `v` of the cover lies in a slab
`σ(v)`, a residue modulo `2n`, and every block `x` of the base in a slab `σ_B(x)`, a residue
modulo `n`, with `σ(τ v) = σ(v) + n` and `σ_B(π v)` the residue of `σ(v)` modulo `n`
(`SlabCover`). A *window* is the `n − 1` slabs after a slab; `W` is the family of the sets of
blocks of the cover inside one window (`windowSets`). A set of blocks is *linked* by a relation
when no proper nonempty part of it is unrelated to the rest (`Linked`).
(i) *One sheet.* For `n > 0`, of a slab and the slab `n` further on exactly one lies among the
`n` slabs from a slab `c` on, and `π` is injective on the blocks in those `n` slabs.
(ii) *The two lifts.* Let `n > 0` and let related blocks of the base lie in equal or
neighbouring slabs. A nonempty linked set `X` of blocks of the base that misses a slab is the
image under `π` of exactly two sets of `W`,

    #{ Y ∈ W : π(Y) = X }  =  2 ,

the blocks over `X` in the window after a slab over the missed one and their image under `τ`.
A set of blocks of the base that meets every slab holds at least `n` blocks and is the image of
no set of `W`.
(iii) *Outside the windows.* Let `n > 0` and let related blocks of the cover lie in equal or
neighbouring slabs. A linked set of fewer than `n` blocks of the cover lies inside one window:
the set misses a slab, and the blocks within the distance `j` of the nearest block after that
slab are all of the set or more than `j` blocks. So a linked set outside `W` holds at least `n`
blocks.
(iv) *Two copies.* If a property `D` of the points of a cover holds at exactly one of `v`, `τ v`
for every `v`, the cover is two copies of its base, `e : B ⊕ B ≃ F`: the first copy is the set
where `D` holds, and the second copy is its image under `τ`.

**Proven** (`linked_of_conn_partRatio_ne_zero`, `CoordCover`, `exists_copies`,
`partFn_and_conn_of_window`, `abs_log_partFn_cover_sub_two_mul_log_partFn_base_le`,
`abs_log_partFn_cover_sub_two_mul_log_partFn_base_le_of_pinned_sums`). The logarithm of the
partition function of the Gaussian blocks of a double cover with slabs is twice that of the
blocks of its base, up to an amount that decreases geometrically in the number of the slabs.
*The two systems.* A system `h` of blocks `V_h` on the coordinates `I_h` and a system `f` of
blocks `V_f` on the coordinates `I_f`. The blocks of `f` are a double cover with slabs of the
blocks of `h`, by `π` and `τ`, and the coordinates of `f` lie over the coordinates of `h` by
maps `π_I`, `τ_I` that follow `π` and `τ` on the blocks (`CoordCover`). The factor of a block
`v` of `f` is the factor of `π v` at the vector that it reads: `g^f_v(w) = g^h_{π v}(w′)`
whenever `w′(π_I i) = w(i)` at the coordinates `i` of `v`. The entries of the form of `f`
between the coordinates of the blocks of one window are those of `h`,
`H^f_{ij} = H^h_{π_I i, π_I j}`, and an entry of either form between two blocks is zero unless
their slabs are equal or neighbours.
(i) *Linked sets.* Two blocks are coupled when an entry of the form between their coordinates
is not zero (`Coupled`). If the ratio of a system is positive on the subsets of `X` and
`Φ(X) ≠ 0`, then `X` is linked by the couplings.
(ii) *Inside one window.* For `n > 0` and a set `Y` of blocks of `f` inside one window,

    Z_f(Y)  =  Z_h(π(Y)) ,        Φ_f(Y)  =  Φ_h(π(Y)) .

(iii) *The comparison.* Let `n ≥ 2` and let the partition functions of all the sets of blocks
of the two systems be positive. If the sums of `|Φ_h|` and of `|Φ_f|` over the sets of at least
`n` blocks through one block are at most `ε_h` and `ε_f`, then

    | log Z_f(V_f) − 2 log Z_h(V_h) |  ≤  |V_f| ε_f + 2 |V_h| ε_h .

(iv) *From the pinned sums.* If each of the two systems satisfies the hypotheses of
`partFn_connected_expansion`, with the constants `λ_h`, `a_h` and `λ_f`, `a_f` in the places of
`λ`, `a⁻`, then

    | log Z_f(V_f) − 2 log Z_h(V_h) |  ≤  |V_f| λ_f a_f / λ_fⁿ + 2 |V_h| λ_h a_h / λ_hⁿ .

(v) *The torus.* The torus of `2n` slabs, `ℤ/2n × W`, with the reduction of the slab modulo `n`
for `π` and the shift by `n` slabs for `τ`, is a double cover with slabs of the torus
`ℤ/n × W` for every `n` and every set `W` of blocks of the other directions; and its
coordinates `ℤ/2n × J` lie over the coordinates `ℤ/n × J` of the base when the block of a
coordinate is its slab with a block of the other directions (`slabCover_torus`,
`coordCover_torus`).

**Proven** (`linked_of_conn_ne_zero`, `conn_of_window`, `abs_log_cover_sub_two_mul_log_base_le`,
`log_cover_sub_two_mul_log_base_eq`, `hcZ_congr`, `hcZ_image`,
`hcZ_union_of_no_cluster_across`, `hcZ_union_of_unrelated`,
`abs_log_hcZ_cover_sub_two_mul_log_hcZ_base_le`). The same comparison for every gas of clusters
on a double cover with slabs, with no Gaussian weight in its hypotheses.
(i) *Functions of the sets of blocks.* Let `n > 0`, let `ζ_h` and `ζ_f` be positive functions of
the sets of blocks of the base and of the cover, each a product over two disjoint sets with no
related blocks, with `ζ_h(∅) = 1` and `ζ_f(Y) = ζ_h(π(Y))` for the sets `Y` inside one window,
and let related blocks lie in equal or neighbouring slabs. Then a set at which the connected
coefficient of either function is not zero is linked, the coefficient of a set inside one
window is that of its image in the base, and, if the sums of the absolute values of the
coefficients of `ζ_h` and of `ζ_f` over the sets of at least `n` blocks through one block are at
most `ε_h` and `ε_f`,

    | log ζ_f(V_f) − 2 log ζ_h(V_h) |  ≤  |V_f| ε_f + 2 |V_h| ε_h .

With the same hypotheses on `ζ_h` and the equality inside every window, and with no bound on
the coefficients, the difference is the sum of the coefficients of the sets that do not fit
inside one window:

    log ζ_f(V_f) − 2 log ζ_h(V_h)  =  Σ_{Y outside W} Φ_f(Y) − 2 Σ_{X meets every slab} Φ_h(X) ,

so every set inside one window cancels against its image, whatever the number of its blocks.
(ii) *The gas of clusters.* The total `Ξ_K(T)` of the gas of clusters of `T` with the
activities `K` (`hcZ`) depends on the activities of the subsets of `T` only; for an injective
map `s` of the blocks, `Ξ_{K′}(s(T)) = Ξ_{K′ ∘ s}(T)`; and for two disjoint sets such that every
cluster that meets both has the activity zero,

    Ξ_K(X₁ ∪ X₂)  =  Ξ_K(X₁) · Ξ_K(X₂) ,

so the total is a product over two disjoint sets with no related blocks when the activities
vanish at the sets that are not linked.
(iii) *The comparison.* Let `n > 0`, let related blocks lie in equal or neighbouring slabs, let
the activities `K_h` of the base and `K_f` of the cover vanish at the sets that are not linked,
and let `K_f(Y) = K_h(π(Y))` for the sets `Y` inside one window. If at every block `b`

    Σ_{X ∋ b, |X| ≥ 2}  |K(X)| λ^{|X| − 1} e^{a |X|}  ≤  a

with `λ_h ≥ 1`, `a_h ≥ 0` for `K_h` and `λ_f ≥ 1`, `a_f ≥ 0` for `K_f`, then

    | log Ξ_{K_f}(V_f) − 2 log Ξ_{K_h}(V_h) |  ≤  |V_f| λ_f a_f / λ_fⁿ + 2 |V_h| λ_h a_h / λ_hⁿ .

**Proven** (`integral_mul_of_disjoint`, `LocalWeights.setZ_empty`, `LocalWeights.setZ_pos`,
`LocalWeights.setZ_union_of_unrelated`, `setZ_of_window`,
`log_integral_cover_sub_two_mul_log_integral_base_eq`,
`abs_log_integral_cover_sub_two_mul_log_integral_base_le`, `slabCover_links`,
`plaqCover_links`, `swapDefect4D_eq_sum_conn`, `abs_swapDefect4D_le`). The comparison of the two
boxes of the Wilson lattice is, at every coupling, a sum over the sets of links that do not fit
inside one window.
(i) *Local weights.* Let every coordinate of a finite set `ι` take its values in a space `E`
with one probability measure `ν`, and let every plaquette `p` of a finite set have a nonempty set
`supp p` of coordinates and a weight `w_p`, a positive bounded measurable function of the
coordinates of `supp p` (`LocalWeights`). The *total* of a set `T` of coordinates is

    Z(T)  =  ∫ Π_{p : supp p ⊆ T} w_p(U) dν^ι(U)        (`setZ`).

Then `Z(∅) = 1`, `Z(T) > 0`, `Z(ι)` is the integral of the product of all the weights, and

    Z(T₁ ∪ T₂)  =  Z(T₁) · Z(T₂)

for two disjoint sets such that no plaquette holds a coordinate of each: against the product
measure, the integral of the product of a measurable function of the coordinates of `S` and a
measurable function of the coordinates of a disjoint set `T` is the product of the integrals.
(ii) *The cover.* Let the coordinates `ι_f` of a second system be a double cover with slabs of
the coordinates `ι_h` of the first, `n > 0`, let its plaquettes lie over the plaquettes of the
first in the same way (`PlaqCover`), let the weight of a plaquette of the cover be the weight of
its image at the vector that it reads, and let the coordinates of one plaquette lie in equal or
neighbouring slabs. Then `Z_f(Y) = Z_h(π(Y))` for the sets `Y` inside one window, and with
`Φ_h`, `Φ_f` the connected coefficients of the totals,

    log ∫ Π_p w^f_p  −  2 log ∫ Π_q w^h_q  =  Σ_{Y outside W} Φ_f(Y) − 2 Σ_{X meets every slab} Φ_h(X) ;

the difference is at most `|ι_f| ε_f + 2 |ι_h| ε_h` in absolute value when the sums of `|Φ_h|`
and `|Φ_f|` over the sets of at least `n` coordinates through one coordinate are at most `ε_h`
and `ε_f`.
(iii) *The Wilson lattice.* For `L > 0` the links of the box `(2L, 2L, 2L, 2L)` are a double
cover with slabs of the links of the box `(L, 2L, 2L, 2L)`: `π` reduces the first coordinate of
the site of a link modulo `L`, `τ` shifts it by `L`, and the slab of a link is the first
coordinate of its site. The plaquettes follow, and the four links of a plaquette lie in equal or
neighbouring slabs. For a continuous `s` on the compact group, with the weights
`w_p(U) = exp(β s(U_p))` and the Haar probability measure on every link, the partition function
of a box is the total of all its links, and for every `β` and every `L > 0`

    A(β; L)  =  2 Σ_{X meets every slab} Φ^half(X) − Σ_{Y outside W} Φ^full(Y)        (`swapDefect4D_eq_sum_conn`),

with `Φ^half`, `Φ^full` the connected coefficients of the totals of the sets of links of the two
boxes at the coupling `max(β, 0)`: every set of links inside one window cancels against its
image, at every coupling. If the sums of `|Φ^half|` and `|Φ^full|` over the sets of at least `L`
links through one link are at most `ε_h` and `ε_f`, then

    | A(β; L) |  ≤  #links(2L, 2L, 2L, 2L) · ε_f + 2 · #links(L, 2L, 2L, 2L) · ε_h .

**Proven** (`total_rec`, `sum_activity_prodWt_mul_pow_le`, `setZ_eq_total`, `setZ_rec`,
`setZ_eq_hcZ`, `abs_activity_mayerWt_le`, `sum_abs_conn_setZ_card_ge_le`,
`abs_log_integral_cover_sub_two_mul_log_integral_base_le_of_near_one`,
`card_filter_mem_plaqLinks_le`, `abs_swapDefect4D_le_of_small_coupling`,
`abs_swapDefect4D_le_two_pow`, `swapDefect4D_le_one_eightieth_of_small_coupling`). Local weights
near one are a gas of clusters of plaquettes, the connected coefficients of their totals have
sums that fall geometrically in the size of the sets, and at small coupling the comparison of
the two boxes of the Wilson lattice is at most `64 L⁴ / 2^L`.
(i) *Clusters of plaquettes.* Let every plaquette have a support of at least two coordinates.
A *cluster* is a nonempty set `C` of plaquettes with no proper nonempty part whose supports are
disjoint from the supports of the rest (`Conn`), and `𝒞(X)` is the set of the clusters whose
supports have the union `X` (`clustersOf`). For a weight `φ` of the sets of plaquettes with
`φ(C ∪ Q′) = φ(C) φ(Q′)` whenever the supports of `C` are disjoint from the supports of `Q′`, put

    Z_φ(T)  =  Σ_{Q inside T} φ(Q) ,        K_φ(X)  =  Σ_{C ∈ 𝒞(X)} φ(C)        (`total`, `activity`),

the first sum over the sets `Q` of plaquettes with every support inside `T`. Then for every set
`T` of coordinates and every coordinate `b`

    Z_φ(T)  =  Z_φ(T ∖ {b})  +  Σ_{X ⊆ T, b ∈ X, |X| ≥ 2} K_φ(X) · Z_φ(T ∖ X)        (`total_rec`).

A set of plaquettes inside `T` that holds a plaquette through `b` is, in exactly one way, a
cluster whose supports hold `b` together with a set of plaquettes inside `T` minus the supports
of that cluster: the cluster is the least part of the set that holds its plaquettes through `b`
and every plaquette of the set whose support meets its supports (`comp`, `conn_comp`,
`comp_union`).
(ii) *The sum of the activities through one coordinate.* For numbers `x_p ≥ 0` and the weight
`φ(Q) = Π_{p ∈ Q} x_p` the totals are products, `Z(T) = Π_{p inside T} (1 + x_p)`
(`total_prodWt`), and the recursion, read on these products, bounds the activities with no count
of the clusters. For `ε_p ≥ 0`, `Ω ≥ 1` and `κ ≥ 0`, with `K_ε` the activities of the products
of the `ε_p`:

    Σ_{p ∋ c} ε_p (Ω e^κ)^{|supp p|}  ≤  κ   at every coordinate c
        ⟹    Σ_{X ∋ b, |X| ≥ 2} K_ε(X) Ω^{|X|}  ≤  κ   at every coordinate b
                                                        (`sum_activity_prodWt_mul_pow_le`).

The steps: with `x_p = ε_p (Ω e^κ)^{|supp p|}`, `K_ε(X) (Ω e^κ)^{|X|} ≤ K_x(X)`, because the
supports of a cluster of `𝒞(X)` have at least `|X|` coordinates in all; the product over the
plaquettes through `b` is at most `e^κ`; the product over the plaquettes that avoid `b` and meet
`X` is at most `e^{κ(|X| − 1)}`; and the recursion at the set of all the coordinates gives
`Σ_X K_x(X) e^{−κ(|X| − 1)} ≤ e^κ − 1`, so the sum of the claim is at most `1 − e^{−κ}`.
(iii) *Local weights near one.* For local weights `w_p` on a product of probability spaces, as
in part (i) of the statement before this one, the weight `φ(Q) = ∫ Π_{p ∈ Q} (w_p − 1)` is a
product over two sets of plaquettes with disjoint supports, and `Z(T) = Z_φ(T)`
(`setZ_eq_total`). So the totals satisfy the recursion with the activities `K = K_φ`, and they
are the gas of clusters with these activities (`setZ_rec`, `setZ_eq_hcZ`). If
`|w_p − 1| ≤ ε_p`, then `|K(X)| ≤ K_ε(X)`, and for `λ ≥ 1`, `a ≥ 0` with

    Σ_{p ∋ c} ε_p (λ e^{a} e^{λ a})^{|supp p|}  ≤  λ a        at every coordinate c

the connected coefficients `Φ` of the totals satisfy, at every coordinate `b` and every `n`,

    Σ_{X ∋ b, |X| ≥ n} |Φ(X)|  ≤  λ a / λⁿ        (`sum_abs_conn_setZ_card_ge_le`).

For such weights on a double cover with `n` slabs and on its base, as in part (ii) of the
statement before this one,

    | log ∫ Π_p w^f_p  −  2 log ∫ Π_q w^h_q |  ≤  ( |ι_f| + 2 |ι_h| ) · λ a / λⁿ .

(iv) *The Wilson lattice at small coupling.* A plaquette has at least two and at most four
links, and at most six plaquettes hold a given link (`two_le_card_plaqLinks`,
`card_plaqLinks_le`, `card_filter_mem_plaqLinks_le`). For a continuous `s` with `|s| ≤ C` the
weights `exp(max(β, 0) s)` are within `exp(max(β, 0) C) − 1` of one, and for
`λ ≥ 1`, `a ≥ 0` with `6 (e^{max(β, 0) C} − 1) (λ e^{a} e^{λ a})⁴ ≤ λ a`, at every side `L > 0`,

    | A(β; L) |  ≤  ( #links(2L, 2L, 2L, 2L) + 2 · #links(L, 2L, 2L, 2L) ) · λ a / λ^L
                                                        (`abs_swapDefect4D_le_of_small_coupling`).

With `λ = 2` and `a = 1/4`: if `192 e³ (e^{max(β, 0) C} − 1) ≤ 1`, then at every side `L > 0`

    | A(β; L) |  ≤  64 L⁴ / 2^L        (`abs_swapDefect4D_le_two_pow`),

and if `β C ≤ 1/4000`, every box of a side `L ≥ 33` is cold: `A(β; L) ≤ 1/80`
(`swapDefect4D_le_one_eightieth_of_small_coupling`).

**Proven** (`lintegral_prod_le`, `abs_integral_prod_le`, `abs_mayerWt_le_prod_meanPow`,
`sum_abs_conn_setZ_card_ge_le_of_meanPow`, `integral_eq_integral_integral_update`,
`mayerWt_eq_zero_of_not_twiceCovered`, `two_mul_card_unionSupp_le`,
`sum_abs_conn_setZ_card_ge_le_of_meanOne_meanPow`, `integral_plaquetteHolonomy4D_update`,
`meanOne_nWeight`, `mayerWt_nWeight_eq_zero_of_not_twiceCovered`, `meanPow_nWeight`,
`abs_swapDefect4D_le_of_meanPow`, `abs_swapDefect4D_le_two_pow_of_meanPow`, `haarMeanPow_le`,
`swapDefect4D_le_one_eightieth_of_coupling_le`). The Mayer weights of local weights are at most
products of power means (Finner's inequality); they are zero on every set of plaquettes that is
not twice covered when every weight has integral one in each of its coordinates; and for the
Wilson lattice the comparison of the two boxes is at most `(128/5) L⁴ / 2^L` when the sixth
power mean of the normalized weight of one plaquette against one is at most `1/340`.
(i) *Finner's inequality.* Take one probability measure `ν` at every coordinate of a finite
set, measurable functions `h_q ≥ 0` of the coordinates of the sets `S_q`, `q ∈ C`, and exponents
`p_q > 0` with `Σ_{q : i ∈ S_q} 1/p_q ≤ 1` at every coordinate `i`. Then

    ∫ Π_{q ∈ C} h_q  ≤  Π_{q ∈ C} ( ∫ h_q^{p_q} )^{1/p_q}        (`lintegral_prod_le`).

The steps: for every set `s` of coordinates the integral over the coordinates of `s`, the
others fixed, satisfies the same inequality (`lmarginal_prod_le`), by induction on `s`. One more
coordinate `i` is integrated with Hölder's inequality for the factors through `i`, the constant
`1` taking the rest of the exponent (`lintegral_prod_rpow_le_of_sum_le_one`), and the factors
that do not hold `i` are constant in it (`lintegral_prod_rpow_le_of_const_off`). For real
functions `f_q` and a whole number `m > 0` such that every coordinate lies in at most `m` of the
sets `S_q`:

    | ∫ Π_{q ∈ C} f_q |  ≤  Π_{q ∈ C} ( ∫ |f_q|^m )^{1/m}        (`abs_integral_prod_le`).

(ii) *The Mayer weights in power means.* For local weights `w_p` with every coordinate in at
most `m` supports put `M_m(p) = (∫ |w_p − 1|^m)^{1/m}` (`meanPow`). Then

    | ∫ Π_{p ∈ Q} (w_p − 1) |  ≤  Π_{p ∈ Q} M_m(p)        (`abs_mayerWt_le_prod_meanPow`)

for every set `Q` of plaquettes, and the bound of the tails of part (iii) of the statement
before this one holds with `M_m(p)` in the place of the bound `ε_p` of `|w_p − 1|`
(`sum_abs_conn_setZ_card_ge_le_of_meanPow`).
(iii) *Closed sets of plaquettes.* Let every weight have integral one in each coordinate of its
support, the other coordinates fixed (`MeanOne`). A set `Q` of plaquettes is *twice covered*
when every coordinate of its supports lies in at least two supports of plaquettes of `Q`
(`TwiceCovered`). Then

    ∫ Π_{p ∈ Q} (w_p − 1)  =  0        for every Q that is not twice covered
                                        (`mayerWt_eq_zero_of_not_twiceCovered`).

A coordinate `i` in the support of exactly one plaquette `p₀` of `Q` is integrated first, and
the integral of `w_{p₀} − 1` over it is zero; the integral of a function against the product
measure is the integral of its integral over the value at `i`, because the map that puts the
value `e` at `i` carries the product of the product measure and `ν` to the product measure
(`map_update_prod`, `integral_eq_integral_integral_update`). A twice covered set has
`2 |X| ≤ Σ_{p ∈ Q} |supp p|` for the union `X` of its supports (`two_mul_card_unionSupp_le`), so
for `ω ≥ 1` and numbers `ε_p ≥ 0` that bound the Mayer weights the activities satisfy
`|K(X)| ω^{2|X|} ≤ K_x(X)` with `x_p = ε_p ω^{|supp p|}` (`abs_activity_mayerWt_mul_pow_le`). For
`λ ≥ 1`, `a ≥ 0`, `ω ≥ 1` with `λ e^{a} ≤ ω²` and

    Σ_{p ∋ c} M_m(p) (ω e^{λ a})^{|supp p|}  ≤  λ a        at every coordinate c

the connected coefficients of the totals satisfy, at every coordinate `b` and every `n`,

    Σ_{X ∋ b, |X| ≥ n} |Φ(X)|  ≤  λ a / λⁿ        (`sum_abs_conn_setZ_card_ge_le_of_meanOne_meanPow`).

(iv) *The Wilson lattice.* On a torus with no side `1` the four links of a plaquette are
different, and for a link `ℓ` of `p` the Haar integral over the value at `ℓ` of a function of
the holonomy of `p` is the Haar integral of the function: the holonomy is `a e c` or `a e⁻¹ c`
in the value `e` at `ℓ` (`integral_plaquetteHolonomy4D_update`). So the normalized weights

    ŵ_p(U)  =  e^{β s(U_p)} / ∫_G e^{β s}        (`nWeight`, `haarMean`)

have integral one in each link of `p` (`meanOne_nWeight`), the Mayer weight of a set of
plaquettes is zero unless every link of its plaquettes lies in at least two of them
(`mayerWt_nWeight_eq_zero_of_not_twiceCovered`), and the sixth power mean of every `ŵ_p`
against one is

    M₆(β)  =  ( ∫_G | e^{β s} / ∫_G e^{β s} − 1 |⁶ )^{1/6}        (`haarMeanPow`, `meanPow_nWeight`).

The two boxes have `96 L⁴` and `48 L⁴` plaquettes, so the normalization cancels in `A(β; L)`.
For `λ ≥ 1`, `a ≥ 0`, `ω ≥ 1` with `λ e^{a} ≤ ω²` and `6 M₆(max(β, 0)) (ω e^{λ a})⁴ ≤ λ a`, at
every side `L ≥ 2`,

    | A(β; L) |  ≤  ( #links(2L, 2L, 2L, 2L) + 2 · #links(L, 2L, 2L, 2L) ) · λ a / λ^L
                                                        (`abs_swapDefect4D_le_of_meanPow`).

With `λ = 2`, `a = 1/10` and `ω = 3/2`: if `340 M₆(max(β, 0)) ≤ 1`, then at every side `L ≥ 2`

    | A(β; L) |  ≤  (128/5) L⁴ / 2^L        (`abs_swapDefect4D_le_two_pow_of_meanPow`).

For `β ≥ 0` and `|s| ≤ C` the power means satisfy `M_m(β) ≤ e^{2βC} − 1` (`haarMeanPow_le`), and
if `β C ≤ 1/700`, every box of a side `L ≥ 31` is cold: `A(β; L) ≤ 1/80`
(`swapDefect4D_le_one_eightieth_of_coupling_le`).

*The regime of the bound and the comparison of two boxes.* The scales of the expansion multiply
the entries of the form `H` itself between a cluster and the other blocks (`scaleCross`), so the
condition `(e^a / z)(4/c) D ≤ μ < 1`, in which `D` bounds the row sums of `|H_uw|` between
different blocks with the weights `linkWt`, is a condition of weak coupling between the blocks:
it holds when those entries are small against the lower bound `c` of the form, as for stiff or
weakly coupled blocks, and for a form whose entries between neighbouring blocks are of the size
of `c`, as for the nearest-neighbour Laplacian of a lattice, it asks for blocks that have first
been stiffened by stapling the links within them, or for a blocking of the covariance with thick
collars. The bounds of `partFn_pos_and_exp_bounds` compare `log Z(T)` with
`Σ_{b ∈ T} log Z({b})` within `a |T|`, an amount proportional to the number of the blocks, so the
difference `2 log Z_half − log Z_full` of two boxes, in which the terms proportional to the
volume cancel, is taken with the connected expansion of `partFn_connected_expansion` (the
expansion of Mayer and Ursell, summed over the clusters with the same blocks): the coefficients
of the sets that an injective map carries from the half box to the full box with their values
of `ζ` are equal (`conn_image`; for the Gaussian weight on two copies of the coordinates,
`conn_partRatio_image_of_copy`) and cancel as in
`bkar_doubled_cover_short_exact_cancel_and_sfbl4_discharge`, the coefficient of a set that
splits into two parts with no entry of the form between them is zero
(`conn_partRatio_eq_zero_of_uncoupled`), and the sums through one block of
the coefficients of the sets of at least `n` blocks are at most `λ a⁻ / λⁿ`
(`sum_abs_conn_card_ge_le`), so that the difference is at most the number of the blocks of the
two boxes times that amount once the sets that are not carried hold at least `n` blocks
(`abs_log_sub_two_mul_log_le`). For the blocks of a double cover with slabs both counts hold:
a linked set of blocks of the base that misses a slab has exactly two lifts inside the windows,
and a linked set of the cover outside the windows holds at least `n` blocks, which gives
`abs_log_partFn_cover_sub_two_mul_log_partFn_base_le_of_pinned_sums`. For local weights on a
product of probability spaces the same two counts hold with no Gaussian weight: the weights
enter through `ε_p ≥ |w_p − 1|` alone, the condition
`Σ_{p ∋ c} ε_p (λ e^{a} e^{λ a})^{|supp p|} ≤ λ a` is one inequality at each coordinate, and a
system of weights that meets it at some scale, on the links or on any coordinates that carry
the two boxes as a double cover with `n` slabs, has `|2 log Z_half − log Z_full|` at most
`(|ι_f| + 2 |ι_h|) λ a / λⁿ`
(`abs_log_integral_cover_sub_two_mul_log_integral_base_le_of_near_one`).

*(o) The inverse of a form of finite range as a sum of squares of finite range, one for each
doubling of the scale; the Gaussian measure of the inverse as a convolution over the scales;
and the field of one scale on independent coordinates.*

The matrix of this part is any real symmetric matrix `H` whose form lies between `c > 0` and
`b` times the sum of the squares; at the lattice it is the matrix of the flat form of the
non-tree links of part (m). No statement of this part holds an integral of the wave.

**Proven** (`dyadicPoly_zero`, `dyadicPoly_succ`, `dyadicPoly_eval_sin_sq`,
`X_mul_sum_dyadicPoly_sq_add`, `dyadicKernel_zero`, `dyadicKernel_succ`,
`dyadicKernel_isSymm`, `mul_sum_dyadicKernel_sq_add`). *The polynomials of the doubling.*
Define polynomials `t_j` of one variable `X`, with real coefficients, by

    t_0 = 1 ,        t_{j+1} = 4 · t_j · (1 − X · t_j)        (`dyadicPoly`).

Then for every `N`

    X · Σ_{j<N} 4^{−j} · t_j²  +  4^{−N} · t_N  =  1 ,

and at `X = sin² φ` the product `X · t_j` is `sin²(2^j · φ)`: the recursion is the doubling
of an angle. For a real square matrix `A` put `T_j = t_j(A)` (`dyadicKernel`). Then `T_0 = 1`,
`T_{j+1} = 4 · T_j · (1 − A · T_j)`, every `T_j` is symmetric when `A` is, and for every `N`

    A · Σ_{j<N} 4^{−j} · T_j²  +  4^{−N} · T_N  =  1 .

The steps. Adding the term `j = N` to the sum changes the left side by
`X · 4^{−N} · t_N² + 4^{−N−1} · t_{N+1} − 4^{−N} · t_N`, which is zero by the recursion. The
identity of the matrices is the identity of the polynomials, read at `A`; no hypothesis is
placed on `A`.

**Proven** (`dyadicRemainder_zero`, `inv_eq_sum_dyadicSlice_add_dyadicRemainder`,
`dyadicRemainder_eq_dyadicSlice_add_dyadicRemainder`, `dyadicSlice_isSymm`,
`dotProduct_dyadicSlice_mulVec`, `dyadicSlice_posSemidef`, `dyadicSlice_form_bounds`,
`dyadicRemainder_form_bounds`, `dyadicRemainder_isSymm`, `dyadicRemainder_posSemidef`,
`dyadicKernel_apply_eq_zero_of_lt_dist`, `dyadicSlice_apply_eq_zero_of_lt_dist`,
`dyadic_finite_range_decomposition_of_inverse`). *The slices of the inverse.* For a real
square matrix `H`, a number `b ≠ 0` and `T_j = t_j(H / b)` put

    C_j  =  (b · 4^j)⁻¹ · T_j²        (`dyadicSlice`),
    R_N  =  4^{−N} · H⁻¹ · T_N        (`dyadicRemainder`).

(i) *The sum.* For every invertible `H` and every `N`,

    H⁻¹  =  C_0 + C_1 + … + C_{N−1} + R_N ,        R_0 = H⁻¹ ,        R_N = C_N + R_{N+1} .

(ii) *Every slice is a square.* For a symmetric `H`, every `C_j` is symmetric and

    vᵀ C_j v  =  (b · 4^j)⁻¹ · Σ_i ( (T_j v)_i )²        for every vector  v ;

so for `b > 0` the form of `C_j` is never negative, with no hypothesis on the form of `H`.
(iii) *The sizes.* Let `H` be symmetric with `0 ≤ vᵀ H v ≤ b · Σ_i v_i²` for every `v`, and
`b > 0`. Then for every `j` and every `v`

    vᵀ C_j v  ≤  (4^j / b) · Σ_i v_i² ,        (H v)ᵀ C_j (H v)  ≤  (b / 4^j) · Σ_i v_i² .

If moreover `c · Σ_i v_i² ≤ vᵀ H v` for every `v`, with `c > 0`, then `H` is invertible,
every `R_N` is symmetric, and

    0  ≤  vᵀ R_N v  ≤  ( b / (c² · 4^N) ) · Σ_i v_i² .

(iv) *The range.* Let `d` be a real function of two indices with `d(x, x) = 0` and
`d(x, z) ≤ d(x, y) + d(y, z)`, and let `H_{xy} = 0` wherever `d(x, y) > r`, with `r ≥ 0`.
Then

    (T_j)_{xy} = 0   wherever   d(x, y) > (2^j − 1) · r ,
    (C_j)_{xy} = 0   wherever   d(x, y) > (2^{j+1} − 2) · r .

So the inverse of a symmetric matrix of the range `r` whose form lies between `c > 0` and `b`
times the sum of the squares is, for every `N`, a sum of `N` squares of symmetric matrices
and a remainder: the square of the scale `2^j` has the range `(2^{j+1} − 2) · r` and a form of
at most `4^j / b` times the sum of the squares, and the remainder has a form of at most
`b / (c² · 4^N)` times the sum of the squares
(`dyadic_finite_range_decomposition_of_inverse`).

The steps. (i) is the identity of the matrices at `A = H / b`, multiplied by `H⁻¹`. In (ii)
`C_j` is `(b · 4^j)⁻¹` times the square of the symmetric matrix `T_j`. The bounds of (iii)
use no eigenvalue. Say that a polynomial `p` has a form that is never negative when
`vᵀ p(A) v ≥ 0` for every `v`. For a symmetric `A` with `0 ≤ vᵀ A v ≤ Σ_i v_i²` the
polynomials `1`, `X` and `1 − X` have such a form; so has the sum of two polynomials that
have one; and so has `q · m · q`, for every polynomial `q`, when `m` has one: its form at `v`
is the form of `m` at `q(A) v`. By the recursion, `t_j`, `X · t_j`, `1 − X · t_j`,
`4^j − t_j`, `4^j · (4^j · t_j − t_j²)` and `X · t_j − (X · t_j)²` are sums of such
products, and the bounds are read from the forms of the last five at `A = H / b`. In (iv)
the product of a matrix of the range `ρ` and a matrix of the range `ρ′` has the range
`ρ + ρ′`, by the triangle inequality; so the ranges `ρ_j` of the `T_j` have `ρ_0 = 0` and
`ρ_{j+1} = 2 · ρ_j + r`, and `C_j` has the range `2 · ρ_j`.

**Proven** (`nonTreeHessMat_inv_dyadic_finite_range_decomposition`). *At the flat form of the
non-tree links.* Let `H = β · nonTreeHessMat Nc a`, with `a, β > 0`. The matrix
`nonTreeHessMat Nc a` is the matrix of the flat form of part (m) on the non-tree links of the
cells of a coarse box `Nc`: the sum of the squared curls around the plaquettes plus `a` times
the sum of the squared stapled means at the coarse links. An index is a cell together with
one of its `49` non-tree links, and `d` is the distance of the cells of two indices, the
largest of the cyclic distances of their four coordinates (`cellInfDist`); in it the matrix
has the range `1`. With

    b  =  β · (3072 + 400 · a) ,        c  =  β · min(1/46208, a/32) ,

the matrix `H` is invertible, (i), (ii) and (iii) above hold at every `N` and every `j`, and
the slice `C_j` vanishes at two indices whose cells are farther apart than `2^{j+1} − 2`. No
constant of the statement holds a side of the coarse box.

**Proven** (`multivariateGaussian_zero_add_eq_conv`, `dyadicSliceGaussian_zero`,
`dyadicSliceGaussian_succ`, `dyadicSliceGaussian_eq`,
`multivariateGaussian_dyadicRemainder_eq_conv`,
`multivariateGaussian_inv_eq_dyadicSliceGaussian_conv`,
`integral_multivariateGaussian_dyadicRemainder`). *The Gaussian measure of the inverse, scale
by scale.* A **field** is a real function of the indices. For a symmetric matrix `S` whose
form is never negative write `γ_S` for the centred Gaussian measure on the fields with the
covariance `S`.
(i) For two such matrices, `γ_{S₁ + S₂} = γ_{S₁} ∗ γ_{S₂}`, the convolution of the two
measures, which is the law of the sum of two independent fields: the characteristic
functions of the two sides are equal.
(ii) Let `H` be symmetric with `c · Σ_i v_i² ≤ vᵀ H v ≤ b · Σ_i v_i²` for every `v`, with
`c, b > 0`, and let `C_j`, `R_N` be its slices and its remainders at `b`. Then for every `N`

    γ_{R_N}  =  γ_{C_N} ∗ γ_{R_{N+1}} ,        γ_{H⁻¹}  =  Γ_N ∗ γ_{R_N} ,

where `Γ_0` is the unit mass at the field zero and `Γ_{N+1} = Γ_N ∗ γ_{C_N}`
(`dyadicSliceGaussian`); for a symmetric `H` and `b > 0`, `Γ_N` is the Gaussian measure of
the covariance `C_0 + … + C_{N−1}`. So the Gaussian measure of the covariance `H⁻¹` is the
law of a sum of `N + 1` independent fields: one for each of the scales `2^0, …, 2^{N−1}`, and
one for the remainder.
(iii) *The step of one scale.* For a real function `F` of the field and a field `ψ` put

    (S_N F)(ψ)  =  ∫ F(ψ + ζ) dγ_{C_N}(ζ)        (`dyadicFluctuationStep`).

Under the hypotheses of (ii), for every `F` that is integrable against `γ_{R_N}`,

    ∫ F dγ_{R_N}  =  ∫ S_N F dγ_{R_{N+1}} .

With `R_0 = H⁻¹` this is the first step of an integral against the Gaussian measure of the
covariance `H⁻¹`. The statement is one step: the integrability of `S_N F` against
`γ_{R_{N+1}}`, which the next step asks, is not stated here.

**Proven** (`mem_rangeNbhd`, `mulVec_apply_eq_of_eq_on_rangeNbhd`,
`integral_mul_mulVec_of_separated`, `localWeights_comp_mulVec`). *A field of finite range on
independent coordinates.* Let every index carry a real coordinate with one probability
measure `ν`, as in part (n), let `d` be a real function of two indices, and let `B` be a real
matrix with `B_{xy} = 0` wherever `d(x, y) > ρ`. The field of the coordinates `ξ` is `B ξ`.
For a set `S` of indices write `S^ρ` for the set of the indices `y` with `d(x, y) ≤ ρ` for
some `x` of `S` (`rangeNbhd`).
(i) The value of `B ξ` at an index of `S` is a function of the coordinates of `ξ` in `S^ρ`.
(ii) Let `d` be symmetric with the triangle inequality, and let `d(x, y) > 2ρ` for every `x`
of `S` and every `y` of `T`. Let `F₁` and `F₂` be measurable real functions of a field, the
first a function of its values on `S` and the second a function of its values on `T`. Then

    ∫ F₁(B ξ) · F₂(B ξ) dν^I(ξ)  =  ∫ F₁(B ξ) dν^I(ξ) · ∫ F₂(B ξ) dν^I(ξ) .

(iii) Let `ρ ≥ 0` and `d(x, x) = 0`. If the weights `w_p` are local weights of the field with
the supports `supp p`, in the sense of part (n) (`LocalWeights`), then the weights
`ξ ↦ w_p(B ξ)` are local weights of the coordinates with the supports `(supp p)^ρ`.

The steps. In (ii) the sets `S^ρ` and `T^ρ` have no index in common, and against the product
measure a function of the coordinates of one set and a function of the coordinates of a
disjoint set are independent (`integral_mul_of_disjoint`, part (n)).

**Proven** (`map_pi_gaussianReal_mulVec_eq_multivariateGaussian`, `dyadicFieldKernel_isSymm`,
`dyadicFieldKernel_mul_self`, `dyadicFieldKernel_apply_eq_zero_of_lt_dist`,
`map_pi_gaussianReal_dyadicFieldKernel_eq`, `integral_multivariateGaussian_dyadicSlice_eq`,
`integral_mul_multivariateGaussian_dyadicSlice_of_separated`,
`dyadicFluctuationStep_mul_of_separated`,
`integral_prod_multivariateGaussian_dyadicSlice_eq_setZ`, `localWeights_dyadicFieldKernel`,
`integral_mul_multivariateGaussian_nonTreeHessMat_dyadicSlice_of_separated`). *The field of
one scale.* Let `g` be the standard Gaussian measure on the line.
(i) For a symmetric matrix `B`, the law of `B ξ` at independent coordinates `ξ` with the
measure `g` is `γ_{B · B}`.
(ii) For a symmetric `H` and `b > 0` put

    B_j  =  (b · 4^j)^{−1/2} · T_j        (`dyadicFieldKernel`),        T_j = t_j(H / b) .

Then `B_j` is symmetric and `B_j · B_j = C_j`; so `γ_{C_j}` is the law of `B_j ξ`, and for
every measurable real function `F` of the field

    ∫ F dγ_{C_j}  =  ∫ F(B_j ξ) dg^I(ξ) .

If `H_{xy} = 0` wherever `d(x, y) > r`, with `r ≥ 0` and `d` as in (iv) of the statement on
the slices, then `(B_j)_{xy} = 0` wherever `d(x, y) > (2^j − 1) · r`.
(iii) *Independence at twice the range.* Let `H`, `d` and `r` be as in the last sentence of
(ii), let moreover `d` be symmetric, and let `d(x, y) > 2 · (2^j − 1) · r` for every `x` of
`S` and every `y` of `T`. Then for `F₁`, `F₂` as in (ii) of the statement before this one,

    ∫ F₁ · F₂ dγ_{C_j}  =  ∫ F₁ dγ_{C_j} · ∫ F₂ dγ_{C_j} ,
    S_j(F₁ · F₂)(ψ)  =  (S_j F₁)(ψ) · (S_j F₂)(ψ)        at every field  ψ :

the step of the scale `2^j` is multiplicative on functions of the field on two sets that are
farther apart than twice the range of that scale.
(iv) *Weights.* For a symmetric `H`, `b > 0` and finitely many measurable weights `w_p` of
the field, the integral of their product against `γ_{C_j}` is the total `Z(I)` of all the
indices (`setZ`, part (n)) for the weights `ξ ↦ w_p(B_j ξ)` of the coordinates with the
measure `g`. And, with `H`, `d` and `r` as in the last sentence of (ii), local weights of the
field with the supports `supp p` give the local weights `ξ ↦ w_p(B_j ξ)` of the coordinates,
with the supports `(supp p)^ρ` at `ρ = (2^j − 1) · r`.
(v) *At the flat form of the non-tree links.* For `H = β · nonTreeHessMat Nc a` with `a ≥ 0`,
`β > 0` and `b = β · (3072 + 400 · a)`: against `γ_{C_j}`, measurable functions `F₁`, `F₂`
of the field on two sets of indices whose cells are farther apart than `2 · (2^j − 1)` are
independent, as in (iii).

*What this part says, and what it does not.* Its statements hold no integral of the wave:
the first three are on a real square matrix, the fourth on centred Gaussian measures, the
fifth on a product of one probability measure over the indices, the sixth on a product of
the standard Gaussian measure. At the lattice their matrix is the matrix of the flat form of
the non-tree links, whose inverse part (m) bounds entry by entry. The block Hessian
`curvedQuadHessMat` of parts (d) to (l), the matrix of the second order of the block
integral at a background, is not taken apart here, and no statement of this part joins the
slices to the comparison of the block integral with the Gaussian integral of that matrix.
The weights of the field of the scale `2^j` are local weights of the coordinates on supports
that hold every index within `(2^j − 1) · r` of a support of the field; the condition of part
(n) for the tails of the connected coefficients has the number of the coordinates of a
support in an exponent, and no bound of connected coefficients is drawn here.

### 5.14 At the arrangements of every group with a faithful carrier

**Proven** (`wilsonHessMat_faithfulCarrier_haar_almostEverywhere_split`). Let `G` be a group
with a faithful carrier of dimension `d` (`FaithfulGaugeCarrier G d`), take a box with every
side at least 2 and any family of skew-Hermitian generators. The volume of 1.10 has total `1`,
and for almost every configuration `U` of turns of `G` in that volume (in the proof: for every
configuration), the arrangement `ρ(U)` has

    H_total = H_curl + H_cos + H_para,    (H_para)_{(e,a),(e,b)} = 0,    Tr H_para = 0,
    vᵀ H_cos v ≤ 0 for every v,

and the second order of the deficit of every square, for the further turn that any `v` gives,
is `q_curl + q_cos + q_para`, as in 5.2.

**Proven** (`sum_bracket_pair_eq_killingBilinear`, `carrierBasis_isFrobOrthonormal`,
`carrierBasis_span`, `frobInner_carrierBasis`, `carrierBasis_bracket`, `carrierBasis_killing`,
`carrierFrame`, `keepsSpan_carrierFrame`, `keepsSpan_carrierFrame_inv`). Let `G` be a group
with a faithful carrier `ρ` of dimension `d`, let `𝔤` be its Lie algebra of skew-Hermitian
`d × d` matrices (`lieAlg`) and `m` its real dimension. There is a family `T₁, …, T_m` in `𝔤`
(`carrierBasis`) with `⟨T_a, T_b⟩ = δ_ab` such that every `w` of `𝔤` is `Σ_a ⟨T_a, w⟩ · T_a`.
Every commutator `T_a T_b − T_b T_a` is a real combination of the family, and

    Σ_{a,b} ⟨T_a T_b − T_b T_a, T_c⟩ · ⟨T_a T_b − T_b T_a, T_e⟩ = c_R · δ_ce ,

with `c_R > 0` the constant of the carrier. So the family is a frame of a Lie subalgebra, in
the sense of 5.6, with the constant `c_R` (`carrierFrame`). The steps. For a skew-Hermitian `X`
and any `Y`, `Z`: `⟨X Y − Y X, Z⟩ = −⟨Y, X Z − Z X⟩`. So the sum over `b` is the expansion of
`⟨T_a T_c − T_c T_a, T_a T_e − T_e T_a⟩` in the family, the first commutator being a member of
`𝔤`; and the sum of these over `a` is the form of the carrier at `T_c`, `T_e`, which is
`c_R · ⟨T_c, T_e⟩` (`sum_bracket_pair_eq_killingBilinear`, stated for every real subspace of
skew-Hermitian matrices closed under the commutator). For every turn `g` of `G` the matrix
`ρ(g)`, and its inverse, keep the span of the frame, since `ρ(g) X ρ(g)*` lies in `𝔤` for every
`X` of `𝔤` (`keepsSpan_carrierFrame`, `keepsSpan_carrierFrame_inv`).

**Proven** (`plaquetteHolonomy4D_carrierField`, `wilsonHessMatPara_sq_sum_carrier`,
`wilsonHessMatPara_logDet_le_carrier`, `energy_carrierField`, `off_floor_with_cos_carrier`,
`determinant_with_cos_carrier`). So the count of 5.6 and the bounds under a determinant hold at
every configuration `U` of turns of `G`, on a box with every side at least 3, with the frame of
the carrier and no hypothesis on the generators. The turn of the ball around a square, for the
arrangement `ρ(U)`, is `ρ` of the turn of the ball for `U`
(`plaquetteHolonomy4D_carrierField`); let `S_p` be its skew part and `π` the projection on
`𝔤`. Then

    Σ_{i,j} (H_para)_{ij}² = 3 c_R · Σ_p ⟨π(S_p), π(S_p)⟩ ;

for every symmetric matrix `B` such that the forms of `B` and of `B + H_para` lie between
`c₀ > 0` and `Λ` times the sum of the squares,

    ½ ( log det (B + H_para) − log det B ) ≤ ½ Tr( B⁻¹ H_para ) − ( 3 c_R / (4 Λ²) ) · Σ_p ⟨π(S_p), π(S_p)⟩ ;

for every matrix `K` that keeps the knob, the entries of `M = K + H_W + H_cos + H_para` between
steps of different knobs satisfy

    ( 3 c_R / 2 ) · Σ_p ⟨π(S_p), π(S_p)⟩ ≤ Σ_{i,j} (M_⊥)_{ij}² ;

and if moreover `K` is symmetric and the forms of `K` and of `M` lie between `a > 0` and `b`
times the sum of the squares,

    det K > 0,    det M > 0,    Tr( K⁻¹ H_W ) = 0,    Tr( K⁻¹ H_cos ) ≤ 0,
    ( 3 c_R / (8 b²) ) · Σ_p ⟨π(S_p), π(S_p)⟩ − ½ Tr( K⁻¹ H_para ) ≤ ½ ( log det K − log det M ) .

These are the statements of 5.6, 5.8 and 5.13 (m) for a frame kept by every coupler, at the
frame of the carrier: they hold for every group with a faithful carrier, with its own constant
`c_R`.

*The deficit and the slope of the comparison in two terms.*

**Proven** (`deficit_eq_half_sin_add_half_cos`, `frobNormSqC_projLie_le`, `quartRem_nonneg`,
`plaqSum_eq_dim_sub_para_sub_quart`, `paraEnergy_eq_hessPara`,
`deficit_eq_hessPara_add_quartRem`, `defectSlope_eq_paraSlope_add_quartSlope`,
`paraSlope_eq_hessPara`). The deficit of a square, and with it the slope of the comparison, is
the sum of a term that the third channel carries and a term that is never negative. For a
unitary matrix `V` of size `d` write `S(V) = ½ (V − V*)` and `C(V) = ½ (V + V*)`. Then

    d − Re Tr V  =  ½ ⟨S(V), S(V)⟩ + ½ ⟨1 − C(V), 1 − C(V)⟩ .

Let `G` have a faithful carrier. At a configuration `U` on any box let `S_p` and `C_p` be these
two parts of the turn of the ball around the square `p`, and `π` the projection on `𝔤`. Put

    E(U) = Σ_p ⟨π(S_p), π(S_p)⟩ ,
    R(U) = ½ Σ_p ( ⟨S_p, S_p⟩ − ⟨π(S_p), π(S_p)⟩ ) + ½ Σ_p ⟨1 − C_p, 1 − C_p⟩        (`paraEnergy`, `quartRem`).

The projection does not increase the square, so `R(U) ≥ 0`. With `P` the number of squares of
the box and `Σ_p s(U_p)` the sum of the readings of the squares,

    Σ_p s(U_p)  =  d · P − ½ E(U) − R(U) .

On a box with every side at least 3, `E(U) = (3 c_R)⁻¹ · Σ_{i,j} (H_para)_{ij}²` by the count
above, so

    d · P − Σ_p s(U_p)  =  (6 c_R)⁻¹ · Σ_{i,j} (H_para)_{ij}² + R(U) .

The total deficit of the box is a fixed multiple of the sum of the squares of the entries of
`H_para`, plus the remainder `R`. The full box has twice the squares of the half box, so the
constant `d · P` drops out of the slope `A′` of 4.1: for every setting `β` and every side `L`,

    A′(β; L)  =  ( ⟨½ E⟩_full − 2 ⟨½ E⟩_half ) + ( ⟨R⟩_full − 2 ⟨R⟩_half )        (`paraSlope`, `quartSlope`),

the means at the setting `β` in the full and in the half box of the side `L`. For `L ≥ 3` the
first bracket is `(6 c_R)⁻¹ · ( ⟨Σ (H_para)²⟩_full − 2 ⟨Σ (H_para)²⟩_half )`.

**Proven** (`defectSlope_eq_vorticityShift`, `defectSlope_nonneg_at_lastColdOf`,
`defectSlope_and_vorticityShift_have_one_sign`, `vorticityShift_nonneg_at_lastColdOf`,
`vorticityShift_eq_paraSlope_add_quartSlope`). Let `(G, L)` be a compact connected simple Lie
group. The **vorticity shift** of a side `N` at a setting `β` is twice the sum, over the
couplers of the half box, of the mean of the squared curl of the force at the coupler (the sum
of its squares over the pairs of members of the frame of `𝔤`, `linkVorticitySqOnGroup`), less
that sum for the full box (`vorticityShift`). For `N ≥ 2` and every real `β`,

    A′(β; N)  =  β d / ( 4 c_K · dim 𝔤 ) · vorticityShift(β; N) ,

`c_K` the constant of the Killing form of the carrier. So for `β > 0` the slope and the
vorticity shift are positive together, negative together and zero together. At the last cold
setting of every side `N ≥ 1` the slope is not negative, since the comparison is `1/80` there
and above `1/80` at every higher setting; and for `N ≥ 2` the vorticity shift is not negative
there. If the carrier is faithful, then for `N ≥ 2` the multiple `β d / (4 c_K · dim 𝔤)` of the
vorticity shift is the sum of the two brackets of the preceding block, with `c_R = c_K`.

**Proven** (`su2_one_sub_cosPart`, `su2_frobNormSqC_one_sub_cosPart`,
`mem_lieAlg_of_skew_traceless`, `quartRem_eq_quarter_sum_sq`, `paraEnergy_of_det_one`,
`defectSlope_of_det_one`, `su2_defectSlope_eq_para_add_quartic`). For a faithful carrier of
dimension `2` whose matrices have determinant `1`, both terms are functions of the readings of
the squares. For a unitary `2 × 2` matrix `V` of determinant `1`, the matrix `1 − C(V)` is
`(1 − Re V₀₀)` times the identity, and

    ⟨1 − C(V), 1 − C(V)⟩  =  ½ (2 − Re Tr V)² .

The algebra `𝔤` of a faithful carrier of dimension `2` holds every skew-Hermitian `2 × 2`
matrix of trace zero: its members are skew-Hermitian and of trace zero, three real coordinates
tell such matrices apart, and its dimension is at least `3`. So `π(S_p) = S_p`, and at every
configuration, with `χ_p = s(U_p)`,

    E(U) = Σ_p ( 2 − χ_p² / 2 ) ,        R(U) = ¼ Σ_p ( 2 − χ_p )² ,

square by square `2 − χ_p = (1 − χ_p²/4) + ¼ (2 − χ_p)²`. For every setting and every side,

    A′(β; L)  =  ( ⟨Σ_p (1 − χ_p²/4)⟩_full − 2 ⟨Σ_p (1 − χ_p²/4)⟩_half )
                   + ( ⟨¼ Σ_p (2 − χ_p)²⟩_full − 2 ⟨¼ Σ_p (2 − χ_p)²⟩_half ) .

This is the slope of the comparison of SU(2) in its defining representation
(`su2_defectSlope_eq_para_add_quartic`).

*Heat-kernel universality, non-toral spatial twists, and the quantitative admissibility gate.*
While the present proof works directly with the single-plaquette Wilson action across faithful
carriers, a closely allied desired structural goal is uniform, bulk-transition-free ultraviolet
control across every compact connected simple Lie group and central quotient under Fegan's
heat-kernel action `K_t^G` (`UniversalHeatKernelTwist`). On every member of the twenty-six-group
concrete simple roster (audited against the Freudenthal–de Vries strange-formula sum
`freudenthal_de_vries_conc26_sum`), Fegan's Jacobian stays unimodal with an explicit `π²`
coset-image gap on the half-radius small-field ball `|X|_{a=2} ≤ π/(2√2)` while refusing the
`SO(3)` cut locus (`fegan_jacobian_half_radius_sandwich`, `half_radius_coset_image_gap_ge_pi_sq`,
`so3_cut_locus_image_gap_zero`). For isolating zero modes on compactified spatial tori
`T³_Ω × ℝ`, non-toral twists kill the centralizer `𝔤^Ω = {0}` on `24` of the `26` concrete
groups—including every exceptional type `G₂, F₄, E₆, E₇, E₈`—beside the sharp Kac–Smilga residual
floor `dim 𝔤^Ω ≥ 1` on `SO(9)` (`twist_dichotomy_conc26_and_exceptionals`,
`so9_residual_centralizer_min_eq_one`). Combined with the one-loop asymptotic-freedom criterion,
the indefiniteness of span-2 Symanzik reflections, and the Bhanot–Creutz secondary minimum at `π`
(`one_loop_asymptotic_freedom_criterion`, `symanzik_temporal_span2_indefinite_reflection_form`,
`bhanot_creutz_mixed_action_secondary_minimum_at_pi`), these conditions form a purely quantitative
gate that admits every four-dimensional Fegan simple gauge theory while refuting all eleven
counter-models across dimension, matter screening, and bulk-coexistence pathologies
(`heatKernel4D_all26_admitted`, `qf13_countermodel_gate_exact`).

### 5.15 What Section 5 establishes

*For every arrangement of unitary matrices, with no hypothesis.* A further turn of the couplers
moves the turn of the ball around a square by four exponentials at the corner of the square,
exactly (5.1). The deficit of the square has the first order `⟨C_p, S_p⟩` and the second order
`q_curl + q_cos + q_para` (5.2), and no re-basing of the ball changes any of the three (5.3).
Over the box they are three symmetric matrices, and the cosine matrix is never positive. The
curl channel of the whole box, with the square of the divergence of the further turn added, is
a sum of squares of differences of the further turn plus a form `W` that pairs the transported
turns across each square; the matrix of `W` has no entry between two steps of the same knob,
and its trace against the inverse of any matrix that keeps the knob is zero (5.4).

*The third channel.* It has no entry within one step and no trace (5.5). It is zero wherever
the matrices of the arrangement and the generators commute, and so at every arrangement of the
circle group; one turned coupler of `SU(2)` or of `SU(3)` gives it the entry `−sin θ` (5.5). To
the first order in the turn of the ball, the third channel and the loss of one transported turn
that is carried around the square are the same number: twice the pairing of the commutator of
the two transported turns with the turn of the ball (5.5). Half a turn through every plane
costs the circle group a deficit of at
least two in a box of any size, and costs `SU(2)` nothing: two matrices that do not commute
carry it (5.5). In
a frame of generators, on a box with every side at least 3, the sum of the squares of its
entries is `6 d · Σ_p ⟨B_p, B_p⟩`, and `d` times the sum of the squares of the first order of
the total deficit is at most four times that sum (5.6); it is at right angles to the sum of
the other two, and
the square of the size of the whole matrix is the sum of the two squares (5.7). Under a
determinant, the cosine channel can only lower the logarithm, and the third channel lowers half
the logarithm, below its first-order trace, by at least `3 d / (2 Λ²)` times
`Σ_p ⟨B_p, B_p⟩` (5.8).

*A block near the upright arrangement.* At the upright arrangement the curl channel and the
square of the divergence, with a block average of the weight `γ` over the blocks of sixteen
corners added, lie between `min(2, γ)` and `16 + γ` times the size of the further turn, on a
box of any size; a diagonal matrix plus a multiple of `u u*` has an inverse in closed form; and
the inverse square of the lattice symbol exceeds `|k|⁻⁴` by at most `(π⁴/96) · |k|⁻²`. If every
square of a block of side `R` is within `F`
of upright, the axial re-basing brings every coupler of the block within `3 (R − 1) F` of `1`,
and over the squares of the block the three channels together differ from the curl channel of
the upright arrangement by at most `48 M_R + 144 M_R² + 2 F² + 3 F` times the size of the
further turn on those squares, `M_R = 3 (R − 1) F`; as a matrix, by at most six times that
number. The curl matrix of the upright arrangement has a form of at most `24 Σ_i v_i²`. Where
six times that number is at most `η c₀`, with `η < 1` and `c₀` the floor of the form of the
matrix that is perturbed, the perturbed matrix keeps the floor `(1 − η) c₀`, the third order of
the logarithm is absorbed, and half the logarithm of the determinant falls below its
first-order trace by at least `(¼ − η/6)` times the trace of the square of the perturbation
carried through the inverse matrix. None of these bounds depends on the size of the box (5.9).

*From the matrices to an integral.* The deficit of a square at the full further turn is its
first two orders up to `(√d / 6)` times the cube of the sum of the norms of the turn on its four
steps. The Gaussian integral of a symmetric matrix of positive form is `√((2π)ⁿ / det)`, so
half the logarithm of a determinant is the logarithm of a Gaussian integral with the sign
changed. An integrand that is such a Gaussian up to a factor, on a part of the space that
carries all but the share `τ` of the weight, has an integral within explicit bounds of the
Gaussian one. And the integral over a block with the matrix `K + P` of an arrangement exceeds
the Gaussian integral with the matrix `K` by at least `(1/(4κ)) · Tr((K⁻¹ P)²)` in the
logarithm, apart from the first-order trace of the paramagnetic matrix and the three numbers
that measure the factor. Against a `K` that keeps the knob, that first-order trace is carried
by the two pairs of opposite steps of each square alone. Against the same-knob part of the
whole matrix of the arrangement there is no first-order trace: the integral over the block
exceeds the Gaussian integral of the same-knob part by at least `(1/(4κ))` times the trace of
the square of the coupling between different knobs carried through its inverse, and the
determinant of the whole matrix is at most the determinant of its same-knob part. A density
against the volume of the coordinates whose logarithm is bounded by a constant plus a multiple
of the quadratic form adds its two numbers to those of the factor (5.10).

*Generators of other groups.* The count of the third channel, `6 d` times the mismatch for
generators that span the traceless skew-Hermitian matrices, is `3 c` times the part of the
mismatch along the generators for a frame of any Lie subalgebra of skew-Hermitian matrices with
the constant `c`, and `c = 2 d` in the first case. Where the matrix of every coupler, and its
inverse, keep the span of the generators, this holds for the whole box: the sum of the squares
of the entries of the third channel is `3 c · Σ_p ⟨π(S_p), π(S_p)⟩`, and under a determinant
the third channel lowers half the logarithm, below its first-order trace, by at least
`3 c / (4 Λ²)` times that sum (5.6).

*Whole-box expansion, exact lattice one- and two-loop laws, and the curved-saddle polymer block
step (5.11–5.13).* Summing the cubic remainder over all plaquettes yields a volume-free bound;
the exact Haar exponential-chart Jacobian carries the negative `−c_R/24` curvature shift; the
colour-preserving trace of `H_para` pairs directly with the `6` cross-site cross-direction
plaquette pairs where `H_para` stands alone; curved Bakry–Émery, adaptive resolvent Frobenius
dominance, Combes–Thomas exponential off-diagonal decay, and exact ladder fluctuation moments
complete the Gaussian-comparison machinery (5.11). On the antiperiodic box, the exact Casimir
factor, the charged one-loop determinant difference `−(11/(3π²)) log N` (with Abelian zero
control), its Gaussian Schur block telescope, and the two-loop `51/121` rung theorem match the
universal asymptotic-freedom constants on the lattice (5.12). In the curved-saddle block step,
iterated curved BCH and polymer flow, Symanzik rectangle domination, Balaban three-zone
cutoffs, non-tree chart localisation, volume-free local cell polymer partitions, covariant
quarter-angle nonlinear relaxation, stapled-kernel normalisation, the exponential-volume
rank-`m` product-ball tail, general curved-gradient pullback (`‖covCurvGrad‖_F ≤ η_g`),
large-gauge spectral transport against `coarseBlockBg`, exact gauge invariance of `det H_U`,
the full Peierls-complement log-ratio sandwich on `stepStapledWeight` linked identically to
`coarseBoltzmann4D` and `polymerRem`, principal-submatrix excision with block Schur
`log det S_A ≤ log det A`, and strict convexity of the gap-equation multiplier along a line of
kernels assemble the single-step curved-saddle block RG machinery (5.13).
On the two boxes of one side the Schur form of the full box at a periodic image is twice that of
the half box, at any field it is at least twice that of the half box at the mean of the field
over the two sites above each site, and the Gaussian weight of the block step doubles at
periodic images up to a factor that tends to one as the side grows (5.13).

*The expansion in the couplings of a Gaussian weight, the deficit in two terms, and the
gradient without divergence (5.4, 5.13, 5.14).* For a Gaussian weight whose form is bounded
below, with a measurable factor of polynomial growth on every block of coordinates, switching
on the entries of the form between a cluster of blocks and the rest is carried to every depth.
The partition function of a set of blocks is the sum, over the partitions of the set, of the
products of the activities of the parts; the activities are iterated integrals over the scales
of the entries, bounded on the admitted forms and continuous along their paths; and the lower
bound of the form is kept at every scale by convexity (5.13). The absolute values of the
activities of the clusters grown from one block, summed with a weight `x` to the number of the
further blocks, are at most the partition function of the block plus a multiple of the
weighted row sum `D` of the entries of the form between the blocks, and the bound holds no
count of the blocks; the activity of a cluster is the same from whichever of its blocks it is
grown; and the sum over the clusters through one block that the criterion of the gas of
polymers asks is at most a multiple of `D` (5.13). When that sum is at most the exponent `a`
of its weight, the partition function of every set of blocks is positive, and its logarithm
differs from the sum of the logarithms of the partition functions of the single blocks by at
most `a` for each block (5.13). The logarithm of the partition function is the sum, over the
subsets of the set of blocks, of connected coefficients; the sums of their absolute values over
the sets through one block, with a weight `λ` to the number of the blocks, are bounded with no
count of the blocks, by comparison with the gas of clusters whose activities have the opposite
sign; and the coefficients are carried by the injective maps of the blocks that carry the
partition functions (5.13). For the Gaussian blocks of a double cover with slabs, whose
factors and forms are those of the base inside every window, the logarithm of the partition
function of the cover is twice that of the base up to the number of the blocks times an amount
that decreases geometrically in the number of the slabs, and the same holds for every gas of
clusters whose activities vanish at the sets that are not linked, are those of the base inside
every window, and have pinned sums (5.13). For the Wilson lattice itself, with no expansion,
the comparison `A(β; L)` of the two boxes is at every coupling twice the sum of the connected
coefficients of the totals of the half box over the sets of links that meet every slab, minus
the sum of those of the full box over the sets of links outside the windows (5.13). Local
weights within `ε_p` of one are a gas of clusters of plaquettes, with activities bounded by
those of the numbers `ε_p`; under the condition
`Σ_{p ∋ c} ε_p (λ e^{a} e^{λ a})^{|supp p|} ≤ λ a` at every coordinate the sums of the connected
coefficients of their totals over the sets of at least `n` coordinates through one coordinate
are at most `λ a / λⁿ`, and for the Wilson lattice with `β · sup |s| ≤ 1/4000` the comparison of
the two boxes is at most `64 L⁴ / 2^L` at every side, so that every box of a side `L ≥ 33` is
cold (5.13). The Mayer weights of local weights are at most products of power means, by
Finner's inequality, and they are zero on every set of plaquettes that is not twice covered
when the weights have integral one in each of their coordinates; for the Wilson lattice, with
the weights divided by the Haar integral of `exp(β s)` and `M₆` the sixth power mean of one
plaquette against one, `340 M₆ ≤ 1` gives the comparison at most `(128/5) L⁴ / 2^L` at every
side `L ≥ 2`, and `β · sup |s| ≤ 1/700` gives a cold box at every side `L ≥ 31` (5.13). The total
deficit of a box is
a fixed multiple of the sum of
the squares of the entries of the third channel plus a remainder
that is never negative, and the slope of the comparison is the corresponding sum of two
differences of means; for a carrier of dimension `2` with matrices of determinant `1`, and so
for SU(2), both terms are polynomials in the readings of the squares (5.14). The gradient of a
function that the re-basing of the ball does not change has no divergence, and for it the curl
channel is the sum of squares `B` plus the form `W`, with no basing fixed (5.4).

*The inverse of a form of finite range, one scale at a time (5.13).* The inverse of a
symmetric matrix `H` whose form lies between `c > 0` and `b` times the sum of the squares is,
for every `N`, the sum of `N` slices and a remainder. The slice of the scale `2^j` is the
square of a symmetric matrix, a polynomial in `H` that the doubling of an angle gives; its
form is at most `4^j / b` times the sum of the squares; and where `H` has the range `r` in a
distance of the indices, it has the range `(2^{j+1} − 2) · r`. The form of the remainder is
at most `b / (c² · 4^N)` times the sum of the squares. The Gaussian measure of the covariance
`H⁻¹` is the convolution of the Gaussian measures of the slices and of the remainder, and
the integral of an integrable function against the Gaussian measure of a remainder is the
integral, against the Gaussian measure of the next remainder, of its integral over the field
of one slice. The field of the slice of the scale `2^j` is a matrix of the range `(2^j − 1) · r`
applied to independent standard Gaussian coordinates: functions of that field on two sets
farther apart than twice that range are independent, the step of that scale is
multiplicative on them, and local weights of the field are local weights of the coordinates
on supports widened by that range. At the matrix of the flat form of the non-tree links,
with `b = β · (3072 + 400 · a)` and `c = β · min(1/46208, a/32)`, no constant holds a side of
the box. These statements hold no integral of the wave, and they do not take apart the block
Hessian (5.13).

*What the wave did.* The wave weighs an arrangement by the deficits of its squares, and the
deficit of a square is read from one turn of the ball. To the second order of a further turn
that reading has three channels. Two of them a ball pinned through its top has as well. The
third it has not. The third channel exists because the order of turns matters; its size is
read from the same turns of the ball that the wave weighs; and wherever it enters a determinant
it presses the logarithm down.

### 5.16 Where each name stands

| Names | Module of `LEAN/aperanton/Aperanton/` |
|---|---|
| `frobInner`, `frobNorm` | `SimpleLieMatrixReduction4D` |
| `gaugeTransform4D` | `LatticeGaugeModel4D` |
| `FaithfulGaugeCarrier` | `CompactSimpleGaugeData4D` |
| `carrierLinkUnitary`, `rightExpLinkField`, `plaqBaseTransportedLinks`, `plaqBaseTransportedLinks_skew`, `plaqRightExpHolonomy_eq_leftTransport_mul`, `wilsonPlaqDeficitCurve`, `wilsonPlaqDeficitDeriv1Curve`, `plaqCovCurlExact`, `plaqCommutatorSumExact`, `unitarySinPart`, `wilsonPlaqQuadCurl`, `wilsonPlaqQuadCos`, `wilsonPlaqQuadPara`, `wilsonPlaqQuadCos_nonpos`, `wilsonPlaqDeficit_hasDerivAt_first_and_second_exact`, `gaugeTransformSkewField`, `plaqCovCurlExact_and_quads_gauge_invariant`, `vecToSkewField`, `wilsonHessMatCurl`, `wilsonHessMatCos`, `wilsonHessMatPara`, `wilsonHessMatTotal`, `wilsonHessMat_symm_and_threeTerm_split`, `wilsonHessMatPara_linkBlockDiag_eq_zero_and_trace_zero`, `wilsonHessMat_abelian_collapse_and_u1_instantiation`, `wilsonHessMat_u1_exact_collapse`, `su2OrthoBasis`, `su3OrthoBasis`, `u1OrthoBasis`, `su2_su3_paramagnetic_casimir_exact_vs_u1`, `singleLinkTwistConfig`, `su2CartanRot`, `su3CartanRot`, `su2_su3_lattice_wilsonHessMatPara_strict_pos_vs_u1`, `posDef_trace_mul_negSemidef_le_zero`, `wilsonHessMat_logDet_threeChannel_upper_bound`, `wilsonHessMat_u1_logDet_nonpos`, `wilsonHessMat_faithfulCarrier_haar_almostEverywhere_split`; the frames: `ColorFrame`, `mixed_block`, `mixed_orthogonal`; the whole box: `plaqLink`, `plaqLink_injective`, `plaq_eq_of_two_links`, `plaqFrame`, `plaqFrame_colorFrame`, `para_entry`, `para_eq_zero_of_not_link`, `plaqHessPara`, `plaqForce`, `plaqHessPara_sq_sum`, `wilsonHessMatPara_sq_sum`, `wilsonGrad`, `hasDerivAt_totalDeficit`, `card_plaqLink_fibre_le`, `sq_sum_fibre_le`, `frame_parseval`, `frobInner_sinPart_eq_plaqForce`, `wilsonGrad_sq_sum_le`, `wilsonGrad_sq_sum_le_para`, `plaqHessCurlCos`, `curlCos_entry`, `plaq_curlCos_para_sum`, `wilsonHessMat_curlCos_para_sum`, `wilsonHessMatTotal_sq_sum`; the determinant: `trace_inv_mul_inv_mul_ge`, `trace_inv_add_smul_mul`, `logDet_step_le`, `path_sum_le`, `logDet_add_le_trace_sub_sq`, `wilsonHessMatPara_logDet_le` | `ExactCurvedWilsonHessianAndParamagneticSplit4D` |
| `inBox4D`, `plaqInBox4D`, `axialGaugeSite4D`, `axialGauge_tree_links_eq_one`, `axialGauge_preserves_plaq_frobNorm`, `axialGauge_box_link_dev_le_three_R_Fbg`, `plaqFluctEnergy4D`, `axialGauge_box_plaq_threeChannel_perturbation_le`, `axialGauge_localBox_totalHessian_perturbation_le`, `axialGauge_faithfulCarrier_localBox_hessian_envelope` | `LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D` |
| `plaquette_incidence_count_eq_six`, `wilsonHessMatCurl_flat_le_24`, `flat_wilson_plus_staple_spectral_ceiling`, `posDef_logDet_cubic_oddTaylor_prfs`, `orthogonal_involution_trace_sq_split`, `posDef_trace_inv_sq_mul_symm_sandwich`, `su2_su3_paramagnetic_resolvent_sq_floor_vs_u1`, `faithfulCarrier_flat_ceiling_and_haar_resolvent_weld` | `ParamagneticResolventFloorAndSpectralLogDetSplit4D` |
| `wilsonBoxHessMatDiff`, `wilsonBoxHessMatDiff_symm_and_opBound_of_axialGauge`, `posDef_perturbation_coercive_and_cubic_dom`, `wilsonBoxHessMat_axialGauge_autoSPD_cubicFree_logDet`, `orthogonal_involution_trace_odd_eq_zero`, `posDef_logDet_cubicFree_envelope_and_involution`, `involution_strict_negative_logDet_of_even_ratio` | `CurvedBlockHessianCubicControlAndLocalBoxStability4D` |
| `symm_eq_of_quad_eq`, `hasDerivAt_weitzenbock_at_identity`, `hasDerivAt_total_spin_coupling_factor_two`, `half_log_det_add_le_trace_sub_relative_sq_mathlib`, `block_propagator_weitzenbock_logDet_drop`, `scalar_log_one_add_le_sub_sq` | `HardPartsProved4D` |
| `LieSubalgebraFrame`, `projLie`, `frobNormSqC_projLie`, `IsOrthBasisOf`, `isOrthBasisOf_conj_unitary`, `mixed_block_general`, `plaq_para_sq_sum_general`, `mixed_orthogonal_general` | `GeneralSimpleLieParaSplit4D` |
| `so3BasisFast_orth`, `so3BasisFast_comm_all`, `so3LieSubalgebraFrameFast`, `u1LieSubalgebraFrame`, `frobInnerC_comm_cyclic`, `frobInnerC_ad_skew`, `sum_frobNormSq_ad_and_trace_ad_sq`, `Xtilde`, `plaqA1`, `plaqA2`, `plaqA3`, `plaqA4`, `adPlaq`, `plaqCurlTrans`, `totalCurlForm`, `covDiv`, `covGaugeFixForm`, `bochnerForm`, `weitzenbockForm`, `exact_lattice_weitzenbock_bochner_split`, `bochnerForm_nonneg`, `wilsonHessMatWeitz`, `wilsonHessMatWeitz_isSymm`, `wilsonHessMatWeitz_lorentzOffDiag`, `wilsonHessMatWeitz_abelian_eq_zero`, `flat_feynman_gauge_eq_four_scalar_laplacians` | `WeitzenbockSplitAndHaarJacobian4D` |
| `plaqCovCurlExact_eq_plaqCurlTrans`, `sum_plaquettes`, `sum_wilsonPlaqQuadCurl_eq_totalCurlForm`, `curl_channel_add_gaugeFix_eq_bochner_add_weitzenbock`, `block_form_bounds_the_flat_curl_and_gaugeFix_forms`, `trace_inv_mul_wilsonHessMatWeitz_eq_zero` | `CurlChannelOfTheBoxAndBlockForm4D` |
| `blockAvgPenalty`, `flat_balaban_block_coercivity_and_ceiling`, `hypercube_poincare_exact`, `inv_lorentzBlockDiag_of_lorentzBlockDiag` | `BalabanBlockPropagatorCoercivity4D` |
| `lapSymbol4D`, `blockVec4D_normSq_sum_eq_one`, `sherman_morrison_diag_rankOne_inv`, `blockSymbol_at_zero_decouples`, `lattice_laplacian_vs_continuum_inv_sq_error`, `lattice_spacing_O_a_sq_convergence`, `four_sin_sq_half_error`, `four_sin_sq_half_ge_on_pi` | `BalabanShermanMorrisonAndTomboulisDecimation4D` |
| `abs_taylor_cubic_remainder_le`, `SmoothUnitaryCurve`, `SmoothUnitaryCurve.mul`, `SmoothUnitaryCurve.expSkew`, `frobNormC_unitary_mul`, `frobNormC_mul_le`, `frobNormC_of_unitary`, `plaquette_exact_cubic_remainder_le`, `real_symm_spectral_decomp`, `integral_prod_fin`, `volume_preserving_orth_mulVec`, `integral_gaussian_matrix_posDef`, `curved_laplace_integral_log_sandwich`, `scalar_log_one_add_ge_sub_sq`, `half_log_det_add_relative_sandwich`, `curved_vs_free_smallField_integral_antiScreening_sandwich` | `Section5ToIntegralBridge4D` |
| `KeepsSpan`, `keepsSpan_mul`, `isOrthBasisOf_neg`, `plaqFrame_isOrthBasisOf`, `plaqHessPara_sq_sum_general`, `wilsonHessMatPara_sq_sum_general`, `wilsonHessMatPara_logDet_le_general`, `wilsonHessMatPara_sq_sum_of_keepsSpan`, `wilsonHessMatPara_logDet_le_of_keepsSpan` | `ParamagneticWholeFieldOfALieSubalgebraFrame4D` |
| `sectorDiag`, `sectorOff`, `sectorDiag_add_sectorOff`, `trace_inv_mul_sectorOff_eq_zero`, `trace_inv_mul_eq_trace_inv_mul_sectorDiag`, `half_log_det_sectorSplit_sandwich`, `half_log_det_sectorSplit_gain`, `integral_sectorSplit_gain_sandwich`, `curved_laplace_integral_log_sandwich_density` | `SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D` |
| `frobNorm_plaqBaseTransportedLinks`, `wilsonPlaqDeficit_cubic_remainder_le`, `trace_conjTranspose_mul_im_eq_zero`, `trace_conjTranspose_mul_of_colorFrame`, `sum_sq_bracket_of_colorFrame`, `lieSubalgebraFrame_of_colorFrame`, `mixed_block_general_of_colorFrame` | `SquareDeficitThirdOrderAndFrames4D` |
| `one_sub_cos_ge_two_div_pi_sq`, `u1_timeTwist_plane_action_ge`, `u1_timeTwist_4D_cubic_action_ge_two`, `su2J1`, `su2J2`, `su2J1_unitary_and_det`, `su2J2_unitary_and_det`, `su2J1_su2J2_commutator`, `su2TwistEater`, `su2TwistedPlaq`, `su2_twistEater_zero_action` | `RemainingPillarsProved4D` |
| `action_taylor`, `top_step`, `top_step_curved` | `WilsonRemainder` |
| `ColorPreserving`, `para_same_color`, `inv_color`, `free_color`, `plaq_trace_le`, `inverse_para_trace_le`, `scalar_regulator_trace` | `WilsonTrace` |
| `signedSum`, `signed_error`, `defect_induction`, `cold_iff_moments`, `uv_iff_moments`, `uniform_defect_induction` | `WilsonInduction` |
| `radius_ceiling`, `explicit_error`, `mesh`, `prescribed_accuracy`, `cold_of_finite_test` | `WilsonAccuracy` |
| `cubicRest`, `box_cubic`, `box_haar` | `BoxFluctuation` |
| `separate_sites`, `pair_injective`, `weitz_same_site`, `six_blocks`, `off_floor`, `determinant_gain`, `su2_twist`, `u1_vanish` | `WilsonSixPairs` |
| `haarExpJacobian`, `haarChartRadius`, `log_haarExpJacobian_expansion`, `probHaar_expBall_eq_integral_jacobian`, `linkHaar4D_link_expBall_eq` | `LieExpHaarJacobian4D` |
| `negLog_haarExpJacobian_midpoint_convex`, `forestBall_poincare_and_curved_wilson_cube_midpoint_convex` | `CurvedWilsonMidpointConvexityAndPyrTailDischarge4D` |
| `sharp_nonTree_curved_haar_bakryEmery_coercive` | `PureUVCurvedFibreBakryEmeryAndWeibull4D` |
| `adaptive_weitzenbock_pair_log_strict_drop`, `adaptive_weitzenbock_spectrum_sum_drop` | `AdaptiveResolventAndFrobeniusSphereDominance4D` |
| `combes_thomas_exp_decay`, `balaban_small_field_minimizer_exists_unique` | `ObstructionsAAndBFrontier4D` |
| `combesThomas_matrix_resolvent_exp_decay`, `dirichletResolvent_exp_decay_massive`, `dirichletResolvent_exp_decay_massless` | `BalabanMultiscaleDescent4D` |
| `oneLoop_logDet_difference_sub_casimir_mul_scalar_le`, `trace_sq_factor_skew_nonpos` | `CasimirFactorOfTheOneLoopDeterminantDifference4D` |
| `oneLoopBackgroundShift_four`, `oneLoopNeutralPart_even`, `oneLoopBackgroundShift_eq_charged_add_neutral`, `oneLoopChargedPart_eq_six_terms`, `wardSum_closed` | `OneLoopBackgroundCoefficientOnTheAntiperiodicBox4D` |
| `abs_oneLoopChargedPart_doubling_le`, `summable_oneLoopChargedPart_doubling_base`, `exists_abs_oneLoopChargedPart_base_add_log_sub_le`, `eleven_div_three_pi_sq_mul_log_two_eq`, `eleven_div_three_pi_sq_eq_eight_mul_beta0Coeff`, `tendsto_oneLoopChargedPart_doubling_base`, `tendsto_oneLoopLine_gain`, `tendsto_oneLoopLine_atTop` | `AnalyticHalfOfTheLawOfTheLogarithmOfTheOneLoopChargedPart4D` |
| `logDetJet2_telescope`, `logDetJet2_tower` | `GaussianTelescopeOfTheBlockStepForTheOneLoopReading4D` |
| `inv_add_smul_resolvent`, `sub_smul_mul_add_eq_one`, `schur_mul_propagator`, `inv_schur_eq_propagator`, `isUnit_det_schur`, `isUnit_det_of_c0`, `constHom_mul_inv`, `inv_coarse_eq_propagator`, `det_c0_coarse_ne_zero`, `compP`, `compPd`, `accum`, `compP_zero`, `compP_succ`, `compPd_zero`, `compPd_succ`, `accum_zero`, `accum_succ`, `inv_tower_eq_propagator`, `logDetJet2_tower_of_bottom`, `nsq`, `reForm`, `PosRe`, `re_star_mul_self`, `re_star_dotProduct_self`, `re_star_dotProduct_comm`, `star_dotProduct_conjTranspose_mulVec`, `nsq_nonneg`, `nsq_pos`, `nsq_add_le`, `reForm_add`, `reForm_smul_conjTranspose_mul`, `reForm_nonneg_of_posRe`, `det_ne_zero_of_posRe`, `posRe_add_smul`, `rungOp`, `coarseOp`, `schurMin`, `rungOp_mulVec_schurMin`, `coarseOp_mulVec`, `mulVec_schurMin`, `schur_form_aux`, `reForm_coarseOp`, `posRe_coarseOp`, `reForm_rungOp_schurMin`, `reForm_coarseOp_eq_sub`, `reForm_coarseOp_le`, `reForm_coarseOp_ge`, `map_c0_add`, `map_c0_sub`, `map_c0_mul`, `map_c0_inv`, `map_c0_rung`, `map_c0_coarse`, `posRe_tower`, `logDetJet2_tower_of_posRe`, `inv_tower_eq_propagator_of_posRe` | `PropagatorFormOfTheGaussianTelescopeAndItsCoercivityDownTheTower4D` |
| `posRe_of_eigenbasis`, `planeUs_eq_conjTranspose`, `lamReal`, `lamOf_complex_eq`, `lamReal_pos`, `posRe_opMat_c0`, `posRe_vecOp_c0`, `posRe_ghOp_c0`, `logDetJet2_telescope_of_posRe`, `posRe_coarse_of_posRe`, `logDetJet2_vecOp_telescope`, `logDetJet2_ghOp_telescope`, `posRe_coarse_vecOp`, `posRe_coarse_ghOp` | `FreeOperatorsOfTheOneLoopInstrumentHaveAFormOfPositiveRealPart4D` |
| `posRe_of_floor`, `le_floor_step`, `floor_coarseOp_of_floor`, `floor_tower`, `ceiling_tower`, `floor_rung_tower`, `window_tower` | `TheWindowOfTheFormIsKeptAtEveryLevelOfTheGaussianTower4D` |
| `cube_pathReading_real`, `cube_pathReading_matrix`, `pathReadPenalty`, `flat_pathBlock_floor` | `FlatFormWithThePathBlockReadingHasAFloorUniformInTheBox4D` |
| `c0_prod`, `jetLog2_one`, `jetLog2_prod`, `map_c0_blockDiagonal`, `det_c0_blockDiagonal_ne_zero`, `logDetJet2_blockDiagonal`, `blockDiagonal_mulVec_apply`, `reForm_blockDiagonal`, `posRe_blockDiagonal`, `posRe_blockDiagonal_vecOp_c0`, `posRe_blockDiagonal_ghOp_c0`, `sum_logDetJet2_vecOp_eq_telescope`, `sum_logDetJet2_ghOp_eq_telescope` | `TelescopeOfOneBlockStepOnTheDirectSumOfTheInstrumentsTriples4D` |
| `jetAdjoint`, `map_c0_jetAdjoint`, `aliasTriple`, `pathP`, `pathPgh`, `sum_logDetJet2_vecOp_pathBlock`, `sum_logDetJet2_ghOp_pathBlock`, `posRe_coarse_vecOp_pathBlock` | `PathBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D` |
| `frobNormSqC_le_two_add`, `flat_blockSum_perturbed_floor` | `FloorOfTheRungUnderABlockSumReadingPlusAFlatBoundedPart4D` |
| `blockCoord1D_succ`, `blockSiteEquiv_step`, `sum_blockCorner_le`, `frobNormSqC_real_smul`, `frobNormSqC_sum_le`, `frobNormSqC_sub_le`, `pathCorner`, `transportTerm`, `stapledTransport`, `stapledReading`, `flatPart`, `sum_twoStep_le`, `flatPart_nonneg`, `sum_stapledTransport_le`, `flat_stapled_floor`, `sum_blockMean_le` | `StapledBlockReadingAtTheIdentityAndTheFloorOfItsRung4D` |
| `topC`, `topCd`, `push`, `topC_zero`, `topC_succ`, `topCd_zero`, `topCd_succ`, `push_zero`, `push_succ`, `push_sub`, `descend`, `descend_succ`, `inv_descend`, `stepDefect`, `inv_descend_succ_sub`, `reForm_sub`, `reForm_conj`, `map_c0_topCd`, `nsq_topC`, `reForm_inv_top_succ_sub_le`, `tendsto_reForm_inv_top` | `TopOfTheGaussianTowerSettlesAtAGeometricRate4D` |
| `map_c1_mul`, `map_c2_mul`, `LevelNorm`, `jn`, `jn_nonneg`, `jn_mul_le`, `norm_entry_le`, `jn_sandwich_le`, `topInv`, `jn_topInv_succ_sub_le`, `reForm_ofReal_smul_one`, `reForm_inv`, `reForm_step_c0`, `floor_push_c0`, `floor_topInv`, `tendsto_reForm`, `logDetJet2_inv`, `tendsto_logDetJet2_of_components`, `exists_tendsto_of_norm_succ_sub_le`, `tendsto_logDetJet2_top`, `exists_weight`, `tendsto_logDetJet2_top_of_bounds` | `SecondOrderCoefficientAtTheTopOfTheGaussianTowerConverges4D` |
| `walkEnd`, `walkPos`, `walkRead`, `walkEnd_fst`, `walkPos_append`, `walkEnd_append`, `walkEnd_mul_fac`, `walkEnd_one`, `walkEnd_const`, `sum_single_mul`, `sum_walkRead_mul`, `nxt0`, `prv0`, `nxt0_prv0`, `prv0_nxt0`, `inx`, `ipv`, `inx_ipv`, `ipv_inx`, `bd`, `bd_mul_bd`, `sgnFac`, `cstFac`, `hlfFac`, `jexp_c0`, `jexp_true_c1`, `jexp_false_c1`, `jexp_c2`, `jexp_false_mul_true`, `jexp_zero`, `hlf_false_mul_true`, `hlf_true_mul_false`, `hlfFac_c0`, `sgnFac_mul_self`, `cstFac_mul`, `adjFac`, `adjFac_inv_mul`, `adjFac_one_charged`, `adjFac_one_neutral`, `adjFac_zero`, `adjFac_two`, `adjFac_three`, `outList`, `backList`, `stapledWalk`, `walkEnd_sgn_fwd`, `walkEnd_sgn_bwd`, `cond_iff`, `walkEnd_sgn_out`, `walkEnd_sgn_back`, `walkEnd_sgn_stapled`, `walkEnd_const_stapled`, `wires`, `wires_card`, `avg`, `avg_congr`, `avg_const`, `avg_add_mul`, `sum_avg_mul`, `avg_c0`, `dblPos`, `endPos`, `phE`, `conj_phE_mul`, `pathRead`, `pathEnd`, `pathHalfP`, `pathHalfM`, `planeEnd`, `pathHalfP_mul_pathHalfM`, `walkEnd_c0_one`, `halfMeanP`, `halfMeanM`, `halfMeanP_mul_recip`, `halfMeanM_mul_recip`, `walkPos_stapled`, `pathEnd_eq`, `sum_pathRead_mul`, `pathWeight`, `stapledP`, `coarseStep`, `avg_pathRead_mul`, `stapledP_mul_grad`, `walkRead_two`, `pathRead_wire0`, `pathHalfP_c0`, `pathHalfM_c0`, `halfMeanP_c0`, `halfMeanM_c0`, `pathWeight_c0`, `coarseStep_c0`, `sum_logDetJet2_vecOp_stapledBlock`, `posRe_coarse_vecOp_stapledBlock` | `StapledBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D` |
| `fsq`, `fsq_nonneg`, `skew_entries`, `fsq_cast`, `det_eq_half_fsq`, `mul_self_of_skew_traceless`, `centreMat`, `scale_sq`, `centreMat_conjTranspose_mul`, `centreMat_det`, `centreMat_conj`, `condStepHol_gauge`, `transEnd`, `fwdTransPath_gauge`, `condStepSite_apply`, `step_cond_iff`, `transEnd_apply`, `fineLiftGauge_cell`, `fwdTransPath_blockLift`, `mat`, `mat_mul`, `mat_conjTranspose_mul`, `mat_mul_conjTranspose`, `mat_inv`, `trace_mat_conjTranspose`, `cellMean`, `cellSkew`, `cellSkew_conjTranspose`, `trace_cellMean_conjTranspose`, `cellSkew_trace`, `blockCentre`, `mat_blockCentre`, `cellMean_blockLift`, `blockCentre_blockLift`, `continuous_fsq`, `continuous_centreMat`, `continuous_mat`, `continuous_condStepHol`, `continuous_fwdTransPath`, `continuous_cellMean`, `continuous_cellSkew`, `continuous_blockCentre` | `BlockCentreOfSU2FromTheTransportsOfACell4D` |
| `integral_gaugeTransform4D`, `integral_centred_shift`, `integral_centred_stapledBlockKer`, `integral_centred_stapledBlockKer_su2` | `HaarIdentityOfTheCentredStapledKernel4D` |
| `ratio_bound`, `peak`, `peak_difference`, `peak_deriv`, `radial_response`, `ratio_over_argument_antitone`, `log_integral_sandwich`, `chi`, `pathColumn`, `pathRadius`, `align`, `normalizer_eq`, `radius_le_one`, `stapled_peak_expansion`, `log_kernel_expansion`, `dispersion`, `dispersion_eq`, `radius_nonneg`, `log_kernel_dispersion` | `SU2StapledNormalizer4D` |
| `before`, `meet`, `pathCorner_eq_meet`, `weight`, `beforeW`, `card_before`, `etaCount`, `cellCount`, `sum_paths_eq_sum_cells`, `rowB`, `rowT`, `cellCount_univ`, `cellCount_face`, `rowR`, `sum_rowR_sq`, `cellDiff`, `sum_transportTerm_eq`, `centreTransport`, `centredTransport`, `centredReading`, `centredReading_eq`, `centredTransport_eq_rows`, `frobNormSqC_sum_smul_le`, `sum_rowR_div_sq`, `stepEquiv`, `sum_block_le`, `sum_cellDiff_le`, `sum_centredTransport_dir_le`, `sum_centredTransport_le`, `flat_centred_floor`, `siteGrad`, `cornerN`, `cornerN_zero`, `cornerN_four`, `cornerN_succ`, `blockDiff`, `transportTerm_siteGrad`, `sum_transportTerm_siteGrad`, `sum_orders_siteGrad`, `sum_corners_siteGrad`, `sum_cube_split`, `sum_block_siteGrad`, `stapledReading_siteGrad`, `centreTransport_siteGrad`, `cellMean`, `centredReading_siteGrad` | `CentredStapledReadingAtTheIdentityItsRowsAndTheFloorOfItsRung4D` |
| `sum_rowR_corner`, `sum_rowR_mul`, `rowCoef`, `sum_rowCoef_corner`, `sum_rowCoef_mul`, `sum_sq_affine`, `cell_quadratic`, `centredAdjR`, `centredAdjR_block`, `sum_fine_links_eq`, `sum_centredAdjR_sq_le`, `centredReadR`, `sum_pair_comm`, `duality_dir`, `duality_shift`, `duality_trans`, `duality_left`, `duality_right`, `centred_duality`, `sum_centredReadR_sq_le`, `sum_comm_two_two`, `centredReading_apply`, `centredReading_re`, `centredReading_im`, `sum_centredReading_le` | `GramOfTheRowsOfACellAndTheContractionOfTheCentredReading4D` |
| `dev_mul_le`, `lin_mul_le`, `dev_star`, `dev_add_star_le`, `lin_star_le`, `real_smul_eq`, `rho_mem`, `dev`, `condStepHol_dev`, `four_group_lin`, `fwdTransPath_lin`, `staple_group_lin`, `stapledPathHolonomy_lin`, `pathAvg`, `pathAvg_add`, `pathAvg_sub`, `pathAvg_conjTranspose`, `pathAvg_const`, `frobNorm_pathAvg_le`, `card_ends`, `card_face_ends`, `cellLin`, `cellMean_eq`, `cellMean_lin`, `cellSkew_lin`, `frobInner_self_eq_fsq`, `blockCentre_lin`, `centre_group_lin`, `centredPath`, `centredLinPath`, `centredPath_lin`, `centredLin`, `linStapledAvg_eq`, `centredPathMean`, `centredPathMean_lin`, `centredLin_eq_rows`, `stapledLinkAct_centred`, `stapledLinkAct_centredField` | `DerivativeOfTheCentredPathOfSU2AtTheIdentity4D` |
| `blockSite4D_eq`, `dblSite4D_eq`, `condStepSite_block`, `condStepSite_corner`, `linFwdTrans_eq`, `linFwdTrans_sub_eq`, `cellFwdTransAvg_sub_eq`, `cellLin_sub_eq`, `cellLongWireAvg_eq`, `centredLin_eq_centredReading`, `frobNormSqC_eq`, `sum_centredLin_le`, `flat_centredLin_floor`, `centredLin_siteGrad`, `centredPathMean_reading`, `centredPathMean_rows` | `CentredReadingIsTheDerivativeOfTheCentredPathOfSU24D` |
| `avgC`, `avgC_congr`, `sum_avgC_mul`, `avgC_add_mul`, `avgC_c0`, `outRead`, `outEnd`, `outPos`, `outHalfP`, `outHalfM`, `outHalfP_mul_outHalfM`, `outHalfP_c0`, `outHalfM_c0`, `sum_outRead_mul`, `cenP`, `cenM`, `cenI`, `den`, `denc`, `cenP_c0`, `cenM_c0`, `cenI_c0`, `den_c0`, `denc_c0`, `den_mul_recip`, `denc_mul_recip`, `cenTurn`, `cenTurnInv`, `cenTurn_mul_inv`, `cenWeight`, `cenRow`, `cenGrad`, `sum_cenRow_mul`, `recip_c0_of_c0`, `cenWeight_c0`, `cenTurn_c0`, `cenTurnInv_c0`, `centredStep`, `centredP`, `gaugePar`, `centredP_mul_grad`, `centredStep_c0`, `outPlane`, `outEnd_eq`, `half_add_half`, `gaugePar_charged`, `charged_weights`, `gaugePar_neutral`, `neutral_weights`, `sum_logDetJet2_vecOp_centredBlock`, `posRe_coarse_vecOp_centredBlock` | `CentredBlockMapOnTheOneLoopInstrumentAsAMatrixOfJets4D` |
| `sum_walkRead_nil`, `sum_walkRead_cons_fwd`, `sum_walkRead_cons_bwd`, `sum_walkRead_append`, `sum_walkRead_proj`, `prevSite`, `shift_prevSite`, `prevSite_shift`, `boxWalk`, `boxEnd`, `boxWalk_nil`, `boxWalk_fwd`, `boxWalk_bwd`, `boxWalk_append`, `boxEnd_nil`, `boxEnd_fwd`, `boxEnd_bwd`, `boxEnd_append`, `boxWalk_out`, `boxEnd_out`, `boxWalk_back`, `boxWalk_stapled`, `linCondStep_apply`, `linFwdTrans_apply`, `linStapledPath_apply`, `dblCoord_succ`, `transEnd_dbl`, `transEnd_dbl_shift`, `linStapledPath_eq_boxWalk`, `boxRead`, `centredReading_apply_boxRead`, `sum_normSq_boxRead_le`, `chainPos`, `halfSign`, `planePhase`, `sgn0`, `cst0`, `fac0`, `val_add_one`, `chainPos_shift`, `sign_step`, `pow_val_add_one`, `planePhase_shift`, `chainPos_back`, `fac0_mul`, `planePhase_back`, `boxWalk_plane`, `map_walkRead`, `sum_walkRead_scale`, `adjFac_c0`, `pathRead_c0`, `outRead_c0`, `chainSum`, `sum_centredP_c0`, `sum_zmod_val`, `sum_zmod_mod`, `headTail`, `sum_chainPos`, `sum_sq_orth`, `sum_normSq_orth`, `hadE`, `had_orth`, `had_orth_real`, `shift_bij`, `chainPos_iter`, `planePhase_iter`, `bitShift`, `bitShift_bij`, `chainPos_bitShift`, `planePhase_bitShift`, `normSq_planePhase`, `phE_alias`, `phE_pow`, `normSq_of_conj_mul`, `normSq_aliasUnit`, `aliasWave`, `aliasWave_bitShift`, `normSq_aliasWave`, `aliasComb`, `aliasComb_bitShift`, `sum_eps_normSq_aliasComb`, `sum_normSq_aliasComb`, `planeField`, `sum_normSq_planeField`, `sum3_comm`, `dbl_shift`, `boxWalk_sum`, `boxWalk_plane_chainSum`, `val_dbl`, `chainPos_dbl`, `chainPos_dbl_shift`, `planeEnd_c0`, `aliasSum`, `aliasEnd`, `sum_centredP_c0_alias`, `neg_one_pow_even`, `aliasWave_dbl`, `aliasWave_dbl_shift`, `boxWalk_planeField`, `boxRead_planeField`, `sum_normSq_boxRead_planeField`, `sum_normSq_centredP_c0_le`, `gradW`, `planeField_shift`, `flatFeynmanForm_planeField`, `floor_centredP_c0` | `InstrumentAtZeroAmplitudeReadsThePeriodicBoxOnPlaneWaves4D` |
| `diffMat`, `diffMat_mulVec`, `chain_wave_step`, `diffSym`, `diffMat_mul_planeU`, `eq_of_conj_eq`, `conj_diffMat`, `sum_star_diffSym`, `vecOp_c0_eq_sum`, `reForm_conjTranspose_mul`, `reForm_vecOp_c0`, `sum_gradW_eq_reForm`, `floor_rungOp_centredP` | `FloorOfTheFluctuationOperatorOfTheCentredRungOnTheInstrument4D` |
| `sandwich_sub_inv`, `stepDefect_eq`, `jn_topInv_succ_sub_le_growing`, `tendsto_logDetJet2_top_growing`, `exists_weight_growing`, `tendsto_logDetJet2_top_of_growing_bounds` | `SecondOrderCoefficientAtTheTopConvergesUnderAGrowingDefectBound4D` |
| `map_c1_add`, `map_c2_add`, `map_c1_one`, `map_c2_one`, `map_c0_smul`, `mul_mul_eq_zero_of_c0`, `freeProp`, `map_c0_freeProp`, `map_c1_freeProp`, `map_c2_freeProp`, `map_c0_one_sub_freeProp_mul`, `map_c0_one_sub_mul_freeProp`, `map_c1_one_sub_freeProp_mul`, `map_c2_one_sub_freeProp_mul`, `inv_eq_neumann_mul_freeProp`, `inv_eq_freeProp_mul_neumann`, `map_c0_sandwich`, `jn_add_le`, `jn_assembly_le`, `stepDefect_eq_free`, `jn_neumann_le`, `jn_stepDefect_le`, `tendsto_logDetJet2_top_of_free_bounds` | `OneStepDefectFromTheIntertwiningDefectBetweenTheFreePropagators4D` |
| `energy`, `logDensity`, `density`, `cost`, `density_normalized`, `tilt_identity`, `angular_log_mgf`, `mean_eq`, `angular_covariance`, `angular_compensation`, `wilson_angular_mean`, `wilson_insertion` | `AngularCompensationInTheWilsonBlock4D` |
| `map_c0_centred_variable_rung`, `centred_vector_step`, `floor_centred_variable_rung` | `VariableSharpnessStepOfTheCentredMapOnTheInstrument4D` |
| `norm_entry_le_opNorm`, `opNorm_one_le`, `opNorm_le_of_sum_normSq_le`, `opLevelNorm`, `opLevelNorm_apply`, `jn_opNorm_one_le`, `jn_opNorm_const_smul_one_le`, `tendsto_logDetJet2_top_of_free_bounds_opNorm`, `opNorm_centredP_c0_le`, `opNorm_normalised_centredP_mul_adjoint_le` | `OperatorNormOfMatricesIsALevelNormOfTheGaussianTower4D` |
| `rungPartD_nonTree_haar_parity_twoLoop_cumulant`, `rungPartD_zero_beta_and_abelian_beds`, `rungPartD_caswellJones_51_div_121_unifies_S1_and_S6` | `UVScoreboardSeamFastCoolAndTwoLoopRung4D` |
| `faithfulPlaq_bch_curv_bound`, `lieSchurSaddle`, `lieSchurSaddle_frobNorm_and_square_completion`, `multiplicative_saddle_action_cubic_sandwich`, `faithful_multiscale_polymer_and_l1_flow_bound` | `FaithfulCurvedBCHAndIteratedPolymerFlow4D` |
| `faithfulNonTreeSaddlePullback`, `sharp_doubled_cover_nonTreeHess_log_det_diff_le`, `faithful_curved_saddle_integral_two_sided_sandwich` | `FaithfulCurvedSaddleIntegralAndDeckDet4D` |
| `deck_general_fiber_log_det_eq_and_combesThomas_le`, `truncated_euclBall_gaussian_det_sandwich`, `faithful_curved_saddle_closedForm_det_sandwich`, `faithful_betaIndexed_gradedTower_unboundedCold` | `SingleStepCurvedSaddleAndClusterPushforward4D` |
| `curvOrthogQuad4D_eq_sum_grad_sq`, `dyadic_subdiv_plaq_marginal_eq_one`, `dyadic_subdiv_grad_contraction_eq_quarter`, `polymerBanachNorm_reblock_le_half`, `kp_lattice_reblock_step_unconditional` | `SymanzikPolymerLatticeReblock4D` |
| `symanzikRect_and_patch_twoChannel_contraction` | `DyadicWrappingMonotonicityAndPolymerReblockStep4D` |
| `faithful_twoLoopSchedule_formB_of_gradedBudgetExit` | `SmallFieldPolymerReblockAndFormBWeld4D` |
| `iterated_fineCube_twoLoop_exit_from_bareWilson` | `IteratedFineCubeScheduleAndColdBoxFloor4D` |
| `orbitCovLapQuad4D_nonneg_and_landau_neg_witness`, `boxMomentumRenyi2Cube_cold_one_and_six_species`, `faithful_banachPolymer_formB_and_momentumCold_weld` | `IntrinsicOrbitLaplacianAndBanachStep4D` |
| `stapled_smallFieldDomain_l1_bootstrap` | `CoarseSmallFieldCutoffAndPeierlsMismatch4D` |
| `threeZone_stapled_l1_bootstrap` | `BalabanThreeZoneCutoffAndDressedAnnulus4D` |
| `symanzikRect_deficit_le_eight_wilsonDeficit`, `dressedExit_cutoffRemoval_to_generalRangeExit` | `SymanzikRectDominationAndDressedCutoffRemoval4D` |
| `stepStapledWeight_eq_nonTreeChart_add_tail`, `stepStapledNonChartTail_l1_le` | `NonTreeChartLocalizationAndSaddleSplit4D` |
| `peierls_plaqAnimal_and_summedCluster_exp_le_evenBox` | `Stride5OneLoopResetAndLocalCubePeierlsDischarge4D` |
| `coarseBlockBg_wilsonAction_eq`, `coarseSmallFieldCutoff_eq_one_on_chartBall` | `CoarseBlockBackgroundActionAndChartCutoff4D` |
| `cellPolymerZoneWeight_partition_of_unity`, `stepStapledWeight_eq_chart_add_exactNonChart_sum`, `volumeFree_cellNonChart_threshold_and_measure_countkill` | `LocalCellPolymerPartitionAndVolumeFreeNonChart4D` |
| `nonAbelian_plaq2x2_quarterRoot_exact` | `SmoothQuarterAngleBackgroundAndSaddleRelaxation4D` |
| `covSmoothQuarterConfig_coarse_gauge_covariant`, `covSmoothQuarterNonTree`, `covSmoothQuarterNonTree_wilsonDeficit_relaxation_le`, `covSmoothQuarterNonTree_symanzikRect_relaxation_and_chart_nesting` | `CovariantQuarterSaddleActionAndNonlinearRelaxation4D` |
| `wilsonDeficit_fluctuation_twoSided_expansion_noAbg`, `wilsonCovTadpole_eq_sum_link_eom` | `CurvedQuarterSaddleFluctuationExpansion4D` |
| `covSmoothQuarter_stapledBlockKer_cancel_eighth_le`, `covSmoothQuarter_normalized_stapledSaddle_pullback` | `CurvedStapledKernelNormalizationAndGaussianSaddle4D` |
| `curvedQuadHessMat_one_coercive`, `gaussTail_lt_one_iff`, `coordinates_lt_of_gaussTail_lt_one`, `covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_coercive`, `haarExpJacobian_log_bound_of_simple` | `CurvedGaussianDetEvaluationAndOddTaylorFlow4D` |
| `coarseCurvVec_one`, `covSmoothQuarterConfig_one`, `intraBlockTreeGauge_one`, `extendTreeOne_covSmoothQuarterNonTree_one`, `curvedQuadHessMat_reference_coercive`, `hco_one_of_le` | `UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D` |
| `covariant_nonTree_plaq_stapled_sum_le`, `curvedQuadHessMat_coercive_of_intraBlock_near_one`, `curvedQuadHessMat_smoothBackground_coercive`, `curvedQuadHessMat_smoothBackground_coercive_of_wilsonDeficit`, `covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich_of_smallDeficit`, `nonTree_sub_smoothBackground_le_of_plaq_and_stapled`, `mem_chartSet_of_plaq_and_stapled`, `blockIntegrand_le_of_not_mem_chartSet`, `frobNorm_smoothBackground_sub_coarseBlockBg_le`, `mem_nonTreeChartRegion_of_mem_chartSet`, `mem_chartSet_of_mem_nonTreeChartRegion`, `setIntegral_compl_chartSet_le_stepStapledNonChartTail`, `stepStapledChartPart_between_chartSet_integrals` | `CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D` |
| `curvedQuadHessMat_quadForm_exists` | `CurvedGaussianDetEvaluationAndOddTaylorFlow4D` |
| `covSmoothQuarter_stapledPath_reduction_of_gradBound`, `covSmoothQuarter_stapledWireDeficit_eighth_le_of_gradBound` | `CurvedQuarterSaddleFluctuationExpansion4D` |
| `det_sub_rankM_proj_ge`, `spd_gaussian_product_ball_tail_bound`, `covSmoothQuarter_normalized_effectiveAction_detRatio_rankMTail_sandwich`, `covSmoothQuarter_rankMTail_sandwich_of_simple`, `curvedQuadHessMat_smallLink_spectral_sandwich`, `curvedQuadHessMat_smallLink_linearTransport_detRatio`, `fullBlockIntegral_log_ratio_of_smallChart_and_complement`, `fullBlockIntegral_complement_ratio_of_action_gap` | `BlockIntegralRankMTailAndLinearTransport4D` |
| `posDef_logDet_and_trace_bounds_of_form_sandwich` | `CurvedGaussianDetEvaluationAndOddTaylorFlow4D` |
| `curvedQuadHessMat_smallLink_logDet_and_trace_bounds`, `frobNorm_smoothBackground_sub_one_le_of_links_near_one`, `curvedQuadHessMat_smoothBackground_logDet_and_trace_bounds` | `TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D` |
| `covSmoothQuarter_normalized_stapledSaddle_pullback_of_gradBound`, `covSmoothQuarter_effectiveAction_detRatio_rankMTail_of_gradBound`, `curvedQuadHessMat_twoBg_spectral_sandwich`, `curvedQuadHessMat_smoothBg_vs_coarseBlockBg_linearTransport_detRatio`, `curvedQuadHessMat_smoothBg_vs_coarseBlockBg_logDet_and_trace_bounds`, `curvedQuadHessMat_gaugeTransform_det_eq`, `setIntegral_compl_chartSet_wilson_le_peierls`, `stepStapledWeight_wilson_log_ratio_sandwich_of_gradBound` | `CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D` |
| `stapledLinkNorm_ge_haarBumpMass_mul_exp_stapledLinkAct`, `stapledLinkKer_le_linkKerCap`, `stapledBlockKer_le_pow_linkKerCap`, `haarBumpMass_ge_half_inv_pow`, `linkKerCap_le_two_mul_pow_mul_exp`, `linkKerCap_at_inverse_scale_le`, `blockIntegrand_le_chartComplementCap_of_not_mem_chartSet`, `setIntegral_compl_chartSet_wilson_le_chartComplementCap`, `stepStapledWeight_wilson_eq_chartSet_add_compl`, `stepStapledWeight_wilson_log_ratio_le_max_compl_ratio`, `stepStapledNonChartTail_eq_sum_exactNonChartSector`, `setIntegral_compl_chartSet_wilson_le_sum_exactNonChartSector_add_roughCap`, `stepStapledWeight_wilson_log_ratio_sandwich_relative`, `covSmoothQuarter_chartIntegral_absolute_bounds_of_gradBound`, `stepStapledWeight_wilson_log_ratio_sandwich_closedForm` | `BlockStepComplementWithSmallBallNormalizerAndCellwiseTail4D` |
| `curvedQuadHessMat_isSymm_and_quadForm_eq`, `covSmoothQuarter_normalized_effectiveAction_detRatio_sandwich`, `posDef_logDet_oddTaylor_upper_bound`, `posDef_linearTransport_half_thirdOrder_bound`, `linearTransport_jensen_freeEnergy_upper_bound` | `CurvedGaussianDetEvaluationAndOddTaylorFlow4D` |
| `nonTree_plaq_stapled_quadratic_coercive`, `chartPullback_log_det_cancels_jacobian`, `hasDerivAt_log_coarseBoltzmann4D_stapled_oneParam`, `nielsenHughes_spin1_minus_orbital_eq_11_div_3` | `OneLoopBackgroundDetShift4D` |
| `coverSite4D_wilsonAction4D_eq_two_mul`, `doubled_cover_log_det_diff_le`, `nonTree_curved_haar_enhanced_coercive`, `smallField_fibre_and_peierls_swapDefect_le` | `SmallFieldBrascampLiebFibre4D` |
| `stapledLinkKer_bch_quadratic_wire_weld`, `torus_bloch_walsh_plancherel`, `covariant_walsh_fiber_curl_ge_two_normSq`, `stapledBlockKer_hessian_walsh_coercive` | `CovariantStapledHessianWeld4D` |
| `nonTreeHessMat_spectral_bounds`, `doubled_cover_nonTreeHess_log_det_diff_le`, `simpleLie_curved_nonTreeHess_log_det_diff_le`, `concrete_nonTreeHess_bochner_swap_le`, `nonTreeContractionFactor_bounds`, `nonTreeHess_log_det_error_tendsto_zero` | `IntraBlockFibreWeld4D` |
| `dressedBoltzmann4D_pullbackConfig4D_eq_sq`, `matrix_inv_exp_decay_beta_uniform`, `nonTreeFlatHessian4D_coercive` | `DressedBlockedTheory4D` |
| `nonTreeHessMat_inv_exp_decay`, `concrete_nonTree_smallField_and_peierls_swapDefect_le`, `stapledStepBound_of_concrete_nonTreeHess_decomp`, `concrete_nonTree_bochner_two_point_exp_decay`, `brascampLieb_interval_var_le`, `holley_stroock_var_le` | `IntraBlockHessianDecay4D` |
| `symm_matrix_inv_exp_decay_arcosh`, `parity_reaches_demkoMossSmithRate`, `quadFormMat_nonTreeHessMat_ge_sharpCoercivity`, `nonTreeHessMat_inv_sharp_decay`, `sharpSchurCoarseMat_offDiag_exp_decay` | `SharpNonTreeCombesThomas4D` |
| `schurCoarseMat_gaussian_integral_pushforward`, `schurCoarseMat_offDiag_exp_decay`, `schurStepMat_plaquette_sandwich`, `mobiusCluster_sum_eq_log_ratio`, `mobiusCluster_locality_and_shift`, `extractedDecomposition_exact`, `reblockPolymerActivity_banach_contract_general`, `gaussianSchur_pinned_banach_and_wrap_bounds` | `BlockedWeightSchurExtraction4D` |
| `multicomp_schurCoarseMat_gaussian_pushforward`, `multicomp_doubled_cover_gaussZ_log_ratio_le`, `curved_nonTree_schur_integral_two_sided_sandwich`, `schurDressedTube_oneStep_of_curved_decomp` | `CurvedSchurSaddlePushforward4D` |
| `jointIntraBlockQuad_pull`, `two_mul_jointIntraBlockQuad_meanFluct_le`, `quadFormMat_schurCoarseMat_pullField`, `two_mul_quadFormMat_schurCoarseMat_meanField_le`, `quadFormMat_schurCoarseMat_pullField_meanField_le`, `exp_schur_pullField_eq_sq`, `exp_schur_le_exp_schur_meanField_sq`, `sum_pullField_schurCoarseMat_pullField`, `abs_two_mul_log_gaussian_blockWeight_sub_log_pullField_le`, `gaussian_blockWeight_sq_le_exp_mul_pullField`, `gaussian_blockWeight_pullField_le_exp_mul_sq`, `gaussian_blockWeight_le_exp_mul_meanField_sq` | `SchurFormOfTheBlockStepAtThePeriodicImageOfAHalfBoxField4D` |
| `schurSaddle_sharp_sup_le`, `sharpNonTree_reblock_banach_half_contract`, `gaussianSchur_sharp_pinned_banach_and_wrap_bounds` | `SharpSchurPolymerContraction4D` |
| `stepStapledWeight_eq_nonTreeChart_add_tail`, `stepStapledNonChartTail_l1_le`, `threeZone_chartBootstrap_l1_le` | `NonTreeChartLocalizationAndSaddleSplit4D` |
| `coarseBlockBg_plaquetteHolonomy_eq`, `coarseBlockBg_symanzikRectAction_eq`, `chartSaddle_sandwich_to_threeZone_l1` | `CoarseBlockBackgroundActionAndChartCutoff4D` |
| `stepStapledMultiCellNonChartTail_l1_le`, `umcp3_multiCell_polymer_peierls_to_fine_zone_l1_le`, `stepStapledRegionNonChartTail_l1_le` | `LocalCellPolymerPartitionAndVolumeFreeNonChart4D` |
| `swapDefect4D_eq_su2FatKeptCoarse`, `swapDefect4D_eq_unitKeptCoarse` | `KeptWireFatBlockRGKernel4D` |
| `fejerCellFormSq4D_bounds_and_nyquist_kill`, `multiscale_twoLoop_polymer_epsTr_transfer_weld` | `StapledPolymerTwoLoopTrajectoryAndTransfer4D` |
| `two_mul_abs_plaqCrossPairing_le_sqrt2_add_one`, `two_mul_plaqCrossPairing_sharp_witness`, `onePlaq_sqrt_curvature_bound`, `lattice6_plaquette_sqrt_curvature_bound`, `task6_corrected_sqrt_thresholds`, `task6_corrected_sqrt_thresholds_with_gauge`, `task6_fibre_floor_at_one_millionth` | `SquareRootPlaquetteCurvatureAndTask6Fix4D` |
| `logZ_taylor`, `logZ_rectangle` | `LogBlock` |
| `fibre_weight`, `score_obs`, `tilt_score`, `pushLog_taylor`, `pushLog_mixed`, `iterated_mixed` | `WilsonBlock` |
| `tilt_sum`, `tilt_center`, `radius_le`, `boxSum_error` | `WilsonTilt` |
| `density_sandwich`, `chart_integral_sandwich` | `WilsonChart` |
| `cos_on_two_links`, `cos_para_color`, `six_with_cos`, `off_floor_with_cos` | `WilsonCosine` |
| `trace_product_nn`, `trace_cos_nonpos`, `pos_of_floor`, `determinant_with_cos` | `WilsonDeterminant` |
| `bkarEquivIndicatorMat`, `bkarLayeredInterpMat`, `bkarWeakenedCov`, `bkar_ultrametric_interp_posSemidef_and_nonPsd_foil`, `bkar_single_root_peeling_ftc`, `bkarPartitions`, `bkarHardCoreConfigs`, `bkar_cluster_peeling_eq_partition_and_hardCore_polymer_sum`, `bkarPolymerSystem`, `bkar_pinned_kp_depth_bound_volume_independent`, `bkarLiftClusterHalfToFull`, `bkar_doubled_cover_short_exact_cancel_and_sfbl4_discharge`, `bkar_massless_zero_decay_volume_divergence_foil`, `bkar_su2_su3_u1_smallField_cluster_and_sfbl4_weld_4D` | `BrydgesKennedyForestFormulaAndSmallFieldCluster4D` |
| `kpTailCutoffLogVol`, `kpTruncatedPatchPotential`, `kpTruncatedClusterSplit_uniform_patch_and_tail`, `kpCutoffZero_volume_collapse_foil`, `exp_sub_one_abs_le_two_mul_abs`, `umst4c_pureExponent_weakenedStepRecord_of_kpTail`, `umst4c_additive_wall_eliminated_by_truncated_patch`, `kpTruncatedPatch_mandatoryCover_exitTube_projection`, `kpTruncatedPatch_hotWilson_exclusion`, `kpTruncatedPatch_scoped_poincare_cold_bridge`, `l3Line_twoLoop_sweetSpot_step_closure_4D`, `tcpe_su2_and_su3_anchor_and_candor` | `TruncatedClusterPatchExponentiationAndUMSTDischarge4D` |
| `involutionEvenPart`, `involutionOddPart`, `involutionEvenOdd_symm_and_add`, `evenOdd_logCosh_symmetrization`, `evenOdd_logCosh_jensen_le`, `real_log_cosh_nonneg_and_le_half_sq`, `real_log_cosh_ge_half_sq_sub_twelfth_pow4`, `evenOdd_logCosh_twoLoop_cumulant_bound`, `evenOdd_logCosh_twoLoop_beta_expansion`, `gaussianDomainZ`, `gaussianDomainMeasure`, `isProbabilityMeasure_and_negPreserving_gaussianDomainMeasure`, `gaussian_oneLoop_and_nonGaussian_effAction_upper_bound`, `linkInv4D`, `measurePreserving_linkInv4D`, `all_sun_haar_evenOdd_logCosh_jensen_weld` | `EvenOddLogCoshJensenAndTwoLoopCumulantBound4D` |
| `real_smul_eq_complex_smul`, `sum_bracket_pair_eq_killingBilinear`, `carrierBasis`, `carrierBasis_isFrobOrthonormal`, `carrierBasis_span`, `frobInner_carrierBasis`, `carrierBasis_bracket`, `carrierBasis_killing`, `carrierFrame`, `carrierFrame_T`, `keepsSpan_carrierFrame`, `keepsSpan_carrierFrame_inv`, `carrierField`, `plaquetteHolonomy4D_carrierField`, `wilsonHessMatPara_sq_sum_carrier`, `wilsonHessMatPara_logDet_le_carrier`, `carrierEnergy`, `energy_carrierField`, `off_floor_with_cos_carrier`, `determinant_with_cos_carrier`, `tracelessSkew`, `exists_colorFrame`, `exists_lieSubalgebraFrame_of_dim` | `FrameOfAFaithfulCarrierAndParamagneticWholeField4D` |
| `quadFormMat_add_smul`, `abs_quadFormMat_le`, `quadFormMat_diagonal_const`, `integrable_exp_neg_mul_sum_sq`, `mul_exp_neg_le`, `continuous_quadFormMat`, `hasDerivAt_gaussWeight_line_pointwise`, `hasDerivAt_integral_gaussWeight_line_of_bound`, `hasDerivAt_integral_gaussWeight_line`, `coercive_line_nhds`, `integral_gaussWeight_line_ftc`, `quadFormMat_eq_two_mul_cross_sum`, `integral_gaussWeight_line_ftc_cross`, `restrictIn`, `restrictOut`, `quadFormMat_eq_add_of_block`, `integral_gaussWeight_of_block`, `gaussWeight_first_peeling_step`, `polyGaussConst`, `polyGaussConst_nonneg`, `one_add_pow_mul_exp_neg_le`, `poly_mul_weight_le`, `nonneg_of_polyBound`, `polyBound_mul_form`, `integrable_gaussWeight_of_polyBound`, `abs_integral_gaussWeight_le_of_polyBound`, `continuousAt_integral_gaussWeight_path`, `continuous_integral_gaussWeight_path`, `hasDerivAt_integral_gaussWeight_line_of_polyBound`, `hasDerivAt_integral_gaussWeight_line_poly`, `polyBound_mul_form_pow`, `hasDerivAt_integral_gaussWeight_line_pow`, `integral_gaussWeight_line_ftc_poly`, `integral_gaussWeight_line_ftc_cross_poly`, `gaussWeight_first_peeling_step_poly` | `GaussianWeightAlongALineOfFormsAndTheFirstPeelingStep4D` |
| `DepOn`, `pairFactor`, `clamp01`, `maskTo`, `scaleCross`, `pinchId`, `PolyGrowth`, `Adm`, `quadFormMat_scaleCross_zero`, `quadFormMat_scaleCross`, `coercive_scaleCross`, `quadFormMat_pinchId`, `coercive_pinchId`, `adm_scaleCross`, `adm_pinchId`, `gaussNorm`, `gaussNorm_pos`, `integral_gaussWeight_fullSpace_split`, `coords`, `BlockFactors`, `stopVal`, `partFn`, `act`, `act_zero`, `act_succ`, `linkSum`, `partFn_empty`, `abs_stopVal_le`, `continuous_stopVal_path`, `act_bound_and_continuous`, `act_congr_matrix`, `pairInt`, `linkSumAt`, `peeling_identity`, `polymerAct`, `partFn_peel_at`, `polymerAct_singleton`, `partFn_cluster_expansion` | `GaussianWeightPeelingToEveryDepthAndTheActivitiesOfTheClusters4D` |
| `deficit_eq_half_sin_add_half_cos`, `frobNormSqC_projLie_le`, `su2_one_sub_cosPart`, `su2_frobNormSqC_one_sub_cosPart`, `trace_unitarySinPart_of_det_one`, `su2Coords`, `eq_zero_of_skew_traceless_of_su2Coords`, `plaqSin`, `plaqCosDefect`, `paraEnergy`, `quartRem`, `quartRem_nonneg`, `wilsonPlaq_eq_dim_sub`, `plaqSum_eq_dim_sub_para_sub_quart`, `paraEnergy_eq_hessPara`, `deficit_eq_hessPara_add_quartRem`, `projLie_carrierFrame_of_mem`, `mem_lieAlg_of_skew_traceless`, `plaqSin_mem_lieAlg_of_det_one`, `quartRem_eq_quarter_sum_sq`, `paraEnergy_of_det_one`, `continuous_paraEnergy`, `continuous_quartRem`, `paraSlope`, `quartSlope`, `defectSlope_eq_paraSlope_add_quartSlope`, `paraSlope_eq_hessPara`, `vorticityShift_eq_paraSlope_add_quartSlope`, `defectSlope_of_det_one`, `su2_defectSlope_eq_para_add_quartic`, `siteGauge`, `gaugeDirection`, `gaugeDirection_skew`, `gaugeTransform4D_siteGauge_expUnitary`, `IsLinkGradient`, `sum_frobInnerC_gaugeDirection`, `frobInnerC_covDiv_eq_zero_of_gaugeInvariant`, `covDiv_skew`, `covGaugeFixForm_eq_zero_of_gaugeInvariant`, `totalCurlForm_eq_bochner_add_weitzenbock_of_gaugeInvariant` | `ParamagneticAndQuarticSplitOfTheSlopeAndDivergenceOfInvariantGradients4D` |
| `bsq`, `sum_coords_eq_sum_blocks`, `prod_coords_eq_prod_blocks`, `BlockDom`, `linkExp`, `prod_insert_linkExp`, `blockDom_pairFactor`, `prod_pow_mul_exp_le`, `blockC`, `blockC_succ`, `superR`, `superR_zero`, `superR_zero_le`, `superR_insert_link`, `superR_hasDerivAt`, `linkInt`, `superR_ftc`, `sum_mul_linkInt`, `linkWt`, `link_integral_le`, `sharp_le_weak`, `offBlock`, `integral_exp_neg_diag`, `integrable_exp_neg_diag`, `gaussNorm_eq_prod`, `gauss_ratio_eq`, `blockDom_mul_weight_le`, `abs_stopVal_le_of_blockDom`, `scaleCross_bounds`, `sum_abs_act_succ_le`, `ActBound`, `actBound_link`, `actBound_zero`, `actBound_succ`, `actBound_all`, `sum_pow_card_mul_abs_act_le`, `sum_pow_card_mul_abs_act_le_superR`, `sum_pow_card_mul_abs_act_root_le`, `polymerAct_insert_eq`, `sum_pow_card_mul_abs_polymerAct_le` | `GaussianClusterActivitiesBoundedByTheRowSumsOfTheCouplings4D` |
| `mem_bkarPartitions`, `singleton_mem_bkarPartitions`, `subset_of_mem_bkarPartitions`, `ssubset_of_mem_bkarPartitions`, `eq_of_sum_bkarPartitions_eq`, `act_empty`, `sum_nonempty_pow_card_mul_abs_act_root_le`, `rootAct`, `partFn_peel_root`, `rootAct_singleton`, `polymerAct_eq_rootAct`, `kpAct`, `pinned_sum_kpAct_le`, `kpMajorant_kpAct_le` | `GaussianClusterActivityFromAnyBlockAndThePinnedSum4D` |
| `mul_exp_neg_le_one_sub`, `one_add_mul_exp_neg_le`, `removal_le`, `step_bounds`, `ratio_bounds_of_pinned_sum`, `exp_bounds_of_pinned_sum`, `partRatio`, `partFn_eq_single_mul_add_sum`, `partRatio_rec`, `partRatio_bounds`, `partFn_pos_and_exp_bounds`, `partFn_one_block_bounds` | `GaussianPartitionFunctionOfCoupledBlocksAgainstTheProductOfTheBlocks4D` |
| `mob`, `mob_insert`, `sum_mob_powerset`, `mob_eq_of_sum_powerset`, `mob_congr`, `mob_add`, `mob_smul`, `mob_neg`, `mob_sub`, `mob_sum`, `mob_const`, `ind`, `mob_ind`, `mob_restrict`, `mob_mul`, `mob_eq_zero_of_additive_split`, `mob_image`, `Dom`, `Dom.coeff_nonneg`, `Dom.abs_le`, `Dom.congr`, `Dom.mono_right`, `Dom.add`, `Dom.sum`, `Dom.smul`, `Dom.smul_of_le`, `Dom.mul`, `dom_const`, `dom_ind`, `Dom.pow`, `Dom.of_hasSum`, `Dom.inv_one_add`, `Dom.log_one_add` | `MoebiusCoefficientsOfFunctionsOfSetsAndTheirDomination4D` |
| `PinnedRec`, `PinnedRec.pos`, `PinnedRec.lower`, `PinnedRec.upper`, `PinnedRec.ratio_bounds`, `ratioFn`, `quotFn`, `quotFn_empty`, `quotFn_singleton`, `quotFn_insert`, `PinnedRec.ratioFn_eq`, `dom_ratio_sub_one`, `dom_single_of_dom_ratio`, `dom_quotFn_of_single`, `dom_single`, `dom_log_ratio`, `conn`, `sum_conn_powerset`, `sum_conn_filter_mem`, `conn_image`, `conn_eq_zero_of_mul_split`, `mob_log_sub_log_erase`, `abs_conn_mul_pow_le`, `neg_conn_nonneg`, `sum_abs_conn_le` | `ConnectedCoefficientsOfTheLogarithmOfARecursionWithAPinnedSum4D` |
| `polymerZ_clique_removal`, `blockIncompat`, `clustersIn`, `mem_clustersIn`, `polymerZ_clustersIn_rec`, `hcZ`, `hcZ_empty`, `hcZ_rec`, `eq_hcZ_of_rec`, `sum_abs_conn_mul_pow_le`, `sum_abs_conn_card_ge_le`, `partFn_connected_expansion` | `HardCoreGasOfBlockActivitiesAndTheConnectedExpansionOfTheGaussianBlocks4D` |
| `sum_le_sum_through_blocks`, `sum_abs_card_ge_le`, `log_sub_two_mul_log_eq`, `abs_log_sub_two_mul_log_le` | `ComparisonOfASystemWithItsDoubleFromTheConnectedCoefficients4D` |
| `partFn_union_of_uncoupled`, `partRatio_union_of_uncoupled`, `conn_partRatio_eq_zero_of_uncoupled` | `ConnectedCoefficientsOfTheGaussianBlocksVanishAtUncoupledUnions4D` |
| `pull₀`, `pull₁`, `copyMat`, `copyMat_one`, `quadFormMat_copyMat`, `integral_copyMat`, `gaussNorm_copy`, `partFn_image_of_copy`, `conn_partRatio_image_of_copy`, `abs_log_partFn_sub_two_mul_log_partFn_le` | `GaussianBlocksCarriedToACopyOfTheCoordinates4D` |
| `int_eq_of_intCast_eq`, `SlabCover`, `InWin`, `InDom`, `inDom_add_iff`, `SlabCover.eq_of_inDom`, `Near`, `Linked`, `windowSets`, `liftIn`, `SlabCover.eq_liftIn_or_eq_image_tau`, `SlabCover.card_filter_image_eq_two`, `card_ge_of_meets_every_slab`, `SlabCover.filter_image_eq_empty_of_meets_every_slab`, `SlabCover.card_filter_image`, `mem_windowSets_of_linked`, `card_ge_of_linked_of_notMem_windowSets`, `exists_copyEquiv` | `LinkedSetsOfADoubleCoverWithSlabsAndTheirTwoLifts4D` |
| `Coupled`, `conn_empty`, `linked_of_conn_partRatio_ne_zero`, `CoordCover`, `exists_copies`, `partFn_and_conn_of_window`, `abs_log_partFn_cover_sub_two_mul_log_partFn_base_le`, `abs_log_partFn_cover_sub_two_mul_log_partFn_base_le_of_pinned_sums`, `red`, `eq_or_eq_add_of_red_eq`, `torusProj`, `torusSwap`, `slabCover_torus`, `coordCover_torus` | `GaussianBlocksOfADoubleCoverWithSlabsAgainstTwiceTheBase4D` |
| `linked_of_conn_ne_zero`, `exists_section_of_window`, `conn_of_window`, `abs_log_cover_sub_two_mul_log_base_le`, `log_cover_sub_two_mul_log_base_eq`, `hcZ_congr`, `hcZ_image`, `hcZ_union_of_no_cluster_across`, `hcZ_union_of_unrelated`, `abs_log_hcZ_cover_sub_two_mul_log_hcZ_base_le` | `GasOfClustersOnADoubleCoverWithSlabsAgainstTwiceTheBase4D` |
| `extend`, `integral_mul_of_disjoint`, `LocalWeights`, `weightIn`, `setZ`, `LocalWeights.setZ_empty`, `LocalWeights.setZ_pos`, `setZ_univ`, `LocalWeights.setZ_union_of_unrelated` | `SystemsOfLocalWeightsOnAProductOfProbabilitySpaces4D` |
| `integral_comp_first_copy`, `near_proj`, `tau_tau`, `not_near_of_window_of_tau`, `PlaqCover`, `setZ_of_window`, `log_integral_cover_sub_two_mul_log_integral_base_eq`, `abs_log_integral_cover_sub_two_mul_log_integral_base_le` | `LocalWeightsOfADoubleCoverWithSlabsAgainstTwiceTheBase4D` |
| `redSite`, `swapSite`, `redLink`, `swapLink`, `slabFull`, `slabHalf`, `slabCover_links`, `plaqLinks`, `redPlaq`, `swapPlaq`, `plaqCover_links`, `near_of_mem_plaqLinks`, `plaqWeight`, `localWeights_plaq`, `plaqWeight_redPlaq`, `wilsonPartition4D_eq_integral_prod`, `swapDefect4D_eq_sum_conn`, `abs_swapDefect4D_le` | `SwapDefectOfTheWilsonLatticeAsASumOverTheSetsOfLinksOutsideTheWindows4D` |
| `unionSupp`, `Conn`, `Closed`, `comp`, `closed_comp`, `conn_comp`, `comp_union`, `plaqIn`, `clustersOf`, `total`, `activity`, `total_rec`, `prodWt`, `total_prodWt`, `sum_activity_prodWt_mul_pow_le` | `ClustersOfPlaquettesAndTheRecursionOfAMultiplicativeWeightOfTheirSets4D` |
| `mayerWt`, `mayerWt_union`, `setZ_eq_total`, `setZ_rec`, `setZ_eq_hcZ`, `abs_activity_mayerWt_le`, `sum_abs_activity_mayerWt_le`, `sum_abs_conn_setZ_card_ge_le`, `abs_log_integral_cover_sub_two_mul_log_integral_base_le_of_near_one` | `LocalWeightsNearOneAsAGasOfClustersAndTheTailsOfTheirConnectedCoefficients4D` |
| `unshiftSite`, `card_planes_through`, `two_le_card_plaqLinks`, `card_plaqLinks_le`, `card_filter_mem_plaqLinks_le`, `abs_exp_sub_one_le`, `exp_window`, `abs_swapDefect4D_le_of_small_coupling`, `card_link4D_full`, `card_link4D_half`, `abs_swapDefect4D_le_two_pow`, `swapDefect4D_le_one_eightieth_of_small_coupling` | `SwapDefectOfTheWilsonLatticeAtSmallCouplingFromTheGasOfClusters4D` |
| `lintegral_prod_rpow_le_of_sum_le_one`, `lintegral_prod_rpow_le_of_const_off`, `lmarginal_eq_of_agree`, `lmarginal_prod_le`, `lintegral_prod_le`, `abs_integral_prod_le` | `FinnerInequalityOnAProductOfProbabilitySpaces4D` |
| `abs_activity_mayerWt_le_of_bound`, `sum_abs_activity_mayerWt_le_of_bound`, `sum_abs_conn_setZ_card_ge_le_of_bound`, `meanPow`, `integrable_abs_sub_one_pow`, `abs_mayerWt_le_prod_meanPow`, `sum_abs_conn_setZ_card_ge_le_of_meanPow`, `abs_log_integral_cover_sub_two_mul_log_integral_base_le_of_meanPow` | `MayerWeightsOfLocalWeightsInMeanPowersAndTheTailsOfTheirConnectedCoefficients4D` |
| `map_update_prod`, `integral_eq_integral_integral_update`, `MeanOne`, `TwiceCovered`, `mayerWt_eq_zero_of_single`, `mayerWt_eq_zero_of_not_twiceCovered`, `two_mul_card_unionSupp_le`, `abs_activity_mayerWt_mul_pow_le`, `sum_abs_activity_mayerWt_le_of_meanOne`, `sum_abs_conn_setZ_card_ge_le_of_meanOne`, `sum_abs_conn_setZ_card_ge_le_of_meanOne_meanPow` | `ClosedClustersOfLocalWeightsWithConditionalMeanOne4D` |
| `integral_mul_mul`, `integral_mul_inv_mul`, `integral_plaquetteHolonomy4D_update`, `haarMean`, `nWeight`, `localWeights_nWeight`, `meanOne_nWeight`, `mayerWt_nWeight_eq_zero_of_not_twiceCovered`, `haarMeanPow`, `meanPow_nWeight`, `integral_prod_nWeight`, `log_integral_prod_nWeight`, `abs_swapDefect4D_le_of_meanPow`, `abs_swapDefect4D_le_two_pow_of_meanPow`, `haarMeanPow_le`, `mul_pow_four_le_two_pow_of_le`, `swapDefect4D_le_one_eightieth_of_coupling_le` | `SwapDefectOfTheWilsonLatticeFromTheSixthPowerMeanOfTheNormalizedWeight4D` |
| `coarseBoltzmann4D_stapled_eq_exp_mul_stepStapledWeight_and_polymerRem`, `excisedSubmat`, `zeroExtendVec`, `excised_principal_submat_coercive_and_blockSchur_logDet`, `integral_one_div_line_defect_eq_and_le_and_lt`, `gapEquation_line_multiplier_lt`, `gapEquation_line_ratio_lt_of_matched_ends`, `vorticityShift`, `defectSlope_eq_vorticityShift`, `defectSlope_nonneg_at_lastColdOf`, `defectSlope_and_vorticityShift_have_one_sign`, `vorticityShift_nonneg_at_lastColdOf`, `dyadicPoly`, `dyadicPoly_zero`, `dyadicPoly_succ`, `dyadicPoly_eval_sin_sq`, `X_mul_sum_dyadicPoly_sq_add`, `dyadicKernel`, `dyadicKernel_zero`, `dyadicKernel_succ`, `dyadicKernel_isSymm`, `mul_sum_dyadicKernel_sq_add`, `dyadicSlice`, `dyadicRemainder`, `dyadicRemainder_zero`, `inv_eq_sum_dyadicSlice_add_dyadicRemainder`, `dyadicRemainder_eq_dyadicSlice_add_dyadicRemainder`, `dyadicSlice_isSymm`, `dotProduct_dyadicSlice_mulVec`, `dyadicSlice_form_bounds`, `dyadicRemainder_form_bounds`, `dyadicKernel_apply_eq_zero_of_lt_dist`, `dyadicSlice_apply_eq_zero_of_lt_dist`, `dyadicSlice_posSemidef`, `dyadicRemainder_isSymm`, `dyadicRemainder_posSemidef`, `dyadic_finite_range_decomposition_of_inverse`, `nonTreeHessMat_inv_dyadic_finite_range_decomposition`, `multivariateGaussian_zero_add_eq_conv`, `dyadicSliceGaussian`, `dyadicSliceGaussian_zero`, `dyadicSliceGaussian_succ`, `dyadicSliceGaussian_eq`, `multivariateGaussian_dyadicRemainder_eq_conv`, `multivariateGaussian_inv_eq_dyadicSliceGaussian_conv`, `dyadicFluctuationStep`, `integral_multivariateGaussian_dyadicRemainder`, `rangeNbhd`, `mem_rangeNbhd`, `mulVec_apply_eq_of_eq_on_rangeNbhd`, `integral_mul_mulVec_of_separated`, `localWeights_comp_mulVec`, `map_pi_gaussianReal_mulVec_eq_multivariateGaussian`, `dyadicFieldKernel`, `dyadicFieldKernel_isSymm`, `dyadicFieldKernel_mul_self`, `dyadicFieldKernel_apply_eq_zero_of_lt_dist`, `map_pi_gaussianReal_dyadicFieldKernel_eq`, `integral_multivariateGaussian_dyadicSlice_eq`, `integral_mul_multivariateGaussian_dyadicSlice_of_separated`, `dyadicFluctuationStep_mul_of_separated`, `integral_prod_multivariateGaussian_dyadicSlice_eq_setZ`, `localWeights_dyadicFieldKernel`, `integral_mul_multivariateGaussian_nonTreeHessMat_dyadicSlice_of_separated` | `MultiscaleUVRGBlockPolymerEngine4D` |
| `freudenthal_de_vries_conc26_sum`, `fegan_jacobian_half_radius_sandwich`, `half_radius_coset_image_gap_ge_pi_sq`, `so3_cut_locus_image_gap_zero`, `twist_dichotomy_conc26_and_exceptionals`, `so9_residual_centralizer_min_eq_one`, `one_loop_asymptotic_freedom_criterion`, `symanzik_temporal_span2_indefinite_reflection_form`, `bhanot_creutz_mixed_action_secondary_minimum_at_pi`, `heatKernel4D_all26_admitted`, `qf13_countermodel_gate_exact` | `UniversalHeatKernelTwist` |

---

## 6. The step of two loops and the weight between two slices

Section 4 followed the settings that have a cold box wherever they lie. This section follows
one schedule fixed in advance, the orbit of the two-loop step, against the ladder of doubled
sides (6.1). Section 6.2 gives five routes to a cold chain and shows how to allow a bounded
total loss of power along the orbit. It relates the lengths of the boxes to the errors in
the steps. It also gives two equivalent finite costs for the Wilson cold route, one on the
full measure and one on fields with a bound on the number of rough plaquettes in every ball.

An orbit cold to within a vanishing margin on each finite stretch gives a cold orbit when
the seeds lie in a common compact set (6.3). A failed doubling forces a slope and a curvature
at one intermediate setting. At sufficiently late failures both responses persist under the
restriction of 6.2 (6.4). Neighbouring orbits keep at least half their initial distance
(6.5), which gives a test by lengths (6.6).

The comparison of a doubled side can also be read from one weight between two opposite
slices of a single torus (6.7). Three tests of that weight each give a cold box (6.8),
and a pair of reference slices gives the first of them (6.9). The tests are asked along
the orbit only, one doubling at a time (6.10). Five hypotheses, each sufficient alone, give a
cold sequence, and with the four statements on the fields a grounded theory with its gap (6.11).
A control on two states shows which properties of a weight a cold box at a growing side is not
drawn from (6.12). Every statement printed with
a Lean name is a theorem of the library: proven, and checked by the kernel. Section 6.14 lists
the modules.

### 6.1 The step and its orbit

Let `F` be a faithful carrier of dimension `d` (`FaithfulGaugeCarrier G d`, 5.1). Among its
data is a constant `c_R > 0`: on the generators of the carrier, the form that sends `X`, `Y` to
the trace of the product of the two maps `Z ↦ XZ − ZX` and `Z ↦ YZ − ZY` is `c_R` times the
form `⟨X, Y⟩` (`hKilling_prop`). Put

    c₁ = ( 11 / (24 π²) ) · c_R        (`faithfulOneLoopSlope`).

The **step** is the map of the positive settings

    T(y) = y + c₁ · log 2 + (51/121) · c₁² · log 2 / y        (`carrierTwoLoopStep`).

It is the step that the law of the coupling at two loops gives for one doubling of the scale
[2, 3]. Here it is one explicit map, and every statement below is a statement about that map.

The term `c₁ · log 2` of the step is the same at every rung. That is a fact of four
dimensions, and one integral shows it. For `Λ > 0` and `b > 1`, the integral of `1/k` over the
shell `Λ/b ≤ k ≤ Λ` is `log b`, whatever `Λ` is (`radialShellIntegral_4D`). For `D ≥ 5` the
integral of `k^{D−5}` over the same shell is `Λ^{D−4} · ( 1 − b^{−(D−4)} ) / (D − 4)`
(`radialShellIntegral_ge_five`), and for `D = 5` the shells of the scales
`Λ₀, Λ₀/b, Λ₀/b², …` have the finite sum `Λ₀` (`fiveD_shells_summable_and_tsum`). In four
dimensions every shell gives the same amount, `log b`, so the steps add without end and the
orbit passes every setting of the dial. In five dimensions the amounts fall by the factor `1/b`
from one shell to the next and have a finite sum. A shift that falls by the factor `b⁻⁴` at
each scale likewise has a finite total: `Σ_k ¼ · (1 − b⁻⁴) · b^{−4k} = ¼`
(`u1_quartic_shift_telescopes`).

The number `11/3` of `c₁` is `4 − ⅓`, a term `4` and a term `−⅓` of opposite signs [2, 3]. As
arithmetic,

    ( −4 · c_R + ⅓ · c_R ) · ( 1 / (8π²) ) · log b = −( 11 / (24π²) ) · c_R · log b
                                                        (`fourD_oneLoop_shift_exact`),

and at `b = 2` the same sum reads
`−(12/(24π²)) · c_R · log 2 + (1/(24π²)) · c_R · log 2 = −c₁ · log 2`
(`oneLoop_spin_orbital_balance`).

From a positive setting `x₀` the orbit stays positive (`iterate_carrierTwoLoopStep_pos`), and

    Tᵏ(x₀) ≥ x₀ + k · c₁ · log 2        (`add_mul_le_iterate_carrierTwoLoopStep`),

so it passes every setting of the dial. For a compact connected simple Lie group `(G, L)` whose
carrier is injective, the carrier is a faithful carrier (`FaithfulGaugeCarrier.ofSimpleLieGroup`).
Write `orbit(x, j) = Tʲ(x)` for its step (`orbit`). From a positive seed every step of the
orbit is a rise: `orbit(x, j) < orbit(x, j + 1)` (`orbit_increases`).

### 6.2 The readings along the orbit, and the cold sequence

Fix a base side `M`. The **doubling ladder** has the sides `2^j · M`, `j = 0, 1, 2, …`
(`dyadicConfBase`); the ladder of 2.9 multiplies the side by 13 at each rung, this one by 2.
The **reading** of the rung `j` from the seed `x` is the comparison of the box of that rung at
the `j`-th setting of the orbit:

    reading(x, j) = A( Tʲ(x) ; 2^j · M )        (`reading`).

A **cold sequence with summable steps** on the base side `M`
(`ColdSequenceWithSummableTwoLoopSteps F M`) is: `M ≥ 1`; settings `y₀, y₁, …` and numbers
`err₀, err₁, …` whose sum converges; and, from some rung on, `y_m ≥ c₁`,

    | y_{m+1} − y_m − c₁ · log 2 − (51/121) · c₁² · log 2 / y_m | ≤ err_m,

and the box of side `2^m · M` cold at `y_m`. The settings of a cold sequence follow the step to
within errors whose sum is finite, and each is a setting at which its own box is cold. Nothing
is asked of the last cold setting of any box.

**Proven** (`coldSequence_of_cold_orbit_of_pos`). Let `M ≥ 1`. If one seed `x > 0` has
`reading(x, j) ≤ 1/80` at every rung `j`, there is a cold sequence with summable steps on `M`:
the orbit of `x`, with every error zero.

**Proven** (`unboundedCold_of_coldAlongTheOrbit_of_comparison`). Under the same hypothesis the
carrier has cold boxes at settings beyond every bound (`UnboundedCold`, 4.3): the settings of
the orbit pass every bound (6.1), and each has its cold box. By 2.7, at the setting of each
rung the boxes of the larger sides `2^{j+r} · M` read at most `(1/68) · (17/20)^(2^r)`
(`doubly_exp_coldness_of_comparison`).

For an orbit to be cold, the step need not carry the comparison of a cold box unchanged to the
doubled side. It is enough that each step lose at most a power and a factor, with bounded
totals along the orbit.

**Proven** (`coldSequence_of_powerTolerantStep`, `existsColdOrbit_of_powerTolerantStep`). Let
`F` be a faithful carrier, `x > 0` a seed, and `M₀ ≥ 1` a base side whose box is cold at `x`.
Let `ρ₀, ρ₁, …` be numbers with `0 < ρ_j ≤ 1` and `K₀, K₁, …` numbers with `K_j ≥ 1`, such
that every product `ρ₀ · ρ₁ ⋯ ρ_{n−1}` is at least one number `θ > 0` and every product
`K₀ · K₁ ⋯ K_{n−1}` is at most one number `P`. Suppose that on every base side
`M = 2^r · M₀`, at every rung `j`,

    A( Tʲ(x) ; 2^j · M ) ≤ 1/80    gives    A( T^{j+1}(x) ; 2^{j+1} · M ) ≤ K_j · A( Tʲ(x) ; 2^j · M )^(ρ_j).

Then for some `r` the orbit of `x` is cold on the base side `2^r · M₀`: every reading is at
most `1/80`, and there is a cold sequence with summable steps on `2^r · M₀`.

The steps. At the one setting `x`, the doubling law of 2.6 with the constant `40` (4.3),
applied `r` times to the cold box of side `M₀`, gives

    A( x ; 2^r · M₀ ) ≤ (1/40) · (1/2)^(2^r)        (`iterated_doubling_le`),

so the first reading `a₀` of the base side `2^r · M₀` is as small as is wished. By induction on
the rung, the reading `a_j` of the rung `j` is at most

    ( K₀ ⋯ K_{j−1} ) · a₀^( ρ₀ ⋯ ρ_{j−1} )        (`seq_le_of_powerTolerantStep`):

the power `ρ_j` of a product is the product of the powers; the power `ρ_j ≤ 1` of the factor
`K₀ ⋯ K_{j−1} ≥ 1` is at most that factor; and the power `ρ_j` of `a₀^(ρ₀ ⋯ ρ_{j−1})` is
`a₀^(ρ₀ ⋯ ρ_j)`. Since `a₀ ≤ 1`, the bound is at most `P · a₀^θ`, and `r` is chosen so that
`P · a₀^θ ≤ 1/80`. Every reading is then at most `1/80`, so the hypothesis is asked of cold
boxes only.

**Proven** (`coldSequence_of_summableScalingViolation`). Let `F`, `x` and `M₀` be as in the
statement before. Let `η₀, η₁, …` be numbers with `0 ≤ η_j ≤ 1/2` and `κ₀, κ₁, …` numbers with
`κ_j ≥ 0`, such that every sum `η₀ + ⋯ + η_{n−1}` is at most one number `S` and every sum
`κ₀ + ⋯ + κ_{n−1}` is at most one number `S′`. Suppose that on every base side `M = 2^r · M₀`,
at every rung `j`,

    A( Tʲ(x) ; 2^j · M ) ≤ 1/80    gives    A( T^{j+1}(x) ; 2^{j+1} · M ) ≤ e^(κ_j) · A( Tʲ(x) ; 2^j · M )^(1 − η_j).

Then for some `r` the orbit of `x` is cold on the base side `2^r · M₀`, and there is a cold
sequence with summable steps on `2^r · M₀`.

The steps. For `0 ≤ η ≤ 1/2`, `e^(−2η) ≤ 1 − η` (`exp_neg_two_mul_le_one_sub`), so every product
`(1 − η₀) ⋯ (1 − η_{n−1})` is at least `e^(−2S)` (`exp_neg_two_sum_le_prod_one_sub`), and every
product `e^(κ₀) ⋯ e^(κ_{n−1})` is at most `e^(S′)`. The statement before applies with
`ρ_j = 1 − η_j`, `K_j = e^(κ_j)`, `θ = e^(−2S)` and `P = e^(S′)`. For readings that are not
zero the hypothesis says that the logarithm of one over the reading falls, from one rung to
the next, by at most its share `η_j` and the amount `κ_j`. An orbit is cold when the step keeps
the logarithm of the comparison up to losses whose shares and whose amounts have finite sums
along the orbit.

A loss that is added to the reading, in the place of a power and a factor, serves as well, and
then one cold box is enough. Write `a = c₁ · log 2`, and for numbers `β_uv > 0`,
`C_β, C₂, C_bd ≥ 0` and `κ > 0` let

    B₀ = max( β_uv, c₁, 1, a/2, √(2 C_β / a) + 1, 2 C₂ / κ + 1, (12800 · C_bd · C₂ / a)² + 1 )
                                                        (`section5Threshold`).

**Proven** (`coldSequence_of_anchor_and_rgStep`, `coldChain_of_single_anchor_and_rgStep`). Let `F`
be a faithful carrier. Suppose that every cold box, of any side `N ≥ 1` at any setting
`y ≥ β_uv` with `2 C₂ / y^(3/2) < κ`, has a setting `y′` with

    | y′ − T(y) | ≤ C_β / y²,        A( y′ ; 2N ) ≤ A( y ; N ) + C_bd · 2 C₂ / y^(3/2) .

If one box, of a side `M₀ ≥ 1`, is cold at one setting `y₀ ≥ B₀`, then some base side has a cold
sequence with summable steps.

The steps. At the setting `y₀` the box of the doubled side `2 M₀` reads at most
`68 · (1/80)² = 17/1600` (`comparison_double_le_sixtyeight`), a margin of `3/1600` below the
bar. The settings are chosen one rung at a time, each at least `a/2` above the last, so the
`m`-th is at least `B₀ + m · a/2`. For `0 < h ≤ B₀`,

    Σ_{j<n} 1 / (B₀ + j · h)^(3/2) ≤ 6 / ( h · √B₀ )        (`sum_rpow_neg_three_halves_le`),

so with `h = a/2` and `√B₀ ≥ 12800 · C_bd · C₂ / a` the losses of all the steps together are at
most `3/1600`. Every box of the chain reads at most `17/1600 + 3/1600 = 1/80`, and
`2 C₂ / y^(3/2) < κ` holds at every setting of the chain, because `y ≥ B₀ > 2 C₂ / κ` and
`y ≥ 1`. The readings of such a chain need not fall: a step that keeps the reading up to losses
of finite sum keeps the box cold.

The loss of such a step can be read from the totals of the two boxes of the comparison. Write
`Z(β; half N)` for the total of the box with `N` stops on knob 0 and `2N` on the other three,
and `Z(β; full N)` for the total of the box with `2N` stops on every knob (2.3); the second box
has twice as many squares as the first, and for `β ≥ 0` the comparison is
`A(β; N) = 2 · log Z(β; half N) − log Z(β; full N)` (2.3).

**Proven** (`abs_comparison_step_le_of_logTotal_step`, `coldSequence_of_anchor_and_logTotal_step`).
Let `y, y′ ≥ 0` be settings, `N ≥ 1` a side, and `κ`, `δ` real numbers. If

    | log Z(y′; half 2N) − log Z(y; half N) − κ | ≤ δ,        | log Z(y′; full 2N) − log Z(y; full N) − 2κ | ≤ δ,

then

    | A( y′ ; 2N ) − A( y ; N ) | ≤ 3δ .

And let `F`, `β_uv`, `C_β`, `C₂`, `C_bd`, `κ_KP` and `B₀` be as in the statement before, with
`κ_KP` in the place of `κ` there. Suppose that for every cold box, of any side `N ≥ 1` at any
setting `y ≥ β_uv` with `2 C₂ / y^(3/2) < κ_KP`, there are a setting `y′ ≥ 0` with
`| y′ − T(y) | ≤ C_β / y²` and a number `κ` for which the two bounds hold at
`δ = C_bd · 2 C₂ / ( 3 · y^(3/2) )`. If one box, of a side `M₀ ≥ 1`, is cold at one setting
`y₀ ≥ B₀`, then some base side has a cold sequence with summable steps.

A part of the logarithm of the total that is proportional to the number of squares of the box
is twice as large for the second box as for the first, and the comparison does not see it. A
step of one scale is asked for the logarithm of the total of each of the two boxes at the
doubled side, up to such a part and up to a remainder whose sum along the chain is finite.

**Proven** (`comparison_step_le_of_remainder`, `abs_comparison_step_le_of_remainder`,
`comparison_step_le_of_blockField_means`, `abs_comparison_step_le_of_blockField_means`). Let `s`
be continuous, `y, y′ ≥ 0` settings and `N ≥ 1` a side. Let `R_half` and `R_full` be functions
on the configurations of the boxes `half N` and `full N` with

    Z(y′; half 2N) = ∫ w_y(U) · R_half(U) dU,        Z(y′; full 2N) = ∫ w_y(U) · R_full(U) dU,

each integral over the configurations of its box of the side `N`, and let `U ↦ Ũ` be a map
from the configurations of the box `half N` to those of the box `full N`. If

    R_half(U)² ≤ e^ω · R_full(Ũ),        R_full(Ũ) ≤ e^o · R_full(U′)

for every configuration `U` of the first box and every configuration `U′` of the second, then

    A( y′ ; 2N ) ≤ A( y ; N ) + o + ω .

If also `R_half > 0`, `R_full(Ũ) ≤ e^ω · R_half(U)²` and `R_full(U′) ≤ e^o · R_full(Ũ)` for
every `U` and `U′`, then

    | A( y′ ; 2N ) − A( y ; N ) | ≤ o + ω .

When `R_full(Ũ) = R_half(U)²` at every `U`, the first bound holds with `ω = 0`
(`comparison_step_le_of_remainder_of_sq`). Both bounds hold as well with, in the place of the
configurations of the two boxes and of the wave `w_y`, two spaces with weights `W ≥ 0` whose
integrals are `Z(y; half N)` and `Z(y; full N)`, functions `ρ` for which the integrals of
`W ρ` are `Z(y′; half 2N)` and `Z(y′; full 2N)`, and any map from the first space to the
second.

The factor `R` is what a step of one scale leaves beside the wave of the setting `y`. The
first inequality sets the factor of the first box against the factor of the second box at one
configuration only, the image `Ũ`. For the configuration of the second box that repeats `U` in
both halves, a part of the logarithm of the factor that is proportional to the number of
squares is twice as large at `Ũ` as at `U`, and it leaves the inequality. The second
inequality ranges over the configurations of the second box. The bounds read the factor alone:
the box of the side `N` at the setting `y` enters through its two totals, and the proof uses
no estimate of the first box by itself and no number `κ`. The general form is the one for
further common steps of the two lattices: the spaces are then the block averages of the
configurations, and `ρ` is the mean of the factor at a given block average.

**Proven** (`comparison_step_le_of_decoration`, `comparison_step_le_of_polymerRem`,
`abs_comparison_step_le_of_polymerRem`). Let `s` be continuous, `y, y′ ≥ 0` and `N ≥ 1`. For a
continuous block kernel `K` of unit integral, from the configurations of a box of the side
`2N` to those of the box of the side `N`, write `D_K(V)` for its coarse Boltzmann weight at the
setting `y′` (`coarseBoltzmann4D`) divided by the wave `w_y(V)` (`decoration`). Then

    ∫ w_y(V) · D_K(V) dV = Z(y′; ·)        (`integral_wilson_mul_decoration`),

the total of the box of the side `2N`. Let `K_half` and `K_full` be such kernels on the two
boxes, with `D_half` and `D_full`, and `V ↦ Ṽ` a map from the configurations of the box
`half N` to those of the box `full N`. If

    D_half(V)² ≤ e^ω · D_full(Ṽ),        D_full(Ṽ) ≤ e^o · D_full(V′)

for every `V` and `V′`, then `A(y′; 2N) ≤ A(y; N) + o + ω`. For the soft block kernels of two
continuous block maps (`softBlockKer`), with `polymerRem = log D`: if

    | 2 · polymerRem_half(V) − polymerRem_full(Ṽ) | ≤ ω,        | polymerRem_full(Ṽ) − polymerRem_full(V′) | ≤ o

for every `V` and `V′`, then

    | A( y′ ; 2N ) − A( y ; N ) | ≤ o + ω ,

and `2 · polymerRem_half(V) ≤ ω + polymerRem_full(Ṽ)` with
`polymerRem_full(Ṽ) ≤ o + polymerRem_full(V′)` gives `A(y′; 2N) ≤ A(y; N) + o + ω`.

The step of the comparison is read from the tilt remainder `polymerRem` of 5.13: from how
nearly it doubles at the configurations that repeat one half in the other, and from its range
over the configurations of the second box.

**Proven** (`integral_pushWeight`, `comparison_step_le_of_common_kernel`,
`abs_comparison_step_le_of_common_kernel`). Let `s` be continuous, `y, y′ ≥ 0`, `N ≥ 1`, and
`K_half`, `K_full` continuous block kernels of unit integral from the two boxes of the side
`2N` to the two boxes of the side `N`. A continuous kernel `Q` of unit integral carries a
continuous function `F` of the finer configurations to a function of the coarser ones with the
same integral,

    (Q F)(V) = ∫ Q(U, V) · F(U) dU,        ∫ (Q F)(V) dV = ∫ F(U) dU        (`pushWeight`, `integral_pushWeight`).

Let `Q_half`, `Q_full ≥ 0` be continuous kernels of unit integral from the configurations of the
two boxes of the side `N` to those of two coarser boxes, write `C_K` for the coarse Boltzmann
weight of `K` at the setting `y′` and `C_Q` for that of `Q` at the setting `y`, and let
`ρ_half`, `ρ_full` be functions on the coarser configurations with

    ( Q C_K )(V) = C_Q(V) · ρ(V)

on each box. Let `V ↦ Ṽ` be a map from the coarser configurations of the first box to those of
the second. If

    ρ_half(V)² ≤ e^ω · ρ_full(Ṽ),        ρ_full(Ṽ) ≤ e^o · ρ_full(V′)

for every `V` and `V′`, then `A(y′; 2N) ≤ A(y; N) + o + ω`; and with `ρ_half > 0`,
`ρ_full(Ṽ) ≤ e^ω · ρ_half(V)²` and `ρ_full(V′) ≤ e^o · ρ_full(Ṽ)` as well,
`| A(y′; 2N) − A(y; N) | ≤ o + ω`.

The kernel `Q` is applied to both lattices: to the wave of the setting `y` on the box of the
side `N`, and to the coarse weight that the step of one scale leaves there; `ρ` is the ratio of
the two coarse weights that result. The statement asks of `Q` that it is continuous,
non-negative and of unit integral, so the two numbers `o` and `ω` may be read after a further
block step of both lattices, or after several.

**Proven** (`pushWeight_compKer`, `coarseBoltzmann4D_compKer`,
`bounds_of_the_coarse_weights_of_compKer`, `ratio_bounds_of_compKer`). Let `Q` and `Q₂` be
continuous kernels, `Q` from the configurations of a box to those of a coarser box and `Q₂`
from those to the configurations of a third box. Their composite, first `Q` and then `Q₂`,

    (Q₂Q)(U, V′) = ∫ Q(U, V) · Q₂(V, V′) dV        (`compKer`)

is continuous, it is non-negative when `Q` and `Q₂` are, and it is of unit integral when they
are (`continuous_compKer`, `compKer_nonneg`, `integral_compKer`). The pushforward by the
composite is the pushforward by `Q₂` of the pushforward by `Q`, and the coarse Boltzmann weight
of the composite is the pushforward by `Q₂` of the coarse Boltzmann weight of `Q`:

    ( (Q₂Q) F )(V′) = ( Q₂ (Q F) )(V′),        C_{Q₂Q}(V′) = ( Q₂ C_Q )(V′).

Let `K` be a continuous block kernel, `Q, Q₂ ≥ 0`, and `ρ` the ratio after `Q`,
`( Q C_K )(V) = C_Q(V) · ρ(V)`, with `a ≤ ρ(V) ≤ b` for every `V`. Then for every `V′`

    a · C_{Q₂Q}(V′) ≤ ( (Q₂Q) C_K )(V′) ≤ b · C_{Q₂Q}(V′),

and at every `V′` with `C_{Q₂Q}(V′) > 0` every `ρ′` with
`( (Q₂Q) C_K )(V′) = C_{Q₂Q}(V′) · ρ′` has `a ≤ ρ′ ≤ b`.

The composite of the common kernel with a further one is again a kernel of the statement
before, and the ratio of the two coarse weights after it takes its values between the same two
bounds. A bound of the range of the ratio at one depth of common block steps holds at every
greater depth: the number `o` does not grow when the two lattices are carried further down
together.

**Proven** (`sq_mean_le_of_cutoffs`, `comparison_step_le_of_cutoffs`,
`comparison_step_le_of_common_kernel_of_cutoffs`). With the kernels `K`, `Q` and the ratios
`ρ_half`, `ρ_full ≥ 0` of the two coarse weights as before, let `χ_half`, `χ_full` be continuous
functions of the coarser configurations with values in `[0, 1]`, and let `c_half > 0`,
`ε_full < 1` and `c` be real. If

    ∫ (Q C_K)(V) dV ≤ c_half · ∫ χ_half(V) · (Q C_K)(V) dV        on the first box,
    (1 − ε_full) · ∫ C_Q(V) dV ≤ ∫ χ_full(V) · C_Q(V) dV          on the second box,

and `ρ_half(V)² ≤ e^c · ρ_full(V′)` for every `V` with `χ_half(V) ≠ 0` and every `V′` with
`χ_full(V′) ≠ 0`, then

    A(y′; 2N) ≤ A(y; N) + c + 2 log c_half − log(1 − ε_full).

The first integral is the total of the half box of the side `2N` at the setting `y′`, and the
second the total of the full box of the side `N` at the setting `y`: the first condition says
that `χ_half` keeps at least the part `1/c_half` of the first total, the second that `χ_full`
keeps at least the part `1 − ε_full` of the second. Each of the two is a statement on one
lattice alone. The bound of the ratio is asked only on the configurations that the two cut-offs
keep; outside them nothing is asked of `ρ_half`, and of `ρ_full` only that it is not negative.
The general form holds on any two measure spaces with non-negative weights
(`sq_mean_le_of_cutoffs`).

**Proven** (`sq_ratio_le_of_doubling`, `comparison_step_le_of_doubling_of_each_lattice`).
Write, on each of the two coarser boxes, `P = Q C_K` for the coarse weight that the box of the
side `2N` at the setting `y′` leaves there and `C = C_Q` for the one that the box of the side `N`
at the setting `y` leaves, with `K_full ≥ 0` and `C > 0`; the ratio is `ρ = P / C`. Let `V ↦ Ṽ`
be a map from the coarser configurations of the first box to those of the second, and let the
two cut-offs satisfy the two conditions before. If, for every `V` with `χ_half(V) ≠ 0` and every
`V′` with `χ_full(V′) ≠ 0`,

    P_half(V)² ≤ e^{ω₁} · P_full(Ṽ),
    C_full(Ṽ) ≤ e^{ω₂} · C_half(V)²,
    P_full(Ṽ) · C_full(V′) ≤ e^o · P_full(V′) · C_full(Ṽ),

then

    A(y′; 2N) ≤ A(y; N) + ω₁ + ω₂ + o + 2 log c_half − log(1 − ε_full).

The first condition is the doubling of the lattice of the side `2N` at the setting `y′`: its
coarse weight on the half box, squared, against its coarse weight on the full box at the image
of the configuration. The second is the doubling of the lattice of the side `N` at the setting
`y`, from the other side. Each concerns one lattice, as the two cut-off conditions do. The third
is the range of the ratio on the full box, between an image and any configuration that the
cut-off keeps; it is the one condition that compares the two lattices.

**Proven** (`decoration_pullback_mul_sq`, `comparison_step_le_of_coarse_doubling_at_pullbacks`,
`comparison_step_le_of_doubling_at_pullbacks`). Take for the map `V ↦ Ṽ` the periodic image: the
configuration of the box `full N` that repeats a configuration of the box `half N` along its
short side. The wave at the periodic image is the square of the wave
(`coverSite4D_wilsonAction4D_eq_two_mul`), so, with `C_K = w_y · D_K` the coarse Boltzmann
weight at the setting `y′`,

    D_full(Ṽ) · C_K,half(V)² = C_K,full(Ṽ) · D_half(V)².

The doubling of `D` at periodic images is therefore the doubling of the coarse Boltzmann weight
alone: if

    C_K,half(V)² ≤ e^ω · C_K,full(Ṽ),        D_full(Ṽ) ≤ e^o · D_full(V′)

for every `V` and `V′`, then `A(y′; 2N) ≤ A(y; N) + o + ω`. After further kernels
`Q_half, Q_full ≥ 0` of unit integral to the two boxes of a side `M`, with `P = Q C_K` and
`C = C_Q > 0` as before, if

    P_half(V)² ≤ e^{ω₁} · P_full(Ṽ),
    C_full(Ṽ) ≤ e^{ω₂} · C_half(V)²,
    P_full(Ṽ) · C_full(V′) ≤ e^o · P_full(V′) · C_full(Ṽ)

for every `V` and `V′`, then `A(y′; 2N) ≤ A(y; N) + ω₁ + ω₂ + o`, with no cut-off.
For the Gaussian weight of the block step of the stapled kernel the doubling at periodic images
holds on both sides at every real field, with `ω = 784 d N³ θ^N / (1 − θ)`, which tends to zero
as the side grows, and the weight of the full box at any field is at most `e^ω` times the
square of the weight of the half box at the mean of the field over the two sites above each
site (5.13).

**Proven** (`integral_mul_log_le`, `mul_log_le_integral_mul_mul_log`,
`comparison_step_le_of_means_of_log`, `comparison_step_le_of_means_of_log_of_common_kernel`).
The step also follows from two means of the logarithm of the ratio, with no bound at single
configurations and no cut-off. For a weight `W ≥ 0` and a ratio `ρ > 0` with `∫ W > 0`,
`∫ W ρ > 0` and the two integrands below integrable,

    ∫ W log ρ / ∫ W ≤ log ( ∫ W ρ / ∫ W ) ≤ ∫ W ρ log ρ / ∫ W ρ,

the concavity of the logarithm, read once with the weight `W` and once with the weight `W ρ`.
On the two coarser boxes, with continuous ratios `ρ_half, ρ_full > 0` and `P = C · ρ`,

    A(y′; 2N) ≤ A(y; N) + 2 · ∫ P_half log ρ_half / Z_half(y′; 2N) − ∫ C_full log ρ_full / Z_full(y; N),

`Z_half(y′; 2N)` and `Z_full(y; N)` the totals of the box `half 2N` at `y′` and of the box
`full N` at `y`. The first mean is taken with the coarse weight that the lattice of the side
`2N` leaves on the half box, the second with the one that the lattice of the side `N` leaves on
the full box. With no further kernel the same holds with `D_half` and `D_full` in the place of
the ratios, the coarse Boltzmann weight of the half box and the wave of the full box as the
weights (`comparison_step_le_of_means_of_log_decoration`). The difference between each mean and
the logarithm of the mean is the relative entropy of the two normalised weights of that box.

**Proven** (`one_sub_mul_integral_le_integral_energyCut`, `wilson_energyCut_part`,
`simple_wilson_energyCut_part`, `comparison_step_le_of_energy_cutoffs`). The two cut-off
conditions hold for cut-offs of an energy. For a weight `W ≥ 0`, an energy `E` with
`∫ E W ≤ m ∫ W` and a level `t > 0`,

    (1 − m / t) · ∫ W ≤ ∫ max(0, 1 − E / t) · W.

For the wave at a setting `β` the energy is the total deficit `Δ(U) = Σ_p (s₁ − s(U_p))` over
the squares `p` of the box, `n` in number. If the mean of `exp(θ (s₁ − s(U_p)))` is at most `B`
at every square, for a `θ > 0`, the mean of `Δ` is at most `n · log B / θ`
(`ymExpect4D_le_log_div_of_exp_moment`, `integral_totalDeficit_mul_wilson_le`), so

    (1 − n · (log B / θ) / t) · Z(β) ≤ ∫ max(0, 1 − Δ / t) · w_β.

For every compact connected simple Lie group with its plaquette function, on every box of four
even sides and at every `β ≥ 1`, this holds with `s₁ = d`, `θ = β` and `B = c_d · β^{16 d²}`,
`d` the dimension of the representation and `c_d = (3d)^{32 d²} e^{384}`
(`simple_exp_plaquette_deficit_le_evenBox`). For the step, let `s ≤ s₁` and
`K_half, K_full ≥ 0`, let `E_half ≥ 0` be a continuous energy of the configurations of the box
`half N` whose mean under the coarse Boltzmann weight at `y′` is at most `m_half`, and take
levels `t_half > m_half`, `t_half > 0` and `t_full > n (log B / θ)`, `t_full > 0`, with `n` and
`B` those of the box `full N` at `y`. If
`D_half(V)² ≤ e^c · D_full(V′)` wherever `E_half(V) < t_half` and `Δ(V′) < t_full`, then

    A(y′; 2N) ≤ A(y; N) + c + 2 log( t_half / (t_half − m_half) ) − log( 1 − n (log B / θ) / t_full ).

**Proven** (`one_sub_mul_integral_le_integral_expCut`,
`one_sub_sum_mul_integral_le_integral_prod`, `wilson_class_expCut_part`,
`wilson_classes_expCut_part`). Taken class by class, the cut-off loses a part of the total that
is exponentially small in the number of squares. For a weight `W ≥ 0` with
`∫ exp(θ E) W ≤ M ∫ W`,

    (1 − M e^{−θ t}) · ∫ W ≤ ∫ max(0, 1 − e^{θ (E − t)}) · W,

and a finite product of cut-offs with values in `[0, 1]`, each keeping the part `1 − ε_i` of
`∫ W`, keeps the part `1 − Σ_i ε_i`. On a box whose four half sides are even take a class of
squares: a plane `(a, b)` and the parities of the two other coordinates of the site. Let `Y` be
a set of sites of the class and `Δ_Y(U) = Σ_{x ∈ Y} (s(1) − s(U_p(x)))`, `p(x)` the square of the
plane at `x`. For `s` continuous, a class function with `s(u⁻¹) = s(u)`, greatest at `1`, an
open `O ∋ 1` with `s(a b c⁻¹ d⁻¹) ≥ m_O` for `a, b, c, d ∈ O`, and `0 ≤ θ ≤ β`,

    (1 − K^{|Y|} e^{−θ t}) · Z(β) ≤ ∫ max(0, 1 − e^{θ (Δ_Y − t)}) · w_β,        K = Haar(O)^{−16} · e^{24 β (s(1) − m_O)},

by the joint large-field bound of the class (`ymExpect4D_planeClass_set_exp_deficit_le`). For
finitely many classes `i`, with sets `Y_i` and levels `t_i`, the product of the cut-offs keeps
the part `1 − Σ_i K^{|Y_i|} e^{−θ t_i}`; at the levels `t_i = 2 |Y_i| log K / θ` the part lost
is `Σ_i K^{−|Y_i|}`.

**Proven** (`integral_mul_coarseBoltzmann4D`, `coarse_expCut_part`,
`comparison_step_le_of_coarse_expCut`). On the lattice whose weight is a coarse Boltzmann weight
the cut-off is a function of the coarse configuration, and the part it keeps is read from the
kernel and from the finer lattice. For a continuous kernel `K` and a continuous `F` of the
coarse configurations,

    ∫ F(V) · C_K(V) dV = ∫ w_β(U) · ( ∫ K(U, V) · F(V) dV ) dU.

Let `K ≥ 0` have unit integral, `E` be a continuous energy of the coarse configurations and `g`
a continuous function of the fine configurations with `∫ K(U, V) e^{θ E(V)} dV ≤ g(U)` at every
`U`. If `∫ g · w_β ≤ M · Z(β)` on the fine lattice, then

    (1 − M e^{−θ t}) · Z(β) ≤ ∫ max(0, 1 − e^{θ (E − t)}) · C_K.

For the step, take `K_half, K_full ≥ 0`, such `E_half`, `g`, `θ_half > 0` and `M_half` on the
box `half 2N` at `y′` with `M_half e^{−θ_half t_half} < 1`, and a continuous cut-off `χ_full`
with values in `[0, 1]` that keeps the part `1 − ε_full` of the total of the box `full N` at
`y`. If `D_half(V)² ≤ e^c · D_full(V′)` wherever `E_half(V) < t_half` and `χ_full(V′) ≠ 0`, then

    A(y′; 2N) ≤ A(y; N) + c − 2 log( 1 − M_half e^{−θ_half t_half} ) − log( 1 − ε_full ).

The cut-off of the box `full N` is supplied by the product of the cut-offs of the classes of
squares above; on the finer lattice a function `g` that is a constant times the exponential of
the deficit of a class of squares is bounded by the same large-field bound
(`integral_exp_classDeficit_mul_wilson_le`).

**Proven** (`deficit_plaquette_mul_le`, `classDeficit_le_of_relDeficit`, `linkMoment_eq`,
`integral_softBlockKer_mul_exp_relDeficit`, `integral_softBlockKer_mul_exp_classDeficit_le`,
`coarse_class_expCut_part`). The condition on the kernel holds for the soft block kernel of
every block map `B`, with the deficit of a class of squares as the energy. That kernel is the
product over the coarse links `ℓ` of the density `exp(a · s(B(U)_ℓ⁻¹ V_ℓ)) / ∫ exp(a · s)`:
given the fine configuration `U`, the coarse configuration is `V_ℓ = B(U)_ℓ · X_ℓ` with group
elements `X_ℓ` that are independent over the links. Let `s` be a class function with
`s(u⁻¹) = s(u)`, greatest at `1`, with

    s(1) − s(x y) ≤ 2 (s(1) − s(x)) + 2 (s(1) − s(y)),

as the plaquette function of every unitary carrier is (`carrier_le_one`,
`carrier_deficit_mul_le`). The square of four products `w_i x_i` is a product of four
conjugates of the `x_i` and of their inverses with the square of the `w_i`, so its deficit is
at most twice the deficit of the square of the `w_i` plus eight times the sum of the deficits
of the `x_i` (on a lattice: `plaqVal_deficit_le_of_relDeficit`). Write
`δ_ℓ(W, V) = s(1) − s(W_ℓ⁻¹ V_ℓ)` (`relDeficit`; it is non-negative, `relDeficit_nonneg`; its
sum over the links is `linkDeficit`) and `Δ_Y` for the deficit of the squares of a plane at
the sites of a set `Y`. Every link lies on at most two squares of a plane
(`sum_class_links_le`), so

    Δ_Y(V) ≤ 2 · Δ_Y(W) + 16 · Σ_ℓ δ_ℓ(W, V).

The exponential moment of the deficit of one of the `X_ℓ` (`linkMoment`) is

    m_a(c) = ∫ exp(a · s(x)) · e^{c (s(1) − s(x))} dx / ∫ exp(a · s) = e^{c s(1)} · ∫ exp((a − c) · s) / ∫ exp(a · s);

it is at least `1` for `c ≥ 0` (`one_le_linkMoment`), and the density about any centre has the
same moment (`integral_softLinkKer_mul_exp_deficit`). For every block map, every `U` and every
weight `c_ℓ` of the links,

    ∫ K(U, V) · exp( Σ_ℓ c_ℓ · δ_ℓ(B(U), V) ) dV = ∏_ℓ m_a(c_ℓ),

and for `θ ≥ 0`, with `n` the number of the coarse links,

    ∫ K(U, V) · e^{θ Δ_Y(V)} dV ≤ e^{2 θ Δ_Y(B(U))} · m_a(16 θ)^n.

For a continuous block map, if `∫ e^{2 θ Δ_Y(B(U))} · w_β(U) dU ≤ M · Z(β)` on the fine lattice,
then

    (1 − m_a(16 θ)^n · M · e^{−θ t}) · Z(β) ≤ ∫ max(0, 1 − e^{θ (Δ_Y − t)}) · C_K.

The last two statements hold for the plaquette function of every continuous unitary
representation (`carrier_integral_softBlockKer_mul_exp_classDeficit_le`,
`carrier_coarse_class_expCut_part`).

**Proven** (`deficit_pathLoop_le`, `classDeficit_pathBlockConf_le`,
`integral_exp_classDeficit_pathBlockConf_mul_wilson_le`, `pathBlock_coarse_expCut_part`,
`pathBlock_coarse_classes_expCut_part`). For the soft kernel of the path block map and one
block step, the two cut-off conditions of `comparison_step_le_of_cutoffs` hold with no condition
left on the kernel or on the finer lattice. The path
block map `W(U)` reads, at a coarse link, the product of the two fine links of its direction
that leave the doubled site (`pathBlockConf`); its soft kernel is the product over the coarse
links `ℓ` of `exp(a · s(W_ℓ⁻¹ V_ℓ)) / ∫ exp(a · s)` (`softBlockKer`). Let `s` be a class function
with `s(u⁻¹) = s(u)`, greatest at `1`, with `s(1) − s(xy) ≤ 2 (s(1) − s(x)) + 2 (s(1) − s(y))`;
the plaquette function of every unitary representation is one (`deficit_mul_le`). A square of
`W(U)` is the loop of side two of the fine lattice. That loop is a product of four conjugates
of the four fine squares it encloses (`pathLoop_eq`), so

    s(1) − s(loop) ≤ 4 · Σ_{four fine squares q} ( s(1) − s(U_q) ).

The four fine squares of a plane at the doubled sites and their neighbours in the plane have
even coordinates outside the plane, so each of the four families lies in one class of the joint
large-field bound. On a fine lattice whose sides are multiples of four, with `Δ_Y` the deficit
of the squares of a plane at a set `Y` of coarse sites and `0 ≤ 32 θ ≤ β`,

    ∫ exp( 2 θ · Δ_Y(W(U)) ) · w_β(U) dU ≤ K^{|Y|} · Z(β),

by `exp(x₁ + x₂ + x₃ + x₄) ≤ (e^{4x₁} + e^{4x₂} + e^{4x₃} + e^{4x₄}) / 4` and the bound of each
family. With the conditional moment of the kernel (`coarse_class_expCut_part`), for every level
`t`,

    (1 − m_a(16 θ)^n · K^{|Y|} · e^{−θ t}) · Z(β) ≤ ∫ max(0, 1 − e^{θ (Δ_Y(V) − t)}) · C_K(V) dV,

`n` the number of coarse links, `m_a(c) = e^{c s(1)} ∫ e^{(a − c) s} / ∫ e^{a s}` the moment of the
link kernel (`linkMoment`) and `C_K` the coarse Boltzmann weight of the kernel. For finitely
many classes `i`, with sets `Y_i` and levels `t_i`, the product of the cut-offs keeps the part
`1 − Σ_i m_a(16 θ)^n K^{|Y_i|} e^{−θ t_i}`. The same holds for the plaquette function of every
unitary representation of dimension `d`, with `K = Haar({d − s < ε})^{−16} · e^{384 β ε}`
(`carrier_pathBlock_coarse_expCut_part`).

**Proven** (`classDeficit_pathBlockConf_le_fineSquares`,
`integral_softBlockKer_pathBlockConf_mul_exp_classDeficit_le`, `integral_compKer_mul_le`,
`integral_towerKer_mul_exp_classDeficit_le`, `tower_coarse_class_expCut_part`,
`tower_coarse_classes_expCut_part`). Through several block steps the conditional moment is
taken at every configuration of the finer lattice, and the steps compose. The four families
of fine squares of a class `Y` form one set `Y⁺` (`fineSquares`): they are pairwise disjoint,
so `|Y⁺| = 4 |Y|` (`card_fineSquares`), the coordinates of its sites outside the plane are even
(`fineSquares_val_mod_two`), and its deficit is the sum over `Y` of the deficits of the four
fine squares (`classDeficit_fineSquares`); hence `Δ_Y(W(U)) ≤ 4 · Δ_{Y⁺}(U)`. For one step, at
every fine configuration `U` and every `θ ≥ 0`,

    ∫ K(U, V) · e^{θ Δ_Y(V)} dV ≤ m_a(16 θ)^n · e^{8 θ Δ_{Y⁺}(U)}.

A bound of this kind passes through a kernel that precedes it. For continuous kernels
`Q, Q₂ ≥ 0`, a continuous `F ≥ 0` and a continuous `g` with `∫ Q₂(U′, V) F(V) dV ≤ g(U′)` at
every `U′`, the composite kernel `(Q Q₂)(U, V) = ∫ Q(U, U′) Q₂(U′, V) dU′` has, at every `U`,

    ∫ (Q Q₂)(U, V) · F(V) dV ≤ ∫ Q(U, U′) · g(U′) dU′.

Take lattices `N₀, N₁, …` with `N_{j+1} = 2 N_j`, the composite `T_J` of the soft kernels of the
path block map from `N_{J+1}` down to `N₀`, with the stiffness `a_j` at the step that lands on
`N_j` (`towerKer`; it is continuous, non-negative and of unit integral: `continuous_towerKer`,
`towerKer_nonneg`, `integral_towerKer`), the classes `Y₀ = Y`, `Y_{j+1} = Y_j⁺` (`towerSquares`;
`4^j |Y|` sites at the lattice `N_j`, `card_towerSquares`), and the constant

    c_J = ∏_{j ≤ J} m_{a_j}(16 · 8^j θ)^{n_j}        (`towerConst`, `towerConst_nonneg`),

`n_j` the number of links of `N_j`. Then at every configuration `U` of `N_{J+1}`,

    ∫ T_J(U, V) · e^{θ Δ_Y(V)} dV ≤ c_J · e^{8^{J+1} θ Δ_{Y_{J+1}}(U)},

and, when the sides of `N_{J+1}` are multiples of four and `8^{J+1} θ ≤ β`, for every level `t`,

    (1 − c_J · K^{4^{J+1} |Y|} · e^{−θ t}) · Z(β; N_{J+1}) ≤ ∫ max(0, 1 − e^{θ (Δ_Y(V) − t)}) · C_{T_J}(V) dV;

for finitely many classes the product of the cut-offs keeps one minus the sum of the parts
lost. With `J = 0` this is the statement of one step with `8 θ ≤ β` in the place of `32 θ ≤ β`
and `K^{4 |Y|}` in the place of `K^{|Y|}`. The part kept is positive only for a level
`t > 32^{J+1} |Y| log K / β`, and for a unitary representation of dimension `d` the deficit `Δ_Y`
is at most `2d |Y|`: a cut-off with a positive part kept vanishes at some configuration only
when `32^{J+1} log K < 2 d β`.

**Proven** (`comparison_step_le_of_relative_bounds`,
`comparison_step_le_of_relative_bounds_of_bounded_energies`,
`comparison_step_le_of_one_bulk_constant`, `comparison_step_le_of_relative_bounds_of_decoration`).
The step also follows from two inequalities, each on one box, with no cut-off, no bound of the
ratio at pairs of configurations and no map between the two boxes. Let `P` and `C` be the two
coarse weights on each coarser box as before, all positive, and `E_half`, `E_full` continuous
energies of the coarser configurations. If, at every `V` and every `V′`,

    P_half(V) ≤ e^{κ_half + ε_half E_half(V)} · C_half(V),        e^{κ_full − ε_full E_full(V′)} · C_full(V′) ≤ P_full(V′),

then

    A(y′; 2N) ≤ A(y; N) + 2 κ_half − κ_full + 2 ε_half ⟨E_half⟩_P + ε_full ⟨E_full⟩_C,

with `⟨E_half⟩_P = ∫ P_half E_half / Z_half(y′; 2N)` and
`⟨E_full⟩_C = ∫ C_full E_full / Z_full(y; N)`. It is the bound by the two means of the
logarithm of the ratio, with
`log ρ_half ≤ κ_half + ε_half E_half` and `κ_full − ε_full E_full ≤ log ρ_full`
(`comparison_step_le_of_relative_bounds_of_ratio`). For `ε_half, ε_full ≥ 0` and energies with
`E_half ≤ B_half`, `E_full ≤ B_full` the two means are replaced by the two bounds; a deficit of
squares is such an energy. With one constant `k` and a number `v`, for
`κ_half = k v + ε_half v` and `κ_full = 2 k v − 2 ε_full v`,

    A(y′; 2N) ≤ A(y; N) + 2 ε_half v + 2 ε_full v + 2 ε_half ⟨E_half⟩_P + ε_full ⟨E_full⟩_C :

a constant of the two weights proportional to the number of sites, the same on the two boxes,
is not in the loss, the box `full` having twice the sites of the box `half`. With no further
kernel the same holds for `D_half` and `D_full`, the means taken with the coarse Boltzmann
weight of the box `half N` at `y′` and with the wave of the box `full N` at `y`.
Asked at every setting `y′ = β_f ≥ 1/(24 d)` and every side `N ≥ 32 · 13728`, at one colder
setting `0 ≤ y = β_c ≤ β_f − Δ` with one shift `Δ > 0`, with a loss of at most `131/6300`, these
two inequalities give cold boxes beyond every bound, last cold settings that tend to infinity
and the mass gap of 2.9 along them, for every compact connected simple Lie group with carrier
of dimension `d` (4.6, `simple_gap_along_lastCold_and_tendsto_of_relative_bounds`).

**Proven** (`comparison_step_eq`, `comparison_step_eq_of_common_kernel`,
`comparison_step_eq_of_decoration`, `comparison_step_le_of_log_mean_of_common_kernel`,
`comparison_step_ge_of_log_mean_of_common_kernel`,
`comparison_step_le_of_relative_bounds_and_exp_moment`,
`comparison_step_le_of_one_bulk_constant_and_exp_moment`). The step is an identity, and every
mean in it is taken with the coarse weights of the side `N`. On each coarser box the integral of
`C` is the total of the box of the side `N` at `y`, and the integral of `C · ρ` is the total of
the box of the side `2N` at `y′` (`totals_of_common_kernel`). With `⟨F⟩ = ∫ C F / ∫ C` on each
box, and with no condition on the sign of `ρ`,

    A(y′; 2N) = A(y; N) + 2 log ⟨ρ_half⟩ − log ⟨ρ_full⟩

(`comparison_step_eq` for two general measures). With no further kernel the two means are the
means at the setting `y`, on the boxes `half N` and `full N`, of `D_half` and `D_full`; that
form of the identity holds for any two sides (`swapDefect4D_decoration_eq`), and each of the two
means is the total of a box at `y′` over the total of a box at `y`, the same for every block
kernel (`ymExpect4D_decoration`): the step with the loss `2 ε_half + ε_full` holds exactly when,
for one constant `Z₀ > 0`, the mean of `D_half` is at most `Z₀ e^{ε_half}` and the mean of
`D_full` is at least `Z₀² e^{−ε_full}` (`swapDefect4D_le_iff_decoration_means`), and a kernel
enters through a bound of its decoration. The
concavity of the logarithm on one box alone gives the two one-sided forms: for `Q_full ≥ 0` and
`ρ_full > 0` continuous in the first, for `Q_half ≥ 0` and `ρ_half > 0` continuous in the second,

    A(y′; 2N) ≤ A(y; N) + 2 log ⟨ρ_half⟩ − ⟨log ρ_full⟩,        A(y′; 2N) ≥ A(y; N) + 2 ⟨log ρ_half⟩ − log ⟨ρ_full⟩

(`comparison_step_le_of_log_mean_sub_mean_of_log`,
`comparison_step_ge_of_mean_of_log_sub_log_mean` for two general measures). The first is the
bound by the two means of the logarithm less twice the relative entropy of the normalised weight
`P_half` with respect to `C_half`. The two inequalities between the weights,
`P_half ≤ e^{κ_half + ε_half E_half} · C_half` and `e^{κ_full − ε_full E_full} · C_full ≤ P_full`,
give, with `Q_full ≥ 0` and no condition on the signs of `C_half`, `P_half`, `K_half`, `Q_half`,

    A(y′; 2N) ≤ A(y; N) + 2 κ_half − κ_full + 2 log ⟨e^{ε_half E_half}⟩ + ε_full ⟨E_full⟩

(`comparison_step_le_of_weight_bounds` for two general measures): the mean of `E_half` with the
coarse weight of the side `2N` is replaced by the logarithm of a mean with the coarse weight of
the side `N`. The upper inequality is integrated as it stands
(`integral_le_exp_mul_integral_exp_mul`); the lower one is integrated against the tangent of the
exponential at the mean of `E_full` (`exp_mean_mul_integral_le_integral`). With one constant `k`
and a number `v`, `κ_half = k v + ε_half v` and `κ_full = 2 k v − 2 ε_full v`, the loss is
`2 ε_half v + 2 ε_full v + 2 log ⟨e^{ε_half E_half}⟩ + ε_full ⟨E_full⟩`.
Asked at every setting `y′ = β_f ≥ 1/(24 d)` and every side `N ≥ 32 · 13728`, at one colder
setting `0 ≤ y = β_c ≤ β_f − Δ` with one shift `Δ > 0`, after any further common kernels, the
first one-sided form with a loss of at most `131/6300`, or the two inequalities with
`2 κ_half − κ_full + 2 log ⟨e^{ε_half E_half}⟩ + ε_full ⟨E_full⟩ ≤ 131/6300`, gives cold boxes
beyond every bound, last cold settings that tend to infinity and the mass gap of 2.9 along
them, for every compact connected simple Lie group with carrier of dimension `d`; under one more
pair of common kernels with `R_full ≥ 0` the loss `2 log ⟨ρ_half⟩ − ⟨log ρ_full⟩` does not rise
(4.6, `simple_gap_along_lastCold_and_tendsto_of_log_mean_at_a_depth`,
`log_mean_loss_le_of_further_common_kernels`).
Read from the mean of `E_half`, the first of the two inequalities has the constant
`κ_half + ε_half ⟨E_half⟩`, and what the half box then adds to the budget beyond twice that
constant is `2 log ⟨e^{ε_half (E_half − m)}⟩`, `m = ⟨E_half⟩`, which for `|E_half − m| ≤ c` is at
most `2 ε_half² e^{|ε_half| c} ⟨(E_half − m)²⟩` (4.6, `log_mean_exp_centred_le`).

**Proven** (`abs_blockStep_le`, `blockStep_latticeCov_sub_bounds`,
`abs_iterate_succ_latticeCov_sub_le`, `abs_blockStep_iterate_latticeCov_sub_le`,
`softStep_fixedPointCov`, `eq_fixedPointCov_of_fixed`, `block_averages_of_latLaplacian4`).
The Gaussian field of the lattice Laplacian. In `d` dimensions let a Gaussian field on the unit
lattice have the covariance `f(k)` at the momentum `k`. Its average over the blocks of `2^d`
sites, with the factor `2^(−(d+2)/2)`, is a Gaussian field on the lattice of twice the spacing,
and in the units of that lattice its covariance is

    (R f)(k) = (1/4) · Σ_{l ∈ {0,1}^d} ∏_μ cos²( (k_μ + 2π l_μ)/4 ) · f( (k + 2π l)/2 )        (`blockStep`),

the sum over the `2^d` momenta of the fine lattice that the average carries to `k`. The weights
of the sum add up to one (`sum_aliasWeight`), so on every set of momenta closed under
`k ↦ (k + 2π l)/2`

    | f | ≤ M   gives   | R f | ≤ M/4,        | f − g | ≤ M   gives   | R^J f − R^J g | ≤ M / 4^J.

Let `Ĉ(k) = ( Σ_μ 4 sin²(k_μ/2) )⁻¹` be the covariance of the lattice Laplacian (`latticeCov`;
in four dimensions the inverse of `latLaplacian4 1`). At every momentum where the symbol
`Σ_μ 4 sin²(k_μ/2)` is not zero, that is, at every `k` outside `2π ℤ^d`
(`lapSymbol_eq_zero_iff`),

    −3/16 ≤ (R Ĉ)(k) − Ĉ(k) ≤ 1/8,        | (R^{J+1} Ĉ)(k) − (R^J Ĉ)(k) | ≤ (3/16) / 4^J   for every J.

The limit `C_∞(k)` of `(R^J Ĉ)(k)` exists (`fixedPointCov`, `tendsto_iterate_latticeCov`), and

    | (R^J Ĉ)(k) − C_∞(k) | ≤ 1 / 4^(J+1),        (R C_∞)(k) = C_∞(k).

Every covariance `g` with `| g − Ĉ | ≤ M` outside `2π ℤ^d` has the same limit,
`| (R^J g)(k) − C_∞(k) | ≤ (M + 1/4) / 4^J` (`abs_iterate_sub_fixedPointCov_le`), and `C_∞` is
the only fixed point of `R` within a bounded distance of `Ĉ`. With a soft block kernel of the
variance `κ` the step is `R f + κ`, and the same statements hold with `3/16 + |κ|` in the place
of `3/16`. The bounds do not depend on the dimension, and they hold at every real momentum, so
on every periodic box with the same constants.

The two lattices of the step of the comparison stand `J` and `J + 1` block steps above one
coarse lattice. For the Gaussian field of the lattice Laplacian the covariances that the two
leave on the coarse lattice are `R^J Ĉ` and `R^{J+1} Ĉ`, and they differ by at most
`(3/16) / 4^J` at every momentum: each common block step divides the difference by four.

**Proven** (`lowCov_le_blockStep_lowCov`, `lowCov_le_iterate`, `lowCov_le_fixedPointCov`,
`zoneFloor_le_lowCov`, `abs_blockLaplacian_succ_sub_le`,
`abs_blockLaplacian_sub_fixedPointLaplacian_le`, `block_laplacian_of_latLaplacian4`). The floor
of the covariances, and the Laplacian of the block-averaged field. With `sinc x = sin x / x`, let

    L(k) = ∏_μ sinc²(k_μ/2) / Σ_μ k_μ²        (`lowCov`).

The block step does not lower it, `L ≤ R L` at every momentum: the term of `l = 0` of `R L` is
`L`, by `sinc x = cos(x/2) · sinc(x/2)`, and the other terms are `≥ 0`. Outside `2π ℤ^d`,
`L ≤ Ĉ`. So for every `J`, for the sharp kernel and for every soft kernel of a variance `κ ≥ 0`,

    L(k) ≤ (R^J Ĉ)(k),        L(k) ≤ C_∞(k),

and on the Brillouin zone `|k_μ| ≤ π`, outside `k = 0`,

    L(k) ≥ (2/π)^(2d) / (d π²)        (`zoneFloor`).

The quadratic form of the field after `J` block averages is the inverse covariance,
`D_J(k) = (R^J Ĉ)(k)⁻¹` (`blockLaplacian`), and `D_∞(k) = C_∞(k)⁻¹` (`fixedPointLaplacian`). For
`0 < m ≤ L(k)`

    | D_{J+1}(k) − D_J(k) | ≤ (3/16 + κ) / m² / 4^J,        | D_J(k) − D_∞(k) | ≤ (4/3)(3/16 + κ) / m² / 4^J.

In four dimensions, on the Brillouin zone and for the sharp kernel, with
`m₄ = (2/π)^8 / (4π²)`,

    (R^J Ĉ)(k) ≥ m₄,        | D_J(k) − D_∞(k) | ≤ (1/4) / m₄² / 4^J        for every J.

The block-averaged lattice Laplacian converges to its fixed-point form at the rate `4^(−J)`,
with one constant on the whole Brillouin zone and on every periodic box. The quadratic forms of
the two lattices of the step, taken `J` and `J + 1` block steps above one coarse lattice, differ
at every momentum of the zone by at most `(3/16) / m₄² / 4^J`.

**Proven** (`prolongL_planeWave`, `blockSumL_planeWave`, `blockCov_planeWave`,
`hasSymbolOn_iterate`, `negLapL_planeWave`, `block_averages_of_a_green_operator`). The block
average on lattice fields. Fields are complex functions on `ℤ^d`. The block sum `S` adds a field
over the `2^d` sites `2x′ + e`, `e ∈ {0,1}^d`, of the block of the coarse site `x′`; its
transpose `Sᵀ` gives the fine site `x` the value of the coarse field at `⌊x/2⌋`; and for a
linear operator `G` on the fine fields

    blockCov G = 2^(−(d+2)) · S ∘ G ∘ Sᵀ

is the operator of the covariance of the block average of a field with the covariance operator
`G`. On the plane wave `e_k(x) = exp(i k·x)`,

    Sᵀ e_k = Σ_{l ∈ {0,1}^d} a_l(k) · e_{(k + 2π l)/2},        S e_p = ∏_μ (1 + e^{i p_μ}) · e_{2p},

with `a_l(k) = ∏_μ (1 + e^{−i (k_μ + 2π l_μ)/2}) / 2`. If `G e_p = g(p) · e_p` at the `2^d`
momenta `p = (k + 2π l)/2`, then

    (blockCov G) e_k = (R g)(k) · e_k.

On a set of momenta closed under `k ↦ (k + 2π l)/2`, an operator with the symbol `g` has, after
`J` block averages, the symbol `R^J g`. The lattice Laplacian
`(−Δψ)(x) = Σ_μ ( 2ψ(x) − ψ(x + e_μ) − ψ(x − e_μ) )` multiplies `e_p` by `Σ_μ 4 sin²(p_μ/2)`. So
for every linear `G` with `G(−Δ e_p) = e_p` at the momenta `p` outside `2π ℤ^d`, every `J` and
every `k` outside `2π ℤ^d`,

    (blockCov^J G) e_k = (R^J Ĉ)(k) · e_k,        | (R^J Ĉ)(k) − C_∞(k) | ≤ 1 / 4^(J+1).

The step `R` on covariances in momentum space is the block average of the operators on the
fields of the lattice. Of `G` nothing is used beyond linearity and its action on the plane
waves of the momenta outside `2π ℤ^d`.

**Proven** (`polymer_swapDefect_volume_free_and_perturbation_bound`). Let `a > 0`, `M ≥ 0`,
`ε ≥ 0`, `N ≥ 1`. Let the logarithms of the two totals be sums over the sites of the two boxes
of a common number `f` plus a remainder at each site,

    log Z_half = ∑_x ( f + r_half(x) ),        log Z_full = ∑_x ( f + r_full(x) ),

with `| r(x) | ≤ M · e^(−a N)` at every site of either box. Then

    2 · log Z_half − log Z_full  =  2 · ∑_x r_half(x) − ∑_x r_full(x),        | 2 · log Z_half − log Z_full | ≤ ( 768 / a⁴ ) · M .

If a second pair of sums has another common number `f′` and remainders within `ε · e^(−a N)` of
the first at every site, its combination differs from the first by at most `( 768 / a⁴ ) · ε`.
The bounds do not depend on the side `N`: the half box has `8 N⁴` sites and the full box
`16 N⁴`, so the common number cancels, and `N⁴ e^(−a N)` is at most `24 / a⁴`.

**Proven** (`swapDefect_spectral_deriv_identity_and_bound`). Let `λ₀, …, λ_k` be positive
functions of a real variable, differentiable at `s`, with `λ_j(s) ≤ λ₀(s)`; let
`Z_half = ∑ λ_j^N`, `Z_full = ∑ λ_j^(2N)`, `A = 2 · log Z_half − log Z_full`, and at `s` let
`r_j = ( λ_j / λ₀ )^N` for `j ≥ 1`, `R₁ = ∑ r_j`, `R₂ = ∑ r_j²`. Then

    A(s) = 2 · log( 1 + R₁ ) − log( 1 + R₂ ),        R₁ ≤ e^(A(s)) − 1,

    A′(s) = 2 N · ∑_j r_j · ( 1 / ( 1 + R₁ ) − r_j / ( 1 + R₂ ) ) · ( λ_j′ / λ_j − λ₀′ / λ₀ ),

and `| A′(s) | ≤ 2 · ( e^(A(s)) − 1 ) · M` whenever every `| λ_j′ / λ_j − λ₀′ / λ₀ |` is at most
`M / N`. The power of the largest of the functions cancels from the comparison, and what is
left of the derivative is governed by the rates at which the ratios `λ_j / λ₀` move.

**Proven** (`naive_volume_free_cold_perturbation_false`). For the pair
`Z_half = 1 + e^(8 N⁴ (β − β_c))`, `Z_full = 1 + e^(16 N⁴ (β − β_c))` and its comparison `A`: at
`β₀ = β_c − log 160 / ( 8 N⁴ )`, for every `N ≥ 1`, `A(β₀; N) ≤ 1/80`,
`A(β₀; 2^r N) ≤ (1/68) · (17/20)^(2^r)` for every `r`, and the derivative of `A` in `β` at `β₀`
is at least `N⁴ / 20`. For every `C > 0` there are `N ≥ 1`, a setting `β₀` and `ε > 0` with
`A(β₀; N) ≤ 1/80`, `A(β₀ + ε; N) > 1/2` and `A(β₀ + ε; N) − A(β₀; N) > C · ε`. In this pair a box
is cold and stays cold under every doubling, and a shift of the setting of order `N⁻⁴` makes it
not cold; a bound of the change of the comparison by a constant times the shift of the
setting, with a constant that does not depend on the side, does not follow from coldness and
the doubling law.

**Proven** (`coldSequence_of_iterated_rg_bulk_cancel_and_fixed_base`). Let `F` be a faithful
carrier, `M₀ ≥ 1`, and `y₀, y₁, …` settings with `y_m ≥ c₁` and
`| y_{m+1} − T(y_m) | ≤ err_m` with `∑ err_m` finite. Suppose there are numbers `κ_m`, `h_m`,
`f_m` with

    log Z( y_m ; half 2^m M₀ ) = κ_m + h_m,        log Z( y_m ; full 2^m M₀ ) = 2 κ_m + f_m,

and `| ( 2 h_m − f_m ) − A_* | ≤ C · ε_m` with `ε_m → 0` and `A_* < 1/80`. Then `M₀` has a cold
sequence with summable steps. The combination `2 h_m − f_m` is the comparison of the box of
side `2^m M₀` at `y_m`.

A cold sequence need not be an orbit. The carrier has **the step of one scale above the setting
`β_uv`, with the constant `C ≥ 0`** (`UVTwoLoopDyadicStep4D F β_uv C`), when every cold box, of
any side `N ≥ 1` at any setting `y ≥ β_uv`, has a setting `y′` with

    | y′ − T(y) | ≤ C / y²

at which the box of the doubled side `2 · N` is cold. The statement is about cold boxes only,
one doubling at a time, and the setting of the doubled box may miss the step by as much as
`C / y²`.

**Proven** (`exists_coldChain_of_unboundedCold_and_uvStep`,
`coldSequence_of_unboundedCold_and_uvStep`). Let `F` be a faithful carrier that has cold boxes
at settings beyond every bound (`UnboundedCold`, 4.3) and the step of one scale above some
setting, with some constant `C`. Then there are a base side `M ≥ 1`, a floor `B₀ ≥ c₁` and
settings `y₀, y₁, …` such that, at every `m`,

    y_m ≥ B₀ + m · c₁ · log 2 / 2,        | y_{m+1} − T(y_m) | ≤ C / y_m²,

and the box of side `2^m · M` is cold at `y_m`; the errors `C / y_m²` have a finite sum, and
`y_m` tends to infinity. In particular there is a cold sequence with summable steps on `M`.

The steps. Cold boxes beyond every bound give one cold box `(y₀, M)` whose setting is above
`β_uv`, above `c₁`, and so large that `C / y² ≤ c₁ · log 2 / 2` from it on. The step of one scale
carries a cold box at `y` to a cold box of the doubled side at a setting within `C / y²` of
`T(y)`; since `T(y) ≥ y + c₁ · log 2`, the new setting is at least `y + c₁ · log 2 / 2`. The
settings are chosen one rung at a time (`exists_seq_of_step`). They rise at least linearly in
the rung, so the errors fall at least as the inverse square of the rung, and their sum is
finite.

Settings that follow the step to within errors of finite sum have one explicit form. This is a
statement about the step alone; no box enters it.

**Proven** (`twoLoop_summable_to_explicit_schedule`). Let `c₁ > 0`. Let `y₀, y₁, …` be real
numbers with `y_m ≥ c₁` at every `m`, and let `err_m ≥ 0` have a finite sum, with

    | y_{m+1} − ( y_m + c₁ · log 2 + (51/121) · c₁² · log 2 / y_m ) | ≤ err_m    at every m.

Then there are a rung `m₀`, a number `β₀ ≥ 2 c₁`, and corrections `δ_k ≥ −c₁` that tend to
zero, such that

    y_{m₀+k} = β₀ + k · c₁ · log 2 + (51/121) · c₁ · log( β₀ / c₁ + k · log 2 ) + δ_k    at every k.

The steps. Write `a = c₁ · log 2` and `b = (51/121) · c₁² · log 2`. From some rung on, `err_m`
is below `a/2`, so every step is at least `a/2` and the settings rise at least linearly in the
rung. Counted from that rung, `y_k` is then within a constant times `√(k + 1)` of
`y₀ + k · a`, because `Σ_{j<k} 1/(j + 1) ≤ 3 · √(k + 1)` (`sum_inv_le_three_sqrt`). Put
`u_k = y_k − k · a − (b/a) · log( y₀/c₁ + k · log 2 )`. The step from `u_k` to `u_{k+1}` is the
error of the step, plus `b/y_k − b/(y₀ + k · a)`, plus `(b/a) · ( x − log(1 + x) )` at
`x = a/(y₀ + k · a)`; by the bound on `y_k` and by `0 ≤ x − log(1 + x) ≤ x²/2`
(`sub_log_one_add_bounds`), its size is at most `err_k` plus a constant times
`√(k + 1)/(k + 1)²` plus a constant times `1/(k + 1)²`. These have a finite sum
(`summable_sqrt_div_sq`), so `u_k` has a limit (`tendsto_of_summable_norm_sub`). Two shifts of
the rung make `β₀ ≥ 2 c₁` and every `δ_k ≥ −c₁`.

The explicit form says how long the boxes of an orbit are. Write

    a₂(y) = ( y / c₁ )^(51/121) · e^(−y/c₁)        (`twoLoopSpacing`)

for the spacing that the law of the coupling at two loops gives the setting `y`, up to a
constant factor [2, 3].

**Proven** (`twoLoopOrbit_explicit_schedule`, `twoLoop_physical_length_converges`). For
`c₁ > 0` and every seed `x > 0`, the orbit of `x` has the explicit form above from some rung on,
and the numbers

    2^j · a₂( Tʲ(x) )

tend to a positive number `ℓ_*` as `j` grows.

The steps. From a rung `j₀` on, the orbit is at least `c₁`, because it rises by at least
`c₁ · log 2` at each step; the orbit counted from that rung follows the step with every error
zero, so it has the explicit form: `T^{m₀+k}(x) = β₀ + k · c₁ · log 2 + (51/121) · c₁ · log s_k +
δ_k`, with `s_k = β₀/c₁ + k · log 2`. Then

    2^(m₀+k) · a₂( T^{m₀+k}(x) ) = 2^{m₀} · e^(−β₀/c₁) · ( ( T^{m₀+k}(x) / c₁ ) / s_k )^(51/121) · e^(−δ_k/c₁).

The quotient in the bracket is `1 + (51/121) · log s_k / s_k + (δ_k / c₁) / s_k`, which tends
to `1`, and `δ_k` tends to zero. The limit is `ℓ_* = 2^{m₀} · e^(−β₀/c₁)`.

Along an orbit the side doubles at each rung, and the two-loop spacing falls by a factor that
tends to one half: measured in that spacing, the boxes of an orbit tend to one length.

The orbit is one case. The same holds for every sequence of settings that follows the step to
within errors of finite sum.

**Proven** (`length_tendsto_of_schedule`, `chain_length_tendsto`). Let `c₁ > 0`. For positive
numbers of the explicit form

    w_k = β₀ + k · c₁ · log 2 + (51/121) · c₁ · log( β₀ / c₁ + k · log 2 ) + δ_k,

with `β₀ ≥ 2 c₁` and corrections `δ_k` that tend to zero, the numbers `2^k · a₂(w_k)` tend to
`e^(−β₀/c₁)`. And for numbers `y_m ≥ c₁` and errors `err_m ≥ 0` of finite sum, with

    | y_{m+1} − ( y_m + c₁ · log 2 + (51/121) · c₁² · log 2 / y_m ) | ≤ err_m    at every m,

the numbers `2^m · a₂(y_m)` tend to a positive number.

The steps. For the explicit form the computation is the one above, with `w_k` in the place of
`T^{m₀+k}(x)`: the number `2^k · a₂(w_k)` is `e^(−β₀/c₁)` times the `51/121`-th power of a
quotient that tends to `1`, times `e^(−δ_k/c₁)`. Numbers that follow the step to within errors
of finite sum have the explicit form from a rung `m₀` on, and the limit is
`2^{m₀} · e^(−β₀/c₁)`.

Two controls mark out what a cold orbit asks. A function of the side times the two-loop spacing
alone has one: for `A₀(β; N) = (1/80) · e^(1 − N · a₂(β))` (`asympFreeModelDefect`), every
`c₁ > 0` and every seed `x > 0` have a base side `M ≥ 1` with `A₀( Tʲ(x) ; 2^j · M ) ≤ 1/80` at
every rung (`existsColdOrbit_asymptotically_free_model`). The numbers `2^j · a₂( Tʲ(x) )` are
positive and tend to `ℓ_* > 0`, so they are all at least one number `c > 0`, and for a base
side `M > 1/c` the exponent `1 − N · a₂(β)` is at most zero at every rung. A comparison that is
hot at every large setting has none: if a faithful carrier has a setting `β_c` such that every
box, of every side `N ≥ 1`, at every setting `β ≥ β_c`, reads more than `1/80`, then no seed
`x > 0` and no base side `M ≥ 1` have `reading(x, j) ≤ 1/80` at every rung
(`no_cold_orbit_of_terminal_hot`), because the orbit passes every setting (6.1).

**Proven** (`exists_cold_faithfulTwoLoopSchedule_of_coldSequence`). From a cold sequence with
summable steps on `M` there are a rung `m₀`, a setting `β₀ ≥ 2 c₁`, and corrections `δ_m ≥ −c₁`
that tend to zero, such that the settings

    β_m = β₀ + m · c₁ · log 2 + (51/121) · c₁ · log( β₀ / c₁ + m · log 2 ) + δ_m
                                                        (`faithfulTwoLoopBetaSchedule`)

are cold on the doubling ladder of the base side `2^{m₀} · M`:
`A(β_m ; 2^m · 2^{m₀} · M) ≤ 1/80` for every `m`.

A cold sequence asks its three conditions from some rung on. Asked at every rung, with errors
that are not negative and settings that tend to infinity, they make a **cold chain with summable
steps** (`SummableTwoLoopColdChain`): a base side `M ≥ 1`, settings `y_m ≥ c₁` that tend to
infinity, and errors `err_m ≥ 0` of finite sum, with

    | y_{m+1} − T(y_m) | ≤ err_m    and    A( y_m ; 2^m · M ) ≤ 1/80    at every rung m.

The definition is made for any function `A` of a setting and a side and any number `c₁`, with
`T(y) = y + c₁ · log 2 + (51/121) · c₁² · log 2 / y`; for a faithful carrier, `A` is its
comparison and `c₁` its constant.

**Proven** (`chain_of_eventual`, `coldSequence_of_chain`). Let `c₁ > 0` and `M ≥ 1`. If
settings `y_m` and errors `err_m` of finite sum have, from some rung on, `y_m ≥ c₁`,
`| y_{m+1} − T(y_m) | ≤ err_m` and `A( y_m ; 2^m · M ) ≤ 1/80`, there are a rung `m₀` and a cold
chain with the base side `2^{m₀} · M` and the settings `y_{m₀+m}`. And for a faithful carrier, a
cold chain of its comparison on the base side `M` is a cold sequence with summable steps on
`M`.

The steps. The three conditions hold together from one rung `m₀` on. The errors from that rung
are at least the sizes they bound, so they are not negative. Each step rises by at least
`c₁ · log 2` less its error, so `y_{m₀+m}` is at least `y_{m₀} + m · c₁ · log 2` less the sum of
the errors: the settings tend to infinity.

**Proven** (`coldAlong_coldScale_tunedWithin_of_coldChain`). Let `c₁ > 0`. Along a cold chain
the numbers

    2^m · M · a₂(y_m)

tend to a positive number `ℓ_*`. And for every `ε > 0` there is a rung `m₁` such that, counted
from it, every box of the chain is cold, the settings and the sides rise beyond every bound, and

    | 2^m · M · a₂(y_m) / ℓ_* − 1 | ≤ ε    at every rung.

Measured in the two-loop spacing, the boxes of a cold chain tend to one length, as the boxes of
an orbit do.

A cold chain is reached from five hypotheses, each sufficient alone. They are made for any
function `A` of a setting and a side, and gathered in one statement (`UnifiedColdRoute4D`).

(a) *A cold orbit.* A base side `M ≥ 1` and a seed `x > 0` with `A( Tʲ(x) ; 2^j · M ) ≤ 1/80` at
every rung `j` (`ColdOrbit`).

(b) *Cold boxes beyond every bound, and the step of one scale.* Above every bound a setting `y`
and a side `N ≥ 1` with `A( y ; N ) ≤ 1/80` (`UnboundedColdSeq`); and a setting `β_uv` and a
constant `C ≥ 0` such that every side `N ≥ 1` and every setting `y ≥ β_uv` with
`A( y ; N ) ≤ 1/80` have a setting `y′` with `| y′ − T(y) | ≤ C / y²` and
`A( y′ ; 2N ) ≤ 1/80` (`UVColdTiltTwoLoopSandwich`).

(c) *One cold box, and the step of one scale.* The step of one scale as in (b), and one side
`M ≥ 1` and one setting `y₀` with `A( y₀ ; M ) ≤ 1/80` and

    y₀ ≥ β_uv,    y₀ ≥ c₁,    y₀ ≥ c₁ · log 2 / 2,    C / y₀² ≤ c₁ · log 2 / 2.

(d) *One cold setting for every side, following the step.* A setting `β_uv`, a constant `C ≥ 0`
and settings `λ_N`, one for every side `N`, that tend to infinity with `N`, with
`A( λ_N ; N ) ≤ 1/80` for every `N ≥ 1` and

    | λ_{2N} − T(λ_N) | ≤ C / λ_N²    for every N ≥ 1 with λ_N ≥ β_uv      (`LastColdTwoLoopStep`).

(e) *A cold chain.*

**Proven** (`summableTwoLoopColdChain_of_unified_cold_route`,
`summableTwoLoopColdChain_of_anchor_and_sandwich`). Let `c₁ > 0`. Each of the five gives a cold
chain with summable steps.

The steps. From (a): the orbit, counted from a rung at which it is at least `c₁`, with every
error zero. From (c): the step of one scale carries the cold box at a setting `y` to a cold box
of the doubled side at a setting within `C / y²` of `T(y)`. Each new setting is at least
`c₁ · log 2 / 2` above the one before, so the four bounds on `y₀` hold at every later setting,
the settings satisfy `y_m ≥ y₀ + m · c₁ · log 2 / 2`, and the errors `C / y_m²` have a finite
sum. From (b): cold boxes beyond every bound give one cold box at a setting at or above

    max( max( β_uv, c₁ ), max( c₁ · log 2 / 2, √( 2C / (c₁ · log 2) ) + 1 ) ),

and a setting at or above that number has the four bounds of (c) (`anchor_bounds`). From (d):
the settings `λ_{2^m · M}`, from a side `M` at which `λ_M` is at or above the same number.

**Proven** (`unifiedColdRoute_iff_exists_coldSequence`). For the comparison of a faithful
carrier, with `c₁` its constant: one of the five holds exactly when some base side has a cold
sequence with summable steps.

*Finite-horizon variational cost equivalence.* For a faithful carrier `F` and base side `M`,
define the one-step charge

    charge F M y j  =  | y(j + 1) − T(y(j)) | + ( max( 0, A(y(j); 2^j · M) − 1/60 ) )²
                                                        (`charge`, `charge_nn`).

**Proven** (`wall_iff`, `wall_iff_boundedStarts`). `Wall1WeakCouplingColdRoute4D` at Wilson's
comparison holds **if and only if** there exist `M ≥ 1`, `Y` and `B` such that for every
finite horizon `n` some finite sequence `y` with `y(0) ≤ Y` and `c₁ ≤ y(j)` for `j ≤ n`
has `Σ_{j < n} charge F M y j ≤ B` (`boundedStarts`, `finiteCost`): the sequence may depend
on `n`, coldness is relaxed to `1/60`, and hot overshoots are controlled only by their
`L²` sum.

*The comparison restricted by the number of rough plaquettes.*

The cost above uses the whole Wilson integral. We give an equivalent cost in which one
counts rough plaquettes in balls. A field can have rough plaquettes in many different parts
of the torus. What matters is how many of them lie together in any one ball. The radius of
the ball will grow with the setting, and the bound on the number will stay fixed.

Fix a faithful carrier `F` of dimension `d` and a number `ε > 0`. Call a plaquette `p` rough
at the field `U` when its Wilson deficit `d − F.wilsonPlaq(holonomy(U,p))` is at least `ε`.
Use the periodic maximum distance on the sites. Write `E(r,k)` for the event that every
closed ball of radius `r` contains fewer than `k` rough plaquettes, counted at their base
sites. Two rough plaquettes in different planes at one site count twice. Write `u` for the
Wilson probability of the complement.

**Proven** (`sparse_iff`, `witness_count`, `escape_le`). On a torus of `V` sites with all
four sides even, at `β ≥ slrpPeierlsBetaMin d ε 1`,

    u ≤ V · (6(2r + 1)⁴)^k · exp(−ε β k / 48).

Indeed, failure of the count gives a centre and a set of exactly `k` different rough
plaquettes based in its ball. Conversely any such set violates the count. There are at most
`(2r + 1)⁴` sites in each ball, including when the ball wraps round the torus, and six choices
of plane at each site. The number of sets at one centre is at most the `k`-th power of the
number of available plaquettes. Sum the estimate of 5.13 for a prescribed set, with `K = 1`,
over these sets and over all `V` centres. Overlaps between balls and between sets require
no independence.

**Proven** (`local_count_paid`, `cap_spec`, `volume_paid`, `escape_dyadic`, `bound_summable`).
Fix `M ≥ 1`, `s > 0` and `q > 0`. For the sides `Nⱼ = 2^j · M` put

    r(β)  = ⌊ exp(ε β / 384) ⌋,
    k     = ⌈ 96 (4 log 2 + q) / (ε s) ⌉,
    δⱼ    = (2M)⁴ · 486^k · exp(−q j).

For `j ≥ 1` both the half box and the full box of side parameter `Nⱼ` have even sides and
at most `(2Nⱼ)⁴` sites. On each, `u ≤ δⱼ` whenever `β ≥ s j` and `β` is at or above the
Peierls threshold. To see the choice of constants, put `v = exp(ε β / 384) ≥ 1`. Then
`2r + 1 ≤ 3v` and `6(2r + 1)⁴ ≤ 486 exp(ε β / 96)`. The count inside one ball thus uses
half the exponent in the probability estimate. The other half gives

    (2Nⱼ)⁴ · 486^k · exp(−ε β k / 96)
      ≤ (2M)⁴ · 486^k · exp((4 log 2 − ε s k / 96) j) ≤ δⱼ.

The series of the `δⱼ` converges. In particular, from one rung on, both the threshold on
`β` and `δⱼ ≤ 1/2` hold throughout the range `β ≥ s j`.

**Proven** (`partition_eq`, `log_sparseZ`, `swap_approx`, `eventually_swap`). Write `Zₛ` for
the integral of the Wilson weight over `E(r(β),k)` with the original product Haar measure.
Write `Aₛ` for twice the logarithm of `Zₛ` on the half box less the logarithm of `Zₛ` on the
full box. On each box `Zₛ = (1 − u) Z`. Thus for `δⱼ ≤ 1/2` under the preceding bounds,

    Zₛ > 0,       0 ≤ log Z − log Zₛ = −log(1 − u) ≤ u/(1 − u) ≤ 2δⱼ.

Call the two logarithmic losses `l_h` and `l_f`. The signed loss `2l_h − l_f` lies between
`−2δⱼ` and `4δⱼ`. Consequently, uniformly for `β ≥ s j` from one rung on,

    | A(β; Nⱼ) − Aₛ(β; Nⱼ) | ≤ 4δⱼ.

*The signed integral along the tilt.*

**Proven** (`integral_slope`, `integrated_error`, `orbit_cost`). Let `b` and `β` be the
coarse and fine settings, `a` the strength of the staple, and `S(t)` the signed mean
`tiltSlope` at side `N`. This is twice the tilted mean of the remainder on the half box
less its tilted mean on the full box. For `b, β ≥ 0` and `N ≥ 1`,

    ∫₀¹ S(t) dt = A(β; 2N) − A(b; N).

The derivative of the tilted comparison is `S`. The variance formula of 6.11 gives the
continuity of `S`. At tilt zero the comparison is the coarse one, and at tilt one integration
of the staple kernel gives the fine one. The fundamental theorem of calculus gives the
identity. Apply the preceding bound at both ends. For all sufficiently large `j`, every real
`a`, `b ≥ s j` and `β ≥ s(j + 1)`, with `N = Nⱼ`,

    | ∫₀¹ S(t) dt − (Aₛ(β; Nⱼ₊₁) − Aₛ(b; Nⱼ)) | ≤ 4δⱼ₊₁ + 4δⱼ.

On the exact orbit `yⱼ = Tʲ(x₀)` from any `x₀ > 0`, take `s = c₁ log 2`, `b = yⱼ` and
`β = yⱼ₊₁`. The lower bound of 6.1 applies at each end. The absolute differences in this
display have finite sum even when the strength of the staple changes at every rung.

*The finite costs on the restricted fields.*

**Proven** (`path_bounds`, `uniform_tail`, `wall_iff_sparseStarts`). Fix any `ε, q > 0` and
now choose `s = c₁ log 2 / 2` in the count above. Wilson's `Wall1WeakCouplingColdRoute4D`
holds if and only if there exist `M ≥ 1` and finite bounds `Y,B` such that, for every `n`,
some path `y₀,…,yₙ` satisfies `y₀ ≤ Y`, `yⱼ ≥ c₁` for `0 ≤ j ≤ n` and

    Σ_{j < n} ( | yⱼ₊₁ − T(yⱼ) | + ( max(0, Aₛ(yⱼ; 2^j · M) − 1/70) )² ) ≤ B.

One pair of bounds serves every horizon. The path may change with the horizon. The cost
uses Lean's real logarithm, with its value zero at zero. The comparison of the two costs
below uses only a tail on which both restricted integrals are positive.

Put `a₁ = c₁ log 2` and `a₂ = (51/121)c₁² log 2`. A bound `B` on the sum of the absolute
step errors gives, at every rung of the path,

    j a₁ − B ≤ yⱼ ≤ Y + j(a₁ + a₂/c₁) + B.

Indeed the increment before the error is `a₁ + a₂/yⱼ`, between `a₁` and `a₁ + a₂/c₁`.
For `j a₁/2 ≥ B` the lower estimate gives `yⱼ ≥ s j`. Choose a single rung `R` so that
from `R` on this inequality holds, the comparison bound applies and `4δⱼ ≤ 1/560`.

In the forward direction take the cold chain with summable step errors supplied by the cold
route. Use their sum for `B` in the preceding estimate. The chain has `A ≤ 1/80` at each
rung. Hence `Aₛ ≤ 1/80 + 1/560 = 1/70` from `R` on. Only finitely many squared excesses
contribute, and adding them to the error sum bounds every finite cost.

Conversely, take the path for horizon `R + n` and read its last `n` steps from the new base
side `2^R · M`. The upper estimate bounds its starting setting `y_R` independently of `n`.
At every one of these steps `A ≤ Aₛ + 1/560` and `1/70 + 1/560 ≤ 1/60`. Thus the positive
excess of `A` over `1/60` is at most that of `Aₛ` over `1/70`. The step errors are unchanged.
The cost of the unrestricted path is at most `B`. Apply `wall_iff_boundedStarts` at the new
base side. This transfer precedes the compactness argument, so the changing boundary of
`E(r(β),k)` requires no continuity argument.

A cold sequence is what the statements on the fields take from the dial.

**Proven** (`groundedGap_of_coldSequence_and_reduced_forms`). Let `(G, L)` be a compact
connected simple Lie group whose carrier is injective, and `ℓ > 0`. From a cold sequence with
summable steps on some base side, and from the four statements on the fields along the cold
schedules of the form above (`SignProductsAlongColdTwoLoopSchedules`,
`FourPointFloorAlongColdTwoLoopSchedules`, `TestFreeMidpointAlongColdTwoLoopSchedules`,
`WilsonTwoPointMatchAlongColdTwoLoopSchedules`), there is a grounded theory `𝒯`
(`GroundedYangMills4D G L`) whose gap is

    𝒯.Δ = log(20/17) / ℓ.

*One cold schedule on large tori suffices (`ERF22`), and one-sided matching from the entrance
stands in place of the sequence (`ERF12`, `ERF15`).*

**Proven** (`groundedGap_of_one_cold_twoLoop_schedule_and_reduced_forms`,
`reducedFormsAtSchedule_of_along`, `ReducedFormsAtScheduleOnLargeTori.mono`,
`simple_groundedGap_of_oneSided_matching_and_reduced_forms`,
`sun_groundedGap_of_oneSided_matching_and_reduced_forms`).
(i) The four statements on the fields need not hold along every cold faithful two-loop schedule
nor on every torus size: given **one** cold faithful two-loop schedule on one base side `M₁`
and the four reduced forms **at that schedule alone** on torus exponents `K m ≥ K_min`
(`ReducedFormsAtScheduleOnLargeTori`), the grounded theory `GroundedYangMills4D G L` follows
with exact mass gap `log(20/17) / ℓ`, and raising `K_min` only weakens the hypothesis.
(ii) From the entrance of 2.9 (`M ≥ 13728`, `0 < x₀ ≤ 1/(24 d)`; for `SU(N)`,
`x₀ ≤ 1/(24 N)`), one-sided matching along the orbit of `x₀` with partial sums of losses at
most `31/2800` together with the four reduced forms yields `GroundedYangMills4D G L` with gap
`log(20/17) / ℓ`.

A grounded theory holds a ladder of boxes whose spacing tends to zero while their physical side
and their settings rise beyond every bound, a local field on them that no re-basing changes,
the functionals that are the limits of its readings, with their invariance under the motions of
four-dimensional space and their reflection positivity, a space of states with a vacuum and
with the motions of space-time acting on it, a gap `Δ > 0` in its spectrum, a state orthogonal
to the vacuum, a positive variance across a positive time, and a four-point cumulant that is
not zero.

The last two items say that the theory is not empty and is not free, in the following sense.

**Proven** (`os_gap_upper_bound_of_surviving_correlation`). In a real inner product space let
`ψ` and `Pψ` be two vectors with

    ε ≤ ⟨ψ, Pψ⟩ ≤ e^{−Δ·t} · ‖ψ‖²,        ‖ψ‖² ≤ B,        ε > 0,   t > 0 .

Then `ψ ≠ 0`, `B > 0`, and `Δ ≤ log(B/ε) / t`. A correlation that is still at least `ε` across
the time `t` holds the rate of its decay below `log(B/ε)/t`: the gap of a theory with such a
correlation is a finite number.

A four-point cumulant that is not zero is the mark of a weight that is not Gaussian: for the
Gaussian weight `e^{−a x²}`, `a > 0`, the second moment is `1/(2a)`, the fourth moment is
`3/(4a²)`, and the fourth moment less three times the square of the second is zero
(`centered_gaussian_ursell4_eq_zero`).

### 6.3 Finite stretches of the ladder are enough

**Proven** (`finite_iff`). Let `(G, L)` be a compact connected simple Lie group whose carrier is
injective, `M` a base side, and `K` a compact set of positive settings. The following are
equivalent.

(a) For every `n` there is a seed `x ∈ K` with `reading(x, j) ≤ 1/80 + 1/(n + 1)` at every
rung `j ≤ n`.

(b) There is a seed `x ∈ K` with `reading(x, j) ≤ 1/80` at every rung `j`.

In (a) the seed may change with `n`; one seed serves all the rungs of its own stretch. The
steps. The seeds of (a) have a subsequence that converges to a seed of `K`. Each reading is a
continuous function of the seed, because the comparison is continuous in the setting (2.2) and
`T` is continuous on the positive settings. The margins `1/(n + 1)` tend to zero. So the limit
seed has every reading at most `1/80`.

**Proven** (`cold_sequence_of_finite`). With `M ≥ 1`, (a) gives a cold sequence with summable
steps on `M`.

### 6.4 The first failed doubling of an orbit

By the entrance of 2.9, every setting `0 ≤ β ≤ 1/(24d)` is cold at every side `M ≥ 13728`. So
the first reading of a seed at or below `1/(24d)` is cold, and an orbit that is not cold has a
first doubling that fails. The statement of 4.3 on a doubling that fails applies to it.

**Proven** (`orbit_or_uniform_failure`). Let `(G, L)` be a compact connected simple Lie group
whose carrier is injective, of dimension `d`. Let `M ≥ 13728`, and let `K` be a compact set of
positive settings at or below `1/(24d)`. Then one of the following holds.

(a) Some seed `x ∈ K` has `reading(x, j) ≤ 1/80` at every rung `j`.

(b) There is one `n` such that every seed `x ∈ K` has a reading above `1/80 + 1/(n + 1)` at
some rung `i ≤ n`, and has a rung `j < n` with `reading(x, i) ≤ 1/80` for every `i ≤ j`,
`reading(x, j + 1) > 1/80`, and, with `N = 2^j · M`, a setting `z` between `Tʲ(x)` and
`T^{j+1}(x)` at which

    1/160 < A(z; 2N) < 1/80        and        ( T^{j+1}(x) − Tʲ(x) ) · A′(z; 2N) > 1/160.

In (b) the failure is uniform: one stretch of the ladder defeats every seed of `K`, by a
margin. The length of the step of the orbit, `c₁ · log 2 + (51/121) · c₁² · log 2 / Tʲ(x)`, is
fixed by the step. So an orbit leaves the cold boxes only through a setting at which the
doubled side reads between a half of the bar and the bar and its slope exceeds `1/160` divided
by that length (`failed_step`, `response_eq_defectSlope`).

The place of a failed doubling is marked more closely by the curvature of 4.1.

**Proven** (`half_drop`, `failure_contact`). Let `F` be a faithful carrier, `N ≥ 1` a side and
`y` a setting with `A(y; N) ≤ 1/80`. Then `A(y; 2N) ≤ A(y; N) / 2`. And if `0 < h`, `2h < y`
and `A(y + h; 2N) > 1/80`, there is a number `t` with `−2 < t < 1` such that the setting
`x = y + h · t` is positive and

    A(x; 2N) < 1/80,                  A(x; 2N) ≤ (t + 2)(t + 3) / 960,
    h · A′(x; 2N) = (2t + 5) / 960,    h² · A″(x; 2N) ≥ 1/480,

with `A′` the slope and `A″` the curvature of the comparison in the setting (`defectSlope`,
`defectCurvature`). The steps. Read the comparison of the doubled box along `x = y + h · t`
and subtract the parabola `(t + 2)(t + 3)/960`. The parabola is zero at `t = −2`, a half of the
bar at `t = 0`, the bar at `t = 1`, and below the bar between. The difference is at least zero
at `t = −2`, where the comparison is not negative; at most zero at `t = 0`, where the doubled
box reads at most a half of the bar; and above zero at `t = 1`. Its least value on
`−2 ≤ t ≤ 1` is therefore taken inside, at a point where the difference is at most zero, its
slope is zero and its curvature is at least zero (`contact`).

*The two responses at one setting after the restriction of 6.2.*

The point just found depends on the full comparison. To keep that point while restricting
the fields, we estimate the two moments on the same event, uniformly over the interval of
settings in which the point may lie.

**Proven** (`mean_bound`, `moments`). Fix one box and one setting. Write `⟨·⟩ₛ` for the
Wilson integral on `E(r(β),k)` divided by `Zₛ` and `⟨·⟩` for the full Wilson expectation.
If `u ≤ δ ≤ 1/2` and a continuous real observable `X` has `|X| ≤ H`, then

    | ⟨X⟩ − ⟨X⟩ₛ | ≤ 2Hδ,
    | Var(X) − Varₛ(X) | ≤ 6H²δ.

Indeed `|⟨X⟩ₛ| ≤ H`. On the retained event the contribution to the full mean is
`(1 − u)⟨X⟩ₛ`. The absolute contribution of the complement is at most `Hu`. These two
terms give the first bound. Applying it to `X²` costs `2H²δ`. The difference of the
squares of the means costs at most `2Hδ · 2H`, giving the second bound.

On each box take `X` to be the sum of the Wilson characters of all its plaquettes.
Let `Pₛ` be twice its conditional mean on the half box less its conditional mean on the
full box. Define `Kₛ` by the same subtraction of conditional variances. These quantities
are evaluated at the given setting with the same event as `Aₛ`. The derivatives below
act on the full comparison. No derivative of the indicator of a ball event is used.

**Proven** (`action_moments`, `response_summable`, `simultaneous_response`). In the
count of 6.2 use `q′ = q + 8 log 2` in place of `q`, with `ε, s, q > 0`. For `Nⱼ = 2^j · M`
and the corresponding `k` and `δⱼ`, put

    Hⱼ = (1 + 6(2M)⁴ d) · 2^(4j),        eⱼ = 18 Hⱼ² δⱼ.

Then `Σⱼ eⱼ < ∞`. From one rung on, simultaneously for every `β ≥ s j`,

    | A(β; Nⱼ)  − Aₛ(β; Nⱼ) | ≤ eⱼ,
    | A′(β; Nⱼ) − Pₛ(β; Nⱼ) | ≤ eⱼ,
    | A″(β; Nⱼ) − Kₛ(β; Nⱼ) | ≤ eⱼ.

The first two setting derivatives of a log partition function are the mean and variance of
`X`. There are six plaquettes per site and the absolute character is at most `d`, so
`|X| ≤ Hⱼ` on either box. The coefficients of the two boxes have absolute values `2` and
`1`. Thus the variance estimate costs at most `3 · 6 Hⱼ² δⱼ`, which also covers the mean
estimate and the logarithmic loss of 6.2. The factor `2^(8j)` in `Hⱼ²` cancels
`exp(−8 j log 2)` in `δⱼ`, leaving a constant times `exp(−q j)`.

**Proven** (`step_upper`, `sparse_contact`). Take `y ≥ s j` and `N = 2^j · M` with
`A(y; N) ≤ 1/80` and `A(T(y); 2N) > 1/80`. Set `h = T(y) − y`. For this doubling use the
preceding response bounds with base side `2M` and speed `s/2`, and denote their errors by
`eⱼ`. At every sufficiently large such rung, there is one `−2 < t < 1` for which
`x = y + h t > 0`, `A(x; 2N) < 1/80` and

    Aₛ(x; 2N) ≤ (t + 2)(t + 3)/960 + eⱼ,
    | h Pₛ(x; 2N) − (2t + 5)/960 | ≤ 2 c₁ eⱼ,
    1/480 ≤ h² Kₛ(x; 2N) + (2 c₁)² eⱼ.

For `y ≥ 4c₁` the two-loop formula gives `0 < h ≤ 2c₁` and `2h < y`. Hence for
`s j/2 ≥ 4c₁` every setting of the contact interval is at least `s j/2`. Apply the three
estimates at the point of `failure_contact` on the doubled box, multiplying the last two
errors by `h` and `h²` respectively.

**Proven** (`orbit_obstruction`). From each seed `x₀ > 0` take `y = Tʲ(x₀)` and
`s = c₁ log 2`. Fix any `M ≥ 1` and `ε, q > 0`. At every sufficiently late doubling that
passes from a cold box to a box above the bar, the same point satisfies

    A(x; 2N) < 1/80,       Aₛ(x; 2N) < 1/70,
    h Pₛ(x; 2N) > 1/1920,  h² Kₛ(x; 2N) > 1/960.

Indeed `(t + 2)(t + 3)/960 ≤ 1/80` and `(2t + 5)/960 > 1/960` throughout the open
interval. The three errors eventually fall below `1/560`, `1/1920` and `1/960` respectively.
Thus both positive responses required by a failed doubling persist together on the fields
that satisfy the count in every ball.

The comparison of one box is continuous in the setting, at a rate that its volume fixes. On the
sides that are small against the setting this gives the doubling at the next setting of the
orbit outright. Put `P(d, y) = 96 + 8 d² · log( ⌊2 d √y⌋ + 1 )` (`perSite`, `cells`).

**Proven** (`increment_abs`, `uniform_window`, `cold_step_on_window`). Let `F` be a faithful
carrier of dimension `d`. For every side `m ≥ 1` and all settings `0 < y ≤ z`,

    | A(z; m) − A(y; m) | ≤ ((z − y) / y) · (2m)⁴ · P(d, y).

For a setting `y ≥ 4 c₁` and a side `N ≥ 1` with `N⁴ ≤ y / (81920 · c₁ · P(d, y))` (`capacity`),

    | A(T(y); 2N) − A(y; 2N) | ≤ 1/160,

and if the box of side `N` is cold at `y`, the box of side `2N` is cold at `T(y)`. The steps:
at `y` the doubled box reads at most a half of the bar (`half_drop`); the first inequality, at
the side `2N` and the settings `y ≤ T(y)`, bounds the change of its reading by another half of
the bar.

**Proven** (`capacity_le`, `window_side_le`, `window_rungs_finite`). The sides of that statement
lie within the fourth root of the setting. For `y ≥ 0`,

    y / (81920 · c₁ · P(d, y)) ≤ y / (7864320 · c₁),

because `P(d, y) ≥ 96`; so a side `N` of the statement has `N⁴ ≤ y / (7864320 · c₁)`. And for
every seed `x > 0` and every base side `M ≥ 1`, the rungs `j` at which the side `2^j · M` of
the doubling ladder satisfies `(2^j · M)⁴ ≤ Tʲ(x) / (81920 · c₁ · P(d, Tʲ(x)))` are finitely
many.

The steps. The orbit rises at most linearly in the rung,
`Tʲ(x) ≤ x + j · ( c₁ · log 2 + (51/121) · c₁² · log 2 / x )` (`twoLoopOrbit_le_linear`),
because every step after the seed starts at or above `x`. The fourth power of the side
`2^j · M` is at least `16^j`. And `j / 16^j` tends to zero. The bound on `N⁴` grows beyond every
number as `y` grows (`capacity_unbounded`), and no faster than `y`: the statement of the window
is the continuity of the comparison in the setting, at sides that grow with the setting but
far more slowly than the sides of an orbit. On the sides of an orbit, a step is asked for the
power and the factor of 6.2.

*The step of the setting from the moments of the action.*

The change of the comparison over one step of the setting is enclosed, from both sides, by
sums of the first four moments of the action at the nodes of a division of the step. The
moments may be taken on the restricted fields of 6.2, at a cost that does not grow with the
number of nodes.

**Proven** (`eolj_split`, `replica_lower`, `replica_two`, `replica_four`, `gain_lower`,
`replica_sq_le_four`, `eolj2d_ceiling`, `gain_ceiling`, `gain_zero_of_variance`). Let `μ` be a
probability measure on a compact space with a countable base, `X` a continuous real function
and `h` a real number. Take two independent copies `x`, `x′`, write `mₙ` for the mean of
`(X(x) − X(x′))ⁿ` (`replicaMoment`), and put

    gain(h)  =  max( 0, (h²/8) · m₂ − (h⁴/192) · m₄ )        (`gain`).

Then

    h · ∫ X dμ + gain(h)  ≤  log ∫ exp(h X) dμ .

Here `m₂ = 2 Var(X)` and `m₄ = 2 μ₄ − 8 μ₃ μ₁ + 6 μ₂²` in the moments `μⱼ = ∫ Xʲ dμ`, so the
gain is a function of the first four moments of `X` (`momentGain`). If `|h X| ≤ 1` everywhere,
then `gain(h) ≥ (5/48) h² m₂ = (5/24) h² Var(X)`. Always `m₂² ≤ m₄` and `gain(h) ≤ 3/4`; and
`gain(h) = 0` as soon as `h² Var(X) ≥ 12`.

The steps. The exchange of the two copies keeps the product measure. It negates
`O = (h/2)(X(x) − X(x′))` and keeps `Q = (h/2)(X(x) + X(x′))`, and `O + Q = h X(x)`. For a
function `O + Q` split in this way by an involution that keeps the measure,
`∫ Q + ½ ∫ O² − (1/12) ∫ O⁴ ≤ log ∫ exp(O + Q)`, which is the display without the maximum; the
bound with gain zero is the convexity of the exponential. The value `3/4` is the largest value
of `m/2 − m²/12` over `m ≥ 0`.

**Proven** (`mesh_tel`, `mesh_encloses`, `mesh_width`, `mesh_abs`, `subdivisions_le`). Let `z`
be a real function of the setting. For every setting `t` let `m(t)` be a sequence of moments,
and write `g(m, u)` for the gain of the preceding block as a function of the moments. Suppose
that for all `t` and `u`

    u · m₁(t) + g(m(t), u)  ≤  z(t + u) − z(t)  ≤  u · m₁(t + u) − g(m(t + u), u) .

Divide the step from `y` to `y + h` into `n ≥ 1` equal parts, with the nodes `tᵢ = y + i h/n`.
Then

    Σ_{i<n} ( (h/n) m₁(tᵢ) + g(m(tᵢ), h/n) )  ≤  z(y + h) − z(y)  ≤  Σ_{i<n} ( (h/n) m₁(tᵢ₊₁) − g(m(tᵢ₊₁), h/n) )

(`lower`, `upper`). If `|m₁(t)| ≤ B` for every `t`, the two sums differ by at most
`2 |h/n| B`, and `|z(y + h) − z(y)| ≤ |h| B`. With `n = ⌈2 |h| B / η⌉ + 1` parts
(`subdivisions`) the two sums differ by at most `η`. The difference of the two sums without
their gains telescopes to `(h/n)(m₁(y + h) − m₁(y))`, and the gains only bring the two sums
closer. No bound on a derivative of `m₁` enters.

**Proven** (`path_forward`, `path_backward`, `path_mesh`, `path_variance_gain`,
`moments_are_integrals`, `frozen_partition`, `frozen_cost`, `frozen_box`). For a finite nonzero
measure `ν` on a compact space and a continuous `X`, the function `z(t) = log ∫ exp(t X) dν`
and the moments of `X` for the measure of density `exp(t X)` satisfy the two inequalities of
the preceding block; if `|X| ≤ B` and `|u| B ≤ 1`, the gain at `u` is at least
`(5/24) u² Var_t(X)`. Now fix a faithful carrier, a box, numbers `ε > 0`, `k`, and a radius `r`
that does not change with the setting. Let `ν` be the product Haar measure restricted to the
event `E(r, k)` of 6.2 and `X = S`, the sum of the characters of the squares. Its moments at
the setting `t` are the moments of `S` on the restricted fields,

    ∫_{E(r,k)} exp(t S) · Sʲ dU  /  ∫_{E(r,k)} exp(t S) dU ,

and `∫_{E(r,k)} exp(t S) dU = (1 − u(t)) · Z(t)`, `u(t)` the Wilson probability of the complement
at the setting `t`. Let `y > 0`, `n ≥ 1`, `u(y) ≤ δ`, `u(y + h) ≤ δ`, `δ ≤ 1/2`, and let `B` be at
least `6 d` times the number of sites of the box. With the two sums of the preceding block for
these moments,

    lower − 2δ  ≤  log Z(y + h) − log Z(y)  ≤  upper + 2δ ,        upper − lower  ≤  2 |h/n| B .

The fields outside the event are charged at the two ends of the step only: the cost `2δ` is
the same for every number of nodes.

**Proven** (`signed_muv7`, `eventual_direct`, `eventual_cold_step`, `eventual_last_cold`). Take
the two boxes of the comparison at the side `L`. Let `y > 0`, `y + h ≥ 0`, `n ≥ 1`; let the four
probabilities of the complement of `E(r, k)`, on the half and on the full box, at `y` and at
`y + h`, be at most `δ ≤ 1/2`; and let `B` be at least `6 d` times the number of sites of each
box. Put `directHigh = 2 · upper_half − lower_full` and `directLow = 2 · lower_half − upper_full`.
Then

    directLow − 6δ  ≤  A(y + h; L) − A(y; L)  ≤  directHigh + 6δ ,        directHigh − directLow  ≤  3 · ( 2 |h/n| B ) .

Now fix `M ≥ 1`, `ε, s, q > 0`, the number `k` and the bounds `δⱼ` of 6.2, and at the rung `j`
take the side `Nⱼ = 2^j · M`, the radius `r(y)` of the start of the step, and the number of
parts `n = ⌈2 |h| Hⱼ / δⱼ⌉ + 1`, `Hⱼ` as in the response bounds above. Write `Uⱼ(y, h)` for
`directHigh` with these choices (`directEstimate`). From one rung on, for every `y ≥ s j` and
every `h ≥ 0`,

    Uⱼ(y, h) − 9 δⱼ  ≤  A(y + h; Nⱼ) − A(y; Nⱼ)  ≤  Uⱼ(y, h) + 6 δⱼ ,

and if the box of side `Nⱼ` is cold at `y` and `Uⱼ(y, h) + 6 δⱼ ≤ 1/1200`, then the box of side
`2 Nⱼ` is cold at `y + h`. For a compact connected simple Lie group with a faithful carrier,
from one rung on: if the last cold setting `y` of the side `Nⱼ` is at least `s j` and
`Uⱼ(y, T(y) − y) + 6 δⱼ ≤ 1/1200`, then `T(y)` is at most the last cold setting of the side
`2 Nⱼ`: the step of two loops from the last cold setting of a side lands at or below the last
cold setting of the doubled side.
The quantity `Uⱼ` is a finite sum of moments of the action on the restricted fields at the
nodes of the step.

*The step of the tilt at tilt zero.*

**Proven** (`carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement`,
`tiltSlope_zero_twoLoopStep_eq_sameCoupling_add_defectSlope_add_condFluctDress`, `rem_as_log`,
`shift_eq_signed_response`, `fibre_lower`, `fibre_upper`, `sparse_fibre`, `signed_muv6f`). Write
`Δ₂(y) = T(y) − y = c₁ log 2 + (51/121) c₁² log 2 / y` for the increment of the step of two
loops. For a faithful carrier, every strength `a` of the staple, every setting `y` and every
side `L`, the signed mean of 6.2 at tilt zero satisfies

    S(0) from y to T(y)  =  S(0) from y to y  +  shift(a, y, L) ,
    shift(a, y, L)  =  Δ₂(y) · A′(y; L) + dress(a, y, L) ,

where `S(0)` from `b` to `β` is `tiltSlope` at the coarse setting `b`, the fine setting `β` and
the side `L`, and `dress` is twice the mean on the half box less the mean on the full box, at
the setting `y`, of the integral over `β′` from `y` to `T(y)` of the mean of the action of the
fine field in the fibre over the coarse field less the action of the coarse field. For a coarse
field `V` let `φ(t, V)` be the logarithm of the integral over the fine fields of the staple
kernel times `exp(t S)` (`fibreLog`), and `mⱼ(t, V)` the mean of `Sʲ` in the fibre at the
setting `t` (`moment`). Then

    shift(a, y, L)  =  2 ⟨ φ(T(y), ·) − φ(y, ·) ⟩_half − ⟨ φ(T(y), ·) − φ(y, ·) ⟩_full ,

the two means at the setting `y` on the half and the full box of side `L`, with the fibres in
the boxes of side `2L`; and in every fibre the exchange of two copies of the fine field gives
both inequalities of the block on a division of the step,

    u · m₁(t, V) + g(m(t, V), u)  ≤  φ(t + u, V) − φ(t, V)  ≤  u · m₁(t + u, V) − g(m(t + u, V), u) .

Let `y > 0`, `n ≥ 1`; let the probability of the complement of `E(r(y), k)` at the setting `y`
be at most `δ ≤ 1/2` on the half and on the full box of side `L`; and let `B` be at least `6 d`
times the number of sites of the half and of the full box of side `2L`. Let `signedLow` be twice
the mean on the restricted fields of the half box of the lower sum of the fibre, less the mean
on the restricted fields of the full box of the upper sum, and `signedHigh` the same with lower
and upper exchanged. Then, with `u = Δ₂(y)`,

    signedLow − 6 |u| B δ  ≤  shift(a, y, L)  ≤  signedHigh + 6 |u| B δ ,        signedHigh − signedLow  ≤  3 · ( 2 |u/n| B ) .

**Proven** (`eventually_fixed_escape`, `increment_range`, `shiftError_summable`,
`eventual_muv6f`, `orbit_muv6f`). For `y ≥ 4 c₁`, `0 < Δ₂(y) ≤ 2 c₁`. Fix `M ≥ 1` and
`ε, s, q > 0`. Let `k` be the count of 6.2 with `q + 8 log 2` in the place of `q`, put
`dⱼ = (2M)⁴ · 486^k · exp(−q j)`, and at the rung `j` take the number of parts
`n = ⌈2 |Δ₂(y)| · 16 Hⱼ / dⱼ⌉ + 1`. Write `estimateⱼ(a, y)` for `signedHigh` at the side `Nⱼ`
with these choices, and

    errⱼ  =  3 dⱼ + 192 c₁ · eⱼ ,

`eⱼ` the error of the response bounds above. Then `Σⱼ errⱼ < ∞`, and from one rung on, for every
strength `a` and every setting `y ≥ s j`,

    | shift(a, y, Nⱼ) − estimateⱼ(a, y) |  ≤  errⱼ .

On the orbit `yⱼ = Tʲ(x)` of every seed `x > 0`, with `s = c₁ log 2` and any strengths `aⱼ` of
the staple, one for each rung,

    Σⱼ | ( S(0) from yⱼ to T(yⱼ) − S(0) from yⱼ to yⱼ ) − estimateⱼ(aⱼ, yⱼ) |  <  ∞ ,

both signed means at the side `Nⱼ`. The change of the signed mean at tilt zero over the step of
two loops is, up to a sequence with finite sum, a sum of moments of the action in the fibres
over the restricted coarse fields.

**Proven** (`eventual_doubled`, `orbit_doubled`). Write `U′ⱼ(y, h)` for the estimate of the
direct step at the base side `2M`, that is at the side `2 Nⱼ`, and `δ′ⱼ` for the bound `δⱼ` of
6.2 at the base side `2M`. Put `Ũⱼ(y, h) = Aₛ(y; 2 Nⱼ) + U′ⱼ(y, h)`, the restricted comparison of
6.2 at the doubled side plus the estimate of the step at that side (`doubledEstimate`). From one
rung on, for every `y ≥ s j` and every `h ≥ 0`,

    Ũⱼ(y, h) − 13 δ′ⱼ  ≤  A(y + h; 2 Nⱼ)  ≤  Ũⱼ(y, h) + 10 δ′ⱼ ,

and on the orbit of every seed `x > 0`, with `s = c₁ log 2`,

    Σⱼ | A(yⱼ₊₁; Nⱼ₊₁) − Ũⱼ(yⱼ, Δ₂(yⱼ)) |  <  ∞ .

The reading of the doubled box at the next setting of the orbit is, up to a sequence with
finite sum, the restricted comparison at the present setting plus a sum of moments on the
restricted fields.

*The variance of the action of SU(2).*

**Proven** (`symmetric_turn`, `ratio_mean`, `ratio_sq_mean`, `test_product_far`, `total_second`,
`action_total_pair`, `variance_lower_of_mean`, `variance_lower`, `tangent_separation`,
`su2_tangent_separation`). Let the group be SU(2) with the character of its defining
representation, take a box with all four sides at least `2` and `V` sites, and let `S` be the
sum of the characters of its squares. If `β ≥ 1` and `⟨S⟩ ≥ 6V`, a mean of at least one for
each square, then

    Var(S)  ≥  V / (192 β²) .

There is a setting `b ≥ 1`, the same for every such box, with `Var(S) ≥ V / (192 β²)` at every
`β ≥ b`; and for every `y ≥ b` and every `h > 0`,

    h ⟨S⟩_y + V h² / (384 (y + h)²)  ≤  log Z(y + h) − log Z(y)  ≤  h ⟨S⟩_{y+h} − V h² / (384 (y + h)²) .

Both tangents at the ends of a step of the setting miss the change of `log Z` by a term
proportional to the number of sites. Combined with `gain_zero_of_variance` above, this extensive
floor `Var(S) ≥ V / (192 β²)` shows why a single-step exchange bound loses its quadratic gain
(`gain(h) = 0`) once `h² V / (192 β²) ≥ 12`, forcing the mesh count
`n = ⌈2 |h| Hⱼ / δⱼ⌉ + 1` in `eventual_direct` (and `n = ⌈2 |Δ₂(y)| · 16 Hⱼ / dⱼ⌉ + 1` in
`eventual_muv6f`) to grow with `Hⱼ / δⱼ` so each sub-increment `h / n` stays small enough to
control both the mesh width `2 |h/n| B` and the fourth-moment term.

The steps. Turn one coupler `e` by the diagonal rotation of angle `θ`, and by the angle `−θ`.
Each turn multiplies the Wilson weight by a ratio of mean `1`, and

    2 S(U) − S(U turned by −θ) − S(U turned by θ)  =  2 (1 − cos θ) · Σ of the characters of the six squares on e .

Let `τ_e` be `2` less the sum of the two ratios, a function of mean zero, and `τ = Σ_e τ_e`.
Then `⟨(S − m) · τ⟩ = 8 (1 − cos θ) ⟨S⟩` for every number `m`, since every square lies on four
couplers. For `24 β (1 − cos θ) ≤ 1` the mean of the square of a ratio is at most `3`, by
comparing two turns by `θ` with one turn by `2θ`; the product `τ_e τ_f` has mean zero unless `f`
is one of at most `24` couplers near `e`; so `⟨τ²⟩ ≤ 192` times the number of couplers, which is
`4V`. Take `θ` with `24 β (1 − cos θ) = 1`. The inequality of Cauchy and Schwarz gives
`(⟨S⟩ / (3β))² ≤ 768 V · Var(S)`, and `⟨S⟩ ≥ 6V` gives the bound. The mean of at least one for
each square holds from a setting on, the same for every box, by the lower bound of the Wilson
weight of a small ball (`WeakCouplingFloor4D`). The two tangent bounds are Taylor's formula for
`log Z`, whose second derivative is `Var(S)`, with the lower bound of the variance on the whole
step.

*The cold orbit from one cold box and the tests.*

**Proven** (`coldRoute_of_cold_rung_and_moment_tests`, `moment_test_of_rise`,
`rise_le_of_slope_le`, `moment_test_of_slope_le`, `coldRoute_of_cold_rung_and_slope_bounds`).
Fix a faithful carrier, `M ≥ 1` and `x, ε, q > 0`. Let `yⱼ` be the orbit of the step of two
loops from `x`, `hⱼ = Δ₂(yⱼ) = yⱼ₊₁ − yⱼ`, `s = c₁ log 2`, and `k`, `δⱼ`, `Nⱼ = 2^j · M`, `Uⱼ`
as in the block on the direct step. There is a rung `J` such that for every `j₀ ≥ J`:
(i) If the box of the side `N_{j₀}` is cold at `y_{j₀}`, and `Uⱼ(yⱼ, hⱼ) + 6 δⱼ ≤ 1/1200` at
every rung `j ≥ j₀`, then the cold route `Wall1GroundedColdRoute4D` of 8.5 holds for the
carrier. The proof applies the direct step at each rung `j ≥ j₀`, with `yⱼ ≥ s j` and
`hⱼ ≥ 0`, so that the box of the side `Nⱼ` is cold at `yⱼ` for every `j ≥ j₀`, and takes the
orbit from the start `y_{j₀}` with the base side `N_{j₀}` as the cold orbit of the route.
(ii) At every rung `j ≥ J`, for `y ≥ s j` and `h ≥ 0`, the test `Uⱼ(y, h) + 6 δⱼ ≤ 1/1200`
follows from

    A(y + h; Nⱼ) − A(y; Nⱼ) + 15 δⱼ  ≤  1/1200 ,

the rise over the step of the comparison at the fixed side `Nⱼ`, by the lower bound
`Uⱼ − 9 δⱼ ≤ A(y + h; Nⱼ) − A(y; Nⱼ)` of the direct step.
(iii) For a side `N ≥ 1`, a setting `y > 0` and `h ≥ 0`: if the slope `A′(t; N)` of the
comparison in the setting is at most `S` for `y ≤ t ≤ y + h`, then
`A(y + h; N) − A(y; N) ≤ S h`. So the test at the rung `j` follows from a number `Sⱼ` with

    A′(t; Nⱼ)  ≤  Sⱼ   for   yⱼ ≤ t ≤ yⱼ₊₁ ,        Sⱼ hⱼ + 15 δⱼ  ≤  1/1200 .

(iv) If the box of the side `N_{j₀}` is cold at `y_{j₀}` and such a number `Sⱼ` exists at every
rung `j ≥ j₀`, the cold route `Wall1GroundedColdRoute4D` holds for the carrier.
The slope `A′(t; N)` is the paramagnetic term plus the quartic term of 5.14
(`defectSlope_eq_paraSlope_add_quartSlope`). By 8.5 (ii), for a simply connected group the cold
route and the two statements on the layers give the conclusions listed there.

### 6.5 Neighbouring orbits keep half of their distance

**Proven** (`uniform_separation`). Let `a > 0`, `0 < b ≤ a²`, and let `q` satisfy `2 q² ≤ b`
and `a · q ≤ b`. For the map `T(t) = t + a + b/t`, any two numbers `x`, `y` of `(0, q]` and
every `n`,

    | x − y | ≤ 2 · | Tⁿ(x) − Tⁿ(y) |.

The steps. For positive `x`, `y`, `T(x) − T(y) = (x − y) · (1 − b/(xy))`. On `(0, q]`,
`b/(xy) ≥ 2`: the first step reverses the order of the two numbers and does not shorten their
distance. After `m ≥ 1` steps both numbers are at or above `(m + 1) · a`, so there
`b/(uv) ≤ 1/(m + 1)²`, and the next step keeps at least the part `1 − 1/(m + 1)²` of the
distance. After `n ≥ 1` steps in all, at least the part `(n + 1)/(2n)` of the first distance
is left, and that is more than a half.

**Proven** (`seed_interval`). For a compact connected simple Lie group whose carrier is
injective, of dimension `d`, there is `q > 0` with `q ≤ 1/(24d)` such that for all seeds `x`,
`y` of `[q/2, q]` and every rung `n`,

    | x − y | ≤ 2 · | orbit(x, n) − orbit(y, n) |.

Here `a = c₁ · log 2` and `b = (51/121) · c₁² · log 2`; `b ≤ a²` because `log 2 ≥ 51/121`; and
`q` is the least of `1/(24d)`, `√(b/2)` and `b/a`. The seeds of `[q/2, q]` lie in the entrance
of 2.9.

### 6.6 A test by lengths

Fix a base side `M` and `q > 0`. The **width test** on the seeds `[q/2, q]` (`widthTest M q`)
asks, for every `n`: finitely many intervals `[u_i, v_i]` of settings, each with a rung `j_i`,
of total length

    Σ_i ( v_i − u_i ) < q/4,

such that every seed `x ∈ [q/2, q]` with a reading above `1/80 + 1/(n + 1)` at some rung
`m ≤ n` has `T^{j_i}(x) ∈ [u_i, v_i]` for some `i`. The intervals, their number and their rungs
may change with `n`.

**Proven** (`cold_sequence_of_width`, `exists_seed_interval_cold_sequence_of_width`). Let
`M ≥ 1`. On an interval of seeds `[q/2, q]` on which the orbits keep half of every distance, the
width test gives a cold sequence with summable steps on `M`. For a compact connected simple Lie
group whose carrier is injective, of dimension `d`, there is such a `q` with `q ≤ 1/(24d)`.

The steps. By 6.5 the seeds of `[q/2, q]` whose orbit lies in `[u_i, v_i]` at the rung `j_i`
form a set of diameter at most `2 · (v_i − u_i)`. The seeds that fail on the stretch up to `n`
lie in finitely many such sets, of total length below `q/2`, which is the length of the
interval of seeds. So a seed is left that is cold to within `1/(n + 1)` up to the rung `n`, for
every `n`, and 6.3 applies.

**Proven** (`exists_seed_interval_groundedGap_of_width`). In 6.2 the width test stands in the
place of the cold sequence: for a compact connected simple Lie group whose carrier is injective,
`ℓ > 0` and `M ≥ 1`, with the four statements on the fields, there is `q > 0` with
`q ≤ 1/(24d)` such that the width test on `[q/2, q]` gives a grounded theory whose gap is
`log(20/17)/ℓ`.

### 6.7 The weight between two opposite slices

Take a doubled side `2N`. By 2.5 and 2.6 its comparison is read on one slice. With knob 0 as
time and the slice `M = (4N, 4N, 4N)` (`slice4`), for `β ≥ 0`,

    A(β; 2N) = 2 · log Z(β; 2N, M) − log Z(β; 4N, M)        (`kernel_box_facts`),

the totals of the boxes with `2N` and with `4N` stops on the time knob.

Truncate the wave at the degree `K`, as in 2.3. The modes of the slice carry continuous
functions of the configuration of a slice, averaged over its re-basings (`avgSliceFeat`). From
them is built, for every `n ≥ 0`, the **transfer weight** of `n + 1` layers,

    w_{n+1}(x, z)        (`transfer`),

a continuous function of the configurations `x`, `z` of two slices: the truncated weight of
everything between a slice in the configuration `x` and the slice `n + 1` stops later in the
configuration `z`. For `β ≥ 0` it is not negative (`transfer_nonneg`). All integrals below are
over the configurations of a slice in their invariant volume (`sliceHaar3D`).

**Proven** (`gluing`, `poly_gluing`). Two weights glue across a middle slice:

    ∫ w_{n+1}(x, z) · w_{n+1}(y, z) dz = w_{2n+2}(x, y).

And for `β ≥ 0`,

    ∫ w_{n+1}(x, x) dx = Z_K(β; n + 1, M),        ∫∫ w_{n+1}(x, z)² dx dz = Z_K(β; 2(n + 1), M).

Write `w` for the weight of `N` layers and `k` for the weight of `2N` layers, so that `k` is `w`
glued to itself. Then

    H = ∫∫ w² = Z_K(β; 2N, M),        F = ∫∫ k² = Z_K(β; 4N, M),

and `2 · log H − log F` is the truncated comparison of the side `2N` (`polyAxis0Defect`), which
tends to `A(β; 2N)` as `K` grows (`tendsto_polyAxis0Defect`). One torus is enough: `w²/H` is a
density on the pairs of configurations of two opposite slices of the torus with `2N` stops on
the time knob, and the comparison of the side `2N` measures how far `w` is from a product of a
function of `x` and a function of `z`. For a product `w = C · f ⊗ g` with `∫ f² = ∫ g² = 1`,
`H = C²`, `F = C⁴`, and the comparison is zero.

**Proven** (`wilson_slice_mean_le_exp_mul`, `wilson_slice_shift_abs_le`,
`wilson_slice_family_shift_abs_le`, `swapDefect_slice_mean_le_exp_mul`,
`swapDefect_slice_shift_abs_le`, `swapDefect_slice_family_shift_abs_le`). *The mean of a
function of one slice moves between the two boxes by at most its supremum times `e^A − 1`.*
Let `o` be a continuous function of the configuration of one slice, unchanged by the re-basings
of the slice, and read it at any slice of a torus. Write `⟨o⟩_n` for its mean under the wave on
the torus with `n` stops on the time knob and the slice `M`, and
`A = 2 · log Z(β; L, M) − log Z(β; 2L, M)` for the comparison of the tori with `L` and `2L`
stops. For every `β ≥ 0`, every slice `M` and every even `L`: if `o ≥ 0`, then

    ⟨o⟩_{2L} ≤ e^{A} · ⟨o⟩_L,

and if `0 ≤ o ≤ c`, then

    | ⟨o⟩_{2L} − ⟨o⟩_L | ≤ c · (e^{A} − 1).

For finitely many such functions `o_i` with `0 ≤ o_i ≤ c_i`, each read at two slices of the
torus with `2L` stops and at one slice of the torus with `L` stops,

    | Σ_i ( ⟨o_i⟩_{2L} + ⟨o_i⟩′_{2L} − 2 · ⟨o_i⟩_L ) | ≤ 2 · (Σ_i c_i) · (e^{A} − 1) :

(number of terms) times (supremum) times the comparison. With `L = 2N` and
`M = (4N, 4N, 4N)` the two tori are the half box and the full box of the side `2N` and
`A = A(β; 2N)`. The bound is linear in `e^A − 1` and holds no covariance. At a cold box,
`A ≤ 1/80`, the factor `e^A − 1` is below `0.0126`; where the box reads at most `1/700` it is
below `0.00143`.

The steps. In the truncated model the mean of `o` on the torus with `n` stops is a ratio of
traces, `tr(Y · G^{n−1}) / tr(G^n)` (`polyExpect_slice_eq_trace`), with `G` the matrix of one
layer in the modes of the slice and `Y` the matrix of `o` in the same modes. Both are positive
semidefinite, and so is `c · G − Y`, the matrix of `c − o` (`insGram_const_sub`). A positive
semidefinite matrix is `Rᵀ R` (`exists_transpose_mul_self_of_posSemidef`), and for
`G = Rᵀ R`, `Y = Bᵀ B`,

    tr(Y · G^{4j+3}) ≤ tr(G^{2j+2}) · tr(Y · G^{2j+1})        (`trace_gram_mul_pow_le`),

one use of the inequality between the sum of the squares of the entries of a product of two
matrices and the product of the two sums, at `(R Rᵀ)^{j+1}` and `(R Rᵀ)^j R Bᵀ`, after the
powers of `Rᵀ R` are read on `R Rᵀ` (`transpose_mul_self_pow_succ`,
`trace_transpose_mul_self_pow`, `trace_gram_mul_pow_succ`, `transpose_pow_mul_mul_pow_mul`,
`trace_transpose_mul_self_nonneg`, `trace_gram_mul_pow_nonneg`). The same holds for positive
semidefinite `G`, `Y` (`trace_mul_pow_le_of_posSemidef`,
`trace_mul_pow_nonneg_of_posSemidef`, `trace_pow_double_le_sq`), and with it for `c · G − Y`,

    | tr(Y G^{4j+3}) / tr(G^{4j+4}) − tr(Y G^{2j+1}) / tr(G^{2j+2}) | ≤ c · ( tr(G^{2j+2})² / tr(G^{4j+4}) − 1 )

(`abs_trace_shift_le`, with `mean_le_real` and `shift_real`; `poly_slice_mean_le` and
`poly_slice_shift_abs_le` in the truncated model). The ratio `tr(G^L)² / tr(G^{2L})` tends to
`e^A` as the degree grows (`tendsto_trace_sq_div_trace_double`). Against whole layers the
upward bound holds for a symmetric `G` and every positive semidefinite insertion,
`tr(Y G^{4h}) ≤ tr(G^{2h}) · tr(Y G^{2h})` (`trace_mul_pow_even_le_of_posSemidef`). In the
first-order part of the one-sided form of 6.2, a term that is a function of one slice is
bounded by this statement.

**Proven** (`wilson_layerMean_shift_le`, `wilson_layerMean_le_exp_mul`,
`wilson_layerTerm_shift_le`, `wilson_layerTerm_le_exp_mul`, `mul_meanAction_shift_eq`,
`mul_slope_le_of_quarter`, `neg_le_mul_slope_of_half`, `defectSlope_le_of_quarter_box`,
`neg_le_defectSlope_of_half_box`, `tiltSlope_zero_shift_le_of_quarter_box`). *The mean of one
layer of squares moves between the boxes, in both directions, by the comparisons; and so the
slope of the comparison in the setting is bounded from both sides.* A layer of a torus is the
squares of one slice together with the squares that stand on the links of that slice and
reach the next slice. Write `m(n)` for the mean, under the wave on the torus with `n` stops on
the time knob and the slice `M`, of the sum over one layer of the variables `β · (d + 1 + s)`
of its squares (`layerTerm`, `layerMean`; it is the layer mean of the squared form,
`layerMean_eq_meanE`). With `c` the number of squares of a layer, `0 ≤ m(n) ≤ c · β · (2d + 1)`
(`layerTerm_nonneg_and_le`, `layerMean_nonneg`, `layerMean_le`). Write
`A(n) = 2 · log Z(β; n, M) − log Z(β; 2n, M)` for the comparison of the tori with `n` and `2n`
stops. For every `β ≥ 0`, every slice `M` and every `h ≥ 1`:

    m(4h) ≤ e^{A(2h)} · m(2h),        m(2h) − m(4h) ≤ ( e^{A(h)} − 1 ) · m(h).

The first is the upward bound of the statement before, for both kinds of squares. The second
is the other direction: the mean on the torus with `2h` stops exceeds the mean on the torus
with `4h` stops by at most `e^{A(h)} − 1` times the mean on the torus with `h` stops, `A(h)`
the comparison of the tori with `h` and `2h` stops. With `S` the sum of `s` over all squares,

    β · ( 2 ⟨S⟩_{2h} − ⟨S⟩_{4h} )  =  4h · ( m(2h) − m(4h) ),

and the left side is `β` times the derivative of `A(2h)` in the setting, so

    − 4h · ( e^{A(2h)} − 1 ) · m(2h)  ≤  β · ( 2 ⟨S⟩_{2h} − ⟨S⟩_{4h} )  ≤  4h · ( e^{A(h)} − 1 ) · m(h).

At the side `2N`, with `M = (4N, 4N, 4N)` and `β > 0`, the slope of 4.1 is that derivative;
with `c` the number of squares of one layer and `A₀(β; N)` the comparison of the quarter box,
`N` stops, with the half box, `2N` stops,

    − 4N (2d+1) c · ( e^{A(β; 2N)} − 1 )  ≤  A′(β; 2N)  ≤  4N (2d+1) c · ( e^{A₀(β; N)} − 1 ).

Both bounds are linear in `e^A − 1` of a comparison and hold no covariance. Their factor
`4N (2d+1) c` is `2d + 1` times the number of squares of the full box, of the order of `N⁴`:
the bounds are small where the comparison is small against `N⁻⁴`. In the slope at tilt zero of
the stapled step from the side `4N` at `b + δ` to the side `2N` at `b` (6.11), for `b > 0` and
`δ ≥ 0`, the term `δ · A′(b; 2N)` is at most `δ · 4N (2d+1) c · (e^{A₀(b; N)} − 1)`.

The steps. A square of the slice enters the trace as an insertion `Y` in the place of one
layer, `tr(Y G^{n−1})`, and a square that stands on a link as a diagonal weight `D ≥ 0`
against whole layers, `tr(D G^n)` (`stepMat_oneStep_inr`, `stepMat_oneStep_inl`,
`layerDiag_posSemidef`, `stepSlice_nonneg`, `trace_mul_mul_pow_pred`,
`trace_gramSlice_pow_pos`). For positive semidefinite `T`, `Y` and `k ≤ h`,

    tr(Y T^{2h−k}) / tr(T^{2h}) − tr(Y T^{4h−k}) / tr(T^{4h}) ≤ ( tr(T^h)² / tr(T^{2h}) − 1 ) · tr(Y T^{h−k}) / tr(T^h)

(`trace_shift_reverse_le`; `poly_step_shift_reverse_le` and `poly_step_mean_le` in the
truncated model). On the eigenvectors of `T` the traces are sums `Σ y_i λ_i^n` with weights
`y_i ≥ 0` (`exists_spectral_weights`, `pow_of_spectral`), and with `a_i = λ_i^h`,
`Z₁ = Σ a_i`, `Z₂ = Σ a_i²`, `Z₄ = Σ a_i⁴` the bound is, index by index,

    ( a_i Z₄ − a_i³ Z₂ ) · Z₁ ≤ ( Z₁² − Z₂ ) · Z₄        (`excited_weight_scalar`):

an index with `2 a_i ≤ Z₁` has `a_i Z₁ ≤ Z₁² − Z₂`, and an index with `2 a_i > Z₁` is the
largest, with `Z₄ ≤ a_i² Z₂` (`sum_sq_le_sq_sum`, `shift_reverse_real`). No box is asked to be
cold. At the boxes the slope is read from the means of `S` by
`defectSlope_eq_meanAction_shift`.

**Proven** (`wilson_twoSliceFn_mean_shift`, `wilson_sliceFn_mean_shift`,
`wilson_twoSliceFn_family_mean_shift`, `quarterBox_twoSliceFn_mean_shift`,
`box_twoSliceFn_mean_shift`, `box_twoSliceFn_mean_shift_of_le`,
`wilson_slab_term_mean_shift`). *The mean of a function of two slices, and of every function of
a slab of layers, is the same on all long tori up to three times its supremum times `e^A − 1`
of a shorter comparison.* Let `Φ` be a continuous function of the configurations of two
slices, unchanged by the re-basings of each, with `|Φ| ≤ C`, and read it at a slice of a torus
and at the slice `n + 1` stops later (`pairAt`). Write `⟨Φ⟩_L` for its mean under the wave on
the torus with `L` stops on the time knob and the slice `M`, and
`A(N) = 2 · log Z(β; N, M) − log Z(β; 2N, M)` for the comparison of the tori with `N` and `2N`
stops. For every `β ≥ 0`, every slice `M`, every `N ≥ 1` and any two tori with
`L₁ ≥ N + n + 1` and `L₂ ≥ N + n + 1` stops, at any places of the two tori,

    | ⟨Φ⟩_{L₂} − ⟨Φ⟩_{L₁} | ≤ 3 · C · ( e^{A(N)} − 1 ).

No sign of `Φ` is asked and no parity of the numbers of stops, and the constant is the
supremum of `Φ` itself. For a function `o` of one slice with `|o| ≤ C`, of either sign, the
same holds on any two tori with at least `N + 1` stops (`wilson_sliceFn_mean_shift`); the
statement for one slice above asks `0 ≤ o` and the tori with `L` and `2L` stops, `L` even, and
has the comparison of that pair. For finitely many such functions `Φ_i` with suprema `C_i`,
each read at two places of the torus with `L₂` stops and at one place of the torus with `L₁`
stops,

    | Σ_i ( ⟨Φ_i⟩_{L₂} + ⟨Φ_i⟩′_{L₂} − 2 · ⟨Φ_i⟩_{L₁} ) | ≤ 6 · (Σ_i C_i) · ( e^{A(N)} − 1 )

(`wilson_twoSliceFn_family_mean_shift`).

A function of a slab. Let `F` be a continuous function of the links of the layers between a
slice and the slice `n + 1` stops later, the links of the two slices included. Against
everything outside those layers it is a function of the two boundary slices, its mean over the
inner links at given boundary slices (`slabTwoSliceFn`), and its mean on the torus is the mean
of that function read at the two slices (`ymExpect4D_slab_eq_pairAt`). Take two such functions
on two tori with `L₁`, `L₂ ≥ N + n + 1` stops, the first unchanged by the re-basings and bounded
by `C`, and ask that they have one function of the boundary slices. Then their means differ by
at most `3 · C · (e^{A(N)} − 1)` (`wilson_slab_term_mean_shift`).

At the boxes. With `M = (4N, 4N, 4N)`, `L₁ = 2N` and `L₂ = 4N` the two tori are the half box
and the full box of the side `2N`. For `n + 1 ≤ N` the bound holds with `A₀(β; N)`, the
comparison of the quarter box, `N` stops, with the half box (`quarterBox_twoSliceFn_mean_shift`).
That comparison is at most the box function `q0_4d` of the reading `A(β; N)` of the side `N`,
where `q1_3d` of that reading is at most `log 2` (`box_twoSliceFn_mean_shift`), and for
`0 ≤ A ≤ 1/40` the two box functions are linear, `q1_3d A ≤ 11 · A` and `q0_4d A ≤ 43 · A`
(`q0_4d_le_mul`). So where the box of the side `N` reads at most `a ≤ 1/40`,

    | ⟨Φ⟩_full − ⟨Φ⟩_half | ≤ 3 · C · ( e^{43 a} − 1 )        (`box_twoSliceFn_mean_shift_of_le`).

Where that box reads at most `1/700` the factor `e^{43 a} − 1` is below `0.0634`, and where it
reads at most `68/490000` it is below `0.006`.

The steps. In the truncated model the mean of a sum of products `Σ_i f_i(x) · g_i(y)` of
functions of one slice, at a place of the torus with `L` stops, is a ratio of traces,
`tr(B · G^s) / tr(G^L)` with `n + 2 + s = L`, `G` the matrix of one layer in the modes of the
slice and `B = Σ_i Y_i G^n Y′_i` the block of the sum, `Y_i`, `Y′_i` the matrices of `f_i`, `g_i`
(`polyExpect_pairAt`, `integral_poly_pairAt`, `pairAt_tensorSum`, `slabFn_meanList_at`). The
block is bounded against `G` with the supremum `C` of the sum, not the sum of the suprema of
its terms: `(uᵀ B v)² ≤ (C · l^{n+1})² · (uᵀ G u) · (vᵀ G v)` at every bound `l` of the top
level of `G` (`twoSlice_GBound`). On the eigenvectors of `G`, with the levels `λ_i`, the top
level `λ₀`, the ratios `x_i = λ_i / λ₀` and `H` the block in that frame divided by `λ₀`, the
diagonal has `|H_ii| ≤ C · λ₀^{n+1} · x_i`, and

    tr(B G^s) / tr(G^{n+2+s}) = λ₀^{−(n+1)} · ( Σ_i H_ii x_i^s ) / ( Σ_i x_i^{n+2+s} ).

Off the top level the numerator is at most `C · λ₀^{n+1}` times the sum of `x_i^{s+1}`, and the
denominator is one plus the sum of `x_i^{n+2+s}`. Both sums are at most the sum `r(N)` of
`x_i^N` over the excited levels once `s + 1 ≥ N`, and `r(N) ≤ η` where
`tr(G^N)² ≤ (1 + η) · tr(G^{2N})`, since `r(2N) ≤ r(N)` (`mean_shift_of_frame`,
`mean_shift_block`; in the weights alone `abs_frame_mean_sub_le`, with `sum_diag_eq` and
`abs_excited_le`). Two quotients `(q + E)/(1 + ρ)` with `|q| ≤ c`, `|E| ≤ c · η` and
`0 ≤ ρ ≤ η` differ by at most `3 · c · η` (`abs_div_sub_div_le`); the constant `3` is reached to
the first order in `η`. The statement at every truncation is `poly_twoSlice_mean_shift`, and
`η` tends to `e^{A(N)} − 1` as the degree grows (`wilson_twoSlice_mean_shift`). A continuous
function of two slices that is unchanged by the re-basings of each is a uniform limit of such
sums (`exists_tensorSum_near`), which gives the statement for `Φ` (`continuous_pairAt`,
`abs_pairAt_le`, `abs_pairAt_sub_le`). The comparison on the right is of fewer stops than the
tori because the `n` middle layers of the block may pass through the top level: its diagonal is
of the order `λ₀^{n+1} · λ_i`, and the weight of the excited levels that enters is the one at
`L − n − 1` stops. In the first-order part of the one-sided form of 6.2 and in the slope at
tilt zero of 6.11, a term that is a function of a slab of layers is bounded by this statement.

**Proven** (`slabTwoSliceFn_pullConfig`, `wilson_slabTerm_mean_shift`,
`box_slabTerm_mean_shift_of_le`, `box_slabTerm_family_mean_shift_of_le`, `carried_local`,
`carried_gauge`). *The function of the two boundary slices of a slab of layers does not depend
on the torus around the slab, so the statement above holds for every function of a slab with
no premise on the two functions.* Take the layers between the slice at the stop `a` and the
slice at the stop `a + w` of a torus with `L` stops on the time knob, `w + 1 ≤ L`, the links of
the two slices included, and a stop `a′` of a torus with `L′` stops over the same slice,
`w + 1 ≤ L′`. The stops `a + k`, `k < L`, are carried to the stops `a′ + k` (`timeMap`,
`timeMap_add_natCast`, `timeMap_self`, `inSeg_timeMap`, `inSeg_succ_timeMap`), and with them
the sites, the links and the squares (`siteMap`, `linkMap`, `plaqMap`, `siteMap_cons`,
`plaqMap_inl`, `plaqMap_inr`). A configuration of the second torus is read on the first along
the carried links (`pullConfig`, `pullConfig_apply`, `continuous_pullConfig`), and a function
`F` of the links of the slab is carried to the second torus as `F ∘ pull`. The carried function
reads only the links of the slab at `a′`, and it is unchanged by the re-basings of the second
torus if `F` is unchanged by those of the first (`carried_local`, `carried_gauge`, with
`pullConfig_gaugeTransform4D` and `siteMap_shift_of_slabClosed`). For every continuous reading
of a square and every setting, at all boundary slices `V_a`, `V_b`,

    Φ_{F ∘ pull}(V_a, V_b)  =  Φ_F(V_a, V_b)        (`slabTwoSliceFn_pullConfig`),

`Φ_F` the function of the two boundary slices of `F`: its mean over the inner links at given
boundary slices, with the weight of the squares that read an inner link.

Both sides are ratios of integrals over the inner links. The inner links of the two slabs
correspond one to one (`interiorEquiv`, from `slabInterior_linkMap`, `slabClosed_linkMap`,
`slabClosed_of_slabInterior`, `inSeg_time_of_slabClosed`, `slabInterior_linkMap_iff` and the
way back `timeMap_timeMap`, `siteMap_siteMap`, `linkMap_linkMap`), and the product of the Haar
measures of the inner links is carried with them. The squares that read an inner link are the
squares with a time side at a stop `a + k`, `k < w`, and the squares of the slices strictly
between the two boundary slices (`plaqReads_cases`); they correspond one to one
(`plaqReads_plaqMap`, `plaqMap_plaqMap`). The reading of a carried square in a configuration of
the second torus is the reading of the square in the configuration read on the first torus,
since the map of sites commutes with every shift such a square reads (`holonomy_plaqMap`,
`holonomy_plaqMap_inl`, `holonomy_plaqMap_inr`, `siteMap_shift_succ`, `siteMap_shift_zero`).
With given inner links and the boundary slices `V_a`, `V_b`, the configuration of the second
torus read on the first is, on the slab, the configuration of the first torus with the same
slices and inner links (`pullConfig_patchLinks_twoSliceConfig`), so `F` reads the same on both.

The means. For `β ≥ 0`, tori with `L₁ ≥ N + n + 1` and `L₂ ≥ N + n + 1` stops, and a continuous
function `F` of the links of a slab of `n + 1` layers of the first torus, unchanged by the
re-basings, with `|F| ≤ C`, at any places of the two slabs,

    | ⟨F ∘ pull⟩_{L₂} − ⟨F⟩_{L₁} | ≤ 3 · C · ( e^{A(N)} − 1 )        (`wilson_slabTerm_mean_shift`):

the statement above (`wilson_slab_term_mean_shift`) with its premise supplied. At the boxes of
the side `2N`, for `n + 1 ≤ N`, where the box of the side `N` reads at most `r ≤ 1/40`, the
mean of `F` on the half box and the mean of its copy on the full box differ by at most
`3 · C · (e^{43 r} − 1)` (`box_slabTerm_mean_shift_of_le`), and for finitely many such functions
`F_i` with suprema `C_i`, each carried to two slabs of the full box,

    | Σ_i ( ⟨F_i ∘ pull⟩_full + ⟨F_i ∘ pull′⟩_full − 2 · ⟨F_i⟩_half ) | ≤ 6 · (Σ_i C_i) · ( e^{43 r} − 1 )

(`box_slabTerm_family_mean_shift_of_le`). A square with a time side, a loop, and every function
of the links between `n + 2` consecutive slices that is unchanged by the re-basings is such a
term; a function of two slices is the case that reads no inner link. For the energies
`E_half = Σ_i F_i` on the half box and `E_full = Σ_i (F_i ∘ pull + F_i ∘ pull′)` on the full
box the left side is `|2 ⟨E_half⟩ − ⟨E_full⟩|`, the first-order part of the step of 4.6.

### 6.8 Three tests of the weight, each giving a cold box

Each test is asked at truncation degrees beyond every bound: at infinitely many `K`, which may
differ from one doubling to the next. Below, `f` and `g` are continuous functions of the
configuration of a slice with `∫ f² = ∫ g² = 1`, and `β ≥ 0`.

*(a) The factor test* (`factorTest`). There are `f`, `g` whose overlap with the weight,

    C = ∫∫ w(x, z) · f(x) · g(z) dx dz        (`overlap`),

has `C² ≥ (161/162) · H`. The integral of `(w − C · f ⊗ g)²` is `H − C²` (`projection_error`),
so the test says that the squared error of the projection of `w` on one product is at most
`H/162`.

**Proven** (`wilson_factor`). The factor test gives

    A(β; 2N) ≤ 323/25921 < 1/80.

The steps (`overlap_fourth`, `poly_factor`). The Cauchy–Schwarz inequality in `z` puts `C²`
under the integral of the square of `b(z) = ∫ w(x, z) · f(x) dx`. Gluing writes that integral
as the pairing of `k` with `f ⊗ f`. The Cauchy–Schwarz inequality again gives `C⁴ ≤ F`. So
`F ≥ (161/162)² · H²`, and `2 · log H − log F ≤ H²/F − 1 ≤ (162/161)² − 1 = 323/25921`.

*(b) The entropy test* (`productTest`). There are positive `f`, `g` such that the relative
entropy of the density `w²/H` against the product density `f² ⊗ g²` (`entropy`), in natural
logarithms, is at most `b`.

**Proven** (`wilson_product`, `hot_obstruction`). The entropy test with the bound `b` gives
`A(β; 2N) ≤ 2b`; with `b = 1/160` the box of side `2N` is cold. Where the box of side `2N` is
not cold, the entropy test with `b = 1/160` fails at every large truncation degree, whatever
`f` and `g`.

The step (`defect_le_entropy`, `tangent`): `2 · log H − log F` is at most twice that relative
entropy, by the fourth power of (a) and the inequality `log u ≤ u − 1`.

*(c) The test of the exceptional pairs* (`badShare`). By gluing, `k(x, y)² ≤ k(x, x) · k(y, y)`
for every pair of configurations of one slice, and `k(x, x) ≥ 0` (`even_CS`). Call the pair
exceptional when `k(x, y)² < (161/162) · k(x, x) · k(y, y)`. The test asks that the exceptional
pairs carry at most `1/161` of the weight `k(x, x) · k(y, y)`, whose integral over all pairs is
`H²`.

**Proven** (`cold_of_badShare`). The test of the exceptional pairs gives `A(β; 2N) ≤ 1/80`.

The step (`pair_bound`, `poly_bound`): `F = ∫∫ k² ≥ (161/162) · (1 − 1/161) · H² = (80/81) · H²`,
and `log(81/80) ≤ 1/80`.

No test is the consequence of another. Each is a property of one torus, at one setting, read
from the weight between its two opposite slices.

### 6.9 A pair of reference slices gives the factor test

**Proven** (`factor_of_reference_pair`, `factorTest_of_referenceTest`, `wilson_reference`). Let
`β ≥ 0`. Suppose that at a truncation degree `K` there are two configurations `u`, `v` of the
slice with `w(u, v) > 0` and

    ∫∫ [ w(x, z) · w(u, v) − w(x, v) · w(u, z) ]² dx dz ≤ H · w(u, v)² / 162
                                                        (`referenceTest`).

Then the factor test holds at `K`, with `f` the function `x ↦ w(x, v)` and `g` the function
`z ↦ w(u, z)`, each divided by its norm. If this holds at truncation degrees beyond every
bound, `A(β; 2N) ≤ 323/25921`.

The steps. Divide by `w(u, v)²`: the product `B(x, z) = w(x, v) · w(u, z) / w(u, v)` is within
`H/162` of `w` in the integral of the square. `B` is not null, for the error of the null
function is `H`. So `B = a · f ⊗ g` with `f`, `g` of unit norm and a number `a`. For every
number `a` the integral of `(w − a · f ⊗ g)²` is `H − 2aC + a²` (`product_error`), which is
`H − C² + (a − C)²`. So `H − C² ≤ H/162`.

The integrand of the test is the square of a two-by-two determinant of the weight. It vanishes
identically for a weight that is a product, however much each of the two factors varies over
the configurations. The test asks that it be small in the mean, against the size `H` of the
weight.

A bound on the determinant at every pair of configurations gives the test.

**Proven** (`referenceTest_of_pointwise_share`, `wilson_pointwise_share`). Let `β ≥ 0` and
`0 ≤ η ≤ 1/27`. Suppose that at a truncation degree `K` there are two configurations `u`, `v`
of the slice with `w(u, v) > 0` and, at all configurations `x`, `z` of the slice,

    | w(x, z) · w(u, v) − w(x, v) · w(u, z) |  ≤  η · ( w(x, z) · w(u, v) + w(x, v) · w(u, z) ).

Then the reference test holds at `K`. If this holds at truncation degrees beyond every bound,
`A(β; 2N) ≤ 323/25921`.

The steps. Write `a = w(x, z) · w(u, v)` and `b = w(x, v) · w(u, z)`. Neither is negative,
because for `β ≥ 0` the weight is never negative (`transfer_nonneg`). From
`|a − b| ≤ η · (a + b)` and `η ≤ 1/27` follows `|a − b| ≤ a/13`, and so `(a − b)² ≤ a²/162`
(`sq_sub_le_of_share`). The second product is removed before the square is taken, so the
integral of `w(x, v)² · w(u, z)²`, which is not `H · w(u, v)²`, is never met. The integral of
`a²` over `x` and `z` is `H · w(u, v)²` (`reference_of_pointwise_share`).

On a finite set of configurations the number `η` counts pairs of paths. Let a step weight
`K(a, b)` be given on a finite set `X`, and let the weight of `m + 1` steps from `x` to `z` be
the sum, over the `m` configurations passed on the way, of the product of the step weights
along the path (`pathWeight`, `slabWeight`). Take one path from `x` to `z` and one from `u` to
`v`. If the two pass through the same configuration at some step, exchange everything after the
first such step. The result is a path from `x` to `v` and a path from `u` to `z` that also
meet, first at the same step; the product of the step weights of the pair is unchanged; and the
exchange, done twice, gives back the pair (`tailSwap`, `firstMeet_tailSwap`,
`tailSwap_involutive`, `pathWeight_tailSwap`). So the pairs that meet contribute the same to
`w(x, z) · w(u, v)` and to `w(x, v) · w(u, z)`.

**Proven** (`slab_det_eq_nonCoal_diff`, `slab_det_le_of_nonCoal_share`). On a finite set of
configurations, `w(x, z) · w(u, v) − w(x, v) · w(u, z)` is the weight of the pairs of paths,
one from `x` to `z` and one from `u` to `v`, that never meet, less the weight of the pairs, one
from `x` to `v` and one from `u` to `z`, that never meet (`nonCoalWeight`). If no step weight
is negative, and for all four ends the pairs that never meet weigh at most `η` times the
product of the two weights, then the bound displayed above holds at all `x`, `z`, `u`, `v`.

**Proven** (`cold_of_replica_coalescence`). On a finite set `X` with weights `μ ≥ 0`, let `w`
be a symmetric weight that is never negative, `H` the sum of `μ(x) · μ(z) · w(x, z)²`, with
`H > 0`, `k(x, y)` the sum of `μ(z) · w(x, z) · w(y, z)`, and `F` the sum of
`μ(x) · μ(y) · k(x, y)²`. If the bound displayed above holds at all `x`, `z` for one pair `u`,
`v` with `w(u, v) > 0`, with `0 ≤ η ≤ 1/27`, then the sum of
`μ(x) · μ(z) · ( w(x, z) · w(u, v) − w(x, v) · w(u, z) )²` is at most `H · w(u, v)²/162`; there
are `f`, `g` of unit norm whose overlap with `w` has a square of at least `(161/162) · H`;
`F > 0`; and

    2 · log H − log F  ≤  323/25921  <  1/80.

The statements on paths, and the statement after them, are about a finite set of
configurations, where two paths can pass through the same configuration. They say what the
bound means there: of two paths between the slices, laid side by side, all but the share `η`
of the weight is carried by pairs that meet.

### 6.10 The tests along the orbit

The **slice test** of the doubling to the side `2N` at the setting `β`, with the allowance
`e ≥ 0` (`sliceTest`), is: the factor test, or the entropy test with `b = 1/160 + e/2`, or the
test of the exceptional pairs, each at truncation degrees beyond every bound. For `β ≥ 0` it
gives `A(β; 2N) ≤ 1/80 + e` (`step_of_sliceTest`).

**Proven** (`sequence_of_sliceTests`). Let `(G, L)` be a compact connected simple Lie group
whose carrier is injective, of dimension `d`. Let `M ≥ 13728`, and let `S` be a compact set of
positive settings at or below `1/(24d)`. Suppose that for every `m` there is a seed `x ∈ S`
such that, at every rung `j < m` up to which the readings of `x` are at most
`1/80 + 1/(m + 1)`, the slice test of the doubling to the side `2 · 2^j · M` holds at the
setting `T^{j+1}(x)`, with the allowance `1/(m + 1)`. Then there is a cold sequence with
summable steps on `M`.

The test is asked at the next setting of the orbit, the setting at which the doubled box is to
be cold, and only at rungs that the orbit has reached cold to within the margin. The seed may
change with `m`, and so may the test that is passed at each rung. The first box is cold by the
entrance of 2.9; each slice test gives the next reading; 6.3 gives the orbit.

**Proven** (`sequence_of_referenceTests`). The same holds with the reference test of 6.9 alone
in the place of the slice test: if for every `m` one seed `x ∈ S` passes the reference test of
the doubling to the side `2 · 2^j · M` at the setting `T^{j+1}(x)`, at truncation degrees
beyond every bound, at every rung `j < m` that it has reached cold to within `1/(m + 1)`, there
is a cold sequence with summable steps on `M`. The cold sequence then asks one thing of the
wave for each doubling: the mean square of a two-by-two determinant of the weight between two
opposite slices of one torus, at one setting.

**Proven** (`grounded_of_sliceTests`). In 6.2 the slice tests along the orbit stand in the
place of the cold sequence: with them and the four statements on the fields, for `ℓ > 0`, there
is a grounded theory whose gap is `log(20/17)/ℓ`.

### 6.11 Five routes to a cold sequence, and one conclusion

Let `(G, L)` be a compact connected simple Lie group whose carrier is injective, of dimension
`d`. Sections 4 and 6 give a cold sequence with summable steps from five hypotheses, each
sufficient alone. They are gathered in one statement (`MillenniumColdRoute4D`).

(1) *The reference test along the orbit.* A base side `M ≥ 13728` and a compact set `S` of
positive settings at or below `1/(24d)`, such that for every `m` one seed of `S` passes the
reference test of 6.9, at truncation degrees beyond every bound, at every rung `j < m` that it
has reached cold to within `1/(m + 1)` (6.10).

(2) *The slice tests along the orbit.* The same with the slice test of 6.10, with the allowance
`1/(m + 1)`, in the place of the reference test.

(3) *Finite stretches.* A base side `M ≥ 1` and a compact set `K` of positive settings, such
that for every `n` one seed of `K` has `reading(x, j) ≤ 1/80 + 1/(n + 1)` at every rung
`j ≤ n` (6.3).

(4) *The width test.* A base side `M ≥ 1` and an interval of seeds `[q/2, q]`, `q > 0`, on which
two orbits keep at least half of their distance at every rung, with the width test on it (6.6).

(5) *Cold boxes beyond every bound, and the step of one scale.* One of the four hypotheses
gathered in 4.6 (`UnboundedColdCriterion4D`), and the step of one scale above some setting, with
some constant (6.2).

**Proven** (`coldSequence_of_millennium_route`). Each of the five gives a cold sequence with
summable steps on some base side.

**Proven** (`millennium_master_assembly_4D`). Let `(G, L)` be a compact connected simple Lie
group whose carrier is injective, and `ℓ > 0`. From one of the five hypotheses, and from the
four statements on the fields along the cold schedules of 6.2 (gathered as
`ContinuumCorrelatorClauses4D`), there is a grounded theory `𝒯` with

    𝒯.Δ = log(20/17) / ℓ > 0.

Four cases are stated by themselves, each with the four statements on the fields and the same
conclusion: few surviving nulls at the hot ends of the dial with the step of one scale
(`millennium_of_terminal_sparse_survivors_and_uv_step`); responses of both boxes within one
radius at infinitely many doublings of a base side about every setting, with the step of one
scale (`millennium_of_uniform_cumulant_radius_and_uv_step`); cold boxes beyond every bound with
the step of one scale (`millennium_of_unboundedCold_and_uv_step`); and the width test on every
interval of seeds on which the orbits keep half of every distance, the interval being the one
that 6.5 provides (`millennium_of_orbit_width_on_seed_interval`).

The five hypotheses of this section and the five of 6.2 lead to one place.

**Proven** (`unifiedColdRoute_of_millennium_route`, `grounded_of_unifiedColdRoute_and_clauses`).
Let `(G, L)` be a compact connected simple Lie group whose carrier is injective. Each of the
hypotheses (1) to (5) gives one of the hypotheses (a) to (e) of 6.2 for the comparison of its
faithful carrier. And for `ℓ > 0`: from one of (a) to (e) for that comparison, and from the four
statements on the fields along the cold schedules of 6.2, there is a grounded theory `𝒯` with

    𝒯.Δ = log(20/17) / ℓ > 0.

Likewise, from one cold box at one coupling at or above `β_uv`, the two size conditions, the
ultraviolet cold-tilt sandwich above `β_uv` and the four statements on the fields,
`groundedTheory_of_one_cold_box_and_sandwich` produces the same grounded theory with
`𝒯.Δ = log(20/17) / ℓ > 0`.

*Bulk-cancelled tilt curvature, forward-step cold divergence, free-landing crossover carrying,
wave-space isometry compression, Killing vorticity, and one-sided low-window Rayleigh rates.*

**Proven** (`hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar`,
`stapledStep_and_reverse_of_bulkCancelled_tiltCurvature`,
`compactWindowColdTiltFreeLanding_of_bulkCancelled_slack90`,
`lastColdOf_double_twoLoop_sandwich_of_endpoint_defects`,
`simplyConnected_twoStage_endpoint_unboundedCold_hasymp_and_clayComplete4D`,
`casimir_mismatch_refutes_twoLoop_invSq_steps_and_uvColdTiltSandwich`,
`lastColdOf_add_le_double_of_stapledStep`, `unboundedCold_of_forwardStepOnChain`,
`unboundedCold_of_forwardStepAtLastCold_at_every_side`,
`unboundedCold_of_one_cold_box_and_forward_clause`,
`unboundedCold_of_endpointSlope_and_tiltCurvature_at_every_side`,
`uvColdTiltTwoLoopSandwichAbove_of_firstWeight_and_singleBoxVar`,
`freeLandingCarry_of_exactLandingCarry`,
`simplyConnected_twoStage_freeLanding_unboundedCold_hasymp_and_clayComplete4D`,
`all20_universalCover_freeLanding_unboundedCold_and_transmutation`,
`twoPhaseCoexistenceDefect_at_bulk_eq_log_two_gt_bar80`).
(i) The derivative of `tiltSlope` equals twice the half-box variance minus the full-box variance
(`hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar`), yielding two-sided stapled-step and
compact-window free-landing transfers from bulk-cancelled tilt curvature, endpoint two-stage
complete-theory welds, and an exact refutation whenever a candidate two-loop step carries a
mismatched Casimir slope.
(ii) The forward half of the stapled step alone—with any gain bounded below by a positive
constant on bounded sets, along one dyadic chain or from one cold box above threshold—already
implies `lastColdOf N + γ ≤ lastColdOf (2 N)` for its gain `γ ≥ 0`, and `UnboundedCold` with no
reverse bound.
(iii) First-weight and single-box variance inequalities give the two-sided ultraviolet
cold-tilt sandwich. Two hypotheses, the free-landing crossover carrying and that sandwich, give
`UnboundedCold`, last cold settings that tend to infinity and one scale `Λ > 0` of the two-loop
law, on the universal cover of each of the twenty families; on every simply connected group
whose faithful carrier is the carrier of the group, with the Killing ratio as its constant,
they give `ClayCompleteYangMills4D` with the Layer 2A and Layer 3B clauses. A two-phase
coexistence model evaluates to `log 2 > 1/80` at its bulk coexistence point while retaining
`UnboundedCold` and free-landing carrying.

**Proven** (`swapDefect4D_le_of_tiltZeroSlopeBound`,
`swapDefect4D_step_between_of_tiltSlope_zero_and_tiltCurvature`,
`tiltZeroSlopeBound_of_endpointSlope_and_curvature`,
`tiltZeroSlopeBound_of_endpointSlopeAndCurvatureAtLastCold`,
`tiltSlope_zero_nonpos_of_uvColdTiltSandwich`,
`not_uvColdTiltSandwich_of_tiltSlope_zero_pos`,
`oneSided_matching_of_tiltZeroSlopeBounds`, `matchingRoute_of_tiltZeroSlopeRoute`,
`sum_range_invSq_along_twoLoopOrbit_le`,
`tiltZeroSlopeRoute_of_slopes_and_invSq_curvature`,
`simple_tiltZeroSlopeRoute_of_bounds_along_orbit`,
`groundedTheory_of_tiltZeroSlopeRoute`, `completeTheory_of_tiltZeroSlopeRoute`,
`clayStatements4D_of_tiltZeroSlopeRoute_per_group`).
At tilt `τ = 0`, twice the Wilson mean of `remHalf` minus the Wilson mean of `remFull` equals
`tiltSlope` at `0`, reducing the tilted comparison step to the single endpoint `τ = 0` plus half
of a curvature bound of either sign:
(i) For any continuous plaquette function, `b, β ≥ 0`, and sharpness `a`, if
`−c_lo ≤ tiltCurvature ≤ c_hi` on `[0, 1]`, then

    A(b; L) + tiltSlope(0) − ½ c_lo  ≤  A(β; 2 L)  ≤  A(b; L) + tiltSlope(0) + ½ c_hi

(`swapDefect4D_step_between_of_tiltSlope_zero_and_tiltCurvature`), and `TiltZeroSlopeBound`
(`tiltSlope(0) + ½ c_hi ≤ δ`) gives `A(β; 2 L) ≤ A(b; L) + δ` directly
(`swapDefect4D_le_of_tiltZeroSlopeBound`), strictly subsuming `EndpointSlopeAndCurvatureAtLastCold`
and refuting `UVColdTiltTwoLoopSandwichAboveHyp` whenever `tiltSlope(0) > 0` for every sharpness
at a single side above `β_uv` (`not_uvColdTiltSandwich_of_tiltSlope_zero_pos`).
Asked at every setting `β ≥ 1/(24 d)` and every side `L ≥ 32 · 13728` with one colder setting
`0 ≤ b ≤ β − Δ`, one shift `Δ > 0`, and `δ = 131/6300`, `TiltZeroSlopeBound` gives cold boxes
beyond every bound, last cold settings that tend to infinity and the mass gap of 2.9 along
them, for every compact
connected simple Lie group and with no sum of the losses over the steps
(4.6, `simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_below`).
(ii) Along the two-loop orbit of a seed `x₀ > 0` on a base side `M > 0`, `TiltZeroSlopeBound`
steps whose losses have partial sums bounded by `Δ` with `A(x₀; M) + Δ ≤ 1/80` (`TiltZeroSlopeRoute`,
discharged from `O(1/y²)` tilt curvature past rung `k₀` and summable tilt-`0` slopes via
`sum_range_invSq_along_twoLoopOrbit_le`, and anchored unconditionally on every `M ≥ 13728`,
`0 < x₀ ≤ 1/(24 d)` with partial-sum budget `31/2800` via
`simple_tiltZeroSlopeRoute_of_bounds_along_orbit`) feed directly into `MatchingRoute`,
`GroundedYangMills4D` (`groundedTheory_of_tiltZeroSlopeRoute`), `ClayCompleteYangMills4D`
(`completeTheory_of_tiltZeroSlopeRoute`), and—per group with Layer 2A, Layer 3A, and Layer 3B
clauses—`ClayYangMillsUniformCarrierStatement4D` and `ClayYangMillsStatement4D`
(`clayStatements4D_of_tiltZeroSlopeRoute_per_group`).

**Proven** (`trace_compress_mul_self_le`, `polyAxis0Defect_le_of_isometry`,
`polyAxis0Defect_le_of_isometry_dominates`, `polyAxis0Defect_le_of_unit_wave_share`,
`vorticity_force_identity`, `simple_defectSlope_eq_vorticity`,
`hasDerivAt_defect_le_entropy_of_oneSided`, `unboundedCold_of_linear_vorticity_shift`,
`unboundedCold_of_oneSidedRates_at_lastCold`, `unboundedCold_iff_oneSidedRates_at_lastCold`,
`gramSlice_global_affine_oneSidedRate`, `unboundedCold_iff_lowWindowOneSidedRates_at_lastCold`,
`oneColdBox_S2_of_lowWindowOneSidedRates_at_lastCold`,
`unboundedCold_of_coldUVCone_and_betaStar_crossover`,
`unboundedCold_of_coldUVCone_and_band_cold`).
(i) Compressing any symmetric transfer operator `P` by an isometry `V` (`Vᵀ V = 1`) lowers the
trace of its square (`Tr((Vᵀ P V)²) ≤ Tr(P²)`), bounding, at settings `β ≥ 0` and `β′ ≥ 0` of
the two boxes, the truncated comparison `polyAxis0Defect` by the compressed comparison plus
`2 (log Tr P − log Tr(Vᵀ P V))`, by any dominated operator, or by `s` whenever one unit wave
carries share `exp(−s/2)` of the total.
(ii) On every compact connected simple Lie group (`killingRatio L > 0`), the squared link-force
curl equals `killingRatio L` times the squared link force pointwise (`vorticity_force_identity`),
identifying `defectSlope` with the vorticity difference across the two boxes and bounding `A'`
by the Gibbs half-time entropy under one-sided level rates.
(iii) On the truncated Gram slice, `UnboundedCold` is equivalent to one-sided Rayleigh rates at
the last cold couplings (`unboundedCold_iff_oneSidedRates_at_lastCold`), and equivalently to
those rates restricted to the vanishing infrared gap window below `4 log(N + 2) / N`
(`unboundedCold_iff_lowWindowOneSidedRates_at_lastCold`), accompanied, at every setting `β > 0`
and with no premise, by the truncation-free global affine rate
`gramSlice_global_affine_oneSidedRate`. Likewise, restricting
the ultraviolet drift-cone step contract to cold right-hand boxes alone suffices with band
coldness to establish `UnboundedCold`.

**Proven** (`lastColdOf_double_sub_mem_of_sandwich`, `lastColdOf_lt_threshold_of_double_step_gt`,
`lastColdOf_lt_threshold_of_double_step_lt`, `not_cold_at_or_above_threshold_of_double_step_gt`,
`sandwich_window_numbers_of_cR_eq_four`, `su2_lastColdOf_lt_threshold_of_double_step_ge_quarter`,
`su2_lastColdOf_lt_threshold_of_two_readings`,
`su2_lastColdOf_lt_threshold_of_double_step_le_sixteenth`, `uniform_upper`, `uniform_signed`,
`uniform_matching`, `cost_per_volume_zero`, `uniform_bulk_cancellation`, `signed_of_size`).
(i) Above any ultraviolet sandwich threshold satisfying the two anchor size conditions, every
doubling step `lastColdOf (2 N) − lastColdOf N` is confined to
`[(1/2) c₁ log 2, (3/2 + 51/121) c₁ log 2]`—strictly inside `(1/16, 1/4)` for every carrier
with `c_R = 4` (including `SU(2)`)—certifying that any side whose doubling step lies outside
that window sits strictly below every sandwich threshold.
(ii) For every faithful carrier, `y ≥ 4 c₁`, and cold box `(y, n)`, the signed comparison
increment satisfies `D (T y) (2 n) − D y n ≤ areaCost F n − D y n / 2` and the same bound
holds for `meanMatching` under every stiffness sequence (`uniform_signed`, `uniform_matching`);
the normalised cost `(areaCost F n + 1/80) / n⁴` vanishes as `n → ∞`, proving uniform bulk
cancellation `|meanMatching| ≤ ε n⁴` and preserving coldness `D (T y) (2 n) ≤ 1/80` whenever
`160 stepSize F y (2 (2 n))⁴ perSite d y ≤ y` (`cost_per_volume_zero`,
`uniform_bulk_cancellation`, `signed_of_size`).

**Proven** (`clay_norm_gap_iff_quad_gap`, `clay_vacuum_unique_and_ergodic_of_mass_gap`,
`clay_excited_gap_upper_bound`, `continuum_mass_gap_of_lattice_cold_ladder`,
`continuum_so4_invariance_of_dim6_suppression`, `continuum_nongaussian_of_uniform_ursell4_floor`,
`uv_cold_chain_of_balaban_transfer`, `not_unboundedCold_iff_exists_terminal_hot`,
`unboundedCold_of_crossover`, `damp_zero`, `damp_add`, `damp_symm`, `damp_norm_le`,
`limitDataOnComplex`, `continuumLimitPart`, `assembly_of_crossover_and_uv_step`,
`clayStandard_nonempty`, `transfer_chain_tends_to_zero`, `coldOrbit_of_power_tolerant_step`,
`coldChain_of_section5_anchor`, `coldChain_of_wall1`, `wall1_gives_coldChain_and_physical_length`,
`os_contraction_of_symm_bounded`, `tendsto_rgLimit_of_dyadic_step`,
`so4_invariance_of_rgLimit_dim6`, `excited_state_of_lattice_short_distance_floor`,
`nongaussian_of_short_distance_ursell_expansion`,
`two_walls_imply_clay_standard_yang_mills_4D`, `kill_switch_terminal_hot_refutes_wall1`,
`kill_switch_gaussian_refutes_wall2`, `wall1_iff_unifiedColdRoute`,
`wall1_iff_exists_coldSequence`, `wall1_of_coldAlongTheOrbit`,
`wall1_of_summableScalingViolation`, `not_wall1_of_terminal_hot`,
`grounded_of_wall1_and_clauses`).
(i) The two-wall continuum assembly (`FinalCurrentStateToClayStandard4D`,
`TwoWallsToClayStandard4D`, `TwoWallsAtTheWilsonComparison4D`) proves unconditionally that
every constructor of `Wall1WeakCouplingColdRoute4D` (`PowerTolerantOrbitStep4D`,
`Section5PolymerTransferStep4D`, `SignedWindow` handoff, `ColdOrbit`, or
`SummableTwoLoopColdChain`) yields a diverging cold two-loop chain with strictly positive finite
continuum box length `ℓ_* > 0` (and is equivalent to `UnifiedColdRoute4D` and to the existence of
a `ColdSequenceWithSummableTwoLoopSteps` at Wilson's comparison), and that along any quadratic
transfer chain `A (y m) (2^m M) → 0`. Because a finite physical length keeps any genuine scaling
comparison strictly positive (shown immediately below via `asympFreeModel_refutes_section5_step`),
the quadratic `68 A²` branch `Section5PolymerTransferStep4D` is superseded on scaling models by
the additive-loss routes `TiltZeroSlopeRoute` (above) and `GroundedSection5RGPolymerStep4D` (8.5).
(ii) On the correlator side, OS semigroup contraction `‖P_t x‖ ≤ ‖x‖` is derived purely from
symmetry, the semigroup law, and orbit boundedness (`os_contraction_of_symm_bounded`);
continuum Schwinger functions `S₂, S₄` are constructed explicitly as telescoping RG Cauchy
limits (`tendsto_rgLimit_of_dyadic_step`) with exact continuous `SO(4)` invariance from
`O(a_m²)` dimension-6 suppression (`so4_invariance_of_rgLimit_dim6`), exact mass gap
`Δ = log(20/17) / ℓ_* > 0` with operator-norm/quadratic-form equivalence, vacuum uniqueness,
and exponential ergodic relaxation, a non-zero excited state with upper gap bound
`Δ ≤ log(B_exc / ε_exc) / t₀`, and strict interacting non-Gaussianity from the short-distance
Ursell floor—paired with an explicit complex-Hilbert-space model (`limitDataOnComplex`,
`clayStandard_nonempty`) and sharp kill-switch refutations of terminal-hot (`U(1)`) and free
Gaussian models (`kill_switch_terminal_hot_refutes_wall1`,
`kill_switch_gaussian_refutes_wall2`).

**Proven** (`geom_contraction_uniform_bound`, `geom_contraction_tendsto_zero`,
`multiscale_uv_rg_inductive_contraction`,
`multiscale_uv_rg_and_cold_anchor_imply_clay_standard_4D`,
`length_tendsto_of_invSq_steps`, `section5_chain_reading_tendsto_zero_at_finite_length`,
`section5_step_at_the_zero_function`, `asympFreeModel_refutes_section5_step`,
`asympFreeModel_wall1_holds_and_section5_fails`, `asympFreeModel_admits_no_multiscaleUVRGStep`,
`clayStandard_of_root1368_nonempty`).
Inductive contraction along a `MultiscaleUVRGStep4D` yields geometric decay to `0` and feeds an
anchored cold box into `ClayStandardYangMills4D` (`multiscale_uv_rg_inductive_contraction`,
`multiscale_uv_rg_and_cold_anchor_imply_clay_standard_4D`), while finite-length scaling sharpens
the separation between routes:
(i) For any `c₁ > 0`, `C ≥ 0`, and diverging sequence `y_m → ∞` obeying
`|y_{m+1} − twoLoopStep c₁ (y_m)| ≤ C / y_m²`, the physical scale
`2^m · twoLoopSpacing c₁ (y_m)` converges to a strictly positive limit `L > 0`
(`length_tendsto_of_invSq_steps`); along any chain built from `Section5PolymerTransferStep4D`
and an anchor above threshold, `(2^m M′) · twoLoopSpacing c₁ (y_m) → L > 0` simultaneously with
`A(y_m; 2^m M′) → 0` (`section5_chain_reading_tendsto_zero_at_finite_length`).
(ii) While the zero function witnesses non-vacuity of `Section5PolymerTransferStep4D`
(`section5_step_at_the_zero_function`), the scaling model `asympFreeModelDefect c₁` obeys
`Wall1WeakCouplingColdRoute4D` (via its cold orbit) yet refutes `Section5PolymerTransferStep4D`
and `MultiscaleUVRGStep4D` at every choice of constants—because a finite-length limit bounds
`asympFreeModelDefect` strictly away from `0` (`asympFreeModel_refutes_section5_step`,
`asympFreeModel_wall1_holds_and_section5_fails`, `asympFreeModel_admits_no_multiscaleUVRGStep`).
Likewise, the abstract structure `ClayStandardYangMills4D c₁ ℓ` is inhabited for all `c₁, ℓ > 0`
directly on the complex Hilbert-space model (`clayStandard_of_root1368_nonempty`).

### 6.12 A control on two states

Take two states and the symmetric weight with the diagonal `(1 + r)/2` and the off-diagonal
`(1 − r)/2` (`twoStep`). Its total after `m` steps, the trace of its `m`-th power, is `1 + r^m`
(`twoTotal_eq`), and its comparison at the length `m` is
`2 · log(1 + r^m) − log(1 + r^{2m})` (`twoDefect`).

**Proven** (`twoState_fixed`, `twoState_moving`). For every `0 < r < 1` the weight is positive
and symmetric, its totals tend to `1`, and the excess of the total over `1` squares exactly when
the number of steps is doubled. And for every `m ≥ 1`, the ratio `r = 1 − 1/(8m)`, which lies
in `(0, 1)`, gives a comparison above `1/80` at the length `m`.

So positivity, a single limit of the totals, and the exact squaring of the excess at each fixed
weight hold together with a comparison above the bar at every length, once the weight changes
with the length. A cold box of the wave at a growing side and a rising setting is a statement
about the wave at that side and that setting. The tests of 6.8 and 6.9 are statements of that
kind: each is about one torus at one setting.

### 6.13 What Section 6 establishes

*For every faithful carrier, with no hypothesis.* The step `T` has an orbit from every positive
setting that rises by at least `c₁ · log 2` at each step (6.1). The rise is the same at every
rung because, in four dimensions, every shell of scales gives the same amount `log b`; in five
dimensions the amounts fall geometrically and have a finite sum (6.1). An orbit whose boxes are
cold on the doubling ladder is a cold sequence with summable steps, and its settings are cold
settings beyond every bound. If the box of side `M₀` is cold at the seed, and on every base side
`2^r · M₀` each step of the orbit carries the comparison `a` of a cold box to a comparison at
most `K_j · a^(ρ_j)` at the doubled side, with `0 < ρ_j ≤ 1 ≤ K_j`, the products of the `ρ_j`
bounded below by a positive number and the products of the `K_j` bounded, the orbit is cold on
some base side `2^r · M₀`; with `ρ_j = 1 − η_j` and `K_j = e^(κ_j)` it is enough that the shares
`η_j ≤ 1/2` and the amounts `κ_j ≥ 0` have finite sums. Where every step, at a setting within
`C_β / y²` of `T(y)`, adds to the reading of a cold box at most `C_bd · 2 C₂ / y^(3/2)`, one
cold box above an explicit setting gives a cold sequence with summable steps; and that loss is
at most three times the remainder with which the logarithm of the total of each of the two boxes
of the comparison follows the doubling, a part proportional to the number of squares set aside.
It is also at most `o + ω` when the total of each box of the doubled side is the integral of
the wave of the setting `y` times a factor over the configurations of the box of the side `N`,
the square of the factor of the first box is at most `e^ω` times the factor of the second box
at the image of the configuration, and the factor of the second box at an image is at most
`e^o` times its value at every configuration; for a continuous block kernel of unit integral
the factor is the exponential of the tilt remainder `polymerRem` of 5.13, and after a common
kernel of the two lattices it is the ratio of their two coarse weights (6.2).
A further common kernel keeps the two bounds of that ratio, so its range at one depth of common
block steps bounds its range at every greater depth (6.2).
The bounds of the ratio are needed only on the coarse configurations kept by two cut-offs, each
of which keeps most of the total of one of the two lattices (6.2).
The bound of the ratio there follows from the doubling of the coarse weight of each lattice at
the images of the half box and from the range of the ratio on the full box (6.2).
At the periodic images of the half box the wave is the square, and the three conditions give
the step with no cut-off; two means of the logarithm of the ratio give it with no bound at
single configurations (6.2).
The cut-off of an energy at a level `t` keeps the part `1 − m / t` of a total whose mean energy
is `m`, and the exponential cut-offs of the classes of squares lose a part exponentially small
in the number of squares, by the large-field bounds of the wave (6.2).
On the lattice whose weight is a coarse Boltzmann weight the part a cut-off keeps follows from
the conditional moment of the kernel and the large-field bound of the finer lattice (6.2).
For the soft block kernel of every block map the conditional moment of the deficit of a class
of squares is at most the exponential of twice that deficit at the blocked configuration times
a product of moments of single links (6.2).
For the soft kernel of the path block map the moment on the finer lattice is proved as well: the
loop of side two is a product of four conjugates of the fine squares it encloses, and the cut-off
conditions of the step with no further kernel hold with no condition left on the kernel or on
the finer lattice (6.2).
Through `J + 1` steps of the path block map the conditional moment composes at every
configuration of the finest lattice, with the rate `8^{J+1} θ` there and `4^{J+1}` fine squares
for each coarse square; the cut-off part it gives lies below the largest deficit while
`32^{J+1} log K < 2 d β` (6.2).
Two inequalities between the two coarse weights, each on one box and relative to an energy, with
the means of the two energies, give the step with no cut-off and no map between the boxes; a
constant proportional to the number of sites, the same on the two boxes, is not in the loss (6.2).
Asked with a loss of at most `131/6300` at one colder setting, these two inequalities give the
mass gap of 2.9 along last cold settings that tend to infinity (4.6).
The step is an identity: the comparison at `(y′, 2N)` is the comparison at `(y, N)` plus twice the
logarithm of the mean of the ratio on the half box less the logarithm of its mean on the full box,
both means with the coarse weights of the side `N`; the concavity of the logarithm on one box alone
bounds it from each side, and the two inequalities between the weights give the step with the
logarithm of an exponential mean under the weight of the side `N` in the place of the mean of the
energy under the weight of the side `2N` (6.2).
Asked after any further common block steps at one colder setting, the upper one-sided form with
a loss of at most `131/6300` gives the mass gap of 2.9 along last cold settings that tend to
infinity, and its loss does not rise with the depth (4.6).
The mean of a function of one slice moves between the half box and the full box by at most its
supremum times `e^A − 1`, linear in the comparison, and a finite family of such terms by at most
twice the sum of their suprema times `e^A − 1` (6.7).
The mean of one layer of squares on the half box exceeds its mean on the full box by at most
`e^A − 1` of the comparison of the quarter box with the half box, times its mean on the quarter
box; with the upward bound, the slope of the comparison in the setting lies between
`−4N (2d+1) c (e^{A} − 1)` at the half box and `4N (2d+1) c (e^{A₀} − 1)` at the quarter box (6.7).
The mean of a function of two slices, and of a function of a slab of layers through its
function of the two boundary slices, is the same on any two tori long enough up to three times
its supremum times `e^A − 1`, `A` the comparison at the number of stops left free beside the
slab; between the half box and the full box that is at most `3 C (e^{43 a} − 1)` where the box
of half the side reads at most `a ≤ 1/40` (6.7).
The function of the two boundary slices of a slab of layers is the same on every torus that
holds the slab, so that bound holds for every function of the links of a slab that is
unchanged by the re-basings, read on one torus and carried to another: a square with a time
side, a loop, any term of at most `N` layers; for a family of such terms on the half box, each
with two copies on the full box, the sum of the shifts is at most six times the sum of the
suprema times `e^{43 a} − 1` (6.7).
For the Gaussian field of the lattice Laplacian the covariances of the two lattices after `J`
common block steps differ by at most `(3/16) / 4^J` at every momentum, in every dimension (6.2).
Every one of those covariances is at least `∏ sinc²(k_μ/2) / Σ k_μ²`, and the quadratic forms,
their inverses, converge to the fixed-point form at the rate `4^(−J)` on the Brillouin zone (6.2).
The step on covariances is the block average of operators on lattice fields: on plane waves,
`2^(−(d+2)) · S G Sᵀ` has the symbol `R g` when `G` has the symbol `g` (6.2).
An explicit two-state pair shows that a side-independent perturbation bound on the comparison
cannot follow from coldness and the doubling law alone; conversely, whenever the logarithms of
the two totals decompose into a common bulk term plus exponentially decaying remainders, or
their transfer-matrix spectral gaps move at rate `O(N⁻¹)`, the bulk cancels identically and
yields side-independent comparison and perturbation bounds, and convergence of the bulk-cancelled
combination along a two-loop schedule gives a cold sequence (6.2).
Settings that follow the step to within errors of finite sum have, from some rung on, the
explicit two-loop form with a correction that tends to zero, for every `c₁ > 0`; and a cold
sequence gives a schedule of settings of that form all of whose boxes are cold. Along every
orbit the side of the rung times the two-loop spacing of its setting tends to a positive length;
for the function `(1/80) · e^(1 − N · a₂(β))` of that product, every orbit is cold on a large
enough base side; and where every box reads above the bar from some setting on, no orbit is cold
(6.2). Along every sequence of settings that follows the step to within errors of finite sum,
the same product tends to a positive length; and some base side has a cold sequence with
summable steps exactly when one of five hypotheses holds for the comparison: a cold orbit, cold
boxes beyond every bound with the step of one scale, one cold box above four explicit bounds
with the step of one scale, one cold setting for every side that follows the step, or a cold
chain (6.2). If cold boxes exist beyond every bound, and every cold box above some setting has,
within `C / y²` of the step of its setting `y`, a setting at which the box of the doubled side
is cold, there is a cold sequence with summable steps (6.2). At the setting of a cold box, the
box of the doubled side reads at most half as much. A doubling that fails between the settings
`y` and `y + h` has a setting at which the doubled side reads below the bar with the slope `(2t
+ 5)/(960 h)` and a curvature of at least `1/(480 h²)`, for one `t` between `−2` and `1`. And
for a cold box of side `N` at a setting `y ≥ 4 c₁` with `N⁴ ≤ y / (81920 · c₁ · P(d, y))`, the
box of the doubled side is cold at the next setting `T(y)` of the orbit; such a side has `N⁴ ≤ y
/ (7864320 · c₁)`, and along every orbit the sides of the doubling ladder satisfy the condition
at finitely many rungs (6.4).

The estimate on a prescribed set of rough plaquettes in 5.13 also controls all balls at
once. With the radius and the fixed count of 6.2, restriction to the fields obeying that
count changes the signed integral along the tilt by an absolutely summable sequence on
every two-loop orbit. A bound independent of the horizon on the restricted finite costs
is equivalent to the Wilson cold route (6.2). At every sufficiently late failed step, twice
the conditional mean on the half box less that on the full box exceeds `1/(1920 h)`, and
the corresponding difference of conditional variances exceeds `1/(960 h²)`. Both
inequalities hold for the plaquette sum at the same intermediate setting `x` on the
doubled side, where the full comparison is strictly below the bar (6.4).

*For every compact connected simple Lie group whose carrier is injective, with no hypothesis.*
Orbits that are cold to within `1/(n + 1)` on the first `n` rungs, from seeds in one compact set,
give one orbit that is cold at every rung (6.3). On a compact set of seeds in the entrance,
either one orbit is cold at every rung, or one stretch of the ladder defeats every seed, and
each seed fails first at a doubling where the doubled side reads between `1/160` and `1/80` and
its slope exceeds `1/160` divided by the length of the step (6.4). There is an interval of
seeds `[q/2, q]` in the entrance on which two orbits keep at least half of their distance at
every rung (6.5). On it, if the seeds that fail on each finite stretch of the ladder are covered
by the preimages of intervals of total length below `q/4`, there is a cold sequence with
summable steps (6.6).

*For every compact group and every continuous unitary representation, with no hypothesis.* The
comparison of a doubled side `2N` is `2 · log H − log F`, where `H` is the integral of the
square of the weight `w` between two opposite slices of one torus and `F` the integral of the
square of `w` glued to itself (6.7). It is at most `323/25921` if `w` is within `H/162`, in the
integral of the square, of one product; at most `2b` if `w²/H` has relative entropy at most `b`
against a product density; and at most `1/80` if the pairs of slices at which the glued weight
is not within `161/162` of its diagonal carry at most `1/161` of the weight (6.8). Two reference
slices at which a two-by-two determinant of `w` has a mean square of at most `H · w(u, v)²/162`
give the first of these, and so do two reference slices at which that determinant is, at every
pair of slices, at most `1/27` of the sum of its two products (6.9). Passed along the orbit, one doubling at a time, at the rungs
that the orbit reaches cold, these tests give a cold sequence with summable steps, and so does
the test of the reference slices alone (6.10).

*For every faithful carrier, with no hypothesis, from the moments of the action.* The change of
the comparison over one step of the setting lies between two finite sums of the first four
moments of the action at the nodes of a division of the step. The moments may be taken on the
restricted fields of 6.2 with a radius fixed at the start of the step, and the fields outside
the restriction are charged at the two ends of the step only. The change of the signed mean at
tilt zero over the step of two loops lies between two such sums of the moments in the fibres
over the restricted coarse fields. Along every orbit the sums give the reading of the doubled
box at the next setting, and the change of the signed mean, up to sequences with finite sum;
and from one rung on, a step of a cold box whose upper sum is at most `1/1200` less six times
the bound of the restriction ends at a cold doubled box. Along the orbit of the step of two
loops, a cold box at one late rung and that test at every later rung give the cold route of
8.5, and the test at a rung follows from a bound of the slope of the comparison at the fixed
side on the step. For SU(2) the variance of the action is at least the number of sites over
`192 β²` from a setting on, the same for every box (6.4).

*For every compact connected simple Lie group whose carrier is injective, from one of five
hypotheses and the four statements on the fields.* The tests of the reference slices along the
orbit, the slice tests along the orbit, cold orbits on every finite stretch, the width test, and
cold boxes beyond every bound with the step of one scale each give a cold sequence; with the
four statements on the fields at a length `ℓ > 0`, each gives a grounded theory whose gap is
`log(20/17)/ℓ` (6.11). Each of the five hypotheses of 6.2 for the comparison, with the same four
statements, gives the same (6.11). Equally, a finite Wilson step cost along a single doubling
orbit gives a cold orbit directly (6.2), tilt-`0` slope bounds with bounded curvature partial sums
along one orbit feed directly through `MatchingRoute` to `GroundedYangMills4D`,
`ClayCompleteYangMills4D`, and `ClayYangMillsStatement4D` (6.11), `O(1/y²)` two-loop step chains
preserve a finite positive physical length and separate `Wall1WeakCouplingColdRoute4D` from
`Section5PolymerTransferStep4D` on `asympFreeModelDefect` (6.11), and every all-scales wall
reduces by a single-schedule equivalence to the one-step coldness of one fixed two-loop schedule
or one cold box above the UV threshold (6.2, 6.11).

*What the wave did.* The comparison of a doubled side is a statement about one torus: the
weight between its two opposite slices is, or is not, close to a product. Where it is close to
a product the doubled box is cold. A product weight is what two slices have when nothing that
one of them reads tells anything of what the other reads; and that is what a cold box is.

### 6.14 Where each name stands

The declarations in `SparseWilson4D` belong to the namespace `Aperanton.SparseWilson`.

| Names | Module of `LEAN/aperanton/Aperanton/` |
|---|---|
| `FaithfulGaugeCarrier`, `hKilling_prop`, `FaithfulGaugeCarrier.ofSimpleLieGroup` | `CompactSimpleGaugeData4D` |
| `faithfulOneLoopSlope`, `faithfulTwoLoopBetaSchedule` | `GroundedYangMillsSimplyConnected4D` |
| `dyadicConfBase` | `TwoLoopRescaledSchedule4D` |
| `carrierTwoLoopStep`, `ColdSequenceWithSummableTwoLoopSteps`, `exists_cold_faithfulTwoLoopSchedule_of_coldSequence` | `FinishLineOnOneColdSequenceWithSummableTwoLoopSteps4D` |
| `iterate_carrierTwoLoopStep_pos`, `add_mul_le_iterate_carrierTwoLoopStep`, `coldSequence_of_cold_orbit_of_pos`, `groundedGap_of_coldSequence_and_reduced_forms`, `SignProductsAlongColdTwoLoopSchedules`, `FourPointFloorAlongColdTwoLoopSchedules`, `TestFreeMidpointAlongColdTwoLoopSchedules`, `WilsonTwoPointMatchAlongColdTwoLoopSchedules` | `FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D` |
| `GroundedYangMills4D` | `ClayMillenniumSpec4D` |
| `slice4`, `kernel_box_facts` | `SwapDefectTraceRung4D` |
| `polyAxis0Defect`, `tendsto_polyAxis0Defect` | `LatticeGaugeModel4D` |
| `oneLoop_spin_orbital_balance`, `UVTwoLoopDyadicStep4D`, `exists_seq_of_step`, `exists_coldChain_of_unboundedCold_and_uvStep`, `coldSequence_of_unboundedCold_and_uvStep`, `ContinuumCorrelatorClauses4D`, `MillenniumColdRoute4D`, `coldSequence_of_millennium_route`, `millennium_master_assembly_4D`, `millennium_of_terminal_sparse_survivors_and_uv_step`, `millennium_of_uniform_cumulant_radius_and_uv_step`, `millennium_of_unboundedCold_and_uv_step`, `millennium_of_orbit_width_on_seed_interval` | `CurrentStateToMillennium4D` |
| `radialShellIntegral_4D`, `radialShellIntegral_ge_five`, `fiveD_shells_summable_and_tsum`, `u1_quartic_shift_telescopes`, `fourD_oneLoop_shift_exact`, `os_gap_upper_bound_of_surviving_correlation`, `centered_gaussian_ursell4_eq_zero`, `pathWeight`, `slabWeight`, `tailSwap`, `firstMeet_tailSwap`, `tailSwap_involutive`, `pathWeight_tailSwap`, `nonCoalWeight`, `slab_det_eq_nonCoal_diff`, `slab_det_le_of_nonCoal_share` | `RemainingPillarsProved4D` |
| `twoLoop_summable_to_explicit_schedule`, `sum_inv_le_three_sqrt`, `sub_log_one_add_bounds`, `summable_sqrt_div_sq`, `tendsto_of_summable_norm_sub`, `cold_of_replica_coalescence` | `HardPartsProved4D` |
| `section5Threshold`, `Section5RGPolymerStep4D`, `sum_rpow_neg_three_halves_le`, `coldChain_of_single_anchor_and_rgStep` | `TwoWallsToClayMillennium4D` |
| `coldSequence_of_anchor_and_rgStep`, `section5RGPolymerStep_of_step` | `TwoWallsToClayMillenniumAtTheWilsonComparison4D` |
| `abs_comparison_step_le_of_logTotal_step`, `coldSequence_of_anchor_and_logTotal_step` | `ComparisonStepFromTheLogarithmsOfTheTwoTotals4D` |
| `comparison_step_le_of_remainder`, `abs_comparison_step_le_of_remainder`, `comparison_step_le_of_remainder_of_sq`, `comparison_step_le_of_blockField_means`, `comparison_step_ge_of_blockField_means`, `abs_comparison_step_le_of_blockField_means`, `sq_mean_le_exp_mul_mean`, `mean_le_exp_mul_sq_mean` | `ComparisonStepFromTheMeansOfTheSteppedWeightOverTheBlockFields4D` |
| `integral_wilson_mul_decoration`, `comparison_step_le_of_decoration`, `comparison_step_le_of_polymerRem`, `abs_comparison_step_le_of_polymerRem` | `ComparisonStepFromThePolymerRemainderOfABlockKernel4D` |
| `pushWeight`, `integral_pushWeight`, `coarseBoltzmann4D_nonneg`, `comparison_step_le_of_common_kernel`, `abs_comparison_step_le_of_common_kernel` | `ComparisonStepAfterACommonBlockKernel4D` |
| `compKer`, `continuous_pushWeight`, `compKer_nonneg`, `integral_compKer`, `continuous_compKer`, `pushWeight_compKer`, `coarseBoltzmann4D_compKer`, `pushWeight_le_mul_pushWeight`, `mul_pushWeight_le_pushWeight`, `bounds_of_pushWeight_of_ratio`, `bounds_of_the_coarse_weights_of_compKer`, `ratio_bounds_of_compKer` | `BoundsOfTheRatioOfTheCoarseWeightsUnderAFurtherCommonKernel4D` |
| `sq_mean_le_of_cutoffs`, `exp_cutoff_constant`, `comparison_step_le_of_cutoffs`, `comparison_step_le_of_common_kernel_of_cutoffs` | `ComparisonStepWithCutOffsOfTheCoarseConfigurations4D` |
| `sq_ratio_le_of_doubling`, `pushWeight_nonneg`, `comparison_step_le_of_doubling_of_each_lattice` | `ComparisonStepFromTheDoublingOfEachLatticeAndTheRangeOfTheRatio4D` |
| `decoration_pullback_mul_sq`, `decoration_sq_le_of_coarse_sq_le`, `comparison_step_le_of_coarse_doubling_at_pullbacks`, `comparison_step_le_of_doubling_at_pullbacks` | `ComparisonStepAtPulledBackConfigurations4D` |
| `log_le_log_add_div_sub_one`, `integral_mul_log_le`, `mul_log_le_integral_mul_mul_log`, `two_mul_log_mean_sub_log_mean_le`, `comparison_step_le_of_means_of_log`, `comparison_step_le_of_means_of_log_decoration`, `comparison_step_le_of_means_of_log_of_common_kernel` | `ComparisonStepFromTheMeansOfTheLogarithmOfTheRatio4D` |
| `energyCut`, `one_sub_mul_integral_le_integral_energyCut`, `integral_le_mul_integral_energyCut`, `ymExpect4D_le_log_div_of_exp_moment`, `totalDeficit`, `integral_totalDeficit_mul_wilson_le`, `wilson_energyCut_part`, `simple_wilson_energyCut_part`, `comparison_step_le_of_energy_cutoffs`, `expCut`, `one_sub_mul_integral_le_integral_expCut`, `one_sub_sum_le_prod_of_mem`, `one_sub_sum_mul_integral_le_integral_prod`, `classDeficit`, `integral_exp_classDeficit_mul_wilson_le`, `wilson_class_expCut_part`, `wilson_classes_expCut_part` | `EnergyCutOffPartsOfTheComparisonStepFromTheLargeFieldBound4D` |
| `integral_mul_coarseBoltzmann4D`, `coarse_expCut_part`, `comparison_step_le_of_coarse_expCut` | `CutOffPartOfTheBlockedWeightFromTheConditionalMomentOfTheKernel4D` |
| `relDeficit`, `linkDeficit`, `linkMoment`, `deficit_plaquette_mul_le`, `relDeficit_nonneg`, `plaqVal_deficit_le_of_relDeficit`, `sum_class_links_le`, `classDeficit_le_of_relDeficit`, `integral_softLinkKer_mul_exp_deficit`, `linkMoment_eq`, `one_le_linkMoment`, `integral_softBlockKer_mul_exp_relDeficit`, `integral_softBlockKer_mul_exp_classDeficit_le`, `coarse_class_expCut_part`, `carrier_le_one`, `carrier_deficit_mul_le`, `carrier_integral_softBlockKer_mul_exp_classDeficit_le`, `carrier_coarse_class_expCut_part` | `ConditionalMomentOfTheSoftBlockKernelOnAClassOfSquares4D` |
| `pathLoop_eq`, `deficit_pathLoop_le`, `dblSite4D_shift_shift`, `val_dblSite4D`, `dblSite4D_injective`, `dblShift`, `deficit_plaqVal_pathBlockConf_le`, `classDeficit_pathBlockConf_le`, `integral_exp_classDeficit_dblShift_mul_wilson_le`, `integral_exp_le_of_four`, `integral_exp_classDeficit_pathBlockConf_mul_wilson_le`, `pathBlock_coarse_expCut_part`, `pathBlock_coarse_classes_expCut_part`, `carrier_pathBlock_coarse_expCut_part` | `SquaresOfThePathBlockMapAndTheCutOffPartOfTheBlockedLattice4D` |
| `fineSquares`, `towerSquares`, `towerKer`, `towerConst`, `card_fineSquares`, `fineSquares_val_mod_two`, `classDeficit_fineSquares`, `classDeficit_pathBlockConf_le_fineSquares`, `integral_softBlockKer_pathBlockConf_mul_exp_classDeficit_le`, `integral_compKer_mul_le`, `card_towerSquares`, `continuous_towerKer`, `towerKer_nonneg`, `integral_towerKer`, `towerConst_nonneg`, `integral_towerKer_mul_exp_classDeficit_le`, `tower_coarse_class_expCut_part`, `tower_coarse_classes_expCut_part` | `ConditionalMomentThroughATowerOfPathBlockKernels4D` |
| `integral_mul_le_of_le_add`, `sub_le_integral_mul_of_sub_le`, `comparison_step_le_of_relative_bounds_of_ratio`, `comparison_step_le_of_relative_bounds`, `comparison_step_le_of_relative_bounds_of_bounded_energies`, `comparison_step_le_of_one_bulk_constant`, `comparison_step_le_of_relative_bounds_of_decoration` | `StepOfTheComparisonFromRelativeBoundsOfTheTwoCoarseWeightsAndTwoMeans4D` |
| `integral_le_exp_mul_integral_exp_mul`, `exp_mean_mul_integral_le_integral`, `comparison_step_eq`, `comparison_step_le_of_log_mean_sub_mean_of_log`, `comparison_step_ge_of_mean_of_log_sub_log_mean`, `comparison_step_le_of_weight_bounds`, `totals_of_common_kernel`, `comparison_step_eq_of_common_kernel`, `comparison_step_le_of_log_mean_of_common_kernel`, `comparison_step_ge_of_log_mean_of_common_kernel`, `comparison_step_eq_of_decoration`, `comparison_step_le_of_relative_bounds_and_exp_moment`, `comparison_step_le_of_one_bulk_constant_and_exp_moment` | `IdentityOfTheStepOfTheComparisonAndItsOneSidedFormsAtTheSideN4D` |
| `ymExpect4D_decoration`, `swapDefect4D_decoration_eq`, `swapDefect4D_le_iff_decoration_means` | `CovariantSoftBlockStep4D` |
| `simple_gap_along_lastCold_and_tendsto_of_relative_bounds` | `GapAlongTheLastColdCouplingsFromTwoBoundsOfTheCoarseWeightsAtAColderCoupling4D` |
| `simple_gap_along_lastCold_and_tendsto_of_log_mean_at_a_depth`, `simple_gap_along_lastCold_and_tendsto_of_relative_bounds_at_a_depth`, `log_mean_loss_le_of_further_common_kernels`, `log_mean_exp_centred_le` | `GapFromTheOneSidedFormsAtADepthAndTheFallOfTheirLossWithTheDepth4D` |
| `mean_le_real`, `shift_real`, `transpose_mul_self_pow_succ`, `trace_transpose_mul_self_pow`, `trace_gram_mul_pow_succ`, `transpose_pow_mul_mul_pow_mul`, `trace_transpose_mul_self_nonneg`, `trace_gram_mul_pow_le`, `trace_gram_mul_pow_nonneg`, `exists_transpose_mul_self_of_posSemidef`, `trace_mul_pow_le_of_posSemidef`, `trace_mul_pow_nonneg_of_posSemidef`, `trace_pow_double_le_sq`, `trace_mul_pow_even_le_of_posSemidef`, `abs_trace_shift_le`, `insGram_const_sub`, `polyExpect_slice_eq_trace`, `poly_slice_mean_le`, `poly_slice_shift_abs_le`, `tendsto_trace_sq_div_trace_double`, `wilson_slice_mean_le_exp_mul`, `wilson_slice_shift_abs_le`, `swapDefect_slice_mean_le_exp_mul`, `swapDefect_slice_shift_abs_le`, `wilson_slice_family_shift_abs_le`, `swapDefect_slice_family_shift_abs_le` | `LinearShiftOfTheMeanOfASliceFunctionBetweenTheHalfAndTheFullBox4D` |
| `sum_sq_le_sq_sum`, `excited_weight_scalar`, `shift_reverse_real`, `pow_of_spectral`, `exists_spectral_weights`, `trace_mul_mul_pow_pred`, `trace_shift_reverse_le`, `trace_gramSlice_pow_pos`, `stepSlice_nonneg`, `layerDiag_posSemidef`, `stepMat_oneStep_inr`, `stepMat_oneStep_inl`, `poly_step_shift_reverse_le`, `poly_step_mean_le`, `layerTerm`, `layerMean`, `layerMean_eq_meanE`, `layerTerm_nonneg_and_le`, `layerMean_nonneg`, `layerMean_le`, `wilson_layerTerm_shift_le`, `wilson_layerTerm_le_exp_mul`, `wilson_layerMean_shift_le`, `wilson_layerMean_le_exp_mul`, `mul_meanAction_shift_eq`, `mul_slope_le_of_quarter`, `neg_le_mul_slope_of_half`, `defectSlope_eq_meanAction_shift`, `defectSlope_le_of_quarter_box`, `neg_le_defectSlope_of_half_box`, `tiltSlope_zero_shift_le_of_quarter_box` | `ShiftOfTheMeanOfALayerOfPlaquettesAndTheSlopeOfTheComparison4D` |
| `q0_4d_le_mul`, `abs_div_sub_div_le`, `sum_diag_eq`, `abs_excited_le`, `abs_frame_mean_sub_le`, `mean_shift_of_frame`, `mean_shift_block`, `pairAt`, `continuous_pairAt`, `abs_pairAt_le`, `abs_pairAt_sub_le`, `slabFn_meanList_at`, `pairAt_tensorSum`, `integral_poly_pairAt`, `polyExpect_pairAt`, `poly_twoSlice_mean_shift`, `wilson_twoSlice_mean_shift`, `wilson_twoSliceFn_mean_shift`, `wilson_sliceFn_mean_shift`, `quarterBox_twoSliceFn_mean_shift`, `box_twoSliceFn_mean_shift`, `box_twoSliceFn_mean_shift_of_le`, `wilson_twoSliceFn_family_mean_shift`, `ymExpect4D_slab_eq_pairAt`, `wilson_slab_term_mean_shift` | `ShiftOfTheMeanOfAFunctionOfTwoSlicesBetweenTwoLongCircles4D` |
| `timeMap`, `timeMap_add_natCast`, `timeMap_self`, `inSeg_timeMap`, `inSeg_succ_timeMap`, `timeMap_timeMap`, `siteMap`, `siteMap_cons`, `siteMap_siteMap`, `siteMap_shift_succ`, `siteMap_shift_zero`, `linkMap`, `plaqMap`, `pullConfig`, `pullConfig_apply`, `continuous_pullConfig`, `slabInterior_linkMap`, `slabClosed_linkMap`, `slabClosed_of_slabInterior`, `inSeg_time_of_slabClosed`, `linkMap_linkMap`, `slabInterior_linkMap_iff`, `plaqMap_inl`, `plaqMap_inr`, `plaqReads_cases`, `plaqReads_plaqMap`, `plaqMap_plaqMap`, `holonomy_plaqMap_inl`, `holonomy_plaqMap_inr`, `holonomy_plaqMap`, `interiorEquiv`, `siteMap_shift_of_slabClosed`, `pullConfig_gaugeTransform4D`, `carried_local`, `carried_gauge`, `pullConfig_patchLinks_twoSliceConfig`, `slabTwoSliceFn_pullConfig`, `wilson_slabTerm_mean_shift`, `box_slabTerm_mean_shift_of_le`, `box_slabTerm_family_mean_shift_of_le` | `ShiftOfTheMeanOfATermOfASlabBetweenTwoLongCirclesWithTheSlabCarriedOver4D` |
| `lapSymbol`, `latticeCov`, `blockStep`, `softStep`, `fixedPointCov`, `sum_aliasWeight`, `abs_blockStep_le`, `abs_iterate_sub_iterate_le`, `alias_mean_bounds`, `blockStep_latticeCov_sub_bounds`, `abs_iterate_succ_latticeCov_sub_le`, `tendsto_iterate_latticeCov`, `abs_iterate_latticeCov_sub_fixedPointCov_le`, `abs_blockStep_iterate_latticeCov_sub_le`, `softStep_fixedPointCov`, `abs_iterate_sub_fixedPointCov_le`, `eq_fixedPointCov_of_fixed`, `lapSymbol_eq_zero_iff`, `block_averages_of_latLaplacian4` | `BlockAveragesOfTheLatticeLaplacianConvergeToTheFixedPointForm4D` |
| `lowCov`, `zoneFloor`, `blockLaplacian`, `fixedPointLaplacian`, `sinc_eq_cos_mul_sinc_half`, `two_div_pi_le_sinc`, `lowCov_le_blockStep_lowCov`, `lowCov_le_latticeCov`, `lowCov_le_iterate`, `lowCov_le_fixedPointCov`, `zoneFloor_le_lowCov`, `abs_inv_sub_inv_le`, `abs_blockLaplacian_succ_sub_le`, `abs_blockLaplacian_sub_fixedPointLaplacian_le`, `abs_blockLaplacian_sub_le_of_zone`, `block_laplacian_of_latLaplacian4` | `FloorOfTheBlockAveragedCovariancesAndTheBlockAveragedLaplacian4D` |
| `wave1_half`, `planeWave`, `blockSumL`, `prolongL`, `blockCov`, `prolongL_planeWave`, `blockSumL_planeWave`, `blockCov_planeWave`, `HasSymbolOn`, `hasSymbolOn_iterate`, `negLapL`, `negLapL_planeWave`, `hasSymbolOn_latticeCov_of_green`, `block_averages_of_a_green_operator` | `BlockAverageOfALatticeOperatorOnPlaneWaves4D` |
| `polymer_swapDefect_volume_free_and_perturbation_bound`, `swapDefect_spectral_deriv_identity_and_bound`, `naive_volume_free_cold_perturbation_false`, `coldSequence_of_iterated_rg_bulk_cancel_and_fixed_base` | `VolumeFreeComparisonPerturbationAndBulkCancellation4D` |
| `twoLoopSpacing`, `twoLoopOrbit_explicit_schedule`, `twoLoop_physical_length_converges`, `asympFreeModelDefect`, `existsColdOrbit_asymptotically_free_model` | `ColdBoxesAlongTheOrbitAtEverySize4D` |
| `coldSequence_of_powerTolerantStep`, `existsColdOrbit_of_powerTolerantStep`, `seq_le_of_powerTolerantStep`, `iterated_doubling_le`, `unboundedCold_of_coldAlongTheOrbit_of_comparison`, `doubly_exp_coldness_of_comparison`, `no_cold_orbit_of_terminal_hot`, `coldSequence_of_summableScalingViolation`, `exp_neg_two_mul_le_one_sub`, `exp_neg_two_sum_le_prod_one_sub`, `twoLoopOrbit_le_linear`, `capacity_le`, `window_side_le`, `window_rungs_finite` | `ColdOrbitOfTheWilsonComparison4D` |
| `SummableTwoLoopColdChain`, `UnifiedColdRoute4D`, `ColdOrbit`, `UnboundedColdSeq`, `UVColdTiltTwoLoopSandwich`, `LastColdTwoLoopStep`, `anchor_bounds`, `summableTwoLoopColdChain_of_anchor_and_sandwich`, `summableTwoLoopColdChain_of_unified_cold_route`, `length_tendsto_of_schedule`, `chain_length_tendsto`, `coldAlong_coldScale_tunedWithin_of_coldChain` | `FinishLineUnificationAndReduction4D` |
| `chain_of_eventual`, `coldSequence_of_chain`, `unifiedColdRoute_iff_exists_coldSequence`, `unifiedColdRoute_of_millennium_route`, `grounded_of_unifiedColdRoute_and_clauses` | `UnifiedColdRouteAtTheWilsonComparison4D` |
| the orbit: `orbit`, `reading`, `orbit_increases`, `finite_iff`, `cold_sequence_of_finite`, `orbit_or_uniform_failure`, `failed_step`, `response_eq_defectSlope`, `uniform_separation`, `seed_interval`, `widthTest`, `cold_sequence_of_width`, `exists_seed_interval_cold_sequence_of_width`, `exists_seed_interval_groundedGap_of_width`; the weight: `transfer`, `transfer_nonneg`, `gluing`, `poly_gluing`, `even_CS`, `overlap`, `overlap_fourth`, `product_error`, `projection_error`, `factorTest`, `poly_factor`, `wilson_factor`, `entropy`, `tangent`, `defect_le_entropy`, `productTest`, `wilson_product`, `hot_obstruction`, `badShare`, `pair_bound`, `poly_bound`, `cold_of_badShare`, `referenceTest`, `factor_of_reference_pair`, `factorTest_of_referenceTest`, `wilson_reference`, `sq_sub_le_of_share`, `reference_of_pointwise_share`, `referenceTest_of_pointwise_share`, `wilson_pointwise_share`, `sliceTest`, `step_of_sliceTest`, `sequence_of_sliceTests`, `sequence_of_referenceTests`, `grounded_of_sliceTests`; the control: `twoStep`, `twoTotal_eq`, `twoDefect`, `twoState_fixed`, `twoState_moving` | `ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D` |
| `half_drop`, `failure_contact` | `SignedTwoLoop` |
| `contact` | `SignedContact` |
| `cells`, `perSite` | `SignedArea` |
| `capacity`, `increment_abs`, `capacity_unbounded`, `uniform_window`, `cold_step_on_window` | `SignedWindow` |
| `charge`, `charge_nn`, `finiteCost`, `wall_iff`, `boundedStarts`, `wall_iff_boundedStarts` | `FiniteWilsonCost` |
| `localPlaqs`, `witnesses`, `witness_size`, `witness_count`, `sparse`, `sparse_iff`, `rough_meas`, `sparse_meas`, `escape`, `escape_nonneg`, `escape_le` | `SparseWilson4D` |
| `radius`, `local_count_paid`, `bound`, `bound_nn`, `bound_summable`, `cap`, `cap_spec`, `volume_paid`, `escape_dyadic`, `sparseZ`, `partition_eq`, `log_sparseZ` | `SparseWilson4D` |
| `comparison`, `swap_approx`, `grows`, `eventually_swap` | `SparseWilson4D` |
| `integral_slope`, `integrated_error`, `orbit_cost` | `SparseWilson4D` |
| `speed`, `speed_pos`, `path_bounds`, `sparseCharge`, `sparseStarts`, `uniform_tail`, `wall_iff_sparseStarts` | `SparseWilson4D` |
| `sparseMean`, `mean_bound`, `sparseVar`, `moments` | `SparseWilson4D` |
| `actionScale`, `scale_one`, `rate`, `responseBound`, `response_summable`, `slope`, `curvature`, `action_moments`, `signed_le`, `simultaneous_response` | `SparseWilson4D` |
| `step_upper`, `sparse_contact` | `SparseWilson4D` |
| `orbit_obstruction` | `SparseWilson4D` |
| `replicaMoment`, `gain`, `eolj_split`, `replica_lower`, `secondDiff`, `fourthDiff`, `momentGain`, `raw`, `replica_two`, `replica_four`, `gain_lower`, `node`, `lower`, `upper`, `mesh_tel`, `mesh_encloses`, `mesh_width`, `mesh_abs`, `subdivisions`, `subdivisions_le`, `fibreLog`, `moment`, `amplitude`, `fibre_lower`, `fibre_upper`, `sparse_encloses`, `sparse_fibre`, `dress`, `shift`, `rem_as_log`, `shift_eq_signed_response`, `signedLow`, `signedHigh`, `signed_muv6f`, `fixed_escape`, `eventually_fixed_escape`, `increment_range`, `shiftError`, `shiftError_summable`, `count`, `estimate`, `eventual_muv6f`, `orbit_muv6f`, `pathLog`, `pathMoment`, `path_forward`, `path_backward`, `path_mesh`, `path_variance_gain`, `frozen`, `sparseMoments`, `moments_are_integrals`, `frozen_partition`, `frozen_cost`, `frozen_box`, `directLow`, `directHigh`, `signed_muv7`, `directEstimate`, `eventual_direct`, `eventual_cold_step`, `eventual_last_cold`, `doubledEstimate`, `eventual_doubled`, `orbit_doubled`, `eolj2d_ceiling`, `replica_sq_le_four`, `gain_ceiling`, `gain_zero_of_variance` | `SparseWilsonResponse4D` |
| `turn`, `ratio`, `test`, `ratio_mean`, `test_pair`, `action_turn`, `symmetric_turn`, `doubled_bound`, `ratio_sq_mean`, `test_sq_mean`, `nearby_card`, `test_product_far`, `total_second`, `action_total_pair`, `variance_lower_of_mean`, `variance_lower`, `tangent_separation`, `su2_tangent_separation` | `SU2WilsonVariance4D` |
| `twoLoopOrbitOf_eq_twoLoopOrbit`, `twoLoopOrbit_of_twoLoopOrbit`, `twoLoopOrbit_mul_log_le`, `caswellJonesDyadicIncrement_nonneg_of_pos`, `twoLoopOrbit_succ_eq_add_increment`, `coldRoute_of_cold_rung_and_moment_tests`, `moment_test_of_rise`, `rise_le_of_slope_le`, `moment_test_of_slope_le`, `coldRoute_of_cold_rung_and_slope_bounds` | `ColdOrbitFromTheMomentTestsAndTheSlopeFormOfTheTest4D` |
| `MultiscaleUVRGStep4D`, `geom_contraction_uniform_bound`, `geom_contraction_tendsto_zero`, `multiscale_uv_rg_inductive_contraction`, `multiscale_uv_rg_and_cold_anchor_imply_clay_standard_4D`, `length_tendsto_of_invSq_steps`, `section5_chain_reading_tendsto_zero_at_finite_length`, `section5_step_at_the_zero_function`, `asympFreeModel_refutes_section5_step`, `asympFreeModel_wall1_holds_and_section5_fails`, `asympFreeModel_admits_no_multiscaleUVRGStep`, `clayStandard_of_root1368_nonempty`, `TiltZeroSlopeBound`, `swapDefect4D_le_of_tiltZeroSlopeBound`, `swapDefect4D_step_between_of_tiltSlope_zero_and_tiltCurvature`, `tiltZeroSlopeBound_of_endpointSlope_and_curvature`, `tiltZeroSlopeBound_of_endpointSlopeAndCurvatureAtLastCold`, `tiltSlope_zero_nonpos_of_uvColdTiltSandwich`, `not_uvColdTiltSandwich_of_tiltSlope_zero_pos`, `TiltZeroSlopeRoute`, `oneSided_matching_of_tiltZeroSlopeBounds`, `matchingRoute_of_tiltZeroSlopeRoute`, `carrierTwoLoopStep_eq_add_caswellJonesDyadicIncrement`, `tiltSlope_zero_twoLoopStep_eq_sameCoupling_add_defectSlope_add_condFluctDress`, `sum_range_invSq_along_twoLoopOrbit_le`, `tiltZeroSlopeRoute_of_slopes_and_invSq_curvature`, `simple_tiltZeroSlopeRoute_of_bounds_along_orbit`, `groundedTheory_of_tiltZeroSlopeRoute`, `completeTheory_of_tiltZeroSlopeRoute`, `clayStatements4D_of_tiltZeroSlopeRoute_per_group` | `MultiscaleUVRGBlockPolymerEngine4D` |
| `ReducedFormsAtScheduleOnLargeTori`, `groundedGap_of_one_cold_twoLoop_schedule_and_reduced_forms`, `reducedFormsAtSchedule_of_along`, `ReducedFormsAtScheduleOnLargeTori.mono`, `simple_groundedGap_of_oneSided_matching_and_reduced_forms`, `sun_groundedGap_of_oneSided_matching_and_reduced_forms` | `FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D` |
| `groundedTheory_of_one_cold_box_and_sandwich` | `OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D` |
| `hasDerivAt_tiltSlope_eq_two_expVar_sub_expVar`, `stapledStep_and_reverse_of_bulkCancelled_tiltCurvature`, `compactWindowColdTiltFreeLanding_of_bulkCancelled_slack90`, `lastColdOf_double_twoLoop_sandwich_of_endpoint_defects`, `simplyConnected_twoStage_endpoint_unboundedCold_hasymp_and_clayComplete4D`, `casimir_mismatch_refutes_twoLoop_invSq_steps_and_uvColdTiltSandwich` | `BulkCancelledTiltCurvatureAndEndpointTwoStageWeld4D` |
| `simple_gap_along_lastCold_and_tendsto_of_tiltZeroSlopeBound_below`, `hasDerivAt_tiltPairSlope`, `logPairDefect_tilt_le_of_curvature` | `GapAlongTheLastColdCouplingsFromTheSlopeAtTiltZeroAndTheCurvatureOfTheTilt4D` |
| `lastColdOf_add_le_double_of_stapledStep`, `unboundedCold_of_forwardStepOnChain`, `unboundedCold_of_forwardStepAtLastCold_at_every_side`, `unboundedCold_of_one_cold_box_and_forward_clause`, `unboundedCold_of_endpointSlope_and_tiltCurvature_at_every_side` | `ForwardStepAtTheLastColdCouplingsGivesColdBoxesAtUnboundedCouplings4D` |
| `uvColdTiltTwoLoopSandwichAbove_of_firstWeight_and_singleBoxVar`, `freeLandingCarry_of_exactLandingCarry`, `simplyConnected_twoStage_freeLanding_unboundedCold_hasymp_and_clayComplete4D`, `all20_universalCover_freeLanding_unboundedCold_and_transmutation`, `twoPhaseCoexistenceDefect_at_bulk_eq_log_two_gt_bar80` | `FreeLandingColdCrossoverAndBulkCoexistenceFoil4D` |
| `trace_compress_mul_self_le`, `polyAxis0Defect_le_of_isometry`, `polyAxis0Defect_le_of_isometry_dominates`, `polyAxis0Defect_le_of_unit_wave_share` | `ComparisonOfABoxReadThroughAnIsometryOfItsWaveSpace4D` |
| `vorticity_force_identity`, `simple_defectSlope_eq_vorticity`, `hasDerivAt_defect_le_entropy_of_oneSided`, `unboundedCold_of_linear_vorticity_shift` | `KillingCurvatureAndHalfTimeEntropy4D` |
| `unboundedCold_of_oneSidedRates_at_lastCold`, `unboundedCold_iff_oneSidedRates_at_lastCold` | `OneSidedRayleighRatesUnboundedCold4D` |
| `gramSlice_global_affine_oneSidedRate`, `unboundedCold_iff_lowWindowOneSidedRates_at_lastCold`, `oneColdBox_S2_of_lowWindowOneSidedRates_at_lastCold` | `GramSliceGlobalAffineRateAndLowWindowUnboundedCold4D` |
| `unboundedCold_of_coldUVCone_and_betaStar_crossover`, `unboundedCold_of_coldUVCone_and_band_cold` | `ColdStepContractReading4D` |
| `lastColdOf_double_sub_mem_of_sandwich`, `lastColdOf_lt_threshold_of_double_step_gt`, `lastColdOf_lt_threshold_of_double_step_lt`, `not_cold_at_or_above_threshold_of_double_step_gt`, `sandwich_window_numbers_of_cR_eq_four`, `su2_lastColdOf_lt_threshold_of_double_step_ge_quarter`, `su2_lastColdOf_lt_threshold_of_two_readings`, `su2_lastColdOf_lt_threshold_of_double_step_le_sixteenth` | `TwoLoopSandwichIncrementWindowAndThresholdAboveALargeStep4D` |
| `uniform_upper`, `uniform_signed`, `uniform_matching` | `SignedUniform` |
| `cost_per_volume_zero`, `uniform_bulk_cancellation`, `signed_of_size` | `SignedDensity` |
| `clay_norm_gap_iff_quad_gap`, `clay_vacuum_unique_and_ergodic_of_mass_gap`, `clay_excited_gap_upper_bound`, `continuum_mass_gap_of_lattice_cold_ladder`, `continuum_so4_invariance_of_dim6_suppression`, `continuum_nongaussian_of_uniform_ursell4_floor`, `uv_cold_chain_of_balaban_transfer`, `not_unboundedCold_iff_exists_terminal_hot`, `unboundedCold_of_crossover` | `FinalCurrentStateToClayStandard4D` |
| `damp_zero`, `damp_add`, `damp_symm`, `damp_norm_le`, `limitDataOnComplex`, `continuumLimitPart`, `assembly_of_crossover_and_uv_step`, `clayStandard_nonempty`, `transfer_chain_tends_to_zero` | `AssemblyLimitDataOnTheComplexNumbers4D` |
| `coldOrbit_of_power_tolerant_step`, `coldChain_of_section5_anchor`, `coldChain_of_wall1`, `wall1_gives_coldChain_and_physical_length`, `os_contraction_of_symm_bounded`, `tendsto_rgLimit_of_dyadic_step`, `so4_invariance_of_rgLimit_dim6`, `excited_state_of_lattice_short_distance_floor`, `nongaussian_of_short_distance_ursell_expansion`, `two_walls_imply_clay_standard_yang_mills_4D`, `kill_switch_terminal_hot_refutes_wall1`, `kill_switch_gaussian_refutes_wall2` | `TwoWallsToClayStandard4D` |
| `wall1_iff_unifiedColdRoute`, `wall1_iff_exists_coldSequence`, `wall1_of_coldAlongTheOrbit`, `wall1_of_summableScalingViolation`, `not_wall1_of_terminal_hot`, `grounded_of_wall1_and_clauses` | `TwoWallsAtTheWilsonComparison4D` |

---

## 7. The continuum field, short-distance reductions, and Osterwalder–Schrader reconstruction

Section 6 carried the cold sequence of the dial to a cold faithful two-loop schedule and handed
that schedule to four statements on the readings of the local field. This section develops the
unconditional bare-Wilson machinery behind those four statements and the full
Osterwalder–Schrader reconstruction from off-diagonal Euclidean functionals to relativistic
Wightman quantum field theory. It proves linear-`k!` bare-Wilson moments, thick-annulus
Markov factorisation, the curved Duhamel collar-shell identity and the exact four-pyramid
cumulant identity (7.1); unconditional good-event excision on `spanningCutSetGoodEvent4D`,
dimension-free Hanson–Wright quadratic Laplace MGF bounds and the depth-free sign-pure
rung-moment reduction of the third statement (7.2); hyperoctahedral `384`-element isotropy,
Brillouin-zone `O(4)` dispersion, Weyl `7/11` anisotropy contraction and the test-free
midpoint reduction of the fifth statement (7.3); first-principles derivation of the cube-field
asymptotic-freedom constant `cAFCube = 48 N_g / (121 d² c_R⁴)`, elimination of the variance
floor by off-diagonal two-point matching, planar-square `16`-cycle kurtosis and the reduction
of the fourth and sixth statements to Wilson's own correlators (7.4); and complete
Osterwalder–Schrader reconstruction to Wightman distributions, global `SO⁺(1,3) ⋉ ℝ⁴`
unitary Poincaré action, forward-tube holomorphy, locality, spectral gap and positive-time
assembly (7.5). Every statement printed with a Lean name is a theorem of the library: proven,
and checked by the kernel. Section 7.7 lists the modules.

### 7.1 Bare-Wilson moments, thick-annulus localisation, curved Duhamel collar, and four-pyramid cumulants

Let `(G, L)` be a compact connected simple Lie group with faithful carrier `F` of dimension
`d`, and let `plaqCubeCellField` be the gauge-invariant `24`-face hypercube cell field.

**Proven** (`bareWilson_plaqDeficit_shifted_mgf_and_moments_le`,
`bareWilson_finsetPlaqDeficit_sum_moment_le`,
`bareWilson_plaqCubeCell_and_centered_subexp_moments_le`,
`bareWilson_boxAxialGauge_link_subexp_moments_le`,
`su2_large_beta_subexp_decay_vs_unrescaled_16m_foils`). On every box of four even sides and
every `β ≥ 1`, with no hypothesis on Wilson's weight, each of the bounds (i) and (ii) holds
with a constant `A_G ≥ 1` of the group that depends neither on the box, nor on `β`, nor on
the square, nor on the order (each statement with its own constant). Write
`D_p = d − s(U_p)` for the deficit of a square and `δ_cut(β) = A_G (1 + log β) / β`.
(i) `⟨ exp( β · max(0, D_p − δ_cut(β)) ) ⟩ ≤ 2` and `⟨ D_p ⟩ ≤ (A_G (1 + log β) + 2) / β`;
(ii) `⟨ D_p^k ⟩ ≤ 3 · ( 2 δ_cut(β) )^k · k!` for every order `k ≥ 0`; for a finite set `S` of
squares and `k ≥ 1`, `⟨ (Σ_{p ∈ S} D_p)^k ⟩ ≤ 3 · ( |S| · 2 δ_cut(β) )^k · k!`; for the cell
field `φ` (`plaqCubeCellField`) at a position and `k ≥ 1`,
`⟨ |1 − φ|^k ⟩ ≤ 3 · ( 2 δ_cut(β) / d )^k · k!` and
`⟨ |φ − ⟨φ⟩|^k ⟩ ≤ 6 · ( 2 δ_cut(β) / d )^k · k!`; and on the cubic box of the side `2m`, for a
step whose position lies within `R` steps of a corner in every knob, `R + 1 < 2m`, with its
coupler read in the axial gauge of that box, `n` the number of the squares of that box and
`k ≥ 1`: the `k`-th moment of the deficit of that coupler is at most
`3 · ( 3 R n · 2 δ_cut(β) )^k · k!`, and the `k`-th moment of the sum of the squared moduli
of the entries of its matrix less the unit matrix is at most
`3 · ( 6 R n · 2 δ_cut(β) )^k · k!`;
(iii) for `A > 0` and `k ≥ 1`, `(A (1 + log β) / β)^k · k!` tends to `0` as `β → ∞`, while
`canonicalCubeScale` of the two-loop spacing times `(1 + log β_m) / β_m` tends to infinity
along `β_m = max(1, β₀ + c₁ m)`, for `c₁ > 0` and `β₀ ≥ 0`.

**Proven** (`ymExpect4D_disjoint_balls_prod_eq`,
`ymExpect4D_centred_prod_eq_annulusCondCentred_prod`,
`abs_ymExpect4D_centred_prod_le_annulus_moment`,
`hoffB_linear_factorial_implies_sq_factorial`,
`localized_composite_op_dim4_pushforward`,
`foil1_u1_dim2_curvature_vs_simple_dim4_selection`). Because the Wilson wave reads squares
locally (1.12), on a cubic box with a continuous weight on the squares: for continuous
functions that read the links of balls about positions whose mutual distances are at least
the sum of the two radii plus `3`, the mean inside `ymExpect4D` of the product of the functions
is the mean of the product of their conditional expectations `ballCondExpect`; for positions
at mutual distances of at least `4R + 3`, `R ≥ 1`, the mean of a product of centred
observables that read the links within `r_loc ≤ R` of their positions is the mean of the
product of their centred thick-annulus expectations `annulusCondCentred` of the radius `R`,
and for one shift-covariant observable at `k ≥ 1` such positions its absolute value is at
most the mean of the `k`-th power of the absolute value of `annulusCondCentred` at one
position. A bound `C₀^k k! (1 + δ^{−(4k+3)})` is a bound `C₀^k (k!)² (1 + δ^{−(4k+3)})`, the
form of the off-diagonal shell bound `hoffB`. For every compact connected simple Lie group the
derived algebra of the tangent algebra of the carrier's range is the whole of it, and every
real-linear functional of the matrices that is invariant under conjugation by the range
vanishes on that tangent algebra, whereas on the `1 × 1` unitary matrices a
conjugation-invariant real-linear functional takes the value `1` at an anti-Hermitian matrix;
and the cube scale to the power `k` times the spacing to the power `4k` is the Killing ratio
to the power `−k`.

**Proven** (`collarBoundaryPlaqs_shell_and_card_cubic_le`,
`ballCondExpect_sub_eq_intervalIntegral_collarCov`,
`faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay`,
`duhamelGibbs_const_zero_cov_and_two_point_pos_cov_foils`). Inside a ball of radius `R`, the
collar boundary contains at most `768 (R + 2)³` squares; for a continuous observable that
reads the links within one step of the centre, `R ≥ 1`, and any two exterior boundary
configurations, the
difference of `ballCondExpect` equals the exact `[0, 1]` Duhamel integral of single-square
collar covariances (`ballCondExpect_sub_eq_intervalIntegral_collarCov`). Where, along a
schedule of boxes, those collar covariances of the cell field are at most
`C_dip c_R / (R + j + 2)⁷` for boundary configurations in measurable events whose complements
have weights of at most `C_lf e^{−κ R}`, there follow the bound `hann_uv` of the annulus
expectation on those events, linear-`k!` bounds of its moments, and the off-diagonal shell
bound `hoffB` (`faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay`).

**Proven** (`connSiteCumulant4_eq_jointTrajCumulant4_pyrCondExpect`,
`jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le`,
`pyrCondExpect_sub_eq_intervalIntegral_collarCov`,
`faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box`,
`hasDerivAt_expCov_tilt`, `hasDerivAt_expCum3_tilt`,
`connSiteCumulant4_eq_expCum4`, `hasDerivAt_expCum3_dial_connSiteCumulant4`,
`ymExpect4D_eq_ladderMean_pinnedBlock`, `cum4Of_fine_sub_cum4Of_pinnedBlock`,
`connSiteCumulant4_eq_cum4Of`). On any iterated stapled ladder, for a continuous field that
reads the links within one step of its position and four positions whose coarse projections
lie at mutual distances of at least `2R + 3`, `R ≥ 1`, the connected four-site
cumulant `connSiteCumulant4` on `ymExpect4D` equals identically the four-pyramid
conditional expectation cumulant `jointTrajCumulant4` (zero error); the pyramid conditional
expectation carries its own exact Duhamel collar identity; and the cumulants obey the exact
dial-tilt derivative identities and telescope through any ladder of pinned block rungs.

### 7.2 Good-event excision on the spanning cut-set and depth-free sign-pure rung-moment products

**Proven** (`brillinger_law_of_total_cumulant2_and_cumulant4`,
`ymExpect4D_goodEvent_excision_cov2_and_cumulant4`,
`exp_dyadic_beats_canonicalCubeScale_pow`,
`spanningCutSet_rescaled_cumulant4_excision_tendsto_zero`,
`ymExpect4D_goodEvent_excision_siteCorrSites_all_arity`,
`spanningCutSet_rescaled_siteCorrSites_excision_tendsto_zero`).
On `ymExpect4D` with a continuous weight on the squares, for a measurable good event whose
complement has probability at most `1/2`,
excising the complement changes the two-point covariance of a continuous site-covariant field
bounded by `1` by at most `24 · P(bad)` and its four-point cumulant by at most `768 · P(bad)`,
and every `k`-point site correlator of a continuous field bounded by `B ≥ 0` by at most
`4 B^k · P(bad)`. Along every sequence of settings that tends to infinity, paired with the
Peierls decay of 2.10 on `spanningCutSetGoodEvent4D`, the exponential bad-event tail beats
every polynomial power `Z_m^p` of `canonicalCubeScale` (`Z_m^p · P(bad) → 0` with zero
cold-box premise): for a faithful carrier, the four-point cumulant of the cell field times
`Z_m⁴` and every `k`-point correlator of the rescaled cube field change under the excision by
an error that tends to zero. Consequently, all three correlator clauses — the planar-square
cumulant box
(`faithfulUVBoxCumulant4_of_spanningCutSet_condBox`, `hUrs_uvWindow_of_spanningCutSet_condBox`),
the finite-mode `O(4)` midpoint convergence (`testFreeOffDiagMidpoint_of_spanningCutSet_finiteModeO4`,
`hmid_uvWindow_of_spanningCutSet_finiteModeO4`), and the log-subgrid two-loop two-point match
(`hmatch_uvWindow_of_spanningCutSet_logSubgrid`, `hcoarse_af_of_hmatch_uvWindow`,
`uvWindowSpanningCutSet_and_goodEvent_of_clauses`) — reduce cleanly to their restrictions
conditioned on `spanningCutSetGoodEvent4D`. Above threshold `2 d + 1`, the event is the
whole configuration space (`spanningCutSetGoodEvent4D_eq_univ`,
`condPlanarSquareBox_of_wilson_box`, `logSubgridTwoLoopCoarse_of_latticeTwoPointMatch`). At
zero coupling, `β = 0` refutes both the four-point Ursell floor and two-loop two-point
matching (`zero_beta_ursellCumulant4_eventually_zero_all_quadruples`,
`zero_beta_refutes_uvWindow_twoLoopLayer2A`,
`zero_beta_refutes_latticeTwoPointMatch_twoLoop`).

**Proven** (`gaussian_multidim_quadSum_centred_subexp_mgf_le`,
`anharmonic_smallCube_quadSum_multipole_mgf_le`,
`faithful_layer2A_of_collar_mgf_midpoint_symanzik_and_af`). On any finite-dimensional
Gaussian measure with coercive matrix `Q`, the centred quadratic sum obeys the dimension-free
Hanson–Wright Laplace bound
`E_Q[ exp( λ · |Σ_j (⟨ℓ_j, v⟩² − E_Q[⟨ℓ_j, v⟩²])| ) ] ≤ 10/3` for
`4 λ Σ_j quadFormMat Q⁻¹ (ℓ_j) ≤ 1`, transferring across anharmonic small-field collar weights
at multipole scaling `λ = (4 C_mp)⁻¹ R⁴`.

**Proven** (`two_le_trajCondExpect_exp_add_exp`,
`two_pow_mul_iterTowerExpect4D_le_of_prod_sum`,
`rungMomentMaxProductUVWindow_iff_rungProxies`,
`largeRadius_pyramid_bounds_of_rungMomentSignProducts`). For the third statement on the
fields: whereas the product over `J` rungs of the sum of the two conditional exponential
moments carries an artificial depth factor `2^J`, replacing the sum by the larger of the two
conditional moments (`RungMomentMaxProductUVWindowHyp`) is **logically equivalent** to the
rung-proxy statement with identical constants, and the two separate sign-pure products
`E[ χ · Π_j E[exp(± 2 a d_j) | off Q_{j+1}] ] ≤ M_W` (`RungMomentSignProductsUVWindowHyp`,
`a = (c_R C_ann₀)⁻¹ R⁴`) imply both large-radius pyramid bounds with no depth factor.

### 7.3 Hyperoctahedral isotropy, Brillouin dispersion, Weyl `7/11` contraction, and the test-free midpoint reduction

**Proven** (`siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq`,
`gridMidpointN_signedPerm4_equivariant_and_siteCorr_eq`,
`signedPerm4_polynomial_selection_rules_deg3_and_deg4`,
`midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot`). At every finite spacing, the
`384`-element hyperoctahedral symmetry `SignedPerm4` of 1.14 leaves `latticeSchwinger` and
cell-midpoint correlators identically invariant, annihilates every odd-degree tensor up to
degree `3`, and leaves only the single hypercubic quartic invariant `hypercubicQuartic4` at
degree `4`.

**Proven** (`lattice_fourier_symbol_o4_isotropy_and_brillouin_green_diff`,
`measurePreserving_cellReflectN`, `integral_cellIdx_mul_eq_midpoint_avg_and_o2_bound`,
`o4HaarIsoSchwinger_symanzik_of_midpoint_kernel`,
`no_cellIdx_step_o2_approx_of_twoPointRadialAF`,
`d_ne_four_green_not_harmonic_and_corner_shift_o1_foils`).
(i) The four-dimensional lattice Laplacian symbol `latLapSymbol4D a p = Σ_μ (2 sin(a p_μ/2)/a)²`
obeys `0 ≤ |p|² − latLapSymbol4D a p ≤ (a²/12)|p|⁴` everywhere and
`0 ≤ 1/latLapSymbol4D a p − 1/|p|² ≤ (π²/48) a²` uniformly on the Brillouin zone.
(ii) Piecewise cell-centre reflection `cellReflectN` preserves Lebesgue measure and cancels
all `4 k` first-order `O(a)` Taylor moments identically on smeared `latticeSchwinger`
(whereas corner evaluation leaves an `O(a)` bias `1/2 ≠ 0`, and `r⁻²` fails harmonicity in
every dimension `d ≠ 4`).

**Proven** (`hmid_tendsto_of_testFree_shellC2_kernel`,
`testFree_shellC2_kernel_implies_o4Haar_and_hrot`,
`invNormPow8_o4Invariant_and_contDiffAt_offDiagOpenShell`,
`su2_ymExpect4D_finiteRung_invariance_and_foils`). All test functions `F_s`, orthogonal
rotations `Q ∈ O(4)`, and global `C²` bounds eliminate completely from the rotational
restoration clause: `TestFreeOffDiagMidpointHyp` (discrete cell-midpoint convergence against
`O(4)`-invariant `C²` kernels on `offDiagOpenShell4D k (δ/2)`) implies `hmid_tendsto`,
convergence to `o4HaarIsoSchwinger`, and exact continuous `O(4)` invariance `hrot`.

**Proven** (`pythagorean_cell_moment_isotropy_L5_L13`,
`weyl_polarization_21x21_spectrum_and_seven_elevenths`,
`coprime_power_group_dense_in_pos_reals`, `isoCurvQuad4D_o4_invariant`,
`rot01_preserves_weyl_vs_perm_kills_weyl`, `weyl_seven_elevenths_contraction_tendsto_zero`,
`mesoSqrtOctave_weyl_and_spacing_tendsto_zero`,
`multiscale_weyl_telescoping_to_o4Haar_and_hrot`,
`su2_linkHaar4D_schwingerDyson_disjoint_vs_coincident_plaquette`,
`strictTimeOrdered_euclid_ward_of_sublinear_symDiffStress`,
`mtsr_cllc1_hso4_log_of_symanzik_covariant_kernel`,
`mtsr_mgfw3a_hrot_sc_of_symanzik_covariant_kernel`).
On the `21`-dimensional space of the symmetric products of the six plane components, four
projections of the traces `1`, `1`, `9` and `10` sum to the unit; the operator
`−(11/3) P_T − 6 P_W` on the last two has the trace `−93` and its square the trace `481`; and
with `A₀ = −11/3` the ratio `((−6) − A₀) / A₀` is `7/11`
(`weyl_polarization_21x21_spectrum_and_seven_elevenths`). The product of the step factors
`1 − (7/11)/(s + 1)` over the octaves `s < m` is at most `(1/(m+1))^{7/11}` and tends to `0`,
and so does the product over the octaves from the mesoscopic octave `⌊√m⌋` to `m`
(`weyl_seven_elevenths_contraction_tendsto_zero`,
`mesoSqrtOctave_weyl_and_spacing_tendsto_zero`). Where the correlators of the rescaled cube
field are bounded on the off-diagonal shells and obey the telescoping hypothesis of the
statement (at the cell midpoints they lie within a constant times that product, plus an error
that tends to zero, of values that lie within `C a²` plus an error that tends to zero of
`O(4)`-invariant kernels), the smeared lattice correlators converge to their `O(4)` averages
and the limit is `O(4)` invariant (`multiscale_weyl_telescoping_to_o4Haar_and_hrot`).
Pythagorean lattice cells
`L = 5, 13` satisfy exact fourth-moment isotropy; the exact `SU(2)` Schwinger–Dyson
identity distinguishes disjoint from coincident plaquettes; and under a Symanzik hypothesis
(covariant kernels that lie within `C a² (1 + |log a|)^p` of the mixed correlators on the
off-diagonal shells) the mixed correlators of the channels transform covariantly under
`SO(4)` in the limit (`mtsr_cllc1_hso4_log_of_symanzik_covariant_kernel`,
`mtsr_mgfw3a_hrot_sc_of_symanzik_covariant_kernel`).

### 7.4 First-principles `cAFCube`, planar-square `16`-cycle kurtosis, and Wilson's own correlators

**Proven** (`greenLaplace4D_derivs_harmonic_and_gluonCurvCov`,
`freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4`,
`plaqCubeCellField_rescaled_const_curv_o2_bound`,
`cAFCube_first_principles_1loop_and_2loop_derivation`,
`cAFCube_and_twoPointRadialAF_laws`, `twoPointRadialAF_window_lower_bound`,
`shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF`,
`faithful_hv_floor_of_offDiag_hLat_af`,
`hann_uv_of_subexp_mgf_and_largeField_event`,
`faithful_hoffB_of_subexp_annulus_and_largeField`,
`faithful_layer2A_bundle_of_three_uv_inputs`,
`offDiag_delta_lt_r_coincidence_and_cAFCube_foils`).
In four Euclidean dimensions, `greenLaplace4D z = 1/(4 π² |z|²)` is harmonic away from `0`;
antisymmetrising its negative Hessian gives the free gluon curvature covariance
`(1/(π² |z|⁴)) · wickTensor`, summing to `12 N_g / (π⁴ |z|⁸)` over `N_g` colours and the
six oriented planes. Combining this with the `O(a⁴)` Baker–Campbell–Hausdorff normalisation
of `plaqCubeCellField` and one- and two-loop asymptotic-freedom running cancels `π⁴`
identically to yield the exact rational constant

    cAFCube d c_R N_g  =  48 · N_g / ( 121 · d² · c_R⁴ )

(`= 9/7744` for fundamental `SU(2)`, `= 16/121` for adjoint `SO(3)`). Off-diagonal
(`4 δ ≤ r`) two-point asymptotic-freedom convergence `hLat_af` at `cAFCube` **alone**
discharges both the continuum asymptotic-freedom clause `ShortDistanceAsymptoticFreedomClause4D`
and the positive-time variance floor `hv_floor` via the aligned Schwartz packet
`afAlignedRefBump4D`, leaving zero independent variance-floor premise.

**Proven** (`freeOrderedCurvSqFourPoint_eq_ymFreeUrsell4_div_sixteen`,
`cAFCubeUrsell4Const_1loop_and_2loop_derivation`,
`maxwellSquare_ursell4_to_S2_sq_ratio_three_quarters_div_dim`,
`hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound`,
`su2_semicircle_haar_fourth_cumulant_eq_neg_one`,
`faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss`).
On the planar square quadruple, the `16`-cycle four-point Wick contraction yields the exact
kurtosis ratio `3 / (4 dim 𝔤)` (and `−1` for the `SU(2)` semicircle Haar law), while the
Collins–Duncan–Joglekar one-loop Jacobian cancellation pairs with the source-carrying pyramid
cumulant identity to give the `g_eff⁴` Ursell floor under the hypotheses of
`faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss`: a positive floor of the
effective coupling, two-loop remainders of at most `C_rem / β²` along the schedule, and the
descent bounds of that statement on the coarse boxes, eventually in the index.

**Proven** (`iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves`, `hcoarse_af_iff_bare_hLat_af`,
`hcoarse_af_of_moving_octave`, `faithful_cover_hUrsell4_lb_of_uv_pointwise_box`,
`coverSpanningCutSetLayer2AHyp_of_reduced_walls`, `hUrs_of_cubeFieldFourPointFloor`,
`cubeFieldFourPointFloor_of_condPlanarSquareBox`,
`named_statements_of_wilson_statements_along_cold_twoLoop`,
`hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid`,
`uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements`,
`ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch`,
`fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6`).
Iterated coarse-octave site correlators equal fine-lattice `siteCorr` identically across all
octaves (`iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves`), reducing `hcoarse_af` to a
moving-octave subgrid bound `MovingOctaveCoarseAFHyp` at `a_{s₁(r)} ≤ 2^(−q_uv) r`. The
fourth statement simplifies further to a bare positive pointwise floor `c ≤ Z_m⁴ · connSiteCumulant4`
on one real non-negative separated test quadruple (`CubeFieldFourPointFloorHyp`), naming no
conditioning event and no effective coupling, while the fourth and sixth named statements
follow directly from `WilsonPlanarSquareBox` and `WilsonTwoLoopTwoPointMatch` on Wilson's
own correlators. A sharp control constructs an over-cooled divergent schedule
(`fastCoolSchedule`) on which `S5` holds outright while both `S4` and `S6` fail,
confirming independence of the short-distance clauses.

**Proven** (`onePt_latticeMixedSiteCorr_and_schwinger_eq_origin`,
`onePt_schwinger_tube_and_vac_orthog_from_lattice`, `reflPair_cover_to_quotient_floor`,
`intrinsic_faithfulTwoLoop_hUrsell4_lb_of_iterStapled`). Torus translation reduces every
one-point `latticeMixedSiteCorr` and `latticeMixedSchwinger` identically to its expectation at
the origin; asymptotic one-point vanishing implies vanishing of the one-point mixed Schwinger
function, forward-tube kernel, boundary distribution, and vacuum inner product for every
Schwartz test; cover reflection-pair two-point positivity `≥ v₀ > 0` transfers directly to the
quotient at `≥ v₀ / 2` along the lattice sequence and `≥ v₀` in the continuum limit; and
iterated stapled-box cumulant floors establish the intrinsic simply-connected four-point Ursell
bound `hUrsell4_lb` directly without any auxiliary quotient group.

**Proven** (`hasDerivAt_duhamelDynCentered_prod_and_ftc`,
`duhamelDynTruncCovPair_anchor_eq_macroCov`, `frozenMean_twoPoint_offset_eq_sq`,
`hypercubic_B4_dim4_curvature_form_o4_isotropic`, `frobenius_sq_ortho_conj_invariant`,
`chiral_dual_pontryagin_violates_reflection_foil`, `dim6_cellAveraged_dyadic_contraction_le`,
`pureUV_dim6_anisotropy_tendsto_zero`, `cellAveraged_symanzik_cauchy_summable_bound`,
`thinLink_kline_linear_perimeter_diverges_foil`,
`pureUV_movingOctave_af_and_nonAbelian_ursell4_pos`,
`abelian_planarSquare_commutator_eq_one`, `selfDualSq_add_antiSelfDualSq`,
`selfDualSq_sub_antiSelfDualSq`, `two_pontryagin_abs_le`, `pontryagin_axisReflect`,
`selfDualSq_axisReflect`, `antiSelfDualSq_axisReflect`,
`twoHalvesDensity_reflection_invariant_iff`, `interpolatingDensity_eq`,
`interpolatingDensity_eq_sixSq`, `interpolatingDensity_ge`,
`interpolatingDensity_reflection_invariant_iff`).
(i) Along any dynamically centered Duhamel interpolation (`E_t[φ_t i] = 0` for every `t`), the
Leibniz subtraction cancels every disconnected one-site contact term identically and rewrites
every truncated covariance pair into macroscopically separated covariances whenever `2 ≤ n`
(`hasDerivAt_duhamelDynCentered_prod_and_ftc`, `duhamelDynTruncCovPair_anchor_eq_macroCov`),
while shifting two zero-mean observables by a frozen offset `Δμ` adds exactly `Δμ²`.
(ii) Every quadratic form of the plane components of an antisymmetric array in four
dimensions that is invariant under the reflections of the axes and under their permutations
is a multiple of `Σ F_{μν}²`, so it is `O(4)` invariant
(`hypercubic_B4_dim4_curvature_form_o4_isotropic`; zero dimension-4 hypercubic anisotropy).
A sequence of real coefficients that obeys the dyadic step
`|w(k+1)| ≤ (1/4)(1 + C₁/β_k) |w(k)| + C_mix/β_k²` at settings `β_k ≥ β_min ≥ max(1, C₁)`,
with `C_mix ≥ 0`, satisfies `|w(k)| ≤ |w(0)|/2^k + 2 C_mix/β_min²`, and coefficients under
that bound with bounded initial values tend to `0` where the number of steps and `β_min` tend
to infinity
(`dim6_cellAveraged_dyadic_contraction_le`, `pureUV_dim6_anisotropy_tendsto_zero`); a
sequence with `d(m) ≤ C_sym (1/4)^m (m+1)²` has the tails `Σ_{j<K} d(M+j) ≤ 8 C_sym (1/2)^M`
(contrasted against the linear growth of a perimeter); and for every compact connected simple
Lie group the one-loop squared coupling `1/(β₀ + s c)` of the octave `s ≥ 1`, with `c` the
one-loop step of a doubling and `β₀ ≥ 0`, is positive, strictly decreasing in `s` and tends
to `0`, and the planar-square four-point scale, the square of the Killing ratio over
`β² r¹⁶`, is positive for `β > 0` and `r > 0`.
(iii) Every 4D two-form decomposes into non-negative self-dual and anti-self-dual squares
(`selfDualSq_add_antiSelfDualSq`, `selfDualSq_sub_antiSelfDualSq`, `two_pontryagin_abs_le`);
any single axis reflection exchanges the two halves and reverses the Pontryagin density, so a
weighted density `a selfDualSq F + b antiSelfDualSq F` is reflection-invariant for all `F` if
and only if `a = b` (`twoHalvesDensity_reflection_invariant_iff`), and the one-parameter
interpolating density `interpolatingDensity ε g F` (with `interpolatingDensity_eq`,
`interpolatingDensity_eq_sixSq`, and `interpolatingDensity_ge`) is axis-reflection-invariant if
and only if `ε = g` (`interpolatingDensity_reflection_invariant_iff`).

**Proven** (`box`, `slope`, `slope_pos`, `rate`, `cutoff`, `retained`, `cost`, `cost_summable`,
`diagonal_escape`, `Z`, `scaled_cost`, `weighted_summable`, `scaled_cost_zero`, `fullTwo`,
`sparseTwo`, `fullFour`, `sparseFour`, `diagonal_excision`, `schedule_floor`, `testFloor`,
`cube_floor_iff`, `pairTest`, `sparsePair`, `pair_match_iff`, `wilson_match_iff`, `sourceRate`,
`sourceError`, `sparseMoment`, `fullMoment`, `sourceError_nonneg`, `sourceError_summable`,
`moment_excision`, `midpointTest`, `midpoint_iff`, `seats`, `witness_powerset`,
`escape_powerset`, `ballCap`, `weighted_escape`, `annulusIntegrand`, `annulus_integrand_bound`,
`annulusWeight`, `annulus_excision`).
The three statements on the event of few rough plaquettes. Along the diagonal sequence of
tori of the sides `2M 4^m` with the faithful schedule of two loops, call a field sparse when
every ball of the radius `⌊exp(εβ/384)⌋` holds fewer than a fixed number of plaquettes of
deficit at least `ε` (`retained`; the number is `cutoff`). From some `m` on, at every
coupling above the linear floor of the schedule, the Wilson probability of the complement is
at most `cost`, and `Zⁿ · cost` is summable and tends to zero for `n ≤ 4`, with `Z` the scale
of the cube field. Hence the two-point function and the connected four-point function of the
rescaled cube field differ from the conditional covariance and the conditional fourth
cumulant on the sparse event by at most `24 Z² cost` and `768 Z⁴ cost` at all sites, and the
moment of every order differs from the moment with its numerator restricted to the event by
the summable error `sourceError`, coincident sites included. Each of the three statements
`CubeFieldFourPointFloorHyp`, `WilsonTwoLoopTwoPointMatch` and `TestFreeOffDiagMidpointHyp`
on this sequence is therefore equivalent to the same statement read on the sparse event, with
the same test supports, weights, models, kernels and constants. For the annulus weight
`exp(c R⁴ |·|)` on the good event of the spanning cut-set, with a cap on the rough plaquettes
of a ball that grows with the ball (`ballCap`), the mean and the mean on the sparse event
differ by at most `(2M)⁴ exp(−pm)`, for every radius `R ≥ 1` and every `c ≥ 0`. The constant
of `cost` carries the factor `486` to the power `cutoff`; the equivalences use only that the
errors tend to zero along the sequence.

### 7.5 Osterwalder–Schrader reconstruction to Wightman quantum field theory

From any off-diagonal Euclidean Schwinger limit obeying `OffDiagLimitLaws` (linear growth,
translation and `O(4)` invariance, permutation symmetry, reflection positivity, and a
positive mass gap `Δ > 0`), the steps of the Osterwalder–Schrader II reconstruction [5, 6] to
relativistic Wightman quantum field theory are proved in the statements that follow, each with
the hypotheses its sentence names.

**Proven** (`offDiagLimitLaws_satisfies_os_linear_growth`,
`laplaceContinuation_holomorphic_and_continuous`,
`core_U_poincare_strong_continuous`, `core_wightmanFieldOp_covariant_domain`,
`fiberFourMomentumGen_stone_hermitian_cone_and_boost_weld`,
`osData_semigroup_gap_spectral_support`,
`hilbert_semigroup_to_positive_energy_spectral_gap`,
`core_equalTime_exponential_cluster`,
`real_mem_extendedTube_iff_isRealJostTuple`, `jost_pct_reversal_symmetry`,
`bhw_step1_jost_perm_symmetry_of_euclidean_perm`,
`bhw_step2_wightman_spacelike_locality`,
`bhw_two_point_spacelike_locality_of_complexLorentz`).
(i) Every off-diagonal limit satisfies OS linear growth; Laplace continuation is continuous on
the closed right half-plane and holomorphic on the open right half-plane.
(ii) The unitary Poincaré representation `U_poincare` on `ℝ⁴ ⋊ SO⁺(1,3)` is strongly
continuous; scalar Borchers field operators `core_wightmanFieldOp` are well-defined and
Poincaré-covariant on the dense Borchers domain, where fields of spacelike separated supports
commute. On a mass-shell fibre of the gap `Δ` the four momentum generators annihilate the
vacuum and are symmetric on the Stone domain, and their expectations `E`, `P₁`, `P₂`, `P₃` at a
vector `u` of that domain satisfy `0 ≤ E`, `Δ ‖u_⊥‖² ≤ E` and `P₁² + P₂² + P₃² ≤ E²`; a measure
on the momenta that gives no weight to a negative time component after any proper
orthochronous Lorentz transformation is carried by the closed forward light cone `V̄⁺`. For a
vector whose correlations off the vacuum under the semigroup and under the unitary time
translations are the Laplace and the Fourier transforms of one finite measure on `[0, ∞)`,
the semigroup bound `‖P_t ψ‖ ≤ e^(−Δ t) ‖ψ‖` on `Ω⊥` forces that measure to vanish on
`[0, Δ)`.
(iii) Spectral gap plus spacelike locality yields Fredenhagen equal-time exponential clustering
(`core_equalTime_exponential_cluster`).
(iv) Real Jost points characterise the real points of `ExtendedTubeSet`, yielding PCT
reversal, Bargmann–Hall–Wightman permutation symmetry and spacelike locality (at two points
from the invariance of the extension under the complex Lorentz group on `ExtendedTubeSet`, and
from holomorphic extension to `ExtendedTubeSet` at general `n`).

**Proven** (`tendsto_tubePairing_boundary`, `tubeBoundaryWightman_indep_eta`,
`tubeBoundaryWightman_shift`, `tubeBoundaryWightman_lorentz`,
`tubeFn_tilt_swap_eq_of_o4_and_perm`, `wightman_twoPoint_locality_of_tubePolyBound`,
`wightmanGNSPoincare_laws`, `gns_unitary_bridge_to_OSHilbertC`,
`wightman_unique_of_tube_boundary`, `core_gns_unitary_unique`).
For every holomorphic function on `ForwardTubeSet m` with polynomial inverse-cone-gap growth
`HasTubePolyBound`, Vladimirov integration by parts constructs the cone-direction-independent
tempered boundary Wightman distribution `tubeBoundaryWightman` and preserves translation
covariance. Where the Schwinger functional is invariant under `O(4)` and is the integral of the
tube function on the tests of positive time, the boundary distribution is Lorentz covariant
and has two-point spacelike locality, by a small `O(4)` complex-boost tilt without the extended
tube. For a family of distributions that is positive in the sense of Borchers and invariant
under translations and Lorentz transformations, the complete Borchers–GNS Hilbert space
`wightmanGNSHilbert` carries a unitary Poincaré action; it is canonically unitarily equivalent
to `OSHilbertC D` where a dense family of vectors of `OSHilbertC D` has the distributions as
its inner products; and any two cyclic representations of the family are unitarily equivalent.

**Proven** (`lorentz_forwardCone4D_image_eq`, `lorentzTubeAct_forwardTubeSet_image_eq`,
`ptFlipMat_proper_lorentz_yet_disjoint_cone`, `embedSO4Real_injective`,
`embedLorentzWick_injective`, `global_so13_tube_invariance_via_complexSO4`,
`borchersStarInvol_poincare_equivariant`, `global_poincare_unitary_bridge_OSHilbertC`).
Both `SO(4, ℝ)` and Wick-conjugated `SO⁺(1, 3)` embed injectively into `ComplexSO4`
(`SO(4, ℂ)`); for a holomorphic tube function that is invariant under the Wick-conjugated
`SO(4)`, this continues the Euclidean invariance to global `SO⁺(1, 3)` forward-tube invariance
(with `PT = −I₄` certified outside `SO⁺(1, 3)`); the Borchers star-involution is equivariant
under the Poincaré group; and for a family of distributions that is positive in the sense of
Borchers, invariant under translations and Lorentz transformations, and given by the inner
products of a dense family of vectors of `OSHilbertC D`, the group `SO⁺(1, 3) ⋉ ℝ⁴` acts
unitarily on `OSHilbertC D` with its group law.

**Proven** (`outsideOSData`, `outsideOSData_hasMassGap`, `schwinger_cluster`,
`outside_limit_with_exponential_clustering`, `outside_limit_with_mass_gap`,
`exists_sepSpan_near_of_flat`, `eq_on_flat_of_eq_on_separated`,
`outside_limits_are_fixed_by_the_lattice`). Any family of Schwinger functions satisfying the
Euclidean axioms with a time-axis gap `GapAlongTimeAxis S ℓ` defines an `OSData` with mass
gap `log 2 / (64 ℓ)` and exponential clustering on all positive-time tensors; and every flat
test is a seminorm limit of separated tensors, so the continuum limit on every flat test is
uniquely fixed by the lattice moments of separated families.

*Positive-time support of the OS bridge and the positive-time two-wall assembly.*

**Proven** (`unrestricted_bridge_impossible`, `no_unrestricted_target`, `no_wall2_of_wall1`,
`positiveTime_tests_separate`, `os_contraction_of_symm_bounded`,
`two_walls_imply_clay_millennium_yang_mills_4D`).
Asking the Osterwalder–Schrader time bridge `⟨osState f, P_t (osState g)⟩ = S₂(f ⊗ g_t)` on
all one-point Schwartz tests rather than tests supported at strictly positive times is
inconsistent with positive variance: translating `f_var` backward in time forces
`Re S₂(f_var_pair) ≤ ‖S₁(f_var)‖²` (`unrestricted_bridge_impossible`,
`no_unrestricted_target`). Restricting `osState` and the time bridge to
`positiveTimeTests` (`x₀ ≥ δ > 0`) resolves the obstruction cleanly: any symmetric
semigroup with bounded orbits is automatically a contraction (`os_contraction_of_symm_bounded`),
and discharging Wall 1 and Wall 2 on `positiveTimeTests` assembles
`ClayMillenniumYangMills4D` with `log(20/17)/ℓ_* ≤ Δ ≤ log(B_exc/ε_exc)/t₀`, protected by
nine sharp refutation controls (`kill_switch_terminal_hot_refutes_wall1`,
`kill_switch_abelian_refutes_gauge_data`, `kill_switch_finite_refutes_gauge_data`,
`kill_switch_fixed_torus_refutes_clay_target`, `kill_switch_wick_gaussian_refutes_clay_target`,
`kill_switch_free_proca_powerlaw_refutes_clay_target`,
`kill_switch_discontinuous_projection_refutes_strong_cont`,
`kill_switch_site_independent_refutes_grounded_origin`).

### 7.6 What Section 7 establishes

On the bare four-dimensional Wilson lattice, with no hypothesis beyond the carrier: plaquette
deficits, centred cube cell fields and contractible axial-gauge links carry volume-free
linear-`k!` moments at every `β ≥ 1`; conditional expectations obey exact disjoint-ball
Markov factorisation, exact `O(R³)` curved Duhamel collar identities, and exact zero-error
four-pyramid cumulant identities (7.1). Along settings that tend to infinity the weight of the
complement of `spanningCutSetGoodEvent4D`
vanishes faster than every polynomial power of `canonicalCubeScale` with no cold-box premise,
and the third statement reduces to two depth-free sign-pure rung-moment products (7.2). Finite
spacings carry exact `384`-element `SignedPerm4` invariance, `O(a²)` Brillouin dispersion
and cell-midpoint cancellation of all `O(a)` quadrature biases; the `21 × 21` Weyl identity
gives the ratio `7/11`, and the products of its step factors tend to zero; and rotational
restoration reduces to test-free
cell-midpoint convergence against `O(4)`-invariant `C²` kernels (7.3). First-principles
four-dimensional harmonic Green-function calculus derives `cAFCube = 48 N_g / (121 d² c_R⁴)`
and eliminates `hv_floor` directly from off-diagonal two-point matching, while the fourth
statement simplifies to a bare positive pointwise floor of Wilson's connected four-point
cumulant on one separated test quadruple (7.4). From any off-diagonal Schwinger limit obeying
the Euclidean axioms and a mass gap, Osterwalder–Schrader reconstruction produces the strongly
continuous unitary Poincaré group `ℝ⁴ ⋊ SO⁺(1, 3)`, forward-tube boundary Wightman
distributions, and Borchers field operators that commute at spacelike separation; for a vector
whose correlations have a spectral measure, that measure vanishes below the gap, and for two
vectors with spectral measures whose correlations agree under the reversal of time up to a
distance `r ≥ 1/Δ`, the inner product is at most the total mass of the measures times
`e^{−Δ r / 2}`; and positive-time test support is proved both necessary and sufficient for
consistency (7.5).

### 7.7 Where each name stands

| Names | Module of `LEAN/aperanton/Aperanton/` |
|---|---|
| `bareWilson_plaqDeficit_shifted_mgf_and_moments_le`, `bareWilson_finsetPlaqDeficit_sum_moment_le`, `bareWilson_plaqCubeCell_and_centered_subexp_moments_le`, `bareWilson_boxAxialGauge_link_subexp_moments_le`, `su2_large_beta_subexp_decay_vs_unrescaled_16m_foils` | `UVBareWilsonSubExpMoments4D` |
| `ballCondExpect`, `annulusCondCentred`, `uvAnnulusRadius`, `ymExpect4D_disjoint_balls_prod_eq`, `ymExpect4D_centred_prod_eq_annulusCondCentred_prod`, `abs_ymExpect4D_centred_prod_le_annulus_moment`, `hoffB_linear_factorial_implies_sq_factorial`, `localized_composite_op_dim4_pushforward`, `foil1_u1_dim2_curvature_vs_simple_dim4_selection` | `UVCompositeOperatorLocalization4D` |
| `collarBoundaryPlaqs_shell_and_card_cubic_le`, `ballCondExpect_sub_eq_intervalIntegral_collarCov`, `faithful_hann_and_hoffB_of_goodEvent_collar_cov_decay`, `duhamelGibbs_const_zero_cov_and_two_point_pos_cov_foils` | `UVCurvedDuhamelCollarAndContinuumAF4D` |
| `connSiteCumulant4_eq_jointTrajCumulant4_pyrCondExpect`, `jointTrajCumulant4_L4_transfer_and_L8_goodEvent_le`, `pyrCondExpect_sub_eq_intervalIntegral_collarCov`, `faithful_hUrsell4_lb_of_L8_goodEvent_and_coarse_box`, `freeOrderedCurvSqFourPoint_eq_ymFreeUrsell4_div_sixteen`, `cAFCubeUrsell4Const_1loop_and_2loop_derivation` | `UVCurvedPyramidAndBoxCumulant4D` |
| `hasDerivAt_expCov_tilt`, `hasDerivAt_expCum3_tilt`, `connSiteCumulant4_eq_expCum4`, `hasDerivAt_expCum3_dial_connSiteCumulant4` | `CumulantLadderOfDialsAndTheFourPointCumulant4D` |
| `ymExpect4D_eq_ladderMean_pinnedBlock`, `cum4Of_fine_sub_cum4Of_pinnedBlock`, `connSiteCumulant4_eq_cum4Of` | `FourPointCumulantThroughALadderOfRungs4D` |
| `brillinger_law_of_total_cumulant2_and_cumulant4`, `ymExpect4D_goodEvent_excision_cov2_and_cumulant4`, `exp_dyadic_beats_canonicalCubeScale_pow`, `maxwellSquare_ursell4_to_S2_sq_ratio_three_quarters_div_dim` | `UVBrillingerCumulantAndGoodEventAF4D` |
| `spanningCutSet_rescaled_cumulant4_excision_tendsto_zero`, `faithfulUVBoxCumulant4_of_spanningCutSet_condBox`, `hUrs_uvWindow_of_spanningCutSet_condBox`, `zero_beta_ursellCumulant4_eventually_zero_all_quadruples`, `zero_beta_refutes_uvWindow_twoLoopLayer2A` | `UVPlanarSquareGoodEventUrsellFloor4D` |
| `ymExpect4D_goodEvent_excision_siteCorrSites_all_arity`, `spanningCutSet_rescaled_siteCorrSites_excision_tendsto_zero`, `testFreeOffDiagMidpoint_of_spanningCutSet_finiteModeO4`, `hmid_uvWindow_of_spanningCutSet_finiteModeO4` | `UVMidpointO4KernelAndSymanzikRestoration4D` |
| `hmatch_uvWindow_of_spanningCutSet_logSubgrid`, `hcoarse_af_of_hmatch_uvWindow`, `uvWindowSpanningCutSet_and_goodEvent_of_clauses`, `zero_beta_refutes_latticeTwoPointMatch_twoLoop` | `UVLogSubgridTwoLoopTwoPointMatch4D` |
| `spanningCutSetGoodEvent4D_eq_univ`, `condPlanarSquareBox_of_wilson_box`, `logSubgridTwoLoopCoarse_of_latticeTwoPointMatch` | `GoodEventIsEverythingAboveTwiceTheCarrierDimension4D` |
| `two_le_trajCondExpect_exp_add_exp`, `two_pow_mul_iterTowerExpect4D_le_of_prod_sum`, `RungMomentMaxProductUVWindowHyp`, `rungMomentMaxProductUVWindow_iff_rungProxies`, `RungMomentSignProductsUVWindowHyp`, `largeRadius_pyramid_bounds_of_rungMomentSignProducts` | `LargerConditionalMomentProductIsTheRungProxiesAndTheSumFormDepthFactor4D` |
| `greenLaplace4D_derivs_harmonic_and_gluonCurvCov`, `freeOrderedCurvSqTwoPoint_eq_twelve_div_pi4`, `plaqCubeCellField_rescaled_const_curv_o2_bound`, `cAFCube_first_principles_1loop_and_2loop_derivation`, `no_cellIdx_step_o2_approx_of_twoPointRadialAF`, `measurePreserving_cellReflectN`, `integral_cellIdx_mul_eq_midpoint_avg_and_o2_bound`, `o4HaarIsoSchwinger_symanzik_of_midpoint_kernel`, `gaussian_multidim_quadSum_centred_subexp_mgf_le`, `anharmonic_smallCube_quadSum_multipole_mgf_le`, `faithful_layer2A_of_collar_mgf_midpoint_symanzik_and_af`, `d_ne_four_green_not_harmonic_and_corner_shift_o1_foils` | `UVMultiscaleCollarAndSymanzikAF4D` |
| `cAFCube`, `twoPointRadialAF`, `cAFCube_and_twoPointRadialAF_laws`, `twoPointRadialAF_window_lower_bound`, `shortDistanceAF_of_offDiag_lattice_siteCorr_radialAF`, `afAlignedRefBump4D`, `faithful_hv_floor_of_offDiag_hLat_af`, `hann_uv_of_subexp_mgf_and_largeField_event`, `faithful_hoffB_of_subexp_annulus_and_largeField`, `faithful_layer2A_bundle_of_three_uv_inputs`, `offDiag_delta_lt_r_coincidence_and_cAFCube_foils` | `UVShortDistanceAFAndAnnulus4D` |
| `siteCorr_offGrid_and_latticeSchwinger_signedPerm4_eq`, `gridMidpointN_signedPerm4_equivariant_and_siteCorr_eq`, `signedPerm4_polynomial_selection_rules_deg3_and_deg4`, `midpoint_siteCorrSites_tendsto_implies_o4Haar_and_hrot` | `UVSignedPerm384AndLayer2ASynthesis4D` |
| `latLapSymbol4D`, `lattice_fourier_symbol_o4_isotropy_and_brillouin_green_diff`, `offDiagOpenShell4D`, `TestFreeOffDiagMidpointHyp`, `hmid_tendsto_of_testFree_shellC2_kernel`, `testFree_shellC2_kernel_implies_o4Haar_and_hrot`, `invNormPow8_o4Invariant_and_contDiffAt_offDiagOpenShell`, `iterCoarseSiteCorr_eq_fine_siteCorr_all_octaves`, `hcoarse_af_iff_bare_hLat_af`, `MovingOctaveCoarseAFHyp`, `hcoarse_af_of_moving_octave`, `faithful_cover_hUrsell4_lb_of_uv_pointwise_box`, `coverSpanningCutSetLayer2AHyp_of_reduced_walls`, `su2_ymExpect4D_finiteRung_invariance_and_foils` | `SpanningCutSetLayer2ARotAFUrsellReduction4D` |
| `pythagorean_cell_moment_isotropy_L5_L13`, `weyl_polarization_21x21_spectrum_and_seven_elevenths`, `coprime_power_group_dense_in_pos_reals` | `UVAveragedDobrushinAndWeylAnisotropy4D` |
| `isoCurvQuad4D_o4_invariant`, `rot01_preserves_weyl_vs_perm_kills_weyl`, `weyl_seven_elevenths_contraction_tendsto_zero` | `UVSourceCarryingRGAndWeylO4Weld4D` |
| `mesoSqrtOctave_weyl_and_spacing_tendsto_zero`, `multiscale_weyl_telescoping_to_o4Haar_and_hrot`, `su2_linkHaar4D_schwingerDyson_disjoint_vs_coincident_plaquette`, `strictTimeOrdered_euclid_ward_of_sublinear_symDiffStress` | `MultiscaleWeylMidpointAndStressWardNoetherBridge4D` |
| `mtsr_cllc1_hso4_log_of_symanzik_covariant_kernel`, `mtsr_mgfw3a_hrot_sc_of_symanzik_covariant_kernel` | `MultiChannelTensorSO4Dim6Suppression4D` |
| `hasDerivAt_twoLoopFlowIter_and_cdj_jacobian_bound`, `su2_semicircle_haar_fourth_cumulant_eq_neg_one`, `faithful_hUrsell4_lb_of_sourceCarrying_mandatoryCover_and_ballGauss` | `UVSourceCarryingCumulantAndCoarseBox4D` |
| `CubeFieldFourPointFloorHyp`, `hUrs_of_cubeFieldFourPointFloor`, `cubeFieldFourPointFloor_of_condPlanarSquareBox` | `FinishLineOnTheFloorOfTheFourPointCumulantOfTheCubeField4D` |
| `WilsonPlanarSquareBox`, `WilsonTwoLoopTwoPointMatch`, `named_statements_of_wilson_statements_along_cold_twoLoop` | `FourthAndSixthStatementsFromWilsonsOwnCorrelators4D` |
| `box`, `slope`, `slope_pos`, `rate`, `cutoff`, `retained`, `cost`, `cost_summable`, `diagonal_escape`, `Z`, `scaled_cost`, `weighted_summable`, `scaled_cost_zero`, `fullTwo`, `sparseTwo`, `fullFour`, `sparseFour`, `diagonal_excision`, `schedule_floor`, `testFloor`, `cube_floor_iff`, `pairTest`, `sparsePair`, `pair_match_iff`, `wilson_match_iff`, `sourceRate`, `sourceError`, `sparseMoment`, `fullMoment`, `sourceError_nonneg`, `sourceError_summable`, `moment_excision`, `midpointTest`, `midpoint_iff`, `seats`, `witness_powerset`, `escape_powerset`, `ballCap`, `weighted_escape`, `annulusIntegrand`, `annulus_integrand_bound`, `annulusWeight`, `annulus_excision` | `SparseWilsonCubeCorrelators4D` |
| `hmatch_uvWindow_cAFCube_of_spanningCutSet_logSubgrid`, `uvWindow_goodEvent_and_coverSpanningCutSet_of_named_statements`, `ymExpect4D_totalPlaqDeficit_tail_and_cell_pinch`, `fastCoolSchedule`, `fastCoolSchedule_tendsto_S5_holds_and_refutes_S4_and_S6` | `UVScoreboardSeamFastCoolAndTwoLoopRung4D` |
| `offDiagLimitLaws_satisfies_os_linear_growth`, `laplaceContinuation_holomorphic_and_continuous`, `core_U_poincare_strong_continuous`, `core_wightmanFieldOp_covariant_domain`, `fiberFourMomentumGen_stone_hermitian_cone_and_boost_weld`, `osData_semigroup_gap_spectral_support`, `hilbert_semigroup_to_positive_energy_spectral_gap`, `core_equalTime_exponential_cluster`, `real_mem_extendedTube_iff_isRealJostTuple`, `jost_pct_reversal_symmetry`, `bhw_step1_jost_perm_symmetry_of_euclidean_perm`, `bhw_step2_wightman_spacelike_locality`, `bhw_two_point_spacelike_locality_of_complexLorentz` | `OSReconstructionAndJost4D` |
| `HasTubePolyBound`, `tubeBoundaryWightman`, `tendsto_tubePairing_boundary`, `tubeBoundaryWightman_indep_eta`, `tubeBoundaryWightman_shift`, `tubeBoundaryWightman_lorentz`, `tubeFn_tilt_swap_eq_of_o4_and_perm`, `wightman_twoPoint_locality_of_tubePolyBound`, `wightmanGNSHilbert`, `wightmanGNSPoincare_laws`, `gns_unitary_bridge_to_OSHilbertC`, `wightman_unique_of_tube_boundary`, `core_gns_unitary_unique` | `OSWightmanBoundaryAndLocality4D` |
| `lorentz_forwardCone4D_image_eq`, `lorentzTubeAct_forwardTubeSet_image_eq`, `ptFlipMat_proper_lorentz_yet_disjoint_cone`, `ComplexSO4`, `embedSO4Real_injective`, `embedLorentzWick_injective`, `global_so13_tube_invariance_via_complexSO4`, `borchersStarInvol_poincare_equivariant`, `global_poincare_unitary_bridge_OSHilbertC` | `OSGlobalPoincareGroupLaw4D` |
| `outsideOSData`, `outsideOSData_hasMassGap`, `schwinger_cluster`, `outside_limit_with_exponential_clustering`, `outside_limit_with_mass_gap` | `TheOsterwalderSchraderDatumOfTheOutsideLimitAndItsMassGap4D` |
| `exists_sepSpan_near_of_flat`, `eq_on_flat_of_eq_on_separated`, `outside_limits_are_fixed_by_the_lattice` | `TheOutsideLimitOnEveryFlatTestIsFixedByItsLatticeMoments4D` |
| `unrestricted_bridge_impossible`, `no_unrestricted_target`, `no_wall2_of_wall1` | `OSSupport` |
| `positiveTimeTests`, `positiveTime_tests_separate`, `os_contraction_of_symm_bounded`, `ClayMillenniumYangMills4D`, `two_walls_imply_clay_millennium_yang_mills_4D`, `kill_switch_terminal_hot_refutes_wall1`, `kill_switch_abelian_refutes_gauge_data`, `kill_switch_finite_refutes_gauge_data`, `kill_switch_fixed_torus_refutes_clay_target`, `kill_switch_wick_gaussian_refutes_clay_target`, `kill_switch_free_proca_powerlaw_refutes_clay_target`, `kill_switch_discontinuous_projection_refutes_strong_cont`, `kill_switch_site_independent_refutes_grounded_origin` | `PositiveTimeMillennium4D` |
| `onePt_latticeMixedSiteCorr_and_schwinger_eq_origin`, `onePt_schwinger_tube_and_vac_orthog_from_lattice`, `reflPair_cover_to_quotient_floor`, `intrinsic_faithfulTwoLoop_hUrsell4_lb_of_iterStapled` | `MCLU4aAndUrsellBridge` |
| `hasDerivAt_duhamelDynCentered_prod_and_ftc`, `duhamelDynTruncCovPair_anchor_eq_macroCov`, `frozenMean_twoPoint_offset_eq_sq` | `DynamicCenteredDuhamelFTC4D` |
| `hypercubic_B4_dim4_curvature_form_o4_isotropic`, `frobenius_sq_ortho_conj_invariant`, `chiral_dual_pontryagin_violates_reflection_foil`, `dim6_cellAveraged_dyadic_contraction_le`, `pureUV_dim6_anisotropy_tendsto_zero`, `cellAveraged_symanzik_cauchy_summable_bound`, `thinLink_kline_linear_perimeter_diverges_foil`, `pureUV_movingOctave_af_and_nonAbelian_ursell4_pos`, `abelian_planarSquare_commutator_eq_one` | `PureUVCellAveragedSymanzikIsotropyAndUrsell4D` |
| `selfDualSq_add_antiSelfDualSq`, `selfDualSq_sub_antiSelfDualSq`, `two_pontryagin_abs_le`, `pontryagin_axisReflect`, `selfDualSq_axisReflect`, `antiSelfDualSq_axisReflect`, `twoHalvesDensity_reflection_invariant_iff`, `interpolatingDensity_eq`, `interpolatingDensity_eq_sixSq`, `interpolatingDensity_ge`, `interpolatingDensity_reflection_invariant_iff` | `TwoHalvesOfATwoFormAndAxisReflection4D` |

---

## 8. All twenty simple Lie families, universal-cover transfer, and the complete Jaffe–Witten Clay target

Sections 6 and 7 constructed, from a cold sequence and the four statements on the fields, the
single-channel grounded theory `GroundedYangMills4D G L` on compact connected simple Lie groups
with injective carriers. The official Clay Millennium
problem statement [4] asks for every compact connected simple Lie group `G` together with the
full multi-channel local curvature and Wilson-loop algebra, continuum asymptotic freedom, the
conserved continuum stress-energy tensor with quantum trace anomaly, the short-distance Wilson
operator product expansion, and forward-tube holomorphy. This section establishes the exact
three-way universal-cover Layer-3A partition across all twenty families — unconditional with
zero open hypotheses on all nine cyclic-centre simply-connected families (8.1), with relative-box
`H²` cohomology, Hasenfratz–Hasenfratz shifts and Bridges I and II on chiral `Spin(4k)` and
the ten central quotients (8.2); specifies the hardened finish-line target
`ClayCompleteYangMills4D` and its eleven anti-vacuity refutations (8.3); discharges `38` of
the `54` Layer-3B multi-channel clauses outright across every polynomially bounded
reflection-wired free base tower (8.4); and gives the single-schedule complete-theory assembly
across every compact connected simple Lie group (8.5). Every statement printed with a Lean name
is a theorem of the library: proven, and checked by the kernel. Section 8.7 lists the modules.

### 8.1 The `9 + 1 + 10 = 20` Layer-3A partition and zero-hypothesis transfer for the nine cyclic-centre families

**Proven** (`card_all20_three_way_layer3A_partition`, `pullbackFaithfulCarrierOfBijective_laws`,
`simplyConnected_faithful_layer3A_unconditional`,
`nineCyclicSC_families_layer3A_unconditional`).
The twenty Cartan–quotient families of `CompactSimpleFamilyTag20` partition exclusively into:
(i) **nine cyclic-centre simply-connected families** (`isCyclicSCTag20 = true`: `SU(r+1)`,
`Spin(2r+1)`, `Sp(r)`, `Spin(4k+2)`, `G₂`, `F₄`, `E₆`, `E₇`, `E₈`), on every one
of which the irreducible carrier is faithful, `killingCouplingRatio = 1`,
`killingAmplitudeRatio = 1`, `hasenfratzOneLoopShift = 0`, and the Layer-3A universal-cover
transfer `hlayer3A_transfer` holds **unconditionally with zero open hypotheses** at
`Δβ_1loop = 0`, `r_UV_3A = 1`, and error sequence identically `0`;
(ii) **one non-cyclic simply-connected family** (`Spin(4k)`, `k ≥ 2`, centre `ℤ₂ × ℤ₂`);
(iii) **ten non-simply-connected central-quotient families** (`2 ≤ pi1Order`).

### 8.2 Chiral `Spin(4k)` and the ten central-quotient families: `H²` cohomology, Hasenfratz–Hasenfratz shifts, and Bridges I and II

**Proven** (`spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero`,
`su2_so3_and_spin8_wall3A_ratios_and_slope`,
`piG_ker_le_pi_ker_and_faithful_auxLoop_dichotomy`,
`mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le`,
`mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII`,
`sheetTamed_and_bridgeII_measurable_and_sup_bounds`,
`hlayer3A_transfer_of_minimal_goodEvent_hyp`,
`all20_universalCover_layer3A_master_dichotomy`,
`su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld`).
(i) On `Spin(4k)` (`k ≥ 2`), comparing the irreducible chiral half-spin carrier `S_+`
against the faithful Dirac carrier `S_+ ⊕ S_−` yields exact coupling and amplitude ratios
`1/2` (refuting naive unit ratios), while the identity homomorphism has trivial kernel
`⊥`, killing Bridge I (monopole/centre-sheet splitting) identically (`0 = 0`).
(ii) On the ten central-quotient families (for example `SU(2) → SO(3)`, where the coupling
ratio is `4`, the amplitude ratio is `32/3`, and the exact Hasenfratz–Hasenfratz one-loop
shift is `Δβ_1loop = −5/8 ≠ 0`, with `44/π² < 8`), relative-box cohomology `H²` over the
finite central kernel `π_G.ker` bounds the difference between the quotient conditional
expectation and the sheet-tamed cover expectation with **zero torus-volume factor** along
`freeAlphaSchedule`.
(iii) Across both `Spin(4k)` and all ten central quotients, `MinimalLayer3AGoodEventHyp`
(gated interior sheet-tamed collar decay on non-trivial kernels, `(d + 1)⁻⁶` good-event
Duhamel covariance and bad-event tails, vanishing centred variance of the quartic action
difference `cubeQuarticDefectField`, and `O(1)` `L²` spectator moments) implies the exact
Layer-3A transfer at `Δβ_1loop = hasenfratzOneLoopShift`, unifying all twenty families in
`all20_universalCover_layer3A_master_dichotomy`.

*Centre–fundamental-group Pontryagin duality and local–global automorphic transfers.* Because the
`9 + 1 + 10` Layer-3A classification is governed entirely by the finite centre `Z(G)` and
fundamental group `π₁(G)` across central quotients, it meets directly one of the desired
cornerstones of the gauge–Langlands programme: exhibiting the exact dual exchange of centre and
fundamental group together with explicit local and global Hecke transfers. On the root-datum
quotient `RootDatumQuotient r`, the rational Kottwitz pairing satisfies its exact right-hand
integrality criterion (`kottwitzPairQ_eq_pairQ`, `kottwitzPairQ_integral_right_iff`) and induces
genuine group isomorphisms `π₁(ᴸG) ≃+ Z(G)∨` and `Z(ᴸG) ≃+ π₁(G)∨`—not merely an equality of
cardinalities (`centreCharactersDual`, `centreCharactersDual_apply`, `pi1CharactersDual`,
`pi1CharactersDual_apply` in `LanglandsCentreDualityRootDatum`). Accompanying this duality in the
library are the local `GL_n(ℚ_p)` Hermite-normal-form coset law and Tamagawa–Satake power-series
reciprocity (`hnf_exp_one_entry_zero`, `hnfFreeCount_eq_sum_sub_choose`,
`tamagawa_satake_powerSeries_reciprocity` in `SatakeGLn`), the `(p + 1)`-regular Bruhat–Tits tree
involutions and Chebyshev sphere-operator recurrence (`btStep_involutive`,
`btSphere_product_laws`, `btHecke_eq_heckeSeq` in `BruhatTitsTreeHecke`), and the unconditional
cuspidal weight-8 Jacquet–Langlands transfer matching Hurwitz quaternion theta coefficients to the
unique cusp form `η(z)⁸ η(2z)⁸` (`hurwitz_transfer`, `hurwitzTheta8Coeff_eq` in `HurwitzTransfer`).

### 8.3 The complete Jaffe–Witten Clay target and its eleven anti-vacuity refutations

The finish-line structure `ClayCompleteYangMills4D G L` extends `GroundedYangMills4D G L`
by five hardened continuum clauses answering [4], together with the group-level proposition
`ClayYangMillsStatement4D` (`∀ G, ∃ L, ClayCompleteYangMills4D G L`), the uniform-carrier
proposition `ClayYangMillsUniformCarrierStatement4D` (`∀ G L, ClayCompleteYangMills4D G L`),
and the faithful-carrier proposition `ClayFaithfulYangMillsStatement4D`.

*Primary curvature algebra, closed Wilson loops, and exact Wick-rotation kinematics.*

**Proven** (`minkowskiTrace_wickPhase_eq_neg_euclidSum`,
`covarLorentz_mat_vs_invMat_refutation`, `displacedPlaqMonomial_gauge_inv`,
`pathHolonomy4D_gaugeTransform`, `closedLoopPolyCombo_gauge_inv`,
`latticeCurvQuadRaw_gauge_inv_and_symm`, `su3_closedLoop_imTrace_nontrivial`,
`integrable_offDiag2_mul_radial`, `oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2`).
The primary curvature tags `CurvatureChannelTag4D` comprise `0^{++}` (`Tr F²`),
`0^{−+}` (`Tr F F̃`), `2^{++}` (`T_{μν}`), and the `21`-component rank-4 curvature-product
tensor `curvQuad i j k l` (`Tr F_{ij} F_{kl}`, gauge-invariant and carrying exact Riemann
symmetries), supplemented by the disjoint towers of arbitrary displaced plaquette monomials
(`displacedPlaqMonomial`) and arbitrary closed Wilson-loop polynomials (`closedLoopPolyCombo`,
including both C-even `Re Tr` and C-odd `Im Tr`, proved non-trivial on `SU(3)`). Under
`tagWickPhase`, the Minkowski trace equals the negated Euclidean diagonal sum; covariant
Lorentz transformations require `Λ.mat` (replacing it by `Λ.invMat` is explicitly refuted on
`boost01 1`); and the parameter-free one-loop slope `oneLoopBetaSlope4D` recovers
`11/(6π²)` on `SU(2)`.

*The five clauses of `ClayCompleteYangMills4D G L`.*
- **JW-1 (`MultiChannelCurvatureFieldSystem4D`):** separable Hilbert space `H_full`,
  isometric Poincaré-equivariant embedding `iotaCore : core.H →ₗᵢ[ℂ] H_full`, dense
  multi-channel cyclicity, uniform gap `0 < Δ_full ≤ core.Δ` across all channels
  (`vacuum_and_mean_cluster_full_of_jw1`), non-vanishing continuum Weyl curvature sector,
  engineering dimension grading, `[1/2, 1]` Schwartz-ball normalisation, and unbounded
  dimension-graded linear independence.
- **JW-2 (`ShortDistanceAsymptoticFreedomClause4D`):** exact one-loop slope, unique two-loop
  scale `Λ_YM` with universal `51/121` coefficient
  (`jw2_c_beta_log_pos_and_twoLoop_eq_51_121`, `lambdaYM_unique_and_twoLoop_ratio`),
  continuity of `twoPointRadial` on `(0, ∞)`, and `r⁻⁸ (log(1/r))⁻²` scaling.
- **JW-3 (`ConservedContinuumStressTensorClause4D`):** symmetric, distributionally conserved
  (`∂^μ T_{μν} = 0`) covariant stress-energy tensor `T_{μν}` on `H_full`, non-zero
  continuum quantum trace anomaly while bare `plaqStressTensorField` is traceless, generating
  Poincaré four-momentum `i P_ν` via spatial-plateau cutoffs.
- **JW-4 (`ShortDistanceWilsonOPEClause4D`):** short-distance Wilson operator product expansion
  directly on `schwinger_mixed (n + 2)` across all spectator arities `n` and channels `γs`,
  prescribed engineering-dimension exponents, remainder exponent `M_rem K → ∞`, and identity
  singularity `r⁸ (log(1/r))² C_id(r u) → c_AF` implying `t⁷ ‖C_id(t e₀)‖ → ∞`
  (`jw4_scalar_identity_af_implies_t7_div`).
- **CP-10 (`ForwardTubeHolomorphyClause4D`):** closed-tube weak continuity and open-tube
  coordinatewise holomorphy on `U_tube` and `U_tube_full`.

**Proven** (`clayYangMillsUniformCarrier_implies_statement4D`,
`clayYangMillsStatement4D_implies_grounded_exists`, `clayFaithfulStatement_implies_statement4D`,
`clayComplete_U_poincare_strong_continuous`, `clayComplete_wightmanFieldOp_covariant_domain`,
`clayComplete_equalTime_exponential_cluster`, `clayComplete_refutes_gff_by_ursell4_and_af_log`,
`clayComplete_admits_wilsonCutoffOPE`, `g2_classical_tier_and_spin4k_cp9_witnesses`,
`u2_refused_by_cp9_faithful`). Every inhabitant of `ClayCompleteYangMills4D G L`
automatically carries strongly continuous unitary Poincaré action, covariant Borchers field
operators, the bound `e^{−Δ r / 2}` times the total mass of the measures for the inner product
of two vectors whose correlations have spectral measures above the gap and agree under the
reversal of time up to a distance `r ≥ 1/Δ`, a Wilsonian cutoff OPE at every pair of scales
`Λ_YM < μ_F < Q`, and two-fold refutation
of the Gaussian free field; and eleven anti-vacuity theorems refute every trivial stand-in:
zero pseudoscalar (`zeroPseudoscalar_refused_by_jw1`), one copied scalar channel
(`oneScalarCopy_refused_by_jw1_parity`), zero mixed Wightman functionals
(`zeroWightmanMixed_refused_by_jw1`), dead polynomial tower (`deadPolyTower_refused_by_jw1`),
finite-rank channel tower (`finiteRankChannelTower_refused_by_jw1`), free `r⁻⁸` power law
(`freePowerLaw_r_neg8_refused_by_jw2`), non-conserved or anomaly-free stress tensor
(`nonConservedStress_and_quantumTraceAnomaly_jw3`), real momentum generator without `i`
(`poincare_diag_deriv_re_eq_zero_and_real_without_I_refused`), Gaussian Wick or zero-identity
OPE (`gaussianWick_and_zeroIdentityOPE_refused`, `zeroOPECorrelator_refused_by_jw4`), and
discontinuous tube operators (`discontinuousDegenerateTube_refused_by_cp10`).

*The least positive energy of the full field space.*

**Proven** (`pair_characteristic`, `energy_of_fourier_support`, `joint`, `energyLaw`,
`energyLaw_spec`, `energy_support_all`, `energy_support_perp`, `energyLaw_unique`,
`energy_vacuum`, `energySpectrum`, `vacuum_in_energySpectrum`, `energySpectrum_bound`,
`bounded_excitation`, `finite_positive_mass`). Let `Q` be an inhabitant of
`ClayCompleteYangMills4D G L`, with the space `H_full` of all its channels, its vacuum `Ω`, its
translations `U(x)` and the threshold `Δ_full > 0` of its clause JW-1. For a vector `v` of
`H_full` the function `x ↦ ⟨v, U(x) v⟩` is the Fourier transform of one finite measure on the
momenta (`joint`); the image of that measure under the energy `p ↦ p₀` is the **energy law**
`μ_v` of `v` (`energyLaw`): a finite measure on the line, of total mass `‖v‖²`, with

    ∫ e^{i E t} dμ_v(E)  =  ⟨ v , U(t, 0, 0, 0) v ⟩      for every real t        (`energyLaw_spec`),

and the only finite measure with these integrals (`energyLaw_unique`). The support of `μ_v`
lies in `{0} ∪ [Δ_full, ∞)`, and in `[Δ_full, ∞)` if `v` is orthogonal to the vacuum
(`energy_support_all`, `energy_support_perp`); the energy law of the vacuum is the unit mass at
zero (`energy_vacuum`). Both statements on the support come from the support conditions of
JW-1 on the Fourier transforms: if a finite measure on the momenta integrates to zero the
transform of every test whose transform vanishes on a set `D` of momenta, then every point of
its support has its energy in every closed set that holds the energies of `D`
(`energy_of_fourier_support`, with the exchange of the two integrals, `pair_characteristic`).
The **energy spectrum** of `Q` is the closure of the union of the supports of the energy laws
of all vectors (`energySpectrum`). It holds zero (`vacuum_in_energySpectrum`), it lies in
`{0} ∪ [Δ_full, ∞)` (`energySpectrum_bound`), and some vector orthogonal to the vacuum gives
positive weight to an interval `[Δ_full, R]` (`bounded_excitation`): the scalar excitation of
JW-1. Hence there is a number `m` with

    0 < m ,      Δ_full ≤ m ,      m the least point of the energy spectrum above zero ,
    m the greatest d > 0 with no point of the energy spectrum in the open interval (0, d)

(`finite_positive_mass`). So every inhabitant of `ClayCompleteYangMills4D G L` has a mass that
is positive and finite, in the form in which [4] defines the mass: the greatest `d` for which
the energy spectrum has no point in `(0, d)` exists, and it is the least positive energy of the
full field space. No separate hypothesis on a spectral measure and no hypothesis of an isolated
eigenvalue enters.

*The fields of all channels on one dense domain.*

**Proven** (`word`, `field`, `field_word`, `field_vacuum`, `field_adjoint`, `fieldDistribution`,
`translate`, `translate_word`, `translation_covariance`, `spacelike_commute`). Let `Q` be a
system of JW-1 (`MultiChannelCurvatureFieldSystem4D`), with its channels `γ` and its
multi-channel states `Ψ(α; S)`, one for each list `α = (α₁, …, α_r)` of channels and each test
`S` of `r` points. Their span `D` (`D_borchers`) is dense in `H_full` (`dense_D_borchers`) and
holds the vacuum. Write `w(α; S)` for the state `Ψ(α; S)` as a vector of `D` (`word`). For a
channel `γ` and a test `f` of one point there is a linear map `φ_γ(f)` of `D` into `D`
(`field`) with

    φ_γ(f) w(α; S)  =  w( (γ, α) ; f ⊗ S )        (`field_word`),

so that `φ_γ(f)` applied to the vacuum is the state of the channel `γ` smeared with `f`
(`field_vacuum`). For `u`, `v` in `D`, with `f̄` the conjugate test,

    ⟨ u , φ_γ(f) v ⟩  =  ⟨ φ_γ(f̄) u , v ⟩        (`field_adjoint`);

for each `v` in `D` the map `f ↦ φ_γ(f) v` is linear and continuous from the tests to `H_full`
(`fieldDistribution`); the translations `U(a)` carry `D` into itself (`translate`,
`translate_word`), with

    U(a) φ_γ(f) v  =  φ_γ( f(· − a) ) U(a) v        (`translation_covariance`);

and if every point where `f` is not zero is at spacelike separation from every point where `g`
is not zero, then for all channels `a`, `b` and every `v` in `D`

    φ_a(f) φ_b(g) v  =  φ_b(g) φ_a(f) v        (`spacelike_commute`).

The map `φ_γ(f)` is defined by its matrix elements against the multi-channel states, which
determine a vector of `D`; on a word it is given by the relation of JW-1 between a state of
`r + 1` channels and the insertion of one channel on the other side of the inner product. So
the smeared fields of all the channels of an inhabitant of `ClayCompleteYangMills4D G L` are
operator-valued distributions on one dense invariant domain, with the adjoint relation, the
covariance under the translations and the commutation at spacelike separation on all of it.

### 8.4 Finite-torus multi-channel symmetries, reflection positivity, and the 38-of-54 Layer-3B free-base-tower reduction

**Proven** (`mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius`,
`mcGoodEvent_hann_and_shell_of_collar_plaqCov_decay`,
`hypercube18_cellRefl0SymPartner_eq_self_exact`,
`hypercube18_latticeMixedSchwinger_signedPerm384_equivariant`,
`mcFullyCenteredRenormTower_primary_expect_eq_zero`,
`cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos`,
`lattice_shortDistance_ope_of_siteCorr_ope_kernel`).
On the finite-torus Wilson measure, each part for a scalar field with the property that the
part names, a property that the rescaled cube field has:
(i) a continuous observable that reads the links within the distance `r_loc` of a site
satisfies, at every radius `r ≥ r_loc + 1`, the exact `O(r³)` curved Duhamel collar-shell
identity, which covers all `FullChannelIdx4D`;
(ii) for a scalar field that is even under the cell reflection `cellRefl0`, all `18` primary
hypercube curvature channels (`0^{++} ⊕ 0^{−+} ⊕ 2^{++}`) are pointwise equal to their
`cellRefl0` reflection partner (partner defect `= 0` at every spacing); for a scalar field
invariant under `SignedPerm4` and equal diagonal and off-diagonal `2^{++}` factors of the
tower, they transform equivariantly under all `384` elements of `SignedPerm4`;
(iii) for a continuous scalar field of mean zero, the centred renormalisation tower
`mcFullyCenteredRenormTower4D` achieves exact one-point vanishing `ymExpect4D = 0` across all
`274` primary curvature tags, and its curvature observables have the Riemann symmetries
pointwise where its curvature factors have them;
(iv) for a continuous symmetric class function, a continuous field that reads the links within
`r_loc` of its site, and a test function supported at times `t ≥ t₀ ≥ (r_loc + 1) a` within a
radius `R`
with `R + (r_loc + 1) a < n a` on the torus of the side `2n`, the reflection partner of the
field with a sign `θ`, `θ² = 1`, obeys `θ · Re(latticeSchwinger_2) ≥ 0` at every setting.
Moreover, across all twenty families, every subtracted plaquette word carries unconditional
sub-Weibull moments on even boxes, and the fourth statement implies the quintic inverse-spacing
ceiling of the last-cold schedule
(`all20_faithfulCarrier_subtractedPlaqCombo_subWeibull_mgf_evenBox`,
`all20_faithfulCarrier_dual_and_stress_moment_dichotomy_evenBox`,
`schedule_quintic_invSpacing_ceiling_of_condPlanarSquare`,
`dyadicLastColdSchedule_quintic_bound_and_meanSubtractedTower_laws`).

**Proven** (`outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv`,
`freeBaseTower_outright_kinds123`,
`hrefl_sc_asymp_freeBaseTower_of_fullMeasureCollar_clause13`,
`layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`,
`layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses`,
`twoLoopBetaSchedule_polyBounded`, `tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0`,
`covPullbackRawField_kinematic_and_refl0`, `primary18_covPullback_cellRefl0SymPartner_eq_self`,
`hrefl_sc_and_hdiff_refl_of_covPullback_collar13_and_bridges`,
`centralCoverClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`,
`centralCoverClusterFree_of_freeBaseTowerClass_and_16clauses`,
`trivialKer_bridge1_zero_and_spin4k_freeBaseTower_layer3B`,
`centralCoverClusterFreeAtLatticeLimit_of_freeTowerClass`).
For **every** polynomially bounded reflection-wired free base tower `b`, every non-zero trace
mixing limit `z_tr ≠ 0`, every ultraviolet exponent map `p_uv`, and every Kronecker
tensor-rank partition `higherEquiv` of the non-tag channels:
(i) `33` of the `46` conjuncts of the identity-cover Layer-3B bundle (and `38` of the
`54` conjuncts of the central-cover Layer-3B bundle across all twenty families) hold
**outright with zero analytic premise**, including all kinematic, locality, gauge-invariance,
raw-bound, Kind-5 reflection-sign, and all `22` Kind-6 Kronecker multiplet clauses;
(ii) the concrete tuned tower `tunedHypercubicReflWiredTower4D` (carrying `β_G m · a_m⁻⁴`
stress multipliers and `SignedPerm4`-symmetrized lower-word subtractions) is proved to
inhabit this three-law class along every two-loop schedule;
(iii) the entire Layer-3B bundle reduces with zero strengthening to the `13` dynamical
clauses `#6–#9, #13, #39–#46` (parameter positivity, full-measure separated-annulus joint
Weibull collar, multi-channel `SO(4)` tensor equivariance, lattice-to-continuum stress-tensor
Ward identity `∂^μ T_{μν} = 0`, `0^{−+}` and `2^{++}` positive two-point floors, the six
continuum-limit clauses on Weyl non-vanishing, plaquette-word non-triviality, `[1/2, 1]`
Wilson-loop normalisation, unbounded dimension-graded independence and `T_{0ν}` four-momentum
generation, and short-distance Wilson OPE bounds and multi-spectator remainder), with `14`
clauses on `Spin(4k)` (adding Bridge II) and `16` on the ten central quotients (adding
Bridges I and II).

### 8.5 The single-schedule complete-theory assembly across all twenty simple Lie families

**Proven** (`clayComplete4D_of_subExpMGF_fourLayer_at`,
`layer3BSubExpMGFAtSchedule_of_freeBaseTowerClass_at`,
`clayComplete4D_of_one_cold_twoLoop_schedule_and_reduced_forms`,
`clayStatements4D_of_one_cold_schedule_per_group`,
`completeTheory_of_one_cold_box_and_sandwich`,
`clayStatements4D_of_one_cold_box_per_group`,
`centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas`,
`all20_wall3A_and_freeTowerLayer3B_master_weld`,
`spanningCutSet_fourLayer_clayComplete4D_of_minimal_layer3A`,
`centralCover_clusterFree_clayComplete4D_of_minimal_layer3A`).
(i) For any simply-connected compact connected simple Lie group with faithful carrier, each of
two sets of hypotheses gives an inhabitant of `GroundedYangMills4D G L`, an inhabitant of
`ClayCompleteYangMills4D G L` and, for a faithful carrier `F`, an inhabitant of
`ClayCompleteFaithfulYangMills4D G F`. (a) **One** cold faithful two-loop schedule, the four
reduced correlator forms of Section 7 at that one schedule on torus exponents `K m ≥ K_min`,
and the thirteen dynamical clauses of Section 8.4 at that one schedule
(`clayComplete4D_of_one_cold_twoLoop_schedule_and_reduced_forms`); under the first two of
these hypotheses the grounded theory has the mass gap `log(20/17) / ℓ_conf > 0` (6.2).
(b) **One** cold box at one coupling at or above `β_uv` with the two size conditions, the
ultraviolet cold-tilt sandwich above `β_uv`, and, along every cold two-loop schedule, the four
statements on the fields and the thirteen dynamical clauses
(`completeTheory_of_one_cold_box_and_sandwich`).
(ii) For all compact connected simple Lie groups at once
(`clayStatements4D_of_one_cold_schedule_per_group`,
`clayStatements4D_of_one_cold_box_per_group`): suppose that every such group `(G, L)` has a
simply-connected group with a faithful carrier and a homomorphism to `G` with finite kernel,
and on that cover either one cold faithful two-loop schedule, or one cold box at a coupling at
or above `β_uv` with the two size conditions and the sandwich (the faithful carrier then with
the square weight of the cover's own carrier); and suppose that the cold schedule (in the
second case, every cold faithful two-loop schedule of the cover) has a matched two-loop
schedule of `G` and, on the tori of every exponent `K m ≥ K_min` that tends to infinity, the
Layer-2A statement of the cover, the transfer of every correlator of two or more points
between the rescaled cube fields of `G` and of the cover with an error that tends to zero on
the off-diagonal shells below a radius, and the Layer-3B statement. Then
`ClayYangMillsUniformCarrierStatement4D` and `ClayYangMillsStatement4D` hold; the cold-box
hypotheses are asked of the faithful simply-connected covers alone.
Family by family (`all20_wall3A_and_freeTowerLayer3B_master_weld`), a cold faithful two-loop
schedule of the cover, the Layer-2A statement of the cover along every cold faithful two-loop
schedule and the Layer-3B hypothesis on the tower give inhabitants of the grounded and of the
complete target for a group of the family: with no Layer-3A hypothesis on the nine
cyclic-centre simply-connected families, with the separated-shell collar hypothesis added on
`Spin(4k)`, and with one of two collar hypotheses (the separated shell with Bridge II, or
Combes–Thomas decay on the good event) added on the ten central quotients.

**Proven** (`faithfulOneLoopSlope_pos_bridge`, `swapDefect4D_nonneg_of_carrier`,
`swapDefect4D_double68_of_carrier`, `coldOrbit_of_grounded_power_tolerant_step`,
`groundedColdChain_of_single_anchor_and_rgStep`, `groundedColdChain_of_wall1`,
`transmutation_and_unboundedCold_of_groundedColdChain`, `clayComplete4D_of_groundedColdChain`,
`clayComplete4D_of_exact_repaired_wall1_chain`, `clayComplete4D_of_repaired_wall1`,
`clayComplete4D_of_lastCold_and_repaired_rgStep`, `not_wall1Grounded_of_terminal_hot`).
A direct two-import bridge connects every repaired Wall-1 route and the last-cold summable-step
route straight into `ClayCompleteYangMills4D`:
(i) For any faithful carrier `F`, nonnegativity and, for a cold box `A(y; N) ≤ 1/80`, the
fixed-coupling doubling law `A(y; 2 N) ≤ 68 A(y; N)²` of `swapDefect4D` are discharged directly
from `interfaceICrit_swapDefect4D_char` (`swapDefect4D_nonneg_of_carrier`,
`swapDefect4D_double68_of_carrier`). For moving couplings, `GroundedSection5RGPolymerStep4D` uses
the repaired fixed-length additive-loss step

    |y′ − twoLoopStepOf F y|  ≤  C_β / y²,        A(y′; 2 N)  ≤  A(y; N) + C_bd · (2 C₂ / y^{3/2})

under the active Kotecký–Preiss condition `2 C₂ / y^{3/2} < κ_KP`, rather than the quadratic
`68 A²` moving-coupling step `Section5PolymerTransferStep4D` refuted on scaling comparisons in
6.11. Every constructor of `Wall1GroundedColdRoute4D F`—power-tolerant UV orbit
(`GroundedPowerTolerantOrbitStep4D`), single-anchor fixed-length RG polymer step
(`GroundedSection5RGPolymerStep4D`), finite crossover handoff, cold orbit, or direct summable
two-loop cold chain—produces a `GroundedSummableTwoLoopColdChain F` (`groundedColdChain_of_wall1`),
yielding `UnboundedCold`, convergence of `twoLoopRGInvariant`, unique dimensional transmutation
`∃! Λ > 0`, and a cold `faithfulTwoLoopBetaSchedule`
(`transmutation_and_unboundedCold_of_groundedColdChain`).
(ii) For any simply-connected compact connected simple Lie group `(G, L)` with a faithful
carrier `F_sc` of the dimension of the carrier, whose weight of a square is the carrier's and
whose constant is the Killing ratio, any `Wall1GroundedColdRoute4D F_sc` (or exact all-rung
summable cold chain) together with `CoverSpanningCutSetLayer2AHyp` along every cold faithful
two-loop schedule and `Layer3BIdentityCoverClusterFreeAtLatticeLimitHyp` yields
`UnboundedCold`, unique `Λ > 0`, and inhabitants of `GroundedYangMills4D G L`,
`ClayCompleteYangMills4D G L`, and, for a faithful carrier,
`ClayCompleteFaithfulYangMills4D G F_faith` (`clayComplete4D_of_groundedColdChain`,
`clayComplete4D_of_exact_repaired_wall1_chain`, `clayComplete4D_of_repaired_wall1`).
(iii) Likewise, if `dyadicLastColdSchedule G L M₀` is, at a single anchor index `m_anchor`, at
least `max(β_uv₀, c₁, 1, a/2, √(2 C_β / a) + 1, 2 C₂ / κ_KP + 1)`, with `c₁` the one-loop
slope of `F_sc`, `a = c₁ log 2`, `C_β ≥ 0`, `C₂ ≥ 0` and `κ_KP > 0`, and from that index on
obeys the repaired two-loop step
`|L(m + 1) − twoLoopStepOf F_sc (L m)| ≤ C_β / (L m)²` whenever `β_uv₀ ≤ L m` and
`2 C₂ / (L m)^{3/2} < κ_KP`, then the same two layer hypotheses yield `UnboundedCold`, unique
`Λ > 0`, `GroundedYangMills4D G L`, `ClayCompleteYangMills4D G L`, and
`ClayCompleteFaithfulYangMills4D G F_faith` (`clayComplete4D_of_lastCold_and_repaired_rgStep`),
while any terminal hot boundary above `1/80` refutes `Wall1GroundedColdRoute4D F` outright
(`not_wall1Grounded_of_terminal_hot`).

*One sequence of tori and one faithful carrier.*

**Proven** (`diagonal_decay`, `FourScalarBounds`, `MixedBoundsForCarrier`,
`complete_on_one_torus_sequence`, `mixed_of_one_free_tower`, `complete_on_diagonal`). The
assembly (i)(a) of the first block of this subsection asks the four reduced forms on the tori
of every exponent `K m ≥ K_min` and the thirteen dynamical clauses for every faithful carrier.
One sequence of exponents and one carrier are enough. Let `Z_m` be the normalisation
`canonicalCubeScale` of the cube field at the spacing of the rung `m`, for a constant `c > 0`,
a length `ℓ > 0` and a base side `M ≥ 1`. If `K m ≥ m` at every rung, then for every power `p`

    (17/20)^(2^{K m}) · ( 1 + |Z_m| )^p  →  0        (`diagonal_decay`):

the finite-size factor of the cold boxes of 2.7 wins against every power of the normalisation
already at `K m = m`. Write `FourScalarBounds` for the four reduced forms of Section 7
(`RungMomentSignProductsUVWindowHyp`, `CubeFieldFourPointFloorHyp`,
`TestFreeOffDiagMidpointHyp`, `WilsonTwoLoopTwoPointMatch`) on one sequence `K` along one
schedule, and `MixedBoundsForCarrier` for the Layer-3B statement of 8.4 for one faithful
carrier, on that sequence and along that schedule.
(i) For a simply connected group with a faithful carrier and a homomorphism to `G` with finite
kernel: one cold faithful two-loop schedule of that cover, a matched two-loop schedule of `G`
whose corrections tend to zero, one sequence with `K m ≥ m`, on that sequence the Layer-2A
statement of the cover and the transfer of every correlator of two or more points between the
rescaled cube fields of `G` and of the cover with an error that tends to zero on the
off-diagonal shells below a radius, and `MixedBoundsForCarrier` for a faithful carrier `F` of
`G`, give an inhabitant of `GroundedYangMills4D G L`, an inhabitant of
`ClayCompleteYangMills4D G L` and an inhabitant of `ClayCompleteFaithfulYangMills4D G F`
(`complete_on_one_torus_sequence`).
(ii) For a simply connected group, `MixedBoundsForCarrier` at the identity cover follows from
the thirteen dynamical clauses of 8.4 for the one carrier `F`, along that schedule and on that
sequence (`mixed_of_one_free_tower`; the clauses are
`FreeBaseTowerClassLayer3BAtScheduleLimitHyp`).
(iii) For a simply connected group whose carrier is faithful, with `K m = m` and the carrier
`F` of the group in every role: one cold faithful two-loop schedule (an intercept at least
`2 c₁`, corrections at least `−c₁` that tend to zero, every box of the ladder cold: the cold
schedule of 6.2), `FourScalarBounds` along it and the thirteen dynamical clauses along it give
an inhabitant of `GroundedYangMills4D G L`, an inhabitant of `ClayCompleteYangMills4D G L` and
an inhabitant of `ClayCompleteFaithfulYangMills4D G F` (`complete_on_diagonal`).

### 8.6 What Section 8 establishes

The twenty compact connected simple Lie families partition cleanly into nine cyclic-centre
simply-connected families where Layer-3A universal-cover transfer holds unconditionally with
zero open hypotheses, `Spin(4k)` where Bridge I vanishes identically and the Dirac-to-chiral
ratios equal `1/2`, and ten central-quotient families controlled by relative-box `H²`
cohomology and exact Hasenfratz–Hasenfratz one-loop shifts (8.1, 8.2). The complete
Jaffe–Witten Clay target `ClayCompleteYangMills4D G L` formalises all four continuum
structures `JW-1`–`JW-4` and forward-tube holomorphy `CP-10` alongside eleven anti-vacuity
refutations (8.3). On the finite-torus Wilson measure, for the rescaled cube field, `18`-channel
reflection invariance, `384`-element hyperoctahedral equivariance (with equal diagonal and
off-diagonal `2^{++}` factors of the tower), `274`-channel centering, and reflection positivity
of the two-point function on even tori for tests supported at positive times hold, and `38` of
the `54` Layer-3B clauses hold across the entire
three-law class of tuned free base towers (8.4), reducing the complete Clay statement across
all twenty families to one cold faithful two-loop schedule per simply-connected cover together
with the four reduced short-distance clauses of Section 7, the thirteen dynamical clauses of
Layer-3B, and the cover-to-target bridges on `Spin(4k)` and the ten central quotients; a thin
two-import bridge links every repaired Wall-1 cold route and single-anchor summable two-loop steps
along `dyadicLastColdSchedule` directly into `UnboundedCold`, unique transmuted `Λ > 0`,
`GroundedYangMills4D`, `ClayCompleteYangMills4D`, and `ClayCompleteFaithfulYangMills4D`, paired
with a terminal-hot refutation (8.5).

### 8.7 Where each name stands

| Names | Module of `LEAN/aperanton/Aperanton/` |
|---|---|
| `isCyclicSCTag20`, `card_all20_three_way_layer3A_partition`, `pullbackFaithfulCarrierOfBijective_laws`, `simplyConnected_faithful_layer3A_unconditional`, `nineCyclicSC_families_layer3A_unconditional`, `spin4k_chiral_vs_dirac_ratios_and_bridgeI_zero`, `sheetTamed_and_bridgeII_measurable_and_sup_bounds`, `MinimalLayer3AGoodEventHyp`, `hlayer3A_transfer_of_minimal_goodEvent_hyp`, `all20_universalCover_layer3A_master_dichotomy`, `spanningCutSet_fourLayer_clayComplete4D_of_minimal_layer3A`, `centralCover_clusterFree_clayComplete4D_of_minimal_layer3A`, `su2_and_so3_concrete_layer3A_dichotomy_and_j2_weld` | `All20FamiliesLayer3ATransferMasterWeld4D` |
| `covPullbackRawField_kinematic_and_refl0`, `primary18_covPullback_cellRefl0SymPartner_eq_self`, `hrefl_sc_and_hdiff_refl_of_covPullback_collar13_and_bridges`, `centralCoverClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`, `centralCoverClusterFree_of_freeBaseTowerClass_and_16clauses`, `trivialKer_bridge1_zero_and_spin4k_freeBaseTower_layer3B`, `CentralCoverFreeTowerLayer3BAtLatticeLimitHyp`, `centralCoverClusterFreeAtLatticeLimit_of_freeTowerClass`, `su2_so3_and_spin8_wall3A_ratios_and_slope`, `centralCover_freeTower_clayComplete4D_of_separatedShell_or_combesThomas`, `all20_wall3A_and_freeTowerLayer3B_master_weld` | `All20FamiliesCentralCoverFreeTowerAndUVWindowWeld4D` |
| `all20_faithfulCarrier_subtractedPlaqCombo_subWeibull_mgf_evenBox`, `all20_faithfulCarrier_dual_and_stress_moment_dichotomy_evenBox`, `schedule_quintic_invSpacing_ceiling_of_condPlanarSquare`, `dyadicLastColdSchedule_quintic_bound_and_meanSubtractedTower_laws` | `All20SubtractedTowerWeibullAndLastColdMultiplierDischarge4D` |
| `mcBallCondExpect_sub_eq_duhamel_collarCov_of_radius`, `mcGoodEvent_hann_and_shell_of_collar_plaqCov_decay`, `piG_ker_le_pi_ker_and_faithful_auxLoop_dichotomy`, `mcRelBoxCondExpect_quotient_sub_sheetTamed_piG_le`, `mcFreeAlpha_disjointBalls_bridgeI_and_bridgeII`, `hypercube18_cellRefl0SymPartner_eq_self_exact`, `hypercube18_latticeMixedSchwinger_signedPerm384_equivariant`, `mcFullyCenteredRenormTower4D`, `mcFullyCenteredRenormTower_primary_expect_eq_zero`, `cellRefl0SymPartner_reflPair_twoPoint_nonneg_and_pos`, `lattice_shortDistance_ope_of_siteCorr_ope_kernel` | `MultiChannelCurvedUVAndOPEDischarge4D` |
| `outright_kind5_signs_and_all22_kind6_of_kroneckerEquiv`, `freeBaseTower_outright_kinds123`, `hrefl_sc_asymp_freeBaseTower_of_fullMeasureCollar_clause13`, `layer3BClusterFree_of_freeBaseTower_freePUV_and_kroneckerEquiv`, `layer3BClusterFree_of_freeBaseTowerClass_and_remaining13DynamicClauses`, `tunedHypercubicReflWiredTower4D`, `twoLoopBetaSchedule_polyBounded`, `tunedHypercubicReflWiredTower4D_classLaws_and_cellRefl0` | `FreeBaseTowerClassLayer3BReduction4D` |
| `CurvatureChannelTag4D`, `tagWickPhase`, `minkowskiTrace_wickPhase_eq_neg_euclidSum`, `covarLorentz_mat_vs_invMat_refutation`, `displacedPlaqMonomial`, `displacedPlaqMonomial_gauge_inv`, `pathHolonomy4D_gaugeTransform`, `closedLoopPolyCombo`, `closedLoopPolyCombo_gauge_inv`, `latticeCurvQuadRaw_gauge_inv_and_symm`, `su3_closedLoop_imTrace_nontrivial`, `integrable_offDiag2_mul_radial`, `oneLoopBetaSlope4D_su2_eq_su2OneLoopStep_div_log2`, `MultiChannelCurvatureFieldSystem4D`, `vacuum_and_mean_cluster_full_of_jw1`, `ShortDistanceAsymptoticFreedomClause4D`, `ConservedContinuumStressTensorClause4D`, `ShortDistanceWilsonOPEClause4D`, `ForwardTubeHolomorphyClause4D`, `ClayCompleteYangMills4D`, `ClayCompleteFaithfulYangMills4D`, `ClayYangMillsStatement4D`, `ClayYangMillsUniformCarrierStatement4D`, `ClayFaithfulYangMillsStatement4D`, `clayYangMillsUniformCarrier_implies_statement4D`, `clayYangMillsStatement4D_implies_grounded_exists`, `clayFaithfulStatement_implies_statement4D`, `jw2_c_beta_log_pos_and_twoLoop_eq_51_121`, `lambdaYM_unique_and_twoLoop_ratio`, `jw4_scalar_identity_af_implies_t7_div`, `zeroPseudoscalar_refused_by_jw1`, `oneScalarCopy_refused_by_jw1_parity`, `zeroWightmanMixed_refused_by_jw1`, `deadPolyTower_refused_by_jw1`, `finiteRankChannelTower_refused_by_jw1`, `freePowerLaw_r_neg8_refused_by_jw2`, `nonConservedStress_and_quantumTraceAnomaly_jw3`, `poincare_diag_deriv_re_eq_zero_and_real_without_I_refused`, `gaussianWick_and_zeroIdentityOPE_refused`, `zeroOPECorrelator_refused_by_jw4`, `discontinuousDegenerateTube_refused_by_cp10`, `clayComplete_U_poincare_strong_continuous`, `clayComplete_wightmanFieldOp_covariant_domain`, `clayComplete_equalTime_exponential_cluster`, `clayComplete_refutes_gff_by_ursell4_and_af_log`, `clayComplete_admits_wilsonCutoffOPE`, `g2_classical_tier_and_spin4k_cp9_witnesses`, `u2_refused_by_cp9_faithful` | `ClayCompleteJaffeWittenTarget4D` |
| `pair_characteristic`, `energy_of_fourier_support`, `joint`, `energyLaw`, `energyLaw_spec`, `energy_support_all`, `energy_support_perp`, `energyLaw_unique`, `energy_vacuum`, `energySpectrum`, `vacuum_in_energySpectrum`, `energySpectrum_bound`, `bounded_excitation`, `finite_positive_mass` | `FullEnergySpectrum4D` |
| `word`, `field`, `field_word`, `field_vacuum`, `field_adjoint`, `fieldDistribution`, `translate`, `translate_word`, `translation_covariance`, `spacelike_commute` | `MixedDomainFields4D` |
| `clayComplete4D_of_subExpMGF_fourLayer_at`, `layer3BSubExpMGFAtSchedule_of_freeBaseTowerClass_at`, `clayComplete4D_of_one_cold_twoLoop_schedule_and_reduced_forms`, `clayStatements4D_of_one_cold_schedule_per_group` | `FinishLineOnEveryReducedFormAtOnceWithTheEntryBoxFromDecimation4D` |
| `completeTheory_of_one_cold_box_and_sandwich`, `clayStatements4D_of_one_cold_box_per_group` | `OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D` |
| `twoLoopStepOf`, `twoLoopOrbitOf`, `section5ThresholdOf`, `faithfulOneLoopSlope_pos_bridge`, `swapDefect4D_nonneg_of_carrier`, `swapDefect4D_double68_of_carrier`, `GroundedSection5RGPolymerStep4D`, `GroundedPowerTolerantOrbitStep4D`, `GroundedSummableTwoLoopColdChain`, `Wall1GroundedColdRoute4D`, `coldOrbit_of_grounded_power_tolerant_step`, `groundedColdChain_of_single_anchor_and_rgStep`, `groundedColdChain_of_wall1`, `transmutation_and_unboundedCold_of_groundedColdChain`, `clayComplete4D_of_groundedColdChain`, `clayComplete4D_of_exact_repaired_wall1_chain`, `clayComplete4D_of_repaired_wall1`, `clayComplete4D_of_lastCold_and_repaired_rgStep`, `not_wall1Grounded_of_terminal_hot` | `RepairedWall1ClayCompleteBridge4D` |
| `diagonal_decay`, `FourScalarBounds`, `MixedBoundsForCarrier`, `complete_on_one_torus_sequence`, `mixed_of_one_free_tower`, `complete_on_diagonal` | `OnePhysicalTorusSequence4D` |
| `kottwitzPairQ_eq_pairQ`, `kottwitzPairQ_integral_right_iff`, `centreCharactersDual`, `centreCharactersDual_apply`, `pi1CharactersDual`, `pi1CharactersDual_apply` | `LanglandsCentreDualityRootDatum` |
| `hnf_exp_one_entry_zero`, `hnfFreeCount_eq_sum_sub_choose`, `tamagawa_satake_powerSeries_reciprocity` | `SatakeGLn` |
| `btStep_involutive`, `btSphere_product_laws`, `btHecke_eq_heckeSeq` | `BruhatTitsTreeHecke` |
| `hurwitz_transfer`, `hurwitzTheta8Coeff_eq` | `HurwitzTransfer` |

---

## References

[1] K. G. Wilson, Confinement of quarks, Physical Review D 10 (1974), 2445–2459.

[2] W. E. Caswell, Asymptotic behavior of non-Abelian gauge theories to two-loop order,
Physical Review Letters 33 (1974), 244–246.

[3] D. R. T. Jones, Two-loop diagrams in Yang–Mills theory, Nuclear Physics B 75 (1974),
531–538.

[4] A. Jaffe and E. Witten, Quantum Yang–Mills Theory, Clay Mathematics Institute Millennium
Prize Problems (2000).

[5] K. Osterwalder and R. Schrader, Axioms for Euclidean Green's functions, Communications in
Mathematical Physics 31 (1973), 83–112.

[6] K. Osterwalder and R. Schrader, Axioms for Euclidean Green's functions II, Communications
in Mathematical Physics 42 (1975), 281–305.

Claude (Anthropic) was used to assist the development of this research.
