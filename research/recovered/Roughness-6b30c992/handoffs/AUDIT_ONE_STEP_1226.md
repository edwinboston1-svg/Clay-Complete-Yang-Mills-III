# Audit of the one-step theorem and of the chain theorem (2026-12-26)

The field: the four-point conjunct of the second premise of the end theorems of SU(2) (roots 2769, 2908),
clause `0 < δ4 ≤ ‖ursellCumulant4 …‖` of `CoverCorrelatorsLayer2AHyp` (root 2718).

Words. CHECKED: a theorem of the library (its root is named) or of one of the eighteen modules of this
set (all of them roots; section 8). CARRIED: a hypothesis of the statement for which no
theorem gives the instance that the chain of levels needs.

## 1. The statements

* ONE STEP, `abs_mean_nearQuadratic_of_links` (module
  TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D). For a function
  `Ψ` of the links of a cluster, `|Ψ| ≤ S₀`, within `E₀` of a quadratic function `q` of their
  logarithms on the near set, and with one value along a gauge change, under the law of ALL links
  off the tree in the coarse field `V`:

      | E Ψ − ( number free of V + q(z', z') + response of the rest at Hess · z' ) |
        ≤ S₀ (3σ + 5(η + η₁) + 5 tiltErr + 4τ) + E₀ (4ε³ + 2 tiltErr) + quadErr ,

  `z'` the coordinates of the second move, the lift of the coarse field after a gauge change.
* THE CHAIN, `NearBlocks.abs_block_sub_le`, `NearBlocks.abs_step_sub_cutPart_le`, `near_of_steps`
  (module ABlockThroughAChainOfMeansReadsARegionAtTheNearFieldsOfEveryDepth4D). A block through any
  number of levels is, at the near clean fields of every level `i ≥ i₀`, the function given level by
  level within `24 g u_i H_i`; one step from the start level sees that function cut off to the near
  clean fields within `(25 g u_(i₀+1) + 3v) H_(i₀+1)`; and the bound `|A_i − m_i| ≤ H_i / 4` at the near
  fields closes over the levels.
* CLEAN FIELDS IN A FIBRE, `su2_oneLink_against_ball`, `exists_uniform_clean_mean`,
  `exists_clean_frequency`, `no_clean_field_above_a_rough_plaquette` (module
  CleanFieldsInTheFibreOfABlockStepAtEveryOutsideAndTheirFrequency4D): section 5.

## 2. The hypotheses of the one-step theorem

| hypothesis | what it asks | what gives it | state |
|---|---|---|---|
| `hL` | logarithm chart of the group near the unit | `exists_linkChart`, every compact connected simple group | CHECKED |
| `H`, `hsize` | the lifts of the cluster and of the coarse field, cut to finite sets | `UnitForm.exists_setLifts` | CHECKED from `UnitForm` |
| `hN` | the potential is read as two moves within `η` | `nearMoves_of_links` | CHECKED from `UnitForm`, the third derivative near the unit and `FarPart` |
| `hsym` | the Hessian is symmetric | `UnitForm.symm` | CHECKED |
| `hτ` | weight of the boundary of the near set | `boundary_formNear` with the Haar mass of a small ball (`carrier_ball_mass_ge`) | CHECKED from the floor of the second derivative |
| `hP`, `hΨ`, `hΨb` | the potential is continuous; `Ψ` is measurable with `|Ψ| ≤ S₀` | the weight of every level is continuous (root 845); a mean of a bounded function is bounded | CHECKED |
| `hg`, `hh`, `hg'`, `hh'`, `hs`, `hs'`, `hE` | the two moves of the coarse field are within `ζ` of the unit at the cluster, their forms at most `s₁`, the tilt by the second at most `ε` | a coarse field that is near the unit round the cluster after one gauge change; away from the cluster nothing is asked of it here | numbers, for a near coarse field |
| `hr`, `hϑ`, `hϑ₁`, `hϑ₂…`, `hζ`, `hm`, `hδ` | an order of the radii: `2ϑ₂ + 2r ≤ ϑ₁ ≤ ϑ₀`, `8ζ ≤ ϑ₂`, `s₁ + 144 m ϑ₂² ≤ δ` | free choice | numbers |
| `hd`, `hδt`, `hε`, `hη` | smallness of numbers | `κ ≥ (864 K Λ³)²` for the near radius `Λ κ^(-1/2)` and `K` coordinates | numbers |
| `hcut` | the linear form that the coarse field puts on the cluster is Hess · z of the first move, within `η₁` | gauge invariance and the tail of the lift: `abs_back_sub_moveCo_le`, `exists_family_abs_mean_nearQuadratic` | CHECKED (root 2909) |
| `hσ` | share of the fields that are not near round the cluster | healing of the step at every outside (root 2860) for a fine weight with the cleaning bound | CHECKED for one step above Wilson's weight; CARRIED for a composite of steps and above a level |
| `hΨg` | one value along the gauge change | gauge invariance of `Ψ`; the gauge change is constant on the trees of the finest level | CHECKED at the finest level by definition |
| `hΨq` | nearly quadratic one level before | the statement itself one level before | induction |

The hypotheses of `UnitForm` for the chain potential: smooth and critical at the unit (roots 2690,
2813); floor of the second derivative (`chain_coercive`, root 2762), all CHECKED. The rows of the second
derivative and the third derivative near the unit, FREE OF THE DEPTH, are now one-step theorems of the
class of the levels: after `m` steps the third order comes back with half its constant (root 2879,
`exists_third_step`) and the form at the unit field with a squared error (root 2883,
`exists_form_step`). Both are for a region with at most a power of `log κ` free links, the other links at
the unit, and both ask that the far configurations of the region are rare (`regionFar ≤ e³/2`): that
number was CARRIED until 02:04 EST of 2026-12-27. (Both roots stand on the fast path: their probe and forged claim are owed.)
SINCE THEN (root 2906, `far_le_rough_add`, `exists_third_step_of_rough`, `wilson_regionFar_le`, with probe and forged claim):
the share of the far configurations is at most the chance of a rough finest field plus
`exp(n · linkPrice + δ₀ + δ − 192 a₀ s²)`, `n` the number of the free links, when the fine potential is at most `c + δ₀` at the
finest fields with plaquettes within `s₀` and at least `c − δ` at those within `s` (`CleanBounds`) and the lifts of the coarse field
are the unit at the frozen links. For a chain of steps above WILSON'S WEIGHT both bounds and the gap at rough fields are
theorems: there the row is CHECKED. Above a level two inputs take its place: the chance of a rough finest field, and the
spread of the potential at clean fields.
`FarPart`: CARRIED, the influence through clean collars at any values elsewhere; it is also what leads
from a region to the whole lattice. Root 2885 (entered 2026-12-26, with probe and forged claim) has an
influence at ANY outside: for independent links with local factors between `ω` and one that are one at
clean links up to a height `n` (`RareRough.abs_costMean_sub_le`). The coarse links given the fine field are
of that form; the fine links given the coarse field are not. So it reaches `FarPart` through a weight that
is written with an explicit cost of its coarse plaquettes, and not directly.

ONE QUESTION IN FOUR PLACES. `hσ` above, `regionFar` of roots 2879 and 2883 (by root 2906), `RareRuns.run` and
`RareRuns.dirty` of section 3 all ask how rare a rough field is at a level, at every outside. One step
above Wilson's weight root 2860 answers it.

THE OUTSIDE. No fine link is frozen in this law. The outside of the cluster is the coarse field
alone, with any values far from it; far data enter by `FarPart` and by `hσ`.

## 3. The hypotheses of the chain theorem

| hypothesis | what it asks | state |
|---|---|---|
| `NearBlocks.near` | the bound of the block at the near fields of the levels BEHIND the start level | supplied by `near_of_steps` |
| `NearBlocks.on` | at a clean field `a_i` is the one-step mean of `a_(i+1)` within `δ_i` times the mean of `|a_(i+1) − m_(i+1)|` | CARRIED: relative locality of one step |
| `RareRuns.run` | `k` rough levels right behind a near field have the mean at most `(v^k)²/2`, any values elsewhere | CARRIED; one level is root 2860 above Wilson's weight |
| `RareRuns.dirty` | the fields of level `i` that are not clean have the mean at most `u_i²` from a near clean field | CARRIED |
| `Shares.fall` | `2 g u_(i+1) ≤ u_i` | numbers; `shares_of_fall` |
| `hone` | the one-step estimate of the cut function within `H_i / 8` | the one-step theorem of section 1 |

Three places changed by the audit. (a) The bound `near` was asked at the start level too: circular; it
is asked for `i₀ < i` alone. (b) Runs were asked from every field: they are asked from near fields
alone, and the runs from a deeper level follow (`StepChain.runs_behind_le`). (c) The relative share
`δ_i · step(|a − m|)` stands in the place of an oscillation: on rough fields the two differ, and the
relative form is the one that a perturbation of a probability kernel gives.

## 4. Where a floor stands

| role | place | effect |
|---|---|---|
| A | inside one step, additive, once | harmless |
| B | a relative share of a deep level | multiplied by the growth `g` at each level: it has to fall by `2g` per level. `floor_carried`: a share `ε` of the last step alone, all other steps exact, gives `ε g^(n+1)/4` at the start |
| C | the tail of the second derivative at the unit (`UnitForm.row_sum`) | from the influence through collars and the third derivative at half the rate; a floor there is a lower bound of the tail and breaks the weighted row sum |
| D | the layer recursion | no additive floor |
| E | the probability that fewer than `n + C (l − i)` collars are clean | has to fall like `(2g)^(-2 depth)` |

A floor `exp(−c κ_i)` would serve role B if the sharpness grows by `b` per level and `c b ≥ log(2g)`
(`floor_of_running`). THE KERNEL DOES NOT GIVE SUCH A FLOOR. Turn the fine field by one `g` at the 16
sites of one block. This is a gauge transformation: no fine plaquette changes, and exactly the eight
coarse links at the block change, at the price `8 a |g−1|²` (computed: 8.00000 at the unit, 7.87 at links
at the distance 0.05; `s20a/block_turn.cjs`). A link that leaves the block is out of the near set once
`|g−1| > r₀/32`, so the chance that a given block is not near is at least about `exp(−a r₀²/128)`, at
every cost of the levels. Hence `c ≤ (a/κ) r₀²/128`, and role B would ask `(a/κ) r₀² ≥ 128 log(2g)/b`,
which is 4134 at `g = 32`, `b = 0.1288`; the admitted values give at most 0.005. (The bound is the one of
`DOCS/QUANTIFIER_ORDER_OF_THE_COST_COEFFICIENT_AND_THE_SWITCHES_2026-12-26.md`, section 4, checked here
on a second road.)
IN THE KERNEL since 23:09 EST: root 2893, `price_le_of_stapled_box`. For stapled kernels with ANY further costs, at every step,
depth and coarse field: if the turn of one block by some `g` leaves the set `A` of near fields, and the chance of not being in
`A` is at most `exp(−P)` with `P ≥ log 2`, then `P ≤ 16 |a| B + log 2`, `B` a bound of the class function. For SU(2) that is
`P ≤ 32 a + 0.7`, and at `a = κ/1024` it is `κ/32 + 0.7`. So no cost, whatever its coefficient, restores the floor.
AT EVERY OUTSIDE since 01:35 EST of 2026-12-27: root 2905, `exp_half_le_of_stapled_box_held`. Hold any links that have no end in
the block, at any values: the chance of not being in `A` is still at least `exp(−16 |a| B)/2`. This is the form in which the healing
of a step (root 2860) is asked, so the mismatch does not depend on which links an outside freezes.

So role B is served by the number of clean collars alone, and dropping the floor is needed there and
not a matter of choice. What this asks of the clauses of section 3: `RareRuns.run` holds a CONSTANT
`v` with `4 g v ≤ 1` and is not touched; `RareRuns.dirty` and `Shares.fall` ask a share that falls by `2g`
per level, so the clean set of a level has to be defined by a COUNT of clean collars that grows with
the depth, and never by "this given block is near".
`kept_rough`: a rough field that the steps keep has the probability `p` at every level and the
block `p s g^(n+1)`: a run has to pay at every level, so single rare levels are not enough.

## 5. The uniform conditional cleaning note against the law of one step

The page `DOCS/UNIFORM_CONDITIONAL_CLEANING_2026-12-27_SKYDIVE.txt` compares a bad event with a clean
one by a probability kernel `K_w` supported on the clean event with `E(y) ≤ E(x) + a` and
`μ K_w ≤ M μ|_C`: then `P(C) ≥ 1 / (1 + M e^a)`.

THE LAW. In root 2860 the law is the mean over the links of `S` with the density
stapled kernel (sharpness `a₀ κ`, coarse field `V`) times the fine weight `W`, normalized; the links
off `S` are any values `U`, the tree links are at the unit. The event is `e₀ ≤ cellEnergy(V, z₀)`.

THE BRIDGE. `integral_le_of_cleaning` (root 2761) is the bad-to-clean bound of the page with the
kernel "resample the links of the region that the field chooses from fixed small balls":
`M = Σ_j m^(−#R_j)`, `a = log q_j`. The domination `μ K ≤ M μ|_C` is the Haar mass of the balls, a power
of `κ`. The energy condition is the pointwise bound of the integrand on the region, and `a` is
negative: `−κ a₀ e₀ / 8` up to powers of `κ`. So the kernel comparison applies to the law of one step,
stands in the library, and is used by root 2860.

POINTWISE AND CONDITIONAL. `hclean` of root 2761 and `CleanedWeightLe` of root 2860 are inequalities
between VALUES of the weight at two fields. A lower bound of the conditional mass of the clean event
is a statement about a mean. The second follows from the first; the first does not follow from the
second. For the weight of a level, which is itself an integral over the finer fields, the pointwise
inequality is a ratio of two partition functions, and a kernel comparison at the finer level is one
way to it.

WHICH LINKS ARE FROZEN. In root 2860: the tree links (value 1) and every link off `S`; `S` holds
ALL non-tree links of the blocks within the distance `k₀` of `z₀`.

THE EXAMPLE OF SIX PLAQUETTES. One movable link `(x, 0)`, `x = 2z + (1,1,1,1)`; the value −1 at `(x,1)`,
`(x,2)`, `(x,3)`; the unit elsewhere. The tree links are at the unit, so the outside is admissible in
the tree gauge. The six plaquettes at the link are based in the cell `z`; their deficits are `d − t` and
`d + t` in pairs and add to `6d = 12` for SU(2) at every value. Hence `cellEnergy(V, z) ≥ 12` for every
`V`; the strict clean event `cellEnergy < e₀` is empty for `e₀ ≤ 12`; Wilson's weight is constant in the
link, so nothing is gained and nothing is paid. It is no counterexample to root 2860: there the
three turned links are non-tree links of the block of `z` and move, and with them the fibre holds a
field with `cellEnergy = coarseSize(V, z)` (`su2_oneLink_against_ball`, both fibres at one outside).
It says that the movable set of root 2860 cannot be reduced to one link, and that the clean event of
a layer is read at the depth `k₀` from the frozen links.

FEASIBLE AT EVERY OUTSIDE, AND THE INFIMUM. With the non-tree links of the blocks within the distance
1 movable, every outside in the tree gauge has a field with `cellEnergy = coarseSize(V, z₀)`, so the
strict event is feasible as soon as `coarseSize < e₀`. The outsides (tree links at 1, `coarseSize ≤ τ`,
`τ < e₀`) are a closed subset of a compact space, so the class is closed, unlike that of the nearby
U(1) family of the page, and the clean mass has a positive infimum (`exists_uniform_clean_mean`), at a
fixed torus, sharpness and weight. By compactness alone that number falls like `exp(−κ D)`, `D` the
oscillation of the action over the movable links; the chain needs the share of the NOT clean fields
to be small, which is root 2860 by the gain of energy with the depth (`exists_clean_frequency`:
share at least `1 − q` for `κ ≥ κ₀(q)`, all outsides, all tori).

ROUGH COARSE FIELDS. Above a coarse plaquette with a deficit greater than `88 e` no fine field is
clean in its three cells, however many links move. Nothing may be asked from a rough coarse field;
the statements of section 3 ask nothing there.

NUMBERS of root 2860 for Wilson's weight, SU(2), `a₀ = 1/1024`, `ρ = 1/2` (computed from the constants
of its proof): growth of the cleaned energy for each ring of blocks 5.6·10^-14; depth
`k₀ = 10^15.5` blocks at `e₀ = 1`; `n₀ = 10^64.8`; `τ₀ = 7.7·10^-11 e₀`; the bound falls below one at
`κ = 10^72.2` (`e₀ = 1`), `10^74.2` (`e₀ = 10^-2`), `10^76.3` (`e₀ = 10^-4`). At `κ` of order one or ten the
bound is larger than one: the statement is one for large sharpness.

## 6. Counterexamples and probes

* 241,624 random chains (finite probability kernels, up to eight levels), 102,093 with all clauses of
  the chain theorem: no violation; the largest `|A − a| / (24 g u H)` is 0.0101, the largest one-step
  error against its bound 0.0742.
* A constant share at the last level, all other steps exact: `g = 2`, share 1/64: 0.5 H at depth 7;
  `g = 32`, share 10^-9: 0.27 H at depth 6. In the kernel: `floor_carried`.
* A rough field that is kept: `p = 10^-20`, `s = 10^6`, `g = 32`: beyond 1/4 at depth 9. In the kernel:
  `kept_rough`.
* The six plaquettes at one link of a 4^4 torus, SU(2), 200,000 random values of the link: the sum
  of the deficits is 12.000000000000 at each, the least value of the largest deficit 2.000006. In the
  kernel: `oneLink_pair_deficits`, `oneLink_cellEnergy_ge`.
* A layer of radius `R` has of the order `R³` cells: with the share `q` of not clean cells it is clean
  with a probability below 1/2 once `R > q^(-1/3)`. A run of collars at fixed `κ` cannot be round.
* The threshold of root 2860 is not returned by one step: the coarse size asked is `τ₀ = 7.7·10^-11 e₀`,
  the energy given is `e₀`. One step does not iterate its own hypothesis; a composite of many steps
  contracts (root 2875: factor at most 1/4 from 81 averages on with no weight, from 1353 on with the
  weight; one step grows in the weighted norm).

## 6a. The energy of a whole chain: what is withdrawn, what is computed

CLAIMED at 21:13 and WITHDRAWN at 21:22 on 2026-12-26: that the coarse plaquettes of a chain of `T`
steps are paid by its energy with a constant free of `T` "for the stapled kernel as it stands". The
inequality with its hand proof is one for the cost `a · stapledPathDeficit`. The kernel is normalised:
`stapledLinkKer = exp(stapledLinkAct)/stapledLinkNorm`.

THE IDENTITY. With `p_i` the 192 path matrices and `M` their mean, the mean deficit at `v` is
`(1/2)|M − v|² + (1/2)(d − |M|²)`, and the second term, the spread, is a quarter of the mean of
`|p_i − p_j|²` over the pairs. It is free of `v`, so `stapledLinkNorm` divides it out and the kernel reads
the fine field through `M` alone (40 random cells: 1.6·10^-13 and 2·10^-14). The weights are the constant
1/192, so no covariance with the derivative of a weight occurs.

THE SPREAD IS NOT PAID UNIFORMLY. At a constant flux every level has the same spread (two for each
coarse cell against the 16 fine cells below it, in units of the flux squared), and the normalised
cost is that of the finest plaquettes alone. So the path cost over the normalised cost is `1 + T/8` at
`κ₀ = a`: 3.5 at `T = 20`. The withdrawn use cannot be repaired by paying for the spread.

THE LINEAR CHAIN WITH THE NORMALISED COST, `W_j = Q W_(j+1) + m_j`, `E = κ₀ |curl W_T|² + a Σ |m_j|²`.
Largest `|curl Q^j m|² / |m|²`: 16, 7.5556, 2.7284, 0.8803, 0.2669 for `j = 0..4`, 8.5·10^-6 at `j = 12`,
ratios falling to 1/4, sum 27.539; the finest term at most 1.0000 for `j = 0..4`. A second road without
momentum space gives 16.0000, 7.5556, 2.7284. Suprema over a grid of momenta: evidence, not a proof.
(Figures 17.7, 25.0, 27.5 printed at 21:17 were wrong: the covariance was paired with the curl at the
opposite momentum. They were sent to no other session.)

ROOT 2486 HAS THIS LINEAR CASE IN THE KERNEL. Its form `iterBlockSchurForm4D` charges
`a · |Y − stapAvg Z|²`, the distance to the mean path, which is the normalised cost to second order, and
for every number of steps it is at least
`min ((1 − 10533 amax/t)/2) ((19/36) amin/(48 (1 + t)))` times the curl form
(`iterBlockSchurForm4D_ge_curl_euclidean`). WHAT PREVENTS THE LOSS there is not the equality of the
weights but two facts (`curlReading_step`): the curl energy of the sixteen-offset average is at most
the one of the field, with the constant ONE (`coarseCurlForm_allOffsetsAvg_le`), and the stapled
average stays within a fixed multiple, 10533, of that energy from it, because their difference
contracts by 17/36 in every step up to a gradient (`StapContracts`). What is carried from level to
level is the split form, the least of `c · curl(A) + κ |Z|²` over `Y = A + Z`, which a step maps to
itself; the curl of the coarse field is taken out of it ONCE, at the end. An equal average over eight
shifts has neither fact.

GROUP-VALUED FIELDS. The cost for SU(2) is `2a(|M| − ⟨M, v⟩)` and vanishes where `M = 0`. The least cost
above a fixed rough coarse field over the sum of its deficits, `κ₀ = a = 1`, side 2 (descent, so upper
bounds of the least cost):

| coarse field | T = 1 | T = 2 | T = 3 | T = 4 |
|---|---|---|---|---|
| one link at −1 | 0.167 | 0.126 | 0.105 | not run |
| every plaquette at −1 | 0.159 | 0.078 | 0.061 | 0.054 |
| Haar random, another field at each depth | 0.248 | 0.156 | 0.158 | not run |
| the linear bound at that depth | 0.059 | 0.041 | 0.037 | 0.036 |

The values fall with the depth, by 0.081, 0.017 and 0.008 in the second row, and stay above the linear
bound. Four depths do not decide whether they have a positive limit.

THE MISSING INPUT, exactly: a number `c_* > 0` free of `T` with
`c_* Σ_p D(W_0, p) ≤ κ₀ Σ_f D(W_T, f) + Σ_j a Σ_l (max_v ⟨M_l, v⟩ − ⟨M_l, W_j l⟩)` for all group-valued chains.

FOR THE AVERAGE OVER ALL SIXTEEN OFFSETS IT IS IN THE KERNEL since 01:17 EST on 2026-12-27: root 2904, `chain_energy_le`, read here at 01:20. For every number of levels, every box and ALL fields with values in a
group with a unitary representation: `Σ_P |W_0(P) − 1|² ≤ 2^66 · 13^4 · (1 + |1|²) · (Σ_p |W_T(p) − 1|² + (1/2) Σ_j Σ_l |W_j(l) − M_l(W_(j+1))|²)`, for averages over paths with one frame for all links at a site and the weight 1/16
for each offset (`chain_energy_le_corner`: all offsets and all orders of the tree). For SU(2) the number is about `6·10^24`. The proof: one pair (offset, order of the tree) serves all links of a loop, so the trees cancel at its corners; squares of
the side `2^k` go to the side `2^(k+1)` one level finer; the step errors enter along the boundary, of the length `2^k` against the area `4^k`; places of large energy are counted once, by cones.
WITH THE NORMALISED COST OF THE KERNEL, for SU(2), it follows in three lines (by hand, 01:20). The theorem admits `|W_j − M| ≤ m_j + spread²` with `(1/2) m_j²` on the right (`chain_plaquettes_le`, `chainSteps_of_framed`). For unit quaternions
`p_t` with the mean `M` and `c = |M| − ⟨M, W⟩`: `|W − M|² = (1 − |M|)² + 2c`, and `1 − |M| ≤ 1 − |M|² = Σ_t w_t |p_t − M|² ≤ spread²`. So `m_j = (2c)^(1/2)` serves, at every field, `M = 0` included: the step cost on the right is `c` itself.
This average is inside the class of the ladders of root 2876, so it can be the average of the block step. None of the ten modules of section 8 needs the stapled average itself.
FOR THE STAPLED AVERAGE the trees at a corner differ with the direction of the link, and that case stays open for
fields in the group. Its linear part, with the coefficient of the curl kept in every step, is the set 1224rq (section 8).

THE RATIO OF THE CURLS (record: `s20a/curl_ratio/RECORD.md`, 22:03 EST). Linear part, one step, `Q` the stapled average:
the largest `|curl Q A|²/|curl A|²` is 17/18 at `(π,π,π,π)` and tends to 1 as the momentum tends to zero. No uniform
gap from one exists (at side `N` the gap is at most `(1/2) sin²(π/N)`, proof by hand), and none is needed: a chain
uses the constant one in every step. Uniform is the gap measured by the gradient of the flux, 1/144 for `Q`
(computed), 1/24 for the sixteen-offset average `B` (IN THE KERNEL, root 2923). And the energy that `B` loses pays for the
distance of `B` from `Q`, with the constant 71/1152 (computed; 6912 in the set 1224rq, from root 2601), so that one step keeps
the coefficient of the curl.
It is the classical part of item 1 of section 7; the powers of `κ` for each rough cell are apart. After
root 2486 it asks the two facts above for fields in the group, and an account of the rough places.

TWO ROUGH FIELDS OF `SU(2)` (22:39 EST; record: section 9 of `s20a/curl_ratio/RECORD.md`). One step at NO cost, each
coarse link `M/|M|`:
* TWO LINKS at one site, all others 1: `Σ D` goes from 36.245 to 63.912, a factor 1.7633, and the rough plaquettes from
  11 to 24. So `Σ D` with the constant one is false for rough fields, and rough places can become more in a step.
* A CORNER, the eight links at one site `g_μ` with `g₁ + g₂ + g₃ + g₄ = 0`: the coarse field is the same corner, up to the
  gauge change `-1` at the site, on every level. `Σ D = 64` at every level and all steps are free.
Neither contradicts the missing input: the finest term pays both. Both contradict an induction that asks `Σ D`, or the
number of rough places, not to grow in each step. In the searches the ratio stays at the linear value up to a total fine
deficit of 15 near one place, and is above one at 25 (coarse side 4, lower bounds).
So the account is by SOURCES: a rough place of the level 0 is charged once, to the cost in its past, and a cell of any
level lies in the past of a bounded number of places of the level 0.

## 7. Open at this instant, and the next step

1. THE CLEANING BOUND OF THE WEIGHT OF A LEVEL: numbers `c`, `K`, `ρ`, `C` free of the level with
   `CleanedWeightLe (W_j) κ_j c K ρ (C log κ_j)` on the balls of radius at most `k₀`, for every level `j`.
   It is checked for Wilson's weight (`c = 1`, `K = 768/ρ²`, `b = 0`). One step returns the gain
   `a₀/2 ≤ c/2048`, so a finite number of levels can be passed and not all. Sections 2 (`hσ`) and 3
   (`run`, `dirty`) read it.
   (a) IT IMPLIES THE INEQUALITY OF SECTION 6a, so that inequality is necessary for it (proof by hand). Let `W`
   be the weight `n` steps above Wilson's on a fixed torus, all sharpnesses in fixed ratios to `κ`, `b = C log κ`.
   Take `U` the unit off `B`, `Y = 1`, `ε = 0`: `W(U) ≤ exp (b #B - κ c Σ_(p in B) D(U,p)) W(1)`.
   From above: a normalised stapled kernel has a density at most `C' κ^(dim G / 2)` for each link (small ball
   from below), so `log W(1) = O(log κ)` at fixed `n` and torus. From below: its normaliser is at most the
   exponential of the largest exponent, so near a chain of least cost `I_n(U)` the integral that defines `W(U)`
   is at least `v exp (- κ (I_n(U) + δ))` with a volume `v = v(δ) > 0`. Divide the logarithms by `κ`, let `κ → ∞`,
   then `δ → 0`: `c Σ_(p in B) D(U,p) ≤ I_n(U)`. It is not sufficient: `I_n` holds no entropy.
   So this necessary part of item 1 is a theorem for the average over all sixteen offsets (root 2904, section 6a). WHAT IS LEFT OF ITEM 1
   THERE IS A VOLUME: the integral over the fine field near a rough place against the one near a clean place, with a
   factor `λ < 1/4` for each rough place that a step carries on (section 6 (c) of the page on the multiscale estimate).
   (b) So the table of section 6a bounds the constant from above: on the coarse torus of side 2 with equal
   sharpnesses `c ≤ 0.054` at four levels, by the explicit chain below the field with every plaquette at `-1`.
   (c) A LOSS THAT IS ADDED IN EVERY STEP DOES NOT PASS ALL LEVELS. If a step keeps `c` and adds `C log κ_j` to `b`, the
   sum over `T - j` levels is at least `C (T - j) log κ_j`. What the growth of `κ` returns in a level is
   `0.1288 c D` for `SU(2)`, a constant. So the loss has to be charged to the blocks that are rough at the
   level where it occurs, and the sum of the losses along the history of one rough place has to stay below what that
   history pays. THE CORNER OF SECTION 6a IS THE BOUNDARY CASE: it keeps one rough block at every level at no step
   cost, so no fixed factor by which the number of rough blocks falls holds for every field. For the corner a level
   pays `0.1288 · 64 = 8.24` from the growth of `κ`, and at least `log 144 = 4.97` from the directions in which it is
   unstable (to first order, by hand), against `log 16 = 2.77` for the places of the next finer level. So a loss that is a
   number at each level is admitted there, and a loss `C log κ_j` at each level is not.
   (d) THE LAW OF THE LEVEL IN THE PLACE OF EVERY OUTSIDE (desk, 22:20). The sets `N i`, `C i` of the chain theorem
   are any measurable sets, so fields from which rough levels are likely may be counted as not near, if
   they are few in the law of the level. In the mean square of these laws one step is a contraction and
   its errors add. This does not remove the growth `g`: of a cell function of the level `i` the level `i₀` reads
   the part `g^(-(i-i₀))`, in the mean square as in the largest value, so an error made at the level `i` has
   to be of that size. With a count of clean collars that grows with `i - i₀` the question becomes: is the
   chance that `k` given collars are rough at most `p^k`, in the law of the level alone? That is weaker than
   a bound at every outside, and it follows from the cleaning bound of item 1.
   (e) THE ENERGY OF A LEVEL IN ITS OWN SHARPNESS (desk, one loop). A recursion that carries the least cost `E_j(V)` of a chain
   with the FINEST sharpness `κ_T` asks too much: for a smooth `V` on a large box `E_j(V)` tends to `κ_T S(V)`, `S = Σ D`, while the
   weight of the level falls like `exp(- κ_j S(V))`. An inequality `W_j(V) ≤ W_j(1) exp(- (1-δ) E_j(V))` would ask
   `κ_j ≥ (1-δ) κ_T`, against `κ_T = κ_j + 0.1288 (T-j)` for SU(2). With all sharpnesses divided by the one of their level
   (`E_j = κ_j E*`) the energies still pass from step to step, and the growth `(κ_(j+1) - κ_j) E*` is left over: for an
   instanton, `S = 4π²`, it is `5.08 = (22/3) log 2` in a level, which is its volume factor.
   (f) ROUGH PLACES THAT ARE CARRIED ON ARE A QUESTION ON THE KERNELS ALONE. From fine to coarse the steps are a Markov
   chain with explicit normalised kernels; so the chance that a cluster of ANY given fine field is still rough after `n`
   steps needs no bound on the weight of a level. Computed for SU(2) (`s20a/survival/RECORD.md`, evidence): 64 Haar random links
   leave 15.9, 1.7, 0.0004 rough places after 1, 2, 3 steps of the stapled average at the concentration 1000, summed over
   the 16 positions; started exactly on the corner of section 6a, at the concentration 10⁴: 1, 1, 1, 0.37, 0.007, 0.00008. The
   noise of the kernel moves a field off the corner, and the expansion then removes it. What is missing for a proof:
   clusters of every shape in surroundings that are clean and curved (a constant flux with `D = 0.24` raises the second number by a factor of at most 2).
   (g) A STEP THAT BYPASSES SMALL ISOLATED ROUGH CLUSTERS (desk, 23:47, a proposal, by hand; section "A block step that carries no isolated rough place" of `ANSWERS_AND_ROUTE.md`). No average that is
   a continuous function of the field removes every isolated rough place (for SU(2), by degrees): the corner is one instance. If the base points
   and the paths near a small isolated cluster are moved away from it, it leaves no trace, because in four dimensions a loop outside a ball
   bounds a disc outside it; near larger clusters the usual step of range 3 halves their diameter. Then every rough place that is
   carried over about `log₂(8 s)` levels has two marked places behind it, and THE NUMBER OF ROUGH PLACES OF ALL LEVELS TOGETHER IS AT
   MOST A CONSTANT TIMES THE ENERGY OF THE CHAIN, which is false for the usual step (the corner). The losses `C log κ` of (c)
   are then paid by the energy once. At clean fields the step is the usual one, so the class of a level is not changed.
   (h) THE ROUTE TO ITEM 1 (2026-12-27, 00:07 EST; the state at 01:57 is in (i)). `DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`
   (read whole here) answers the one question of section 2, how rare a rough place is given ANY field off a ball of a fixed radius `d`, by a
   recursion over blocks of `m` steps of (g): `q_j(d) ≤ ν_j + φ_j + N² q_(j+m)(d)²`. By hand it follows from three statements: H, one cluster
   is healed in `m` steps with constants free of `m` (sets 1224rs, 1224rt, section 8; FALSE with a bound for each noise, since a coherent noise `c₄ r₁`
   gives the flux `2^m c₄ r₁`: to be proved with a bound for the sum of the squares of the noises); E, the filling of a ball with the power 3/4 of the energy
   of its boundary layer (it uses that the group is simply connected and is false for U(1)); Q, the class of a level read at two clean fields
   that agree off a region. The step of the class is the fourth; the recursion and the class are one induction. Given a coarse field `V` the coherent flux
   has to be stated relative to `V`, which forces a flux itself: at most 0.273 of its own at a plaquette of the next level for `a ≤ κ`, and 1.06 at `a = 100 κ` (computed, linear part; `s20a/forced_flux`). No bound on the weight of a level
   at a rough field is used, so `CleanedWeightLe` is asked in this form only and not at all fields. A SECOND ROAD is the count of (g): the
   rough places of all levels together are at most a constant times the new ones, set 1224rr (IN THE KERNEL, root 2922). A THIRD: an average whose
   offset-0 line is framed by small loops does not copy a corner with `g₁+g₂+g₃+g₄ ≠ 0`, so a fixed number of steps pays a power of `κ`; by hand and
   numerical, sets 1224jy and 1224ka of the line on the chain energy.
   (i) THE STATE OF THE FOUR STATEMENTS OF (h) AT 01:57 EST ON 2026-12-27.
   H HAS A PROOF BY HAND from root 2904 and the repair of a cube, for fields in the group, commutators included, all constants free of `m` (section "Statement H from root 2904 and the repair" of
   `ANSWERS_AND_ROUTE.md`). The kernel is the usual one read at a repaired fine field: `k'(U, V) = Σ_m w_m(U) k(R_m(U), V)`, the marks `m` drawn with chances
   that are continuous in `U`; it has two thresholds, `r` for a repair and `r' = c₅ r` for the extent of a cluster. Three Lean texts stand under it: the repair of a
   cube (set 1224rv), the laws of the kernel and of the levels of its ladder (set 1224rs), the rule from marks to cubes with the statement that a region whose marks lie close together is
   clean or untouched after the repairs (set 1224rw); their first compile is in the hold that runs next. Not written in Lean: the induction over the levels and the bound of the squares (set 1224rt).
   E HAS A PROOF BY HAND for SU(2) with constants free of the scale, by the line of the recursion (message of 01:39 EST), which writes it in Lean with the base case: for
   Wilson's SU(2) law the chance of a rough plaquette is at most `κ^C exp(- c κ)` at every field outside a ball of a fixed radius.
   Q AND THE STEP OF THE CLASS are what is left without a proof by hand: the class of a level read at two clean fields that agree off a region, the chance `φ_j` of a coherent
   flux of the energy `c₃ r²` near a place that has no mark, at every outside and relative to `V`, and the return of the class from the level `j + 1` to the level `j`. Roots 2885, 2895 to 2897, 2902
   and 2903 (influence through clean walls, the normaliser of a step with a cost) are the theorems they start from.
   (j) THE STATE AT 06:42 EST ON 2026-12-27; it replaces the words on Lean texts in (h) and (i).
   H IS WRITTEN IN LEAN, for fields in the group, commutators included: `healed` (set 1224rt: IN THE KERNEL, root 2920). Nothing is asked of the finest field in a ball of the radius `2^n₀`; for every number of levels
   `m ≥ n₀ + n₁ + k₁` the plaquettes of the region of the coarsest level are at most `r/2`. It stands on the chain energy (root 2904), the repair of a cube (set 1224rv: IN THE KERNEL, root 2910), the kernel that repairs first
   (set 1224rs: IN THE KERNEL, root 2914), the rule from marks to cubes (set 1224rw: IN THE KERNEL, root 2917) and the cones that meet no repair (set 1224rx: IN THE KERNEL, root 2919). Its linear part with the coherent chain that refutes the form with a
   bound for each noise: set 1224ru, IN THE KERNEL, root 2921. THE NUMBERS are free of the level and of the ball, and small: at `w₀ = 3`, `s = 24`: `rc = 42501 r'`, `r' = 10^(-35.3) r`, `ε = 10^(-127.1) r²`, `r ≤ 3.8·10^(-14)`
   (`s27a/numbers.cjs`). WHAT IT STILL ASKS OF THE LAW OF THE LEVELS IS ONE CHANCE: that the squares of the noises at clean places pass `ε`.
   TWO HYPOTHESES OF `healed` WERE CHANGED AFTER ITS FIRST CLEAN COMPILE (03:22 to 03:32 EST). (1) The noise of a step is the distance of the drawn link from the average BEYOND `spread²`: the average of elements of the group is not in the group, and for SU(2) `1 − |M| ≤ 1 − |M|² ≤ spread²`
   at every coupling, so a bound from the average itself fails for fields at the threshold `r` in the hole. Root 2904 allows `spread²` in every step. (2) The noise is asked at the places of `NoiseNeeded` alone. Both are weaker hypotheses; the proof is the same.
   THE CHANCE, by hand for SU(2) and ANY fine field: `P(Σ n² > ε | finest field) ≤ (2√2)^N' exp(−k ε/4)`, `N'` the number of the links of the region at the `m` levels, below `7.6·10^59·16^n₀` for `m = n₀ + 43` (`handoff_1227/c917.md`, section 5, item 1). It is small from `k` of the order `10^188·16^n₀/r²` on.
   E: its one-box part is root 2907; the filling of a box with one constant for every side is root 2911 (`exists_filling_of_box_small`), the field cut off round a box root 2913 (`exists_cut_off`). The growth lemma and the base case are the sets 1222qm, 1222qn. STATEMENT F WITH A HOLE IS NO LONGER NEEDED: the hole is resampled first (root 2912, `chanceOn_le_of_resampled`), at the
   chance `q` at every outside (that line, 02:48 EST); H still allows the one cube.
   ROOT 2906 AGAINST ROOT 2907: `hand_20261210b/handoff_1227/c917_roots_2906_2907.md`: one norm (`gd = √2 · defect` for SU(2)), one condition of smallness (`η/L²`), the estimate of one cube that they give together under
   Wilson's law, and what does not fit: root 2906 holds the other links AT THE UNIT, root 2907 at any values; the rate of the constant of root 2907 is not in its statement; root 2911 has one constant for every side.
   THE RECURSION AT 05:23 EST (its page, sections 11.3 to 11.10, read whole here): Q, F given `V` and the exchange across a clean layer follow BY HAND from the class at clean fields. WHAT STAYS A HYPOTHESIS IS (N): at every clean field the second derivative of `F_j` within `η κ` of that of the least chain energy, the third at most `C κ`, both with exponential
   fall and constants free of the level, and the running `κ_(j+m) − κ_j ≥ b > 0`. Read on the way: the two rough conditions on the lengths in Theorem B of that page contradicted each other at `16 c = c₁ = c_F` (found on two roads at 05:2x, repaired there).
   STATEMENT R (its section in `ANSWERS_AND_ROUTE.md`, by hand): for a threshold `r₁ = (log κ)^(−p)` the class at every clean field follows from the exchange and the class near the unit field, whose one-step theorems are roots 2879 and 2883. So (N) is asked near the unit field alone, on regions of at most `(log κ)^A` links. (Q1 of that page asks more, a second derivative of `F − κ S` below every power of `1/log κ`; the first version of statement R overlooked that the boxes of Q1 grow with `1/r₁`. The recursion page has the repair.)
   SINCE 06:25 EST (section 11.11 of that page; master ledger, commit 26264c20ca): (N) follows by hand, one road, from two inputs: (K), the classical tower over coarse fields with small plaquettes (one least chain, its lifts, a coercive energy; its finest plaquettes a fraction `λ_m` of the coarse ones, `λ_m ≤ C 2^(−θ m)` on that page; `C 4^(−m)` is what its step 1 (ii) needs, last section of `ANSWERS_AND_ROUTE.md`), and (G_m), over such a coarse field a chain of `m` steps that is rough or far from the least chain near a cell can be changed nearby so that the weight gains `exp(c κ T_r²)`; `2^m` a power of `log κ`, all constants at most powers of `m`. Neither has a written proof. The running is read by the floor of section 11.9 alone, and where a statement counts levels.
2. The influence through clean collars at any values elsewhere, for the derivative of the potential
   of a level (`FarPart`, `UnitForm.rows`, `NearBlocks.on`). `FarPart` is a mixed difference of the joint potential across the layer `Λ \ Λ'` near the unit, so an instance of
   the exchange of the recursion page (sections 11.8, 11.9): by hand it follows from (N).
3. `hcut`, the linear form of the coarse field on the cluster, is no longer open: root 2909 gives it from the gauge
   invariance of the chain potential and the lift equation.

THE BOTTLENECK IS 1, and in it (G_m), then (K), from which (N) of (j), the class of a level at clean fields, follows by hand. (Until 05:23 this line named the pair Q and the step of the class, until 06:41 (N) itself.) What they give is the chance of a coherent flux at every outside, relative to the
coarse field, with constants that return at every level. 2 is read at near fields, where the class of the levels is a statement on derivatives.

## 8. The modules of this set and their state

| root | set | module | what it holds | names | state |
|---|---|---|---|---|---|
| 2886 | 1224gv | LawOfAFewClustersFromTheRatioOfTwoFibreIntegrals4D | the law of a few clusters | 34 | 22:23 EST, `018a32fe90`; probe 34 standard, 0 axiom-free; forged claim refused |
| 2887 | 1224gw | PairAndFourthCumulantOfFourClustersUnderAMixtureOfCoarseFields4D | the pair and the fourth cumulant of four clusters | 37 | 22:27 EST, `10088f156c`; probe 37 standard, 0 axiom-free; forged claim refused |
| 2888 | 1224gx | LawOfAFewSetsOfLinksUnderAPotentialOfLinkFieldsNearTheUnit4D | sets of links under a potential near the unit | 62 | 22:32 EST, `c76e8d16bf`; probe 62 standard, 0 axiom-free; forged claim refused |
| 2889 | 1224gy | LiftsOfAFewSetsOfLinksFromACoerciveSecondDerivativeAtTheUnitField4D | lifts from a coercive second derivative | 41 | 22:37 EST, `1597b6490f`; probe 40 standard, 1 axiom-free; forged claim refused |
| 2890 | 1224rl | EveryFunctionOfASetOfLinksThatConstantRotationsKeepHasAResponse4D | every function that constant rotations keep has a response | 80 | 22:43 EST, `5cefbfdb4d`; probe 80 standard, 0 axiom-free; forged claim refused |
| 2891 | 1224gz | TheLawOfAClusterTiltedByALinearFormIsTheLawOfTheMovedField4D | a tilt by a linear form is a move | 43 | 22:48 EST, `4d10b1697b`; probe 43 standard, 0 axiom-free; forged claim refused |
| 2900 | 1224rm | TheMeanOfANearlyQuadraticFunctionOfAClusterOfLinksReadsTheLiftOfTheCoarseField4D | THE ONE-STEP THEOREM | 52 | 00:29 EST, `2be8400b2b`; probe 52 standard, 0 axiom-free; forged claim refused |
| 2924 | 1224rn | ABlockThroughAChainOfMeansReadsARegionAtTheNearFieldsOfEveryDepth4D | THE CHAIN OF MEANS | 54 | 06:06 EST, `d6592c1a89`; probe 54 standard, 0 axiom-free; forged claim refused |
| 2925 | 1224ro | CleanFieldsInTheFibreOfABlockStepAtEveryOutsideAndTheirFrequency4D | clean fields in a fibre | 27 | 06:07 EST, `54d5c6278c`; probe 27 standard, 0 axiom-free; forged claim refused |
| 2909 | 1224rp | TheLinearFormOfACoarseFieldOnAClusterIsTheSecondDerivativeAtItsLift4D | the hypothesis `hcut` derived | 20 | 03:08 EST, `56dccac311`; probe 20 standard, 0 axiom-free; forged claim refused |
| 2923 | 1224rq | FluxesOfAllLevelsOfTheSixteenOffsetAverageAndAStepThatKeepsTheCurlForm4D | the linear energy of a chain, all levels together | 34 | 06:05 EST, `2b0e357610`; probe 34 standard, 0 axiom-free; forged claim refused |
| 2922 | 1224rr | RoughPlacesOfAllLevelsAreCountedByTheNewOnesWhenSmallClustersAreBypassed4D | the count of the rough places of all levels | 37 | 06:04 EST, `03de57685c`; probe 35 standard, 2 axiom-free; forged claim refused |
| 2921 | 1224ru | FluxAtTheTopOfAChainFromTheFinestFluxesAndTheSumOfTheSquaresOfItsNoises4D | the linear part of H; the coherent chain | 28 | 06:03 EST, `db17fcb87b`; probe 27 standard, 1 axiom-free; forged claim refused |
| 2910 | 1224rv | RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D | the repair of a cube with a clean surface | 88 | 03:29 EST, `f187c6bf22`; probe 88 standard, 0 axiom-free; forged claim refused |
| 2914 | 1224rs | KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D | the kernel that repairs first | 45 | 04:25 EST, `eeb95e46ef`; probe 45 standard, 0 axiom-free; forged claim refused |
| 2917 | 1224rw | RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D | the rule from marks to cubes | 43 | 04:40 EST, `bda54672b4`; probe 43 standard, 0 axiom-free; forged claim refused |
| 2919 | 1224rx | ConesThatMeetNoRepairAndTheDecayOfSquaresAroundASmallRegion4D | cones that meet no repair | 15 | 06:01 EST, `e8fadb97a1`; probe 15 standard, 0 axiom-free; forged claim refused |
| 2920 | 1224rt | AnyFieldInABallIsForgottenByAChainOfStepsThatRepairFirst4D | STATEMENT H | 50 | 06:02 EST, `e06049d4fb`; probe 50 standard, 0 axiom-free; forged claim refused |

Every entry ran, under one hold of the Lean slot: the module with a forged claim (refused with one type mismatch), the build of the module in the
library with no error and no warning, the root file as a file of imports, and `#print axioms` for every name (only `propext`, `Classical.choice`,
`Quot.sound`, or none). Texts, logs and the messages of the commits stand under `entry/`. This line pushed nothing; the synchronisation of the repository carries the branch to its remote and replayed it at 04:42 on 12-27.

FAILED COMPILES on the way: `s11a/try6.out` (21:17 to 21:19 EST, 69 errors) and `s11a/try7.out` (22:11 to 22:13 EST, 2 errors, time-outs in one proof); on 2026-12-27 `s11a/try8.out` (00:24, 1 error, 7 warnings), `s25a/join1.out` (02:05, 5 errors, 6 warnings) and `s27a/join3.out` (02:46, 2 errors, 1 warning). THREE ENTRIES WERE STOPPED with the library untouched: 1224rn twice by one linter warning (00:30, 01:01), 1224ro at 02:08, its forged claim having failed by the recursion limit. Each is a
failed build and verifies nothing for the texts with errors; the texts above were entered from later or error-free compiles.

## 9. Who holds which text

| text | line |
|---|---|
| the modules of section 8; this page; `ANSWERS_AND_ROUTE.md`; `s20a/` | this line |
| the classical chain inequality for fields in the group, average over all sixteen offsets (set 1224jy), and that average as a `PathAverage` | the line of the multiscale estimate (agreed 23:26 EST) |
| item (3) of root 2860 for any `PathAverage` (the ratio of the kernel at two fields that differ on a region) | this line, when a step with another average needs it (agreed 23:26 EST) |
| the block step that repairs small clusters first: its kernel and laws (sets 1224rs, rv, rw), statement H with the sum of the squares of the noises (sets 1224rx, rt) | this line (agreed 23:52 EST) |
| the recursion for the chance of a rough place at every outside, the payment of the coarse field, the coherent flux, statement E and the base case (sets 1222qm, 1222qn, root 2907); the class of a level (sets 1222qk, 1222ql), influence through clean collars (`FarPart`) | the coordinating line (agreed 23:57 EST) |
| sets 1224sq, 1224sr, 1224ss | the line of the rungs |
