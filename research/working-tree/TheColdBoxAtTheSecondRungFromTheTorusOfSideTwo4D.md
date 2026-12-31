# The cold box at the second rung of SU(2) from the torus of side two

Wilson's weight `exp(beta chi)`, `chi = Re tr` of the fundamental representation of SU(2), every spin kept, on four-dimensional
tori. This page holds a route from the box of the second rung to the torus `2^4` at THE SAME COUPLING: the statements, their proofs,
a table of numbers in double precision, and the order of the modules. The numbers are an illustration of the route. A number enters
the library only with a proof that the kernel checks.

## 1. The statement aimed at

`Z(a; b, c, d)` is Wilson's partition function on the torus with the time side `a` and the space sides `b, c, d`, and
`A(beta, N) = 2 log Z(N; 2N, 2N, 2N) - log Z(2N; 2N, 2N, 2N)` is `swapDefect4D`. The second rung is the set of couplings
`.48890 <= beta <= .48892`. By `coldCoupling_of_box_under_the_mirrors` (the module of root 2851) one box is enough:

    A(beta, 2) < 31/200   for   .48890 <= beta <= .48892.

A second way to use the same upper bound of `Z(2; 4, 4, 4)` is the centred form of that module,
`su2_coldCoupling_of_centred_mirrors`, whose bar on the excited part is `804/10000`.

## 2. A side of a torus is halved at the price of a mean over central turns

THEOREM 1. Let `G` be a compact group, `L = 2(m+1)` an even side, `M` the other three sides, and let every plaquette carry a weight
that is constant along the first direction: a continuous class function with `w(u^-1) = w(u)` on the plaquettes that contain this
direction, a continuous function that is not negative on the others. Let `A` be a finite abelian group and `c_a` central elements on
the links of the slice, additive in `a`, whose value at the link `(x, i)` depends on `x_i` alone. Then

    |A| Z(2L; M) <= sum over a of Z(L; M)[turned by c_a]^2 .

The turn puts the central element on the plaquettes that leave the time `0`.

PROOF. The partition function is a closed chain of steps with a symmetric kernel `k` and a density `D >= 0`; a turn `T_a` keeps both.
Cut the chain of `2L` steps at two points. Between them stands the kernel `E` of `L` steps, and `L` is even, so
`E(x, y) = int f(x, z) D(z) f(y, z) dz`. For `u_b = f(T_b x, .)` and `v_b = f(T_-b y, .)` the double integral of
`D(z) D(z')` times the square of `sum over b of (u_b(z) v_b(z') - v_b(z) u_b(z'))` is not negative. Written out it is
`2 |A| (sum over a of E(x, T_a x) E(y, T_a y) - sum over a of E(x, T_a y)^2)`. The integral over `x` and `y` with `D(x) D(y)` gives
the statement. No eigenvalue, no character and no sign of a coefficient is used. ∎

The weights of the theorem are free from plane to plane, as long as those on the squares without the first direction are not
negative. So it covers a raised coupling or a raised weight on the squares with a time
side, in particular the weight with the factor `z^m` at the spin `m/2` of the page
`RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md`, and it is the first lemma of that page.

THEOREM 2. Three halvings, one for each space direction. Let `Z[s]` be the partition function of the torus `2^4` with a sign `s_P` on
the squares of the plane `P` at its corner `(0, 0)`, for each of the six planes `P`. Then

    Z(2; 4, 4, 4) <= P = 1/2 sum_{s_03} ( 1/4 sum_{s_02, s_23} ( 1/8 sum_{s_01, s_12, s_13} Z[s]^2 )^2 )^2 .

PROOF. Halve the third direction with the turn of the plane 03, then the second with the turns of 02 and 23, then the first with the
turns of 01, 12 and 13. The turns that are not in use stay on their planes: a turn of a plane that does not contain the direction in
hand sits at one corner for every value of this coordinate, so the weight stays constant along it. ∎

So each of the six planes gives its parity once. If `u_c` is the part of the expansion in characters whose surface winds with the
parity `c` in `(Z/2)^6`, then `Z[s] = sum over c of (-1)^(s.c) u_c`, and `P` is a polynomial in the `u_c` with coefficients that are
not negative. An upper bound of each `|u_c|` is an upper bound of `P`.

## 3. From the torus to its even sites

Write `R_m = I_(m+1)(2 beta) / I_1(2 beta)` and `c_m = (m+1) R_m`, so `exp(beta chi) = c_0 (1 + sum over m >= 1 of c_m chi_m)`.

THEOREM 3. For a family of representations `rho_p`, one for each plaquette of a torus with even sides,

    | int prod_p tr rho_p(U_p) dU |^2 <= prod over the sites v of N_v ,
    N_v = int over the eight half links at v of prod over the squares p at v of tr rho_p(g_l g_l'^-1) ,

where `l, l'` are the two half links of `p` at `v`.

PROOF. A Haar link is `h h'^-1` with two independent Haar elements, one for each end. So a trace around a square is a trace of four
corner elements, each of which reads the half links of one site. Write the traces with matrix entries. The four corners are even,
odd, even, odd in turn, so for fixed indices the integrand is a function of the even half links times a function of the odd ones. The
inequality of Cauchy and Schwarz for the sum over the indices separates them. The sum of the squares of the even factor is a double
integral, and `tr rho(h_l^-1 h_l' k_l'^-1 k_l) = tr rho(g_l^-1 g_l')` with `g = h k^-1` makes it one integral over each site. ∎

For the class sums: with `F(x, y) = sum over m of c_m chi_m(x) chi_m(y)` let `E_c` be the part of the parity `c` of the integral of
`prod_p F(x_p, y_p)` over the 64 half links at the eight even sites, `x_p` and `y_p` the corner elements of `p` at its two even
corners. Then `|u_c| <= sqrt(E_c O_c)`, `O_c` the same with the odd sites, and `O_c = E_c` by a shift.

THE SHAPE OF THE EVEN SITES. Each link has one even end. Each square has two even corners. The squares with the same two even corners
are the four squares of one plane through them: 24 sets of four, the edges of the cell with 16 facets on the eight even sites.

## 4. The mean over a finite subgroup is an upper bound

THEOREM 4. Let `K` be a compact group with its Haar measure, `L` a finite subgroup, and `F(x^-1 y) = sum over i of phi_i(x) phi_i(y)`
with finitely many continuous real functions. Then `int_K F <= mean over L of F`.

PROOF. Let `a_i` be the integral of `phi_i` over `K` and `b_i` its mean over `L`. By invariance `sum a_i b_i = int F` and
`sum a_i^2 = int F`, and `sum b_i^2` is the mean of `F` over `L`. So `(int F)^2 <= int F * mean F`. ∎

THE SITE NUMBERS. For SU(2) as the unit quaternions `chi(u^-1 v) = 2 sum of u_i v_i`, so a product of the functions
`chi(g_l^-1 g_l')` is of this kind on the product of the half links. On the group with the elements `±1, ±i, ±j, ±k` the function
`chi` is `±2` at `±1` and zero else. So for a set `S` of `k` corners at one site, `n` half links met and `c` connected parts, with an
even number of corners at each half link,

    N(S) <= 2^(k - 2(n - c)) ,

and `N(S) = 0` if a half link carries an odd number of corners. On trees of blocks and on single cycles it is an equality.

## 5. The top state from below

`Z(4; 4, 4, 4) >= lambda^4` for the largest eigenvalue `lambda` of the time step on the slice `4^3`, and
`lambda >= <phi, T phi> / <phi, phi>` with `phi` the root of the weight of the slice. In units of `c_0` for each plaquette this is
`q alpha`: `q` is the partition function of the slice, and `alpha` is the mean of the time weights under two independent copies of the
slice. Each choice of spins on the links gives a term of `alpha` that is not negative (a sum of squares). The spin one half on the
four links of one square gives at least `R_1^4 (mean of chi)^2`, and the mean of `chi` on a square of the slice is at least `2 R_1`:
the function `(chi - 2 R_1) exp(beta chi)` has no negative coefficient, and the chain of the slice along a side of the square is a
trace of products of positive operators. With 192 squares in the slice and 16 in a slice of the slice:

    alpha >= 1 + 768 R_1^6 ,   q >= (1 + 64 R_1^6)^4 ,   A(beta, 2) <= 2 (log P - 2 log(q alpha)) .

Pairs of squares without a common link, which share a direction `a` with `x_a' - x_a` in `{0, 2}`, add `.00437` to `alpha` in the same
way.

A SHARPER FORM. Let `f` be the density of the slice law and `K >= 0` the time step over its level, so `alpha = <f, K f>`; on functions
whose link spins are `j_1, j_2, ...` the operator `K` is the product of the `R_(j_l)`, a positive number. By the inequality of Cauchy
and Schwarz for the form of `K`, for every function `h` in finitely many of these spaces

    alpha >= (int f h)^2 / <h, K^-1 h> .

Take `h = 1 + x S + x^2 S^2 / 2` with `S` the sum of `chi` over the 192 squares of the slice and `x = 2 R_1^5`. The upper line is a mean
under the slice law, `1 + x E S + x^2 E S^2 / 2 >= 1 + x s + x^2 s^2 / 2` with `s = 192 * 2 R_1`, because `E S >= s` and
`E S^2 >= (E S)^2`. The lower line is a finite sum over Haar measure. The squares of two different pairs of squares are orthogonal: a
set of one to four distinct squares of the slice has a link that it covers once, since a square of a closed set shares its four links
with four different squares. With `17184` pairs of squares without a common link and `1152` pairs with one,

    <h, K^-1 h> = (1 + 96 x^2)^2 + 192 x^2 / R_1^4
                  + x^4 ( 17184 / R_1^8 + 1152 ( 1/(4 R_1^6) + 3/(4 R_1^6 R_2) ) ) + 48 x^4 / R_2^4 .

At `beta = .48892` (double precision, an illustration): the mean is at least `1.138719`, the lower line is `1.139239`, so
`alpha >= 1.13820` in place of `1.13024`, and the reading falls by `.0281` (the pairs above gave `.0154`). The readings of section 6
become `.0585` for the spin one half with the exact site numbers, `.0609` with the numbers of section 4, `.1211` for `N sqrt(E)` with the empty surface apart, `.1385` for the
largest value for each `k` and `.1421` for the ten round numbers. The bar is `.155`.

## 6. The numbers, in double precision, at beta = .48892

`R_1 = .2352678`, `2 R_1 = .4705`, `3 R_2 = .1128`, `4 R_3 / (2 R_1) = .0386`; `log(q^2 alpha^2) = .3312`. The bar is `.155`.

THE SPIN ONE HALF ALONE (every square with the weight `1 + 2 R_1 chi`):

| site function | even class | one plane | log P | reading | with the pairs |
|---|---|---|---|---|---|
| the exact site numbers | 1.046489 | .013702 | .37451 | .08659 | .07116 |
| `min(1/4, 2^(k-2(n-c)))`, exact at `k = 0, 3` | 1.046506 | | | .08708 | |
| `2^(k-2(n-c))` of section 4 | 1.0466196 | | | .0890 | |
| one number for each `k`: 1, 1/2 at `k = 3`, 1/4 else | 1.0478933 | | | .1194 | |

EVERY SPIN. At a site the higher spins enter as `E(S)`, the sum over the raised spins of their weights times the squares of the site
integrals, and `N sqrt(E)` takes the place of `N`:

| site function | even class | one plane | log P | reading | with the pairs |
|---|---|---|---|---|---|
| `N sqrt(E)` at every site | 1.0765887 | | | .544 | |
| the same, the empty surface apart (1.0003) | 1.050265 | .015252 | .40582 | .14921 | .13377 |
| the largest value for each `k`, the empty surface apart | 1.051142 | .016276 | .41449 | .16655 | .15111 |
| ten round numbers, the empty surface apart | 1.051302 | .016575 | .41633 | .17023 | .15479 |

The ten round numbers are: `1.0033` at the empty site, `.5056` at `k = 3`, `.2816` at `k = 4` (`.2569` if the four corners lie in one
plane), `.17` at 5, `.2614` at 6, `.2667` at 7, `.18` at 8, `.25` from 9 to 11, `.5` from 12 to
16, `1` from 17. Choices refused by the same programs: the empty surface bounded by the product over its sites (`.544`); values `.53,
.30, .20, .28, .30, .25, .35, .5, 1` (`.2168`); the quaternion group of order eight for the spin one (the 24 planes alone give `.035`
in the even class).

WHERE THE ROOM GOES. The excited part of the box itself is small. Of the reading `.0866` of the spin one half, about `.039` is the price of
the three halvings and `.048` that of the top state. The higher spins add `.063` by the product over the sites, against a true effect
of about `.008`.

THE RAISED TIME WEIGHT. With the parities of all six planes and the even sites the sum over the degrees from 12 on is `.0394` at
`z = 1.46` and `.0407` at `z = 1.4875` (`.0542` on the page of the raised weight), and from 10 on `.0839` at `z = 1.46`. For the spin one
half alone, all degrees from 6 on, the centred bound is `.1444` at `z = 1.46` with the exact site numbers and `.1483` at `z = 1.4`
with `min(1/4, 2^(k-2(n-c)))`, both under the `.205` of the premise `hoth` of root 2851. With every spin and the empty surface apart it
is `.2280` at `z = 1.46` and `.2304` at `z = 1.3`.

## 7. The higher spins at a surface

A raised square (spin one or more on it, or three halves where the spin one half stands) is SUPPORTED if its four links are covered by
the surface `S` of the odd spins. A link that `S` does not cover meets none or at least two raised squares. So a set of raised squares
that is not supported closes up over several sites, and its smallest forms have four squares: a plane with the spin one,
`(3 R_2)^4 / 81 = 2.0e-6` each, or a ring on the neighbour of a cube. The product over the sites counts the pieces of such sets at each
site alone, and this is its loss: at the empty site 32 corners of cubes with `(3 R_2)^3 / 9` each make `E = 1.0066`, but a cube of the spin
one has the weight `(3 R_2)^6 / 81`. The table shows what is asked: a bound of the empty surface over all its sites together, and site
values near the true ones for the small surfaces.

THE EMPTY SURFACE, SITE SET BY SITE SET. Let `f_v >= 0` be functions of the labels of the squares at the even sites `v`, each square
at exactly two of them. The inequality of Cauchy and Schwarz, one site after the other, gives

    sum over the labels of prod_v f_v <= prod_v ( sum over the labels at v of f_v^2 )^(1/2) .

Sort the sets of raised squares by the set `W` of the even sites they touch. A square between two sites of `W` is all that is left at
the sites of `W`, so the empty surface is at most

    1 + sum over W, |W| >= 2, of prod_(v in W) kappa_v(W) ,
    kappa_v(W)^2 = sum over the raised labels, not all zero, on the corners of v towards W, of (weights) N_v^2 .

If the planes of `v` towards `W` have one direction in common, the corners form a graph with the two half links of this direction on
one side and `q` half links on the other, and the sum is `int (1 + g)^q - 1` over two copies of the group,
`g = sum over the even m >= 2 of R_m^2 chi_m chi_m'`, with `int g = 0`, `int g^2 = sum of R_m^4` and `g <= sum of (m+1)^2 R_m^2`. For one
plane this is `sum of R_m^4 = 2.0e-6`, for two planes `1.3e-5`. Three planes with three directions carry the corners of cubes,
`1.35e-3`; all six planes `6.6e-3`. The sum over the `2^8` sets `W` is about `2e-4`, and `4.7e-4` if every `kappa^2` is taken three times
too large. In the reading it counts 16 times.

RAISED CORNERS OVER A SURFACE. Let `S` be the corners with the spin one half at a site, `T` corners with the spin one. The 24 unit
quaternions `±1, ±i, ±j, ±k, (±1±i±j±k)/2` are three classes ("colours") over the eight of section 4, and the character of the spin one
is zero between two different colours. The mean of a positive definite function over a class is at most its mean over the eight, so

    N(S, T) <= 2^(k - 2(n - c)) 3^(-(n_T - c_T)) phi(T / S) ,

`n_T`, `c_T` the half links and the parts of `T`, `phi` the number of the assignments of the three characters `i, j, k` to `T` that cancel
at every part of `S` and at every other half link. It is an equality for a chord, for a path of two corners and for every cycle. The
characters of higher spins are dominated by products: `chi_3` by `chi chi_2`, `chi_4` by `chi_2^2 - 1`, in the order of positive definite
functions. With two copies and nine pairs of colours the sum `E(S)` over the spin one is at most a finite mean over the colourings of
the eight half links.

THE BUDGET, with the sharper form of section 5: the reading is `.0609` plus 16 times the excess of the empty surface plus `.694`
times the relative excess of the cubes plus `.051` times the relative excess of the surfaces with ten squares and more. With
`E(empty) <= 1.009` and `E(triangle) <= 1.03` the cubes give `.056`.

## 8. The modules in order

1. `EvenChainsOfKernelsUnderAFiniteGroupOfTurns4D`: Theorem 1. Written.
2. `DoublingOfASideOfTheTorusWithTheTurnsOfItsPlanes4D`: Theorem 2 for every compact group and every even side, for general plane
   weights, and `su2_swapDefect4D_le_torus`: `A(beta, N) <= 2 log P - log Z(2N; 2N, 2N, 2N)`. Written.
3. `TracesAroundThePlaquettesOfAnEvenTorusAgainstTheIntegralsAtItsSites4D`: Theorem 3 for families of representations, then for the
   characters of every spin of SU(2). Written.
4. `MeansOverAFiniteGroupBoundTheIntegralsAtTheSitesOfATorus4D`: Theorem 4 and the site numbers `2^(k - 2(n - c))`. Written.
5. `TorusOfSU2WithSignsAtItsPlanesFromTheSumsOverTheWindingClassesAtItsSites4D`: the 64 class sums, the three means of squares as a
   function of them, and `su2_swapDefect4D_le_of_classes`: bounds `B` of the class sums at the sites at all large cuts give
   `A(beta, N) <= 2 log (three means of B) - log (Z(2N; 2N, 2N, 2N) / c_0^...)`. Written.
6. The top state from below (section 5).
7. The sum over the closed sets of squares of the torus `2^4`, by its 24 sets of four squares: a set is closed iff for each direction
   and each of its two values the parities of the twelve sets of four with this direction, each counted on its two squares at this
   value, form a cycle of the cube of the other three coordinates. There
   are 128 patterns of parities in 9 classes under the symmetries, and `2^45` closed sets.
8. The higher spins (section 7).
9. The box, the coupling and the rung.

## 9. The programs

`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/torus_1227/`: `sectorsEOz.cpp` (written by `mkEOz.cjs`) sums over the closed sets by the
transfer over the even sites and prints the 64 class sums and `P`; `direct.cjs`, `direct2.cjs`, `direct3.cjs` read the box;
`centred.cjs`, `pmod.cjs` read the raised weight; `site_*.txt` are the site functions of the tables. The site sums with every spin
come from `../level0_1226/raise/high_degrees.cpp`. The two modules stand in `../turns_1227/`.
