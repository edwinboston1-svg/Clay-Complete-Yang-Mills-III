# The star charge of the simple cycles, and the odd windings at the second rung

Paper calculation on III/master after [the page on degree ten](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md#L1)
(c2ca0f73cb) and [the page on the windings](WindingObstructionsAndASignedRelativeSpinCutForWilsonBoxes4D.md#L1) (4347c43039).
Kinds of statement: **[L]** a theorem of the library, **[P]** a proof on paper, **[N]** a number of a program, with what it rounds.
There is no new Lean declaration here. The programs are in
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/level0_1226`.

* **The star charge [P].** At every coupling $\beta\ge0$, on every slice of even side at least four, a simple cycle of $n$ links of
  **any winding** has a conditional trace mean of at most $2\Lambda(\beta)^{\lceil n/4\rceil}$, with $\Lambda\le .4769$ for
  $\beta\le .48892$. One colour of links gives $2(.65143)^{\lceil n/4\rceil}$.
* **The three tests that are left [P, N].** With this charge on the cycles of twelve links and more, the tests of the page on
  degree ten read $m_{12}+x\,s_{12}\le .025604,\ .029943,\ .023182$ at $K_6,K_4,K_3$, in the place of $.011974,\ .018057,\ .012167$.
* **The odd windings.** Their diagonal terms are positive at every coupling, after centering as before it. The star charge and the
  three tests carry them in full. In the window those of the residual list, through degree ten and for the simple cycles to length 14, cost
  at most $1.5\cdot10^{-4}$ of $x^2\ge .0501$. Read at larger couplings, the same numbers fail from $\beta\approx.93$ to $1.01$ on through
  these terms alone. Each quantifier is in section 4.

## 1. Letters

$\chi=\operatorname{Re}\operatorname{tr}$ of SU(2), $v_t=\exp(t\chi)/Z(t)$, $R_m(t)=\int v_t\chi_m/(m+1)$. The slice is
$(\mathbb Z/N)^3$, $N$ even, $N\ge4$, with $\pi\propto\prod_p v_\beta(U_p)$ on its links. A simple cycle $\gamma$ of $n$ links has the
feature $\Psi_\gamma=R_1(\beta)^{n/2}\chi(H_\gamma)$. Its winding parity is $p(\gamma)\in(\mathbb Z/2)^3$, and it is **odd** if
$p(\gamma)\ne0$. The window is $I=[.48890,.48892]$. There $R_1(\beta)<.23527$, one free link has a level of at most
$b=R_1(4\beta)<.65143$ (root 2024), and two consecutive sides of a square, all other links fixed, have a level of at most $.4769$
([the proof](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L551)). $\Lambda(\beta)$ is the larger of two numbers:
the largest level of two consecutive sides over all values of the other links, and $R_1(4\beta)^2$. All these numbers increase with
$\beta$.

## 2. The star charge

**Lemma 1 (four classes of sites) [P].** Put $\kappa(x)=(x_1+x_2,\ x_2+x_3)$ modulo two.

1. Every step along a link changes $\kappa$.
2. Every square has one corner in each of the four classes.
3. The stars (six links each) of two different sites of one class have no common link, and no square has links of both.

*Proof.* A step along the axis 1, 2 or 3 adds $(1,0)$, $(1,1)$ or $(0,1)$ to $\kappa$, which is 1. The four corners of a square in the
plane of two axes differ from the first one by $0$, by the two steps and by their sum. The steps are two different nonzero elements of
$(\mathbb Z/2)^2$, so these four are all its elements, which is 2. A square that has a link of the star of $x$ has $x$ as a corner. If it
had links of the stars of $x$ and of $y$ it would have two corners in one class, against 2. A common link would join $x$ and $y$, against
1. $\square$

**Lemma 2 (star charge) [P].** Let $\beta\ge0$ and let $\gamma$ be a simple cycle of $n\ge4$ links, of any winding. Then at every value of
the links outside $\gamma$
$$
 \big|\mathbb E_\pi[\chi(H_\gamma)\mid\text{links outside }\gamma]\big|\le 2\Lambda(\beta)^{\lceil n/4\rceil},\qquad
 \mathbb E_\pi\big(\mathbb E_\pi[\Psi_\gamma\mid\text{links outside }\gamma]\big)^2\le
 4R_1(\beta)^n\Lambda(\beta)^{2\lceil n/4\rceil}. \tag{1}
$$

*Proof.* The cycle visits $n$ different sites, so some class is visited at $k\ge\lceil n/4\rceil$ of them. Each visit has two links of
$\gamma$ in the star of the site. Fix all other links. By Lemma 1 no square has links of two of these stars, so the $k$ pairs are
independent. A pair at a turn is a pair of consecutive sides of one square. The mean of its word is a level of at most $\Lambda$ times an
element of SU(2). A pair on a straight visit has no common square, its two links are independent, and its level is at most
$R_1(4\beta)^2\le\Lambda$. The pairs stand in $k$ separate places of the word, so the mean of $\chi(H_\gamma)$ is the product of the levels
times a trace of SU(2). Averaging over the links of $\gamma$ that were held keeps the bound. $\square$

The proof uses neither the winding of $\gamma$ nor a subtraction of a mean.

## 3. The sums at side four, and the three tests

The lengths six to fourteen are summed over every cycle with its best set of runs of one, two or three consecutive sides
($.65143,\ .4769,\ .38$) that no square connects, and at most one averaged single link, as in
[section 3 of the page on the separated cycles](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L223). The lengths 16 to 64
use (1) and that page's count of closed walks without a return of the lengths two, four and six. The rows are sums over the cycles by the
number of odd winding directions. **[N]**, integers rounded up at the scale $10^{30}$.

| lengths | none | one | two | three |
|---|---:|---:|---:|---:|
| 12 and 14, best runs | .000332 | .000858 | .000627 | .000097 |
| 16 to 64, stars | .001038 | .002950 | .002779 | .000853 |
| 12 to 64, the charge in use on the page on degree ten | .018228 | .051087 | .047669 | .014667 |

`star_rooms.cjs` reads the certificate of the page on degree ten from its file, runs it as it stands up to its vector `C[12]`, puts the
first two rows in the place of the third, and runs its recursion over the separated unions as it stands. With the page's own vector it
returns the page's own two numbers, $.098510$ and $.132900$. With the rows above, the norm over the eight parities of the conditional means
of everything but the nonseparated assignments of degree twelve and more is

$$
 s_2\le .042373,\qquad\text{with the single cycles of six and eight links}\quad s\le .083725 .
$$

The two inequalities of [section 5 there](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md#L308), unchanged, give

| $K$ | $x$ | the test $m_{12}+x\,s_{12}\le$ | on the page on degree ten |
|---|---:|---:|---:|
| $K_6$ | .2428 | .025604 | .011974 |
| $K_4$ | .2417 | .029943 | .018057 |
| $K_3$ | .2240 | .023182 | .012167 |

for $\beta\in I$, side four, periods two and four. $m_{12}$ and $s_{12}$ are the sums defined there. They are inputs of these tests.

**The same end without the mixed pairs [P].** Let $\tau$ be the norm of the centered kernel of the assignments of degree twelve and more in
$K_4$. The norm of the whole centered kernel is at most $.0782$ for the four-cycles, plus $h$ for the rest through degree ten, plus $\tau$,
plus the two tails of [the full-period comparison](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L390). The paid sums
give $h^2\le.005526+.002713+.074452\,h$, so $h\le.135333$. The comparison asks for at most $.2838$ after the division by $1.13$, so
$\tau\le.1066$ is enough for $A_0(2)<31/200$. By the sector bound inside the list of degree twelve and more, this follows from
$$
 m_{12,12}+.1066\,s_{12}\le .010187 ,
$$
where $m_{12,12}$ has only the ordered pairs with a common link and **both** degrees at least twelve. No pair with a degree of at most ten
enters. The separated unions of degree twelve and more cost at most $.011032$ in the norm of their conditional means, by the first two rows
above and the recursion over the unions, and this is taken off in the number on the right.

## 4. The odd windings

### 4.1 At every coupling and every even side

* **Mean zero.** The change of sign of the links across one cut keeps $\pi$ and changes the sign of an odd feature. For a straight line this
  is root 2330, `integral_line_eq_zero`, at every coupling and on a slice of any sides **[L]**. For every odd cycle **[P]**.
* **The diagonal term is the raw second moment.** For an odd $\gamma$ the centered variance is
  $\operatorname{Var}\Psi_\gamma=R_1(\beta)^n\,\mathbb E_\pi\chi(H_\gamma)^2$. Centering takes nothing from it.
* **It is positive at every coupling.** With $f$ mutually free links on $\gamma$, by $\chi^2=1+\chi_2$ and
  [the page on the windings](WindingObstructionsAndASignedRelativeSpinCutForWilsonBoxes4D.md#L117),
$$
 R_1(\beta)^n\big(1-R_2(4\beta)^f\big)\le\operatorname{Var}\Psi_\gamma\le R_1(\beta)^n\big(1+3R_2(4\beta)^f\big). \tag{2}
$$
* **At least $R_1(\beta)^n$ for a cycle that a reflection keeps [P].** Let $\theta$ be the reflection in the two planes $x_a=k$ and
  $x_a=k+N/2$, and let $\gamma$ be a path $\alpha$ in one half followed by $\theta\alpha$ backwards. Then
  $\chi_m(H_\gamma)=\sum_{ij}D_{ij}(\alpha)\overline{D_{ij}(\theta\alpha)}$ for the matrix entries $D_{ij}$ of index $m$, so
  $\mathbb E_\pi\chi_m(H_\gamma)\ge0$ by reflection positivity, and $\mathbb E_\pi\chi(H_\gamma)^2=1+\mathbb E_\pi\chi_2(H_\gamma)\ge1$. The
  straight lines are of this form.

### 4.2 Where they stand in the tests, and what they cost in the window

The covariance of two features of different parity is zero. In the kernels, in $m$ and in $s$ the eight parities are summed apart. The
conditional means of odd cycles enter $s$ by (1), as raw second moments. The one place where a centering gain is used is the union of
elementary squares, of parity zero. For two parallel lines, also of parity zero, no such gain is taken. **[N]**, $\beta\in I$, side four:

| diagonal terms of odd features | number | sum of their squares | stands in |
|---|---:|---:|---|
| straight lines, length 4 | 48 | $\le1.81\cdot10^{-3}$ | the four-cycle kernel, $.0782^2=6.12\cdot10^{-3}$ |
| simple cycles, length 6 | 1152 | $\le1.33\cdot10^{-4}$ | the paid overlaps, $8.24\cdot10^{-3}$ in all |
| length 8 | 26592 | $\le9.4\cdot10^{-6}$ | the same |
| length 10 | 544128 | $\le5.9\cdot10^{-7}$ | the same |
| lengths 12 and 14 | 186148864 | $\le3.6\cdot10^{-8}$ | $m_{12}$ |

In the certificate of the page on degree ten, run whole with two counters added, the ordered overlaps of odd parity are
$7.44\cdot10^{-4}$ of $8.24\cdot10^{-3}$, and their diagonal terms $4.3\cdot10^{-5}$. In the conditional means, $.040870$ before the higher
spins, parity zero alone is $.039643$ and the seven odd parities together $.009939$.

### 4.3 From which coupling on the numbers of the tests fail

The tests are statements for $\beta\in I$ and one box. This table reads **the same numbers** at larger couplings. The left sides are sums of
squares, so the diagonal terms (2) alone bound them from below. **[N]**, integers rounded down on intervals of the width $.001$ up to
$\beta=5$, then the 48 straight lines of index three with $48R_3(5)^8>.0948$. Side four, periods two and four.

| number | terms used | fails for **every** $\beta\ge$ |
|---|---|---:|
| the norm $.0782$ of the four-cycle kernel | the 48 lines | .7036 |
| $h\le x$, $x=.224,\ .2417,\ .2428$ | odd cycles, lengths 6 to 14 | .930, .941, .942 |
| the right side $.04318248$ of the test (11) | odd cycles, lengths 10, 12, 14 | .987 |
| $K_6,K_4,K_3$ of the page on degree ten | odd cycles, lengths 12 and 14 | .955, .976, .956 |
| $K_6,K_4,K_3$ of section 3 | the same | .994, 1.002, .989 |

The rows for (11) agree with [section 2 of the page on the windings](WindingObstructionsAndASignedRelativeSpinCutForWilsonBoxes4D.md#L117),
where the grid point $.990$ is named.

**The star charge has a coupling range of its own, and it ends earlier.** Summed over the simple cycles through a link it converges, at every
side at once, as long as $\mu R_1(\beta)\Lambda(\beta)^{1/2}<1$, with $\mu$ the growth of the walks without a return of the lengths two, four
and six. The factor is $.781$ at $\beta=.4889$ and reaches one at $\beta=.593$ for the sides from eight on, at $.602$ for side four **[N,
floating point]**. This limit comes from the number of long cycles of every winding.

### 4.4 The box itself, and the cold condition

Write $A(\beta,L)$ for `swapDefect4D` of SU(2) at the side $L$. The box of the tests is $L=2$, $A(\beta,2)=A_0(2)$.

* **At a fixed side the inequality itself fails at large coupling [L].** For every $L\ge1$ there is $c>0$ with
  $c\,\beta^{3/2}\le\exp A(\beta,L)$ for **all** $\beta\ge1$ (root 225, `su2_exp_swapDefect_ge_three_halves`). With a number **[P]**:
  $A(\beta,L)<31/200$ asks for $\beta<6L$, and at $L=2$ for $\beta<9$
  ([section 3 of the page on the windings](WindingObstructionsAndASignedRelativeSpinCutForWilsonBoxes4D.md#L166)). So the tests stop at
  $\beta\approx1$ where the inequality is not yet decided, and neither can hold for all couplings in one box.
* **The part of the windings is bounded at every coupling and every side [L].** $A$ is the defect of the sector of parity zero plus a bracket
  of the ratios of the odd sectors to it, and the bracket is at most $2\log8$ (root 233, `Asu2_eq_neutral_add_flux`,
  `su2FluxBracket_le_two_log_eight`). The growth with $\beta$ at a fixed side is that of parity zero (root 258, `su2NeutralDefect_hot`).
  The physical quantity divides the odd traces by the trace of parity zero at the same coupling. The numbers in 4.3 are absolute.
* **The cold condition has the side after the coupling.** `ColdCoupling` at $\beta$ asks for one $L$ that may depend on $\beta$. In the box of
  side $2L$ with the period $L$ the diagonal terms enter with the power $L$. The straight lines give $12L^2$ terms between
  $R_1(\beta)^{2L^2}$ and $4^LR_1(\beta)^{2L^2}$. For **every fixed** $\beta$ this tends to zero as $L\to\infty$, since $R_1(\beta)<1$, and so
  does the sum over all odd simple cycles, which have at least $2L$ links: at most
  $\sum_{n\ge2L}24L^3\,5^{n-1}\big(4R_1(\beta)^n\big)^L$ **[P]**. The coupling from which on the lines alone exceed $.0782^2$ moves with the
  side **[N]**: $.704,\ 1.561,\ 2.542,\ 5.078$ at $L=2,3,4,6$, and above $7$ from $L=8$ on.

| order of the quantifiers | odd windings |
|---|---|
| one box and one set of numbers, all couplings | fails, by 4.3 for the numbers and by root 225 for the box itself |
| $\beta\in I$, side four | carried in full, cost in 4.2 |
| each coupling, then a side that may grow with it | the diagonal terms tend to zero with the side |

## 5. Programs

Run in the folder named above, with Node. All of them passed with exit code 0 on 2026-12-26 between 22:56 and 23:21 EST.

| command | what it does | time |
|---|---|---:|
| `node stars_check.cjs` | Lemma 1 on side four by enumeration, the levels in fixed point | 1 s |
| `node cycles_with_stars.cjs 6,8,10,12,14` | every simple cycle with its best runs; the rows .043423, .026894, .000539 for six and eight return | 11 s |
| `node long_and_unions.cjs` | lengths 16 to 64 by the stars, and by one colour as a control | 7 s |
| `node star_rooms.cjs` | section 3 | 6 s |
| `node odd_windings.cjs` | the counts, the costs, the thresholds of the lines | 1 s |
| `node odd_share.cjs` | the odd share in the overlaps, on the certificate of the page on degree ten | 39 s |
| `node audit_4347.cjs` | the counts by free links and the thresholds for lengths 10 to 14 | 16 s |
| `node star_range.cjs` | the coupling range of the star charge, floating point | 63 s |
