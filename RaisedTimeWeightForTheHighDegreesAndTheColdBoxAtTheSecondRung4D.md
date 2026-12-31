# A raised time weight for the high degrees of the time step, and the cold box at the second rung

Paper calculation on III/master, after [the page on degree ten](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md#L1)
(c2ca0f73cb). Kinds of statement: **[L]** a theorem of the library, **[P]** a proof on paper, **[N]** a number of a program, with what it
rounds. There is no new Lean declaration here. The programs are in
`STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/level0_1226/raise`.

* **The high degrees [P, N].** For SU(2) with the weight of Wilson, at every coupling $0\le\beta\le.48892$, on the slice of side four: the
  part of the one-step kernel that is made of **all** spin assignments of total degree twelve and more, every spin and every support
  included, has a centred Hilbert–Schmidt norm of at most $.06874$. No cycle and no union of cycles is listed for it. A second evaluation
  with another raise gives $.0542$ (section 11).
* **The cold box [P, N, from L and the lists of low degree].** At every $\beta$ of the window $I=[.48890,.48892]$, the second point of the
  orbit of $1/10$ under the two-loop step, the covariance of the time step has norm at most $.28228$, where the test of the box allows
  $.320694$. So $A(\beta,2)\le .12108<31/200$ for the box with slices of side four, and by root 2850 the coupling is cold. With section 11
  it is $.10925$, and the lists of degree ten are not needed for the box.
* **What is on paper.** Exactly one premise, `hoth`, of a theorem of the library: `su2_second_rung_of_other_choices_mirrors`, root 2851
  (section 8).
* **What the proof is made of.** A larger weight on the time-like squares pays for the degree, three doublings in the space directions
  with the parities of the windings bring the box down to the torus $2^4$, a Cauchy–Schwarz inequality at every site and Hölder's
  inequality with four factors reduce that torus to integrals over $SU(2)^8$, and these are computed for all 1832 classes of a site.

## 1. Letters and statements

$G=SU(2)$ with its Haar probability, $\chi_m$ the character of the representation of dimension $m+1$, $\chi=\chi_1$. The weight of one
square is
$$
 v_\beta=\frac{e^{\beta\chi}}{\int e^{\beta\chi}}=\sum_{m\ge0}(m+1)R_m(\beta)\chi_m,\qquad R_m(\beta)=\frac{I_{m+1}(2\beta)}{I_1(2\beta)}\ge0 .
$$
$R_0=1$, and every $R_m$ increases with $\beta$. $B=.48892$. The slice is $(\mathbb Z/4)^3$ with 192 links $e$ and 192 squares $p$,
$M(X)=\prod_pv_\beta(X_p)$, $Z=\int M$, $\pi=M\,dX/Z$. The one-step kernel is
$$
 J(X,Y)=\int\prod_{e=(x,y)}v_\beta(X_e\,g_y\,Y_e^{-1}g_x^{-1})\,dg=\sum_aJ_a(X,Y),\qquad
 J_a=\int\prod_e(a_e+1)R_{a_e}\chi_{a_e}(X_e\,g_y\,Y_e^{-1}g_x^{-1})\,dg .
$$
The sum runs over all assignments $a$ of a number $a_e\in\{0,1,2,\dots\}$ to every link, and $|a|=\sum_ea_e$ is the degree. $F^c$ is a
kernel $F$ less its two one-sided $\pi$-means plus its full mean, and $\|F\|^2=\iint F^2d\pi d\pi$. $T$ is the operator with the kernel
$J$ on $L^2(\pi)$, and $A(\beta,2)=2\log\operatorname{Tr}T^2-\log\operatorname{Tr}T^4$ is `swapDefect4D` at the side $N=2$.

**Theorem 1 [P, N].** Let $0\le\beta\le B$ and let $H$ be any set of assignments of degree at least $D$. Then
$$
 \Big\|\Big(\sum_{a\in H}J_a\Big)^{\!c}\Big\|\le z^{-D}\sqrt P,\qquad z=1.4875,\quad \sqrt P\le 8.0661 .              \tag{1}
$$
This is $.06874$ for $D=12$ and $.15209$ for $D=10$.

**Theorem 2 [P, N, L].** For $\beta\in I$: $\|J^c\|\le .28228$ and $A(\beta,2)\le .12108<31/200$.

## 2. The raise

In the variable $X_e$, convolution with $(m+1)\chi_m$ is the projection to the functions of spin $m/2$. So on $L^2(dX)$ the kernel $J_a$
is the operator $w_a\Pi_aG$ with $w_a=\prod_eR_{a_e}$, $\Pi_a$ the projection to the spins $a$, and $G$ the projection to gauge invariant
functions. All these commute, and each $J_a\ge0$. For $z\ge1$ put $J^\sharp=\sum_az^{|a|}J_a$. If all degrees in $H$ are at least $D$,
then
$$
 0\le J_H\le z^{-D}J^\sharp\quad\text{as operators.}
$$
$\|J_H\|^2=Z^{-2}\operatorname{Tr}(M^{1/2}J_HM^{1/2})^2$, and $0\le A\le A'$ gives $\operatorname{Tr}A^2\le\operatorname{Tr}A'^2$. The
centred kernel is $QJ_HQ$ in $L^2(\pi)$ with $Q$ the projection off the constants, so centring does not increase the norm. Hence
$$
 \|J_H^c\|\le z^{-D}Z^{-1}\,Z^\sharp(2;4,4,4)^{1/2},                                                                  \tag{2}
$$
where $Z^\sharp(2;4,4,4)$ is the partition function on the torus with the time period two and the space periods four, with $v_\beta$ on
the squares of the three space planes and $v^\sharp=\sum_m(m+1)z^mR_m\chi_m$ on the squares with a time side.

$Z\ge1$: along one direction of the slice $Z=\operatorname{Tr}(D^{1/2}KD^{1/2})^4$ with $D\ge0$ the weight of the squares inside a layer
and $K$ an operator with the eigenvalues $\prod R_m\ge0$ on the gauge invariant functions of a layer. As $K\ge|1\rangle\langle1|$, the
trace is at least $(\int D)^4=(\sum_mR_m^{16})^4\ge1$.

The raise by a time coupling in the place of the factor $z^m$ is in the library: roots 2271 and 2274.

## 3. Three doublings with the parities of the windings

On the torus $2^4$ with the time direction $t$ and the space directions $1,2,3$ write $e_i(m)$, for an assignment $m$ of indices to its 96
squares, for the parity of the sum of the indices over the four squares of the plane $(t,i)$ at a fixed time step and a fixed step in the
direction $i$. $U_e$ is the part of $Z^\sharp(2;2,2,2)$ of the assignments with the parities $e\in\{0,1\}^3$.

**Lemma 1 [P].** If $|U_e|\le\bar U_e$ for the eight $e$, then $Z^\sharp(2;4,4,4)\le P:=c_0^2+c_1^2$, where with sums modulo two
$$
 b_f=\sum_{e_3}\sum_{u+w=f}\bar U_{(u,e_3)}\bar U_{(w,e_3)}\ \ (u,w,f\in\{0,1\}^2),\qquad
 c_g=\sum_{f_2}\sum_{u+w=g}b_{(u,f_2)}b_{(w,f_2)} .
$$

*Proof.* Take a torus with the time period two and the period four in the direction $i$, possibly with a sign $(-1)^m$ on the squares of a
plane $(t,j)$, $j\ne i$, at one time step and one step of $j$, at all places in the other two directions. Its partition function is
$\operatorname{Tr}S^4$, $S=K^{1/2}DK^{1/2}$: $D$ is the multiplication by the real function of the squares inside a layer orthogonal to
$i$, signs included, the same for every layer, and $K\ge0$ has the squares with a side in the direction $i$, whose coefficients are not
negative, together with the projection to gauge invariance. $S$ is self-adjoint and $S^4$ has a finite trace. Let $\Omega$ change the sign
of all time links of the layer at one time step. A square inside the layer has two of these links or none, and $K$ commutes with a change
of sign, so $\Omega$ commutes with $S$. With $\operatorname{Tr}_e$ the trace on $\Omega=(-1)^e$,
$$
 \operatorname{Tr}S^4\le\sum_{e=0,1}(\operatorname{Tr}_eS^2)^2=\tfrac12\sum_{s=0,1}\big(\operatorname{Tr}\Omega^sS^2\big)^2 .
$$
$\operatorname{Tr}\Omega^sS^2$ is the partition function with the period two in the direction $i$ and, if $s=1$, the sign $(-1)^m$ on the
squares of the plane $(t,i)$ at one time step and one step of $i$. Do this for $i=1,2,3$. After the first and after the second doubling
the numbers that are squared are themselves of the form $\operatorname{Tr}S^4\ge0$, so an upper bound for them can be put in. The result
is $\frac12\sum_{s_1}\big(\frac12\sum_{s_2}(\frac12\sum_{s_3}Z^\sharp[s]^2)^2\big)^2$ with $Z^\sharp[s]=\sum_e(-1)^{s\cdot e}U_e$, and
Parseval's identity in $s_3$, $s_2$, $s_1$ turns it into $c_0^2+c_1^2$ with $U$ in the place of $\bar U$. This is a polynomial in the
$U_e$ whose coefficients are not negative. $\square$

## 4. One site

At a site $v$ of the torus $2^4$ there are eight link ends and 24 corners: a corner $c$ is a pair of link ends of different axes, and it
belongs to one square. The 24 squares are different, and each square has its four corners at four different sites.

**Lemma 2 [P].** For every assignment $m$ of indices to the squares
$$
 \Big|\int\prod_p\chi_{m_p}(U_p)\,dU\Big|\le\prod_vN_v(m)^{1/2},\qquad
 N_v(m)=\int_{G^8}\prod_{c=\{l,l'\}\ni v}\chi_{m_c}(h_lh_{l'}^{-1})\,dh .
$$

*Proof.* The integral over one link is the projection to the invariants of the product of the representations of its squares,
$\sum_\alpha|\alpha\rangle\langle\alpha|$ over an orthonormal basis: the vector belongs to one end of the link, its conjugate to the
other. So the integral is $\sum_\alpha\prod_vA_v(\alpha)$, where $A_v$ contracts the eight vectors at $v$ along the corners. The two ends
of a link are different sites, so every index occurs in two different factors, and the Cauchy–Schwarz inequality, one index after the
other, gives $\prod_v(\sum_\alpha|A_v|^2)^{1/2}$. In $|A_v|^2$ the sum over the basis at a link end gives the projection back, as the
integral of the product of the representations over one $h_l$, and each corner closes to $\chi_{m_c}(h_lh_{l'}^{-1})$. $\square$

**Lemma 3 [P].** Let $c_p(m)\ge0$ be the coefficient of $\chi_m$ at the square $p$, and let $S$ be a set of squares, $S_p\in\{0,1\}$, with
an even number of its squares at every link. Put $\omega_p(m)=c_p(m)/c_p(S_p)$ for $m\equiv S_p$ modulo two and
$$
 E_v(S)=\sum_{m\equiv S\text{ at }v}\ \prod_{c\ni v}\omega_c(m_c)\,N_v(m)^2 .
$$
Then the part of the partition function of the assignments $m\equiv S$ is at most $\prod_pc_p(S_p)\prod_vE_v(S)^{1/4}$ in absolute value.

*Proof.* Put Lemma 2 into the sum. The function $N_v^{1/2}$ reads the indices of the 24 squares at $v$, and every index is read at four
sites. Hölder's inequality with the exponent four at every site, in the form of Finner, gives the bound. $\square$

An assignment with an odd sum at some link has the integral zero. So $\bar U_e$ is the sum of the bound of Lemma 3 over the closed sets
$S$ with the winding parities $e$.

## 5. The numbers $E(S)$

A site has 131072 sets of corners with an even number at every link end, in 1832 classes under its 96 symmetries. Everything is taken with
upper bounds of the coefficients at $B$: $R_1\le.23527$, and $R_m$ for $m\ge2$ from the series with an outward factor. All bounds are
increasing in the coefficients, so they hold for every $\beta\le B$.

**The explicit part.** $m_c=S_c+2r_c$ with $r_c\in\{0,1,2\}$. The levels 1 and 2 cost 3 and 8 on a corner of a square with a time side and
4 and 10 on a corner of a space square, and the costs at every one of the eight link ends sum to at most $11$. These are $1350740$ vectors
for every class. $N$ comes from integrals of products of fundamental traces, which are sums over pairings:
$$
 \int\prod_{i=1}^{2k}\chi(hg_i^{-1})\,dh=\frac1{(k+1)!}\sum_{\text{pairings}}\ \prod_{\{i,j\}}\chi(g_ig_j^{-1}),
$$
one link end after the other, and from $\chi_2=\chi^2-1$, $\chi_3=\chi^3-2\chi$, $\chi_4=\chi^4-3\chi^2+1$, $\chi_5=\chi^5-4\chi^3+3\chi$.

**The rest.** A vector that is not explicit is not admitted at some link end $v$. Let $\alpha$ be its six indices at $v$, $\beta$ those at
the opposite link end $\bar v$, and $\sigma$ the other twelve. As functions of the six neighbours,
$A_\alpha(h)=\int\prod_l\chi_{\alpha_l}(uh_l^{-1})du$ are orthogonal for different $\alpha$, with
$\|A_\alpha\|^2=\nu(\alpha)=\dim\mathrm{Inv}(\alpha)/\prod_l(\alpha_l+1)$, and $N=\int A_\alpha A_\beta\prod\chi_\sigma$. Bessel's
inequality gives for the sum over these $\alpha$
$$
 \sum\omega N^2\le\lambda_vX_v,\qquad\lambda_v=\max\omega(\alpha)\nu(\alpha),\qquad
 X_v=\sum_\beta\omega(\beta)\int A_\beta^2\prod_{12}G_c(h_lh_{l'}^{-1})\,dh,\qquad G_c=\sum_m\omega_c(m)\chi_m^2 .
$$
The maximum runs over the vectors at $v$ that are not admitted. $G_c$ has the mean $g_c=\sum\omega_c(m)$, and the coefficient of $\chi_J$,
$J>0$, in $G_c/g_c$ is at most $(J+1)\rho_c$ with $\rho_c=\sum_{m\ge1}\omega_c(m)/(3g_c)$. All other factors have expansions in characters
with coefficients that are not negative, and an integral of a product of characters $\chi_J(h_lh_{l'}^{-1})$ is not negative. So $G_c/g_c$
may be replaced by $1-\rho_c$ plus $\rho_c$ times the point mass that identifies the two link ends, and by $G_c(1)/g_c$ once they are
identified. What is left is $\int A_\beta^2$ with the six neighbours in blocks, and there with
$\prod_{l\in b}\chi_{\beta_l}=\sum_Jn_J\chi_J$ every block $b$ gives $\sum_Jn_J^2\chi_J(g)/(J+1)$, so $X_v$ is an integral of a product of
such class functions. The sum over $\beta$ is taken to the index 9; larger ones cost at most $6\varepsilon X_v'$,
$\varepsilon=\max_{c}\sum_{m\ge10}\omega_c(m)(m+1)^2$, with $X_v'$ the same bound for the 18 corners off $v$, by
$A_\beta^2\le\int\prod_l\chi_{\beta_l}(uh_l^{-1})^2du$.

## 6. The sum over the closed sets

A closed set $S$ on $2^4$ is given by the sets $a$ and $b$ of links of the slice $2^3$ under its odd squares at the two time steps and by
the odd squares $s,s'$ of the two slices. The number of links of $a$ at every site is even, the same for $b$, and
$\partial s=\partial s'=a+b$. For fixed $a$ and $a+b$ the sums over $s$ and over $s'$ are the same number by the reflection of time, so
$$
 \sum_S=\sum_a\sum_{t\in\operatorname{im}\partial}(2zR_1)^{|a|+|a+t|}\Big(\sum_{\partial s=t}(2R_1)^{|s|}\prod_vE_v^{1/4}\Big)^2 .
$$
All $2^{24}$ sets $s$ are visited for each of the 840 classes of the 131072 sets $a$. The parity $e_i$ is the parity of the number of
links of $a$ in the direction $i$ across a cut.

## 7. The numbers

`high_degrees.cpp`, run with $z=1.4875$ and the limits of section 5 (`high_degrees_z1.4875.out`):

| quantity | value |
|---|---:|
| least $N(S)$ | $.015625$ |
| $E(\varnothing)$ | $1.026713$ |
| largest $E(S)/N(S)^2$ and largest rest in it | $57.108$, $53.832$ |
| sums over the closed sets with 0, 1, 2, 3 odd windings | $1.528422,\ .584510,\ .240628,\ .055889$ |
| $P=c_0^2+c_1^2$ | $65.0613$ |
| $P$ without the parities, the eighth power of the whole sum | $1135.91$ |

The bound (1) is $.33652,\ .15209,\ .06874,\ .03107,\ .01404$ for $D=8,10,12,14,16$.

*Rounding.* The arithmetic is in double precision. Every sum has terms that are not negative, with one exception, the step from powers of
traces to characters. A sum along a path of fewer than $10^4$ operations has a relative error below $10^{-11}$, and every class value,
every sector and the final bound carry the factor $1+10^{-9}$. The step with signs is done a second time with plus signs, and $10^{-12}$
of that result is added to the absolute value of the first before it is squared.

*The cut.* The program keeps the indices below 24. Since $(m+1)R_m\le\beta^m/m!$, the first coefficient left out on a square with a time
side is at most $(.48892\cdot1.4875)^{24}/24!<8\cdot10^{-28}$, and two steps in $m$ multiply a term by less than $1/800$. In fractions of
integers the cut changes no sum of the program by more than $4\cdot10^{-19}$ of itself (`cut_test.cjs`); the factor $1+10^{-9}$ pays for it.

## 8. The cold box

$T=v\otimes v+C$ in the space of the features of $J$, $v$ their mean and $C\ge0$ their covariance, $\|C\|_{HS}=\|J^c\|$. The largest
eigenvalue of $T$ is at least $\alpha=\|v\|^2=\iint J\,d\pi d\pi$, and the $k$-th one after it is at most the $k$-th one of $C$. With
$y=\|C\|^2/\alpha^2$ this gives $A(\beta,2)\le2\log(1+y)$.

* $\alpha\ge1+768R_1(\beta)^6>1.13$ on $I$: the 192 squares alone give $192R_1^4(\int\chi(X_p)d\pi)^2$, and $\int\chi(X_p)d\pi\ge2R_1$,
  because $(\chi-2R_1)v_\beta$ has coefficients that are not negative and the trace of a product of two positive operators is not
  negative. So the test holds if $\|C\|\le.2838\cdot1.13=.320694$.
* **[L]** The 240 four-link walks: root 2405, `sum_pairs_four_link_walks_le_classes`, at most $61/10000$ for the squared norm, so $.0782$.
* Degrees six, eight and ten, all spins: [the page on degree ten](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md#L294),
  sections 1 to 4. The ordered near pairs cost at most $.005526+.002713$ and the conditional norm is at most $.074452$, so the norm $h$ of
  this part satisfies $h^2\le.008239+.074452\,h$, which gives $h\le.13534$.
* Theorem 1 for all other degrees: $.06874$.

The three parts add up to $.28228$, so $A(\beta,2)\le.12108$ (`cold_test.cjs`, fractions of integers). Root 2850,
`wilson_box_under_the_mirrors`, takes $A(\beta,N)<31/200$ at one side $N>0$ and gives a side $M>0$ with $A(\beta,M)\le1/80$: the coupling
is cold. For the second point of the orbit this is the conclusion of root 2877.

**What each part is.** Theorem 2 has no hypothesis beside $\beta\in I$, and its parts are of different kinds:

| part | kind | where |
|---|---|---|
| one box under $31/200$ gives a cold box | Lean | root 2850 |
| the 240 four-link walks | Lean | root 2405 |
| the raise, the doublings, the bound at a site, Hölder's inequality, the bound of the rest | proof on paper | sections 2 to 5 |
| $\alpha>1.13$ and the test $.320694$ | proof on paper, fractions of integers | this section, `cold_test.cjs` |
| all assignments of the degrees six, eight and ten | proof on paper with an enumeration in integers | the page on degree ten, sections 1 to 4 and 6 |
| the site sums and the sum over the closed sets | numerical bound in double precision, rounding paid as in section 7 | `high_degrees.cpp` |

**The same in the words of the library: one premise is on paper, the rest is in the kernel.** Root 2851 has the theorem
`su2_second_rung_of_other_choices_mirrors` with one premise, `hoth`: for every $\beta\in I$ and every $N$
$$
 \sum_{i,j}\mathtt{restCoef}_i\,\mathtt{restCoef}_j\,\mathtt{wcov}(f_i,f_j)^2\le\frac{42025}{10^6}\,q^4,\qquad q=\int\prod_pe^{\beta\chi(X_p)}\,dX .
$$
An index $i$ is an assignment with all $a_e\le N+1$ and one entry of its representation, real or imaginary part; `restCoef` is
$\prod_e(a_e+1)R_{a_e}$ and zero on the 240 four-link walks; `wcov` is $q^2$ times the covariance under $\pi$. So the left side is
$q^4\|(\sum_{a\in H_N}J_a)^c\|^2$ with $H_N$ the assignments of degree six and more and all $a_e\le N+1$; the assignment $0$ has a constant
function and the covariance zero. No term is negative, so the cut at $N+1$ only lowers the sum, and the last two parts above give
$$
 (.13534+.06874)^2<.04165<.042025 .
$$
This is `hoth`, proved on paper with programs; with section 11 the left side is below $.03593$. Every step from it to the cold coupling is a theorem
of the library, there with $\alpha\ge1$ in the place of $1.13$. The largest number the premise allows for the high degrees is $.06966$
(`premise_test.cjs`, `premise_test.out`). There is no Lean term for `hoth`. Root 2877 has two other premises in its place, `hnear` and `hrest`;
`hrest` is a sum of variances with the coefficients in the first power, which the bound (1) does not touch, and neither is used here.

## 9. Checks

Every line of this section is of the kind [N]: programs in double precision or integers, no Lean.
`sh run_checks.sh 1.4875 site_sums_z1.4875.txt 68740` builds the programs and runs all of them; its output is `checks_z1.4875.out`, exit
code 0.

* **The pairing rule.** Twelve random choices of indices on the six pairs of four link ends, against the exact sum over the $120^3$
  triples of the binary icosahedral group, which is exact up to the index sum 11 at a link end: largest difference $2\cdot10^{-14}$
  (`site_check.cjs`).
* **The site sums.** A second program with its own order of elimination computes the explicit part of $E(S)$ for 22 sets of corners at the
  cost limit 4 and for 5 sets at the limit 8 with its double raises, 76246 vectors each. All 27 agree with the first program to
  $3\cdot10^{-9}$.
* **The rest.** On all 1832 classes the explicit part at a higher limit stays below the explicit part plus the rest at a lower one, for
  the limits 4, 8 and 11. At most $.0512$ of the rest is used (`ladder.cjs`).
* **The sum over the closed sets, sector by sector.** An enumeration by growth over the links lists the 1132 closed surfaces of at most
  eight squares. The sums by the number of odd windings and of squares with a time side agree with the program on every row
  (`orders_test.cjs`, `closed_surfaces.cjs`).
* **The same sum by a second program** (`second_sum.cpp`): $.06873$ for $D=12$. This comparison found an error in an earlier version of
  `high_degrees.cpp`, a table of 25 powers that was read up to the index 48; the number it had given, $.06662$, was too small. The table
  has 49 entries now.
* **Space coupling zero.** There the sectors of $2^4$ are integrals over eight conjugacy classes. With $z=1.4875$ they are
  $1.011259,\ .195624,\ .025538,\ .001965$ for $0,1,2,3$ odd windings, and the program at the limit 9 gives
  $1.016031,\ .202457,\ .026750,\ .002062$ (`zero_space.cjs`).
* **The doubling.** At space coupling zero and all indices up to three, the partition functions with the space periods $(4,2,2)$ are
  $1.320312,\ 1.003380,\ 1.003380,\ .789421$ for the four pairs of signs, and one doubling gives
  $1.330003,\ 1.009498,\ 1.009498,\ .793474$ (`doubling_check.cjs`).
* **Refused on purpose.** (a) `cold_test.cjs` with $.108$ in the place of the bound of the high degrees ends with an error; the largest
  value that passes is $.107154$. (b) The doubling without the odd sector, at $z=4$: $1.4009\cdot10^{18}$ is below the exact value
  $2.7713\cdot10^{18}$, so the odd sector cannot be left out. (c) Without the parities $\sqrt P$ would be $33.7$ in the place of $8.07$,
  the bound $.287$, and the test would fail. (d) `premise_test.cjs` with $.0697$ in the place of $.06874$ ends with an error.
* **The lists of degree four to ten.** An enumeration that uses the rule at a site alone, an even sum with no number larger than the sum
  of the others, and no cycles or words, finds $5+80+2850+68660$ assignments with one marked link at the degrees 4, 6, 8, 10. The last
  three add up to the 71590 of [the page on degree ten](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md#L397), with the
  same number for every type (`list_check.cpp`, `list_check.out`). The program of that page was run again: exit code 0, all its assertions
  hold (`degree_ten_rerun.out`).

## 10. Run it

~~~sh
cd STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/level0_1226/raise
g++ -O3 -march=native -std=c++17 -pthread -o high_degrees.exe high_degrees.cpp
./high_degrees.exe 1.4875 5 site_sums_z1.4875.txt 11 24 11   # all three parts, 36 minutes with five threads
./high_degrees.exe 1.4875 5 site_sums_z1.4875.txt            # the last two parts from the stored sums, 11 seconds
sh run_checks.sh 1.4875 site_sums_z1.4875.txt 68740          # the checks of section 9, ten minutes
node premise_test.cjs 68740                                  # the premise hoth of root 2851
node cut_test.cjs 1.4875                                     # the cut at the index 24, in fractions of integers
# section 11
./high_degrees.exe 1.46 6 site_sums_z1.46.txt 12 10 11       # everything, 44 minutes with six threads at the lowest priority
sh run_checks.sh 1.46 site_sums_z1.46.txt 54200              # the same checks on these sums, ten minutes
node start_at_ten.cjs 115530                                 # the box with lists for the degrees six and eight alone
# section 12
node kernel_levels.cjs                                       # the levels of the kernel, a minute
g++ -O2 -std=c++17 -o list_check.exe list_check.cpp && ./list_check.exe     # the lists of degree four to ten
~~~

## 11. A second evaluation, with $z=1.46$ [N]

`high_degrees.cpp` with $z=1.46$. The costs at a link end sum to at most $12$ for the 534 classes with at most ten corners, $3902933$ vectors each, and to at
most $11$ for the other 1298 classes (`high_degrees_z1.46.out`). Both columns bound the same norms, and both are computed from the
stored site sums, which are rounded up.

| quantity | $z=1.4875$ | $z=1.46$ |
|---|---:|---:|
| $E(\varnothing)$ | $1.026713$ | $1.022300$ |
| sums over the closed sets with 0, 1, 2, 3 odd windings | $1.528422,\ .584510,\ .240628,\ .055889$ | $1.427650,\ .403165,\ .110609,\ .019875$ |
| $P$, $\sqrt P$ | $65.0613,\ 8.0661$ | $25.8457,\ 5.0839$ |
| bound (1) for $D=8$ | $.33652$ | $.24625$ |
| $D=10$ | $.15209$ | $.11553$ |
| $D=12$ | $.06874$ | $.05420$ |
| $D=14$ | $.03107$ | $.02543$ |
| $D=16$ | $.01404$ | $.01193$ |

`run_checks.sh` passes on these sums too (`checks_z1.46.out`, exit code 0). The second program for the sum over the closed sets gives $.05419$ for $D=12$.

* **The premise `hoth`:** $(.13534+.0542)^2<.03593\le.042025$.
* **The box:** $.0782+.13534+.0542=.26774$, so $A(\beta,2)\le.10925$.
* **The box without the lists of degree ten.** The degrees six and eight alone have $h^2\le.005526+.06303\,h$, so $h\le.11226$. The near sum is in the table of
  [the page on degree ten](SignedContractionsOfTheWilsonSpinAssignmentsThroughDegreeTen4D.md#L293); the conditional norm, $.063029$, is the sum of the same program
  without its entries of degree ten. Everything from degree ten on is at most $.11553$. The three parts add up to $.30599<.320694$, so
  $A(\beta,2)\le.14154<31/200$. `start_at_ten.cjs` reads the program from that page, sums its tables and ends with this test; it refuses $.1303$ in the place of
  $.11553$, and the largest value that passes is $.130234$. So Theorem 2 has a proof from the four-link walks, the lists of the degrees six and eight, and (1).
  For the premise `hoth`, where $\alpha\ge1$ stands in the place of $1.13$, the lists of degree ten stay in use: $(.11226+.11553)^2=.0519$ is above $.042025$.

## 12. The degrees six to ten on the levels of the kernel

The page on degree ten integrates runs of links and pays a level for each run. Its levels are bounds on paper. The library has a theorem for every one of them,
and one for the product over separate runs (root 2899):

| integrated | page on degree ten | library [L] |
|---|---:|---|
| one link | $.65143$ | $.6526$, `level_four_second_le`, root 2283 |
| one link, the spin one | $.33382$ | $.3345$, the same theorem |
| two sides of a square | $.4769$ | $.485$, `su2_two_links_mean_eq_level_mul_member`, root 2898 |
| three sides | $.38$ | $.38$, `su2_three_links_mean_eq_level_mul_member`, root 2478 |
| a whole square | $.318$ | $.6353/2$, `su2_square_mean_bounds_second`, root 2280 |
| the average of one link | $.48892\cdot.6353$ | the same, roots 2659 and 2280 |

`kernel_levels.cjs` runs the lists and the sums of that page with the right column [N]. The near pairs cost at most $.005595+.002761$, the conditional
norm is at most $.074777$, so the degrees six to ten have norm at most $.13616$, in the place of $.13534$. With $.0542$ from section 11 the sum of
`hoth` is at most $.03624\,q^4$, with the $.06874$ of section 7 at most $.04199\,q^4$; the premise allows $.042025\,q^4$ and holds both times. So a
Lean proof of `hoth` along this page needs no new level. The box: $.0782+.13616+.0542=.26856<.320694$. Refused: with $.38$ for a whole square, the
level of three of its sides, the sum is $.04229\,q^4$, above the premise (`kernel_levels.out`).
