# The Wilson endpoint on time periods two and four

## 1. Data and normalization

The input is [root 2931](Aperanton/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D.lean#L750), commit `f93c3d63b3802e4d6a410c553574d667eea472e3`. Use [the signed interval calculation](SignedStapleLawAtTheFirstWindingAndRaisedTailAudit8B1B1AA248.md#13-a-relative-bound-on-the-signed-difference-itself) at `7d50903b7b029b8127da6c46b52f02187c5d48ed`. All the calculations below are at **one** coupling $B=12223/25000$. This is the upper endpoint enclosing the second iterate from $1/10$.

Let
$$
 b(g)=\sum_{k=0}^{12}\frac{B^k}{k!}\chi(g)^k,\qquad
 \chi(g)=2\operatorname{Re}g_{00}.
$$
Take one independent probability Haar variable for each directed positive link. In every face multiply the two positive traversals first, then the two reversed traversals as inverses, exactly as in [the definition of the holonomy](Aperanton/LatticeGaugeModel4D.lean#L566). Multiply the $b$ factors **before** integrating. The partitions $H_{12},F_{12}$ use periods $(2,4,4,4)$ and $(4,4,4,4)$. They have 512 and 1024 links, 768 and 1536 faces. The question is the sign of
$$
 3176 F_{12}-3125 H_{12}^2 .                                             \tag{1}
$$
There is no shift. Taking a Taylor polynomial after a shift by two or three changes the integrand, even after dividing out a common exponential. Here $c_0=\int b$ and $w=b/c_0$. Normalizing gives $H=H_{12}/c_0^{768}$ and $F=F_{12}/c_0^{1536}$, with $H^2/F=H_{12}^2/F_{12}$. In particular, the normalization is independent of the fluctuation of a slice. Only at this final ratio may the powers of $c_0$ be canceled.

## 2. Exact contractions of the two products

Write the first column as $(a,b')$. In the coordinates $v=(\Re a,-\Im a,-\Re b',-\Im b')$ matrix multiplication is ordinary Hamilton multiplication and inversion negates the last three coordinates. Equivalently $2v_i=\chi(gq_i)$ for the four units with columns $(1,0),(\mathrm i,0),(0,1),(0,\mathrm i)$. In these scaled coordinates a single link of exponents $d_i$ has moment
$$
 L(0)=1,\quad L(1)=0,\quad L(n+2)=4(n+1)L(n),\qquad
 D(0)=D(1)=1,\quad D(n+2)=(n+4)D(n),
$$
$$
 \mathcal I(d)=\frac{\prod_{i=0}^3 L(d_i)}{D(\sum_i d_i)}.
$$
Indeed single out one occurrence. The first-factor identity [integral_chi_first_all](Aperanton/HaarIntegralOfAProductOfCharactersOnSU2ByItsFirstFactorAtEveryNumberOfFactors4D.lean#L313) pairs it with each other occurrence of the same unit for a cost $4/(n+2)$ at total degree $n$. All other pairings vanish by the orthogonality of the columns. An unmatched component gives zero. This argument retains the common radial denominator for all four coordinates.

For a rational polynomial $P=\sum_\alpha P_\alpha X^\alpha$, with $X_{e,i}=2v_i(U_e)$, the integral is
$$
 \mathcal C(P)=\sum_\alpha P_\alpha\prod_{e}\mathcal I(\alpha_{e,\cdot}).
$$
The face polynomial uses $X_{e,i}/2$ for $v_i$ and all appearances of $e$ index the same variables. The product of the face polynomials then gives each term in (1) without quadrature. The contraction of the constant is one. For a single coordinate the moments of orders two and four are 1 and 2. Two equal pairs on different coordinates of the same link give $2/3$, versus 1 on separate links. In a direct expansion of the full product by per-face powers alone there are $7^{1536}$ choices in which every power is even. Their individual integrals are positive by continuity near the unit configuration. This count concerns the ungrouped expansion. It gives no complexity lower bound for a factored algorithm.

## 3. Removing higher characters in the original measure

This section is a paper proof with directed integer bounds. Write $d_j=j+1$, $\chi_j$ for the irreducible character of dimension $d_j$, and set
$$
 b=\sum_{j=0}^{12} c_j\chi_j,\qquad a_j=c_j/c_0,\qquad r_j=a_j/d_j .
$$
For $k=j+2h$ the multiplicity in $\chi^k$ is $\binom{k}{h}-\binom{k}{h-1}$, zero otherwise. This follows from $\chi\chi_j=\chi_{j-1}+\chi_{j+1}$ with $\chi_{-1}=0$. In particular $r_1$ lies strictly between .23526 and .23527. For $0\le s\le1$ put
$$
 X=\sum_{j=4}^{12}c_j\chi_j,\qquad w_s=(b-(1-s)X)/c_0 .
$$
Thus $w_0$ retains the first four character coefficients of **the degree-twelve polynomial**. It is not a degree-three Taylor polynomial. All these weights are strictly positive since $b\ge e^{-1}-2\cdot10^{-10}$ and $\|X\|_\infty\le\sum_{j\ge4}d_jc_j<.015$. Put $H_{[3]},F_{[3]}$ for the two normalized products with $w_0$ on every face.

Our two upper bounds are
$$
 \begin{split}
 0&\le\log H-\log H_{[3]}<.00050060,\\
 \log(H^2/F)&=\log(H_{[3]}^2/F)-2\log(H_{[3]}/H)\\
 &<\log(H_{[3]}^2/F)+.0010012
 \ \le\log(H_{[3]}^2/F_{[3]})+.0010012 .                              \tag{2}
 \end{split}
$$
The full denominator can be left intact. A sufficient test using either denominator in (2) has allowance **1.01530** on the ratio. Indeed $1.01530<1.01632(1-.0010012)\le1.01632e^{-.0010012}$. This is separate from the four-walk estimate in §4, which keeps $b$ in the spatial density. Its numerical allowance cannot simply be added to this one.

### 3.1 Restoring faces with the correct sign

Start with $w_0$ everywhere. Restore the time faces together, then restore the spatial faces together. In the time step, the four and five unary factors below may include all four or five clipped factors. In the spatial step each edge of a deleted square has three other spatial factors and two uncut time factors.

To see the sign, slice along an axis of the marked face. On product spatial Haar let $D$ be multiplication by the product of the transverse weights. On each crossing edge the convolution by a central weight of coefficients $a_j$ acts as $a_j/d_j$ on the matrix coefficients of representation $j$. This follows by Schur orthogonality. Their tensor product commutes with vertex gauge averaging $P$ by centrality. Integrating the intervening links gives $J=PKP$, where $K$ is this tensor product. The normalized partition is $\operatorname{Tr}T^L$, $T=D^{1/2}JD^{1/2}$, by expanding the product around the $L$ time steps and integrating the time links. These are finite-rank positive operators on the Haar space. All layer weights are identical along the chosen axis before marking. The restriction to any subset of spin assignments, including replacing one factor by a single $a_i\chi_i$, yields a positive operator $T'$ and the marked contribution $\operatorname{Tr}(T'T^{L-1})\ge0$. Keeping only the constant coefficient 1 in that factor deletes it and can only reduce the partition. With $L=2$, deleting both opposite faces gives $\operatorname{Tr}(T_0^2)\le\operatorname{Tr}(T^2)$ since $0\preceq T_0\preceq T$. No monotonicity for arbitrary nonuniform deletions is required. These facts prove in particular $F\ge F_{[3]}$.

### 3.2 Norms of one-link averages

Freeze all other variables. A remaining link has $d\le5$ unary factors of which at most $q$ are interpolated. Each is a translate, possibly read with inverse. Constants $c_0$ cancel at normalization. For the mean of a spin matrix of index $m$ or its adjoint let $A_m(d,q)$ bound its operator norm, with $A_0=1$.

For reproducibility put $E_t=\exp(t\chi)$, denote by $[m]$ a character coefficient, and use the polynomial $P_t=\sum_{j=0}^{52}(t\chi)^j/j!$. In the product of the unary weights replace every $b$ by $E_B$, keeping each subtraction of a translate of $X$. The total pointwise change is bounded by $5\cdot3^4/(5\cdot10^9)$ since $|\chi|\le2$, $2B<1$, and all original and replaced factors have absolute value below 3. In each term with $j$ subtractions, combine the remaining exponentials as linear forms on the unit quaternion. If the resultant length before subtractions is $l\le T\le r$, the length after removing those directions is at most $t_j=\min(r+jB,(d-j)B)$. This uses only the triangle inequality in four real coordinates. For a resultant of length zero take $P_0=1$. The uniform exponential tail costs at most $5^{53}54/(53!\,49)<10^{-30}$ per term. Even summing over all subsets with $\|X\|_\infty<1$, the combined errors fit $\epsilon=1.1\cdot10^{-7}$ in absolute mass and in the operator norm of the unnormalized matrix mean.

For any product of translated characters with nonnegative coefficients, the norm of the integral against the spin-$m$ matrix is at most the corresponding coefficient for aligned translations divided by $d_m$. Indeed write the product as the trace of a tensor representation times a unitary. Decomposing it gives diagonal compressions of that unitary, each of norm at most one. Integration picks exactly the copies of $m$ divided by $d_m$. Inverting a variable replaces a representation by its dual, equivalent here. All coefficients of $P_t$ increase weakly for $t\ge0$ by the nonnegative ballot numbers. Consequently with
$$
 U_m=\sum_{j=1}^q\binom qj[m](P_{t_j}X^j)
$$
take the maximum over intervals of length at most .001 covering $[0,dB]$ of
$$
 \min\left(1,\frac{([m]P_r+U_m)/d_m+\epsilon}{[0]P_l-U_0-\epsilon}\right).                \tag{3}
$$
Every denominator is checked strictly positive. Multiplications use $\chi_i\chi_j=\sum_{k=0}^{\min(i,j)}\chi_{i+j-2k}$, with **no intermediate truncation**. The uniform error in the numerator is outside the dimension division. Some upward bounds, with all higher rows retained in the calculation, are

| $(d,q)$ | $m=1$ | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| $(5,5)$ | .718 | .421 | .207 | .08769 | .03283 | .01105 |
| $(4,4)$ | .654 | .336 | .142 | .05102 | .01619 | .00462 |
| $(5,3)$ | .717 | .419 | .206 | .08636 | .03187 | .01050 |

### 3.3 The two shared bonds in period two

Delete a marked time face and its time translate. The four temporal links in their union are distinct. There are exactly two spatial links $U,V$, shared by the faces in opposite senses. No remaining face sees two of these six links. To check this, two parallel time links in a face must start at the same time, one spatial step apart. This matches just the removed face at that time, since the spatial period is four. The two parallel spatial links determine exactly the deleted pair. Any perpendicular pair among the six must be incident and then determines its unique deleted face. This argument uses positive-link identities even for inverse traversals. The remaining factors at a time link number five and those at a spatial link number four. After freezing the other links the six are therefore independent **under this double deletion**.

Use $x_i=A_i(5,5)$, $y_i=A_i(4,4)$. Reverse the second trace, using $\chi_j(g^{-1})=\chi_j(g)$, and rotate both traces so they read $U$ and $V^{-1}$ in the same order. In the tensor representation $\rho_i\otimes\rho_j$ the matrix of either shared-link mean has squared Hilbert–Schmidt norm at most
$$
 Y_{ij}=\sum_{n=|i-j|,\,|i-j|+2,\ldots,i+j} d_n y_n^2.
$$
The other two matrix factors, between $U$ and $V^{-1}$ and between $V^{-1}$ and $U$, each have norm at most $x_ix_j$ by independence of the temporal links. Hilbert–Schmidt Cauchy–Schwarz for the trace gives $x_i^2x_j^2 Y_{ij}$. In particular $Y_{ii}$ includes the index zero even at large $i$. Squaring independent means for the two occurrences of $U$ would lose that channel.

Restore the marked derivative and the entire other time face. The latter has coefficients at most $a_j$, including $j=0$. Divide the deleted partition by the current one using §3.1. The time part of the log increase of $H$ is bounded above by
$$
 384\sum_{i=4}^{12} a_i x_i^2 \sum_{j=0}^{12} a_j x_j^2 Y_{ij}
 <.00026486 .                                                           \tag{4}
$$
This counts every differentiated face, including both possible orders of the pair. It uses the full interval length one of the interpolation. No factor of two is charged again inside the sum.

For a spatial face one deletion suffices since both its axes have period four. The four remaining unary means are independent given the exterior, each with five factors of which only three are spatial. Let $z_i=A_i(5,3)$. The contribution is at most
$$
 384\sum_{i=4}^{12} a_i d_i z_i^4<.00023574 .                              \tag{5}
$$
This proves (2). The analogous computed allowance with highest retained character index two exceeds .37 in the log test. This is a failure of that estimate. It gives no lower bound on the actual contributions.

### 3.4 Exact integer checks

The checker PairedDebits.cjs in the probe directory below uses integer units of $10^{-26}$ and directed division. It also generates the two lattices and checks the free-link incidences at **every** marked face. The unrounded upper ledger entries for (4) and (5) are

~~~text
0.00026485963582665362191488
0.00023573074916244478119936
~~~

The allowance on the right of (2) applies to the log of the entire ratio. In particular it is twice the sum of these two entries before rounding up. A coefficient 1.01531 fails the sufficient scalar test using $1-x$ in place of $e^{-x}$ with this ledger.

## 4. Ordered pairs in the units of the full denominator

Work now with the original polynomial $b$ on every face. Let $\rho$ be the product of the 192 spatial weights on $4^3$, $\mu$ product probability Haar on its links, $q=\int\rho\,d\mu$, $\pi=\rho\mu/q$ and $v_0=c_0^{192}$. For $i$ among the 192 elementary squares and 48 straight winding lines let $f_i$ be the fundamental trace of that walk. They are the actual `walkFam`. Define
$$
 Q_\rho(i,j)=q\int f_i f_j\rho\,d\mu-\int f_i\rho\,d\mu\int f_j\rho\,d\mu,
 \qquad
 L_{44}=\frac{v_0^2}{q^2} r_1^8\sum_{i,j} Q_\rho(i,j)^2.
$$
The two assertions here are
$$
 r_1^8\sum_{i,j} Q_\rho(i,j)^2\le .006031q^4,\qquad
 L_{44}\le .006032\sqrt{F_{12}} .                                       \tag{6}
$$
Each sum has 57,600 ordered pairs. The indices 44 record the total character degrees of **two** assignments, as distinct from the character at one link. A nonconstant assignment of degree four on this spatial graph surviving the gauge average is one of these walks. At each vertex the invariant tensors force the strands into circuits without a reversal on the same bond. A length-four circuit is a square or a winding line. Integrating the bivalent vertices gives the two trace functions with coefficient $r_1^4$ for each walk in the normalized transfer. In their products repeated variables remain common.

### 4.1 The signed sum under a change of density

Use four copies under product Haar and put $D_i(x,y)=f_i(x)-f_i(y)$. Then
$$
 4\sum_{ij}Q_\rho(i,j)^2
 =\int\left(\sum_i D_i(x,y) D_i(z,t)\right)^2
   \rho(x)\rho(y)\rho(z)\rho(t)\,d\mu^4.
$$
Indeed integration of $D_i D_j$ over a pair with both weights gives $2Q_\rho(i,j)$. Replacing $\rho$ by any larger density increases the right side, although individual off-diagonal covariances may decrease. This is why the comparison carries the full ordered sum without paying the number of pairs as an error multiplier.

Write $\rho_E,q_E,v_E,F_E$ for the counterparts with exact exponential weights. The pointwise factor of root 2931 applied to 192 faces is $\exp(192\cdot10^{-9})<1.0000002=:c$. Thus $\rho\le c\rho_E$, $q_E\le cq$. From [the square classes](Aperanton/ClassesOfThePairsOfSquaresOfTheSliceOfSideFourAndTheSharperSumOverThePairs4D.lean#L458) and [the row sum](Aperanton/SquaresNotFarFromASquareOfTheSliceOfSideFourAreSixtyOneAndTheSharperPairSum4D.lean#L306),
$$
 \sum_{ij} Q_{\rho_E}(i,j)^2\le k q_E^4,\quad
 k=192\big(2.421647591624658975+131(.18185)^4\big)
   +48\big((1.0376)^2+15(.36955)^2\big).
$$
Therefore the first inequality of (6) follows from $(.23527)^8 c^8 k<.006031$.

### 4.2 Charging the true four-period box

For the unnormalized exponential transfer $T$ let $h=\sqrt{\rho_E}$. Positivity of the kernel form and the constant mode give
$\langle h,Th\rangle\ge v_E q_E^2$ by [the vacuum estimate](Aperanton/VacuumOfTheWilsonLayerAndTheFirstRungInTheUnitsOfTheLawOfTheSlice4D.lean#L361).
Two Cauchy inequalities give
$$
 \langle h,Th\rangle^4\le q_E^2\langle h,T^2h\rangle^2
 \le q_E^4\|T^2\|_{\rm HS}^2=q_E^4 F_E.
$$
The last identity joins two actual slabs by [the Wilson four-slab identity](Aperanton/NormalizedReplicaIdentityForTheWilsonMeasure4D.lean#L431). It follows that $(v_E q_E)^4\le F_E$. Using $v_0\le cv_E$, $q\le cq_E$ and $F_E\le 1.00000154 F_{12}$ from the one-sided error on 1536 faces gives
$$
 (v_0 q)^4\le1.00000315 F_{12}.
$$
This yields the second inequality of (6). No shift factor enters the fourth powers.

### 4.3 Exact remainder

For the complete polynomial temporal expansion use a Haar-orthonormal gauge basis at each assignment $\alpha$ on the 192 bonds. In the column $\Psi$ multiply basis functions by $(\prod_e r_{\alpha_e})^{1/2}$. Include the vacuum. With $v=\pi\Psi$, $C=\operatorname{Cov}_\pi\Psi$, $a=\|v\|^2$ and $d=a^2+2v^*Cv$, direct multiplication gives
$$
 H_{12}=(v_0q)^2(d+\operatorname{Tr}C^2),\qquad
 F_{12}=(v_0q)^4(d^2+E),
$$
$$
 E=4a\,v^* C^2v-2(v^*Cv)^2+4v^* C^3v+\operatorname{Tr}C^4\ge0.
$$
Indeed the nonzero eigenvalues of the original operator are those of $v_0q(vv^*+C)$. Use $a\,v^*C^2v\ge(v^*Cv)^2$ for the sign. Let $P$ denote the projection onto just the 240 walk coordinates and $R=1-P$. Then
$$
 \mathcal D:=H_{12}-\sqrt{F_{12}}-L_{44}
 =(v_0q)^2\left(
  2\|PCR\|_{\rm HS}^2+\|RCR\|_{\rm HS}^2
  -\frac{E}{\sqrt{d^2+E}+d}\right).                                   \tag{7}
$$
Here $(v_0q)^2\|PCP\|_{\rm HS}^2=L_{44}$, and the vacuum has zero row in $C$. The two mixed orders have both been retained. The formula applies even at coincident walks and overlapping supports. There is no division by a variance. At $d\ge1$ the displayed denominator is positive. The exact remaining test is
$$
 \mathcal D\le(\sqrt{3176/3125}-1)\sqrt{F_{12}}-L_{44}.
$$
A sufficient upper bound using (6) is $.002094\sqrt{F_{12}}$, since $(1+.006032+.002094)^2=1.016318031876$. Neither (6) nor the separate higher-character estimate (2) establishes the sign in (1). In particular the terms with a common index at least four cannot be removed a second time after changing the spatial density.

## 5. All equal assignments beyond the walks

In §§5–7 charges are divided by $(v_0q)^2$. Keep the spatial probability $\pi$ of §4, including all the degree-twelve weights. Here is an estimate which does **not** restrict the number of strings, their winding classes, or the degree of a repeated bond except by the actual polynomial cutoff:
$$
 \sum_{\alpha:\,|\alpha|\ge 6}\|C_{\alpha\alpha}\|_{\rm HS}^2
 < .00035243 .                                                         \tag{8}
$$
The subscripts here denote the **whole** intertwiner block for one assignment of spin indices to the 192 bonds. Its different matrix coordinates need not have zero covariance.

### 5.1 Pairings with a repeated bond

Use [the vertex projection and permutation calculation](AllSpinAssignmentsOfTheFirstBlockedWilsonLayerAtTheSecondRung4D.md#2-the-su2-vertex-calculation-including-repeated-bonds) with the present $a_m$. For clarity, index $m_e$ has $m_e$ labelled strands on one group element. At $2j$ ends identify all duals by the alternating form. The Haar projector is the sum of the unnormalized alternating pair tensors times their adjoints, divided by $(j+1)!$. This follows by the spherical pairing rule in §2, since a contraction of quaternion matrix entries gives twice the alternating tensor in both matrix indices. A matched pair on the same bond at the same vertex dies under symmetrization. Expanding the one symmetrizer per bond leaves an average over strand permutations of signed products of fundamental traces of cyclically nonreversing paths.

Put $n=\sum_e m_e=\sum_v j_v$, $r=.23527$, $D_j=2^j/(j+1)!$, $g_m=m!a_m/(2r)^m$. Write $P$ for a list of surviving matchings, with identity permutations. The squared feature scale is
$r^n\prod_v D_{j_v}\prod_e(g_{m_e}/m_e!)$.
The trace of a covariance block is bounded by its uncentered second moment, and its squared Hilbert–Schmidt norm by the square of its trace. The trace does not depend on which of the two feature descriptions is used, since both give the same kernel. Jensen on each permutation average of feature values, then relabelling one end of each bond in the sum over $P$, bounds the trace by the scale times $\sum_P \pi\prod_{\gamma\in P}\chi(U_\gamma)^2$. Apply Cauchy to this last sum using the bound $\prod_v(2j_v-1)!!$ on the number of lists. The resulting squared charge is at most
$$
 \frac{r^{2n} M_\alpha}{\prod_e m_e!}
 \sum_P\left(\pi\prod_{\gamma\in P}\chi(U_\gamma)^2\right)^2,\qquad
 M_\alpha=\prod_v D_{j_v}^2(2j_v-1)!!\prod_e\frac{g_{m_e}^2}{m_e!}.          \tag{9}
$$
Here the inner expectation is a **single integral** including all repeats of every link. A factor $16$ for one string below uses the pointwise bound $|\chi|\le2$.

The rational checks give $g_m^2/m!\le1$ through 12, at most $.54$ for $m\ge2$. At $1\le j\le36$ the vertex factor is at most both $1.186^j$ and $(4/3)^{j-1}$. The upper limit is six incident edges of maximum label twelve. Put $z=.06565>1.186r^2$. With the factor 16 per string the complete positive series over lists with no truncation is
$$
 G(z)=\exp\left(8\sum_{j\ge1}\operatorname{Tr}(B_*^j)z^j/j\right)
 =\det(I-zB_*)^{-8},
$$
where $B_*$ is the cyclic nonbacktracking transition on the 384 **directed** edges of the side-four spatial torus. Indeed the exponential counts lists of strings with a factorial for their order and $2j$ readings for each length-$j$ string. Labelling each bond occurrence gives exactly $\prod m_e!$ choices. Even for a proper power the labelled string has all its readings. Dividing by that factorial gives (9)'s list multiplicity. This is only a majorant after replacing the factors in (9). It converges since $5z<1$.

For the determinant, take vertex-to-directed-edge incidence matrices $S,T$ indexed by starting and ending vertices respectively, and edge reversal $J$. Thus $B_*=T^\top S-J$. Factor out $I+zJ$, use $(I+zJ)^{-1}=(I-zJ)/(1-z^2)$ and exchange the order in the remaining rectangular determinant. The vertex matrix has numerator $I-zA+5z^2I$, $A$ the adjacency, since $SJT^\top=6I$. Hence
$$
 \det(I-zB_*)=(1-z^2)^{128}
 \prod_{a,b,c\in(2,0,0,-2)}(1-z(a+b+c)+5z^2).
$$
The repeated zero is counted twice on each axis. The checker also counts rooted directed strings independently by flips of the six bits of $Q_6$, since each coordinate of $C_4^3$ is a four-cycle in Gray order.

### 5.2 Small coefficients of (9)

Two selected edges not in any common elementary face are conditionally independent given all other links. From (3) with $(4,0)$ the operator norm for index two is at most $v=.335$. For a simple circuit of length at least six select two such edges. Indeed a family of pairwise cofacial distinct edges has size at most four. Three parallel edges cannot be pairwise neighbors transversely, and two parallel edges in one square can both meet a third nonparallel edge only on a joining side. Without any parallel pair there are at most three directions. From $\chi^2=1+\chi_2$ the cost for one such circuit is at most $w=(1+3v^2)^2$. For two edge-disjoint circuits including a four-cycle choose an edge of the longer one, then an edge of the four-cycle not cofacial to it. To see this, an orthogonal edge must meet an endpoint of the chosen edge, and a parallel one must be a transverse neighbor. A square containing neither chosen edge nor a parallel edge cannot meet the two endpoints on opposite corners by bipartiteness. With two parallel sides, they cannot both be transverse neighbors of the chosen edge because their bases are adjacent. On a straight line two sides cannot both be transverse neighbors either. The cost is at most $W=(1+3v)^4$ by conditioning and expanding the two character squares.

* Degree six gives 2560 simple circuits and $2560w r^{12}$. In a cyclic nonreversing string a vertex return cuts off at least four steps in each direction.
* At degree eight there are 762240 rooted readings. Unordered pairs of different four-cycles sharing zero, one or two vertices number 23880, 2880 and 1920. Two common vertices mean a common edge. A nonsimple single string splits into two four-cycles. The rooted counts are $32\cdot2880$, $16\cdot1920$, $8\cdot240$ for a common vertex, shared edge and double circuit. In the shared-edge case one relative orientation is allowed. In the last case there are only eight **physical** readings before labelling. Counting cyclic shifts of the two flip words independently gives the same 124800 readings. On the first type $M_\alpha\le4/3$, on the other two $M_\alpha\le1$ since $(4/3)^2(.54)<1$. The simple part has 637440 readings. For two separate strings the costs are $W$ for disjoint edges, $256$ otherwise. The 240 coincident pairs have multiplicity $1/2$ each.
* At degree ten there are 19415040 rooted readings. The support has at least six vertices. Otherwise it must consist of a single four-cycle, since a fifth vertex cannot attach twice to that square in $Q_6$ and there is no leaf. That would force degree divisible by four. Thus $M_\alpha\le(4/3)^4$. For each six-cycle at most $6\cdot5$ of the 240 four-cycles can share an edge. Charge these at 256 and the others at $W$.
* For degree at least twelve subtract coefficients through ten from $G(z)$. Improve just the term for three vertex-disjoint four-cycles. There are at least $240\cdot180\cdot120/6$ such triples since each vertex lies on 15 four-cycles. Select one free edge per cycle greedily. Each previously chosen edge excludes at most one through parallel adjacency, with no common endpoints. Replace $4096z^{12}$ by $(1+3v)^6r^{24}$ for each of these triples. No estimate on disjoint **events** is used.

In order these four rational upper ledgers, shown to fourteen decimal places with final digits rounded up, are $.00013154981633$, $.00010546971755$, $.00003744210413$, $.00007796124537$. Their unrounded sum is less than $.00035243$. All these comparisons and the control at $.00035242$ use DiagonalAssignments.cjs. This proves (8) on paper. The constant in (6) together with (8) costs less than $.0063835\sqrt{F_{12}}$ after restoring units by §4.2.

## 6. Unequal assignments joined by one spatial face

This section bounds **all orders in the spatial action** for the listed assignment pairs. It is a paper estimate on $\pi$ with the integer comparisons in MixedDetours.cjs. Write $X,Z$ for based holonomies, $x=\chi(X)$ and $y=\chi(Z)$. The face $Z$ is elementary. The four-cycle $X$ may also wind. When one common link is present orient it oppositely so that $X=A b_*$ and $Z=b_*^{-1}A'$, using $b_*$ for the common group element. The six-cycle trace is $\chi(XZ)$. For a common starting vertex with no shared bond use either orientation. The three assignment charges below together are $<.00200486$.

### 6.1 A conditional integration with one plaquette retained

Under $w\,dH_{\rm Haar}$ the first four trace moments are
$$
 f=a_1,\quad g=1+a_2,\quad h=2f+a_3,\quad k=2+3a_2+a_4.
$$
Write $\mu_p=\pi y$, the same on each elementary plaquette by symmetry. Then $\mu_p\ge f>.47053$. Indeed $(\chi-f)w$ has zero constant coefficient. Its coefficients of index $i\ge1$ are $a_{i-1}+a_{i+1}-fa_i\ge0$, extending $a$ by zero, checked through index 13. The single insertion is positive in the operator sense of §3.1 in the three-dimensional slice, taking time along a direction of this face. A straight line instead has mean zero by the center flip on a transverse cut.

Freeze the complement of three or four edges of an elementary square. Apart from this square each remaining factor containing a free edge reads exactly one free edge. There are three such factors at each free edge. Replace just those unary factors by the unshifted exponentials. Ratios of conditional densities lie between $\exp(\pm24\cdot10^{-9})$ by the face estimate, including the normalizers. All individual conditional expectations below incur less than $10^{-6}$ error, using supremum norms below 20. This also applies to the analogous one-free-edge calculation with four factors.

If there are $l=3,4$ free edges, the resulting law of the holonomy is proportional to
$$
 w(X)\left(1+\sum_{j\ge1}(j+1)s_j\chi_j(XP^{-1})\right)dH_{\rm Haar}(X),\qquad
 s_j=\prod_{i=1}^l R_j(B|S_i|),\quad R_j(t)=I_{j+1}(2t)/I_1(2t).
$$
Here $S_i$ is the sum of three unit quaternion staples with orientations chosen for that link and $P$ is the product of their unit directions in traversal order, including the fixed factor if present. Use the continuous limit at zero. Indeed each exponent is a linear form on the unit sphere. By the character series of §3 with the infinite factorial sum, a single normalized central convolution has eigenvalue $R_j(t)$. Matrix multiplication of the translated coefficients gives the formula. Indices above 14 integrate to zero in all tests here, of degree at most two against $w$. Set $s_j^*=R_j(3B)$, so $s_j\le(s_j^*)^l$. To check monotonicity, the ratio $I_{i+1}(2t)/I_i(2t)$ is the mean of $u$ on $[-1,1]$ with density proportional to $e^{2tu}(1-u^2)^{i-1/2}$, by expanding and integrating or by parts. Its derivative is twice the variance. The product over $1\le i\le j$ gives $R_j$.

Put $w_j=(j+1)(s_j^*)^l$, $D_l=1-\sum_{j=1}^{12}w_ja_j$, $D_l^+=D_l+w_1f$, $T_l=\sum_{j=3}^{14}w_j$. The denominator is at least $D_l$ since $\int w\chi_j(XP^{-1})=a_j\chi_j(P)/(j+1)$. If the scalar part of $P$ is nonnegative the lower bound improves to $D_l^+$. Define $L_1=g-f^2$, $L_2=h-fg$, $L_3=k-g^2$. For the centered numerators $\chi-f,\chi^2-g$ the respective first and second coefficients before multiplication by $(j+1)s_j$ are
$$
 L_1\Re P,\quad L_2\chi_2(P)/3,\qquad L_2\Re P,\quad L_3\chi_2(P)/3 .
$$
The other coefficients have magnitude at most 1 and 2 respectively, by Cauchy with
$\int w\chi_j(XP^{-1})^2\le\sum_i a_{2i}<1.12$.
Consequently the conditional trace mean lies within
$$
 \left[f-10^{-6}-\frac{w_1L_1+w_2L_2+T_l}{D_l},
       f+10^{-6}+\frac{w_1L_1+w_2L_2+T_l}{D_l^+}\right].
$$
For the upper estimate when $\Re P<0$, the first term in the numerator is negative. More precisely write $t=2s_1\Re P$, the denominator at least $D_l^++ft$. The upper rational function $(L_1t+w_2L_2+T_l)/(D_l^++ft)$ is increasing on the entire allowed interval. The same argument applies to the squared trace with $L_2,L_3,2T_l$. In particular one may use the positive-part upper term $2s_1L_1$ over $D_l^+$ **before averaging**. For the imaginary quaternion part the first coefficient is $(2/3)(1-g/4)\Im P$ and the others have norm at most 1.1 by Cauchy.

| Number free | Lower bound for $D_l$ | Conditional trace range | Norm of conditional imaginary mean |
|---:|---:|---:|---:|
| 3 | .8297 | [.069,.806] | $<.26$ |
| 4 | .9060 | [.271,.652] | $<.12$ |

### 6.2 Averaging the leading resultant on the actual law

For one link with all four staples let $S$ be their sum. Conditioning the single link as above gives
$4\mu_p\ge 2\,\pi[|S|R_1(B|S|)]-4\cdot10^{-6}$.
The ratio $R_1(t)/t$ decreases. In the positive series for $I_2(2t)/[t I_1(2t)]$ the coefficient ratio $1/(j+2)$ decreases with $j$, so differentiation gives a nonpositive covariance. As $R_1(4B)>.651$, we have $\pi|S|^2\le 8(\mu_p+10^{-6})/.651$. Omitting one of the four staples gives
$$
 \pi|S_i|^2\le J(\mu_p)=1+4(\mu_p+10^{-6})/.651.
$$
Indeed every omission has the same second moment by reflections and permutations fixing the marked edge. The average of the four squared lengths is $1+|S|^2/2$.

By arithmetic-geometric mean, $\pi s_1\le d_l J(\mu_p)$, where $d_3=.0203,d_4=.0112$ bound $R_1(Bx)^l/x^2$ on $[0,3]$. The checker partitions this interval into hundredths, using the decreasing ratio at the left and $x^{l-2}$ at the right. All Bessel enclosures are rational. For $r_i=I_{i+1}(2t)/I_i(2t)$ the series gives $r_i/t=1/(i+1+t^2r_{i+1}/t)$. Enclose $r_{21}/t$ between zero and $1/22$, recur downwards, reversing the two bounds at every division. The estimates on the spatial mean are thus
$$
 \mu_p\le f+10^{-6}+
 \frac{2L_1d_4J(\mu_p)+w_2L_2+T_4}{D_4^+},\qquad
 \pi y^2\le g+10^{-6}+\frac{2L_2d_4J(\mu_p)+w_2L_3+2T_4}{D_4^+}.
$$
Here $w_2$ uses $l=4$. The first right side has slope less than one and is below .565 at .57. Hence
$$
 .47053<\mu_p<.57,\qquad \pi y^2<1.17,\qquad \operatorname{Var}_\pi y<.949.            \tag{10}
$$
For a winding line all four unary means are independent given the other links. Its variance is at most $1+3(.335)^4<1.038$ by the spin-two identity. These are conditional factorizations only where the free links share no other face.

### 6.3 Signed detour and the common link

Take $X$ elementary first, with $Z$ sharing one edge. Condition on the complement of the three edges in $A$. In particular $Z$ is fixed. Write $G=(g-\mu_p f)/2$ and
$L(X)=(x-\mu_p)X-GI$. Then $\int wL=0$, and
$$
 \operatorname{Cov}_\pi(x,\chi(XZ))=G\mu_p+2\pi\Re(L(X)Z).                  \tag{11}
$$
This keeps the constant contribution with its sign. With $P=(z,p)$ a real scalar and imaginary vector, the first two quaternion coefficients $(j+1)\int wL(X)\chi_j(XP^{-1})$ are
$$
 \left(z[L_2-\mu_p L_1],\,\tfrac43p[f-h/4-\mu_p(1-g/4)]\right),
$$
$$
 \left(\tfrac{4z^2-1}{2}[L_3-\mu_p L_2],\,4zp[g-k/4-\mu_p(f-h/4)]\right).
$$
These follow by $\chi(XP^{-1})=zx+2p\cdot\Im X$, $\chi_2=\chi^2-1$ and the spherical average of the imaginary coordinates at fixed trace. Their norms are bounded by .242 and 1.59 using (10), $z^2+|p|^2=1$ and $|zp|\le1/2$. For $j\ge3$ the norm before multiplication by $j+1$ is at most
$\sqrt{(g-2\mu_p f+\mu_p^2-G^2)\sum_i a_{2i}}<.94$.
The bound on the absolute error term in (11) is
$$
 10^{-6}+\frac{2}{D_3}
 \left(.242 d_3 J(.57)+1.59(s_2^*)^3+.94 T_3\right)<.107977.
$$
Since $G\mu_p$ increases over (10), the covariance lies strictly between **.10 and .35**. For a line $X$, its mean vanishes. In the trace product the tensor square splits into the singlet $\chi(Z)/2$ and an index-two remainder with conditional magnitude at most $3(.335)^3$ on the three free edges. Hence that covariance is strictly between **.12 and .40**.

### 6.4 All coordinates of the indicated mixed blocks

Count with $X$ first, then pay both orders except for the already ordered six-cycle exchanges. Let $r=.23527$, $t=r_2$, $V=.949$, $W=1.038$, $D=1.054>\max(\sqrt{1.17V},W)$. The subscript on a block below is its pair of total temporal degrees.

* **46 and 64.** Of the 3072 detours, 2304 start with an elementary square and 768 with a winding line. The fee is at most $2r^{10}(2304u^2+768v^2)$ where $u<.348688,v<.397787$ are the unrounded upper bounds from (11) and the line estimate. This gives $<.000417393$.
* **48 and 84, no common edge.** For all 42816 choices use the unit Haar coordinate $xy$. The conditional trace of $Z$ lies in $[.271,.652]$, and $X$ is held fixed on integrating all of $Z$. Thus $|\operatorname{Cov}(x,xy)|\le .4615W+.1905D$ by centering $x$ first. At 4608 common vertices there is also the orthogonal unit coordinate $(2/\sqrt3)(\chi(XZ)-xy/2)$. Its covariance squared costs at most $(16/3)W(.12)^2$ by the conditional imaginary mean. For disjoint components the product is the only coordinate. At a common vertex the dimension is two by coupling two pairs of fundamental strands. The two normalizations follow by independent Haar holonomies for edge-disjoint walks before inserting the spatial weight.
* **48 and 84, one common edge.** The scalar projection of $xy$ on the shared link is $\chi(XZ)/2$. Its complementary unit coordinate is $(2/\sqrt3)(xy-\chi(XZ)/2)$. This is the sole invariant with index two there, by coupling two fundamental ends to the adjoint at each trivalent vertex. The Haar squared norm of the unnormalized difference is $3/4$ by integrating the two private paths and using orthogonal scalar projection. Its charge multiplier before the normalization $4/3$ is $r_1^{10}t$, not $r_1^{12}$. Use the three-free-edge interval $[.069,.806]$ on $A'$ in the word $Z=b_*^{-1}A'$. For an elementary $X$ the absolute covariance of the difference is at most $.4375V+.3685D-.05$, using the **lower sign** of (11). The opposite sign costs at most $.3685D+.175$, which is smaller. For a line the bound is $.806W-.06$, since $x^2$ is nonnegative and the opposite sign costs at most $.20$.
* **48 and 84, the coincident face.** The 192 choices use $\chi_2(X)=x^2-1$ with multiplier $r_1^4t^4$. Use squared covariance at most $9V$. All three 48 rows together with their reverses cost $<.001271748$.
* **66 exchanges.** Count every ordered pair of simple six-cycles whose symmetric difference is one elementary square. There are 6144 ordered choices. By §5.2 each variance is at most $1+3(.335)^2$. Thus the fee is at most $6144r^{12}(1+3(.335)^2)^2<.000315720$.

All counts use the actual product of three four-cycles. The checker generates all six-cycles by simple walks, deduplicates by undirected edge set and tests symmetric differences with every elementary face. The Gray labelling separates the 192 elementary squares from the 48 lines. At fixed first assignment the chosen face is recovered from the change in parity. Additional assignments on the same parity pattern are not charged without their representation weight.

## 7. The four-period credit with shared-edge terms

One can credit more of the actual denominator than the vacuum of §4. Use all unordered pairs of **different elementary** squares. This implements the mean projection in [the four responses, §6.1](SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md#L260) on the polynomial law with the trivalent coordinates retained. If $x_i$ are their individual traces, then
$$
 \pi\sum_{i<j}x_ix_j\ \ge\ \tfrac12[(192f)^2-192(1.17)]>0.
$$
Indeed the expectation of the square of the sum dominates its squared expectation, and (10) bounds the diagonal subtraction. The 18336 unordered pairs have distinct parity sets, directly checked by the symmetric differences in MixedDetours.cjs. These distinguish assignment subspaces even at a common vertex. The 17184 pairs with disjoint edge sets have unit coordinate $x_ix_j$. Each of the 1152 remaining products has orthogonal components of lengths $1/2,\sqrt3/2$ with multipliers $r_1^6,r_1^6r_2$ respectively. None of these subspaces contains a four-walk. By weighted Cauchy the contribution to $a$ from these products is at least
$$
 \frac{[(192 f)^2-192(1.17)]^2/4}
 {17184/r_1^8+(1152/r_1^6)(1/4+3/(4r_2))}>.008 .
$$
Adding the vacuum and the individual squares gives
$$
 a\ge 1+192r_1^4f^2+.008>1.1382,\qquad
 \sqrt{F_{12}}/(v_0q)^2=\sqrt{d^2+E}\ge (1.1382)^2.                       \tag{12}
$$

Let $U$ be the sum of $\|C_{\alpha\gamma}\|_{\rm HS}^2$ over all **ordered** pairs of distinct assignments of positive degree, excluding the 44 block and exactly the pairs in §6.4. No restriction to binary indices is imposed. Denote by $P_{\rm paid}$ the actual normalized sum in §§4–6. The estimates give
$$
 P_{\rm paid}<.006031+.00035243+.00200486=.00838829 .
$$
The exact test for (1) is
$$
 U-\frac{E}{\sqrt{d^2+E}+d}
 \le (\sqrt{3176/3125}-1)\sqrt{d^2+E}-P_{\rm paid}.                     \tag{13}
$$
The right side is greater than $.0021401$ since $(1+.0081269)^2<3176/3125$ and $.0081269(1.1382)^2-.00838829>.0021401$. Thus $.0021401$ suffices for the left side of (13). It is **not** an established upper bound. Using $E=0$ as an upper estimate for the negative term would also give a sufficient test but discards credit.

### 7.1 A control on replacing the ratio by two separate prices

A separate graph-weight calculation uses the eight-copy sector price in the last part of sectorsM.cpp under the directory torus_1227. For the test below take only the binary rows with the present unraised $r_1$, before using any higher-index bounds. The graph here has periods $(2,2,2,2)$, with opposite positive links kept distinct. The input is the nonnegative vertex majorant in [the raised-time calculation](RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md), not the true $H$. For a single cycle of length $k$ in the vertex diagram, integrating successive fundamental characters gives $2^{2-k}$ by orthogonality. The square root at each active vertex therefore gives the weight $2^{V-n}r_1^n$ for $n$ faces on $V$ active vertices with one such cycle per active vertex. Indeed $\sum k=4n$ and the face factors are $(2r_1)^n$.

In each single orientation sector retain the four wrapping planes, $v=4r_1^4$. In the neutral sector retain
$$
 u=1+256r_1^6+132r_1^8+1536r_1^{10}.
$$
These are the empty set, 64 cube boundaries, 36 parallel plane pairs and 96 tubes, then 384 pairs of cubes in different three-planes with one common face removed from both. MinorRows.cjs checks the incidences, cycle condition, distinctness and sectors. For the three doublings take the independent signs for $01,12,13$ on each pair of copies, $02,23$ on each group of four, and $03$ on the whole eight. Expanding first, every monomial survives with coefficient one or zero before collection. Besides the neutral product retain two matching single-plane sectors in one common sign group. Their locations give $3\cdot4+2\cdot12+28=64$. The resulting price therefore satisfies
$$
 P\ge u^8+64u^6 v^2>1.43955 .
$$
With $Q=(1+64r_1^6)^4$, even the cube term alone gives
$(1+256r_1^6)^{16}/(Q(1+768r_1^6))^4>1.01632$.
Using the selected terms, $P^2/(Q\cdot1.14442)^4>1.01632$ as well. These are obstructions to paying the stated numerator price against those denominator floors. They say nothing adverse about the true ratio, nor about a weaker test with log allowance $31/200$. The stronger floor in (12) is in units containing the **actual** slice integral $q$. In particular setting $q/c_0^{192}=Q$ would lose the information in (12).

## 8. Mixed orders with an unrestricted second assignment

Write $\mu=\prod_{e=1}^{192} dU_e$ on the spatial slice, $\rho(U)=\prod_{p=1}^{192}b(U_p)$ and $p(U)=\rho(U)/q$. Here $p$ denotes a density, not a probability assigned to a face. In particular $q=\int\rho\,d\mu$. Let $\phi_{\alpha i}$ denote a real orthonormal Haar basis in the gauge-invariant subspace at assignment $\alpha$, with $i$ ranging over the **dimension of that subspace**. A real choice is possible because the isotypic projector below and vertex gauge averaging preserve real functions and commute. Write $w_\alpha=\prod_e r_{\alpha_e}$, so $\Psi_{\alpha i}=\sqrt{w_\alpha}\phi_{\alpha i}$.

### 8.1 Exact row on the shared positive links

For a continuous test $f$ let $q_f=\int\rho f\,d\mu$ and
$$
 G_f(U)=\frac{\rho(U)}{q^2}(q f(U)-q_f).
$$
In particular the coefficient of one mixed entry uses the **single** integral
$$
 C_{\alpha i,\gamma j}=
 \frac{\sqrt{w_\alpha w_\gamma}}{q^2}
 \int\!\left[\prod_p b(U_p)\right]
 [q\phi_{\alpha i}(U)-q_{\phi_{\alpha i}}]\,\phi_{\gamma j}(U)
 \prod_e dU_e .                                                       \tag{14}
$$
Each occurrence of $U_e$ in the two tests and every incident face uses the same integration variable. The inverse occurs with reversed orientation. For example at fixed remaining variables $W$, the $e$-integration in (14) is exactly
$$
 \rho_{\neg e}(W)\int_{SU(2)}
 \left(\prod_{p\ni e} b(A_p(W)\,u^{\epsilon_p}\,B_p(W))\right)
 [q\phi_{\alpha i}(W,u)-q_{\phi_{\alpha i}}]\,\phi_{\gamma j}(W,u)\,du,
$$
where $\epsilon_p=\pm1$ and $\rho_{\neg e}$ contains all faces missing that edge. There are four factors at an edge of this **spatial** torus. A simultaneous occurrence on two circuits gives products of the corresponding matrix entries in $u$ inside that integral. There is no delta in $\alpha,\gamma$ in (14).

Instead project the entire function $G_f$ under product Haar. For $m:E\to\{0,\ldots,12\}$ use the real kernel
$$
 P_m(U,V)=\prod_e(m_e+1)\chi_{m_e}(U_eV_e^{-1}).
$$
This is the **unprojected** isotypic kernel, before taking vertex invariants. On one link, trace the translated matrix-coefficient integral with class weight $\chi_j$, then use character orthogonality. This gives
$$
 \int\chi_j(u X^{-1})\chi_l(u Y^{-1})\,du
 =\delta_{jl}\,\chi_l(XY^{-1})/(l+1).
$$
Thus $P_mP_n=\delta_{mn}P_m$ and $P_m^*=P_m$ on Haar. The middle variable in this equality is a variable of the projector composition alone. For invariant $f$, $G_f$ is invariant, so the resulting projection is already in the invariant part. Consequently
$$
 \begin{aligned}
 \sum_j |\operatorname{Cov}_\pi(f,\phi_{mj})|^2
 &=\langle G_f,P_mG_f\rangle_\mu\\
 &=q^{-4}\int\!\!\int \rho(U)\rho(V)
 (q f(U)-q_f)(q f(V)-q_f)P_m(U,V)\,d\mu(U)d\mu(V).
 \end{aligned}                                                         \tag{15}
$$
The two independent slices in (15) come from **squaring** the row in (14), not from splitting the occurrences of a shared link within (14). In particular the Hilbert space used after coupling has the density inside both functions. For any subset of distinct $m$ of total degree at least $N$, Bessel and $r_j\le r^j$ give
$$
 \sum_m w_m\langle G_f,P_m G_f\rangle_\mu
 \le r^N\int |G_f|^2\,d\mu
 =\frac{r^N}{q^4}\int \rho^2(q f-q_f)^2\,d\mu .                       \tag{16}
$$
For non-invariant $f$ this remains an upper bound on the sum with vertex projection. For the **raw** second moments replace $G_f$ by $p f$ everywhere. This costs $q^{-2}\int\rho^2 f^2\,d\mu$ in the last factor.

The unweighted orthogonality of $\phi_{\alpha i},\phi_{\gamma j}$ cannot be applied to remove the integral in (14). Even the vacuum and an elementary square have uncentered inner product $>.47053$ under $\pi$ by (10). Moreover when computing a row with a repeated circuit one must first expand it in the matrix spaces of its true indices. For example the twice-traversed four-cycle has trace $\chi(X^2)=\chi_2(X)-1$. Counting the word as two independent fundamental labels on its support would give the wrong constant and the wrong weight. Formula (15) counts each spin space once with all its matrix multiplicities.

### 8.2 Absolute bounds for the two density factors

Let $J(U,V)=\langle\Psi(U),\Psi(V)\rangle$ on the normalized slice, $D=\sup_U J(U,U)$, and $L=\int p^2\,d\mu$. The following two bounds are enough for the calculation:
$$
 D<2845.478,\qquad L<9.856\cdot10^{25}.                               \tag{17}
$$
The large second number matters. Replacing it by 1 would be false. We give the calculation so the volume cost can be tested.

Let $c(t)=\int e^{t\chi(u)}\,du=\Phi_0(t^2)$, where
$\Phi_v(z)=\sum_{k\ge0} z^k/[k!(k+v+1)!]$, and $\delta=10^9/(10^9-1)$.
For $d=2,3$ write $O_d(t)$ for an upper bound on the spherical integral over one unit quaternion per site of the side-four $d$-torus with edge factors
$\exp(2t g_i^\top A_{ij}g_j)/c(t)$, arbitrary real matrices of operator norm at most one. By §3.1 the diagonal of $J$ is the vertex average of the product of the 192 normalized temporal weights $b/c_0$. In quaternion coordinates each is evaluated on a bilinear form with orthogonal endpoint matrices. Thus
$$
 D\le O_3(B)(\delta c(B)/c_0)^{192}.
$$
For the spatial mass use $q\ge c_0^{192}$. Indeed retain only the constant crossing kernel in the positive transfer of the three-dimensional slice. Its fourth trace gives the fourth power of the remaining two-dimensional partition after normalization. Applying the same argument there gives at least one.

For $\int\rho^2$ replace each square of a face factor by $\delta^2 e^{2B\chi}$. Hold all links except those pointing in one fixed axis. For each value of the base coordinate on that axis the omitted links form a $4\times4$ array of 16 independent Haar variables **before** inserting the crossing factors. The 32 crossing faces give a twisted spherical integral $O_2(2B)$ after scalar normalization. This bound is independent of all held links. Four arrays account for all 128 crossing faces. The remaining 64 faces form four ordinary two-dimensional tori. For a normalized exponential face the two-dimensional torus partition is $\sum_{j\ge0}R_j(2B)^{16}$, by integrating the link characters on the connected dual lattice. Equivalently project each time layer to gauge invariants on a circle, where the orthonormal basis is one character of the circle holonomy per label and the step eigenvalue is $R_j(2B)^4$. The series gives $R_j(2B)\le (2B)^j/(j+1)!\le B^j$. Hence
$$
 L\le \left(\frac{\delta^2 c(2B)}{c_0^2}\right)^{192}
       \left(\frac{O_2(2B)}{1-B^{16}}\right)^4.                         \tag{18}
$$

For clarity, the spherical bound uses the tangent method of [the original spin tails](OriginalWilsonSpinTailsAndTheSeparatedCyclesAtTheSecondRung4D.md#L98). Eliminate the sites in increasing base-four order. Initially the bounds $a_{ij}$ on the matrices in the exponent $2\sum_{i<j}g_i^\top M_{ij}g_j$ are $t$ on edges, zero otherwise. At site $i$ set $d_i=\sum_{j>i}a_{ij}^2$, $h_i=\sum_{j>i}a_{ij}$, $q_i=(1-\lambda)d_i+\lambda h_i^2$ with $\lambda=.54,.32$ respectively for dimension two and three. Use upper roundings in these three quantities. The integral at this site gives $\Phi_0(|\sum M_{ij}g_j|^2)$. Since $p_i=\Phi_1(q_i)/\Phi_0(q_i)$ is the derivative of $\log\Phi_0$ at $q_i$ and decreases by the coefficient-ratio argument in §6.2, the tangent gives a scalar factor $\Phi_0(q_i)e^{-p_i(q_i-d_i)}$ and the update $a_{jk}\gets a_{jk}+p_i a_{ij}a_{ik}$. Use the exact slope in the matrix identity, rounding up the resulting norm. In the negative exponent use a lower slope as $q_i\ge d_i$. Divide by $c(t)^{d4^d}$. The integer check through degree 180 bounds the remaining series by its last term, checks $q_i\le256$, and bounds the negative exponential by the reciprocal of a positive Taylor lower sum. This gives $O_2(2B)<128.071$, $O_3(B)<2845.478$. SharedHaarProjection.cjs uses the unrounded upper enclosures in (17) and (18).

### 8.3 Summing both mixed orders

Sum (16) first over all row coordinates with their exact weights. Pointwise,
$$
 \sum_{\alpha i} w_\alpha |\phi_{\alpha i}(U)-\pi\phi_{\alpha i}|^2
 =J(U,U)-2\int J(U,V)\,d\pi(V)+a \le 2D .
$$
Here $J\ge0$ pointwise by its vertex-average representation with positive face polynomials and $a\le D$ by Jensen. The sum of all ordered squared covariances for which **either** assignment has degree at least $N$ therefore costs at most $4r^NLD$, counting the overlap twice for an upper bound. At $N=56$ this is $<.000007205$. The corresponding bound for raw second moments is $2r^NLD$ since the pointwise sum there is just $J(U,U)$. The latter can be used in a signed comparison if its relation to the full box is kept as follows.

## 9. The finite residual and the denominator

Put $h=H_{12}/(v_0q)^2$, $s=\sqrt{F_{12}}/(v_0q)^2$.
Let $I=I(M,N)$ retain the **entire** matrix spaces at assignments of maximum bond label $\le M$ and total degree $<N$, with $M=3,4$ and $N=52,54,56$. Use $h_I,s_I$ for the corresponding two and four periods of this compressed transfer, in the same units as $h,s$. In the spin basis its matrix is the principal submatrix of $\pi(\Psi\Psi^*)$. The compression keeps $\pi$ unchanged. By the positive eigenvalue min-max principle $s\ge s_I\ge a_I^2$, and $a_I>1.1382$ by §7 since all coordinates used there survive.

In $h$ every ordered pair contributes an absolute squared **raw** matrix entry. The part with either assignment exceeding the per-edge cutoff is at most $\eta_M h$, where
$$
 \eta_3=.000232,\qquad\eta_4=.000000458 .
$$
To see this mark one temporal face with its index above $M$, leave every other weight unchanged and use a union bound in that nonnegative **pair** expansion. This is the single-mark version of §3.3 evaluated at the endpoint. The two time links at each layer remain distinct and the two spatial links are still common. The numerator is bounded by (4) starting at $M+1$ with $x=A(5,0)$, $y=A(4,0)$ and the denominator by the double deletion there. In detail, the spatial inputs in the comparison have not been clipped. In the units of $h$ the two ledgers are $<.000231981h$ and $<.000000457858h$. No assumption on the sign of a spatial expansion is needed. The union bound includes both orientations of the mark. By §8.3, writing $b_N=2r^NLD$,
$$
 0\le h-h_I\le\eta_M h+b_N,\qquad
 h_I=d_I+P_I+U_I,\quad s_I=\sqrt{d_I^2+E_I}.                            \tag{19}
$$
Here $P_I$ is the part in §§4–6 on the retained assignments and $U_I$ the remaining ordered sum in (13) on $I$. The covariance on this subset is exactly the corresponding principal block of the original covariance. In particular $P_I<.00838829$ without changing the spatial probability. Formula (19) does **not** compare separate centered cross terms by monotonicity of raw squares.

For $c=\sqrt{3176/3125}$ the following is sufficient:
$$
 U_I-\frac{E_I}{s_I+d_I}-(s-s_I)
 \le [c(1-\eta_M)-1]s-P_I-b_N.                                         \tag{20}
$$
Indeed $(1-\eta_M)h\le h_I+b_N$ and the left side is $h_I-s-P_I$. This keeps the extra credit of the full box even when comparing with a compression. The following numbers are lower bounds on the **right side**, using $c>1.0081269$ and (12).

| Maximum label | First omitted total degree | Upper bound on $b_N$ | Available in (20) |
|---:|---:|---:|---:|
| 3 | 52 | .001175750 | .000650 |
| 4 | 52 | .001175750 | .000960 |
| 3 | 54 | .000065081 | .001770 |
| 4 | 54 | .000065081 | .002070 |
| 3 | 56 | .000003603 | .001830 |
| 4 | 56 | .000003603 | .002135 |

With $N=50$, the same upper ledger for $b_N$ exceeds .02124, larger than the available allowance. This tests the estimate using the squared density. It does not give a lower bound on a mixed Wilson response. No limit in the side, the coupling, the horizon or the cutoff occurs in (19). At $M=3,N=54$ the outstanding terms have labels zero through three and degrees at most 52, including all products of repeated circuits with these data. Retaining just the binary part or the first nonvanishing Taylor coefficient would omit terms in $U_I$.

## 10. Replacing the failed degree-50 price by projection on subsets of parallel links

### 10.1 Identity with the whole interacting density inside

This replaces $b_N$ in (19), leaving $h$, $s$, the degree on each bond and the sign of (1) unchanged. For a set $R$ of positive links put
$$
 Q_R g(W)=\int g(W,u_R)\,d\mu_R(u_R).
$$
Regard this as constant on the integrated links. It is an orthogonal projection on **product Haar**. Here $W$ is the configuration on the other positive links. Applied to (15), its exact squared norm is
$$
 \int |Q_R G_f|^2\,d\mu=
 \frac{1}{q^4}\int d\mu_{\bar R}(W)\,d\mu_R(u)\,d\mu_R(v)\;
 \rho(W,u)\rho(W,v)
 [q f(W,u)-q_f][q f(W,v)-q_f].                                    \tag{21}
$$
For the raw version replace the brackets by $q f(W,u)$ and $q f(W,v)$, leaving a net $q^{-2}$. In particular a face containing no member of $R$ contributes its **square**. A face with two members of $R$ contributes one factor using both variables in $u$ and another using both variables in $v$. The factors of a given copy meet on the original shared links throughout. The case $R=\varnothing$ recovers exactly the squared-density cost in (16). There is no conditional Wilson normalization at the individual sites of $R$.

For an assignment $\gamma$, write $k_i(\gamma)$ for the number of positive links of direction $i$ carrying a nonzero label, $K=\sum_i k_i$, $n=\sum_e\gamma_e$. Haar integration of a nontrivial representation is zero. Thus
$$
 Q_R P_\gamma=P_\gamma Q_R=
 1_{\{\operatorname{supp}\gamma\cap R=\varnothing\}}P_\gamma .
$$
Pick $i$ uniformly from the three axes. In that direction alone, include each link in $R$ independently with probability $1-t^3$, $t=13/20$. The exact expected projector multiplier is
$$
 \omega_\gamma=\frac13\sum_{i=1}^3 t^{3k_i}
 \ \ge\ t^K\ \ge\ t^n.                                               \tag{22}
$$
For a product of $k$ occupied links in one direction the independent check counts by the number $l$ of retained links. Its survival probability is
$\sum_{l=k}^{64}\binom{64-k}{l-k}(t^3)^l(1-t^3)^{64-l}=(t^3)^k$.
The checker verifies all 65 possible $k$ and the arithmetic-geometric inequality on all $65^3$ ordered triples. The second inequality in (22) holds for **all** repeated labels since $0<t<1$ and $K\le n$. Each matrix coordinate of the whole same-label subspace has the same multiplier, regardless of the number of circuits in a matching. The erasure is of one **link**, never of one occurrence. There is no multiplier for the number of ways to write a tensor in a redundant pairing frame.

For any set of patterns $S$ and any square-integrable $g$, the exact identity and inequality are
$$
 \sum_{\gamma\in S}\omega_\gamma\|P_\gamma g\|_2^2
 =\mathbb E_R\left\|\sum_{\gamma\in S}P_\gamma Q_Rg\right\|_2^2
 \le \mathbb E_R\|Q_R g\|_2^2 .                                        \tag{23}
$$
This is just the finite orthogonal sum of the product Haar projectors. On $n\ge N$,
$w_\gamma\le r^n\le(r/t)^N\omega_\gamma$.
One may choose a different sublist for every first assignment. In particular for the **raw** matrix $M_{\alpha i,\gamma j}=\pi(\Psi_{\alpha i}\Psi_{\gamma j})$ the one-sided high charge obeys
$$
 \begin{aligned}
 \sum_{\alpha i,\ |\gamma|\ge N,\ j}|M_{\alpha i,\gamma j}|^2
 &\le(r/t)^N\mathbb E_R\sum_{\alpha i}\|Q_R(p\Psi_{\alpha i})\|_2^2\\
 &=(r/t)^N\mathbb E_R\int
 \frac{\rho(W,u)\rho(W,v)}{q^2}\,J((W,u),(W,v))\,dW\,du\,dv\\
 &\le (r/t)^N D L_t,\qquad L_t=\mathbb E_R\|Q_Rp\|_2^2 .
 \end{aligned}                                                       \tag{24}
$$
All unlabelled differentials here are product probability Haar. The bound $|J(X,Y)|\le D$ is Cauchy on the feature vectors. For centered entries the corresponding kernel is $J_c(X,Y)=\langle\Psi(X)-v,\Psi(Y)-v\rangle$, bounded by $2D$ using §8.3 and Cauchy. Doubling (24) covers both orders with the high-high terms possibly paid twice. Thus the valid raw substitution is
$$
 b_N^{\rm sub}=2(r/t)^N D L_t .                                       \tag{25}
$$
The centered version costs twice (25). The gain comes from reducing the norm on the right of (23), not from asserting cancellations between nonnegative squares.

### 10.2 Computing $L_t$

For a fixed direction split its 64 links into four arrays by the coordinate along that direction. All transverse links remain common. On replacing the $384$ spatial factors of $\rho(W,u)\rho(W,v)$ by their exponential upper envelopes, the 64 transverse faces occur twice. They give the same four two-dimensional integrals as in (18). At fixed transverse data a crossing face consists of two neighboring parallel links in one array, with orthogonal left and right transports from the transverse data. Each array is the graph $C_4^2\simeq Q_4$ with 16 sites and 32 undirected edges.

At a site in the mask use two independent Haar variables, one per copy. At an unmarked site use **one** Haar variable for both. For each original edge $ij$ insert two edges of weight $B$, connecting the endpoints of the same copy. Parallel edges on two shared sites can be combined at cost $2B$ by the triangle inequality. There are always 64 edge occurrences on $16+|R_{\rm array}|$ sites. Apply the elimination in §8.2 to this graph, calling its upper output divided by $c(2B)^{32}$ the number $O(R_{\rm array})$. The denominator is the **same** for every mask, even when no site is shared. It is only an accounting choice in factoring out $c(2B)^{192}$.

Use the Gray-coordinate bit pattern of the mask as an integer. Taking one representative from each orbit of translations and permutations of the four bits gives 402 representatives. An arbitrary transverse field need not have the same symmetry. Only the bound, which permits every orthogonal transport, is moved by this relabelling. Eliminate marked sites first in increasing order, then their second copies in that order, then unmarked sites in increasing order. Minimize the five separately valid tangent bounds with $\lambda\in\{.10,.25,.40,.50,.56\}$. With $\tau=t^3$,
$$
 \bar O=\sum_{A\subseteq Q_4}(1-\tau)^{|A|}\tau^{16-|A|}O(A)
 <.0146176700,\quad
 L_t\le
 \left(\frac{\delta^2 c(2B)}{c_0^2}\right)^{192}
 \left(\frac{\bar O}{1-B^{16}}\right)^4
 <16725933710.                                                        \tag{26}
$$
The fourth power uses independent mask choices on the four arrays **after** obtaining a uniform bound at fixed transverse links. It does not assert independence of Wilson arrays in the interacting slice. For a separate geometry check, SharedHaarProjection.cjs builds the original torus by positive coordinate increments and checks every one of the 65536 lifted mask multigraphs against bit flips, site degrees 4 or 8 and every single and double edge. It also checks orbit multiplicities by cardinality. For the smaller unmasked case, (18) instead of (26) supplies the control in §9.

### 10.3 Consequences and sign of the arithmetic control

Bounds rounded outwards from the integer checks, in the units of (19), are

| First omitted degree $N$ | Raw bound (25) | Available in (20) at $M=3$ | Available at $M=4$ |
|---:|---:|---:|---:|
| 50 | .000000008152 | .00183709 | .00213949 |
| 44 | .000003626 | .00183347 | .00213587 |
| 40 | .000211205 | .00162589 | .00192830 |
| 38 | .001612119 | .00022498 | .00052738 |

At $M=4,N=50$ the original loss calculation was
$$
 [1.0081269(1-.000000458)-1](1.1382)^2-.00838829-.021241333334
 <-.01910182 .
$$
The last term was an **upper** estimate on omitted mass. Its excessive size only invalidates the proposed payment. Equation (25) replaces it by $<.000000008152$ at exactly the same cutoff. With $N=36$ this new raw estimate still costs $.01230526$ rounded up, which again fails the payment test. These are controls on two sufficient estimates. Neither gives a counterexample to (1).

Thus, for instance, at $M=4,N=40$ the signed residual in (20) is confined to unequal assignments of total degrees at most 38 in each slot, with labels at most four. The upper allowance is **at least** $.00192830$. The cutoff and the charge on all the discarded terms have been accounted for. A comparison of the remaining left side to this allowance is separate.

## 11. Joint estimates at the bottom of the retained sum

The arguments in this section are on the finite polynomial law $\pi$ from §4. MixedDetours.cjs checks the geometrical counts and real bounds by integer inequalities. In particular the exponentials used on a few selected links below do not change the measure on the held links.

### 11.1 A variance bound with two private integrations

Let $C$ be an elementary square or straight winding line. For $e\in C$ omit the face $C$ itself if it is elementary and write $S_e$ for the sum of the remaining $b=3$ or $4$ oriented unit staples. In each of these faces take the link opposite $e$. These $b$ links are distinct, disjoint from $C$, pairwise in no common face, and occur in no other staple in any of the sums $S_g$ for $g\in C$. On $Q_6$ the opposite edge in direction $i$ is a translate by the transverse bit which generated the face. A side of a staple uses a different bit. The check tests every incidence in all 960 choices $(C,e)$, including incidences at the periodic seam.

Condition on all links except these $b$ opposite links under the **original** probability $\pi$. The remaining factors split by link. A staple is a left and right translate, possibly inverted, of the corresponding variable. Its mean has length at most $.653$, its index-two matrix mean has norm at most $.335$ by (3) with $(4,0)$. This also follows by the exponential comparison and continued fractions at $4B$ with the polynomial error. Thus for any held unit vector $A$ in four dimensions,
$$
 \begin{aligned}
 E(|S_e|^2\mid{\rm held})&\le b+b(b-1)(.653)^2,\\
 E(\langle S_e,A\rangle^2\mid{\rm held})&\le b(1+3\cdot.335)/4+b(b-1)(.653)^2 .
 \end{aligned}
$$
The second line uses $4\langle U,A\rangle^2=1+\chi_2(UA^{-1})$ and independence only on this fiber. The first bounds are $5.56,9.12$ and the second are $4.07,7.73$ for the two types. The **unconditional** first bounds improve to $4.51,7.02$ by §6.2.

Put $u_e=R_1(B|S_e|) S_e/|S_e|$, with value zero at zero. For $V(x)=R_1(B\sqrt{x})^2$, monotonicity of $R_1(t)/t$ yields $\langle u_e,A\rangle^2\le V(\langle S_e,A\rangle^2)$. The following affine upper envelopes apply to $V$ throughout $[0,16]$. The last column gives the upper expectation under the preceding bound on $E x$, conditionally for the first four rows.

| $E x$ at most | slope | intercept | upper expectation |
|---:|---:|---:|---:|
| 4.07 | .03415 | .04485 | .185 |
| 7.73 | .02312 | .10795 | .290 |
| 5.56 | .02884 | .07025 | .232 |
| 9.12 | .02035 | .13120 | .318 |
| 4.51 | .03243 | .05225 | .200 |
| 7.02 | .02478 | .09570 | .270 |

On each interval of length .001 bound $V$ by its right value and the affine function by its left value. Use the upper initial ratio $r_5/t=1/6$ of §6.2, followed by four reciprocal steps. All 96000 inequalities are strict by integer cross multiplication.

Now let $A_C$ be a choice of $l=2,3,4$ free edges of $C$, and $m_C$ the conditional trace mean given all links outside $A_C$. This second conditional operation integrates the edges of $C$, different variables from the preceding private integrations. Under the true marginal of the held field, $s_1=\prod_{e\in A_C}|u_e|$. For a square the conditional numerator in §6.1 has leading term $2L_1 s_1\Re P$. The product $s_1\Re P$ is a real part of ordered quaternion factors $u_e$ and held links, using conjugation for a reversed step. With the other factors held fixed its square is a directional square times the squared lengths of those factors. The opposite-link integration for that edge leaves every other factor fixed. Next take scalar upper bounds one edge at a time, finishing with the unconditional bound. The tower property gives
$$
 E(s_1\Re P)^2\le .185(.232)^{l-2}(.200),\qquad
 E s_1^2\le (.232)^{l-1}(.200).
$$
Here and below $E(s_1\Re P)^2$ denotes the expectation of the square. No joint independence of different stars is used. The ratios $R_j(t)/R_1(t)$ are increasing products of consecutive Bessel ratios, and $R_1(3B)>.5605$. Define
$$
 H_l=3L_2(s_2^*/.5605)^l+\sum_{j=3}^{14}(j+1)(s_j^*/.5605)^l .
$$
The other numerator terms have absolute sum at most $s_1H_l$. The denominator estimate of §6.1 also works for $l=2$ by the same one-face convolution. Therefore
$$
 \operatorname{Var}_\pi m_C\le E(m_C-f)^2
 \le \frac{(2L_1\cdot .431+H_l\cdot .482)^2}{D_l^2}
      (.232)^{l-2}(.200)+9\cdot10^{-6}.
$$
Here $.431^2>.185$ and $.482^2>.232$. The last debit covers the difference between squares of two centered means within $10^{-6}$, both traces bounded by 2. For a line there is no central face and one obtains $4(.290)(.318)^{l-2}(.270)+9\cdot10^{-6}$. In particular usable upper variances on the actual law are
$$
 \begin{array}{c|rrrr}
 l&0&2&3&4\\\hline
 V_l\ {\rm square}&.949&.365&.046&.0084\\
 W_l\ {\rm line}&1.038&.313209&.0996066&.0316810368 .
 \end{array}                                                        \tag{27}
$$
The column for $l=0$ is the raw variance from (10) and its line counterpart.

### 11.2 Both orders and all overlaps of degrees four and six

For two observables free only edges of the first outside the second and edges of the second outside the first. Require that no face contains both a free edge of the first and a free edge of the second. Their covariance is exactly that of their conditional means by conditional independence. Cauchy now costs a product of the variances in (27) for a squared covariance. Center flips preserve the entire density and force different mod-two winding vectors to give zero.

For the four-by-four sum, after removing common edges draw a bipartite edge for each cofacial pair of remaining edges. The following are **ordered** multiplicities after the winding test. The selected columns give free counts in either convenient order.

| Type | Common | Bipartite edges | Count | Free |
|---|---:|---:|---:|---:|
| square | 4 | 0 | 192 | 0,0 |
| square | 0 | 0 | 25152 | 4,4 |
| square | 0 | 1 | 4608 | 4,3 |
| square | 0 | 2 or 3 | 4224 | 3,3 |
| square | 0 | 4 | 384 | 4,0 |
| square | 1 | 0 | 768 | 3,3 |
| square | 1 | 2 | 1536 | 3,0 |
| line | 4 | 0 | 48 | 0,0 |
| line | 0 | 4 | 192 | 4,0 |
| line | 0 | 0 | 528 | 4,4 |

The checker explicitly tests deletion of one endpoint on each side in the 4224 cases. The multiplicities sum to $192^2+3\cdot16^2$. Multiplying the sum by $r^8$ improves the first price in (6) in dimensionless units to **.00296360**.

The 2560 six-cycles have sector counts $1408,384,384,384$ in the trivial and three unit sectors. Cyclically nonreversing length-six paths have no repeated vertex since a split would require two cycles of length at least four. For a six-cycle free $j$ mutually noncofacial edges. The variance cost is bounded by
$$
 T_0=1+3(.335)^2,\quad T_j=4(.270)(.653)^{2j-2}+9\cdot10^{-6}\quad (j>0).
$$
Indeed for $j>0$ the conditional trace of a simple word is the trace of the ordered product with its free factors replaced by their first moments. Use the exponential comparison for those at most 24 unary factors, the pointwise bound on $j-1$ first moments and the final unconditional second moment from §11.1. The case $j=0$ uses §5.2.

With the four-cycle first, counts by common support size $0,1,2,3$ are respectively $260352,21504,3840,3072$. Their sum is $192\cdot1408+48\cdot384$. Size three is exactly the set of detours in §6.3, checked by symmetric difference. Size zero is accounted for in §11.3. The following table covers **all** size one and two cases. For each candidate set on the first walk, delete its cofacial neighbors from the second walk's private edges, take the largest independent set there, and minimize the product cost. A single selected first edge is priced as zero free by conditional Jensen.

| Type | Common | Free on first | Free on second | Count |
|---|---:|---:|---:|---:|
| line | 2 | 2 | 0 | 768 |
| line | 1 | 3 | 0 | 768 |
| square | 1 | 3 | 2 | 16128 |
| square | 2 | 0 | 2 | 1536 |
| square | 2 | 2 | 1 | 1536 |
| square | 1 | 3 | 0 | 1536 |
| square | 1 | 3 | 1 | 3072 |

Twice the sum of count times $r^{10} V_l T_j$ or $r^{10} W_l T_j$ is **below .00237903**. This is additional to the detour cost.

### 11.3 All disjoint four-to-higher assignments and the remaining ledger

Use $I(4,40)$ from (19). Split the nonconstant retained coordinates into walks and the rest $R$ of degree at least six. Let
$$
 h_R^2=\|C_{RR}\|_{\rm HS}^2,\qquad
 \delta_4^2=r^8[(192 V_4)^2+3(16 W_4)^2]<(.005627)^2.
$$
For a walk $X$ put $A_X=E_\pi[\Psi_X-\pi\Psi_X\mid\text{all links outside }X]$. If $Y$ uses no edge of $X$, the exact covariance is $\langle A_X,\Psi_Y-\pi\Psi_Y\rangle_\pi$. The linear map taking coefficient vectors to sums of centered features in a sector has Gram matrix $C_{RR,\nu}$ there. Its squared operator norm is at most $\|C_{RR,\nu}\|_{\rm HS}$. Apply this to the adjoint at $A_X$, enlarging the sum of squared pairings to all retained higher features in the sector. The enlargement bounds a sum with $A_X$, without identifying the extra pairings with the original covariances. Summing $\|A_X\|^2$ by (27), then using Cauchy across the four sectors, bounds **both** orders together by
$$
 2\sum_X\sum_{Y\in R,\ \operatorname{supp}Y\cap X=\varnothing}|C_{XY}|^2
 \le 2\delta_4 h_R .                                                \tag{28}
$$
This includes every invariant coordinate on every repeated circuit with the stated support. The $42816$ products in §6.4 called edge-disjoint there have $Z$ disjoint from $X$ but assignment $XZ$ **contains** $X$. Their payment remains in §6.4.

Let $z$ be the charge in $C_{RR}$ off equal assignments and off the 6144 exchanges. Let $y$ be both orders of shared-edge four-to-degree-at-least-eight charges after removing just the coordinates of §6.4. Thus $h_R^2\le .00035243+.000315720+z$. The fixed price $P_*$ obtained by summing the unrounded bounds in (27) through the two tables, all three fees in §6.4 and $.00035243$ is below $.00770000$. Hence a sufficient remaining inequality is
$$
 z+y+2\delta_4\sqrt{.00066815+z}
 -\frac{E_I}{s_I+d_I}-(s-s_I)
 \le [c(1-\eta_4)-1]s-P_*-b_{40}^{\rm sub}.                           \tag{29}
$$
The right side exceeds $.0028278$. For example $z+y\le .00222$ would suffice even before the two displayed credits, as can be checked by squaring with a positive remainder. No smallness of $z+y$ follows from (28) by itself.

## 12. Scalar subtraction on a three-edge segment and the complete walk sum through degree six

### 12.1 Removing a detour before a norm

Let $Y$ be a six-cycle, $P$ an elementary plaquette with three edges in $Y$. The edges form a segment on the simple cycle. Replace that segment by its complementary edge, called the chord. The resulting four-cycle is $B=Y\mathbin{\triangle}P$ in support notation. In this paragraph the coupling is still $12223/25000$. Let $m=f/2$. Use the traversal for which the three-edge word times the inverse chord is a plaquette holonomy. With the chord held and the unary comparison of §6.1, the conditional mean of this holonomy equals
$$
 m\,1+e_P .
$$
To estimate the quaternion error, the covariance matrix of the four coordinates in the single central law $w$ has diagonal entries $L_1/4,(1-g/4)/3,(1-g/4)/3,(1-g/4)/3$. Its norm is $K/4$ with $K=(4/3)(1-g/4)>L_1$. For the first harmonic in the numerator this gives $K s_1$ in norm. For harmonic $j\ge2$ test the error against a unit quaternion and use Cauchy, giving $\sqrt{1.12 K/4}<.53$ before multiplication by $(j+1)s_j$. Consequently
$$
 \|e_P\|\le H s_1,\qquad
 H=\frac{K+.53\sum_{j=2}^{14}(j+1)(s_j^*/.5605)^3}{D_3},\qquad
 \sup\|e_P\|<.231,\quad
 \big(\pi\|e_P\|^2\big)^{1/2}<.136 .                                \tag{30}
$$
Indeed $s_1\le(s_1^*)^3$ and $\pi s_1^2\le (.232)^2(.200)$ by §11.1. All these bounds concern the conditional expression with the exponential unaries, averaged on the actual marginal. Reversing or cyclically changing the traversal keeps the scalar part and the norm.

Choose some edges of $Y$ free. Only allow choices in which every face meeting two or more free edges meets exactly three and these triples are disjoint. Each remaining free edge is a singleton. In particular there is no interaction between two different groups of free variables given their complement. Let $\mathcal B_Y$ list the shortened cycles associated to the triples. Form
$$
 D_Y=\chi(Y)-m\sum_{B\in\mathcal B_Y}\chi(B).
$$
The centered conditional mean of $D_Y$ has the following upper $L^2(\pi)$ norms.

| Free groups | Norm |
|---|---:|
| zero through four singletons alone, in order | 1.157, 1.040, .679, .444, .290 |
| one triple | .273 |
| one triple and one singleton | .178 |
| two triples | .063 |

The first row uses $T_j$. For one triple substitute (30) at its original position in the ordered product. The $m$ term cancels **with its chord still present**. Bound the remaining trace by twice the quaternion norm. A separate singleton multiplies the bound by $.653$. Two triples have a common chord traversed in opposite directions in the two reductions. Expanding the product and subtracting both shortened traces leaves the trace of the product of the two errors, with unit transports, minus the constant $2m^2$. The latter disappears on centering. The $L^2$ cost is at most $2(.231)(.136)$. These products use a supremum on one factor, with no independence of the two error fields on the marginal. In the last three prices $2\cdot10^{-6}$ suffices for polynomial comparison. At most 24 unary faces are changed, each conditional density ratio is within $\exp(\pm48\cdot10^{-9})$ after normalization and $|D_Y|\le 2+4m$. The geometry check also checks the allowed singleton counts and the two-triple chord for every choice.

### 12.2 Pairwise estimate, symmetries and a conditional reflection

For a four-cycle use $\mathcal B_X=\varnothing$, with the centered conditional norms from (27) rounded up to thousandths. A singleton alone can always use the raw bound. Choose free sets on the two cycles avoiding every edge read by the opposite residual, including its chords, with no face joining the free sets. Conditional independence and (30) apply to the first term in the exact expansion
$$
 \begin{aligned}
 \operatorname{Cov}(\chi(X),\chi(Y))={}&\operatorname{Cov}(D_X,D_Y)\\
 &+m\sum_{B\in\mathcal B_X}\operatorname{Cov}(\chi(B),\chi(Y))
 +m\sum_{B\in\mathcal B_Y}\operatorname{Cov}(\chi(X),\chi(B))\\
 &-m^2\sum_{A\in\mathcal B_X,\ B\in\mathcal B_Y}
       \operatorname{Cov}(\chi(A),\chi(B)).
 \end{aligned}                                                     \tag{31}
$$
In particular the double correction is subtracted once. Take absolute values in (31) **after** the subtractions in the two residuals. Shortened pairs use the previously available absolute covariance bounds in increasing order $44,46,66$. The checker takes the minimum over the admissible cuts and applies §6.3 on the detour pairs. It uses $m<.236$ for the absolute costs and rounds the result up in millionths. Coincident cycles always permit the variance bound. Denote these upper bounds by $b(X,Y)$.

Under the actual spatial law the images of $Y$ under symmetries fixing $X$ all have the same covariance with $\chi(X)$. For a nonempty subset $S$ of these images one can replace $Y$ by their **mean observable**. For example, if the same edges of $X$ are shared by all members, condition on all links except a chosen set on $X$ disjoint from those edges. With $d_X$ the applicable conditional norm bound for $\chi(X)$, one gets the squared price
$$
 \frac{d_X^2}{|S|^2}\sum_{Y,Z\in S} b(Y,Z) .
$$
This uses no chord subtraction on $X$ in that conditional test. For the entire orbit the unconditioned variance of $X$ works in place of $d_X^2$.

For a second test, reflect in two opposite site planes along one axis of $C_4^3$, writing $\theta$ for the reflection. If $X$ lies in one closed half and all members of $S$ lie in the other, the squared covariance is at most
$$
 b(X,\theta X)\frac{1}{|S|^2}\sum_{Y,Z\in S} b(Y,\theta Z).
$$
Indeed, fixing the tangential links in both planes, no face joins the two free halves, and reflection identifies their **normalized conditional laws**, since reflected faces have the same trace. Under inversion of a link the Haar differential is unchanged. The covariance equals the pairing of the two centered conditional means. Their squared norms equal the covariances against the reflected observables. This argument does not condition on any additional endpoint source.

### 12.3 Coverage and remaining size

The isometries used are bit translations in Gray coordinates, permutations of axes and swaps within the three bit pairs. They act by physical rotations, reflections and translations of the torus. For lattice automorphisms an image trace is unchanged by choosing the opposite traversal. The first-index orbits have sizes $48,192$ in degree four and $768,384,384,768,256$ in degree six. MixedDetours.cjs constructs all images, rejects overlap and checks exact coverage. At a fixed first cycle it generates the second-index orbits under the stabilizer, checks coverage by summing counts and takes the best of the preceding prices. The following table uses the number of common edges. Counts in the middle column use only the order $46$, and its price already includes $64$. Counts in the right column are ordered.

| Common edges | $46$ count | $66$ count |
|---:|---:|---:|
| 0 | 260352 | 2072832 |
| 1 | 21504 | 246528 |
| 2 | 3840 | 80640 |
| 3 | 3072 | 16128 |
| 4 | 0 | 6144 |
| 5 | 0 | 0 |
| 6 | 0 | 2560 |

For $66$ the sum is $1408^2+3\cdot384^2=2424832$ as required by the sector sizes. Since every nontrivial coordinate of degree below eight is a simple cycle with its sole normalized trace coordinate, this exhausts the low block $L$. With the exact count-weighted prices multiplied by $r^8,2r^{10},r^{12}$ respectively,
$$
 \|C_{44}\|_{\rm HS}^2<.00296360,\quad
 2\|C_{46}\|_{\rm HS}^2<.00206063,\quad
 \|C_{66}\|_{\rm HS}^2<.00150760,\qquad
 \|C_{LL}\|_{\rm HS}^2<.00653182.                                   \tag{32}
$$
The last price uses unrounded bounds. In this check the integral operations leading to the estimates are on paper. For local numerical operations the prices in millionths have integer products checked within the safe integer range. Integer divisions for upper prices use ceilings. Sums of squared prices, rational tests and the last comparisons use unbounded integers.

Keep $I(4,40)$ and now write $T$ for its degree-at-least-eight part. Credit the $48$ terms of §6.4 once, and the equal-assignment part of $TT$ at the price of (8) less the exact six-diagonal price $2560 r^{12}(1+3(.335)^2)^2$. The remaining allowance in (20) is greater than **.00229214**. It applies to the sum of the other $LT,TL$ terms and the unequal $TT$ terms less the two credits $E_I/(s_I+d_I)$ and $s-s_I$. Neither $66$ exchanges nor the $46$ detours are charged a second time.

There is a competing sufficient test which requires **only** an estimate on unequal pairs within $T$. In the Hilbert space of the actual $\pi$, let $K_L,K_T$ be the sums of rank-one operators of the individual centered coordinates in these two blocks. Then
$$
 \|C_{LT}\|_{\rm HS}^2=\operatorname{Tr}(K_L K_T)
 \le\|C_{LL}\|_{\rm HS}\|C_{TT}\|_{\rm HS}.
$$
For this test do not precharge §6.4. If the total unequal-assignment $TT$ charge is at most $.000207$, then the entire squared $TT$ norm is below $.00022089+.000207<.0207^2$. Both mixed orders are covered and
$$
 \operatorname{Tr} C_I^2\le(\|C_{LL}\|_{\rm HS}+\|C_{TT}\|_{\rm HS})^2
 <(.08082+.0207)^2 < [c(1-\eta_4)-1]s-b_{40}^{\rm sub}.                 \tag{33}
$$
The calculation of (33) keeps the principal block of the original covariance. In particular all scalar, adjoint and repeated-line coordinates of the higher part are still in the norm to be bounded. The estimate $.000207$ is a sufficient input, not a consequence of (32).

## 13. Repeated circuits through eight and the later diagonal

### 13.1 Local second moments for the tensor coordinates

For a square or line write $U$ for its holonomy. Given the complement of all its links,
$$
 E[\chi(U)^2\mid{\rm off}]\le1.22,\qquad
 E[\chi_2(U)^2\mid{\rm off}]\le1.80 .
$$
For a square the first bound is the squared-trace upper bound of §6.1 with the denominator $D_4$. The second uses $\int w\chi_2^2\le1.12$, so an upper bound is $1.12(1+\sum_{j=1}^{16}(j+1)^2(s_j^*)^4)/D_4+10^{-6}$. For a line apply the independent one-link means to $1+\chi_2$ and $1+\chi_2+\chi_4$, with bounds $.335,.052$ in the two representations. These factors are for a single trace per line, evaluated on the same four links in every occurrence.

For any direction $A$ of length one held outside the chosen edges, the conditional second moment of $\langle A,U\rangle$ for a square or line is at most $.36$ for four free edges and $.43$ for three. For a line use $(1+3(.335)^3)/4$. For the square, write $b_2=(1-g/4)/3$ and $b_4=k/16$. In the law $w$ the second moment is between $b_2$ and $g/4$, and its fourth moment is at most $b_4$. Indeed the fourth moments along the real and a transverse direction are $b_4$ and $(1-g/2+b_4)/5$, and the mixed two-and-two moment is $(g/4-b_4)/3$. The fourth moment in an arbitrary direction is bounded by $b_4$ since the transverse fourth moment and three times the mixed moment are both at most $b_4$. This calculation uses rotational invariance in the imaginary three-space. Cauchy bounds the coefficients about the single-face directional second moment by $\sqrt{1.12(b_4-b_2^2)}<.32$. The claimed bounds follow from $g/4+.32\sum_{j=1}^{14}w_j/D_l+10^{-6}$.

### 13.2 Exact multiplicity at degree eight

Write the parity mask of an assignment as the set of links with odd index. All degree-eight coordinates, listed by support type, have these upper bounds on the **trace of their covariance block divided by $r^8$**, with $r=.23527$. The last type is priced separately.

| Type | Masks | Bound |
|---|---:|---:|
| Simple cycle | 39840 | 1.337 |
| Two vertex-disjoint four-cycles | 23880 | 1.43 |
| Two four-cycles meeting at one vertex | 2880 | 2.90 |
| Two four-cycles sharing one edge, index two on it | 1920 | 1.301 |
| Index two around one four-cycle | One empty mask, 240 assignments | $1.80(t/r^2)^4$ per assignment |

To verify exhaustion, split a nonsimple cyclic word as in §5.2. If there are several words both have length four. Thus all edge multiplicities before permutations are recovered by the simple-cycle list and the unordered four-cycle pairs with repetition. Simple-cycle vertices contract uniquely. A figure eight has two independent coordinates, as in §6.4. The shared edge gives one trivalent invariant at each end and a single coordinate overall. Repetition of the identical four-cycle gives $\chi_2$ with coefficient $t^4$ in the kernel. The index-zero pieces of the corresponding products belong to lower assignments. Enumerating the nonempty masks with rejection of any collision shows that each determines its assignment. The only multi-assignment mask is empty.

A simple eight uses §5.2. In a pair with no common edge, condition first on one whole four-cycle, giving $E x^2 y^2\le1.22\cdot1.17$ even at a common vertex. At that vertex the extra coordinate contributes at most $(16/3)(.36)(1-.962/4)$ by the conditional directional bound. Here $E y^2\ge .962$ by the line spin bound or by positivity of the insertion $\chi_2$ in an elementary face, since $w\chi_2$ has nonnegative coefficients. With one shared edge the complementary coordinate is $(2/\sqrt3)(xy-\chi(XZ)/2)$ in the traversal of §6.4. Before the factor $2/\sqrt3$ it is a linear form on $X$ with squared coefficient length $1+2y^2$, by quaternion multiplication. Condition on the three private edges of $X$. Including the weight change gives at most $(t/r^2)(4/3)(.43)(1+2\cdot1.17)<1.301$. In these uses $r_1\le r$ has already been applied to every remaining fundamental link.

For two assignments the squared cross-block norm is at most the product of the two covariance traces by Cauchy on their coordinates. For the last row this gives the entire empty-mask block, including every mixed pair, for at most $(240\cdot1.80t^4)^2$. For two nonempty masks differing by the boundary of one elementary face, the ordered counts in table order are
$$
 \begin{pmatrix}
 165888&6144&9216&30720\\
 6144&0&0&0\\
 9216&0&0&0\\
 30720&0&0&0
 \end{pmatrix}.
$$
There is no four-edge mask at eight, so these exhaust the one-face pairs. MixedDetours.cjs computes the matrix once with a fixed face times 192 and independently by running over all faces meeting each mask. A disjoint toggle would produce at least ten edges. The nonempty diagonal costs below $.000013000$, the one-face pairs below $.000043916$, and the full empty block below $.000000746$. Their unrounded combined price is below **.000057661**.

### 13.3 All repeated words of degree ten and beyond on the diagonal

At degree ten a single cyclic word has at least one edge used only once. Otherwise at most five distinct edges occur. A connected simple support without a leaf and with at most five edges in the bipartite cube can only be a square, which would force length divisible by four. Condition on one such edge for the cost $(1+3v)^2$ in (9). For a four-cycle paired with a six-cycle, when no edge is shared condition on the square or line for the cost $(1.22(1+3v^2))^2$. If they share edges, use $|\chi_6^{\rm walk}|\le 2$ for the fundamental trace of that walk, leaving the **same** other trace under its marginal for the cost $(4\cdot1.17)^2$. The second cost is higher and at most 30 choices per six-cycle need it. The prefactor bound in §5.2 still applies. In particular the single-word counting factor is $\operatorname{Tr} B_*^{10}/20$ since the old factor 16 has been removed.

For degrees at least twelve put $b_j=8\operatorname{Tr}(B_*^j)z^j/j$ using §5.1's generating variable $z=.06565$. In any list containing a four- or six-cycle, keep that trace in the expectation and use the maximum 2 on **every other** trace. This reduces the old charge by a factor at most $q_*=[(1+3v^2)/4]^2$ regardless of any repeated links. In $G$ the tail with neither type is bounded by
$$
 U=\frac{G(z)}{\sum_{k=0}^8(b_4+b_6)^k/k!}-1-b_8-b_{10} .
$$
This majorizes the genuine no-short-word subseries by the exponential list formula, without applying a separate improvement for disjoint triples. Use $q_*[G(z)-G_{\le10}(z)]+(1-q_*)U$. DiagonalAssignments.cjs obtains for the degree-ten single, degree-ten double, and all later terms together a total below **.000019305**.

### 13.4 Remaining comparison

Within $T$ of §12.3 remove the entire charge of §13.2 and the diagonal of §13.3. The amount paid is below $.000076966$. Thus an upper bound **.000351** on the rest suffices in (33). Explicitly, this rest comprises

* degree eight against eight with unequal masks whose difference is not an elementary boundary,
* all eight against higher in both orders,
* unequal assignments of degrees at least ten against each other.

All use maximum index four and total degree below forty in each slot. Each entry is a squared covariance on the actual normalized slice. Terms of unequal winding vanish. The inequality with $.000351$ is sufficient for the original ratio, without changing its denominator. The use of Cauchy on the entire $LT$ block makes this a different accounting from (29).

## 14. Distinct ledgers and a gain at exactly forty

There are two uses of a squared norm in this argument. The entries are always the dimensionless covariances of §4.3, which use the original probability $\pi$. The costs in (20) refer to the half-period **before squaring it**. In unscaled units each such cost is multiplied by $(v_0q)^2$. There is no division by $F_{12}$ in any of the individual entries.

* The $.00229214$ in §12.3 is a lower bound for the available signed allowance with $LL$, the specified $48,84$ and all equal-assignment higher charges already paid. Both unpaid mixed orders remain in the test, together with the two negative credits.
* The $.000351$ in §13.4 bounds a different required input, solely within $TT$. In that test one first bounds the entire $TT$ charge by $.0207^2$ and then pays **all** mixed orders by Cauchy. The previous $48$ payment is not subtracted. The unrounded available room within that chosen square after the §13 payments is about $.00035152485$. Charging $.0003551$ to this particular square exceeds its budget.
* Below is an independent improvement for the same $I(4,40)$. It permits the specific sufficient threshold $.0003551$ for the three classes in §13.4 using a larger square. The actual cost of these classes must still be estimated.

Write $d_i=\sum_{e\parallel i}m_e$, including each repeated representation index with its full multiplicity, and $d=\sum_i d_i$. With $t=.65,\ \tau=t^3$ the exact survival weight in (22) satisfies $\omega_m\ge\sum_i\tau^{d_i}/3$. The discrete slopes of $\tau^j$ are increasing, so for every integer $j\ge0$
$$
 \tau^j\ge \tau^{13}(1+(j-13)(\tau-1)).
$$
For $d=40$ the three bounds sum to $\omega_m\ge (2+\tau)\tau^{13}/3>1.166\,t^{40}$. Equality in the first estimate is possible for $13,13,14$ with all occupied labels one. If $d\ge41$ use (22) and $1.166 r/t<1$. Thus for all omitted assignments of degree at least forty,
$$
 1.166 w_m \le (r/t)^{40}\omega_m.
$$
With precisely the same double integral (24), this gives a raw omission charge $b_*<.000211205/1.166<.000181137$. The per-link error $\eta_4=.000000458$ is unchanged.

Let $Z$ be the sum of the three unpaid nonnegative charges in §13.4. If $Z\le .0003551$, then
$$
 \|C_{TT}\|_{\rm HS}^2 < .000076966+.0003551 < .0208^2 .
$$
The full normalized inequality now follows, under that input, as
$$
 \begin{aligned}
 (1-\eta_4)h
 &\le h_I+b_*=s-\frac{E_I}{s_I+d_I}-(s-s_I)
       +\operatorname{Tr}C_I^2+b_*\\
 &\le s+(.08082+.0208)^2+b_* < c(1-\eta_4)s .
 \end{aligned}                                                     \tag{34}
$$
The last step uses $s\ge1.1382^2,\ c\ge1.0081269$. Restoring the common positive scale and squaring gives (1). An equivalent way to make the mixed payment uses the pointwise four-copy calculation of §4.1. Write $x,y$ for the two difference kernels on the same four copies. Then
$$
 10162(2080 x^2+8082 y^2)-8082\cdot2080(x+y)^2=(2080x-8082y)^2.
$$
Multiplying by the product of the four spatial densities and integrating gives the joint charge bound with both mixed orders. This step makes no independence assumption between the two lists of observables. The comparison (34) is sufficient. No scalar arithmetic at this stage proves $Z\le .0003551$.

## 15. Testing all three classes and contracting the first changes involving degree ten

### 15.1 A failed majorant tested on the actual normalized transfer

One can test the proposal to sum the pairwise Cauchy prices $\operatorname{Var}_\pi(\Psi_i)\operatorname{Var}_\pi(\Psi_j)$ without any adverse assumption on the sign of Wilson correlations. The following lower bounds are for that **proposed upper estimate**.

For a simple cycle choose one edge and fix every other link. The trace of its holonomy is then twice a unit linear form on the edge quaternion. Its conditional density consists of four one-link factors. Replace these by their exponentials at normalized cost $\exp(\pm8\cdot10^{-9})$. For the exponential law the variance eigenvalues on twice the coordinates are
$$
 1+3R_2(t)-4R_1(t)^2,\qquad 1-R_2(t),\qquad 0\le t\le4B.
$$
These are respectively the axial and three transverse eigenvalues from $\chi^2=1+\chi_2$ and rotation symmetry. On the 400 intervals with endpoints $Bi/100$ use the left endpoint for the positive $R_2$ term and the right endpoint for each negative term, with the continued fraction of §6.2. Both lower bounds exceed $.25001$. Since variance is an infimum over constant predictors, restoring the polynomial law preserves a lower bound $.25$. This holds also after averaging over the fixed links with the true spatial marginal.

Count simple undirected cycles by starting at the origin, requiring a first return after the indicated length with all other vertices distinct, then multiplying by $64/(2n)$. Test the three cut parities in the order $0,1,2,3,4,5,6,7$ with a one-bit flag for each winding axis. The two rows of counts are
$$
 (13248,7872,7872,992,7872,992,992,0),\quad
 (153984,120448,120448,60928,120448,60928,60928,0).
$$
Take their dot products for matching parity sectors. In $88$ subtract the simple diagonal and the 165888 elementary changes of §13.2. In $8,10$ take both orders. In $10,10$ subtract the simple diagonal. These are sublists of the three classes of §13.4. Their respective cardinalities are $364161120$, $10131603456$, $78370199808$. Multiplying each count by $.25^2(.23526)^{n+m}$ proves that the marginal-variance price already exceeds $.002004$, $.003086$, $.001321$ on these lists. None is a lower bound on a squared off-diagonal covariance. In particular a failure of this proof method does not reverse (1).

### 15.2 Degree ten on a fixed parity mask

For a parity mask $p$ of odd links let $s_n(p)$ be the sum of the covariance traces on the assignments of degree $n$ having this mask, divided by $r^n$. Keep the full invariant spaces. For $n=10$ the first-moment version of §5.1 gives a sum over lists of cyclic words. Its terms have multiplicities from the labelled readings divided by $\prod_e m_e!$ and the additional coefficient $\prod_v D_{j_v}\prod_e g_{m_e}$. In particular even repeated links are integrated on one common configuration per list.

In addition to $g_1\le1$ one has $g_m\le1.1^m$ through ten and $D_j 1.1^j\le .81$ for $2\le j\le5$. Give half of each edge exponent to each endpoint. A bivalent vertex in a surviving matching has only single strands. Thus at any repeated bond both endpoints cost at most $.81$ each. For a mask of size less than ten the whole additional coefficient is at most $.6561$. At size ten, all bonds are single, so a junction costs at most $2/3$ and a union of vertex-disjoint simple cycles has coefficient one.

The price of one ten-word is $1.337$ if there are two mutually noncofacial edges read once each, $2.005$ otherwise. Indeed a singleton always exists by §13.3 and the spin-two expansion applies on the selected independent fiber. A four-word and six-word cost $1.632$ if edge disjoint by $1.22\cdot1.337<1.632$, or $4.68$ if overlapping, by bounding only the six-word pointwise and using (10) on the shorter one. Multiply by the additional coefficient above.

MixedDetours.cjs generates the 303360 cyclically nonreversing rooted oriented ten-words at the origin, with weight $64/20$ per reading in the translation sum. The other lists are generated from all 15 four-cycles through the origin against every six-cycle, with weight $64/4$. These generate respectively 19415040 readings and 614400 unordered lists of different length types. There is no factor two for exchanging two words within one assignment. For aggregation, a Gray XOR translation sends a link to the matching direction at the translated low endpoint, with the direction bit cleared. Translate each endpoint of each minimum-direction occupied edge to the origin and keep the lexicographically first mask among these images. These translations include every minimizer, since a lexicographic minimizer starts at the origin. The number of ties is the stabilizer order, so divide the accumulated orbit mass by $64$ divided by the tie count. Empty masks have orbit size one. The division is checked exactly in units $1/20000$. The resulting numbers of masks by size $0,4,6,8,10$ are
$$
 (1,0,1920,66600,0)\text{ at eight},\qquad
 (0,240,2560,41760,1247232)\text{ at ten}.
$$

### 15.3 Both mixed orders and the chord correction

For equal masks and separately for masks differing by one elementary face, sum $r^{n+m}s_n(p)s_m(q)$ using the upper prices above. In this calculation the weight of the empty eight mask uses $(t/r^2)^4<.22$. The two mixed orders are summed independently and agree as integers. As a check on multiplicity the one-face eight-eight sum agrees with the separate calculation of §13.2. Before the following subtraction, the price of the eight-ten, ten-eight and ten-ten entries combined is below $.000146773$.

There are 698112 size-ten masks on a simple cycle and 466560 on a vertex-disjoint pair. If such a mask differs from a size-eight mask by a face, the longer support contains exactly three edges of that face. They lie on one component. In the pair case the component cannot have length four, since then it would contain all four edges. The shorter mask has no edge in the private segment and the old long-cycle trace price may be replaced by its **conditional** variance price. For the simple cycle, apply the chord subtraction (30) with the rest of the word held. Its conditional standard deviation, meaning the standard deviation of its conditional mean, is bounded by $.236\sqrt{1.337}+.273$. For the pair, shorten the six-cycle to a four-cycle with the separate four-cycle still present. The factor in front of the error is bounded by 2, and the shortened product has second moment at most $1.43$. Hence the conditional variance prices are below $.299,.687$ respectively. The calculation replaces the corresponding factors $1.337,1.632$ in the mixed products only. The saving over both orders exceeds $.0000176417$. The computation also verifies that all 3-valent or higher vertex configurations are excluded from this discount.

Hence **.000129131** covers the equal-mask and one-face portions at $(8,10),(10,8),(10,10)$, including the last diagonal if one chooses to pay for it twice. Within (34) this leaves **.000225969** as a sufficient price for the following ordered pairs, with maximum label four and total degree at most 38 in each slot.

1. Eight against eight with different masks not related by one face.
2. Eight against ten with different masks not related by one face, and eight against at least twelve, in both orders.
3. Ten against ten with different masks not related by one face, and unequal assignments with both degrees at least ten and the larger at least twelve.

All these terms use the normalized centered covariance before any inequality is taken. Terms of different winding still vanish. The survival weights in §14 are only used to discard the higher degrees outside this list. The remaining price is not established by the local estimates.

## 16. Periodic cuts, a conditioned mask and the degree-38 debit

### 16.1 Two parity tests with different scopes

The spatial slice of **each** transfer is $(\mathbb Z/4)^3$. The temporal extents two and four have no role in this particular test. At a spatial vertex $x$ the gauge change by $-1$ multiplies every incident representation by $(-1)^{m_e}$, since the central element acts by that scalar also on the dual. A loop based at a vertex twice has two incidences. Thus a nonzero invariant tensor needs even total index at every vertex. This tests the full representation, including every strand on a repeated link. It also follows by applying the character recurrence to $-g$ in the projector and changing the vertex integration variable.

Write $d_{ij}=\sum_{x_i=j} m_{x,i}$, $d_i=\sum_j d_{ij}$, $d=\sum_i d_i$. Summing the vertex parity law over the plane $x_i=j$ gives $d_{ij}=d_{i,j-1}\pmod2$, as the in-plane links occur twice. So $d_i$ has parity $L_i w_i$, where $L_i$ is the extent and $w_i$ is the common cut parity, possibly one. In particular $d_i$ is even at extent four even for a winding line. Equivalently choose $g_x=-1$ on sites with $x_i$ odd and $+1$ elsewhere. This sends $U_{x,i}$ to $-U_{x,i}$ on **all four** cuts, including $3\to0$, with no change on transverse links. This argument kills the odd-axis block separately on either side of a pairing *after vertex projection*. It would be incorrect for the unrestricted Haar eigenspaces in (23). In applying that inequality to the invariant space one can sum over the surviving blocks only, since the other invariant coordinates have dimension zero.

For an odd period the alternating transformation misses the last edge of a winding line. The fundamental trace along that line is gauge invariant, equals two at the identity and has odd axial degree. No odd-extent exclusion is used. The checker verifies the periodic flips directly on all spatial links in the actual slice and on the three test rings of lengths three through five.

The second test flips all the links of just one cut **without** treating that flip as a vertex gauge transformation. Every face has zero or two changed signs, and probability Haar and $\rho$ are preserved. Thus the centered entry (14) is zero if the two cut parities differ. When the two parities are both one the isolated means vanish but the joint integral generally remains. Both orders are retained in this case. Equality of the winding labels is not a diagonal rule for the link indices.

### 16.2 A single fixed population

Choose one axis uniformly and a uniformly random set of **26 held** links out of its 64 links. The other 38 links on that axis form $R$. Hold the entire other two axes. Conditional on exactly 26 retained links, the independent law of §10.1 gives this law because every such mask has the same mass. The multiplier for an index $m$ on this new probability space is
$$
 P(k)=\binom{64-k}{26-k},\quad P(k)=0\ (k>26),\qquad
 \omega^{26}_m=\frac{P(k_1)+P(k_2)+P(k_3)}{3\binom{64}{26}},
 \quad k_i=\#\{e\parallel i:m_e>0\}.
$$
Indeed the other $26-k_i$ held links are chosen from the links outside the occupied set. Counting the incidence pairs in the opposite order gives $P(k)\binom{64}k=\binom{64}{26}\binom{26}k$. Formula (23) is linear in the mask law and holds with $\omega^{26}$ and this conditional expectation alone. No price from the independent law is added and there is no factor for the probability of the conditioning event. In particular the new multiplier can vanish for large $k_i$. We will not use it to omit arbitrarily large assignments.

For an array define $g_j=\sum_{|A|=16-j}O(A)$, for $A$ the set of integrated sites. With $A_2=(1-B^{16})^{-1}$ the appropriate version of (26) is
$$
 L_{26}=\mathbb E_{26}\|Q_R p\|_2^2
 \le \left(\frac{\delta^2c(2B)}{c_0^2}\right)^{192} A_2^4
 \frac{[x^{26}](\sum_{j=0}^{16}g_j x^j)^4}{\binom{64}{26}}
 <186465739716.                                                      \tag{35}
$$
Here the fourth power is polynomial multiplication. The four counts are dependent, their sum is 26. Replacing $O(A)$ by one in this computation gives $\binom{64}{j}$ for each total $0\le j\le64$. The actual doubled factors in (21) are still required. In particular the coupling between the two copies on every held link is exact. No law of the held field after a Wilson conditioning has been replaced by independent Haar. The spatial normalization $q^{-2}$ is charged as in §10.2.

### 16.3 Which degrees the fixed population covers

Let $M$ be the raw matrix of §9. For a set $\mathcal D$ of assignments and any single $b$ such that $w_m\le b\omega^{26}_m$ on that set, the ordered raw charge on pairs with at least one member there is at most
$$
 2 b \sum_{\alpha,i}\mathbb E_{26}\|Q_R(p\Psi_{\alpha i})\|_2^2
 \le 2 b D L_{26}.                                                     \tag{36}
$$
The first inequality follows from (23) on the column and then transposition. A pair with two omitted members can be counted twice in the upper bound. For the second inequality sum inside the doubled integral to obtain $J((W,u),(W,v))\le D$ by the kernel Cauchy inequality. The pointwise upper estimate is multiplied by the positive copy densities. There is no absolute value or orthogonality assumption on the individual interacting entries.

$P$ is decreasing and discretely convex by Pascal's rule, extended by zero. Since $k_i\le d_i$, replacing $k_i$ by $d_i$ can only decrease the multiplier. For an even $d$ write $d=3l+2j$, with $l=2\lfloor d/6\rfloor$ and $j=0,1,2$. Among **even** $d_i$ of sum $d$, transfer of two from the larger to the smaller whenever the difference is at least four gives the lower bound
$$
 3\binom{64}{26}\omega^{26}_m\ge (3-j)P(l)+jP(l+2).
$$
The integer check also minimizes the sum directly over every even triple for $38\le d\le60$. Using $r^d$ for $w_m$, the largest value of the right hand price of (36) on the **union** from 38 through 60 is below $.000689144059$. It occurs at the first degree, with axial totals $12,12,14$. On the union from 40 through 60 the corresponding upper number is $.000069385319$. We take the maximum of the weight ratios before the Bessel sum. A separate unmasked estimate from (18) on $d\ge62$ costs $2r^{62}LD<.000000000611$. This second range pays even for three axes each having more than 26 occupied links. There are no gaps at odd degrees by §16.1. The complete two-order upper prices are therefore $.00068915$ and $.00006939$ respectively. The single-mark debit $.000000458 h$ of §9 is unchanged.

The same price removes additional lower patterns. Let $z=d-\sum_i k_i$. The twelve rational eigenvalue inequalities in SharedHaarProjection.cjs give $w_m\le r^d(17/25)^z$. In (36) also omit any $d<N$ for which this new weight divided by $\omega^{26}_m$ is no greater than the worst ratio used for $N\le d\le60$, with $N=38$ or $40$. For reproducibility, the implementation compares the two *upper prices* after multiplying by the same upper $2D L_{26}$ and rounding each up at $10^{-28}$. It thus suffices to use the larger rounded price as the bound for the entire union. Terms with zero survival are never discarded by a quotient. Labels above four can already be charged to the single-mark estimate.

At $N=38$ the following are counts of sorted occupancy triples in a **superset** of possible assignments. These are not counts of circuits. Require $z\ge\sum_i(k_i\bmod 2)$ by the axial parity of the total indices and $d\le4\sum k_i$ by the label cutoff. Each omitted triple removes every representation multiplicity on it.

| Degree | Still kept | Omitted by (36) | Largest $z$ still kept |
|---:|---:|---:|---:|
| 26 | 569 | 53 | 17 |
| 28 | 512 | 255 | 14 |
| 30 | 288 | 637 | 11 |
| 32 | 126 | 986 | 8 |
| 34 | 40 | 1272 | 5 |
| 36 | 11 | 1536 | 3 |

All the patterns through degree 24 remain. In particular none of the lower payments made here has been removed by the fixed-count test.

### 16.4 Accounting against the actual denominator

Let $I_N$ be the resulting retained set, including the vacuum. Use all its invariant coordinates and recompute $d_{I_N},s_{I_N},E_{I_N}$ on this principal submatrix with the **same** probability $\pi$. In units of $h$ put $Z_1,Z_2,Z_3$ equal to the sums of $|C_{ij}|^2$ over the three lists at the end of §15, now with both assignments in $I_N$. Thus $Z_1$ counts the remaining ordered $88$ pairs, $Z_2$ counts both mixed orders starting at $8,10$ and $Z_3$ counts the remaining ordered pairs starting at $10,10$. The exclusions are exactly the diagonal and parity payments there. The degree-ten diagonal, if paid twice in the upper bound, has no second occurrence in the residual.

Set $Z=Z_1+Z_2+Z_3$. The bounds on the full covariance blocks and the comparison to the original denominator are
$$
 \begin{aligned}
 \|C_{TT}\|_{\rm HS}^2&\le .000076966+.000129131+Z,\\
 (1-\eta_4)h
 &\le s-\frac{E_{I_N}}{s_{I_N}+d_{I_N}}-(s-s_{I_N})+
      (.08082+\sqrt{.000206097+Z})^2+b_N^{26}.
 \end{aligned}                                                       \tag{37}
$$
The two mixed blocks between $L$ and $T$ are included in the square, with no separate subtraction for $48$ or $84$. Both displayed negative credits are valid for each new compression by (19). Dropping them, using $s\ge1.1382^2$ and $c>1.0081269$, gives these separately sufficient tests.

| First omitted degree | $b_N^{26}$ | Sufficient $Z$ | Upper $\|C_{TT}\|_{\rm HS}$ under that test | Strict slack in $(1-\eta_4)c\,s$ versus the upper bound using $s$ |
|---:|---:|---:|---:|---:|
| 38 | .00068915 | .000130990 | .01836 | $>.000001972$ |
| 40 | .00006939 | .000253570 | .02144 | $>.000001297$ |

The first row has excluded all degree-38 charges. The second keeps some of them and has more room. Neither price is an assertion that its $Z$ fits. The estimates here prove the tail payments, including the squared density, and the indicated parts of each class. The outstanding signed integrals are (14) on the retained lists in (37).

## 17. A signed cut test and a joint price for unequal assignments

### 17.1 The mean of a twice-read winding line

Here $w_i$ always belongs to $\mathbb Z/2$. In the two **four-dimensional** laws flip every spatial $i$-link at cut $x_i=3$, on every time layer. A mixed temporal face meets this cut in two spatial edges or none, just as for a purely spatial face. Period two retains both positive time links. The flip preserves every plaquette holonomy and every factor of the polynomial, as well as the Haar element. On the slice the same calculation uses just the spatial faces. It applies unchanged to either exponential law. Thus $w\ne0$ suffices to kill an individual invariant coordinate mean, regardless of repetitions. There is no such inference at $w=0$. In particular equal *nonzero* cut parities allow nonzero joint moments.

There is a quantitative check within the very laws of (1). Let $L$ be the product around a straight spatial line on one layer. The two readings in $\chi(L^2)$ use the very same links. In the normalized polynomial laws of **both** boxes, and in $\pi$,
$$
 -1.364 < E\chi(L^2) < -.636 .                                        \tag{38}
$$
Indeed the four positive links of $L$ are pairwise in no common face, even on the shorter time period. Fix every other link. The conditional distribution factors over the four links, with at most six unary factors per link. Under exponential factors the index-two matrix mean has norm $R_2(t)$, $0\le t\le 6B$, in the convention of §6.1. For $t>0$ the recurrence gives
$$
 R_2(t)=1-2R_1(t)/t\le t^2/(6+t^2),\qquad
 R_1(t)/t=1/(2+t I_3(2t)/I_2(2t))\ge1/(2+t^2/3).
$$
The bound at zero follows directly. By the one-face bound, passing to the degree-twelve unaries changes each normalized density by a factor within $\exp(\pm12\cdot10^{-9})$. Since the representation is unitary this adds at most $\exp(12\cdot10^{-9})-1$ to the norm. Together the bound is below $.590$. The conditional expectation of $\chi_2(L)$ is the trace of a product of four such means, so its absolute value is at most $3(.590)^4<.364$. The identity $\chi(L^2)=\chi_2(L)-1$ proves (38), including the scalar channel. This is a bound on the double traversal, not a determination of the sign of $\pi\chi_2(L)$.

### 17.2 Fusion before estimating the squared entries

The following estimate applies to a sublist of the residuals in (37). Use $a,b$ for two full assignments in $T$ with indices at most four, $P_a$ for the **full product Haar** projector, and $P_a^G$ for its gauge-invariant part. Write the real kernel of $P_a$ as
$$
 K_a(X,Y)=\prod_e(a_e+1)\chi_{a_e}(X_eY_e^{-1}).
$$
The embedding of the invariant range is orthogonal for product Haar. Extend its orthonormal basis to that of the entire projector. In the sum of squared *raw* entries with density $p$, adding the other basis entries is nonnegative. Consequently, writing $M_{ab}$ for the raw invariant matrix block,
$$
 \|M_{ab}\|_{\rm HS}^2
 \le w_a w_b \int p(X)p(Y) K_a(X,Y)K_b(X,Y)d\mu(X)d\mu(Y).
$$
This argument compares sums of squares. A pointwise inequality between the two kernels is unnecessary. For each edge define
$$
 A(i,j)=\{|i-j|,|i-j|+2,\ldots,i+j\},\qquad
 f(i,j,k)=1_{\{k\in A(i,j)\}}\frac{(i+1)(j+1)}{k+1}.
$$
The character recurrence gives $\chi_i\chi_j=\sum_{k\in A(i,j)}\chi_k$. The checker also multiplies the polynomials exactly for all 25 local input pairs and checks the dimensions at the identity. The displayed integral, with its two densities, equals exactly
$$
 \sum_{\gamma_e\in A(a_e,b_e)}
     \prod_e f(a_e,b_e,\gamma_e)\ \|P_\gamma p\|_2^2 .                  \tag{39}
$$
For example $i=j=1$ gives $4K_0+(4/3)K_2$ on that link. In particular a shared link can disappear in the output. The labels in (39) run up to eight and are **not** clipped at four. The reciprocal dimension and the scalar term both arise before summation over the physical links. $P_\gamma p$ is gauge invariant since the factors commute with changes of frames. No odd axial degree occurs in the contributing outputs.

For $w(a)=w(b)\ne0$, (39) bounds the centered charge on these two slots without any correction. Here $w(a)$ denotes the cut vector, distinct from the scalar weight $w_a$. For two neutral assignments this step estimates their raw entries only. We give two distinct uses below.

### 17.3 Counting all ways to produce an output

For a fixed $\gamma$ put $n=\sum\gamma_e$, $S=\{e:\gamma_e>0\}$, and
$$
 R(\gamma)=|S|-\operatorname{rank}_{\mathbb F_2}
          \big[1_{\{\gamma_e\ {\rm odd}\}}\partial e\big]_{e\in S}.
$$
The incidence column $\partial e$ has ones at both endpoints. Its rank on the odd subgraph is the number of vertices minus the number of components, with isolated vertices included in both counts. Indeed a spanning forest gives independent columns, and a remaining edge is a sum along its tree path.

Fix the set $J$ of simultaneously occupied links and their two ordered positive input indices. Outside $J$ the output fixes the nonzero input index but not the slot. Splitting the occupied links between the two slots gives an affine incidence equation for the vertex parity of the first slot. The number of consistent splits is at most $2^{R(\gamma)}$. Deleting the shared columns cannot increase the nullity, since a homogeneous solution extends by zeros. On the edges outside $J$ the rate is at most $r^{\gamma_e}$, also when a link is read repeatedly on just one side.

At each selected shared edge with output $k$, the total excess factor beyond $r^k$ is bounded by
$$
 L_k=\sum_{\substack{1\le i,j\le4\\k\in A(i,j)}}f(i,j,k)
             r^{i+j-k}(17/25)^{i+j-2}.
$$
The ordered sum includes $(i,j)$ and $(j,i)$ as distinct choices for $i\ne j$. The exact rational checks give $L_0<.235$ and $\max_{1\le k\le8}L_k<2.43$. Since $n\le76$, summing over **all 192 links**, including those outside $S$, gives
$\sum_e L_{\gamma_e} <76\cdot2.43+116\cdot.235<213$.
Thus summing the products over $|J|=j$ costs at most $213^j/j!$. This includes the scalar choices at links missing from the output. The bound on the total weight at fixed $j,\gamma$ is
$$
          r^n 2^{R(\gamma)} 213^j/j!.                                \tag{40}
$$
This counts representation assignments. The multiplicities of matrix coordinates were already included through the full kernels. There is no division by the number of walks giving an assignment.

### 17.4 A paid sublist with an explicit inclusion test

Set $h_j$ to the least nonnegative integer with $2^{h_j}j!\ge426^j$, so $h_0=0,h_1=9$. For **even** $36\le n\le76$ use the following $t_n$ in increasing steps of two.
$$
 (1,5,8,10,14,17,18,22,25,26,30,33,33,20,25,29,33,37,41,45,50).
$$
Accept an ordered pair in the sublist if **every** output in (39) with even axial totals has a listed degree and
$$
 R(\gamma)+h_{|J|}\le t_n.                                          \tag{41}
$$
In particular, a single low scalar branch can keep a pair out. By (40) the selected pairs producing any fixed output have total weight at most $r^n2^{t_n}\sum_{j\ge0}2^{-j}=2r^n2^{t_n}$. This bound already pays both orders. The integer check takes $\omega_{\min}(n)$ from §16.3 and verifies
$$
\begin{aligned}
 2^{t_n}r^n L_{26}/\omega_{\min}(n)&<.000005 &&(36\le n\le60),\\
 2^{t_n}r^n L&<.0000002 &&(62\le n\le76).
\end{aligned}
$$
Here the upper bounds on $L_{26},L$ are used before display rounding. Apply (23) once on the first range to $g=p$ and ordinary Haar Bessel once on the second. There is no $D$ since the output projector now acts on the density alone. This proves an **aggregate** charge below $.0000104$ for the selected raw pairs. No extra side or time limit enters.

For a check on intersecting supports, take two elementary squares at the origin in the $xy$ and $xz$ planes, one per slot. Add ten straight $x$-lines indexed by $(y,z)$ in increasing $z$, then $y$, with $z=0,1,2$ omitting $(0,0),(1,0),(0,1)$, then append $(0,3)$. Put the first five in the first slot, the last five in the second. Add one $y$-line at $(x,z)=(2,3)$ in the first slot and $(3,3)$ in the second. Every index used in each slot is one. Both slots have degree 28 and cut vector $(1,1,0)$ and survive both §16 filters. The common positive $x$-link at the origin has outputs zero and two. The two $(n,R)$ pairs are $(54,13),(56,14)$ and satisfy (41). The checker tests the full cuts and the two incidence ranks independently of the character polynomial multiplication.

For the original centered ledger of (37) remove the accepted pairs of equal **nonzero** cut vector only. All neutral residuals still require their subtracted means. For $I_{38}$ the new sufficient remaining price is $.000120590$, and for $I_{40}$ it is $.000243170$. These prices concern the respective three lists after this further removal. In particular the first list of unequal $88$ pairs is untouched by (41).

An alternative ledger can cover the accepted neutral pairs as well. Use **the entire** raw $TT$ charge in the first line of (37) as a majorant, since
$\|M_{TT}\|_{\rm HS}^2-\|C_{TT}\|_{\rm HS}^2=2v_T^*C_{TT}v_T+\|v_T\|^4\ge0$.
The payments in §§13 and 15 above use uncentered second-moment prices and continue to hold. For the chord discount specifically, the $L^2$ norm of the conditional mean itself is at most $.236\sqrt{1.337}+.273$ or $.236\sqrt{1.43}+.546$ by (30) and Minkowski, so neither price requires centering. In this alternative the **remaining** test also uses raw squares throughout $TT$ at the same numerical budgets. This does not license replacing just some of the neutral centered pairs by raw ones. The $LL$ block remains centered, and the mixed $LT,TL$ estimate is still on the centered covariance. Neither remaining test is discharged by (39)–(41).

## 18. A simultaneous centered estimate on all three lists

This section uses the centered version of §17.4. It does not use the raw $TT$ alternative. The second assignment can have arbitrary multiplicities and arbitrary internal overlaps.

### 18.1 Which rows

Use rows consisting of two vertex-disjoint components with no elementary spatial plaquette incident to a bond from each component. Each component is one of:

* $S$, an elementary square,
* $L$, a straight spatial line of length four,
* $Y$, a simple six-cycle that is the symmetric difference of two elementary faces at a common chord, such that no face meets both three-edge segments and every face meeting two or more edges is one of the two original faces.

There are $192,48,384$ choices respectively. Every such row has labels one on the union and zero elsewhere. Its invariant coordinate before weighting is precisely the product of the two fundamental traces, of unit Haar norm. The two components are recovered uniquely from the support. Write $A$ for the positive links on that support. Given the exterior of $A$, all factors involving $A$ split between the two components, so their conditional means multiply, with the true conditional normalizers.

For a component write $u$ for its conditional trace mean. In the following table $a$ is a constant, $\|u\|_\infty\le b$ and $\|u-a\|_{L^2(\pi)}\le d$. These are norms on the **actual** exterior marginal. The component constants use $m=f/2=r_1$ from §12.1.

| Type | $a$ | $b$ | $d$ |
|---|---:|---:|---:|
| $S$ | $f<.471$ | .652 | .092 |
| $L$ | 0 | .364 | .179 |
| $Y$ | $2m^2<.112$ | .437 | .166 |

Use §6.1 and the upper bounds on the actual squared deviations in §11.1. For the line the uniform bound is $2(.653)^4<.364$. For $Y$ the two triples run against the same held chord in opposite directions. The uniform price is $2(.236+.231)^2+2\cdot10^{-6}<.437$ by (30). For the mean-square price apply the two-triple calculation of §12.1. The two terms linear in the errors from the means of the two completed squares have combined norm at most $2(.236)\sqrt{.046}$. The product of the errors has norm at most $2(.231)(.136)$, before the unary correction. These bounds plus $2\cdot10^{-6}$ give less than $.166$. The scalar left after both substitutions is exactly $2m^2$. In this use the chord is **not** integrated as two independent links. Conditioning on the exterior of the two components jointly gives the same component means, since no face reads both. Their dependence through the exterior is retained.

Consequently the variance of the conditional product is bounded by
$$
 \min\{(b_i d_j+|a_j|d_i)^2,(b_j d_i+|a_i|d_j)^2\}.
$$
Indeed subtract the constant $a_ia_j$ and expand $u_i(u_j-a_j)+a_j(u_i-a_i)$ or use the other order. The following upper prices are in ten-thousandths. The counts are **of rows** by cut vector. A column headed by a single axis or a pair of axes gives the number *per* such vector. The three-axis vector is absent.

| Components | Price | Zero | Single | Pair |
|---|---:|---:|---:|---:|
| $SS$ | 107 | 12576 | 0 | 0 |
| $SL$ | 137 | 0 | 1792 | 0 |
| $LL$ | 43 | 264 | 0 | 192 |
| $SY$ | 141 | 40704 | 0 | 0 |
| $LY$ | 65 | 0 | 3328 | 0 |
| $YY$ | 85 | 31872 | 0 | 0 |

### 18.2 All remaining columns outside a row

Write $H=\|C_{TT}\|_{\rm HS}$ and $H_w$ for its restrictions to cut sectors, so $H^2=\sum H_w^2$. The symbol $H$ in this subsection denotes a norm, not a partition. For a selected row $x$ of sector $w$ let $A_x$ be its weighted centered conditional mean. For any coordinate $y$ of $T$ whose support misses the row bonds, the original centered entry equals $\langle A_x,\Psi_y-\pi\Psi_y\rangle_\pi$. In particular $y$ can read a chord or a link of an incident plaquette. There is no requirement that $y$ be a simple cycle. The sum of these squared entries over such $y$ is at most $H_w\|A_x\|^2$: extend the sum of squared pairings with $A_x$ to all coordinates in its sector and use the Gram norm argument of (28). The additional pairings need not be equal to the corresponding original entries.

Let $D_w$ be the sum over selected rows in sector $w$ of their table prices multiplied by $r^{|x|}$. In billionths, upper bounds for $D_w$ for zero, each single and each pair are respectively $1579819,241698,7751$. The check before rounding gives $\Delta=(\sum_w D_w^2)^{1/2}<.0016344$. Hence all entries of the three remaining lists with one such row and an edge-disjoint other slot, in both orders, cost at most
$$
                         2 \sum_w D_w H_w \le 2\Delta H.             \tag{42}
$$
A double count when both rows qualify is harmless for this upper bound. This is an inequality on the actual centered law. It uses no premise on how small $H$ is.

For a lower check on the extent of the list, among the selected rows themselves the counts of ordered, equal-cut, disjoint-bond pairs are

| First degree against second | 8 | 10 | 12 |
|---|---:|---:|---:|
| 8 | 128916408 | 366531072 | 253081152 |
| 10 | 366531072 | 1045241856 | 728604672 |
| 12 | 253081152 | 728604672 | 518599872 |

These belong to the three residual classes in counts $128916408,1239224448,3021051072$. Their masks are disjoint, not equal or one face apart, and their combined degrees are below 36. They are retained by §16, and (41) cannot pay them. SeparatedComponents.cjs constructs positive links by modular coordinate addition, checks the free-face condition and cut counts, partitions the first-slot supports by exact translations and computes the disjoint second-slot counts by unions of the column sets containing a forbidden bond. It enumerates both orders separately. This table counts a subset of what (42) bounds.

### 18.3 Closing the norm dependence of this debit

From the three centered lists in §16.4 remove the pairs paid in §17.4, then the pairs in §18.2. Let $W$ be the sum of squared centered entries still left across all three. Then
$$
                 H^2 \le .000206097+.0000104+W+2\Delta H .            \tag{43}
$$
In particular,
$$
 H\le .0016344+\sqrt{(.0016344)^2+.000216497+W}.
$$
This avoids inserting a target norm as if it were already an upper bound. For $I_{38}$ it suffices that $W\le .000060574$. For $I_{40}$ it suffices that $W\le .000173086$. To check, $2(.0016344)(.01836)<.000060016$ and $2(.0016344)(.02144)<.000070084$. Substitute the respective values in (43) and use that $x^2-2\Delta x$ is increasing above $\Delta$ to deduce the corresponding bound in §16.4. Both orders of the $LT$ block are still included in (37).

The unknown in (43) includes the unequal eight-cycle rows outside the paid geometry, the shared-support entries that survive the parity and fusion tests, and higher pairs that meet neither estimate. Equation (43) prices the specified sublists of all three classes. It does not bound the remaining $W$ by either threshold.

## 19. Reproduction and scope

The source files used for the box definitions and the degree-twelve comparison are in §1. The integer checks are local under [Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D](Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/). From LEAN/aperanton the six separate checks are

```sh
P=Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D
node "$P/MinorRows.cjs"
node "$P/PairedDebits.cjs"
node "$P/DiagonalAssignments.cjs"
node "$P/MixedDetours.cjs"
node "$P/SharedHaarProjection.cjs"
node "$P/SeparatedComponents.cjs"
```

The six scripts ran in this order with exit code zero, with a digest check before and after each invocation. The run began at tree revision `8950734e4b0bc56daced76ae999c9a55dff502a5` with the scripts present as new files. The integer comparisons carry the rounding directions. Display decimals alone are not certificates. In particular the fixed-population prices are the entries labeled `fixed 26 density` and `order, TT root`. The negative result at $M=4,N=50$ uses (18) rather than (35). For the explicit counterexample to deleting even windings use (38). For the projection lower bound when $d=40$ the $13,13,14$ example in §14 concerns the unrestricted product spectrum only. The vertex-projected spectrum obeys §16.1.

One way to stress the remaining $W$ test is to restrict §15.1 to its simple cycles. The $88$ list is untouched by (41) and (42). In $8,10$ or $10,10$, remove at most $2\cdot39840\cdot192$ or $698112\cdot192$ more ordered pairs respectively for elementary changes. At most one simple partner has any specified resulting mask. All these degrees remain in both compressions. The remaining simple pairs give the following lower bound on the proposed product-of-marginal-variances majorant, using only the first class:
$$
 364161120\,(.25)^2(.23526)^{16}> .002004 .
$$
That price exceeds either residual budget after (43). It bounds a failed majorant from below and gives **no** lower bound of that size for $W$. A proof on the remaining list must still estimate the signed covariance, or recover enough full-period credit to avoid that price.

## 20. The adjoint coordinate on a shared bond

### 20.1 Which polynomial is centered

Take the positively oriented common link $b$ from $p$ to $p+e_i$. Write
$$
 X=A b,\quad Z=b^{-1}B',\quad x=\chi(X),\quad y=\chi(Z),\quad
 U=\chi(XZ)=\chi(AB'),\quad V=\chi(XZ^{-1})=\chi(A b {B'}^{-1} b).
$$
Here $A$ runs from $p+e_i$ to $p$ and $B'$ runs from $p$ to $p+e_i$. Reversing a fundamental loop or choosing a different starting point leaves its trace unchanged. For each of the 2304 square-square and 768 line-square incidences the graph check in SeparatedComponents.cjs constructs both three-link paths starting from the indicated endpoints. It checks the unique next edge at each step, the final vertex and seven distinct positive bonds including $b$. Thus a private link in each path may be integrated while the other path and $b$ are fixed. Translation and inversion preserve probability Haar. The pointer to $b$ in the last expression for $V$ is repeated, with the **same** orientation both times.

By the fundamental trace product identity $xy=U+V$. With the paths fixed, integrate in $b$ alone. The two-factor Haar integral gives $\int xy\,db=U/2$, hence $\int V\,db=-U/2$. The residual and a competing word have different scalar projections:
$$
 P=xy-U/2=V+U/2,\quad D=(U-V)/2=3U/4-P/2,\qquad
 \int P\,db=0,\quad \int D\,db=3U/4.
$$
With $b$ fixed instead, integrate one private link of each path. Then $X,Z$ have independent probability Haar laws. The integrals of $x^2 y^2,xyU,U^2$ are $1,1/2,1$. In the middle integral integrate $X$ first, giving $y^2/2$. Thus the raw Haar squared norm of $cxy+dU$ is $c^2+cd+d^2$. Both $(1,-1/2)$ and $(-1/2,1)$ give $3/4$. Only the first gives the required pure adjoint channel.

For the true slice write $\rho=\prod_F b(U_F)$, $q=\int\rho$, $q_x=\int\rho x$ with the unshifted polynomial of §1 and product Haar understood. The factor $c_0^{192}$ is kept in this choice of $q$. In either order the centered entry before feature weights is
$$
 \operatorname{Cov}_\pi(x,P)
 =q^{-2}\int \rho(qx-q_x)P
 =q^{-2}\iint \rho(u)\rho(v)x(u)(P(u)-P(v))\,du\,dv.                 \tag{44}
$$
In particular, even conditional on the other links, the mean of $P$ now has numerator $\int P\prod_{F\ni b}w_F\,db$ and denominator $\int\prod_{F\ni b}w_F\,db$. No step here sets this numerator to zero. In the $48,84$ price of §6.4 let $t=r_2$. The squared contribution of an incidence to both orders in units of $h$ is $(8/3)r_1^{10}t$ times the square of (44). By the signed upper and lower bounds there, the sum is less than
$$
 \frac83(.23527)^{10}t
 (2304(.7535865)^2+768(.776628)^2)<.000092304546 .
$$
The integer test uses the ratio of $\sum_{j+2k\le12}B^{j+2k}/[k!(k+j+1)!]$ at $j=2$ and $j=0$. This price is already inside the earlier $.001271748$. In (37) all mixed orders are paid together instead.

### 20.2 A joint charge inside the higher block

There are 1920 distinct rows with squared feature weight $(4/3)r_1^6t$ on $P$. Two square choices on a given pair exchange the roles of the private paths and produce the same invariant coordinate. A line and a square have only one choice with the square second. The enumeration keys by the union of the supports and the distinguished doubled bond. Keep $b$ held. Let $\mathcal G$ reveal everything outside the six private edges. Put
$$
 \mathcal P(X,Z)=3\Re X\Re Z+\Im X\cdot\Im Z .
$$
This real bilinear form has norm three and equals $P$. We bound the centered conditional mean of $P$ in $L^2(\pi)$.

* On 384 square-square rows no face meets both private paths. The true conditional law factors. Use (30) for the two triple means, each $m\,1+e$ with $m=r_1<.236$. For the scalar part (27) gives $\|\Re e\|_2<.108$ including the unary correction. Subtract $3m^2$. The two linear terms and the bilinear error cost at most $6(.236)(.108)+3(.231)(.136)+10^{-5}<.248$.
* For 768 other square-square rows and 768 line-square rows a face does meet both paths. The graph test finds exactly one edge of $A$ meeting **no** face that reads $B'$. First integrate $B'$ with $A,b$ fixed. This gives $(3/2)m x+\mathcal P(X,e)$ up to the unary correction. The error field $e$ from (30) is constant in that particular free edge of $A$. After integrating $B'$, its normalizing factor is also constant in this edge. The actual conditional first moment of $X$ there has norm at most $.653$. The conditional error after projection to $\mathcal G$ thus has norm at most $3(.653)(.136)+10^{-5}$. For the linear term the tower property lets us use the larger sigma field revealing $B'$ as well, so that (27) applies with three private edges of $A$. The standard deviations are at most $.215$ for a square and $.316$ for a line. The resulting bounds are $.343$ and $.379$ respectively.

Here $10^{-5}$ more than covers the unary changes. For each free triple there are at most twelve such factors, the normalized conditional density changes by a factor between $\exp(\pm24\cdot10^{-9})$, and the form on unit arguments is bounded by three. The marginal in the estimates on $e$ stays the original Wilson marginal.

Thus a second slot can use the shared bond any number of times as long as it avoids the six private edges. Its entire centered coordinate is $\mathcal G$-measurable. As in (42), for both orders add to the sector costs $D_w$ the following amounts, with $a=(4/3)(.23527)^6(.037603)$:
$$
 a[384(.248)^2+768(.343)^2]\quad(w=0),\qquad
 a\,256(.379)^2\quad(w\text{ a single axis}).
$$
Other sectors are unchanged. With these increments $\Delta<.002725$. Remove precisely the additional qualifying entries and their transposes from $W$ in (43), calling the remainder $W'$. The price in (43) becomes
$$
 H^2\le .000216497+W'+2(.002725)H.                                    \tag{45}
$$
The sufficient bounds on $W'$ are $.000020527$ for $I_{38}$ and $.000126321$ for $I_{40}$. These are additional coverage at a cost. One can retain (43) instead whenever its old price is cheaper. Both tests keep the full denominator in (37). Neither gives a price for all the pairs still inside $W'$. The geometry and last integer comparisons were checked in the extended SeparatedComponents.cjs.

## 21. Removing the entire shared-edge block from the residual

This gives a different test from (45). It includes columns touching **both** private paths, all repeated labels on those paths, and both orders. All quantities refer to the spatial law and coupling of (44). Denote the 1920 weighted rows of §20 by $S$, and put $J=T\setminus S$. The following bound is on the entire self block:
$$
 \|C_{SS}\|_{\rm HS}<.002882 .                                         \tag{46}
$$

### 21.1 A free triple in just one slot of the polynomial

The following numbers bound the centered conditional $L^2(\pi)$ norm of $P$ **before** multiplying by its feature weight. Conditioning means revealing every link except the indicated free set. Write $A$ first, so on the last row $A$ is the private part of a line.

| Types | None free | $A$ free | $B'$ free | Both free |
|---|---:|---:|---:|---:|
| Two squares with no face between triples | 1.200 | .581 | .581 | .248 |
| Other two squares | 1.200 | .581 | .581 | .343 |
| Line and square | 1.200 | .339 | .598 | .379 |

The first column follows from $.43(1+2\cdot1.17)<1.2^2$ in §13.2. The last is §20.2. For the middle columns suppose a square triple is free. Its conditional quaternion mean with the chord retained is $m\,1+e$, now defining $e$ by the **exact polynomial conditional**. By (30) and the polynomial correction $\|e\|_2\le.1361$, and by (27) $4\pi[(\Re e)^2]\le.046$, with the expectation on the original marginal. One leg of the held path lies on no face meeting the free triple, as checked for each order in SeparatedComponents.cjs. Conditional on the other links this leg has the ordinary four-factor law. Neither $e$ nor the normalizer from integrating the first triple sees the leg. By the directional second moment in §11.1, applied to that single leg, the squared norm of the error part of the bilinear form is bounded by
$$
 \frac{1+3(.335)}4\left(\pi\|e\|^2+8\pi[(\Re e)^2]\right)
 \le .50125\big((.1361)^2+2(.046)\big)<.236^2 .
$$
Indeed the coefficient vector of the held quaternion has squared length $9(\Re e)^2+|\Im e|^2$ and transport by a fixed unit quaternion preserves length. The scalar term $3m\chi(\text{held loop})/2$ has centered norm at most $.354\sqrt{.949}$ or $.354\sqrt{1.038}$. Adding $.236$ gives the displayed bounds.

For a free line triple the mean is just the ordered product of three first moments with the held chord in place. The full line has zero mean. The product-of-lengths estimate in §11.1 gives squared norm at most $(.318)^2(.270)+10^{-5}<.0274$. It follows by integrating the opposite links for each of two factors, then the unconditional estimate for the third. The $10^{-5}$ covers the exponential comparison for at most twelve unaries. Now the scalar second moment is at most $.0996066/4$ by (27). The same held-leg argument gives $.50125(.0274+2(.0996066))<.339^2$. This estimate uses the true joint distribution of the remaining links after the triple integral.

### 21.2 The self block and the two cross blocks

For each ordered pair in the same sector test the sixteen combinations of columns of the table. A choice is valid if each free set avoids the whole support of the other row **and** no spatial face meets both free sets. Empty sets are allowed. The density conditional on their common complement factors, and the two original conditional means then have exactly their single-row formulae. Apply Cauchy to these two centered functions of the common exterior. Use the smallest product of the valid entries. The following are sums of **squared** products, before the common feature scale.

| Sector | Ordered pairs | Second row reads both private triples of first | Sum times $10^{12}$ |
|---|---:|---:|---:|
| Neutral | 1327104 | 24576 | 98157448922290176 |
| Each single axis | 65536 | 1536 | 5572913669210112 |

The remaining sectors are empty. Pairs of different sector have zero covariance by §17, including when just one of the two means can be nonzero. Each ordered pair occurs once. Multiplying the last column summed over the four sectors by $10^{-12}[(4/3)(.23527)^6(.037603)]^2$ gives less than $(.002882)^2$. This proves (46) by the integer check in SeparatedComponents.cjs. No orthogonality of the interacting entries was used.

For $D=S,J$ let $K_D$ be the sum of rank-one operators on $L^2(\pi)$ from the centered and weighted features of $D$. Then $\operatorname{Tr}K_S K_J=\|C_{SJ}\|_{\rm HS}^2$ and $\|K_D\|_{\rm HS}=\|C_{DD}\|_{\rm HS}$. The common probability is essential here. Write $R=\|C_{JJ}\|_{\rm HS}$. The exact two-order sum obeys
$$
 H^2=\|C_{SS}\|_{\rm HS}^2+2\operatorname{Tr}K_S K_J+R^2
 \le(.002882+R)^2.                                                   \tag{47}
$$
This pays every other column against $S$, including a column with no available private edge. The finite check enumerates only $S\times S$. The proof of (47) includes the entire other block by a norm inequality.

Define $W_J$ by restricting the three still unpaid lists of (43) to $J\times J$, with precisely its exclusions. Use (42) within $J$, with $R$ in place of $H$. The old positive prices remain upper bounds by restriction. Thus
$$
 R^2\le .000216497+W_J+2(.0016344)R.
$$
For $I_{40}$, $W_J\le .000067100$ implies $R<.018558$ by substitution and monotonicity above $.0016344$. Consequently $H<.02144$ and (37) proves (1) under that input, using both $LT$ orders and the original $s$. This does not require the smaller norm for $I_{38}$. No part of (45) is charged in (47). In particular the shared-path contribution is covered once by (46) and (47) even on columns with a shared path, and the larger old bounds for the $J$ block need not be exact to remain upper bounds. The unequal simple $88$ list in §19 remains entirely in $W_J$.

### 21.3 Common-law audit independent of the choice of cuts

For each index $i$ let $f_i$ denote the actual weighted coordinate, $m_i=q^{-1}\int\rho f_i$. Every entry in (46) and (47) is the fixed number
$$
 c_{ij}=\int(f_i-m_i)(f_j-m_j)\,d\pi,\qquad
 \pi(dU)=q^{-1}\prod_{p=1}^{192} b(U_p)\,\mu(dU).
$$
The Gram property follows from $\sum_{ij}z_ic_{ij}z_j=\pi[(\sum_i z_i(f_i-m_i))^2]\ge0$. It is **not** asserted for the matrix of minimum upper prices. To check the change of variables in an individual estimate let $I,D$ be the two private free sets and $w$ their exterior. For a valid choice as in §21.2, split the unnormalized product as $\rho_0(w)\rho_I(u,w)\rho_D(v,w)$ according to the faces read. The last two factors have positive integrals $Z_I(w),Z_D(w)$ in their respective variables. Put
$$
 g_i(w)=\frac{\int f_i(u,w)\rho_I(u,w)\,du}{Z_I(w)},\qquad
 g_j(w)=\frac{\int f_j(v,w)\rho_D(v,w)\,dv}{Z_D(w)},\qquad
 d\nu(w)=\frac{\rho_0(w)Z_I(w)Z_D(w)}{q}\,dw .
$$
An empty product has integral one. Direct integration gives $\nu g_i=m_i,\ \nu g_j=m_j$ and $c_{ij}=\nu[(g_i-m_i)(g_j-m_j)]$. The variance of $g_i$ in this formula is the variance from conditioning on the complement of $I$ alone, since the single-set conditional mean does not depend on $v$. This is why the table applies for every permitted pair. No matrix of conditional means over varying exterior spaces is assembled. The cuts are discarded after each squared scalar estimate.

Equivalently, for any finite index set $D$ on the *same original law* define
$$
 B_D=\sum_{i\in D}(f_i(U_1)-f_i(U_2))(f_i(U_3)-f_i(U_4)).
$$
The four fields here have joint law $\pi^{\otimes4}$, so $\pi^{\otimes4}(B_D^2)=4\sum_{i,j\in D}c_{ij}^2$. For positive numbers $u,v$, integrate the exact identity
$$
 (u+v)v B_S^2+(u+v)u B_J^2-uv(B_S+B_J)^2=(vB_S-uB_J)^2 .
$$
For example $u=2882,v=18558$ gives (47) at the stated targets in millionths, with both mixed orders, even if every bond in an $S$ row occurs again on the $J$ side. Here $B_S+B_J$ is exact because $S,J$ partition the coordinates. The numerator of the four-copy integral uses four full products $\rho$, the denominator is $q^4$. This proof does not need positivity of any matrix made from individually optimized estimates.

Finally, change each link crossing a fixed cut by the central minus identity. Every spatial plaquette has zero or two crossings on this period-four torus. This preserves each $\rho$ as well as Haar. A coordinate of index pattern $\gamma$ changes by $(-1)^{\sum_{\text{cut}}\gamma_e}$, with each repeated index counted. Its mean transforms by the same sign, so a nonzero charged mean vanishes and its centered version transforms with the original sign. Thus $c_{ij}=0$ when the signs disagree on any cut. The proof also applies to a scalar subtraction in $P$ since both terms have the same sign. It leaves even winding means in place. The $48,84$ cost in (44) belongs exclusively to the separately priced mixed ledger. It is **not** added to (47) or to (37). Both of those use $S\subset T$ on the same slice and pay the low-to-high cross terms through (37) only once.

## 22. A bound for the complete simple eight-cycle sublist of $W_J$

Use [SimpleEightPrivateEdges.cjs](Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/SimpleEightPrivateEdges.cjs) from the same directory as §19. This test keeps all ordered simple eight-cycle pairs of the first list in §21 after the cut selection, diagonal and elementary changes. Neither (41) nor (42) removes one of these entries. The following improves the product-of-variances bound in §19 but fails the sufficient test in §21.2.

For each row choose free bonds $F$ among its eight, no two on a common spatial face. For a nonempty choice the conditional trace is the trace of the ordered product with each free link replaced by its actual conditional mean, using quaternion conjugation at a negative traversal. Its square is at most four times the product of the squared mean lengths. For the exponential comparison of the unaries let $D(F)$ bound the expectation of that product of squared lengths. Use $.270$ for a singleton by §11.1. To remove a bond $e$ in a larger set, let $b_e$ count its opposite links that lie on no face of any edge of $F\setminus\{e\}$. The opposite links are distinct and pairwise in no common face. In each staple of $e$ the opposite link occurs only there. Condition on their complement **under the true spatial law**. No remaining squared length depends on those links, and the corresponding $b_e$ unit staples are independent on this conditional law with mean lengths at most $.653$. The rest of the resultant has norm at most $4-b_e$. Hence the conditional second moment of the resultant is at most
$$
 b_e+(4-b_e)^2+b_e(b_e-1)(.653)^2+2(4-b_e)b_e(.653).
$$
The affine envelope $.02035x+.13120$ of §11.1 and the uniform bound for $b_e=0$ give the respective prices
$$
 d_0=.427,\quad d_1=.415,\quad d_2=.377,\quad d_3=.345,\quad d_4=.317 .
$$
For $d_0$ one can use the endpoint of the envelope, $.4568$, only as a weaker estimate. The sharper $.427$ follows directly from $R_1(4B)^2<(.653)^2$. Apply
$D(F)=\min_{e\in F}d_{b_e}D(F\setminus\{e\})$ with upward rounding to millionths at each stage. This iteration is a bound on an integral against one fixed marginal. It does not assert joint independence of the free-link resultants. For a nonempty free set use $4D(F)+.000009$ for the squared centered norm. Indeed at most 32 unary factors have changed, so the conditional expectation of a trace bounded by two changes by at most $2(\exp(64\cdot10^{-9})-1)$ before squaring. For the empty set use $1.337$ by §5.2, checking two noncofacial edges exist.

Choose the two free sets subject to the mutual exclusions in §21.2, minimizing the product of the squared norm bounds. The computation uses all 35 first-cycle orbits under the physical symmetries of §12.3. It tests the complete second list for each first representative. Counts in the middle column are edge-disjoint. The next column counts all nonempty intersections, regardless of common path length. Prices in the last two columns include the scale $r^{16}$ and are rounded **up** in trillionths.

| Number of winding axes mod two | Disjoint | Intersecting | Disjoint price | Intersecting price |
|---|---:|---:|---:|---:|
| 0 | 132633024 | 42821760 | 100582949 | 130956136 |
| 1 | 139367040 | 46403904 | 21570549 | 153016958 |
| 2 | 2293728 | 641664 | 164572 | 3344125 |

The two disjoint columns of the checker separate pairs attaining the product of separate optimal prices from the pairs requiring a joint choice. Summing before rounding, the whole ordered list costs at most $.000409635285$. The same calculated majorant with **lower** weight $.23526^{16}$ exceeds $.000409$. Thus even before the other lists this specific joint private-bond estimate cannot pay the $.000067100$ sufficient allowance in §21. It also exceeds the $.000243170$ allowance after (41) alone. There is no corresponding lower bound on the Wilson sum. For the ledger of §12.3 this same price is admissible for the simple pairs after the diagonal and elementary exclusions, but the latter exclusions and the other mixed terms must then be accounted for separately under that ledger.

## 23. The ratio test with the shortened six-cycles

### 23.1 The two periods and the multiplier

At $\beta=12223/25000$ define the **original** nonnegative numerator, positive denominator and multiplier
$$
 N=H_{12}^2,\qquad D=F_{12}>0,\qquad T=3176/3125,\qquad c=\sqrt{T}.
$$
Each face polynomial is strictly positive by the root 2931 remainder estimate, which also gives strict positivity of both partitions. The letters $D,T$ here stand for scalars. Use $X$ for the list of simple degree-eight coordinates and $O$ for all the other retained coordinates of degree at least eight. In this section use the $I_{40}$ compression of §16 and its costs throughout. The vacuum has a zero covariance row. Let $G=C+vv^*$ be the Gram matrix of the **uncentered** features in §4.3. With $\lambda=v_0q>0$ the exact comparison is
$$
 N=\lambda^4(\operatorname{Tr}G^2)^2\ \le\
 T\lambda^4\operatorname{Tr}G^4=T D.                                  \tag{48}
$$
To see the measures explicitly, in each temporal layer the same gauge-averaged kernel $\sum_i\Psi_i(V)\Psi_i(V')$ is used, with a real invariant basis. Each spatial slice contributes $\rho(V)d\mu(V)$ and each temporal block contributes the constant $v_0$ in front of that kernel. Integrating two adjacent feature factors at a slice gives $qG_{ij}$. Closing the indices around the four slices gives $\sum_{ijkl}G_{ij}G_{jk}G_{kl}G_{li}$, with exactly one incoming and one outgoing reading at each slice. The two-layer trace likewise uses $G_{ij}G_{ji}$, with both temporal layers even when they have the same spatial endpoints. The real basis is allowed by the real projectors in §8. The measure $\pi$ used to construct $G$ is the normalized **spatial factor**, not the marginal obtained by integrating three of the four coupled slices. The same $G$ occurs in both traces. Inserting a mean under a separate period-four marginal would not give this identity.

Write $h=\operatorname{Tr}G^2$, $s=(\operatorname{Tr}G^4)^{1/2}$. Since $h,s>0$, (48) is equivalent to $h\le cs$. Put $b=.00006939$, $\eta=.000000458$ and $\kappa=c(1-\eta)-1>.0081264$. For $I=I_{40}$, (37) before applying the norm bounds reads
$$
 (1-\eta)h\le s-\Gamma+\|C_{II}\|_{\rm HS}^2+b,\qquad
 \Gamma=\frac{E_I}{s_I+d_I}+(s-s_I)=s-d_I\ge0.
$$
We therefore test
$$
 \|C_{II}\|_{\rm HS}^2-\Gamma\le\kappa s-b.                              \tag{49}
$$
This is sufficient. The numerator pays a positive omitted-tail price. The right side has only the **excess** multiplier $\kappa$ available after the leading $s$ is moved across. In the prices below one may discard $\Gamma$, or retain it once as written.

### 23.2 Reserving part of the six-cycle means in the full trace

For a simple six-cycle $L$ let $\ell_L=\pi\chi(L)$ and $a_L=r_1^6\ell_L^2$. The coordinate is counted once per undirected support, since reversing the traversal preserves the fundamental trace and cyclic changes of base do too. There are $2560$ such coordinates, $1408$ neutral and $1152$ with odd winding. The latter have zero mean by §21.3. Let $a_6=\sum_L a_L$. This is part of the full $a=v^*v$, using precisely $v_L=r_1^3\ell_L$.

Keep $7/10$ of each $a_L$ in reserve. Repeat §7 on the remaining weighted norm, using only $3/10$ of every squared six-coordinate there. For a pair of adjacent squares the scalar coordinate has squared amplitude $1/4$ on the simple six-cycle and the complementary coordinate $3/4$ on the row in §20. The reciprocal scalar weight in the Cauchy denominator must therefore be multiplied by $10/3$. Each pair has a distinct parity set by §7, and no two pairs use the same six-coordinate. At $r_-=.23526$, $t_-=.03759$, $f_-=.47053$, the resulting inequality is
$$
 a\ge1+192r_-^4f_-^2+
 \frac{[(192f_-)^2-192(1.17)]^2/4}
 {17184/r_-^8+(1152/r_-^6)(10/12+3/(4t_-))}
 +.7a_6>1.1382+.7a_6 .
$$
Use the full period-four expansion of §4.3, in which $s\ge d\ge a^2$, to conclude
$$
 \kappa s-b\ge .0081264(1.1382)^2-b+
       .0081264(1.4)(1.1382)\sum_L a_L .                              \tag{50}
$$
The term quadratic in $a_6$ is discarded. The constant on the right is $.010458355023936$. The linear coefficient is $.012949255872$. Each mean in (50) comes from **one** coordinate. The factor $1.4=2(.7)$ is the cross term in the square, not a choice of direction of $L$.

### 23.3 Both orders of a three-edge contact

Let a four-walk $Q$ and a simple eight-cycle $Y$ share exactly three bonds. The unique edge of $Q$ not shared is a chord. The common three edges are consecutive on $Y$, since the two inner vertices already have degree two there. Replace them by the chord to get a simple six-cycle $L$. Reverse and rotate the two words if necessary to write $x=\chi(Q)$ and $\chi(Y)=\chi(Q L)$ with the chord and inverse chord canceling. Here $Q,L$ on the right denote holonomies with a common base. The opposite orientation of the whole loop gives the same traces. Each assignment has only one invariant coordinate and no choice of starting vertex gives another.

For a square $Q$, apply the calculation of (11) to its three private integration variables with $L$ fixed. That calculation needs only that $L$ be a unit quaternion word independent of these three variables as a **function** of the links. It can use the chord. The coefficient of $\ell_L$ is $(g-\mu_p f)/2$ and the absolute integrated error is below $.108$, since the same $\|L(X)\|$ estimate of §6.3 applies with any held unitary in the final trace. The coefficient lies between zero and $1/2$ by (10), $g=1+3r_2$ and $f=2r_1$. For a winding $Q$ its mean is zero. The three freely integrated line links have conditionally independent normalized unary laws. The singlet in $\chi(Q)\chi(Q L)$ is $\chi(L)/2$, and the complementary trace has absolute conditional mean at most $3(.335)^3<.113$. Thus in both cases
$$
 |\operatorname{Cov}_\pi(x,\chi(Y))|^2
 \le (|\ell_L|/2+.113)^2\le 1.65\,\ell_L^2+.01505 .
$$
The last estimate is completion of the square with remainder $(1.65/1.4)(.113)^2<.01505$.

For each neutral $L$ the multiplicity $m_L$ is the number of four-walks meeting $L$ in exactly one edge for which the symmetric difference is a simple eight-cycle. The changed support recovers $Y$. SimpleEightPrivateEdges.cjs tests the 240 choices on every neutral $L$, including straight lines. Of the 1408, 1152 have $m_L=20$, and 256 have $m_L=18$. Thus there are $27648$ pairs with $Q$ first. No pair of unequal cut survives. Both orders of the charge are bounded by
$$
 \sum_L 2m_L r_1^{12}\big(1.65\,\ell_L^2+.01505\big)
 \le .000023934748+\sum_L [\,2m_L(1.65)r_1^6\,]a_L .                   \tag{51}
$$
The weights in each squared entry are $r_1^4r_1^8$. There is exactly one factor two for transposition. For every $L$ the bracket is at most $40(1.65)(.23527)^6<.0112<.012949255872$. This compares the cost in (51) to the coefficient in (50) within (49). It is not cancellation of a common summand of a quotient. In particular the $.0112a_6$ price cannot be spent on a second group of entries.

## 24. Paying mixed orders after the shared bonds

### 24.1 Stronger prices on simple pairs

A second set $G_0$ of bonds of the first cycle can improve §22. It must be internally noncofacial, distinct from $F$ and with no face joining it to $F$. It **may** be read by the other cycle. Form the single-row conditional mean on the complement of $F$. Its first moments at the bonds of $F$ are fixed as $G_0$ varies. Divide these moments by their lengths when nonzero, using arbitrary unit quaternions for zero factors. The new word, after factoring out the lengths, is again a product of unit quaternions. Every $G_0$ variable occurs exactly once. Squaring this **conditional mean** and then integrating $G_0$ in its marginal costs at most
$$
 (1+3(.335)^{|G_0|})\prod_{e\in F}\|u_e^{\rm actual}\|^2.
$$
Indeed $\chi^2=1+\chi_2$, each index-two mean has operator norm at most $.335$ in either orientation, and the three-dimensional trace costs three. The factors from integrating $F$ do not read $G_0$. This second operation is only for a *single variance* in the two-factor Cauchy bound of §21.3. No shared link has been conditionally replaced by independent variables in a product of two distinct rows. Select a largest permitted $G_0$ by the independent-set recursion, either omitting the last bond or taking it and deleting its neighbors. The price in §22 now uses this factor in place of four with the same $.000009$ correction.

SimpleEightPrivateEdges.cjs evaluates both rules. With this improvement the remaining simple $88$ price is **$.000185704204$**, including the intersecting part below $.000075149$. Pay the simple diagonal and elementary changes separately by $39840(1.337)^2r^{16}$ and $165888(1.337)^2r^{16}$. Thus the entire simple self block has
$$
 \|C_{XX}\|_{\rm HS}^2\le .000218109879.
$$
The $4X$ choices in both orders number $5842944$ after winding selection. Use (27) on the four-walk and the new cuts on the eight-cycle. Zero, one and two shared bonds together cost at most $.000572918105$. Three are paid only by (51), replacing the former $.000228331896$ upper price. Four are impossible by simplicity. On the $55443456$ ordered $6X$ choices the direct private calculation gives $.002012192147$. Instead use
$$
 2\|C_{6X}\|_{\rm HS}^2\le
 2\sqrt{.00150760\cdot .000218109879}<.001146861
$$
by the common-law Gram argument. This product uses the calculated $XX$ norm to price **distinct entries**. It does not add the $XX$ diagonal or elementary changes again.

### 24.2 A disjoint ledger for the original comparison

Write $A=4\sqcup6\sqcup X$, $O=D_8\sqcup Y$ where $D_8$ is every degree-eight assignment outside $X$ and $Y$ is every retained assignment of degree at least ten. All spaces include every invariant multiplicity. Partition the nonzero rows by these five types. A mixed row below includes both orders. All displayed prices are upper bounds in trillionths in units of $h$, except for the indicated mean coefficient.

| Covered part | Price |
|---|---:|
| $44,46,64,66$ by (32) | 6531820000 |
| $4X$ with fewer than three common edges | 572918105 |
| $4X$ with three common edges, plus $.0112 a_6$ in original units | 23934748 |
| $6X$ | 1146861000 |
| $XX$, entire | 218109879 |
| Specified $4D_8$ coordinates of §6.4 | 1271748000 |
| $D_8D_8$ nonempty-mask diagonal and whole empty-mask block | 7469669 |
| $XD_8$ differing by one face | 17784949 |
| $YY$ equal assignments by §13.3 | 19305000 |

The first five rows total $.008493643732+.0112 a_6$. The remaining four rows do not meet this block. The $4D_8$ choices in §6.4 are all nonsimple by their product, trivalent or repeated support. At a common vertex both invariant coordinates are included. The one-bond part of §20.1 is inside that price. The $D_8D_8$ price uses the middle three diagonal terms in §13.2 and the entire index-two empty block including unequal assignments. The $XD_8$ count uses the first row and first column of the one-face matrix except its first entry. All one-face entries wholly in $D_8$ are zero in that matrix. The price for $YY$ includes equal-assignment intertwiner cross terms. No price from §15.3 or §21.2 is added.

Let $P_{UV}$ denote the sum of squared entries in the indicated block in one order, allowing a superscript restricting entries. The complement of the table, after vanishing by the cut test, is exactly
$$
 \begin{aligned}
 R_*={}&2P_{4D_8}^{\rm other}+2P_{4Y}
         +2P_{6D_8}+2P_{6Y}
         +2P_{XD_8}^{\rm other}+2P_{XY}\\
       &+P_{D_8D_8}^{\rm other}
         +2P_{D_8Y}+P_{YY}^{\rm unequal}.
 \end{aligned}
$$
Here the self blocks are already ordered. This partition replaces the one defining $W$ in (43). It returns to all original entries, including those previously paid by (41) or (42). One cannot substitute $W$ for $R_*$. In (49) the full table leaves $R_*-\Gamma\le .000648300$ sufficient. This follows from the table sum $.009809951350$, (50) and the advance charged in (51).

### 24.3 Paying all cross columns at once

An alternative covers **all** $AO,OA$ entries, without estimating any of their sublists separately. Discard the last four rows of the table in this alternative. With $z=a_6$ and $r_O=\|C_{OO}\|_{\rm HS}$, the four-copy estimate on the original law gives
$$
 \|C_{II}\|_{\rm HS}^2
 \le (\sqrt{.00849365+.0112z}+r_O)^2.                                  \tag{52}
$$
Equivalently take the fixed weights $92162,10100$ in §21.3. If $r_O\le .010100$, then (52) is bounded by
$$
 (.092162+.010100)^2+.0112\,\frac{102262}{92162}z
 <.010458355023936+.012949255872z .
$$
Here $.092162^2>.00849365$ and the slope inequality holds by cross multiplication. The last right side is available by (50). Thus (49) would follow even after dropping $\Gamma$, and (48) follows by positivity and squaring. The slope comparison is necessary because the previously charged mean also affects the mixed terms.

To test this method, pay the two self-block prices $.000007469669$ and $.000019305$ within $O$. Only the following entries are left:
$$
 P_{D_8D_8}^{\rm other}+2P_{D_8Y}+P_{YY}^{\rm unequal}
 \le .000075235.                                                       \tag{53}
$$
This is sufficient for $.010100^2$ by addition. The mixed $D_8Y$ and $YD_8$ include all changes in degree from eight to ten or more. No elementary or equal-mask portion of them has been precharged in (53). This test and the one on $R_*$ are alternatives. The arithmetic and the mixed and self counts are in SimpleEightPrivateEdges.cjs. The remaining cost in (53) has not been bounded by this calculation.

## 25. The four-odd-edge part of degree ten

### 25.1 One invariant channel after removing a three-bond path

Use the second division in §24.3. Write $J$ for degree ten and $K$ for the remaining retained degrees at least twelve. Thus $O=D_8\sqcup J\sqcup K$. A parity mask records the positive bonds carrying an odd index. It does not count the number of traversals of the corresponding bond in an auxiliary word. On $J$, consider all masks of cardinality four, with no restriction on winding.

Every such mask is a four-cycle $C$. At each vertex an invariant can occur only with even incident index sum, by the central element. The four-cycle graph is in the Gray cube $Q_6$, in which a closed four-walk without backtracking flips two distinct bits alternately. There are $192$ elementary faces and $48$ winding lines. Every external vertex has at most one neighbor on $C$, since it differs in at least one of the four fixed bits.

After placing the fundamental indices on $C$ there remain three pairs of strands. A vertex off $C$ meeting only one occupied bond has no invariant, even when that bond has a higher label. With all indices on $C$ the bivalent rule would force constant label and degree divisible by four. Hence the exterior support is nonempty. It has at most three distinct bonds and no cycle. Every nontrivial component of this forest must have at least two leaves, all on $C$. A chord of length one outside $C$ does not exist. A path of length two between distinct points of $C$ via the exterior is impossible by the neighbor observation. Consequently there is exactly one three-bond path $b$, with no further bonds or multiplicities available. Its two endpoints have opposite cube parity and so are adjacent on $C$. The three bonds have label two. The chord $B$ and the three complementary bonds $A$ of $C$ have label one. Each endpoint carries the unique invariant of labels $1,1,2$. Each internal vertex is bivalent. Each assignment is counted exactly once by choosing the chord and a third bit outside the two bits of $C$. There are $4\cdot4=16$ choices for **each** mask, including the winding masks. The new four-cycle may itself be a winding line.

Direct $b$ and $B$ from the first endpoint to the second and $A$ back. With
$$
 x=\chi(Ab),\qquad y=\chi(b^{-1}B),\qquad U=\chi(AB)
$$
the normalized coordinate, up to an overall sign, is
$$
 \phi=\frac2{\sqrt3}\big(xy-U/2\big).                                 \tag{54}
$$
The scalar projection on $b$ is $U/2$ by the one-link Haar formula, also valid for the product on the path. The other summand in the tensor square of the defining representation is the adjoint. Since that representation is applied to the product, it occurs on **each** of the three links, with the bivalent contraction at each internal site. The private paths and the chord are bond-disjoint. Thus the Haar squared norm of the expression in parentheses is $3/4$ by §20. This establishes the basis normalization. The scalar term cannot be counted a second time as a degree-ten coordinate.

Now condition under the spatial factor $\pi$ on all links except $A$. For the fixed $b,B$ the expression $xy-U/2$ is a real linear form in the unit quaternion $A$ with coefficient length squared $1+2y^2$. Indeed its two coefficient vectors have lengths $2|y|$ and $1$ and their inner product before subtraction is $y^2$. The original three-link conditional second moment in §13.1 applies both when $C$ is an elementary square and when it is a line. Using the **unchanged marginal** in the last step gives
$$
 \pi\phi^2\le (4/3)(.43)(1+2\pi y^2)
       \le(4/3)(.43)(1+2(1.17))<1.915 .
$$
The weight in the squared feature is $r_1^4t^3$, where $t$ is the index-two eigenvalue. Thus the sum $s_{10}(C)$ of §15.2 is at most
$$
                     16(1.915)(.68)^3
$$
because $t<.68r^2$, $r=.23527$. No zero-mean assumption is made for the neutral masks. A change of orientation of a path in its parametrization changes the corresponding holonomy to its inverse, with the same formula after restoring the endpoint directions.

### 25.2 Replacing the degree-ten diagonal and near pairs together

In this section “near” means either equal odd-edge masks, or symmetric difference exactly one elementary spatial face. The two cases are disjoint, including for the empty mask. Distinct faces have distinct boundaries on the spatial side four. The cut rule kills unequal winding sectors before any pricing. Apply the mask product bound of §15.2 with the preceding replacement on $J$ and retain only $D_8$ at degree eight. Compute the charge separately for each type on the first side, including the empty mask as its own type. Group by the second mask size and, at size ten, by its respective simple, disjoint or other type. The equal-mask and one-face upper prices including transposes before the detour adjustment are

| Ordered block | Equal mask | One face |
|---|---:|---:|
| $D_8J,JD_8$ | .000000662283 | .000042465329 |
| $JJ$ | .000001459792 | .000015984192 |

The only discount taken here concerns a vertex-disjoint pair of four-cycles against a vertex-disjoint four- and six-cycle with one-face difference. This is key 1.10.1 in MixedDetours.cjs. The smaller binary support has size eight, so the three replaced bonds are private and §15.3 applies. The one-face price on this class was greater than $.000012798422$, and falls by the factor $(1.632-.687)/1.632$ of that class. A six-edge parity mask on the first side need not admit the same contraction. No such discount is taken. The exact upper price for both $D_8J$ orders after the change is $.000035716760$. The $JJ$ bound $.000017443984$ includes all equal-assignment charges at degree ten.

Thus in the alternative of §24.3 use the following **replacement** for (53). First spend

| Part of $O$ | Price in trillionths |
|---|---:|
| $D_8D_8$ nonempty diagonal and entire empty-mask block | 7469669 |
| $D_8J, JD_8$ near | 35716760 |
| $JJ$ near including equal assignments | 17443984 |
| $KK$ equal assignments from §13.3 | 13319000 |
| Sum | 73949413 |

Do not add $.000019305$, the previous near-pair allowance, the terms from (42), the $4D_8$ charge of §6.4, or any part of the six-cycle credit again. Write "far" for the complement of near. The following test would suffice on $I_{40}$:
$$
 \begin{aligned}
 P_{D_8D_8}^{\rm far}+2P_{D_8J}^{\rm far}+P_{JJ}^{\rm far}
 +2P_{D_8K}+2P_{JK}+P_{KK}^{\rm unequal}
 \le .000028060587 .                                             \tag{55}
 \end{aligned}
$$
Indeed $D_8$ has exactly one assignment per nonempty mask and no two of its distinct masks differ by one face by §13.2. All entries within the invariant multiplicity of one assignment are in its diagonal charge. For $KK$ the superscript excludes only equal assignments even if the parity masks coincide. Every mixed term between $A$ and $O$ is still covered through (52) subject to (55). Adding the two numbers in trillionths gives $102010000$, exactly $.0101^2$ in original units. This accounting starts from the entire covariance matrix. It does not identify the left side of (55) with $W$ in (43). No bound on that left side follows from the four entries in the table.

## 26. Direct checks under the full four-period law

### 26.1 Reading both sides as expectations of the same four fields

Let $k_{ij}=\Psi(V_i)^*\Psi(V_j)$, with the vacuum normalization of §23. Each $k$ is the integrated temporal slice factor divided by $v_0$. It is strictly positive because the original face polynomial is strictly positive. It is symmetric by reversal of temporal links and invariance of Haar under inversion. Set
$$
 R=k_{01}k_{12}k_{23}k_{30},\quad
 d\Pi_4=R\,d\pi^{\otimes4}/s^2,\qquad
 M=k_{01}k_{10}k_{23}k_{32}.
$$
Here $\Pi_4$ is the actual normalized spatial marginal of the four-period Taylor law, integrating out its time links. Each of $01,10$ in $M$ uses its own time-link integral over the **same** spatial endpoints, and similarly for $23,32$. Reconnecting $10,32$ to $12,30$ gives $R$. On four fields with common law $\Pi_4$,
$$
 \frac ND=\Pi_4(M/R)=\Pi_4\!\left(\frac{k_{01}k_{23}}{k_{12}k_{30}}\right),
 \qquad
 TD-N=D\Pi_4\!\left(T-\frac{k_{01}k_{23}}{k_{12}k_{30}}\right).           \tag{56}
$$
This identity concerns the exact total. The equality $\Pi_4(R^{-1})=1/s^2$ specifies how to read the factor means used in pricing the centered terms:
$$
 \ell_L=\frac{\Pi_4(\chi(L(V_0))/R)}{\Pi_4(1/R)},\qquad
 a_L=r_1^6\frac{\Pi_4(\chi(L(V_0))\chi(L(V_2))/R)}{\Pi_4(1/R)}.
$$
For $Z_{ij}(V)=(\Psi_i(V)-v_i)(\Psi_j(V)-v_j)$ one likewise has
$$
 |C_{ij}|^2=\frac{\Pi_4(Z_{ij}(V_0) Z_{ij}(V_2)/R)}{\Pi_4(1/R)} .
$$
These formulas follow by multiplication of densities. There is one inverse factor on the joint sample. Using two inverse factors, omitting the denominator or replacing $\ell_L$ by $\Pi_4(\chi(L(V_0)))$ would change the calculation. They use the actual complete interacting density on each slice. The four fields are independent only under the explicitly reweighted product. The same expectations are obtained by keeping time links in $\Pi_4$ and testing functions of the spatial fields.

### 26.2 Exact coefficients before taking a square root

Put $p=v^*Cv,\ q_2=v^*C^2v,\ q_3=v^*C^3v,\ u=\operatorname{Tr}C^2$, with the full uncompressed $C$. The two traces give the following coefficients after division by $\lambda^4$.

| Monomial | $N/\lambda^4$ | $TD/\lambda^4$ |
|---|---:|---:|
| $a^4$ | 1 | $T$ |
| $a^2p$ | 4 | $4T$ |
| $p^2$ | 4 | $2T$ |
| $a q_2$ | 0 | $4T$ |
| $q_3$ | 0 | $4T$ |
| $\operatorname{Tr} C^4$ | 0 | $T$ |
| $a^2 u$ | 2 | 0 |
| $p u$ | 4 | 0 |
| $u^2$ | 1 | 0 |

In the numerator multiply the two disjoint two-step traces $(a^2+2p+u)$, one on each pair of periods. In the denominator choose which factors of the four-step trace are $C$. The two adjacent and separated configurations with two $C$ factors have respectively four and two cyclic placements, giving $4a q_2$ and $2p^2$. One and three $C$ factors each have four placements. In particular the coefficient of $p^2$ alone is **adverse** in $TD-N$. The inequality $a q_2\ge p^2$ from Cauchy is used before discarding any positive part of $E$.

For clarity on an individual six-coordinate, fix $L$ and write $a=a_{\ne L}+a_L$. In a term $a^j$ of the table the coefficient of $a_L^i$ from those $j$ factors is $\binom ji a_{\ne L}^{j-i}$ times the displayed coefficient. In each remaining factor $v^*C^kv$, $k=1,2,3$, the exact additional terms involving that row are
$$
 a_L(C^k)_{LL}+2r_1^3\ell_L\sum_{j\ne L}(C^k)_{Lj}v_j .
$$
In a simultaneous expansion of all six-coordinates the two-slot rule is one term per ordered pair in $v^*C^kv$, with each unordered off-diagonal pair doubled once. The two signs of $\ell_L$ are not interchangeable in these off-diagonal terms. No independent sign is imposed on them. In (49) the mixed contributions to $p$ are kept together in $d$ and the remaining powers in $E$. In particular no positive square from the table is used as a separate rebate.

The allocation in (50)–(52) is a sufficient **inequality** on this same comparison. Its per-coordinate costs after the scalar subtraction of §23.3 are $66r_1^6 a_L$ on the 1152 supports and $59.4r_1^6 a_L$ on the 256 supports. Their respective constant costs are $40(.01505)r_1^{12}$ and $36(.01505)r_1^{12}$. The 1152 odd-cut coordinates have zero mean and do not occur in the contact list. Under (52) the mean debit is enlarged to at most $(102262/92162)(.0112)a_L<.012428a_L$ against $.012949255872a_L$ in (50). This credit is reserved for that one comparison. The proof of (56) alone supplies no upper bound for its expectation.

## 27. Signed integration on one and two common bonds

### 27.1 Exact one-link integral on the coupled law

Work at $B=12223/25000$ as in §1. For (44) take the common bond quaternion $u=b$ and unit vectors $a=A^{-1}$ and $d=B'$ in real coordinates on $S^3$. Write $c=a\cdot d$. Then $x=2a\cdot u,\ y=2d\cdot u,\ U=2c$ and
$$
 P=4(a\cdot u)(d\cdot u)-c .
$$
Keep every link other than $u$ fixed. Each of the four incident faces has trace $2n_i\cdot u$ with its own unit staple $n_i$, by cyclic multiplication and inversion. On the side-four slice the four faces are distinct. When the link occurs as an inverse the trace of the inverse word is used before extracting $n_i$. This does not introduce a fifth density factor for a repeated reading in $P$.

For fixed remaining links $w$, define the symmetric forms
$$
 M_j(v_1,\ldots,v_j)=
 \sum_{h_1,\ldots,h_4=0}^{12}
 \frac{(2B)^{\sum h_i}}{\prod_i h_i!}
 \mathcal H(v_1,\ldots,v_j,n_1^{[h_1]},\ldots,n_4^{[h_4]}).
$$
Here a vector with superscript $[h]$ is repeated $h$ times. The value of $\mathcal H$ on zero arguments is one, on odd arity zero, and on $2l$ arguments is the sum over perfect matchings of products of dot products divided by $4\cdot6\cdots(2l+2)$. This follows from the sphere moments of §2 by polarization. Consequently $M_j$ is exactly the Haar integral of the indicated $j$ linear readings times the unshifted four polynomials. Let $\rho_0(w)$ be the product of the other 188 factors and put $\mu=\pi x$. Then $q=\int\rho_0 M_0\,dw$ and
$$
 \begin{split}
 q\,\operatorname{Cov}_\pi(x,P)
 =\int\rho_0(w)\,[&
 8M_3(a,a,d)-2cM_1(a)\\
 &-\mu(4M_2(a,d)-cM_0)]\,dw .                                    \tag{57}
 \end{split}
$$
Thus $\mu=2\int\rho_0 M_1(a)\,dw/q$. The conditional factors $1/M_0$ have been paired with the actual exterior density $\rho_0 M_0/q$. In general $4M_2(a,d)-cM_0$ is present. This is an exact integration of the shared variable. Its outer integral still has 191 positive bonds.

There is a sharper upper estimate on the full signed entry. Keep $X=Ab$ on the first side. On the second side, $Z=b^{-1}B'$ is elementary in each incidence being charged. Integrate its private triple first. In the exact notation of §21.1 the conditional quaternion mean is $m\,1+e$ with $m=r_1$. The resulting conditional mean of $P$ is $(3m/2)x+\mathcal P(X,e)$. The error has uncentered $L^2$ norm at most $.236$ by §21.1, including the case when some face meets both triples. The third edge available on the held side sees neither $e$ nor the integrating normalizer. Therefore
$$
 \left|\operatorname{Cov}_\pi(x,P)-\tfrac32 m\operatorname{Var}_\pi x\right|
 \le .236\sqrt{\operatorname{Var}_\pi x}.
$$
This gives an upper bound on the sum of the actual two-order squared contributions to $48,84$ from one common bond:
$$
 \frac83 r^{10}t
 \left[2304\big(\tfrac32 r V+.236(.975)\big)^2+
       768\big(\tfrac32 r W+.236(1.019)\big)^2\right]
 <.000053055,\qquad r=.23527.                                      \tag{58}
$$
Here $V=.949,W=1.038$ are the two variance bounds of §6.4. This **replaces** the corresponding $.000092304546$ upper price of §20.1 if that ledger is used. It is not an extra saving in (52) or (43). Those comparisons already take the entire cross block by one inequality.

### 27.2 Two common consecutive bonds

Consider a four-cycle $X$ and a simple six-cycle $Y$ of equal cut vector sharing exactly two positive bonds. Direct the common path the same way in both after rotating bases and reversing a whole trace where necessary. Then the product reads that path twice. One can write the traces as $\chi(X),\chi(XL)$ where $L$ is the six-cycle with support $X\triangle Y$. Indeed write the two words as $HA,HD$ for the common segment $H$. Then $L=A^{-1}D$ contains no bond of $H$. The full list in MixedDetours.cjs gives the following counts **before** transposition and checks the stated path and disjointness conditions for every pair.

| First trace | Triples in $L$ lying on elementary faces | Count | Upper bound on $|\pi\chi(L)|$ |
|---|---|---:|---:|
| line | two with no face meeting both | 768 | .197 |
| square | two with a free leg on one | 1536 | .277 |
| square | none, three mutually noncofacial singletons | 1536 | .353 |

For the first two cases the two triples partition $L$ and close against one common chord with opposite orientations. In the first case their means given the complement are $m\,1+e_1,m\,1+e_2$ in the two completed squares. Their conditional laws factor. Since $\pi\Re e_i=(\mu_p-f)/2$, the absolute trace mean is at most
$$
 2(.236)^2+2(.236)(.57-.47053)+2(.1361)^2<.197 .
$$
For the second case integrate one triple. In the remaining completed square a leg is free of every face of that triple. Integrating that leg with the first normalizer intact gives a quaternion mean of $L^2$ norm at most $.520$, since $.270+10^{-6}<.520^2$ by §11.1. Cauchy therefore costs at most $.236(.57)+2(.1361)(.520)<.277$. For the third case integrate the three singletons together. The product of lengths is at most $.653$ times the product of the other two. Cauchy on those lengths under the original law gives $2(.653)(.270)+10^{-6}<.353$. These estimates use absolute values only after each stated conditional integration.

For the one-link exponential unary law let $R_j(t)=I_{j+1}(2t)/I_1(2t)$. We use
$$
 R_2(t)\le .76R_1(t)^2\quad(0\le t\le3B),\qquad
 R_2(t)\le .80R_1(t)^2\quad(0\le t\le4B).
$$
To check, set $y=t^2$, $h_i=I_{i+1}(2t)/(tI_i(2t))$. Then $h_i=1/(i+1+yh_{i+1})$ and $h_2\le d(y)=1/(3+y/(4+y/5))$. Thus $R_2/R_1^2=h_2(2+yh_2)\le d(y)(2+yd(y))$. Use the decreasing function $d$ at the left endpoint and $y$ at the right on 200 equal intervals of $[0,(kB)^2]$, $k=3,4$. The zero case follows directly. The checker uses rational cross multiplication.

For a line first, the two common bonds meet no common face. Integrate both, holding $A,D$ fixed. The singlet costs $|\pi\chi(L)|/2$. On the complementary three-dimensional subspace the two rotations have mean norms $R_2(t_i)$ up to the Taylor correction. The product trace is bounded by three times the product of those norms. On the true exterior law, one factor costs at most $.335$ and the other has mean bounded by $.8(.270)$ from the preceding ratio bound. The absolute covariance is thus below $.197/2+3(.335)(.8)(.270)+10^{-6}<.317$. The line has zero mean.

For an elementary $X$, keep its own face and integrate the two bonds in $H$ as in §6.1 with $l=2$. These two variables share only that face. With $s_j$ the product of their two unary multipliers, $\pi s_1\le .200$, $\pi s_1^2\le .232(.200)$ by §11.1 and $\pi s_2\le .76^2\pi s_1^2$. The normalization $D_2$ is greater than $.685$. With $u=(3B/4)^2$ the successive-ratio bound gives
$$
 \sum_{j\ge3}(j+1)s_j\le \frac{u(4-3u)}{(1-u)^2}s_2<.65s_2
$$
when $s_2>0$, and both sides vanish at zero. Use the signed quaternion $L(X)$ of (11), here denoted by $D(X)$ to distinguish it from the cycle $L$. Its constant coefficient vanishes against the single-face law. For the actual conditional mean on the exterior of $H$ one has
$$
 2\pi\left\|E[D(X)\mid H^c]\right\|
 \le 10^{-6}+\frac2{.685}
   \left[.242(.200)+(1.59+.94(.65))(.76)^2(.232)(.200)\right]<.314 .
$$
This uses the coefficient bounds with their original signs in §6.3. Replacing the six outside factors in the conditional by exponential ones changes the normalized density by at most $\exp(12\cdot10^{-9})-1$. Since $\|D(X)\|<4$, the correction fits $10^{-6}$, including the factor two. The analogous corrections for eight or twelve unaries in this calculation also fit $10^{-6}$ for the indicated traces. No replacement of the exterior law is made.

In the middle class the graph check finds an edge of $Y$ outside $X$ lying on no face of $H$. It occurs once in $L$. Neither conditional numerator for $D(X)$ nor its denominator uses that edge. Its integrated first moment thus multiplies the error by at most $.653$. In the last class use the whole error. Finally $0<G=(g-\mu_p f)/2<.446$ by (10). The exact equality is
$$
 \operatorname{Cov}_\pi(\chi(X),\chi(Y))
 =G\pi\chi(L)+2\pi\Re\big(E[D(X)\mid H^c]\,L\big).
$$
The two square cases cost below $.446(.277)+.653(.314)<.330$ and $.446(.353)+.314<.472$, respectively. The sum of all two-bond contacts **including both orders** obeys
$$
 2r^{10}\big[768(.317)^2+1536(.330)^2+1536(.472)^2\big]<.000609634 .   \tag{59}
$$
This replaces the corresponding $.00103283757566\ldots$ term in the calculation of (32). No three-bond detour or pair of different winding sectors is included.

### 27.3 Applying the gain to all the earlier rows

First use the division of §24.3. Let $\mathcal R$ denote the left side of (55), with both orders even in the terms written as twice one sum. Formula (59) replaces just the common-two part of $46,64$. The price $.00103283757566\ldots$ exceeded $.001032830$. Accordingly the squared $A$ norm has upper bound
$$
 .00849365-.001032830+.000609634+.0112a_6
 \le .08988^2+.0112a_6 .
$$
Use $8988,1238$ in the common-law inequality. Since
$$
 .10226^2=.0104571076<.010458355023936,\qquad
 .0112(10226/8988)<.012949255872,
$$
the full comparison (48) follows if $\|C_{OO}\|_{\rm HS}\le.01238$. The table in §25.2 has price $.000073949413$, so the sufficient test improves from (55) to
$$
                       \mathcal R\le .000079314987 .                     \tag{60}
$$
This change is in an upper bound on actual entries of $A$, not an increase to the denominator.

One can also remove all 1920 one-shared-bond coordinates $S$ of §21 from the list to be estimated, including their columns against **every** degree. Write $O'=O\setminus S$ and restrict all entries of $\mathcal R$ to $O'\times O'$, obtaining $\mathcal R'$. With $K_D$ denoting the sum of rank-one operators as in §21, the triangle inequality yields
$$
 \|K_O\|_{\rm HS}\le \|K_S\|_{\rm HS}+\|K_{O'}\|_{\rm HS}
 <.002882+\|C_{O'O'}\|_{\rm HS}.
$$
This charges $SO',O'S$ regardless of overlap. It is not necessary to suppose they have favorable signs. In §25.2, restrict the near $D_8J$ cost to its complement of $S$. The one-face entries in keys 3.4.2, 3.6.2, 3.8.2, 3.10.1, 3.10.2 have been removed from that calculation. Their former **assigned costs** sum to more than $.000012689$ and do not use the discount on 1.10.1. Keeping the entire old upper bound on the diagonal as a conservative cap for the restricted diagonal, and likewise the equal-mask cap for $D_8J$, gives
$$
 \|C_{O'O'}\|_{\rm HS}^2\le .000073949413-.000012689+\mathcal R' .
$$
The subtraction is from a fixed sum of majorants before integration of the remaining comparisons. It does not use a lower estimate on any actual squared covariance. Now $.009498^2=.000090212004$ and $.009498+.002882=.01238$, so it is sufficient that
$$
                       \mathcal R'\le .000028950 .                       \tag{61}
$$
The $AS,SA$ entries in this argument are inside $AO,OA$ in (52). No part of (58) is subtracted a second time. The $SS$ upper bound for this comparison, including both private paths hit, is (46). There is no common Gram matrix of pair-specific conditional measures.

### 27.4 Applying the same change to the original $W$

Here use the division of (43) instead, with no shortened-six-cycle debit from (51). Keep $I_{40}$, maximum label four, and the original 26-survivor filter in each axis. The charge on $L=4\sqcup6$ is at most
$$
 .00653182-.001032830+.000609634<.07816^2.
$$
Thus $H\le .02410$ suffices since $.07816+.02410=.10226$, and (50) with the positive $a_6$ term omitted still pays $.10226^2$. In the self block of degrees eight and above, use the full §13.2 price $.000057661$, the revised near $8,10$ (both orders) and $10,10$ price $.000074013$, and the equal-assignment diagonal **starting at twelve** $.000013319$. The middle number uses the four-edge mask improvement for the full lists of §15, including the simple eights, and the two detour discounts there. This replaces $.000206097$ in (43) by $.000144993$ on exactly the same entries. The support tests in (41) and (42) have not changed. The resulting bound is
$$
 H^2\le .000144993+.0000104+2(.0016344)H+W.                           \tag{62}
$$
The function $x^2-2(.0016344)x$ is increasing above $.0016344$. Substitution of $.02410$ gives that $W\le .00034663892$ suffices. If all $S$ rows and columns are removed as in (47), apply (62) on that restriction with the smaller norm on both sides and the restricted $W_J$ of §21.2. Use $.02410-.002882=.021218$ there. The restricted sufficient price is $.0002254531256$. Here the letter $J$ in the subscript has the meaning of §21.2, **all** higher rows outside $S$. The remaining simple-eight pairs of §24.1 have no (41) or (42) exclusion, survive the restriction, and cost at most $.000185704204$. Deduct their price once. The remaining upper bound needed on the sum over the other entries of that restricted $W_J$ is
$$
                      .0000397489216.                                  \tag{63}
$$
It involves the surviving eight-by-eight entries with at least one nonsimple assignment, all surviving mixed orders of eight against higher degrees, and the surviving unequal higher pairs. (60), (61) and (63) are alternative sufficient estimates. None follows from adding those three allowances.

## 28. Reproducing the arithmetic and the Lean record

Use the six commands in §19 and additionally run
```sh
node "$P/SimpleEightPrivateEdges.cjs"
```
The seven checks returned zero in the run beginning at local revision `1e943219d8099191a3fe231423f6cfab90f006f2` on 2026-12-27. After §27 the expanded MixedDetours.cjs was run separately at `0b489a689198952499a9ce6aadfb38427b0f6b02` and returned zero. The final file digest was `a8fcc25933b8764b068bb0c456db0611198aead7c8fa0abba586914c0cddd865`. The script checks the original and revised near charges separately. It checks the geometry and rational comparisons in §27. The formulas for the Haar and interacting integrals used for those upper prices are mathematical arguments on paper.

The [execution record and statement map](Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/AuditOfThePeriodicHaarContraction.md) lists the 48 Lean declarations, their exact headers, section binders, import checks, output rows and separate post-check Git status. In particular the sign criterion, positivity of the full denominator, the single-edge Haar identities, the normalized Wilson covariance identity and the scalar trades there were checked. The required nonnegative sign of the full rational contraction has not been derived. No new import is asserted by the probe.

## 29. Directed paths and three disjoint replacements in the low matrix

Use §§1, 4 and 23 throughout. In particular the probability on a spatial slice is
$\pi=\rho\,d\mu/q$ with $\rho$ the product of the 192 spatial factors and $q=\int\rho\,d\mu$. All coefficients below use the unshifted polynomial at $B=12223/25000$. The same law is used in both traces in (48). The observable in each simple coordinate is the unnormalized fundamental trace multiplied by $r_1^{l/2}$ at length $l$. We can use $r=.23527$ for an upper price of the squared weight per bond. These calculations of the interacting integrals are on paper.

### 29.1 The two mixed orders

The physical-coordinate check in OrientedSharedWilsonPaths.cjs starts at the actual 64 sites $(x,y,z)\bmod4$ of a spatial slice. Its directed link is the signed number $\pm(1+3(x+4y+16z)+a)$, using the base of the **positive** link also for the inverse traversal. The face word is $U_a(x)U_b(x+\hat a)U_a(x+\hat b)^{-1}U_b(x)^{-1}$ with $a<b$. Compare [the shifts and products](Aperanton/LatticeGaugeModel4D.lean#L1665), [the four-walk coordinates](Aperanton/SumOverThePairsOfTheFourLinkWalksOfTheSliceOfSideFourAtTheSecondWindow4D.lean#L362) and [the directed evaluations](Aperanton/BoundOfAWalkOfSU2InTheCharacterOfEverySpinAndTheSecondMomentOfAWalk4D.lean#L126). For the straight lines the two transverse coordinates vary independently and the axial base coordinate starts at zero. This gives $192+48$ distinct supports. A six-step search without repeated vertices before closure gives 2560 supports, each reached 12 times. A connected 2-regular support has just the two orientations and the choices of initial vertex. At index one the degree-two invariant at each vertex is unique, so there is one trace coordinate, not twelve. Its Haar norm is one by integrating a single edge once in the squared trace. The mod-two number of crossings based at coordinate three agrees for each axis with the signed displacement of the lifted path divided by four modulo two.

Let $U_{46}$ be the subset of $Q_4\times Q_6$ with equal cut vectors and exactly two common positive links. Set $U_{64}=U_{46}^{\mathsf t}$. In **each** order the search rotates the common segment to the front and inverts the whole second word when necessary. It checks that the oriented prefixes agree and that the reduced product $(HA)(A^{-1}D)$ is $HD$. In the reverse order the complementary loop has the same support and the same trace, by reversal or a change of base. Per order the three counts in (59) are $768,1536,1536$. Dropping the cut comparison admits 7680 in **one** order. The actual ordered sets are disjoint since their first degrees differ. Their union has 7680 elements. The old sum in MixedDetours.cjs uses
$$
  p_{46,2}=2r^{10}\sum_{\text{one order}} b_{XY}^2>.001032830 .
$$
Here $b_{XY}^2$ denotes the assigned price after the symmetry minimum, including its upward rounding. Thus (59) replaces the **entire** $p_{46,2}$ by a cap $.000609634$, with no further factor of two. No price for a three-bond shortcut is changed.

### 29.2 The two six-cycles sharing four links

In $Q_6\times Q_6$ the same check finds 6144 **ordered** pairs with equal cut vectors and exactly four common bonds. Each has one contiguous path $H$ of four edges. After the same rotation and reversal write $X=HA$, $Y=HD$, $L=A^{-1}D$. The support of $L$ is an elementary spatial square. Of the 6144, 3072 have nonzero cut vector and three mutually noncofacial bonds can be chosen in $H$. The other 3072 have cut zero, admit two such bonds, and consist of one cycle of the second type and one of the third type of the table in §27.2. These assertions are checked on both orders of every pair, including the reverse lookup of the complement.

Let $E$ be the chosen bonds and $w$ the complement. Each $e\in E$ has four distinct incident faces, with no face incident to two selected bonds. For each $e$ put
$$
 d_e(u;w)=\prod_{p\ni e} b(U_p(w,u)),\qquad Z_e(w)=\int d_e(u;w)\,du .
$$
Every $Z_e$ is positive. The conditional kernel is $\prod_e d_e(u_e;w)\,du_e/Z_e(w)$, integrated against $\rho_0(w)\prod_e Z_e(w)\,dw/q$, with exactly the untouched factors in $\rho_0$. It is essential to use the same $u_e$ on the two visits. In the product trace on the tensor square, $H$ acts diagonally in the group sense by $H\otimes H$. On the invariant line the matrix element of $A\otimes D$ is $\operatorname{tr}(A^{-1}D)/2$, by contraction with the unit alternating tensor. It remains after conditional integration with coefficient one. On its orthogonal complement the representation is the index-two representation. The compression of $A\otimes D$ has operator norm at most one. The trace there costs at most three times the product of the selected index-two mean norms, regardless of intervening held matrices. Reversals take adjoints.

With the exponential unaries of §27.2 each selected norm is at most $.335$ and one has average at most $.80(.270)$ by §11.1. These are on the true complement law. Indeed $S_e$ is unchanged by integration of any other selected bond. For up to twelve unary factors the change to the conditional integral of a trace of norm at most four costs at most $4(\exp(24\cdot10^{-9})-1)<10^{-6}$. The exterior law stays fixed. Since $|\pi\chi(L)|\le.57$, the absolute covariances are at most
$$
 \begin{array}{ll}
 .57/2+3(.335)^2(.80)(.270)+10^{-6}<.358 &(\text{nonzero cut}),\\
 .57/2+3(.335)(.80)(.270)+10^{-6}+.277(.353)<.601 &(\text{zero cut}).
 \end{array}
$$
Only the first row uses zero means by the centre flip. The second uses the two absolute mean estimates of §27.2. The **total** price is
$$
              3072r^{12}(.358^2+.601^2)<.000043237 .                   \tag{64}
$$
It replaces $p_{66,4}>.000231656$ in the ordered sum in (32). The 2560 diagonal entries have six common links, so none was replaced. Every member of (64) was already in $66$.

### 29.3 Reflected outer squares on the coupled law

Take a spatial face $X$ with a marked bond $e$. The two faces $Y_+,Y_-$ through $e$ perpendicular to $X$ in the remaining direction are exchanged by reflecting that coordinate in the plane of $X$. On the period-four lattice the reflection is $x_t\mapsto 2c-x_t\bmod4$. Send a positive bond in direction $t$ to the inverse bond based one step lower than the image of its base. Map the other bonds without inversion. This permutes the unoriented elementary faces. Their holonomies are transformed by cyclic permutation and possibly inversion, which preserve the trace on $\mathrm{SU}(2)$. Bond permutation and inversion preserve product probability Haar. Consequently the reflection preserves $\rho$ and $\pi$, fixes $\chi(X)$ and interchanges the other traces. With $x=\chi(X),y_\pm=\chi(Y_\pm)$ this proves
$$
 \operatorname{Cov}_\pi(x,y_+)=\operatorname{Cov}_\pi(x,y_-)
 =\operatorname{Cov}_\pi(x,(y_++y_-)/2).
$$
This step already integrates the complement. At a fixed complement there is no use of equality between opposite conditional means or normalizers.

Take $A=X\setminus\{e\}$ and $u_\pm$ the bonds of $Y_\pm$ opposite $e$. The coordinate check verifies that no face meets two different groups among $A,\{u_+\},\{u_-\}$. The group $A$ has a common face within itself. For each group $i$ define $d_i$ by the product over faces touching that group **once per face**, $Z_i=\int d_i$ over the whole group and $m_i=\int f_i d_i/Z_i$ with $f_i=x,y_+,y_-$ respectively. Denote the product on untouched faces by $\rho_0$. With $\bar y=(\pi y_++\pi y_-)/2$ one has exactly
$$
 \operatorname{Cov}_\pi(x,y_+)=
 \int \frac{\rho_0 Z_A Z_+ Z_-}{q}
       (m_A-\pi x)\big((m_++m_-)/2-\bar y\big)\,dw .                    \tag{65}
$$
Indeed the three kernels factor at fixed $w$ and integration of their scalar weights gives the stated marginal. Reflection relates $Z_+(w)$ to $Z_-$ **at the reflected complement**. In the integrand of (65) both factors are needed.

By (27), $\operatorname{Var}m_A\le .046$. We also have $\operatorname{Cov}(m_+,m_-)=\operatorname{Cov}_\pi(y_+,y_-)$ by this same conditional factorization. The latter covariance costs at most $.046$ in absolute value, since the two triples off $e$ lie in no common face across the two triples. For this last bound integrate the two triples with their own joint exterior held, then apply (27) and Cauchy. It is an estimate of the integrated covariance, with no mixing of conditional laws in the variance matrix of (65).

For an outer bond with all other links fixed, write its exponential comparison density as proportional to $\exp(2t\,n\cdot u)$ with $t=B|S|$, $0\le t\le4B$. Its trace reading is $2a\cdot u$ for a fixed unit vector $a$, also for inverse orientation. Write $z=(a\cdot n)^2$. The conditional variance of that reading is
$$
        1-R_2+(4R_2-4R_1^2)z .
$$
This follows from the fundamental mean and $\chi^2=1+\chi_2$. At zero resultant the variance is one. At $t>0$ the ratios of §27.2 give $R_2/R_1^2=h_2(2+t^2h_2)$ with $h_2\ge 1/(3+t^2/4)$. This ratio is at least $2/3$ for $t^2\le12$ by multiplication, and at most $.80$ on the actual range. Thus the variance is at least $1-2R_1^2$. Replacing four factors changes the second moment and squared mean in total by at most $12(\exp(8\cdot10^{-9})-1)<10^{-6}$. Take the original marginal and use $\pi R_1^2\le.270$ from §11.1. Total variance now gives
$$
 \operatorname{Var}m_\pm\le .949-(1-2(.270)-10^{-6})=.489001 .
$$
These are the variances of the individual means under the **one** marginal in (65), since the other two integrated groups enter neither unary. The squared covariance in (65) is therefore bounded by $.046(.489001+.046)/2$.

The ordered count is $192\cdot4\cdot2=1536$. A pair has only one common edge, so this maps bijectively onto the corner row of §11.2. Both choices of the first face are already included. The other $192\cdot4=768$ flat contacts are unchanged. This reduces the assigned price of the corner row from $1536r^8 B_{3f} V>.000621000$ in the script, where $B_{3f}$ is the unrounded three-free-edge price, to
$$
              1536r^8(.046)(.489001+.046)/2<.000163000 .              \tag{66}
$$

### 29.4 Back to the two periods

Subtract only the three old assigned prices and add the three new ones. From (59), (64) and (66), in units $10^{-9}$, the decrease in the cap is at least
$$
 (1032830-609634)+(231656-43237)+(621000-163000)=1069615.
$$
These changes concern disjoint sets of ordered entries. The result for (32) is
$$
 \|C_{LL}\|_{\rm HS}^2<.005462205<.07391^2 .
$$
Using $.07390$ at this last step would fail. Take $H=\|C_{TT}\|_{\rm HS}$ as in (62), and $I_{40}$ with the actual $b=.00006939$ and $\eta=.000000458$. Since $.07391+.02835=.10226$, formula (49) would follow with $H\le.02835$, even discarding both $\Gamma$ and the term containing $a_6$. Equation (62) then gives these **alternative sufficient conditions** for the original ratio:
$$
 \begin{array}{ll}
 W\le .000555659020, &\text{all three remaining lists of (62)},\\
 W_J\le .000409976225,&\text{after removing all }S\text{ via (47)},\\
 W_J\text{ outside }XX\le .000224272021,&
       \text{after additionally paying the remaining }XX\text{ by §24.1}.
 \end{array}                                                        \tag{67}
$$
The second and third prices use $.02835-.002882$ on **both** sides of the restricted quadratic. The exact $XX$ charge removed from the available budget is $.000185704204$. This last test has no deduction for $48$ or $84$.

Alternatively, in (52) the $66$ term alone falls below $.001319181$, so the $6X$ price for the two mixed orders can be replaced by $2\sqrt{.001319181(.000218109879)}<.001072810$. The $A$ cap before the $a_6$ term is now
$$
 .008493650-.001069615-.001146861+.001072810=.007349984<.086^2.
$$
To cover the larger slope at this split reserve $18/25$ of $a_6$ in (50). Replace the term $10/12$ in the denominator in §23.2 by $25/28$ throughout that argument. With exactly the same $r_-,t_-,f_-$ the constant still exceeds $1.1382$ (by more than $1.9\cdot10^{-8}$). Now the linear term has coefficient $.0081264(1.44)(1.1382)=.0133192346112$. The comparison
$$
 .0112(102260/86000)<.0133192346112
$$
holds, whereas at this split $.012949255872$ is too small. Thus $.01626$ is available for the norm of $O$ with the $\Gamma$ credit discarded. Pay the table of §25.2 in the same units, keeping all four entries. The resulting sufficient test is
$$
                         \mathcal R\le .000190438187 .                  \tag{68}
$$
Removing all $S$ instead as in §27.3 leaves $.013378$ for the smaller norm and saves $.000012689$ in the table. This gives $\mathcal R'\le.000117710471$ as an alternative. No price here can be added to (67). In each case the test is on the actual normalized spatial covariance and implies $N\le T D$ via (48)–(50) **if** the stated remaining sum fits.

Run MixedDetours.cjs with the three lower checks on the assigned old prices, then OrientedSharedWilsonPaths.cjs in the same probe directory. The latter uses directed physical coordinates in place of the Gray-bit construction, checks the winding filter against integer displacements, and checks the arithmetic by integer comparison. The checks distinguish the two strict failures just stated from the passing inequalities. These scripts do not compute $W$.

## 30. Paying the remaining eight against eight entries in the original ledger

### 30.1 Lower degrees with a held edge in the other slot

Use (62) with its original $W$ exclusions and the restriction in §21.2. For extra room, re-evaluate the **same** low matrix of §29. First, the single-free-edge calculation below (65) works on any four-walk. For a line its variance cap with one free edge becomes $.578001$, since its unconditioned variance is at most $1.038$. For squares it is $.489001$. Conditional on the complement these are variance subtractions under the same four-staple law. Norm caps $.761$ and $.700$ respectively suffice.

For a simple six with $i$ mutually noncofacial edges use
$$
 1+3(.335)^{i-1}(.8)(.270)+10^{-6}
$$
for its second moment, by the conditional index-two product used in (64) with $\chi^2=1+\chi_2$. Maximum $i$ is two, three or four on the list. The prices $1.217100,1.072800,1.024400$ respectively suffice. With free singletons alone use §24.1, selecting the reserved independent subset from the residual edges disjoint from all faces of the free singletons. Its edges may be read by the other slot, since this is a bound on one variance.

For one shortened triple in (31), possibly accompanied by a separate singleton, let $F$ be their union. After the signed subtraction the conditional mean of the residual is the trace of a product with one error quaternion of $L^2$ norm at most $.1361$, and one first moment of length at most $.653$ if the singleton is present. This uses the **polynomial** conditionals as in §21.1. For $j$ remaining mutually noncofacial edges on no face meeting $F$, the same variance operation as in §24.1 bounds the centered norm by
$$
     .1361(.653)^{1_{\{\text{singleton present}\}}}
       \sqrt{1+3(.335)^j}.
$$
In fact each remaining edge still occurs once after replacing the triple in place. The missing chord is outside the cycle, and the error quaternion with its transports depends on no reserved variable. One may factor out the lengths, divide the nonzero quaternions by their lengths, and use the second moment of the resulting unit product. When a length is zero the contribution vanishes. No such improvement is used for two shortened triples.

MixedDetours.cjs first calculates the old bounds. It then clears the pair cache, rebuilds the cuts and applies these changes with (59), (64), (66) and the flat contact $.046$ available also for the lower terms in (31). The bounds on $44,46+64,66$ are respectively the following, rounded up:
$$
 .002497163774,\qquad .001383878125,\qquad .000592729771 .
$$
In particular the recomputed squared low norm is at most $.004473772<.06689^2$. This **replaces** the preceding low norm, without subtracting the three savings again. Both order counts and every shared-edge-size count are checked against §12.3. The old price is still allowed wherever the new cut is worse.

### 30.2 Two four-cycles as a higher coordinate

In the restriction omitting $S$ of §21 the degree-eight types are

| Code | Assignment | Number |
|---|---|---:|
| 0 | simple eight $X$ | 39840 |
| 1 | two vertex-disjoint four-cycles | 23880 |
| 2 | two four-cycles meeting at one vertex | 2880 |
| 3 | index two around one four-cycle | 240 |

Keep both invariant coordinates in type 2. The assignment in type 3 reads one set of four positive bonds twice. Types 1 and 2 have the coordinate $xy$ of §6.4 with $x=\chi(U),y=\chi(V)$. Put $a=f$ on a square, $a=0$ on a line, and use $b$ for the corresponding constant on the second cycle. Before any estimate, resolve
$$
 xy=(x-a)(y-b)+a y+b x-ab .                                          \tag{69}
$$
Thus in covariance only the first three terms are needed. The first term retains its own mean subtraction under $\pi$ even if the two cycles are disjoint. It has **not** been centered by the constants $a,b$ in its two individual slots.

Here is the conditional calculation at a fixed pair of cycles. For a free subset $A$ of the first, put $u=E[x\mid A^c]$. Use the corresponding $v$ for a free subset $B$ of the second. Define caps $d_x\ge\|u-a\|_2$, $p_x\ge\|u\|_\infty$, $e_x\ge\|u-a\|_\infty$. Write $i_x,l_x$ for uniform and $L^2$ caps on the length of the conditional imaginary quaternion mean. All norms are under the original $\pi$. The prices below are in thousandths.

| Cycle | Free | $d$ | $p$ | $e$ | $i$ | $l$ |
|---|---:|---:|---:|---:|---:|---:|
| square | 0 | 975 | 2000 | 2471 | 1000 | 1000 |
| square | 2 | 605 | 2000 | 2471 | 1000 | 1000 |
| square | 3 | 215 | 806 | 403 | 260 | 137 |
| square | 4 | 92 | 652 | 201 | 120 | 120 |
| line | 0 | 1019 | 2000 | 2000 | 1000 | 1000 |
| line | 2 | 560 | 853 | 853 | 427 | 427 |
| line | 3 | 316 | 557 | 557 | 279 | 166 |
| line | 4 | 179 | 364 | 364 | 182 | 182 |

For $d$ use §11.1, where the displayed mean-square calculation is about $f$, not just about the marginal mean. At zero free edges on the square use $\pi x^2-2f\pi x+f^2\le1.17-f^2$. The square suprema follow from §6.1. Its three-edge imaginary $L^2$ price follows from (30) with the polynomial correction, since the subtracted constant is real. For lines use the first-moment product bound $.653^j$, and the three-edge squared norm $.0274$ from §21.1. The line mean has no scalar term in (69). For the single lower terms in that identity, a one-free-edge variance is also available by §30.1.

Suppose first that no face joins $A$ to $B$. The conditional density splits, including the two partition factors, so one may use the following bounds on the centered norms given the complement of their union:
$$
 \begin{array}{c|c}
 xy &\min(p_xd_y+|b|d_x,\ p_yd_x+|a|d_y)\\
 (x-a)(y-b)&\min(e_xd_y,e_yd_x)\\
 (2/\sqrt3)(\chi(UV)-xy/2)&(4/\sqrt3)\min(l_x i_y,i_x l_y).
 \end{array}                                                          \tag{70}
$$
For the first row subtract $ab$ from $uv$ before applying the triangle inequality. For the second, use the uncentered norm of $(u-a)(v-b)$. For the third use the imaginary inner product at the common base, with either sign allowed for inversion of one circuit.

If a face joins the free sets **within** the assignment, first project onto the complement of $A$ alone. The second cycle uses no edge of $A$. Then project onto the complement of $A\cup B$, using the tower property and $L^2$ contraction. For example $xy$ becomes $(u-a)y+a y$ before the last projection. The second term after centering costs at most $|a|d_y$, since projecting $y$ again from $B^c$ gives the same final conditional mean. The first term costs at most $2d_x$. Interchange the two cycles for a second bound. Thus replace the three prices by
$$
 \min(2d_x+|a|d_y,2d_y+|b|d_x),\quad
 \min((2+|b|)d_x,(2+|a|)d_y),\quad (4/\sqrt3)\min(l_x,l_y).
$$
This argument uses no factorization on a face meeting both free sets.

At every cut the raw squared norm caps $1.43$ and $1.47$ for the product and the extra vertex coordinate follow from §13.2. For the subtracted product one can cap the square by $2.30$. Indeed given the exterior of the first cycle, its centered second moment about $a$ is at most $1.22+.471^2$, since the conditional trace mean on the square is positive. Multiply by the unconditional second moment about $b$, bounded by $1.038$ for a line and $1.17-f^2$ for a square. For type 3 the squared scale relative to $r^8$ is at most $.037603^4/r^8$. Multiply it by $1.80$ on a raw row. With the entire cycle free, $\chi_2=x^2-1$ has conditional mean lying in an interval of length $1.22$ by §13.1, so the variance of that mean is at most $1.22^2/4$. Relative caps $.390$ and $.081$ respectively suffice. There is one normalization for this index-two coordinate, with no independent copy of its bonds.

### 30.3 Common exterior integral, enumeration and the remaining test

For each pair of terms of the centered expansion use the private-set tests of §21.3 **across** the two slots. They require the free sets to avoid the opposite support and to have no spatial face between them. On the common exterior the kernel formula with $Z_I Z_D/q$ in §21.3 applies to the **whole** two-group density of each slot, even in the nonfactorizing case of (70). Take the best product of the allowed centered norms. Minimize over the raw expression, (69) on the left, on the right, or on both. This last operation sums the absolute term prices of each expansion before choosing a minimum and squaring, and it retains both linear terms when both occur. It never replaces the original covariance by a Gram matrix of separately estimated entries. Only after squaring do we add the charges of distinct coordinate pairs.

SignedDoubleProductsAtDegreeEight.cjs uses the coordinate and private-edge routines from SimpleEightPrivateEdges.cjs. The 27000 nonsimple assignments outside $S$ split into 42 first-slot orbits under the same physical isometries as in §12.3. Each generated member must be removed once from the entire support list. The first slot is a representative, and the second runs over the complete list. For nonsimple against simple there is an explicit factor two. Among equal-cut ordered pairs with at least one such nonsimple slot there are 945990720 assignment pairs. Remove exactly

* 26760 equal nonempty-mask assignments, with all their invariant entries,
* $240^2$ empty-mask ordered pairs,
* $2(6144+9216)$ one-face pairs with the simple slot.

This leaves 945875640. Among these discard by (42) only when the supports are disjoint and one assignment is a separated type 1 there. This is tested by vertex disjointness and absence of any incident face joining its two components. There are 18792 such assignments. The surviving count is 397199136. There is no further (41) exclusion at combined degree sixteen. Type 0 against itself was handled in §24.1. In trillionths the resulting bounds are

| Remaining entries in the restricted $W_J$ | Upper price |
|---|---:|
| Both nonsimple | 243277824 |
| Exactly one simple, both orders | 255171655 |
| Both simple | 185704204 |
| **All eight against eight** | **684153683** |

The first two rows together use the sum of upward-rounded price cells $498449479$. Independent tallies check both transposes of every different nonsimple type and the even count of all mixed simple cells. The calculations use all physical support variables and the same spatial probability as (48). They do not add the $S$ estimate to (42).

In (62) use $.06689+.03537=.10226$, then remove all $S$ columns and rows by (47), leaving $j=.03537-.002882=.032488$. The original sufficient $W$ price is $.000980026444$ and the restricted price is rounded down to $.000793880369$. In particular the last table fits. Write $W_{\ge10}$ for the restriction of $W_J$ to entries with **at least one** degree at least ten. The following one inequality now suffices:
$$
                         W_{\ge10}\le.000109726686 .                      \tag{71}
$$
Indeed adding the table to (71) gives at most $j^2-2(.0016344)j-.000155393$. This is the restricted (62) with all positive costs paid once, including (41) and both orders of (42). The $S$ terms enter only through (47). Monotonicity of the quadratic above $.0016344$ gives the claimed restricted norm cap. The cross terms with the low matrix enter by the common-law Gram estimate, so (49) follows from $.10226^2<.010458355023936$ without consuming either credit $\Gamma$ or $.012949255872 a_6$. This retains the original four-period denominator. The price (71) concerns **both** $8$ against $10,12,\ldots,38$ orders and all remaining higher against higher entries on $I_{40}$. The table proves the whole remaining $88$ estimate on paper. It does not prove (71).

## 31. Moving the simple eights and retaining the full denominator

### 31.1 Signed entries before any bound

At the fixed endpoint take the real Haar-orthonormal invariant coordinates of §4.3. An index $i=(\alpha,j)$ includes **all** basis vectors $j$ for the assignment $\alpha$. Write $\psi_i$ for its unweighted coordinate, $w_i=\prod_e r_{\alpha_e}$, $a_i=\int\psi_i\rho\,d\mu/q$. For index sets $U,V$ let
$$
 P_{UV}=\sum_{i\in U,j\in V}w_i w_j
 \left[
  \frac{\int \psi_i\psi_j\rho\,d\mu}{q}
  -\frac{(\int\psi_i\rho\,d\mu)(\int\psi_j\rho\,d\mu)}{q^2}
 \right]^2.                                                         \tag{72}
$$
This is a sum over ordered indices. The three terms after squaring have coefficients $1,-2,1$ with denominators $q^2,q^3,q^4$. In $\psi_i\psi_j$ one integrates the same bond variable at every occurrence, including across the two words. A representation of index two on a bond is evaluated on that bond once in its own representation. There is no disjoint-copy Haar rule inside either expectation. Equality with the original positive four-period law is the single inverse-density identity of (56), namely
$$
 P_{UV}=\frac{\Pi_4\big[R^{-1}\sum_{i\in U,j\in V}Z_{ij}(V_0)Z_{ij}(V_2)\big]}
                 {\Pi_4[R^{-1}]},\qquad
 Z_{ij}=\sqrt{w_iw_j}(\psi_i-a_i)(\psi_j-a_j).
$$
Here $R=k_{01}k_{12}k_{23}k_{30}$, and $\Pi_4$ uses the full four-period polynomial, including its temporal normalization. The denominators $q,Z_i(w),R,F_{12}$ are positive by positivity of every unshifted factor. The means $a_i$ are for the slice factor $\pi$, with the indicated reweighting if sampled on the four-period law. We do not center a repeated winding merely by a cut test. The cut rule kills the mean with nonzero mod-two cut and the covariance between **different** cuts.

With $g_i=\sqrt{w_i}(\psi_i-a_i)$ on $L^2(\pi)$, put $K_U=\sum_{i\in U}g_i\otimes g_i$. Then $P_{UV}=\langle K_U,K_V\rangle_{\rm HS}$, including the signs just described, and $P_{UU}=\|K_U\|_{\rm HS}^2$. This identity uses the functions on the original space. The cut minima and the conditional measures chosen for upper estimates play no role in it.

### 31.2 Partition of ordered pairs

Use the same $I_{40}$ as (62). Write
$$
 A=4\sqcup6\sqcup X,\qquad
 O'=D\sqcup T_s\sqcup T_r\sqcup K,\qquad
 O=S\sqcup O'.
$$
In this section $D=D_8\setminus S$ is the three nonsimple types in §30.2. The positive box denominator is written out as $F_{12}$. The sets $T_s,T_r$ are the simple tens and all other degree-ten assignments respectively, with $J=T_s\sqcup T_r$ as in §25. $K$ contains all remaining retained coordinates of degrees 12 through 38. The vacuum contributes zero, and all nonconstant lower degrees are listed in §12.3. Removing the cut-mismatched zeros, the exhaustive partition is

| Part | Entries in one order, with transposes specified | Treatment |
|---|---|---|
| $AA$ | $44,66,XX$ and both orders of $46,4X,6X$ | §31.3 |
| $AO,OA$ | $2P_{AO}$ | outer Gram inequality |
| $OO$ touching $S$ | $P_{SS}+2P_{SO'}$ | (46), (47) |
| $DD$ | nonempty-mask diagonal and entire empty block, then all other entries | restricted cap of §25.2, then §30.3 **before** (42) |
| $DJ,JD$ | both orders, equal mask or one-face difference, then all other entries | restricted near price of §29.4, then far price |
| $JJ$ | equal mask or one-face difference, then all other entries | §25.2, then far price |
| $DK,KD,JK,KJ$ | both orders, every retained entry | outstanding |
| $KK$ | equal assignments including intertwiner cross terms, then all unequal assignments | §13.3, then outstanding |

Self blocks in this table are ordered already. In $DD$ the one-face matrix of §13.2 vanishes. In $JJ$ the far part is exactly the simple self block off near, twice the far $T_s,T_r$ part and the far $T_r,T_r$ part. In $DJ,JD$ the far part is twice each of the two far mixed blocks with $T_s$ and $T_r$. Even where the supports coincide, indices in distinct slots retain this ordered multiplicity.

This replaces **the whole** $(\|C_{LL}\|_{\rm HS}+\|C_{TT}\|_{\rm HS})^2$ bound where $T$ began at eight. In particular $2P_{LX}$ moves into $AA$, $P_{XX}$ moves from $TT$ into $AA$, and $2P_{XO}$ moves from $TT$ into $2P_{AO}$. There is no separate charge from (42), (58), (62), (67) or (71). The $4D$ and $6D$ entries are included in $AO,OA$, even the cases from §6.4. No norm is squared twice in this partition. Given $r'=\sqrt{P_{O'O'}}$, one has
$$
 \sum_{i,j\in I_{40}}|C_{ij}|^2
 =P_{AA}+2P_{AO}+P_{SS}+2P_{SO'}+P_{O'O'}
 \le (\sqrt{P_{AA}}+.002882+r')^2.                                     \tag{73}
$$
For example, $P_{SO'}\le\sqrt{P_{SS}}\,r'$ holds for **all** its columns, including repeated words crossing either private triple. The upper bound contains $2\sqrt{P_{AA}}(.002882+r')$ for the entire outer mixed block, never in addition to the actual $2P_{AO}$.

### 31.3 What is available in the original ratio

Use the following different completion of the square for the three-edge shortcut in (51):
$$
 (|x|/2+.113)^2\le1.4\,x^2+.015545 .
$$
The constant is rounded up from $.113^2(1.4)/(1.4-.25)$. The two coefficients in front of $a_L$ are now $56r_1^6$ and $50.4r_1^6$, since $2m_L=40,36$ respectively. Both are less than $.0095$. The constant price for both orders is at most $.000024722$. Pay $6X,X6$ by $2\sqrt{.000592730(.000218109879)}<.000719112$. The new cap is
$$
 P_{AA}\le .004473772+.000572918105+.000024722+.000719112+
            .000218109879+.0095a_6<.07752^2+.0095a_6.
$$
If $r'\le.021858$, (73) and weighted Cauchy with $77520$ and $24740$ give
$$
 \|C_{II}\|_{\rm HS}^2\le .10226^2+.0095(102260/77520)a_6
 <.010458355023936+.012949255872a_6.
$$
The old $.0112$ price fails the slope comparison here. Return exactly to the $7/10$ reserve in (50). This uses that linear price **once**. Both pieces $E_I/(s_I+d_I)$ and $s-s_I$ of $\Gamma=s-d_I$ stay nonnegative and are discarded, as is the quadratic mean gain. No spatial or temporal normalization is changed. In particular, with $c=\sqrt{3176/3125}$, $\eta=.000000458$, $b=.00006939$ and $s=\sqrt{F_{12}}/(v_0q)^2$, the last inequality would imply
$$
 (1-\eta)H_{12}/(v_0q)^2
  \le s-\Gamma+\|C_{II}\|_{\rm HS}^2+b
  \le c(1-\eta)s .
$$
Since $1-\eta>0$, this is sufficient for $N=H_{12}^2\le (3176/3125)F_{12}$. It is a sufficient comparison on the original full denominator.

In the squared $O'$ norm the table of §25.2 less the §27.3 restriction costs at most $.000061260413$. This includes the conservative original diagonal cap after restriction. Add $.000266841909$ for the rest of $DD$ from SignedDoubleProductsAtDegreeEight.cjs. This restores the $DD$ pairs previously covered by (42), at the full direct price instead of $.000243277824$. The remaining budget is
$$
                .021858^2-.000061260413-.000266841909=.000149669842 .
$$

### 31.4 Simple tens against eights and one another

BothOrdersAgainstTheSimpleTenCycles.cjs works on the same $4^3$ spatial graph. The six Gray directions occur in three pairs. A path from zero is given by its direction word. Recurse until length ten, forbidding a second visit to any vertex except the concluding visit to zero. The only distance pruning is that the Hamming distance to zero cannot exceed the number of unused steps. The 218160 rooted words divide into 294 orbits under the 48 permutations preserving the three pairs as a system, cyclic re-rooting and reversal. Deduplicate the images in base six. For an orbit of $u$ words the multiplicity is $64u/20$, since each simple support has ten origins and two traversals. The bit flips and paired permutations act by symmetries of the periodic law, including its elementary faces. The 698112 supports split by winding into
$$
 (153984,120448,120448,60928,120448,60928,60928,0).
$$

Evaluate one representative in the ten slot against the **whole** equal-cut sector in the second slot, multiplying by this first multiplicity. This is legitimate even when a symmetry permutes the cuts, since it permutes both slots and the entire conditional exterior. The mixed price uses the §24.1 selection on the simple cycle extended to ten bonds, and the two-channel and product prices of §30.2 on the nonsimple rows. The two free sets avoid the opposite support and each other's incident faces. Only at this step are the conditional integrations separate, under the same exterior marginal as in §30.3. The subsequent variance inequalities use the original marginal, including the inner normalizers. Each reserved index $j$ on the simple side costs at most $1+3(.335)^j$, with the table rounded up through $j=10$. The empty choice may use $1.337$ by §5.2. A discarded candidate in the minimum cannot make the selected upper bound smaller. For a type 3 row the support, used for collisions, differs from its empty odd mask. A simple ten has no near entry with that empty mask.

The next table counts both orders. The separated column is a subset of the far pairs that the old (42) would remove. The two final columns give upper costs in trillionths after removing near pairs, first excluding and then including separated pairs. Each elementary charge is rounded upward before aggregation, and the factors $r^{18}$ are rational.

| Eight type | Ordered | Near | Separated | Other far | Without separated | All far |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 10131603456 | 1511424 | 0 | 10130092032 | 88130697 | 88130697 |
| 1 | 6731962368 | 0 | 3635419392 | 3096542976 | 52553851 | 58825508 |
| 2 | 799703040 | 0 | 0 | 799703040 | 16635488 | 16635488 |
| 3 | 73912320 | 0 | 0 | 73912320 | 1410231 | 1410231 |

The old restricted ledger (71) has only 109726686 trillionths. Even the penultimate column exceeds that allowance in sum. This tests the proposed prices only. In (73) row 0 belongs to $AO,OA$, including its near part. Use just the last column of rows 1 through 3, or $.000076871227$, for $2P_{D,T_s}^{\rm far}$.

For $T_s,T_s$ expand each second-slot orbit by all 64 translations and all paired permutations, deduplicating positive supports. Carry the indices of the free bonds through that same map. The test for compatibility needs the incident-face neighborhood of the first choice and the free bonds of the second. A second neighborhood test is redundant by symmetry of cofaciality. Check each expanded count against $64u/20$, then the ordered total against the sum of the eight squared sector sizes. Of 78370897920 ordered pairs, 4568832 are equal or one-face apart, already covered by the $JJ$ near price. The remaining 78366329088 cost at most $.000012498078$, with the factor $r^{20}$. No transposition multiplier belongs on this self block.

Thus, with superscript $\ne$ meaning **different assignments** even if the masks agree, the entire still unpriced sum in (73) is
$$
 U_0=2P_{D,T_r}^{\rm far}+2P_{T_s,T_r}^{\rm far}
    +P_{T_r,T_r}^{\rm far}+2P_{D,K}+2P_{J,K}+P_{K,K}^{\ne}.             \tag{74}
$$
It would suffice to prove
$$
 U_0\le .000149669842-.000076871227-.000012498078=.000060300537 .
$$
In particular there is no near exclusion on $D,K$ or $J,K$. The terms in (74) retain the signed centering of (72). The following estimates act only on entries of (74).

## 32. Marking repeated traversals and bounding both ends of the distance range

### 32.1 The assignment incidence estimate

For two assignments $\alpha,\beta'$ of total degrees $n,m$ let $d=\sum_e|\alpha_e-\beta'_e|$ on **positive spatial bonds**. Write $t_\alpha=\sum_{i=(\alpha,j)}w_i\pi(\psi_i^2)$ for the full uncentered second moment. By covariance Cauchy the block of (72) costs at most $t_\alpha t_{\beta'}$, including all its basis indices. In (74) there is no $d=0$. Both degrees and hence $d$ are even by the vertex parity and bipartiteness on this graph.

Let $T_j=\operatorname{Tr} B_*^j$, $z=.06565$ and define the two series
$$
 p(x)=\exp(8\sum_{j\ge4}T_jx^j/j),\qquad
 q(x)=\exp(8\sum_{j\ge8}T_jx^j/j),\qquad
 \theta=(1.336675/4)^2.
$$
Here $p(x),q(x)$ denote counting series only. By (9) and §13.3, for $n\ge12$
$$
 \sum_{|\alpha|=n}t_\alpha^2
 \le D_n=z^n[x^n](\theta p(x)+(1-\theta)q(x)).
$$
Indeed a list with a four- or six-word admits the one-trace improvement inside the same expectation, even if another string shares every bond of that word. Use $D_{10}=.000005986$ by the two ten prices of §13.3. For the nonsimple eight rows with other degrees, the argument below needs no degree-eight estimate in the charged strips. Only retained assignments are needed.

At $d=2$ two different unit changes are impossible. The changed parity edges would be two distinct edges forming an even subgraph of a simple graph. Thus one positive edge increases by two, with the reverse order also present. The lower degree runs from 10 to 36 since an $8,10$ pair of this form has equal masks. At an assignment with $k$ occupied vertices, a new edge must have both ends occupied, since a vertex carrying just one nontrivial representation gives zero. There are at least $\max(0,2k-n)$ bivalent vertices by counting ends. Both edges there have label one. Increasing either of the two gives labels three and one at the vertex and no invariant. Counting both incidences and allowing two such incidences per excluded edge excludes at least $\max(0,2k-n)$ edges.

The upper bound on edges induced by $k$ vertices is obtained by splitting along one bit:
$$
 I_0(0)=I_0(1)=0,\quad I_{a+1}(k)=
 \max_{u+v=k,\ 0\le u,v\le2^a}\{I_a(u)+I_a(v)+\min(u,v)\}.
$$
The crossing edges are a matching. Hence the number of increases is at most
$F_n=\max_{0\le k\le n}(I_6(k)-\max(0,2k-n))$.

### 32.2 A conditional gain for the first two visits

Suppose $\alpha_e=0$ and $\beta'_e=2$. For fixed complement let $y$ be any coordinate of the second assignment. Its dependence on this edge lies entirely in the index-two coefficient space. There are exactly four spatial plaquettes at the edge. Replacing them by exponentials gives a translated central law with density proportional to $\exp(2t\operatorname{Re}u)$ in unit quaternion notation, $0\le t\le4B$, $B=12223/25000$. The conditional density ratio including normalization is within $\exp(\pm8\cdot10^{-9})$ by §6. Translation preserves the coefficient space.

In the translated coordinates average $y$ under conjugation. By irreducibility the average is a multiple of $\chi_2$, with the same mean and no larger second moment in that exponential law. If that multiple is zero the mean is zero. Otherwise, using $\chi_2^2=1+\chi_2+\chi_4$ and the unary bound from §5.2,
$$
 |\mathbb E y|^2/\mathbb E|y|^2
 \le (3R_2(t))^2/(1+3R_2(t)+5R_4(t))
 \le 9(.335)^2/(1+3(.335))<.503754.
$$
Use zero cost for a zero second moment. Express variance as the infimum over constants of the squared error. The ratio of variance to second moment in the polynomial conditional law is therefore at least $e^{-16\cdot10^{-9}}$ times that in the exponential law. The resulting squared mean is at most $.504$ times the polynomial second moment. For $x$ from $\alpha$ the centered $x-\pi x$ is measurable on the complement, so
$$
 |\pi[(x-\pi x)y]|^2
 =|\pi[(x-\pi x)\mathbb E_\pi(y\mid e^c)]|^2
 \le .504\,\pi(x^2)\pi(y^2).
$$
This argument never removes a repeated link in the density. For an increase from a positive label use ordinary covariance Cauchy. Write $c_2=.504,\ c_3=c_4=1$ for these three bounds.

### 32.3 Counting the repeated bond in the same list

By Cauchy over assignment pairs in one order, followed by transposition, the price at degrees $n,n+2$ is bounded by
$$
 2\sqrt{F_nD_n\sum_{|\beta'|=n+2} t_{\beta'}^2
             \sum_{e:\beta'_e\ge2} c_{\beta'_e}^2}.                      \tag{75}
$$
The reverse multiplicity in this formula is inside the second moment sum. With the exact $g_i=i!a_i/(2r)^i$ of (9), direct rational substitution of the unshifted coefficients gives
$$
 c_i^2 g_i^2/i!\le .54(.504)^2 {i\choose2}\quad(2\le i\le4).
$$
All other bond factors in (9) are at most one. Mark an unordered pair of visits on the **same** bond, allowing either direction, different strings, the same string, and proper powers. Write $U,V$ for the series with coefficients $(B_*^j)_{e,e},(B_*^j)_{e,\bar e}$ for $j\ge1$ on one directed edge. These coefficients are independent of the chosen edge and unchanged by reversal. Let brackets with subscript $\ge8$ remove powers below eight. Put
$$
 \begin{aligned}
 p^*&=96p(272U^2+16V^2),\\
 q^*&=96q(256U_{\ge8}^2+16[U^2+V^2]_{\ge8}),\\
 D^*_\ell&=.54z^\ell[x^\ell](\theta p^*+(1-\theta)q^*).
 \end{aligned}
$$
To see the factors, give a visit to either orientation of the chosen bond a variable $y$. At $y=1$ the first derivative of $\log p$ is $16U$, by choosing the starting orientation and cancelling the cyclic denominator. The second derivative distinguishes two different positions. The positive spacings between them give $16(U^2+V^2)$ according as their orientations agree or disagree. The derivative of the exponential adds $(16U)^2$ for two different strings. Multiply by $192/2$ for the choice of positive bond and unordered pair of marks. For $\log q$ the restriction applies to the sum of the spacings on one string and to each separate string on two strings. The labelled reading argument of §5.1 leaves the same bond factorial after marking. This proves the second sum under the radical of (75) is at most $(.504)^2D^*_{n+2}$.

Consequently the whole distance-two part of (74), including both orders, costs at most
$$
 2(.504)\sum_{n=10,12,\ldots,36}\sqrt{F_n D_n D^*_{n+2}}
 \le .000013555003.                                                   \tag{76}
$$
For a control, $3n$ possible increases and $(n+2)/2$ possible removals in the unmarked degree estimate give $.000127833290$ after upper rounding already at $12,14$ together with its transpose. This exceeds the available budget. It gives no lower bound on (72).

### 32.4 Higher distances at large degrees

Use $E_h$ for an upper bound on the number of even edge sets of size $h$ in the six-cube. One bound is
$$
 E_h=\left\lfloor[x^h]\exp\left(\sum_{i\ge4}T_ix^i/(2i)\right)\right\rfloor.
$$
Every even edge set decomposes into distinct edge-disjoint simple cycles and occurs at least once. Each simple cycle contributes $2i$ readings. At $h=8,10$ take instead $66600,1247232$ from §15.2. These cover every such set because the only cycle lengths there are respectively $8$ or $4+4$, and $10$ or $4+6$.

For fixed first assignment of degree $n$ and second degree $m$, put $a=(d+m-n)/2$, $b=d-a$. If either is negative the count is zero. Of the $h$ edges with odd difference suppose $j$ decrease. The number of signed odd choices is at most $E_h\binom hj$. Take a minimum with the following bounds when indicated.

* For $j>0$ use $\binom nj\lfloor hE_h/192\rfloor$. Choose the negative subset from occupied bonds and distinguish its first edge in a fixed ordering. Edge transitivity bounds the number of masks containing that edge.
* For $j=h$ use $\binom nh$. For $h=4,j\ge2$ use $\binom nj$ because two edges of a four-cycle determine the cube square if it exists. This includes the straight periodic lines of the physical graph.

Write $u=(a-h+j)/2$ and $v=(b-j)/2$. Retain only nonnegative integers. Multiply the minimum by
$$
 \binom{n/2}v\binom{191+u}u .
$$
The remaining even decreases can be selected from at most $n/2$ disjoint pair slots within the occupied labels, using the initial slots at each edge for a canonical choice. The increases are weak compositions over 192 bonds. Dropping the upper cutoff or counting inconsistent changes here only enlarges the count. Sum over $h,j$ to obtain $M(n,m,d)$. Use the two row bounds in Cauchy on $t_\alpha t_{\beta'}$. For $n\le m$ the resulting price is
$$
 (2-1_{n=m})\sqrt{D_nD_m M(n,m,d)M(m,n,d)}.
$$
Here and in (75) the pair count is on assignments and the $t$ factors already contain the entire intertwiner spaces. Summing through 38 yields the following disjoint upper prices in trillionths.

| $d$ | Minimum smaller degree | Price |
|---|---:|---:|
| 4 | 22 | 4687402 |
| 6 | 28 | 1999086 |
| 8 | 34 | 564978 |
| 10 | 38 | 479520 |

Together with (76) this costs $.000021285989$. The same row test at $n=m=12,d=4$ without further exclusions gives $.014059471064$. Thus this test in its current form cannot cover the whole sum.

### 32.5 The opposite end, including neutral centers

For $d\ge74$, $n+m\le76$ implies $\sum_e\min(\alpha_e,\beta'_e)\le1$. If there is a common edge, the smaller label on it equals one. Use the raw fusion identity (39) before taking a norm. Each output $\gamma$ has degree $\ell=74$ or 76. For a nonzero density projection its odd-label graph is even at the vertices. With $h$ odd edges the support size is at most $(\ell+h)/2$. Bound their incidence rank below by $r_*(h)$, where
$$
 r_*(0)=0,\quad
 r_*(h)=\min_{b=4,6,\ldots,h}
   \left[r_*(h-b)+\min\{v:I_6(v)\ge b\}-1\right].
$$
An infeasible minimum is infinite. Each connected component with $b$ odd edges needs at least the stated number of vertices and contributes its vertex count minus one to the rank. Thus $R(\gamma)\le\max_h((\ell+h)/2-r_*(h))$, which gives 44 and 45 respectively. The nonshared slot choices cost at most $2^{R(\gamma)}$ by §17.3.

Disjoint inputs cost at most $r^\ell$ per such choice. For a common bond with output $k$ use the sum of
$f(i,j,k)r^{i+j-k}(.68)^{i+j-2}$ over the ordered inputs $1\le i,j\le4$, $\min(i,j)=1$. With $\ell=74$ the common bond necessarily consumes two degrees and $k=|i-j|$. The sum at fixed $k$ is at most $.226$. All 192 locations are possible in this upper bound, including $k=0$. For $\ell=76$ the output on a common bond must be $k=i+j\ge2$, so there are at most 38 locations and the sum is at most $2.1$. These estimates give one raw squared norm bound by Bessel on the union,
$$
 9.856\cdot10^{25}\max\{44.392\,2^{44}r^{74},80.8\,2^{45}r^{76}\}
 <.000002412 .
$$
The common-bond choice and the incidence splitting have already counted the two orders.

For the subtracted means apply (23) on two copies, one independent fixed-count mask in each integral defining the product of means, with $p=\rho/q$ in each slot. No bond in the raw joint integral is split. Write $L_*=186465739716$, $L^*=9.856\cdot10^{25}$ and $\omega$ for the §16.2 survival multiplier. Then
$$
 \sum_\alpha\omega_\alpha\|P_\alpha p\|_2^2\le L_*,
 \quad
 L_*^2\max_{\substack{n,m\in\{36,38\}\\n+m\ge74}}
 \frac{r^{n+m}}{\omega_{\min}(n)\omega_{\min}(m)} <10^{-12}.
$$
Here $\omega_{\min}$ is the balanced lower bound of §16.3. Restricting before the two-slot norm and using the triangle inequality costs at most $(.001554+.000001)^2=.000002418025$. This holds without a zero-mean assertion on the neutral sector. After this step $.000036596523$ remains.

### 32.6 A further finite selection in the interior

Apply this selection to (74) after deleting (76), the four rows in §32.4 and §32.5. The first test is automatic for a common nonzero cut. For the neutral sector require
$$
 L_*^2 w_\alpha w_{\beta'}\le .000000660\,\omega_\alpha\omega_{\beta'} .
$$
This holds whenever $n+m\ge60$, since the balanced lower multipliers and $r^{n+m}$ give at most $.000000659204$ over all possibilities. The test can also be used directly below 60.

For the second test let $J_0$ count the common occupied bonds of the two assignments. For **every** possible output $\gamma$ of (39) with even axis totals and vertex parity require
$$
 2^{R(\gamma)}r^\ell\sum_{j=0}^{J_0}213^j/j!
 \le .000000650\left(\frac{4\omega_\gamma}{5L_*}+\frac1{5L^*}\right).
                                                                         \tag{77}
$$
There is no truncation in the output label. For each fixed $\gamma$ that occurs, take the largest $J_0$ of any accepted pair producing it. By (40) the sum of all accepted weights for that output is bounded by the left side of (77) for this largest $J_0$. In particular no extra factor for the number of different shared counts is needed. Apply the mixture of (23) and ordinary Haar Bessel to the right side on the entire union. The raw price is at most $.000000650$. The first test and the product-space argument above pay the means. Thus this further class costs at most
$$
 (.000807+.000813)^2=.000002624400 .
$$
For a nonempty example the two degree-28 assignments of §17.4 with one shared bond have $d=54$ and pass both branches of (77) even with the balanced lower multiplier. In contrast the balanced test at $(\ell,R,J_0)=(12,1,0)$ fails.

Write $U_{\rm rem}$ for the sum of (72) on exactly the entries of (74) remaining after these deletions. These sets can equivalently be formed on the ordered universe by expanding each factor two into two transposed blocks before any deletion. The classes are disjoint in this accounting even if one of the upper bounds sums a larger set. The sufficient bound on the original ratio is now
$$
 \begin{aligned}
 U_{\rm rem}
 &\le .000060300537-.000021285989-.000002418025-.000002624400\\
 &=.000033972123.                                                     \tag{78}
 \end{aligned}
$$
There is no second credit from $\Gamma$, $a_6$, the old near prices, or the fixed-count filter. Equation (78) is **unproved**. In particular equality of cut vectors alone gives no bound on the remaining nonsimple tens or on the unequal higher assignments. The bound above is a sufficient price on the remaining sum.

### 32.7 Reproduction and proof status

Run the following from the probe directory for RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D with Node. The first two are also the dependencies of the third.

~~~text
node SimpleEightPrivateEdges.cjs
node SignedDoubleProductsAtDegreeEight.cjs
node BothOrdersAgainstTheSimpleTenCycles.cjs
node TwoMarkedVisitsAndTheOppositeWindingEnd.cjs
~~~

The final check uses the determinant recurrence of §5.1 and an independent walk recurrence from one oriented edge, checking $T_j=384 U_j$ through 76. For the exponential series it clears $2^n n!$ before rounding, floors the even-mask bound and rounds the two diagonal series upward as a positive combination. The upper square roots are obtained by integer squares, with the intermediate scale $10^{70}$. The signs and integral inequalities in §§31–32 are paper arguments. The programs check the finite counts and arithmetic. The Lean probe in this directory establishes the separate exact polynomial contraction and the equivalence to its rational sign. It does not decide the sign or prove (78).

## 33. All changes of two and four units in the retained sum

This section replaces the prices in (76), §32.4 and the $KK$ equal-assignment row in §31.3. The deletion order starts again at (74). Throughout, the side is four in each spatial direction, the coupling is $12223/25000$, all physical face factors are the unshifted Taylor polynomial through degree twelve, and the covariance is (72). No statement concerns an asymptotic volume or a range of couplings.

### 33.1 A trace bound with the assignments still identified

Use $r=.23527$. For a list $L$ of cyclically nonbacktracking words let $\alpha(L)$ be the vector of **counts** on positive bonds, with inverse traversals counted positively as visits. Put $j_v$ equal to half the incident count and let $m_i$ count the words of length $i$. Sum over ordered rooted directed words in each length class with mass
$$
 \nu(L)=\prod_i\frac{1}{(2i)^{m_i}m_i!}.
$$
Even when a word is periodic this mass is exact in the following inequality:
$$
 \frac{t_\alpha}{r^{|\alpha|}}\le
 \prod_v\frac{2^{j_v}}{(j_v+1)!}\prod_e g_{\alpha_e}
 \sum_{L:\alpha(L)=\alpha}\nu(L)\ \pi\prod_{w\in L}\chi(U_w)^2.          \tag{79}
$$
This is §5.1 before Cauchy on matchings. Indeed one can label all $\alpha_e$ visits separately at each bond in the rooted list. A matching with identity bond permutations then has all $\prod_i (2i)^{m_i}m_i!$ readings, since a rotation onto a different occurrence moves its label. Conversely the labelled list gives the pairing at each vertex. Summing the labelings removes $\prod_e\alpha_e!$ from the prefactor. This accounts for the permutation average in the trace bound. Distinct matchings giving the same assignment must be added **before squaring** (79).

For one word, call a bond private if used once there and absent from every word still to be integrated. Two private bonds off a common face cost $1.337$ for its squared trace, by §5.2 with every other variable fixed. One private bond costs $2.005$. Four private bonds on a four-word cost $1.22$ by §13.1. Otherwise one can always use 4. Replacing the word by its conditional upper price leaves the expectation of the other words in the original law, since the removed variables do not occur in them. This gives products of bounds without a claim of independent circuits. In particular a second reading of an entire circuit can force the price 4 at the first elimination. Every test uses the other factors of the conditional law in the interior integral and its normalizer.

At total degrees 8, 10 and 12 the program accumulates (79) for each multiset orbit separately. The first rooted word starts at zero. Its distinct direction words under the 48 paired permutations are counted by introducing the first unused axis with the first of its two bits, multiplying by the number of unused bits. Returning to an already introduced axis uses its actual bit. Multiply by 64 for the starting vertex, divide by $2i$ and the equal-length factorials, and include the full remaining four- and six-cycle lists. At twelve the four possibilities are $12$, $8+4$, $6+6$ and $4+4+4$. The program uses $1440\nu$ units after collecting these readings.

The translation key is the least sorted multiset in direction-major order. A minimizing translation must place an edge of lowest occupied direction at zero. Try both endpoints of each **distinct** such edge. The number of minimizers is exactly the translation stabilizer. Sum the translation orbit lengths over the distinct keys under the paired permutations. Averaging (79) over this orbit and dividing by its size bounds each member by invariance of the entire slice law. Each coordinate change transports the exterior links and their normalizer too. The cost in millionths of $r^n$ is rounded up per assignment before forming the products.

| Degree | Orbits | Assignments | Assignments used | Upper sum of $t_\alpha^2$ on those used, trillionths |
|---|---:|---:|---:|---:|
| 8 | 80 | 68760 | 27000 | 6633729 |
| 10 | 635 | 1327872 | 1327872 | 920853 |
| 12 | 10943 | 27791760 | 27791760 | 71274 |

The first row keeps just $D$ of §31.2. At eight, bivalent supports with a four-cycle are two disconnected four-cycles, and bivalent supports without one are simple eights. Seven distinct bonds characterize the removed common-edge rows $S$. The first row in this new table is used in mixed calculations only. It does not replace the empty-mask estimate on all pairs of different doubled lines or squares.

### 33.2 A full distance-four enumeration through degree twelve

In (74), if both degrees are at most ten then $d=4$ is already excluded. The parity difference is either empty or a four-cycle. In the second case a straight line changes the winding sector, while a physical face is near. The same argument applies to $d=2$ in those blocks.

Now start from an assignment of degree twelve. If the odd difference is a face, all four changes are by one. Decrease on a subset of its occupied edges of size $j=2,3,4$ and increase on the rest. The resulting degree is $16-2j$. If the odd difference is empty, remove two units twice, possibly at the same location, for degree eight. For degree twelve remove two and add two at a different bond. The endpoints of the latter must be occupied after removal. The target multiset lookup checks the full circuit list and restriction. These cases exhaust distance four. A straight Gray square along one physical axis was removed by cut mismatch only. In the self block the order arises from the choice of the first assignment. Otherwise multiply by two.

For a physical face $Q$ added to a degree-eight assignment $\alpha$ with **no common vertices**, an invariant orthonormal basis at the larger assignment is the old basis times $\chi(Q)$ by the disjoint vertex constraints. For $x_i=\sqrt{w_i}\psi_i$ on the old assignment the exact entry, with the other index $j$ on the old basis, is
$$
 r_1^2\,\pi\left[(x_i-\pi x_i)x_j\,\mathbb E_\pi(\chi(Q)\mid Q^c)\right].
$$
The second mean has dropped out by centering the first coordinate. By §6.1 the inner mean is between $.271$ and $.652$ with its actual four-link normalizer. Cauchy and summation bound the whole block by $r^4(.652)^2 t_\alpha^2$. Use the smaller of this and the original trace-product upper estimates on that same block. Of the ordered face pairs in the first two rows below, 7079424 allow this estimate. Before it, the face-only price there was 11213459 trillionths.

| Degrees, with mixed orders combined | Changes | Ordered assignments | Upper price, trillionths |
|---|---|---:|---:|
| 8,12 | even | 201600 | 97227 |
| 8,12 | face | 10368000 | 6931925 |
| 10,12 | even | 0 | 0 |
| 10,12 | face | 70591488 | 2941094 |
| 12,12 | even | 4104960 | 8368 |
| 12,12 | face | 167322624 | 396962 |
| Total | | | 10375576 |

The $d=2$ calculation from twelve removes two on each eligible bond in turn. With §32.2 on a new label two and ordinary Cauchy on all other increases, the 4623360 ordered mixed pairs cost 94637 trillionths. Neither this class nor the face class incurs another payment for the same-coordinate mean.

As an independent count in the other direction, start at every retained eight and every ten. Add all 192 faces or two even increments on any unordered pair of the 192 bonds with repetition to an eight. From a ten, try every face and every one of its occupied edges as the sole decrease, and separately try all 192 double additions. This reproduces all four mixed counts and the integer costs before the final power of $r$ and price rounding. For example $2(27000)(192)=10368000$. For the self block the two counts between distinct orbits in increasing and decreasing orbit order agree.

### 33.3 Weighted incidence counts at degrees fourteen and sixteen

For higher degrees write $D'_n$ for an upper bound on $\sum_{|\alpha|=n} t_\alpha^2$. Use the last column of §33.1 at ten and twelve. Let $b_\alpha=\sum_e\lfloor\alpha_e/2\rfloor$. For a Gray square $Q$ including lines, let $k_Q$ be its number of distinct occupied bonds. Define
$$
 A_\alpha=\sum_Q\binom{k_Q}{4}+\binom{b_\alpha}{2},\quad
 B_\alpha=\sum_Q\binom{k_Q}{3},\quad
 C_\alpha=\sum_Q\binom{k_Q}{2}.
$$
For the next two degrees use (9) separately for the weights $1,A_\alpha,B_\alpha,C_\alpha,b_\alpha$. These weights are constant on each assignment, so the inequality is preserved. The list sum for any such nonnegative function $H$ is
$$
 \sum_\alpha H(\alpha)t_\alpha^2 \le r^{2n}
 \sum_L \nu(L) H(\alpha(L))
 \prod_v\frac{2^{2j_v}(2j_v-1)!!}{((j_v+1)!)^2}
 \prod_e\frac{g_{\alpha_e}^2}{\alpha_e!}
 \left(\pi\prod_{w\in L}\chi(U_w)^2\right)^2.                            \tag{80}
$$
Here the sum on the left is at degree $n$ and all list lengths sum to $n$. Each positive label is at most $n/4$, since the spacings between successive uses of a bond in a cyclically reduced word are at least four on the cube. For opposite directions the intervening closed nonreversing segment has length at least four, and for the same direction the alternative return path has length at least three.

In (80) declare all cube squares conflicts for the two-private-edge test. Every four-word is still a physical face or line, so $1.22$ applies when all four bonds are private. Process the words in reverse list order. These upper prices transport through **every** permutation of the six bit directions. Only the upper bounds are transported under the larger group. The physical laws need not be invariant under interchanging one bit of an axis with one bit of another. In particular one can transport a chosen pair of private links since absence of a common cube square implies absence of a common physical plaquette in all these images.

The enumerated length lists at fourteen are $(14),(10,4),(8,6),(6,4,4)$. At sixteen they are $(16),(12,4),(10,6),(8,8),(8,4,4),(6,6,4),(4,4,4,4)$. A first occurrence after $k$ distinct directions has $6-k$ choices. The first word receives the full $64/(2i)$ factor after this reduction. For the second eight the program uses all translated directed readings divided by 16, retaining repeated words. Sorted remaining square lists receive the corresponding permutation multiplicity. This realizes $\nu$ in units of $1/80640$. As a check independent of the list generation, the total reading mass must equal
$$
 [x^n]\exp\left(\sum_{j\ge4}T_jx^j/(2j)\right).
$$
The program checks this recurrence without flooring for $n=8,10,12,14,16$. The total numerators at 14 and 16 are 69707022336000 and 1641283310822400.

| Degree | $D'_n$ | $A$ weighted | $B$ weighted | $C$ weighted | $b$ weighted |
|---|---:|---:|---:|---:|---:|
| 14 | 6562 | 7840 | 42712 | 141602 | 2364 |
| 16 | 526 | 736 | 3952 | 13368 | 247 |

These are upper bounds in trillionths. The calculation retains the finer upward rounding at $10^{-70}$ before taking square roots.

### 33.4 Eliminating a word with a possible repeated visit

For $n\ge18$ use a length recurrence without a list cutoff inside the degree. In (80) absorb the vertex and bond factors into $z^n$ as in §5.1. Append a word of length $i$ to a list of length $u$. Integrate the appended word first. Let $Y$ be the number of its positions whose bond is repeated within the word or belongs to the previous list. Put $b_4=1.22$ and $b_i=1.337$ for $i\ge6$. The **square** of the conditional price from §33.1 is at most
$$
 b_i^2+(16-b_i^2)Y/i.                                                 \tag{81}
$$
Indeed at $Y=i$ use 4. With at least one private bond use $2.005$ unless the smaller price applies. When $i=4$ and $Y>0$ the right side is at least $1.22^2+(16-1.22^2)/4>2.005^2$. For $i\ge6$ any five private bonds include a noncofacial pair by §5.2. With at most four private bonds one has $Y/i\ge1/3$, enough for $2.005^2$.

Let $N_i=T_i/(2i)$ be the reading mass and
$$
 M_i=96[x^i](U^2+V^2)
$$
the mass of pairs of marks on the same bond in a **single** string. This is the second derivative of the exponent with coefficient $1/(2i)$, so it is the same-string term of §32.3 divided by 16. Every repeated position is counted at least once by twice the number of such marks. Each position in the appended word is uniformly distributed over 192 positive edges in the reading count by cube symmetries. At most $u$ of them occur in the earlier list. Thus the total $Y$ mass is at most $\min(iN_i,2M_i+iuN_i/192)$ for every earlier list. This is a counting argument on readings, with no independence between Wilson variables.

For each nondecreasing list of lengths summing to $n$, multiply the factors
$$
 \frac{z^i}{k}\left[b_i^2N_i+
 (16-b_i^2)\min(N_i,2M_i/i+uN_i/192)\right],                           \tag{82}
$$
where $k$ counts occurrences of length $i$ up to and including this word. Sum the products to obtain $D'_n$. The factor $1/k$ gives precisely the equal-length factorial. Starting with the last word, the uniformity in the earlier list justifies each summation. This includes shared paths, coincident circuits, and repeats internal to a word. In particular the $KK$ equal-assignment block in §31.3 can be priced by
$$
             \sum_{n=12,14,\ldots,38}D'_n\le .000000079557 .             \tag{83}
$$
All basis cross terms of an equal assignment enter its trace square. This replaces $.000013319$ once. The rest of that table is unchanged.

### 33.5 Applying the two incidence bounds before taking a square root

If $L_{n,m}(\alpha)$ bounds the number of second assignments at degree $m$ for a fixed first assignment at $n$, then the ordered price for $n\le m$ including transposes is at most
$$
 (2-1_{n=m})\sqrt{
 \left(\sum_{|\alpha|=n} L_{n,m}(\alpha)t_\alpha^2\right)
 \left(\sum_{|\beta'|=m} L_{m,n}(\beta')t_{\beta'}^2\right)} .
$$
This is Cauchy on the actual list of pairs. The bounds below may count inadmissible pairs, but each retained pair must occur on both sides.

For $d=2$ above the $10,12$ calculation use $F_n$ of §32.1 in the increasing direction and $b_{\beta'}$ in reverse. For $d=4$ above §33.2 take the following row bounds, where $n$ is the degree of the fixed assignment, including when it is larger.

| Other degree | Bound |
|---|---:|
| $n-4$ | $A_\alpha$ |
| $n-2$ | $B_\alpha$ |
| $n$ | $C_\alpha+F_n b_\alpha$ |
| $n+2$ | $4n$ |
| $n+4$ | $192+\binom{I_6(n)+1}{2}+2\binom n2$ |

For a single-face change the number of decreases is fixed by the other degree. With one decrease there are four physical faces per occupied bond. With two, three or four decreases the count includes all Gray squares. For the even changes, two removals use two distinct pair slots, possibly on the same bond. At equal degree there is one removal and one increase. The removed bond has multiplicity at least two and so neither endpoint was bivalent. The original bivalent exclusions for the increased bond still apply, and an originally absent vertex cannot be introduced by a single increase. This proves the $F_n b_\alpha$ bound.

For two added pairs, if both lie within the old occupied vertices there are at most $\binom{I_6(n)+1}{2}$ choices including repetition. Otherwise a new vertex needs two **different** incident edges. A single incident edge of label four is insufficient. With two new edges the only possibility is a path between two different old vertices through one new vertex. Any two different cube vertices have at most two common neighbors. This accounts for the last term. For $n\ge18$ use $b_\alpha\le n/2$, $A_\alpha\le n+\binom{n/2}{2}$, $B_\alpha\le4n$, $C_\alpha\le6n$ for the **physical** face counts in the respective estimates. More precisely restrict the square sums defining $A,B,C$ to physical squares in this step. Then $\sum_Q k_Q\le4n$ and $k_Q\le4$. The larger Gray sums in §33.3 were used only for the two degrees tabulated there.

The upper price at $d=2$ is $94637+110819=205456$ trillionths. At $d=4$ it is $10375576+6496311=16871887$ trillionths. These cover the whole of both distances within (74). For the larger strips apply the §32.4 row count with (82) to obtain

| Distance | Minimum smaller degree | Price in trillionths |
|---|---:|---:|
| 6 | 24 | 679829 |
| 8 | 28 | 843556 |
| 10 | 32 | 1029834 |
| 12 | 36 | 1082598 |

### 33.6 Complete accounting for this selection

Start with (74), using (83) instead of the $KK$ diagonal price. Remove first distances two and four, then the four strips of §33.5, then $d\ge74$ by §32.5, then the two tests of §32.6 on the remainder. Denote the sum of the entries still present by $U_*$. All costs and the single unknown in the $O'$ square are in the following table. The $S$ estimate and the $AO$ mixed estimate remain outside this square as in (73).

| Part | Trillionths |
|---|---:|
| §31.3 near table with its $S$ restriction and without the old $KK$ price | 47941413 |
| $KK$ equal assignments (83) | 79557 |
| Other $DD$ | 266841909 |
| $D,T_s$ far with transpose | 76871227 |
| $T_s,T_s$ far | 12498078 |
| All remaining $d=2$ | 205456 |
| All remaining $d=4$ | 16871887 |
| Four longer strips | 3635817 |
| $d\ge74$ | 2418025 |
| Selected by §32.6 after these removals | 2624400 |
| **Available for $U_*$** | **47784395** |
| Total | 477772164 |

The total is $10^{12}(.021858)^2$. Thus the remaining sufficient inequality is
$$
                 U_*\le .000047784395 .                               \tag{84}
$$
It concerns only $6\le d\le72$, with the stated deletions. The larger allowance than (78) comes from repricing entries, including the diagonal, while removing more pairs. Neither (78) nor (71) is added to this table. The $7/10$ reserve and the exact numerator and denominator in (48) are unchanged.

For reproduction run **node FourUnitsOfChangeAndTheWilsonMomentsOfLongerLists.cjs** in the same directory as §32.7. This also loads the marked-visit calculation. The reverse mixed check compares counts and costs before final rounding. The independent reading checks compare exact integers, and the two final assertions use the entire right-hand side of the table. This is a paper bound with arithmetic checks. The further inequality (84) and hence the requested sign by this method remain open.

## 34. Private readings of a six-change pair and a failure of that method at distance eighteen

### 34.1 Averaging the signed coordinates before the trace estimate

Fix a pair in (84) with both degrees at most ten and distance six. Write $F,H$ for sets of positive bonds, each read once by its own assignment and absent from the other. Require that no physical face contain two distinct bonds of $F\cup H$. Let $P_F$ be conditional expectation given all bonds outside $F$ in $\pi$ and likewise for $P_H$. If $x,y$ are weighted coordinates of the first and second assignments, the exact signed identity is
$$
 \pi(xy)-\pi x\,\pi y
 =\pi[(P_Fx-\pi x)(P_Hy-\pi y)] .                                     \tag{85}
$$
Indeed, conditional on the common exterior $Z$, the factors of the density involving a selected bond $e$ are exactly its four incident face polynomials. Write their product as $b_e(Z,u)$ and $z_e(Z)=\int b_e(Z,u)\,du$. With $\rho_0$ the product on the other faces, the marginal is
$$
     q^{-1}\rho_0(Z)\prod_{e\in F\cup H}z_e(Z)\,dZ .
$$
The two inner integrals on the right of (85) use the products of $b_e/z_e$ on their own sets under probability Haar. The product on the opposite set integrates to one. Thus even if some of the remaining links are shared, there is just one exterior and its true normalizers. Inverse readings use the conjugate quaternion. This calculation preserves both orders and does not assert a zero mean on an even winding.

Set $t_\alpha(F)=\sum_{i\in\alpha}\pi|P_F(\sqrt{w_i}\psi_i)|^2$. Cauchy after (85) costs $t_\alpha(F)t_{\beta'}(H)$ for that block. To compute a uniform upper price for the first factor, take both copies of the fixed-assignment feature kernel in the conditional square, keeping their exterior equal. The pairing and permutation calculation of §5.1 now uses the two conditional averages of each trace product. Each permutation term involving different lists costs at most the average of their two squares by $2ab\le a^2+b^2$ with the sign included. Relabelling the strand ends permutes the matching sum, so this gives
$$
 \frac{t_\alpha(F)}{r^n}\le
 \prod_v\frac{2^{j_v}}{(j_v+1)!}
 \prod_e\frac{g_{\alpha_e}}{\alpha_e!}
 \sum_{P}\pi\left|P_F\left(\prod_{w\in P}\chi(U_w)\right)\right|^2 .       \tag{86}
$$
A second way to see the same bound is Jensen on each permutation average after applying the linear map $P_F$. The sum is over pairings of the **labelled ends** at each vertex. No ends on the same physical bond pair at a vertex, by symmetrization. Connecting along each labelled occurrence and following its matched ends gives cycles. It is enough for this upper price to record the multiset on each cycle, since the estimates below hold for every order and orientation. This counts the intertwiners via the kernel, without assuming independent basis coordinates at a vertex.

For each matching replace the selected fundamental links by their conditional quaternion means. This is exact since they are singletons. Keep their lengths outside the traces and insert their unit directions, arbitrary at length zero. In each word reserve the largest subset of its globally singleton links no two cofacial and none equal or cofacial to any selected link of this slot. These reserved links occur in no other word and cannot alter any selected mean or its normalizer. Conditioning on them in the unaltered law gives the factor $1+3(.335)^a$ for $a$ reserved links by the index-two formula, with 4 at zero. They may be integrated word by word since the price at each removal is independent of all other words. The remaining product of squared mean lengths costs at most $D(F)+10^{-6}$ by the opposite-link calculation and recurrence for $D(F)$ in §22. At most six bonds are selected, with at most 24 unaries. Each mean vector changes by at most $e^{8\cdot10^{-9}}-1$ on switching its conditional law. All lengths are at most one, so telescoping the product of their squares costs at most $12(e^{8\cdot10^{-9}}-1)<10^{-6}$. The exterior law remains the polynomial law. Use (79) unchanged for an empty selection.

### 34.2 Counts at distance six

For these degrees the terms still present are the far $D,T_r$ block with transpose and the far ten self block with at least one nonsimple slot. Their odd changes cannot be empty or one physical face. A line changes the cut. Thus all six changes are single unit changes on one neutral simple six-cycle, since every even subgraph of size six on this cube is such a cycle before the cut test. Loop over all 1408 neutral supports and choose $(6+n-m)/2$ of their occupied edges to decrease. Increase on all the other edges and look up the full multiset in §33.1. For each resulting pair minimize the product in (86) over compatible choices **for the entire pair of assignments**. There is no selection per individual signed term of an entry. Both empty selections are allowed. Fees are rounded up in millionths of $r^n$ before multiplication.

| Ordered block | Assignment pairs | Price in trillionths |
|---|---:|---:|
| $D,T_r$ | 887808 | 3023470 |
| $T_r,D$ | 887808 | 3023470 |
| Ten self, at least one nonsimple | 13625856 | 3493982 |
| Together with one rounding on the two mixed orders | 15401472 | 9540921 |

The calculation checks agreement of the first two counts and costs before rounding and checks the cancellation of the difference of the two orders across distinct ten orbits. Both directions of the self block are generated already. These pairs stayed in the residual after the test (77), because choosing the minimum label in every fusion gives a degree-six output with even axis totals and vertex parity. Even $r^6$ alone exceeds the right side there.

### 34.3 A lower bound on the private-link price and its replacement

Take an unordered pair of elementary squares $X,Y$ in the first assignment, and an elementary square $Z$ and the boundary $L$ of a planar $1$ by $2$ rectangle in the second. Require that any two of these four objects have disjoint vertex sets and no physical face meeting links of both. There is one coordinate in each slot, $\chi(X)\chi(Y)$ and $\chi(Z)\chi(L)$. All cuts are zero. These pairs have $d=18$ and are in (84). Their only fusion has degree 18 and $r^{18}$ alone exceeds the right side of (77).

There are 384 different such rectangular supports before the separation restrictions, by choosing basepoint, long direction and a different short direction. The program constructs them on the positive periodic graph and checks for duplicates. Fix the first square and count the ordered remaining squares and the rectangle with the six separation tests. Multiply by 192, since the division by two for $\{X,Y\}$ cancels transposition. Equivalently fix the rectangle, choose the first two squares unordered, choose the other square and multiply by $2(384)$. Both counts give 92238336 ordered pairs. The two components of the second assignment are distinguished by their lengths.

For a negative control apply the **specified numerical prices** of §§33.1 and 34.1 to this family. At most one link per square can be selected. A square with a selection has no reserved edge and costs 4 before its mean-length factor. Without a selection its reserved count is one and the factor is at least 2. In the rectangle at most one edge of each of the two face triples is selectable. Selecting on both triples leaves no reserved link, and selecting on one leaves at most one. The recurrence charges at least $.270(.317)^{k-1}$ for $k>0$ selections. The prefactor $g_1^n$ is greater than $.9997$ through degree ten. All vertex and factorial factors in (86) equal one before that prefactor.

In particular the first slot's two possible positive selection counts cost at least $.9997(.270)(4)(2)$ and $.9997(.270)(.317)(16)$ in units of $r^8$. Both exceed $1.36$. For the second slot a single selection costs at least $.9997(.270)(1)(4)$ if on the square, or $.9997(.270)(2)(2)$ if on the rectangle. Two cost at least $.9997(.270)(.317)(8)$, and three at least $.9997(.270)(.317)^2(16)$. All exceed $.43$. With no selection the §33.1 prices are $1.22^2 g_1^8$ and $1.22(1.337)g_1^{10}$ before rounding. Thus this particular majorant alone spends **more than** $.000263097528$ on this family. This is a failure of the numerical majorant, not a measured covariance or a lower bound on the actual Wilson charge.

Instead condition jointly on the complement of all four objects. Each rectangle is the union of two open three-link paths. The program checks the two completing faces, their single common chord, and the absence of any physical face coupling one free path to the other. Hold that chord in the exterior. It is disjoint from the **links** of all three squares by the vertex test. Orient one path from one end of the chord to the other, with the other path returning to the starting point. Complete each path with the chord or inverse chord. The adjacent completions cancel in the product. The two completed means have scalar parts bounded in magnitude by $.806/2=.403$ and imaginary parts of length at most $.26$ by §6.1. Inverting a path changes the sign of the imaginary part and preserves these bounds. The exact trace of the product of the conditional means thus has magnitude at most $2(.403^2+.26^2)$.

More explicitly, for each of the three squares and each of the two paths, let $b_C(W,u_C)$ be the product of **all** factors meeting its free links, including its central or completing face exactly once. Write $z_C(W)=\int b_C\,du_C$. No factor belongs to two groups. The common marginal is $q^{-1}\rho_0(W)\prod_C z_C(W)\,dW$. On that marginal let $m_X,m_Y,m_Z$ be the scalar trace means of the complete squares, and $m_L$ the trace of the ordered product just described. Every local integral uses $b_C/z_C$. Conditional independence gives the original covariance exactly as
$$
 \mathbb E[m_Xm_Ym_Zm_L]-\mathbb E[m_Xm_Y]\mathbb E[m_Zm_L].
$$
No independence is imposed on the five mean fields on the marginal. Each square mean has absolute value at most $.652$ and variance at most $.0084$ by (27), since the other integrations do not change its law. Subtract the constant $(\mathbb E m_X)(\mathbb E m_Y)$ and use the two-term product difference. This gives
$$
 \operatorname{Var}(m_Xm_Y)\le (2\cdot.652)^2(.0084),\qquad
 \operatorname{Var}(m_Zm_L)\le [.652\cdot2(.403^2+.26^2)]^2 .
$$
Their product is below $.0013$. Thus the entire true contribution is at most
$$
       92238336\, r^{18}(.0013)<.000000584862 .
$$
This replaces the failed price. It is disjoint from the six-change class and has never been paid by the simple-ten charge.

### 34.4 Residual on the original four-period denominator

Use **node SixChangesAndTheThreeSquaresWithOneRectangle.cjs** in the probe directory. It imports the preceding calculation, checks the two counts of the rectangle family, and computes the prices and remaining allowance by integer arithmetic. The starting point is (84). Delete §34.2 and then the family in §34.3. The remaining sufficient estimate, still on the entries of (72), is
$$
 U_{**}\le .000047784395-.000009540921-.000000584862
          =.000037658612 .                                           \tag{87}
$$
The table in §33.6 is unchanged except that its last allowance is divided into these two new costs and (87). The full signed cross terms, the $S$ and $AO$ estimates and the $a_6$ comparison in (73) retain exactly their previous coefficients. What is missing includes the other low pairs with $d\ge8$, the six-change pairs involving $K$ below the strip, and the other unequal higher pairs passing the preceding exclusions. Neither the arithmetic checks nor the kernel equivalence of the rational sign decides (87).

## 35. The whole six-by-six universe and the conditional product sums

### 35.1 Restoring the zeros in §12.3

For the degree-six self block of (72) the index universe is **all** $2560^2=6553600$ ordered pairs of supports. Each single index consists of six distinct positive bonds of label one. To see exhaustion, a nonzero matched list at six has one cyclically nonreversing six-word. A repeated vertex would split it into closed segments, neither of length two by nonreversal, and each of length at least four by bipartiteness. Thus the cycle is simple. At each vertex the two fundamental indices contract uniquely. The fundamental trace has product-Haar squared norm one by integrating a private edge. Cyclic re-rooting and reversing the whole word preserve its trace. Hence the twelve directed rooted readings give one coordinate. Its multiplier is $r_1^3$, where $r_1$ is the normalized fundamental eigenvalue of the original face polynomial. The exact charge per ordered pair is
$$
 r_1^{12}\big(\pi[\chi(X)\chi(Y)]-\pi\chi(X)\,\pi\chi(Y)\big)^2 .
$$
Here the shorthand $\chi(X)$ reads the cycle holonomy on the common configuration. The exponents do not change if the two cycles share edges.

For each axis $i$ mark the positive bonds from coordinate 3 to coordinate 0. A negative traversal reads the inverse of the **same** marked bond and has the same sign under multiplication by $-1$. For a pattern $\alpha$ the exponent of that sign is $\sum_{e\ {\rm marked}}\alpha_e$. Thus repetitions add with multiplicity, including across slots. The parity vector $w$ of a closed fundamental word also equals the displacement of a lift divided by four, reduced modulo two. Six steps cannot support two odd winding axes. The four sector sizes indexed by $0,e_1,e_2,e_3$ are $1408,384,384,384$.

Here is the full ordered count, including the omitted zero columns, computed directly on the periodic lattice and checked against the Gray supports in the previous calculations.

| Common positive bonds | Equal sector | Neutral versus winding, both orders | Different winding axes, both orders |
|---:|---:|---:|---:|
| 0 | 2072832 | 2755584 | 774144 |
| 1 | 246528 | 382464 | 96768 |
| 2 | 80640 | 93696 | 13824 |
| 3 | 16128 | 10752 | 0 |
| 4 | 6144 | 1536 | 0 |
| 5 | 0 | 0 | 0 |
| 6 | 2560 | 0 | 0 |
| Total | 2424832 | 3244032 | 884736 |

The last two totals are $2(1408)(3)(384)$ and $3(2)(384)^2$. They sum to 4128768. In particular the 1536 pairs in the middle column at four shared bonds cannot be added to the 6144 exchanges of §6. Nor is there a second copy of the 6144 for reversal.

### 35.2 The sign in the temporal trace

Use $J_i$ for the flip on a single spatial slice. Every spatial face reads the cut zero or twice. Centrality and $(-1)^{-1}=-1$ preserve its ordered holonomy. Product Haar is invariant, so $q$ and the normalized spatial factor $\pi$ are unchanged. In spin label $j$ the central element acts by $(-1)^j$ on either orientation, by the symmetric-power construction or the character recurrence. Vertex projection commutes with this scalar, including for a repeated link. For the feature $\Psi_\alpha$ in any column of a given assignment this gives
$$
 \Psi_\alpha(J_i V)=(-1)^{w_i(\alpha)}\Psi_\alpha(V),\qquad
 G_{\alpha\beta}=(-1)^{w_i(\alpha)+w_i(\beta)}G_{\alpha\beta}.
$$
The same transformation acts on $v_\alpha=\pi\Psi_\alpha$. Thus if the two exponents differ, $G_{\alpha\beta}=v_\alpha v_\beta=C_{\alpha\beta}=0$. This is a change of variables in the interacting integral with its density intact. In particular it does not kill a mean of even charge or a joint term of two equal odd charges.

For the actual coupled periodic box, the flip of this spatial cut **at every time** also preserves the temporal faces. Each time-space face has two corresponding spatial edges on consecutive slices. The physical check finds all 768 and 1536 faces preserved at period two and four respectively. Applying the three cut tests at time zero alone finds 96 faces in each box changing under at least one of those tests. One may not independently flip a single slice in the unexpanded temporal density.

The reason the slice calculation applies is the exact finite kernel expansion in (48). With time ordered cyclically, a particular term before integration is
$$
 (v_0 q)^p
 \prod_{a=0}^{p-1}\pi(dV_a)
 \prod_{a=0}^{p-1}\Psi_{i_a}(V_a)\Psi_{i_a}(V_{a+1}),\qquad p=2,4 .
$$
Both temporal bonds at period two are included. After grouping by slice, integration supplies $\prod_a G_{i_{a-1},i_a}$. One incident pair in different sectors forces this term to vanish. The period-four trace therefore also has only single-sector cycles. This same conclusion follows for the centered matrix, or through (56) with one $R^{-1}$ and its own denominator. The sign argument is at an incident pair, not a global sign test on a squared integrand.

More explicitly write $h_w=\operatorname{Tr}G_w^2$ and $d_w=\operatorname{Tr}G_w^4$ on the full weight spaces of each parity vector. Other degrees can have more than one odd axis. Then
$$
 \frac{T F_{12}-H_{12}^2}{(v_0q)^4}
 =T\sum_w d_w-\sum_w h_w^2-2\sum_{w<w'}h_wh_{w'} .                    \tag{88}
$$
The products of **two separate** period-two traces in different sectors remain. Formula (49) compares $\sum_w h_w$ to $c\sqrt{\sum_w d_w}$ before squaring, so all those products are retained. The 4128768 zeros in §35.1 are entries of a single block of (72). They do not permit removing cross products in (88).

The Lean probe [RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D](Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1756) defines cutCount on the physical $3\to0$ edges. Its cut_density and cut_read prove the two transformation rules for the density and the projected readings. Its odd_cut_mean, unequal_cut_product and [unequal_cut_centered](Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2136) prove the integral zeros with hypotheses of odd single or summed cut count. In the last two the patterns have labels in Fin 13, the two input functions are arbitrary, and the sole parity hypothesis is Odd of the sum on the chosen axis. The direct cycle identification, counts and application to (88) here are paper calculations.

### 35.3 Complete components, free variables and two covariance terms

In (74) consider only assignments with all labels zero or one whose nonempty support components are simple four- or six-cycles. Require that **every** two components across both slots have disjoint vertex sets and that no spatial face meet bonds from both. Thus every component has one normalized coordinate and the coordinate of the entire assignment is their product. There is no competing decomposition of a connected component into pairings. Require at least two components in each slot, equal cuts and at least one slot of degree ten or above. Repeated labels, coincident circuits, junctions, shared paths, and a face joining different components fail this test. Those entries remain wherever the earlier partition put them. No restriction is imposed on repetitions in the interacting density.

For the detailed conditional calculation write $A=\prod_{X\in a}\chi(X)$ and $B'=\prod_{Y\in b}\chi(Y)$ without the positive eigenvalue factors. First free **every** edge in these components and hold all other positive spatial bonds, including chords, in $\mathcal G$. Let $W$ denote the held configuration. Write $b_X$ for the product of all incident face factors for component $X$, $z_X=\int b_X\,du_X$ for its normalizer and $m_X=\int\chi(X)b_X\,du_X/z_X$. Each $du_X$ is product probability Haar on that component's free edges. Every $z_X$ is positive. A face meeting two free edges of $X$ occurs once. The exterior probability law is
$$
 d\nu(W)=\rho_0(W)\prod_{X\in a\sqcup b} z_X(W)\,dW/q
$$
with $\rho_0$ exactly the remaining faces. The conditional law is $\prod_X b_X\,du_X/z_X$. Hence for $M_a=\prod_{X\in a}m_X$ and $M_b=\prod_{Y\in b}m_Y$,
$$
\begin{aligned}
 \pi(AB')-\pi(A)\pi(B')
 &=\int[\mathbb E_\pi(AB'\mid\mathcal G)-M_aM_b]\,d\nu\\
 &\quad+\int M_aM_b\,d\nu-\int M_a\,d\nu\int M_b\,d\nu\\
 &=0+\operatorname{Cov}_\nu(M_a,M_b).                                \tag{89}
\end{aligned}
$$
The first integrand vanishes by the disjoint incidence condition. No such argument removes the second line. Its square is multiplied by $r_1^{n+m}$ for the two total degrees. In §34.1 the identical two-term calculation applies to $F,H$ instead, with $\mathcal G$ their joint complement. If there is a face coupling proposed groups belonging to different slots, (89)'s first line requires its own proof. We do not apply the zero in that case.

The following table gives the **inner** choices used to bound the complete $m_X$. At this inner step the complement consists of $W$, all other component links and every still unselected link of this component. A subsequent conditional expectation onto $\mathcal G$ restores the complete integral. It contracts centered and raw $L^2$ norms and the supremum. In particular the true exterior law remains in the estimates from (27) and (30).

| Class | Number | Free groups at the inner step | Held within the six | Shortenings |
|---|---:|---|---|---|
| Square | 192 | all four together, including the square face | none | none |
| Line | 48 | four singletons | none | none |
| Planar six | 384 | two independent triples with one common held chord | none | both squares |
| Bent six | 768 | one face triple and a singleton on no face of that triple | two links | one square |
| Skew six | 256 | three mutually noncofacial singletons | three links | none |
| Winding six with a face triple | 768 | one triple and a compatible singleton for the variance, four singletons separately for the supremum | two links in either test | one line in the variance |
| Winding six without a face triple | 384 | four mutually noncofacial singletons | two links | none |

The last two rows are six-cycles, not the four-edge lines. The tests on one row can use different projections because each bounds the same complete mean after the tower step. Four singletons and a triple are never simultaneously declared free on a six. The enumeration checks the numbers of three-edge faces, the common chord when there are two, and the shortened support and its cut in every case. For a bent six each triple has only one compatible edge in the other triple. A factorization into two triples would be incorrect.

### 35.4 Signed shortenings with all the other factors retained

Let $c_0'=f/2$ as in (30), so $0<c_0'<.236$. For the chosen triples of a six $Y$ let
$$
 S_Y=\sum_{X\in\mathcal B_Y}\mathbb E_\pi[\chi(X)\mid\mathcal G],
 \qquad d_Y=\mathbb E_\pi[D_Y\mid\mathcal G].
$$
The chord of every shortened loop is still held. Reversing a path inverts its holonomy. Base the two planar triples at the endpoints of their cancelling chord as in §34.3. With $\epsilon_Y=1$ on the planar row and zero otherwise, the precise identity is
$$
 m_Y=(d_Y+2\epsilon_Y(c_0')^2)+c_0'S_Y-2\epsilon_Y(c_0')^2.             \tag{90}
$$
For two triples with exact polynomial conditional quaternion means written as $c_0'1+e_1,c_0'1+e_2$, the first parenthesis is $\chi(e_1e_2)$ using the linear extension of trace. Indeed the two completed traces in $S_Y$ contribute $4(c_0')^2$ after multiplication by $c_0'$, while the product has constant term $2(c_0')^2$. The negative scalar in (90) must stay when multiplying by a nonconstant factor. For one triple the residual before projection is the error times the remaining transport in order. The compatible singleton occurs once and its true conditional mean is used there. For no triple use just $m_Y$.

For clarity let $Z_{a,\lambda}$ be the product of all unshortened component means and the factors selected in (90) on all shortened sixes. On each such six choose one of $d_Y+2\epsilon_Y(c_0')^2,S_Y,1$, with coefficients $1,c_0',-2\epsilon_Y(c_0')^2$. Let $c_\lambda$ be the product of those coefficients. In particular a two-component slot $Z,Y$ with planar $Y$ has the three factors $m_Z(d_Y+2(c_0')^2),m_Z S_Y,m_Z$ with these signed coefficients. Then the charge of one ordered pair is exactly
$$
 r_1^{n+m}
 \left(\sum_{\lambda,\tau}c_\lambda c_\tau
 \left[\nu(Z_{a,\lambda}Z_{b,\tau})-\nu(Z_{a,\lambda})\nu(Z_{b,\tau})\right]\right)^2.       \tag{91}
$$
The square is outside the double sum. In particular a pair of planar factors carries all nine terms before squaring. The shortened-shortened term here has positive coefficient $(c_0')^2$ from choosing the shortening in both slots of (90). Equivalently one can keep the two original operands in the single corrections, in which case the double correction has the minus sign in (31). These are two expansions of the same quantity. We use (90) only to estimate the full means before applying covariance Cauchy in (89). No separate entry for a shorter assignment or second charge from (31) is added.

### 35.5 Bounds on the means of complete components

The three bounds in this table, in thousandths, are on $\|m_X\|_\infty,|\nu m_X|,\operatorname{sd}_\nu m_X$ respectively. Denote them in unscaled units by $M_X,u_X,s_X$.

| Component | Supremum | Absolute mean | Standard deviation |
|---|---:|---:|---:|
| Square | 652 | 570 | 92 |
| Line | 364 | 0 | 178 |
| Planar six | 461 | 277 | 165 |
| Bent six | 627 | 313 | 229 |
| Skew six | 558 | 558 | 444 |
| Winding six with triple | 364 | 0 | 253 |
| Winding six without triple | 364 | 0 | 290 |

The first two rows use (10), (27), the complete conditional bounds of §6.1 and $2(.653)^4$. The two zero means on sixes use cut charge on the full integral. For a planar six the supremum is that of §34.3. The absolute mean costs at most $2(.236)^2+4(.236)(.136001)+2(.136001)^2<.277$ by expanding the completed product and using Cauchy on the two error fields. The actual triple errors differ from the exponential-unary calculation by less than $10^{-6}$ in norm by §6.1. The standard deviation is at most $.063+2(.236)(.215)<.165$ by (27), (30) and (90). Each shortened square is being integrated over its own three links, with chord held.

With one triple and one singleton the supremum is at most $2\sqrt{.403^2+.26^2}(.653)<.627$. The raw $L^2$ norm of the projected error is bounded by $2(.136001)(.653)<.178$. For the bent row this gives mean at most $.178+.236(.57)<.313$ and standard deviation at most $.178+.236(.215)<.229$. For a shortened line use $.178+.236(.316)<.253$ on the standard deviation. The winding supremum uses four singletons. The remaining singleton estimates are $2(.653)^3<.558$ and the first row of the table in §12.1. The cuts and the true normalizer stay fixed when averaging each error.

Let $B_{ij}$ denote an upper standard deviation for a product of two complete means. Use
$$
 \operatorname{sd}(XY)\le \|X\|_\infty\operatorname{sd}(Y)+|\nu Y|\operatorname{sd}(X),
 \qquad
 \operatorname{sd}(XY)\le \|X\|_\infty\|Y\|_2.
$$
Both follow by subtracting a constant before the $L^2$ bound. No independence of $X,Y$ is needed. The following prices in thousandths cover the two-component slots.

| First component | Square | Line | Planar six | Bent six | Skew six | Winding with triple | Winding without |
|---|---:|---:|---:|---:|---:|---:|---:|
| Square | 113 | 117 | 136 | 179 | 290 | 166 | 190 |
| Line | 117 | 65 | 83 | 112 | 100 | 65 | 65 |

For example the planar mixed entry uses $.652(.165)+.277(.092)<.136$, the skew mixed entry uses $.652(.444)<.290$ with the **raw** projected norm from the singletons, and every line times six entry may use $.178 M_Y$. For two sixes use the smaller of the two displayed prices in both orders with $\ell_i=\min(M_i,\lceil1000\sqrt{s_i^2+u_i^2}\rceil/1000)$ replacing $\|X_i\|_2$.

### 35.6 The weighted rectangle subset

The two types of non-$K$ pairs here are $D,T_r$ with transpose and $T_r,T_r$. In these rows $D$ consists of two separated four-cycles and $T_r$ of a separated four- and six-cycle. For a fixed representative six, enumerate all possible other objects with the pairwise separation test and matching total cut. The sizes of the five six-orbits are verified by constructing their full distinct images under all paired permutations and bit flips. Count both orders of the two four-cycles within $D$ and use that factor of two for transposing the slots. The $T_r,T_r$ enumeration already orders the slots. The counts between each two different types agree with their reverse. These give respectively 491006976 and 2162834688 ordered assignments. They have $d=18,20$ and survive the earlier fusion test because $r^{20}$ exceeds the threshold in (77) even with $\omega_\gamma=1$.

The former §34.3 set is **exactly** the cell with two squares in $D$, a square in $T_r$ and a planar six. The program generates all 384 rectangles independently as direct physical paths $(+i,+i,+j,-i,-i,-j)$ and checks membership in both directions against the planar classification on all 2560 supports. There is just one coordinate in each of these two slots. The same six pairwise separation tests apply. All cuts vanish. Thus the map from §34.3 to this cell is the identity on the unordered two squares, the third square, the rectangular support and the choice of slot order. Reversals introduce no multiplicity. The exact charge in **either** formulation is
$$
 \sum_{\mathrm{cell}}r_1^{18}\operatorname{Cov}_\nu(m_Xm_Y,m_Zm_L)^2 .
$$
This also proves equality after weighting, including the exterior normalization. The old upper price per pair was $.0013 r^{18}$. The replacement is $.113^2(.136)^2 r^{18}$, using the **same** $r=.23527$ as an upper bound on $r_1$. These prices over the 92238336 ordered pairs round up to 584862 and 106254 trillionths respectively. The complement of the cell in the mixed class rounds up to 1024222. Summing before rounding gives 1130475 for the whole mixed class. The separate ceilings sum to 1130476 and are not used for this joint bound. The entire $T_r,T_r$ class here costs 797609 trillionths. Start from (84) and remove §34.2, then these two classes, **without** removing §34.3 separately. Equivalently add 584862 back to (87) before subtracting 1130475 and 797609. Either way 36315390 trillionths remain.

### 35.7 All remaining separated products of fours and sixes

For this sublist at least one assignment belongs to $K$. Apply this deletion only to pairs **still present**. Full separation means $d=n+m$. For a product of three complete means use the minimum over the three choices of $i$ of
$$
 \min(\ell_i M_j M_k,\ M_i B_{jk}+\ell_j\ell_k s_i).
$$
The second expression follows by subtracting the product of the mean of the first factor and the mean of the last two together, then bounding the latter mean by Cauchy. For four or more use the product of the suprema. Use $r^{n+m}$ times the squared upper standard deviation in each slot. Each slot contains between two and nine components since the degrees are below 40.

To bound this entire set, list the components of each slot in order and divide by $s!t!$ for lengths $s,t$ of those lists. There are no repeated supports in the actual separated set, and a support decomposition is unique. Fix the two first components $X,Y$, requiring separation. Every further component in either list must be separated from both. Let $H_{j,w}$ count these common choices by the seven types and the eight cuts. Allow subsequent choices with replacement from this histogram independently in both slots. We apply the nonnegative **numerical price** to this enlarged count. We do not apply the conditional factorization to the added configurations.

In detail put $p_i=r^{|i|}$ where $|i|$ is the component length, and $a_i=p_i M_i^2$. Start the first slot at type $i$ and cut $w_X$. Use the following coefficients in each cut sector, performing cut addition by XOR.

* At length two, for each $(j,w)$ add $H_{j,w}p_i p_j B_{ij}^2/2$ at $w_X+w$. Keep separate arrays for total degree below twelve and total degree twelve.
* At length three use two histogram factors and $p_i p_j p_k$ times the squared triple price divided by six. Both ordered choices are included, including equal choices in the upper count.
* At lengths four through nine start at $a_i$ on $w_X$, convolve successively with $\sum_j H_{j,w}a_j$ on the cut group, and at step $l=2,\ldots,9$ divide by $l$. Use this last recurrence's output only from four on. It is safe to include total degrees above 38 in this positive bound.

Apply the same procedure to $Y$ using the joint histogram. Take the inner products of the two arrays at identical total cut, omitting the product in which both slots are of degree below twelve. This excludes the whole two-low-slot count of §35.6 and the $DD$ class. Sum over all first choices using transitivity for $X$ and all compatible $Y$. Physical symmetries permute the cuts simultaneously. The count has 9540 representative ordered initial pairs before the first-orbit multipliers. Only this calculation uses the with-replacement relaxation. All actual interactions and densities were priced before the enlargement. The aggregate, with upward rounding at scale $10^{28}$ and one final ceiling, is at most 1755864 trillionths. The two transposed arrays agree entry by entry after summation over the first choices.

### 35.8 The remaining sum

From (84), delete §34.2 and then the separated products in §§35.6–35.7. The latter use the full-sum ceilings even if a larger-degree pair has already been removed by §32.6. Only the intersection with the current residual is charged here. The unused overestimate is discarded. With units $10^{-12}$ the entire $O'$ price in (73) reads

| Part | Price |
|---|---:|
| Restricted near and diagonal table without the $KK$ row | 47941413 |
| Replacement $KK$ equal assignments | 79557 |
| Other $DD$ | 266841909 |
| $D,T_s$ far, both orders | 76871227 |
| $T_s,T_s$ far | 12498078 |
| Remaining changes of two and four units | 205456 + 16871887 |
| Larger strips, opposite end, then (77) with mean test | 3635817 + 2418025 + 2624400 |
| §34.2 at distance six | 9540921 |
| Separated $D,T_r$ with transpose, including the old rectangle cell | 1130475 |
| Separated $T_r,T_r$ | 797609 |
| Separated products including $K$ | 1755864 |
| **Remaining allowance** | **34559526** |
| Total | 477772164 |

Call the remaining ordered sum $U_{\rm rest}$. This is still a sum of the entries in (72), with the precise starting set (74) and deletions in §§33.6 and 35.8. The outstanding sufficient estimate is
$$
                  U_{\rm rest}\le .000034559526 .                       \tag{92}
$$
This would give $P_{O'O'}\le.021858^2$ and then (73), (49) and (48) on the same positive denominator. There is no additional free credit from the winding exclusions or from §34.3. The price in (92) has not been established.

Run **node CompleteSquaresAndConditionalSixCyclesInThePairedWilsonLaw.cjs** from the same probe directory. It checks the two-order count, support identification, rational price comparisons, sector totals, all temporal and spatial plaquette signs for the global flip, the failed one-slice control, and the entire final table. It adds the physical six-cycle count by walking directly with positive and negative steps and direct modular wrap, independently of the direction-word generator. Every physical support has twelve readings with one pair of opposite traversals at each of the six possible starting sites, distinguished there by comparing the first and last positive bond numbers. No row relies on extrapolating a finite cutoff or a coupling interval. The analytical parts are paper arguments. The cited Lean cut identities and the exact rational comparison are separate checked declarations.

## 36. All entries of (92) at distance six

### 36.1 Statement and domain

At $B=12223/25000$, on the period-two and period-four boxes of (48), let $U_6$ be the restriction of $U_{\rm rest}$ in (92) to $\sum_e|\alpha_e-\gamma_e|=6$. Then
$$
                 U_6\le 14000936\cdot10^{-12}.                         \tag{93}
$$
Here and below distances use the positive **spatial** links in one slice. Sections 36 and 37 prove (93). The two arithmetic checks are given in §37.5.

For clarity, the summand for the ordered assignment pair $(\alpha,\gamma)$ is
$$
 p_{\alpha\gamma}=
 \sum_{i\in\alpha,j\in\gamma}w_iw_j
        [\pi(\psi_i\psi_j)-\pi(\psi_i)\pi(\psi_j)]^2,
 \qquad \pi(dV)=q^{-1}\rho(V)\,d\mu(V).
$$
The product in $\rho$ is over the unshifted degree-twelve spatial factors, with one common positive-link variable per bond everywhere it is read. The weights are those of (72), including all invariant coordinates. In particular $p_{\alpha\gamma}\le t_\alpha t_\gamma$ by covariance Cauchy and dropping the two single-coordinate mean squares **after** centering. The squared integrals in (72) retain the coefficients $1,-2,1$ and denominators $q^2,q^3,q^4$. Under $\Pi_4$ the same sum uses the numerator with one $R^{-1}$ and the denominator $\Pi_4[R^{-1}]$ of §31.1.

Sort the two degrees as $n\le m$ for enumeration. Both are even by vertex parity on the bipartite spatial graph. The terms of (74) with $m\le10$ at this distance have already been charged in §34.2. The strip $n\ge24$ is in §33.5. The remaining possibilities are exactly within
$$
       8\le n\le22,\qquad \max(n,12)\le m\le n+6.
$$
At eight use just $D$, at ten all of $J$, at twelve and above $K$. In particular no equal-mask or one-face exclusion applies to the mixed terms here. Only unequal assignments occur. The separated component products charged in §35 have distance the sum of the degrees. They do not occur here. The test (77) fails on the formal minimum fusion output $|\alpha-\gamma|$, which has even axis counts and vertex parity, by the same degree-six test as in §34.2. In every upper count below it suffices to keep a superset of the actual retained entries. Only their intersection with (92) is removed. No price is subtracted for excess counts.

### 36.2 Why two odd changes are absent

Write
$$
 Q=\{e:\alpha_e-\gamma_e\ {\rm odd}\},\qquad h=|Q|.
$$
At each vertex the central element acts on the incident strands by their total parity, independently of dualization. A nonzero invariant therefore has even incident total there. Subtracting gives even degree at every vertex of $Q$. This argument acts on the total label of **one** physical bond even when the same circuit or the inverse circuit is repeated. Even shifts anywhere leave this parity unchanged.

A positive spatial bond is $(x,i)$ from $x$ to $x+\hat i$ on $C_4^3$. It is never a loop. If two different such bonds have the same unordered endpoints, they must be reverses and $\hat i+\hat j=0$ modulo four. This is impossible, including $i=j$. An even graph on two distinct bonds would require exactly those common endpoints. Thus $h=2$ is impossible even with shifts of size two or four. The direct modular check considers every pair among 192 bonds, including all wraps. In the full period-two graph there are 64 reversed pairs among 512 bonds, one at each spatial site. The same test gives zero among 1024 at period four. The spatial argument may not be applied to the period-two time bonds. Both time steps entered (48) before the slice calculation.

Every nonempty even support splits into edge-disjoint simple cycles of length at least four. Thus $h=4,6$ each give one cycle. Each coordinate in the order $0,1,2,3$ reads the bits $00,01,11,10$, giving the six-bit cube. Of its 240 four-cycles, 48 are winding lines and 192 are physical faces. A line has nonzero cut. Of the 2560 six-cycles, 1408 are neutral by §35.1. Use exactly these neutral supports as a consequence of the equal-sector condition in (72). No restriction on even winding is added and there is no further gain for a sector zero. The case $h=0$ remains.

### 36.3 Encoding the ordered pair and its reverse

From the slot of degree $n$ put $b=(6+n-m)/2$ and $a=6-b$. These are the total decreases and increases. Record the full base assignment, $Q$, a subset $J_-\subseteq Q$ of $j$ unit decreases, then two multisets $V,U$ of bonds of respective sizes
$$
              v=(b-j)/2,\qquad u=(a-h+j)/2 .
$$
Keep only nonnegative integral sizes. The other $h-j$ odd changes are increases. Insert the even changes twice, with repetitions. No bond can receive both signs. This includes an odd unit and a same-sign pair on one bond and two coincident pairs. The result is uniquely
$$
 \gamma=\alpha-1_{J_-}+1_{Q\setminus J_-}-2V+2U .
$$
Conversely, take the sign and parity of each difference and divide its remaining absolute magnitude by two. This recovers precisely these data. The transpose starts at $\gamma$, complements $J_-$ in $Q$ and interchanges $V,U$. The four columns used below are $6$, $4+$, $4-$, $0$, where the sign at four is that of the extra pair in the direction being counted. At $n=m$ both directions occur already, and transposition interchanges the two four-columns. At $n<m$ the price includes a factor two **once**.

For a direct count, the intermediate multiset after the odd changes and negative pairs has even incident totals, possibly with no invariant yet. Call its occupied vertices old. A new vertex in the final support needs at least two distinct incident bonds since a lone positive label has no invariant. For one positive pair use only old endpoints. For two pairs use an internal multiset or a path through one new vertex between two distinct old vertices. For three pairs the possibilities are

* three internal bonds with multiplicity,
* two different bonds at one new vertex and one internal bond,
* three bonds at one new vertex with at least two distinct, or
* a length-three path through two new vertices between distinct old endpoints.

Indeed two new vertices need four incidences, requiring their connecting edge and an additional edge to the old set at each. A common old endpoint would form a triangle. Three new vertices would require a triangle or a vertex with a single distinct incident bond. The internal lists are sorted with repetition. At one new vertex use the two largest distinct neighbors and then either the repeated larger neighbor or a neighbor no larger than the second. The length-three reading orders the two new vertices once. This covers every multiset without using a choice of walk as the identity of a pair.

The final test requires labels at most four and no incident label larger than the sum of the others there. These are necessary for the retained coordinates. For the pairing calculation, even counts and this inequality suffice to pair all ends at a vertex across distinct bonds. Remove one end from each of two largest groups. Any group at the old half-total was selected, so the inequality persists. This proves existence by induction. Counting **all** such pairings for the upper bound still requires the factorials in (86).

### 36.4 The direct estimate under the interacting density

For $m=12$ use the downward direction starting at all the twelve assignments in §33.1. Choose the odd decreases and every permitted extra pair, with both negative-pair slots allowed on the same bond. Look up the output in the orbit table. Independently run the two mixed blocks from the smaller degree. For $(8,14),(10,14),(10,16),(12,14)$ start at the smaller assignment and generate the larger by §36.3. A fixed first representative is tested against the entire second slot. Multiply by the first orbit size only. Under a paired bit permutation or bit translation carry the chosen free sets, the exterior field and the complete normalizer together. A price selected on a representative can be transported even when a local greedy rule applied afresh in the new numbering would make another choice.

Here is the estimate applied to each pair. Select $F$ from bonds occurring once in $\alpha$ and never in $\gamma$, and $H$ conversely. Require that the union have no cofacial pair. At fixed exterior $Z$ the two conditional kernels are the products of the incident factors $b_e/z_e$ of §34.1, integrated under the one marginal
$$
                  q^{-1}\rho_0(Z)\prod_{e\in F\cup H}z_e(Z)\,dZ.
$$
The conditional covariance is zero because the two private sets then separate. The covariance of the conditional means remains. Thus (85) applies to each weighted coordinate and (86) bounds the **sum** over coordinates. This proof does not require a degree-ten cutoff. In particular the selected variables of a trace can be replaced by their signed quaternion means before taking its square, inverting a reading by conjugation. In each word reserve globally single readings avoiding all selected bonds of its own slot and their faces, mutually noncofacial within that word. One may condition on these readings in the original marginal of that slot. They cannot change any of its selected means. With $l$ reserved readings the trace costs $1+3(.335)^l$. Removing the resulting word leaves the original marginal on the other readings, including any repeated bonds. The same estimate at $l=0$ is 4.

The factors at the selected bonds are bounded jointly by §22. In millionths use 1000000 at the empty set and 270000 at a singleton. In the recursion of §22 the factors according to the number of available opposite bonds are $427,415,377,345,317$ divided by 1000, with a ceiling at each step. At most six selected bonds occur across the pair, since each spends a unit of distance. Add one millionth to each nonempty selected product since $12(\exp(8\cdot10^{-9})-1)<10^{-6}$ as in §34.1. This changes only the estimated mean lengths. No exterior factor was replaced by a Haar expectation.

At $m=12$ maximize the reserved count within each word. Above twelve a greedy choice up to four suffices. In both computations the availability of a bond is tested against the actual multiset. The empty choice always permits the unprojected second moment, using the previously computed (79) where available. For each pair minimize over the tested compatible **whole-assignment** choices, before expanding the orbit. These are alternative upper bounds for the same nonnegative entry.

### 36.5 Counts and prices through the direct rows

Counts below for $m=12$ are for **one** order if $n<m$, and the full ordered self row if $n=m$. Columns refer to increases and decreases starting at the degree in the left slot even when the calculation starts in reverse.

| $(n,m)$ | $6$ | $4+$ | $4-$ | $0$ |
|---|---:|---:|---:|---:|
| $8,12$ | 6266880 | 669696 | 0 | 0 |
| $10,12$ | 93674496 | 9059328 | 13105152 | 362880 |
| $12,12$ | 603225600 | 61132800 | 61132800 | 0 |

For the next table each count **includes both orders**, assigned to the column of the smaller-to-larger reading.

| $(n,m)$ | $6$ | $4+$ | $4-$ | $0$ |
|---|---:|---:|---:|---:|
| $8,14$ | 76032000 | 20428800 | 0 | 2599680 |
| $10,14$ | 752163840 | 168446976 | 0 | 0 |
| $10,16$ | 3739287552 | 1652121600 | 0 | 192222720 |
| $12,14$ | 4901104896 | 750514176 | 877670400 | 47354880 |

For every row take the product of the two upward-rounded integer fees in millionths of $r^n,r^m$ with $r=23527/100000$. At each column multiply the integer sum with its ordered multiplicities by $23527^{n+m}/100000^{n+m}$ and take the ceiling. This yields the following **trillionths**, all orders included.

| $(n,m)$ | $6$ | $4+$ | $4-$ | $0$ |
|---|---:|---:|---:|---:|
| $8,12$ | 1498407 | 181008 | 0 | 0 |
| $10,12$ | 1010485 | 160603 | 791738 | 18524 |
| $12,12$ | 426226 | 38582 | 38582 | 0 |
| $8,14$ | 1929870 | 451955 | 0 | 99851 |
| $10,14$ | 164045 | 93529 | 0 | 0 |
| $10,16$ | 139600 | 141759 | 0 | 13315 |
| $12,14$ | 83568 | 21059 | 96009 | 3115 |

The first three rows cost 4164155, the next three 3033924 and the last 203751, totaling **7401830**. The two mixed reverse sums through twelve agree with the forward sums before the final ceilings. The involution in §36.3 is checked by reconstructing the full original multiset. Neither a choice of a private set nor a choice of an intertwiner is an additional assignment.

## 37. Weighted incidences of the remaining six changes

### 37.1 Keeping the full fibers

The remaining degree pairs are $(12,16),(12,18)$ and $n=14,16,18,20,22$ with $m=n,n+2,n+4,n+6$. Fix one column from §36.3, including its sign. Write $\mathcal P$ for its **ordered assignment pairs** in the chosen degree order. Cauchy on this set gives
$$
 \left(\sum_{\mathcal P}p_{\alpha\gamma}\right)^2
 \le
 \sum_\alpha t_\alpha^2\,\#\{\gamma:(\alpha,\gamma)\in\mathcal P\}
 \ \sum_\gamma t_\gamma^2\,\#\{\alpha:(\alpha,\gamma)\in\mathcal P\}.     \tag{94}
$$
Indeed the two factors before regrouping are sums over $\mathcal P$ of the first and second squared prices respectively. In particular no division by the number of marks of an assignment is available in (94).

Here are upper bounds for each fiber, including the completion choices after specifying visits. In this paragraph $n$ denotes the degree of the fixed slot, even in reverse. Put $b_\alpha=\sum_e\lfloor\alpha_e/2\rfloor$ and
$$
 S_{h,j}(\alpha)=\sum_{Q\ {\rm neutral},\, |Q|=h}\binom{k_Q}j,
 \qquad k_Q=\#\{e\in Q:\alpha_e>0\}.
$$
Use the following weights for the respective columns.
$$
 6:\ S_{6,j},\quad
 4+:\ S_{4,j} W_1(n+4-2j),\quad
 4-:\ S_{4,j} b_\alpha,\quad
 0:\ \binom{b_\alpha}{v} W_{3-v}(n-2v).                                 \tag{95}
$$
Here $j=b$ at six and four-plus, $j=b-2$ at four-minus, and $v=b/2$ at zero. Invalid counts give zero. For the reverse fiber use $6-b$ decreases, $h-j$ on the odd support, and reverse the pair signs. For each multiset of removals choose its first $v_e$ pair slots at each bond in a fixed numbering of the original occurrences. For example an odd decrease of three uses an odd mark and one pair slot on that same bond. The pair slot is an index for the multiplicity, with no additional disjointness requirement on its indexing visits. This gives an injection for the removals. For each fixed removal and odd choice one must still retain every positive completion.

With $I=I_6$ from §32.1 and $s$ the intermediate total, use
$$
 \begin{aligned}
 W_0(s)&=1,\\
 W_1(s)&=\max_{0\le k\le s}
  \left(I(k)-\left\lceil(2k-s)_+/2\right\rceil\right),\\
 W_2(s)&=\binom{I(s)+1}2+2\binom s2,\\
 W_3(s)&=\binom{I(s)+2}3+\binom s2\big[2(I(s)+6)+6\big].
 \end{aligned}                                                         \tag{96}
$$
There are $k\le s$ old vertices since the intermediate counts are even. At least $(2k-s)_+$ have count two. Each excludes at least one occupied bond from an increase by two. With two different unit labels the increase gives three against one. With a single doubled bond the increase leaves the lone representation unsupported. Each excluded edge is counted at most twice. This proves $W_1$ even if the intermediate assignment had a leaf. The other two estimates use §36.3, at most two common neighbors of distinct vertices, and at most six simple length-three paths between distinct endpoints. At distance three permute the three changes. At distance one the intervening detour changes an extra bit with five choices, and the middle step must use the differing bit.

More explicitly, order the admissible positive completions lexicographically by multisets of physical bonds for each fixed prefix. Assign to each pair the rank of its completion **within that prefix**. The prefix, the original assignment and this rank recover the ordered pair exactly. For each list of (80) giving this assignment, encode each specified occupied edge by its first visit in list order. For multiple visits use the counting bounds of §37.3 below. A monomial counting fewer data than the prefix and rank in (95) carries their full multiplicity by (96). Each entry in the resulting expansion of a weighted row carries the full nonnegative list coefficient of (80). Its sum over lists for any one recovered pair therefore dominates the corresponding $t_\alpha^2$ or $t_\gamma^2$ in (94). This is a bound on **each side of Cauchy**. Multiplying or canceling two arbitrary marked summands across the two fibers would not prove it.

### 37.2 The two short list degrees

For $n=12$ in these rows the only weights needed are constants bounded using $D'_{12}=71274\cdot10^{-12}$, $S_{6,0}=1408$, $S_{6,1}\le44n$, $S_{4,0}=192$, $S_{4,1}\le4n$. Each physical edge belongs to 44 neutral six-cycles and four physical squares.

At 14 and 16 evaluate (80) as in §33.3 with the extra weights
$$
 \binom{b_\alpha}2,\quad\binom{b_\alpha}3,\quad
 b_\alpha\sum_{\rm squares}\binom{k_Q}4,\quad
 b_\alpha\sum_{\rm squares}\binom{k_Q}3,\quad
 H_t=\#\{Q:|Q|=6,\ k_Q=t\},\quad 2\le t\le6 .
$$
Square counts here may use all 240. The $H_t$ use all 2560. Each six-cycle uses exactly three bit directions, twice each. It is in just one of the 160 three-dimensional bit cubes. Record occupancy on the twelve bonds in each such cube, never the list of distinct walks as a substitute for the multiplicities in (80). Each cube contains sixteen six-cycles. Twelve have three edges of a square, four do not. These are the two symmetry classes under cube isometries, as can also be seen from the two omitted vertices, respectively adjacent or antipodal. The corresponding totals are 1920 and 640. Their neutral counts are 1152 and 256.

In the upper sum of (80) the conflicts and private-link discounts in §33.3 are invariant under all six bit permutations and translations. Consequently each incidence sum for a fixed six-cycle is constant within its class **in that upper sum**. The weighted neutral incidence for $j\ge2$ is at most $3/5$ of the weighted sum of $\sum_t H_t\binom tj$, using $1152/1920=3/5$ and $256/640=2/5$. This step transports the upper list weights only. The smaller symmetry of the interacting measure is sufficient for §36.4.

For $S_{4,4}$ the larger $A_\alpha$ of §33.3 is safe. For $b_\alpha S_{4,j}$ at $j\le2$ use the smaller of the two weighted caps from $b_\alpha\le n/2$ or $S_{4,j}\le192,4n,6n$ respectively. The last follows by $\binom{k}2\le3k/2$ on a square. The extra nine columns, rounded up for display in trillionths, are

| $n$ | two pairs | three pairs | $b$ times four | $b$ times three | $H_2$ | $H_3$ | $H_4$ | $H_5$ | $H_6$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 14 | 615 | 170 | 3745 | 19526 | 1128592 | 335602 | 69384 | 11323 | 4574 |
| 16 | 76 | 23 | 429 | 2274 | 105011 | 32529 | 7123 | 1253 | 393 |

The underlying list units are $1/2520$ here. Multiplication of the two total integer counts by 32 gives the §33.3 checks with unit $1/80640$. All subsequent roots use the bounds before display rounding.

### 37.3 Paying repeated visits in the longer lists

Use (80) for each remaining degree at least 18. Keep the nonnegative row weight $H$ of (95) attached to the **entire assignment** throughout. Let $l$ be the number of occupied vertices and $s_0$ the number of distinct occupied bonds. In list order, count as a repeat any visit strictly after the first on the same bond, including earlier words and the opposite orientation. There are $n-s_0$ repeats. Write $\tau=416/700$. Direct rational substitution at the fixed endpoint gives
$$
 \frac{g_j^2}{j!}\le (.52)^{j-1}
     =[(7/8)\tau]^{j-1}\qquad(1\le j\le4).
$$
These are all the positive labels on the retained left side. Sum first over lists for such assignments only. After the following estimates the resulting positive counting sums may include lists with larger multiplicities.

Append a word of length $i$ with $k$ repeats, counting from the start of the whole list. Remove it first in the conditional integration of §33.1. At least $i-2k$ of its bonds are private. A bond read earlier in the prefix consumes a repeat on every new visit. A multiply read bond first met here costs at least half its current occurrences in repeats. For a simple four- or six-word there are exactly $i-k$ private bonds. If the upper conditional price of its squared trace is $c$, the following choices all give $c^2\tau^k\le 2$.

| Repeats | Price $c$ | Reason |
|---|---:|---|
| 0 on a four | 1.22 | §13.1 |
| 0 otherwise | 1.337 | Two private bonds off a common physical face |
| 1 on a four | 1.72 | Three private bonds, $4(.43)$ from §13.1 |
| 1 otherwise | 1.337 | At least five private bonds, §5.2 |
| 2 or 3 | 2.005 | At least one private bond |
| At least 4 | 4 | Pointwise trace square |

In particular $16(416/700)^4<2$. Each conditional upper bound is uniform in the remaining links, which keep their original marginal. Apply this in reverse list order. The square of the price enters because (80) squares the entire integrated product. The remaining bond factor is at most $(7/8)^{(n-I(l))_+}$. By §5.1 the remaining vertex factor is at most $\min(1.186^n,(4/3)^{n-l})$. Thus with
$$
 M_n=\max_{0\le l\le n}
      (7/8)^{(n-I(l))_+}\min(1.186^n,(4/3)^{n-l})
$$
the whole row in (94) is bounded by
$$
 r^{2n}M_n\sum_{L:\,|L|=n} \nu(L)2^{\#\text{words}} H(\alpha(L)).        \tag{97}
$$
The factor two per word changes the rooted divisor from $2i$ to $i$. The equal-length factorial remains. Nothing here divides by the number of different rotations of a periodic walk.

### 37.4 Exact marked series including coincident positions

Let $B_*$ be the directed nonbacktracking transition on the 384 directed edges, with the next edge starting at the head and inverse steps forbidden. For an undirected physical bond $e$ use its two oriented states. The unmarked list series for (97) is
$$
 Z(x)=\exp\!\left(\sum_{i\ge1}\operatorname{Tr}(B_*^i)x^i/i\right)
      =\det(1-xB_*)^{-1}.
$$
The equality follows formally by logarithmic differentiation and value one at zero. Put $R_{ef}$ equal to the two-by-two block of $\sum_{i\ge1}x^i B_*^i$ from $e$ to $f$. For an ordered sequence $E=(e_1,\dots,e_k)$ let $d_e$ be its multiplicities. Write $(a)_d$ for a falling factorial. In the measure of lists in (97) the generating series for $\prod_e(\alpha_e)_{d_e}$ is
$$
 Z(x)\sum_{\sigma\in\mathfrak S_k}
   \prod_{(a_1\ldots a_p)\ {\rm cycle\ of}\ \sigma}
   \operatorname{tr}(R_{e_{a_1} e_{a_2}}\cdots R_{e_{a_p} e_{a_1}}).
                                                                         \tag{98}
$$
For proof give each mark its own commuting variable $y_i$ and put $D_{uu}=\sum_{i:e_i=\mathrm{bond}(u)}y_i$. In $\det(1-xB_*(1+D))^{-1}$ each visit receives the factor $1+D_{uu}$. Extracting $\prod_i y_i$ chooses distinct visits, also for a repeated mark on the same bond. Divide by $Z(x)$ and factor the determinant to obtain $\det(1-RD)^{-1}$. In its log the $p$ positions of a first mark cancel the divisor $p$ of the trace. Exponentiation cancels the permutation factorial of the disjoint marked cycles. The remaining possibilities are precisely the permutations of the distinguishable marks. This proves (98) including coincident circuits and returns going around a circuit several times.

Apply (98) to every subset of $j$ distinct edges of the prescribed $Q$. Replacing each occupancy indicator by $\alpha_e$ only increases the charge. Use 192 times one physical face and 1152 and 256 times the two representative six-cycles. This symmetry is now of the unweighted walk count. For an additional factor $b_\alpha$, use $\sum_e(\alpha_e)_2/2$. When the extra pair is on a prescribed edge, include
$$
                         a(a)_2=(a)_3+2(a)_2 .
$$
The second term counts the two possible coincident positions. Omitting it would undercount even at total length eight.

For the all-even column,
$$
 b_\alpha\le \tfrac12\sum_e(\alpha_e)_2,\qquad
 \binom{b_\alpha}2\le \tfrac18\sum_{e,f}
             \prod_z(\alpha_z)_{2\,1_{z=e}+2\,1_{z=f}} .
$$
To see the second inequality, partition the visits at each bond into consecutive disjoint pairs, leaving at most one over. Select two different pair slots, order them and orient their two internal orderings in eight ways. This injects into the displayed ordered selections, using four **distinct** visits if $e=f$. The integer $\binom{b_\alpha}3$ is bounded by $(n/2-2)\binom{b_\alpha}2/3$. After fixing the first bond by symmetry the factors for the three estimates are $96,24,8(n/2-2)$ respectively. All such multiplicities are positive upper charges. None is a credit.

### 37.5 Complete cost and reproducibility

Each entry of the following table rounds its own price up to trillionths, with the transpose already included when the degrees differ. For a self row the $4+$ and $4-$ columns are the two different directions and are both present.

| $(n,m)$ | $6$ | $4+$ | $4-$ | $0$ |
|---|---:|---:|---:|---:|
| $12,16$ | 570828 | 748353 | 0 | 0 |
| $12,18$ | 318534 | 953430 | 0 | 564151 |
| $14,14$ | 490697 | 281308 | 281308 | 0 |
| $14,16$ | 275437 | 491590 | 136683 | 58383 |
| $14,18$ | 183888 | 314894 | 0 | 0 |
| $14,20$ | 33823 | 110980 | 0 | 92680 |
| $16,16$ | 48838 | 33527 | 33527 | 0 |
| $16,18$ | 80540 | 91121 | 42589 | 28343 |
| $16,20$ | 19679 | 37039 | 0 | 0 |
| $16,22$ | 3363 | 12254 | 0 | 13987 |
| $18,18$ | 40199 | 31518 | 31518 | 0 |
| $18,20$ | 24879 | 29123 | 15113 | 14236 |
| $18,22$ | 5960 | 12555 | 0 | 0 |
| $18,24$ | 971 | 3886 | 0 | 5308 |
| $20,20$ | 4936 | 4210 | 4210 | 0 |
| $20,22$ | 3013 | 3977 | 1896 | 2240 |
| $20,24$ | 713 | 1661 | 0 | 0 |
| $20,26$ | 115 | 512 | 0 | 835 |
| $22,22$ | 596 | 566 | 566 | 0 |
| $22,24$ | 367 | 539 | 247 | 370 |
| $22,26$ | 89 | 231 | 0 | 0 |
| $22,28$ | 14 | 66 | 0 | 128 |

Sum the underlying upper prices at precision $10^{-70}$ and then round up once to trillionths. The result is **6599106**. In particular the individually displayed ceilings are not the inputs to that addition. Rational ceilings bound (97) and integer square roots are rounded upward after the two sides in (94) are multiplied. Since the smaller degree reaches at most 22 here, the larger reaches at most 28. The series are computed through degree 38. Truncation is exact for these coefficients.

For reproduction use the following commands in the directory of §32.7.

~~~sh
node SixUnitChangesInThePairedWilsonTrace4D.cjs
node MarkedDirectedReturnsOnEveryWilsonAssignment4D.cjs
~~~

The first calculation checks the actual spatial bond map, the time-direction control, reconstruction and the two mixed reverse sums. The second checks the one-step matrix on every directed edge pair and $\operatorname{Tr} B_*^i$ through degree 38. The nonnegative series in (98) are packed in base $2^{200}$. For up to six marks the permutation count, orientation sum, length partitions and directed steps give the bound $720\cdot64\cdot39^6\cdot5^{38}<2^{200}$ for any retained coefficient before multiplication by $Z$. With the unmarked factor the marked coefficient is at most $38^6[x^n]Z$ for degree $n\le38$. This bound also covers the extra sum of two marked visits with a coincidence since it counts choices of two distinct visits with a prescribed common bond, allowing either to coincide with a prescribed single visit. Intermediate terms are nonnegative. The checks use exact integers, with the small list counts range-checked before conversion.

Direct rooted walks at lengths four, six and eight check the subset marks and repeated marks independently of (98). At eight include every ordered pair of fours, including two identical words. In units of one third the unmarked masses at the three degrees are $1440,15360,631440$. At eight the first and second falling moments of the number of double visits in these units are $43200,25920$. The check that omits the overlap term of $a(a)_2$ gives a strict deficit for the four marked edges of a square.

Combining §§36.5 and 37 gives (93). Remove exactly the distance-six entries of (92). The ledger in trillionths is
$$
 \begin{aligned}
 443212638+7401830+6599106 &=457213574,\\
 477772164-457213574 &=20558590.
 \end{aligned}
$$
Thus with $U_{\ge8}$ the remaining sum of (92) the sufficient bound becomes
$$
                     U_{\ge8}\le .000020558590 .                       \tag{99}
$$
Here $8\le d\le72$ with the earlier deletions still in effect. The full-period comparison still has $N=H_{12}^2$, $D=F_{12}>0$, $T=3176/3125$ and all the products in (88). Under (99) the $O'$ square is at most $.021858^2$ and §31.3 gives $N\le TD$. Equation (93) is an analytical estimate with integer checks. Equation (99) and the sign of the rational Haar contraction remain open.

## 38. Cancelling the first harmonic of a square before the variance estimate

Here and in §39 I use the unshifted degree-twelve law of (72) at $B=12223/25000$. In particular $q$ is the spatial normalizer, and none of the four- or one-link conditional laws below replaces the remaining marginal by Haar. The analytic bounds in these sections are paper proofs with separate rational arithmetic checks.

### 38.1 A linear combination of first and second moments

Keep $f,g,h,k,L_1,L_2,L_3$ of §6.1. Write $y$ for the fundamental trace of one elementary face and $\mu_p=\pi y$. Set
$$
 c_*=L_2/L_1,\qquad V_2=L_3-c_* L_2 .
$$
One has $0<c_*<1/2$, $2f-c_*>.45$, $V_2>0$. In the normalized central law of §6.1 the function
$$
               y^2-g-c_*(y-f)
$$
has zero coefficient at both indices zero and one. Indeed the first two scalar moments of the central law are $f,g$, and its integral against $y$ times the displayed function is $L_2-c_*L_1$. Apply the four-free-edge calculation of §6.1, with the same product of unaries in both numerators and the same normalizer for both expectations. The term of index two is $3s_2 V_2\chi_2(P)/3$. The terms from three through fourteen cost at most $(2+c_*)\sum_{j=3}^{14}(j+1)s_j$. Degrees above fourteen vanish in the numerator. By the increasing consecutive ratios used in §6.1, $s_j\le s_1(s_j^*/.5605)^4$ for $j\ge2$, also if any resultant vanishes. Hence
$$
 \begin{aligned}
 \pi[y^2-g-c_*(y-f)]\le 2\cdot10^{-6}+
 \frac{d_4 J(.57)}{.906(.5605)^4}
 \left[3(s_2^*)^4 V_2+(2+c_*)\sum_{j=3}^{14}(j+1)(s_j^*)^4\right].
 \end{aligned}
$$
Here $d_4J(.57)$ bounds $\pi s_1$ by §6.2. The denominator uses $D_4>.906$ with no sign test on the held quaternion. The two conditional errors include both normalizers as in §6.1. Add $L_1$ to the right side to obtain a number below $.896262$. Since $\mu_p\ge f$ by the coefficient test at the start of §6.1, subtracting $\mu_p^2$ from the second moment gives
$$
      \operatorname{Var}_\pi y \le .897-.45(\mu_p-f).                     \tag{100}
$$
The retained negative linear term comes from $c_* -2f$. The further term $-(\mu_p-f)^2$ is discarded.

### 38.2 Average the four incident traces before conditioning on one bond

Now leave one bond free. Keep the original marginal of every other variable. Let $t=B|S|$ in §6.2, $R_i=R_i(t)$ and $s=\pi R_1^2$. For the four incident oriented faces, the conditional mean of the sum of their traces under the exponential unaries is $2|S|R_1$. Averaging under the retained marginal gives $\pi[t R_1]\le 2 B(\mu_p+10^{-6})$. This uses the error in the mean of each face and uses the symmetry of the **integrated** four means. The recurrence gives $2 R_1=t(1-R_2)$, including $t=0$. Because $t R_1$ and $R_2$ are increasing functions of the same scalar, averaging the product of their two differences at independent draws gives $\pi[(t R_1) R_2]\ge\pi[t R_1]\,\pi[R_2]$.

For $t>0$ put $z=t^2<4$. As in §29.3, write $R_2/R_1^2=2h_2+zh_2^2$. One has
$$
 \frac{1}{3+z/4}\le h_2\le\frac{20+z}{60+8z}
$$
by two steps of the recurrence. Substitution gives $\tfrac23 R_1^2\le R_2\le\tfrac45R_1^2$, including at zero. In the upper test the cleared difference is $2400-360z-24z^2-5z^3>0$. Consequently
$$
  s\le B(\mu_p+10^{-6})(1-2s/3)
    \quad\Longrightarrow\quad s\le S(\mu_p),\qquad
       S(x)=.489x/(1+2(.489)x/3).
$$
The last step uses $\mu_p>.47053$.

Let $m$ be the true conditional trace mean of the tested square on this one-link fiber, and $m_0$ the exponential-unary mean. In the notation of §29.3 the conditional second moment before conversion is $1-R_2+4R_2(a\cdot n)^2\ge1-R_2+2m_0^2/3$. The cost of using $m$ and the polynomial second moment here is below $2\cdot10^{-6}$. Indeed changing the four factors changes the normalized density by at most $\exp(8\cdot10^{-9})-1$ relatively, with $|y|\le2$. Subtract the square of the *integrated* mean. Then
$$
 \frac23\operatorname{Var}_\pi m
 \le -.103-.45(\mu_p-.47054)+.8S(\mu_p)+\mu_p^2/3+2\cdot10^{-6}.
$$
The right side increases from $.47053$ to $.57$, since $.8S'(.57)+2(.47053)/3>.45$. Evaluation at $.57$ gives $\operatorname{Var}_\pi m<.224$.

### 38.3 Two disjoint replacements in the price of the low indices

The diagonal of the 192 squares in the original selected price uses $192(.23527)^8(.949)^2$. Replacing only this term with the same expression at $.897$ saves more than $.000173008$. The 1536 ordered corner entries of (66) have price at most
$$
         768(.23527)^8(.046)(.224+.046)<.000089540 .
$$
This replaces $.000163$ inside the already corrected low sum of §31.3. The other 768 contacts are unchanged. The two outer singletons in (65) are averaged at the level of the integrated opposite squares, so the estimate does not identify their conditional normalizers pointwise.

In trillionths the new constant in $P_{AA}$ is bounded by
$$
 4473772000-173008000-163000000+89540000+
 572918105+24722000+719112000+218109879=5762165984<75920^2 .
$$
Retain $+.0095a_6$ as in §31.3. The test on the slope holds since $.0095(102260/75920)<.012949255872$. Thus the sufficient cap on the other square in (73) increases to $(.10226-.07592-.002882)^2=.023458^2$. Exactly the same $7/10$ reserve in (50) is spent once. The tilt, the truncation, the omitted tail $(\eta,b)$, and $s$ of (49) are unchanged. The new allowance after §37 in trillionths is $550277764-457213574=93064190$. This ledger replaces the one leading to (99).

## 39. The rest at distance eight through degree ten

Consider exactly the terms of (99) with $d=8$ and both degrees at most ten. Their total price is at most $47365478\cdot10^{-12}$ in the units of (72).

### 39.1 Which pairs to visit

The $DD$ block is paid. In the $8,10$ order take $D,T_r$, since the simple tens against $D$ are paid. Include the transpose. At $10,10$ take $T_r,J$, doubling only when the second slot is simple. These are full assignment labels on positive spatial links of the side-four graph. Visits of either orientation count in that same label. We use §33.1 for the orbits. The first list has 27000 assignments at eight. At ten the full list has 1327872, of which 698112 are simple tens. Having a vertex at every step is insufficient for the simple test. The support must also be connected.

An empty odd mask or one physical four-cycle is near, and a four-cycle winding around one axis fails the matching cut. The two-edge case is excluded by §36.2. For eight odd edges the even subgraph decomposes either into a simple eight or two edge-disjoint fours, possibly sharing a vertex. This follows by splitting at each repeated vertex and using girth four. Listing the supports as sets of positive bonds and deduplicating gives 66600, of which 30792 have zero cut. For six odd edges use the 1408 neutral hexagons. No other odd support can occur at distance eight.

Let $n$ be the first degree and take the second degree ten. The total decrease is $b=(n-2)/2$, the total increase $8-b$. Choose a support from the previous paragraph.

* For eight odd changes, choose $b$ of its occupied edges to lower once, raising the remaining edges once.
* For six with an added pair, lower $b$ occupied edges once and raise all other support edges once. Add two to one bond outside the decreased set. Both endpoints must already be incident to the intermediate multiset. Otherwise a new vertex would have to pair the two strands of a single bond with each other. It is allowed to raise an edge by three.
* For six with a removed pair, lower $b-2$ occupied edges once and raise the others once. Remove two from a single bond outside the increased set, originally occupied at least twice and still carrying two or more strands. This includes a decrease by three.

The three alternatives are disjoint. The signed difference of the two label lists recovers the entire support, the choices of lowered bonds and the sign and location of the extra pair. The checker tests uniqueness of the **second multiset** for each first representative, queries the actual assignment table, and checks distance, degree and cut on each hit. Its unit of summation is the full orbit of the first list times that individual second multiset. Indeed applying any chosen symmetry carrying the representative to a particular first list bijects the second lists with the second lists above that first list. It preserves the Wilson factors and the conditional costs. No orbit count of a second list is used in place of a fiber size. For two nonsimple tens the counts and unrounded weights agree at all 20144 ordered orbit pairs with their transposes, including the diagonal orbits whose lists can differ.

### 39.2 Joint and repeated readings

Use (85) and (86) with the ordinary §33.1 cost as the empty selection. The §34 argument needs singleton private readings and the face separation, independent of distance. In this use each private selection contains at most five bonds, since the two slots share multiplicity five or six. For a fixed pair of lists enumerate the matchings of all labelled ends, rejecting equal physical bonds at a vertex. A repeated bond carries its factorial and $g_j$ in (86). Within one matching use each connected cycle of matched occurrences exactly once. The reserved edges for that cycle have multiplicity one in the entire slot, avoid the selected faces and are mutually noncofacial. Integrating their second moments in succession leaves all selected means unchanged. A cycle with no such reserve costs four. This bounds both columns together at a junction via the full matching sum of (86). The two slot costs are minimized only over compatible selections. They include the $10^{-6}$ error on each nonempty selected product. A six-cycle and a shared bond are never treated as multiple independent readings of that bond.

There is a cheaper option for two disjoint cycles *in each slot* with a whole common cycle $X$. In the first case the slots are $(X,A)$ and $(X,Y)$ with $X,A$ fours, $Y$ a six and $A,Y$ sharing exactly one edge. In the second case $X$ is a six and $A,Y$ are fours with no shared edge. Capital letters in a product denote the corresponding unnormalized traces. Reversing or moving the start of $X$ preserves its trace. Each slot has just the single product coordinate.

Choose $F\subset A\setminus Y$, $H\subset Y\setminus A$ such that no face sees both sets. Internal faces of either group are allowed. The group and its normalizer use every factor touching the group once, as in (65). With $m_A=E_\pi[A\mid F^c]$ and $m_Y=E_\pi[Y\mid H^c]$, the exact entry before squaring is
$$
        \operatorname{Cov}_\pi(XA,XY)
        =\operatorname{Cov}_\pi(Xm_A,Xm_Y).
$$
Indeed $X$ stays fixed, and the joint exterior has density $\rho_0 Z_F Z_H/q$. The two conditional kernels factor there. The equality retains the covariance of the two conditional means. Use $\pi[X^2 m_A^2]\pi[X^2 m_Y^2]$ as the price of its square. In each factor separately the exterior average equals the ordinary marginal, because the integrand ignores its own free group. This permits a new conditioning in that factor only.

For a four $A$, take zero, three or four edges in $F$. For $M=\pi[m_A^2]$ the following are upper bounds, with $P$ an upper bound for $\|m_A\|_\infty$ in the nonempty cases.

| Shape | $M_0$ | $M_3$ | $M_4$ | $P_3$ | $P_4$ |
|---|---:|---:|---:|---:|---:|
| Square | 1.22 | $.686^2$ | $.563^2$ | .806 | .652 |
| Line | 1.038 | $.316^2$ | $.179^2$ | .557 | .364 |

For the square use the bounds for $E(m_A-f)^2$ **before** the variance relaxation of (27), and $f<.471$. The line mean vanishes on integration. Take (27) and the supremum $2(.653)^l$ on a line. Let $J(X,F)$ bound the second moment of $X$ upon integrating bonds of $X$ that do not meet $F$ on any face. This restriction leaves $m_A$ fixed. Use $1+3(.335)^j$ rounded up for $j$ mutually noncofacial available bonds. For an elementary square with all four or three available use 1.22 or 1.72 respectively by §13.1. The result for this slot is bounded by the smaller of $J(X,F)M_l$ and $J(X,\varnothing)P_l^2$ when nonempty, and by the first expression when empty.

Use this also on $Y$ when it is a four. For a six $Y$ take noncofacial singletons on the private part, avoiding the faces of $F$. First apply $J(X,H)$ to remove $X^2$. Then apply the §34.1 bound to $m_Y^2$ with its reserve on $Y$. At no stage is the same exterior charged twice as an independent probability. The minimum with the original price is taken entry by entry.

### 39.3 Arithmetic and disjointness

The units of the last column are trillionths. Round upward on the separate rows after summing the exact integer products of the two slot prices in millionths and applying $(23527/100000)^{n+10}$. In the conditional estimates every intermediate price is rounded upward.

| First degree | Change | Ordered pairs including indicated transposes | Cost |
|---:|---|---:|---:|
| 8 | Eight odd | 10154496 | 23136225 |
| 8 | Six with addition | 688128 | 2180227 |
| 8 | Six with removal | 0 | 0 |
| 10 | Eight odd | 145157376 | 21644350 |
| 10 | Six with addition | 1207296 | 139917 |
| 10 | Six with removal | 5073408 | 264759 |

The first shared-cycle case occurs in 7206912 entries of the first row. Their standalone ceiling changes from 29242734 to 9642131. The second occurs in 51115008 entries of the fourth row. Their standalone ceiling changes from 22283913 to 2473404. These four ceilings are diagnostics only. The table already includes both replacements. The two rows with the extra pair cannot have all vertices bivalent in both slots. The separated products in §35 have distance the sum of the two degrees, so there is no shared entry with that price.

Corrected in §41. Subtract the table once from the new allowance. Write $U_>$ for (99) restricted to pairs with at least one degree twelve or higher and $U_{\rm low}$ for the remaining lower pairs at distance ten or higher. The remaining sufficient price is
$$
       U_{\rm low}+U_>\le (93064190-47365478)10^{-12}=.000045698712 .                 \tag{101}
$$
This is on the original spatial probability with all retained basis columns. The comparison used is still $H_{12}^2\le(3176/3125)F_{12}$ with $F_{12}>0$. Equation (101) is outstanding.

For both sections run **node EightChangesOnTheWilsonSliceThroughDegreeTen.cjs** in the same probe directory as §37.5. The small integer costs are bounded before conversion to big integers. A word price is at most 4000 in thousandths and there are at most two cycles in these slots. The products of two prices in millionths use big integers, except in the two single-coordinate improvements where each price is at most $4\cdot4$ before scaling. The rational tests check the regression coefficient, the two old charges replaced and the increase of the cap in (73) before subtracting the new rows.

## 40. The six and eight kernels after projection on the four kernel

### 40.1 A replacement for the low square in (73)

Keep the same unshifted spatial law at $12223/25000$, the positive $q$ and the two temporal periods in (48). Use $F,G,X$ for the four, six and simple eight lists in $A$ of §31.1. The letter $F$ in this section denotes a list, distinct from the full integral $F_{12}$. For a list $U$ put
$$
 K_U(x,y)=\sum_{i\in U} w_i(\psi_i(x)-\pi\psi_i)(\psi_i(y)-\pi\psi_i).
$$
The weights are as in (72). Integrate in $L^2(\pi\otimes\pi)$. Then $\langle K_U,K_V\rangle=P_{UV}$. The two variables are independent copies, but both coordinates at $x$ use the very same spatial links, including every common edge. Within each of these three lists the invariant at a bivalent vertex is unique. One simple undirected support gives its fundamental trace with Haar norm one. The weight is $r_1^j$ at length $j$.

Give a support the three parities of the numbers of its positive bonds through the three wrap cuts. A center flip through any cut preserves the whole density. In the coordinate of parity one it changes the sign, and that coordinate has zero mean. Unequal signatures give zero covariance, including when only one mean vanishes. This argument uses the individual signed covariance before squaring. The cycle graph representation in §31.4 uses Gray coordinates $00,01,11,10$. The transition $10$ to $00$ changes the high bit when the low bit is zero. This is exactly the wrap test in both counters. Permuting the axis pairs permutes the signature. Changing the representative cut in an axis preserves parity on a closed walk.

Work in one signature at a time and then sum over signatures of equal Hamming weight. For $\lambda>0$ and any $z$, the nonnegative square
$$
 \lambda\|K_G-zK_F-K_X/\lambda\|^2
$$
bounds the two orders $2P_{GX}$ simultaneously. Inserting that estimate into the **entire** low square gives
$$
 P_{AA}\le
 (1+\lambda z^2)P_{FF}+(1+\lambda)P_{GG}+(1+1/\lambda)P_{XX}
 +(1-\lambda z)2P_{FG}+(1+z)2P_{FX}.                         \tag{102}
$$
Every multiplier used below is positive. In particular the minus sign in the square has been combined with the existing $2P_{FG}$ before substitution of any upper bound. Discard the old $.000719112$ term altogether. No other sublist in (73) has changed.

### 40.2 Recount and prices

Each first row of the orbit calculation carries its full multiplicity. The stabilizer of a row preserves the eligible columns. The corner and diagonal changes in §38.3 belong wholly to weight zero. The simple eight calculation includes the diagonal and each one-face neighbor at $1.337^2r^{16}$, and the rest at the reserved-edge prices of §24. The following are counts after **equality of the full signatures**, grouped by weight only for display. A mixed column includes both orders.

| Weight | $G$ | $X$ | $2FG$ | $GG$ | $2FX$ | Three shared edges in $2FX$ | $XX$ | One-face $XX$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|0|1408|13248|540672|1982464|5087232|41472|175509504|41472|
|1|1152|23616|36864|442368|755712|13824|185905152|110592|
|2|0|2976|0|0|0|0|2952192|13824|

Two windings require eight steps. In that case there are four steps in each of two fixed signed axes. Of 70 words from each start, eight have one cyclic run of four and repeat a vertex. Any proper closed segment must be such a run. Thus $3\cdot4\cdot2\cdot16(70-8)/8=2976$, counting an unoriented support once. Three windings require at least twelve steps.

These are outward ceilings in trillionths. The last column **excludes** the preceding table's three-edge subset.

| Weight | $FF$ | $2FG$ | $GG$ | $XX$ | $2FX$ off three shared edges |
|---:|---:|---:|---:|---:|---:|
|0|1700975044|1122688391|478926432|155270097|424898911|
|1|549720731|261189735|113803340|59465621|148019195|
|2|0|0|0|3374161|0|

To the last column add the constant of §31.3, $.015545r^{12}$ times the corresponding ordered subset size. The two ceilings are 18541478 and 6180493. For the mean term, sum multiplicities over the two weight classes **before** bounding by $2m_L\le40$ for each shortened support. A neutral six can arise from either class. Pay at the larger multiplier $1.13$ for both. This gives $1.13\cdot40\cdot1.4r^6a_6<.010735 a_6$ for positive $a_6$ and equality of the two zero terms otherwise.

Use $(\lambda,z)=(.656,.13)$ at weight zero and $(.767,.055)$ at weight one. At weight two keep only $P_{XX}$. The three constant ceilings of (102) are respectively 4432930388, 1301934564 and 3374161. Hence
$$
 P_{AA}\le .005738239113+.010735a_6
          \le .075752^2+.010735a_6.
$$
This calculation rebuilds the whole low price. In particular the off-contact $2FX$ total uses 572918106 after separate upward rounding.

### 40.3 One reserve and the remaining sum

Repeat the denominator estimate of §23.2 **in place of** (50), reserving $4/5$ of $a_6$. In that section's Cauchy denominator replace $10/12$ by $5/4$, since the scalar squared amplitude $1/4$ now draws on $1/5$ of the six weight. All adjoint and disjoint amplitudes are unchanged. The lower bound becomes $a\ge1.13819+.8a_6$. Use $s\ge a^2$ on the original positive four-period integral. With $\kappa,b$ as in (49),
$$
 .102265^2+b<.0081264(1.13819)^2,\qquad
 .010735(.102265/.075752)<.0081264(1.6)(1.13819).
$$
Consequently (73) suffices if $r'\le .102265-.075752-.002882=.023631$. Indeed apply weighted Cauchy with weights $.075752,.026513$ to $\sqrt{P_{AA}}+.002882+r'$. The linear six price is paid once. The quadratic term and $\Gamma$ are discarded. Nothing has been credited again from the separate probe estimate.

After the same deletions as (101), with the lower-degree correction of §41, the sufficient bound is
$$
 U_{\rm low}+U_>\le(558424161-457213574-47365478)10^{-12}
      =.000053845109.                                                \tag{103}
$$
This replaces (101). The upper bound on this sum remains to be proved. The computation covers the complete mixed square inside $A$ and uses (73) for its interactions with $O$. It does not use a trace bound in place of a signed covariance on an individual rectangle.

Run **node WindingClassesOfTheShiftedWilsonSquare.cjs** in the probe directory of §37.5. It checks the hashes of the two price sources and uses their actual functions. Its output for $FG$ gives first-slot counts and two-order prices. The other mixed column gives two-order counts and prices. The final checks use integer fractions. They check the calculations conditional on the analytical estimates cited above.

## 41. Correction to the residual and a common cycle in the two slots

### 41.1 The missing indices

The restriction to $U_>$ in the last paragraph of §39 was too narrow. The table there pays only distance eight among the pairs whose larger degree is at most ten. Write $U_{\rm low}$ for the part of (99) with both degrees at most ten and distance at least ten. Then
$$
 U_{\ge8} = U_{\text{table 39}}+U_{\rm low}+U_>.
$$
Equations (101) and (103) above now show the corrected sum **$U_{\rm low}+U_>$**. Neither price suffices on the strength of the indicated estimate on $U_>$ alone. This changes no number or integral in (102). It changes what remains after the subtractions.

Here is a sublist of $U_{\rm low}$, together with an upper estimate. Write $X$ for a simple four-cycle, $L$ for a simple six-cycle, and $Y$ for a simple four- or six-cycle. Require that $X$ be vertex-disjoint from each of the others. Require that $Y,L$ be bond-disjoint with equal cut signatures. The assignments are $X+L$ and $X+Y$ on positive links. Use both orders. Impose one further test, the union of

* no elementary face meets both $Y$ and $L$ on bonds,
* $X,Y$ elementary squares and $L$ a planar one-by-two rectangle, all parallel, on three distinct layers of the third coordinate.

The common positive bonds recover exactly $X$. Deleting them recovers the two private components. In the two-ten case use $L$ in the first slot and enumerate ordered sixes, with no further factor. In the eight-ten case enumerate the six first and double. At every vertex of either assignment the bivalent invariant is unique. The two-component coordinate is the product of the two ordinary traces. Its Haar norm is one by independent private links in that slot. Thus the weight in the covariance square is exactly $r_1^{18}$ or $r_1^{20}$. The layer count has no additional choice of root or traversal.

These are $D,T_r$ with transpose or $T_r,T_r$, at distance ten or twelve. The odd mask of the change has that same size. The near, simple-ten and lower-distance deletions do not apply. No $K$ index occurs. The minimum fusion output is the union of the private components, satisfying vertex parity and even axis counts. Its $r^{12}$ alone exceeds the right side of (77). The larger strips have higher minimum degree. All four-component separation tests of §35.6 fail because $X$ occurs in both slots. Thus the sublist is disjoint from every earlier payment, including the shared six of §39.

### 41.2 Signed conditional estimate

Use lower case letters for the three fundamental traces in the original polynomial spatial law. For a private component $C$ write $m_C$ for its conditional mean over its complete link set. Given the remaining links $W$, the conditional numerator integrates the trace against the product $b_C$ of all incident factors, each physical face once. Its divisor is $z_C=\int b_C>0$. On the first branch the groups $Y,L$ share no incident factors, even if they meet a vertex. The held law is $\rho_0 z_Y z_L\,dW/q$. The common $X$ is held. Thus
$$
 \operatorname{Cov}_\pi(xl,xy)=\operatorname{Cov}_\pi(xm_L,xm_Y).
$$
On the second branch **only when the first fails**, integrate $L$ alone. Every connecting face then belongs to $b_L$ and reads the held $Y$. The held law is $\rho_0 z_L\,dW/q$, and the identity is
$$
 \operatorname{Cov}_\pi(xl,xy)=\operatorname{Cov}_\pi(xm_L,xy).
$$
In each case the expression on the right includes the covariance of the outer means. Apply ordinary covariance Cauchy to that expression.

Here are the prices on the same marginal. Use $J_X=1.22$ for the square and $1.038$ for the line. These bound the conditional second moment on freeing $X$, by §13.1 and the line's four independent unaries with their index-two bound. Write $d_C$ for the number of bonds of $X$ on a face meeting a bond of $C$, and use
$$
 H_X(0)=J_X,\qquad H_X(1)=H_X(2)=H_X(3)=2.006,\qquad H_X(4)=4 .
$$
At the middle values integrate one unaffected bond of $X$. The factor is bounded by $1+3(.335)+10^{-6}$ by the one-bond calculation. This bond changes neither $m_C$ nor its normalizer. At four use the pointwise trace bound. In particular
$$
 \pi(x^2 m_C^2)\le\min\{J_X M_C^2,H_X(d_C)\pi m_C^2\}
$$
with $M_C$ the supremum in §35.5. The first bound uses the unconditioned second moment of $x$ after taking the supremum.

Use $b_C^*$ for the numerical upper bound on $\pi m_C^2$, the minimum of $M_C^2$ and $u_C^2+s_C^2$ in §35.5, replaced at squares and lines by $.563^2$ and $.179^2$ from §39.2. For the first branch the $Y$ price is the preceding minimum with $b_Y^*$ substituted. Subtract $.045$ from it only if $X,Y$ are both elementary and $d_Y=0$. Indeed their integrated joint mean is at least $.47053^2-.092^2$ by conditioning on both complete squares, using covariance Cauchy on the outer means. Its square exceeds $.045$. For the $L$ price, use $J_X M_L^2$ if this is smaller than $H_X(d_L)s_L^2$. Otherwise use
$$
                    H_X(d_L)(s_L^2+\ell_L^2),\qquad \ell_L=\pi l.
$$
For the second branch use $\min(J_X M_L^2,H_X(d_L)b_L^*)$ and $\min(4J_X,1.22 H_X(d_Y))$. Here $Y$ is an elementary square. In the second bound on $\pi(x^2 y^2)$ the available $X$ integrations leave $y$ unchanged.

### 41.3 Count, normalization and original ratio

Run **node OneSharedFourCycleInTheUnshiftedWilsonCovariance.cjs** next to the checker of §40. The six orbits are the five transitive classes of §35.5. The list of four-cycles contains the 240 distinct supports, with the four choices of origin and the two traversals identified. The code takes one representative of each six orbit, and enumerates all choices of $X,Y$ directly against it. Permutations of the three bit pairs, their internal swaps and the bit flips preserve all the tests and prices. Thus their multiplicities apply also with $\ell_L^2$ left symbolic. For each six, the coefficient of $r_1^6\ell_L^2$ uses $r^{12}$ or $r^{14}$ with $r=.23527$ after factoring off the **actual** $r_1^6$.

There are 49431552 ordered eight-ten entries including transposes, and 150440832 ordered ten-ten entries. The parallel sublist has 589824 in the forward order. Its numbers with zero, one and three connecting faces between $Y$ and $L$ are 393216, 147456 and 49152 respectively. The 294912 incidences are a geometry check only. The second branch prices each affected pair once, including the three-face cases. The parallel constant, already included, costs at most 535752 trillionths, of which a standalone ceiling of 475282 covers the connecting-face branch.

The two orders in the full sublist cost together at most
$$
                   .000009769342+.000555a_6 .                          \tag{104}
$$
The maximum linear coefficient comes from the bent six, at most $554918822$ trillionths. This uses one $a_6$ over all sectors. For the denominator replace the §40.3 reserve by $23/25$. In the reciprocal norm the scalar term becomes $25/8$ and the adjoint term is unchanged. Thus $a\ge1.138139+.92a_6$. Use weighted Cauchy on the three terms of (73) with weights $.075752,.002882,.023626$. The constant and slope checks are
$$
 .102260^2+b<.0081264(1.138139)^2,\qquad
 .102260\left(\frac{.010735}{.075752}+\frac{.000555}{.023626}\right)
 <.0081264(1.84)(1.138139).
$$
The slope of (104) is paid inside the last square and that of (102) inside the first. Write $U_{\rm left}$ for the **sum of entries**, not a difference of upper bounds, on the disjoint union of $U_>$ and $U_{\rm low}$ outside §41.1. The remaining sufficient comparison is
$$
 U_{\rm left}\le .023626^2-(457213574+47365478+9769342)10^{-12}
                 =.000043839482 .                                     \tag{105}
$$
The full denominator $F_{12}>0$, the omitted-tail correction and the single reserve in (49) are unchanged except for the division of the six contribution stated here. The square and mean credits of other estimates are not added. The preceding comparisons use the paper estimates cited here and exact integer checks. Equation (105) is open.
