# Wilson's stapled ladder on tori of arbitrary volume

Paper argument and exact finite checks, 27 December 2026. Base [615c4ab5](https://github.com/edwinboston1-svg/III/commit/615c4ab5cb2ede9106458465a810b7eafc3e7b18). Root numbers refer to the import lines in [Aperanton.lean](../../LEAN/aperanton/Aperanton.lean). The proofs below use existing source lemmas as stated. They are not new kernel verdicts.

## Scope and normalization

Use SU(2), the fundamental trace, and the **ordinary normalized 192-term transition** at every step. Put $M\ge2$, $J=r-k$, $L=2^J$, $N=LM$, $g=1+\log\beta$. The retained field $y$ at level $k$ has side $M$. Internal layers $i=1,\ldots,J$ have sides $2^iM$. The sharpness above layer $i-1$ is $a_{k+i-1}=\beta b_{J-i}$ with $0<b_-\le b_j\le b_+<\infty$. All constants can depend on these endpoints. Keep $\beta$ fixed throughout the ladder. The estimates do not presume a cold box.

Write $F=-\log W_k$ for root 845, `towerLevelWeight`, and $K$ for its second right derivative at 1 in a common Frobenius-unit colour. Write $Q$ for `towerKernel` at depth $J$. Use periodic sup distance $d$, $p_s(x,y)=(1+d(x,y))^{-s}$ and $T_s=p_{12}p_{13}+p_{12}p_{23}+p_{13}p_{23}$ with $p_{ij}=p_s(x_i,x_j)$. Weight norms below are entrywise, divided by the indicated weight. A constant in an $O$ bound is independent of $M,J,\beta$ unless otherwise stated.

**Result.** For sufficiently large $\beta$, all volumes, and
$$
                   2^J\le\beta^{1/46},                                      \tag{1}
$$
the following estimates hold.

* $\|K/\beta-Q\|_{p_{20}}\le C g^{40}L^{21}/\sqrt\beta$. This tends to zero even summed over the allowed depths.
* On the group ball $\sup_e\|y_e-1\|_F\le r_L=c L^{-24}$ the second and third ordered derivatives on unit link tests are bounded by $C\beta p_{20}$ and $C\beta T_{20}$. All-field first through third individual link bounds are $C_j\beta^j$.
* In `MixedLe` of root 2727, take $\delta=\beta^{-28}$, $r=r_L$, $R=\lceil C L^{13/2}g^2\rceil$. Inner and outer data are arbitrary. The same bound holds for larger $R$ with $0\le\rho\le R$.
* Consequently six members of `LevelBounds` hold with $w=p_{10}$. The seventh holds on mean-zero fields and with an arbitrarily small relative mass loss on all fields. Section 9 treats the **sign** of the remaining constant sector separately.

The side restriction in the earlier form note can be dropped entirely in this range of depths. It in particular covers all levels previously sought under $N\le\beta^{1/60}$. The earlier saved estimate was stated with $1/80$. This is a depth restriction, and the near-unit radius shrinks with depth. Neither is suitable for the full physical iteration.

**Schedule.** Roots 471, 492, 1501 and 2371 give
$$
 c_1=11 c_R/(24\pi^2),\quad
 \beta_m=b+m c_1\log2+\tfrac{51}{121}c_1\log(b/c_1+m\log2)+e_m,\quad e_m\to0,
$$
$$
 a_{\rm lat}=\ell/(2^m M_1),\qquad N_m=2^{1+K(m)+m}M_1.
$$
Here $b$ is the crossing parameter. In particular $\beta_m\asymp m$ and (1) covers the first $\lfloor(\log_2\beta_m)/46\rfloor$ steps from the finest field for every $K(m)$. The radius window $R a_{\rm lat}\le\delta_{\rm uv}/16$ extends to order $2^m$. Blocking all the way to such a radius needs order $m$ steps. The radius $R$ used for `MixedLe` is a collar width in retained units, distinct from that physical radius. No choice of the spacing correction $e_m=o(1)$ closes the depth difference. The schedule specifies the Wilson coupling, with the auxiliary block sharpnesses separate. The result covers every sequence in the interval above.

**Reading guide.** Section 1 gives the exact 192-label incidence and an ordinary Wilson bound $\beta E d_p<1.329$ uniform over all cubic sides $n\ge2$ and all $\beta>0$. Sections 2–8 address the retained law. Section 9 gives the fixed-side determinant tests. Section 10 checks the joint-face theorem and gives the weighted estimates for the static and forward laws.

## 1. Path count and Wilson energy

Identify SU(2) with the unit quaternions. Write $|X|^2=\operatorname{Tr}(X^*X)/2$ and $\langle X,Y\rangle=\operatorname{ReTr}(X^*Y)/2$. Thus $d_p=1-\operatorname{ReTr}U_p/2$, $|1-U_p|^2=2d_p$, and $\|1-U_p\|_F^2=4d_p$. For a link along $\mu$, root 469, lines 226–229 and 321–395, takes a transverse subset and a uniform ordering of the four axes. The letter word $w$ retains just the selected steps in that order. The path is $w,\mu,\mu,w^{-1}$ with the return at the other end. There are $1,3,6,6$ words of lengths $0,1,2,3$ of respective multiplicities $24,24,12,4$. Every labelled path has weight $1/192$. In particular the distribution is not uniform on the 16 words.

For $A=\sum_\gamma w_\gamma U_\gamma$ polarization gives
$$
 1-|A|^2=\sum w_\gamma |U_\gamma-A|^2
 =\tfrac12\sum_{\gamma,\gamma'}w_\gamma w_{\gamma'}|U_\gamma-U_{\gamma'}|^2.
$$
Deleting the last letter removes a strip of two longitudinal faces. Interchanging consecutive letters exchanges a face at each end. Each move has a two-face homotopy since immediate reversals cancel. At a single face the difference of the words is a left and right unitary multiple of $1-U_p$ up to reversal. Thus Cauchy–Schwarz gives the proposed $2a\sum_{\rm occurrences}d_p$ for $a$ face occurrences. In Frobenius **squares** both sides of the variance inequality acquire a factor two.

For reproducibility take a shortest path in this graph of words for each ordered pair. Use breadth first search with neighbours in the order terminal deletion, consecutive exchanges from left to right, then append an unused transverse axis in increasing order. This minimizes the cost in this move set. The raw counts are as follows.

| faces $a$ | 0 | 2 | 4 | 6 | 8 | 10 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| search |3264|8544|13728|8736|2592|0|0|
| via longest common prefix |3264|7488|8928|8640|5856|2304|384|

These are sums of products of the multiplicities over $192^2=36864$ labelled pairs. The corresponding $\sum_p\kappa_p=E a^2$ are $239/12$ and $745/24$. For the search the full list compresses as follows, with the origin at the doubled corner and axes $i,j,h$ distinct and transverse.

| plane | base | $\kappa_p$ per face |
|---|---|---:|
| $\mu i$ | $s e_\mu+u$, $s=0,1$, $u$ a subset of the other two transverse axes of size $0,1,2$ | $7/6,\ 9/16,\ 13/32$ |
| $ij$ | $s e_\mu+u$, $s=0,2$, $u=0,e_h$ | $139/288,\ 5/36$ |

To obtain the table, for a deletion of $i$ after prefix $v$ increment the two $\mu i$ counters at $\sum_{l\in v}e_l+s e_\mu$, $s=0,1$. For an exchange of $i,j$ use the same formula with $s=0,2$. Each increment is $a\,m(w)m(w')/192^2$. This recursion and the full enumeration are in [staples.py](staples.py). Folding by base parity over all coarse translates and all four link directions gives maximum $2(7/6)+4(139/288)=307/72$. Consequently
$$
 1-|A_\ell|^2\le\sum_p\kappa_{\ell p}d_p,\qquad
 \sum_\ell(1-|A_\ell|^2)\le(307/72)\sum_p d_p.              \tag{2}
$$

The lifted displacement is always $2e_\mu$. The difference loop has zero displacement in the universal cover even when a path crosses a seam. Each listed face projects to a legal periodic face. For fine side at least four the search has no repeated face within a pair. The common-prefix method has 96 ordered labelled pairs with repeats. On fine side two the path winds once, the relative loop still has zero winding and the end faces coincide. The search has 10560 pairs with repeats there. Fold by **addition** of all occurrences. The four-direction bound in (2) already folds by parity.

### The expectation on the actual finest law

Put $V=N^4$, $D=\sum_p d_p$, $Z(t)=\int e^{-2tD}$. The constant $e^{12tV}$ has been removed. For $\beta\ge1$,
$$
 \mathbb E_\beta d_p\le
 \frac{96V+(3V+1)\log(3\pi^3/8)+6\log\beta}{6V\beta}.        \tag{3}
$$
Indeed fix the tree of nonwrapping links $(x,i)$ with $x_j=0$ for $j>i$. It connects by successively setting coordinates in increasing order. Its $V-1$ links can be set to 1 by product Haar invariance, leaving $3V+1$ independent Haar variables in the reference integral. Restrict those to quaternion angle $\le\beta^{-1/2}$. By the density $2\sin^2\theta/\pi$ each costs at most the reciprocal of $8\beta^{-3/2}/(3\pi^3)$ in volume ratio. Telescoping gives $d_p\le8/\beta$, hence the lower bound $e^{-96V}(8\beta^{-3/2}/(3\pi^3))^{3V+1}$.

For the upper bound leave four wrap links $( (N-1)e_i,i)$ as parameters. First recover the other nonwrapping links in increasing coordinate sum. If $(x,i)$ is missing take the largest $j>i$ with $x_j>0$, and the $ij$ face based at $x-e_j$. The two $j$ links lie on the tree, the previous $i$ link is known. For the remaining wrapping $i$ links take any $j\ne i$ with $x_j>0$, again in increasing coordinate sum. Both $j$ links are nonwrapping and the preceding wrap is known. The $3V-3$ pivot faces are distinct since each completes a previously unknown link. Integrate in reverse order, dropping unused nonnegative deficits. Each integral in $Z(\beta/2)$ is
$$
 \frac2\pi\int_0^2 e^{-\beta u}\sqrt{u(2-u)}\,du
 \le \sqrt{2/\pi}\,\beta^{-3/2}.
$$
Jensen gives $\beta E_\beta D\le\log Z(\beta/2)-\log Z(\beta)$. Translation and permutation invariance give (3). In particular on the two-loop tori $E(1-|A_\ell|^2)\le(239/12) E d_p=O(1/\beta)$. The $6\log\beta$ finite-volume term is retained. This argument applies to the ordinary finest law. A typical integrated estimate cannot be substituted for one conditional on an arbitrary exterior.

### Audit of the other axial order and improved pressure constant

Write $n$ for the periodic side, $m=3V+1$, $N_p=6V$ and
$$
 z(b)=\int e^{-2b(1-\operatorname{ReTr}U/2)}dU
     =\frac2\pi\int_0^2 e^{-2bu}\sqrt{u(2-u)}\,du.
$$
The earlier-coordinate order works as well. Here are the elimination details, including the wrapping cases.

1. Take exactly the nonwrap $k$ links with earlier coordinates zero. Starting at zero and setting coordinates in descending order reaches every vertex. Each nonzero vertex has a unique parent obtained by decreasing its first nonzero coordinate. This is a tree of $V-1$ edges. Root the gauge at 1. Conditional on tree links, the changes to all other links are independent left and right Haar translations. The tree variables integrate to 1 for a gauge-invariant integrand. The triangular coordinates below refer to the remaining product Haar measure.
2. Keep as parameters all wrap $\mu$ links with earlier coordinates zero. These number $n^3+n^2+n+1$. For each other free $(x,\mu)$, take the first nonzero earlier coordinate $k<\mu$. With $y=x-e_k$, the positive $k\mu$ face is
$$
       U_k(y)\,U_\mu(x)\,U_k(y+e_\mu)^{-1}\,U_\mu(y)^{-1}.
$$
Both $k$ links are tree links, even if $x_\mu=n-1$ and $y+e_\mu$ wraps. At decreasing $k$ then increasing $x_k$, $U_\mu(y)$ has been recovered or is a tree link or a seed. No wrap base is used in the first axis of a pivot. All first-pass faces are distinct by their axes and $y$.
3. In the remaining family for direction $\mu$ keep only the seed at $(n-1)e_\mu$, the coordinate-circle holonomy in this gauge. Order the later-coordinate tuples by increasing sum. For a nonzero tuple decrease any positive later coordinate $\nu$, giving $y=x-e_\nu$. Use the $\mu\nu$ face
$$
 U_\mu(y)\,U_\nu(y+e_\mu)\,U_\mu(x)^{-1}\,U_\nu(y)^{-1}.
$$
Here $y_\mu=n-1$, disjoint from pass one, and $y_\nu<n-1$. Both transverse links are nonwrap. They depend only on first-pass faces and the tree, since every predecessor of a nonwrap $\nu$ link has the same $\nu$ coordinate. Thus increasing $\mu$ works with this choice of spanning tree. With a wrapping transverse tree one would have to keep track of dependence on higher seeds. In this construction no such dependence enters. The pivot occurs inverted, preserving Haar. Distinctness again follows by recovering the newly solved link from the face. For $n=2$ the two parallel positive links in each square remain different variables, including at the seam.
4. Each pivot replacement conditional on its predecessors is $U\mapsto a U^{\pm1}b$ and hence exactly Haar preserving. Equivalently integrate in reverse order in each triangular change, first treating the seeds as parameters for pass one, then using the resulting coordinates in pass two. There are $m-4$ face coordinates and four circle coordinates. This gives $Z(b)\le z(b)^{m-4}$ and $z(b)\le(2\sqrt\pi b^{3/2})^{-1}$ by extending the upper gamma integral. The checks at $n=2,3,4,6$ find $45,240,765,3885$ distinct pivots in **each** elimination order.

For the proposed lower bound take radius in the normalized quaternion chord. A radius $r\le1$ ball has Haar mass at least $(2/\pi)\int_0^{r^2/2}\sqrt u\,du=\sqrt2\,r^3/(3\pi)$. With $r=1/(4\sqrt b)$ every plaquette costs $2b d_p\le1$. Thus for $b\ge1$, $c_0=\sqrt2/(3\pi)$, the proposed
$$
 Z(b)\ge (c_0/64)^m b^{-3m/2} e^{-N_p},\qquad
 \frac{E_b D}{N_p}\le\frac{1+(m/N_p)\log(64/c_0)+(6/N_p)\log b}{b}
$$
follows from $bE_bD\le\log Z(b/2)-\log Z(b)$. In fact $z(b/2)\le\sqrt{2/\pi}\,b^{-3/2}$, so dropping its constant is legitimate. This improves (3).

**A stronger lower bound.** Tilt each of the $m$ free Haar links independently by $e^{-12b d_e}/z(6b)$, where $d_e=1-\operatorname{ReTr}U_e/2$ in the chosen gauge. Under the tilted product law the mean of a link and of its inverse is $\rho I$ with $0\le\rho\le1$ by rotational invariance and pairing opposite scalar coordinates. Tree links have mean 1. A plaquette uses distinct variables for $n\ge2$, hence its expected deficit is $1-\rho^k\le k(1-\rho)$ for its number $k$ of free links. Every free link occurs in six plaquettes, so $E_{\rm tilt}D\le6 E_{\rm tilt}\sum d_e$. Jensen applied after the exact change of measure gives
$$
 Z(b)=z(6b)^m E_{\rm tilt}\exp(12b\sum d_e-2bD)\ge z(6b)^m .
$$
**Audit of the constants.** Root 845, `towerLevelWeight_top`, gives exactly `wilsonBoltzmann4D` on the finest field. [Root 1690, lines 146–204](../../LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean) defines `deficit` as $2-\chi(U_p)=2d_p$ and uses the weight $e^{b\sum\chi(U_p)}$. Thus $Z(b)$ is the repository partition function times $e^{-12bV}$ and the parameter $b$ in this subsection is the actual $\beta$, unrelated to a block ratio.

For $u\ge0$, $\sqrt{(1-u/2)_+}\ge1-u/2\ge1-u$. Integrate against $u^{1/2}e^{-12bu}$ to infinity, including the negative tail. The gamma mean is $1/(8b)$. Writing $A_0=\sqrt{2/\pi}$ gives
$$
 z(6b)\ge A_0(12b)^{-3/2}(1-1/(16b))\ge A_0(12b)^{-3/2}(1-1/(8b)).
$$
Keep the upper prefactor $z(b/2)\le A_0 b^{-3/2}$ as well. For $b\ge1$, use $h=7/8$ with the proposed minorant or $h=15/16$ with the stronger one. Then
$$
 \frac1V\log\frac{Z(b/2)}{Z(b)}\le
 C_V(h)=(3+1/V)\log(12^{3/2}/h)+[2\log(\pi/2)+6\log b]/V,
 \quad E_b d_p\le C_V(h)/(6b).                               \tag{3a}
$$
Indeed $A_0$ occurs to power $-4$ in the ratio. For $V\ge\max(16,\log b)$ these give $b E_b d_p<2.981$ and $<2.945$, respectively. The schedule satisfies $V/\log\beta_m\to\infty$. The following refinement removes this volume condition.

### Keeping the four circle holonomies at both couplings

For every periodic cube of side $n\ge2$ and every $b>0$, the ordinary law satisfies
$$
        b E_b d_p<1.329,\qquad b E_b(1-|A_\ell|^2)<26.470.     \tag{3b}
$$
The corresponding bound on the unhalved trace deficit is $2.658/b$. The squared Frobenius path variance is twice the quaternion variance. This proof uses a pressure comparison that also gives a stronger input to (22).

Let $r=3V-3$, $f=r/(6V)$, $H_i$ the four directed coordinate circles based at 0 and
$$
 B(H)=\sum_{i<j} d(H_iH_jH_i^{-1}H_j^{-1}),\qquad
 I(s)=\int_{\mathrm{SU}(2)^4}e^{-2sB(H)}\,dH.
$$
Here $d(U)=1-\operatorname{ReTr}U/2$. Under reference Haar the $H_i$ are the four remaining seeds and are independent of the $r$ pivot holonomies. We need both sides of the following comparison for $0<a,\tau<1$.
$$
 Z(b)\ge z(6b)^r I(b n^2),\qquad
 Z(ab)\le z((1-\tau)ab/f)^r I(\tau ab/n^2).                  \tag{3c}
$$

**Lower comparison.** Fix the four seeds and use a background equal to $H_i$ on every wrapping $i$ link and 1 on every nonwrap link. This respects all tree links and the four prescribed seeds. Its only possibly nonidentity plaquettes are at intersections of two wraps, $n^2$ for each pair, with product the corresponding commutator. On each of the other $r$ free links set $U_e=U_e^0 W_e$ with independent $W_e$ having the previous trial law. If a face has $k$ fluctuating links and background product $P^0$, its expected deficit is
$$
 1-\rho^k(1-d(P^0))\le d(P^0)+k(1-\rho).
$$
Inversion changes the order of factors but preserves the scalar mean of the noise. Each link is used just once on a given face and $\sum k=6r$. The same Jensen cancellation now leaves $z(6b)^r e^{-2bn^2B(H)}$ conditionally in the reference integral. Integrate the seeds with Haar.

**Upper comparison.** For each pair of axes tile the lifted $n$ by $n$ coordinate square at 0 by its unit faces. The paths taking the two directions in opposite orders have products $H_iH_j$ and $H_jH_i$. Interchanging consecutive steps $n^2$ times uses each face in this plane once. The two-path Cauchy–Schwarz inequality above gives $d([H_i,H_j])\le n^2\sum_{p\text{ in plane}}d_p$. The six planes have disjoint face sets. Hence $B(H)\le n^2D$. This also holds for every image of the construction under translations and axis permutations.

Let $P_g,H_g$ denote the pivot set and circles transported by such a symmetry $g$. Write $D_{P_g}=\sum_{p\in P_g}d_p$. A reversed face has the same deficit. Transitivity on the $6V$ faces gives $\operatorname{avg}_g D_{P_g}=f D$ pointwise. Thus
$$
 D\ge\operatorname{avg}_g\big[(1-\tau)D_{P_g}/f+\tau B(H_g)/n^2\big].
$$
Monotonicity then convexity of $x\mapsto e^{-2abx}$ bounds the integrand by the average of the separate exponentials. Each Haar integral factors by the triangular coordinates for that *one* symmetry. No independence between different pivot systems is needed. This proves (3c).

**Comparison of the two circle integrals.** For a Haar quaternion $H=(s,x)$ the radius $R=|x|$ has density $4u^2/(\pi\sqrt{1-u^2})$ on $(0,1)$ with independent uniform direction. Its distribution function $F$ satisfies
$$
 (4/(3\pi))u^3\le F(u)\le u^3 \qquad(0\le u\le1).
$$
The lower bound drops the denominator. For the upper bound $F(u)/u^3$ increases to 1 by substituting $v=ut$ in the defining integral. Direct quaternion multiplication gives $d([H_i,H_j])=|H_iH_j-H_jH_i|^2/2=2|x_i\times x_j|^2$. Thus the integrand decreases in each radius for fixed directions, and $B$ is homogeneous of degree four in the simultaneous radial scaling.

For $0<\lambda\le1$ and nonnegative decreasing $h$, layer cake on intervals $[0,u]$ gives
$$
 E h(R)\ge (4/(3\pi))\lambda^3 E h(\lambda R).
$$
Indeed $F(\lambda v)\ge (4/(3\pi))\lambda^3F(v)$ for $0\le v\le1$, and $u\ge\lambda$ is covered by $F(\lambda)$. Apply this separately in four independent radii and integrate directions. With $\lambda^4=c$ it gives
$$
 I(cs)/I(s)\le (3\pi/4)^4 c^{-3}\qquad(0<c\le1).
$$
Here $c=\tau a/V$. In particular the quotient has no remaining factor of $b$, including for fixed small tori. This comparison does not require a nondegenerate Hessian at commuting quadruples.

**Constants.** By $v=2tu$ in the one-link integral, $t^{3/2}z(t)$ is increasing, since only $\sqrt{(2-v/(2t))_+}$ in the rescaled integral depends on $t$. Therefore $z(t)/z(6b)\le(6b/t)^{3/2}$ for $0<t\le6b$. Set $\tau=2/(3V-1)$, so $6f/(1-\tau)=3-1/V$. Combining the two quotients gives
$$
 \begin{aligned}
 V^{-1}\log E_b e^{2(1-a)bD}
 &=V^{-1}\log[Z(ab)/Z(b)]\le P_V(a),\\
 P_V(a)&=\tfrac92(1-1/V)\log((3-1/V)/a)
  +\frac{4\log(3\pi/4)+3\log(V(3V-1)/(2a))}{V}.               \tag{3d}
 \end{aligned}
$$
For $1/4\le a<1$ and $V\ge16$ the right side decreases in $V$. Indeed $V^2\partial_V P_V=\tfrac32\log((3-1/V)/a)+15/2+3\log2-6\log V-4\log(3\pi/4)<0$ by $\log12<3$, $\log2>2/3$ and $V\ge16$. Jensen and cubic symmetry give $bE_b d_p\le P_V(a)/(12(1-a))$. At $a=11/40$, $P_{16}(a)<11.561$, so this last ratio is below $1.329$. Multiply by $239/12$ in (2) for (3b). On the actual growing schedule one may also use $a=3/10$ to get $\limsup_m\beta_m E_{\beta_m} d_p\le (15/28)\log 10<1.234$. The finite bounds are checked by rational series enclosures in [verify.py](verify.py). The pressure estimate is for the ordinary law before reveals. The higher moment argument in Section 10 uses the full ratio and the closed-tile theorem separately.

### One conditional link

Let $v$ be the coarser link, $a=\beta b$, $u=|A|$ and $t=\langle v,A/u\rangle$ when $u>0$. The negative log transition, with the **full** normalizer, is
$$
 \beta h+\ell(2\beta b u),\qquad
 h=2b(u-\langle v,A\rangle)=bu|v-A/u|^2,\qquad
 \ell(\lambda)=\log\!\left[\tfrac2\pi\int_0^2 e^{-\lambda s}\sqrt{s(2-s)}\,ds\right].
                                                               \tag{4}
$$
Set $h=0$ at $u=0$. Uniformly $-Cg\le\ell\le0$ by integrating to $(1+\lambda)^{-1}$. Near $u=1$ its first four derivatives in the link coordinates are bounded independently of $\beta$. Indeed the $j$th raw moment of $s$ in the normalized integral is at most $C_j(1+\lambda)^{-j}$ by the same lower bound and a gamma integral. Log derivatives are the corresponding signed cumulants. Also $\mathbb E[\beta h\mid U]\le3/2$ in the forward normalized transition. Weighting the gamma density of shape $3/2$ and rate $\lambda$ by the decreasing function $\sqrt{(2-s)_+}$ can only decrease its mean, by the independent-copy covariance identity. This proves the bound including the zero-average case. It will only be used before conditioning on a retained field.

## 2. A local deterministic estimate for the 192 paths

The energy in a set of anchors is the sum of $2d_p$ at finest anchors and $h$ from (4) at step anchors. Denote this nonnegative measure by $E$. An anchor is the base of the plaquette or the coarse link in its own lattice. Measure positions in retained units, dividing layer $i$ coordinates by $2^i$. A top cell groups all coordinates projecting by integer part to the same retained site. All interactions have bounded range and bounded degree per individual link. A cell has $\le C L^4$ variables and terms.

Here is the point at which root 2904 needs an extra argument. Temporarily choose one common offset among **all sixteen** and one ordering for the entire coarse plaquette. Use as frame the ordered path to that offset. For its $\mu$ edge move the $\mu$ letter, if present, to the end of the frame at both endpoints. It cancels against a longitudinal step at the far end and supplies a step at the near end. The resulting path is precisely the ordinary one with the $\mu$ bit erased. Under uniform sampling this is the required 192-term law.

Let $B$ be the mean before moving the letter, $A$ after. An adjacent exchange has one face at each end. The expected number of occurrences per link is $2\cdot3/8=3/4$ since both specified bits have to occur in the specified order. At a fixed fine face the load summed over coarse links is at most $11/48$. For a pair $\mu,\nu$ the swap base has both these bits zero. Of the 384 choices, for a fixed moving axis, fixed end and specified preceding transverse subset of size $0,1,2$, the counts are $22,10,6$ respectively. To check, with both bits present and $\mu$ before $\nu$, the other active letters before $\nu$ are exactly that subset. With zero extra active letters there are 12 orders, with one there are 4 with it after $\nu$ and 8 before, with two there are 2 with both after, 2 for each specified singleton before, and 6 with both before. Hence the counts $12+8+2=22$, $8+2=10$, and $6$. Multiply by two ends and two possible moving axes and divide by 384. This calculation is also checked in [verify.py](verify.py).

Use $\ell^2$ norms over the indicated anchors, counting each face once. By Cauchy–Schwarz on the measure of occurrences,
$$
 \|A-B\|_2\le\sqrt{(3/4)(11/48)}\,P_f,\qquad
 P_f^2=\sum_{p\ {\rm fine}} |1-U_p|^2.                         \tag{5}
$$
Here and below restrict the right side to all needed finer anchors. For the common-frame product the frames cancel. The square of side two costs the sum of four fine face distances. Squaring and averaging yields an $\ell^2$ bound $P_f$ for the mean product deficit in norm. Indeed the Cauchy factor is 4, and for each of four quarter locations every fine base occurs once over coarse sites and offsets with weight $1/16$.

Suppose all fine plaquettes used, including those in the strips between the paths and the corner, have distance $\le s$. Each path is within $Cs$ of the corner by its strip and the exchanges. Its squared deviations summed over links and averaged over choices are $\le C P_f^2$ by bounded incidence. The error in replacing the mean common-frame product by the product of means has $\ell^2$ norm $\le CsP_f$. Expand about the means. Linear terms average to zero and every higher term has one deviation bounded by $Cs$ and another estimated in square sum. Also $1-|A|\le1-|A|^2$ and the latter is a path variance. Its $\ell^2$ norm is $\le CsP_f$ by the same argument. Thus $|A|\ge1/2$ for small $s$ and the error from $A/|A|$ to the actual retained link has square sum bounded by $C\sum h$. Products of contractions telescope, with operator norm for the sum over four edge errors at most $\sqrt{4\cdot6}$ by incidence. We obtain
$$
 P_c\le(1+\sqrt{24(3/4)(11/48)}+Cs)P_f+C\sqrt{\sum h}.         \tag{6}
$$
All bounds hold on subsets, taking their enlarged dependencies on the right. In particular no independent choice of four offsets was used for the cancellation.

Put $q=7/2$, $S=q+3=13/2$. Choose $s$ small so the first coefficient is strictly below $2^{q/2}$, possible since $1+\sqrt{33/8}<2^{7/4}$. Start at a single layer-$i$ face and enlarge its dependencies successively, doubling the radius and adding a fixed constant in each finer lattice. A ball of radius $C2^{j-i}$ at layer $j$ contains all required terms. If the total cone energy is at most $c(2^{J-i})^{-q}$ then (6) applies throughout. Indeed iteration from the finest end bounds the norm at each layer by $C 2^{q(J-i)/2}\sqrt{E_{\rm cone}}$ by a geometric sum, below $s$ for small $c$. If the threshold fails use $|1-U_p|\le2$ for the starting face. Thus at all energies
$$
 |1-U_p|^2\le C2^{q(J-i)} E_{\rm cone}(p).
$$
For fixed $i$ each finer anchor belongs to boundedly many such cones, by the spacing of the layer-$i$ corners. Modulo reduction only decreases the number of distinct possible origins. Hence the same bound holds summed over any set of layer-$i$ faces with $E$ taken on the union of their cones.

For the forward ordinary ladder, (3b) and (4) give at a layer $j$ steps from the finest
$$
 E_{\rm law}\, d_p^{(j)}
 \le C\,2^{(4+q)j}\frac{1}{\beta}.              \tag{7}
$$
Indeed a cone uses at most $C2^{4j}$ terms. Apply (2) at that layer to bound the mean path variance. This supplies a bound on geometric fluctuations under the forward law. It does not give the same estimate at every conditioned exterior.

**In the tree gauge.** Let $X(D)$ be the sum of $|1-U_e|^2$ over all internal links in a set $D$ of top cells and $Y(D)$ the same sum for the retained links. Superscript $+$ denotes thickening by a fixed absolute distance, which can increase from line to line by a fixed amount. Then
$$
 X(D)\le C L^S E(D^+)+ C L^3 Y(D^+),\qquad
 |1-U_e|^2\le C L^q (E(\{x\}^+)+Y(\{x\}^+)),                 \tag{8}
$$
where $x$ is the cell of $e$. To see this, compare each fine link with the step lift of its parent. The within-block tree paths close a loop inside the block, or one across two blocks using the reverse corner path. Adjacent interchanges and cancellation of opposite steps fill this bounded loop by a bounded number of local faces, exactly the geometry of root 2906, `near_blockLift`. The corner-to-parent discrepancy is at most $C(\sqrt h+\sum |1-U_p|)$ locally by the strip bound and (4) when $|A|\ge1/2$. Otherwise a local face has order-one deficit by that same strip bound. The error of this comparison has layer-$i$ square sum $\le C 2^{q(J-i)} E(D^+)$, enlarging by $O(2^{-i})$ at each step plus a bounded cone. The lift repeats a parent link eight times on the crossing face and is 1 elsewhere. In the square-root norm sum the errors propagated by $8^{(i-j)/2}$ from $j$ to $i$, then sum the squares over $i$. This gives $CL^{q+3}$ on energy and $CL^3$ on the initial data by summing the propagated initial term separately. For an individual link follow a single ancestor with no factor eight and sum a geometric series. Tree fixing here is the product Haar change of variables with the retained endpoints fixed from root 2762, `level_eq_chain`. The estimates concern its actual free coordinates.

## 3. Conditional local tail under the pinned ladder

Write $B=L^{49/8}$, $\delta_0=c_0/B$ with $c_0$ sufficiently small, and $t=q+2(49/8)=63/4$. A cell is bad if some internal coordinate has distance from 1 greater than $\delta_0$, with constant changes of this threshold allowed. Suppose the retained field is within $c L^{-24}$ throughout a ball of radius
$$
                    D_0=\lceil C L^S g\rceil
$$
about the cell. Uniformly under **any fixation outside this ball** in the product tree coordinates,
$$
 \Pr(\text{bad cell})\le \exp(-c\beta L^{-t}).                  \tag{9}
$$

Here is the replacement proof. By (8) a bad cell forces energy $\ge u=c_2 L^{-t}$ in a fixed inner ball. Form nested balls separated by a fixed width greater than twice the interaction range plus the thickenings in (8). Write $E_j$ for the energies in these balls. For some consecutive pair
$$
 E_{j+1}-E_j\le c_3 L^{-S} E_j.
$$
Otherwise the starting lower bound grows by $(1+c_3L^{-S})$ each time, exceeding $CL^4(1+D_0)^4$ after $C L^S g$ layers. The upper bound follows from bounded individual energies and (1). If the ball exhausts the torus, repeat it with an empty shell. Choose the replacement boundary midway between the radii. All anchors in the inner ball that involve free variables are affected or are constant zero there. In particular every finest plaquette and step interaction anchored there is included in the conditional action, counting terms with all internal links on trees too, which can be added as constants.

For each possible cut, fix the exterior of the cut and replace every free coordinate inside by an independent Haar variable in the ball of radius $\beta^{-1/2}$ at 1. The total energy of the replacement in all counted terms is at most
$$
 C L^S(E_{j+1}-E_j)+C (L^3+L^4)(1+D_0)^4 r_L^2
       + C L^4(1+D_0)^4/\beta .                             \tag{10}
$$
It follows by bounding each changed interaction by the sum of the squared distances of its inputs from 1. This is Taylor's inequality near 1 and boundedness away. Inputs have bounded multiplicity. Unchanged exterior inputs in crossing terms belong to a band whose thickening lies in the shell. The inside-only terms obey the same bound. In (10) the ratio of the retained term to $u$ is at most $C c^2 g^4 L^{-9/4}$. The logarithm here cannot be used for fixed $L$. Choose the number of layers instead to be $C L^S (1+\log L)$ in the replacement proof. This suffices since both the energy ceiling on that smaller ball and $1/u$ are polynomial in $L$, and it stays inside the stated $D_0$. The ratio for the actual cuts is bounded by $C c^2 (1+\log L)^4 L^{-9/4}$, uniformly small after choosing $c$.

Take $c_3$ small. The conditional Haar volume and all log normalizers cost at most $C L^4(1+D_0)^4g$ in the exponent. Its ratio to $\beta u$ is at most $C g^5 L^{183/4}/\beta=o(1)$ by (1). The replacement energy is therefore $\le E_j/2$ for large $\beta$. For a fixed exterior admitting an original field in this event, **every** such original field has conditional energy exceeding every replacement by at least $u/2$, because (10) applies with that original field. This gives the probability by dividing the two integrals. The number of cuts is polynomial and absorbed in (9). No estimate of the probability of the exterior was used. By conditioning successively, (9) multiplies for cells separated by more than $2D_0+O(1)$ in a clean retained region.

## 4. A bound for the inverse in retained distance

Use exponential coordinates with a Frobenius orthonormal basis. Let $P$ be the sum of the nonnegative energies in §2, without $\beta$. At zero the Hessian of $P$ is the classical chain with bottom curl and the $b$-weighted squared linear discrepancies. Indeed the differential of $A/|A|$ at the constant configuration is the average of the word differentials, and $2b(1-\langle v,A/|A|\rangle)$ has precisely this Hessian in the stated units. Let $H$ be its internal block in the tree gauge. Use the weighted absolute row norm with weights $e^{\gamma d}$ measured in retained units. For a sufficiently small fixed $\gamma>0$,
$$
          \|H^{-1}\|_{\rm row,\gamma}\le C B.                 \tag{11}
$$
The same bound holds on columns by symmetry.

To prove this, successively complete squares starting at the finest layer. Each diagonal block in the resulting differences $x_i-W_i x_{i-1}$ is the one-step matrix with the exact remaining tower at level $i$, restricted to its free links. Its inverse has an exponential row sum in layer-$i$ units uniformly in the remaining depth. This follows from root 2786, specifically `towerChainMat_ge` and `sum_abs_towerChainMat_exp_le` in the chain model, with step count one. Concretely use `TheModelOfAChainOfBlockStepsAndTheExponentialDecayOfItsSolutions4D`, lines 1768–1869. The one-step gap and exponential row sum are uniform. Conjugate by $e^{\epsilon d(\cdot,z)}$ in the layer units, whose commutator costs $\le C\epsilon$ by the exponential row and column bounds. The conjugated inverse has bounded operator norm for small $\epsilon$. Reading a column and summing with half the exponent proves the assertion.

The inverse triangular transformation from a difference at layer $i$ to layer $j\ge i$ is exactly the minimizing lift with that layer-$i$ test, by uniqueness in the tree gauge. Thus `exists_treeLift` and `TreeLift.whole` in root 2805 bound each entry by
$$
 C(1+j-i)2^{j-i}\exp[-c\,d_j(x,2^{j-i}z)/2^{j-i}].
$$
The same applies if the source at $i$ is restricted to the free links. The weighted row sum costs $C(1+J)L$, up to a further factor $1+J$ on summing over the layers, since the source centres are spaced by $2^{j-i}$. The column sum costs at most $C(1+J)^2L^5$ by summing over all fine sites. These estimates follow by counting at most $C(1+s)^4$ centres in a ball of scaled radius $s$ and $C2^{4(j-i)}(1+s)^4$ targets. Multiplying the triangular inverse, the inverse diagonal and its transpose in the appropriate order gives $C(1+J)^4L^6\le CB$. The full minimizing lift of a retained link has weighted column sum $CL^{5.1}$ and weighted supremum $CL^{1.1}$ by the same count. At $J=0$ there is no inversion to perform.

On a ball of radius $O(\delta_0)$, every Hessian row of $P$ changes by $C\delta_0$ in this norm. Indeed each term involves boundedly many links, $|A|$ stays away from zero, and the derivatives through order four are bounded by constants. The normalization terms in (4) and the logarithmic Haar Jacobians contribute $O(1/\beta)$ in the normalized Hessian. With $c_0$ small, the internal Hessian is therefore $\ge c/B$ there and the weighted inverse bound persists by a Neumann series. These gap bounds apply to principal submatrices as well. The weighted inverse estimate (11) itself is used on the full torus.

## 5. Exponential mixing through a clean band

We give the details since a high probability of cleanliness in one box alone is insufficient for summability on arbitrary tori. For two bounded functions $f,h$ supported at cell sets $I,O$, use either two sets of bounded size at distance $d$ in a globally near retained field, or the two sides of a clean retained annulus of thickness $d$ and inner radius $\rho$. Allow a fixed enlargement of each support. The estimate needed is
$$
 |\operatorname{Cov}(f,h)|\le C\|f\|_\infty\|h\|_\infty
         (1+\rho+D_0)^4 e^{-c d/D_0}.                       \tag{12}
$$
Use $\rho=0$ for bounded supports. In that case the supports can each have several separated components. The right side also applies if $O$ is the entire distant exterior. The following argument uses only finite-dimensional conditional integrals.

**First, a clean constrained integral.** Freeze arbitrary subsets of coordinates at values within the clean threshold. For the other internal links impose this threshold independently at each link. In exponential coordinates the domains are Euclidean balls. Include the Haar density in the potential $V$ in these coordinates. For terms involving a free link all the data must be clean. The Hessian is $\ge c\beta/B$ and its absolute rows and columns are bounded by $C\beta$ with bounded range. For two smooth functions supported at single bounded neighbourhoods their covariance is at most
$$
 C(B/\beta)e^{-c\,d/B}\|\nabla f\|_\infty\|\nabla h\|_\infty,
$$
where gradient norms are Euclidean. Here is a proof. Add steep convex one-coordinate walls to a global extension. Extend the local action as its degree-two Taylor polynomial at 1 plus the remainder multiplied by a smooth cutoff in each involved link equal to 1 on the balls and 0 beyond twice their radii. The remainder and first two derivatives cost $C\beta\delta_0^{3-j}$ for order $j=0,1,2$ for the leading action. Use the same procedure on the smooth log terms. Bounded degree makes the same gap valid globally by (11). Use, for example, smooth convex radial penalties zero on the balls and positive off them with bounded second derivative before multiplication by the wall parameter. Under the diffusion with drift $-\nabla V$ and noise $\sqrt2$, a derivative of the flow satisfies $\dot D=-V''D$. Conjugating by $e^{\epsilon d(\cdot,I)/B}$ changes the generator by operator norm at most $C\epsilon\beta/B$, since the wall terms commute. Integrate the squared norm inequality to bound the weighted flow by $e^{-c\beta t/B}$, also with the opposite exponent. The covariance formula follows by differentiating $\int h P_t f\,e^{-V}/Z$ and integrating by parts from $0$ to $\infty$. Convergence follows by synchronous contraction, and dominated convergence of the confined integrals removes the walls. Boundary derivative tests can be extended with polynomially bounded gradient by cutoff. Only polynomial prefactors are needed below.

**Two copies.** Take independent replicas at the same retained field. Mark cells bad in either copy, including every such cell, and always mark the two support regions and all cells outside the clean retained band. For annuli include buffers of width $2D_0+O(1)$ at both ends in the terminal regions so every other cell has (9). Enlarge all marked sets by a fixed interaction width. Freeze both replicas on this enlarged set $P_0$. Remaining variables in both copies are integrated over the clean balls. Each frozen variable read by the remaining integrals is clean, since the fixed enlargement exceeds the interaction range. Classification by the union of the two bad sets is invariant under interchanging the two values independently at any frozen cell. The restrictions on the other cells are product constraints. Thus all domain restrictions used in this disintegration are respected by the interchanges.

For clarity, apply finite-group averaging over independent swaps at each frozen cell. Given their unordered data the signs have weights given by the two frozen action factors and the product of two clean integrals with the assigned boundary values. This follows by summing the joint density over the swap orbit, including multiplicity for equal values. One can keep the original ordered pair as reference and average over the group, avoiding a measurable choice of order. The signs change the difference $f_1-f_2$ by a minus sign if the whole first support is swapped. The same holds for $h$.

Write $G$ for the logarithm of one remaining clean integral, as a function of its frozen boundary cells, dropping terms with no remaining variable. For two distinct boundary cells at distance $s$, its mixed oscillation (the alternating four values) is at most
$$
                         C\beta^C e^{-c s/B}.                  \tag{13}
$$
Indeed interpolate each cell on segments in the coordinate balls. Differentiating twice gives the expected mixed action derivative, zero beyond the interaction range, and the covariance of the two first derivatives just bounded. Each cell contributes $O(L^4)$ individual terms with polynomial gradient bounds. The estimate holds for all interpolated data. Other frozen values not read by the integral need no interpolation.

Order the boundary cells. Telescope $G$ from boundary zero by turning on one cell at a time. In the increment for cell $i$, first retain only earlier neighbours within distance $D_0$ and set the rest to zero. Restore the others in increasing integer shells $s>D_0$. By (13), the shell increment has absolute value $\le C\beta^C(1+s)^4e^{-cs/B}$ and is supported in the ball of radius $s$ about $i$. Pair each increment with its copy. Each paired term is invariant under flipping all signs in its support. Short terms, including the frozen action, can be kept as deterministic connections between frozen sites at distance $\le 2D_0+O(1)$. Tie each entire terminal set internally. For a long paired term $U$ in the log density, expand its weight into the two nonnegative choices
$$
                         e^{\inf U}+(e^U-e^{\inf U}).
$$
Only the second choice joins the frozen cells in the supporting ball. Given signs and data, choices are independent with second-choice probabilities $\le\operatorname{osc}U$. By increasing the constant in $D_0$ they are $\le e^{-c' s/B}$ uniformly. Conditional on a set of choices, flipping any connected component preserves the weight. The replica identity $2\operatorname{Cov}(f,h)=E[(f_1-f_2)(h_1-h_2)]$ now bounds the covariance by twice the product of suprema times the probability of a connection.

**Counting.** Partition each periodic axis into intervals of lengths between $D_0$ and $2D_0$, using one interval if shorter. Contract bounded enlargements of the two terminal sets. Every other frozen cell lies within a bounded number of blocks of a block containing a bad cell. The probability that $n$ prescribed distinct blocks away from terminals each contain a bad cell is at most
$$
 [C D_0^4 e^{-c\beta L^{-t}}]^{n/C}.
$$
Greedily choose a subfamily separated by more than $2D_0$ in site units, losing a bounded factor by the grid count. Union over the witness cells and copy and apply the conditional version of (9) successively. A fixed bounded strip of blocks at the ends can be absorbed into the terminals.

For long choices group centres by block and $s$ by $j=\lfloor s/D_0\rfloor\ge1$. By adding independent uniforms at all candidate centres, these events are dominated by independent marks of radii $C(j+1)$ in block units with probabilities $\le C D_0^5 e^{-c'jD_0/B}$. They can be taken independent of the bad blocks by conditioning on the original replicas first. Thus for arbitrarily small fixed $\epsilon$, and large $\beta$, a specified list of distinct bad blocks (radius index 1) and distinct long marks has probability at most $\prod \epsilon e^{-10 j}$, changing the numerical 10 upward if necessary. A connection implies a simple path of such objects with consecutive centres at distance $\le C(j+j')$. The sum of its indices is at least $c d/D_0-C$ by the triangle inequality. For a given sequence the number of choices at a step is $\le C(1+j)^4(1+j')^4$. Starting from the inner terminal costs at most $C(1+\rho+D_0)^4(1+j)^4$ choices. For bounded supports start separately from each component. Charge $e^{\sum j}$ and sum the remaining geometric series using $C\epsilon\sum_{j\ge1}(1+j)^8e^{-9j}<1/2$, allowing both types. This proves (12), including small distances by the trivial covariance bound.

For `ExchangeFour` interpolate first the inner links along shortest group arcs. The derivative of the free energy is the mean of the top action derivative, which is the same local observable under both exterior choices and bounded by $C\beta(1+\rho)^4$. The change in this mean can be bounded without a factor for the total number of exterior links. Cut at the outer end of the clean annulus just inside the changed exterior. The interior conditional law depends only on a boundary layer of fixed thickness by finite range. Freeze the layer and interpolate between any two of its values. The differentiated conditional expectation is a covariance with the derivative of the crossing terms, supported in a layer with $\le C L^4(1+\rho+R)^4$ links. Its supremum is at most that count times $C\beta$. The proof of (12) applies unchanged inside the cut with these fixed exterior data, because all cells whose terms read them were in the terminal buffer. Outside-only terms cancel. Integrate the two interpolations and average over the two boundary laws. This gives
$$
 |\Delta_{\rm in}\Delta_{\rm out}F|
       \le C\beta^C(1+\rho+R)^{12}\exp(-c R/D_0)
$$
for $R\ge C D_0$. If there is no outside the difference vanishes. Choosing $R\ge C D_0 g$ gives the stated $\beta^{-28}$ for all $\rho\le R$.

## 6. Removing the long length from local derivative bounds

For the derivative estimates only, assume all retained links are near 1. The length $D_0$ in (12) is too expensive if used directly with weight 20. The following second comparison avoids that loss.

Use global stereographic coordinates on each copy of $S^3$ with the antipode deleted, scaled to have isometric differential at 1. They agree with exponential coordinates to second order at 1. Haar density is proportional to $(1+c|x|^2)^{-3}$ and has a finite second moment. All link maps in these coordinates have bounded derivatives through order four. Use these coordinates for the internal links in this section. Write $V$ for the exact action including the Haar Jacobian, and $V_c$ for its global quadratic plus cutoff extension as constructed in §5, now without walls. Only internal variables are extended. With $G=H^{-1}$, and changing the constant in the clean threshold in (9) to fall inside the region of equality, we have
$$
 \|G(V_c''/\beta-H)\|_{\rm row,\gamma}\le1/4,
 \quad
 \sup_i E_V |(\partial_i V-\partial_i V_c)/\beta|
       \le C\beta^C e^{-c\beta L^{-t}}.                        \tag{14}
$$
For the latter, the event of inequality involves only a bounded number of links per coordinate. The derivative of $V/\beta$ is bounded globally by differentiating the original smooth integral in (4), using bounded word lengths, even at $A=0$. The derivative of $V_c/\beta$ grows at most linearly in the neighbouring coordinates. For a single stereographic coordinate the conditional density relative to Haar is $\le C\beta^3$. Indeed the original conditional log density has Lipschitz constant $C\beta$ on the group by the same calculation. Integrate in a ball of radius $\beta^{-1}$ around a maximizer. Cauchy–Schwarz, the finite second moment and (9) prove (14).

Use the diffusion with generator
$$
 {\cal L} f=\beta^{-1}\operatorname{Tr}(G\nabla^2 f)
       -\beta^{-1}\langle G\nabla V_c,\nabla f\rangle .
$$
It is symmetric under $e^{-V_c}$. Its flow Jacobian has weighted row norm $\le e^{-3s/4}$ at time $s$ by the integral equation for the identity drift plus the perturbation in (14). Indeed after factoring $e^{-s}$ the row norm grows by at most $e^{s/4}$ by Gronwall. The transpose gives a weighted column estimate on gradients. Integrating the diffusion identity against $e^{-V}$ and integrating by parts gives, for a bounded smooth local observable $f$,
$$
 |E_V f-E_{V_c} f|\le C\beta^C e^{-c\beta L^{-t}}\sum_i\|\partial_i f\|_\infty .
$$
In detail the derivative of $E_V P_s f$ is $E_V\langle G(\nabla V-\nabla V_c)/\beta,\nabla P_s f\rangle$. Sum the **individual derivative suprema** using the row bound on the flow and (11). For this use a deterministic entrywise majorant of the flow, obtained by iterating its integral equation with $|G|$ and the entrywise supremum of $|V_c''/\beta-H|$. That supremum has the same row estimate because the perturbation is finite range with bounded degree. The integrations by parts follow first with spatial cutoffs and then by the first moment bound. Synchronous contraction and the finite moments give the limit at infinity for each finite volume. The identical covariance formula under $V_c$ with gradients paired by $G/\beta$ gives decay $CB e^{-\gamma d}/\beta$ times the products of the gradient sums.

In particular for products of at most three individual top derivatives of the original action the prefactors in these inequalities are polynomial in $\beta$, independent of the volume. These derivatives involve only the outer link exponent. For two disjoint tests the connected term is their covariance. For three, separate an isolated test from the other two and use
$$
 \operatorname{cum}(a,b,c)=\operatorname{Cov}(a,bc)
        -E b\,\operatorname{Cov}(a,c)-E c\,\operatorname{Cov}(a,b).
$$
At least one test is at distance $\ge d/2$ from both others when the diameter is $d$. In the derivatives of $F$ any direct action derivative involving two distinct retained links vanishes, by (4). Repeated-link terms are covered by the same split. Combining with (12) shows that for $j=2,3$ and diameter $d$ beyond a fixed constant,
$$
 |D^j F|\le C\beta^C
 \min\{e^{-c d/D_0},\ e^{-c d}+e^{-c\beta L^{-t}}\}.            \tag{15}
$$
These estimates are for ordered right derivatives, for which the quotient rule yields the same covariance and cumulant terms with the original ordering inside each factor. Thus for every fixed $p,A_0$, $(1+d)^p |D^j F|\le\beta^{-A_0}$ beyond $C(p,A_0)g$. Use the second bound to $C' D_0g$ (a polynomial distance) and the first thereafter. This division of distances is essential.

## 7. Stationary directions and third derivatives

Let $x_*(y)$ solve the internal stationary equations for $P$ near zero. The fixed point map $x\mapsto x-GP_x(x,y)$ contracts on the small sup ball by the same row argument. Its displacement of zero is $\le C B r_L$, well inside that ball. Thus $\|x_*\|_\infty\le C B r_L$ and $x_*(1)=0$. Along one unit top right direction take its lifted direction $W_i$ to be the corresponding top direction and the minimizing first variation at $x_*$. Use right coordinates at $x_*$ and keep the Lie directions fixed while differentiating. Stationarity means the mixed classical second derivative with every vertical test is zero, also in right coordinates since the change-of-coordinate correction is paired with the zero internal gradient. The weighted column sum and supremum of $W_i$ are at most $C L^{5.1}$ and $C L^{1.1}$ respectively. Indeed (11) and the inverse identity give the difference from the unit lift bounded by
$$
 C B^2 r_L L^{5.1}\quad\hbox{in weighted column sum},\qquad
 C B^2 r_L L^{1.1}\quad\hbox{in weighted supremum}.
$$
For the first estimate multiply the local Hessian difference, of row and column size $C B r_L$, by the unit lift and the new inverse. For the second use the row bound with weight about the source. The conversion between right and coordinate components costs $O(B r_L)$ relatively. The bounds at zero were proved after (11).

**Moments.** In each coordinate replace the stereographic variable by a bounded smooth truncation equal to it on the clean ball, with derivative bounded by a constant, and put $\xi_i=x_i^{\rm trunc}-x_{*,i}$. For $p=2,4,6$,
$$
                         \max_i\|\xi_i\|_p\le C_p\sqrt{B/\beta}.       \tag{16}
$$
Set $G_*=(P_{xx}(x_*,y))^{-1}$ and $m_p=\max_i\|\xi_i\|_p$. For each row the $L^p$ norm of $\xi-G_*\nabla V/\beta$ is at most
$C B(\delta_0 m_p+\beta^{-1}+\beta^C e^{-c\beta L^{-t}/p})$.
This follows by Taylor at $x_*$ on each clean neighbourhood, (4) for the bounded log derivatives, (9) on its complement and the global boundedness of the truncated field and the normalized gradient. Multiply the row attaining the maximum by its own $\xi_i^{p-1}$ and integrate. Integration by parts in the gradient term differentiates only coordinate $i$, costing $\le C_p B m_p^{p-2}/\beta$. Hölder bounds the rest by the displayed estimate times $m_p^{p-1}$. Absorb $C B\delta_0$ and solve the quadratic, proving (16).

Let $\mathcal A$ denote the actual **group** action including the transition log normalizers, before the coordinate Jacobian. Denote lifted derivatives by $S_i,H_{ij},T_{ijk}$ in increasing order of degree, and use a superscript $*$ for right derivatives of $P$ at the stationary point on the same lifts. Changing the free Haar variables by successive right translations in the integral yields exactly
$$
 \begin{aligned}
 F_{ij}&= E H_{ij}-\operatorname{Cov}(S_i,S_j),\\
 F_{ijk}&=E T_{ijk}-\operatorname{Cov}(H_{ij},S_k)
   -\operatorname{Cov}(H_{ik},S_j)-\operatorname{Cov}(H_{jk},S_i)
                         +\operatorname{cum}(S_i,S_j,S_k).
 \end{aligned}
$$
For each ordered derivative the fields are kept fixed at their chosen values in the differentiated identity. This follows by differentiating the integral at an arbitrary retained field with those fixed vertical directions, for which the vertical integral of a derivative is zero, and applying the quotient rule.

For one, two and three directions the absolute sums of the relevant local coefficient products cost $C L^{5.1}$, $C L^{6.2}$, $C L^{7.3}$ respectively by using a column sum and the remaining suprema. Bounded incidence lets each direction range over a bounded neighbourhood. Therefore
$$
 \begin{aligned}
 \|S_i-\beta S_i^*\|_3&\le C L^{5.1} B,\\
 \|H_{ij}-\beta H_{ij}^*\|_2&\le C L^{6.2}\sqrt{\beta B},\\
 E|T_{ijk}-\beta T_{ijk}^*|&\le C L^{7.3}\sqrt{\beta B}.
 \end{aligned}                                                   \tag{17}
$$
For the first line subtract the linear terms of the Taylor expansions **before** absolute values. Their sum vanishes by the vertical equations. The local quadratic remainders cost $\beta m_6^2$ by (16). The other two lines use first-order remainders. For the bad neighbourhoods use the truncated Taylor polynomials and the crude $C_j\beta^j$ bounds on the actual local derivatives obtained by differentiating the compact log integral. Their polynomial costs are absorbed by (9). This uses local probabilities only. All higher derivatives of the leading action used here are taken inside the smooth region $|A|\ge1/2$.

It follows that $F_{ij}/\beta$ and $F_{ijk}/\beta$ differ from the corresponding classical entries by at most $C L^{21}/\sqrt\beta$. For example the covariance in order three has exponent $6.2+49/16+5.1+49/8<21$ after taking out $\sqrt\beta$, and the cubic score term costs $L^{3(5.1+49/8)}/\beta$ after division, absorbed using (1). The classical entries equal the derivatives of the stationary value. To verify the third identity differentiate the Hessian on two minimizing lifts. Derivatives of their internal directions pair with a vertical argument in the stationary Hessian, hence vanish. Right-frame derivatives of the lifted fields are vertical since their retained components are fixed. This proves the ordered formula even for repeated links.

**Uniform classical third bound at 1.** Denote the classical stationary value at depth $j$ by $P_j$ and the least constant for its unit third derivatives in $T_{20}$ on a given box by $D_j$. Its second derivative at 1 is the exact $Q_j$, bounded in $p_{20}$ uniformly by the tower kernel estimate. Its first derivative there is zero. For fixed $m$ split off the first $m$ steps by stationary elimination. The remaining term in the third derivative is the third derivative of $P_{j-m}$ on the three exact lifts at layer $m$. All kernel terms on the first $m$ layers cost $C_m T_{20}$ by the exponential lift estimates and bounded incidence. Indeed factor $e^{-c d_{\rm diam}}$ from two tails by the triangle inequality and sum the remaining half tails. At each fixed $m$ this also bounds $D_j$ uniformly for $j<m$ by using Wilson at the bottom.

Apply root 2804 `abs_rightDers_three_gauged_le`, lines 1447–1467, with $n_0=M$, $\Lambda=1$, $m\ge12$, $U=1$, the isometric inclusion of the Lie algebra and the three colours of the tests. The pair distances are the retained distances, precisely the corner distances divided by $2^m$. The lifts satisfy `GaugedLift` by `gaugedLift_of_treeLift` in root 2861 with $S=\sqrt{\mathrm{chainConst}}(1+24m)$ and $G_1=\mathrm{liftGaugeNum}$. One subtlety is that the classical function was defined only locally. For this application take the genuine finer $F/\beta$ at fixed depth and side and send $\beta$ to infinity, holding the ratios fixed. It has `GaugeFun` by root 2799. Its derivatives at 1 converge by (17), which used no uniform classical third estimate. In finite dimension one can take the maximum over the compact unit test balls and the finite sites in the two hypotheses at 1. Their constants tend to those of $P_{j-m}$, with ordered derivatives expanded link by link. This proves the application without extending a local gauge identity. Thus
$$
 D_j\le \mathrm{treeFactor}\,D_{j-m}+C_m+
                  \mathrm{treeLow}\ \mathrm{towerPow}.
$$
Fix $m$ by `exists_treeFactor_le` so the coefficient is at most $1/2$. Iteration on each residue class proves a uniform bound. The physical derivatives at finite $\beta$ have not been used as an induction hypothesis.

For nearby $y$ the classical second and third entries differ from their values at 1 by $\le C B^2 r_L L^{7.3} e^{-c d_{\rm diam}}$. This follows by inserting one lift difference at a time and using the weighted estimates above, or changing a local derivative by $C B r_L$. The power $2(49/8)+7.3-24$ is negative. At zero the classical entries also have a crude $C L^{7.3}e^{-c d_{\rm diam}}$ estimate by the same local sums. Now use (17) to distance $C g$ and (15) farther out. Since $T_{20}\ge(1+d_{\rm diam})^{-40}$, the weighted remainder costs $C g^{40}L^{21}/\sqrt\beta=o(1)$. This proves the derivative assertions, including the unit form approximation. The case $J=0$ follows directly from the four-link plaquettes.

## 8. From the unit estimate to the form recursion

Write $\eta=Cg^{40}L^{21}/\sqrt\beta$. Use the largest allowed $L$ in a chain. This is $O(g^{40}\beta^{-1/23})$. The sum over all admissible depths is also $o(1)$. The exact symmetries at share one are gauge, translations and permutations (root 2799). Conjugation kills the first derivative, and the gauge identity linearized there kills gradients. The first derivative also removes the commutator in a pair of ordered derivatives. By root 2855 the colour pairing is the Frobenius product times $K$, so $K=2\,\mathrm{unitKer}(F,\mathrm{su2Axis})$ in the convention of root 2873. The signed reflections in the joined ladder hold at share zero.

For completeness, here is a short uniform large-side proof for the denominator. Denote the curl and anisotropy moments by $C,A$. For either of two consecutive tower kernels $Q$, the norm bound is uniform. For $v=e_1,e_1+e_2,e_1-e_2$ and $s=2\pi/M$, the symbol has norm $\le C_0 s^2$ and its zero symbol vanishes. Indeed constants lift to constants divided by two, and `sqrt_linkNormSq_kerCur_le` of root 2873 applies to the real and imaginary parts of the wave, with Maxwell multiplier norm $\le2s^2$. The real part divided by $s^2$ therefore reads the quadratic moment up to $O(s^2)$ by expanding cosines with the uniformly summable fourth moment. The moment entries are $-\tfrac12\sum_z Q_{(0,\mu),(z,\nu)}[z_a][z_b]$ in centred representatives. Symmetrizing in $\mu,\nu$ costs $O(M^{-4})$ by the sixth moment on the tie planes. The tests read $S_{00}^{11}$ and, by differencing the two signed tests and dividing by four, $S_{01}^{12}$. The desired numbers are $S_{00}^{11}+4S_{01}^{12}$ and $2S_{01}^{12}$.

At a coarse wave of real unit polarization $a$, use the pure fine wave at half frequency with amplitude $B(sv/2)^{-1}a=a/2+O(s)$, where here $B(p)$ is the linear staple multiplier. This follows from bounded path lengths and $B(0)=2I$. The discrepancy vanishes. Dividing by coarse volume the trial reads the fine symbol multiplied by 16 and tested at that amplitude. Putting it in tree gauge preserves the energy and leaves only the fine kernel current in the stationary equations. Its norm is $O(s^2 M^2)$ by the symbol bound. Completing the square with the one-step gap costs $O(s^4)$ per coarse volume. Thus the two moments each change by $O(1/M)$, since $16(1/2)^2(1/2)^2=1$. Telescope over the geometric series of sides down to Wilson, where the moments are $(1,0)$. This gives $C(Q)=1+O(1/M)$ uniformly in depth, and $C(Q)\ge1/2$ for $M$ sufficiently large. No all-side half-floor is used.

Put $s=C(K)/C(Q)$ and $E=K/s-Q$. Using the bounds $320,128$ of root 2782 and $P_0=\mathrm{towerPow}$ gives
$$
 |s/\beta-1|\le640\eta,\quad
 \beta/2\le s\le3\beta/2,\quad C(E)=0,\quad
 \|E\|_{p_{20}}\le(2+1280P_0)\eta,\quad
 |A(E)|\le128(2+1280P_0)\eta .
$$
Indeed $(s/\beta)E=K/\beta-Q+(1-s/\beta)Q$. This pays any fixed positive input thresholds of 2892 including $\rho_0\epsilon/2$ for the anisotropy for sufficiently large $\beta$. With preceding sharpness $\kappa$ the direct alternative costs at most $2(1+640P_0)\eta$ in normalized weight by the same subtraction. Thus the induction at fixed tolerances now has independent input at every admissible level. No replacement of the physical $a_j$ by $\kappa b_j$ is made. For a fixed $m$ the exact Schur residual also costs $C_m\eta$ per step. Indeed the one-step lift has uniformly summable exponential tails by §4. The internal perturbation has row norm $O(\eta)$ and power-20 entries. Matrix multiplication in that weight costs a fixed factor by splitting each convolution at half distance and summing the other weight. The inverse difference formula and Neumann series therefore give $O(\eta)$ for the change of the minimum at one step and $C_m\eta$ after $m$. This pays the full infinite-volume comparison needed within (1) without assuming the regional probability premise of 2883.

For `LevelBounds`, the first six entries now follow directly from Sections 5–7 and symmetry. For the common weight use $p_{10}$ since $T_{20}\le C p_{10}(x_1,x_2)p_{10}(x_1,x_3)$ by the triangle inequality. Expand tests in individual directions by multilinearity. On mean-zero fields $Z$ the difference of the two quadratic forms divided by $\beta$ is bounded by
$$
 (320+8\cdot128+4\cdot2000000\cdot128)\eta\ \|dZ\|^2 .
$$
This uses root 2777's mean-zero two-invariant estimate with the sixth weighted moment at most $128\eta$, the anisotropy energy at most $8\|dZ\|^2$, and $\|d^*dZ\|\le4\|dZ\|$ by the forward Fourier multipliers. Thus root 2786 gives the floor $\beta\,\mathrm{curlFloor}/2$ there. Translation invariance splits off constants without cross terms. For
$$
 D_{\mu\nu}=\sum_z K_{(0,\mu),(z,\nu)}
$$
the exact remaining tests are $D_{00}-D_{01}\ge0$ and $D_{00}+3D_{01}\ge0$, by the two eigenspaces of an axis permutation invariant matrix. The bound at zero frequency from root 2873 gives a loss at most $C\beta\eta M^{-5}\|Y\|^2$ on general fields. A cruder $128\beta\eta\|Y\|^2$ follows even from the row bound. Neither estimate determines a sign. A chart proof with this loss has to charge it in the curvature budget. In particular the condition $746560\alpha\le c$ in root 2727 is a further restriction on the next step. Uniformity of the chart parameters in a shrinking near-unit radius is also not automatic.

## 9. The physical constant sector at one step

Here is a direct finite check of the sign using the actual link normalizer. For one step, retained sides $M=2,3,4$ and $1/2\le b\le 2$, both constant eigenvalues are strictly positive for sufficiently large $\beta$ at each of these fixed sides. At $M=3,b=100$ both are strictly negative for sufficiently large $\beta$. This last test is on the same Wilson integral outside the stated working interval. It rules out a positivity theorem for arbitrary compact sharpness intervals, without settling the schedule.

**Reduction to a determinant.** Retain the constant commuting links $\exp(t a_\mu T)$ with $T$ Frobenius-unit, and use the flat fine background $\exp(t a_\mu T/2)$ transformed into the tree gauge by vertex transports from the cell corners. Its plaquettes are unit, its staples equal the retained links. The energy $P$ is zero. It is the unique zero in the tree slice. Flatness makes every staple equal the corner transport, and that transport is prescribed by zero mismatch. Within-block parallel transports are then fixed by the tree, and so is every crossing link. The internal Hessian is positive at $t=0$ by (11) and by continuity for small $t$. On the compact complement of a neighbourhood of the saddle $P$ has a positive lower bound uniformly at small $t$ and $b$ in the indicated compact set. Its contribution and two derivatives are exponentially small, using the polynomial derivative bounds of the full action, including at $A=0$.

In local right coordinates about this moving saddle the Haar density at zero is constant and each $\ell$ in (4) is evaluated at $2\beta b$, independent of $t$. After factoring out those constants and rescaling by $\sqrt\beta$, the integral converges in $C^2$ in $t$ to the Gaussian integral with the internal Hessian. Indeed $P$ and its internal gradient vanish at zero for all $t$, hence the two parameter derivatives of $P$ are $O(|x|^2)$ there. Derivatives of the residual normalizers are bounded by (4). The rescaled integrands through order two are dominated by a fixed polynomial times a strictly decaying Gaussian. This proves the asserted differentiated Laplace limit at **fixed** side. Its contribution to $F$ is $\tfrac12\log\det H(t)$ up to constant and $o_{C^2}(1)$.

On the universal cover trivialize the flat background by its parallel transports. This rotates the Lie coefficient of each link orthogonally, preserves the zero tree directions, and removes background matrices from each differential of a plaquette and staple after identifying endpoints. The new boundary condition across $M$ cells in direction $\mu$ is the adjoint action of $\exp(\pm M t a_\mu T)$. One real colour is fixed. In the other two colours, identified with a complex line, the rotation angle is $\pm\sqrt2 M t a_\mu$, since the eigenvalues of $T$ are $\pm i/\sqrt2$. Thus the complex frequencies are $p=2\pi n/M+\sqrt2 t a$ up to overall sign. The realification doubles the log determinant, cancelling the $1/2$. At one frequency let $F(p)$ be the matrix of the 96 fine curls on 49 free links of a cell, and $A(p)$ the four rows of the average path differentials. Every step crossing a cell boundary gives the corresponding Bloch phase. Define
$$
 H_b(p)=F(p)^*F(p)+b A(p)^*A(p),\qquad
 {\cal D}_M(b)=M^{-4}\sum_n \nabla_p^2\log\det H_b(2\pi n/M).
$$
The constant-sector matrix of $F$ converges to $2{\cal D}_M(b)$ by the preceding computation and division by the number of retained sites. No fine zero mode is omitted. Any rooted cell tree can be used because changing tree slices adds a gradient with zero corner values, leaving the curl and path sum unchanged. The change of free field coordinates has determinant of modulus one by triangular elimination along each tree, independent of the phase.

**Exact arithmetic certificate.** Run [flat_sector.py](flat_sector.py) with Python, NumPy and SymPy. It scales all rows by 192. It builds the curl and path stencils from the actual 24 orders and eight offsets, with a tree adding active axes in increasing order. For each permutation and conjugation orbit take $D=\det H_b$. The rank of $A$ is at most four, so $D$ and its first two momentum derivatives have degree at most four in $b$ by the row-minor expansion. Each curvature numerator $D^2(\log D)''$ has degree at most eight. The program evaluates these via $\operatorname{tr}(H^{-1}H''-H^{-1}H'H^{-1}H')$, retaining the minus from the two imaginary first derivatives. It uses the rational basis $1,\zeta_M$ for sides 3 and 4, the real representation for 2. Products in the two-dimensional rational representation have twice the real trace and squared real determinant. Integer triangular elimination solves each inverse with denominator the determinant, checked by multiplication. The fixed-width stencil operations have coefficients below $2^{40}$ by the counts and the ten interpolation values. Elimination and polynomial operations use unbounded integers.

Take the all-ones quadratic test divided by four, and the sum of the four diagonal tests minus that number, dividing the difference by three. These are the two eigenvalues after orbit averaging. Interpolate the determinants and both numerators, checking extra nodes, sum over orbits with their multiplicities and clear the positive squared denominators. For each resulting polynomial $P$ of degree $n$, every coefficient of $(1+x)^n P(1/2+3x/(2(1+x)))$ is strictly positive. This includes both endpoints and is a finite sign certificate. Evaluate the rational functions directly at 100 for the side-three sign reversal. The computation proves a sign for the limiting Hessian. Compactness of the interval and the uniform fixed-side $C^2$ limit give the physical assertions. No lower bound uniform in $M$ follows from this argument.

## 10. Thermal noise and geometric frustration on the actual path support

This section checks the inline Section 3 of SKYDIVE_WILSON_ROW_AND_PATH_20261227 and the weighted rough-face proposal. In this section $\beta$ is the **static Wilson** coupling.

### What survives conditioning

For an unrepeated link write $S_e$ for the six oriented staples in quaternion units, $Y_e=|S_e|-\langle q_e,S_e\rangle$ and $G_e=6-|S_e|$. Exactly
$$
                    Y_e+G_e=\sum_{p\ni e}d_p .
$$
For an open box replace 6 by the incident face count. The conditional Haar law of the link has exponent $2\beta\langle q_e,S_e\rangle$. On a set of links sharing no plaquette the conditional density factors given its complement and all its staples are fixed. If $S_e=0$ the noise is zero. Otherwise the law of $s=1-x_e$ is the gamma law of §1 weighted by the decreasing factor $\sqrt{(2-s)_+}$, now with rate $2\beta|S_e|$. The same covariance argument applied to $e^{c\beta|S_e|s}$ gives $(1-c/2)^{-3/2}$ for $0\le c<2$, including $\beta=0$ by direct evaluation.

The conflict degree is at most $6\cdot3=18$. On even periodic sides and open boxes use the eight colours $(\mu,\sum_{j\ne\mu}x_j\bmod 2)$, since opposite parallel edges in a plaquette differ by one transverse step and adjacent edges have different directions. This requires distinct links in the face, valid also at side two. For deterministic $w_e\ge0$ on distinct links, condition separately in each colour and then use Hölder across $K$ colours, giving
$$
 E\exp(t\beta\sum w_e Y_e)
 \le\prod_{e:w_e>0}(1-Kt w_e/2)^{-3/(2K)},
 \qquad Kt\max w_e<2,\quad t\ge0.                             \tag{18}
$$
The inline estimate is exactly the special case $t=c/K$, unit weights. This proof works conditional on any fixed revealed ordinary link values if every selected link remains unrevealed and the support and weights are measurable at that history. It also works at a nonanticipating decision-tree history by restricting to each realized cylinder of queried values. It fails as an argument for conditioning on a selected link itself or on further tests of the unobserved variables. In particular a fixed retained configuration inserts (4), a nonlinear function of several fine links. Absence of a common Wilson face no longer gives factorization. Integrating all coarser configurations out with no pins does recover the ordinary law.

For the search homotopy put $w_e=\tfrac14\sum_{p\ni e}\kappa_p$. Expanding the four incidences gives
$$
 \sum_p\kappa_p d_p\ \le\ \sum_e w_e(Y_e+G_e)
       =\sum_p b_p^{G} d_p,\qquad b_p^{G}=\sum_{e\in p} w_e.    \tag{19}
$$
The inequality holds because each face receives its own weight four times divided by four, plus other nonnegative terms. In particular the required links include links off the original words. The exact count after folding is

| fine side | distinct positive $w$ | $\max w_e$ | distinct positive $b^G$ | $\max b_p^G$ |
|---|---:|---:|---:|---:|
| even $\ge4$ |52|$7/8$|186|$1477/576$|
| 2 |40|$307/288$|84|$955/288$|

In both cases $\sum w_e=239/12$, $\sum b_p^G=239/2$. The counts result from adding each $\kappa_p/4$ at both edges of each orientation of $p$, then adding each $w_e$ to its six incident faces as in the script. The ranges in each coordinate for the resulting distinct face anchors have span at most three for the fine sides at least four (for a plane transverse to $\mu$ the longitudinal coordinate is between 0 and 2). Thus the side-four count persists. For side at least four the thermal bound allows $t<2/7$ with $K=8$. Reusing a link as a new independent thermal row would lose the maximum-weight condition.

### The repository joint hypotheses and the proposed product

[Root 863, lines 111–127](../../LEAN/aperanton/Aperanton/PlaquetteSetLargeFieldPerPlaquetteWeight4D.lean) gives the joint estimate for **every finite set** on sides divisible by four. Root 860 supplies the counting over 24 plane and transverse parity classes. The threshold in 863 is $s(1)-s(U_p)$, equal to $2d_p$ here. With $0<\delta\le2$ take the open quaternion angle ball of radius $\sqrt{\delta/768}$. Its four-link products have trace deficit at most $16(\delta/768)=2\delta/96$. It contains 1, and the trace is continuous, inversion and conjugation invariant and maximal at 1. The explicit per-face weight can therefore be taken as
$$
 q_\delta=\min\{1,\,[8(\delta/768)^{3/2}/(3\pi^3)]^{-2/3}
                                  e^{-\beta\delta/48}\}.        \tag{20}
$$
Indeed the floor constant is Haar mass to the power $-16/24$, and strict roughness implies the weak inequality of the theorem. The eventual two-loop sides satisfy the divisibility requirement.

Let $I_p=1_{\{d_p>\delta\}}$. Pointwise $d_p\le\delta+(2-\delta)I_p$. For $\lambda,b_p\ge0$ multiply out $\prod(1+(e^{\lambda b_p(2-\delta)}-1)I_p)$ and apply (20) to each subset including the empty one. This proves the slightly stronger version
$$
 E e^{\lambda\sum b_p d_p}\le e^{\lambda\delta\sum b_p}
                 \prod_p[1+q_\delta(e^{\lambda(2-\delta)b_p}-1)].   \tag{21}
$$
The proposed 2 in place of $2-\delta$ follows. This proof uses no independence. For the search average the multiplicities for $\kappa$ are $6,12,6,6,6$ for weights $7/6,9/16,13/32,139/288,5/36$ respectively. Their sum as weighted values is $7+27/4+39/16+139/48+5/6=239/12$. For the geometric sum in (19) use $b^G$, not $\kappa$. The product is not automatically bounded uniformly for $\lambda\asymp\beta$ at fixed $\delta$, because of the deterministic first factor.

### A stronger product-free bound at thermal scale

[Root 1690](../../LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean), `joint_moment` at 440, gives
$$
 E e^{(\beta/24)\sum_{p\in P}d_p}\le e^{C_*|P|/6},
 \quad C_*=8+6\log50,
$$
on sides divisible by four and $\beta$ at most the shortest side. Its `charge` equals $2\sum d_p$. Thus (20) may be minimized with $e^{C_*/6-\beta\delta/24}$. Its `retained_joint_moment` at 1015 has a different law and an additional price $132825600^j$ at depth $j\ge2$, assuming each sharpness is at least $\beta$. That assumption need not hold here. Root 1887, `full_box_moment`, uses sides divisible by sixteen and an $e^{C_\epsilon+\epsilon\beta}$ price. These are separate inputs.

Here is a direct improvement on the static law. On **even** sides, root 2292 [`ymExpect4D_closed_tile_chessboard`](../../LEAN/aperanton/Aperanton/ChessboardOfClosedTilesForSeveralFunctionsOnTheFourTorusAtEveryCoupling4D.lean) applies to the closed unit tile. For arbitrary $0\le s_p\le1$ write $m_z=\max_{p\subset z+[0,1]^4}s_p$. Then
$$
 \log E e^{\beta\sum_p s_p d_p}
       \le C_* \sum_z m_z \le 4C_*\sum_p s_p .               \tag{22}
$$
Use $\beta\le N$ on cubes for the original $C_*$. For all $\beta>0$ on any even cube one may replace $C_*$ by $C_{\rm W}=7.974$ and simultaneously increase the coefficient cap to $29/20$.

**Proof.** Use on each tile $z$ the function $\exp((\beta/4)\sum_{p\subset z+[0,1]^4}s_p d_p)$ pulled back by its coordinate reflections to the base tile. Each closed tile has 24 faces (six planes, four transverse corners). All its edges satisfy `closedTileLink 1` in the base coordinates. Reversals or changes of starting corner preserve the trace. Every periodic face belongs to exactly four tiles, including the side-two case with links distinguished by their bases. Thus the product on the actual tiles is precisely the desired exponential. Disseminate a *single* tile function over the whole torus as in that theorem. At every copy all coefficients are $\le m_z$, so the full product is bounded by $e^{\beta m_z D}$. By Hölder and root 1690 `full_moment` at 204 this has mean at most $e^{m_z C_* V}$. For the stronger version use (3d) at $a=11/40$ and Hölder with fraction $m_z/(29/20)\le1$. The log cost is at most $m_z V P_{16}(11/40)/(29/20)<7.974m_z V$ when $m_z>0$, and zero otherwise. The $V$th root and multiplication over $z$ prove (22). This argument uses continuous functions and needs no extension to indicator functions.

Consequently for a single staple at fine side at least four,
$$
 \begin{aligned}
 \log E e^{t\beta(1-|A_\ell|^2)}&\le(239/3)C_*t
                                 &&(0\le t\le6/7),\\
 \log E e^{t\beta\sum_e w_e G_e}&\le478 C_*t
                                 &&(0\le t\le576/1477).
 \end{aligned}                                                \tag{23}
$$
The second line even bounds the sum with $Y_e$ added. For all distinct coarse links with coefficients in $[0,1]$, folding (2) allows $t\le72/307$ in the first line with the right side multiplied by the sum of the coefficients. For arbitrary weights use (22) on their folded sum. Also (22) gives a further per-face roughness weight $\min(1,e^{4C_*-\beta\delta})$ by Markov. These prices need comparison before summing over a growing family of sets.

With $C_{\rm W}$ in (23), multiply each endpoint $6/7,576/1477,72/307$ by $29/20$. For instance a valid joint roughness weight is now $\min(1,\exp[(29/20)(4 C_{\rm W}-\beta\delta)])$. The full face sum is bounded for each fixed exponential argument strictly below the cap in (22), however many times its underlying paths traverse a particular link, provided the **folded** coefficient satisfies the cap.

For a single average and moderate $t$ one can reduce the cost further. The support table in §1 lies in two adjacent unit tiles with origins $0$ and $e_\mu$ relative to the doubled corner. Assign each face in the table to one such tile, using the corresponding longitudinal strip for a $\mu i$ face and the adjacent interior tile for either end face. Use these two tile exponents with the full weights $t\kappa_p$ and all other tile exponents zero. In a disseminated product each face occurs at most four times. Thus (3d) applies with coefficient at most $4(7/6)t$ for each tile. The two roots in the chessboard give
$$
 \log E e^{t\beta(1-|A_\ell|^2)}\le(28/3)C_{\rm W} t,
 \qquad 0\le t\le87/280.                                     \tag{23a}
$$
Here the even fine side is at least four. Both (23) and (23a) require an additional theorem beyond the first moment.

**Forward iteration.** For any distinct retained plaquettes $P$ after $j$ ordinary steps, (6) and the cone estimate, summed over their union, give
$$
 \sum_{p\in P}d_p^{(j)}
 \le C 2^{qj}\left(\sum_{\rm finest\ cone}d_p+
                         \sum_{\rm step\ cone} h_e\right).
$$
There are at most $C 2^{4j}|P|$ terms in the union. Under the forward law each step's distinct outputs factor given its input. By (4) and the gamma comparison, $E[e^{s\beta h_e}\mid U]\le(1-s)^{-3/2}$, $0\le s<1$. Starting from the last output integrate these bounds backwards, paying at most $3s$ in log per link for $s\le1/2$. Use (22) on the finest cone. Taking $s=c\,2^{-4j}$ yields
$$
 E \exp\!\left(c'\beta\,2^{-15j/2}\sum_{p\in P} d_p^{(j)}\right)
                \le e^{C' |P|}.                             \tag{24}
$$
Constants depend only on the ratio interval. This gives a different sufficient price from 1690 with improved asymptotic growth in $j$ and applies also for $b_-<1$. It gives a per-face roughness weight at this reduced exponent. It does not remove the cumulative scale loss at physical depth.

### Reveals, pins and sources

For a predetermined set and an ordinary revealed sigma field $\mathcal H$, the random conditional expectation of each exponential in (21)–(24) has the same bound **after averaging** the histories. With probability at least $1-\epsilon$ its conditional value is at most the displayed upper bound divided by $\epsilon$ by Markov. For a finite deterministic menu of possible supports or weights, allocate failure probabilities summing to $\epsilon$ before selecting. For a single event of probability $p>0$ one can divide its unconditional numerator bound by $p$. None of these steps gives the same bound at every history. A bound uniform over all pinned exteriors would already fail when the tested face itself has been revealed rough.

More explicitly, for inserted likelihood $H$ use $E[H e^X]/E H\le\|H\|_u(E e^{u'X})^{1/u'}/E H$, $1/u+1/u'=1$. For fixed one-step output pins $v_\ell$, the weight $H$ is the product of their normalized kernels. Each factor is between $e^{-4a_\ell}$ and $C(1+a_\ell)^{3/2}$ by (4) and the raw exponents in $[-2a_\ell,2a_\ell]$. Thus a direct worst-case charge is $\sum_\ell[4a_\ell+\tfrac32\log(1+a_\ell)+C]$ in log, often prohibitive. The upper factor alone omits the normalizing denominator of the conditional law. For an arbitrary signed insertion one first needs an actual positive reference or an absolute numerator and a separate denominator bound. The fixed-input kernel rows, the joint distribution after revealing a retained field, and the static Wilson rows of (18) are different laws. The replacement and mixing estimates in Sections 3–7 addressed the second law with the stated clean-region hypotheses. No static row estimate was applied to its hidden variables.

### A conditional estimate with a specified unrevealed region

There is a useful exception to the need to average ordinary exterior histories. It follows from the subsequent [root 2911, `exists_filling_of_box`](https://github.com/edwinboston1-svg/III/blob/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2/LEAN/aperanton/Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean) and a box version of the independent tilt. Here the revealed links must stay outside an explicit neighbourhood. The rate for small deficits is weaker than the unconditional estimate.

Use a translate of $[-R,R]^4$ embedded in the fine torus, $2R<n$. Use the source `InnerLink` convention. A link in direction $i$ starts in $[-R,R-1]$ along $i$ and strictly inside $(-R,R)$ in the other coordinates. Fix every other link with arbitrary values. Put $S_R=2\sum_{p\subset[-R,R]^4}d_p$, including faces on the boundary. This is precisely `boxEnergy`, since the squared defect from root 2907 is the squared norm of the difference between the two parallel transports across a square. All faces containing an inner link are counted. The conditional integral uses the density proportional to $e^{-\beta S_R}$, with the boundary-only terms cancelling. Let $M_R$ be the minimum of $S_R$ at that boundary. It exists by compactness and is continuous in the boundary values by uniform continuity of the integrand.

**Box comparison.** Put $l=2R$. Gauge only the $(l-1)^4$ interior vertices, fixing the incoming links along axis zero successively from the low wall to the last interior slice. The other vertices have gauge 1. Of the $4l(l-1)^3$ inner links this leaves
$$
 r_l=(3l+1)(l-1)^3
$$
free Haar coordinates. For each transverse link use the $0j$ square one step back along zero, processing slices in increasing order. The parallel predecessor is fixed on the low wall or already recovered. The two longitudinal sides are fixed by the gauge or lie on the boundary. The last longitudinal links run into the high wall. Recover them in increasing first transverse coordinate by the $01$ squares one step back in that coordinate. The predecessor starts on a side wall or is known and the two transverse links are known. These pivots have longitudinal base $R-1$, disjoint from all first-pass bases. Each substitution again preserves Haar. Hence the conditional reference partition function $Z_R(t)$ is at most $z(t)^{r_l}$. The argument for the lower bound in (3c), now centred at a gauge-fixed minimizer, gives
$$
 Z_R(\beta)\ge e^{-\beta M_R}z(6\beta)^{r_l}.
$$
A fixed boundary link need not have scalar mean. It is part of the background product and only the independent fluctuations are replaced by their scalar means. The count of incidences of fluctuating coordinates is $6r_l$.

Take $\epsilon=2^{-26}$ and $T_R=(1-\epsilon)S_R-M_R$. For every such exterior,
$$
 \log E[e^{\beta T_R}\mid\mathrm{exterior}]
 =\log\frac{e^{-\beta M_R}Z_R(\epsilon\beta)}{Z_R(\beta)}
 \le \tfrac32r_l\log(6/\epsilon)\le c R^4,
 \quad c=96\log(6/\epsilon).                                  \tag{25}
$$
This cancels the link logarithms even with a pinned boundary. It does not say that $M_R$ is small.

**Two ranges of shells.** Enlarge the constant in 2911 to $C\ge1$. For $R$ a power of two at least eight write $X=S_{R/8}$, $Y=S_R-X$. Extend the field to the integer lattice, for instance periodically. The filling changes only inner links and gives $M_R\le Y+C\min(Y,Y^{4/5})$. Consequently
$$
 (1-\epsilon)X\le T_R+\epsilon Y+C\min(Y,Y^{4/5}).
$$
For $Y\ge0$ the last term is bounded both by $CY$ and by $\epsilon Y+A$, $A=C^5\epsilon^{-4}$, by splitting at $(C/\epsilon)^5$. Rearrangement gives each of the following recursions
$$
 (1-\epsilon)X\le u(1-\epsilon)S_R+(1-u)(T_R+B),
 \quad (u,B)=(q,0)\text{ or }(h,A),
 \quad q=\frac{C+\epsilon}{1+C},\quad h=\frac{2\epsilon}{1+\epsilon}.
$$
Here $q$ is a shell contraction local to this paragraph. Let $H=8^4$, so $q\ge1/2$, $q<1$, $hH^2<1/2$. Take an integer $J\ge0$ counting shells, independent of the tower depth, and $R_i=4\cdot8^i$ up to $i=2J$. Require $2R_{2J}<n$ and leave **all** inner links of that largest box unrevealed. Use $q$ for $i=1,\ldots,J$ then $h$ for $i=J+1,\ldots,2J$. Expanding from the inside out gives the outer coefficient $q^Jh^J$ and weights $w_i=(1-u_i)\prod_{k<i}u_k$ on $T_{R_i}+B_i$. They sum to $1-q^Jh^J$. In particular the constant $A$ is charged with weight at most $q^J$.

Given the outer exterior, (25) holds in expectation for each nested $T_{R_i}$ by conditioning first on its own exterior. Use Hölder with weights $w_i$, giving the spare weight to 1. This incurs at most $c\sum_i w_i R_i^4$ in log, without independence or a positivity assumption on $T_{R_i}$. Now $S_{R_{2J}}\le24\cdot9^4 H^{2J}$ by counting all six planes and using $2d_p\le4$, and
$$
 \sum_i w_i R_i^4\le4^4 q^J H^J
  \left(\frac{H}{qH-1}+\frac{H}{1-hH}\right)
 \le4^4 q^J H^J(3+2H).
$$
Thus for $K=24\cdot9^4+A+c4^4(3+2H)$ the genuine conditional bound is
$$
 \log E[e^{(1-\epsilon)\beta S_4}\mid\mathrm{exterior}]
       \le K q^J(\beta+H^J).                                  \tag{26}
$$
The index 4 denotes half side. For $\beta\ge1$ take $J=\lfloor\log_H\beta\rfloor$. The outer half side is at most $4\sqrt\beta$, which fits eventually on the two-loop tori. With $\alpha=-\log q/\log H>0$ the conditional mean of $S_4$ is at most $2K\beta^{-\alpha}/[(1-\epsilon)q]$. This gives a power with an existential exponent, since the filling constant is existential.

**Actual support.** Centre the boxes on the doubled corner of a tested link. All faces with positive $\kappa$ are contained in the two tiles used in (23a). The extra incident faces for $b^G$ extend this set by at most one in any coordinate. Both sets fit in the inner box. Pointwise (2) and (19) give
$$
 1-|A_\ell|^2\le (7/12)S_4,\qquad
 \sum_e w_e G_e\le (1477/1152)S_4.
$$
Here $w_e$ are the link weights of (19). Thus (26) applies to the two observables with respective exponential rates $(1-\epsilon)\beta\,12/7$ and $(1-\epsilon)\beta\,1152/1477$. It holds also for an ordinary partial reveal restricted to exterior links, by the tower property.

For a fixed rough threshold $0<\delta\le2$, one may instead choose $J$ fixed so that $2Kq^J\le(1-\epsilon)\delta$ and take $\beta\ge H^J$. Then each central rough face has conditional probability at most $e^{-(1-\epsilon)\beta\delta}$ by (26), since $S_4>2\delta$. For a fixed family of distinct faces with all their required neighbourhoods unrevealed, greedily select base points at periodic sup distance greater than $2R_{2J}$. Each selection removes at most $6(4R_{2J}+1)^4$ candidates. Conditional iteration over the selected disjoint boxes gives the joint weight
$$
  \exp\big[-(1-\epsilon)\beta\delta/(6(4R_{2J}+1)^4)\big]
$$
per original face. This suffices in (21) under this precise history condition. The large separation price is fixed before $\beta$ for fixed $\delta$. Neither the fit of a box in the torus nor this estimate certifies that a particular contact-row reveal leaves the box free. Pins inside the box, or likelihood factors depending on it, still require separate control.


There is a local price for a positive likelihood $L$ on the ordinary field. If $\omega_i$ bounds the oscillation of $\log L$ under changes confined to the inner links of box $R_i$, uniformly in all other links, the log price added to (26) is at most $\sum_i w_i\omega_i$. Indeed at the conditional step (25), upper-bound the numerator likelihood by its maximum and lower-bound the denominator likelihood by its minimum. Then use the same tower and Hölder argument now under the tilted law. A pinned normalized transition at sharpness $a$ can be omitted from $\omega_i$ when all its paths avoid that inner set. Otherwise $4a+\tfrac32\log(1+a)+C$ suffices by the preceding kernel bounds. A pin at the centre with $a$ comparable to $\beta$ can therefore cost order $\beta$, larger than the gain on small thresholds. This comparison leaves the general pinned question open.

## 11. Checks and handoff to III

I compared the proof base with [beb73b70](https://github.com/edwinboston1-svg/III/commit/beb73b709b5385f133e6d0223728818fc8977e0a). The root list through 2909 is unchanged. New root 2910 gives a flat filling at a clean surface. No filling lemma is assumed in the pinned ladder replacement in §3. In a subsequent comparison through [fb1f1b4a](https://github.com/edwinboston1-svg/III/commit/fb1f1b4a35b0ba48a0e97c79a7dd3a5fac2e16a2) the additional root 2911 gives the graded filling used in (26). Only that later conditional estimate uses 2911. This work does not alter the import list, the main paper or any recorded build or probe status.

Run from this directory with Python 3.10 or later.

~~~sh
python verify.py
python staples.py
python flat_sector.py 2 3 4
~~~

The first two use the standard library. The tests in verify.py include reduction of the four wrap generators as noncommuting words, the six plane sweeps, fixed-boundary pivots at four radii, shell weights and rational upper sums for the logarithms in (3a)–(3d). The determinant check also needs NumPy and SymPy. All three computations were run. They test finite combinatorics, numerical constants, powers in the proof and the rational sign certificates only. The interval certificates have degrees 40, 72 and 176 respectively for each of the two orbit sums after denominators are cleared. At side three and ratio 100 the limiting values for the two tests of $\mathcal D_M$ are about $-0.00768274$ and $-0.000215742$. [WilsonFaceBudget.lean](WilsonFaceBudget.lean) is an isolated review candidate. It includes the exponential tangent argument, an unconditional application of root 1690 under its side condition, the mean conditional on the loss comparison (3d), and the direct weighted corollary of 1690. The last takes the path inequality as input. Its exponent $\beta/28$ is the immediate specialization of the older theorem to $\max\kappa=7/6$. The stronger closed-tile argument (22) is on paper. A separate built checkout with the repository toolchain can check the candidate from `LEAN/aperanton` via `lake env lean ../../DOCS/WilsonVolume20261227/WilsonFaceBudget.lean`. Five axiom queries are appended. A negative test is to replace the 28 in the statement and proof of `single_staple` by 27 and check that the budget step fails. The maximal weight gives $24(7/6)/27=28/27>1$. This tests that route through 1690, not impossibility of the stronger result. No Lean or Lake run is claimed here. The older root 2883 and 2892 axiom and forgery obligations are unaffected.

The outstanding physical tasks are a sign argument or a downstream comparison which absorbs the small constant sector on the growing two-loop sides, control of the radius and constants for deeper iterations, and replacement of (1) through the radii of order $2^m$. Equation (24) is valid beyond (1), with its printed decaying exponent. No uniform conditional bound for arbitrarily tilted or deliberately selected rough histories, no complete induction through the two-loop ladder and no mass gap are claimed.
