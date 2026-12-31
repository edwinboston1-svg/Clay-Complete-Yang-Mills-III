# The first winding contribution to the signed staple law and the omitted raised coefficients

III/master · 2026-12-27 · Additive paper handoff · Primary snapshot 8b1b1aa24884227f7116f6ed02189c6e4dfcfe85

**Verdict.** The raised-coefficient comment fails already at index 24. An independent bound for the infinite remainder fits the reported margin conditional on the finite calculation. The signed law of six staples has a nonzero order-six term, and the true normalized low insertion has the expansion (8) below through order fourteen. Neither the expansion alone nor the individual positive responses decide (3b). The remaining signed inequality and a uniform finite test with explicit error are in §§6–7. Section 8 extends the conditional calculation of the binary and repeated-index terms to all degrees. The paper calculations and the Lean implications have separate hypotheses.

## 1. Pins and target

Paths here are relative to LEAN/aperanton unless prefixed by III. The preceding local paper is [SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md](SignedWilsonFourResponsesAndBinaryContacts720D9AEBCD.md#L151), SHA-256 67799BD31EFE200098E5DEABD14010C3C9206278B6BB18483CA9F910BB0FB1B6. Its equation (3b) is the target. The radius and coefficient estimates of its §4 are distinguished from the raised-weight calculation in §2 below.

The graph has positive directed links with periodic bases. Negative steps invert the corresponding positive link. Use the uncut four-dimensional boxes
$$
 H=(\mathbb Z/2)\times(\mathbb Z/4)^3,\qquad
 F=(\mathbb Z/4)^4 .
$$
At each base include one square for each unordered pair of axes. Keep distinct positive links even on a two-site circle. Haar measure has mass 1. Write $d_j=j+1$, $\chi=\chi_1=\mathrm{Re\,tr}$ of the SU(2) fundamental, $Z(t)=\int e^{t\chi}$, $R_j(t)=I_{j+1}(2t)/I_1(2t)$ with continuous extension. The endpoint multipliers are
$$
 O_j=R_j(\beta),\quad B_j=R_j(4\beta)^4,\qquad
 r_j=(1-s)B_j+sO_j,\quad w=\sum_{j\ge0}d_jr_j\chi_j,\quad
 h=\sum_{j=1}^3 d_j(O_j-B_j)\chi_j .
$$
Thus $s=0$ is the normalized convolution of four copies of $v_{4\beta}=e^{4\beta\chi}/Z(4\beta)$ and $s=1$ is $v_\beta$. Here and below $s\in[0,1]$ and the requested test is for **each** $\beta\in I=[.48890,.48892]$ including the two endpoints. There is no volume limit. The expansion at zero uses the analytic continuation from zero only to obtain its coefficients.

Let $\mathcal Z_X=\int\prod_{p\in X}w(U_p)$ and $\mu_X$ be the normalized periodic measure. Let $\nu_X$ be the law of the oriented six staples at a uniformly chosen positive link of $\mu_X$. Write $D(a)=\int\prod_i w(xa_i^{-1})dx$ and $N(a)=\int\sum_i h(xa_i^{-1})\prod_{j\ne i}w(xa_j^{-1})dx$. Put $\Phi=N/D$. As in the preceding paper let $D',N'$ truncate only the unmarked weights of this local integral at index 14. Put
$$
 p(x)=\frac{1-\mathcal T_{80}((41-8x)/39)/\mathcal T_{80}(41/39)}{x},
 \quad P=N'p(D'),\quad
 J_P(\beta)=\int_0^1(\nu_H-\nu_F)P\,ds .
$$
The quotient defining $p$ is polynomial, with $\mathcal T$ the Chebyshev polynomial. All inputs in $\nu_X$ are the original mixed laws including the occupancy $D$ even when testing $P$. The required sign and scale are
$$
 \boxed{\forall\beta\in I,\qquad J_P(\beta)\le .00006761.} \tag{1}
$$
Let $J$ use $\Phi$ in place of $P$. For face type $a$ let $f_{Xa}=\mu_X[h(U_p)/w(U_p)]$. There are 384 spatial and 384 temporal faces in $H$ and 768 of each in $F$. Counting four incidences per face gives
$$
 256 J=768\int_0^1 (f_{H,\mathrm{sp}}+f_{H,\mathrm{tm}}-
               f_{F,\mathrm{sp}}-f_{F,\mathrm{tm}})\,ds .             \tag{2}
$$
In particular $256J$ is the integral of the directional derivative in direction $h$ of $A=2\log\mathcal Z_H-\log\mathcal Z_F$. It retains both the spatial density and the temporal convolution derivative. The unnormalized spatial slice factor cancels between the two traces. The previous paper's uniform approximation gives $|J_P-J|<4\cdot10^{-10}$, since the total variation norm of the signed difference of the laws is at most 2. Its local remainder (3) gives $-.00231<\Delta_{\ge4}<.01169$. These estimates would give $\Delta=A_0(2)-A_1(2)<.029$ from (1), since $256(.00006761+4\cdot10^{-10})+.01169<.029$. The converse need not hold.

## 2. Independent audit of the first omitted coefficient

The paper is [RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md](RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md#L128), last paper revision 7015b28d7442eee2532e19c57405aa2601b0c02f at the primary snapshot. The calculation is in III/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/level0_1226/raise. Local SHA-256 pins at inspection follow.

| File | SHA-256 |
|---|---|
| RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md | C4A50BEC5A5F7A12113640D4D91E9961D746F8380E359DB9E4678968C88138DC |
| high_degrees.cpp | DD24F3C5B55007AE996D8862193C254774C4CB25F6316D54710A07460FA4E740 |
| high_degrees_z1.4875.out | D0F9F77E5AD8159AF52C9B6A7DCE7275A3EA19C26FC1447F3E609707F6E0B04F |
| site_sums_z1.4875.txt | E0AC33288293A83D5F35C75CC31FE399033A4D78062261C5F60E03DA562AF65F |

Line 38 in high_degrees.cpp sets MM to 24 and says the omitted part is below $10^{-30}$. Lines 205–211 use $0\le m<24$ to form $R_m$, the character coefficients, the relative weights, the contractions and the high-index charge. Line 135 takes a maximum over the retained high indices. The face coefficient on the time side at $B=.48892=12223/25000$, $z=1.4875=119/80$ is
$$
 c_m=(m+1)z^mR_m(B)
   =\frac{(zB)^m}{m!}\frac{L_m}{L_0},\qquad
 L_m=\sum_{j\ge0}\frac{(m+1)!\,B^{2j}}{j!(m+1+j)!}.
$$
The first omitted coefficient satisfies
$$
 6.93503092\cdot10^{-28}<c_{24}<6.93503093\cdot10^{-28}.
$$
Even the multiplier $c_{24}/25$ exceeds $2.77\cdot10^{-29}$, and $c_{25}$ lies between $2.01676$ and $2.01677$ times $10^{-29}$. These figures use the mathematical coefficients before the code's outward factors. For rational replication start each $L_m$ at 1 and multiply the previous term by $B^2/[j(m+1+j)]$ through $j=19$. Bound the tail by the next term divided by $1-B^2/[21(m+22)]$. The leading series and the independent adjacent-ratio recurrence give the same displayed digits. The claim in the comment fails, including if interpreted as a claim about one even-parity relative weight.

### 2.1 Direct repair at the vertex, bypassing the high-index intermediates

It suffices to use the former finite calculation **only for indices below 24** and account for every other configuration separately. For the envelope set $c_0=1,c_1=2yr_0$ with $r_0=.23527$ as in the source and $y=1,z$ for space and time. For larger $m$ use $c_m=d_m y^m R_m(B)$. Take $\omega_m=c_m/c_o$ on parity $o=m\bmod2$. Factor the parity base from the same envelope that is used for the numerator. Equivalently the unnormalized vertex sum is monotone in its face coefficients before this division. This avoids inferring monotonicity of a normalized ratio from monotonicity of the numerator.

Each of the eight independent Haar variables at a vertex occurs in six of the 24 corner characters. Repeated Hölder with exponent six at each variable gives
$$
 |N_v(m)|^2\le\prod_{c=1}^{24}\|\chi_{m_c}\|_6^2 .
$$
The norm is on a single Haar copy, since the two endpoints of a corner are distinct. One may bound the factors by $b_0=1,b_1=5^{1/3},b_j=(j+1)^{4/3}$ for $j\ge2$ using $\int\chi_1^6=5$, orthogonality and the sup norm. For every corner
$$
 \sum_{m\equiv o}\omega_m b_m<2.4,\qquad
 \sum_{m\equiv o,\ m\ge24}\omega_m b_m<6\cdot10^{-26}.               \tag{3}
$$
For replication use $L_m/L_0\le1$, hence $(yB)^m/(m!c_o)$ for $\omega_m$ from $m=2$ on. Through 23 one can round each cube root upward to the next thousandth by cubing integers. The respective full sums for space even, space odd, time even and time odd are below $1.54,1.98,2.25,2.32$. In the tail, start separately at 24 or 25 and use the two-step ratio
$$
 \frac{(yB)^2}{(m+1)(m+2)}\left(\frac{m+3}{m+1}\right)^{4/3}<.001 .
$$
The largest leading majorant is below $5.65\cdot10^{-26}$. This proves (3) without using the source's stored tail.

The positive omitted part of each $E_v$ is therefore at most $24(6\cdot10^{-26})(2.4)^{23}$. A uniform lower bound on the retained part follows independently of the run. For the binary base corner set, let $2j_l$ be the degrees of the eight ends, all even and at most six. Write $\chi(h_lh_{l'}^{-1})=2h_l\cdot h_{l'}$ in four real coordinates. The sphere moments at every vertex give
$$
 N_v(o)=\frac{\sum_{\mathrm{pairings}}4^{\#\mathrm{loops}}}{\prod_l(j_l+1)!}.
$$
Every nonempty closed set gives at least one loop. Each ratio $(2j_l-1)!!/(j_l+1)!$ is at least $1/2$ for $j_l=0,1,2,3$. Thus $N_v(o)\ge4/2^8=1/64$, also true for the empty set with value 1. So $E_v^{<24}\ge1/4096$. The omitted relative cost at a site is at most
$$
 \delta=4096\cdot24\cdot6\cdot10^{-26}(2.4)^{23}<3.28\cdot10^{-12}.
$$

There are 16 sites in the $2^4$ sum and each $E_v$ enters to the fourth root. The three parity doublings are a nonnegative polynomial of degree eight in these sector bounds. Therefore
$$
 \boxed{P_\infty\le(1+3.28\cdot10^{-12})^{32}P_{<24}.} \tag{4}
$$
Here $P_{<24}$ means the finite **upper calculation**, provided its retained part is valid. It is unnecessary to replace the contraction recursion by one that assumes a zero tail.

### 2.2 Margin and limits of this audit

The saved run prints 65.061209. If $P_{<24}\le65.061210$ allowing for that display, then $P_\infty<65.061211<65.0613$. Even starting with $P_{<24}\le65.0613$ alone gives $P_\infty<65.061301$, still below $(.06874\,z^{12})^2>65.07084$. The reported high-degree norm allowance .06874 survives this error. The stated arithmetic of the root 2851 premise would still have $(.13534+.06874)^2=.0416486464<.042025$ **if** the other inputs are valid.

This does not certify the retained programs, their floating-point paths, their enumerations, or the cold-box claim. One independent caution is that the source executes a sequential accumulation of 1,350,740 explicit contributions per full class in lines 173–179. The paper's example for fewer than $10^4$ operations cannot alone certify that reduction. The elementary binary64 nonnegative summation factor for this one accumulation is bounded by $nu/(1-nu)<1.51\cdot10^{-10}$ at $u=2^{-53}$, assuming ordinary rounding and no range failures. That component fits $10^{-9}$ by itself. A full forward-error check must still include the generation of the terms and the downstream operations. No result below requires the provisional 31/200 conclusion.

## 3. The graph test and the first difference of the occupied laws

For a mark $U_\mu(x)$, the two detours in direction $\nu\ne\mu$ are
$$
 a_{+\nu}=U_\nu(x)U_\mu(x+\hat\nu)U_\nu(x+\hat\mu)^{-1},
 \quad
 a_{-\nu}=U_\nu(x-\hat\nu)^{-1}U_\mu(x-\hat\nu)U_\nu(x-\hat\nu+\hat\mu).
$$
Choose the first positive $\nu$-bond in each expression as private, with its stated exponent. Their bases $x,x-\hat\nu$ are different even for period two. The final $\nu$-bonds lie at bases displaced by $\hat\mu$ and cannot be among these first bonds. Different $\nu$ give different directions. None is a middle $\mu$-bond. In $H$ the two middle bonds actually coincide if $\nu$ is time. None of the six chosen private bonds then coincide. A temporal mark instead has six distinct spatial neighbors on the spatial four-torus.

At $\beta=0$, conditioned on every link except these six, each staple is a left and right translate of its own Haar bond or inverse. Thus each of the four oriented tuple laws is exactly product Haar before mixing. Also $D=1$ and $h=0$. At $\beta>0$ the occupied law after integrating the mark is proportional to $D(a)\prod_{q\not\ni e}w(U_q)$. Independence of the private factors is no longer available.

### 3.1 A signed order-six law

Set $r=r_1(s)$ and $c_{ij}=\chi(a_i a_j^{-1})$. Write $da$ for product probability Haar on the six variables. For a spatial mark call the temporal staples $+,-$ and the other four $b_i$. For a temporal mark index the six spatial detours by $i=1,\dots,6$. Define
$$
 W_{\rm sp}=\sum_{i=1}^4 \chi(a_+b_i^{-1})\chi(a_-b_i^{-1})+\tfrac12 c_{+-},
 \qquad W_{\rm tm}=\tfrac12\sum_{i<j} c_{ij}.
$$
For any bounded test $f$ on the ordered tuples the following expansion is in the difference between half and full, at the **same** direction of the mark:
$$
 (\nu_{Ha}-\nu_{Fa})f
  =r^6\int f W_a\,da+O(\beta^7)\|f\|_\infty,\qquad a=\mathrm{sp},\mathrm{tm}. \tag{5}
$$
Here the asymptotic assertion is local at zero, uniform in $s$. The actual finite-interval test is separate. I give the derivation because a private-link argument without the returning paths would predict an incorrect equality at positive coupling.

Use the fixed spatial slice measure $\pi$ proportional to the product of $w$ on the spatial faces at the current parameters. The time kernel is
$$
 T(X,Y)=\int\prod_{e=(i,j)}w(X_e g_jY_e^{-1}g_i^{-1})\,dg .
$$
In $L^2(\pi)$ the constant kernel is the projection onto 1. In the remaining expansion a nonzero spin assignment must be invariant at each vertex, by the $g$ integrals. For a simple spatial graph there is no vertex with just one nontrivial incident representation. At lowest nonzero degree the assignments are the 192 squares and 48 straight four-bond lines. A simple cycle $C$ gives $r^{|C|}\chi_C(X)\chi_C(Y)$ by bivalent Haar integration. Thus
$$
 T=|1\rangle\langle1|+r^4\sum_{|C|=4}|\chi_C\rangle\langle\chi_C|+O(\beta^6).
$$
Use the positive normalized top vector $g_0$ and top eigenvalue $\lambda$. All remaining eigenvalues are $O(\beta^4)$ in trace norm, and $g_0=1+O(\beta^5)$ since $\pi\chi_C=O(\beta)$. These statements follow by applying the displayed expansion to 1 and its orthogonal complement, with the complement separated from eigenvalue 1 at zero. The trace remainder bound follows also by summing the factorial bounds on the individual kernels with dimensions. The bounds hold for this finite graph. At zero, the $\chi_C$ have zero means and are orthonormal by a private bond of the differing edge sets. The top contribution to each normalized test is common to both periods. Excited changes to the trace denominators begin at degree eight.

**Spatial mark.** Fix the central spatial slice $X$. For either incident slab push the time variables forward to its temporal staple $a$, retaining its face weight. Against a test of $a$ this is the gauge kernel with the marked slot free and multiplied by that weight. Its constant contribution in the outer slice $Y$ has no dependence on $Y$. Its first dependence on $Y$ is
$$
 r^3\sum_{C\ni e,\ |C|=4}\chi_C(X[e\leftarrow a])\chi_C(Y)\,da.
$$
To see the coefficient, insert a free trial link $U$ at $e$ in the ordinary kernel and test the pin distribution with $w(Ua^{-1})$. In the fundamental channel the integral sends $\chi_C(X[e\leftarrow a])$ to $r\chi_C(X[e\leftarrow U])$. Equivalently use the delta-function character expansion in that slot, with multiplier 1 instead of $r$. The observed factor $w(X_ea^{-1})$ is 1 to zeroth order. Any nonconstant open path completing that bond needs at least three other edges. Terms with trivial marked index and nonconstant outer dependence need at least four. This argument uses finite Taylor coefficients at zero, so no division by a zero multiplier is needed.

For $H$ the two outer slices are identified. For $F$ they are joined by $T^2$. Subtract the common ground contribution. The outer projector for $H$ is then $I-|g_0\rangle\langle g_0|$, whereas the excited part for $F$ has two additional powers of the excited transfer. A constant outer function costs $O(\beta^5)$ after excited projection. Consequently both slabs must pay their degree-three terms to contribute at order six. Orthonormality at zero pairs only the same cycle. Four cycles close via the four $b_i$. The fifth closes by the remaining three straight links, with Haar product independent of the four detours. Its two traces integrate to $c_{+-}/2$, not zero and not the product of their means. This gives $W_{\rm sp}$. The two slabs have distinct temporal links on $H$ while sharing the outer spatial link.

**Temporal mark.** Integrate its central time variable, retaining $D(a)f(a)$. Rewrite the six neighboring time variables as the six transported pins using the incident spatial links of $X,Y$. At zero the pins are independent Haar for these fixed slices. A nontrivial dependence from the other temporal faces needs at least two unmarked bonds. No distinct neighbors are adjacent. A two-bond path between neighbors that avoids the marked site is unique, through the opposite corner for a perpendicular pair or through the antipode for an opposite pair on side four. A path endpoint not among the pins would have a lone Haar factor. Thus there are twelve square completions and three straight completions. To leading order for such a pair, the test dependence on $a_i,a_j$ is fundamental in each, invariant under simultaneous changes of the two end frames. Its density is proportional to $c_{ij}$. Indeed after fixing the intermediate frames, integration over the two link variables on the shared four-cycle leaves the unique singlet contraction at each endpoint. For the coefficient, integrate the two marked factors back against the central Haar variable. Their first joint term is $2r^2 c_{ij}$. The completed kernel has coefficient $r^4\chi_C(X)\chi_C(Y)$, so contraction against $\chi_C(X)\chi_C(Y)$ with the two pins open gives $r^2c_{ij}/2$ at leading order. Here $\int c_{ij}^2 da=1$. All unused pins integrate freely at this order. The return in $H$ supplies exactly one excited time step, of order four. The return in $F$ has three. This gives $W_{\rm tm}$. Constant terms from $D f$ alone meet the excited projection in both slots and enter at higher order.

In both arguments one can first take polynomials of the pins. Equivalently, the change to pin variables uses product Haar before inserting any weights. At each Taylor order the remaining densities are bounded finite polynomials on compact domains and the remainder is uniform near zero, which justifies (5) for bounded tests. The common ground comparison divides each period by the same power of $\lambda$ as its own denominator, before taking the difference.

### 3.2 Orientation and normalization checks

The mixed law has weights $3/4,1/4$. For symmetric tests average the spatial expression over the fifteen choices of the temporal pair. The remaining term of $W_{\rm sp}$ involving all three pins is real information beyond a linear sum of traces. With $S=\sum_{i<j}c_{ij}$, bivalent integration gives
$$
 \int S W_{\rm sp}=5/2,\qquad \int S W_{\rm tm}=15/2,\qquad
 \int S(3W_{\rm sp}+W_{\rm tm})/4=15/4 .
$$
The six-factor integral starts at $D=1+2r^2 S+O(\beta^4)$ in harmonic degree. Its low derivative gives $N=4r(O_1-B_1)S+O(\beta^4)$. Thus the leading term of (2) is $256\int 15r^7(O_1-B_1)\,ds=480(O_1^8-B_1^8)$. Removing the shared winding factor or replacing a temporal mark by a spatial mark changes this coefficient. In particular (5) rules out extending product-Haar equality to a neighborhood of positive coupling for fixed $s>0$. It does not give a lower bound at $\beta=.4889$.

For the polynomial test, $P=\Phi\,p(1)+O(\beta^4)$ at zero. Its leading integrated signed term is $p(1)(15/8)\beta^8/256$ and all coefficients of degrees below eight vanish. In general $p(1)\ne1$. I keep the full real-interval approximation error for this distinction in §6.

## 4. The signed low-insertion jet through degree fourteen

The following calculation is for $256J$ in (2). It does not identify the polynomial approximation $P$ with $\Phi$. Use independent harmonic variables $r_j$ of weight $j$, initially near zero, then substitute the actual path. Integral coefficients at any fixed order require only finitely many spins. The torus has all periods even. Multiplying positive links by the central signs $(-1)^{\sum_{\nu<\mu}x_\nu}$ in direction $\mu$ changes every face by the center sign. Thus the partition functions and log ratios have only even total harmonic weight. Under the mixed substitution one must still allow $B_j=O(\beta^{4j})$ even when $j$ is odd.

On the spatial four-torus let $\phi_a$ be the column of an orthonormal invariant spin-network basis at the bond indices $a$. Use probability Haar for this basis, and $\pi$ with all spatial plaquettes for expectations. The feature column is $\Psi_a=\sqrt{w_a}\phi_a$, $w_a=\prod_e r_{a_e}$. It includes the constant 1. Set $v=\pi\Psi,\ a_*=\|v\|^2,\ C=\mathrm{Cov}_\pi\Psi,\ H_*=\operatorname{Tr}C^2,\ d=a_*^2+2\langle v,Cv\rangle$. Write $H_{ij}$ for the ordered part of $H_*$ with assignment degrees $i,j$. Thus
$$
 H_{ij}=\sum_{|a|=i,|b|=j}w_aw_b\|\mathrm{Cov}_\pi(\phi_a,\phi_b)\|_{\rm HS}^2 .
$$
The nonzero spectrum is that of $vv^*+C$. The exact trace formula uses
$$
 A=2\log(1+H_*/d)-\log(1+E/d^2),\quad
 E=4a_*\langle v,C^2v\rangle-2\langle v,Cv\rangle^2+
    4\langle v,C^3v\rangle+\operatorname{Tr}C^4.                    \tag{6}
$$
Square roots in the features cancel in every trace coefficient.

### 4.1 Exhaustion of the relevant spatial graphs

A spatial spin assignment has even degree because the graph is bipartite and every vertex has even strand count. It decomposes into nonbacktracking circuits on the labeled strands by pairing ends at each vertex, with no pairing on the same bond by the invariant triangle condition. At degrees four and six a circuit must be simple since the girth is four. At degree eight the first doubled bonds are possible. A repeated bond of multiplicity $m$ forces total length at least $4m$ by counting the gaps between its successive uses around the circuits. In particular there are no degree-eight contributions with index above two. Haar orthonormality makes the unweighted covariance zero at zeroth order for distinct assignments.

The spatial graph is $C_4^3=Q_6$. The four-cycles are 192 elementary squares and 48 lines. A six-cycle in the cube graph uses three coordinates twice each. Each $Q_3$ has 16 six-cycles. Indeed the two omitted vertices have opposite parity. Removing adjacent vertices leaves a forced hexagon through the four degree-two vertices, and removing antipodes leaves a cycle. Hence the number is $\binom63 2^3\cdot16=2560$.

For any product of traces, parity in a spatial integral forces the odd plaquettes to have boundary the odd edge set. A nonempty closed mod-two set of at most six plaquettes is the boundary of one unit cube. For proof, its dual edges are a cocycle. Nonzero period requires at least 16 edges by all parallel lines. At zero periods it is a cut by path integration. If the smaller side has $v\le32$ sites, the Laplacian bound $2v(1-v/64)$ follows by Fourier transformation on the four-torus in three coordinates, whose first nonconstant eigenvalue is 2. A cut of size at most six then has $v\le3$. Two or three sites have more than six boundary edges by girth and degree. Thus only one site works. In particular two fillings of area at most two of the same boundary must coincide.

Write $t=r_2,\ c=3t-4r^2$ and use $O_w(k)$ for terms of harmonic weight at least $k$. For an elementary square $U$ the expectation of $\chi_U$ is $2r+4r^5+O_w(7)$. The single face gives $2r$. Each of its two adjacent cubes contributes the five other faces. A sphere of six fundamental faces contributes $4r^6$ by bivalent edge integration, with $2^8$ index choices, $2^{-12}$ from the edges and $(2r)^6$ from the faces. Deleting the coefficient of the marked fundamental gives $2r^5$ per cube. The spatial normalizing denominator starts at $1+O_w(6)$. For $\chi_2(U)$ the answer is $3t+8r^6+O_w(8)$, using $\chi_2\chi_1=\chi_1+\chi_3$ on the marked face of each cube. The index-three term cannot match the neighboring fundamental. With only even faces, at most three nonzero faces fit through weight six. A distinct extra face has a private edge and integrates to zero. The analogous argument excludes extra even faces attached to the marked fundamental alone. A winding line has zero mean, and its adjoint mean vanishes through weight six because no cube contains the entire line. Thus the respective fundamental variances are $1+c-8r^6+O_w(8)$ and $1+O_w(8)$.

Distinct four-cycles have covariance $O_w(4)$. For two distinct elementary squares the only weight-two filling is their own pair. The integral of the product of the two squared traces is 1 by private edges. This term cancels the two means. Parallel distinct winding lines need at least four plaquettes, and different wrap parity gives zero. There is no odd-weight correction by the same center transformation. It follows that
$$
 H_{44}=r^8[240+192(2c+c^2-16r^6)]+O_w(16).
$$

### 4.2 Mixed orders, shared paths and repeated bonds

For $4,6$ a nonzero first-order covariance requires the six-cycle to differ from the four-cycle by a square $p$ sharing one edge. There are $192\cdot16=3072$ choices of $(p,C)$ since each of four edges of $p$ has three other elementary squares and one winding line. Of these choices 2304 have $C$ elementary. For the three traces on the theta graph the Haar integral is $1/2$ by integrating the two free paths. Hence the first covariance term is $r$. At weight three the odd face set must again be just $p$. An index-three face alone fails on its unshared edges. The only possible added index-two face is $C$ if elementary. Indeed the four-adjoint-edge support must lie within $C\cup p$, whose other simple circuit has length six. Integrate the complementary path in $p$ to get $\chi_C/2$, giving the increment $3rt$. The six-cycle mean at order two is $2r^2$ for this elementary pair by the same three-trace integral. Its product with the four-cycle mean is $4r^3$. These two changes give $rc$. Both vanish for the winding case. Including both orders,
$$
 H_{46}+H_{64}=2 r^{12}(3072+4608c)+O_w(16).
$$

For $6,6$ the diagonal variance has no weight-two correction. An index-two face cannot cover the six-cycle and there is no two-face closed surface. Two different six-cycles have a first-order covariance precisely when a square flip exchanges two of its edges. The two must be adjacent. For opposite edges the two remaining length budgets would have to bypass two neighboring pairs by at least three steps each, or use two length-two diagonal paths that are forced through the original square. For an adjacent pair, fix its corner and the two coordinate bits of the face in $Q_6$. The complementary four-step path flips each of these bits once and one other bit twice. Its first and last steps must flip that other bit, to avoid the remaining square edges and the chosen corner. The two middle steps have two orders. There are four other bits. Hence $192\cdot4\cdot8=6144$ ordered choices with Haar factor $1/2$ before multiplying by $2r$. This count already includes both orders. Therefore
$$
 H_{66}=2560r^{12}+6144r^{14}+O_w(16).
$$

For $4,8$, project the product $\chi_C\chi_p$ in Haar onto the actual assignment features before estimating. Each $p$ gives a distinct edge parity for fixed $C$. Centering changes no first-order coefficient because the degree-eight feature has zero Haar mean. The squared projection weights are as follows.

| Relation | Count | Squared projection retained at degree eight | Assignment multiplier |
|---|---:|---:|---:|
| Edge-disjoint, including a common vertex | $240\cdot192-3072-192=42816$ | $1$ | $r^8$ |
| One common edge | $3072$ | $3/4$ | $r^6 t$ |
| Coincident squares | $192$ | $1$ | $t^4$ |

In the first row the product lies entirely in the indicated Haar subspace with norm one. In the second, the two traces have independent private paths, so the product again has squared norm one. Its scalar projection along the common edge has squared norm $1/4$ by the same bivalent identity. The remainder is adjoint, accounting for either orientation by using the dual matrix on reversal. The last row uses $\chi^2=1+\chi_2$ with the constant projected out. The repeated edge is one variable, and the last multiplier is not $r^8$. Thus
$$
 H_{48}+H_{84}=8r^6[42816r^8+2304r^6t+192t^4]+O_w(16).
$$
All other pairs through combined degree fourteen vanish at the order required, by parity, the absence of shorter assignments, and Haar orthogonality between unequal assignments.

### 4.3 The full-period subtraction and the signed polynomial

The four-square means contribute $a_*=1+768r^6+O_w(8)$. The first excited component of $v$ on each elementary square is $2r^3$, and $C_{44}$ there starts with $r^4 I$. The constant feature is killed by $C$. Consequently
$$
 d=1+1536r^6+O_w(8),\qquad E=3072r^{14}+O_w(16).
$$
The $-3072r^{14}$ in $A$ from $E$ is additional to the term from $1/d$. Equivalently one can use $\operatorname{Tr}T^2=d+H_*$ and $\operatorname{Tr}T^4=d^2+E$ to expand the two logarithms separately. Combining the four entries in §4 gives
$$
 \begin{aligned}
 A={}&r^8[480+384(2c+c^2)] +17408r^{12}+18432cr^{12}\\
    &+r^{14}\left[-9216+16\left(2304(t/r^2-1)+192((t/r^2)^4-1)\right)\right]
       +O_w(16).                                                   \tag{7}
 \end{aligned}
$$
In (7) expand the outer factor before substitution so no division by zero is needed. One check is that assigning $t=r^2$ to a double traversal would erase both corrections in the last line.

There is no $r_j$ with $j\ge4$ in these terms. Differentiating in the low direction and then integrating in $s$ therefore gives their endpoint differences exactly. The blocked endpoint begins at order $\beta^{32}$ for these terms. An omitted analytic monomial of weight at least 16 stays of order at least 16 under the directional derivative since $\partial_s r_j=O(\beta^j)$. At level zero,
$$
 r=\beta/2-\beta^3/12+\beta^5/48-\beta^7/180+O(\beta^9),
 \quad t=\beta^2/6-\beta^4/24+\beta^6/90+O(\beta^8).
$$
These follow from the defining positive series, also giving $t=1-2r/\beta$. Substitution yields
$$
 \boxed{256J(\beta)=
 \underbrace{\tfrac{15}{8}\beta^8-4\beta^{10}+\tfrac{28}{3}\beta^{12}
       -\tfrac{2314}{135}\beta^{14}}_{T_{14}(\beta)}
       +O(\beta^{16}).}                                            \tag{8}
$$
For arithmetic replication $c=-\beta^2/2+5\beta^4/24-7\beta^6/90+\cdots$ and the coefficient in the square bracket on the last line of (7) at $t/r^2=2/3$ is $-647168/27$. The coefficient $-4$ already rules out an all-nonnegative Taylor series in the bare coupling for the normalized low response. The two endpoint values of $T_{14}$ are about $.0039758664$ and $.0039770096$. These are values of a polynomial, not observed values of $256J$. Section 6 treats the remainder without extrapolating a Taylor radius.

## 5. An obstruction in the actual periodic law

The response of either box considered by itself is much larger than the target. Here is a one-sided calculation which uses the interacting spatial law throughout. It concerns the positive terms *before* subtraction.

Denote the full derivative by a dot. We have $\dot r_j/r_j\ge\dot r/r\ge0$ for all $j\ge1$. To verify it, put $u_i(t)=I_{i+1}(2t)/I_i(2t)$. Then $R_j=\prod_{i=1}^j u_i$ and $u_i(4\beta)^4\le u_i(\beta)$ throughout $I$. The first two comparisons follow from the positive series in §2 or from the alternating continued fraction $u_i=t/(i+1+t u_{i+1})$ through denominator 12 with terminal bounds 0 and 1. The worst left sides are less than $.180077,.0690$ against lower bounds $.23525,.1598$. For $i\ge3$ the corresponding ratio is bounded by
$$
 {256\beta^3\over(i+1)^3}
 \left(1+{\beta^2\over(i+1)(i+2)}\right)<1
$$
by two steps of the same recursion. Thus $B_j/O_j$ decreases in $j$, which gives the logarithmic derivative comparison by direct division. All the coefficients are strictly positive here.

For an axis of period $p$, keep the transverse law fixed when differentiating exactly those faces with a side along the axis. In this law the time transfer $T$ for that axis contains the constant projection $P_0$ with coefficient 1 and a positive sum of gauge-projected spin kernels. Let $g=4$ when the transverse side lengths are all four, $g=2$ when one is two. A nonconstant surviving assignment has at least $g$ occupied bonds, since a valence-one vertex kills it and the shortest cycle of the transverse multigraph has that length. In period two the two parallel positive links are distinct. Thus
$$
 \dot T\succeq g\,(\dot r/r)(T-P_0).
$$
The scalar multiplying the trace from normalization of the transverse law is constant in this partial derivative. With $a=\langle1,T1\rangle$ and top eigenvalue $\lambda$, the partial log derivative obeys
$$
 p\,{\operatorname{Tr}(\dot T T^{p-1})\over\operatorname{Tr}T^p}
 \ge pg\,{\dot r\over r}
 \left(1-{\langle1,T^{p-1}1\rangle\over\operatorname{Tr}T^p}\right)
 \ge pg\,{\dot r\over r}(1-1/a).
$$
Indeed the quotient is at most $\lambda^{p-1}/\lambda^p\le1/a$. This proof uses the eigenbasis only of $T$. It makes no commutation assumption about the insertion.

There are $m=192$ transverse elementary squares on $4^3$ and $m=96$ on $2\times4^2$. Each has mean at least $2r$. To see this, $(\chi-2r)w$ has constant coefficient zero and nonnegative other coefficients. For the latter use the character product and the decreasing sequence $d_jr_j$ ($d_{j+1}r_{j+1}/(d_jr_j)<1$ by the adjacent ratios above and $2r<1$). A marked square with this weight has nonnegative integral by slicing through it, since its projected convolution kernel and the ordinary transfer in that direction are positive. The remaining identical layers give a power of one positive operator. The square assignments in $T$ then give $a\ge1+4mr^6$. The same argument works with the short direction transverse to the transfer.

Write $L_m=\log[(1+4m O_1^6)/(1+4m B_1^6)]$ in this paragraph. Integration in $s$ gives at least $pg L_m/6$ per axis. Sum over axes and divide by two because every face belongs to two axes. With $[f]_0^1=f(1)-f(0)$ this yields
$$
 2[\log\mathcal Z_H]_0^1\ge\tfrac43L_{192}+4L_{96}>.32889,
 \qquad [\log\mathcal Z_F]_0^1\ge\tfrac{16}3 L_{192}>.51479 . \tag{9}
$$
For the arithmetic insert $.23525$ and $.180077$, respectively, and use the first six odd powers in $\log x=2\sum_{l\ge0}((x-1)/(x+1))^{2l+1}/(2l+1)$. The quoted positive and negative costs in (3) of the four-response note separately upper bound the two high contributions by $.01169$ and $.00231$. Thus the **low** contributions in units of (2) exceed $.317$ and $.512$, respectively. A test charging the half contribution alone cannot meet $.01730816$. Two lower bounds cannot be subtracted to decide the sign. Nothing in (9) refutes (1).

## 6. What has to cancel beyond degree fourteen

For $T_{14}$ in (8) the derivative is positive on $I$ by factoring $\beta^7$ and bounding the two negative powers at the upper endpoint and the positive powers at the lower endpoint. Rational substitution gives
$$
 .00397586639 < T_{14}< .00397700964 .
$$
Consequently an upper bound $.0133310$ on $256J-T_{14}$ throughout $I$ would prove (1), including the local replacement error. A value above $.0133324$ at one point would refute (1). This is a signed remainder on the true normalized periodic law. The Taylor computation does not bound it.

An independent high-character calculation in [SignedLowTransferAndTheHighHarmonicCredit615C4AB5CB.md](SignedLowTransferAndTheHighHarmonicCredit615C4AB5CB.md) gives a different useful test. On its scalar certificate $-.000695<\Delta_{\ge4}<.004679$. With its additional partition and cycle inputs the left endpoint improves to $-.000440$. In particular, $\Delta\le .016612$ suffices for (1) on just the first bounds, and $\Delta\le .016867$ suffices with the improved lower endpoint. Conversely $J_P\le.00009500$ suffices for $\Delta<.029$ with the new upper endpoint alone. The two constants $.00006761$ and $.00009500$ solve different tests. The high paper is a paper argument, not a Lean premise supplied by an axiom.

## 7. Certified reduction of the entire interval to finite Haar calculations

The following errors can be fixed before computing the large finite coefficients. I give two different tests. The first keeps the actual low insertion, the second exchanges it for a stronger endpoint inequality using §6.

### 7.1 The signed low insertion itself

Map $\beta=.48891+10^{-5}x$. Interpolate the true $J$ at the 25 Chebyshev roots $x_l=\cos((2l+1)\pi/50)$, $0\le l<25$. Here is a complex bound without any conjecture on partition zeros.

Put $C(\beta)=Z(\beta)Z(4\beta)^4$. The entire weight $Cw_s$ at any face is a probability integral of $e^{\beta Y}$ where $Y$ is real and $|Y|\le34$. To obtain it, use four convolution factors with three auxiliary Haar links for the blocked term and a free one-face factor. For the original term use the given face and four free one-face factors at $4\beta$. Mix with probabilities $1-s,s$. Each product has at most $1536$ faces. On the ellipse of parameter 5, the real part of $\beta$ lies between $.488884$ and $.488936$ and $|\Im\beta|\le.000024$. The real part of the entire partition is at least $\cos(1536\cdot34\cdot.000024)>.31$ times that at the real argument by this integral representation. Each ordinary unmarked factor has modulus bounded by its real-argument counterpart. These estimates apply throughout the ellipse.

The scaled insertion $Ch$ is the projection through characters 1,2,3 of the difference of the two entire face weights. The kernel $\sum_{j=1}^3d_j\chi_j$ has sup norm at most 29. Each scaled endpoint integrates in its face variable to $C$. Thus $|Ch|\le58 C(\Re\beta)$ on the ellipse. At real arguments here $w_s>.32$ by the $.33$ bound on $I$ and the slope bound 68 for the log of the weight from the same entire representation (the outward extension has length $.000016$). Write $J$ by (2) as an insertion in the partition, without taking inverses of individual complex weights. Each uniformly marked link contributes six insertions. Therefore $|J|\le12\cdot58/(.31\cdot.32)<8000$. This proof also justifies integrating in $s$ before the analytic estimate.

The Chebyshev coefficients for positive index $j$ have magnitude at most $2\cdot8000\cdot5^{-j}$ by the Laurent integral on the circle of radius five. Interpolation at the roots maps every higher Chebyshev mode to zero or a lower mode up to sign, by the cosine identity. Hence the interpolation error is at most
$$
 4\cdot8000\sum_{j\ge25}5^{-j}<1.35\cdot10^{-13}.
$$
At real nodes retain $h$ and cut the unmarked weights and the denominator weights at index 18. The sup error per weight is at most $\sum_{j\ge19}d_j^2(.48892)^j/(j+1)!<2.2\cdot10^{-22}$. The relative product error is less than $1.2\cdot10^{-18}$ by the binomial bound with 1536 terms and $.32$ as a floor. With the real bounds $|h|\le.515$, $w_s>.32$, the scalar error of the signed $J$ per node is below $10^{-15}$ after division. This cutoff is applied only in the finite calculation. Every untruncated normalization remains in the error statement.

Each node can now use interval coefficients of $R_j$ by positive series and a geometric remainder. Multiply the actual polynomials of quaternion coordinates, integrating a single repeated bond with **all** its occurrences by spherical moments as in §2. For fixed node the numerator and denominator are polynomials in $s$, the denominator strictly positive on $[0,1]$. Subdivision and Bernstein bounds enclose the integral of their quotient to arbitrary precision since the coefficient hull shrinks to the function value on shrinking subintervals. If every final node enclosure has radius at most $10^{-14}$ including the degree cut, the discrete cosine coefficient formulas bound the interpolation perturbation by $50\cdot10^{-14}$. Thus the polynomial made from midpoint values differs from $J_P$ uniformly by less than $4.01\cdot10^{-10}$. This gives an explicit finite test, including both endpoints. I have not evaluated the 25 large Haar contractions.

### 7.2 A single expansion at the midpoint for the full ratio

For a separate endpoint check take the products $H_0H_0F_1$ and $F_0H_1H_1$ on independent Haar fields, with each blocked face represented by the four actual factors above. Use **unnormalized** exponentials. Both products have 1536 original faces and 1536 convolution faces. The scalar normalizers cancel exactly, with the same two powers on the correct sides. Write $S_\pm$ for the respective exponent sums before multiplying by $\beta$. Then
$$
 e^\Delta={\int e^{\beta S_+}\over\int e^{\beta S_-}},\qquad |S_\pm|\le52224 .
$$
Expand only in $x$ about the midpoint. For either sign, replace $e^{10^{-5}xS_\pm}$ by its Taylor polynomial of degree 14 in the integral weighted by $e^{.48891 S_\pm}$. The error divided by that sign's own midpoint partition is below $e^{.52224}(.52224)^{15}/15!<7.56\cdot10^{-17}$. The true endpoint partition is at least $e^{-.52224}$ times its midpoint value, giving relative error below $1.3\cdot10^{-16}$. This Taylor polynomial in the **width of the interval** has no dependence on convergence of the bare-coupling expansion in §4.

For example, if the two resulting polynomials obey $P_+(x)\le1.0167507\,P_-(x)$ on the unit interval $-1\le x\le1$ with all midpoint integration errors included, then $\Delta<.016612$ even after the Taylor errors, which suffices by §6. Here $1.0167507(1+1.3\cdot10^{-16})/(1-1.3\cdot10^{-16})<e^{.016612}$ by the first five nonnegative powers. This test is still an uncomputed sufficient condition. It needs the *absolute* midpoint partition ratio, not only 14 derivatives of normalized laws.

## 8. The binary test, repeated bonds and the infinite tail

This part concerns the original spatial Wilson law on the side-four slice. It does not identify a derivative moment on a tilted interpolation with a covariance on that slice. The two companion arguments are [the ordered contact estimate](BinaryFarContactFromTheRaisedWilsonKernel615C4AB5CB.md) and [the conditional star calculation](Binary14ConditionalWilsonStars615C4AB5CB.md). Keep the same linkage, with the near fee including both mixed orders and every coincident eligible pair. Write $s_2$ for the Euclidean norm of the eight sums of conditional variances in **physical winding sectors**. Exclude standalone 6- and 8-cycles as specified in [test (11)](SecondRungWilsonSpectrumAndFullBoxCredit4D.md#L747).

### 8.1 There is no need for a total degree cutoff at 110

I rechecked the determinant by multiplying its integer polynomial first, instead of using the logarithmic derivative iteration. The star estimate gives the majorant per matching $(r\sqrt{\lambda})^n4^\ell/\prod m_e!$ with $r=.23527,\lambda=.407$, $x=r^2\lambda=.0225282529703$. Write $B_t$ for nonbacktracking propagation on the 384 oriented spatial bonds with a factor $-1$ on crossings of each of $t$ chosen periodic cuts. It has absolute row sum 5. Thus $5\sqrt{x}<1$ and
$$
 F_t(x)=\exp\!\left(2\sum_{k\ge1}{x^{k/2}\over k}\operatorname{Tr}B_t^k\right)
       =\det(1-\sqrt x B_t)^{-2}
$$
converges absolutely at this exact rational argument. The twist signs are inserted at every traversal. Bipartiteness removes odd powers.

For replication let $A_t$ be signed nearest-neighbor adjacency. If $R$ interchanges oriented bonds with their twist signs, $R^2=1$. With $L$ the terminal vertex incidence and $M$ the signed initial incidence one has $B_t=LM-R$, $ML=A_t$, $MRL=6I$. Factor $I+yR-yLM$ through $I+yR$, use $(I+yR)^{-1}=(I-yR)/(1-y^2)$, and interchange rectangular factors in the remaining determinant. This gives
$$
 \det(I-yB_t)=(1-y^2)^{128}\det((1+5y^2)I-yA_t).
$$
For an untwisted axis the four eigenvalues are $2,0,0,-2$. For a twist they are $\sqrt2,\sqrt2,-\sqrt2,-\sqrt2$. Add the three lists in all 64 ways and pair opposite eigenvalues. This gives exactly the four denominator rows in the star calculation §5, including $(1-x)^{256}$ in each denominator.

Put $D_t=1/F_t$ and form $U_t$ by inverting $D_t$ through degree six. Explicitly $U_0^{(t)}=1$ and $U_k^{(t)}=-\sum_{j=1}^k D_j^{(t)}U_{k-j}^{(t)}$. Direct rational division gives the floors of $10^{10}(1/D_t(x)-U_t(x))$ in order $t=0,1,2,3$:
$$
 950463472,\quad 295632454,\quad 68993429,\quad 7098794.
$$
These are floors of the **entire** tail starting at total degree fourteen. The signed transforms may be inverted before inequalities: per physical sector the walk coefficients are nonnegative, every finite sublist is bounded there by its infinite majorant, and Parseval then gives
$$
 s_2(14{:}\infty)\le
 \sqrt{(v_0^2+3v_1^2+3v_2^2+v_3^2)/8}<.03840422,
 \qquad v_t=F_t(x)-U_t(x).
$$
This explains why summing only through 110 gives the same displayed floors. The equality of the rounded numbers is not the proof of convergence.

### 8.2 Consequences and precise inputs

The weighted covariance square in the Lean module is unnormalized. Its mass factor is $q^4$ because each covariance uses $q^2$. For a direct proof write $x$ for the coefficient list starting at degree six, $a$ for its restriction from $D$ on, and $Y$ for a nonnegative list satisfying $Y_i\ge p x_i+(u-p)a_i$. For $b=2u-p>0$,
$$
 bp(x_i a_j+a_i x_j-a_i a_j)+(Y_i-ba_i)(Y_j-ba_j)\le Y_iY_j .
$$
The slack is $b$ times the two products of the opposite high coefficient with the respective nonnegative list error. Sum against the actual squared covariances. The subtracted bilinear square is nonnegative on **signed** coefficients by double centering, so the first term alone is bounded by the right side. This uses no replacement of a repeated bond by independent copies. For $D=12$ take $u=117.35$, $p=36.19$, and $Y$ the raised list plus $13.1365$ times the prefix below 8 plus $12.2207$ times the prefix below 10. The lower bounds on $z^6,z^8,z^{10},z^{12}$ are respectively $10.8328,23.9693,36.19,117.35$ for $z=119/80$. With the three norm inputs $.059280,.115934,8.0661$, this gives
$$
 M_{12}\le{(8.0661+13.1365\cdot.059280+12.2207\cdot.115934)^2\over
 36.19(234.70-36.19)}<.014658 .
$$
The integer checker also verifies the unrounded formulation of the companion calculation. This pays *all* ordered pairs with both degrees at least six and one at least twelve. Do not add the earlier degree-twelve near fee a second time.

Use the low joint fee $.015077$ through ten and the binary conditional fee $.005650$ at twelve. At degree twelve the unrestricted matching coefficient is $464471360$. The binary atlas in the star paper gives $383255040$ for the same majorant. Hence the extra nonbinary conditional norm at this degree costs at most $(464471360-383255040)x^6<.01062$. This is a subtraction of disjoint sets of matchings with the same weight. Therefore at each $\beta\in I$ and **every** per-link cutoff,
$$
 \begin{aligned}
 m'+.2428s_2&\le.015077+.014658+.2428(.005650+.03841)
              =.040432768 &&\text{for binary spins},\\
 m'+.2428s_2&\le.015077+.014658+.2428(.005650+.01062+.03841)
              =.043011304 &&\text{for all spins}.
 \end{aligned}
$$
Both are below $.04318248$. No bound with these constants at larger spatial sides or at another coupling interval is asserted. The convergence argument applies to this specific star majorant on this graph.

For reproducibility run from LEAN/aperanton

~~~sh
node Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/CheckWilsonStarAndRaisedTail.cjs
~~~

The checker uses BigInt, verifies the 17,280 turn coefficients and the 1,748 failures under the stricter control, the opposite-star inequality, the infinite determinant floors, the two-order arithmetic, the atlas weighted sum, the first two omitted coefficients and the correction factor (4). It consumes the earlier atlas counts as numbers. In particular, it does not certify that the list is complete. The finite raised partition estimate, the degree-ten inventories and the binary degree-twelve enumeration and conditional norm retain their original numerical status. No closed Lean theorem of these numerical inputs or of (1) follows from this computation.

## 9. A second proof of the conditional test that dispenses with the degree-twelve atlas

The following replacement uses the conditional mean theorem for an actual square, a determinant on a graph with 32 deleted edges and a lower bound for the original slice normalizer. It works from degree twelve to infinity. It still takes the degree-ten results and the finite raised estimate as numerical inputs. This is an independent route through (11) even if the degree-twelve inventory is set aside.

### 9.1 An isolated square in the assignment

For each of the 192 elementary squares $C$ delete its four bonds and every bond sharing a plaquette with any of those four. Denote this set of 32 bonds by $E_C$ and the remaining graph by $G_C$. Call $C$ isolated when its four indices are one and the other occupied edges belong to $G_C$. Every edge incident with one of its vertices is deleted, since it is nonopposite to at least one of the two square directions there. The square is a separate circuit with forced matchings and trivial permutation factors. Distinct isolated squares cannot share an edge, a vertex, or an incident plaquette.

Conditional on the complement of the occupied set, the integral over the isolated square and that over the remaining support factor **including their normalizers**. No action term reads both. Theorem [su2_square_mean_bounds_second](Aperanton/MeanOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D.lean#L389) bounds the square mean in absolute value by $.6353$ in every exterior on $I$. For the entire conditional variance use the uncentered second moment of the conditional mean as an upper bound. Remove the isolated square factors with this pointwise bound *before* taking the outer expectation. The remaining uncentered quantity uses precisely the marginal of the original Wilson law. The proof by star projections applies to this quantity, since its nesting argument also bounds the uncentered second moment. For the empty remainder that moment is one. In particular there is no new boundary condition on the bonds of $E_C$.

In the matching determinant each such square contributes $4x^2=4r^4\lambda^2$. Its actual contribution costs at most $r^4(.636)^2\le.62\cdot4x^2$. This observation applies simultaneously to all isolated elementary squares and allows arbitrary indices elsewhere. A plaquette visited with a doubled bond fails the isolation predicate. It cannot receive this credit by splitting its two visits.

### 9.2 Subtract once and restore overlaps

Set $\theta=.38$, $b=4\theta x^2$. An assignment with $k$ isolated squares saves a fraction at least
$$
 1-(1-\theta)^k\ \ge\ k\theta-\binom{k}{2}\theta^2
$$
by the two-term inclusion-exclusion bound. For each $C$ exactly 131 elementary squares have all their links in $G_C$. This count uses compatibility of *bonds*, not just four different vertices. Let $F_{G,t}$ be the determinant series on a subgraph with twist subset $t$, and $F_{G,t}^{[j]}$ its part of degree at least $j$ in $x$.

For all assignments of total degree at least twelve, remove one isolated square. Its winding parity is zero and its remainder has degree at least eight, giving exactly $bF_{G_C,t}^{[4]}$ for the single subtraction. To restore an ordered pair of isolated squares remove both, leaving degree at least four. The exact double-deletion graph is a subgraph of $G_C$. Bounding it by $G_C$ restores at most $(131/2)b^2F_{G_C,t}^{[2]}$ per first square. Every such comparison is made **in the physical sectors** where adding edges only adds nonnegative walk weights. In particular it would be invalid to compare the twisted determinants coordinate by coordinate. Summing this explicit physical majorant and only then taking the Walsh transform gives
$$
 V_t=F_{G,t}^{[6]}-b\sum_C F_{G_C,t}^{[4]}
       +\tfrac{131}{2} b^2\sum_C F_{G_C,t}^{[2]}.                 \tag{10}
$$
Here $G$ is the entire slice. Additional nonbacktracking walks in the upper count are allowed. Each matching in the determinant with an isolated square consists exactly of its single unoriented cycle and a matching on the punctured graph, so no uncontrolled subtraction from an upper bound is made.

### 9.3 Exact determinant and arithmetic

On a punctured graph replace $6I$ in §8 by the diagonal matrix of the remaining degrees. For $m$ remaining bonds on the original 64 vertices, the determinant to invert and square is
$$
 (1-y^2)^{m-64}\det(I-y A_t+y^2(\operatorname{deg}-I)),\qquad y^2=x.
$$
Isolated vertices stay in the matrix. Conjugating by a bipartition scaling changes the off-diagonal $-y$ entries to $-x$ in even rows and $-1$ in odd rows, with twist signs. Clear the denominator $10^{13}$ of $x$ and evaluate by fraction-free elimination. The low polynomial to subtract through degree three is
$$
 1+\operatorname{Tr}(B_t^4)x^2/2+\operatorname{Tr}(B_t^6)x^3/3,
$$
since no shorter closed strings survive. Count those directed walks with the last-to-first reversal forbidden as well. Twists moved by translation differ by a diagonal sign conjugation. Thus at twist size $j$ the sum over squares is $192/\binom3j$ times the sum at one fixed puncture over the twist subsets of that size. The factor already includes the averaging over subsets.

The integer checker following §8 computes the following upper endpoints of $10^{22}V_t$ in order of twist size:
~~~
1383716271808164822853
 496818327792278278015
 141854805170370835051
  19129553352094392514
~~~
The intervals have widths less than 1000 of these units by rounding each of at most eight terms once in each direction, $b<.001$ and $192$ possible copies. All lower endpoints are positive. Thus squaring these particular upper endpoints is valid. The sector norm by Parseval gives
$$
 \boxed{s_2(12{:}\infty)<.058266 .}                              \tag{11a}
$$
In the absence of the isolated-square subtraction the same majorant has norm about $.0671054$, insufficient for the next bound with the stated charges.

### 9.4 Normalization of the raised kernel and the new sum

Write $Z_3$ for the normalized Wilson slice partition $\int\prod v_\beta$ on $4^3$. Apply the axial calculation of §5 in **three** dimensions from zero to $\beta$. For the original Wilson path each adjacent Bessel ratio increases, so $\partial_\beta\log R_j\ge\partial_\beta\log R_1$ for $j\ge1$. The transverse slice has 16 elementary squares. Its means are at least $2R_1$ by the same insertion argument. Each axis has $p=g=4$. Integrate from a positive lower endpoint and let it decrease to zero. The three axes count each face twice. Hence
$$
 Z_3\ge(1+64R_1(\beta)^6)^4 .
$$
In particular the unnormalized upper calculation $65.0613$ in §2 is to be divided by at least $(1+64(.23525)^6)^8$ when bounding the squared norm under the probability law. The constant block of the raised kernel is at least $1+768(.23525)^6 z^4\ge 1+.13z^4$ just from the elementary squares. Subtract its square by orthogonality before compression. Thus on the finite raised input the centered norm satisfies
$$
 c^2\le {65.0613\over(1+64(.23525)^6)^8}-(1+.13z^4)^2<7.551^2.
$$
These lower estimates use the actual unraised spatial coupling in both places.

Use $p=34$ and $u=117.35$ in §8.2, with the same coefficient $13.1365$ and the other reduced to $10.0307$. This gives
$$
 M_{12}\le{(7.551+13.1365\cdot.059280+10.0307\cdot.115934)^2\over34(234.70-34)}
 <.013206 .
$$
Consequently the original ordered residual, including all repeated indices and all cutoffs, satisfies on these inputs
$$
 m'+.2428s_2\le .015077+.013206+.2428(.058266)
       =.0424299848<.04318248.                                    \tag{11b}
$$
Keeping $p=36.19$ instead gives $.013223$ and $.0424469848$, which still suffice. This second constant allows the same two-prefix lemma to handle both routes. No total degree or spin cutoff, no degree-twelve support list and no inference of a first-power conditional bound from a Hilbert–Schmidt norm enter (11a). The arithmetic of (11b) depends on the earlier low-degree and raised numerical inputs described above. This result addresses the cold-box test only. The signed low-harmonic target (1) remains separate.

## 10. The later evaluation at 1.46 and a shorter route into the mirror theorem

This addition uses [the revised raised calculation, §§11–12](RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md) at commit aa954afc99. That revision also corrects the old coefficient comment and supplies a separate cut calculation. The three local files under the directory of §2 have these SHA-256 values.

| File | SHA-256 |
|---|---|
| high_degrees_z1.46.out | 942877B66A791C4C9F4B100FFB936FF5476486F7239676380834EE69531DE8E5 |
| site_sums_z1.46.txt | 0EF3EEEDA8E77B5C0A65011A0C9F66D7996D0DF4FEE21264A99F87DCBBDCDEEC |
| start_at_ten.out | 0225C25348A32A98DB0BAE4EA59C3D0D7B553B50D39BFD52CCF109273BD9B088 |

### 10.1 No independent list of assignments of degree ten for the premise hoth

Write $R$ for the entire centered rest, $L_j$ for its prefix of degrees strictly below $j$, and $P$ for the same list raised by $z^n$ with $z=1.46$. Work at any per-link cutoff $N+1$. The raised calculation gives $\|P\|\le5.084$ on its numerical input $25.8457$. In the following inequalities all norms are Hilbert–Schmidt under the probability law on the same spatial slice.

The two prefixes suffice. The coefficientwise inequality
$$
 44R\ \preceq\ P+19.64L_8+23.36L_{10}
$$
holds because the multiplier is at least 1 in the first prefix, at least $20.64$ from eight on and at least 44 from ten on. The coefficients of the 240 removed walks remain zero throughout. This comparison even works before eliminating any low null features. Take norms by nonnegativity of every pair inner product, then use the two prefix bounds of the ordered contact calculation. Thus
$$
 \|R\|^2\le
 \left({5.084+19.64(.059280)+23.36(.115934)\over44}\right)^2
 <.041436<.042025.                                               \tag{12}
$$
This is the premise of root 2851 after multiplication by $q^4$. It does not require the separate low table of maximum degree ten. The coarser estimate obtained by adding the *whole* prefix through eight to the separately paid tail from ten would count some low mass twice. For a negative arithmetic control replacing $.115934$ by $.125376$ makes the displayed expression exceed $.042025$.

### 10.2 Joint charge from twelve without the puncture calculation

For a particularly short version of (11b), retain only $L_{10}$ in the mixed argument. Take $Y=P+15.32L_{10}$, $p=25$, $u=93.8$. Since $z^6>9.68$, $z^{10}>25$ and $z^{12}>93.8$, the inequality used in §8.2 holds. This gives
$$
 M_{12}\le{(5.084+15.32(.115934))^2\over25(187.6-25)}
           <.011578 .
$$
The unrestricted determinant of §8.1 from degree twelve, adding its degree-six coefficient in $x$ in each twist, gives $.067106$. The combined result is
$$
 m'+.2428s_2\le .015077+.011578+.2428(.067106)=.0429483368 .
$$
This also works for arbitrary repeated indices and all per-link cutoffs, with no degree-twelve atlas or puncture computation. It takes the numerical through-ten joint fee as an input. The independent version (11b) uses a different raised calculation. Neither version supplies a proof of the programs from which the numerical inputs were taken.

### 10.3 The signed low window after the new credit

The endpoint comparison can also be tightened on the same numerical inputs. Normalize as in §9.4, now subtracting the constant entry including the square pairs from §6.1 of the four-response note. This gives
$$
 c^2\le {25.8457\over(1+64(.23525)^6)^8}-(1+.13z^4+.00610z^8)^2<4.557^2 .
$$
Put $b_i=1-z^{i-12}$, $i=4,6,8,10$. Use the weighted sum in [the ordered contact calculation §6](BinaryFarContactFromTheRaisedWilsonKernel615C4AB5CB.md), now using the revised conditional norm $.06303$ through eight. The other coefficients still apply because $z$ only changes the temporal weights. They give
$$
 \begin{aligned}
 m&=.001186 b_6^2+.004341 b_6b_8+.002427 b_6b_{10}+.000287 b_{10}^2,\\
 s&=.039272(b_6-b_8)+.06303(b_8-b_{10})+.074452 b_{10},\\
 \sqrt{H_0}&\le\sqrt{.0061 b_4^2+.045 b_4 s+s^2/4}+
            \sqrt{m+s^2/4}+4.557 z^{-12}<.221568 .
 \end{aligned}
$$
For reproduction the three upper summands are less than $.09475642,.07823286,.04857858$, respectively, by squaring. The full-period expression (6), including $E\ge0$ by Cauchy, now gives
$$
 A_0(2)\le 2\log(1+(.221568/1.1362)^2)<.07465.
$$
The exponential comparison uses the first three nonconstant powers at $.07465/2$. With $A_1(2)>.00015$ and $\Delta_{\ge4}>-.000440$ on the respective companion inputs this implies $J_P<.000292735$. It leaves a factor greater than four relative to (1). Neither the cold-box threshold $31/200$ nor a small high-character tail implies (1). A bound on the remaining signed low contribution in (2) or the midpoint polynomial comparison of §7.2 is still needed.

The integer checker now independently checks the coefficient maxima in (5) of the high-character calculation for each of three, four and five unary factors. It uses a positive-series enclosure through index 35 in units of $10^{-32}$, a degree-34 exponential envelope, full intermediate character products and the same omitted-index allowance. It also checks (12), its loose-prefix control and the second charge $.0429483368$. This is a check of these numerical steps. The full four-dimensional Haar contractions in §7 are separate.

## 11. One cutoff for the low assignments and the same cutoff for both raised moments

Here is a second route to the mirror premise. It uses one low table and the *uncentered* first two moments of the whole raised kernel. It avoids a separate table of the degrees through six, as well as one through ten. Use $z=73/50$, $\beta\in[.48890,.48892]$, and the same periodic spatial law $\pi$ as in §9.4 throughout. The label of an edge runs from $0$ through $N+1$ at cutoff $N$. Total degree is the sum of those integer labels, twice the sum of the spins.

Let $P_N$ now include **all** assignments with the multiplier $z^d$, including the constant and all 240 four-link walks. Write $R_N$ for the unraised layer with just those 240 assignments removed and $L_N$ for the part of $R_N$ of total degree below ten. Use the norm of a kernel on $\pi\otimes\pi$, with centering denoted by a superscript $c$. The following bounds suffice.

1. $\|L_8^c\|\le .11226$. This subscript is the *per-link cutoff*, with maximum label nine.
2. For each fixed $\beta$, for arbitrarily large $K$ **at the same time**,
   $$
   \|P_K\|^2\le 23.7084,\qquad \iint P_K\,d\pi\,d\pi\ge1.716 .
   $$

There is no uniform onset in $\beta$. This second quantifier is on spin cutoffs in a fixed box. It cannot be used as a statement on arbitrarily large sides.

For the first comparison, every feature at total degree below ten has every link label below ten. Retain the full data of an index, including its two matrix indices at each link and its real or imaginary part. Changing the bound on the labels to nine injects these features into the single indicated prefix, preserves the function exactly and preserves membership in the list of excluded walks. Each pair contributes a nonnegative coefficient times the square of one covariance. Therefore $\|L_N^c\|^2\le\|L_8^c\|^2$ for every $N$. The identical injection from the full cutoff $N$ to any $K\ge N$ proves $\|R_N^c\|^2\le\|R_K^c\|^2$. These are comparisons of double sums before any hypothesis on the size of a covariance. In particular no independence of repeats enters.

For the raw input put $a=\iint P_K\,d\pi\,d\pi$ and $b(V)=\int P_K(V,W)d\pi(W)$. By symmetry
$$
 \|P_K^c\|^2=\|P_K\|^2-2\int b^2d\pi+a^2
 \le \|P_K\|^2-a^2 <4.557^2 .
$$
The last bound uses $23.7084-1.716^2=20.763744$. In the unnormalized library weight the mass is $q=\int\rho\,dH$. Both raw integrals have the factor $q^2$, while the sum of the squares of the unnormalized covariances has $q^4$. Removing either of the two one-sided terms would invalidate this argument.

A nonconstant feature surviving the gauge integral has at least four occupied links. Zero labels give a constant. A pendant vertex kills the feature and the remaining nonempty supports have at least four links by the even periodic lattice count. This uses the actual vertex integrals of the SU(2) expansion. For such features the coefficient of $P_K$ relative to the original is at least $4.54$ and from total degree ten it is at least $44$. Thus, modulo constant features,
$$
 44 R_K\preceq P_K+39.46 L_K,\qquad
 \|R_N^c\|^2\le\left(\frac{4.557+39.46(.11226)}{44}\right)^2
 <.041717<.042025.                                                   \tag{13}
$$
Here $\preceq$ compares expansion coefficients. The comparison survives centering because every pair of centered feature products has nonnegative inner product. For a given $N$ select a common $K\ge N$ for the two raw estimates. This proves the mirror premise with the original order of quantifiers. Without removal of the constant entry the numerical allowance $\sqrt{23.7084}$ in place of $4.557$ fails the last test. The calculation with the credited entry also exceeds $.041716$.

The numerical inputs in this argument have specific sources. For the single prefix the near fee and the conditional norm in §11 of [the raised calculation](RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md) give $h^2\le .005526+.06303h$ and hence $h\le.11226$. Only the degree-six and degree-eight lists contribute after projection and centering on that inventory. The bound $\|P_K\|^2\le25.8457/(1+64(.23525)^6)^8<23.7084$ follows on its raised partition input by §9.4. The projection comparison at finite cutoff holds because the uncut positive kernel is the sum of this cutoff and a positive remainder under the same slice law. Their Hilbert–Schmidt inner product is nonnegative. The constant-entry lower estimate from §10.3 holds already with maximum label one, since the listed single and paired squares use only these labels. The integer checker verifies the scalar implications and the two negative controls. It does not certify the large numerical programs. The raised constant entry in (13) is a moment of the spatial transfer, distinct from the full-period partition in (2).

## 12. The full period pays for half of its own variation

This argument uses the original uncut Wilson weights. It gives an endpoint test for (3b) with one rational comparison at $\beta=.48892$. It replaces the mixed integrations of §7 for that sufficient test. The estimate at the endpoint is still required.

Set $a=.48890$, $B=.48892$. In this section write $H(t),F(t)$ for the two **partitions** in §1 with the normalized weight $v_t=e^{t\chi}/Z(t)$. The spatial periods are four. The time periods are two and four. Put $A(t)=2\log H(t)-\log F(t)$, the original $A_0(2)$ at coupling $t$. On the whole positive axis,
$$
 \boxed{\quad H(t)-\tfrac12\sqrt{F(t)}\ \text{is nondecreasing.}\quad} \tag{14}
$$

Here is the proof. On product probability Haar of a spatial slice let $M$ be multiplication by the product of spatial weights. Take the time transfer $T=M^{1/2}J M^{1/2}$ with the normalized temporal convolution and gauge average $J$ of §2 of [the raised calculation](RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md). This representation gives $H=\operatorname{Tr}T^2$, $F=\operatorname{Tr}T^4$. In contrast with §11 the mass of the slice is already included in $T$. It must be held fixed only in the temporal partial derivative.

The temporal derivative $V$ of $T$ is positive semidefinite. Each spin multiplier of $J$ is a product of nonnegative increasing $R_j(t)$, times the fixed orthogonal gauge projection in that sector. This applies also to changing only a subset of the crossing directions throughout a time step. Indeed $R_j$ is a product of adjacent Bessel ratios, each an expectation of $x$ against $e^{2tx}(1-x^2)^{i-1/2}\,dx$ on $[-1,1]$, $i=1,\ldots,j$. Its derivative is twice a variance. These derivative traces are legitimate by compactness and differentiability of the kernels in Hilbert–Schmidt norm. Alternatively the spin sums and their differentiated sums converge absolutely on every compact positive interval by the factorial bound below.

By cyclicity and $T^3\preceq\sqrt F\,T$,
$$
 \partial_{\rm tm} H=2\operatorname{Tr}(VT)
 \ \ge\ 2\operatorname{Tr}(VT^3)/\sqrt F
 =\partial_{\rm tm}\sqrt F .
$$
The operator inequality follows eigenvalue by eigenvalue from $\lambda^4\le F$. Positivity in the trace uses the diagonal entries of $V$ in that basis. No simultaneous eigenbasis is required. For the spatial derivative of $H$, choose one of the two spatial axes of a marked plane as time instead. Vary that plane only. The new transverse slice has a two-site direction with two distinct positive links. The other directions are held fixed and the temporal insertion is again positive. Thus each of the three spatial plane derivatives of $H$ is nonnegative. Finally the **full** torus is isotropic at $t$, giving $\partial_{\rm tm}\sqrt F=(\sqrt F)'/2$ because three of the six planes contain the time direction. This proves (14). The argument does not assign that symmetry to $H$.

In particular, if $D\ge\log(F(B)/F(a))$, then
$$
 e^{A(t)/2}\le\tfrac12+
 \bigl(e^{A(B)/2}-\tfrac12\bigr)e^{D/2},\qquad a\le t\le B .            \tag{15}
$$
Indeed $F$ is nondecreasing and $H(B)\ge\sqrt{F(B)}$ by the same spectral formula. Dividing (14) by $\sqrt{F(t)}$ gives (15). The term $1/2$ matters here. Dropping the half-period derivative would instead give the full cost $D$ on $A$.

### 12.1 A bound on $D$ without a raised partition input

One can use $D=.01232$. In the full torus delete a single face $p$ and condition on all links other than its four boundary links under the deleted weight. No other face contains two of the four links. The four conditional laws are independent translates of $v_{u_e}$ with $0\le u_e\le5t$, by quaternion addition of the five staples. At a zero resultant one uses Haar. Inverting the two negatively traversed variables gives the corresponding dual frames. If $Y=U_p$, the conditional expectation $E_-$ thus obeys
$$
 |E_-\chi_j(Y)|\le (j+1) R_j(5t)^4 .
$$
This step is used **only in the full torus**. A period-two opposite face can destroy the product law.

Let $c=.401$ and $\ell_j(t)=j/t+2 R_{j+1}(t)/R_j(t)-2 R_1(t)$. Differentiating the positive Bessel series gives $R_j'=R_j\ell_j$ for $j\ge1$. We have $\ell_j>c$ throughout the interval by $j/B-2R_1(B)>c$. Restoring the face with its actual weight,
$$
 E_-[v_t'(Y)-c\,v_t(Y)]
 \le -c+\sum_{j\ge1}(j+1)^2 R_j(t)(\ell_j(t)-c)R_j(5t)^4<0 .          \tag{16}
$$
The prime differentiates only the marked face. Divide by the positive deleted-law mean of $v_t$ *after* averaging this inequality. This gives the log derivative per face at most $.401$. Multiplying by $1536(B-a)$ gives $.01231872$. The restoration term $-c\,v_t$ inside the sum is essential to this estimate.

For reproducibility, at indices 1 through 12 use $R_j(B), R_j(5B)$ and $j/a+2 R_{j+1}(B)/R_j(B)-2R_1(a)$. The last ratio comparison is monotonicity of an adjacent ratio. At $j\ge13$, $R_j(t)\le t^j/(j+1)!$ by the series term ratios relative to $I_1$, and $\ell_j(t)\le j/t<3j$ by the same series, since $R_j(t)/t^j$ decreases. Indeed the coefficient ratios $(k+1)!/(k+j+1)!$ decrease with $k$, so the derivative in $\log t$ of their weighted average is twice their nonpositive covariance with $k$. Bound $R_j(5t)\le1$. The series with terms $3j(j+1)^2\,2^{-j}/(j+1)!$ from 13 costs less than $10^{-9}$ by a ratio below $1/2$. The integer checker gives a margin greater than $.0007419$ in (16).

There is a sharp local control. At $B$, put every exterior link equal to the identity. All four resultants equal $5B$ with unit frame, and $E_-\chi_j(Y)=(j+1)R_j(5B)^4$ for **every** $j$. Formula (16) with $.400$ in place of $.401$ is then strictly positive, already by the first twelve terms, with margin greater than $.0004856$. The remaining terms have positive sign. By continuity the failure holds on an open set of positive exterior probability under the deleted and restored measures. This refutes the uniform conditional replacement by $.400$. It gives no lower bound of $.400$ on the unconditional derivative.

### 12.2 A smaller $D$ on the raised numerical input

On the raised partition estimate of §10 one may use $D=.001407$. To see this, take $t$ fixed and multiply the temporal sector of total degree $d$ by $\exp(ud)$, holding the spatial factor at $t$. Denote the resulting transfer by $T(u)$, with $T(0)=T$. Its derivative at zero dominates $tV$ by $tR_j'\le jR_j$. For $0\le u\le\log z$,
$$
 g(u)=\log\operatorname{Tr} T(u)^4
$$
is convex. For a proof, use the eigenbasis at an intermediate point. Each diagonal entry is log convex by Hölder on the positive sector expansion. Apply Hölder to the sum of fourth powers and use the spectral Jensen inequality $\sum_i\langle e_i,T(v)e_i\rangle^4\le\operatorname{Tr}T(v)^4$ at the two ends. This also handles zero diagonal entries. The same argument goes through finite truncations and summable tails.

Now $\operatorname{Tr}T(\log z)^4\le(\operatorname{Tr}T(\log z)^2)^2\le25.8457^2$ on the input at $z=1.46$, and $F(t)\ge1$ by normalized axial positivity from $t=0$. The bound needed here is the **absolute** raised partition uniformly in $t$, before dividing by $Z_3^2$. The secant from zero dominates $g'(0)$. Full isotropy then gives
$$
 \frac{d}{dt}\log F(t)=2\partial_{\rm tm}\log F(t)
 \le\frac{4\log 25.8457}{t\log 1.46},\qquad
 \frac{4\log 25.8457}{\log 1.46}\log(B/a)<.001407 .
$$
There is no raised input needed for §12.1.

### 12.3 One rational comparison of the original periodic products

At the upper endpoint only, replace every **unnormalized** face exponential by $b(Y)=\sum_{j=0}^{12}(B\chi(Y))^j/j!$. Denote the resulting product Haar integrals by $H_{12},F_{12}$. All occurrences of each link use the same Haar variable. The scalar normalizers cancel since $2\cdot768=1536$. The relative pointwise error is at most $e^2/13!<8/13!$ and the absolute log error is at most $8/(13!-8)<1.3\cdot10^{-9}$. In particular $b$ is positive and
$$
 \left|A(B)-\log(H_{12}^2/F_{12})\right|<.000004 .
$$
Both integrals are rational by expanding in the real coordinates of unit quaternions. An odd coordinate exponent gives zero. For exponents $2k_i$ at the same link, $m=\sum k_i$, the Haar moment is $\prod_i(2k_i-1)!!/[2^m(m+1)!]$ by the radial Gaussian integral. This degree twelve is a **per-face Taylor degree**. It does not limit the total temporal degree of §11.

Each row gives a sufficient test if $H_{12}^2\le p F_{12}$ at the single upper endpoint.

| Input for $D$ | $p$ | Bound $A(t)<U$ | Consequence throughout $I$ |
|---|---:|---:|---|
| (16) | 1.01045 | .016610 | (3b) |
| (16) | 1.02300 | .028990 | $\Delta<.029$ |
| raised partition | 1.01602 | .016610 | (3b) |
| raised partition | 1.02868 | .029000 | $\Delta<.029$ |

In fact (15) uses $\exp(A(B)/2)\le\sqrt p\,e^{.000002}$. To check each row it suffices to square the positive sides of
$$
 e^{D/2}e^{.000002}\sqrt p < e^{U/2}-\tfrac12+\tfrac12e^{D/2}.
$$
Use the same upper exponential for both instances of $e^{D/2}$, since the coefficient after subtraction is positive. The bounds are $1+x+x^2/2$ and $1+x+x^2/[2(1-x/3)]$. The checker verifies each row and fails this calculation on increasing $p$ by $.00002$. For (3b) use $A_1(2)\ge0$ by the blocked positive transfer, the lower bound $D_{\ge4}>-.000695$ of the high-character paper, and the local replacement error. Indeed $(.016610+.000695)/256+4\cdot10^{-10}<.00006761$. For the other rows only $A_1(2)\ge0$ is needed.

These are one-sided sufficient tests. Failure of one does not refute (3b). The four integer comparisons in the checker test the implications, **not** the values of $H_{12}$ and $F_{12}$. No integration of those two full products has been certified here.

## 13. A relative bound on the signed difference itself

The full-period subtraction gives a stronger result. This one removes the large numerical input from the wider endpoint test. It also gives a side-dependent estimate for the uncut Wilson law.

Let $N\ge2$ be an integer. Use time periods $N$ and $2N$ and common spatial side $2N$ with normalized Wilson faces, and write $H_N,F_N$ for the partitions. At a fixed coupling the same positive transfer $T$ gives both. Define
$$
 E_N=H_N-\sqrt{F_N},\qquad
 Y_N=\frac{E_N}{\sqrt{F_N}}=\exp(A_0(N)/2)-1,\qquad m=3(2N)^3 .
$$
The equality uses the exact factor of two in the half-period log and counts all $4Nm$ faces of the full box. For $a\le b\le t\le B$,
$$
 0\le Y_N(b)\le \exp\!\left[3.27254\,N m(t-b)\right]Y_N(t).             \tag{17}
$$

**Proof.** In the notation of §12 keep the spatial law on the two sides of $J$. Put $D(V)=\partial_t\log M(V)=\sum_{p\,\mathrm{sp}}(\chi(V_p)-2R_1(t))$, a bounded multiplication operator. Thus $T'=V_{\rm tm}+(DT+TD)/2$ with $V_{\rm tm}\succeq0$. This time differentiate the entire difference first. Set
$$
 L=T^{N-1}-T^{2N-1}/\sqrt{F_N},\qquad C=TL .
$$
Both are positive since $\lambda^N\le\sqrt{F_N}$ at every eigenvalue, and $\operatorname{Tr} C=E_N$. The trace derivatives give the exact signed identity
$$
 E_N'=N\operatorname{Tr}(V_{\rm tm}L)+N\operatorname{Tr}(DC).             \tag{18}
$$
Here the two occurrences of $D$ have combined by cyclicity, since $L$ commutes with $T$. The two time periods and their powers in $L$ are essential. Neither $D$ nor $V_{\rm tm}$ was commuted through $T$. The first term is nonnegative. The second is at least $-Nm(2+2R_1(t))E_N$ since $D\ge-m(2+2R_1(t))I$. This is a lower estimate on the *same signed difference*, even where that difference is arbitrarily small. It is distinct from charging the two raw partition derivatives.

The full-face calculation (16) holds verbatim on every full torus of side $2N\ge4$. Thus $(\log F_N)'\le4Nm(.401)$. Use $R_1(t)<.23527$ to get $Y_N'\ge-Nm(2+.47054+.802)Y_N$. An integrating factor proves (17), including possible zeros of $Y_N$. In particular there is no use of a gap, a positive lower bound on the defect, or a norm inequality on two different probability spaces. The factor in the exponent is $78.54096 N^4$. This is useful on intervals of width $O(N^{-4})$. It yields no bounded multiplier for a fixed coupling interval on cofinal sides.

For the requested side $N=2$, the exponent in (17) is at most $.0251331072<.025134$. At $B$, let $p=H_{12}^2/F_{12}$ for the two rational Haar products of §12.3. The signed logarithm approximation can use $.000003072$ in place of $.000004$ by the two-period bound in the accompanying module. Thus
$$
 \exp(A_0(2;b)/2)\le
 1+e^{.025134}\big(e^{.000001536}\sqrt p-1\big).                       \tag{19}
$$
The term in parentheses is nonnegative since $A_0(2;B)\ge0$. This estimate yields the following **two distinct tests** without the raised partition or low-spin tables.

| One upper-endpoint comparison | Conclusion on the closed interval |
|---|---|
| $H_{12}^2\le1.01632\,F_{12}$ | $A_0(2)<.016610$ and hence (3b) using the scalar high-character and local errors in §12.3 |
| $H_{12}^2\le1.02868\,F_{12}$ | $A_0(2)<.029$ and hence $\Delta<.029$ by nonnegativity of $A_1(2)$ |

For a check use the two exponential envelopes of §12.3, square positive sides, and retain the subtraction of one in (19). Both checks fail on increasing the respective trial ratio by $.00001$. This is a control on the scalar argument. It is not an evaluation of the Wilson endpoint. Equation (18) and the implications from the two trial ratios are paper proofs. The outstanding calculation is an upper bound on the rational product ratio, or a stronger estimate on the signed moment using the blocked endpoint as well.
