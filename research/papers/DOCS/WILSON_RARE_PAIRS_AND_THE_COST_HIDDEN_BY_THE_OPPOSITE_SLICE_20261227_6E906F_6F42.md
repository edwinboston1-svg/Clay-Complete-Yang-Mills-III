# Wilson rare pairs and the cost hidden by the opposite slice

**27 December 2026 · 6F42 · finite periodic SU(2)**

I use [E, Ordered entropy and the cost of collective attenuation](WILSON_ORDERED_ENTROPY_AND_THE_COST_OF_COLLECTIVE_ATTENUATION_20261227_8518B2_6F42.md) at 6e906fb008 and [C, Two physical cuts](WILSON_TWO_CUT_FLUX_AND_THE_HIGH_ATTENUATION_FRONT_20261227_0BD57D_6F42.md) at 8518b2fa44. Equations attributed to E and C use their numbering. For the exact Haar slabs see [R, NormalizedReplicaIdentityForTheWilsonMeasure4D](../LEAN/aperanton/Aperanton/NormalizedReplicaIdentityForTheWilsonMeasure4D.lean#L285).

## Result

I prove a quantitative obstruction to the proposed comparison by two Wilson arcs, even with boundary alignment. On the wide box and at **every** coupling of the stopped path, outside a set of independent starts of mass at most $\exp(-9(2n)^3/256)$, keeping those arcs costs **more than $3.6 n$ extra** in negative log affinity. This holds for the whole class of frame and link rotations in §4, including geodesic interpolations and the identity alignment. The budget in E (29) is $.03 n$ and its required probability is at least $\exp(-.0465n)$. The obstruction holds even conditioning on the observed slice. It concerns a loss under lifting. It places no such lower bound on the cost of the observed slice.

I also prove the slice estimate itself on a short interval, and give a positive lower bound for its probability at every width. The latter is exponentially too small in the spatial volume. The full-width target stays open.

## 1. Audit of the law and the stopped test

Use unit quaternions, probability Haar, one factor $\exp(t\chi)$ on each unoriented face with $\chi=2\operatorname{Re}$. See [LatticeGaugeModel4D, lines 498–509, 748–751, 1412–13, 2543–47](../LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean#L498). Fix a dyadic $M_0\ge 2^{22}$, $i\ge0$, $N=2^i M_0$, $n=N/2$, $h=n/2$, $\ell=h/2$. For the defining carrier, with intercept $2c_0$ and zero corrections, [the two-loop definition](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) gives
$$
 c_0=11/(6\pi^2),\quad t_{-1}=.32957,\qquad
 t_i=c_0[2+i\log2+(51/121)\log(2+i\log2)] .
$$
Use $a=t_{i-1}<b\le t_i$, $w=b-a<.153$, $t\in[a,d]\subseteq[a,b]$, $.32957\le t\le .2\log n$ as in E §1. The first-hit comparison assumes $A(a,n)<.10$, $A(a,n/2)\le.28$ and the first $.28$ hit at $b$ for $A(t,n)$. These are premises on one base. In particular a hit need not exist.

Write $V$ for the number of spatial vertices, either $(2n)^3$ (wide) or $n^3$ (quarter). $K$ is the symmetric Wilson transfer with all time links integrated and the two spatial half weights, R 285–323. Use $Z_p=\operatorname{Tr}K^p$, $B_p=Z_p/\lambda_0^p$ and $g_p=\log B_p$. Include each positive eigenvalue with its multiplicity and count the simple vacuum once. The zero sector contributes zero to positive moments. Write $A_p=2\log Z_p-\log Z_{2p}=2g_p-g_{2p}$ at the indicated spatial volume. $A(t,r)$ uses $p=r$ on side $2r$.

For any even short period $p$ here put $J=K^{p/2}$, $r(x)=K^p(x,x)$. R 375–439 gives the exact continuous slab with index $p/2-1$, the two-cut expectations and the two unnormalized masses. With slice Haar as reference the laws are
$$
 \begin{array}{c|c|c}
 \text{period and separation} &\text{joint density}&\text{start}\\ \hline
 p,\ p/2& J(x,y)^2/Z_p&r(x)/Z_p\\
 2p,\ p/2& J(x,y) K^{3p/2}(x,y)/Z_{2p}&K^{2p}(x,x)/Z_{2p}\\
 2p,\ p& K^p(x,z)^2/Z_{2p}&K^{2p}(x,x)/Z_{2p}.
 \end{array}                                                     \tag{1}
$$
Divide by the respective start for each transition. On a common arc condition on both cuts and divide the arc weight by $J$. On a smaller record project the likelihood from the larger one. At $p=n$ the first two lines are the periodic laws of C (1). At $p=h$ on the wide box the last line is the first line at $p=n$. The vacuum pair $\Omega(x)(K/\lambda_0)^{p/2}(x,y)\Omega(y)$ is separate.

For (29) take $p=h$ and define $\mu(dx)=r(x)dx/Z_h$, $P_x(y)=J(x,y)^2/r(x)$ and $\nu=\mu\otimes\mu$. The observations are real positive densities. Composition and symmetry give
$$
 c(x,z)=\int\sqrt{P_xP_z}=\frac{K^h(x,z)}{\sqrt{r(x)r(z)}},\quad
 \frac{d\bar F}{d\nu}=e^{A_h}c^2,\qquad
 E_\nu c^2=e^{-A_h},\qquad
 A_h=2E_\nu[-\log c]-D(\nu\Vert\bar F).                     \tag{2}
$$
Here $\bar F$ is the last line of (1). The two starts are independent under $\nu$. The likelihood occurs once. Taking its negative logarithm fixes the direction and the subtractive sign of the correction.

### What brings a coupling into this test

On the wide box write $e_j=-\log(\lambda_j/\lambda_0)$, $q=1/8$, $\kappa=(n+2)e^{-(b-t)/2}-2$, $k=2\lfloor\kappa/2\rfloor$, $\theta=(\kappa-k)/2$, $y_t(e)=(1-\theta)e^{-ke}+\theta e^{-(k+2)e}$. Use $k=n-2,\theta=1$ at the right endpoint if retaining two powers. Then $k/n>.9263$. Exclude the vacuum from sums marked $+$. Stop at $d$ where $Y=\sum_+y_t(e_j)$ first hits $.15027$. The high derivative uses the strict mask $q<e_j<2(24n^3)\Gamma(t)/n$ of E §1, with $\Gamma(t)=\min(4t,2+\frac43\log(6(16t)^{3/2}))$. It includes the negative motion of the polynomial weights. Put
$$
 U=\sum_+y_t(\max(e_j,q)),\quad W=y_t(q),\quad C_q=\#\{j\ge1:e_j\le q\}.
$$
By [C (12)–(16)](WILSON_TWO_CUT_FLUX_AND_THE_HIGH_ATTENUATION_FRONT_20261227_0BD57D_6F42.md#L233) the restored signed integral is
$$
 I_u^\circ=U(d)-U(a)+\int_a^d(-W')C_q\,dt+\mathcal E,\quad
 |\mathcal E|<E_0=4\cdot10^{-9}w^2+10^{-29}w .               \tag{3}
$$
The sign follows by subtracting $\sum_+(y_t(e_j)-W)_+$ from $Y$. At a persistent contact the derivative of the difference is zero almost everywhere. The excluded tied block still contributes to $C_q$. All counts include multiplicities. Reversals of slopes and crossings have no jump contribution. The original $b,w$ remain in the comparison. If the integral is oriented backwards its sign changes, and the one-sided estimate must be rederived with the appropriate initial data.

This invocation uses C §5 as a paper estimate. In its notation $R_t=84e^{16t}$, $L_*=44\log n$ and the one good event is $|B|\le18(\sqrt{96 n^3R_tL_*}+2R_tL_*/3)$. The shifts in the slice mean and outer-conditioned current are
$-E[(V_{\rm slice}-\pi V_{\rm slice})1_{\mathcal G^c}]/\Pr(\mathcal G)$
and $-E[B1_{\mathcal G^c}\mid z,y]/\Pr(\mathcal G\mid z,y)$.
The angular complement is $E[1_{\mathcal G^c}G_*(\bar Y-E[\bar Y\mid\mathcal G])]$, with the centered outer insertion, its two physical powers and its vacuum subtraction. Restore the full angular sum minus the low spherical sum before deleting the far tail. The shared exceptional coupling set has measure at most $10^{-10}w^2/N^4$. The debit is bounded by $(222+33+328)n^4$ times that measure, and the tail and configuration errors are in $E_0$. **No** such indicator or signed insertion is included in (1) or (2). A sign-changing source cannot serve as a probability tilt in the argument below. There is no additional deletion of couplings or conditioning on an exterior mask.

Failure $I_u^\circ>.22w$ requires $w>1/(1000n^3)$ by C (15) and, using $WC_q\le U$ and $-W'/W<.072n$, forces some $t_*\in(a,d)$ on the restored path with $U>1/(5000n^3)$. This works even when the atom at $d$ in the comparison measure was in the removed set. For each positive level,
$y_t(\max(e,q))\le W e^{hq}e^{-he}$. With $B_n<1.167$ this gives at the same coupling
$$
 A_h>2[(.9263-.5)n/8-\log(5000n^3)]-\log1.167
 >.10652n .                                                 \tag{4}
$$
The lower coefficient at $n=2^{21}$ exceeds $.10652515$ and increases thereafter. [The transverse half-side theorem](../LEAN/aperanton/Aperanton/ThermalModesOfTheWilsonComparisonFromTheNextSmallerBox4D.lean#L90) at $h$ gives $A_h\le27A(t,h)$, so $A(t_*,h)>n/254$. From (2) the high witness requires
$$
 \nu\{c\ge e^{-.03n}\}<e^{-.04652n}.                         \tag{5}
$$
In E (29) the lower requirement is $e^{-.0465n}$, with margin $.00002n$. The quarter version uses $x=.001$, $y=.00193$, $2x+y=.00393<1/254$ on **side $n$**.

For E (30) let $d\zeta=\delta_d+(-W'/W)dt$, $\eta=\zeta([a,d])$. At each current $t$ freeze $k,\theta$ also at the comparison coupling $a$. Use the weight list with coefficients $c_k=(1-\theta)k/n$, $c_{k+2}=\theta(k+2)/n$, including vacuum numerator $\kappa/n$. E (7)–(9) give, for either the mixture divergence or the average with current weights $c_p B_p/\sum c_p B_p$ of the two fixed-power divergences,
$$
 U\le e^{-.0000475n}+\frac{1.151}{.0986n}
       (\mathscr D+e^{-.00007n}).
$$
Indeed the first $\lceil e^{.11574n}\rceil-1$ excited labels cost at most $e^{-(.9263/8-.11574)n}$. The remaining initial mass is at most $11.29(11.29/e^{.11574n})^{.8526}<e^{-.09867n}$ using $B_h(a)<12.29$. Apply the exponential variational bound with score $.0986n$ on that tail. Negative signed changes are retained in the full divergence. Solving (3) using this estimate gives precisely the right side of E (30),
$$
 \frac{.0986n}{1.151}(.22w+U(a)-E_0-\eta e^{-.0000475n})-\eta e^{-.00007n}.
$$
That is an upper budget for $\int\mathscr D\,d\zeta$, not an estimate of its value. No identification of ordered eigenvectors is required.

## 2. Two actual probability bounds

For $x>0$ write $p_x(t)=\nu\{c\ge e^{-xn}\}$. Pointwise comparison of $c^2$ on the two parts gives
$$
 p_x(t)e^{-2xn}\le e^{-A_h(t)}
 \le p_x(t)+(1-p_x(t))e^{-2xn}.                             \tag{6}
$$
In particular $A_h(t)\le yn-1$ and $y\le2x$ suffice for $p_x(t)\ge e^{-yn}$, since $e>2$.

**Near the initial point.** For either orientation, $A_h(a)\le27(.28)=7.56$ on the wide box. For that box the absolute pressure differences on the two periods give $A_h(t)\le7.56+192n^4|t-a|$, by [ColdSetStructure4D, lines 88–108](../LEAN/aperanton/Aperanton/ColdSetStructure4D.lean#L88). The two terms cost $2(12Vh)$ and $12V(2h)$ per unit coupling. Hence E (29) holds for $n^3|t-a|\le.000242$. Here $192(.000242)=.046464$ and $.000036 n>8.56$.

The sharper paper pressure interval in [E (18)–(19)](WILSON_ORDERED_ENTROPY_AND_THE_COST_OF_COLLECTIVE_ATTENUATION_20261227_8518B2_6F42.md#L257) has length $R_a=\min(3.21,16/a)$ in units of $3V$ times the period, on the forward step. Keep the difference of the two normalized derivatives. Then
$$
 \begin{array}{ll}
 A_h(t)\le7.56+24n^4R_a(t-a)& (V=(2n)^3),\\
 A_h(t)\le.28+3n^4R_a(t-a)& (V=n^3).
 \end{array}
$$
Thus (29) holds up to $.001937/(R_a n^3)$, and E (27) up to $.000643/(R_a n^3)$. In the latter case $.00193-.000643(3)=.000001$ and $.000001n>1.28$. These are direct bounds on the rare events. E (22) already treats the high integral on a longer short interval by a different test.

**Every width.** Fix $t$ and either box. Fix a tree on the starting slice by vertex gauges with root identity. Successively changing variables from tree links to vertex gauges preserves product Haar by leaf integration. Transform all incident time links by the same gauge, identity at other times. The action is unchanged, the opposite slice is fixed and the vertex integrals have mass one. On the remaining $r_0=2V+1$ spatial links use product Haar $dx$ and write $p(x)$ for the new starting density. Independent quotient samples compute the same $p_x(t)$ as in the original variables because $P_x$ is invariant under start gauges.

Use $x_0$ for the desired exponent, either $.03$ or $.001$. Set
$$
 \delta^2=\frac{x_0 n}{6t r_0}<1,\qquad
 b=\Pr_{\rm Haar}\{|U-1|\le\delta\}\ge\delta^3/6 .
$$
Start with the genuine short circle and right multiply just these $r_0$ links by independent quaternions uniform in the indicated chord ball. Denote the increments by $R$, the new start by $z$, the joint sampling law of $(x,z)$ by $Q$ and the resulting marginal of $z$ by $\xi$. For fixed $R$ this is Haar preserving. The relative entropy of the pushed **whole** law against the original is the original expectation of $t(S(x,\omega)-S(z,\omega))$ for the full character sum $S$ and all other variables $\omega$, since the two normalizers agree. Averaging in $R$, each affected face with $k$ moved links has conditional mean trace $\gamma^k\chi$ with $\gamma=E\operatorname{Re} R_e\ge1-\delta^2/2$. Each has distinct links even with some tree links fixed. Both orientations give the same scalar. Since $\sum k=6r_0$ including spatial faces, the mean entropy is at most $12t r_0(1-\gamma)\le x_0 n$.

Disintegrate that entropy first in the start at fixed $R$. It is the sum of the starting divergence and the mean divergence of the remaining variables. Average in $R$, use convexity on the first and projection to the opposite slice on the second. Jensen under $P_x$ gives $D(P_x\Vert P_z)\ge-2\log c(x,z)$. Thus
$$
 D(\xi\Vert\mu)+2E_Q[-\log c]\le x_0 n.                     \tag{7}
$$
Here and in this paragraph $\mu=p\,dx$ in tree coordinates. Also $E_\mu e^{(-\log p)_+}=\int\max(1,p)dx\le2$. The entropy variational inequality gives $E_\xi(-\log p)_+\le D(\xi\Vert\mu)+\log2$. Consequently $2(-\log c)+(-\log p(z))_+\le2x_0 n$ on $Q$-mass at least $1/2-\log2/(2x_0 n)>1/3$. There $dQ/d\nu\le b^{-r_0}e^{2x_0 n}$. This proves
$$
 \boxed{p_{x_0}(t)\ \ge\ \tfrac13 e^{-2x_0 n}(\delta^3/6)^{r_0}.} \tag{8}
$$
It holds without a starting defect or a small coupling displacement and charges the changing marginal explicitly. At $n=2^{21}$, $t=.32957$ on the wide box, its negative log divided by $n$ exceeds $3.93\cdot10^{15}$. The desired upper budget on that negative log divided by $n$ is $.0465$. The estimated probability is a lower bound only. The next sections show a limitation of trying merely to optimize the deterministic alignment of the lifted fields.

## 3. Two interpolations and their exact relationship

For potentials $V_0,V_1$ on one compact probability space with positive continuous weights, put $l(s)=\log\int\exp((1-s)V_0+sV_1)$, $k(s)=\min(s,1-s)$. The affine interpolation is of log weights on a **common** fiber. Differentiation under the integral and two integrations by parts give
$$
 -\log\operatorname{Aff}=\tfrac12[l(0)+l(1)]-l(1/2)
 =\tfrac12\int_0^1 k(s)\operatorname{Var}_s(V_1-V_0)\,ds.  \tag{9}
$$
The variance is under the interpolated density divided by its own partition function. In particular $\int k=1/4$. For the observed slice take $V_0=2\log J(x,y)$, $V_1=2\log J(z,y)$ with normalizers $r(x),r(z)$. Write $\omega_s$ for the normalized interpolant on $y$. Then $\omega_{1/2}(dy)=J(x,y)J(z,y)dy/K^h(x,z)$.

For the lift let $S_x,S_z^\Phi$ denote dimensionless **log weights** of the two circles on the common variables $(y,\omega)$ after aligning the second circle by a fiberwise Haar-preserving map $\Phi$ fixing $y$. Include $t$ in these weights. At fixed $y$ let $L_u(y)=\log\int\exp((1-u)S_x+uS_z^\Phi)d\omega$ with conditional expectation $E_{u,y}$ and write $\Delta=S_z^\Phi-S_x$. We have $L_0=V_0,L_1=V_1$. Put $B_y=(L_0+L_1)/2-L_{1/2}$ and denote the lifted affinity by $\widehat c$. The exact formulas are
$$
 \begin{aligned}
 -\log c
 &=\tfrac12\int_0^1 k(s)
       \int_0^1\!\!\int_0^1
       \operatorname{Cov}_{\omega_s}\big(E_{u,y}\Delta,E_{v,y}\Delta\big)
                  \,du\,dv\,ds,\\
 \widehat c &= c\,E_{\omega_{1/2}}e^{-B_y},\qquad
 B_y=\tfrac12\int_0^1 k(u)\operatorname{Var}_{u,y}\Delta\,du .
 \end{aligned}                                                \tag{10}
$$
The first identity uses $L_1-L_0=\int E_{u,y}\Delta\,du$. The second integrates the lifted geometric mean at fixed $y$, then integrates $y$. The marginal of the interpolated lift at $u$ generally differs from $\omega_u$. Projecting increases affinity. Swapping $x,z$ and reversing the interpolation has the same cost. These identities hold for bounded measurable alignments by the same dominated differentiation.

## 4. The full transformed action

Orient both arcs from the held slice to the observed slice, reversing the second arc. Inversion preserves Haar and the real trace. Set all time links to identity by successive vertex rotations in each open arc, retaining the two relative vertex frames $g_\pm$ at the observed end. This is just successive Haar substitution. Equivalently condition on all time links first and change the coordinates of each interior slice by the accumulated vertex rotations. Write $X_{\epsilon,0}=x$, $X_{\epsilon,\ell}=g_\epsilon y$, where $(g y)_{vw}=g_v y_{vw}g_w^{-1}$. Denote the spatial sum by $S_{\rm sp}$. Then
$$
 S_x=t\left[S_{\rm sp}(x)+S_{\rm sp}(y)
 +\sum_{\epsilon=\pm}\left\{\sum_{j=1}^{\ell-1} S_{\rm sp}(X_{\epsilon,j})
 +2\sum_{j=0}^{\ell-1}\sum_e X_{\epsilon,j,e}\cdot X_{\epsilon,j+1,e}\right\}\right]. \tag{11}
$$
All $X_{\epsilon,j}$ with $0<j<\ell$ and both $g_\epsilon$ have product Haar as reference. At fixed $x,y$ each separate arc includes its two spatial **halves** and is divided by $J(x,y)$, including integration of its own frame. The two arcs given $x$ alone have joint normalizer $r(x)$ after integrating $y$. There is no independently chosen unweighted physical relative frame.

Take rotations $R_{\epsilon,j,e}\in SO(4)$, acting by left and right unit quaternion multiplications. Let $\widetilde X_{\epsilon,0}=z$, $\widetilde X_{\epsilon,j,e}=R_{\epsilon,j,e}X_{\epsilon,j,e}$ inside and $\widetilde X_{\epsilon,\ell}=\tilde g_\epsilon y$ with a Haar-preserving frame rearrangement. Rotations can depend measurably on the starts, $y$ and the frames. This includes deterministic rotations of the original links with time-link rotations absorbed into the frames. Conditional on all time links the interior changes remain orthogonal. For the proof it suffices that after holding fixed the other variables, the first two interior layers on each arm are changed by such product rotations independent of the two layers, and the transformed remaining coordinates do not depend on them. Require preservation of the whole reference on each $y$ fiber.

Writing $\widetilde P$ for the oriented product of the transformed spatial links around $P$, we get
$$
 \begin{aligned}
 \Delta/t={}&S_{\rm sp}(z)-S_{\rm sp}(x)\\
 &+\sum_{\epsilon=\pm}\sum_{j=1}^{\ell-1}\sum_{P}
       2\operatorname{Re}(\widetilde P_{\epsilon,j}-P_{\epsilon,j})\\
 &+2\sum_{\epsilon=\pm}\sum_{j=0}^{\ell-1}\sum_e
  [\widetilde X_{\epsilon,j,e}\cdot\widetilde X_{\epsilon,j+1,e}
                 -X_{\epsilon,j,e}\cdot X_{\epsilon,j+1,e}].
 \end{aligned}                                                \tag{12}
$$
The normalized log difference also has $-\log r(z)+\log r(x)$, or $-2\log J(z,y)+2\log J(x,y)$ conditional on $y$. These constants cancel in (9). The middle line survives unless the rotations respect the spatial plaquette interactions. The following bound prevents its cancellation with just the first temporal mismatch in the full lifted variance. We never sum individual face variances as though the faces were independent.

## 5. A uniform lower bound for the conditional loss

Fix an ordered pair $x,z$ and a value of $y$. Put $D=1+6t$. Let $\mathcal P$ be the spatial $1,2$ plaquettes with even total spatial base parity. There are $V/2$. They are link disjoint, and their positive direction-1 base links do not occur together in a face. Define
$$
 d_P=\big||\operatorname{Re}P(x)|-|\operatorname{Re}P(z)|\big|.
$$
Taking absolute real parts here allows each corner to choose the closer central sign. It is used only in the lower bound on the cost of **lifting**.

### One-link and corner estimates

At each $u$ in (10), given all other variables, an interior link of the first two layers has density proportional to $\exp(2r a\cdot U)$ on $S^3$ for a unit vector $a$ and $0\le r\le6t$. In (12) each term is linear in that link, with coefficient of length at most one in units $2t$ in each action. Convex combination keeps this bound. At $r=0$ use the isotropic limit. With $b_0(r)=\int e^{2r a\cdot U}$, $\mu_1=(\log b_0)'$, the axial and transverse covariance eigenvalues are $\mu_1'/4$ and $\mu_1/(4r)$ by radial differentiation. They are at least $1/(4D^2)$ and $1/(4D)$, respectively. Indeed integration by parts with real coordinate density $(2/\pi)\sqrt{1-z^2}$ gives
$\mu_1'=4-3\mu_1/r-\mu_1^2$. Compare $\mu_1$ with $r/(1+r)$ from zero. At contact its derivative is strictly larger. For the derivative compare with $(1+r)^{-2}$. At contact the difference of slopes multiplied by $r(1+r)^3$ is at least $5r+r^2$ by the first comparison. The series $\mu_1=r+O(r^3)$ starts both strict comparisons.

For $B$ the difference of two orthogonal matrices of the same determinant, the maximal singular value occurs at least twice. Reduce to $I-Q$ with $Q\in SO(4)$ and its two rotation planes. For a conditional link covariance $\Sigma$ this gives
$$
 \operatorname{tr}(B\Sigma B^\top)
 \ge\frac{\|B\|_F^2-\|B\|_{\rm op}^2}{4D}
 \ge\max\left\{\frac{\|B\|_F^2}{8D},\frac{\|B\|_{\rm op}^2}{4D}\right\}.  \tag{13}
$$

On one arm abbreviate the first-layer rotation by $R_e$. In an oriented plaquette use the inverted coordinate and the induced orientation-preserving rotation for a reversed link. Write these four rotations as $v_i\mapsto l_i v_i r_i^{-1}$. At corner $i$ put $g_i=r_i^{-1}l_{i+1}$ cyclically and $\kappa_i=\min_{\pm}|g_i\mp1|$. Unit products and cyclicity of the trace give
$$
 d_P\le\sum_{e\in P}\big(|R_e^\top z_e-x_e|+\kappa_e\big).     \tag{14}
$$
First replace the four $z$ links by $R_ex_e$, then replace each corner by its closest sign. The product of those signs has no effect on the absolute real part.

Let $F_e$ be the vector coefficient of $X_{1,e}$ in $\Delta/(2t)$ after freezing other links, dropping the arm label. Write $b_e=E_{u,y}|F_e|^2$. The next oriented edge $f$ at this corner occurs in exactly one face with $e$. With other links held, $F_e$ depends on $X_{1,f}$ through a matrix difference $B$. Its two orthogonal matrices have the same determinant. Their relative trace is $4\operatorname{Re}g_e\operatorname{Re}q'$ for some unit $q'$. To see this write the two bilinear forms as $\operatorname{Re}(v_e v_f q)$ and $\operatorname{Re}(v_e g_e v_f q'')$. The common conjugation in the coefficient of $v_e$ cancels in the relative matrix, and $\operatorname{tr}(L_a R_b)=4\operatorname{Re}a\operatorname{Re}b$ by the quaternion basis. Therefore $\|B\|_F^2\ge8(1-|\operatorname{Re}g_e|)=4\kappa_e^2$. By (13) the corresponding conditional second moment is at least $\kappa_e^2/(2D)$.

For clarity, if rotations depend on the frames or later variables, all expectations in the local calculation from (13) through (16) first condition on those variables too. The laws of the first two layers retain all interactions with those fixed data. Only after (16) is obtained do we average these data out by total variance.

### Keeping the temporal and spatial terms together

For the same $e$, freeze everything except the four first-layer parallel links opposite $e$ in its spatial faces and the corresponding link in layer two. These five variables share no face with one another, so they are conditionally independent, including in the interpolated law. The link $e$ itself is held in this calculation. In a common orientation,
$$
 F_e=A_e+\sum_{i=1}^5 B_i W_i,\qquad A_e=R_e^\top z_e-x_e.
$$
Again $B_i$ are differences as in (13). Put $m_i=E W_i$ in this conditioning. Since $|m_i|\le1$,
$$
 |A_e|^2\le(1+20D)
 \left(\big|A_e+\sum B_i m_i\big|^2+
            \sum\operatorname{tr}(B_i\Sigma_iB_i^\top)\right).
$$
Indeed use Cauchy on the mean and the five terms with weights $1,4D,\ldots,4D$. The bracket is the conditional second moment of the **sum**. Thus
$$
 |A_e|^2\le(1+20D)b_e,\qquad
 \kappa_e^2\le2D b_e,\qquad d_P^2\le144D\sum_{e\in P} b_e.    \tag{15}
$$
The last coefficient uses $4(\sqrt{21}+\sqrt2)^2<144$.

Color the selected first-layer links by direction and base parity, four classes across both arms. Given the other links, a class is independent and $\Delta$ is affine jointly on it. For each class its conditional variance averaged over the rest is at least $t^2 D^{-2}\sum b_e$ on that class. Average those four inequalities and use both copies of (15). By total variance and (9) this proves, uniformly in $u$ for the variance and in $y$ for both,
$$
 \operatorname{Var}_{u,y}\Delta\ge
    \frac{t^2}{288D^3}\sum_{P\in\mathcal P} d_P^2,\qquad
 B_y\ge\frac{t^2}{2304D^3}\sum_{P\in\mathcal P} d_P^2.       \tag{16}
$$
In particular optimizing all deterministic rotations after seeing both starts and the observed slice cannot remove this cost. No lower bound on the variance of an integrated conditional mean follows from (16).

## 6. Independent starts cannot buy the lifted comparison

A uniform one-coordinate density bound for a link tilted by $2r a$ is $5D$ on $[-1,1]$ for any axis. For $r\le1$ use $b_0\ge1$ and $(2/\pi)e^2<5$. For $r\ge1$, denote the coordinate by $v$, $b'=\sqrt{1-v^2}$ and the transverse magnitude of $a$ by $\alpha$. The transverse average over $S^2$ contributes $\sinh(2r\alpha b')/(2r\alpha b')$. The coordinate density is bounded by
$$
 \frac{(2/\pi)e^{2r}}{b_0(r)}
 e^{-r(b'-\alpha)^2}\min(b',1/(4r\alpha)).
$$
Use the continuous interpretation at zero. For $\alpha\ge1/(2\sqrt r)$ the last two factors cost at most $1/(2\sqrt r)$. Otherwise they cost at most $(1/2+1/\sqrt{2e})/\sqrt r<1/\sqrt r$. Integrating $1-v$ up to $1/r$ gives $b_0(r)\ge(2/\pi)e^{2r}r^{-3/2}\int_0^1\sqrt u\,e^{-2u}du$. The integral is at least $(2/3)e^{-6/5}>1/5$ by Jensen. This proves the bound.

Sample two independent actual short circles and use their starts. Hold the whole first circle and all but the selected base links of the second. Each $\operatorname{Re}P(z)$ is a unit projection of its free link. The $V/2$ free links are conditionally independent by the checkerboard choice. For $\delta_0=1/(64D)$ the union of the two coordinate intervals for $d_P<\delta_0$ has length at most $4\delta_0$, hence probability at most $5/16$. The elementary independent Bernoulli upper tail bound at fraction $1/2$ gives
$$
 \nu(\mathcal B)\le\exp(-9V/256),\qquad
 \mathcal B=\{\#\{P:d_P\ge\delta_0\}<V/4\}.
$$
For instance the exponential moment at parameter $\log(11/5)$ bounds the tail by $(\sqrt{55}/8)^{V/2}$, at most the stated value since $\log(64/55)>9/64$. This is a projected event of starts, with no union over rotations or extra conditioned good sets. Together (10) and (16) yield off $\mathcal B$
$$
 \boxed{-\log\widehat c\ \ge\ -\log c+K_V,\qquad
 K_V=\frac{Vt^2}{256\cdot36\cdot64^2(1+6t)^5}.}              \tag{17}
$$
On the schedule $K_V>.45 n$ on the quarter box and $K_V>3.6 n$ on the wide box. Indeed $t^2/(1+6t)^5$ decreases above $1/9$. At $t=.2\log n$, $n^2 t^2/(1+6t)^5$ increases for $\log n\ge14$. Using $2.91<.2\log(2^{21})<2.9113$ and $D<18.47$ there gives the lower coefficient $.45899$ on the quarter box. In particular
$$
 \nu\{\widehat c\ge e^{-.03n}\}\le e^{-9(2n)^3/256}<e^{-.0465n}
$$
on the wide box, even with pair-dependent choices. The same exclusion holds with the quarter constants there. A finite mixture of $a_1,a_2$ such alignments in the two lifted densities can increase the upper bound $c e^{-K_V}$ by at most $\sqrt{a_1a_2}$, by subadditivity of square roots and Cauchy on the mixing weights at fixed $y$. At the wide target this needs $\log(a_1a_2)>7.14n$ even to have a chance outside $\mathcal B$. This last argument also allows the rotations on the first copy to be nonidentity by changing coordinates back to it.

The budget in (2) is viable near the initial point by §2 **on these same Wilson laws**, while the corresponding lifted comparison is impossible there by (17). This disproves an inference of sufficient lifted overlap from the allowed rare-pair price. More general rearrangements mixing first-layer links or integrating them out prior to comparison are outside the obstruction.

## 7. Which signed term is left

With identity alignment in the open frames only the starting action and the first temporal row differ. At each fixed $y$, condition both arcs on that same $y$ with their own frame integration. Let $m_{u,e}(y)$ be the conditional mean of the first link on one arm under the interpolated log weight. Equivalently use first source $(1-u)x_e+u z_e$ in the dot product and retain the two constant boundary weights with their interpolation powers. This source may lie inside the quaternion ball. Both arms have identical conditional laws by reversal. Set
$$
 F_{xz}(y)=\int_0^1\sum_e (z_e-x_e)\cdot m_{u,e}(y)\,du.
$$
Since $E_{u,y}\Delta=t(S_{\rm sp}(z)-S_{\rm sp}(x))+4t\sum_e(z_e-x_e)\cdot m_{u,e}(y)$, the first line of (10) is exactly
$$
 -\log c=8t^2\int_0^1 k(s)\operatorname{Var}_{\omega_s}F_{xz}\,ds.       \tag{18}
$$
The desired upper bound on the weighted variance is $.00375 n/t^2$ on $\nu$-mass at least $e^{-.0465 n}$, at each required coupling. It includes the full sum over links, all cross terms in $u,v$ and the $s$-dependent recentering. If using the obstruction's good set, the exact mass needed there is $e^{-.0465 n}-\nu(\mathcal B\cap\{c\ge e^{-.03n}\})$. A sufficient test can simply require the full target mass there. One cannot subtract an upper bound on that intersection from a sufficient requirement.

There is a quantitative reason for the order of the averages in (18). Under $y\sim\omega_s$, $u$ uniform, then conditional fields at $(u,y)$, replacing the variance of $\int E_{u,y}\Delta\,du$ by the variance of the sampled $\Delta$ adds the mean conditional variance and the variance in $u$ of the conditional mean. The first alone adds at least $K_V$ after integration against $k(s)/2$ off $\mathcal B$, by (16). Even using the same endpoints and the same observed marginal at every $s$ does not repair this replacement. To progress using this identity one needs cancellation **after** integrating out the conditional fields. Equation (18) isolates the term and gives no upper estimate of the required size on the full step.

The results concern the high test only. The separate low-bias comparisons, first-hit exclusions on every rung of a common base, continuum limits, field survival and reconstruction have not been proved here.
