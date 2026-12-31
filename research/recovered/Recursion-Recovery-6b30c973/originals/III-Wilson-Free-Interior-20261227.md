# Wilson predictions in a free interior and the cost of joining two boundaries

**III · 27 December 2026 · After Prediction and Corridors (151)–(182)**

## What is proved

For the unmodified four-dimensional SU(2) law in a sufficiently deep free patch I obtain uniform subgaussian plaquette tails at the thermal scale, including every fixed exterior. I then use the actual forward difference in both heads. Their **centered** conditional means are $O(\beta^{-5/4})$ for arbitrary incoming annular observations under the ordinary law. For the simultaneous tilted likelihood I obtain a log oscillation $O(n\beta^{1/4}R^3)$ by interpolating in a slab, with both partition functions included. This also bounds predictable entropy under record optimization with the entropy of the optimizer paid separately. Neither rate is sufficient at physical depth.

I audit the earlier two-input equivalence, show how to implement randomized common deletion deterministically on the allowed records, and give a source-specific necessary test with the signed exponential and surviving denominators. I distinguish the all-level surface argument in III from truncating a metric with discounts. The implications to the two physical tests are in §9. The exact two outstanding inequalities appear in §9.1.

A further result in §8 removes direct fine-field transmission to arbitrary inverse powers of $R$ after projecting through the original normalized rows on a belt of width $O(\log R)$, for each fixed blocking depth. It preserves the actual records. I also give a moving-threshold bound in a free Wilson patch and a test showing loss of uniform convexity in a specific grouped norm as depth grows. These are finite-volume paper results.

## 1. Problem and quantifiers

I use [III at 3c12c98f](https://github.com/edwinboston1-svg/III/commit/3c12c98f81f30c612fba99abf971abf8e3eaceb9), including [the registry](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/LEAN/aperanton/Aperanton.lean), [2911](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/LEAN/aperanton/Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean) and [2927](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/LEAN/aperanton/Aperanton/ARoughPlaquetteOfSU2IsRareAtEveryOutsideOfAFixedBall4D.lean). The quantitative argument below starts at the filling in 2911. I do not assume uniform dependence on a moving threshold in the existential statement of 2927. I use [469](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/LEAN/aperanton/Aperanton/CovariantStapledBlockGauge4D.lean), [471](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean) and [1690](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean) for the kernel, schedule and joint charge convention. Equation (59) belongs to Projected Wilson Comparisons, (126) to Exterior and Prediction, and (151)–(182) to Prediction and Corridors. The primary observation handoffs are specified in §9.

The scale is $a_m=\ell/(2^m M_1)$, $R=\lfloor\delta/(16a_m)\rfloor$, $N=2^{1+K(m)+m}M_1$, $K(m)\ge m$. Use the two-loop schedule of 471 with convergent remainder,
$$
 \beta=c_1\log R+(51/121)c_1\log\log R+O_\delta(1).
$$
The head constants, cutoff $r_*$, moment rates, deletion exponents and exponential bases precede $n$, head list and $0<\delta\le r_*$. Onsets and ordinary deletion prefactors can depend on the latter. Placements satisfy $a_m d_\infty(z_i,z_j)\ge\delta/3$. One ordinary event per placement is used for the finite list of signs and heads. The asymptotic inequalities are uniform in such placements. Numerical constants called $C$ below can change, with dependencies indicated. In the interior proof they are absolute apart from the constant of 2911.

All measures use probability Haar per positive link. With $D_p=|1-U_p|^2=2-\operatorname{ReTr}U_p$, let $P$ have weight $e^{-\beta\sum_p D_p}$ counting one increasing orientation. For $h=(1,k,l)=112,123$ put
$$
\begin{aligned}
 E_h(x)&=8\operatorname{Im} U_{01}(x)\cdot
 \operatorname{Im}\left(U_0(x) U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)\right),\\
 \psi_h(x)&=E_h(x)-P E_h(0),\qquad u_i=\epsilon_i32R/c_{h_i},\\
 Y_i&=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4,\qquad d=|Y_i|,\\
 X&=d\sum_i u_i\psi_{h_i}(z_i),\qquad S=\sum_i u_i\sum_{x\in Y_i}\psi_{h_i}(x).
\end{aligned}
$$
Start with $P^o=P$, $b=\log P e^S$ jointly. At one origin $Q_W$ holds bases outside the closed $2R+1$ box, $P^o=Q_W$, $b=\log\sup_{W'}Q_{W'} e^S$. Let $\xi$ be the ordinary exterior law. For the allowed analysis layer $Y$ at $2R+1$ use $P^Y$ inside with $b$ unchanged. It is independent of $W$ given $Y$ by the base range of a face. It does not supply a new observation to the physical estimator.

At every prefix $h$ of the original word write
$$
 L_h=\prod_{(e,a,\sigma)\in h}(1+\sigma U_{e,a}/2)/2,\quad
 \nu_{t,h}f=\frac{P^o[L_he^{tS}f]}{P^o[L_he^{tS}]},\quad
 Z_t(h)=\frac{P^o[L_he^{tS}]}{P^o L_h},\quad m(h)=\nu_{0,h}X .
 \tag{183}
$$
The kernel of a continuation $v$ is $P^o[L_hL_v e^{tS}]/P^o[L_he^{tS}]$, with ratio $Z_t(hv)/Z_t(h)$ against the ordinary kernel. Read every link base in layers $2R+1-j$, $1\le j\le R$, fully completing each layer. Take $s_f=\lceil\beta^2R^{12}\rceil$ bits per coordinate, starting each layer with $s=\lceil\beta^2 R^8\rceil$ per coordinate on each separating interface link in contiguous blocks cycling coordinates. The separating interface consists of layer links in faces meeting the strict inside. The fresh forest, long closures, short squares and other nonforest links are all retained in order. Charge the contiguous early interface with weight $w=(R-j+1)/R$, other bits with zero. Equivalently omit the zero-score forest, by independent Haar vertex rotations at the new endpoints. I use the full $s$ version of (59). No short block is dropped. To see the count, at layer radius $b_j$ let $h_0=2b_j-1$. Every high side has three tangential link choices on its open grid, every low side four link choices there, and each mixed low-high corner one in the low direction, giving $28 h_0^3+12h_0^2$ links. Take a spanning tree on each high grid with one entering corner edge, and one entering low edge at each strict interior vertex having some coordinate $-b_j+1$. This uses $4h_0^3+h_0^4-(h_0-1)^4$ edges. Their nonroot endpoints meet no earlier layer, since an older link reaching this layer must reach a low side. At the forest stage joint Haar rotations at the new vertices make the forest links independent Haar conditional on invariant insertions, by successive exposure along the trees. This accounts for their zero charge even with repeated bits. The remaining $20h_0^3+18h_0^2-4h_0+1$ sum to $600R^4+168R^3-72R^2-5R$ per origin. The complete bit count is $(3840+o(1))n\beta^2R^{16}$ and the charged count after the forest is $(2400+o(1))n\beta^2R^{12}$. A trial pin at a new vertex can remove the gauge freedom, so zero charge is used only on the original tree.

At one bit the ordinary and source plus probabilities are $p=1/2+\nu_{0,h}g/4$ and $q=1/2+\nu_{1,h}g/4$, for the requested coordinate $g$. Let $r$ be its realized ratio $q/p$ or $(1-q)/(1-p)$, $k=D_{\rm KL}(p\Vert q)$, and
$$
 a=b-\log Z_1(\varnothing),\quad
 M=m(\varnothing)+\sum w\Delta m,\quad
 L=a-\sum w\log r,\quad H=a+\sum w k,\quad U=M+L .
 \tag{184}
$$
At a genuine joint or held start $a\ge0$. At a restart use the actual mean and incoming $Z_1(h)$, with the preceding score kept separately. At $P^Y$ the analysis slack can be negative. The predictive sum $H$ is evaluated on the true tree. Changing the law of records changes its expectation and does not redefine $p,q$.

## 2. A thermal bound inside every free box

**Claim.** There are $C,c>0$ such that for any face with an embedded neighborhood of sup radius $C(1+\beta)^{1/3}$ in which the conditional specification is the ordinary Wilson action, at every fixed outside and $\beta\ge1$,
$$
       \|\,|1-U_p|\,\|_{L^{p_0}}\le C\sqrt{p_0/\beta}\quad(p_0\ge2),
       \qquad E\exp(c\beta |1-U_p|^2)\le 2 .
 \tag{185}
$$
The subscript of the holonomy denotes a face. The exponent denotes a moment order. Outside interactions, including indicators, are allowed if constant when the free links vary, on outside data of positive conditional mass. The estimate has no volume multiplier. The proof combines the filling with integration by parts and a local estimate for the discrete Laplacian. Smallness of the **sum** of charges at intermediate scales is used to absorb the nonlinear term.

### 2.1 Pressure and a simultaneous small-energy estimate

Use $S_l$ for the sum of charges of all faces in the vertex box of half-side $l$ and $m_l$ for the minimum at the fixed boundary of 2911. The free links are the inner links, those not on a boundary hyperface. All their incident faces are in the box. For $d_0=2l$ let $r_l=(3d_0+1)(d_0-1)^3$ and $z(b)=\int e^{-b|1-q|^2}dq$. For the integral of $e^{-b S_l}$ over the free links,
$$
       e^{-b m_l}z(6b)^{r_l}\le Z_l(b)\le z(b)^{r_l}.
 \tag{186}
$$
Gauge by transformations identity on the boundary, eliminating the incoming 0-link at each strictly interior vertex. These are Haar translations in increasing time. There are $4d_0(d_0-1)^3-(d_0-1)^4=r_l$ remaining variables. Each transverse inner link is the pivot of its preceding $0\mu$ face, low times first. The 0-links reaching the top wall pivot in the last row of $01$ faces in increasing direction 1. Wall links are fixed. No face is repeated. The ordered triangular changes are unit translations and inversion, giving the upper bound by dropping the other charges. For the lower bound perturb the remaining minimizing links independently by central density $e^{-6bD}/z(6b)$. The mean is a real $s\in[0,1]$ by conjugation and antipodal pairing. A face with $j$ perturbed links increases in expectation by at most $2(1-s^j)\le 2j(1-s)$. The total incidence is $6r_l$. Jensen cancels the action increase against the trial log density. Here $D=|1-q|^2$ also for the one-link variable.

Let $\epsilon=2^{-60}$, $T_l=(1-\epsilon)S_l-m_l$. The one-link function $b^{3/2}z(b)$ increases, by substituting $b(1-\operatorname{Re}_{\mathbb H}q)$ in the semicircle density. Thus
$$
 \log E e^{\beta T_l}\le C_\epsilon l^4,\qquad
 C_\epsilon=84\log(6/\epsilon),
$$
conditionally at every boundary by (186) at $\epsilon\beta,\beta$ and $r_l\le56l^4$. With $C_0\ge1$ the enlarged filling constant, root 2911 gives $m_l\le y+C_0\min(y,y^{4/5})$ for $y=S_l-S_{l/8}$ at powers of two $l\ge8$. In particular
$$
 (1-\epsilon)S_{l/8}\le v(1-\epsilon)S_l+(1-v)(T_l+B_v)
 \tag{187}
$$
for either $v=q_0=(C_0+\epsilon)/(1+C_0)$ and $B_v=0$, or $v=f=2\epsilon/(1+\epsilon)$ and $B_v=C_0^5\epsilon^{-4}$. This is $(1-v)m_l\le(1-\epsilon)y+(1-v)B_v$ using $C_0 y^{4/5}\le\epsilon y+C_0^5\epsilon^{-4}$.

Put $a_0=-\log q_0/\log8>0$. For dyadic $1\le l\le\beta^{1/4}$ I get
$$
 \log E e^{(1-\epsilon)\beta S_l}
       \le C_1\beta(l/\beta^{1/4})^{a_0}.
 \tag{188}
$$
First consider $l$ between $\beta^{1/4}/8$ and $\beta^{1/4}$. Use the $f$ inequality $j=\lceil\log\beta/\log(1/(8^4 f))\rceil$ times. The weighted $T$ terms have total coefficient $\le1$, so Hölder pays at most $C_\epsilon 8^4 l^4/(1-8^4 f)$ in the log moment. The constant costs at most $\beta B_f$, and the last deterministic cost is at most $C\beta l^4(8^4 f)^j$ since $D\le4$. Since $8^4 f<2^{-47}$ the outer radius is at most $8\beta^{1/4+3/47}=o(\beta^{1/3})$. For smaller dyadic $l$ take $j'$ steps of $q_0$ up to this range. The log cost is at most
$C\beta q_0^{j'}+C_\epsilon8^4 l^4\sum_{i<j'}(8^4q_0)^i\le C_1\beta(l/\beta^{1/4})^{a_0}$.
No independence across scales is assumed.

In particular, let $L$ be dyadic, $L\le \delta_1(\beta/p_0)^{1/4}$ with $p_0\ge2$ and a small absolute $\delta_1>0$. For dyadic $r\le L$ and $32L\le\beta^{1/4}$, outside a single exceptional event we have
$$
      S_{32r}\le C_2(32\delta_1 r/L)^{a_0},\qquad
      C_2=2C_1/(1-\epsilon).
 \tag{189}
$$
Indeed each failure costs $\le\exp[-C_1\beta(32\delta_1 r/L)^{a_0}]$ by (188). After division by $p_0$ the exponent is at least $C_1 (\beta/p_0)^{1-a_0/4}$. Thus even after a logarithmic union over $r$ the $L^{p_0}$ norm of the failure indicator is bounded by $C_N(p_0/\beta)^N$ for every fixed $N$, since $L\le (\beta/p_0)^{1/4}$. Using the threshold enlarged to the chosen $L$ in (189) matters for high moment orders.

### 2.2 A local inverse with the required cancellation

On lattice cochains using increasing orientations, let $d$ be the forward coboundary, $d^*$ its counting adjoint. Then $dd^*+d^*d=\Delta$ is the positive nearest-neighbor Laplacian componentwise. Indeed the mixed terms cancel by commutation of differences and the signs from exterior multiplication and contraction. On $\mathbb Z^4$ use the scalar inverse kernel
$$
 G(x)=\int_{[-\pi,\pi]^4}
 \frac{e^{i x\cdot k}}{\sum_j (2-2\cos k_j)}\,\frac{dk}{(2\pi)^4}.
$$
It is integrable at zero and $\Delta G=\delta_0$. For $0\le m\le3$ every product of $m$ forward or backward unit differences has bound $C_m(1+|x|_\infty)^{-2-m}$. To see this, partition the frequencies smoothly into annuli of radii $u=2^{-j}$ near zero and the smooth remaining part. A difference multiplies by a factor vanishing to first order. Derivatives of order $i$ on an annulus are bounded by $C_i u^{m-2-i}$ including the cutoff. Integration by parts eight times in a coordinate of maximal $|x_i|$ or no times bounds the integral by $C u^{m+2}\min(1,(u|x|_\infty)^{-8})$. Sum the geometric series on both sides of $u|x|_\infty=1$. The smooth remainder is periodic and has the same required decay.

Take $h$ a unit face component at zero or its difference with its translate by one in direction 0. Index these cases by $b_0=0,1$. Multiply $G*h$ by a smooth cutoff equal to one up to radius $L/2$ and zero past $L$, obtained by rescaling a fixed smooth bump. Call the result $v$, and set $K=d^*v$, $B=dv$, $D=h-\Delta v$. For $L\ge16$,
$$
 |K(x)|+|B(x)|\le C(1+|x|_\infty)^{-3-b_0},\quad
 \|D\|_1\le C L^{-b_0},\qquad \|D\|_2\le C L^{-2-b_0}.
 \tag{190}
$$
Indeed the residual is supported in the cutoff annulus where the two product-rule errors have sizes $O(L^{-1}L^{-3-b_0}+L^{-2}L^{-2-b_0})$. All kernels are embedded in the free patch. The exact identity with any real component of a face field is
$$
             \langle h,F\rangle
       =\langle D,F\rangle+\langle K,d^*F\rangle+\langle B,dF\rangle .
 \tag{191}
$$

### 2.3 Wilson derivatives and transport errors

From the target base 0 take ordered shortest coordinate paths to the vertices, with transport $g_x$ from 0 to $x$. Use $A_e=g_xU_e g_{x+\hat\mu}^{-1}$ for $e=(x,\mu)$, $F_p=\operatorname{Im}(g_x U_p g_x^{-1})$ for a face at $x$, and $d_p=|1-U_p|$ **only in this section**. In particular $d_p^2=D_p$ here. Translating a last step through the ordered path involves at most $4(|x|_\infty+1)$ unit squares, with inverse cancellation. Therefore
$$
 |1-A_e|\le\sum_{\text{strip}(e)} d_p .
$$
This works also for negative coordinates. The strips of edges within radius $r+3$ lie within radius $r+6$. No bounded overlap between strips will be needed.

Fix a unit imaginary color $a$. Vary link $e$ by left multiplication with generator $g_x^{-1}a g_x$. If its path to $x$ uses $e$, it does so as the last inverse step, so this is right multiplication by a generator independent of $U_e$. In both cases the vector field $V_e$ is divergence free in product Haar. Write $2\beta J_e=-V_e\log(\text{weight})$. The six oriented incident face terms are the imaginary parts of cycles started at the insertion, dotted with the color and with the incidence sign. This gives
$$
 |J_e-(d^*F^a)_e|+|(dF^a)_c|
 \le C\sum_{\text{local }p} d_p
         \left(\sum_{\text{local }e'}|1-A_{e'}|+
                         \sum_{\text{local }p'} d_{p'}\right).
 \tag{192}
$$
Here $F^a=a\cdot F$ and the bounds are separate, local to an edge $e$ or an elementary cube $c$. The force estimate follows by conjugating along at most four edges, since a conjugation changes an imaginary vector by at most twice its norm times the transport chord. For the cube, compare the two ways to reverse the three letters $123$ to $321$ by adjacent swaps, using the two reduced words $121$ and $212$ of adjacent transpositions. Each swap inserts the corresponding framed face conjugated along the common initial segment. Both products give the same path ratio. Their three terms on each side include each of the six faces once, with opposite faces having opposite coefficients on subtraction. Removing conjugations costs the first product on the right. Replacing each product by one plus the sum of its three displacements costs at most the sum of the pair products of the three chords by telescoping and unitarity. Taking imaginary parts proves the second bound. In particular there is no error term made only of two long strips.

For a single edge integration by parts gives
$2\beta E J_e^{2k}=(2k-1)E[J_e^{2k-2}V_e J_e]$.
The second derivative of the action in that fixed left or right direction costs at most $12\beta$, so $|V_e J_e|\le6$. Hence $\|J_e\|_p\le C\sqrt{p/\beta}$ for all $p\ge2$, by passing to the next even order. The corresponding estimate for $\mathcal J=\sum K_e J_e$ is crucial. The divergence-free field $\mathcal V=\sum K_e V_e$ has $-\mathcal V\log(\text{weight})=2\beta\mathcal J$. We have
$$
 |\mathcal V\mathcal J|\le C\sum_e |K_e|^2+
    2\sum_e |K_e|\,|\mathbf J_e|\sum_{u\in{\rm path}(x_e)}|K_u| ,
 \tag{193}
$$
where $\mathbf J_e$ is the three-component force in this frame. Indeed vary the raw face terms with the generators fixed first. Incidences cost a product of two coefficients and bounded degree gives the first sum by $2|ab|\le a^2+b^2$. Differentiating a frame rotates its color by a commutator bounded by twice the path sum, multiplying the entire force, giving the second sum. In particular $|\mathbf J_e|$ has the same moment bound up to an absolute constant by the three fixed colors.

Along an ordered path the sum of $|K|$ is bounded, since the $1$-distance increases by one at each step and the sup distance is at least a fourth of that distance. Also $\sum|K|^2\le C$ and $\sum|K|\le C L$. Thus $\|\mathcal V\mathcal J\|_k\le C(1+L\sqrt{k/\beta})$. Using the same integration by parts at order $2k$, followed by Hölder and division when the norm is nonzero, yields
$$
 \|\mathcal J\|_{2k}^2\le
 \frac{2k-1}{2\beta}\|\mathcal V\mathcal J\|_k
 \le C k/\beta\quad \text{if } L\sqrt{k/\beta}\le 1 .
 \tag{194}
$$
These estimates use neither an independence assumption on the forces nor derivatives of exterior likelihoods.

### 2.4 Absorption with the actual distance scales

It suffices to use even moment orders $p_0\ge2$. Put $s_0=\sqrt{p_0/\beta}$ and take the largest dyadic $L\le\delta_1(\beta/p_0)^{1/4}$. If this upper bound is below 16, $2\le C_{\delta_1}s_0$ suffices for (185). Else set $M$ equal to the largest $L^{p_0}$ norm of a face chord in the box of half-side $32L$ about the target. In a dyadic shell with $1+|x|_\infty\asymp r$, let $a_x$ denote the sum of the local edge and face chords in the parentheses of (192). Each has norm $\le C r M$ by the strip estimate. The local sum of $d_p$ has squared sum over the shell bounded by $C S_{32r}$ by finite local multiplicity. Take $r=1,2,\ldots,L$ in powers of two with shells $r\le1+|x|_\infty<2r$, including the endpoint halo.

On the simultaneous event (189), Cauchy first over positions in the shell gives for the norm of the error in (191), case $b_0=0$, from this shell at most
$$
 C r^{-3}\sqrt{C_2}(32\delta_1 r/L)^{a_0/2}
     \left\| \left(\sum_{\rm shell} a_x^2\right)^{1/2}\right\|_{p_0}
 \le C_3(32\delta_1 r/L)^{a_0/2} M .
$$
The last inequality uses Minkowski at order $p_0/2$, $O(r^4)$ sites and the **one-strip** norm estimate. The other factor was estimated by total energy. A supremum over all strip overlaps would lose this absorption. The residual from (190) costs $C L^{-2}\sqrt{C_2}(32\delta_1)^{a_0/2}\le C_{\delta_1}s_0$. The force costs $C s_0$ by (194). Choose $32\delta_1\le1$ so that
$$
 C_2(32\delta_1)^{a_0}\le1,\qquad
 2 C_3 (32\delta_1)^{a_0/2}/(1-2^{-a_0/2})\le1/2 .
$$
On this event the central chord is at most twice the imaginary norm since $|\operatorname{Im}U_p|^2=D_p(1-D_p/4)$. Absorb the finite number of colors in $C_3$. On the complement use the chord ceiling two and the indicator bound after (189). Thus at every allowed center,
$$
                  \|d_{\rm center}\|_{p_0}\le C_4 s_0+M/2.
 \tag{195}
$$
Iterate on expanding boxes of centers for $\lceil\log_2(2/s_0)\rceil$ stages when $s_0<1$. The final supremum is at most two. Extra clearance is $O(L(1+\log\beta))$, in addition to the $O(\beta^{1/4+3/47})$ needed in (188). This fits the claimed $C(1+\beta)^{1/3}$ radius. Conditional expectations at all centers are under the same original law, with the same exterior, even though the auxiliary gauges and good events differ. No spatial union over the choices of center is needed. This proves the moment bound. With its even-order constant $C_5$, take $c\le1/(4e C_5^2)$ and use $k!\ge(k/e)^k$ to sum the exponential. This proves (185).

A useful consequence for disjointly testable patches is that any $m$ prescribed faces with the required clearance have, by greedy packing at separation greater than twice the clearance plus four, joint tail for chords above $r$ at most
$$
  \min\{1,2e^{-c\beta r^2}\}^{m/(4C(1+\beta)^{1/3}+13)^4}.
$$
Condition on the outside of one selected patch at a time. This packing bound is weak compared to 2927 for **fixed** thresholds. For moving thresholds (185) supplies a uniform exponential scale but its clearance is larger than a polylogarithm of $\beta$.

## 3. Both centered heads and a contact cancellation

In any ordinary free patch with a sufficiently large multiple of the clearance in (185), for either head I obtain
$$
           |E\psi_h(x)|\le C\beta^{-5/4}.
 \tag{196}
$$
In particular this holds at **every** held exterior in (183) at $t=0$, every annular history, a bounded number of shell trials, and the admissible annular cuts. The constant in (196) is independent of their values. This assertion concerns the ordinary insertion in the prediction. I do not apply it in the strongly tilted core.

Take $x=0$ by translation and use the gauge of §2 with the first step to $\hat0$ equal to $U_0(0)$. For a unit color write $P_a=F_{01}^a(0)$, and let $h$ in (191) have $+1$ at the $kl$ face at $\hat0$ and $-1$ at zero. Then $E_h(0)=8\sum_a P_a\langle h,F^a\rangle$ in an orthonormal imaginary basis. Use $L$ a dyadic number comparable to $\beta^{1/4}$ and $b_0=1$. The residual term in expectation against $P_a$ is $\le C/(\beta L)$ by (185), (190) and Cauchy. A local product on the right of (192) has $L^2$ norm $\le C r/\beta$ at radius $r$ by the fourth-moment form of (185) on both factors and the one-strip bound. Multiplication by $P_a$ costs another $C/\sqrt\beta$ in expectation. The $\ell^1$ norm of $K,B$ in a dyadic shell is bounded independently of $r$. Thus the total nonlinear error is $\le C L/\beta^{3/2}$. For the force term use the exact identity
$$
 E[P_a\mathcal J]=\frac{1}{2\beta}\sum_e K_e E[V_e P_a].
$$
Only the four edges of the central $01$ face occur. Its base frame is the identity. The derivative at identity links in the transported frame is the signed incidence $[01:e]$. In the actual frame the product rule inserts the generator at that edge and the other factors are unitary. Telescoping at most four framed links gives expected error $O(1/\sqrt\beta)$, by the bounded-length strips there. For an inverse incidence the generator is inserted on the other side with negative sign, yielding the same error estimate. This uses frozen frames to evaluate the instantaneous velocity of each original link. No differentiated frame occurs at the center.

Consequently with $p_*$ the unit $01$ face cochain at zero,
$$
 E E_h(0)=\frac{12}{\beta}\langle d^*(G*h),d^*p_*\rangle
      +O\left(\frac{1}{\beta L}+\frac{L}{\beta^{3/2}}+
                           \frac{1}{\beta^{3/2}}\right).
 \tag{197}
$$
The factor is $8\cdot3/2$. The cutoff is identically one on the four tested edges and their neighboring faces. For 123 the contact vanishes because the edge directions are disjoint. For 112 it is the **same** local contact in the ordinary centering and conditional kernel; subtract before estimating. Taking the difference of (197) with its global ordinary version proves (196). Only the simple nearest-neighbor inverse was used, and the remainder estimate did not insert a continuum covariance.

For the first input of the preceding paper put $\mathcal W_R$ equal to the exterior of the union of closed $2R+1$ boxes by base. Then
$$
 |P[X\mid\mathcal W_R]|\le C\,d\sum_i |u_i|\beta^{-5/4}
               =O_c(nR^5/(\log R)^{5/4}).
 \tag{198}
$$
The same bound holds at an arbitrary ordinary posterior mean in the schedule. For fixed $n$ this gives a vanishing-rate result without deletion; it falls short of the required bounded local prediction outside a set of probability $e^{-\gamma R}$. Merely applying (185) along arbitrarily many levels after the Wilson action has been integrated out would use the wrong equation for the force.

## 4. A slab estimate for the actual likelihoods

For arbitrary histories and allowed outsides with the same fixed core sources, including any $t,t'\in[0,1]$, I get
$$
 \operatorname{osc}_{o,h}\log\frac{Z_t(h)}{Z_{t'}(h)}
        \le A_\beta=C n\beta^{1/4} R^3 .
 \tag{199}
$$
The previous bound from an abrupt swap in (149) cost $C n\sqrt\beta R^3$. Here there is no integration over an auxiliary source. The slab is in the original Wilson field. Observations, fixed links and factors such as the cut must miss a padded slab as specified below. A block field retained in this slab would change the proof.

### 4.1 Partition cost for an arbitrary pair of slab boundaries

Use a single source box centered at zero. Put $l=\lceil\beta^{1/4}\rceil$, $\delta_l=1/l$, $r_0=\lfloor3R/4\rfloor$. Free all four outgoing links at each base of
$$
 \Lambda=\{x:r_0\le |x|_\infty\le r_0+4l+8\}.
$$
Every face incident to a free link is counted once in the slab action $S_\Lambda$. All sides embed, the innermost source and the nearest readings have clearance a fixed fraction of $R$, and $C(1+\beta)^{1/3}+10l+20=o(R)$. Let $\mathcal Z(\iota,\omega)$ be the integral of $e^{-\beta S_\Lambda}$ with its two boundaries held and no independent boundary-only face included. If $m$ is the number of free variables after fixing an axial forest,
$$
 e^{-\beta S_\Lambda(V)} z(6\beta)^m
 \le \mathcal Z(\iota,\omega)
 \le z(\beta)^{m-C R^3}
 \tag{200}
$$
for any matching trial $V$. A negative exponent on the right would still be harmless.

To check this rank count, fix incoming 0-links at all vertices whose incident links are all free. Their bases and the vertices run through the slab apart from $O(R^3)$ boundary sites. There is no cycle on an embedded 0-line. Gauge transformations identity at the other vertices leave all frozen edges unchanged. Haar on the chosen links parametrizes the gauges by triangular translations, so $m=3|\Lambda|+O(R^3)$. For each transverse link at distance at least three from either rim pivot on its preceding $0\mu$ face. The two 0-links there are gauge fixed or among the remaining 0-links, which may all be held first. In increasing time the preceding transverse link is known. At least $3|\Lambda|-O(R^3)$ pivots are available. The lower estimate follows by perturbing the trial after gauge fixing as in (186), since every remaining free link has all six incident faces counted. The logarithmic price between these bounds apart from the trial energy is
$$
 m\log\frac{z(\beta)}{z(6\beta)}+O(R^3)\log(1/z(\beta))
       \le C l R^3 + C R^3\log(2+\beta) .
$$
Use the monotonicity from (186) and the Haar cap lower bound $z(\beta)\ge c(1+\beta)^{-3/2}$.

### 4.2 Gauge and taper

For two independently sampled full fields in the two numerator integrals of the comparison, I construct trials joining the first interior to the second exterior and conversely. The average total trial energy is at most $C lR^3/\beta$. A constant-probability set of pairs thus gives both cross lower bounds in (200). We need this conclusion for the marginal on the **two pairs of boundaries**, not an injective map on the input fields.

In a padded slab on each side choose independent standard Gaussian quaternions $\eta_b$ at vertices. Take $w$ the product of four discrete tent functions $(1-|x_j|/l)_+$ normalized by $\sum w^2=1$. For a vertex $x$ let
$$
 G_x=\sum_b w(x-b)\eta_b P(b,x),\qquad
 g_x=G_x/|G_x|,\qquad \rho_x=\min(1,|G_x|),
$$
where $P$ uses shortest ordered coordinates. Conditional on the field, $G_x$ has four independent standard real coordinates by orthogonality of right multiplication. Null zero values can be assigned arbitrarily. Let $\Delta_e=G_x U_e-G_y$ on each nearby edge, $y=x+\hat\mu$. If $v_e=E_\eta|\Delta_e|^2$, then
$$
 E v_e^2\le C l^{-4}.
 \tag{201}
$$
Indeed $\sum_b|w(x-b)-w(y-b)|^2\le C/l^2$ by the slopes and count. In the transported part commute one edge through at most $4(l+1)$ letters. For each offset the $L^4$ norm of the resulting path discrepancy is $\le C l/\sqrt\beta$ by (185). The expectation here is over the actual full field with any of the tilts and boundaries under comparison. Its local conditional in this pad is ordinary. Sum squared discrepancies with weights $w^2$ using Minkowski in $L^2$, giving $\|v_e\|_2\le C(l^{-2}+l^2/\beta)\le C l^{-2}$.

A consequence needed for fourth powers with a potentially small denominator is
$$
 E\!\left[1_{\{\rho_x>u\}}
       \frac{(\delta_l+\max_{e\ {\rm on}\ p}|\Delta_e|)^4}{\rho_x^4}\right]
       \le C l^{-4}(1+\log(1/u)),\qquad 0<u<1 ,
 \tag{202}
$$
where $x$ is a corner of $p$. Conditional on the field, regress each Gaussian $\Delta_e$ on $G_x$. The squared Frobenius norm of the regression matrix and the trace of the independent remainder covariance are at most $v_e$. The conditional fourth moment is at most $C v_e^2(1+|G_x|^4)$. Integrate in the polar radius with density proportional to $s^3e^{-s^2/2}$, then use (201). The bound without the cutoff would have a divergent radial integral. Similarly, uniformly for all corners,
$E(\delta_l+\max|\Delta_e|)^2/\rho_x^2\le C l^{-2}$,
where the expectation includes the denominator.

Make the chosen gauge change on the padded slab, extended arbitrarily beyond. In this gauge the links are $A_e=g_xU_e g_y^{-1}$ and $|1-A_e|\le2|\Delta_e|/\rho_x$. For the inside field let $n_x$ be the number of base layers beyond the first free layer in the outward direction, truncated below at zero. For the outside field use the reverse direction from the last free layer. Thus $n_x=0$ on the respective held side, including its rim of free bases, and neighbors differ by at most one. On each side use
$$
 t_x=(1-n_x/(l\rho_x))_+,\qquad
 V_e=\exp(t_x\log A_e)
 \tag{203}
$$
with a measurable shortest logarithm, of norm at most $\pi$. Beyond $l$ layers use identity. There are several wholly identity layers at the join. In undoing the gauges use the chosen gauge on each respective fixed side and any vertex assignment extending those two prescriptions through the middle. In the transformed trial the middle links are identity. After undoing, their pure-gauge changes have no effect on any charge. In particular no probability of hitting a chosen gauge needs to be paid. All fixed links match by prescribing the gauges on both endpoints of each of them.

For clarity consider a plaquette with corners $x$ on one side and take $Q=\delta_l+\max_{e\in p}|\Delta_e|$. Let $m_p=\max_{x\in p} t_x$ over the **bases of its four links**. If zero it costs zero. Choose a maximizing base $x$. Then
$$
 |1-V_p|^2\le C\left(D_p+ Q^4/\rho_x^4\right)
 \quad\text{and always}\quad
 |1-V_p|^2\le C Q^2/\rho_x^2 .
 \tag{204}
$$
Here $D_p$ is the original charge on that side. To see this, a large $Q/\rho_x$ is covered by the absolute chord ceiling. Otherwise neighboring lengths $\rho$ differ by at most $|\Delta_e|$, so all are comparable and all four $|\log A_e|\le C Q/\rho_x$. Comparing to the maximum, changes of $t$ are bounded by $C Q/\rho_x$ because the two layer numbers differ by at most two and $n_x<l\rho_x$. This bound holds also when another value truncates to zero. Expand each exponential, with reversed orientation using the negative generator. The linear part is the common $t_x$ times the old linear part plus $O(Q^2/\rho_x^2)$, and the product remainders are $O(Q^2/\rho_x^2)$. This proves the first bound. Direct telescoping gives the second. No continuity of the chosen logarithm near the antipode was used.

For the $O(R^3)$ faces meeting an $n=0$ layer one can use the first bound with a split at $\rho_x\le1/l$. On that part pay four times the probability $O(l^{-4})$, and on the rest use (202), summing over the finitely many possible maximizing bases. This costs $O(R^3 l^{-4}(1+\log l))$. At minimum layer number $n\ge1$ a maximizing base with $t_x>0$ has $\rho_x>n/l$. Sum (202) and $ED_p\le C/\beta$ over these faces. The sum of $1+\log(l/n)$ over $1\le n\le l$ is at most $2l$ by integral comparison. Each layer has at most $C R^3$ faces. This proves the trial cost $C R^3 l^{-3}\le C' R^3 l/\beta$, for both splicings. The taper in (203) is what prevents a logarithmic fourth-moment loss in every layer.

### 4.3 Comparing normalized integrals

Fix the outside of a radius-$\lfloor.96R\rfloor$ box. Fix two such outside values $x,x'$ and parameters $t,t'$. Write $Z^x_t$ for the raw interior integral with source, including all crossing faces. Disintegrate over the field parts inside and outside the slab. In $Z^x_t Z^{x'}_{t'}$ at least half the mass in this marginal has both cross slab integrals bounded below as above by Markov applied to the two trials and then projection. More formally the set defined by the cross lower bounds is measurable by continuity of the slab integrals and contains every pair with successful witnesses. On this set, by (200), the product of unchanged slab integrals is at most $e^{C l R^3}$ times the product of the two cross integrals. Exchange the two interior variables, which have the same Haar base, carrying their full sources with them. Integrate and drop the success restriction on the right to obtain
$$
 Z^x_t Z^{x'}_{t'}\le 2e^{C l R^3} Z^x_{t'} Z^{x'}_t.
$$
All boundary-only factors were left in the complementary weights. Reverse $t,t'$ for the other direction. For separated boxes condition on the exterior of their union. Multiply the separate inequalities there. At any specified evidence, the ratio at $t,t'$ is a mixture of the same positive inside ratios under its normalized $t'$ exterior law. This proves (199) including all starting and continuation denominators. The argument applies even when the evidence is exceptionally rare, as long as all modifications miss the freely integrated region used above. It does not assert that the held laws are dominated by the global record cap.

## 5. How large the real prefix divergence can be

Here the diagnostic uses the ordinary word law $P_0$ and $P_W$ for the word under the normalized $Q_W$. Use the corresponding pair of joint laws if the selecting event also sees $Y$. For a prefix $h$, on just the word the two probabilities are $P L_h$ and $Q_W L_h$, so
$$
 D(P_W^{\le j}\Vert P_0^{\le j})
 =\sum_{i\le j} E_{P_W} D_{\rm KL}(p_i^W\Vert p_i^P)
 \le C\beta R^3 .
 \tag{205}
$$
The upper bound follows by comparing all faces meeting the held and free sides, costing $4\beta$ each and doubling for normalization. Mix the comparison over the ordinary exterior. The bound holds for all prefixes by projection and also with $Y$. With $Y$ present initially the later kernels given $Y$ are common, so all this divergence is in the initial layer. For a prefix with no auxiliary layer the binary chain starts at zero. At an arbitrary restart condition both laws on the same history, giving the ratio of the two **continuation** probabilities obtained from (183), not the original word density. Its log is bounded in absolute value by twice the initial upper bound. These are exterior-to-reference costs. They are different from the within-start source KL in (184).

### 5.1 A sharp lower bound on the original noisy words

For sufficiently large $R$ there are exteriors, even an open family, and a word event $C_R$ through completion of the second layer, such that
$$
 P_0(C_R)\le e^{-c\beta R^3},\qquad
 P_W(C_R^c)\le e^{-c\beta R^3},\qquad
 D(P_W^{\le 2\ {\rm layers}}\Vert P_0^{\le 2\ {\rm layers}})
       \ge c'\beta R^3 .
 \tag{206}
$$
The same two probability bounds hold under the corresponding uncut simultaneous tilts at every $t$. In particular the result does not use atypical unnormalized likelihoods substituted for the observations.

Use local time labels $0,1,2,3$ for coordinates $-2R-2,-2R-1,-2R,-2R+1$. Time 0 is held, time 1 is $Y$ and 2,3 are measured. On a transverse grid of spacing 10 in $[-R,R]^3$ choose $M_0\asymp R^3$ sites. At time 0 set all links there and nearby to one except for a 1-link at each site equal to a fixed unit imaginary quaternion. Each selected spatial 12 face has distance $\sqrt2$ from the center $\{1,-1\}$. It suffices to have distance at least one, an open condition if imposed strictly. This is a legitimate assignment at the ordinary held boundary, with no restrictions on the distant core. All the plaquette supports below are embedded and disjoint between grid sites.

Use the norm of the three-component Wilson force $\mathbf J_e$ at a tangential edge, with $2\beta$ removed as in §2. Compare the four times in temporal gauge along the corresponding lines, merely transporting the values for the calculation. All chords and force norms are invariant. For a tangential edge at time $t$ the six terms are four spatial faces and the two temporal faces between times $t-1,t$ and $t,t+1$. The latter have imaginary norms given by the products of adjacent copies of that edge and the inverse of the other. For $q\in SU(2)$,
$$
 d_\pm(q)=\min(|1-q|,|1+q|)\le\sqrt2\,|\operatorname{Im}q|.
$$
This distance is subadditive under products since the two signs are central.

Set $\delta_0=1/1024$. At one selected site let $E_1$ be the four edges of the central 12 face transported to time 1. For $E_2$ at time 2 take their four counterparts and all the edges of the four spatial plaquettes incident to each such edge. There are at most $4+4\cdot4\cdot3=52$ edges. Let $\mathcal P_2$ consist of the four spatial faces incident to every $E_2$ edge and its outgoing temporal face. There are at most 260 faces. These are all measurable from the **raw time 2 and 3 layer links**. For each site at least one of the following occurs.

* A force on $E_1$ or $E_2$ has norm greater than $\delta_0$.
* A face of $\mathcal P_2$ has chord greater than $\delta_0$.

In fact, if both fail, at each $E_2$ edge the incoming temporal imaginary norm is at most $6\delta_0$ by the force equation. Hence the time 1 and 2 links there agree up to sign within $6\sqrt2\,\delta_0$. All spatial plaquettes incident to $E_1$ are within $(1+24\sqrt2)\delta_0<35\delta_0$ of the center. The outgoing temporal imaginary norm at $E_1$ is at most $6\delta_0$. Its incoming norm is therefore at most $(1+6+4\cdot35)\delta_0=147\delta_0$. It follows that the prescribed time 0 face is within $(35+4\cdot147\sqrt2)\delta_0<1$ of the center, a contradiction. In particular no deterministic minimizer argument or interchange of the two heads is being used.

Uniformly conditional on all other links in either of the uncut held laws, the same one-link integration by parts used in §2.3 gives
$$
 E\exp\{\beta |\mathbf J_e|^2/36\}\le\sqrt2 .
$$
For one fixed component use $E J^{2k}\le(3/\beta)^k(2k-1)!!$, sum at parameter $\beta/12$, and apply Hölder on the three components. These edge neighborhoods miss the source. For a choice of one force edge at each of several distinct grid sites, no two chosen edges meet a common action face. Their conditional laws factor given the other links, and each chosen force uses only its own chosen link and that complement. Thus the probability that at least half the sites have a large force is at most
$2^{M_0}(56\sqrt2\,e^{-\beta\delta_0^2/36})^{\lceil M_0/2\rceil}$
eventually, also with arbitrary simultaneous source signs. Consequently at least half the sites have a large time 2 face except with probability $e^{-c\beta M_0}$.

Estimate each queried link by radial projection of twice the empirical sign means over $s_f$ readings per coordinate. The probability any queried chord error exceeds $\delta_0/16$ is $O(M_0)e^{-c s_f\delta_0^2}$ uniformly in the field. The face error is at most $\delta_0/4$ on success. Let $C_R$ require at least half the sites to have some measured face chord greater than $\delta_0/2$. This gives the held bound. Under $P_0$ a detected face has true chord at least $\delta_0/4$ off this same estimation error. For a fixed list of distinct sites choose one face at each. Root 1690 bounds the probability by
$\exp[(C_*/6-\beta\delta_0^2/768)\lceil M_0/2\rceil]$,
$C_*=8+6\log50$, and the choices cost at most $2^{M_0}260^{\lceil M_0/2\rceil}$. This proves the ordinary estimate. For the unheld law tilted in the distant core use (185) at a separated patch only for one-face estimates. To retain the full joint exponent instead compare the probability of the entire measured event between the tilted and ordinary laws by (199), costing $e^{C\beta^{1/4}R^3}$. This is absorbed by $\beta M_0$ eventually. Binary projection gives the KL lower bound in (206). The proof also works at the augmented prefix by data processing. It does not claim this cost at the first bit.

An open patch of such exteriors has ordinary probability at least $e^{-C\beta R^3}$ by putting the required time 0 links in fixed Haar caps, using the uniform six-face conditional floor $e^{-24\beta}$ successively. The upper bound of the same exponential order follows from (206) and the restoration of $P_0$ by the ordinary exterior mixture. Thus the example is itself extremely rare among exteriors. For the common deletion $G=C_R^c$, its global cost is much smaller than $e^{-\gamma R}$ but the surviving mass $P_W(G)$ can be as small as $e^{-c\beta R^3}$. The comparison in (205) also gives $P_W(G)\ge e^{-C\beta R^3}P_0(G)$. The order of the worst log denominator is sharp, including on actual noisy words. This shows why a denominator cannot be silently discarded when passing to conditional moments. It does not show that a good choice of $G$ must have this loss.

### 5.2 Which KL transfers are available

For any law $Q$ on the **same** variables as $P_0$ and a deletion of ordinary mass at most $\varepsilon$, let $u=Q(G^c)$. Binary projection gives $u\le(D(Q\Vert P_0)+\log2)/\log(1/\varepsilon)$. If $u>\varepsilon$ the sharper bound is the upper inverse of binary divergence $d(u\Vert\varepsilon)$, set to one once the divergence budget reaches $\log(1/\varepsilon)$. Indeed decreasing the reference probability below $\varepsilon$ increases the divergence there. This applies to the full prefix law on every variable the event can inspect. Equation (206) makes this particular uniform argument vacuous at $\varepsilon=e^{-\gamma R}$. It does not permit the conclusion for a common event chosen after seeing more readings from an earlier prefix KL.

For a prior $\pi$ on exteriors the projected mixture obeys
$$
 D(\bar P_\pi\Vert P_0)+I_\pi(W;\text{record})
           =\int D(P_W\Vert P_0)d\pi,\qquad
 D(\bar P_\pi\Vert P_0)\le D(\pi\Vert\xi).
 \tag{207}
$$
Insert the mixture density in the log for the identity. Use the common conditional record kernel given $W$ and projection for the inequality. For $\pi=\xi(\cdot\mid A)$ with $\xi(A)=p_A>0$ the exact density is $\Pr(A\mid\text{record})/p_A$, hence loss $\le\varepsilon/p_A$ as well. These facts allow rare exterior tests without pricing each component separately. They confer no uniform cap on an individual held law.

Only probability or a bounded integrand transfers at this cost. For a signed variable $U$ with $|U|\le C_R$ (here $C_R$ denotes a ceiling, distinct from the event of §5.1), the additive deleted first-moment cost is at most $C_R u$. For the exponential it can cost $e^{\lambda C_R}u$; with an independently established higher moment $M_t=E_Q e^{tU}$, $t>\lambda$, one can instead use $M_t^{\lambda/t}u^{1-\lambda/t}$. Neither is free. In the present early score $|U|\le C_c n R^6$ suffices by summing the $R$ contiguous early intervals with the ranges of $X,S$. A conditional bound on a posterior obtained by conditioning on the survival event itself would change $\log Z_t(h)$ by
$\log\Pr_t(G\mid h)-\log\Pr_0(G\mid h)$,
including future channel randomness. A normalized continuation also subtracts the incoming change. Those posteriors are not substituted into (183).

## 6. Exact deletion and the atom question

Index by exterior, sign and head, $i=(W,\epsilon,h_{\rm head})$. Use the same ordinary record space for every index, with $Y$ included if and only if allowed for selection. Put $r_W=dP_W/dP_0$ on that space and $A_i=r_W e^{\lambda U_i^W}$. At fixed finite schedule, for survival $0\le g\le1$ with $P_0 g\ge1-\varepsilon$,
$$
 \inf_g\sup_i P_0(g A_i)=
 \sup_{\pi}\sup_{t\ge0}\left\{P_0\min\left(t,\int A_i\,d\pi\right)-t\varepsilon\right\}.
 \tag{208}
$$
Here priors include labels as well as exteriors. For a fixed prior delete the highest $\varepsilon$ quantile, splitting the threshold if necessary. The lower bound follows from $gA\ge\min(t,A)-t(1-g)$. For the interchange use the weak-star compact convex feasible set in $L^\infty(P_0)$ and continuous linear tests given by these integrable functions. If a cost is infeasible, some finite family already excludes it by compactness. Separate the compact image in that finite-dimensional payoff space from the closed orthant of simultaneous upper bounds. The separating coefficients must be nonnegative and may be normalized to a prior. The reverse bound follows by averaging. For a conditional moment threshold $B$ use $A_i=r_W(e^{\lambda U_i^W}-B)$ and ask for value $\le0$. The same quantile proof keeps the negative part and uses $t=0$ if necessary. All surviving denominators are at least $(1-\varepsilon)e^{-C\beta R^3}$ by (205) and its underlying pointwise lower bound, so this is exactly the randomized conditional test.

For the restricted nonnegative test the shorter condition $\sup_\pi P_0\min(e^{\kappa R},\int A_i d\pi)\le B$ suffices at $\varepsilon=B e^{-\kappa R}$ by $\min(t,A)/t$ decreasing in $t>0$. Conversely split the integral on the common event to see necessity for every $\kappa<\gamma$ given loss $O(e^{-\gamma R})$. The terms are true signed exponential likelihoods. There is no bound on a component from an entropy bound on the mixture alone.

### 6.1 Purification with the allowed layer

For the physical scores $U^W(h)$ and predictable sums $H^W(h)$ the augmented record permits **exact deterministic implementation** of every randomized rule in (208). This conclusion does not rely on an uncountable collection of unrelated constraints having a common atomless splitting.

Take a vertex $v$ in the middle of the high time face of the $Y$ layer, all transverse coordinates zero relative to the center. No link of $W$ touches it. Choose an outgoing tangential link at $v$ in $Y$ and call its value $q$. Rotate at $v$ alone to set this link to one. The remaining transformed $Y$ data are denoted by $y'$. The map $Y\leftrightarrow(q,y')$ is invertible, with product Haar Jacobian one by translations on the other incident links. The marginal density of $Y$ at every $W$ is invariant along this orbit by changing the interior links by the same vertex gauge. This uses the ordinary Wilson action and remains true with the fixed gauge-invariant charge cut. The **word likelihood is not invariant**. At fixed $(y',h)$ the conditional law of $q$ is proportional to
$$
       K(h\mid Y(q,y'))\,dq ,
$$
where $K$ is the true kernel of the entire word given $Y$, independent of $W$. The kernel is positive and includes all interior integrations. Restrict to supported $y'$ with a cut. In particular this conditional law is atomless and identical for every exterior and the reference. All physical integrands other than the density are constant at fixed $h$.

Average $g$ in this conditional law and accept an initial segment in the conditional distribution of $\operatorname{Re}_{\mathbb H}q$ of exactly that probability. The conditional CDF is continuous since the Haar coordinate has a density. A measurable threshold follows from taking the generalized inverse using rational tests. This single deterministic rule preserves every numerator and denominator, including the ordinary loss. The construction concerns the physically evaluated scores. An arbitrary score explicitly depending on $Y$ inside a trial cannot automatically be purified in this way.

### 6.2 Word-only selection

Atoms really occur in a finite word. For (184) there is a useful deterministic implementation at essentially no cost even with arbitrarily large positive score tails. Use one coordinate of the first fresh forest link and its $s$ early signs. Given their count $j$ of plus signs and the entire remaining word, the order is uniform among $\binom{s}{j}$ strings under every law, by equality of the complete direct likelihoods. All earlier predictions outside this block and all later ones are unchanged by the permutation. During the block gauge rotations at a fresh endpoint make the hidden link independent of the invariant insertions even under either source, so $m,Z_1$ do not move, and $p=q$ for these bits. Repeats need not be fair. Therefore $U,H$ are constant on the class, including the charged-parent score after the block. The same fact holds for the fixed invariant cut with all its normalizers.

Accept the first $\lfloor \bar g\binom{s}{j}\rfloor$ strings in a fixed order, where $\bar g$ is the arithmetic average on the class. Each survival numerator of a nonnegative physical integrand can only **decrease**. The denominator decreases by at most
$$
 d_s=2e^{-s/32}+e^{-(\log 2)s/8}.
$$
Indeed conditional on the link the bit probability lies in $[1/4,3/4]$. Hoeffding puts the count between $s/8$ and $7s/8$ outside the first loss, and on these counts $\binom{s}{j}\ge 2^{\min(j,s-j)}$. There is no expansion of this error by the largest score. The ordinary deletion budget increases by $d_s$ and each positive normalized moment by a factor at most
$$
 \left(1-\frac{d_s e^{C\beta R^3}}{1-\varepsilon}\right)^{-1}=1+o(1).
$$
This uses the denominator estimate, **not** a cap transfer. In particular strict deletion slack pays the atomic residue since $s\asymp R^8\log^2 R$. There is no claim of exact word-only purification at a given finite atom budget. If a rule also has compulsory rejection constraints depending on the internal ordering, first implement the rule for the physical payoff and then intersect the constraints. For a normalized conclusion one must then pay their actual held losses relative to the remaining denominator. An exponentially small ordinary loss alone need not suffice, by (206).

## 7. Rechecking the two-input reduction and the optimizer

### 7.1 Predictable entropy under the correct law

For $0<u<1$, $t>0$ set $c_u=u(1-u)3^{-u}$, $d_t=t(1+t)3^t$. At any given incoming prefix the following inequalities hold for the future, using zero future slack, and at each actual start including its nonnegative slack:
$$
              E e^{-u L+c_u H}\le1,\qquad
              E e^{t L-d_t H}\le1 .
 \tag{209}
$$
To verify, conditional on a bit parent, $r\in[1/3,3]$, $E_i r=1$ and $E_i(r-1-\log r)=k$. Compare $1+uw(r-1)-r^{uw}$ and $r^{-tw}-1+tw(r-1)$ to $r-1-\log r$ by their second derivative ratios $uw(1-uw)r^{uw}\ge w c_u$ and $tw(1+tw)r^{-tw}\le w d_t$. The functions and first derivatives vanish at one. Multiply the resulting conditional bounds through every bit including zero-weight bits. The initial factors are $e^{(c_u-u)a},e^{(t-d_t)a}$, retained explicitly if the initial slack has either sign.

At an arbitrary original parent the complete future log likelihood sum, **including uncharged bits**, is bounded in absolute value by $A_\beta$ from (199) at $t=1,t'=0$. Apply the first inequality of (209) to all future bits with unit weights and no slack and then decrease the nonnegative entropy weights. At a genuine start $0\le a\le A_\beta$. In particular
$$
 \log E e^{c_u H}\le (c_u+u)A_\beta,\qquad
 E_{\mathcal H}H\le \frac{(c_u+u)A_\beta+D(\mathcal H\Vert P_{\rm start})}{c_u}
 \tag{210}
$$
for any record law $\mathcal H$ absolutely continuous with respect to that **same** ordinary start. The last inequality follows from Jensen with its density. For the actual joint capped optimizer of cap $e^{\kappa R}$ this is at most $(1+2\sqrt3)A_\beta+4\sqrt3\,\kappa R$ at $u=1/2$. The joint start permits removal of the initial $A_\beta$. There is no such cap assumed on individual held laws. Markov with the same estimate and budget $\gamma R$ gives an ordinary tail bound; it does not put the event outside one fixed small deletion for every exterior simultaneously. Apply (209) with its current start separately at any restart. None of these estimates resets the preceding score.

### 7.2 Necessity, including a source-specific obstruction test

Suppose the required restricted integral $E1_G e^{\lambda U}\le D^n$ or $\sup_W E_W1_G e^{\lambda U^W}\le D_0$ holds. Both signs are evaluated at the same ordinary record. Then $M_{-\epsilon}=-M_\epsilon$ and $U_++U_-=L_++L_-$ exactly. The two $Z_1$'s are not reciprocals. Apply Cauchy to the two signed exponentials and also to their two first supermartingales in (209). With Hölder weight $u/(\lambda+u)$ on the former and nonnegative actual $H_\pm$ this gives
$$
 E1_G e^{\eta H_\epsilon}\le (D^n)^{u/(\lambda+u)},\qquad
       \eta=\frac{\lambda c_u}{2(\lambda+u)} .
 \tag{211}
$$
Use $D_0$ instead at every held start. Thus a prior with projected deleted mass at most $v_0$ and labeled probability $q_s$ of $H^W_\epsilon\ge s$ forces a lower bound
$[e^{\eta s}(q_s-v_0)_+]^{(\lambda+u)/u}$
on the restricted signed supremum. The exponent here is a necessary one. A large exterior-to-ordinary KL by itself gives no such $q_s$.

At one origin the normalized conditional mean before deletion is exactly $Q_W X_\epsilon+E_W H_\epsilon$ by the tower property. For $g_W=P_W(G)$, the signed restricted moment is at least
$$
 g_W\exp\!\left(\frac{\lambda}{g_W}
         (Q_W X_\epsilon+E_W H_\epsilon-C_R(1-g_W))\right).
$$
The mass of exteriors with $1-g_W>R^{-12}$ is at most $R^{12}P_0(G^c)$ by mixing. On every other exterior choose the sign of its ordinary projected mean. The chosen predictable mean is nonnegative and $C_R=O_c(R^6)$, giving the sharper necessary test
$$
 |Q_W X|+E_W H_{\rm chosen}\le\lambda^{-1}\log D_0+o(1) .
 \tag{212}
$$
For a normalized conditional test remove $g_W$ outside the exponential. The same ordinary conclusion holds. This is an actual obstruction criterion on any exterior sets of probability $e^{-o(R)}$. Neither the forced family of §5 nor the upper estimates (198), (210) establish an excess in (212).

For joint necessity set $\theta=\lambda/(1+\lambda)$. Hölder with $E e^{-L}\le1$ gives $E1_G e^{\theta|M|}\le2D^{n/(1+\lambda)}$ by reversing all signs. At the first early endpoint the conditional mean of $M$ is exactly $m(h_1^s)$ because the entire first interval is charged. At any conditioning step keep the histories of conditional failure probability $\le R^{-12}$ at ordinary loss multiplier $R^{12}$. For a polynomially bounded $V$ on the original tree, Jensen on $1_G V$ costs at most
$$
 e^{\theta\|V\|_\infty R^{-12}}
       (1+ E[1_G e^{\theta |V|}\mid\mathcal A])
$$
as an upper bound on $e^{\theta|E[V\mid\mathcal A]|}$ there. Apply this first at the early endpoint and then at the exact exterior of radius $2R+1$. Comparing $m(h_1^s)$ to the conditional estimator computed with the exterior incurs $O_c(n)$ on regular records by §7.3, and exponentially small error in conditional mean otherwise. The latter estimator averages to $P[X\mid\mathcal W_R]$. This gives the joint necessary exponential moment of the exterior prediction off ordinary loss $O(R^{24}e^{-\gamma R})$ plus irregularities. The local necessary test in (212) requires a **constant** ceiling, not just a moment.

### 7.3 Sufficiency and strict losses

I spell out the hypotheses of the converse. At the original family of separations suppose the following hold with fixed positive constants.

* $T_R=P[X_R\mid\mathcal W_R]$ is bounded by $C_s$ locally, or has joint restricted moment $P[1_{A_R}e^{\theta|T_R|}]\le D_s^n$, on an exterior event $A_R$ with $P(A_R^c)\le C e^{-\gamma_s R}$.
* The actual $H$ has restricted moment at $\eta>0$ bounded by $D_e^n$ jointly or $D_e$ at every held start on one common record event $G_e$ with ordinary failure $\le C e^{-\gamma_e R}$.

The second inequality in (209) gives a restricted moment for $L$ at $\lambda_e=t\eta/(d_t+\eta)$ with base raised to $d_t/(d_t+\eta)$. For the site take $0<\rho<1/2$ fixed and $r=\lfloor\rho\delta/(16a_m)\rfloor$. Use the first input at the smaller separation parameter with the same physical lattice. The actual observations are exterior to this smaller union, so in ordinary conditional means replace $X_R$ by $J_0=(R d_R/(r d_r))T_r$ exactly. The multiplier is $\rho^{-5}(1+O_\rho(1/R))$. No source or reading in the experiment is rescaled. With $K_\rho>\rho^{-5}$, clip this new insertion at $T=K_\rho C_s$ locally and $T=C'R$ jointly where $\theta C'/K_\rho>\rho\gamma_s$. Ordinary probability of change is $O(e^{-\rho\gamma_s R})$. The joint clipped insertion has unrestricted exponential moment at $\theta_1=\min(\theta/K_\rho,\rho\gamma_s/(2C'))$ bounded by $D_s^n+o(1)$. The local one is bounded pointwise. These insertions are functions of the smaller first exterior collars by range one. At all ordinary prefixes, including the initial analysis layer for local selection, stop on conditional probability of change above $R^{-20}$. The total ordinary loss is at most $O(R^{20}e^{-\rho\gamma_s R})$. The polynomially many endpoint errors sum to $o(1)$. Conditional estimates given a stopping-success flag are not used.

Here is the endpoint calculation. At $s'$ complete rounds let $z$ be twice the empirical sign means. Outside probability $8e^{-c s'}$ per link its distance from the sphere is $\le1/256$ uniformly. The Hessian of the per-round negative log likelihood on the ball lies between $1/9$ and 1 by the two sign denominators. Its gradient at a nearest unit point is $\le1/768$ since the components are $(v_i-z_i)/(4-v_i^2)$. The spherical minimizer is within $18/768$ of that point by strong convexity and has radial gradient below $1/32$. Taylor between unit points gives rise between $|v-v_*|^2/32$ and $|v-v_*|^2$. Hence Haar cap integration gives a bounded exponential moment of $c s' |v-v_*|^2$ for the normalized direct likelihood, also with one-link prior of log Lipschitz constant $12\beta$ for $s'\gg\beta^2$.

For its product reference $\pi$ over an interface,
$\log\pi e^{t(f-\pi f)}\le t^2 v(f)$ with $v(f)=C\sum_e {\rm Lip}_e(f)^2/s'$. Indeed symmetrize one variable by an independent copy. The even moments are bounded by $C j!(C {\rm Lip}^2/s')^j$, and $(2j)!\ge(j!)^2$. Expose the independent coordinates successively. The actual log tilt $V$ over this product has separate Lipschitz constants $12\beta$ by six faces, also after integrating the rest at the same evidence. Its entropy costs $\le4v(V)$ by the secant from one to two of its centered log moment. Thus means shift from reference by $\le4\sqrt{v(V)v(f)}$ and log means of exponentials from $\pi f$ by $\le2(v(V)+v(f))$ by the entropy inequality and Cauchy, respectively.

At the interface the inside mean of an insertion of range $O(T)$ has separate constants $C\beta T$, the log of the inside partition $24\beta$. For an additive sum take the one-box range if the insides factor. At $s$ the proxies for $V$, the mean and log partition are $C nR^{-5}$, $C nT^2 R^{-5}$, $C nR^{-5}$. At $s_f$ gain $R^{-4}$. This proves the first-endpoint comparison with $T=O_c(R^5)$ per site. For the later completion minus early clipped mean, conditional Jensen on the later data in the layer and the product estimate give conditional log moment $\le C nR^{-5}(1+t^2T^2)$. Use zero in the auxiliary sum at irregular entrances. Iterate over layers, optimize at failure $2e^{-A R}$, and add irregularity. The weighted late sum costs $O_A(\sqrt n\, T R^{-3/2})$. By summation by parts the early site score is therefore within $o(1)$ of the average of completed clipped predictions. For local selection work under $P^Y$ and compare the **original** score to any actual $W$. The first interval telescopes with the initial terms, costing $C_c$ in the comparison at the first endpoint. All later endpoints use the completed first interface with all subsequent evidence included in the inside prediction, so cost $O_c(R^{-4})$ each by the same reference. The log comparison costs $O(R^{-5})$ then $O(R^{-9})$ each. This proves uniformity on a single ordinary good event.

It follows by conditional Jensen and Hölder that local passing holds at $\lambda_e$, joint passing at $\theta_1\lambda_e/(\theta_1+\lambda_e)$, with any deletion exponent strictly below $\min(\rho\gamma_s,\gamma_e)$. The argument requires the first input as a **family** over smaller fixed separations. It need not hold for a single isolated value of $\delta$. This is an equivalence for existence of a fixed rate. If a prescribed local rate is required, retain instead the causal kernel $p_i(x)r_i(x)^{-\lambda w_i}/g_i$ with $g_i=\sum_x p_i(x)r_i(x)^{-\lambda w_i}$ on both bit outcomes, retaining the original conditional law of $Y$ given the word for selection. Its restricted moment of $\exp(\lambda a+\sum\log g_i)$ is exactly that of $e^{\lambda L}$ at the same rate by multiplication of the normalized transitions. The site conclusion above removes only a bounded term locally. No replacement of the $Q_W$ family by a global cap occurs.


### 7.4 The signed price at the optimizer's actual shift

On a charged fresh link let $\mu,\mu_1$ be its law at the incoming history in (183) at 0 and 1, and $\sigma$ its ordinary posterior after this block's actual early word. Write
$$
\begin{aligned}
 f(g)&=w(\nu_{0,h,g}X-m(h)),\qquad
 l(g)=\log(d\mu_1/d\mu)(g)=\log\nu_{0,h,g}e^S-\log Z_1(h),\\
 F&=f-wl,\qquad \Delta=\sigma F-w(\log\sigma e^l-\sigma l),\\
 \partial F&=w\left[\operatorname{Cov}_{0,h,g}(X,T_g)-
            \int_0^1\operatorname{Cov}_{t,h,g}(S,T_g)\,dt\right].
\end{aligned}\tag{213}
$$
Here $\Delta$ is the noisy increment, since $\sigma e^l$ is the quotient of the two normalized word likelihoods. The derivative shown is for the uncut quotient. $T_g$ is the derivative of the log action weight on the six incident faces, $|T_g|\le12\beta$ per unit angle. The direct trial likelihood cancels in this quotient. In particular the same trial and the same simultaneous path are used throughout, including on a short closure. For a single bit and conditional competing plus probability $p'$ the signed conditional drift is
$$
 w\left[k+(p'-p)\left(\frac{\operatorname{Cov}_{0,h}(X,g)}{4p(1-p)}
  -\int_0^1\frac{\operatorname{Cov}_{t,h}(S,g)}{4p_t(1-p_t)}dt\right)\right].
$$
This is binary regression and the derivative of the logit of $p_t=1/2+\nu_{t,h}g/4$ for the requested component. The chain cost is $D(p'\Vert p)$ on **every** bit. For a terminal density $h_*$, $p'=p\,E[h_*\mid h,+]/E[h_*\mid h]$ on its reached prefixes.

Let $T_B(v)$ be exponential to $\log B$ and its tangent line thereafter, $B=e^{\kappa R}$. Write $D_\pi=1$ jointly and locally $D_\pi=d\int P_W^Y d\pi/dP_0^Y$ on the marginal of the analysis layer, with the local score computed using $P^Y$. At $z=\log D_\pi+\lambda U_{\rm prev}-c$ define
$$
\begin{aligned}
 \mathcal R_B(z)
 &=\int [T_B(z+\lambda F)-T_B(z)]d\mu\\
 &=\lambda T_B'(z)wD(\mu\Vert\mu_1)
   +\int [T_B(z+\lambda F)-T_B(z)-\lambda T_B'(z) F]d\mu .
\end{aligned}\tag{214}
$$
The conditional price with $\Delta$ in place of $F$ lies between zero and (214) by conditional Jensen in (213). The noisy prices telescope after expectation. The initial tangent plus the sum of expected (214) is the raw budget. Each expected child tangent is bounded by the terminal one since the score is a submartingale. This identity keeps the preceding score **inside** the integral. It does not assign to a parent the density of the final optimizer.

An unconditional advance at the physical schedule is possible. For both starts and every fixed incoming history without an extra cut, at the rate
$$
 \lambda_R=\beta^{5/4}/R^5,\qquad
 E e^{\lambda_R U}\le D^n,\qquad
 \log E e^{\eta_R H}\le C n,\qquad
 \eta_R=c_{1/2}/(\beta^{1/4}R^3)
 \tag{215}
$$
with fixed bases for sufficiently large $R$. At a restart take the remaining increments and actual incoming mean, and a slack of magnitude at most $A_\beta$ (or zero). With a separately carried preceding argument its exponential must of course be multiplied back in. The entropy assertion follows by concavity from (210). For the site assertion (196) bounds each completed prediction by $T_0=C_c nR^5\beta^{-5/4}$. Summation by parts with decreasing weights bounds the completed contribution by $T_0$, up to a fixed multiple for cutting through the first unfinished layer. Specifically a partial early interval or a first late difference costs at most $2T_0$ each. For remaining late differences use §7.3 at $2\lambda_R$ with unmodified per-site range $C_c R^5$. The log cost is at most $C_c nR^{-4}(1+\beta^{5/2})$ on the auxiliary sum. Irregular future fresh entrances cost $O(nR^4)e^{-cs}$ even conditionally, and the absolute late ceiling at this rate costs only $O_c(nR\beta^{5/4})$ in the exponent. Finally each contiguous early log increment has magnitude at most $A_\beta$ by (199). Thus $\lambda_R |L|\le C n\beta^{3/2}/R$ eventually. This proves (215). For $P^Y$ the same argument applies with signed slack. A prescribed prefix where a link has already been partly read is covered by the unfinished-layer allowance, not by a fresh sampling claim.

At this rate the difference of the raw budget and terminal tangent is bounded above by
$$
 C_c n R^{-4}(1+n^2\beta^{5/2})\, E_0 T_B(\log D_\pi+\lambda_R U-c)+o(1)
 \tag{216}
$$
on the original fresh-block tree with polynomial shift. At zero shift and the local mixture this proves the raw bound at (215) as well. Indeed $T_B(v)\le e^v$ and one first integrates the uniform conditional estimate given $Y$, then uses $E_0D_\pi=1$. To check, on a regular word $\lambda_R F$ has chord Lipschitz constant at most $C_c\lambda_R\beta(nR^5+1)$ by the six faces and normalization. The conditional exponential of $\lambda_R(F-\Delta)$ has mean between one and
$\exp\{C_c[\lambda_R^2\beta^2(nR^5+1)^2+\lambda_R\beta^2]/s\}$
under $\sigma$, by the one-link calculation in §7.3 and the log correction in (213). Apply concavity of $v\mapsto T_B(\log v)$ and $T_B(x+a)\le e^a T_B(x)$ for $a\ge0$. Integrate over words, paying cap times a polynomial on irregularities, and sum over $O(nR^4)$ parents along a path. This proves (216), with no expansion of the signed response into separate squares.

Jointly put $Z=\lambda U$, $h_*=\min(B,e^{Z-c})$, $E_0h_*=1$, $\Phi=E_0 h_*(Z-\log h_*)$. The optimizer follows by maximizing $v(1+Z-c-\log v)$ for $0\le v\le B$. Since $E_0Z\ge0$ at the joint start, $0\le\Phi$, $|c|\le\|Z\|_\infty$, $c\le\Phi$, and
$$
 -2\|Z\|_\infty/B\le c,\qquad E_0T_B(Z-c)=1+\Phi-c .
$$
For the lower bound use $E_0\log h_*\le0$ and $E_0(Z-c-\log B)_+\le 2\|Z\|_\infty/B$. At $\lambda_R$, $\Phi\le n\log D$ by the unrestricted moment. Dropping the initial tangent gives
$$
 \sum_i E_0\mathcal R_{i,B}(\lambda_R U_{i-1}-c)\le 1+n\log D+o(1).
 \tag{217}
$$
Moreover $\log E_{h_*}e^{\eta_R H/2}\le Cn$ there by Cauchy, (215) also at $2\lambda_R$ and the lower bound on $c$. At a fixed rate one still gets this **entropy** conclusion at order $\eta_R$ for every joint optimizer, even without (217), by Hölder with (210) and $h_*\le B$: the added log cost at $\eta_R$ is at most $\kappa R\,\eta_R/c_{1/2}$. This latter use is only on the joint optimizer's own base. At a fixed $\lambda$ the ordinary terminal variational bound I can prove is $\Phi\le C_c\lambda n/\lambda_R$. Indeed optimize the late estimate of §7.3 at failure $e^{-2\kappa R}$, costing $O_{\kappa,c}(\sqrt n R^{7/2})$ away from failure. Price failure under the cap times the polynomial ceiling. The $O(n\beta^{1/4}R^4)$ log term is also smaller than $n/\lambda_R$. This is not a fixed-rate bound on the raw sum.

Here is the conditional fixed-rate accounting. For the site input in §7.3 stop instead at $e^{-a'R}$ with $0<a'<\rho\gamma_s-\kappa$. At a retained fresh parent conditioning further on **any trial value** inflates the probability of clipping by at most $e^{48\beta}$, the ratio of the six-face conditional density to its mixture. The smaller projection and its clipping event depend on the smaller collar alone. Thus $\lambda F$ changes by at most $C_{n,c,\lambda}R^5 e^{48\beta-a'R}$ on replacing the insertion in this increment. Leave $z$ unchanged. Repeat (216) with coefficient $O_{\lambda,c}(nR^4\beta^2(1+T)^2/s)=O_{n,c,\lambda}(R^{-2})$, plus exponentially small errors. The capped polynomial ceiling pays all failed parents. The terminal tangent at zero shift is bounded by the restricted integral plus cap times polynomial on the deleted event for $\kappa<\min(\rho\gamma_s,\gamma_e)$. In the local case use the first-layer comparison in §7.3, integrating $D_\pi$ only on success. Uniformity over priors is essential. Conversely, maximize the zero-shift local terminal tangent over priors at one label. At a maximizing density $D_*$ differentiation toward any $D_W$ gives
$$
 E_0[D_W e^{\lambda U^Y}\min(1,B/(D_* e^{\lambda U^Y}))]
 \le E_0\min(B,D_*e^{\lambda U^Y}).
$$
Compactness and continuity hold at the finite uncut schedule. The common event $D_*e^{\lambda U^Y}< B$ has the required restricted bound and loss at most the tangent bound divided by $B$. Intersect for the finite labels and endpoint regularity. This version gives the restricted criterion only. Use (208) for the separately normalized one.

Jointly if the raw budget at zero shift is $\le D^n$, for $\kappa'<\kappa$ take $B'=e^{\kappa'R}$, so $B'D^n\le B$ eventually. Then $T_{B'}(v-n\log D)=D^{-n}T_{B'D^n}(v)$, giving $\Phi_{B'}\le n\log D$ by the maximizing formula. Conversely the saturated set of an optimizer has probability $\le1/B'$ and the unsaturated integral is at most $e^c\le e^\Phi$. This checks the step to (59) with strict exponent gaps. With the two inputs, (217) follows at the resulting fixed rate and smaller cap. At $0<a_1<\lambda$ the true optimizer $h_{a_1}$ also has entropy $\le a_1 n\log D/(\lambda-a_1)$ by testing it at both rates. To get its **exponential** predictable bound on the common event, take $\eta'<(1-a_1/\lambda)\eta$. Use $h_{a_1}\le e^{a_1U-c_{a_1}}$, the lower shift bound and Hölder on the two restricted moments. Outside the event its probability is at most $B'P_0(G^c)$, which alone pays no unrestricted exponential in $H$ there. No derivative with respect to the optimizer was used.


### 7.5 The hard cut, stopping and pointwise boundary terms

Use the same cubes as in (182)'s cut comparison. Take $k_c=\lfloor R/8\rfloor$, $v=6k_c^4$, $T_c=48(C_*/6+4)v/\beta$. For each translate of the closed side-$k_c$ vertex cube in a base annulus $R+1,\ldots,2R-1$, let $D_C$ sum the six charges per base over the lower $k_c^4$ bases. Impose $J=\prod_C1_{\{D_C\le 2T_c\}}$. By 1690 with $4\mid N$, $\beta\le N$, each ordinary event $D_C>T_c$ has probability at most $e^{-4v}$. For the same readings inside a cube changing its outside costs in log normalized density at most
$$
 a_c=48\beta[(k_c+3)^4-(k_c-1)^4]=o(v)
$$
by the crossing bases, six faces, range four and both normalizations. This uses a free set including all links in the charge and a surrounding crossing rim. All sources and held exteriors miss that set. Compare fixed outsides and mix. Stop when the ordinary posterior expected count of lower failures exceeds $e^{-v-a_c}$. Its probability is at most $n(4R+1)^4e^{-3v+a_c}$ by the nonnegative martingale inequality. Include the augmented chronology if used. Off this common stop the conditional union of upper failures costs $\le e^{-v}$ for every actual start, sign, $t$ and visited prefix. On a fixed $W$ the probability of hitting the stop is at most the ordinary price times $e^{C\beta R^3}$ by (205), still negligible even divided by the smallest survival denominator from §6. The construction of (206) therefore also works with this cut, by comparing normalized initial measures or their word projections. The cut is not a further exceptional event priced by a fixed-rate moment.

The log likelihood at a prefix changes by $\log\nu_{t,h}J-\log\nu_{0,h}J$. For a continuation subtract the incoming change. For $b$ take the new supremum or joint integral at the actual start. The word sampling multiplier is $\nu_{0,h}J/P^o J$, conditioning on analysis data in the numerator as appropriate. Ordinary insertion means change by at most $\operatorname{osc}(X)e^{-v}$, and bit probabilities and their KL change by $O(e^{-v})$ on the stopped tree, since all probabilities lie in $[1/4,3/4]$. Pay the polynomial number of bits and the actual cap. For tangent estimates the local changes on success can be paid relatively since $T_B(x+d)\le e^{|d|}T_B(x)$ for $d\ge0$. Use the absolute capped polynomial expense only on failure. For restricted moments intersect before comparison. For the optimizing shift on a changed law optimize again after the comparison, using the terminal tangent identity. These statements do not assert uniform exponential moments on the discarded histories.

Here are the extra trial derivatives. Remove the direct likelihood of a pinned trial from its interior quotient. A fixed number $m_0$ of such annular pins costs at most $e^{48m_0\beta}$ on other variables, by six faces and normalization, also after removing their direct likelihoods since they are constant at fixed trial. To justify this comparison with a history containing readings of these very links, compare *all fixed values* first and mix with the original conditional distribution. If some such values and two additional links can put a cube within one of $2T_c$, all their values give lower failure since $T_c>1+24(m_0+2)$ eventually. Choose two unpinned outgoing interior links $x,y$ sharing one face. Given the rest the charge is $d-2(x\cdot O y+a\cdot x+b'\cdot y)$, $O$ orthogonal. The normalized pair density $p$ in the uncut posterior is bounded by $C(1+\beta+s_f)^3$ by the geodesic second derivative bound of the log and integration on a radius $c(1+\beta+s_f)^{-1/2}$ ball at a maximum in dimension six. For $d_y=|Oy+a|$, $e_y=(Oy+a)/d_y$, $u=(d-2b'\cdot y-2T_c)/(2d_y)$ the slice integral at the boundary is
$$
 \int dy\ \frac{1_{\{|u|<1\}}\sqrt{1-u^2}}{\pi d_y}
   \int_{S^2\subset e_y^\perp}
        (pf)(u e_y+\sqrt{1-u^2}\,\theta,y)d\theta .
 \tag{218}
$$
All angular measures are normalized. This is the density $2\sqrt{1-u^2}/\pi$ divided by the slope $2d_y$. The null case $d_y=0$ may be ignored. Integrability of $1/d_y$ is uniform by inverse-chord integration when $1/2\le |a|\le2$ and the direct bound elsewhere. The remaining data from which the level can be reached have probability at most $e^{48m_0\beta-v}$ by the lower failure test. Thus the slice costs $C\|f\|_\infty(1+\beta+s_f)^3 e^{48m_0\beta-v}$. No interval-mass-to-density inference is involved.

For distinct cubes use a protruding layer of bases of the second to choose two parallel links normal to it separated by a tangential unit step. Both are absent from the first charge (normal links only use bases at that normal coordinate). In the second they enter a common face, so the coefficient of one is nonzero almost everywhere in the other. The first slice can be taken away from that pair and the second equality has zero measure on it. For a unit trial rotation telescope the indicators, using movement by at most $C|\Delta z|/d_y$ in the polar variable evaluated at the initial data and the vanishing endpoint density. Dominated convergence using (218) gives, in addition to the inside derivative and centered log-score covariance, the term
$$
 -\sum_C\frac{\nu_z[(f-\nu_z(fJ)/\nu_z J)\delta(D_C-2T_c)
                    (\partial D_C) J_{\ne C}]}{\nu_z J}
 \tag{219}
$$
where $|\partial D_C|\le12$ and $\nu_z$ is the normalized uncut law. The log quotient uses the difference of normalized numerator and denominator fluxes. Use continuous insertions at the tested surfaces. The proof applies to (213) on the stopped records. It does not differentiate a record deletion rule.


## 8. A logarithmic belt for both inputs

I can remove the direct fine transmission at any **fixed** number of the original blocking steps. The result below moves the outstanding comparison onto the true likelihoods on one thin belt. The number of steps in the result is not the number of steps to the physical scale. It is useful because the field held for exchange is allowed to be rough in places, there is no net of posteriors, and even the exponentially tilted partition is compared multiplicatively. I give details of the one-group argument, related to §11.7 of [the recursion](https://github.com/edwinboston1-svg/III/blob/3c12c98f81f30c612fba99abf971abf8e3eaceb9/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md).

### 8.1 The actual block and the reference comparison

Append $d_1\ge1$ fixed levels, $b_1=2^{d_1}$, $b_1\mid N$. At each level, independently given the previous one, use the original normalized rows of sharpness $a$ with $0<\alpha_-\le a/\beta\le\alpha_+<\infty$. For a positive edge of direction $\mu$ take every transverse mask and every permutation of the four axes. Walk the selected transverse steps positively in that order from the even anchor, go twice in $\mu$, undo the transverse path in reverse order. The sum divided by $8\cdot24$ is $A$. As ordered geometric paths this gives $1+3+6+6=16$ distinct paths with multiplicity $24/k!$ for each order of a mask of size $k$. All run between the same anchors, with ordinary periodic reduction and no long windings. For the receiving variable $v$ write
$$
 H_e=2(|A|-A\cdot v),\qquad
 k(v\mid A)=e^{-a H_e}/z(a|A|).
 \tag{220}
$$
Thus $H_e=|A|\,|v-A/|A||^2$ when $A\ne0$, and the $A=0$ row is Haar. Retain only the final rows based on a belt to be specified, denoting their values by $V$. All other top rows integrate to one. The lower levels can be retained as integration variables everywhere. This insertion changes no physical marginal. The proof below does not use adaptive repairs.

Group fine variables in top cells by their base, ignoring the divisibility remainder of a physical collar by rounding the two radii. Use tree gauges at each dyadic stage. In each 2-block fix an internal tree toward the anchor, for instance removing the largest occupied coordinate for the parent. A vertex rotation at a receiving site acts at the finer anchor and is extended constantly over its tree of descendants when preserving a tree already fixed. Each lower tree change with anchor fixed is triangular in its own tree links. Non-tree links transform by translations on both sides. Repeat fine to coarse, keeping the tree rotations as independent Haar coordinates, and leave final anchors unchanged. Covariance of each path and the radial normalizer proves invariance of the joint action. The change has product Haar Jacobian by the triangular construction. In original variables the gauge at a fine vertex depends only on rotations within its final cell. A held link or reading may use both endpoint cells. Enlarge the remote set accordingly. For continuous evidence there, condition on that entire set and mix the resulting bounds. Exact pins follow by approximating each pin by normalized shrinking balls in original link coordinates. Positivity and continuity of the finite uncut densities give the desired fixed-value limits, also at every fixed $V$. The common core weight $e^{tS}$ is kept on the inside, including both heads. It does not involve the rotations.

In the belt take the reference obtained by successively lifting $V$ with unit internal links and the parent on every crossing edge. Extend $V$ arbitrarily outside the belt when describing a reference in a region with sufficient margin. A row on the reference reproduces its parent for every path. Call a plaquette a corner if its two positive directions both cross final cell boundaries, at the scale at which it is drawn. At the reference only corners have possibly nonzero action. For a cell $c$ define $D(c)$ to be the sum of squared chord distances of its non-tree links from reference over all integrated levels. In cells with a fixed buffer of retained top rows,
$$
 D(c)\le C_{d_1}\left(\sum_{\text{fine noncorner }p\text{ nearby}} D_p+
                    \sum_{\text{rows nearby}} H_e\right).
 \tag{221}
$$
Here and below the fixed constants and finite ranges may depend on $d_1,\alpha_\pm$. No smallness of the top field is needed for this inequality.

For one subdivision the internal links are controlled by the sums of the chords of internal squares. The loop through the tree to either endpoint is reduced by commuting neighboring distinct axes and cancelling inverse steps in the hypercube. For example the two increasing paths differing by insertion of one axis use at most three swaps. Compare a crossing edge with the even two-step product by commuting the transverse steps across the two axial steps, at most six squares. The transverse endpoints are in their respective 2-blocks and the used faces cross at most one final seam. This compares all 192 transports and the gauge-fixed crossing edge to the same straight product $u$. If $|A|\ge1/2$ then $|v-u|\le\sqrt{2H_e}+2|A-u|$. Otherwise $|v-u|\le4|A-u|$. Thus each crossing edge is controlled relative to its parent. Any intermediate noncorner plaquette is controlled by the four doubled-square faces one subdivision below and four such parent-to-straight-product differences. The square identity follows by multiplying face loops with connecting transports cancelling their interior edges. None of its four faces is a final corner if the original face did not cross both final seams. Iterate this observation down to the bare grid and telescope link errors up to the reference. The number of terms and squared-sum factors are finite for each fixed $d_1$. This proves (221), including when paths or squares recur in the expansion.

Write $\mathcal E=\sum D_p+\sum(a/\beta) H_e$ for the dimensionless energy. For an integrated link use coordinates $\log(U(U^0)^{-1})$, and call a cell clean if all scalar coordinates lie in $[-r,r]$ for a small fixed $r$. The logarithm off this chart is assigned a shortest branch. Suppose every nearby retained face has chord at most $r_V$. There exist $r,r_V,c,C>0$ for which in this clean product the true negative log density in Lebesgue coordinates has
$$
           c\beta I\le \nabla^2 F\le C\beta I
 \tag{222}
$$
on any subset whose interaction neighborhood satisfies those premises. Indeed at the reference the noncorner and row terms are smooth, nonnegative and zero to first order. Sum (221) over the support of a variation, with bounded multiplicity, and take the second derivative there. This gives a strictly positive quadratic lower bound from those terms alone. Each remaining bare square is a squared norm with residual at most $r_V$, so its negative part in the Hessian is bounded by $C r_V$ by the product rule. The upper bound and variation of the Hessian are uniform by finite range and bounded derivatives with $|A|\ge1/2$ in a small chart. Choose $r_V,r$ small, using the bounded row sums of the Hessian errors. The actual radial correction adds $\log z(a|A|)$ per row. Its first two derivatives in the chart cost $O(1)$ since $E_b D^i\le C_i b^{-i}$ for $i=1,2$ under $e^{-bD}/z(b)$ by $D^i e^{-bD/2}\le C_i b^{-i}$ and $z(b/2)/z(b)\le 2^{3/2}$. Haar chart Jacobians have bounded log derivatives too. This proves (222) for large $\beta$, including arbitrary principal restrictions. It makes no uniform claim in the number of integrated levels.

### 8.2 Both ball inputs without a smooth boundary assumption on the outside

First, given any outside beyond a **fixed** radius $L_0$ in this belt, the probability of a nonclean central cell is at most $C e^{-c\beta}$ provided the top faces in the enlarged ball are $r_V$-clean, shrinking $r_V$ further if needed. To see this, assign each energy term to a cell of its support and denote the energy within radius $u$ by $a(u)$. If the center is nonclean, (221) gives $a(L_1)\ge\delta>0$ for fixed $L_1$. Replace all variables to radius $u$ by reference. Internal energy is then $\le C r_V^2(u+L_1)^4$. Each crossing term is bounded by $C$ times the sum of squared deviations of its remaining variables plus $C r_V^2$. This follows by the product and mean bounds near the reference, and the global ceiling away from it. By (221), enlarging $L_1$ to cover all these fixed stencils, if no replacement saves $\delta/4$ then
$$
 a(u-L_1)\le C_0(a(u+L_1)-a(u-L_1))+\delta/4+
                                   C_0 r_V^2(u+L_1)^4 .
$$
Choose a finite list of radii starting at $2L_1$ spaced by $2L_1$ so that growth from $\delta$ by $1+1/(2C_0)$ per step would exceed the deterministic ceiling $C(u+L_1)^4$. Then decrease $r_V$ so the last term is at most $\delta/4$ throughout. This is a contradiction. For each candidate radius condition on its exterior. The saving event there has integrand at most $e^{-\beta\delta/4}$ times the reference energy weight, up to a fixed polynomial in $\beta$ since $1\le1/z(a|A|)\le C(1+\beta)^{3/2}$. An interior product neighborhood of the replacement of fixed positive Haar volume costs at most $\delta/8$ in energy by uniform continuity. Divide by this lower integral and sum over the finite radii. This proves the probability claim with all other cells beyond the test radius arbitrary. It concerns integrated variables with **retained top rows**, unlike (185).

Second, condition on clean values throughout a ball of radius $s_0$, with any identical subset of clean pins other than its center. Arbitrary information outside the ball can differ in the two copies. For the conditional central laws,
$$
          d_{\rm TV}\le C\beta(1+s_0)^2 e^{-c s_0}.
 \tag{223}
$$
Here and below TV is the supremum over events. To prove this, condition separately in both copies on the outer few interaction ranges inside the clean ball, discarding no law. In the remaining common product of scalar intervals the log potentials $F,G$ with sign as in (222) have the indicated Hessian bounds and gradients differing only on the rim by at most $C\beta$ per coordinate. Nonidentical outer conditions are outside the free product. For variables $x,y$ with the two laws use the increasing triangular map $y=T(x)$, matching successive conditional scalar distribution functions. Positive smooth densities on closed intervals imply a smooth triangular map with positive diagonal derivatives by implicit differentiation. At the endpoints of its own interval $T_i$ equals that endpoint for any previous coordinates. Integrate by parts first in $x_i$, then using the inverse in $y_i$, to get
$$
 E[(x_i-y_i)(F_i'(x)-G_i'(y))]
      =E[2-\partial_iT_i(x)-\partial_i(T^{-1})_i(y)]\le0.
$$
The diagonal derivatives are reciprocal. Weight by $w_i=e^{-\epsilon d(i,\text{center})}$ and sum. For $H$ the averaged Hessian of $F$ on the segment, $W^{1/2}HW^{-1/2}$ differs from $H$ by operator norm at most $C\beta(e^{\epsilon r_0/2}-1)$ by bounded row and column sums, $r_0$ the interaction range. Take $\epsilon$ small so the symmetric part is $\ge c\beta I/2$. Cauchy against the rim errors then yields
$E\sum_i w_i|x_i-y_i|^2\le C(1+s_0)^4 e^{-c' s_0}$.
Resample the central cell conditionally on all other cells in each copy. The log oscillation in its density ratio is at most $C\beta$ times the sum of neighboring discrepancies by the mixed Hessian bound. TV is bounded by a constant times that oscillation, using the ceiling one for large oscillations. Average, take a square root and integrate the outer conditions. This proves (223). Rotations not occurring in the interior weight can simply be coupled equal there. No convexity through a rough exterior was invoked.


### 8.3 Exchange past rough components

For disjoint sets $\mathcal A,\mathcal B$ of top cells suppose the unused region between them has the required top rows and all rough top faces are assigned to one of the two sets. Include in those sets the fixed margin needed for any missing row and for each external interaction. One may have arbitrary common positive factors entirely within $\mathcal A$ and different data in $\mathcal B$. With $w_0$ their cell distance, for $w_0\gg \log\beta$ the distance in TV on $\mathcal A$ is at most
$$
             C|\mathcal A|(1+\log\beta)^4 e^{-c w_0}.
 \tag{224}
$$
Here is a one-group proof to clarify the conditioning. Fix the cells in $\mathcal B$ and take the discrepancy marks initially to be this set. Put $s_0=\lceil M_0\log\beta\rceil$, $S_0=2s_0+2r_0+L_0+4$. While possible, draw an unrevealed cell at distance in $[S_0,S_0+r_0]$ from the marks. First couple the two flags that the radius-$s_0$ balls are clean. If both are clean, record that fact and couple the central values maximally. Mark a disagreement N. Otherwise expose both balls completely and mark their center F. Stop with failure if a mark comes within $4S_0+4r_0$ of $\mathcal A$. Draw all remaining values from the conditional kernels, together wherever the laws agree. Choose centers in a deterministic order given the past. This sequential procedure preserves both marginals by conditional integration.

On testing N all previously exposed values inside the ball are equal and clean, because other disagreements or rough exposures lie within $s_0$ of marks. Previously known clean flags are products of single-cell restrictions at fixed $V$. Inside they are implied by the new clean flag, outside they are handled by conditioning and mixing. Thus (223) bounds the conditional N probability by $p\le\beta^{-D_1}$ for any chosen fixed $D_1$ by choosing $M_0$ large. If the drawing ends without failure the separating layer is revealed identically and every differing revealed point is strictly inside it. Indeed distances to marks can only decrease as marks are added. All unexposed variables beyond this layer have identical conditional factors, including the common source and any earlier flags, so can be drawn identically.

For fixed distinct proposed N centers the joint probability of those marks is $\le p^{\#N}$. One way to see this with adaptive ordering is to multiply by $1/p$ on success at each proposed draw and by zero on a failed test there. The conditional expectation cannot increase, and all proposed draws must occur. A proposed F center witnesses an actual nonclean cell in one of the two final fields. Different marks are separated by at least $S_0$. For a prescribed list in one copy apply the first ball comparison in §8.2 successively and sum over cells within $s_0$. The other tests are exterior and the balls used miss $\mathcal A,\mathcal B$. The bound is $q^{\#F_{\rm copy}}$ with $q\le C(s_0+1)^4 e^{-c\beta}$. Split the witnesses between copies, bound the joint chance by the smaller marginal, then take the geometric mean with the N bound. The total for specified types is at most
$\Theta^{\#N+\#F}$ with $\Theta=\max(\sqrt p,\sqrt2 q^{1/4})$. A failure chain traced back to $\mathcal B$ has steps at most $S_0+r_0$, and at least $w_0/(S_0+r_0)-4$ marks. Its last center has $C|\mathcal A| S_0^4$ choices, each further center and type at most $C S_0^4$. Summing the geometric series yields (224) after decreasing the exponent for $w_0$ larger than a fixed multiple of $S_0$. Thus arbitrary weights on the core do not incur their sup norms in this bound.

Fix any desired inverse power $R^{-M}$, $M>20$. Take each top belt about radius $3R/4$ in fine units, width $H_0\log R$ **in top cells** with fixed $H_0$ chosen below. Keep the top rows based there, including a few extra layers at each edge. Use as inner and outer sets all cells up to and beyond the two rims, respectively, including a fixed interaction margin. Along with these sets use as nodes all rough top face bases (some chord $>r_V$). Join nodes within $w_0=\lceil D_2\log R\rceil$ cells, using set distance for a rim. Let $\Gamma$ be no connection from the inside to the outside. On success add the inner component to $\mathcal A$ and **all remaining** rough nodes to $\mathcal B$, including the outer rim in the latter. The sets have distance greater than $w_0$. For separated origins use the union of the insides and the common outside. No connection across two distinct belts is needed since their distance is of order $R$ in fine units. The cardinality of the enlarged inner set is at most $C nR^4$. Choosing $D_2$ sufficiently large makes (224) at most $R^{-M-12}$ at fixed $n$. Every modification of exterior, observations, exact annular trials or analysis data is still remote.

The following order of integration is important:
$$
 \sup_{o,h,t}\Pr_{\nu_{t,h},\,{\rm rows}}(\Gamma^c)
               \le R^{-M-12}.
 \tag{225}
$$
The bound also holds with annular trial links held. It uses the posterior of the appended rows, before conditioning on any of them. A specified top face has a finite cone of bare faces and generated rows. On this cone, compare each path to the straight product by the at most six transverse commutations above, and the larger square to its four tiled squares. If all bare face chords and all receiving deviations from the unit direction are $\le\epsilon_0$, an input face bound $d'$ passes to $4d'+4(12d'+\epsilon_0)$ and $|A|\ge1-6d'$. For example choose $\epsilon_0=r_V/(2\cdot56^{d_1})$, $r_V\le1/4$. Induction shows the output is clean and all needed $|A|\ge1/2$. The conditional probability of a first row failure there is at most $2^{3/2}e^{-\alpha_-\beta\epsilon_0^2/4}$ by (220). Each bare face costs at most $2e^{-c\beta\epsilon_0^2}$ by (185). Thus the specified rough probability is at most $C_{d_1}e^{-c_{d_1}\beta}$ even conditional on variables outside the cone enlarged by the clearance of (185), using **bare links and independent row seeds** as conditioning variables. The belt and this clearance lie strictly between the core and the original readings, also for the cut. Conditional on the original evidence and source, the seeds still have their independent generating law. Conditioning instead on downstream row values would invalidate this use of (185).

In a shortest connecting chain every other rough node is more than $w_0$ cells from every other selected one. This dominates the fixed cone and the $O(\beta^{1/3})$ bare clearance. Multiply the preceding conditional bound for these nodes. A chain with $k$ rough nodes costs at most
$$
 C nR^4(C w_0^4)^k(C_{d_1} e^{-c_{d_1}\beta})^{k/2}.
$$
Take $H_0$ sufficiently large after $D_2$ that the shortest possible $k$ satisfies $k c_{d_1} c_1/4>M+20$ for large $R$. This is possible since $k+1\ge (H_0\log R-O(1))/w_0$. Sum in $k$ and use the two-loop formula. This proves (225). With a fixed fraction of $R$ for the width the same proof gives $e^{-c'_{d_1} R}$, but the logarithmic width suffices. This exception is **inside each integral**, not a record charged to the common deletion.

### 8.4 The surviving likelihood on the same belt

In the joint unobserved ordinary law with appended variables put
$$
 x(V)=E_P[X\mid V],\qquad B_t(V)=E_P[e^{tS}\mid V].
$$
They use the selected belts only. In the actual experiment let $\pi_h$ be the law of $V$ under $\nu_{0,h}$ with its actual start. Write $\bar\pi_h=\pi_h(\cdot\mid\Gamma)$. At any raw link trial use the corresponding $\pi_{h,g}$ and normalize again. At all of these entries,
$$
 |m(h)-\bar\pi_h x|+
 \left|\log Z_t(h)-\log\bar\pi_h B_t\right|\le R^{-M}.
 \tag{226}
$$
For the first inequality condition on $V$ on $\Gamma$, use (224) against the global conditional law and multiply the TV by $\operatorname{osc} X\le C_c nR^5$. Remove $\Gamma^c$ with (225). For the second, at fixed $V$ compare the two **logarithms** by integrating their derivatives from zero to $t$. The derivative difference is the difference of expectations of $S$ with identical simultaneous tilt in the core, bounded by $C_c nR^5 R^{-M-12}$. Integrate the resulting multiplicative comparison on $\Gamma$ against the actual ordinary conditional distribution. Removing the restriction changes the physical log by $\log\Pr_{\nu_{0,h}}(\Gamma)-\log\Pr_{\nu_{t,h}}(\Gamma)$, with rows understood. Both terms are small by (225). In particular an absolute TV error has never been multiplied by $e^{\|S\|_\infty}$. The argument for exact pins uses the uniform comparison at retained values and positive densities. The hard charge event is remote and may be inserted among the outside factors. Alternatively use §7.5 to compare on the stopped tree.

This yields explicit residuals using the exact ordinary likelihood overlaps. Let $P_i$ be the ordinary record law at label $i$, and $a_i$ as in (184), or computed by (226) at **all** start entries including the ones in the supremum. For a bit with plus outcome set
$$
 k_h^+(V)=\Pr_{0}(+\mid h,V),\qquad
 q_h^\circ=p_h\frac{\bar\pi_{h+} B_1}{\bar\pi_h B_1}
   =\frac{\pi_h(\Gamma)}{\pi_{h+}(\Gamma)}
           \frac{\bar\pi_h[k_h^+ B_1]}{\bar\pi_h B_1}.
 \tag{227}
$$
The factor in front follows from Bayes. In particular $q_h^\circ=q_h+O(R^{-M})$ and
$$
 q_h-p_h=\frac{\operatorname{Cov}_{\bar\pi_h}(k_h^+,B_1)}
                  {\bar\pi_h B_1}+O(R^{-M}).
$$
Here $k_h^+$ is the true conditional kernel of the original reading including preceding observations, not a bare row. Use $1-q_h^\circ$ for the minus probability. Both true probabilities are in $[1/4,3/4]$, so the price in $H$ is $O_c(n\beta^2 R^{12-M})$ uniformly, even before optimizing or deleting. For a trial $g$ put $r_g(V)=dP^o_{0,h}(g\mid V)/dg$ with probability Haar $dg$. Then the full profile in (213) obeys
$$
 F(g)=w\left[
  \frac{\operatorname{Cov}_{\bar\pi_h}(x,r_g)}{\bar\pi_h r_g}
  -\log\frac{\bar\pi_h(B_1 r_g)}{(\bar\pi_h B_1)(\bar\pi_h r_g)}
 \right]+O(R^{-M}).
 \tag{228}
$$
Use $\bar\pi_{h,g}\propto r_g\bar\pi_h$ and (226). This is one signed integral at the same trial. The nonlinear log comparison and the projected score are still coupled. At a charged word endpoint the same formula holds for $\Delta$ using its conditional direct-word probability in place of $r_g$. It also follows by comparing the two endpoints in (184). Neither operation differentiates the error in (226). The exact derivative and the extra slice terms remain (213), (219).

For a fixed rate keep the actual word law, weights, ordinary event and optimizer. The terminal score error from the two endpoints of each charged interval is $O(R^{1-M})$ and the same holds for the preceding score including an unfinished interval. Stable pointwise multiplicative comparisons of the terminal exponentials therefore apply even on the rarest records. If optimizing again, a sup norm change $d$ in $Z$ moves the normalizing shift by at most $d$ by monotonicity of $E\min(B,e^{Z-c})$. For (214) compare the two tangents before subtraction, each relatively to $O(R^{1-M})$. If using the proxy throughout, summing the absolute errors costs at most $C nR^{5-M}$ times the sum of the actual terminal tangent and total raw prices, since the expected parent is bounded by the terminal one and the expected raw child is the expected parent plus the local price. Absorb this relative error. This does not assume the preceding score is bounded uniformly in $R$.


## 9. Return to the two original tests

I checked the Library texts III-Wilson-Signed-Disclosure-20261227-WQ916.md §§1–4,7 and SKYDIVE_WILSON_E112_E123_TILTS_20261227_6C4C54.md §§2,6–7. The first asks in (1) for the joint exact-field restricted moment. The second asks in (19) for a one-origin outer-local event and a supremum of **unnormalized restricted** integrals in the already normalized $Q_{*,W}$. Both have a common ordinary exceptional event. Neither divides by $P_W(G)$ after selection. This last distinction is essential by (206). The exponents in the two tests need only be fixed positive numbers for the fractional conclusion. One cannot read a rate of one into such a conclusion.

Here is a check of the two return steps, to avoid assuming a transfer between different records. Denote by $B_{\rm ex}$ the average over all radii of the true innermost conditional predictions plus $b$ minus the log source integral at that radius. Use $\widehat B$ for the same average after full noisy layer completions. Then $\widehat B-U$ is exactly the sum of the weighted late site differences minus the weighted late log differences. Under the site input in §7.3 the former is $o(1)$ off the stated loss by the clipped estimate there. For the log part at an early endpoint let $f$ be the log interior integral on its interface, $\pi$ the direct product reference. Both $\log Z_1$ there and the log of the conditional exponential of $t(f-\pi f)$ are controlled by the product bound of §7.3, with the former centered by $\pi f$. For $t\ge1$, if $Z_f$ denotes the later completed quotient, conditional Jensen gives
$$
 E[(Z_f e^{-\pi f})^{\pm t}\mid\text{early}]
       \le \exp(C n(1+t^2)R^{-5}).
$$
Use $t=R^3$ and a threshold $C_A nR^{-2}$ for the log, choosing $C_A$ large. A union over the $R$ layers costs $O(R e^{-A R})$. For local uniformity first perform the stopping and tail estimates under $P^Y$, then compare to every physical start as in §7.3, allowing $O_c(1)$ in total. For the reverse implication from $\widehat B$ the local site input already follows from its conditional mean at each $W$ exactly as in (212): the averaged predictive part has mean $Q_W X$ and the log part has nonnegative mean by nesting and Jensen. Jointly its first early conditional site projection is also $m(h_1^s)$ by nesting and the argument for (211) with the full weights applies. Thus the converse does not presuppose a fixed-rate late estimate for unbounded site insertions.

For every regular completed record,
$$
 \log E[e^{\pm\lambda(B_{\rm ex}-\widehat B)}\mid\text{word}]
             \le C_{\lambda,c} n .
 \tag{229}
$$
Indeed on the product of all completed layer reference laws the terminal log density has proxy at most $C nR^{-8}$ by the six-face bound, and the individual exact signed functions at each layer have separate chord constants at most $C_c\beta R^5$. In their average each link occurs in only one layer, giving proxy $C_c n$ in total. At its own completion a layer site mean differs from its product reference by $O_c(n R^{-4})$ and the log quotient differs from the reference mean of the log by $O(nR^{-9})$, by §7.3. Thus all deterministic centering errors are bounded. Apply Cauchy to the two exponentials over the product. This also works in the presence of $Y$ and arbitrary $W$, because the same reference centers work on both sides. Use this step before imposing a cut that may destroy conditional factorization, and return by §7.5. In the exact-field score each interior quotient at that radius refers to the original **uncut** law. For an explicit cut comparison also at these endpoints apply the lower-failure stop to the nested exact layers. Outer pins are still beyond all cubes. If a layer meets the test cube, keep its pinned links identical in the two conditional integrations and compare only the remaining free links inside, with the same crossing price. Condition inside data on the exact reading, use the common lower-failure indicator and mix the outside under the appropriate posterior. The same $e^{-v}$ bound follows on success. For the joint test layer conditioning gives the required uncut quotients, and for the cut test this statement refers to that same record, without assuming a factorization through the cut.

From a field event take the regular records where its ordinary conditional probability is at least $1/2$. Locally condition also on $Y$, making a single selection independent of $W$. Conditional Cauchy using (229) at the negative sign costs $4e^{C_{\lambda,c} n}$ and ordinary failure at most doubles plus irregularity. In reverse take the field event that the conditional chance of the successful regular record is at least $1/2$. This is local in the outer ball at one origin by the original channel. The price is $2e^{C_{\lambda,c} n}$ by (229) at the positive sign. No good-event normalization enters an interior quotient. Thus all these steps preserve a prescribed rate when supplied at that rate. For the available unconditional vanishing rate, the exact score is itself bounded at scale (215) by (196) and (199). This fact needs no record selection.

For the one-origin to joint step, the outer balls are separated by more than the interaction range eventually since center distances are at least $16R/3$. The patched exterior at each outer ball includes all other balls. Integrating successively gives $\log P e^S\le\sum_i b_i$. Apply the same argument to the nonnegative local restricted exponentials to get the product bound with base $D_0$ in the exact test, and union the ordinary losses. This works because the exact inner means and log partitions depend only on their first exterior layers. For a noisy comparison first return to full interfaces, or use the $O_c(n)$ first-endpoint and $O_c(nR^{-4})$ later comparisons of §7.3. This reasoning never factors the unconditioned posterior. The downstream joint signed test at rate $\lambda$ gives the absolute projected test at coefficient $2\lambda/(1+\lambda)$ on $R^5/c_h$ by Hölder, $d|u_i|\ge2R^5/c_{h_i}$ and summing the $2^n$ signs. At (215) that coefficient tends to zero. The missing factor cannot be absorbed into the fixed $c_h$.

### 9.1 A precise obstruction test and two remaining bounds

There is a second direct obstruction test beyond the large KL example. Set $b_\epsilon$ as at the actual local start. Let $\mathcal L_j$ be the exact layers through $j$ and $P_1^\epsilon$ the normalized global single-source tilt. A necessary condition for the one-origin fixed-rate bound is
$$
 \max_{\epsilon=\pm1}\left[
 b_\epsilon-\log P e^{S_\epsilon}
 +\frac1R\sum_{j=1}^R
 D(P|_{\mathcal L_j}\Vert P_1^\epsilon|_{\mathcal L_j})\right]
 \le \lambda^{-1}\log D_0+o(1).
 \tag{230}
$$
Mix the tested restricted integrals over ordinary exteriors. The unconditional expectation of the site part is zero, each log ratio is the exact projected density, and deletion costs $O(R^5)e^{-\gamma R}$ in first moment. Jensen on the surviving fraction proves (230). The terms are nonnegative. In particular the full exterior supremum of the **initial** log quotient must come within a constant of the ordinary log pressure, even if its maximizing exterior itself can be deleted almost costlessly. A lower bound diverging on that difference alone would obstruct (19). The large difference in (206) compares two ordinary **sampling laws** and supplies no such lower bound. By (199) the left side of (230) is at most $A_\beta$ at one origin, since the sum is the mean of $b_\epsilon-\log Z_1(\mathcal L_j)$.

Using (226)–(228), the remaining one-origin task for existence of a fixed rate can now be stated entirely in terms of the following pair, for the same two heads, constants before $\delta$, every fixed $0<\delta\le r_*$, all sufficiently late levels and both signs. Compute the belt predictions anew at each such separation, with the original $u,d,X,S$. Fix any one allowed $d_1$ and $M>20$.

* Under the ordinary exterior marginal $\xi$, prove $\xi\{|\bar\pi_\varnothing^W x|>C_s\}\le C_{h,\delta} e^{-\gamma_s R}$. In head units the ceiling is $C_s c_h/(32R d)$, asymptotic to $C_s c_h/(2R^5)$. The all-exterior estimate I obtain is $O(\beta^{-5/4})$ in head units.
* With $H_i^\circ=a_i+\sum wD_{\rm KL}(p_h^i\Vert q_h^{\circ,i})$, including the full incoming likelihoods in (227), prove for some $\eta,\kappa_e>0$ and uniform $D_e$
$$
 \sup_{\pi} P_0\min\left(e^{\kappa_e R},
                \int r_W e^{\eta H_i^\circ}\,d\pi(i)\right)\le D_e .
 \tag{231}
$$
Here the prior ranges over the actual exterior and labels and $r_W$ is the full sampling density on the allowed selection variables. Equations (208) and (226)–(227) make this equivalent up to strict slack to the common restricted exponential entropy input. With a joint-only objective use the restricted site moment in §7.3 and the ordinary joint version of (231) without exterior maximization. The proven unconditional exponent for $H$ is $c_{1/2}/(\beta^{1/4}R^3)$, also valid with $H^\circ$ up to $o(1)$ in the log for fixed $n$. A fixed-rate upper bound after arbitrary ordinary record optimization would be stronger than (231). The precise optimizer consequences with slack are in §7.4.

In particular this residual uses a conditional covariance of the genuine bit predictor with a single simultaneous partition profile. It contains no raw tangent, energy replacement, optimizer, or total absolute response as an assumption. The two estimates would suffice by §§7–9, and failure of either as a family would rule out the local route by necessity. I have neither a divergence in (230) nor a failure of the two estimates.


## 10. Physical depth, the newer exchange and a loss in the actual grouped norm

### 10.1 A quantitative moving threshold at the bare end

One need not use the large clearance in (185) to start a moving-threshold induction. The same pressure split yields explicit dependence at every exterior. For chord $0<r\le1$, choose the first $j\ge0$ with
$$
 q_0^j(B_f+1)\le (1-\epsilon)r^2/2,\qquad
 j'=\left\lceil\frac{\log(C_6\,8^{4j})}{\log(1/(8^4 f))}\right\rceil,
 \quad L=8^{j+j'} ,
$$
where $C_6$ is a deterministic ceiling for $S_l/l^4$, for instance $6\cdot4\cdot3^4$. Iterate (187) from 1 with $j$ slow and $j'$ fast steps. The final deterministic term after the slow steps is $\le q_0^j C_6 8^{4j}(8^4 f)^{j'}$. The constant term costs $\le q_0^j B_f$ and Hölder on the random terms costs at most $C_\epsilon L^4$ in log, since the coefficients sum to at most one. Therefore
$$
 P(D_p>r^2\mid\text{outside})
 \le\exp\{C_\epsilon L^4-(1-\epsilon)\beta r^2/2\},\qquad
 L\le C r^{-A},\quad
 A=\frac{2}{a_0}\left(1+\frac{4\log8}{\log(1/(8^4 f))}\right).
 \tag{232}
$$
The margin must contain all inner links of that box at the bare level, with no further varying weight. This proves a polylogarithmic radius and additive polylogarithmic exponent at $r=(\log\beta)^{-P_r}$ for fixed $P_r$. The proof uses the actual filling modulus of 2911 and does not assign an unstated effective modulus to 2927.

It also gives a first growing group estimate for **generation** of the original rows. Set $x=\log\beta$, $b_1=2^{d_1}\le x^{C_5}$ and use the proof of (225) with $r_V=x^{-P_c}$ and $\epsilon_0=r_V/(2\cdot56^{d_1})$. There are $O(d_1 b_1^4)$ row and bare face locations in the backward cone by the geometric sum of the path ranges. The inverse threshold is $\le2 x^{P_c+C_5\log_2 56}$. At any free bare outside of the cone plus the clearance of (232) the rough chance is bounded by
$$
 C d_1 b_1^4\left[
 e^{C_\epsilon L(\epsilon_0)^4-(1-\epsilon)\beta\epsilon_0^2/2}
 + 2^{3/2}e^{-\alpha_-\beta\epsilon_0^2/4}\right].
 \tag{233}
$$
This is $\exp[-\Omega(\beta/x^{2P_c+2C_5\log_2 56})]$ at the stated sharpness lower bound. Use $r_V\le1/4$ eventually. A belt with $w_0\asymp\log R$ and a sufficiently large multiple of $x^{2P_c+2C_5\log_2 56}$ such widths in top cells still fits the free patch. The counting in (225) gives any fixed inverse-power posterior loss there. Formula (233) concerns actual unconditioned receiving rows above the bare Wilson law at each posterior, with original remote evidence. A test conditional on *held output links* in the same cone, or on a different effective action at its base, requires a new argument.

Requiring every face of a macroscopic section to be clean instead would be very expensive. For the last normalized row, condition on lower fields and the other three sides of a square. For any prescribed closing center, a ball of chord radius $r/4$ within distance $4r$ of a mode can be chosen outside its $r$-cap for $r$ small. If the mode is within $3r/2$ of the center move away along their great circle to distance $2r$ from the center, otherwise use the mode. From (220) the chance of a violation is at least $c r^3 e^{-16 a r^2}$ using $z\le1$. Pick separated squares and one edge each. The tested edges have independent conditional rows, with none needed to close another square. At a moving threshold $r=x^{-P_c}$ and $a\le\alpha_+\beta$, the all-clean probability on order $(R/b_1)^3$ such locations is at most $\exp[-R^{3-o(1)}]$ for fixed or the preceding polylogarithmic grouping. This holds for generation above the tilted posterior as well. The connected-component argument requires much less.

### 10.2 A specific obstruction to uniformity of (222)

There is a loss even at the unit field. Take the top field held at one and use every top row for this test. At all integrated levels lift the **same** constant field $V'$ with direction 0 equal to $\exp(t i)$, others one, by the crossing rule of §8.1. Keep the actual held top values unchanged. This is an admissible variation in the tree gauges. Fine squares are all flat, and every intermediate row attains its mode with $|A|=1$. For each top cell only the last 0-row has variable energy, $2a_{\rm last}(1-\cos t)$. The radial factors are constant along the whole curve. The squared speed per top cell in the product log chart is
$$
             m_b=\sum_{i=1}^{d_1} 2^{3i}=\frac{8(b_1^3-1)}7
$$
because each intermediate grid has one moving crossing edge for each transverse position. All these links are non-tree. Haar contributes exactly $2/3$ per moving link to the second derivative of the negative log in these coordinates, from $-2\log(\sin t/t)$. Hence at the origin
$$
 \frac{\lambda_{\min}(\nabla^2 F)}{\beta}
       \le\frac{2a_{\rm last}}{\beta m_b}+\frac{2}{3\beta}.
 \tag{234}
$$
The same upper limit in large boxes follows by restricting this velocity to a large interior cube and letting its surface fraction tend to zero at fixed grouping. Indeed only a fixed interaction margin is altered and the per-cell derivative ceiling is finite for each fixed group. More explicitly, for a cube of side $L_b$ in top cells the extra normalized quotient is $\le C/L_b$ with bounded sharpness ratios. In the rim, each moving velocity enters six faces and a bounded number of row stencils, each of uniformly bounded second derivative $O(\beta)$ at the unit field, counted with both roles as input and output. There are $O(m_b L_b^3)$ such velocity occurrences. Thus a growing group well inside the actual belt already loses the uniform constant. For $b_1\asymp(\log\beta)^{C_5}$ the upper ceiling in (234) has order at most $(\log\beta)^{-3C_5}+\beta^{-1}$ on the torus. The Haar term matters if the group is very deep. This is a source-compatible obstruction to using the same strong-convexity constant in the **unscaled product norm**. The field at which it is tested is an allowed clean value. There is no inference that it is a frequent posterior sample. Different coordinates or a weighted norm, and the actual physical signed inequality, are not excluded.

### 10.3 Which exchange can be used

I rechecked the [exchange through all levels at e89a8f13](https://github.com/edwinboston1-svg/III/blob/e89a8f13e0d56078cd7ed7faf7af51cb12d3a5a0/DOCS/EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md), blob 596bdbe3, after the earlier 3c12c98f inspection. In T1 the coarsest held layer must be clean off the two sets. Every finer level requires (A1) with finer fields integrated inside the larger ball and held arbitrarily beyond, and (A2) after restricting clean in the smaller ball with common arbitrary clean pins there. Their clean thresholds must be consistent across those levels. The newest promotion correction in §2.2(f) pays a cumulative displacement $\ell_l b/(b-1)$ to reach level $l$, covered by $h-h/b\ge b/(b-1)$. It is not legitimate to charge one parent displacement for a whole succession. The revised seam discussion in §4 also distinguishes a randomized refill from one made flat on observed paths. I use no claim of invisible repairs.

With fixed spacing ratio $b\ge22$, interaction range $r_0$, radii $s_0\le S_0$, put
$$
 h=8(S_0+r_0),\quad g=2h+2S_0+2r_0+3,\quad
 N_1=N(g),\quad \Theta=\max(\sqrt p,\sqrt2 q^{1/4}).
$$
Here $N(t)$ is the volume count of cells within $t$ spacings, independent of the side symbol $N$ in §1. The pair of finer marks attached to a promoted mark is disjoint from such pairs at other marks at that level by $2+2g/b<2S_0+2r_0+2$. Counting the pair costs $b^4 N_1$. Thus the structure recursion starting at $2\Theta$ stays below $4\Theta$ if $8b^4N_1\Theta\le1$. T1's allowance and T2's normalized mixed potential allowance respectively are
$$
 2|\mathcal A|N(2g)(4N_1\Theta)^{w/g-2},\qquad
 C|\mathcal A|^2N(2g)(4N_1\Theta)^{w/g-2}.
 \tag{235}
$$
The second integrates the actual boundary derivative of size $O(\kappa)$ over paths of bounded length for each link and divides by $\kappa$. Derivatives of additional source, channel or repair factors are separate. In a use of T1 for (226), common inside potentials are harmless only if the test balls miss them before failure and no factor jumps the surfaces. Holding or changing nonlocal factors requires an independent argument. With varying group sizes one must reprove the geometry or use bounds verified uniformly for the whole compared stack. At fixed range $g/s_0\le40$ follows from $S_0\le2s_0$ and $18r_0+3\le4s_0$. Then $b s_0/(4g)-2\ge b/160-2\ge8$ at $b=2048$. Constants in the convexity input must be chosen **after** the group size, as (234) illustrates.

The earlier corridor examples test different hypotheses. At alternate sites on a held line take direction-2 links of chord $r-\delta'$ and all others one. Lift to internal units and repeated crossings, changing the held crossing links to chord $r+\delta'$ on the same meridian. At every marked position the crossing of two final seams gives a rough square. The held per-link distance to the simple reference tends to zero with $\delta'$. Thus a rule declaring a held neighborhood good just from proximity to that reference at a common threshold cannot exclude the entire rough line. The all-level drawing integrates finer cells in its test balls. It neither holds this intervening line fixed nor assumes that this simple reference is the least chain. The example does not refute T1. On a fully held strip a sufficient threshold repair is $r_{\rm fine}\ge r_{\rm coarse}+4\tau$ for per-link tolerance $\tau$. With a contracting least lift replace the first term on the right by its proved face bound and pay the localization error and the four link deviations. At fixed threshold a simple crossing lift gives no room for a positive tolerance. In particular $4\sum\tau_j$ must fit the total available threshold increase. A tolerance proportional to $\kappa_j^{-2/5}$ with $\kappa_j\le\beta$ would cost at least order $\beta^{3/5}$ through order $\beta$ groups of fixed size.

In the discounted metric approach, with free travel in radius-$D$ balls at rough bases, $D\asymp\log\beta$ and floor cap $K=\lceil\beta^2\rceil$, recall why truncation at $L_b=2K$ cannot be paid by ordinary deletion. To travel $L_b\ge2K$ in fewer than $K$ paid steps requires at least $L_b/(4D)$ distinct balls after shortcutting repetitions. For $m$ balls the possible placements, gaps and face labels cost at most $2^{K+m+1}(C D^4)^m e^{4K}$ by gap compositions and four coordinate displacements. By 1690 each list costs $\exp[(C_*/6-\beta r^2/48)m]$ at fixed chord $r$. Conversely a line of spaced faces forced beyond threshold by a fixed Haar cap each costs at worst $\exp(-C\beta L_b/D)$ by six faces per forcing link. Hence at $2K$ the negative log probability has order $(\log R)^3/\log\log R$, much less than $\gamma R$. A polynomial in $\beta$ cannot in general cover it. The analogous path inside (225) is integrated in the posterior and only an inverse power error is needed there. It cannot be subtracted as a record event.


### 10.4 The bill at each level and along the physical ladder

The following are checks on what a recursive use would have to pay. There is no repair in (226). If using exchange instead, denote by $l_j$ the side of the comparison box, $s_j$ its endpoint chord bound, $w_j$ the distance to the boundary modification, $\kappa_j\eta_j$ a proved slope bound for the **error** throughout the path, and $\kappa_j$ the receiving coupling. Write $\mathrm{cut}_j$ for both localization costs including changes of the subtracted least energy. The sharp charge cut in §7.5 is a different operation.

For a common extension with matching boundary use relative axial gauge. Vertical transports from the shared bottom give transverse mismatch $\le2ts_j$ at height $t$. At the top the ratio $h_x$ of transports is one on the sides, and $|h_x-B_l h_y B_l^{-1}|\le2l_js_j$ on a transverse edge, $B_l$ the second gauged link. Hence $|1-h_x|\le2l_j^2s_j$. If $18l_j^2s_j\le1$ the correction $h_x^{t/l_j}$ has values in the open hemisphere. Its power map is chord nonexpanding there since the radial derivative and $\sin(a\theta)/\sin\theta$ are at most one for $0\le a\le1$, and minimizing arcs stay inside. The new transverse difference is at most $2ts_j+2l_js_j+2(l_j-t)s_j=4l_js_j$ by moving the second link to the top, the vertical difference at most $\pi l_j s_j$. Undoing the common gauge leaves the boundary fixed. Shortest arc speeds are $\le4.1 l_js_j$, since the chord is at most $2/9$. The second derivative of a square product is bounded by $(16.4l_js_j)^2$. The zero-endpoint Green integral has mass at most $1/8$, so intermediate chords stay $\le s_j+33.62l_j^2s_j^2\le3s_j$. Count $4l_j(l_j-1)^3$ links. The normalized allowance is
$$
 e_j^{\rm rel}=16.4\,\eta_j l_j^5 s_j+\mathrm{cut}_j/\kappa_j .
$$
This is unavailable for independently chosen extensions. At side about $2.4\cdot10^{16}$ the value $s=10^{-48}$ meets the hypothesis with $18l^2s$ about $1.04\cdot10^{-14}$, whereas $3.8\cdot10^{-14}$ gives about $3.94\cdot10^{20}$ for that product.

For a diagonal fold verify permutation and translation symmetry of every term, including any repair. A coordinate inversion does not follow from the 192 permutations. The earlier exact cosine check for the potential before subtracting the reference gives discrepancy $222514887/20187109531$ at ratio one. Normals $e_i-e_j$ alone have rank three. For an actual diagonal sweep the two-step connector uses at most two squares per comparison. The crease backtracks. The replay counts 12, 6 and 6 comparisons of areas zero, one and two. Single-link changes have angular length at most $\pi s_j$ and intermediate chords at most $9s_j$ by four-link telescoping. With $16(l_j+8)^4$ changes per step, $4(l_j+w_j+4)$ steps, two fields and the factor $1/2$ from exchange of the final copies, pay
$$
 e_j^{\rm fold}=64\pi\eta_j s_j(l_j+8)^4(l_j+w_j+4)
                      +(E_j+\mathrm{cut}_j)/\kappa_j .
 \tag{236}
$$
Require side at least $100(l_j+w_j+4)$ and actual slope and collar control during the full sweep. To pay $E_j/\kappa_j\le\varepsilon_j/8$ from (235) require
$$
 (w_j/g-2)\log(1/(4N_1\Theta))\ge
        \log(8C|\mathcal A|^2N(2g)/\varepsilon_j).
$$
Increasing width also increases the travel in (236). If the moving clean-field hypothesis of §11.11 supplies normalized error Hessian $\kappa_j^{-1/4}(1+d)^{-20}$ in invariant frames, a unit color perpendicular to the gradient transported out to $w_0$ and cut off there gives normalized gradient $\le C\kappa_j^{-1/4}(s_j+w_0^{-17})$. Indeed parallel transport by ordered paths gives zero velocity on the central edge and velocity $\le24(k+1)s_j$ at shell $k<w_0$ as in (192), with velocity at most two at the cut. Sum the Hessian against these velocities over $O((k+1)^3)$ sites per shell. Gauge covariance rotates the central gradient at twice its size. This gives the corresponding improved relative allowance $C\kappa_j^{-1/4} l_j^5s_j(s_j+w_0^{-17})$ before cutoffs, only within the certified domain.

For a noise repair reading $N'_j$ conditionally independent rows on a preselected cone, $k_{\min,j}$ must lower bound $2a|A|$ there. At a noise budget $\epsilon_{\rm noise}$ in sum of squared distances to the modes, (220) costs $(2\sqrt2)^{N'_j}e^{-k_{\min,j}\epsilon_{\rm noise}/4}$. This follows from the ratio $z(a|A|/2)/z(a|A|)$ on each row. To be within $g_j/2$, $g_j=e^{-\sigma\kappa_j}$, require
$$
 k_{\min,j}\epsilon_{\rm noise}/4\ge
 \sigma\kappa_j+N'_j\log(2\sqrt2)+\log2.
$$
Add any selection and missed-cone probabilities. The resampling in 2912 still requires its actual cover and uniform conditional resampling estimate, including $q_{\rm in}\le2g_j$, $\nu+\phi\le g_j$, $10N_{0,j}^2 g_j\le1$ in the preceding application. The support conclusion in 2917 does not by itself bound likelihoods on retained readings. If a changed law has only a factor $e^{\pm d_j}$ on an unnormalized integrand, pay up to $2d_j$ after normalization at that level. Pay both numerator and denominator of each affected log quotient and the incoming subtraction as well. A TV error by itself must be multiplied by the range of the tested observable. In particular with a cap it can cost a polynomial times $e^{\kappa R}$, and without one a raw exponential can cost still more. No such repairs are hidden in (215) or (226).

For $J=\log_2 R+O(1)$ and $\kappa_J=\beta$, check the receiving inequality $e_j\le\varepsilon_j/2$ alongside the descent at **each** required index and along each residue chain. If propagating a normalized norm by multipliers $a_i'$ in propagation order, the full cumulative expense is $\sum_j e_j\prod_{i>j}a_i'$ by induction. In action units replace $e_j$ by $\kappa_j e_j$. For unit multipliers and fixed $l,s,\eta$ the displayed relative allowances are of order $J$ and the fold allowances of order $J\log\beta$ when $w_j\asymp\log\beta$, before extra costs. An allocation proportional to $(1+j)^{-2}$ is summable in this case, adding $2\log(1+j)$ to the width numerator but also requiring the corresponding slope savings. In particular a factor $\kappa_j^{-1/4}$ alone for $\kappa_j\asymp\beta$ leaves order $\beta^{3/4}$ times the other factors across fixed-size groups. For grouping $d_1$ a fixed running gain $b_0$ down each full group needs
$$
 \kappa_{J-q d_1}+q b_0\le\beta,\qquad q=\lfloor J/d_1\rfloor .
$$
Nonnegative couplings require $b_0\le d_1 c_1\log 2$ in the limit. At equality the budget leaves at most $(51/121)c_1\log\log R+O_\delta(1)$ at the far end. Here $c_1=11\,{\rm killingRatio}/(24\pi^2)$ in 471. Neither this upper budget nor a running increment implies a lower cold bound. For fixed $p$ the actual comparison scale is
$$
 J\beta^p e^{-\sigma\beta}
   \asymp_\delta R^{-\sigma c_1}(\log R)^{1+p-(51/121)\sigma c_1}.
$$ It cannot be used as the ordinary deletion allowance $e^{-\gamma R}$. This is why (225) is paid in a different place.

Finally the physical geometry itself requires the belt width times the receiving spacing to fit strictly between the source and the retained observations. At depth $d$ above bare, this is at most order $R/2^d$ cells. A requirement of $C\log R$ cells already fails at $d=\log_2 R+O(1)$. A fixed number of cells with the uniform exponential in (235) gives only a constant bound on that comparison. These checks preclude a direct iteration of (226) to the endpoint with unchanged proof parameters. They do not rule out a weighted comparison with decay of the insertions themselves.

## 11. Verification boundary

The paper estimates (185), (196), (199), (206), (215)–(235) include hand proofs or explicitly conditional arguments. In particular the discrete inverse, pressure, gauge interpolation, posterior comparisons and induction on retained cells have not been formalized here. The independent replay checks inner-link ranks and pivots, slab counts, the actual force witness (32 time-2 edges, 95 distinct faces, 160 read links per site), path multiplicities, seam geometry and the signed lattice Hodge identity. The finite periodic Green checks give 112 coefficients near 2.587 before centering and zero 123 contact at the tested sizes. Those numbers are checks, not an infinite-lattice estimate. The bundle includes replays of the earlier integer response and diagonal checks.

WilsonFreeInterior4D.lean proves seventeen isolated scalar, rank and finite-sum declarations. The accompanying run used Lean 4.35.0 with prebuilt dependencies, one worker, direct axiom probes, a client importing the resulting module with new probes, and seventeen altered statements rejected by that run. No theorem in that file asserts the analytic bounds. At the inspected revision the III import registry ends in 2927. I neither registered a new root nor started or certified a shared project build. The later handoff's build reports are separate evidence. The additional [source check at b3549811](https://github.com/edwinboston1-svg/III/commit/b3549811fb18d1787a2c5086aa739b045a7442e6) found new work on signed bands, two physical cuts and the collar matrix. Their short-history, transfer-level and stopped-collar tests have different conditionings. I found no estimate there of the one-origin projection or (231) on the full word. The source pins and test logs are listed in the review bundle.

The residual in §9.1 remains at the physical rate. Neither the bare moving-threshold estimate nor the finite-depth exchange gives the least-chain contraction and savings at every scale, the form recursion with invariant sharpness, or the full LevelBounds data. The two heads alone would not supply the full field construction, tightness and nontrivial continuum Schwinger functions, Osterwalder–Schrader hypotheses and reconstruction, or a spectral estimate for the physical transfer semigroup. No continuum gap follows from these results.
