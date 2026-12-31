# Signed Wilson shells, the nonlinear remainder and a test of premature conditioning

27 December 2026. Local supplement to [the ordinary cell paper](https://chatgpt.com/library?file_id=libfile_fde3_f-1fe6e5ad5620819182a8168656d0fd19_78ed59bab5b08191b94c49438ccfef53&account_id=personal), denoted by O, and [the projected heads paper](https://chatgpt.com/library?file_id=libfile_fde3_f-c19b82a2e1408191a2ae5a6b4baf9e8c_78ed59bab5b08191b94c49438ccfef53&account_id=personal), denoted by P. Equations numbered with O or P refer to those papers. The law throughout is the interacting finite-volume law. The analytic estimates here are paper proofs.

## Results and boundary of the argument

1. In O (15m) the entire second nonlinear term, as well as the terminal product, has exponentially small **conditional mean** at physical radius. On an axial tree the cost is a polynomial times $\exp(-c r/\beta)$. The analogous assertion includes the differentiated magnetic slot for both heads. The proof uses a signed conditional averaging of rotations. It does not estimate the absolute value inside the conditional.
2. A choice of common paths gives a second exact reduction on **every** dyadic radius still required by O (16). The only remaining term can be supported on a cube of side $O((\beta\log r)^{1/4})$ inside the actual ball of radius $r$. The exterior is kept at $r$. The contact on F112 is retained. No decay of that short-support term is inferred from the size of its support.
3. There is a finite-volume obstruction for the **combined** nonlinear observable on the original axial trees. On the interval up to the physical endpoint, a signed, gauge-invariant event of conditional mass exactly one half in an intermediate annulus detects at least $c/(\beta r)$ at fixed inner distance. The same detection estimate can be tested against any prescribed exterior class of the masses in §5. The coefficient and the entire sign arise after summing the current, with the same Wilson normalizer. This rules out an absolute martingale or local-divergence proof which has already taken the norm at that stage. It does not refute the last exterior projection. The witness has zero bias at that last projection.
4. At the physical endpoint a spanning tree and a growing family of long cycles leave only unit-plaquette closures. Each remaining row reduces to $O_\delta(\log^3 r)$ actual conditional plaquette moments. Equation (38) gives the unproved estimate on those moments.
5. The missing signed estimate is given as an exterior-event test and as an equivalent nonnegative budget for the genuine shell martingale, with its outer endpoint included. A separate calculation at the source corner shows why the ordinary centering cannot be used as a small conditional mean under the full positive tilt. This is distinct from the normalized, signed likelihood test.

## 1. Law, geometry and targets

Use probability Haar on positive links, $U_f$ the increasing oriented face, $h_f=\operatorname{Re}_{\mathbb H}U_f$, $D_f=2-2h_f$ and
$$
 W(dU)=Z^{-1}\exp(2\beta\sum_f h_f)\,dU .
$$
Let $P$ denote its expectation. All conditionals below have this density divided by its integral in the variables left free. Terms constant on the fiber cancel. Write $\mathcal E_s$ for links with positive base at periodic sup distance $>s$ from the center and $Q_s$ for the corresponding conditional expectation. Write $\Pi_s=Q_s-P$ and $\mathcal A_s=s^{-1}\sum_{j<s}\Pi_{s+j}$. In particular $Q_s$ does not freeze all links with an endpoint outside the ball. A face touching the free set has its other bases no farther than $s+1$. Thus a local prediction is a function of the one exterior layer.

Use the schedule of P §1 with $a_m=\ell/(2^m M)$, $N=2^{1+K(m)+m}M$, $K(m)\ge m$ in the growing-box regime and the actual two-loop $\beta$. At fixed physical separation $\delta>0$, $R=\lfloor\delta/(16a_m)\rfloor$ and $\beta=(11/(6\pi^2))\log R+O_\delta(1+\log\log R)$ in the SU(2) normalization. The estimates need $4\mid N$, $\beta\ge2$, $\beta\le N$ and $N>8r+8$ for the lifted local calculations. All hold eventually uniformly for
$$
              \sqrt\beta/\log\beta < r\le\delta_{\rm uv}/(16a_m). \tag{1}
$$
At the physical endpoint take any fixed positive separation within this bound. Integer roundings below can be absorbed by a numerical lower threshold on $r$. Use the unique local lift when crossing the periodic seam. In global layers at the antipode use periodic distance and count each positive link once.

The scalar field $C$ is the average of the 24 half-traces of the unit four-cube. Its required fixed-order bound is [root 2489, lines 228–244](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/LEAN/aperanton/Aperanton/EndTheoremsOfSU2WithTheAnnulusMomentsTheTwoPointStepsAndEachFourPointForm4D.lean). One $C_{\rm ann}\ge1$ and $0<\delta_{\rm uv}\le1$ precede every integer $p\ge2$. For each $p$ there must be a finite prefactor $C_{\rm span}(p)$ and an onset after which
$$
 P|\mathcal A_r C|^p\le (4C_{\rm ann})^p p!\,r^{-4p}
                  + C_{\rm span}(p)e^{-\kappa_{\rm BanachUV}r}
$$
for **all** integral radii from 1 to the upper endpoint of (1). The earlier polynomial interval is treated in O §5. No argument here assumes the remainder in O (2) decays at fixed $\beta$ as $r$ increases.

The two other fields are $E_j=8 F_{01}(0)\cdot(F_j(\hat0)-F_j(0))$ for $j=12,23$, where $F$ is the imaginary face transported to the root of a common tree whose first time step is the original link. The raw fields use $E_j-P E_j$, $|E_j|\le16$. The older wired exponent is **five**. Below write $d_X=4$ for the cell and $d_X=5$ for a wired head. A norm estimate at power four for a head can also be tested by substituting four. It is weaker than the fifth-power estimate. Fixed-order statements for either exponent do not imply the full joint tower test. The ordinary mixed curvature products $8F_i\cdot F_j$ use exponent four.

### Wilson inputs for the estimates

From P (5)–(6), used only under $W$, for distinct faces $\mathcal P$,
$$
 P e^{(\beta/48)\sum_{\mathcal P}D_f}\le
    e^{(8+6\log50)|\mathcal P|/6}.
$$
The transported cut current with normalized deterministic weights and paths in a single lower slice obeys $P(\beta J_{\rm cut}^2)^k\le2e^{50}(2e^2)^k k!$ under $16k(\sum |w_e|\ell_e)^2\le\beta$. See [1690](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean) and [1713](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/LEAN/aperanton/Aperanton/ExponentialMomentsOfTransportedWilsonCurrents4D.lean). The moment hypothesis on a cut will only be used on the short scale in §4. No conditional version of either input is assumed.

## 2. Exact contractions in the nonlinear observable

In the lifted chart let $g_x$ be the path from the root to $x$, $F_i(x)=\operatorname{Im}(g_x U_{x,i}g_x^{-1})$ for plane $i$, and use the Haar-preserving generator $D_{e,a}$ at link $e$ of base $x$ given by left multiplication with generator $\operatorname{Ad}_{g_x^{-1}}a$. If $e$ occurs on the path to $x$ it is the last inverse step, so the motion is right multiplication with generator fixed in that link. Any frame derivative in the root coordinates is zero or a commutator with $\pm a$. Define $D_{e,a}\sum_f2h_f=-2a\cdot J_e$. Thus for a test $H$ and free $e$,
$$
 Q_s[(a\cdot J_e)H]=(2\beta)^{-1} Q_s[D_{e,a}H]. \tag{2}
$$
The sign is positive. The same identity holds for the full $P$. We specify the additional term in a changed density in §7.

Use the forward exterior derivative $d$, counting adjoint $d^*$, $\Delta=dd^*+d^*d$, and Green function $G$ of $\Delta$ on $\mathbb Z^4$ with symbol $1/\lambda(\theta)$, $\lambda=2\sum(1-\cos\theta_i)$. Take $H_b=\xi(\cdot/b)G$ with a fixed smooth radial cutoff equal to one on the unit ball and zero outside radius two, $\phi_b=\delta_0-\Delta H_b$. Superscript $x$ on these kernels denotes translation. From O §6.3, $\phi_b$ lives in $[b-1,2b+1]$ in Euclidean distance with size $Cb^{-4}$ and first difference $Cb^{-5}$. Put
$$
 \begin{aligned}
 B^x_{i,b}&=\langle\phi_b^x e_i,F\rangle,\qquad L^x_{i,b}=d^*(H_b^x e_i),\\
 N^x_{i,b}&=\langle d(H_b^x e_i),dF\rangle+
               \langle L^x_{i,b},d^*F-J\rangle,\\
 F_i(x)&=B^x_{i,b}+N^x_{i,b}+\langle L^x_{i,b},J\rangle .
 \end{aligned} \tag{3}
$$
Thus both the framed Bianchi defect and the Wilson-equation transport defect are present. The last identity follows by summation by parts. The bound $|L^x_{i,b}(e)|\le C(1+|\operatorname{base}(e)-x|)^{-3}$ gives $\|L^x_{i,b}\|_1\le Cb$.

Set $b=\lfloor r/8\rfloor,\ a_0=\lfloor b/8\rfloor$ and omit the superscript for center zero. The first slot has scale $b$, the second $a_0$. For a cell translate the construction to each face base. Require the tree to follow each needed one-step path there, and for the heads to go to $\hat0+\hat l$ via $\hat0$ for spatial $l$. There is no need to take the same order for distinct pairs of slots. Within each pair the frame must be common.

For a plane $j$ at $x=0$ or $\hat0$ write $d_{ij}(x)=\langle L_{i,b},d^*(\delta_x e_j)\rangle$. Direct substitution in (2) gives, under $P$ or $Q_r$,
$$
 F_i(0)\cdot F_j(x)\ \equiv\
 B_{i,b}\cdot B^x_{j,a_0}
 + N_{i,b}\cdot F_j(x)+ B_{i,b}\cdot N^x_{j,a_0}
 +\frac{3}{2\beta}d_{ij}(x) h_j(x). \tag{4}
$$
Here equivalence means equality of integrals. In the outer change a derivative of the sharp companion contributes $b_{fe} h_f$ on each color diagonal where $b_{fe}$ is signed edge incidence. The generator passes to the start or end of the face word by the short path rule. In the inner change no directly differentiated edge meets the outer face. Frame commutators have zero diagonal in both. For $i=j$ at the root, $d_{ii}(0)=\Delta H_b(0)/2=1/2$. Thus the contact on a square is $3h_i/(4\beta)$. Using $|F_i|^2=2-2h_i-D_i^2/4$ would place $2+3/(4\beta)$ on the left of the scalar equation.

For the heads let $\partial$ on a companion mean its value at $\hat0$ minus that at 0. Use $i=01$. The exact terminal and remaining terms are
$$
 \begin{aligned}
 T_j&=8 B_{01,b}\cdot\partial B_{j,a_0},\\
 V_j&=8[N_{01,b}\cdot\partial F_j+B_{01,b}\cdot\partial N_{j,a_0}]
             +\frac{12}{\beta}\partial(d_{01,j}h_j).
 \end{aligned} \tag{5}
$$
The kernel in $\partial B$ is a **difference of translates**, with one further inverse power and absolute sum $C/a_0$. For F123 both $d$'s vanish. For F112, $d_{01,12}(y)=H_b(y-\hat0)-H_b(y)-H_b(y+\hat2-\hat0)+H_b(y+\hat2)$, so $d_{01,12}(0)=-d_{01,12}(\hat0)<0$. Indeed the value at zero is minus the integral of $(1-\cos\theta_0)(1-\cos\theta_2)/\lambda$ against normalized frequency volume. This contact contains the sum of the neighboring half-traces. It is kept with the nonlinear terms throughout.

For the cell use $\Lambda=4\beta$, $w(u)=\sqrt{1-u^2}$, $c_\Lambda$ the mean in the auxiliary one-dimensional weight $w(u)e^{\Lambda u}$ on $[-1,1]$, and the functions
$$
 g(u)=\Lambda\frac{\int_{-1}^u(v-c_\Lambda)w(v)e^{\Lambda v}\,dv}
                        {(1-u^2)^{3/2}e^{\Lambda u}},\qquad
 k(u)=\Lambda\int_{-1}^u e^{-\Lambda(u-v)}g(v)\,dv .
$$
These smooth functions from O (15j) solve
$(1-u^2)(g+g'/\Lambda)-3ug/\Lambda=u-c_\Lambda$ and $k+k'/\Lambda=g$.
With $F=F_i(0),h=h_i(0)$, write
$$
 \begin{aligned}
 T_C&=\operatorname{av}_{24} k(h) B_{i,b}\cdot B_{i,a_0},\\
 V_C&=\operatorname{av}_{24}
       [g(h)N_{i,b}\cdot F+k(h)B_{i,b}\cdot N_{i,a_0}].
 \end{aligned} \tag{6}
$$
This is precisely O (15m). The outer test $F g(h)$ yields the contact $[3h g(h)-(1-h^2)g'(h)]/\Lambda$. The inner test $B_{i,b}k(h)$ yields $-B_{i,b}\cdot F k'(h)/\Lambda$. These signs use $D_{e,a}h=-b_{fe}a\cdot F$ on the sharp face. Subtracting both contacts by the two scalar equations proves
$$
        \Pi_s X=\Pi_s(T_X+V_X)\qquad(s\ge r,\ X=C,E_{12},E_{23}). \tag{7}
$$
The uncentered identity includes $c_\Lambda$ for the cell. O (15l) gives $|g|+|k|\le C\beta$ everywhere and a numerical bound on the positive half. These equations do not replace the distribution of a face by the auxiliary one-dimensional weight.


## 3. Signed conditional elimination of long transports

**Lemma.** Suppose a path rotation occurs linearly in a summand and has $m$ distinct intervening links, each used once there, absent from all its other factors. These links are free and outside any extra likelihood or observation in the conditional density. There is a subset of at least $m/19$ of them sharing no action face. Conditionally on all other links, the expectation of the summand is bounded by its deterministic product bound times $\exp(-c_0m/(19\beta))$, with $c_0=10^{-5}$ sufficient.

Each link conflicts with at most $6\cdot3$ others. Given the complement, the selected links have independent densities proportional to $\exp(2\beta v\cdot U)$, $|v|\le6$, **with the actual staples fixed**. Rotate the pole by quaternion multiplication. The remaining mean adjoint matrix is scalar by conjugation invariance, with scalar $(4E u^2-1)/3$ for the scalar coordinate $u$. Its lower bound is $-1/3$. For $\tau=2\beta|v|\le1$, $E(1-u^2)\ge e^{-2}3/4$ by comparison with Haar. For $\tau\ge1$, remove $e^\tau$ and write $x=1-u$. The normalizing integral is at most $2\tau^{-3/2}$ by $\sqrt{1-u^2}\le\sqrt{2x}$. On $[1/(2\tau),1/\tau]$ the numerator for $1-u^2$ is at least $e^{-1}(2\tau)^{-5/2}$ after integration. Since $\tau\le12\beta$, the operator norm is at most $1-c_0/\beta$. Inversion transposes this matrix. Integrate the selected matrices in their actual order with the fixed rotations interleaved. This proves the lemma, including under an arbitrary exterior pin. It is essential here that a rotation through a selected link has no second occurrence in the rest of that summand.

**Axial consequence.** Use coordinate paths in a fixed order from each root. On the outer shell the path has at least $b-1$ steps in taxicab distance. All paths to faces or current bases in the inner change stay within taxicab distance $4a_0+O(1)$, because the dimension is four and the inner support has Euclidean radius $2a_0+O(1)$. In (3) use $N^x=F(x)-B^x-\langle L^x,J\rangle$ to check this also for all constituent paths of $N^x$. At least $b/4$ outer edges are free of these factors and the terminal face for large $b$. The lemma and the coefficient sums prove, uniformly over all pins at $s\ge r$,
$$
 \begin{split}
 |Q_s T_X|&\le C(1+\beta)e^{-c b/\beta},\\
 |Q_s V_X^{\rm inner}|&\le C(1+\beta)(1+b)e^{-c b/\beta},
 \qquad c=c_0/100 .
 \end{split} \tag{8}
$$
Here $V^{\rm inner}$ is the full second product containing $B_{i,b}$ in (5) or (6). For a head the first bound has the additional $1/a_0$ from the differenced kernel. The original joint terminal estimate O (15e) applies with the fifth power for the differentiated kernels under its scale and support hypotheses. In fact at fixed physical separation (8) also suffices for the projected terminal at every fixed polynomial normalization. The same estimates hold for $P$, hence with a factor two for $\Pi_s$. The decay in (8) is effective when $b/\beta$ dominates the required logarithms. There is no claim of a rate $e^{-\gamma r}$ in (8).

**A shorter support for all of (1).** We now change the tree for an alternative representation of the same projected site. This does not change the law, core, radius or conditioning. Denote the first terms in (5)–(6), including the F112 contact, by
$$
 \begin{aligned}
 W_j(L)&=8 N_{01,L}\cdot\partial F_j+
             (12/\beta)\partial(d_{01,j}h_j),\\
 W_C(L)&=\operatorname{av}_{24} g(h)N_{i,L}\cdot F .
 \end{aligned} \tag{9}
$$
The $W_X(L)$ are observables, distinct from the probability $W$. A single outer application of (2) proves (7) with $W_X(L)$ and a terminal consisting of $8B_{01,L}\cdot\partial F_j$ or $\operatorname{av}_{24}g(h)B_{i,L}\cdot F$. The latter identity follows from the **first** scalar equation. The full two-shell version still has (5)–(6) with $b=L$ and $a_0=\lfloor L/8\rfloor$. Both versions cost the same projected error below.

Here is an explicit tree. In the inner sup cube through $\lfloor 3L/10\rfloor$ use the ordinary coordinate tree with the required short paths. Leave its positive time axis and continue straight to $t=\lfloor L/3\rfloor$. Beginning there, use a simple path through every vertex of a four-cube of side $h=2\lfloor L/128\rfloor$ in vertex count, one corner on the time axis and all offsets nonnegative. Traverse the spatial slices successively in increasing time, using a serpentine Hamiltonian path on each three-cube, reversed on alternate slices. Such a path is obtained recursively from a straight interval by reversing the order in alternate layers. It starts at the spatial origin and the last slice ends there since $h$ is even. Continue on the time axis to sup radius $\lceil 9L/20\rceil$. Attach a spanning tree of the sup annulus from this radius to $2L+4$ at this endpoint. The annulus is connected by walking outwards along a maximal signed coordinate and then along the outer cube surface. All outer shell bases are there since their sup radius is at least $(L-1)/2$. The inner shell and its neighbors are in the initial cube. Finish by adjoining any remaining vertices one edge at a time without cycles. For large $L$ none of the detour edges occur in any outer face or inner term. The short incidence calculation giving (4) still holds. Paths can be long in this argument because no moderate cut estimate is used on them.

There are at least $c_1' L^4$ unique edges in this detour, with $c_1'=1/(2\cdot128^4)$ sufficient for $L\ge256$. By the lemma the two bounds in (8) hold with $b=L$ and exponential $\exp(-c_2 L^4/\beta)$, $c_2=c_0 c_1'/19$. Take, for example,
$$
 L=\left\lceil (40\beta\log r/c_2)^{1/4}\right\rceil . \tag{10}
$$
Uniformly on (1), $2L+8<r$ eventually since $r^4/(\beta\log r)\to\infty$ already at the lower endpoint. Also $\beta\le r^3$ eventually. The consequences, including the subtraction of the mean, are
$$
 \sup_{s\ge r}\|\Pi_s(X-W_X(L))\|_\infty\le r^{-20}. \tag{11}
$$
Here and below a numerical multiple smaller than $Cr^{-30}$ is absorbed in the onset. At the physical endpoint $L=O_\delta(\sqrt\beta)$. This is a locality statement **inside the original conditional integral**. A norm of the remaining observable at radius $L$ is not the estimate sought. At $r\ge C\beta\log r$ with a sufficiently large numerical $C$, (8) and (11) also give
$\|\Pi_r(V_X-W_X(L))\|_\infty\le2r^{-20}$
for the original axial $V_X$. On the rest of (1), (11) applies to the actual site without making that comparison to the axial $V_X$. The large constants in (10) are immaterial to the order of the quantifiers.

The alternative representation admits the same terminal fifth-power smoothing. For a physical tuple one can keep the original axial representation (5), where the kernel derivative gives $r^{-1}$ in the absolute weight sum. If (10) is used, it is the **projected** terminal and second term which are made small by the detour. Before projection the shorter kernel has only the factor $1/L$.

## 4. An inner signal, tested under the actual exterior event

The next two sections prove an obstruction for the original combined $V_X$ in (5)–(6). The obstruction is to taking a norm before finishing the histories. It uses actual exterior events and an additional explicitly identified observation. We give the leading constants because zero mean of a factor by gauge invariance alone would predict the wrong answer here.

Fix the target plane 01 at the zero corner of the cell, and use tree order $0,1,2,3$ for it and the heads. For the other 23 faces in (6) use $2,0,1,3$ translated to their bases. All these choices are permitted in O (15m) because each square has its own common tree. They leave the sharp site unchanged. The application to the heads uses only their one time-first tree. Take an event $B\in\mathcal E_r$, $b_B=P(B)\ge e^{-\beta^{1/50}}$. Set $v$ an integer with $2\le v\le\beta^{1/20}$, $z=v\hat0$. Write $Z=F_{01}(z)$ for the cell and $Z=F_j(z)$ for a head, in the time-first tree. Define
$$
 A_C=g(h_{01}(0)) F_{01}(0),\qquad
 A_j=\partial F_j,\qquad
 D(v)=\sum_{i=1,2}(2G(z)-G(z+\hat i)-G(z-\hat i)).
$$
Then for $q=\max(1,\log(1/b_B))$, uniformly in the stated ranges,
$$
 \begin{aligned}
 P[1_B A_C\cdot Z]&=\frac{3 b_B}{4\beta}D(v)+O(b_B\beta^{-127/100}),\\
 P[1_B A_j\cdot Z]&=\frac{3 b_B}{2\beta}[D(v-1)-D(v)]+O(b_B\beta^{-127/100}). \tag{12}
 \end{aligned}
$$
These statements concern transported two-point readings at $v$. They provide a probe of the physical annulus in §5.

**Proof.** Put $t=(q/\beta)^{1/2}$, $m=\lfloor\beta^{1/10}\rfloor$. Under the unconditioned probability all fixed multiples of $q$ give $\|U_f-1\|\le Ct$ in the corresponding moment norms by the distinct-face bound. In a coordinate tree at distance $O(m)$ each framed link differs from identity by $O(mt)$ in those norms. Indeed stripping the coordinates after its direction by unit-square recurrences expresses it as at most three straight strips with $O(m)$ unit faces. Telescoping products of unit quaternions gives this estimate. Therefore $d^*F-J$ costs $Cmt^2$ by changing each adjacent transport in the current. For $dF$ compare the paths $ijk$ to $kji$ by the two sequences of three adjacent swaps. The two products of conjugated plaquettes agree. Their linear imaginary difference is the signed cube boundary. The product errors are $O(t^2)$ and the bounded prefix transports change a face by $O(mt^2)$. This proves $\|N_{i,m}\|_{2q}\le C m^2 t^2$, also for the translated root and the smaller shell.

For a shell kernel on scale comparable with $m$, use one cut per normal slice and transport from a single anchor there. Coefficients have size $Cm^{-4}$ on at most $Cm^3$ faces, thus Euclidean norm $Cm^{-5/2}$ per slice. Normalizing the nonzero array, the squared length budget is $Cm^5$ by Cauchy–Schwarz and $O(m)$ paths. The required $16k C m^5\le\beta$ holds eventually even with $k$ a fixed multiple of $q$ rounded upwards. The three cut coordinates and P (6) give $Ctm^{-3/2}$ after summing over slices. To return to the original frame, the word of length $O(m)$ in framed links costs $O(m^2 t)$ and is multiplied by a face of cost $O(t)$. Thus the full bound is $C(tm^{-3/2}+m^2t^2)\le Ctm^{-3/2}$ since $tm^{7/2}\le C$. Use a fixed larger multiple of $q$ before applying Hölder to products. These estimates use the ordinary law before the factor $1_B$.

Apply (4) first at 0 or $\hat0$ with scale $m$, the other slot at $z$ with scale $\lfloor m/8\rfloor$. The two shells are disjoint eventually. In the time-first tree a path to an opposite edge at $z$ is the path to $z$ followed by its spatial step, or one more time step. Thus the diagonal derivative is exact there as well. $1_B$ is fixed in the differentiations. The errors after replacing $h(z)$ by 1 and retaining only the direct contact are bounded by
$$
 C e b_B (t^3 m^2+t^2 m^{-3}+t^4)
 \le C' b_B\beta^{-127/100}
$$
using $P[1_B |Y|]\le e b_B\|Y\|_q$. Here $t\le\beta^{-49/100}$. The contact for plane 01 equals $-D(v)$ before the factor $3/(2\beta)$, and for either spatial plane it equals $D(v)$, since $\Delta G(z)=0$ and the three spatial second differences agree. At the translated root replace $v$ by $v-1$.

For the scalar weight, $g(u)=-1/2+O(1-u+1/\Lambda)$ on $u\ge0$. To verify it, the auxiliary moments of $(1-u)^l$ are $O(\Lambda^{-l})$ for $l=1,2$ by $x=1-u$ and the normalization estimate in §3. Integrating the derivative of $(1-u^2)^{3/2}e^{\Lambda u}$ gives $\Lambda E(1-u^2)=3c_\Lambda$, hence $1-c_\Lambda=3/(2\Lambda)+O(\Lambda^{-2})$. The first differential operator of §2 applied to $g+1/2$ has right side
$-(1-u)^2/2+3(1-u)/(2\Lambda)+1-c_\Lambda-3/(2\Lambda)$.
In the integral formula for this solution use $d=1-u\ge1/\Lambda$ and dominate the numerator after removing $e^{\Lambda u}$ and before multiplying by $\Lambda$ by $C\int_0^\infty(d+z)^{5/2}e^{-\Lambda z}dz\le C d^{5/2}/\Lambda$. For $d<1/\Lambda$ use the negative integral up to 1, of size at most $C d^{3/2}/\Lambda^2$. This proves the claim. On the negative half $|g|\le C\beta$, and $P(h<0)\le\exp((8+6\log50)/6-\beta/24)$. The correction to the scalar product in (12) therefore costs $O(b_B t^4)$. This proves (12).

**Nonvanishing and signs.** For spatial frequency $k$, set $\omega^2=2\sum_{j=1}^3(1-\cos k_j)$, $\cosh\alpha=1+\omega^2/2$. Summation of the geometric Fourier series in the time frequency gives
$$
 D(v)=\frac13\int_{[-\pi,\pi]^3}
           \frac{\omega^2 e^{-v\alpha}}{\sinh\alpha}\,\frac{dk}{(2\pi)^3}.
$$
The difference in (12) inserts $e^\alpha-1$. Both integrals are strictly positive. By scaling $k=u/v$, $\alpha\asymp|k|$ and dominated convergence, $v^4 D(v)\to1/\pi^2$ and $v^5(D(v-1)-D(v))\to4/\pi^2$. The radial integrals are $\Gamma(4)/(6\pi^2)$ and $\Gamma(5)/(6\pi^2)$. In particular
$$
 c_D=\inf_{v\in\mathbb N,\,v\ge2}
  \min\{(3/4)v^4D(v),(3/2)v^5[D(v-1)-D(v)]\}>0 .
$$
The signal in (12) is at least $(c_D/2)b_B/(\beta v^{d_X})$ eventually, since $1+5/20<127/100$. This argument does not assert an asymptotic at physical separation.


## 5. A signed obstruction at the actual physical radii

**Theorem.** Take the axial choices of §4, and (1), including its physical endpoint. Put $w_r=\max(1,\beta/r)$ and $h_*=1$ for a head, $h_*=2$ for the cell. There are numerical $c_*,c_*'>0$ and a uniform onset such that for each $X$, $v$ and $B$ as in (12), there is a gauge-invariant event $A$ measurable in $\mathcal E_{v-1}$ with
$$
 Q_r 1_A=1/2,\qquad
 P[1_B(1_A-1/2)V_X]\ \ge\
 \frac{c_* b_B}{\beta r\,v^{d_X} w_r^{h_*}(1+\log v+\log(1/b_B)+\log w_r)}. \tag{13}
$$
The same inequality with the opposite sign follows by taking the complementary event. All estimates work on one schedule onset for both heads and signs. Before reducing to an event there is also the norm lower bound
$$
 \|1_B (Q_{v-1}-Q_r)V_X\|_2
       \ge \frac{c_*'\sqrt{b_B}}{\beta r\,v^{d_X}w_r^{h_*/2}\sqrt q}. \tag{14}
$$
For example take $v=2$ and any prescribed exterior half-mass class. Such classes exist on the very layer in §1, by a median of a tangential plaquette trace with continuous positive marginal on its open range. At physical separation both orders on the right are $1/(\beta r)$ for these parameters. The sign of the full contact has not been replaced by a favorable sign. It will have zero contribution to this witness.

### 5.1 Geometry and the exact single-link score

Choose sites in the box
$$
  r/24\le y_0,y_2,y_3\le r/22,\qquad 0\le y_1\le r/100
$$
on a grid of spacing six. There are $m\ge c_{\rm box} r^4$ sites for large $r$, for example $c_{\rm box}=4000^{-4}$. Let $e=(y,1)$ be their positive links. Their stars are disjoint. They are outside the inner kernel and strictly inside the inner boundary of the outer shell, since $2a_0+4<|y|_2<b-4$, including the fixed corner offsets. Each selected link is absent from **every tree** used in §4. The last axis is 3 and a step along axis 1 has last coordinate equal to the root's. These links are absent from the two terminal products and the sharp and contact words. The only dependence of $V_X$ on them is through $-\langle L_{i,b},J\rangle$ in its first nonlinear term. This follows from (3), so it accounts for the entire combination of $dF$ and $d^*F-J$, even though neither term was dropped. A current is a sum over faces, each containing at most one selected link. Thus, conditional on the unselected links $\mathcal H$,
$$
              V_X=V_0+\sum_e V_e(U_e). \tag{15}
$$
All coefficients depend on the same frozen data. One may choose $V_e$ to consist of the terms from all faces containing $e$, including all color currents of those faces.

Let $\Gamma_{ze}$ be the suffix of the target tree path to $y$, beginning at $z=v\hat0$, and set
$$
   a_e=\operatorname{Ad}_{\Gamma_{ze}^{-1}}\operatorname{Im}U_{z,j_*},
  \qquad J_e^0=\operatorname{Ad}_{g_y^{-1}}J_e,\qquad
   S_e=2\beta a_e\cdot J_e^0 ,
$$
where $j_*=01$ for the cell and $j_*=j$ for a head. The axis is frozen, $\operatorname{Ad}_{g_y}a_e=Z$, and the suffix stays outside the ball of radius $v-1$. These are physical covariant link variables. Scores $S_e$ are gauge invariant and use no unobserved prefix of the path from 0 to $z$. At fixed $\mathcal H$ the selected links have independent **normalized** six-staple laws. Write $\partial_e$ for the raw left derivative with generator $a_e$. Haar integration and the sign of the Wilson action give
$$
 E[S_e\mid\mathcal H]=0,\quad
 P[1_B V_X S_e]=P[1_B\partial_e V_X],\qquad
 E[S_e^2\mid\mathcal H]\le12\beta |a_e|^2 . \tag{16}
$$
For the last inequality apply the same identity to $S_e$. It is the negative second derivative of the conditional log density in expectation, bounded by the six full traces. The actual conditional partition is fixed when differentiating in the link. These identities hold on every complementary configuration. The $S_e$ are conditionally independent, but the $V_e$ and $S_e$ on one star are strongly dependent.

### 5.2 Which currents survive

On the target plane $i=01$ write $L_\nu(y)=L_{01,b}(y,\nu)$. Define
$$
 \ell(y)=6L_1(y)-L_0(y)-L_1(y+\hat3)-L_1(y-\hat3).
$$
For $\alpha_C=1/24,\ \alpha_{E_j}=8$ we claim
$$
 P[1_B\partial_e V_X]=-\alpha_X\,\ell(y)P[1_B A_X\cdot Z]
     + O\left(b_B r^{-3}\big(t^3+\beta e^{-c_3 r/\beta}\big)\right). \tag{17}
$$
For this formula using exponential damping take $r\ge K_0\beta\log\beta$ with a sufficiently large numerical $K_0$. The extension below handles the shorter interval. The coefficient $\ell(y)$ can be checked before any asymptotics.

Each positive face through a link $e'$ contributes its imaginary part read at the positive base of $e'$ with sign $b_{fe'}$, then rotated into the tree. The derivative in $e$ moves a generator to the beginning or the end at its own positive base with sign $b_{fe}$. At the same base the linear term is $b_{fe'} b_{fe}Z$, up to an error bounded by $C|Z|\,|U_f-1|$ by quaternion multiplication. The six diagonal occurrences at $e'=e$ all have positive sign. Each other outgoing direction at $y$ shares one face of opposite incidence. Of these only direction 0 has a nonzero coefficient in $L_{01,b}$. For the opposite parallel links at $y\pm\hat3$ the connecting link in direction 3 is the tree step. In the framed plaquette it is identity, so moving the insertion to that endpoint again has error at most $C|Z|\,|U_f-1|$, with negative incidence product. The other possible link in direction 3 has zero coefficient. These are precisely the four groups in $\ell$. The sum of their errors in (17) uses P (5), $|L|\le Cr^{-3}$ and Hölder with $1_B$. For the factor $g(h)$ its $L^{4q}$ norm is bounded as in §4.

For all other target contributions the paths to the bases of $e'$ end on a distinct parallel last run. A subinterval of length at least $r/100$ of the last run to $y$, away from the terminal plaquettes, appears once in the axis and nowhere else in that summand. For the other 23 cell contributions use instead the time axis of the suffix at times between $r/100$ and $r/40$. Their axis-2-first paths have already changed coordinate 2 to near $y_2$ before running in time. Thus the lemma of §3 bounds each remaining expectation by $C b_B\beta r^{-3}\exp(-c_3 r/\beta)$ for an absolute $c_3>0$, for example $c_0/4000$. It is valid with $B$ fixed. These are signed conditional bounds. Every directly differentiated current is within one face of the chosen edge. No derivative of a terminal or inner frame is being estimated this way.

The radial cutoff is one here, and $L_1(y)=G(y-\hat0)-G(y)$, $L_0(y)=G(y)-G(y-\hat1)$. Uniformly on this box,
$$
      \ell(y)=\frac{4y_0+y_1}{2\pi^2 |y|^4}+O(r^{-4})\ge c_L r^{-3}. \tag{18}
$$
For instance $c_L=1/(30\pi^2)$ suffices eventually. For the Green gradient, replace $(1-e^{i\theta_l})/\lambda(\theta)$ near zero by $-i\theta_l e^{-|\theta|^2}/|\theta|^2$. The difference has order-$a$ derivatives $O_a(|\theta|^{-a})$, whence the annular integration by parts of O §6.3 gives $O(|y|^{-4})$. Smooth parts and a smooth cutoff of the Gaussian away from zero cost arbitrary inverse powers. The continuum inverse of $e^{-|\theta|^2}/|\theta|^2$ equals $\int_1^\infty (4\pi t)^{-2}e^{-|y|^2/(4t)}dt=(1-e^{-|y|^2/4})/(4\pi^2|y|^2)$. Differentiation proves (18).

It follows from (12), (16)–(18) that for $r\ge K_0\beta\log\beta$,
$$
         -P[1_B V_X S_e]\ge
              c_4 b_B\, r^{-3}/(\beta v^{d_X}),\qquad
 c_4=\frac{\min_X\alpha_X\,c_L c_D}{4}. \tag{19}
$$
One may take $K_0=10/c_3$. Indeed $t^3\le\beta^{-147/100}$ and the leading order is at least a constant times $\beta^{-5/4}$. The proof through (19) is for these radii, which include all fixed physical endpoints.


### 5.3 A signed filter that works even when the paths are shorter

The following refinement gives (19) throughout (1), with a modified test. It also avoids charging any error for confusing distinct axes of the same field. Write $w_r=\max(1,\beta/r)$. For the target time suffix choose the straight time segment at coordinates between $r/100$ and $r/40$, rounding inwards. For each target link also choose that interval on its last 3-run. Use the latter alone for the heads and both for the cell. Let $h_*=1$ for a head, $h_*=2$ for the cell. Within each segment all the parallel links are conditionally independent given the other links because a plaquette cannot contain two collinear links in that direction. The segments for a given test are far apart. They also stay a distance growing with $r$ from all selected stars, the near test and the seam.

Call the adjoint matrix product in the forward path direction on one such segment $R_0$ and let $M$ be its conditional mean given all links outside the chosen segments. Each factor has mean a scalar times a rotation by the argument in §3. Consequently $MM^\top=\rho^2 I$ with
$\rho\le(1-c_0/\beta)^{r/100}$. Set
$$
        D=1-\rho^2,\qquad \widetilde R=(R_0-M)/D .
$$
One can take $D\ge d_0/w_r$ with $d_0=(1-e^{-1})c_0/50$, by $1-e^{-x}\ge(1-e^{-1})\min(x,1)$. The matrices $M,D$ use only the actual complementary staples, with all their individual normalizers. In the **test axis only** replace the inverse rotations $R_0^\top$ by $\widetilde R^\top$. Denote the axis and score by $\widetilde a_e,\widetilde S_e$. They still use only links exterior to radius $v-1$, and the axis and its conditional normalization are independent of the selected variables given $\mathcal H$. The construction is covariant at both ends of each segment, since a gauge transformation changes the conditional distribution by endpoint translations. In particular the resulting score is gauge invariant. The conditional law used in this replacement concerns one test at a time. No independence of all the segments belonging to different tests is needed.

For frozen real matrices $A$ the averaging operator
$$
 E[R_0 A\widetilde R^\top\mid{\rm complement}]
    =D^{-1}E[(R_0-M)A(R_0-M)^\top\mid{\rm complement}]
$$
fixes the identity and is a contraction in operator norm. For unit vectors on the left and right apply Cauchy–Schwarz and $E[(R_0-M)(R_0-M)^\top]=DI$. An unmatched occurrence of $\widetilde R$ has zero mean. These statements also hold successively through both segments, with fixed orthogonal conjugations between them. The two segment means do not depend on one another's links. This proves the following points in the derivative calculation.

* When the other frame does not have the same transverse endpoint, the modified last segment has no mate. When it belongs to a different cell tree, the modified time segment has no mate. Those terms vanish **exactly**.
* When the frame does have both matching paths, a leading incidence is a scalar times the identity between the two paths and is unchanged. A direct error is a matrix of norm at most $C |U_f-1|$ between the paths, possibly conjugated by the short end steps. The averaging contraction just proved bounds its norm by the same size. The factor $|Z|$ is outside these integrations. Thus no inverse $D$ is lost in (17) for these errors.
* The matrix identities $E[\widetilde R\widetilde R^\top]=E[\widetilde R^\top\widetilde R]=I/D$ give $E[1_B|\widetilde a_e|^2]\le(w_r/d_0)^{h_*}P[1_B|Z|^2]$. Pointwise $|\widetilde a_e|\le (2w_r/d_0)^{h_*}|Z|$.

For example, on two common segments the paired matrix has the form
$R_1 U R_2 A\widetilde R_2^\top U^\top\widetilde R_1^\top$
up to common fixed conjugation. This explains why the contraction must be applied before estimating the rotated error. Pointwise absolute values of the filtered axis would give an unnecessary loss here.

It follows from (16) for the modified direction that (19) holds for $\widetilde S_e$ with the same $c_4$ on the entire interval (1). The second-moment and bounded-test costs below retain the stated powers of $w_r$. These powers are one at physical separation.

### 5.4 A signed test of bounded size and an actual event

For (14) take $H=-m^{-1/2}\sum_e\widetilde S_e$. Given $\mathcal H$ the scores are centered and independent. In particular $Q_r H=0$ and
$$
 \|1_B H\|_2^2\le 12\beta(w_r/d_0)^{h_*}P[1_B|Z|^2]
          \le C_Z b_B q (w_r/d_0)^{h_*}.
$$
For example one may use $C_Z=12e\cdot96\exp((8+6\log50)/6)$ by the integer moment from P (5). But $P[1_B H V_X]\ge\sqrt{m} c_4 b_B r^{-3}/(\beta v^{d_X})$. Since $H$ is exterior to radius $v-1$, conditional Cauchy–Schwarz gives (14), with $c_*'=c_4\sqrt{c_{\rm box}}d_0^{h_*/2}/\sqrt{C_Z}$ and the displayed $w_r$ loss.

A bounded test needs additional work. Set $D_*=(2/d_0)^{h_*} w_r^{h_*}$. The Wilson single-face exponential gives numerical $C_7,c_7>0$ with
$$
 P(|\widetilde S_e|>D_* u)\le C_7 e^{-c_7 u},\qquad
 \|V_e\|_4\le C_8 r^{-3}/\beta . \tag{20}
$$
Indeed $|\widetilde S_e|/D_*\le 2\beta |Z|\sum_{p\ni e}|\operatorname{Im} U_p| \le \beta(6D_{z,j_*}+\sum_{p\ni e}D_p)$. One can take $c_7=1/288,\ C_7=\exp(7(8+6\log50)/6)$. For the second bound each current from a selected face is a rotation of its imaginary part, with coefficient at most $Cr^{-3}$. The companion costs $C/\sqrt\beta$ at fixed order, as does the selected face. For the scalar weight use its bounded fixed moments in §4. This proves (20) by Hölder, uniformly over all the stars.

Take a positive threshold $L_*$ specified below and clamp $\widetilde S_e$ to $[-D_* L_*,D_* L_*]$, obtaining $Y_e$. Since clipping is odd and the conditional law is invariant under rotations about the six-staple pole, $E[Y_e\mid\mathcal H]=0$. Indeed the score is a linear functional of the link orthogonal to its pole, since the derivative of a linear functional on the unit sphere along a left generator has perpendicular coefficient. At zero staple the score is identically zero. Thus $u_e=-Y_e/(D_* L_*)$ is centered and bounded by one, depending on the selected links only through $U_e$. By (15) the pairing error from clipping only sees $V_e$. For precision, (20) implies
$$
 \|(\widetilde S_e-Y_e)/D_*\|_{4/3}
 \le \|(|\widetilde S_e|/D_*-L_*)_+\|_2
 \le \frac{\sqrt{2C_7}}{c_7}\exp(-c_7 L_*/2).
$$
Using this inequality alone would cost $D_*$ when $r<\beta$. For $r\ge\beta$ it is a fixed number. To cover all radii in a single formula choose
$$
 L_*= C_9 (1+\log v+\log(1/b_B)+\log w_r),\quad
 C_9\ge \frac{2}{c_7}
 \left(7+\log_+\frac{2C_8(2/d_0)^2\sqrt{2C_7}}{c_7 c_4}\right).
$$
This gives $P[1_B V_X u_e]\ge c_4 b_B r^{-3}/(2D_*L_* \beta v^{d_X})$ by (19)–(20). No signs have been taken inside a hidden environment expectation.

Use the real bounded function
$$
       H_*=e^{-1/2}\operatorname{Im}
               \prod_e (1+\mathrm i u_e/\sqrt m).
$$
Its modulus is at most one since $(1+1/m)^m\le e$. Its conditional mean is zero. Every product of two or more distinct $u_e$ pairs to zero with $V_X$ by (15) and conditional independence. Hence
$$
  P[1_B H_* V_X]=\frac{e^{-1/2}}{\sqrt m}\sum_e P[1_B u_e V_X].
 \tag{21}
$$
This bounded extraction uses the full signed sum, with no probability loss over the $m$ choices. The algebra of this step is in the accompanying Lean module.

Finally choose an extra link with base at distance $\lfloor 3r/4\rfloor$ on the time axis, far from every support, and take the conditional distribution function of the half-trace of one of its plaquettes, evaluated at the actual half-trace. Given the other links, this is uniform on $[0,1]$ by its positive continuous six-staple density and the atomless trace marginal. The distribution function is gauge invariant in these data by the change of variables in the link. It uses only the link and its star. Take $A$ where this uniform variable is at most $(1+H_*)/2$. The extra link is absent from $B,V_X,H_*$, and integration over it gives $Q_r1_A=1/2$ and
$$
 P[1_B(1_A-1/2)V_X]=\tfrac12 P[1_B H_* V_X].
$$
This proves (13), for example with $c_*=e^{-1/2}\sqrt{c_{\rm box}}c_4(d_0/2)^2/(4C_9)$. The event has been constructed on the same finite Wilson space. It uses no added randomness.

### 5.5 Consequences for the two proposed arguments

The martingale increments between exterior $r$ and exterior $v-1$ have, under $1_B\,dW$, total squared norm equal to the square in (14), by nested conditional orthogonality. The result also holds for any finer ordering with these endpoint sigma algebras. In particular at fixed $v,b_B>0$ and physical $r$, this energy is at least $c/(\beta^2 r^2)$, much larger than $r^{-8}$ or $r^{-10}$. At least one unit radial increment has squared norm $\ge c/(\beta^2 r^3)$. This is the actual signed score of a conditional prediction of $V_X$, not a sum of independent-completion entropies.

A trial weighted divergence varying **only** links through $v-1$, even with globally dependent smooth coefficients, pairs to zero with $1_B(1_A-1/2)$ by fiber integration. The same is true for any $\mathcal E_r$-measurable subtraction. Thus (13) gives a lower bound on the integrated absolute residual after either or both subtractions. More generally the same conclusion holds whenever all varied coordinates miss the test and the conditioning event. The bound rules out completing the estimate by such a local divergence followed by taking absolute values. The test also has zero conditional mean against the original sharp $X$, which is independent of the selected variables given $\mathcal H$. The large intermediate signal of the combined $V_X$ is created by the integration-by-parts representation and disappears when the relevant annular links are integrated. This is a finite-volume reason to carry the signed cancellation through that integration.

In particular $A$ is **not** a counterexample at $\mathcal E_r$. If it were $\mathcal E_r$-measurable, $Q_r1_A=1/2$ would be impossible. Nor does (14) bound below the increments accumulated from the empty information up to $\mathcal E_r$. That is the other part of the martingale, identified next.


## 6. What can be proved on the final shell itself

### 6.1 Many cycles, with the probability of the probe retained

There is an unconditional estimate on a family of genuine larger-mass observations at $\mathcal E_r$. Its limitation is the geometry of the edges already read. It controls far more than a single test against a fixed representation.

Consider path products $Y_1,\ldots,Y_m$ on the shell of bases $r+1$ with the following property. Each has $l$ private link occurrences, used once and occurring in no other product. The selected links together share no action plaquette pairwise. They do not occur in the tested variable $X$ or in any pinned record, tilt or likelihood already present. The paths can contain arbitrary intervening factors in the remaining links. One can also add recorded data $Z_0$ in the remaining links. The result below bounds the **increment over** $Z_0$ in that case. For each prescribed set of complementary links the product density of the $Y$'s relative to independent normalized Haar lies between $(1-\epsilon)^m$ and $(1+\epsilon)^m$ with
$$
 \epsilon=20(13\beta)^{3/2}\exp[-10^{-12}(l-2)/\beta],\qquad l\ge2 . \tag{22}
$$
When $\epsilon>1$ interpret the lower endpoint as zero. Only the small-error range will be used.

Here is an elementary proof for all angular modes. On the unit 3-sphere the density of a selected rotation variable in quaternion coordinates has pole parameter $\tau\le12\beta$. Put $h=(1+\tau)^{-1/2}$. After factoring out $e^\tau$ its normalizing integral is at most $10h^3$ by the scalar integral used in §3 for $\tau\ge1$, and by mass one for $\tau\le1$. In angular distance $h$ from the pole the density is at least $1/(20 h^3)$. The Haar cap of radius $u\le1$ has mass at least $8u^3/(3\pi^3)$, from $(2/\pi)\sin^2\theta$. This also gives a density upper bound $20 h^{-3}$ everywhere. For two independent copies the relative group element has density at least $1/(1200\pi^3 h^3)$ on the cap of radius $h/2$ at identity, by intersecting the two pole caps.

Let $K$ be averaging of right translations by this probability on Haar $L^2$ and $f$ a mean-zero function. The deficit $\|f\|_2^2-\|K f\|_2^2$ is half the average squared difference of two independently translated copies. Take $n=\lceil 2\pi/h\rceil\le8/h$. Map Haar $g$ to its shortest $n$th root. Its density with respect to Haar is bounded by $n^3$ since the polar Jacobian ratio is $n\sin^2(nu)/\sin^2 u$ on $[0,\pi/n]$. Telescoping $n$ unitary translations by this root gives
$$
 2\|f\|_2^2=\int\|f-\tau_g f\|_2^2\,dg
    \le n^5\int_{\operatorname{angle}(q)\le h/2}\|f-\tau_q f\|_2^2\,dq .
$$
Consequently the deficit is at least $h^2\|f\|_2^2/(1200\pi^3 8^5)$. Since $h^2\ge1/(13\beta)$ the operator norm on the mean-zero space is at most $\exp(-10^{-12}/\beta)$. The estimate is unchanged by inversion or fixed translations. Apply it to the middle $l-2$ factors in each path. The first and last densities have $L^2$ norms at most $\sqrt{20}(13\beta)^{3/4}$ by their suprema. Cauchy–Schwarz for convolution gives the stated uniform deviation from one. Conditional independence across paths is justified by the joint selection of links, including all their true staples. This proves (22).

If $m\epsilon\le1/8$, Bayes' formula yields for every bounded variable $X$ in the other links
$$
 \left|E[X\mid Z_0,Y]-E[X\mid Z_0]\right|
 \le 8m\epsilon\,\|X\|_\infty. \tag{23}
$$
Indeed the likelihood divided by its posterior average given $Z_0$ stays between the reciprocal and the value of $((1+\epsilon)/(1-\epsilon))^m\le 1+8m\epsilon$. The same conclusion holds after a common stochastic readout that only uses these observed variables. With no $Z_0$, for every $Y$-event $B$ of mass $b_B$ this gives
$$
       |P[(1_B-b_B)X]|\le8m\epsilon \|X\|_\infty b_B. \tag{24}
$$
No restriction on event mass occurs here. The estimate applies to $V_X$ and $W_X(L)$, whose deterministic moduli are at most $C(1+\beta)(1+r)$ by (3), (5), (6), (9). It also applies directly to the original site.

For an explicit realization take disjoint cubic patches of the three-dimensional flat interior of one positive facet, with side $d$ in vertices even. Within each take a closed nearest-neighbor cycle through all $d^3$ vertices. For example order the last two coordinates on a serpentine path of length $d^2$ in vertex count. The resulting $d$ by $d^2$ subgrid admits a cycle by reserving its first column for the return and traversing the other columns back and forth in successive rows. Leave a gap of at least three between patches and a margin from the corners. From each cycle retain at least $d^3/19$ private links by the degree-18 conflict bound. Unselected links are integrated with their actual posterior. For an invariant $X$ the prediction from **all raw links of these cycles** depends only on the conjugacy class of each cycle product. Indeed vertex gauges set all but the closing link on each cycle to identity, independently across cycles. The normalized conditional transforms by Haar changes of variables. No data at the affected vertices are pinned in this assertion. Thus (23)–(24) hold for this exact raw record, including events in its noninvariant coordinates by conditioning. In a held exterior version the gauge changes must preserve the pins. A contact surface strictly inside the fixed exterior has the required margin.

For example take $l=\lceil 10^{14}\beta\log r\rceil+2$ and the smallest even $d$ with $d^3\ge19l$. Throughout (1), $d=o(r)$ uniformly and at least $c r^3/(\beta\log r)$ cycles can be used. Since $m\le Cr^3$ and $\beta\le r^3$ eventually, the right side of (24) is at most $r^{-20}b_B$ even for the nonlinear terms. This proves the desired large-mass signed estimate for this record. At physical $r$ one may instead take $l=\lceil10^{14}\beta r\rceil+2$ and still fit at least $c r^2/\beta$ cycles, with a price at most $e^{-50r}b_B$. This last estimate is a bound for the selected observation geometry. The thin-cycle experiment is not a complete reading of all links in the layer.

### 6.2 Why closing just one short cycle can matter

Here is a complementary obstruction on the actual exterior layer. It concerns a source a fixed distance from that layer, so its precise scope is a test of uniform bounds on the shell transition over arbitrary incoming local observables. We show it for the same 24-face cell and both heads, under $W$.

First derive the finite-set limit needed for this test. For any fixed finite list of face bases in the chart, let $Y_i(x)=\sqrt{2\beta}F_i(x)$ in a common coordinate tree. Their joint moments converge to those of a centered Gaussian array with covariance
$$
 E[Y_i^a(x)Y_j^{a'}(y)]_{\rm lim}
   =\delta_{aa'} K_{ij}(y-x),\qquad
 K_{ij}(y-x)=\langle d^*(G^x e_i),d^*(\delta_y e_j)\rangle . \tag{25}
$$
This is an asymptotic statement proved using the Wilson equation, not a change of finite law. To see it, apply (3) to a single color of a first factor on scale $\lfloor\beta^{1/10}\rfloor$. Test against the product of the other scaled factors. All fixed moments of those factors are bounded by P (5). The estimates in §4 show that $\sqrt{2\beta}(B+N)$ tends to zero in each fixed moment norm. In (2) a derivative of a remaining factor cancels the two factors of $\sqrt{2\beta}$ against $2\beta$. At the finitely many incidences its leading component is the signed Kronecker delta, since the finitely many framed links at these locations differ from identity in fixed moments by $O(\beta^{-1/2})$. The finitely many frame derivatives are commutators with faces of the same small size. All derivative errors consequently vanish, and the coefficients on these fixed edges stabilize to the ones in (25). This gives the Gaussian pairing recursion by induction, including zero first moments. The matrix is positive semidefinite as the limit of covariances. Tightness follows from bounded second moments and the moments determine the law, for instance by the Gaussian exponential series on each linear projection. These bounds are uniform under translation of the chart. Nothing in (25) asserts a Gaussian law at growing distance.

Choose an integer $T$ sufficiently large but **fixed** before $\beta$. Place the original site $x$ at time coordinate $r+1-T$ and spatial origin, and put $y=x+(T,T,T,T)$, with time first. The positive 12 face at $y$ lies entirely in the shell $r+1$. Use $Y=Y_{12}(y)$, $\sigma^2=K_{12,12}(0)=1/2$, $z=y-x$ and the actual shell event $B_T=\{\beta(1-h_{12}(y))>m_0\}$ where $m_0$ is the median of $|Y|^2/4$ in (25). Its probability tends to $1/2$, since $\beta(1-h_f)=|Y_f|^2/4+\beta D_f^2/8$ and the last term tends to zero in fixed moments. Write
$$
     L_0=E_{\rm lim}[(|Y|^2-3\sigma^2)1_{\{|Y|^2/4>m_0\}}]>0 .
$$
The sign is strict by the two positive-mass halves. Applying (25) and Gaussian linear regression only **after the limit** gives
$$
 \begin{split}
 \lim_{\beta\to\infty}\beta\,\operatorname{Cov}_W(C_x,1_{B_T})
   &=-\frac{L_0}{4\sigma^4}\operatorname{av}_{f\ {\rm in\ cell}}
                    K_{f,12}(y-\operatorname{base} f)^2,\\
 \lim_{\beta\to\infty}\beta\,\operatorname{Cov}_W(E_j(x),1_{B_T})
   &=\frac{4L_0}{\sigma^4}K_{01,12}(z)
          [K_{j,12}(z-\hat0)-K_{j,12}(z)] . \tag{26}
 \end{split}
$$
For the head use the local time-first tree at $x$. In the first line the subscript $f$ denotes its plane. Indeed subtracting the regression coefficient times $Y$ gives a Gaussian residual independent of $Y$, and the scaled head is four times the dot product. Convergence of the integrals with the indicator follows by uniform integrability and the absence of mass at the threshold.

For clarity on nonvanishing, the leading terms at $z$ of $K_{01,12},K_{23,12},K_{12,12}$ are respectively
$\partial_0\partial_2 G_c,\ \partial_1\partial_3 G_c,\ -(\partial_1^2+\partial_2^2)G_c$
with $G_c(x)=1/(4\pi^2|x|^2)$. The signs follow from the two positive boundary pairs. The errors are $O(T^{-5})$ and the first backward differences have corresponding errors $O(T^{-6})$, by the multiplier argument of (18) with two or three differences. Both mixed derivatives are positive at $(T,T,T,T)$. The time derivative of $\partial_1\partial_3 G_c$ there is nonzero. For the diagonal put $a=1/(4\pi^2)$. Its leading term is $4a/|x|^4-8a(x_1^2+x_2^2)/|x|^6$, whose time derivative at this point is $8aT/|z|^6$. Thus both head coefficients are nonzero, and the cell sum contains the nonzero mixed square. We obtain a lower bound $c(T)/\beta$ at each physical radius for a large-mass, single-plaquette shell observation of a near-interface source. This prevents a distance-independent contraction estimate with a factor $r^{-4}$ or $r^{-5}$ on the whole class of incoming local data. The centered source required by (1) is still at distance $r$ from the shell, so (26) is not a disproof of (1). In particular one may not use translation invariance to move the source without also moving the shell.


## 7. Source, seams and histories

### 7.1 The actual quotient

Use the [ordinary heat-bath experiment, (1)–(2) and (5)](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/LEAN/aperanton/ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md). At one slot, for $j=12,23$, choose $\epsilon=\pm1$, $c_j>0$, and write
$$
 H=\lfloor R/2\rfloor,\quad d=(H+1)^4,\quad
 u_j=\epsilon\,32R/c_j,\quad
 S=u_j\sum_{x\in z+[0,H]^4}(E_j(x)-PE_j).
$$
At multiple slots sum the signed sources **before** taking the global exponential. Use $P^t=e^{tS_{\rm tot}}P/P(e^{tS_{\rm tot}})$ in density notation. For the filtration exterior to all disjoint balls of radius $R+l$, $0\le l<R$, write $Q$ for conditional expectation in $P$. The likelihood of that exterior and its logarithmic second derivative are
$$
 f_l(t)=\frac{Q e^{tS_{\rm tot}}}{P e^{tS_{\rm tot}}},\quad
 (\log f_l)''=\sum_i u_i^2\operatorname{Var}_{Q_{i,t}}H_i
      -\sum_{i,j}u_i u_j\operatorname{Cov}_{P^t}(H_i,H_j), \tag{27}
$$
where $H_i$ is the centered core sum without $u_i$. Conditional factorization follows by splitting the positive action on free link bases, at distances at least $\delta/(3a_m)\ge16R/3$. Each $Q_{i,t}$ divides by its own conditional integral. The global normalizer in (27) does not factor. For the ordinary signed site endpoint use $h_l=Q[d\sum_i u_i(E_i(z_i)-PE_i)]$ and $R^{-1}\sum_l(h_l-\log f_l(1))$. The conditional mean in $h_l$ is taken at zero tilt.

With a held exterior $y$ beyond $b_c=\lfloor4R/5\rfloor$, let $\nu_y$ be its normalized ordinary filling, $\pi$ its ordinary exterior marginal and $z_t(y)=\nu_y e^{tS}$. The tilted exterior marginal is $z_t(y)\pi(dy)/\int z_t\,d\pi$. There are $256a_c^3+64a_c$ contact links based at exactly $a_c=\lfloor3R/5\rfloor$. At a maximizer $y_*$ of $z_1$ for this sign, the other interpolation used in [the mixed score calculation, (12) and (16)](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/LEAN/aperanton/SphericalTransportAndTheProjectedWilsonScore4D.md) is
$$
 \nu_s=\frac{e^{(1-s)S+sD_y}\nu_{y_*}}
                 {\nu_{y_*}(e^{(1-s)S+sD_y})},\qquad
 D_y=B_y-B_{y_*},\quad A_{\rm path}=D_y-S .
$$
Here $B_y$ is the crossing log weight. This parameter runs from the tilted anchor to the ordinary filling. The ordinary-first contact entropy uses the ordinary contact-prefix law, with both posteriors evaluated at that very prefix. A Fisher calculation along the interpolation uses $\nu_s$'s prefix law at that $s$. A bound under one of these distributions cannot simply be integrated under another.

For a smooth extra log density $T$ on free links, with the correct normalizer, (2) becomes
$$
 Q_s^T[(a\cdot J_e)H]=(2\beta)^{-1}
         Q_s^T[D_{e,a}H+H D_{e,a}T]. \tag{28}
$$
For instance each outer change in (4) adds $(2\beta)^{-1}\sum_{e,a}L_{i,b}(e)\,(a\cdot F_j(x)) D_{e,a}T$. The inner change adds the same expression with $L^x_{j,a_0}$ and $B_{i,b}$ in the two positions. For (5) take eight times the difference including **both** added expressions. For (6) the tests are $F g(h)$ and $B_{i,b} k(h)$ with their respective kernels. For the interpolation insert $(1-s)S+sD_y$ relative to the anchor's ordinary weight. The extra terms vanish only for directions missed by those factors, or after an additional proven cancellation.

The cuts $G^\pm$ in the heat-bath experiment use $k_c=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$, $v_c=6k_c^4$, checking every admissible $(k_c+1)$-vertex-side cube in the shell $R+1,\ldots,2R-1$. The sum of $D_f$ over its aligned faces is bounded by $48[(8+6\log50)/6+4]v_c/\beta$ for $G^-$ and twice that for $G^+$. By the distinct-face input and a union bound, ordinary deletion for $G^-$ costs at most $(4R+1)^4 e^{-4v_c}$ per slot. Such cuts are known at $y$ and leave a fixed-$y$ contact redraw unaltered. If a different cut $G$ meets a filling, the retained conditional normalizer is
$$
 Q(e^T\mid G)=Q(e^T)\,Q^T(G)/Q(G)
$$
where the survival probabilities are positive. For an internal sharp cut one must integrate on the restricted domain with its boundary flux, or use a smooth weight and take a justified limit. In particular (28) cannot be used unchanged. At a genuinely moving survival region the derivative includes the change of that region. The ordinary deletion estimate does not transfer by itself to the tilted exterior.

### 7.2 A corner obstruction to using an ordinary mean inside the tilt

There is a pointwise-in-the-other-links calculation for both source corners. At $z$ vary just $U_1(z)$ and $U_l(z)$ where $j=(k,l)$, $l=2$ or $3$. The only term of the **whole core sum** using either positive link is the corner term. For the electric word a preceding occurrence would be at $z-\hat0$, and for the magnetic word the other occurrences require a negative spatial offset or a negative time offset. In F112 the present magnetic word also uses $U_1(z)$ and it remains in the calculation. Other separated cores do not touch these links.

Hold everything else. Choose $U_1(z)$ so the electric face is pure imaginary, of unit direction $p$ with $\epsilon p\cdot\operatorname{Im} P_{\rm top}\ge0$. The transported top magnetic word is fixed. Then choose $U_l(z)$ to make the present magnetic face have imaginary vector $-\epsilon p$. Both choices are possible by left and right translations and inversion, even in F112. Thus the maximum of $\epsilon E_j(z)$ is at least eight. On chord caps of radius $1/R$ about these choices it is at least $8-32/R$ by the two electric occurrences and at most two other occurrences, each costing eight. The ordinary conditional probability of these caps is at least $(8/(3\pi^3))^2 R^{-6}e^{-48\beta}$ by the angular cap estimate and at most twelve incident Wilson faces of trace oscillation four. In the corner law with positive rate $w=t\,32R/c_j$ multiplying $\epsilon E_j(z)$, nonnegative entropy relative to that ordinary conditional gives
$$
 E^t[\epsilon E_j(z)\mid\text{all other links}]
 \ge 8-\frac{32}R-
 \frac{48\beta+6\log R+2\log(3\pi^3/8)}{w}. \tag{29}
$$
All the other tilted terms are constant in this conditional. The statement survives conditioning down to any actual contact history or exterior that does not observe the two links. It holds for $w=(1-s)32R/c_j$ on the anchor path since the crossing change misses the corner. In particular at rates at least $16R/c_j$ the lower bound is $8-o(1)$, also with ordinary centering since $|PE_j|\le C/\beta$ by the one-face estimate. It holds for the two opposite source signs under their own normalized laws.

Thus an $O(R^{-4})$ or $O(R^{-5})$ bound on the **ordinary-centered** corner mean taken inside the full positive tilt is false, already at exterior mass one. This is a matched obstruction for that proposed substitution. A projection centered at its own tilted mean, the derivative of a normalized likelihood, and the ordinary conditional prediction in (7) are different quantities. Equation (29) gives no lower bound on the signed likelihood difference after the global subtraction in (27).

### 7.3 Which seam is being measured

In the annulus experiment, independent redraws at a shared initial configuration use an independent uniform choice of radius for each redraw. Squaring one common-radius prediction and then averaging would measure another quantity. For the two-plane experiment of [Physical cuts, (A9)–(A10)](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/DOCS/III-WILSON-PHYSICAL-CUTS-AND-CONDITIONAL-NOISE-01A2B687.md), hold spatial links at time $0,D$, $N=2D$, sharing the spatial endpoint actions in halves. The seam law has density $|T^D|^2/\operatorname{Tr}T^{2D}$ in kernel notation. The centered point response at time $n$ has squared norm $c(2n+1)$ because the reflected cell base is $-n-1$. Its physical normalization divides the field by $4a_m^4$. When $2r\le\min(n,D-n)$ that seam is exterior to every annulus ball, giving a further conditional projection. For a seam-only tilt $e^{\eta h}/P e^{\eta h}$ the derivative at zero of the expectation of a fixed insertion $F$ is $\operatorname{Cov}(F,h)$, with the original centering kept. It is not the large core tilt.

In the [rectangular crossing experiment, §3](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/DOCS/WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md) the torus and coupling are those of each individual rectangle. Alternating masks retain the width-two collars with $s+2j<d_\infty\le s+2j+2$ for even or odd $j$ and refill the rest. An iterated heat-bath operator in this experiment is not the nested filtration of §8. No estimate here exchanges these histories, moves a seam through a tilted support, or replaces a two-plane marginal by product Haar.


## 8. A finite signed test for precisely the unpriced part of the shell

### 8.1 Order of the bounds

Write $d_X=4,5,5$ as in §1. Choose one constant $C$ before every integer $p\ge2$. For each such $p$ use one onset for the whole dyadic interval (1), both signs, all translations, both heads and the cell. Include the immediately lower dyadic scale when interpolating the lower endpoint, equivalently use $\sqrt\beta/(2\log\beta)<r$ on the low side. All estimates above using (1) hold with this factor of two, since the uniform comparisons of powers in §§3–6 are unchanged. Use the gauge-invariant shell event $G_r$ of O §7.1. Namely on each connected set of $j\ge\lceil\log r\rceil$ positive faces made entirely of shell links, demand $\sum D_f\le48j\log\beta/\beta$. Adjacency means base sup distance at most two. With $\Delta_*=6\cdot5^4$,
$$
 P(G_r^c)\le C_0r^3\sum_{j\ge\lceil\log r\rceil}
   (\Delta_*^2 e^{(8+6\log50)/6}/\beta)^j\le r^{-d_X p}.
$$
There are at most $C_0r^3$ starting faces, a doubled spanning-tree walk takes $2(j-1)$ steps, and the exponential estimate in §1 applies to the distinct faces. The last inequality holds uniformly after the stated onset by taking $\beta$ sufficiently large depending on $p$. These cuts have only a fixed-order use. For the decay $e^{-\gamma R}$ at a physical slot one can replace the minimum size by $R$ and take the onset depending on the prescribed $\gamma$. An interior cut or a change of law requires §7.

The open event test for the site is the following, with $U=W_X(L)$ of (9)–(10). For **all** gauge-invariant events $B\subset G_r$ on the one layer of bases $r+1$, of mass $b_B>r^{-d_Xp}$, require
$$
        |P[(1_B-b_B)U]|\le C p\,r^{-d_X}b_B^{1-1/p}.                 \tag{30}
$$
One may take $U=X$ throughout, and $U=V_X$ in the range of the last comparison in §3, with a change of numerical constant. For a direct test of the original $V_X$ even below that range use §8.2–8.4 with $U=V_X$ unchanged. No bounded-site deletion is asserted for a raw unprojected $V_X$.

Here is sharpness up to numerical constants. By (11) returning to the sharp site costs at most $r^{-20} b_B$. For the sharp centered site $|X-PX|\le32$. A test of mass $\le r^{-d_Xp}$ costs at most $32r^{-d_X}b_B^{1-1/p}$. Apply this also on the part of any test outside $G_r$. Splitting over the cut therefore gives the unrestricted test with $C_1=2(C+33)$ sufficient. The two sign thresholds for $\Pi_r X$ are gauge-invariant events of that layer. They give
$$
 P(|\Pi_r X|>u)\le 2(C_1 p r^{-d_X}/u)^p .
$$
Take $p=2k$, integrate below $u_0=C_1 p r^{-d_X}$ using probability one and above it using this bound, to get $P|\Pi_r X|^k\le3u_0^k$. In reverse, an $L^p$ bound $Cp r^{-d_X}$ gives (30) by Hölder and (11). The same proof gives a fourth-power test for a head by changing $d_X$.

For an intermediate radius use the greatest dyadic below it, conditional contraction onto the farther exteriors and averaging, with a loss of at most $2^{d_X}$ in norm. For the cell use O §5 on the lower interval. Since $k^k\le e^k k!$, the result would give the annulus clause of §1 with a common factorial constant and zero exceptional prefactor. Conversely at $r_0=\lfloor r/2\rfloor$, $Q_r\mathcal A_{r_0}X=\Pi_r X$. An annulus moment hypothesis extending through these $r_0$ gives the single-radius estimate by contraction, $r_0\ge r/3$ and absorption of the fixed-order exponential error at the growing minimum $r_0$. For heads this converse assumes the corresponding order and radius range. Root 2489 is the cell statement.

### 8.2 Exactly which rows are left

There is a revealing order with a zero-cost tree, a paid family of nonlocal readings and only **unit-plaquette closures** remaining. This order is for the unpinned ordinary layer. Endpoints of links whose bases have distance $s=r+1$ need not belong to that layer. Write $V_s=(2s+1)^4-(2s-1)^4$. On its graph of $4V_s$ links there are exactly
$$
 J=3V_s+1-4(2s+1)^3-[(2s-1)^4-(2s-2)^4]
$$
edges beyond a tree. In fact the boundary grid on $V_s$ vertices is connected. The $4(2s+1)^3$ vertices sticking out on the positive sides are leaves. The inward vertices belong to $[-s+1,s-1]^4$ with at least one coordinate equal to $-s+1$, giving the last count. Join each of these extra vertices by one incident edge. For a remaining inward edge, the two incoming edges and the two paths from the common lower corner form a unit square, whose two other links lie in the boundary grid. Complete these last.

To order that grid, take coordinate 0 as height from bottom to top. On the bottom three-cube use recursively a tree on its first two-dimensional slice and all lines in the layering direction. The recursion stops in dimension one. Each remaining lateral edge can be completed from the previous slice by the square along its two lines. Above the bottom, include all height lines from the spatial boundary through the top in the tree. This permits the identical completion on each side from the preceding height. To span the top interior, run lines in spatial direction 1 from the low side through the interior, leaving out the last step to the high side. Use only lines transverse to interior coordinates 2 and 3. The other lines are already on the sides. These attachments form a spanning tree, as each added path attaches at just one vertex. Propagate transverse edges from the low side by squares as far as the penultimate slice, using also the known side edges. Finally propagate the missing last steps from the transverse boundary inward by squares between neighboring lines, since both transverse grids are complete. All three other links of each closing plaquette have by then been observed. This order works on the periodic lift.

For the physical range one can read many of the chords **before** this square completion. Use lines of the bottom three-cube in its layering direction. Pair neighboring lines by a fixed matching in one transverse coordinate, leaving one unmatched per row if necessary. At heights $l,2l,\ldots,\lfloor2s/l\rfloor l$ above that cube's first slice read the joining rungs for the matched pairs, in increasing height, where $l=\lceil10^{14}\beta\log r\rceil+2$. Call their count $J_0=s(2s+1)\lfloor2s/l\rfloor$. If $l>2s$ take the tree alone. In the subsequent square completion simply skip edges already present.

The tree itself gives no prediction of an invariant observable, since the vertex gauges act transitively on its raw data. With rungs present, fixing the tree to identity shows that the prediction is a function of the rooted chord matrices. Conversely those matrices are functions of the record. The joint distribution of the rooted matrices, conditional on the invariant $U$, has density between $(1-\epsilon)^{J_0}$ and $(1+\epsilon)^{J_0}$ relative to product Haar. To prove this, use the root on the first slice. For each next chord the $l$ consecutive links of its first line immediately below it occur once in its tree path and nowhere in the previously read **rooted matrices**. They are collinear, and neither $U$ nor any of the preceding matrices uses them. Apply (22) under the full complementary conditioning for this one segment, then average down to the preceding matrices and $U$. The chain rule proves the bounds. One must reduce by gauge invariance **before** doing this, since the raw tree data expose every one of these links. There is no claim of a fresh segment independent of a raw tree record.

Consequently, writing $\mathcal H_0$ for the tree and early rungs,
$$
 \|P[U-PU\mid\mathcal H_0]\|_\infty
     \le8J_0\epsilon\|U\|_\infty\le r^{-20}.                           \tag{31}
$$
At physical $r$, $J_0\asymp r^3/(\beta\log r)$. The shorter range may have $J_0=0$. The folded cycles of §6.1 remain a separate paid record there. No simultaneous free addition of both records is needed. For each of the $J-J_0$ remaining rows use the square just specified. Conditional on the prefix, observing the link $q$ is equivalent to observing the unit plaquette $u$, by multiplication by known factors and possibly inversion. This is an isometry preserving Haar. In particular the following test needs no arbitrary external probe functions or long open paths as its next observation.


### 8.3 Conditional integration by parts and the exact nonnegative price

Let $\mathcal H_i$ include the first $i$ subsequent closures, $n_c=J-J_0$. For $U$ as above put $M_i=P[U-PU\mid\mathcal H_i]$. In a fixed prefix write $\langle\cdot\rangle$ for the actual conditional expectation with the next link still integrated out. In the plaquette coordinates $u$ of §8.2 write $A$ for the transformed quaternion staple vector, the sum of the six oriented contributions times $\beta$, $|A|\le6\beta$. Use
$$
 p_A(u)=e^{2 A\cdot u}/Z(A),\quad Z(A)=\int e^{2A\cdot v}\,dv,\quad
 p_i(u)=\langle p_A(u)\rangle,\qquad
 d_i(u)=\frac{\langle (U-\langle U\rangle)p_A(u)\rangle}{p_i(u)}.       \tag{32}
$$
All integrals in $u$ have probability Haar as reference. The hidden law in the brackets has the factor $Z(A)$ from integrating the link. The numerator uses that $U$ misses the current link. Bayes' formula gives $M_i-M_{i-1}=d_i(u_i)$ and $\int p_i d_i=0$. At every prefix, including a prefix of any partial shell, (2) applies in the interior. Hence (7) holds conditionally there as well. In particular the signed numerator for $T_X+V_X$ equals that for $X$ as a function of the fresh value. This statement follows by conditioning at both endpoints, without differentiating a predictive density as though it were fixed. The errors in using (11) at such prefixes are controlled by the tower property.

One can remove the effect of known staples **inside the derivative**, even when those staples dominate the concentration of the row. Put $A=A_{\rm seen}+A_{\rm rest}$ by summing the terms whose three other links are already read. In these coordinates at least the closing square has a known contribution. For any smooth spherical path $u(t)$ in the next record,
$$
 \frac{d}{dt}d_i(u(t))
   =2\dot u(t)\cdot\operatorname{Cov}_{i,u(t)}(U,A_{\rm rest}).         \tag{33}
$$
The probability in this covariance has density $p_A(u)/p_i(u)$ in the hidden posterior. Differentiate the two integrals in (32) on the compact domain. The terms in $A_{\rm seen}$ cancel as constants. Equivalently integrate (33) along shortest arcs from $v$ to $u$, and then against $p_i(v)\,dv$, using the zero conditional mean. Antipodal endpoints can be assigned either arc. The known staples remain in the averaging density. In particular even a large force variance has zero response when the displayed covariance vanishes for every $u$. An independent absolute comparison of the two hidden completions would not have this property.

For a second signed identity, if $e$ is any free link, $D$ its Haar-preserving derivative in (2), $J^a=a\cdot J_e$ and $H$ is smooth, the actual conditional integration by parts with a test $F$ reads
$$
 \operatorname{Cov}(F,2\beta J^a H-DH)=E[H DF].
$$
The second variable is centered. This follows by applying (2) to $H$ and $FH$. In a tilted law subtract $H DT$ from that second variable. For a hidden link adjacent to the row the score includes the row faces at the observed $u$. If one integrates in the marginal with the link $u$ first removed, its log density contains $\log Z(A)$ and the derivative of the test $p_A(u)$ is $p_A(u)(2u\cdot DA-D\log Z(A))$. These two derivatives of the normalizer cancel, leaving precisely the differentiated row interaction. This is why an ordinary bare one-cell remainder cannot replace (33).

For $p\ge2$ set $\varphi(x)=|x|^p$ and
$\mathcal D_p(x,z)=\varphi(x+z)-\varphi(x)-\varphi'(x)z$. Convexity makes this nonnegative. The exact price is
$$
 P|\Pi_r U|^p=P|M_0|^p+
     \sum_{i=1}^{n_c} P\int p_i(u)\mathcal D_p(M_{i-1},d_i(u))\,du .    \tag{34}
$$
Indeed the final conditional is the full one-layer prediction, and each linear term vanishes given its prefix. In particular the square price is the sum of the signed increments squared, plus the initial price. The martingale of (14) **starts after** the information used here. Neither the large lower bound in (14) nor an absolute norm inside the ball determines (34).

In the auxiliary path of §7 one can instead use $U=A_{\rm path}$ and $\nu_s$ in every bracket for an uncut contact row. The source and crossing change miss that row. The corresponding sum at $p=2$ is the variance of the conditional score on the contact. The integration over histories must then use $\nu_s$ at that $s$. In contrast the chain rule for $D(Q_y\Vert P_{\rm anchor})$ in the notation of the heat-bath paper uses the ordinary $Q_y$ prefixes and the log ratio of the two predictive densities there. The density of $P_{\rm anchor}$ relative to the ordinary anchor contact is $K_{a_c-1} e^S/z_1(y_*)$. In fact $z_1(y)/z_1(y_*)$ is the $Q_y$ expectation of that density by the separating contact. No estimate on the ordinary site martingale here pays that separate ratio.


### 8.4 Only finitely many moments of the closing face are needed

At every prefix choose the next square as in §8.2. Let $Y_0=1,Y_1,\dots,Y_{D-1}$ be any real Haar orthonormal basis of polynomial restrictions on the unit quaternion sphere of degree at most
$$
 m_*=\lceil (24(e-1)+48)\beta+60\log r\rceil,\qquad
 D\le {m_*+3\choose3}+{m_*+2\choose3}.
$$
To see the count eliminate powers of the last coordinate above one by the sphere equation. Define the signed moments and the reconstructed increments by
$$
 a_{ik}=\operatorname{Cov}(U,Y_k(u_i)\mid\mathcal H_{i-1}),\qquad
 \widetilde d_i(u)=\frac{\sum_{k=1}^{D-1} a_{ik}Y_k(u)}{p_i(u)} .       \tag{35}
$$
These are moments of the **actual closing plaquette**, with its color frame, and use the very same incoming posterior. There is no trace-only restriction. Even when conditional gauge centralizers are trivial the calculation is valid. The predictive denominator is unchanged. Exactly $\int p_i\widetilde d_i=0$.

For every history put $B_U=\sup |U|\le C(1+\beta)(1+r)$. Then
$$
 \sup_u|d_i(u)-\widetilde d_i(u)|
 \le 2 B_U(1+\sqrt D)\,r^{-60}.                                       \tag{36}
$$
Indeed $p_A,p_i$ are between $e^{-24\beta}$ and $e^{24\beta}$. In the numerator of (32) expand $\exp(2|A|+2A\cdot u)$ through degree $m_*$ and leave the multiplier $e^{-2|A|}/Z(A)$ intact, as in the heat-bath paper (17). The relative tail at argument $x\in[0,24\beta]$ is at most $\exp((e-1)x-m_*-1)$ by summing the series after exponential Markov weighting. Thus the density $p_i d_i$ has a polynomial approximation with sup error at most $2B_U e^{-24\beta} r^{-60}$. By (32) its actual Haar orthogonal projection has coefficients precisely $a_{ik}$, including zero at $k=0$. The diagonal $\sum_kY_k(u)^2$ is constant by orthogonal invariance of the space and Haar, and equals $D$ by integration. Hence the projection has sup norm at most $\sqrt D$ by Cauchy–Schwarz on its kernel. Apply identity minus projection to the approximation error, then divide by $p_i$. This proves (36). The larger degree than in the one-row Taylor argument permits using the measured face moments themselves. The approximation affects neither the actual path law nor its transition probabilities.

Start $\widetilde M_0=0$ and add $\widetilde d_i(u_i)$ at each remaining row. Since $J=O(r^3)$ and $\beta\le r^3$, the sum of the uniform errors (36) is $O(r^{-48})$ or smaller, after enlarging the numerical constant. Equation (31) gives
$$
       \|\Pi_r U-\widetilde M_{n_c}\|_\infty\le 2r^{-20}.               \tag{37}
$$
Consequently the following is a necessary and sufficient missing estimate up to numerical changes in $C$, with the orders of §8.1,
$$
 \boxed{\displaystyle
 \sum_{i=1}^{n_c}P\int p_i(u)
      \mathcal D_p(\widetilde M_{i-1},\widetilde d_i(u))\,du
       \ \le\ (C p)^p r^{-d_X p}.}                                     \tag{38}
$$
The left side equals $P|\widetilde M_{n_c}|^p$ by the same zero-mean telescope as (34). For $U=V_X$ this is equivalent to the desired projected norm of precisely that nonlinear combination throughout (1). For $U=W_X(L)$ it is equivalent to the site norm, and at the physical endpoint both versions agree to the stated tolerance up to a numerical factor. At $p=2$ this is the concrete positive quadratic form
$$
    \sum_i P\sum_{k,l=1}^{D-1} a_{ik}a_{il}
                   \int Y_k(u)Y_l(u)/p_i(u)\,du .
$$
It is the inverse density **inside** this integral. An unweighted sum of squares would change the price. At physical radius $m_*=O_\delta(\log r)$, $D=O_\delta(\log^3 r)$, and $J=128(r+1)^3+O(r^2)$. Thus the allowed root mean square per remaining row for $p=2$ is $O(r^{-11/2})$ for the cell and $O(r^{-13/2})$ for the wired heads, averaged over the rows, the real prefixes and the next record. This does not require a worst-prefix bound on any one row.

At the physical endpoint the unfiltered sign detection in §5 is much larger than this total price **on the other side** of the final shell. Neither (33) nor (36) gives the required bound on the low moments in (35). In particular (36) is an error estimate and provides no small factor for the first nonconstant moment.


### 8.5 A physical tuple formulation

The finite closing-face reduction works also for the actual **joint** question. Fix the common constants before $n$, the ordered labels including repetitions and $0<\delta\le r_*$. Allow a level onset thereafter, uniform in all placements with $a_m d_\infty\ge\delta/3$, and simultaneous signs. At each radius $r=R+l$ in each slot use (35)–(37) on the original single torus, with its own translated shell, and write
$$
 \widehat A_i=R^{-1}\sum_{l=0}^{R-1}\widetilde M_{n_c}^{(i,R+l)}.
$$
The estimates here apply to every integer in this interval since $N>8R+8$ eventually with an arbitrarily large fixed margin on the growing schedule. The restriction to dyadics was used only to reduce the number of tests for the fixed-order theorem. Take the original $V_X$ of (5) at each radius. By (7), (8) and (37) the difference from the actual ordinary annulus average has modulus at most $3R^{-20}$ for every slot, on one event of full probability at each finite level. This uses $R/\beta\gg\log R$ only here. With $W_X(L)$ use (11) instead. All the predictions are evaluated on the **same configuration**. No independent copies of the boundary law occur.

With free choice of common degree and constants, the two-head portion of the joint interface in P §7.1 is therefore equivalent to the following test for some integer $D_0>5$, $c>0$ and finite $M_*$ in that order of quantifiers,
$$
 P\exp\left[\sum_i(R^5|\widehat A_i|/c)^{1/D_0}\right]\le M_*^n .       \tag{39}
$$
Indeed $||x|^\alpha-|y|^\alpha|\le|x-y|^\alpha$ for $0<\alpha\le1$, so the scores differ by at most $n(3R^{-15}/c)^{1/D_0}$. This costs at most a factor $e^n$ eventually in either direction. In passing from a majorant with exceptional probability $C_{\text{tuple},\delta}e^{-\gamma R}$ to this test, first increase the degree beyond five and both original degrees. The good-set cost per slot is at most one plus its original witness, taking $c$ at least both multipliers. The original deterministic bound 32 gives a total exceptional contribution at most
$C_{\text{tuple},\delta}\exp[-\gamma R+n(32R^5/c)^{1/D_0}]\le1$
eventually. In the other direction the absolute-value witnesses for the actual predictions after the comparison hold on the whole space. They cover both signs. One can equivalently use P (26) on the reconstructed predictions with 33 in its cap. This step uses no inference of a uniform joint exponential base from separate fixed moments. It does not fill the other label families, establish the separate likelihood estimate of §7 or discharge the curvature-reflection hypotheses.

## 9. Verification scope and relation to later work

The comparison for this supplement includes [the source through root 2916](https://github.com/edwinboston1-svg/III/commit/c46b3b85bd091c6070755359f3ba6c2245ba09e9). In particular the [physical cuts paper](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/DOCS/III-WILSON-PHYSICAL-CUTS-AND-CONDITIONAL-NOISE-01A2B687.md) already has the local conditional moment recursion (A11), and controls private straight segments even across different paths sharing action faces in (A18). The local limit (25) is used here for a fixed, enlarged set of positions. The new uses of long transports here concern conditional means of the signed nonlinear decomposition, a filtered intermediate probe, and an ordered prefix followed by unit-square closures. The [entropy comparison](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/LEAN/aperanton/EntropyOfTheTwoGrowingWilsonHeadsBeforeAndAfterProjection4D.md) has a cancellation of the leading bulk terms of two relative entropies. The corner obstruction (29) concerns a particular site, and does not undo that subtraction. Root 2915's [negative covariance](https://github.com/edwinboston1-svg/III/blob/c46b3b85bd091c6070755359f3ba6c2245ba09e9/LEAN/aperanton/Aperanton/TwoVertexDisjointWilsonLoopsHaveNegativeCovarianceAtSmallPositiveCoupling4D.lean) is at small positive coupling in its stated finite box. It supplies no sign assumption here. Root 2916 concerns a graph pencil.

The [Lean module](III-WilsonSignedShellChecks.zip) checks the bounded product and signed extraction in (21) under the stated vanishing integrals, a relative likelihood estimate, the telescope in (34) with its initial term, and the projection-error inequality used in (36) for an operator with the given norm bound. The Wilson disintegration, frame identities, kernel estimates, graph ordering and analytic bounds above are paper arguments. The isolated module and its probe were checked with Lean 4.35.0. The entire import root and the analytic Wilson claims were not compiled. No source statement has been added assuming (38) or (39) as a proved Wilson theorem.

**Open conclusion.** The estimates of the early records and the obstruction to a premature norm leave the actual low conditional moments (35) in (38) unbounded at the required scale. There is no counterexample here to the centered far-site projection, and no proof of (39), the complete tower or a mass gap.
