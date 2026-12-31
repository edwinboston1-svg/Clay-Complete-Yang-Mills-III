# A local divergence obstruction and the signed Wilson contact score

27 December 2026. Paper proof. Companion to III-Wilson-Hybrid-Forces-20261227.md, SHA-256 bb73ec1de2565552fb62682d2aa9e0c014423e33f285e482ba2fd15b2d2c5a65. Equation (21) below uses that paper's numbering. The labels $P,Q$ follow that paper, with $P$ ordinary.

## Conclusions

Let $\ell=\log(2+\beta)$, $n\asymp\beta^2\ell^2$ signs per coordinate, $J$ contact links, $L\ge1$ an integer radius and $m=L+3$. Assume
$$
                   m^{12}\ell^6=o(\sqrt\beta).                         \tag{A}
$$
This includes fixed radii and $L=\lfloor\beta^\alpha\rfloor$ for $0<\alpha<1/24$. Constants below are uniform at sufficiently late physical levels in the held exterior, both signs and both heads. The cited integrated strip estimates are paper inputs.

* With the factor $1/2$ matching (21), even the **optimal** squared residual using weighted divergences on both completions within distance $L$ exceeds the fully projected energy $\mathcal S$ by at least $c\beta J/m^7$. If differentiation is restricted to off-contact links the excess is at least $c\beta J/m^4$. Coefficients may depend on the entire pair of completions. A probe with zero conditional record mean proves the lower bounds.
* On the slightly shorter range (B), the scalar integrand $H_e(U)+H_e(V)$ itself costs at least $c\beta J/(m^7\ell)$ if charged in absolute value after any such local correction, even after averaging over the entire local block.
* For the actual signed score I give a spatial variance identity, a strict quantitative loss between radii $L$ and $4m$, and a sufficient estimate on ordinary Wilson integration in nested boxes with the actual evidence. The local obstruction contributes to variance **lost** on the way to the record. It gives no positive lower bound on $\mathcal S$.
* A vertex gauge removes $4[(2a+1)^3+(2a-2)^3]$ links exactly from the signed test. This is asymptotically a quarter of the contact. Mixed vertices retain an explicit likelihood term.
* The outstanding transmission rate in one sufficient test is a factor $O(\beta/J)$ in squared norm from the initial force variance. I do not prove that rate. Another test uses the signed response to two distant shells and retains the full endpoint normalizers.

## 1. Experiment

Use the [contact and source conventions](https://github.com/edwinboston1-svg/III/blob/34af929792045badd73e408e0a35fc22c7490bbe/LEAN/aperanton/ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md) and [strip estimates, §§1, 6, 8–9](https://github.com/edwinboston1-svg/III/blob/34af929792045badd73e408e0a35fc22c7490bbe/LEAN/aperanton/ContactEntropiesFromWilsonStripsInAnAnnulus4D.md). On a periodic four-torus with $4\mid N$ and $N>8R+8$, use product probability Haar on positive links, unit quaternions, and ordinary law
$$
 \mathsf W\ \propto\ \exp(2\beta\sum_p\operatorname{Re}U_p)
 \ \propto\ \exp(-\beta\sum_p D_p),\qquad D_p=|1-U_p|^2.
$$
There are six increasing faces per base. At spacing $a_j$ the schedule here is
$$
 R=\lfloor\delta/(16a_j)\rfloor,\qquad
 \beta=c_1\log R+\tfrac{51}{121}c_1\log\log R+O_\delta(1),
 \qquad c_1=11/(6\pi^2).
$$
All radii classify positive-link bases in sup distance. Put $H=\lfloor R/2\rfloor$, $a=\lfloor3R/5\rfloor$, $b=\lfloor4R/5\rfloor$. For center $v_0$ and $h=(1,k,l)$, $(k,l)=(1,2),(2,3)$, use
$$
 E_h(v)=8\,\operatorname{Im}U_{01}(v)\cdot
 \operatorname{Im}\big[U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1}-U_{kl}(v)\big],
 \qquad
 S=\epsilon\frac{32R}{c_h}\sum_{v\in v_0+\{0,\ldots,H\}^4}
 (E_h(v)-\mathsf W E_h(0)),\qquad\epsilon=\pm1 .
$$
Each base used in a summand has offset of sup norm at most one. Hold $y$ beyond $b$, write $\nu_y$ for the normalized ordinary filling through $b$, $z_1(y)=\nu_y e^S$, and fix an uncut maximizer $y_*$ for this head and sign. On the common filling space use
$$
 P=\nu_y,\qquad Q=e^S\nu_{y_*}/z_1(y_*).
$$
No change of centering occurs at any tilt. At separated placements (base distance at least $16R/3$), the balls through $b$ have no common face. Conditioning on the full exterior gives the product of the corresponding fillings for a sum of these separate sources. Before disintegration the joint tilt uses its own joint denominator. The comparison here is per conditional slot. It does not authorize independent exterior deletions under a tilted tuple law.

The contact $C$ is all four positive links based at radius $a$. Thus $J=4[(2a+1)^4-(2a-1)^4]=256a^3+64a$. For $T\subset C$ the record $z$ consists of the exact values on $C\setminus T$ and all $4n$ signs on each link of $T$. Each coordinate uses $n$ independent reads with plus probability $1/2+x_i/4$ of the same latent quaternion $x$. All later evidence is retained. This is the hybrid experiment of (21), using the sign channel of WQ916 at the contact. A predictable permutation of a complete preassigned array with independent order coins can be retained. A stopping event selecting the array, a new observation or a new hidden layer requires its actual likelihood.

Use Haar and counting measure for records and define
$$
 A_T=\int\sqrt{p_Tq_T},\quad d_T=-\log A_T,\quad
 \rho_T=\sqrt{p_Tq_T}/A_T,\quad
 R_T^P=\rho_T P_z,\quad R_T^Q=\rho_T Q_z,\quad
 \mathbb G_T=\rho_T(dz)P_z(dU)Q_z(dV).
$$
Here $p_T,q_T$ are the record densities and the regular posteriors $P_z,Q_z$ include all pins, all noisy likelihoods and their respective normalizers. Conditional independence in $\mathbb G_T$ is a device for studying the last projection. Replacing that projection by a sample difference costs extra variance.

For $e\notin T$ let $x=U_e=V_e$, orient the six faces as $x a_i^{-1}$ at the tail, $A_e=\beta\sum_i a_i$, $F_e=2\Pi_x A_e$. The three components use $\omega x$ for the standard imaginary units $\omega$ in the common raw frame. Set
$$
 W_e=F_e(U)-F_e(V),\quad G_e(z)=E_{\mathbb G_T}[W_e\mid z]
 =\nabla_e\log(p_T/q_T),\quad I_e(T)=E_{\rho_T}|G_e|^2 .
$$
Indeed each endpoint integral at fixed other evidence is an integral of $e^{2A_e\cdot x}$ against an $x$-independent positive measure. The crossing action at $b$, the source and all other recorded likelihoods miss this exact coordinate. For a measured change of frame use the same isometry on both forces. A different independent orbit choice for each completion could change the record.

For each $z$ mix $P_z,Q_z$ with probabilities $1/2,1/2$ and label $B=+1,-1$ respectively. Denote this expectation by $E_z$. For a filtration of the common hidden filling, let $b_i=E_z[B\mid\mathcal F_i]$, $f_i=E_z[F_e\mid\mathcal F_i]$. Start with just $z$ and end with the filling, without revealing a separate exterior label. Orthogonality of distinct increments gives
$$
             G_e=2E_z[B F_e]=2\sum_i E_z[\Delta b_i\,\Delta f_i].       \tag{1}
$$
All cross terms of this final sum remain in $I_e(T)$. Equivalently, if $D_y$ is the difference of crossing log actions at $y$ and $y_*$, then
$$
 G_e=\int_0^1\operatorname{Cov}_{s,z}(F_e,D_y-S)\,ds,\quad
 \nu_s\propto e^{(1-s)S+sD_y}\nu_{y_*}.
$$
This follows by differentiating the conditional quotient with the entire record at each $s$. The parameter $s$ here is distinct from the mask probability.

## 2. Normalization and free integration by parts

Set $H_e=|F_e|^2-6A_e\cdot x$. In a free bare link $w=e^{2A_e\cdot x}$ one has $\Delta w/w=H_e$ since $\Delta x=-3x$. With smooth positive multiplier $\mathcal L$, integration against Haar gives
$$
 E_{w\mathcal L}H_e=-E_{w\mathcal L}[F_e\cdot\nabla_e\log\mathcal L].
$$
This includes every varying factor outside $w$ in $\mathcal L$. At an exact pin it is inapplicable on the posterior fiber. Instead $\Delta p_T/p_T=E_{P_z}H_e$ on the **record space**, and similarly for $q_T$. Integrating $\Delta\sqrt{p_Tq_T}$ over the exact record coordinate gives
$$
 E_{R_T^P}H_e+E_{R_T^Q}H_e=\tfrac12 I_e(T).
$$
Indeed the divided Laplacian of the square root product equals half the sum of the two divided Laplacians minus $|G_e|^2/4$.

Use the following positive integration functional on arrays, with its linear extension to integrable signed arrays,
$$
 \mathfrak A[X]=\int_0^1\frac{dt}{1-t}\,
 E_{T\sim{\rm Ber}(t)^{\otimes C}}\sum_{e\notin T}X_{e,T}.
$$
For each summand the probability $1-t$ of remaining exact cancels the denominator. In particular $\mathfrak A[1]=J$. The mass of any specified $T$ omitting $e$ is $|T|!(J-|T|-1)!/J!$ by the beta integral. There is no further factor of $t$. The open estimate is
$$
 \mathcal S=\mathfrak A[E_{R_T^P}H_e+E_{R_T^Q}H_e]
 =\tfrac12\mathfrak A[I_e(T)]\ \stackrel{?}{\le}\ C\beta^2\ell^2 .      \tag{21}
$$

## 3. Exactly what a hidden divergence can remove

Let $D$ be any specified subset of the free coordinates of the two completions. Let $\mathcal O$ contain $z$ and all coordinates outside $D$ in both replicas. Write $w_z$ for the product of their true normalized conditional densities on unpinned links. Componentwise let
$$
 \Psi=-w_z^{-1}\operatorname{div}_D(w_z V),\qquad
 \Gamma_e=E_{\mathbb G_T}[W_e\mid\mathcal O].
$$
The vector field coefficients may use all the data in both replicas. Haar integration gives $E[\Psi\mid\mathcal O]=0$. On smooth positive product fibers,
$$
 \inf_V E|W_e-\Psi|^2=E|\Gamma_e|^2
               = I_e(T)+E|\Gamma_e-G_e|^2.                             \tag{2}
$$
All expectations here use $\mathbb G_T$. The first inequality follows from orthogonality. To attain equality, telescope $w_z(W_e-\Gamma_e)$ by successively averaging over the free coordinates of $D$ with Haar. The final average vanishes. For a telescoping term $u$ of mean zero in coordinate $q$ put
$$
 w_z V_a(q)=\int X_a(g)\int_0^1 u(e^{sX(g)}q)\,ds\,dg
$$
where $X(g)$ is a measurable shortest imaginary logarithm. Summed left derivatives in the invariant frame give $\int u(gq)\,dg-u(q)=-u(q)$. Compactness and $|X(g)|\le\pi$ justify differentiation. Sum the fields. This is the product-fiber version of [Integrated Ring's divergence construction, §3](https://github.com/edwinboston1-svg/III/blob/2c1824f3e619b8eb9c388961ddaf9c0819f1bcde/LEAN/aperanton/StoppedRoughRowsAndDivergenceOfTheSignedWilsonScore4D.md).

Centering $W_e$ globally would require adding back $|E W_e|^2$. In this raw frame the mean vanishes for a separate reason. Apply a vertex gauge equal to a common imaginary unit at every vertex incident to a contact link, and identity elsewhere. Every contact link is conjugated. This flips two imaginary coordinates and the corresponding recorded signs. Both full laws and the channel are equivariant, so the midpoint and paired law are invariant with this permutation of records. A force at the tail is conjugated. The common fixed vector of the three such rotations is zero. The argument averages records, and supplies no fixed-record cancellation. A constant gauge generator preserving the posterior density and Haar has identically zero weighted divergence.

For any real $\mathcal O$-measurable probe $Z$ with $E[Z\mid z]=0$ and unit component $f$ of $W_e$,
$$
              E|\Gamma_e-G_e|^2\ge |E[fZ]|^2/E[Z^2] .                 \tag{3}
$$
We construct such a probe with a quantitative bound. The hidden field used to construct it reaches farther than the allowed differentiation support of a trial correction.

## 4. Low-energy boxes under the true lift

Choose the positive facet normal to direction 0 and direction-1 links $e$ with all three transverse coordinates bounded by $\lfloor a/2\rfloor$ in absolute value relative to $v_0$. There are at least $a^3\ge J/320$ of them. Use local coordinates $(s,u)\in\mathbb Z\times\mathbb Z^3$ with origin at the base of $e$ and positive $s$ pointing out. In the box of radius $4m+2$ the contact consists precisely of bases $s=0$. The entire box misses both sources and the held boundary by order $R$.

Let $\Lambda$ contain all off-contact links of the $P$ completion with bases in the box of radius $4m$. Let $E_\Box$ be the sum of $D_p$ over all faces based through radius $4m+1$ about the local origin. This includes every face touching $\Lambda$. Write $\mathcal C$ for $z$ and the complement of $\Lambda$ in the $P$ field, including any noisy contact values. Put
$$
                \tau=m^2\ell^2/\sqrt\beta .
$$
Call $\mathcal C$ good if the minimum of $E_\Box$ in $\Lambda$ is at most $\tau^2/4$. The minimum exists by compactness.

**Claim.** Uniformly for every deterministic mask, the expected number of bad complements among the selected links under $R_T^P$ is $O(J(m+\ell^2)/(m\ell^4))=o(J)$. On every good complement,
$$
         P_z(E_\Box>\tau^2\mid\mathcal C)\le e^{-\beta\tau^2/4}.         \tag{4}
$$

For the first assertion put $B_0=C R^3(1+\log\beta)^2$. The strip estimate applies eventually because $2\lfloor R/2000\rfloor\ge\beta^{20}$. Applied between $a+5m$ and $b$, it puts the ordinary density through $a+5m$ at $y$ within a factor $e^{B_0}$ of that at any other exterior. Indeed the cross ratio bounds log oscillation, and normalization puts zero between the extremes. Average the other exterior under $\mathsf W$. This gives the same upper bound relative to $\mathsf W$ on that region. Applied to $(H+1,a-1]$ and $(a,b]$, it bounds the two contact log oscillations due to the positive inner multiplier and the outer boundary respectively by $B_0$ each. Thus $d_\varnothing\le B_0$ (the sharper strip bound is $\log\cosh(B_0/2)$). These uses have inner radius at least $R/2$, outer radius at most $9R/10$ and width at least $R/16$ eventually.

The two lift divergences to their own endpoints augmented with the same signs add to $2d_T$, by cancellation of the two log odds. Affinity increases under the common channel by Cauchy, hence $d_T\le d_\varnothing$. Projecting $R_T^P$ to the extended region gives entropy relative to $\mathsf W$ at most $3B_0$ by data processing and the density comparison. This step does not replace a midpoint lift by the ordinary law.

For a set $I$ of distinct faces, the [ordinary joint moment theorem, lines 440–444](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean#L440-L444) gives
$$
 \log \mathsf W\exp\big((\beta/48)\sum_{p\in I}D_p\big)
 \le (8+6\log50)|I|/6 .
$$
The side is twice doubled and $\beta\le N$ eventually. The union of the boxes uses at most $C Jm$ faces. Each is counted in at most $C m^3$ boxes since centers lie on a three-dimensional facet. All face links are through $a+5m$. Applying the entropy inequality to the union first gives
$$
 \sum_{e\ {\rm selected}} E_{R_T^P} E_\Box(e)
                        \le C J m^3(m+\ell^2)/\beta .
$$
A bad complement costs at least $\tau^2/4$, proving the first assertion.

Conditionally on $\mathcal C$, all signs, exact pins and the midpoint multiplier are constant in $\Lambda$. The conditional law is the ordinary density $e^{-\beta E_\Box}$ normalized at this complement. A chord change of size $\xi$ in one link changes the sum by at most $12\xi$ by telescoping the six faces. Use caps of radius $\tau^2/(192|\Lambda|)$ around a minimizer for each link. Their product has Haar mass at least $\exp(-C m^4\log\beta)$ by the cubic cap bound, and on it the energy is at most $\tau^2/2$. The probability in (4) is at most $\exp(-\beta\tau^2/2+C m^4\log\beta)$. Now $\beta\tau^2=m^4\ell^4$ proves (4).

## 5. Exterior probe on the positive side of the pinned face

Allow the trial divergence to differentiate off-contact links in both replicas with bases at local sup distance at most $L$. The proof also works if it can differentiate every unpinned link there, on masks having all contacts there exact. In either case all bottom links used below are available in $\mathcal O$. The probe uses only $P$ and $z$. In this section take conditional expectations at a good $\mathcal C$.

Let $i=1$ be the tangential direction of $e$, and choose a unit imaginary $\omega$. Use the scalar 1-cochain with only component $i$ nonzero,
$$
 v_{(s,u),i}=s_+\chi(s/m)\prod_{j=1}^3\chi(u_j/m),
 \qquad \chi(t)=\min(1,(2-|t|)_+).
$$
Write $d$ for oriented lattice coboundary and $d^*$ for its counting adjoint. Thus $|v|\le2m$, $|dv|\le3$. Only positive $s$ links are varied. On all nonbottom links with a vertex $1\le s<m$, $\|u\|_\infty\le L$, one has $(d^*dv)_l=0$. To check this, in the interior $v_i=s$ so the only curvature is the constant $01$ component. The tangential equation differences it in the normal direction, and the normal equation differences it in direction $i$. For a normal link at the bottom or ending at $s=m$ only that tangential difference occurs. At the transverse edge of the specified range the stencil still stays within $L+2\le m$. At $s=0$ the tangential equation need not vanish. Negative-side links give zero. In particular every nonzero coefficient is on a bottom link or on a link outside the differentiation box.

### Frames and the variation

Let $g_v$ be the product along a path from the local origin to a vertex $v=(s,u)$, so that $\widetilde U_l=g_v U_l g_{v'}^{-1}$ for $l=(v,v')$. Paths for the affected faces suffice. For $0\le s<m$ first go to $u$ along the bottom in fixed coordinate order and then vertically to $s$. For $s\ge m$ go along the bottom to $u$, continue in direction $j=2$ to coordinate $3m$, go vertically to $s$, then return along $j$ to $u$. These paths fit in the larger box. They use no positive-height $i$-links. When $s\ge m$ or $\|u\|_\infty>L$ they avoid all differentiable links of the trial box. At the bottom they use only contacts. The detour is needed for measurability of the final probe.

Define a second field $\mathcal V$ by the flow
$$
       U_l(t)=g_v^{-1}\exp(t v_l\omega)g_v U_l
$$
on the varied links. Every frame in this expression stays fixed along the flow. Conditional product Haar is preserved, by fixing the unvaried links first. This is a hidden variation on $\Lambda$, allowed to extend beyond the trial box. Put
$$
 Z_*=\beta\mathcal V E_\Box,\qquad f_P=\langle\omega,F_e(U)\rangle .
$$
Ordinary conditional integration by parts, at fixed $\mathcal C$, gives
$$
 E Z_*=0,\quad E Z_*^2=\beta E\mathcal V^2 E_\Box,\quad
 E[f_P Z_*]=E[\mathcal V f_P]=2\beta E\operatorname{Re} P_{\rm out}.
                                                                        \tag{5}
$$
Here $P_{\rm out}$ is the plaquette beginning with $e$ in the outward $01$ face. Only its opposite $i$-link at $(1,0)$ moves among the detours, with coefficient one and frame the vertical link from the origin. Thus $P_{\rm out}$ changes to $P_{\rm out}\exp(-t\omega)$, and differentiating $2\beta\operatorname{Re}(\omega P_{\rm out})$ gives the last sign and factor. No variation of the pinned link was used.

### An observable approximation to the score

Write $\xi_l=\operatorname{Im}\widetilde U_l$ and take
$$
 Z_0=2\beta\sum_p (dv)_p\,\langle\omega,(d\xi)_p\rangle
     =2\beta\sum_l(d^*dv)_l\,\langle\omega,\xi_l\rangle .               \tag{6}
$$
The second expression is observable in $\mathcal O$. Indeed for either endpoint of a link with nonzero coefficient the path rule uses only the bottom and links outside the differentiation box. The first expression is used only to estimate the error.

On $E_\Box\le\tau^2$, every transformed link on these faces satisfies
$$
                    |1-\widetilde U_l|\le\eta=C m\tau .
$$
For the undetoured paths, commuting a last lattice step to its position in coordinate order uses at most $C m$ elementary squares along strips, with cancellations of inverse steps. Each exchange changes the product in chord distance by the corresponding $\sqrt{D_p}$, by bi-invariance. The change of each endpoint path to the detour uses a rectangle of at most $C m^2$ distinct squares. Applying Cauchy to each strip and rectangle and using $E_\Box\le\tau^2$ proves the claim, including links straddling the frame change. All faces used lie in the energy box.

The following bounds hold on that event,
$$
 |Z_*-Z_0|\le C\beta m^6\tau^2,\qquad
 |\mathcal V^2 E_\Box|\le C m^4,\qquad |f_P|\le C\beta\tau .             \tag{7}
$$
For the first, differentiating $2-2\operatorname{Re}P_p$ inserts $\omega$ at the positive tail of each occurrence, with its orientation sign $\sigma_l$. Cyclicity of the real part gives $2\sum_{l\in p}\sigma_l v_l\langle\omega,\operatorname{Im}P_{p,l}\rangle$, where $P_{p,l}$ is the transformed face cycled to that insertion. Its imaginary part differs from that at the chosen base by at most $C\eta\sqrt{D_p}$ since conjugation is by a product of at most four near-identity factors. Also $\operatorname{Im}P_p=(d\xi)_p+O(\eta^2)$ by expanding the four factors, using the negative imaginary part for inverses. There are at most $C m^4$ affected faces and $\sum_p\sqrt{D_p}\le C m^2\tau$ on them. The score error is at most $C\beta(m^4\eta^2+m^3\eta\tau)$.

For the second bound, replacing all factors by the identity in the first derivative gives $(dv)_p\omega$. The replacement error has norm at most $Cm\eta$. The second derivative of the product has norm at most $C m^2$. Differentiating $|1-P_p|^2$ twice costs at most
$2(|dv|+Cm\eta)^2+C\sqrt{D_p}m^2\le C$
because $m^2\tau=o(1)$. Summing proves the bound. The third bound follows from the six imaginary parts at the pin. Outside this event, $|f_P|\le12\beta$, $|Z_*|+|Z_0|\le C\beta m^5$, and $|\mathcal V^2 E_\Box|\le C m^6$ suffice by (4).

Consequently, uniformly on good complements,
$$
 \begin{aligned}
 \operatorname{Cov}(f_P,Z_0\mid\mathcal C)
 &\ge 2\beta(1-\tau^2/2)-C\beta^2m^6\tau^3-o(\beta)\ \ge\ \beta,\\
 \operatorname{Var}(Z_0\mid\mathcal C)
 &\le C\beta m^4+C\beta^2 m^{12}\tau^4+o(1)\ \le\ C'\beta m^4 .
 \end{aligned}                                                        \tag{8}
$$
For the covariance use (5), then subtract the centered error from (7). For the variance use the second identity of (5). Condition (A) gives $\beta m^6\tau^3=m^{12}\ell^6/\sqrt\beta=o(1)$ and $\beta m^8\tau^4=o(1)$.

### Returning to the paired, normalized law

Use the actual probe
$$
            Z=1_{\{\mathcal C\ {\rm good}\}}\,
                       (Z_0-E[Z_0\mid\mathcal C]).
$$
It is $\mathcal O$-measurable since $\mathcal C\subset\mathcal O$ on the allowed masks. It has conditional mean zero given $z$, even given $\mathcal C$. The $Q$ term in $E[\langle\omega,W_e\rangle Z]$ vanishes by conditional independence given $z$. If $p_{\rm good}$ is the probability of a good complement under $R_T^P$, (8) yields a numerator before squaring at least $\beta p_{\rm good}$ and a second moment at most $C\beta m^4p_{\rm good}$. Thus
$$
            E_{\mathbb G_T}|\Gamma_e-G_e|^2
                        \ge c\,\beta m^{-4} p_{\rm good}.               \tag{9}
$$
The zero-probability case is automatic. In particular this is a dual witness for the **excess** in (2).

## 6. Scheduled price of the excess

Define $\mathcal R=\tfrac12\mathfrak A[E_{\mathbb G_T}|W_e-\Psi|^2]$. The fields may be chosen separately for every link and mask. For differentiation off the contact, integrate just $0\le t\le1/2$. At least half the selected links in expectation remain exact. Subtract the uniform $o(J)$ bad-complement count of §4 before integrating. Equations (2) and (9) imply
$$
                      \mathcal R-\mathcal S\ge c\beta J/m^4.            \tag{10}
$$
For differentiation also in noisy contacts of the box, take $K=4(2L+1)^3$ and integrate $0\le t\le1/(2K)$. The probability that the entire local contact is exact is $(1-t)^K\ge1-Kt\ge1/2$. This includes $e$. Apply the same subtraction at each $t$, using $1/(1-t)\ge1$ for the nonnegative excess. Thus
$$
                      \mathcal R-\mathcal S\ge c\beta J/m^7.            \tag{11}
$$
Relative to the desired $O(n)$ budget the latter price grows at least as $c J/(\beta m^7\ell^2)$. In particular removing exceptional exteriors cannot save this local squared-residual method. These conclusions apply also to any correction with the same zero-conditional-mean property on the specified block.

### The scalar integrand of (21) itself

One can also test the **sum** $Y_e=H_e(U)+H_e(V)$ before taking its record expectation. Here impose the slightly stronger range
$$
                       m^{16}\ell^8=o(\sqrt\beta).                      \tag{B}
$$
For example every fixed radius and every $\alpha<1/32$ in the positive power law above work. If $\Psi$ is now any scalar weighted divergence on the same two local blocks, then
$$
 \boxed{\quad
 \mathfrak A\big[E_{\mathbb G_T}|Y_e-\Psi|\big]\ \ge
 \begin{cases}
 c\beta J/(m^4\ell)&\text{off-contact differentiation},\\
 c\beta J/(m^7\ell)&\text{all unpinned local differentiation}.
 \end{cases}\quad}                                                     \tag{11a}
$$
Even $E|\ E[Y_e\mid\mathcal O]\ |$ in place of $E|Y_e-\Psi|$ obeys this lower bound after summing. This rules out an absolute charge at the local projection of the very scalar in (21). It still allows cancellation in the signed expectation. Here is a proof.

At a good complement repeat integration by parts with the same larger variation, and put $Z_{**}=Z_*^2-\beta\mathcal V^2 E_\Box$. Then $E Z_{**}=0$ and
$$
 E[H_e(U)Z_{**}]=E[\mathcal V^2 H_e(U)] .
$$
This follows from $Z_{**}=\mathcal V^2(e^{-\beta E_\Box})/e^{-\beta E_\Box}$ and preservation of Haar. In the outward face $\mathcal V F_e$ has component $2\beta\operatorname{Re}P_{\rm out}$ along $\omega$, $|\mathcal V^2F_e|\le2\beta$, and $\mathcal V^2(A_e\cdot x)=-\beta\operatorname{Re}P_{\rm out}$. Thus on $E_\Box\le\tau^2$,
$$
 \mathcal V^2 H_e
 =2|\mathcal V F_e|^2+2F_e\cdot\mathcal V^2 F_e+6\beta\operatorname{Re}P_{\rm out}
 \ge 8\beta^2(1-\tau^2/2)^2-C\beta^2\tau-6\beta .
$$
The global absolute bound is $C\beta^2$. In particular $E[H_e(U)Z_{**}]\ge 6\beta^2$ eventually.

To replace this score by the observable $Z_0^2$, note first that
$$
 \left|\mathcal V^2 E_\Box-2\sum_p(dv)_p^2\right|\le C m^6\tau
                \quad\text{on }E_\Box\le\tau^2 .
$$
Indeed the first derivatives of the face products differ from $(dv)_p\omega$ by at most $Cm\eta$ and the terms involving second derivatives cost $C m^2\sqrt{D_p}$ per face. The deterministic sum has zero covariance with $H_e$. By (7)–(8) the conditional $L^1$ error in replacing $Z_*^2$ by $Z_0^2$ is at most $C\beta^{3/2}m^8\tau^2$ up to negligible tails, using the product of the $L^2$ norms of the difference and sum. On the low-energy set $|H_e|\le C\beta^2\tau^2$ and everywhere $|H_e|\le180\beta^2$ for $\beta\ge1$. The tails in (4) absorb all fixed polynomials. The total covariance error divided by $\beta^2$ is therefore at most
$$
 C(\beta^{3/2}m^8\tau^4+\beta m^6\tau^3)+o(1)
    =C(m^{16}\ell^8+m^{12}\ell^6)/\sqrt\beta+o(1).
$$
By (B), $\operatorname{Cov}(H_e(U),Z_0^2\mid\mathcal C)\ge 5\beta^2$ eventually.

For an absolute-moment witness we need a bounded probe. Take $k=\lceil20\ell\rceil$. On each good complement one has
$$
                E|Z_0|^{2k}\le(C k\beta m^4)^k .                       \tag{11b}
$$
Indeed $E Z_*^{2j}=(2j-1)\beta E[Z_*^{2j-2}\mathcal V^2E_\Box]$ by integration by parts for $1\le j\le k$. The good-energy summand is bounded above by $C j\beta m^4 E|Z_*|^{2j-2}$. The absolute contribution of the other summand is at most one eventually, since $(C\beta m^6)^{2k+2}e^{-m^4\ell^4/4}=o(1)$. Iteration gives (11b) for $Z_*$. Use $|Z_0-Z_*|\le C\beta m^6\tau^2=o(\sqrt\beta\,m^2)$ on the low-energy set, and the polynomial bound on the remaining event, to conclude (11b).

Set $D=\min(Z_0^2,C_1 k\beta m^4)$ with $C_1\ge4C$ in (11b). The clipping probability is at most $4^{-k}$. Since $|Z_0|^2\le C\beta^2m^{10}$, the covariance change is $o(\beta^2)$ under (B). Thus
$$
 Z'=1_{\{\mathcal C\ {\rm good}\}}\,(D-E[D\mid\mathcal C])
$$
is $\mathcal O$-measurable, centered given the record, bounded by $C_1k\beta m^4$, and satisfies $E_{\mathbb G_T}Y_e Z'\ge4\beta^2p_{\rm good}$. The $Q$ term drops out by conditional independence. Pairing against $Z'$ gives
$$
 E|Y_e-\Psi|\ge E|E[Y_e\mid\mathcal O]|
                   \ge c\beta p_{\rm good}/(m^4\ell).
$$
Use the same mask integrations as in (10)–(11) to prove (11a). In particular the second price divided by $n$ grows at least as $cJ/(\beta m^7\ell^3)$. Yet the probe pairs to **zero** with $E[Y_e\mid z]$. It cannot witness a large signed value of (21).

## 7. The actual signed projection at increasing distances

The following calculation uses one balanced filling at $z$, as in (1). It identifies the part of the preceding obstruction that disappears. Set $r_*=\lfloor R/40\rfloor$. Center a box at the base of the particular exact $e$. Let $M_0=F_e$ and $M_r$ for $1\le r\le r_*$ be the conditional mean of $F_e$ given $z$ and the whole filling outside the closed box of radius $r$. Neither label is revealed. Write $X_r$ for the positive links at base distance $r+1$ from this base.

**Common conditional kernel.** The entire closed box with one layer to spare misses both crossing actions and every source. No face skips a base layer. Thus $M_r=m_r(z,X_r)$, the same ordinary normalized integral in the box for each label. It uses every pin there and includes every noisy likelihood there. Outside likelihoods are constant at the held filling. In particular
$$
 E_{P_z}M_r=g_P,\quad E_{Q_z}M_r=g_Q,\quad
 G_e=g_P-g_Q=2E_z[b_r(X_r)m_r(z,X_r)],
 \qquad b_r(X_r)=E_z[B\mid X_r].
                                                                        \tag{12}
$$
One may use a filtration in (1) first revealing $X_r$ and then the inside before the rest. The conditional label and force are independent given $X_r,z$, so (12) is exactly the corresponding signed sum. No absolute value has been taken inside it. The two laws of $X_r$ given $z$ include all evidence outside the box as well as the inside partition function. In particular $b_r=(dP_z^{X_r}-dQ_z^{X_r})/(dP_z^{X_r}+dQ_z^{X_r})$ with **normalized** posterior marginals.

Use trace variance of a vector, $\operatorname{Var}Y=E|Y-EY|^2$. Define
$$
 \mathcal V_r=\mathfrak A[E_{\rho_T}\operatorname{Var}_z(M_r)],\qquad
 \mathcal D_r=\mathfrak A[E_{\rho_T}E_z|M_r-M_{r+1}|^2]\quad(0\le r<r_*).
$$
The balanced mean is $(g_P+g_Q)/2$. By total variance and nested orthogonal projections,
$$
 \begin{aligned}
 \mathcal V_r
 &=\frac{\mathcal S}{2}
   +\frac12\mathfrak A[E_{\rho_T}(\operatorname{Var}_{P_z}M_r+
                                          \operatorname{Var}_{Q_z}M_r)],\\
 \mathcal V_{r+1}&=\mathcal V_r-\mathcal D_r .                         \tag{13}
 \end{aligned}
$$
In particular the first term is exactly the target divided by two, at every radius. The entire second term would be lost by treating independent completions as the projected score. For $r\ge1$ this term is exactly the optimal excess in (2) after summing with factor $1/2$ for the full box of unpinned links.

On the masks used for (11), the probe $Z$ is measurable outside the closed box of radius $L$ with $z$ and is centered given $z$ and the outside of the box of radius $4m$ in the $P$ field. The latter sigma-field is contained in $\mathcal C$. Therefore
$$
 E_{R_T^P}\langle\omega,M_L-M_{4m}\rangle Z
                  =E_{R_T^P} f_P Z .
$$
Use (8), Cauchy, and the same mask count. The $P$ term alone in the balanced square gives
$$
                 \boxed{\mathcal V_L-\mathcal V_{4m}\ge c\beta J/m^7.} \tag{14}
$$
The lower bound has now been located **entirely in the telescoping losses**. The conditional mean $G_e$ has canceled from this difference. This is why even very effective local cancellations can leave the final signed question open.

### A uniform bound on the initial variance, including the mask normalization

Here is a direct proof that $\mathcal V_0\le C_\delta\beta J\ell^2$. It supplies the scale for the transmission test below. For a fixed $T$ with $e\notin T$ write $p(w,x),q(w,x)$ for the two densities and $p'(w,u),q'(w,u)$ after a fresh string $u$ with kernel $K_x(u)$. The other evidence $w$ is unchanged. For either lift $D=P,Q$ and every nonnegative cost $Y$ of the completion and old record, evaluated after the replacement by using the true latent $x$, one has
$$
                    E_{R_T^D}Y\le C E_{R_{T\cup\{e\}}^D}Y .             \tag{15}
$$
Here $Y$ cannot select the newly drawn string. To prove it, augment the old lift by that string. The density of the new $P$ lift relative to this joint law is
$$
 \frac{A_T}{A_{T\cup\{e\}}}\left(\frac{q'(w,u)/p'(w,u)}
                                             {q(w,x)/p(w,x)}\right)^{1/2}.
$$
The other replica reverses the odds. Each input log density has chord Lipschitz constant $12\beta$, by comparing the unintegrated bare exponent at fixed other evidence and then integrating.

First, $A_{T\cup\{e\}}/A_T\le C$. Indeed put $\phi=\log(p/q)$ and let $\hat x$ be a nearest sphere point to the vector of coordinate estimates $4\overline{1_+}-2$. For each output apply AM–GM to $p'e^{-\phi(w,\hat x)/2}$ and $q'e^{\phi(w,\hat x)/2}$ and integrate. This bounds the ratio by
$E_{\rho_T K}\cosh((\phi(w,x)-\phi(w,\hat x))/2)$.
Since $|x-\hat x|$ is at most twice the Euclidean estimation error, a union bound and Hoeffding give
$\Pr_x(|x-\hat x|>u)\le8\exp(-nu^2/128)$.
The expectation of $\exp(12\beta |x-\hat x|)$ is bounded uniformly since $\beta/\sqrt n$ is bounded. This follows by integrating its tail after rescaling by $\sqrt n$.

Second, with probability at least $11/12$ conditional on every $x$ the ambient gradient of $\log K_x(u)$ has norm at most $4\sqrt n$. The gradient has mean zero and second moment $\sum_i n/(4-x_i^2)\le4n/3$. The ambient Hessian on the unit ball is diagonal between $-n$ and $-n/9$, by differentiating the sign log likelihoods. On this event for $d=|x'-x|$,
$$
 -4\sqrt n\,d-nd^2/2\le \log(K_{x'}(u)/K_x(u))
                                  \le4\sqrt n\,d-nd^2/18 .
$$
It follows that $p'(w,u)/(p(w,x)K_x(u))$ and its $q$ analogue are each between $c n^{-3/2}$ and $C n^{-3/2}$. For the lower estimate integrate the cap $d\le1/\sqrt n$, for the upper use Haar radial density bounded by $C d^2$ and the Gaussian upper bound with an additional $12\beta d$ in the exponent. Consequently on this event both lift density ratios are bounded below by a constant. Average over the new string at the old completed field to prove (15). No conditioning on future evidence selected by $u$ occurs.

For $Y=|F_e|^2$, force $e$ exact in a Bernoulli mask by removing it. This removes the factor $1/(1-t)$ from the summand of $\mathfrak A$. Compare back to the full mask by (15) whenever $e$ was noisy. The result is
$$
 \mathcal V_0\le \frac C2\int_0^1 E_{T\sim t}
              \sum_{D=P,Q} E_{R_T^D}\sum_{e\in C}|F_e|^2\,dt .
$$
At the original unobserved endpoints each contact row is a bare heat bath given its complement, after the signs have been integrated out. For $r=|A_e|>0$ the axial deficit $u=1-A_e\cdot x/r$ has density proportional to $e^{-2ru}\sqrt{u(2-u)}$ on $(0,2)$. Relative to the gamma law with shape $3/2$ and rate $2r$ the extra factor is decreasing, hence $E e^{ru}\le 2^{3/2}$ by opposite monotonicity. Since $|F_e|^2\le8r^2u\le48\beta r u$, the exponential moment at $1/(48\beta)$ is at most $2^{3/2}$, also for $r=0$. Color by direction and parity of the sum of transverse base coordinates. No face uses two links of a color, and rows of one color are conditionally independent. Hölder over the eight colors gives log moment at $1/(384\beta)$ for the sum at most $(3J/16)\log2$. Apply the entropy inequality for the two lifts, whose divergences sum to $2d_T\le2B_0$. This proves
$$
         \mathcal V_0\le C\beta(2B_0+(3J/8)\log2)\le C_\delta\beta J\ell^2 .
                                                                        \tag{16}
$$
In particular the integral has no extra $\log J$ cost. This volume-scale upper bound uses no fixed price for the noisy contact.

## 8. Two tests for the missing Wilson estimate

### Spatial contraction with the actual evidence

By (13), $0\le\mathcal S\le 2\mathcal V_{r_*}$. For $\mathcal V_r>0$ put $\eta_r=\mathcal D_r/\mathcal V_r$. A zero variance closes the estimate outright. Otherwise
$$
        \mathcal S\le2\mathcal V_0\prod_{r=0}^{r_*-1}(1-\eta_r).
$$
Thus a sufficient condition is
$$
        \sum_{r=0}^{r_*-1}-\log(1-\eta_r)
                \ge \log(J/\beta)-O_\delta(1)
                 =3\log R-\log\beta-O_\delta(1)                         \tag{17}
$$
where the additive bounded error is immaterial. This follows from (16). For instance a local inequality $\mathcal D_r\ge 3\mathcal V_r/(r+c)$ with fixed $c>3$ for all sufficiently large $r$ through $r_*-1$, with a fixed starting radius, would suffice by summing the harmonic series. No such inequality is assumed. The tested form is the conditional variance of $m_r(z,X_r)$ when $X_{r+1}$ is fixed, in the ordinary inner kernel with all its likelihoods, averaged using the two true lifted outer laws. It is independent of any chosen order of revealing the hidden sites.

One elementary transmission bound illustrates the scale problem. For $r\ge1$, the law of $X_r$ at fixed $X_{r+1},z$ uses the common inner integral. Changing the outer shell changes its log weight only on faces crossing from base layer $r$ or $r+1$ inside to layer $r+2$ outside, where layer numbers are distances about the current link. Every such face uses a link of $X_r$. There are at most $6|X_r|$ such faces, each change of log weight at most $4\beta$. Normalization doubles the bound. Holding any fixed pins and signs therefore gives the minorization
$$
 {\rm law}_z(X_r\mid X_{r+1})\ \ge
             \exp(-48\beta |X_r|)\,{\rm law}_z(X_r).
$$
Here $|X_r|=256(r+1)^3+64(r+1)$ counts links, even if some are exact. This follows by comparing any two outer assignments then averaging the second. Taking infima of squared errors about constants gives a conditional variance lower bound with this same factor. Thus $\eta_r\ge\exp(-48\beta |X_r|)$. The sum of the guaranteed log losses from this bound tends to zero, whereas (17) asks for order $\log R$. Even the quantitative drop in (14) only guarantees an absolute amount on much shorter scales. Neither proves (17). This calculation isolates the need for an estimate on transmission of the **specific conditional force**, where a uniform comparison of all shell assignments is very costly.

### Exact signed cancellation and the remaining gauge equations

A part of (21) can be removed at **all** masks. A contact link whose head is incident to no other contact link is a Haar variable independent of the rest of the contact under either endpoint. A gauge rotation at that head fixes every other contact, preserves the source and the held boundary, and acts transitively on the link. Distinct such heads can be rotated separately. There are at least
$$
                   J_0=4[(2a+1)^3+(2a-2)^3]
$$
such links. For each direction take all bases with that coordinate $a$, giving heads outside the shell. Also take bases with coordinate $-a$ and each other coordinate in $[-a+2,a-1]$, giving heads one layer inside. An incoming link in any other direction at the latter head still has base radius at most $a-1$. No outgoing link at either kind of head is a contact. These are disjoint families and $J_0/J\to1/4$.

In exact form the corresponding $G_e$ vanish pointwise. In noisy form their complete sign strings have an identical product of Haar-mixture laws across links at the two endpoints, independent of the other data. The signs **within** one link need not be independent marginally. Thus those links can be integrated out of the record and their mask bits summed out, with the original $dt/(1-t)$ convention unchanged. This removes an actual part of the signed response, leaving order $R^3$ links. The probes of §§4–6 use tangential links outside these families.

More generally take a vertex of the contact graph. For an imaginary generator $u$ at the vertex let $\partial_{v,u}$ act by $x\mapsto e^{tu}x$ on outgoing and $x\mapsto xe^{-tu}$ on incoming links. With $K_l$ the complete noisy likelihood on link $l$, the exact endpoint identity is
$$
 \sum_{\substack{l\notin T,\ l\in C\\l\sim v}}
  \langle G_l,(\partial_{v,u}x_l)x_l^{-1}\rangle
   =(E_{P_z}-E_{Q_z})
          \sum_{\substack{l\in T\\l\sim v}}\partial_{v,u}\log K_l .
$$
Here the derivative inside the expectations acts on the latent link. To prove it transform the exact arguments of each marginal, then change variables by the same vertex gauge on all integrated links. The Wilson density and both sources are invariant. Only the noisy likelihoods vary in the transformed integral. Differentiating the two logarithms gives the equation. At an entirely exact vertex this removes the gauge directions. At a mixed vertex dropping the right side is unjustified. The same reasoning holds in the central strip below since its fixed boundary is far away.

### Signed two-shell response without a local residual

There is a different test that avoids taking a variance of a balanced mixture containing the target. Let $r_\pm=a\pm r_*$ about the original center $v_0$, and let $X=(X_-,X_+)$ be the complete base layers at $r_-,r_+$. The source and held-boundary changes are on opposite sides of these shells. Given $X,z$ the central open strip has the same normalized Wilson law at both endpoints. Denote its vector of mean forces on **all exact links** by $U_T(X,z)$. This is also the gradient of the log central strip evidence in those coordinates with $X$ held. Factors depending on $X$ alone have zero derivative.

For clarity, disintegrate the ordinary law at $y_*$ on the strip including its two edges. Put
$$
 b_-(X_-)=K_{r_- -1,X_-}e^S,\qquad
 b_+(X_+)=\Xi_{r_+,b}(X_+,y)/\Xi_{r_+,b}(X_+,y_*).
$$
$K$ is the normalized ordinary inner filling, and $\Xi$ is the integral on the indicated open-closed outer ring with all faces touching a free link. Constants depending only on exterior data are immaterial after normalization. Indeed no face skips either shell. With $\lambda_z$ the **ordinary posterior at $y_*$** of $X$ using the complete central evidence, the two posterior laws of $X$ are exactly
$$
 \pi_{P,z}=\frac{b_+\,\lambda_z}{\lambda_z b_+},\qquad
 \pi_{Q,z}=\frac{b_-\,\lambda_z}{\lambda_z b_-}.                         \tag{18}
$$
Before conditioning, the corresponding divisors are the ordinary unconditioned mean of $b_+$ at $y_*$ and $z_1(y_*)$. In particular the densities that form $\rho_T$ are the reference record density multiplied by $\lambda_z b_\pm$ divided by the respective unconditioned divisors. These constants belong in the midpoint even though their derivatives vanish. This avoids substituting a posterior mixture with an incorrect prior.

Write $L_X=\log b_+-\log b_-$ and
$$
 \lambda_{s,z}=\frac{b_-^{1-s}b_+^s\,\lambda_z}
                         {\lambda_z(b_-^{1-s}b_+^s)},\qquad 0\le s\le1 .
$$
The interpolation here is after integrating out the core and exterior. The endpoints agree with (18). It need not be the marginal of the full-action interpolation in §1 at intermediate $s$. Differentiating the quotient gives the **vector** identity
$$
 (G_e(z))_{e\notin T}
       =\int_0^1\operatorname{Cov}_{\lambda_{s,z}}(U_T,L_X)\,ds .        \tag{19}
$$
This is (1) after the common conditional averaging. In particular the square is the double integral of the signed inner products at times $s,s'$ in (19). No scalar absolute sum over the two sides, heads, sites or martingale increments is required. For this step the two posterior measures, and no independent reweighting of their individual sites, determine the signed response.

The strip input applies between $H+1$ and $r_- -1$, and between $r_+$ and $b$. The first width is $3R/40+O(1)>R/16$ eventually. By the same normalized comparison as in §4, $\operatorname{osc}L_X\le2B_0$. This bounds the integrated score variance at **every** $z$,
$$
 \int_0^1\operatorname{Var}_{\lambda_{s,z}}L_X\,ds
       =\pi_{P,z}L_X-\pi_{Q,z}L_X \le 2B_0.
$$
The equality follows by differentiating the mean. The quantity on the right before the inequality is also the Jeffreys divergence on the pair of shells at this fixed record.

For a sufficient estimate with no unknown $G_e$ on its right, put
$$
 K(s,z,T)=\big\|\operatorname{Cov}_{\lambda_{s,z}}(U_T,U_T)\big\|_{\rm op}
$$
and use zero for the empty vector. Test (19) against a unit vector, apply covariance Cauchy and then Cauchy in $s$. Taking the supremum gives
$$
 \boxed{\quad \mathcal S\le B_0
    \int_0^1\frac{dt}{1-t}\,E_{T\sim t}E_{\rho_T}\int_0^1 K(s,z,T)\,ds .\quad}       \tag{20}
$$
The covariance here is of a **conditional mean after integrating the central strip**, using one normalized law at a time. A smaller sufficient integrand in (20) is $|\operatorname{Cov}(U_T,L_X)|^2/\operatorname{Var} L_X$, zero at zero variance, by the same Cauchy inequality in $s$. This retains precisely the direction of the two boundary weights. Equation (19) also permits cancellations between different $s$ before squaring.

A bound $O_\delta(\beta^2/J)$ on the integral multiplying $B_0$ would suffice. For example $E_{\rho_T}\int_0^1 K\,ds\le C\beta/J$ for every nonempty exact set suffices, since
$$
     \int_0^1\frac{1-t^J}{1-t}\,dt=\sum_{k=1}^J\frac1k=O_\delta(\beta).
$$
Only the integrated bound is needed in (20). A bare polar coupling or an estimate of the conditional noise at a single hidden link does not prove it. The operator test is sufficient and can be stronger than necessary if the source direction is atypical. In particular no lower bound for the operator norm or for the local excess disproves (21).

## 9. Scope of evidence and current status

* The fixed exterior tests on the WQ916 annulus at radii $R+1$ through $2R-1$ are already decided at $y$ or $y_*$. They do not move under the box variations. The maximizer stays the original uncut one. All bounds above use the uncut contact comparison. They hold for any retained initial exterior, without transferring the probability of a fixed exterior test to the maximizer.
* A new moving cut changes the law. If $\tau_P(z),\tau_Q(z)$ are the two conditional retention probabilities, record densities acquire factors $\tau_D(z)/E_D\tau_D$. Wherever smooth and positive the new score gains $\nabla\log\tau_P-\nabla\log\tau_Q$. Recompute the midpoint, both lift densities and the central kernel. A moving indicator requires the corresponding weak boundary term or a zero-flux field. The orthogonality half of (2) still holds under zero flux. The attainment proof needs the specified smooth free products. A restriction wholly outside a varied box may be fixed in the conditional proof, but the averaged entropy and bad-count estimates must still be established for the new lifts. A simultaneous moving clean-star deletion is not covered.
* If an extra multilevel read depends on a varied link, its full normalized log likelihood contributes to the integration by parts, including any path and denominator derivatives. Equations (4)–(8) use the fine hybrid of (21) with no such extra read. The reported fixed-depth 192-path forcing result on a buffered outside has different data. It supplies no bound on (17) or (20).
* Integrated Ring's [projected score](https://github.com/edwinboston1-svg/III/blob/84e48a50134b597d92572511f0bce8e3d4904718/LEAN/aperanton/SphericalTransportAndTheProjectedWilsonScore4D.md) differentiates the physical action path. The [entropy comparison](https://github.com/edwinboston1-svg/III/blob/facdf2d5f8eeaf9151b2e45089dbad528d53274e/LEAN/aperanton/EntropyOfTheTwoGrowingWilsonHeadsBeforeAndAfterProjection4D.md) bounds an integrated scalar response. The [two integration by parts site estimate](https://github.com/edwinboston1-svg/III/blob/b5e59ea47f850384e00a822140ffb6212e4a43f4/LEAN/aperanton/TwoIntegrationsByPartsForTheWilsonElectricMagneticSite4D.md) uses an ordinary protected filling. The outstanding estimate here involves a spatial derivative of the central integral with the actual record, tested against the normalized boundary response. None of those bounds transfers to it by disintegration alone.

* I also checked the later III main snapshot [f527b2be90](https://github.com/edwinboston1-svg/III/commit/f527b2be90d62fd254f1927b03c4af5c426dd7eb). The [rough-event recursion](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/AnEventWithRoughPlacesIsRareAsSoonAsTheSameEventWithoutOneIs4D.lean) assumes an every-complement ball probability for its resampling implication. Equation (4) has a good-complement restriction. The [repair kernel](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/KernelThatRepairsSmallClustersFirstHasTheLawsOfABlockStep4D.lean) and [isolated repair geometry](https://github.com/edwinboston1-svg/III/blob/f527b2be90d62fd254f1927b03c4af5c426dd7eb/LEAN/aperanton/Aperanton/RepairsAtIsolatedPlacesLeaveARegionCleanOrUntouched4D.lean) concern a modified block operation. They do not identify its conditional force with the unrepaired contact under (18).

The proved upper order for (21) here remains $O_\delta(\beta J\ell^2)$. The new obstruction concerns local corrections before the last projection. The precise outstanding scale can be tested by (17) or (20), or directly by the squared signed response (19). It would suffice to achieve the required bound outside ordinary exterior mass $C_{h,\delta}e^{-\gamma R}$ with fixed constants eventually for both heads and signs. The results here use no such deletion. A noisy contact margin, site decay, induction uniform in depth and a continuum gap remain separate obligations.

This is a paper argument. No Lean verification or shared build is claimed. As an auxiliary check, exact integer evaluation of the stencil after scaling $v$ by $m^4$ at $L=1,2,4$ found no nonzero coefficient incident to the prohibited positive-height vertices and gave the bottom coefficient $-1$ after rescaling. The general stencil argument is in §5.
