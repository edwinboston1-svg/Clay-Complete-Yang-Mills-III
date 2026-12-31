# Projected Wilson heat baths and the price of rough contact rows

27 December 2026. Paper proofs on the finite fundamental SU(2) law. The ordinary exponential moments in Lean are identified separately in §9. Opening source revision `615c4ab5cb2ede9106458465a810b7eafc3e7b18`.

The one-sided comparison only needs the ordinary staple length. At every sufficiently late physical cutoff, rough rows can be included in a curvature discrepancy estimate with a bounded coefficient outside ordinary mass $e^{-\gamma R}$. The discrepancy needs a moment slightly above its first moment. The excess order can vanish. Gauge minimization over the prefix stabilizer is legitimate after simultaneous Haar averaging.

Independent hidden completions, even with optimal local gauge alignment, pay at least a constant times $R^3$ in absolute face costs and at least a constant times $R^3/\beta^2$ in actual latent row divergences. The integrated divergence can be smaller. Neither fixed projected price nor $R^{-5}$ site decay follows.

## 1. Physical experiment

Use the conventions of [the ring proof, §§1 and 6](ContactEntropiesFromWilsonStripsInAnAnnulus4D.md). On periodic $N^4$ take product probability Haar, unit quaternions and ordinary density proportional to $\exp(2\beta\sum_p\operatorname{Re}U_p)$, one increasing pair per base. Put
$$
 D_p=|1-U_p|^2=2d_p,\quad d_p=1-\operatorname{Re}U_p .
$$
Thus $d_p$ uses the half trace. Radii use the periodic sup distance of the **base** of each positive link to $z$. The normalized ordinary ball expectation $K_r$ holds all links beyond $r$. Use $h=(1,k,l)$ with $(k,l)=(1,2),(2,3)$, both $\epsilon=\pm1$ and
$$
\begin{aligned}
 E_h(v)&=8\operatorname{Im}U_{01}(v)\cdot\operatorname{Im}\big[
 U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1}-U_{kl}(v)\big],\\
 \psi_h(v)&=E_h(v)-\mathsf W E_h(0),\qquad u=\epsilon\,32R/c_h,\\
 H&=\lfloor R/2\rfloor,\quad L=H+1,\quad d=L^4,\qquad
 S=u\sum_{v\in z+[0,H]^4}\psi_h(v).
\end{aligned}                                                        \tag{1}
$$
Keep this centering in every tilt. All source links have radius at most $L$. In particular $|E_h|\le16$, $|\psi_h|\le32$.

Suppose $4\mid N$, $R\ge10^5$, $N>8R+8$, $1\le\beta\le N$. For asymptotics fix
$$
 a_m=\ell_{\rm conf}/(2^m M_1),\quad K(m)\ge m,\quad N=2^{1+K(m)+m}M_1,\quad
 R=\lfloor\delta/(16a_m)\rfloor,\qquad
 \beta=c_1\log R+O_\delta(1+\log\log R),\quad c_1>0.
$$
Positive $c_h,r_*$ and the requested prices and rates precede the choice of head and $0<\delta\le r_*$. For tuples fix $n\ge1$, the ordered labels and $\delta$, then allow an exceptional prefactor and onset. Require every later level, all placements with $a_m d_\infty(z_i,z_j)\ge\delta/3$ and all signs on a common good event per placement. There is no uniform onset in arbitrary $n$ here.

Let $a=\lfloor3R/5\rfloor$, $b=\lfloor4R/5\rfloor$. Order the $J=4[(2a+1)^4-(2a-1)^4]$ contact links at radius $a$ deterministically. Let $y$ denote the exterior beyond $b$, $\pi$ its ordinary law. If $W_y(U)$ is the Wilson log weight of all faces meeting the ball through $b$, set
$$
 D_s(y)=\int e^{W_y(U)+s S(U)}\,dU,\quad
 z_s(y)=D_s(y)/D_0(y),\quad d\nu_y^s=e^{W_y+sS}dU/D_s(y),\quad \nu_y=\nu_y^0.
$$
For each sign fix a maximizer $y_*$ of $z_1$ by continuity on the compact exterior. The global tilted exterior is $z_s(y)\pi(dy)/\int z_s\,d\pi$. A deletion under $\pi$ need not have the same price under it.

For contact $C$ put $Q_y=\nu_y^C$, $\mu=Q_{y_*}$, $P=(\nu_{y_*}^1)^C$, $T=dP/d\mu$, $f_y=dQ_y/d\mu$. No face skips a layer, so given $C$ the ordinary interior through $a-1$ is independent of outer links. Hence
$$
 T(C)=K_{a-1,C} e^S/z_1(y_*),\qquad
 \frac{z_1(y)}{z_1(y_*)}=\int T f_y\,d\mu
 \ge\left(\int\sqrt{T f_y}\,d\mu\right)^2
 \ge e^{-D(Q_y\Vert P)}.                                                \tag{2}
$$
Use Cauchy–Schwarz and Jensen under $Q_y$ applied to $\sqrt{T/f_y}$. We use ordinary-first KL. The reverse direction also suffices in (2).

## 2. One ordinary staple length suffices

Let $p_A(q)=\exp(2A\cdot q-\Psi(A))$ relative to probability Haar with $\Psi=\log\int e^{2A\cdot q}dq$. For $r=|A|$, $t=2r$, the axial coordinate $X$ has density proportional to $e^{tx}\sqrt{1-x^2}$. Integrate the derivative of $e^{tx}(1-x^2)^{3/2}$ to get
$$
 E_tX=t v(t),\qquad v(t)=\tfrac13 E_t(1-X^2),\qquad v(0)=1/4.
$$
The density of $|X|$ is tilted by $\cosh(t|X|)$. Its log derivative in $t$ is increasing in $|X|$ since $u\tanh(tu)$ increases for $u\ge0$. Thus $v$ is nonincreasing by the covariance of oppositely ordered functions. Also $v(t)\le1/t$ for $t>0$. Therefore $\nabla\Psi(A)=4v(2r)A$ and $\Psi$ as a function of $|A|^2$ is concave with derivative $2v(2r)$, including the right derivative at zero. Its tangent gives
$$
 D(p_A\Vert p_B)=\Psi(B)-\Psi(A)-\nabla\Psi(A)\cdot(B-A)
 \le 2v(2r)|A-B|^2\le\min(1/2,1/r)|A-B|^2 .                           \tag{3}
$$
At zero take $1/r=+\infty$. Equality in the first inequality holds at equal lengths. The transverse and axial Hessian eigenvalues are $4v$ and $4(v+tv')$. The proposed $32/r$ Hessian and $16/m$ segment bounds follow with slack. The segment can cross the origin in (3).

At $e=(x,x+\hat i)$ orient each incident face to start with this link at $x$, inverting the loop when necessary. Write $P_j=q S_j$, $a_j=S_j^{-1}$, $A=\beta\sum_{j=1}^6 a_j$. Then $\operatorname{Re}P_j=q\cdot a_j$. All $d_j\le d_0$ implies $A\cdot q\ge6\beta(1-d_0)$. For a second clean field with old link $v$, $B\cdot q\ge6\beta(1-d_0-|q-v|)$. Telescoping three-factor staples gives $|A-B|^2\le18\beta^2\sum_{\rm occurrences}|U_f-V_f|^2$. Thus $288\beta/c$ on a segment of minimum length $c\beta$ suffices. Formula (3) gives $18\beta/c$ if $|A|\ge c\beta$ alone.

For any common evaluation link $q_0$ put
$$
 F=\sum_j|q_0 S_j-q_0 S'_j|^2=\sum_j|a_j-a'_j|^2,\quad
 w(A)=\min(3\beta,6\beta/|A|).
$$
Cauchy on six vectors gives
$$
 D(p_A\Vert p_B)\le\beta w(A) F,\qquad
 |A|\ge6\beta(1-d_0)\ \Longrightarrow\ w(A)\le(1-d_0)^{-1}\quad(0<d_0<1). \tag{4}
$$
This does not condition old links to be equal. The worst cap is $72\beta^2$ by $|A-B|\le12\beta$ and also $48\beta$ by oscillation of $2(A-B)\cdot q$.

## 3. Equilibrium reveal and posterior subtraction

Let $\mathcal H_i$ reveal the first $i$ contact links. At prefix $\omega=C_{<i}$ take any measurable coupling $\Gamma_{i,\omega}$ of the two conditional completions from $\nu_y$ and $\nu_{y_*}^1$. Integrate all unrevealed variables including the old link. Given all other links its redraw is bare because $e$ and all its incident faces are far from the source and prescribed exterior. Thus the two next densities are
$$
 p_i(q)=\int p_A(q)\,d\Gamma,\qquad q_i(q)=\int p_B(q)\,d\Gamma .
$$
The staples have their **posterior** distributions. The latent law with the old link removed includes its partition factor $\exp\Psi(A)$ or $\exp\Psi(B)$. At every prefix the conditional laws come from the full positive Haar integrals divided by their own prefix masses. Conditioning on the old link as a common value instead would change those laws.

Put $d\Gamma^A_q=p_A(q)d\Gamma/p_i(q)$ and $d\Gamma^B_q=p_B(q)d\Gamma/q_i(q)$. The chain rule in both orders gives
$$
 D(Q_y\Vert P)=
 \sum_i E_{Q_y}\left[
  \int D(p_A\Vert p_B)d\Gamma_{i,\omega}
  -\int p_i(q)D(\Gamma^A_q\Vert\Gamma^B_q)dq\right].                     \tag{5}
$$
Indeed the joint laws have common latent marginal $\Gamma$ and different redraws. This works even for singular couplings. Each bracket is nonnegative.

For a deterministic sweep the usual path KL instead adds initial KL and divergences of transition kernels at a common path history. Coupling initial fields as latent data and comparing runs with a common sequence of output values also gives an upper bound for the output record by dropping the posterior subtraction. Arbitrary different past outputs cannot be inserted in that chain rule. A sweep visiting source links must use
$$
 \frac{p_A(q)\,e^{s S(U^{e\leftarrow q})}\,I(U^{e\leftarrow q})\,\mathcal L(U^{e\leftarrow q})}
 {\int p_A(v)\,e^{s S(U^{e\leftarrow v})}\,I(U^{e\leftarrow v})\,\mathcal L(U^{e\leftarrow v})\,dv}
$$
with the actual retention indicator $I$ and history likelihood $\mathcal L$ if present. Hard constraints can destroy mutual absolute continuity. A sweep from a common start needs a convergence estimate. Equation (5) uses stationary laws directly.

## 4. Admissible gauge alignment and closing edges

Write $e=(x,x')$ and let $q,v$ be old link values. For a separate pair of updates, set $g_x=h$, $g_{x'}=q^{-1}hv$ in the second field. Its old edge becomes $q$ and its based faces become $hP'_jh^{-1}$. Given the old pair this is a fixed change of coordinates on the two fresh draws. Coupling there and rotating back gives the correct bare marginal. One can compare the increments based on the old edges in these frames. This alone does not compare the two outputs in a single observed frame.

For the contact comparison use the compact group $\mathcal G_\omega$ of gauges supported on vertices of the contact graph, preserving every already observed edge. The action is $U_{xy}\mapsto g_x U_{xy}g_y^{-1}$. All incident links are free of exterior pins at $b$, all faces keep their traces, the two sources are invariant, and each completion law is invariant under $\mathcal G_\omega$ by Haar disintegration. This remains true for a gauge-invariant charge restriction with positive conditional mass. For any other history require invariance of its likelihood as well. In particular noisy individual coordinate measurements can break the symmetry.

**Orbit coupling.** Sample any preliminary coupling of the two completions. For that pair choose $g\in\mathcal G_\omega$ minimizing the desired continuous discrepancy between $U$ and $gV$. Then sample $k$ Haar on $\mathcal G_\omega$ and output $(kU,kgV)$. Conditional on the pair, the second marginal is uniform on the orbit of $V$ by right invariance of Haar. The first is uniform on the orbit of $U$. Averaging recovers the original conditional marginals. Any cost invariant under simultaneous gauge change retains its optimized value. Thus (5) permits even field-dependent minimization in this form. For measurability, choose a fixed spanning forest of the prefix. In each component a root value determines the gauge everywhere by path transport. It must centralize all rooted loop products. For SU(2) the choices are the whole group, the circle about the first nonzero imaginary axis when all axes are parallel, or the center if two are nonparallel. These are Borel tests with explicit Haar sampling. Countable dense searches in these parametrizations give measurable arbitrarily close minima. Passing to the infimum suffices in inequalities. An exact measurable choice follows also by nested closed coordinate boxes intersecting the compact minimizing set, testing the minimum on each box by compact projection of the closed graph of the constraints and objective sublevels.

When $x,x'$ are in separate tree components the two endpoint gauges are free. In fact the next marginal is Haar in both laws, by invariance under arbitrary left multiplication. In spanning-forest-first order every forest edge therefore costs **zero** in (5).

For a previous path with product $W$ from $x$ to $x'$ one must have $g_x=h$, $g_{x'}=W^{-1}hW$. To compare two different frames replace this by $W_U^{-1}h W_V$ when mapping $W_V$ to $W_U$. Put $L_U=q W_U^{-1}, L_V=v W_V^{-1}$. The new edge mismatch is $|L_U-hL_Vh^{-1}|$. For one path and unrestricted $h$, its squared minimum is $4\sin^2((\theta_U-\theta_V)/2)$, $\theta=\arccos(\operatorname{Re}L)$. Indeed conjugation realizes every rotation of the imaginary parts while fixing the scalars. In the actual prefix $W_U=W_V$. Other previously closed cycles must be centralized in their root frame. Two noncommuting products restrict the centralizer to $\{\pm1\}$. A generic closing edge cannot be pinned to a common old value. Already on the last edge of a square the conditional trace has a continuous distribution.

Since $a_j=\bar P_j q$, triangle and Cauchy give
$$
 |A-B^g|^2\le12\beta^2
 \left(\sum_j|P_j-hP'_jh^{-1}|^2+6|L_U-hL_Vh^{-1}|^2\right).             \tag{6}
$$
Thus in (4) one may replace $F$ by **twice** the parentheses minimized over admissible gauges. With a single path and no cycle restrictions, minimize the weighted rotation error on the seven imaginary-vector pairs with weights $1,\ldots,1,6$, retaining the squared scalar differences. For $M=\sum_j w_j v_j u_j^\top$ with vectors $u_j,v_j$ from the first and second fields, maximize $\operatorname{tr}(O M)$ over $O\in SO(3)$. In an SVD $M=U\Sigma V^\top$ take $O=V\,\mathrm{diag}(1,1,\det(V^\top U))\,U^\top$ in decreasing singular order. The determinant correction is optimal because an orthogonal matrix of determinant $-1$ has trace at most one and every diagonal entry is at most one. With fewer allowed rotations use that subgroup instead. Traces alone fail to record the relative angles. A sharper comparison minimizes $|A-B^g|^2/(6\beta^2)$ directly, keeping the sum before squaring. For a single path this uses just the two quaternions $A W^{-1},B W^{-1}$.

These choices are conditional couplings for the successive terms of (5). No product of incompatible gauge changes is applied to an observed history.

## 5. Paying ordinary roughness on this shell

Here is the interface to the ordinary one-shell calculation. It uses the proved joint bound directly, with no strengthening of the chessboard root. Define the badness count and constant
$$
 B_*=\sum_{e\in C}\mathbf1_{\{|A_e|<6\beta(1-d_0)\}},\qquad
 s_0=8+6\log50,\quad 0<d_0<1.
$$
For $k$ specified distinct bad rows the six incident $D_p$ sum to more than $12d_0$ per row, since $A_e\cdot U_e\le |A_e|$. Their union contains at most $6k$ faces with multiplicity at most four. Thus its distinct charge exceeds $3kd_0$. By `joint_moment` and Markov the probability is at most $q_*^k$, $q_*=\exp(s_0-\beta d_0/16)$. The face set for each test is deterministic. Expanding the product generating function,
$$
 \mathsf W e^{\lambda B_*}\le(1+(e^\lambda-1)q_*)^J,\qquad\lambda\ge0.      \tag{7}
$$
Let $b_y=E_{\nu_y}B_*$. Jensen under the ordinary filling, then Markov under $\pi$, at $\lambda=\beta d_0/32$ gives, except on $\pi$-mass at most $e^{-\gamma R}$,
$$
 \frac{b_y}J\le \eta_R=
 \frac{32}{\beta d_0}\left(e^{s_0-\beta d_0/32}+\frac{\gamma R}J\right).     \tag{8}
$$
This is a conditional **mean count** at a good exterior. It is common to both heads and both signs. It does not give a simultaneous claim of cleanliness on all prefixes.

For each row couple completions as in §3, optionally using §4. Denote expectation over uniform row, ordinary prefix and coupled completions by $\mathcal A_y$. Its ordinary marginal row law is exactly the corresponding marginal of $\nu_y$ by the tower property. Hence for $p>1$, $p'=p/(p-1)$,
$$
 D(Q_y\Vert P)\le \beta J
 \left[(1-d_0)^{-p}+(3\beta)^p\eta_R\right]^{1/p}
 (\mathcal A_y F^{p'})^{1/p'}.                                           \tag{9}
$$
This follows by Hölder in (4) after dropping the posterior subtraction. Here $F$ may also be the normalized coherent cost $|A-B|^2/(6\beta^2)$, or the upper cost from (6) in its domain. A second valid price is $\beta J(1-d_0)^{-1}\mathcal A_y F+48\beta J\eta_R$. This last error estimate need not be small. Even the $\gamma R/J$ term in (8) would cost $1536\gamma R/d_0$. There is no such additive exception price in (9).

For fixed $d_0,\gamma>0$ set $\kappa=\min(d_0/64,1/c_1)$. Since $J\asymp R^3$, (8) gives $\eta_R\le e^{-\kappa\beta}$ eventually at each fixed $\delta$. Take $p=\kappa\beta/(2\log(3\beta))>1$. The bracket to the $1/p$ power in (9) is at most $2/(1-d_0)$ eventually and tends to $1/(1-d_0)$. Thus the following **unproved** physical coupling estimate would suffice at a fixed price:
$$
  (\mathcal A_y F^{p'})^{1/p'}\le \frac{K}{\beta J}
  \quad\text{outside ordinary mass }C_{h,\delta}e^{-\gamma R}.              \tag{10}
$$
The exponent $p'=1+O((\log\beta)/\beta)$ still matters. Using only $F\le24$ and a first moment at that scale can lose $(24\beta J/K)^{1/p}$, a growing power of $\beta$. The exact weighted first moment $\beta J\mathcal A_y(wF)\le K$ is another sufficient test. No uniform tilted roughness, independent sample requirement or infinite-time equilibration is used in (9).

**Charge cuts.** For the exterior cube cut take $k_c=\lceil R^{1/4}\rceil$ or $\lfloor R/8\rfloor$, $v_c=6 k_c^4$. Use every translated cube of $k_c+1$ vertices per side contained in the shell of bases $R+1,\ldots,2R-1$, summing faces over the aligned $k_c^4$ bases. $G^-$ requires every sum $\le48(s_0/6+4)v_c/\beta$ and $G^+$ doubles this bound. These tests read only $y$ for a single slot. At retained $y$ the conditional completions, stabilizer and bare contact rows are unchanged. Ordinary deletion under $\pi(\cdot\mid G^+)$ costs at most $e^{-\gamma R}/\pi(G^+)$. A union bound from `joint_moment` gives $\pi((G^-)^c)\le(4R+1)^4e^{-4v_c}$ for one slot. Translate and union for separated slots, whose cuts also miss one another's inner balls. Preserve the uncut maximizer for (2) even if that anchor fails the cut. If maximizing over retained exteriors only, redo $P,\mu$ at that maximizer.

In a global retained law the denominator is $\mathsf W(e^S\mid G^+)=\mathsf W e^S\,\mathsf W_1(G^+)/\mathsf W(G^+)$ with $\mathsf W_1=e^S\mathsf W/\mathsf W e^S$. At a larger radius whose filling can affect the cut use the corresponding **conditional** survival ratio. A gauge-invariant cut reading the current link keeps the orbit argument when the posterior exists, but inserts a restriction and a new normalizer in its redraw. Equations (3)–(9) for bare kernels are not thereby available. In particular (8) does not pay survival in a changed law.

## 6. An independent-completion obstruction in the true conditional law

The following estimates are uniform in the prefix, with ordinary exterior as in (8) only where explicitly used. At each prefix start with independent conditional completions. They may undergo optimal pair-dependent gauge alignment and simultaneous Haar randomization. We show lower bounds for the costs **before** the subtraction in (5).

### A free neighbor and quantitative spread

Each contact edge has an unobserved neighbor $f$ in exactly one staple. In lifted coordinates centered at zero, for $e=(x,x+\hat i)$ first suppose the terminal vertex has radius different from $a$. Use the positive $j$-link there in the forward $(i,j)$ face, $j\ne i$. Otherwise some transverse coordinate $x_j$ equals $\pm a$. Indeed, with all transverse coordinates smaller the two consecutive $i$ coordinates cannot both have magnitude $a$. Use the parallel $i$-link at $x+\operatorname{sign}(x_j)\hat j$ in that transverse face. In both cases the base of $f$ has radius $a\pm1$, so no contact prefix reads it. The six three-link words are disjoint in links on this torus. Its star misses the source, the exterior beyond $b$, and the exterior charge cut. The statement holds at **every** prefix, including the last.

Given all other links, including the old $e$, the selected staple $a_j$ has the law of a Haar quaternion tilted by $e^{t n\cdot q}$ with $0\le t\le12\beta$, $|n|=1$, since the word is an isometry in $U_f$. This applies in either completion with its actual normalization. For every fixed axis $u$, both $\theta=\arccos(u\cdot q)$ and $X=u\cdot q$ have densities bounded respectively by
$$
 C_0\sqrt{1+t},\qquad C_0(1+t),\qquad C_0=400 .                            \tag{11}
$$
Here is a verification. Set $\alpha=\arccos(u\cdot n)$ and $b_0=8/(3\pi^3)$. A chord cap of radius $(1+t)^{-1/2}$ about $n$ gives normalizer at least $b_0(1+t)^{-3/2}e^{t-1/2}$ by integrating $(2/\pi)\sin^2\theta$ up to that angle. The conditional Haar direction on the transverse two-sphere has uniform axial coordinate on $[-1,1]$. Its exponential integral is $\sinh v/v\le e^v\min(1,1/(2v))$, $v=t\sin\theta\sin\alpha$, by continuity at zero. Thus after division the two densities are bounded by
$$
 \frac{2e^{1/2}}{\pi b_0}(1+t)^{3/2}
 e^{-2t(\theta-\alpha)^2/\pi^2}\sin^j\theta\,\min(1,1/(2v)),\qquad j=2,1.
$$
For $t\ge1$, if $\sin\theta\le2\sin\alpha$ the last factors for $j=2$ are at most $1/t$. Otherwise $\sin\theta\le2|\theta-\alpha|$, giving at most $2\pi^2/(et)$ including the Gaussian. For $j=1$, take the square root of the $j=2$ estimate since the extra factors are at most one. For $t\le1$ bound them by one. This proves (11).

### Even optimal rotations leave an extensive face cost

Select any other staple $a_l$ and let $\theta_U=\arccos(a_j\cdot a_l)$, with $\theta_V$ defined likewise. These angles are gauge invariant, also equal to the angles between corresponding pairs of based faces because inversion and multiplication by the old link are isometries. Holding $V$ and all of $U$ except $f$ fixes the comparison angle and the other axis. By (11),
$$
 \Pr\left\{|\theta_U-\theta_V|\ge
 \frac1{4C_0\sqrt{1+12\beta}}\ \middle|\ \omega\right\}\ge\tfrac12 .
$$
For any rotations of the two pairs the angle difference is at most the sum of the two inter-field geodesic distances. Each is at most $\pi/2$ times its chord. Thus for the optimized six-staple sum $F$, and even for the unconstrained minimum of the six actual based-face discrepancies,
$$
 E[F\mid\omega]\ \ge\ \frac1{16\pi^2 C_0^2(1+12\beta)} .                 \tag{12}
$$
The same proof holds for independent completions at two prescribed old links. Since $w(A)\ge1$, multiplying the six-face cost by $\beta$ and summing a positive fraction of the rows costs $\Omega(J)$. This cannot be repaired by omitting just the forest. Indeed the side $x_0=a$ contains at least $a^3$ edge-disjoint unit squares using axes 1 and 2 and every second start there, so at least $a^3$ links close a path in any order.

### Keeping the six vectors summed still overpays with independent draws

Write $T_U=|A|/\beta=|s+a_j|$ with $s$ the sum of the other five. On $T_U\ge4$ one has $|s|\ge3$. Given the other links and $V$, use (11) on the axis $s/|s|$. The change of variable from $T_U$ to the scalar coordinate has derivative $T_U/|s|\le2$. Therefore, for $\varepsilon=1/(208C_0)$,
$$
 \Pr\{T_U\ge4,\ \big||A|-|B|\big|\le\varepsilon\mid\omega\}
 \le4C_0(1+12\beta)\varepsilon/\beta\le1/4 .                           \tag{13}
$$
At exteriors satisfying (8) with $d_0=1/3$, for all sufficiently late levels the ordinary average probability of $T_U<4$ is at most $1/4$. Hence on at least half the mass of uniform rows, prefixes and completions the lengths differ by at least $\varepsilon$. This conclusion survives arbitrary endpoint rotations. For a prespecified subset of $J'\ge cJ$ rows use $J\eta_R/J'\le1/4$ after enlarging the onset.

The true latent divergence is minimized for parallel parameters at fixed lengths by the exact Bregman formula. The radial second derivative is $4\operatorname{Var}_t X$. Put $Z=1-X$, whose density is proportional to $e^{-tz}\sqrt{z(2-z)}$ on $[0,2]$. Its integral before normalization is at most $8(1+t)^{-3/2}$. For $t\le1$ use $\pi/2$, otherwise integrate $\sqrt{2z}e^{-tz}$ to infinity. Each of $[1,2]$ and $[3,4]$ divided by $4(1+t)$ has probability at least $1/(64e)$ by the lower integrand $e^{-1}/(2\sqrt{1+t})$ there. Their separation is $1/(4(1+t))$. Taking half the expected squared difference of two copies proves
$$
 \operatorname{Var}_t X\ge\frac{c_0}{(1+t)^2},\qquad c_0=\frac{1}{16(64e)^2}.
$$
Taylor integration between the parallel lengths gives, even after optimization,
$$
 \sum_i E_{Q_y}\int D(p_A\Vert p_{B^g})\,d\Gamma^{\rm ind}_{i,\omega}
 \ \ge\ \frac{c_0\varepsilon^2 J}{(1+12\beta)^2}.                       \tag{14}
$$
For a feasible gauge the divergence is unchanged by the final simultaneous Haar randomization. Even allowing infeasible rotations in the minimization cannot avoid the length lower bound. This is an obstruction to an actual comparison method, **not a lower bound on $D(Q_y\Vert P)$**. The posterior term in (5) cancels the entire price on every initial forest row.

An equivalent way to see how correlated the latent samples must be for a direct absolute-face proof is to let $\mathcal A_y F\le K/(\beta J)$ under a candidate coupling. Then at least half the joint mass has $F\le2K/(\beta J)$. Its angle event $|\theta_U-\theta_V|\le\pi\sqrt{K/(\beta J)}$ costs at most $2\pi C_0\sqrt{13K/J}$ under independent conditional completions by (11), including the same uniform choice of row and ordinary prefix. Data processing to that event forces the mean conditional mutual information of the coupling to be at least
$$
 \tfrac12\log\!\left(\frac{\sqrt J}{2\pi C_0\sqrt{13K}}\right)-\log2
$$
when the ratio exceeds one. This is a requirement on the coupling. Correlated samples are allowed, including singular ones.

## 7. Tilted roughness at an ordinary prefix

Here is a further bound for the actual posterior at mismatched histories. Use the ring comparison in [§§1–6 and 8–9 of the contact proof](ContactEntropiesFromWilsonStripsInAnAnnulus4D.md). Write $B$ for either $10^{14}R^3\beta^{1/3}$ or $C R^3(1+\log\beta)^2$ on its respective domain. For this paragraph take $R$ sufficiently large that both $(L,a-2]$ and $(a+1,b]$ satisfy the indicated ring conditions. Let $D$ be the three layers $a-1,a,a+1$. Then, pointwise, for **every** $y$ and the maximizing tilted anchor of each sign,
$$
 \left|\log\frac{d\nu_y^D}{d\mathsf W^D}\right|\le B,\qquad
 \left|\log\frac{d(\nu_{y_*}^s)^D}{d\mathsf W^D}\right|\le 2B,\quad 0\le s\le1. \tag{15}
$$
Indeed compare ordinary laws inside $a+1$ for any two exteriors beyond $b$ by the outer ring. Their density ratio has log oscillation at most $B$ and integrates to one in the denominator law. Average the other exterior with its ordinary marginal. The additional normalized tilt on $D$ is proportional to $K_{a-2}e^{sS}$ there. Comparing the inner law through $L$ for any two such layer values by the inner ring gives log oscillation at most $B$ on this positive integral. Normalize once more. This proof is insensitive to the magnitude and sign of $u$ and includes the original centering. The interval $s\in[0,1]$ here requires no union of exceptional events.

Partition the contact deterministically into at most 19 color batches such that no face uses two edges of one batch. Greedy coloring suffices since each edge has at most $6\cdot3$ neighbors. Reveal each batch **jointly**, with its prefix consisting of earlier batches only. Given the other links, each batch law is the product of its bare rows. Formula (5) holds on these batches with the first term summed over constituent links. Posterior subtraction now uses the full batch observation. Optimizing over gauges must use one shared gauge per coupled batch.

Let $\widetilde\nu_i$ on $D$ sample the prefix from $Q_y$ and the rest from the tilted posterior given that prefix for batch $i$. Its density relative to $\mathsf W^D$ is the second ratio of (15) times the ordinary-prefix to tilted-prefix density ratio. Integrating (15) over fibers gives $\widetilde\nu_i/\mathsf W^D\le e^{5B}$. There is no need to compare $e^S$ with its global maximum. For $J_i$ links in batch $i$ let $Z_i$ sum the six incident $D_p$ over these links. All faces within that batch are distinct. Jensen and `joint_moment` give
$$
 E_{\widetilde\nu_i} Z_i\le (48/\beta)(5B+s_0J_i),\qquad
 \sum_i E_{\widetilde\nu_i}Z_i\le (48/\beta)(95B+s_0 J).                  \tag{16}
$$
Under ordinary completions the same sum is at most $(48/\beta)(19B+s_0J)$ by (15). All these are expected sums under the **actual** exterior, sign and prefix normalizers. For the conditional tilted mean of $Z_i$ at the ordinary prefix itself one can allow an added $48\gamma R/\beta$ per batch in (16) off ordinary-prefix probability $e^{-\gamma R}$ per batch, by the same exponential estimate and conditional Jensen at fixed $s$. This last deletion need not hold simultaneously for uncountably many $s$. For the mean number of bad tilted links divide (16) by $12d_0$. The fraction tends to zero at physical scaling. Using one density-ratio bound per link instead of per batch would lose this conclusion.

As a check, in any coupled batch even the total of the actual six based-loop chord discrepancies, averaged over prefixes and both completions, is at most $96(114B+2s_0 J)/\beta$ by $|P-P'|^2\le2D_P+2D_{P'}$. Conjugations may be arbitrary here. This estimate contains **no** closing-link term. It does not bound (6) by that number. Also it prices fields before the signed cancellation in $|A-B|^2$. It remains much too large for (10). A hard cut outside $b$ has no effect at fixed retained $y$. Arbitrary charge conditioning inside $D$ is excluded from (15)–(16).

## 8. A finite test retaining the signed cancellation

The following alternative needs neither an entropy comparison of complete fields nor independent simulation of environments. It leaves low-degree **posterior** integrals to be bounded. All hidden integrations and prefix histories here are exact.

For $\xi>0$ let $M=\lceil24(e-1)\beta+\xi\log R\rceil$. For any bare row put $x_A(q)=2|A|+2A\cdot q\in[0,24\beta]$ and
$$
 k_A(q)=e^{-2|A|-\Psi(A)}\sum_{l=0}^M x_A(q)^l/l!,
 \qquad (1-\eta)p_A(q)\le k_A(q)\le p_A(q),\quad \eta=R^{-\xi}.           \tag{17}
$$
The missing relative mass is a Poisson upper tail with mean $x_A(q)$, bounded by $\exp((e-1)x_A(q)-(M+1))$ by exponential Markov. The polynomial is **not renormalized**. Retain the original row denominator. Let $\hat p_i,\hat q_i$ average this polynomial in the same two conditional laws as in (5). The ratio of each to its full predictive density is between $1-\eta$ and one at every $q$. Consequently
$$
 \left|D(Q_y\Vert P)-
  \sum_i E_{Q_y}\int p_i(q)\log\frac{\hat p_i(q)}{\hat q_i(q)}\,dq\right|
 \le -J\log(1-\eta).                                                     \tag{18}
$$
Only one log error per row is needed since both errors have the same sign. The signed integral in (18) does not separately estimate two large latent entropies. A sufficient positive test uses
$$
 D(Q_y\Vert P)\le 2\sum_i E_{Q_y}\int
 \frac{(\hat p_i-\hat q_i)^2}{\hat q_i}\,dq
  +4\eta^2\sum_i E_{Q_y}\int\left(\frac{p_i^2}{q_i}+q_i\right)dq .
$$
Indeed KL is at most chi-square, and the error in the difference is bounded by $\eta(p_i+q_i)$. To avoid an unknown squared ratio, use $p_i^2/q_i\le2\hat p_i^2/\hat q_i$ for $\eta\le1/4$, then $\hat p_i^2/\hat q_i\le2(\hat p_i-\hat q_i)^2/\hat q_i+2\hat q_i$. Thus the price is at most $(2+16\eta^2)$ times the sum in the first term without its factor 2, plus $20J\eta^2$.

For the site start with the full ordinary torus (empty prefix) and the same contact order, with no fixed $y$. Define $X=\psi_h(z)$, $m_i=E_{\mathsf W}[X\mid\mathcal H_i]$, $m_0=0$. Here $p_i$ denotes the ordinary predictive density in this experiment. The site is unchanged by a contact redraw. Thus at $q$ the exact increment and its computable-in-principle polynomial approximation are
$$
 m_i-m_{i-1}=\frac{E[(X-m_{i-1})p_A(q)\mid\omega]}{p_i(q)},\qquad
 \hat d_i(q)=\frac{E[(X-m_{i-1})k_A(q)\mid\omega]}{\hat p_i(q)} .
$$
The first identity is Bayes' formula. The numerator is signed and all factors use the same posterior. The two increments differ by at most $32\eta/(1-\eta)$ since the conditional law reweights by $k_A/p_A$ and $X$ has range length at most 32. Taking $\xi=12$ makes the accumulated error $O(R^{-9})$ on every path, with $M=O_\delta(\log R)$. This estimate is uniform in all histories, including small-density ones.

One **missing input** is an exponential estimate under the ordinary contact law of the form
$$
 \mathsf W\left(\left|\sum_i\hat d_i(C_i)\right|>K R^{-5}\right)
 \le C_{h,\delta}e^{-\gamma R}.                                           \tag{19}
$$
A local sufficient test avoids an absolute sum of site bounds. Stop before the first increment with predicted $\sup_q|\hat d_i|>K_1R^{-6}$ or with cumulative $\sum_{j\le i}\int p_j\hat d_j^2>K_2R^{-11}$. If the probability of stopping is at most $C_{h,\delta} e^{-\gamma R}$, the stopped true martingale has increments bounded by $(K_1+1)R^{-6}$ and total predictable variance at most $(2K_2+1)R^{-11}$ eventually by (17). At $\lambda=R^6/(K_1+1)$ use $e^x\le1+x+x^2$ on $[-1,1]$ conditionally for both signs. Multiplying the successive exponentials compensated by $\lambda^2$ times the conditional variances gives expectation at most one. The tail at $K'R^{-5}$ is bounded by
$$
 2\exp\left[-R\left(\frac{K'}{K_1+1}-\frac{2K_2+1}{(K_1+1)^2}\right)\right].
$$
Taking $K'$ sufficiently large, restoring the failure and the deterministic approximation error proves (19) with adjusted constants **if** those predictable tests hold. Neither the angle estimates nor the charge bound proves them.

### Physical price and annulus

Suppose (19) and $D(Q_y\Vert P)\le K_t$ off $\pi$-mass $p$ for each sign with (19) also costing at most $p=C_{h,\delta}e^{-\gamma R}$. The contact screens the site, so $K_R\psi_h=E[m_J\mid\text{exterior of }R]$. At radius $R$ delete where the conditional probability of the site failure exceeds $\sqrt p$. The extra error is at most $32\sqrt p$ off mass $\sqrt p$. Delete also where the conditional probability of **either** divergence failure exceeds $1/2$, costing at most $4p$. From (2), tower averaging and $M_u=\sup K_{2R+1} e^S\le z_1(y_*)$, the one-origin tests hold eventually on the remainder:
$$
 |K_R\psi_h|\le (K+2)R^{-5},\qquad K_R e^S\ge e^{-(K_t+\log2)} M_u .
$$
Only the site error uses the deterministic $O(R^{-9})$ allowance. Each sign retains its own anchor.

For a fixed separated tuple write $S_{\rm tot}=\sum_i S_i$, $X_{\rm tot}=d\sum_i u_i\psi_{h_i}(z_i)$ and $\mathcal F_j$ for the exterior of the union of balls of radius $R+j$. At late levels $\delta/(3a_m)\ge16R/3>4R+4$. The ball interiors are conditionally independent given the exterior through radius $2R+1$ and separately at each smaller common radius. For $0\le j<R$ set
$$
 h_j=E[X_{\rm tot}\mid\mathcal F_j],\quad
 f_j=E[e^{S_{\rm tot}}\mid\mathcal F_j]/\mathsf W e^{S_{\rm tot}},
 \qquad B_u=R^{-1}\sum_{j<R}(h_j-\log f_j).
$$
There is one joint denominator, bounded above by $\prod_i M_{u_i}$. After the common union over slots the above conditional tests would give
$h_0-\log f_0\le n(32(K+2)/\min_h c_h+K_t+\log2)$ because $d\le R^4$.
Always $|h_j-\log f_j|\le 96d\sum_i|u_i|$ by (1). Jensen for the negative log gives $B_u\le R^{-1}\sum_j E[h_0-\log f_0\mid\mathcal F_j]$. With total exceptional probability at most $p_n=\sum_i(\sqrt{p_i}+4p_i)$, delete where the average conditional bad probability exceeds $\sqrt{p_n}$, costing at most $\sqrt{p_n}$. The extra cost $96d\sum|u_i|\sqrt{p_n}$ tends to zero after the fixed-tuple onset. This is the signed endpoint implication only. No pointwise lower bound at every interpolating tilt follows by differentiation.

## 9. Evidence and integration ledger

The following are exact source locations under `LEAN/aperanton/Aperanton/` at the opening pin.

| Source | Use |
|---|---|
| [LatticeGaugeModel4D](Aperanton/LatticeGaugeModel4D.lean#L566) 334–342, 566–576, 604–614 | Fundamental representation, word, endpoint action, positive exponential convention |
| [IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D](Aperanton/IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean#L162) 162–178, 456–464, 4696–4708 | `icnrCurvQuadCovDerivRem`, ten-step realization, power five |
| [TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D](Aperanton/TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean#L369) 329–335, 369–381 and [OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D](Aperanton/OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean#L913) 913–919, 1743–1758 | Late loop row, centering, selected mixing, $a_m^5a_m^{-5}=1$ |
| [TwoLoopRescaledSchedule4D](Aperanton/TwoLoopRescaledSchedule4D.lean#L246) 144–153, 246–253, 439–442 and [UVCompositeOperatorLocalization4D](Aperanton/UVCompositeOperatorLocalization4D.lean#L369) 369–372, 501–508, 2426–2427 | Level parameters, spacing, ball predicate, normalized kernel, annulus radius |
| [LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D](Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean#L440) 109, 146–160, 440–444 | `joint_moment` with exponent $\beta/48$, log price $s_0/6$ per distinct face, twice doubled sides |
| [SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D](Aperanton/SeveralAnnulusMeansFromTheJointExcessVarianceOfTheirBoxes4D.lean#L766) 476–482, 704–716, 766–794 | Core, tilt and `JointExcessVarianceHyp` |

The accompanying Lean work is scoped to the charge bound and ordinary exponential moments at scale $\beta/384$ for the centered raw, projected and annulus heads. Its verification record belongs with its module. It does not formalize the estimates in this paper.

The [integrated ring proof](ContactEntropiesFromWilsonStripsInAnAnnulus4D.md) supplies a uniform exterior price $C R^3(1+\log\beta)^2$ at sufficiently late physical levels. Its assumptions include $2\lfloor R/2000\rfloor\ge\beta^{20}$, an eventual condition at fixed $\delta$. The [ordinary site proof, (23)](WilsonElectricMagneticSiteAndNarrowRectangles4D.md#L449) gives $C(p/\beta)^{3/2}\log^2(2\beta/p)$ in $L^p$, $2\le p\le\beta$, including the ordinary empty-history variance bound $C\beta^{-3}\log^4\beta$. These are paper results. Neither supplies (10), the fixed price in (18), or (19).

The exact remaining signed integral for the site at $y$ can equivalently be kept as one covariance. Interpolate $W_{y'}+t(W_y-W_{y'})$ on the whole ball, normalizing at each parameter. Then
$$
 K_{b,y}\psi_h(z)=\int\pi(dy')\int_0^1
 \operatorname{Cov}_{t;y',y}(\psi_h(z),W_y-W_{y'})\,dt .
$$
Differentiate the normalized expectation and use ordinary translation invariance. This interpolates ordinary exterior actions only. The all-label hypothesis additionally requires one retained event for **every** radius index, permitted sign vector and interpolation parameter, a lower bound on conditional minus global tilted variances there, and an integral of the exponential of separate absolute core oscillations. The paper endpoint implication in §8 has different binders. No continuum reconstruction or mass gap follows from these results.
