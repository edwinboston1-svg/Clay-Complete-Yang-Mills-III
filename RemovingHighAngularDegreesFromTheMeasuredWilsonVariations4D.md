# Removing high angular degrees from the measured Wilson variations

27 December 2026. Continue [One boundary sphere](OneBoundarySphereForTheSixWilsonDetours4D.md) (S), [Drawn child](ObservationVariancesAtTheDrawnWilsonChildAndThePriceAtEveryTrial4D.md) (D) and [Common raw layer](TheCommonRawLayerAndTheChangeOfTheWilsonPrediction4D.md) (L). At every pinned history I remove the degrees above $\lceil200\beta+64\log_2 R\rceil$ from three boundary **densities** with uniform relative control of both positive columns, both normalizers and absolute control of the signed column relative to the ordinary one. This concerns the terminal information costs, prior to estimating the two original Gram forms. The projected low degrees still need a physical bound.

## 1. A fixed larger sphere

Keep the actual trial, ordered signed insertions, ordinary centering and residual mask of S. Use $\lambda=2\beta$ and $|d|\le6$ for the complete six-detour sum. In S §1 take the outer radius $a=12$ throughout its positive kernel construction, now starting at $x=d$. Write $Y=a u$ and use normalized surface measure on unit vectors $u\in S^3$. Equations S (1)–(3) apply with this radius. In particular the augmentation is by the probability $e^{\lambda z\cdot(Y-d)}B_d(dY)$ for the two separately normalized children at the same physical trial $z$. The norm of the angular force on the larger sphere is at most $24\beta$. The additional variance in each unit direction is at most $\lambda(12+6)=36\beta$. These two larger constants are allowed below.

One can also pass from S's radius six to this radius by a second positive kernel started at the first boundary observation. Integrating first (1) for the second passage and then (1) for the first proves the same transform, so uniqueness on the larger sphere proves equality of measures. At fixed $z$ the probability factors telescope by cancellation of the intermediate exponent. This is an observation of the first sphere by a common channel under both labels. Thus the projected conditional variance and relative entropy cannot increase, by the same Jensen proof as in S §4. No change of the original raw filtration has occurred.

## 2. The angular density and its degree tail

Let $U_j(\cos t)=\sin((j+1)t)/\sin t$ with endpoint values by continuity. Write
$$
 b_j(s)=\frac2\pi\int_0^\pi e^{\lambda s\cos t}U_j(\cos t)\sin^2 t\,dt.
$$
The $U_j$ are orthonormal under the displayed angular probability by sine orthogonality. In $x^m$ the coefficient of $U_j(x)$ vanishes unless $m=j+2k$ for $k\ge0$, when it is $2^{-m}[\binom mk-\binom m{k-1}]$. This follows by expanding $\cos^m t$ and using $2\sin((j+1)t)\sin t=\cos(jt)-\cos((j+2)t)$. In particular all these coefficients are nonnegative. Since $|U_j|\le j+1=U_j(1)$, expansion of the exponential is uniformly absolutely summable for each finite $s$, with
$$
 0\le b_j(s)/b_j(a)\le(s/a)^j\qquad (0\le s\le a),
$$
including the constant term interpreted with $0^0=1$.

For unit $\xi,z$ the integral of $U_j(\xi\cdot u)U_k(z\cdot u)$ against surface probability is zero for $j\ne k$ and $U_j(\xi\cdot z)/(j+1)$ otherwise. Indeed if the angles of $z,u$ to $\xi$ are $\alpha,t$, the remaining scalar product in $z\cdot u=\cos\alpha\cos t+\sin\alpha\sin t\,v$ has $v$ uniform on $[-1,1]$. Integrate $U_k$ using the antiderivative $\cos((k+1)\arccos x)/(k+1)$ to obtain the conditional mean $U_k(\cos\alpha)U_k(\cos t)/(k+1)$. Use continuity at the exceptional angles. Thus at $x=s\xi$ with $s\le6$ the density of $B_x$ on the unit direction is
$$
 H_x(u)=\sum_{j\ge0}(j+1)\frac{b_j(s)}{b_j(a)}U_j(\xi\cdot u).       \tag{1}
$$
At $s=0$ only the constant remains. The series converges uniformly for $s\le6$, and the displayed integral identity proves its transform is $e^{\lambda z\cdot x}$. Uniqueness from S §1 identifies the density with that of the positive kernel, in particular it is nonnegative everywhere by continuity. For the degree-$p$ partial sum $H_{x,p}$,
$$
 |H_x-H_{x,p}|\le\sum_{j>p}(j+1)^2 2^{-j}
                      \le 12(p+2)^2 2^{-p}.                       \tag{2}
$$

## 3. Uniform positivity without dividing by a bulk mass

Put $q=e^{-\lambda a}/100$. For $|x|\le aq$, the constant term of (1) is at least $e^{-\lambda a}$. The remaining absolute sum is at most $5q$ by the geometric series for $\sum(j+1)^2 q^j$. Therefore $H_x\ge e^{-\lambda a}/2$ there. At any $x=s\xi$ with $0<s\le6$, first take one uniform step of radius $s$ from $x$ divided in mass by $b_0(s)$. All resulting points have norm at most $a$. Continuing with $B$ gives exactly $B_x$, by rotation invariance in S (1) and uniqueness. The cap of directions of angle at most $q$ from $-\xi$ gives points of norm at most $sq\le aq$ and has probability at least $c q^3$ with $c=8/(3\pi^3)$. Since $b_0(s)\le e^{\lambda a/2}$ we obtain the measure lower bound, hence the continuous density lower bound,
$$
 H_x(u)\ge \frac{c}{2\cdot10^6} e^{-9\lambda a/2}
             =\frac{c}{2\cdot10^6}e^{-108\beta}.                 \tag{3}
$$
Choosing $p=\lceil200\beta+64\log_2 R\rceil$ gives for $\delta_0=R^{-52}$
$$
 (1-\delta_0)H_x\le H_{x,p}\le(1+\delta_0)H_x                     \tag{4}
$$
eventually, uniformly in the history, angle, signs, list and detour geometry. Indeed $200\log2>108$ and $(p+2)^2 e^{-(200\log2-108)\beta}=O((1+\log R)^2)$ uniformly for $\beta\ge1$. There is no condition that a particular face or shell be cold. The use of the larger sphere is essential to this proof since a radius-six starting point on that same boundary gives a point mass.

## 4. Both normalizers and the hidden site

Use the full context of S §§2,4, including the exact uncut prefix, linked head tuple, separate child densities and trial, or the same complement restricted to the regular sector $B^c$ of S (4). In either case set $g=1$ or $1_{B^c}$ accordingly. In this section put
$$
 D_f(u)=\int c(v)g(v) f(v) H_{d(v)}(u)\,dv,\qquad f=1,T,X ,
$$
where $c(v)$ denotes the cavity density of S §1. Denote by a subscript $p$ the same integral with $H_{d(v),p}$. Write $P_z,Q_z$ for the two laws on the unit direction with densities proportional to $e^{\lambda a z\cdot u}D_1(u)$ and $e^{\lambda a z\cdot u}D_T(u)$ respectively, $M=D_X/D_1,\ K=D_T/D_1$. The exact angular normalizers are $a(z),b(z)$ of S, or $a(z)p_z(B^c),b(z)q_z(B^c)$ for the restriction. Here $a(z)$ is a mass, distinct from the radius $a$. Use the corresponding normalized quantities with the subscript $p$ only to compute a scalar approximation. They are not the physical trial laws.

By (4) each positive column and **each** of its angular and incoming normalizers has relative error at most $\delta_0$. The signed column obeys
$$
 |(D_{X,p}-c_X D_{1,p})-(D_X-c_X D_1)|\le A_X\delta_0 D_1
$$
for any $c_X$ in the range interval of the site. This includes every conditional mean used here. In particular $|M_p-M|\le3\delta_0 A_X$. Both $dP_{z,p}/dP_z$ and $dQ_{z,p}/dQ_z$ are in $[(1-\delta_0)/(1+\delta_0),(1+\delta_0)/(1-\delta_0)]$. Their deviations from one and their absolute logarithms are at most $3\delta_0$ eventually. Positivity and boundedness of the common input tilt give $\operatorname{osc}\log T\le A_X$, so the absolute log of $dP_z/dQ_z$ is at most $A_X$ even on the restricted sector. No inverse minimum of $e^{S_0}$ occurs.

With $I=\operatorname{Var}_{P_z}M$ and $J=\int\log(dP_z/dQ_z)dP_z$, this proves
$$
 |I-I_p|\le9\delta_0 A_X^2,\qquad
 |J-J_p|\le(6+3A_X)\delta_0.                                      \tag{5}
$$
Indeed compare the two variance infima over centers in the common site interval. The change of the square costs at most $6\delta_0 A_X^2$ at every center, and the change of probability costs at most $3\delta_0 A_X^2$. In the log comparison the two changes of normalized density cost $6\delta_0$, and the change of integrating law costs $3\delta_0 A_X$. This uses the original site with ordinary periodic centering. The site error cannot be estimated from the entropy column alone.

## 5. The remaining density test at the drawn child

Use the threshold $b_r=a_*^2\theta_r/(2^{32}\beta^2 R^3)$ of S §6, including its separate first and last layer allowances, $w_i=(r_i-R)/R$ and the same incoming active sign sets. Define
$$
 E_p^*=\{\exists i,\sigma\in\mathcal S_i:
    w_i^2 I_{g,p}^\sigma(Z_i)+w_i J_{g,p}^\sigma(Z_i)>b_{r_i}/4\},
$$
where $g=1_{B^c}$, $Z_i$ is the actual ordinary next link, and the index $p$ is the degree of §3. The tail replacement in (5) costs at most $\delta_0(9A_X^2+6+3A_X)\le b_r/4$ eventually, since $\beta=O_\delta(\log R)$ and $A_X=O_{n,h}(R^5)$. By S (4) the rough part costs at most $\epsilon(2A_X^2+2+L_*)\le b_r/2$ uniformly. The proof of S (4) is unchanged since the new observation still reads only the exterior through the detours, with its transition normalized at every completion. In particular on the complement of $E_p^*$ every actual drawn projected cost on the full uncut law is at most $b_r$.

Apply the first-hit selection of S §5 to the **exact** larger-sphere potentials. The selection uses the incoming parent before seeing $Z_i$. Their multiplicative variation over angle $\alpha$ is at most $e^{48\beta\alpha}$ by §1 and the two nonnegative infima. Use radius $1/(96\beta)$. The actual predictive trial density is still at least $e^{-24\beta}$ since its underlying star has six faces. Consequently the all-trial failure probability is at most
$$
 c^{-1}(96\beta)^3e^{24\beta} P(E_p^*).                            \tag{6}
$$
No probability union over signs is part of (6). Its right side has the required rate if
$$
 P(E_p^*)\le C_{n,h,\delta}c(96\beta)^{-3}e^{-24\beta-\gamma R}.     \tag{7}
$$
This is the unproved input for the projected density route. The cutoff controls the densities in the observation law, not the degree of the subsequent quotient or the log. Their integrals still use the indicated normalized probabilities.

Outside the all-trial failure the two vector estimates of S §6 use four times its squared constants because the force bound doubled. Hence
$$
 w_i U_{L,i}^2\le4608\beta^2 b_{r_i},\qquad
 w_i^2 U_{C,i}^2\le9216\beta^2 b_{r_i},\qquad
 \mathcal N_R^2\le\frac{2304\cdot13824}{2^{32}}a_*^2 n<a_*^2n/64 .
$$
The exact derivative of the signed site is $G-L_1$, with cross term $-2G\cdot L_1$ before taking estimates. The polynomial tests and the two physical numerators are still those of CG418 (13)–(14) at their original degrees. In particular the two matrix orders conditional on this success event use $U_{L,i}+R^{-16}$ and $U_{C,i}+R^{-16}$ against the original $\int\phi^2\widetilde H^2$, retaining $-2\int\phi^2\widetilde J_G\cdot\widetilde J_L$ and all linear and quadratic errors as in D §4. There is no new correction term in those vectors because only the prior scalar test was truncated. The corrections for $\mathcal P$, the original charges, the two parent and child retentions and motion are unchanged from L §§3–4. The constants and rate precede the list. Onset and the probability prefactor may depend on the fixed tuple and separation.

Thus the high-degree cost in (5) itself is paid uniformly. Even after this removal (7) is not proved. The calculation is finite and adds no Lean registration.

## 6. Path spread and the sign of the radial component

This check applies to either sphere. Use scaled coordinates $H=\lambda d$, $U=\lambda Y$, $r_0=\lambda a$ for $a=6,12$, $\alpha=z\cdot H$, and $D=r_0^2-|H|^2$. Under the **normalized** transition given the completion write $b=E_K(z\cdot U)-\alpha$. S (3) gives tangent mean $H_T$ and tangent covariance $b\,{\rm Id}_3$. Expanding $E_K|U|^2$ proves exactly
$$
 b^2+(3+2\alpha)b+\operatorname{Var}_K(z\cdot U)=D .
$$
Thus $b\le D/3$ for $\alpha\ge0$. On the original sphere $H=r_0\sum_j t_j p_j$ with the six oriented unit detours and $t_j=1/6$. Then $D=(r_0^2/2)\sum_{ij}t_it_j|p_i-p_j|^2$. On the larger sphere the exact formula has the additional slack $\lambda^2(a^2-36)$ and uses $(6\lambda)^2/2$ in the pair sum.

For the other directions use the unweighted exit of S §1 **before** the mass factors. Its scaled endpoint $U_0$ has mean $H$ and covariance $(D/4){\rm Id}_4$. Indeed every martingale step has conditional covariance a scalar times the identity, so the covariance of a finite sum is scalar by conditional orthogonality. Bounded convergence gives the boundary limit and the trace is $D$. The subprobability weights in S §1 are at most one. Restoring the actual tilted kernel weight costs at most $e^{r_0-\alpha}$. Hence
$$
 3 b=E_K |(U-H)_T|^2\le e^{r_0-\alpha}\,3D/4,\qquad
 b\le \min(r_0-\alpha,e^{r_0-\alpha}D/4) .                        \tag{8}
$$
In particular $b\le24\beta$ on the original sphere and $b\le36\beta$ on the larger one, even at adverse trials. It would be unjustified to discard the negative directions, or to use $D/3$ there by the first argument.

For an explicit accounting let $F$ be the physical three-vector and use $F^Y$ of S in the scaled convention. For any unit direction $v$,
$$
 E_{P_z}(v\cdot F^Y)^2=E_{p_z}(v\cdot F)^2+E_{p_z}b,\qquad
 E_{Q_z}(v\cdot F^Y)^2=E_{q_z}(v\cdot F)^2+E_{q_z}b .
$$
These are uncut expectations at the same trial. Put $B_p,B_q$ equal to the suprema of these respective right sides over unit directions. By Cauchy on the projected site and the inequality $(V-1)^2/(V+1)\le 2(V-1-\log V)$ for $V=dQ_z/dP_z$,
$$
 |G|^2\le I B_p,\qquad |L_1|^2\le 2J(B_p+B_q).
$$
For the likelihood compare each unit component using the measure $P_z+Q_z$, then take its supremum. In (8) the spread bounds may be integrated under their individual raw children inside these expressions. Uniformly, $B_p,B_q\le(\lambda a)^2$ by the left sides themselves. The latter bound was paid in full in §5, including negative directions and all their covariance. It uses no small-spread hypothesis or extra event. The possibility of smaller average spread does not settle the remaining regular scalar estimate.
