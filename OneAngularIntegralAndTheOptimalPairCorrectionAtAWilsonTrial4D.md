# One angular integral and the optimal pair correction at a Wilson trial

27 December 2026. I replace the angular cap factor of [Visible part §7](TheVisiblePartOfLowPredictableMassAtAWilsonTrial4D.md#7-one-signed-scalar-test-on-the-ordinary-history-space) by $e^{24\beta}$, and give the minimum cost of the signed pair coefficient at the actual pair probability. A further calculation tests the angularly visible part of the scalar using the same triple of fields as the denominator. The smallness of the remaining angular moments is open.

## 1. Source and common evidence

Use [CG418, RC327 and the residual order](WilsonCurrentsThroughOneJointSeparatingLayer4D.md#1-physical-variables-and-pinning). The two fixed nonzero head normalizations, target $C_{\rm tar}>0$ and desired $\gamma>0$ precede the ordered tuple with repetitions. Fix the physical separation parameter $\delta$ and work per placement, allowing the onset and exceptional prefactor to depend on the tuple and $\delta$. Keep $K(m)\ge m$, $4\mid N$, $N>8R+8$, $R=\lfloor\delta/(16a_m)\rfloor$, physical separation at least $\delta/3$, $1\le\beta\le N$ and $\beta=\Theta_\delta(\log R)$. Before the moving cuts, pin every disclosed raw link of the full stopping prefix $h$, including those determined by earlier paths, solves, tethers and frames. At an incomplete record integrate everything undisclosed. Do not condition on later success. The fresh link varies in its prescribed invariant frame, a fixed isometry once that prefix has been given.

Use $H_0=\lfloor R/2\rfloor$, $d=(H_0+1)^4$, $u_j=32R\sigma_j/c_{h_j}$ and
$$
 X=d\sum_j u_j\psi_{h_j}(z_j),\qquad
 T=\exp\left(\sum_j u_j\sum_{y\in z_j+[0,H_0]^4}\psi_{h_j}(y)\right).
$$
Each $\psi$ is the ordinary periodic centered $8\,\operatorname{Im}A\cdot\operatorname{Im}(B'-B)$, with $01$ electric and transported $12$ or $23$ magnetic difference. Put $A_X=32d\sum_j|u_j|$. Write $(a,b,x)=\int w(1,T,X)$ at a fixed trial $z$, with the actual Wilson weight $w$, and $(A_0,B_0,X_0)=\int(a,b,x)dz$. All reference Haar measures are probabilities. The incoming kernels are $w/A_0,wT/B_0$, with trial densities $a/A_0,b/B_0$. The two children are $p=w/a,q=wT/b$. At the one trial take $F=\nabla_z\log w$, $|F|\le12\beta$.
$$
 \ell=\log((b/a)/(B_0/A_0)),\quad G=\nabla_z(x/a-X_0/A_0)=\operatorname{Cov}_p(F,X),
 \quad L=\nabla_z\ell=E_qF-E_pF,\quad C=G-L.
$$
There is no tilted site in $G$.

## 2. The sharp uniform factor for the raw star

For an actual completion $U$ let $s(U)$ be the sum of the defining characters $\chi=\operatorname{Re}\operatorname{tr}$ of the six plaquettes at the link. Replace its value $z$ by $gz$. Each incident trace takes the form $\chi(v_j g)$ for some unit quaternion $v_j$ depending on $U$, by cyclicity and inversion. All periods are at least two so the link occurs once in each of six distinct faces. This step includes the faces whose other links are all held. Put $s_g=\sum_{j=1}^6\chi(v_j g)$ and $I_\beta=\int\exp(6\beta\chi(g))dg$. Then
$$
 e^{-12\beta} I_\beta
 \le \int e^{\beta(s_g-s_1)}dg
 \le e^{12\beta} I_\beta.                                      \tag{1}
$$
Indeed convexity bounds $e^{\beta s_g}$ by the average of $e^{6\beta\chi(v_jg)}$, each of integral $I_\beta$. Use $s_1\ge-12$. For the lower bound the SU(2) trace law gives $s_g+s_{g^{-1}}=s_1\chi(g)$. The paired average of the exponentials after subtraction of $s_1$ is at least
$\exp[\beta s_1(\chi(g)/2-1)]\ge e^{-12\beta+6\beta\chi(g)}$.
Inversion preserves Haar. The two bounds are attained on raw stars with all $v_j=1$ and all $v_j=-1$ respectively. For periods greater than two the other three-link paths are edge disjoint, so one can set their products separately in the absence of further pins. These are bounds on the raw ratio. No sharpness for the two normalized signed responses follows.

For any nonnegative continuous $D$ missing the trial, denote the incoming unnormalized integral by $A_D$ and the fixed-trial integral by $a_D$. Multiply (1) by $w_z D$ and integrate the completions at this prefix. Haar invariance and the free pivot give
$$
 a_D e^{-12\beta} I_\beta\le A_D\le a_D e^{12\beta} I_\beta .
$$
Apply this also to $D f$ for any nonnegative continuous $f$ missing the pivot. For $D=1,T$ separately,
$$
             a_{Df}/a_D \le e^{24\beta} A_{Df}/A_D.              \tag{2}
$$
This uses the **same** $I_\beta$ twice. The factor holds pointwise in $z$, including arguments selected by polynomial localization. There is no claim that a tilted conditional mean process is an ordinary martingale.

## 3. A single terminal observable for all records

For the belt version take a fixed $r$ with $H_0+2\le r$ and all pins and pivots strictly beyond $r+2$. For instance $r=\lfloor3R/4\rfloor$ works eventually, including the last detours. Use all raw positive bases within $r$ of a center as interior, then the two layers of width one, then the exterior. Write $y,u,v$ for belt, interior and exterior. The unpinned ordinary filling prediction is
$$
 P f(y)=\frac{\int c(y,u) f(u)\,du}{\int c(y,u)du},\qquad
 c(y,u)=w(y,u,1)/w(y,1,1)
$$
for internal $f$. No history or trial appears on the right. The face factorization
$w_{h,z}(y,u,v)=c(y,u)w_{h,z}(y,1,v)$ holds because no face reads both the interior and exterior. It holds also for the unrestricted periodic law. Thus $Pf$ is a version of $E_0[f\mid Y]$ and replacing $f$ by $Pf$ preserves its parent mass, child mass and all child fluxes at once. For the last assertion the score reads only belt and exterior. In particular both $\widehat X=PX$ and $\widehat T=PT$ work. This proof uses one ordinary conditional expectation, followed by restoring the full tilted normalizer.

The same reasoning holds for the last even tangential walls in Visible part. The variables used for those walls and the wider two-layer belt need not agree. Formula (2) and the next argument work separately with either choice. The raw two-layer factorization is the one used in the Lean statements.

Fix the joint periodic $t=E_0T>0$, $m=E_0X$ separately for each sign. Use
$$
 U=\widehat T/t-1,\qquad H=\widehat X-m-U,\qquad
 Z=\max_\sigma\left(\frac{U^2+H^2}{2+U}-\tau^2\right)_+ .
$$
Every box stays inside the same expectation of $T$. In particular $Z$ is fixed on the ordinary field before any disclosures. It is nonnegative, continuous and reads no fresh link. With the auxiliary variables included let $\mathcal H_j$ be the ordinary stopped sigma fields of all disclosures, padded after the stop. At an active incoming prefix use $E_0[Z\mid\mathcal H_j]=A_Z/A_0$. Here is the role of that identification. Conditional product Haar leaves the fresh coordinates Haar after a predictable choice of the next link. A prescribed isometry measurable in the earlier data preserves the one-link Haar law. Solving an invertible disclosed coordinate for that raw value generates the same sigma field. Auxiliary randomization independent of the hidden field given the past adds no likelihood. Reweighting by the original Wilson weight then gives the ratio by testing against bounded history functions. The first-crossing decision only reads these fields. Any additional data with a nonconstant likelihood given unexposed links would have to be included in this calculation. The formal event theorem imposes the identification explicitly.

The first-crossing inequality at $\tau^2 e^{-24\beta}$ for the one ordinary martingale $E_0[Z\mid\mathcal H_j]$ gives one event of probability at most
$$
                   e^{24\beta} E_0 Z/\tau^2 .                     \tag{3}
$$
Outside it (2) gives $E_p Z\le\tau^2$ at **every** trial and prefix. There is no sign count in (3). With $0<\tau\le1/32$ and $v=U,H$, Young gives
$2\tau |v|\le(U^2+H^2)/(2+U)+\tau^2(2+U)$.
Hence $2E_p|v|\le4\tau+\tau E_p|U|$. Taking $U$ first bounds both first moments by $3\tau$. The actual shifted divisor $N=E_p(1+U)=b/(at)$ lies between $1-3\tau$ and $1+3\tau$. The incoming divisor is $B_0/(A_0t)$. At the child,
$$
 L=\operatorname{Cov}_p(F,U)/N,\qquad
 C=\operatorname{Cov}_p(F,H)+\tfrac{N-1}{N}\operatorname{Cov}_p(F,U).
$$
In particular the error from restoring the likelihood divisor in $C$ costs at most $24\beta\,9\tau^2/(1-3\tau)$ in each coordinate. Both squared vector norms are at most $3(96\beta\tau)^2$. The use of $H$ retains the mixed term of the source before Young's inequality.

## 4. A minimum for the signed two-copy problem

Use $p,q$ in this section for the two **belt densities** relative to one ordinary reference probability $\mu$ (raw probability Haar on the joint belt suffices). Put $m_X=\widehat X-x/a$, $r_L=q-p$, $r_G=p m_X$, $r_C=r_G-r_L$. Then each signed density $r$ is centered relative to $\mu$ and each angular coordinate is $\int r f\,d\mu$, with $f$ the same conditional exterior force. The sign of $r_L$ is reversed when estimating its norm alone in the formal comparison. It must have the displayed orientation in $r_C$.

At a fixed trial define
$$
 w=p+q,\quad d_*=3p+q,\quad S(y,y')=w p'+p w',\quad R(y,y')=r p'-p r'.
$$
Use $S/4$ against $\mu^2$, the probabilities $1/2,1/4,1/4$ on $pp,qp,pq$. The coefficient $2R/S$ has squared cost $Q=\iint R^2/S$. It pairs with $f-f'$ to give $\int rf$. The following is the minimum cost among **all** square-integrable pair coefficients giving the same result for every continuous $f$:
$$
 \alpha=\frac{\int p r/d_*}{\int p^2/d_*},\quad
 g=(r-\alpha p)/d_*,\qquad
 Q_* = 2\int d_* g^2,\quad H_*=2(g-g').                         \tag{4}
$$
The correction is well conditioned even at small overlap, since $\int p^2/d_*\ge1/4$ by Cauchy. Indeed $\int p g=0$ and $\int w g=-\alpha$, so $\int S(g-g')d\mu'=d_*g+\alpha p=r$. By antisymmetry this proves the pairing for $H_*$. Using $f=g$ proves its norm formula. Every competing coefficient differs by an element orthogonal to $H_*$, including at zero cost. In particular
$$
 Q-Q_*=\iint (R-S(g-g'))^2/S,\qquad
 Q\le J:=2\int r^2/w.                                           \tag{5}
$$
For the upper bound use $R^2/S\le r^2p'/w+p(r')^2/w'$ pointwise. The calculation is conditional at the trial, so multiplying the pair probability by any of the CG418 test probabilities keeps this orthogonality. The error from using any scalar $a$ instead of $\alpha$ in the variational cost is exactly $2(a-\alpha)^2\int p^2/d_*$.

In one-copy integrals write $V(f)=\frac12\int d_*(f-\int pf)^2$. It equals the pair second moment of $f-f'$ under $S/4$ by expansion. For any $t'\in\mathbb R$,
$$
 \int d_*(f-\textstyle\int pf-t'g)^2
   = 2 V(f)-2t'\int rf+(t')^2 Q_*/2 .                           \tag{6}
$$
Hence $(\int rf)^2\le Q_* V(f)$ with equality for $f=g$. At $f=r/w$, $\int wf=0$ gives $V(f)=\frac12\int d_* f^2\le3J/4$. Thus $J/3\le Q_*\le Q\le J$ even at zero signal. Also for $0\le\omega\le1$,
$$
 \omega^2 J(r_G)\le6[\omega Q_*(r_L)+\omega^2 Q_*(r_C)]            \tag{7}
$$
by squaring $r_G=r_C+r_L$. The lower bound concerns only costs uniform in the test force. It gives no lower bound on the physical current. In particular optimizing the two-copy coefficient cannot alone save a growing factor over the one-wall energy. The scalar minimization, sharp inequality against arbitrary forces, (6) and the physical application of (7) are distinct from the two-copy interpretation of (4)–(5).

## 5. What the exterior force actually tests

Here is a different projection, using the specific exponential in the fresh quaternion. Remove the incident faces and normalize the two cavity laws $p_c$ and $q_c=T p_c/E_{p_c}T$. Split off the common held-face factor $W(z)$. Let $S$ now be the vector sum of staples of the remaining $k\le6$ faces in the prescribed coordinates, and $E_z$ the four by three invariant frame matrix. Rotations, fixed left and right multiplications and inversion of the fresh quaternion are real isometries, so
$$
 w_z=W(z)w_c e^{2\beta z\cdot S},\quad
 F=\nabla\log W+2\beta E_z^\top S,\quad |S|\le k.
$$
Use the *same* integral $\exp(2\beta z\cdot S)$ under $p_c,q_c$ for the two divisors $A_z,B_z$ respectively. The density of the ordinary pair and tilted third copy at $z$ relative to $\Gamma=p_c^0p_c^1q_c^2$ is
$$
 e^{2\beta z\cdot D}/(A_z^2 B_z),\qquad D=S_0+S_1+S_2 .
$$
This is the exact cavity denominator before polynomial replacement. Define
$$
 M_G=(S_0-S_1)(\widehat X_0-\widehat X_1)/2,\qquad
 M_L=S_2-(S_0+S_1)/2,\qquad M_C=M_G-M_L .
$$
Here subscripts on the predictions label copies. At fixed trial the product probability gives the exact currents $2\beta E_z^\top E_{\Gamma_z} M_j$, by independence *conditional on the one trial and prefix*. Any part of $M_j$ centered given $D$ under $\Gamma$ integrates to zero also under every $\Gamma_z$, even in the joint law with the test probability. This orthogonality follows because the whole density change is measurable in $(z,D)$.

More explicitly, the interior may be integrated first. Use three ordinary cavity exteriors with relative weight $U/3$ where $u_i=\widehat T_i/E_{p_c}T$, $U=\sum_i u_i$. Given the exteriors let copy $i$ carry the tilt with probability $u_i/U$. This remains the posterior after the common trial likelihood. Averaging the two marks gives
$$
 \begin{aligned}
 M_L^s&=\frac1{2U}\sum_{i<j}(S_i-S_j)(u_i-u_j),\\
 M_C^s&=\frac1{2U}\sum_{i<j}(S_i-S_j)
 \left[u_l(\widehat X_i-\widehat X_j)-(u_i-u_j)\right],\qquad l\notin\{i,j\}.
 \end{aligned}                                                  \tag{8}
$$
For the second line, the distinguished copy $l$ leaves the other two in the ordinary site contrast. For the first, the coefficient of $S_i$ is $(3u_i-U)/(2U)$. This proves (8) without a boxwise posterior or a bound on $1/U$. Use $M_G^s=M_C^s+M_L^s$. The mark bounds $B_G=k A_X,\ B_L=2k,\ B_C=B_G+B_L$ follow by conditional averaging. With $k=0$ the three true responses vanish.

For $k>0$ write $c_*=6k\beta$, $s=D/(3k)$. Take a finite deterministic cover of the trial sphere by chordal balls of radius $1/c_*$ with centers $b$ on the sphere, assigning ties by order. For example disjoint balls of half this radius about maximal separated points fit in the Euclidean ball of radius $1+1/(2c_*)$, so $(1+2c_*)^4$ centers suffice. Under the normalized symmetrized probability $\mathbb G_b$ at the center, the density change to the actual trial is
$$
 e^{u\cdot s}/N,\quad u=c_*(z-b),\quad
 N=E_b e^{u\cdot s}=A_z^2 B_z/(A_b^2 B_b)\in[e^{-1},e] .
$$
The centers are integration references, never independent arguments of the two currents.

Take $d_1=\lceil 40\log_2 R\rceil+2$ and
$\Phi(s)=\bigoplus_{j=0}^{d_1} s^{\otimes j}/\sqrt{j!}$ with the usual Euclidean tensor norm. Both $|\Phi(s)|,|\Phi(u)|\le\sqrt e$. For $|v|=1$, $v\perp z$, the scalar current in that tangent direction differs from
$$
   \frac{2\beta}{N}\left\langle v\otimes\Phi(u),\
                    E_b[M_j^s\otimes\Phi(s)]\right\rangle          \tag{9}
$$
by at most $2\beta e^2 B_j R^{-40}$. The Taylor remainder on $[-1,1]$ is at most $e/(d_1+1)!\le e R^{-40}$. Only the numerator in this calculation was approximated.

Project in coefficient space onto the span $P_b$ of all these $v\otimes\Phi(u)$ at the center's assigned arguments. A coefficient array representing any vector polynomial
$$
 (u+c_* b)a(u)+(|u|^2+2c_* b\cdot u)B(u)
$$
of degrees $\deg a\le d_1-1,\ \deg B\le d_1-2$ is killed exactly, by tangency and the trial sphere relation. Here representation means pairing the array with $\Phi(u)$ gives the polynomial. The second relation alone bounds the dimension of the span by $4[\binom{d_1+4}4-\binom{d_1+2}4]$, since multiplication by that nonzero scalar polynomial is injective. This cancellation uses no radial symmetry of the pinned law.

On $P_b$ use the positive matrix of the quadratic form $E_b|A\Phi(s)|^2$ with $A$ a coefficient array mapping features to the four force coordinates. For all eigenvalues $\le R^{-80}$ together, the contribution in (9) is at most $2\beta e^{3/2} B_j R^{-40}$. Indeed project the unit-direction test array onto that spectral interval. Its norm is at most $\sqrt e$, so its evaluated $L^2(\mathbb G_b)$ norm is at most $\sqrt e R^{-40}$. Pair with the actual mark. This includes the zero space. Applying both estimates to *all* unit tangents bounds the norm of the vector error by
$$
             e_j=2\beta(e^2+e^{3/2})B_j R^{-40}.                 \tag{10}
$$
The two projections act on the signed mark before taking its mean square. The high-eigenvalue part of (9) still includes low angular degrees. Its current is bounded by $2\beta e^2 B_j$ by the feature norms, which gives no useful power of $R$.

To see what remains physically even in degree zero, the constant row of the unprojected tensor at $b$ is exactly (8) averaged with $\mathbb G_b$. At $z=b$ only this row is read before spectral truncation. Its component along $b$ is invisible. Its transverse component tests the first signed difference of actual staples under the three-copy posterior. A wall scalar predictable from a growing set of retained links could contribute here. A large norm of a label on full fields does not determine this correlation. No assumption of conditional independence of different boxes or of generic commutation of redraws with prediction has been used.

## 6. Costs at the actual squares

Keep CG418 (13)–(14)'s degree, cavity convention and tolerance. Thus $Z_{i,\phi}=\int\phi^2\widetilde H_i^2 dz$, $\widetilde H_i=\tilde a_i^2\tilde b_i$ and the probability is $\rho_{i,\phi}^\sigma=\phi^2\widetilde H_i^2 dz/Z_{i,\phi}$ for a nonnull square. No angular reference law replaces this probability. Let $D'=G',L',C'$ denote the retained terms of (9) with $C'=G'-L'$. For the route of (3) or (6) use the true currents as retained terms with zero vector error. With $v_D=\widetilde J_D/\widetilde H-D'$ and $v_C=v_G-v_L$ the integrands in the two squared prices are
$$
\begin{aligned}
 &|L'|^2+2L'\cdot v_L+|v_L|^2,\\
 &|G'|^2+|L'|^2-2G'\cdot L'
  +2(G'-L')\cdot(v_G-v_L)+|v_G|^2+|v_L|^2-2v_G\cdot v_L .
\end{aligned}
$$
In particular at each $r_i\ge6R/5$ the original mixed term is $-2\int\phi^2\,\widetilde J_G\cdot\widetilde J_L\,dz$, with both factors evaluated at the same argument. The correction error and the mixed term are not separate trial suprema. For $j=L,C$ set
$$
 p_{j,i}^2=\sup_\phi\int|j'|^2d\rho_{i,\phi}^\sigma,\qquad
 \mathcal K_\sigma^2=\frac1n\sum_i(\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2),
 \quad\omega_i=(r_i-R)/R=(R+1-j(i))/R.
$$
When using (6), $Q_*(r_j)\sum_a V(f_a)$ is an upper bound on $|j'|^2$. Alternatively (6) keeps the full residual in each direction. For (9) take $k=6$ in the uniform errors (10). At every square Minkowski and the source polynomial error bound give
$$
 \int\phi^2|\widetilde J_j|^2 dz\le
     (p_{j,i}+e_j+R^{-16})^2 Z_{i,\phi}.
$$
Null forms vanish. For $n>0$ and at most $2304 nR^4$ actual pivots, including the few-layer terms,
$$
 \mathcal T/\sqrt n\le\mathcal K_\sigma+48R^2\sqrt{e_L^2+e_C^2}
                                +48\sqrt2 R^{-14}.                 \tag{11}
$$
In [Local angular loss (20),(24)](LocalAngularLossInTheInvariantWilsonTransfer4D.md) the corresponding $\mathcal P/\sqrt n$ estimate replaces the last term by $576\beta R^2\sqrt{4+(2+A_X/\sqrt2)^2}\,b_{\rm err}\le R^{-14}$ eventually. The middle term in (11) is at most $R^{-30}$ eventually. Use $A_X=O_{n,h}(R^5)$ and $\beta=O_\delta(\log R)$. Empty sums cost zero. No common law or optimizer across pivots has been required.

In (3) take $\tau=\min(1,\sqrt{C_{\rm tar}})/(2^{18}\beta R^2)$. Direct summation gives
$\mathcal K_\sigma^2\le2304\cdot6\cdot96^2\beta^2 R^4\tau^2\le C_{\rm tar}/64$ on its success set. The new sufficient expectation for this route is
$$
                 E_0 Z\le \tau^2 e^{-24\beta} C_{n,h,\delta} e^{-\gamma R}.       \tag{12}
$$
At $\beta=c_1\log R+(51c_1/121)\log\log R+O_\delta(1)$, $c_1=11/(6\pi^2)$, the polynomial factor on the right is of order $R^{-4-24c_1}(\log R)^{-2-1224c_1/121}$. The gain relative to the cap proof is $e(24\beta)^3/c$ at the same wall, with $c=8/(3\pi^3)$. This gain alone leaves the required exponential decay unresolved. On the direct route the required bound remains $\max_\sigma\mathcal K_\sigma\le\sqrt{C_{\rm tar}}-(48\sqrt 2+3)R^{-14}$ outside one ordinary event per placement of probability at most $C_{n,h,\delta}e^{-\gamma R}$. The crude bound following (10) permits a price of order $\beta R^2(1+A_X)$.

For the moving cuts restore $\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$ in the likelihood and use $(x-d_x)/(aR_0(h,z))-(X_0-d_{X_0})/(A_0R_0(h))$ before likelihood subtraction. Use the one extra ordinary lower failure $M_c e^{-4v_c}$ and motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$ with $v_c=6\lfloor R/8\rfloor^4$, $M_c\le n(4R+1)^4$. Neither (12) nor the angular low modes are assigned to that failure.

The three-copy calculation and the two-copy interpretation here are paper arguments. The upper and lower comparisons concern uncut finite-volume laws. They do not establish the weighted physical estimate, Wilson persistence, a continuum limit or a gap.
