# The signed Wilson band at the physical contact

27 December 2026. A companion to *The signed Wilson response through two shells* (TS). The references (21) and (26) mean the force budget in *Wilson Local Divergence* and the signed band in TS respectively.

## Findings

The uniform ring estimate improves to $B\le C J$. It gives $\mathcal S_2(y)\le C\beta J$ at the actual normalized midpoint for every held exterior. The bound still costs $J/(\beta\ell^2)$ times the proposed budget, where $\ell=1+\log\beta$. Appendix A uses a skew bilinear perturbation of the Wilson transfer, parallel paths and a conditional exchange of exteriors.

The projected obstruction persists. Appendix C strengthens the spatial scale to $D=\lfloor c_0\beta^{1/6}\rfloor$. After any permitted exterior deletion the integrated squared response is at least $\exp(-CR/D)$ under ordinary records and $\exp(-B-CR/D)$ under midpoint records. The second lower bound is much too small to contradict the budget.

The main signed result uses the order, position and mass of alternating pieces of a **single signed measure after integration**. At distance $L^2/m^2$ from one, a violation invisible to the inner signed cumulative requires successive alternating intervals with quantitative net mass. At the original cutoff their guaranteed number in the balanced representation is of order $L$. For the original path measure the count is smaller, as quantified in §4. A second representation with a bounded label permits narrower windows at the same error. Neither test presumes that a slow mode has one sign.

**Status.** I do not prove the proposed budget or an admissible counterexample to it. There is a surviving obstruction to a uniform contraction argument and a separate obstruction to using rapid relaxation of the full balanced posterior. The latter has a different spectrum from the two-shell update.

## 1. Exact law and normalization

Use the [endpoint conventions](https://github.com/edwinboston1-svg/III/blob/34af929792045badd73e408e0a35fc22c7490bbe/LEAN/aperanton/ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md) and [integrated strip paper](https://github.com/edwinboston1-svg/III/blob/34af929792045badd73e408e0a35fc22c7490bbe/LEAN/aperanton/ContactEntropiesFromWilsonStripsInAnAnnulus4D.md). Use probability Haar on positive SU(2) links of the periodic four-torus, $4\mid N$, $N>8R+8$, unit quaternions, and
$$
 D_p=2-2\operatorname{Re}U_p,\qquad
 \mathsf W(dU)\propto\exp(-\beta\sum_p D_p)\,dU .
$$
The six increasing faces per site are counted once. Radii are sup distances of positive-link bases to the center, taken as zero below. Write
$$
 R=\lfloor\delta/(16a_j)\rfloor,\quad
 \beta=c_1\log R+(51/121)c_1\log\log R+O_\delta(1),\quad c_1=11/(6\pi^2),
$$
$$
 H=\lfloor R/2\rfloor,\quad a=\lfloor3R/5\rfloor,\quad b=\lfloor4R/5\rfloor,
 \quad r=\lfloor R/40\rfloor,\quad r_\pm=a\pm r.
$$
The contact $C$ contains all $J=256a^3+64a$ links based at radius $a$. For $h=(1,k,l)$ with $(k,l)=(1,2)$ or $(2,3)$ and $\epsilon=\pm1$ use
$$
 E_h(v)=8\operatorname{Im}U_{01}(v)\cdot
 \operatorname{Im}\left[U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1}-U_{kl}(v)\right],
 \quad
 S=\epsilon\frac{32R}{c_h}\sum_{v\in\{0,\ldots,H\}^4}
      [E_h(v)-\mathsf W E_h(0)] .
$$
Only bases through $H+1$ enter, including the shared direction in F112. Let $y$ be the full exterior beyond $b$, $\mathfrak m$ its ordinary law, $\nu_y$ the normalized ordinary filling and $z_1(y)=\nu_y e^S$. Fix one uncut maximizer $y_*$ of this continuous function for each head and sign. The two filling laws on the common interior are
$$
                 P_y=\nu_y,\qquad Q=e^S\nu_{y_*}/z_1(y_*) .
$$
In particular $Q$ is fixed as $y$ varies. Separated source balls at distance at least $16R/3$ have no crossing face in common. Conditioning on their full exterior allows the corresponding per-slot kernels. Any joint exterior law retains its own joint partition function.

For the mask $T\subset C$, the record $z$ contains the exact links of $C\setminus T$ and $n\asymp\beta^2\ell^2$ independent signs per coordinate on each latent $x$ of $T$, with plus probability $1/2+x_i/4$. All signs refer to the same latent link on that edge. All later evidence is retained. A predictable permutation of a complete array with independent order coins is harmless. Selection by the value of the array is outside this experiment.

Use counting measure and Haar. Write $p_y,q,\mu$ for the record densities of $P_y,Q,\mathsf W$, suppressing $T$. Set
$$
 A_y=\int\sqrt{p_yq},\quad \rho_y=\sqrt{p_yq}/A_y,\quad
 R_y^P=\rho_y(dz)P_y(dU\mid z),\qquad R_y^Q=\rho_y(dz)Q(dU\mid z).
$$
At an exact link $x$ orient each incident face as $x a_j^{-1}$, $A_e=\beta\sum_{j=1}^6 a_j$ and $F_e=2\Pi_x A_e$ in the left-variation frame $\omega x$. Then
$$
 G_e(y,z)=\nabla_e\log(p_y/q)
          =E_{P_y}[F_e\mid z]-E_Q[F_e\mid z],\qquad |G_e|\le24\beta .
$$
This follows by differentiating the normalized integrals at the exact coordinate. It uses the absence there of a direct source, crossing weight difference or other likelihood. All gradients are in common raw frames. In the equally weighted mixture of the two conditional fillings, labeling the first by $+1$ and the second by $-1$, $G_e=2\sum_i E[\Delta b_i\,\Delta f_i\mid z]$ for the martingales of that label and $F_e$. This follows by orthogonality, starting with the record. Every square of $G$ below is after this sum.

Define the squared norm of a vector array by
$$
 \|V\|_2^2=\int_0^1\frac{dt}{1-t^2}\,E_{T\sim{\rm Ber}(t)^{\otimes C}}
                      E_{\rho_y}|V(T,z)|^2,\qquad
                  \mathcal S_2(y)=\tfrac12\|G\|_2^2 .                  \tag{1}
$$
Arrays vanish at $T=C$. A subscript "ord" replaces $\rho_y$ by $p_y$ only. The original papers use $dt/(1-t)$, giving $\mathcal S_1$. Exactly $\mathcal S_2\le\mathcal S_1\le2\mathcal S_2$. For $k$ prescribed exact links the integrated weight is
$$
 w_k=\int_0^1\frac{(1-t)^{k-1}}{1+t}\,dt,\quad
 w_1=\log2,\quad w_{k+1}=2w_k-1/k,\quad
                   1/(2k)\le w_k\le 1/k .
$$
Indeed $1-t=2-(1+t)$. The total exact row weight is $J\log2$. Forcing one bit exact leaves $dt/(1+t)$ and independent Bernoulli bits elsewhere. There is no extra factor $t$. At an exact coordinate $\Delta p_y/p_y=E_{P_y}[|F_e|^2-6 A_e\cdot x\mid z]$ and similarly for $q$. Integrating $\Delta\sqrt{p_yq}$ in this record coordinate gives the equivalent signed lift formula of (21) with the stated mask measure. This uses no free-link identity on a pinned posterior link.

### Boundary weights and gauge constraints

Let $X=(X_-,X_+)$ be both complete layers at $r_\pm$, and $\lambda_z$ their ordinary posterior at $y_*$ given $z$. Use
$$
 b_- =K_{r_- -1,X_-}e^S,\qquad
 b_+=\Xi_{r_+,b}(X_+,y)/\Xi_{r_+,b}(X_+,y_*) .
$$
$K$ is the normalized ordinary inner filling, $\Xi$ the open-closed ring integral of all weights touching a free link. No face skips a layer. If $\lambda$ is the ordinary pre-record law of $X$ at $y_*$ and $p_*$ its record density, then
$$
 p_y=p_*\,\lambda_z b_+/(\lambda b_+),\qquad
 q=p_*\,\lambda_z b_-/(\lambda b_-),\qquad \lambda b_-=z_1(y_*).
$$
Constants from held data cancel in these quotients. The two posteriors at $X$ are $b_\pm\lambda_z/(\lambda_z b_\pm)$. Put
$$
 L_X=\log b_+-\log b_-,\qquad
 \lambda_{s,z}=\frac{b_-^{1-s}b_+^s\lambda_z}{\lambda_z(b_-^{1-s}b_+^s)} .
$$
Let $U_T(X,z)$ be the vector of mean forces on the exact links under the common central filling given $X,z$. Differentiating the normalized shell quotient gives
$$
 G=\int_0^1\operatorname{Cov}_{\lambda_{s,z}}(U_T,L_X)\,ds .               \tag{2}
$$
This interpolation is formed after integrating the two ends. For comparison, if $D_y$ is the difference of the crossing log actions at $y$ and $y_*$, the physical filling path is proportional to $e^{(1-s)S+sD_y}\nu_{y_*}$, with the record likelihood and its own conditional denominator. Its covariance uses $D_y-S$. Its endpoint difference is (2) even though the intermediate laws may differ.

Let $B$ bound the log cross ratios of the rings used at the contact and at $r_\pm$. All widths exceed $R/16$ eventually. Appendix A below gives $B\le C J$ eventually, using $2\lfloor R/2000\rfloor\ge\beta^{20}$. The ring cross ratio bounds the oscillation of the induced log density ratio on the inside. Integrating a positive multiplier against two such laws bounds the change of its log expectation by the same oscillation. Thus $\operatorname{osc}L_X\le2B$ and $e^{-2B}\le p_y/q\le e^{2B}$ also after the common channel, by conditional averaging. Consequently
$$
 \int_0^1\operatorname{Var}_{\lambda_{s,z}}L_X\,ds
      =\lambda_{1,z}L_X-\lambda_{0,z}L_X\le2B,\qquad
                   p_y/\rho_y=A_y\sqrt{p_y/q}\le e^B .                    \tag{3}
$$
The first identity follows by differentiating the mean. With $K(s,z,T)=\|\operatorname{Cov}_{\lambda_{s,z}}U_T\|_{\rm op}$, (2) gives $\mathcal S_2\le B\int (\int K\,ds)\,d\omega$, with $d\omega$ the measure in (1). With the new ring bound even $O_\delta(\beta^2\ell^2/J)$ suffices for this integral.

The following families remove $4[(2a+1)^3+(2a-2)^3]$ links. In each direction take bases with that coordinate $a$, or bases with that coordinate $-a$ and all other coordinates in $[-a+2,a-1]$. The head has a unique incident contact. Gauge rotation there proves the latent Haar factor independent of the other contacts under both endpoints and at fixed remote shells. Its noisy string has the same Haar mixture for both. This removes asymptotically a quarter of the links even in (2). At any vertex, simultaneous gauge variation $x\mapsto e^{u}x$ on outgoing and $x\mapsto xe^{-u}$ on incoming exact links gives the log-ratio derivative
$$
 (E_{P_y}[\cdot\mid z]-E_Q[\cdot\mid z])
 \sum_{\text{incident noisy links}}\partial_u\log K_l .
$$
Indeed change the integrated variables by the same gauge. For one recorded sign $\sigma$, this derivative is $\sigma\partial_u x_i/(2+\sigma x_i)$. The incoming left-frame vector is $-\operatorname{Ad}_x u$. For a noisy incident link free in its own posterior coordinate, integration by parts gives $E[F_{e,v}\mid z]=-E[\nabla_v\log K_e\mid z]$ in the corresponding frame. At a head the incoming force is $-\operatorname{Ad}_{x^{-1}} F_e$, with the transport inside the expectation. Thus the stacked force means sum to zero at each contact vertex separately in each endpoint. This does not set the exact-only sum to zero at mixed vertices. This gives exact transverse constraints at entirely exact vertices and a likelihood term at mixed ones. The response below uses tangential contact links.

## 2. Audit of the two estimates and the physical upper bound

I used the TS manuscript with SHA-256 prefix `a1b3a19dc8fb813d`. In its original Appendix A the movement of the grid and the rotation entropy have separate costs. In the patch range $B_{\rm grid}=2^{12k}$ and $D_{\rm grid}=\log_2(\sqrt\beta/L)$, the small quantities are $2^{143k-D_{\rm grid}}$ and $4\cdot 2^{11k-D_{\rm grid}}$. The simple steps contribute $O(1+\log\ell+\ell H_{\rm grid}/\sqrt\beta)=O(\sqrt\ell)$ for $H_{\rm grid}\le\sqrt{\beta/\ell}$, and the geometric patch sum is $O(\sqrt\ell)$. The inverse fourth moment closes since $10.8>8(1.002)$. This yields the old gauge cost $CR^4\ell/\beta$. The independent rotation caps cost $O(R^3\ell)$ in relative entropy, and averaging over at least $R/40$ cuts gives $O(J\ell)$ in all. The old trial rotations could depend on the full field because the Haar exchange was evaluated under the independent reference. The new proof avoids that entitlement entirely. The rotations used for the change of variables depend only on the unswapped links. Distinct marks in the transfer calculation require distinct transverse edges **on each coincident interval**. A transverse edge can recur on disjoint time intervals.

For the projected obstruction of TS §§2–5 the integration by parts is first on ordinary unobserved links, then on record coordinates. The reflected test is averaged over the signs only, with the full ordinary score already a deterministic function of that record. The site reflection is in the **time coordinate**. The fixed maximizer cancels from the centered test separately in each trial. Appendix C gives the improved gauge, and §5 below details the projection and deletion. There is no use of an ordinary moment bound on the competing law at an ordinary rare prefix.

### Uniform upper bound with all normalizers

For each $s$ define the pre-record strip law $D_s$ by multiplying the ordinary strip at $y_*$ by $b_-^{1-s}b_+^s$ and dividing by its own expectation of that product. The lift of $\lambda_{s,z}$ in TS §6 is exactly $D_s(\cdot\mid z)$. Denote its record density by $p_s$ in this section. The two factors each have log oscillation at most $B$. Hence the log density ratio of the normalized pre-record law to the ordinary reference is bounded in absolute value by $B$. This also holds after the common channel. The midpoint is the normalized geometric mean of the two endpoint record densities. Thus $|\log(\rho_y/p_s)|\le 3B$ by comparison to the same reference record. Write $R_{T,s}=\rho_y(dz)D_s(dU\mid z)$. Its entropy relative to $D_s$ with the channel appended is the record entropy, at most $3B$.

Without observation under $D_s$, a single contact row conditional on all other links has density proportional to $e^{2A_e\cdot x}$. The two boundary weights miss its star. For $u=1-A_e\cdot x/|A_e|$ and $r_0=|A_e|>0$, the density of $u$ is proportional to $e^{-2r_0 u}\sqrt{u(2-u)}$ on $(0,2)$. Relative to the gamma law of shape $3/2$ and rate $2r_0$ the extra factor is decreasing. Therefore $E e^{r_0u}\le2^{3/2}$ by opposite monotonicity. Now $|F_e|^2\le8r_0^2u\le48\beta r_0u$, with the zero case immediate. Color by direction and parity of the sum of transverse base coordinates. No face uses two links of a single color, and the rows of that color are independent conditionally on the rest. Hölder over the eight colors gives
$$
 \log E_{D_s}\exp\left(\sum_{e\in C}|F_e|^2/(384\beta)\right)
                 \le (3J/16)\log 2.
$$
The entropy inequality yields for every $s,T$,
$$
 E_{R_{T,s}}\sum_{e\in C}|F_e|^2
                \le 384\beta\big(3B+(3J/16)\log2\big).                  \tag{28}
$$
This bound uses the full unobserved star only before transferring to its actual lift.

To avoid a spurious mask logarithm, force one link exact and compare the lift after appending that link's fresh string. In the notation $p,q,p_s$ at $(w,x)$ and $p',q',p_s'$ at $(w,u)$ with the new signs $u$, the density of the new completed lift relative to the old completed lift extended with this same channel is
$$
             \frac{A}{A'}\sqrt{\frac{p'q'}{pq}}\frac{p_s}{p_s'} .
$$
All three input log densities have chord slope at most $12\beta$, by mixing the bare row against a positive measure independent of $x$. From TS Appendix B (N2), $A/A'=1-o(1)$ uniformly. Conditional on any latent $x$, with probability at least $11/12$ the ambient gradient of $\log K_u(x)$ has norm at most $4\sqrt n$. Its mean is zero and the second moment is $\sum_i n/(4-x_i^2)\le4n/3$. The ambient Hessian on the ball is between $-nI$ and $-nI/9$. For $d=|x'-x|$, on this event,
$$
 -4\sqrt n\,d-nd^2/2\le \log(K_u(x')/K_u(x))
                               \le4\sqrt n\,d-nd^2/18 .
$$
For each of the three densities $p'/(p K_u(x))$ and its analogues lie between $c n^{-3/2}$ and $C n^{-3/2}$. Integrate on the cap $d\le1/\sqrt n$ for the lower bound and use the radial density at most $C d^2$ with the extra $12\beta d$ in the exponent for the upper. Thus the lift ratio is bounded below there. Averaging over the fresh string bounds the old expectation of any nonnegative old completion cost by a constant times its new expectation with the old $x$ taken from the latent field.

For clarity, the last use of TS (N2) needs only a constant lower bound. On each retained $w$ the log ratio has chord slope $24\beta$. With the common sign block use the nearest-sphere estimate from the clipped vector $4\overline{1_+}-2$ coordinatewise. Its error $d$ has tail $\le 8e^{-nd^2/128}$ by the four scalar Hoeffding bounds and the factor two for projection. The variational formula
$$
 \sqrt{p'q'}=\min_u (p'e^{-u/2}+q'e^{u/2})/2
$$
at a fixed output permits $u$ equal to the input log ratio at the estimate. Integrating gives $A'/A\le\sup_x E[\cosh(12\beta d)\mid x]=1+O(\beta^2/n)$, by integrating that tail. Cauchy gives $A'\ge A$.

Now apply the force-one-bit comparison for each $e$, with measure $dt/(1+t)$, and then TS (28) as proved above. If $V_s$ is the trace of the conditional covariance of all exact forces in the strip at $s$, this gives
$$
 \int\!\int_0^1 V_s\,ds\,d\omega\le C\beta(B+J)\log2,\qquad
 \mathcal S_2(y)\le C\beta(B+J)\log2\le C'\beta J.                     \tag{4}
$$
For the second bound use the sum of the two endpoint second moments with the factor two in the squared difference. The first bound also applies at each fixed $s$ before averaging it. The direct signed estimate below avoids taking the square before summing over the two boundaries. Formula (4) is only the current upper estimate. At $J\sim(6912/125)R^3$ its ratio to $\beta^2\ell^2$ grows on the scale $R^3/[\log R(1+\log\log R)^2]$.

## 3. The original measure and its complementary intervals

Equations (23) and (24) retain TS numbering. All spectral measures in this section are on the conditional strip at the actual record.

Fix $T,z,y$ and $s$. Lift $\lambda_{s,z}$ to the entire strip between $r_-,r_+$ inclusive, with the common conditional kernel in its interior. On relative layers $-r,\ldots,r$ the endpoint weights act only on the two individual ends. At layer zero the exact pins remove coordinates and the complete sign likelihood remains. Since no face skips a layer, given one parity the other layers are independent. Let $P$ integrate the even layers conditionally, $Q'$ the odd layers, and $K_s=P Q'P$ on the true lifted Hilbert space. These are orthogonal conditional projections and $0\le K_s\le1$. This notation for $P$ in the spectral calculation is local. The eigenvalue one consists only of constants. Indeed equality of the two projection contractions there implies dependence on each parity separately. On the free coordinates the law is equivalent to product Haar, so the common measurable functions are constant by Fubini.

Let $A_s v$ be the centered scalar product of the vector of unintegrated exact-link forces with a deterministic vector $v$ of contact components, and $L_s=L_X-E_s L_X$. Let $E_s^K$ be the spectral resolution of $K_s$. Define a **vector signed measure** on $[0,1]$ by
$$
 v\cdot\nu(I)=\int_0^1\langle P A_s v,E_s^K(I)P L_s\rangle_s\,ds .
$$
Spectral integration can be performed first for polynomials, then continuous functions by uniform approximation, then Borel functions by bounded monotone classes on matrix elements. Measurability follows from the explicit conditional integrals. The variation is finite, bounded by integrating the Hilbert–Schmidt norm of the first map times the norm of the second variable, by orthogonality and Cauchy across disjoint spectral sets.

Put $m=\lfloor(r-5)/2\rfloor$. For every polynomial $p$ of degree at most $m$,
$$
                         \int p(\lambda)\,\nu(d\lambda)=p(1)G.          \tag{23}
$$
The initial force uses layers $-1,0,1$. Each conditional update grows its support by at most one. For any test of the two ends, a single update preserves the pairing while its incoming function misses the ends. Even if the ends are among the updated layers, their conditional draw is independent of the updated layers used by the incoming function. This proves the assertion for powers via $K_s^j P$, using at most $2j+1$ updates. The last $P$ on the end test can be dropped by orthogonality when the other factor lies in its range. Integrate over $s$ and use (2). In fact the same argument holds at each $s$ for arbitrary tests of $X$.

### Sign changes that survive the last projection

If $v\cdot G\ne0$, the scalar measure $\nu_v=v\cdot\nu$ has zero atom at one but its moments of orders $0,\ldots,m$ all equal $v\cdot G$. Hence $(1-\lambda)\nu_v$ annihilates the polynomials of degree at most $m-1$. It cannot be separated into fewer than $m$ changes of sign along ordered intervals. Indeed otherwise multiply by the product of the at most $m-1$ linear factors at the separating points and choose the overall sign. The resulting integral is strictly positive unless the measure is supported entirely at these points. That case gives zero measure by the Vandermonde equations, also impossible. The statement applies with singleton sign intervals as well, by counting a repeated separator twice if needed. In particular positivity of the auxiliary operator does not imply positivity of its cross spectral measure. A one-sign reduction already fails on the final score tested in §5. The statement concerns the $s$-integrated scalar measure itself.

### Fast and slow parts

For $0<\tau<1$ use
$$
 p_m(\lambda)=\frac{T_m(2\lambda/(1-\tau)-1)}
                         {T_m((1+\tau)/(1-\tau))},\qquad
 T_m(\cos u)=\cos(mu).
$$
The supremum on $[0,1]$ is at most one and on $[0,1-\tau]$ at most $2e^{-2m\sqrt\tau}$, by $\operatorname{arcosh}((1+\tau)/(1-\tau))=2\operatorname{artanh}\sqrt\tau$. The variation estimate above and (3) give the pointwise bound
$$
               |\nu|([0,1])\le12\beta\sqrt{2B(J-|T|)} .                 \tag{24}
$$
There is an integrated improvement. Put $|\nu|_{\rm tot}=|\nu|([0,1])$. At each $z,T$ bound the Hilbert–Schmidt factor by $\sqrt{V_s}$ and use Cauchy in $s$ with (3). Then
$$
 \big\||\nu|_{\rm tot}\big\|_2
 \le (2B\int\!\int V_s\,ds\,d\omega)^{1/2}
 \le C\sqrt\beta\,J.                                                   \tag{5}
$$
In particular at $\tau=(\log(2J)/(2m))^2$ the fast norm is at most $C\sqrt\beta$ by (23). Even the pointwise estimate (24) gives a squared error at most $288\beta^2(B/J)\log2$. Thus with
$$
                 Z=\int_{(1-\tau,1]}p_m\,d\nu
$$
we have $\|Z-G\|_2=O(\sqrt\beta)$. This proves the equivalence at (26), with both boundaries and the interpolation integrated before the square.

### An excluded interval at the extreme edge

Here is a separate, weak but uniform lower cutoff on $1-\lambda$ for the actual strip update. Write $d=2r+1$ for its number of layers. Factors depending only on one layer include the endpoint weights, pins and likelihoods. All other factors join neighbors. Let $M_c$ be the maximum number of faces across a seam, so $M_c\le5000R^3$ by counting six faces per possible base in the two layers. For example the base of an increasing face must have radius in the two seam values. Let $\pi$ be this strip law at $s$.

Draw two independent fields $U,V$ from $\pi$ and form $W_j$ with the first $j$ layers from $V$ and the rest from $U$. Swapping those layers in the pair is a Haar involution on the remaining free coordinates. All one-layer weights cancel in the product. At the seam each of the two face deficits lies in $[0,4]$. Hence the density of $W_j$ relative to $\pi$ is bounded by $e^{8\beta M_c}$. For any real function $f$ of the odd layers, subtract $E_\pi[f\mid\text{all layers except }j]$ from both terms of $f(W_j)-f(W_{j-1})$. The subtracted value is the same. Squaring, summing the telescoping differences and using Cauchy gives
$$
 \operatorname{Var}_\pi f
 \le 2d e^{8\beta M_c}\sum_j E_\pi\operatorname{Var}_\pi(f\mid\text{all except }j)
 \le 2d^2 e^{8\beta M_c}\langle f,(1-K_s)f\rangle_\pi .
$$
Even-layer contributions vanish and for odd $j$ the conditioning contains all even layers. Thus on the centered range of $P$, the original spectral weight vanishes for
$$
              0\le1-\lambda<(2d^2)^{-1}e^{-8\beta M_c}.               \tag{6}
$$
There is no polynomial claim here. This argument uses the separate endpoint factors of (2). It does not swap a coupled end factor one end at a time.

## 4. Ordered sign changes with a quantitative price

This section proves a signed estimate on the band in (26). It uses the **net signed integrals** over ordered intervals. Counting changes without their size would allow arbitrarily small oscillations.

Use $x=1-\lambda$ in this section. Fix $y$ and an arbitrary real vector test $v=v(t,T,z)$ of norm at most one in (1). For the direct test define the scalar signed measure
$$
  \sigma(I)=\int v\cdot \nu(\{\lambda:1-\lambda\in I\})\,d\omega,
  \qquad g=\int v\cdot G\,d\omega .
$$
The vector components and dimension vary with the mask. The field at $z$ is paired after integrating in $s$, including its sign. One may take $v=G/\|G\|_2$ when nonzero. The normalization then involves the whole experiment, never division by the score at a particular record. For a sufficient criterion use all unit tests without knowing $G$. We have
$$
 \int p(x)\,d\sigma(x)=p(0)g \quad(\deg p\le d_*),\qquad
 \|\sigma\|_{\rm TV}\le V .                                            \tag{7}
$$
For the direct measure $d_*=m$, $V=C\sqrt\beta J$ by (5). The second, balanced measure uses exactly the same $g$ with $d_*=\lfloor0.89m\rfloor$, $V=C\sqrt{\beta J}$ by Appendix B. Only their moments up to the common degree are identified.

### An interval estimate

Take $0<u<v_0<1/4$. Define
$$
 E_u=\sup_{0\le x\le u}|\sigma([0,x])|,\qquad
 P_k=\sup_{I_1<\cdots<I_k\ \subset (u,v_0)}
          \min_{1\le j\le k}\big[(-1)^{j-1}\sigma(I_j)\big]_+ .
$$
The $I_j$ are disjoint successive intervals, possibly with gaps, with endpoints included or excluded and with singletons allowed. Reversing the scalar test handles a negative $g$. For integers $a\ge1$, $D_*\ge2$, $k\ge1$ with
$$
       k\lceil u^{-1/2}\rceil\le D_*,\qquad
                  2a+2D_*\le d_* ,
$$
we have the following estimate with an absolute constant $C$.
$$
             g\le C(E_u+P_k)+4e^{-4a\sqrt{v_0}}V .                     \tag{8}
$$
In particular there is **no factor $k$** on the alternating interval price. This is important when $k$ grows with the level.

**Construction.** Write $\theta=2\arcsin\sqrt x$. Use the envelope
$$
 H_d(x)=\left(\frac{\sin(d\theta/2)}{d\sin(\theta/2)}\right)^2,\qquad
 S_b(x)=(1-x/b)H_{\lceil b^{-1/2}\rceil}(x),\quad u\le b\le v_0.
$$
The squared finite geometric sum gives $\deg H_d\le d-1$ in $x$. It also gives $0\le H_d\le1$ and $xH_d\le d^{-2}$. Therefore $|S_b|\le1$, $S_b(0)=1$ and its sign, except at zeros, is that of $b-x$. For a list of at most $k$ separating points $b_i$ the product $Q=\prod_i S_{b_i}$ has degree at most $D_*$. Let
$$
 p(x)=
 \left[\frac{T_a(2(1-x)/(1-v_0)-1)}
             {T_a((1+v_0)/(1-v_0))}\right]^2 H_{D_*}(x) Q(x).
$$
Its degree fits (7), $p(0)=1$, and $|p|\le4e^{-4a\sqrt{v_0}}$ on $[v_0,1]$. On $[0,v_0]$ the squared Chebyshev factor decreases from one, with variation at most one.

Here are explicit bounds for the variation on $[0,v_0]$. If a trigonometric polynomial of degree at most $d$ is bounded by one on the circle, its derivative is at most $ed$ for $d\ge1$. To verify, multiply by the $d$th power of the circle variable, apply the maximum principle inside and to the reversed polynomial outside, then use Cauchy's estimate on a complex angle disk of radius $1/d$. Also $\int_0^\pi H_d\,d\theta=\pi/d$ by the geometric sum. Its variation is bounded by $e$ up to $1/d$, and thereafter
$$
 |\partial_\theta H_d|\le \pi^2/(d\theta^2)+\pi^3/(d^2\theta^3)
$$
by differentiating and using $\sin(\theta/2)\ge\theta/\pi$. The $Q$ derivative costs at most $eD_*\int H_{D_*}\,d\theta=e\pi$. Thus
$$
       |p|\le1,\qquad \operatorname{Var}_{[0,v_0]}p
       \le 1+e+\pi^2+\pi^3/2+e\pi<39 .
$$
The bound stays uniform in the number and location of the zeros. The extra envelope of degree $D_*-1$ is what removes the possible factor $k$. Stieltjes integration by parts bounds the signed term on $[0,u]$ by $40E_u$.

**Choice of separators.** First assume finitely many middle atoms and let $h>P_k$. Start with sign $+$. Scan the atoms in increasing order until some interval since the last restart has signed mass, in the current sign, greater than $h$. Place a separator exactly at that triggering atom. It contributes zero to the filtered integral. Reverse the sign and restart strictly after that atom. If there were $k$ triggers, their witnessing intervals would contradict $h>P_k$. In each remaining stretch every consecutive interval has signed mass at most $h$ in the designated sign. Since the sign of $p$ there is the designated sign or zero, its contribution is at most $h$ times the maximum of $|p|$ there plus $h$ times its variation there. To see this integrate the masses of the superlevel sets of $|p|$ over heights. For a finite list the integral of the number of runs above the height equals the initial height plus all positive increments. Starting a new stretch after a separator starts from height zero. Thus the **sum** over stretches is bounded by $40h$, including the first height.

For a general finite signed measure partition $(u,v_0)$ into ordered bins of mesh tending to zero and compress each bin to one atom with its net mass. Its alternating interval price cannot increase since a consecutive string of bins is itself an interval. Apply the algorithm only on these bins, leaving the inner and fast pieces unchanged. For fixed level the chosen polynomials have uniformly bounded derivatives in the angle, so replacing atoms back by the original measure costs $o(1)\|\sigma\|_{\rm TV}$ by uniform continuity of $\theta(x)$. Use (7) on the original measure at every mesh. Passing to the limit and then to $h\downarrow P_k$ proves (8) with $C=40$. This argument includes singular spectra.

### Physical substitutions

Put $v_0=\tau$, $u=(L/m)^2$ and $1\le L<\tfrac12\log(2J)$. In the **balanced** measure take
$$
 a=\lfloor0.30m\rfloor,\qquad D_*=\lfloor0.13m\rfloor,\qquad
 k=\lfloor L/16\rfloor .
$$
Use $L\ge16$. The rounding inequalities hold eventually because $k\lceil m/L\rceil\le(m+L)/16$. The fast term is $O(\sqrt\beta\,J^{-0.10})$. Hence if $\|G\|_2/(\beta\ell)$ diverges along a sequence while $E_u=O(\beta\ell)$ in the maximizing test, the interval $(u,\tau)$ contains at least $\lfloor L/16\rfloor$ successive intervals with alternating **net** mass at least $\|G\|_2/100$ eventually. This holds also with $L=\tfrac14\log(2J)$, giving order $\log J$ such intervals inside the original numerical cutoff. The measure in this assertion is the balanced one.

For the **original** path measure set
$$
 \eta=\frac{\log\beta}{2\log(2J)},\quad
 a=\lfloor (1-\eta)m/2\rfloor,\quad D_*=\lfloor\eta m/2\rfloor,\quad
 k=\lfloor\eta L/4\rfloor .
$$
Whenever $k\ge1$ the degree inequalities again hold eventually. Now $4 e^{-4a\sqrt\tau}V=O(\beta)$ because $(2J)^\eta=\sqrt\beta$. For $L=\tfrac14\log(2J)$ this forces $\lfloor(\log\beta)/32\rfloor$ such intervals **in the actual $s$-integrated measure**, unless the inner signed cumulative is large. For order $\log J$ intervals in this original measure one can use $v_0=4\tau$, $a=\lfloor0.30m\rfloor$, $D_*=\lfloor0.13m\rfloor$, $k=\lfloor L/16\rfloor$ instead. This enlarges the interval and is a different assertion.

For orientation, $P_k\le V/k$ follows by disjointness alone. The balanced variation estimate can be localized further by (B5), giving $P_k\le C\sqrt{\beta J}/(k L)$ when $u=(L/m)^2$. Even at $L$ proportional to $\log J$ this upper estimate is larger than $\beta\ell$. More cancellation is needed within the successive intervals or against the inner term.

This leaves a concrete sufficient Wilson estimate at the exact cutoff. For either specified pair of parameters and every integrated unit test, it suffices that
$$
                        E_u+P_k\le C_\delta\beta\ell.                   \tag{9}
$$
Equivalently for a vector test version, one may bound signed cumulative vectors in the integrated Hilbert norm and exclude a common unit direction having the indicated alternating large net projections. Condition (9) does not ask that the entire variation be small. Neither the force moment nor the gauge Ward relations proved here bound these two terms at (9). The actual equality (26) permits cancellations beyond this sufficient condition.

## 5. A lower test after projection and exterior deletion

Use the plane cochains and positive coefficients of TS (6)–(9), with the improved frame in Appendix C. Local time zero is on the top contact facet at physical time $a$. The exact patch contains $K_0=4(2M+7)^3$ links in the contact box there, with $M$ as in Appendix C. All other links may be either exact or noisy. The projected observable and the test for the held exterior are as follows.

Let $\Psi$ be the ordinary Wilson adjoint in Appendix C and $k$ its measured coefficient vector. For $\Phi=E_{\mathsf W}[\Psi\mid z]$, testing against functions smooth in the exact links with arbitrary dependence on all signs gives
$$
 \Phi=-\operatorname{div} k-k\cdot\nabla\log\mu,\qquad
 E_{\mathsf W}\Phi=0,\quad \|\Phi\|_\infty\le C\beta,\quad
 \|\Phi\|_{L^2(\mathsf W)}\le C D^{-4}.
$$
Indeed the derivation acts only on exact arguments of the channel. The leading approximation to $\Psi$ in Appendix C is measurable on the patch, so ordinary projection has second-norm error at most $C\epsilon_D D^{-4}$. By Cauchy with $\||V'|^2\|_2\le CD^{-4}$ this gives $E_{\mathsf W}\Phi |V'|^2\ge cD^{-8}$ for small fixed $c_0$.

Average $D^4\Phi$ over all signs given the contact to get $F_0$. It is a function only of the contact. For reflection $\theta_j$ at physical time $a+1+j$ put $C_j=E_{\mathsf W}F_0\theta_j F_0$. Reflection uses the inverse on reversed links. Conditional on spatial links in this plane and its antipode the two open halves are independent reflected copies. This proves positive semidefiniteness of the reflection pairing on the half including its boundary spatial links. The size condition on $N$ keeps the supports inside the required halves. By Cauchy at the fixed reflection plane with the test shifted to the two distances $j-1,j+1$ and by translation invariance, $C_j^2\le C_{j-1}C_{j+1}$. We have $C_0\le C$ and $C_{D-1}\ge c$ by Cauchy at plane $a+D$ with the boundary test $D^4|V'|^2$. The common temporal frames drop out of its norm. Log convexity gives $C_j\ge c'e^{-Cj/D}$ for $j\ge D-1$ in range. No link-bisecting reflection is used.

Take $j_R=\lceil (b-a+2)/2\rceil$ and $h_T=\theta_{j_R}F_0$. The reflected links are all held, even allowing for orientation reversals. Then
$$
 E_{\mathsf W}\Phi h_T\ge cD^{-4}e^{-CR/D},\quad
 \|h_T\|_2\le C,\qquad \|h_T\|_\infty\le C D^4\beta.
$$
Writing $g_y=\nabla\log p_y$ and $g_\mu=\nabla\log\mu$, one has $g_\mu=E_{\mathsf W}[g_y\mid z]$. Integration with the normalized $p_y$ gives $E_{p_y}\Phi=E_{p_y} k\cdot(g_y-g_\mu)$. Therefore
$$
 E_{\mathsf W}\Phi h_T=
 E_{\mathsf W}\left[(k\cdot G)(h_T-E_{\mathsf W}[h_T\mid z])\right].       \tag{10}
$$
The subtracted $Q$ score is a fixed function of the record and integrates to zero against the centered factor. This is the actual final projection. For any $\mathcal Y$ with $\mathfrak m(\mathcal Y^c)\le C_\delta e^{-\gamma R}$, $\gamma>0$ fixed, deleting its complement on the right costs at most $CD^4\beta^2\mathfrak m(\mathcal Y^c)$, using $\sum|k_l|\le C$. Cauchy and the centered second moment imply
$$
 \int_{\mathcal Y}\mathfrak m(dy)\ E_{p_y}\sum_{l\in{\rm patch}}|G_l|^2
                      \ge cD^{-8}e^{-CR/D}.                            \tag{11}
$$
This holds per allowed mask. Multiplying by $w_{K_0}\ge1/(2K_0)$, using (3) and absorbing polynomial factors gives
$$
 \int_{\mathcal Y}\mathcal S_{2,\rm ord}\,d\mathfrak m\ge e^{-CR/D},
 \qquad \int_{\mathcal Y}\mathcal S_2\,d\mathfrak m\ge e^{-B-CR/D}.      \tag{12}
$$
It holds separately on the intersection of the four retained events. The charge tests with bases from $R+1$ through $2R-1$ are decided by the held data. The deletion here is from the ordinary exterior, with no change to any uncut maximizer.

**Where the midpoint price enters.** Write $z=(w,x)$ with $x$ the patch and $w$ the complete remaining record. The conditional midpoint on $x$ given $w$ is exactly the normalized geometric mean of the two endpoint conditionals. Since $|\nabla_l\log(p_y/q)|\le24\beta$ and each sphere has diameter $\pi$, its density dominates $p_y(dx\mid w)$ times $e^{-12\pi\beta K_0}$. This still gives the first exponential order in (12) if $w$ is sampled under $p_y$. In the actual midpoint, however, $w$ has density
$$
       \frac{\sqrt{p_y(w)q(w)}}{A_T}
                    \int\sqrt{p_y(dx\mid w)q(dx\mid w)} .
$$
The last integral denotes affinity in common Haar coordinates. Thus control of the complement weight on the detected records is needed to remove the $B$ price. A small ordinary roughness probability does not supply this.

### A simultaneous test on retained exteriors

There is also a simultaneous, weaker lower bound for the four scores at the **same** exterior. For sufficiently late levels on a set of $\mathfrak m$-mass at least $1/2-O_\delta(e^{-\gamma R})$,
$$
             \min_{h,\epsilon}\mathcal S_2(y)\ge
                   \exp[-C\beta J\log(2+\beta J)] .                    \tag{13}
$$
To prove it use the all-exact mask. In each trial (10) selects an exterior $y_i$ with
$$
 |Z_i(y_i)|\ge cD^{-4}e^{-CR/D},\qquad
 Z_i(y)=E_{p_y}[(k\cdot G_i)(h_T(y_i)-E_{\mathsf W}[h_T\mid z])] .
$$
Only the $O(J)$ held links entering a crossing face can now affect $Z_i(y)$. Leave all other exterior links unchanged. For any ordinary exterior $y$, interpolate these links from $y_i$ to $y$ by
$y_{i,l}\exp(t\log(y_{i,l}^{-1}y_l))$, using shortest logarithms. The value at zero realizes the test with the frozen constant even when the other links differ. Let $W(t)$ be the ordinary interior partition with held-only weights omitted, divided by its value at zero. Then $W(t)Z_i(y(t))$ extends to an entire function bounded by $e^{C\beta J}$ for $|t|\le15$. Indeed $p_yG_i=\nabla p_y-p_y\nabla\log q_i$. Multiplication by $W$ removes the variable denominator. The reversed quaternion words extend by inverses using negative exponents, each complexified factor is bounded on this disk, and only $O(J)$ faces change. On the real interval $e^{-C\beta J}\le W\le e^{C\beta J}$.

For $1-c/(\beta J)\le t\le1$ the pushforward of $\mathfrak m$ under this contraction has density at most $1+1/32$ relative to $\mathfrak m$ if $c$ is sufficiently small. In sphere polar coordinates the Jacobian per changed link is $t(\sin(t\theta)/\sin\theta)^2\ge t^3$, with injectivity off the cut locus. The log change of the exterior density is at most $C\beta J(1-t)$ by comparing all incident faces, including held-only ones, before integrating. If the set where $|Z_i|<e^{-C_2\beta J\log(2+\beta J)}$ had mass at least $1/8$, its inverse image would have probability at least $1-(1+1/32)7/8>0$ at every such $t$. Fubini gives a single ray with bad length at least $c'/(\beta J)$.

Choose $d+1$ points there separated by at least $c''/[(d+1)\beta J]$ by greedy deletion. Interpolate $W Z_i$ at zero. The sum of absolute coefficients is at most $(C\beta J)^d$ using the factorial products of the spacings. The contour remainder at radius 15 is at most $e^{C\beta J}14^{-d-1}$. Taking $d=\lceil C_3\beta J\rceil$ large first and then $C_2$ large contradicts the value at zero. Thus four good sets intersect on mass at least $1/2$. Cauchy, (3), $w_J\ge1/(2J)$ and exterior deletion give (13). The test is analytic in actual crossing links. A pure change of gauge of held data, supported away from the contact, leaves the record law invariant. A fully central exact contact has zero gradient by conjugation and cannot witness the claim.

## 6. What the detected configurations force in the signed spectra

One can apply (8) **without** requiring a pointwise fast error smaller than $e^{-B}$. Use the integrated record measure $d\Omega=1_{\mathcal Y}\mathfrak m(dy)d\omega$. In each trial let $\mathcal E$ be the set of allowed patch masks and records on which $|G_{\rm patch}|\ge e^{-C_1 R/D}$. By (11), the deterministic bound $|G_{\rm patch}|^2\le576\beta^2 K_0$, the mask weight and (3), choosing $C_1$ large gives
$$
                 \Omega(\mathcal E)\ge e^{-B-C_2 R/D}.
$$
On $\mathcal E$ use the unit vector in the direction of $G_{\rm patch}$, extended by zero to other components. Define $\sigma$ and $g$ as in (7) with this test in the **conditional probability** $\Omega(\cdot\mid\mathcal E)$. This is an actual midpoint restriction after permitted deletion. It has
$$
 g\ge e^{-C_1R/D},\qquad V\le12\beta\sqrt{2BJ}
$$
by (24) pointwise. The small probability of the event multiplies the entire answer when undoing this restriction. In particular it need not be paid a second time inside the filter.

Set $v_0=C_4/D^2$ and $a=\lfloor m/4\rfloor$, $D_*=\lfloor m/4\rfloor$ in (8). For a sufficiently large fixed $C_4$, $4e^{-4a\sqrt{v_0}}V=o(g)$. Use $u=\tau$ and $k=\lfloor\log(2J)/16\rfloor$. The degree conditions hold. Then for late levels **either**
$$
  \sup_{x\le\tau}|\sigma([0,x])|\ge g/100
$$
**or** there are $k$ successive intervals in $(\tau,C_4/D^2)$ with alternating net mass at least $g/100$ each. The same proof applies to any $u=(L/m)^2$ with $16\le L<m\sqrt{v_0}$, $k=\lfloor L/16\rfloor$. In particular one may take $L$ proportional to $m/D$, forcing order $R/D$ substantial alternating intervals if there is no inner cumulative at that wider resolution. These are statements about the original interpolated measure after summing the path and pairing on the final projected variables. They do not prove a large value of the specific filter integral in (26). The integral can cancel even when a cumulative is appreciable.

### A distinct signed obstruction for the full posterior resolvent

A potential shortcut would try to estimate the signed response by rapidly relaxing the balanced label on the entire hidden filling. Here is a quantitative obstruction on the actual lifted law. It also explains why the rate of an update cannot be carried across a change of latent space just because the two scalar pairings agree.

Fix $T,z,y$ and form the equal mixture $\pi=(P_y(\cdot\mid z)+Q(\cdot\mid z))/2$ on the full common interior. The held exteriors are parameters. For the label $+1,-1$ let $b_0$ be its conditional expectation given the field, so that $E_\pi b_0=0$ and $G=2E_\pi[(F-E_\pi F)b_0]$. On free coordinates write the two normalized densities as $u,v$. Their log ratio is $D_y-S$ plus the difference of constants from the two conditional partitions. The common sign likelihood cancels in this ratio but remains in $\pi$. In particular
$$
  b_0=(u-v)/(u+v),\qquad
 \nabla b_0=\tfrac12(1-b_0^2)\nabla(D_y-S).
$$
The derivative is only on free coordinates. The density of $\pi$ includes **all** likelihoods, so the weighted Laplacian used below includes their drift.

Let $\lambda=32R/c_h>0$, $Y=\{0,\ldots,H\}^4$, $d_Y=|Y|$, and $\mathcal D=\{\epsilon\sum_Y E_h\ge8d_Y\}$. The following uniform estimates are those of the hybrid force paper, with the hypotheses verified below.
$$
 P_y(\mathcal D\mid z)\le e^{-\beta d_Y/2},\qquad
 Q(\mathcal D^c\mid z)\le e^{-4\lambda d_Y}.                           \tag{14}
$$
Freeze the complement of the cube of bases enlarged on the positive side by one. It misses all evidence and has at most $8d_Y$ links eventually. Since
$|E_h|\le 8D_{01}+4D_{kl}+4D_{kl}^{\rm shifted}$, with total coefficient at most eight per face, the ordinary event costs at least $d_Y$ in deficit. Restrict the denominator to all cube links of chord at most $1/128$ from one. At most $48d_Y$ faces touch the links, with internal deficit at most $(4/128)^2$ each and only $O(R^3)$ crossing faces of deficit at most four. This costs at most $d_Y/4$ eventually plus at most $\beta d_Y/4$ in log Haar price, since each ball has fixed positive mass. This proves the first estimate.

For the second, choose commuting phases $\theta_0=0$, $\theta_1=-(-1)^{x_0}\pi/4$ and $\theta_l=-\epsilon(-1)^{x_0}\pi x_k/2$, with unused phases zero. The three oriented phases at a site for the electric, present and shifted magnetic faces are $(-1)^{x_0}(\pi/2)(1,-\epsilon,\epsilon)$ even when $k=1$. This realizes $\epsilon E_h=16$. Restrict links to chord $1/R$ about this assignment. Telescoping the words of lengths $4,4,6$ costs at most $144/R$ per site, and a Haar cap costs at most $3\log R+C$. The full-trace log oscillation per link is at most $24\beta$. Thus the log probability of failure is at most
$$
   -(8-144/R)\lambda d_Y+8d_Y(24\beta+3\log R+C)\le-4\lambda d_Y .
$$
The ordinary centering cancels. Both estimates hold conditionally on every complement, so one integrates each with its own normalized posterior.

The error of the best classifier is at most that of the threshold in (14). Hence
$E_\pi(1-b_0^2)\le2E_\pi(1-|b_0|)\le2(e^{-\beta d_Y/2}+e^{-4\lambda d_Y})$.
Every source term has bounded link derivatives and bounded incidence, and there are $O(J)$ crossing links. Thus $|\nabla(D_y-S)|^2\le C_h(R^2d_Y+\beta^2 J)$ and for late levels
$$
             E_\pi|\nabla b_0|^2\le e^{-\beta d_Y/3}.                  \tag{15}
$$
Let $\mathcal L$ be the nonnegative operator of the form $E_\pi|\nabla f|^2$ on the free sphere product. Smooth positive density on a compact connected product gives the closed form by equivalence with Haar Sobolev norms at this fixed volume. The zero eigenspace consists of constants. No uniform comparison constant is used. The spectral theorem gives
$$
 \|(1-e^{-t\mathcal L}) b_0\|_\pi^2\le t E_\pi|\nabla b_0|^2,\qquad
 \|\mathbf1_{(u,\infty)}(\mathcal L)b_0\|_\pi^2
                   \le u^{-1} E_\pi|\nabla b_0|^2.
$$
Use $T_0=e^{\beta d_Y/6}$, $u=T_0^{-1}$. For $0\le t\le T_0$ the signed response
$G_t=2E_\pi[(F-E_\pi F)e^{-t\mathcal L} b_0]$
differs from $G$ by at most $24\beta\sqrt{J-|T|}\,e^{-\beta d_Y/12}$. The same estimate holds replacing the semigroup by the spectral projection onto $(0,u]$. On integrating the squared error the row count is exactly $J\log2$. By (12) and the reverse triangle inequality,
$$
 \left\|\int_0^{T_0}G_t\,dt\right\|_{L^2(\Omega)}
       \ge T_0\exp[-B/2-CR/D]\longrightarrow\infty .                   \tag{16}
$$
Indeed $\beta d_Y\asymp R^4\log R$ dominates $B=O(R^3)$. The integral in (16) is signed through the last projection. Even a polynomial upper bound for this truncated full-posterior time integral fails. This is stronger than observing slow mixing of an untested label. Yet its normalization by $T_0$ reconstructs $G$ to tiny error, so it gives no divergence of (1). In particular the full angular interval used here lies well below the cutoff (6) for the original strip update. There is no identification of their spectra.

## 7. Restrictions and verification boundary

At a fixed held exterior the external charge tests are already decided. If a restriction instead moves with the filling, at each endpoint $D$ set $\tau_D(z)=E_D[1_{\rm retained}\mid z]$. Then the density becomes $p_D(z)\tau_D(z)/E_D\tau_D$, with a new midpoint and new conditional denominators. Where differentiable one adds $\nabla\log\tau_P-\nabla\log\tau_Q$ to the score. A hard moving indicator requires a boundary contribution in a weak derivative. The two-shell argument requires a common kernel after the restriction and parity factorization on the strip. The free-coordinate argument (15) requires its own smooth domain or a separate form comparison. Small deleted probability alone supplies none of these requirements. If an observed normalized row $L=K/Z$ is appended, its score includes $\partial\log K-\partial\log Z$, including at all later evidence. No unproved transfer to a moving cut or to the deep normalized 192-path experiment is made here.

The [mixed projected score](https://github.com/edwinboston1-svg/III/blob/84e48a50134b597d92572511f0bce8e3d4904718/LEAN/aperanton/SphericalTransportAndTheProjectedWilsonScore4D.md), [signed site bound](https://github.com/edwinboston1-svg/III/blob/b5e59ea47f850384e00a822140ffb6212e4a43f4/LEAN/aperanton/TwoIntegrationsByPartsForTheWilsonElectricMagneticSite4D.md) and [two-head entropy estimate](https://github.com/edwinboston1-svg/III/blob/facdf2d5f8eeaf9151b2e45089dbad528d53274e/LEAN/aperanton/EntropyOfTheTwoGrowingWilsonHeadsBeforeAndAfterProjection4D.md) do not bound (9). In particular a large hidden variance and a small signed ordinary site integral are compatible with an undetermined response at the conditional midpoint. The radial averaging in Appendix B uses the layer separation also exploited in the signed two-layer transfer work SB427. All the projections here are defined anew for the conditional laws of §1.

**Formal scope.** The standalone file WilsonSignedEdge4D.lean contains eleven checked lemmas. They cover signed integral splitting, positive-part mismatch, integrability and the norm, normalization and monotonicity of separator products given the envelope bounds. To apply the integral splitting to a scalar signed measure use its sign as density relative to total variation. The moment and inner-edge estimates are hypotheses of that formal part. The Wilson inputs, the trigonometric construction, the alternating-interval algorithm, (8) as a whole and all physical rates here are paper proofs. The file was checked locally with Lean 4.35.0 and existing Mathlib objects. The axiom check on each declaration reported only propext, Classical.choice and Quot.sound. No shared build or repository compilation is claimed.

As arithmetic checks I evaluated the mask recurrence through 200 prescribed bits and the total row integral through 32 links by Gauss quadrature. I checked the quaternion midpoint, skew and swap identities at 300 random path pairs of dyadic lengths through 32. The maximum residual in those identities was below $5\cdot10^{-15}$. A grid check of the separator bound and the explicit variation majorant $37.631$ agreed with the analytic inequalities. These finite checks do not evaluate a Wilson partition or estimate the signed physical cost.

The remaining issue is the signed size inside the numerical cutoff. Bound (9) or the signed average (B6) at norm $O_\delta(\beta\ell)$ would suffice. The obstruction (16) is specific to full-space relaxation and (12) is compatible with the desired bound. These results imply neither fixed contact price nor the required site rate, full chart induction or a mass gap.

## Appendix A. A surface bound for the Wilson ring

**Theorem (paper).** In the notation of [Contact entropies from Wilson strips in an annulus](https://github.com/edwinboston1-svg/III/blob/34af929792045badd73e408e0a35fc22c7490bbe/LEAN/aperanton/ContactEntropiesFromWilsonStripsInAnAnnulus4D.md), abbreviated IR, use its full-trace weight, link-base convention and annular partition integrals. For sufficiently large $\beta$, $m=2\lfloor R/2000\rfloor\ge\beta^{20}$, $R/2\le r<s\le9R/10$, $s-r\ge R/16$ and $N>8R+8$,
$$
 \left|\log\frac{\Xi_{r,s}(x,y)\Xi_{r,s}(x',y')}
 {\Xi_{r,s}(x,y')\Xi_{r,s}(x',y)}\right|\le C R^3 .                    \tag{A1}
$$
All bounds are uniform in the held ends. Constants $c,C>0$ are absolute and may change. The proof uses the open-cube transfer of IR. Three steps are important. A skew bilinear perturbation controls the signed second-order error in multiplying link midpoints. Averaging parallel paths then improves the square estimate for the interpolation. Finally, the rotations used to exchange two outer regions can be chosen using only the two retained interiors.

### A. Open-cube estimates

Use the integer cuts in $[r+(s-r)/4,s-(s-r)/4]$. The test region consists of vertices in this range of radii enlarged by four, in centered coordinates. Its size is comparable to $R^4$. We will prove that for dyadic $1\le q\le\sqrt\beta$, and $p=4,12$, the chords of oriented $q$ by $q$ squares satisfy
$$
 \left(R^{-4}E\sum_{\rm placements}|1-U_{q,q}|^p\right)^{1/p}
 \le C b_q,\qquad b_q=q^{5/6}/\sqrt\beta+q^2/\beta.                    \tag{A2}
$$
Here $E$ uses the normalized ring at the specified ends. Placements can range throughout the test region enlarged by $100\sqrt\beta$ in sup distance. We first work on a cube of $m$ vertices per side. A bounded number of cubes on the grid of step $m/2$ suffice, rounding coordinate minima down to this grid. The cubes used lie wholly inside the free annulus with room for all the short shifts below.

Hold the exterior of the internal links of one cube. Dropping all crossing faces costs at most $C\beta m^3$ in log density, since each touches a boundary vertex. In open time gauge the spatial link vectors $X_j$ have partition $\langle M,T^{m-1}M\rangle$ with
$$
 M(X)=e^{-\beta Q_{\rm sp}(X)/2},\qquad
 T(X,Y)=M(X)e^{-\beta|X-Y|^2}M(Y),
$$
where $Q_{\rm sp}$ is the sum of spatial plaquette deficits. Fix the time links first and multiply the spatial Haar variables on both sides to gauge the time links to one. With $d$ the ambient real dimension of $X$,
$$
 T=A_0A_0^*,\qquad A_0(X,w)=(4\beta/\pi)^{d/4}M(X)e^{-2\beta|X-w|^2},
 \quad w\in\mathbb R^d.
$$
The kernel is between $e^{-24\beta m^3}$ and one. A nonnegative top unit eigenfunction has minimum at least $e^{-24\beta m^3}$ by the ratio of kernel bounds and the eigen-equation. Thus the open partition lies between $e^{-60\beta m^3}\|T\|^{m-1}$ and $\|T\|^{m-1}$, since $M\ge e^{-6\beta m^3}$. Also $\|T\|\ge e^{-24\beta m^3}$.

Inserting opposite factors $e^{\pm\xi\cdot(X-w)}$ in the two Gaussian factors and completing squares in each diagonal product gives
$\|e^{\xi\cdot(X-Y)}T(X,Y)\|\le e^{|\xi|^2/(4\beta)}\|T\|$.
For marked interval-edge pairs with intervals of length $h$ disjoint in their interiors or coincident, using distinct transverse edges on each coincident interval, this yields
$$
 E_{\rm open}\exp\left(\frac{\beta}{2h}
 \sum_{\rm marked}|X_{j+h,e}-X_{j,e}|^2\right)
 \le e^{60\beta m^3}2^{2\#\{\rm marked\}}.                              \tag{A3}
$$
Indeed insert independent centered Gaussians of coordinate variance $\beta/h$ for the marked pairs, telescope the linear differences over $h$ transfers, and average. A transverse link may also be read in reverse, an orthogonal change in its ambient coordinates. The squared differences are closed-strip deficits, so (A3) can be used with axes interchanged.

### B. A signed area estimate

Consider any collection of $n$ marked interval-edge pairs as in (A3), now of dyadic length $q$. Write $z_0,\ldots,z_q$ for the successive unit quaternions of the transverse edge of one mark, and set
$$
 D=\max_{0\le i\le q}|z_i-z_0|,\qquad B_1=\sum_{i=1}^q |z_i-z_{i-1}|^2,
 \qquad
 A_J=\sum_{i=1}^q(z_{i-1}-z_0)^\top J(z_i-z_{i-1}).
$$
Here $J$ is any real skew matrix of norm at most one, fixed per mark. We claim
$$
 E_{\rm open}\exp\left(c\frac{\beta}{q}\sum_{\rm marked}
                   (D^2+B_1+|A_J|)\right)\le e^{C\beta m^3+Cn}.         \tag{A4}
$$
For $B_1$ this follows by (A3) on unit intervals and the power $1/q$. For $D$, let $d_j$ be the largest chord of a subinterval in the partition into $2^j$ pieces of length $q2^{-j}$. Binary decomposition gives $D\le\sum_{j=0}^{\log_2 q}d_j$, hence $D^2\le C\sum_j2^{j/2}d_j^2$. At each $j$ the exponential in (A3) for the maxima costs at most $e^{C\beta m^3+C(1+j)n}$ by summing over the $2^{jn}$ choices of pieces. Hölder with weights proportional to $2^{-j/2}$ proves the claim for $D$.

We give the transfer argument for $A_J$. On one common interval with $a$ marked transverse edges let $x_e,y_e$ be their coordinates in two successive slices. Fix centers $u_e\in\mathbb R^4$. For any real $\theta$ the kernel
$$
 K_u(X,Y)=T(X,Y)\exp\left(
 \theta\sum_e(x_e-u_e)^\top J_e(y_e-u_e)
 -\frac{\theta^2}{8\beta}\sum_e(|x_e-u_e|^2+|y_e-u_e|^2)\right)
$$
has operator norm at most $\|T\|$. To see this multiply $A_0(X,w)$ by
$$
 \exp\left(\pm\theta\sum_e(x_e-u_e)^\top J_e(w_e-u_e)
                   -\frac{\theta^2}{8\beta}\sum_e|x_e-u_e|^2\right)
$$
to obtain $A_\pm$, using the same orthogonal conventions on $w_e$. Conditional on $X,Y$ in the Gaussian product, $w$ has mean $(X+Y)/2$ and covariance $I/(8\beta)$. In $A_\pm A_\pm^*$ the linear mean vanishes by skew symmetry and the variance cost is bounded by the displayed negative payments, by $|x+y-2u|^2\le2(|x-u|^2+|y-u|^2)$. In $A_+ A_-^*$ the linear mean gives precisely the bilinear term of $K_u$ and the variance adds a nonnegative exponent. Thus each diagonal kernel is bounded above by $T$ and the mixed kernel dominates $K_u$ pointwise. Testing against absolute values and using operator Cauchy proves the assertion.

Take $\theta=\beta/q$ and $a_0=\sqrt{q/\beta}$. At the start of the interval multiply by the indicator of all $|z_0-u|\le a_0$. At the end multiply by $\exp(-\sum |z_q-u|^2/a_0^2)$. Integrate the resulting product of these multipliers and $K_u^q$ over all centers, with Lebesgue measure divided by the volume of the radius-$a_0$ ball per center. The operator norm is bounded by $C^a\|T\|^q$. Indeed test on two unit vectors, apply the preceding norm bound and Cauchy in the centers. The squared start multiplier integrates to one at every start, and the squared end multiplier integrates to $C^a$ at every end. This step avoids a count of small balls in the whole group.

On the support of the start indicators the sum of bilinear terms before scaling differs from $A_J$ per mark by at most $a_0D$, by telescoping the change of center. Both the accumulated negative payment and the end penalty cost at most $C(1+D^2/a_0^2)$ per mark. As the allowed centers have normalized volume one, the integrated kernel bounds from above the path integral with exponent
$$
             (\beta/q)\sum A_J-C\sum(1+(\beta/q)D^2).
$$
Multiply the interval operators with unmarked transfers between them and use the open partition lower bound. Sum over two signs of $J$ per mark to replace $A_J$ by $|A_J|$. Taking a sufficiently small fixed power and applying Hölder with the proved $D$ estimate absorbs the negative term. A final Hölder inequality proves (A4), also for a fixed finite list of $J$'s per mark.

### C. Multiplication of midpoints

For one mark define $v_i=z_{i-1}^{-1}z_i$ and
$$
 H_q=\left|\prod_{i=1}^q\frac{1+v_i}{2}-\frac{1+z_0^{-1}z_q}{2}\right|
              +|z_q-z_0|^2+\min(1,B_1).
$$
Use increasing order in products. For every fixed $K>0$ and sufficiently small $\varepsilon>0$ depending only on $K$,
$$
 0<\lambda\le\varepsilon\min(\sqrt\beta/q^{5/6},\,\beta/q^2)
 \quad\Longrightarrow\quad
 E_{\rm open}e^{K\lambda\sum H_q}
 \le \exp(C\beta m^3+C n\lambda q/\beta).                               \tag{A5}
$$

For the deterministic estimate write $r_i=|z_i-z_{i-1}|$, $P_i=(1+v_i)/2$ and $m_i=(1+z_0^{-1}z_i)/2$. The exact identity
$$
 m_{i-1}P_i-m_i=\tfrac14(\overline z_{i-1}-\overline z_0)(z_i-z_{i-1})
$$
expresses the product error as the sum on the right multiplied on the right by the corresponding suffixes $P_{i+1}\cdots P_q$. With suffixes replaced by one, the scalar part of the sum before the factor $1/4$ is $(|z_q-z_0|^2-B_1)/2$. Each imaginary component is an $A_J$ of (A4), since $\operatorname{Im}(\bar a b)$ is an alternating bilinear form coordinatewise, with norm at most one. Applying the same identity on each suffix, using $|P_i|\le1$ and bounding its increments absolutely, gives
$$
 |P_{i+1}\cdots P_q-1|\le C D(1+\sum_j r_j).
$$
Thus replacement of the suffixes costs at most $C D^2(\sqrt{q B_1}+q B_1)$. Put $Y=(\beta/q)(D^2+B_1+\sum_J|A_J|)$ with the three indicated matrices. Since $q\le\sqrt\beta$,
$$
                     H_q\le C\min(1,(q/\beta)(Y+Y^2)).
$$

Set $\gamma=\lambda q/\beta$. Then $\gamma\le\varepsilon$ and $\sqrt{\lambda\gamma}\le\varepsilon$. Consequently
$K\lambda H_q\le C_K(\gamma+\sqrt{\lambda\gamma})Y\le cY/2$
for the $c$ in (A4), using $\min(\lambda,\gamma Y^2)\le\sqrt{\lambda\gamma}Y$. Hence
$$
               e^{K\lambda H_q}-1\le C_K\gamma e^{cY}.
$$
Expand the product of one plus these differences over all marks. For each subset apply (A4) to just that subset. The resulting bound $e^{C\beta m^3}(1+C_K\gamma)^n$ proves (A5). Keeping the factor $\gamma$ is needed when multiplying many transfers.

To apply this estimate, use time axis $j$ and a straight spatial path along axis $i$ of length $q$. Call its successive links in two adjacent slices $X_h,Y_h$ in time gauge, and its products $X_I,Y_I$. Then
$$
 h_I(X,Y)=\left|\prod_{h\in I}\frac{X_h+Y_h}{2}-\frac{X_I+Y_I}{2}\right|
       +|X_I-Y_I|^2+\min\left(1,\sum_{h\in I}|X_h-Y_h|^2\right)          \tag{A6}
$$
is precisely $H_q$ in the gauge with axis $i$ as time, using the reversed $j$-link. Indeed multiply at the vertices to make every $X_h$ one. The transformed $Y_h$ are successive ratios $z_{h-1}^{-1}z_h$ with $z_h=Y_{1:h}X_{1:h}^{-1}$, starting at one. More explicitly, in the separate time gauge for $i$ use the two row rotations $X_{1:h}$ and $Y_{1:h}$ along $i$. A reversed $j$-link, previously one, becomes $Y_{1:h}X_{1:h}^{-1}$, up to common left and right unit factors. Changing the common factors only conjugates the ratios. The three norms in (A6) are unchanged under the common vertex multiplications. Thus (A5) holds for (A6) when the paths and successive slice pairs become distinct marked interval-edge pairs after this axis exchange.

### D. Parallel transport along nearby paths

Fix three distinct axes $i,j,k$, with time $j$. Set $w_0=2^{\lfloor(\log_2 q)/3\rfloor}$. For a straight $i$-path of length $q$ within a slice, take the average $f_I$ of its $w_0$ parallel products at $k$-offsets $d=0,\ldots,w_0-1$, connected back to the original endpoints by the two straight $k$-segments of length $d$. Each summand is a path from the same start to the same end. For $n$ such averages with starts in fixed residue classes modulo $2q$ along $i$ and $w_0$ along $k$, the sets of links used by distinct averages are disjoint. Let $f$ sum one arbitrary signed real coordinate per average. For
$\lambda=\varepsilon\min(\sqrt\beta/q^{5/6},\beta/q^2)$
with sufficiently small absolute $\varepsilon$,
$$
 \|e^{\lambda f}T e^{-\lambda f}\|
 \le\|T\|\exp\left(C\beta m^2+
 C n\big((q/w_0+w_0)\lambda^2/\beta+\lambda q/\beta\big)\right).       \tag{A7}
$$

Replace each spatial link in the formula for $f$ by $g(w_e)=2w_e/(1+|w_e|^2)$ to obtain $F(w)$ on the intermediate ambient space. Use conjugation for reversed links. Factor the tilted kernel with the factors $A_0(X,w)e^{\pm\lambda(f(X)-F(w))}$. In either diagonal product the conditional $w_e$ are independent with means $(X_e+Y_e)/2$ and covariances $I/(8\beta)$. Each link occurs at most once on an individual path. Since $g$ has norm at most one and Lipschitz constant two, the one-variable Lipschitz constants of $F$ are at most $2/w_0$ on the $q w_0$ parallel links per average and at most two on the two sets of at most $w_0$ connector links. The centered exponential at parameter $\pm2\lambda$ therefore costs at most $\exp(C n(q/w_0+w_0)\lambda^2/\beta)$. Indeed expose the variables in sequence. Center each martingale increment by an independent copy and use Jensen and symmetry. The moment of order $2a$ of the difference norm of two such four-dimensional Gaussians is $(a+1)!/(2\beta)^a$ and $(a+1)!a!\le(2a)!$ controls the cosh series.

We bound the bias $|f(X)+f(Y)-2E F|$. At a link with mean $m_e=(X_e+Y_e)/2$,
$|E g(w_e)-m_e|\le C/\beta+|X_e-Y_e|^2/4$
by bounded second derivatives and $1-|m_e|^2=|X_e-Y_e|^2/4$. For a single product the expectation factors by independence. For two consecutive segments $I,J$ use
$$
 m_I m_J-m_{I\cup J}=-(X_I-Y_I)(X_J-Y_J)/4,
 \qquad m_I=(X_I+Y_I)/2.
$$
For a connector of length $d$, both its squared product difference and the error of multiplying the link means in place of its product mean are bounded by $C d\sum_{e\in\rm connector}|X_e-Y_e|^2$. This follows by telescoping the identity along the segment and using $(\sum |X_e-Y_e|)^2\le d\sum |X_e-Y_e|^2$. For the long segment use (A6), capping the link-mean replacement error at two since both products are contractions. Joining the three segments by the identity twice and averaging the paths bounds the bias by
$$
 C n q/\beta+C w_0\sum_{e\in\rm connectors}|X_e-Y_e|^2
             +\frac C{w_0}\sum_{I,d} h_{I+d\hat k}(X,Y).                \tag{A8}
$$
The connector sum takes the union of the links, once each. All constants here are independent of $\varepsilon$.

Let $G$ be $T$ times the exponential of $\lambda$ times the last two terms of (A8), with constants large enough. This symmetric nonnegative kernel bounds both diagonal products up to the already estimated scalar factors. For even $m$, $\|G\|^m\le\operatorname{Tr}G^m$. In the cyclic integral drop one transfer using $T\le1$ and bounding its extra exponent by $C\lambda n q$, since $w_0^2\le q$ and $h_I\le7$. Reinstate the two open endpoint factors at cost $12\beta m^3$ in the exponent. The open partition is at most $\|T\|^{m-1}$.

In the open expectation use Cauchy to separate the connector and long-segment terms. The former has log cost at most
$C\beta m^3+C(\lambda w_0/\beta)n w_0 m$
by (A3) for unit time steps and a fractional power, since $C\lambda w_0/\beta\le1/2$ eventually. For the latter use convexity of the exponential over the common offset $d$. For each fixed offset apply (A5) after exchanging axes as in (A6). There are $n(m-1)$ marks, since each successive pair of original time slices uses a different transverse edge along $j$ and the $i$-intervals are disjoint in their interiors or coincide. For each coincident interval the transverse edges are distinct. The log cost is at most $C\beta m^3+C n m\lambda q/\beta$, choosing $\varepsilon$ for the fixed constants in (A8) and Cauchy. After the $m$th root the dropped transfer costs $C\lambda n q/m\le C\lambda n q/\beta$ and the partition comparison costs $C\beta m^2$. Taking this root and using $\|T\|\ge e^{-24\beta m^3}$, $m\ge\beta$ and $w_0^2\le q$ bounds $\|G\|$ as required. Applying operator Cauchy to the original two factors proves (A7).

Now take starts modulo $q$ along time in addition to the two spatial residue conditions. In one class take any selection of $n_{\rm tot}$ placements of the averaged path, and let $D_*$ sum arbitrary signed coordinates of their differences across the corresponding $q$ time steps. In each occupied interval the difference telescopes, so (A7) applies for all $q$ transfers. Since
$$
       q(q/w_0+w_0)\lambda^2/\beta+q^2\lambda/\beta\le C,
$$
the lower bound on the open partition and the conditional density comparison give
$$
             E e^{\lambda D_*}\le e^{C\beta m^3+C_0 n_{\rm tot}} .
$$
Write $d_I$ for the quaternion norm of each difference. One of its eight signed coordinates is at least $d_I/2$. Sum the exponentials over selections and coordinates, charging $C_0+t$ per selection with $t\ge0$. The exponential of the sum of positive parts is bounded by this sum, by choosing the maximizing selection and signs. Taking logs, using Jensen, and adding the $2q^2w_0$ classes gives
$$
 E\sum_I(\lambda d_I/2-C_0-t)_+\le C q^2 w_0\beta m^3+8m^4e^{-t}.
$$
Multiply by $p(p-1)t^{p-2}$ and integrate up to $\lambda$, using $d_I\le2$. This gives
$$
 m^{-4} E\sum_I d_I^p\le C\lambda^{-p}
                   +Cq^2w_0\beta/(m\lambda)\le C b_q^p .
$$
Here $\lambda\ge\varepsilon$ and $m\ge\beta^{20}$ make the last error smaller than $\beta^{-6}$.

Finally replace the average at each end by the original straight path. Two consecutive offsets differ by a strip of size $q$ by one, since the extra connectors collapse to the two unit ends of this strip. Its spatial $p$th mean chord is at most $C\sqrt{q/\beta}$, in the sense of the $p$th root of the normalized sum. Indeed group starts in the long direction modulo $q$ and repeat the positive-part estimate with (A3) for any subset of the strips, with variable $\beta d^2/(2q)$ and power $p/2$. Its upper cutoff is $2\beta/q$, so the boundary error after division is $O(q\beta m^{-1}(q/\beta))$, again negligible. Both original time slices obey this bound. Summing at most $w_0$ strip errors costs at most $Cq^{5/6}/\sqrt\beta$. The difference of the two straight products in time gauge has norm $|1-U_{q,q}|$. All shifts can be included in the covering cubes described above. This proves (A2).

### E. From squares to a gauge

Spatial $L^p$ in this step averages the normalized ring law, a vertex uniform on the test region, and an independent grid offset. Any fixed relative translate of a square in the allowed enlargement satisfies (A2) in this norm. The same holds if its position relative to that vertex is random with distribution independent of the field and sampled vertex. No stationarity of the annular law is assumed.

Let $H$ be the largest dyadic integer at most $\sqrt\beta$. Use the nested grids of all dyadic spacings $s\le H$ with one common uniform offset modulo $H$ in each axis. At each spacing $s$ place a separate array of independent standard four-dimensional Gaussian quaternions. Interpolate that array down to spacing one, calling the result $V_s$. In a step from $2q$ to $q$, use multilinear interpolation from the containing cell's corners. Transport each parent value at $X$ to the child $x$ by the actual coordinate-ordered path product $P(x,X)$ from $x$ to $X$. Such products act by left multiplication. All needed vertices are inside the enlargement. For a linear combination of the seeds write $\|\cdot\|_g$ for the square root of the sum of squared norms of its quaternion coefficients. The values at every stage have coefficient norm at most one.

Across a $q$-edge $xy$ use the straight word $U_{xy}$ of length $q$. Couple the parent choices by the same transverse rounding and a common uniform longitudinal rounding. The parents $X,Y$ agree except with probability $1/2$, in which case they are adjacent in the same direction. The child difference in coefficient norm is at most the rounding average of
$$
 1_{X\ne Y}\|V(X)-U_{XY}V(Y)\|_g+
                  |P(x,X)U_{XY}-U_{xy}P(y,Y)| ,
$$
where $V$ denotes the current parent values and $U_{XX}=1$. The second term is bounded by the sum of an absolute number of $q$-square chords by commuting adjacent grid steps and cancelling inverses in the resulting loop of bounded length. For the first term take out the factor $1/2$ and continue with the conditional rounding given separation. Thus the coefficient on the error at spacing $q$ is $1/q$. Relative positions in this iteration use only the starting vertex's residue with respect to the grids and auxiliary coins. The residue is uniform modulo $H$ independently of that vertex and the field. All positions move by at most $C H$ with $C<100$, by geometric summation. Jensen and (A2) therefore give for each unit direction
$$
 \left\|\,\|V_s(x)-U_{xy}V_s(y)\|_g\right\|_{L^4}
 \le 2/s+C\sum_{q<s\ {\rm dyadic}}b_q/q\le C(1/s+1/\sqrt\beta).         \tag{A9}
$$
The sums of $q^{-1/6}$ and of $q/H$ over these dyadic scales are bounded.

Write $\sigma_s=\|V_s(x)\|_g$. At each spacing the ancestors of $x$ have at most two possible coordinates per axis by nested bracketing, hence at most 16 choices. Compare two interpolation paths to the same final ancestor by inserting connecting coordinate words between their intermediate vertices at each spacing. Each connector uses at most four steps of that grid. The first and last connectors are trivial. For a transition from $q$ to $2q$, the two path pieces and two connectors form a loop of bounded length in $q$-steps. The maximum of the comparison errors over all possible endpoint choices at that transition has spatial $L^{12}$ norm at most $C b_q$ by (A2), since the number of choices is bounded absolutely. Telescoping the connectors bounds the difference of any two path products with common endpoint by the sum of these maxima. Its $L^{12}$ norm is at most $C\sum_{q<s}b_q\le C(s/H)^{5/6}$. When the sum is at most $1/2$, each ancestor carrying interpolation mass $p$ has coefficient norm at least $p/2$, by comparison with any one path to it. These masses sum to one, so $\sigma_s\ge1/8$. Consequently
$$
                 \Pr(\sigma_s<1/8)\le C(s/H)^{10}.                      \tag{A10}
$$

Set $V(x)=\sum_s(s/H)^2 V_s(x)$ and $\sigma(x)^2=\|V(x)\|_g^2=\sum_s(s/H)^4\sigma_s^2$ by independence of the arrays. Since $\sigma_1=1$, the largest spacing with $\sigma_s\ge1/8$ exists. If $s<H$ is that spacing, its parent $2s$ has failed. It follows that
$$
 E\sigma^{-4}\le8^4\left(1+C\sum_{s<H}(H/s)^8(2s/H)^{10}\right)\le C .
$$
By (A9) the spatial fourth norm of $\|V(x)-U_{xy}V(y)\|_g$ is at most $C/\sqrt\beta$.

Take $g_x=V(x)/|V(x)|$ almost surely. Conditional on the field and offset, $V(x)/\sigma(x)$ is a standard quaternion Gaussian. The cross covariance of $(V(x)-U_{xy}V(y))/\sigma(x)$ with this Gaussian is left quaternion multiplication, since the transposes of the coefficients act by left multiplication by conjugates. Regression therefore writes the difference divided by $\sigma(x)$ as a left multiple of the standard Gaussian plus an independent isotropic residual. Using $E|Z|^{-2}=1/2$ for a standard four-dimensional Gaussian and $|a/|a|-b/|b||\le2|a-b|/|a|$ gives
$$
 E_{\rm Gauss}|g_x-U_{xy}g_y|^2
       \le8\,\|V(x)-U_{xy}V(y)\|_g^2/\sigma(x)^2.
$$
Cauchy with the preceding inverse and fourth moments yields
$$
 E\sum_{e\in\mathcal E}|g_x-U_e g_y|^2\le C R^4/\beta ,                 \tag{A11}
$$
where $\mathcal E$ contains all links of crossing faces over the indicated cuts. This expectation includes the auxiliary randomness.

### F. A conditional exchange of the exteriors

Take independent normalized replicas $(x,y)$ and $(x',y')$. At a fixed central cut call links with base radius at most the cut inner and the others outer. For each replica select rotations $h_v$ at vertices of crossing faces, identity elsewhere, using only its inner links. Minimize the sum of $|h_v-U_e h_{v'}|^2$ over inner links of crossing faces $e:v\to v'$. A measurable choice within $1/\beta$ of the infimum suffices, obtained by the first qualifying element of a fixed countable dense set. This sum is bounded pointwise by the trial sum from (A11) on those links plus $1/\beta$, even though the trial uses both inner and outer links.

Write $h^{(1)},h^{(2)}$ for the two choices. Keep the inner fields fixed. Exchange the two outer regions, including the held outer ends. When transferring an outer link from replica $j$ to replica $i$, use
$$
 U^{\rm new,i}_{vv'}=
 h_v^{(i)}(h_v^{(j)})^{-1}U^{(j)}_{vv'}h_{v'}^{(j)}(h_{v'}^{(i)})^{-1}.
$$
All crossing vertices are far from both held ends. Conditional on the two retained interiors this is an invertible product of fixed Haar translations and a swap. Every noncrossing face keeps its deficit in the sum over replicas. To compare a crossing face, read the new replica $i$ in gauge $h^{(i)}$ with convention $U_{vv'}\mapsto h_v^{-1}U_{vv'}h_{v'}$. Its outer links are exactly the old donor's in gauge $h^{(j)}$. Replace each inner link of the old donor face by the recipient's gauged inner link. Triangle inequality for unit products bounds the new chord by the old donor chord plus the two replicas' inner link defects on this face. Squaring costs an absolute factor.

Let $\Delta$ be the new minus old sum of deficits over both replicas. The conditional change of variables gives $E e^{-\beta\Delta}$ equal to the crossed over original partition ratio. Thus the original over crossed log ratio is at most $\beta E\Delta$. There are at least $R/40$ cuts. Each face crosses at most one because its link-base radii differ by at most one, and each link belongs to at most six faces. The sum of expected old crossing deficits over the cuts is at most $CR^4/\beta$ by (A2) with $q=1$. For the inner costs use (A11) and the minimizing comparison. Averaging the bounds over cuts gives
$$
           C(\beta/R)(R^4/\beta+R/\beta)\le C'R^3.
$$
Start with crossed replicas for the opposite inequality. This proves (A1). Normalizing at both ends and integrating any positive interior source transfers the same oscillation price to the ordinary outer and tilted inner factors separately, as in IR §6.


## Appendix B. A signed comparison on the prescribed near-one band

Here $L^2_\omega$ uses one of
$$
 d\omega=\frac{dt}{1-t}\,\mathbb P_t(dT)\rho_{y,T}(dz),
 \qquad
 d\omega=\frac{dt}{1-t^2}\,\mathbb P_t(dT)\rho_{y,T}(dz).
$$
$\mathbb P_t$ is product Bernoulli with noisy probability $t$. Vectors have the exact components for their own mask, and are zero on the fully noisy mask. Norms are Euclidean before integration. The two squared norms are comparable within a factor of two. In the second convention the cancellation of a forced exact bit leaves $dt/(1+t)$, so the integrated number of exact links is $J\log 2$. The midpoint and every posterior normalizer stay mask-specific.

Use the signed measure $\nu$ of §6 of the two-shell paper, $m=\lfloor(r-5)/2\rfloor$, $\tau=(\log(2J)/(2m))^2$, and its Chebyshev polynomial $p_m$. Write
$$
 Z=\int_{(1-\tau,1]}p_m\,d\nu,
 \qquad \theta(\lambda)=\arccos(2\lambda-1),
 \qquad a_0=2\arcsin\sqrt\tau .
$$
From (23)–(24) and $B=O_\delta(J)$,
$$
 \|G-Z\|_{L^2_\omega}\le C\beta\sqrt{B/J}=O_\delta(\beta).
 \tag{B1}
$$
The rest constructs a different cross measure whose low moments agree with the original path integral. No identification of the two spectral resolutions is used.

### A bounded label and its radial conditional means

Fix $(y,T,z)$ and put $d_\pm=b_\pm/(\lambda_z b_\pm)$. In the strip with its exact pins and full likelihoods let $M$ be the balanced mixture of the two **normalized conditional strip laws**. Its density against the ordinary conditional strip at $y_*$ is $(d_++d_-)/2$. Give the first component label $D=+1$ and the second $D=-1$. The distribution of $z$ remains $\rho_{y,T}$. The balanced mixture is used only after $z$ is fixed. If $X_j$ denotes the pair of relative layers $-j,j$, $1\le j\le r$, set
$$
 b_j^\circ=E_M[D\mid X_j],\qquad
 b_r^\circ=\frac{d_+-d_-}{d_++d_-},\qquad
 \gamma_j=E_M[(b_j^\circ)^2].
$$
These are centered, bounded by one in absolute value, and $E_M[b_j^\circ\mid X_i]=b_i^\circ$ for $1\le i\le j$. Indeed, the conditional law inside $X_j$ given $X_j$ is independent of the label and every farther layer. This also gives $E_M[b_i^\circ b_j^\circ]=\gamma_i$ for $i\le j$. For the centered scalar force $A v=v\cdot(F-E_M F)$ on the exact components,
$$
 2E_M[(A v)b_j^\circ]=2E_M[(A v)D]=v\cdot G,\qquad j\ge 2.
 \tag{B2}
$$
The right side includes the full original $s$ integral with both boundary terms and their own maximizers.

Write $P$ for conditional integration of even relative layers in $M$, $Q$ for that of odd layers, $K=PQP$, and $E^K$ for its resolution. The mixture weight couples the two ends, but they are on the **same** parity. Group them as one update block. Every other updated layer is independent of all the other updated blocks conditionally on the opposite parity. This suffices for the finite propagation argument. The weight is positive on the remaining free coordinates and the law is equivalent to product Haar there, so $K$ has only constants at eigenvalue one.

Let $\mathcal I$ consist of odd $j\in[9r/10,r]$, with $N=|\mathcal I|\asymp r$. For real weights $w_j$ of sum one put $b_w=\sum_{j\in\mathcal I}w_j b_j^\circ$. Then $P b_w=b_w$ and
$$
 \begin{aligned}
 \|b_w\|_M^2&=\sum_{i,j\in\mathcal I}w_iw_j\gamma_{\min(i,j)},\\
 \langle b_w,(1-K)b_w\rangle_M
 &=\sum_{j\in\mathcal I}w_j^2 E_M\operatorname{Var}(b_j^\circ\mid\text{even layers})
 \le \sum_{j\in\mathcal I}w_j^2(\gamma_j-\gamma_{j-1}).
 \end{aligned} \tag{B3}
$$
For the equality use $\|(1-Q)b_w\|_M^2$ and independence of the odd pairs conditionally on the even layers. For the inequality use the predictor $b_{j-1}^\circ$ and the preceding covariance formula. Equal weights therefore give $\|b_w\|_M\le1$ and Dirichlet energy at most $N^{-2}$, with no gap hypothesis. When the increments are positive, the weights proportional to $1/(\gamma_j-\gamma_{j-1})$ give the sharper reciprocal sum $[\sum_{\mathcal I}1/(\gamma_j-\gamma_{j-1})]^{-1}$. If one increment vanishes then the corresponding centered $b_j^\circ$ lies in the common range, so it vanishes and (B2) gives $G=0$ at this record.

Use equal weights below and define the vector signed measure
$$
 v\cdot\xi(I)=2\langle P A v,E^K(I)b_w\rangle_M .
$$
For every polynomial $f$ of degree at most $d=\lfloor 0.89m\rfloor$, eventually,
$$
 \int f\,d\xi=f(1)G=\int f\,d\nu. \tag{B4}
$$
For a monomial move $K^kP$ onto $A v$. These are at most $2k+1$ conditional updates from support of radius one. At each update the incoming support misses the tested pair $X_j$ since $2d+2<9r/10$. If the tested layers are refreshed, their block is conditionally independent of the incoming updated blocks. Thus every pairing is preserved and (B2) applies. This proof allows coupling of the two end layers. It makes no assertion that the $s$-intermediate laws equal $M$. By the ordered sign argument, $(1-\lambda)v\cdot\xi$ annihilates every polynomial through degree $d-1$. If $v\cdot G\ne0$, it has at least $d$ ordered sign changes since it has no atom at one and cannot be supported on fewer than $d$ separators. Equivalently, a product of linear factors at any proposed smaller set of sign separators would integrate with a strict sign unless the measure vanished there by the Vandermonde equations.

Write $V=\operatorname{Tr}\operatorname{Cov}_M F$. On every spectral set $I$, orthogonality over partitions and Cauchy give
$$
 |\xi|(I)\le 2\sqrt V\,\|E^K(I)b_w\|_M,
 \qquad |\xi|([0,1-q])\le2\sqrt V\min\{1,(N\sqrt q)^{-1}\}.
 \tag{B5}
$$
By TS (28) and the forced-bit lift comparison of TS §7 at the two endpoints,
$$
 \int V\,d\omega\le C\beta(B+J)\le C_\delta\beta J.
$$
Indeed, $V\le E_M\sum_{e\notin T}|F_e|^2$, the average of the two endpoint conditional second moments at the actual record. Forcing the bit exact permits the comparison to the corresponding fully sampled mask, after which (28) applies. Thus $\||\xi|([0,1])\|_{L^2_\omega}\le C_\delta\sqrt{\beta J}$. In particular this comparison removes the multiplicative $\sqrt B$ from the force-label spectral variation estimate, without an extra measure change on record space.

### Positive angular averaging of the signed cross measure

Here is one quantitative use of all the annihilated moments. It produces angular windows of width $1/m$ inside the **same** band as (26). Within every window the signed vector is integrated before forming a norm. Define the even $2\pi$-periodic kernel
$$
 C_m(x)=(2-\cos x)^{-m^2},
 \qquad
 W(\phi)=\int_{(1-\tau,1]}
 \frac{C_m(\theta(\lambda)-\phi)+C_m(\theta(\lambda)+\phi)}2\,\xi(d\lambda).
$$
The kernel is a power of a normalized Poisson kernel and, writing $|x|_{2\pi}$ for distance to $2\pi\mathbb Z$, is between $e^{-C m^2|x|_{2\pi}^2}$ and $e^{-c m^2|x|_{2\pi}^2}$. Fix any positive integer $k$, set $D_0=\lfloor m/(20k)\rfloor$, $u=\lfloor0.4m\rfloor$, $a_1=3a_0/4$, $a_2=7a_0/8$, and put
$$
 H(\phi)=
 \left[\frac{\sin(D_0\phi/2)}{D_0\sin(\phi/2)}\right]^{2k}
 \left[\frac{T_u(2\cos^2(\phi/2)/\cos^2(a_1/2)-1)}
 {T_u(2/\cos^2(a_1/2)-1)}\right]^2,
 \qquad c_m=\int_{-\pi}^{\pi} H(\phi) C_m(\phi)\,d\phi .
$$
Use the continuous value at zero. Then $0\le H\le1$ and its trigonometric degree is at most $k(D_0-1)+2u\le d$. On $[-\pi,\pi]$,
$$
 H(\phi)\le C_k(1+m|\phi|)^{-2k},
 \qquad
 \sup_{|\phi|\ge a_1}H(\phi)\le 4 e^{-2u a_1}\le C J^{-0.59}.
$$
For the second estimate use $\operatorname{arcosh}(2/\cos^2(a_1/2)-1)=2\operatorname{artanh}(\sin(a_1/2))\ge a_1$ and $ma_0\ge\log(2J)$. Also $c_m\asymp_k 1/m$. The upper bound follows from the Gaussian bound. For the lower, Bernstein's trigonometric derivative inequality gives $|H'|\le d$ and $H(0)=1$, so $H\ge1/2$ on $|\phi|\le1/(2m)$. Alternatively the same lower order follows directly from the displayed sine ratio and Chebyshev formula on this interval.

The normalized convolution
$$
 f(\lambda)=c_m^{-1}\int_{-\pi}^{\pi}H(\phi)
 \frac{C_m(\theta(\lambda)-\phi)+C_m(\theta(\lambda)+\phi)}2\,d\phi
$$
is an even trigonometric polynomial in $\theta$ of degree at most $d$, hence a polynomial in $\lambda$ of degree at most $d$, with $f(1)=1$. This holds despite the infinite Fourier series of $C_m$, since convolution keeps only frequencies of $H$. Apply (B4) **before** either cutoff. The part with $|\phi|>a_2$ has pointwise norm $\le C_k J^{-0.59}|\xi|([0,1])$, by integrating the translated kernel, whose full integral is $O(1/m)$. For $|\phi|\le a_2$ and $\theta\ge a_0$ the circular distance of either argument from zero is at least $a_0/8$. Its contribution is bounded by $C_k e^{-c\log^2(2J)}|\xi|([0,1])$ using $\int H=O_k(1/m)$. Consequently
$$
 \left\|G-c_m^{-1}\int_{-a_2}^{a_2} H(\phi)W(\phi)\,d\phi\right\|_{L^2_\omega}
 \le C_{k,\delta} J^{-0.09}\sqrt{\beta}.
 \tag{B6}
$$
Combining with (B1) proves that the displayed signed angular average differs from the **original** slow integral $Z$ by $o(\beta\ell)$ in either norm. The squared norm of the signed angular average, retaining every angular, spatial, shell and interpolation cross term, is therefore a necessary and sufficient test at the requested order. In particular no assumption on the signs of the separate windows is implicit.

A sufficient bound for this test at $k\ge2$ is
$$
 \|W(\phi)\|_{L^2_\omega}
 \le C_\delta\left[\beta\ell+\sqrt{\beta J}\,(m^{-1}+|\phi|)^{3/2}\right],
 \quad |\phi|\le a_2.
 \tag{B7}
$$
Indeed integrate against $H/c_m$ and use $J\asymp m^3$. The reduction does **not** establish (B7). From (B3)–(B5) alone one gets
$$
 \|W(\phi)\|_{L^2_\omega}\le C_\delta\sqrt{\beta J}/(1+m|\phi|).
$$
Split at $\theta=|\phi|/2$ and apply the Gaussian tail below it and (B5) above it, since $1-\lambda=\sin^2(\theta/2)$. At $|\phi|=O(1/m)$ this still costs $\sqrt{J/(\beta\ell^2)}$ in norm relative to the target. The Dirichlet control places label weight at low frequencies and gives no estimate of its signed alignment with the force there. Neither a proof of the budget nor a Wilson lower bound exceeding it follows.


## Appendix C. A spatial gauge and the improved ordinary response

This refinement uses only the ordinary periodic Wilson law and the rectangular input (A2)–(A3) of the original Two-Shell Response. The estimates below replace the rooted-link bound and derivative accounting in §§2–3. They give the scale
$$
 D=\lfloor c_0\beta^{1/6}\rfloor,\qquad
 M=2^{\lfloor(11/60)\log_2\beta\rfloor},\qquad L=\lfloor\beta^{1/4}\rfloor .
$$
Here $M$ replaces the former $D^2$ in the measured patch. The larger box of radius $O(L)$ is only used in estimates of the new gauge. In particular
$$
 D\ll M\ll L,\qquad M^2\sqrt{L/\beta}=O(\beta^{-1/120}),\qquad
 M^2/\sqrt\beta=o(1),\qquad L^2\le\sqrt\beta.
$$
Both scale ratios in the first comparison grow as positive powers of $\beta$. Constants may depend on the fixed smooth cutoffs and the moment exponent. The lower bounds require a sufficiently small fixed $c_0>0$, followed by a sufficiently late level. All estimates concern the full unobserved law until the explicit contact projection. Here the link group is the unit quaternions with probability Haar, the periodic density is proportional to $\exp[-\beta\sum_p(2-2\operatorname{Re}U_p)]$ with each increasing face counted once, and $\ell=1+\log\beta$. We use forward cochain differential $d$ and counting adjoint $\delta$. The box origin is the center of the positive time facet of the contact at radius $a=\lfloor3R/5\rfloor$.

### Ordinary rectangular input

Use $4\mid N$, $N>8R+8$, $\beta\asymp\log R$ and $m=2\lfloor R/2000\rfloor$. The ordinary singleton exponential moment gives $\|1-U_p\|_p\le C_p/\sqrt\beta$ for every fixed finite moment exponent. In the following norms the subscript denotes the moment exponent. For any fixed constant $C$ and rectangular sides $1\le u,v\le r\le CL$ we use
$$
 \|1-U_{u,v}\|_8\le C' r/\sqrt\beta,\qquad
 \|1-U_{1,v}\|_p\le C_p\sqrt{v/\beta}\quad(2\le p\le16).                \tag{G1}
$$
The first estimate follows from the original (A2), with its scale parameter equal to $r$. Indeed $r\le\sqrt\beta$, $r\ell/\sqrt\beta=o(1)$, $m\ge\beta^{20}$ and one can take a ring with radii $\lfloor 3R/5\rfloor,\lfloor4R/5\rfloor$. Condition on all data outside the free ring. The conditional distribution is exactly the ring law. Integrate (A2) over the held data and use translation invariance of the periodic law and the $\asymp R^4$ placements of each fixed shape. Relabeling the axes or reflecting and translating a rectangle preserves the chord law. Equivalently the open-cube proof of (A2) applies inside any ordinary cube after conditioning on its exterior. No bound on one placement under fixed held ends is used.

For the second estimate group all $1\times v$ rectangles in an $m$-vertex cube by the long-axis start modulo $v$. Write $d_i$ for the chords and $\lambda=\beta/(2v)$. For any subset of a single class, (A3) and the open-cube crossing comparison give
$$
 E\exp\Big(\sum_{i\in I}\lambda d_i^2\Big)\le e^{C\beta m^3} 4^{|I|}.
$$
Here the long axis plays the role of time, with disjoint interval interiors or the same interval and distinct transverse edges. For a class $A$, use $e^{x_+}\le1+e^x$, expand the product and take logs after Jensen. This gives
$$
 E\sum_{i\in A}(\lambda d_i^2-\log4-t)_+\le C\beta m^3+|A|e^{-t}\quad(t\ge0).
$$
Sum over the $v$ classes and divide by the $\asymp m^4$ placements, which have the same ordinary distribution. Integrating against $8\cdot7t^6$ through $4\lambda$ bounds the eighth moment of $(\lambda d_i^2-\log4)_+$ by $C+C(\beta v/m)\lambda^7=O(1)$. The schedule makes $m$ larger than every fixed power of $\beta$. This proves the second estimate.

Write $g^0_v$ for the original coordinate-ordered transport to the vertex $v$ with the time coordinate first. For a link $l:v\to v'$ let $R_l=g^0_v U_l(g^0_{v'})^{-1}$, $A_l^0=\operatorname{Im}R_l$, $F=dA^0$, and $\xi^0_p=\sqrt\beta\operatorname{Im}(g^0_v U_p(g^0_v)^{-1})$. These symbols are local to this calculation. Commuting an appended step through each later coordinate block costs the chord of one thin rectangle per block, including for negative coordinates. By (G1), within radius $CL$,
$$
 \|1-R_l\|_{16}\le C'\sqrt{L/\beta},\qquad
 \|F_p-\xi^0_p/\sqrt\beta\|_8\le C'L/\beta .                           \tag{G2}
$$
The first estimate uses $M$ instead of $L$ within radius $CM$. Also any coordinate rectangle in the larger box of sides at most $r\le CL$ satisfies
$$
 \Big\|\sum_{p\in\mathrm{rect}} F_p\Big\|_8\le C' r/\sqrt\beta.          \tag{G3}
$$
In fact the sum equals the oriented boundary sum of $A^0$. For unit quaternions $q_t$, the difference of $\prod q_t-1$ from $\sum(q_t-1)$ has norm at most $\sum_{s<t}|q_s-1||q_t-1|$ by telescoping. With reversed links use $\operatorname{Im}R^{-1}=-\operatorname{Im}R$. Thus the boundary error in eighth norm is at most $C r^2 L/\beta\le C' r/\sqrt\beta$. The product chord is bounded by (G1). This argument with four links also proves the second part of (G2).

### A spatially smoothed primitive

On each spatial slice interpolate lattice forms by the tensor product rule $I$. In a component indexed by a set of axes use the indicator of the unit interval at the base in those axes, and the linear hat $(1-|x|)_+$ at the base in the other axes. Then $d(I\alpha)=I(d\alpha)$ within the unit cells by differentiation of the hats. Tangential traces agree on the interfaces, so Stokes follows by subdividing a generic triangle. On a lattice edge the integral of an interpolated one-form is its edge value. Degenerate choices of the variable vertex can be ignored under a smooth density.

Choose a smooth nonnegative probability density $\eta(z)=M^{-3}\eta_0(z/M)$ supported in the spatial box of radius $M$. For a vertex $(j,v)$ use imaginary quaternions
$$
 \tau_j(v)=\int\eta(z)\left(\int_{[z,v]} I A^0_{\rm sp}(j)\right)dz,\qquad
 b_0^0=0,\qquad
 b_{j+1}^0-b_j^0=\int\eta(z) I A^0_{j,0}(z)\,dz .
$$
Here $I A^0_{j,0}$ is the scalar interpolation in space of the temporal edge coefficients at time $j$. Write $\sigma_j(v)=\tau_j(v)+b_j^0$. At vertices needed for faces based in the measured box the segments and their interpolation supports stay within spatial radius $M+3$.

For a spatial edge the value of $A^0-d\sigma$ is the averaged integral of $I F_{\rm sp}$ over the triangle with vertices $z,v,v+\hat i$, by Stokes. For a temporal edge the same expression is the averaged integral along $[z,v]$ of the spatial one-form with components $I F_{i0}$, by the fundamental theorem and
$F_{i0}=\nabla_i A^0_0-\nabla_0 A^0_i$.
Each such integral has deterministic coefficients $w$ on a single spatial slice, supported in radius $CM$. For a fixed edge, translated spatially to the origin, these split into dyadic pieces at scales $H=1,2,4,\ldots,O(M)$ supported in radius $CH$, with
$$
                 |\nabla^a w_H(x)|\le C_a H^{-2-|a|}.                   \tag{G4}
$$
Here and below the estimates on differences hold for any fixed order. To see this, put $x=y+s(z-y)$, with $y=v$ for a segment and $y=v+t\hat i$ for a triangle. Up to signs and choice of component the continuum kernel is
$$
 (x-y)\int_0^1\eta\big(y+(x-y)/s\big)s^{-4}\,ds .
$$
For triangles there is the additional factor $1-s$ in the integrand and the integral in $0\le t\le1$. The support requires $s\ge |x-y|/(CM)$. Differentiating gives bounds $C_a|x-y|^{-2-|a|}$ away from $y$, with integrable order-zero singularity. Use a smooth dyadic partition away from the bounded first region. Integration against the translates of the unit interpolation functions gives (G4), by translating differences onto the continuum kernel. In the bounded region the coefficients and their fixed differences are bounded by local integrability.

We prove
$$
                        \|(A^0-d\sigma)_l\|_8\le C/\sqrt\beta.           \tag{G5}
$$
First we give a direct bound of $C/\sqrt\beta$ per dyadic piece (G4). This alone gives $C\ell/\sqrt\beta$ in (G5). We then sum more accurately by spatial Fourier decomposition. In both steps we use the following elementary integration by parts with the original frames. For any real one-cochain $a$ in radius $CL$ let $D^0_{a,u}$ vary the links by $\dot U_l=\beta^{-1/2}a_l(g^0_v)^{-1}u g^0_v U_l$ for a unit imaginary basis vector $u$. Put $X^0(b)=\sum b_p\xi^0_p$. Directly,
$$
 \begin{split}
 (D^0_{a,u})^*1&=2 X^0(da)_u+O_8(\|a\|_1\sqrt{L/\beta}),\\
 D^0_{a,u}X^0(b)&=\langle b,da\rangle u+
       O_8\big(\|b\|_1\|a\|_\infty L/\sqrt\beta\big),\\
 \|(d\xi^0)_c\|_8&\le C\sqrt{L/\beta}.
 \end{split}                                                            \tag{G6}
$$
The deterministic cochain norms are counting norms, and $O_p$ concerns the field. For the first line the divergence costs at most $C\|a\|_1/\sqrt\beta$ because a coordinate path uses a link at most once. Differentiating each full-trace deficit inserts the generator at the positive tail with the orientation sign. Cyclically moving each rooted face to that insertion costs at most a bounded sum of rooted-link chords times the rescaled face chord, controlled by (G2), the singleton bound and Hölder. For the second line freeze the frames and replace the neighboring rooted links by the identity using (G2), then differentiate the coordinate paths of length $O(L)$ acting by conjugation. For the last line compare the two ways of reversing three ordered steps by swaps at positions $1,2,1$ and $2,1,2$. The successive path ratios multiply to the same word. Taken linearly their difference gives the six opposite faces with the oriented coboundary signs. Products of at least two face errors cost $O_8(\beta^{-1})$ before rescaling. Transporting the prefix of length at most one costs $O_8(\sqrt L/\beta)$ by (G2) and the singleton bound. These estimates use only ordinary Haar integration and moments.

For a coefficient $w$ satisfying (G4) at a single scale $H$, double discrete summation by parts in the two face directions of $F_{ik}$ with $i,k$ spatial gives
$$
                 \Big\|\sum_x w(x) F_{ik}(j,x)\Big\|_8
               \le C H^3 H^{-4} H/\sqrt\beta=C/\sqrt\beta .
$$
The rectangular partial sums obey (G3). The same estimate holds if (G4) has arbitrary rapid decay $(1+|x|/H)^{-n}$ instead of compact support, after truncation in a box of radius a small fixed multiple of $L$. Indeed one can split smoothly into annuli of radii $2^dH$ and sum the resulting geometric series. All coefficients in the rapid decay application below have $H\le M$ and the truncation errors are smaller than every prescribed fixed power of $\beta^{-1}$.

For a temporal test $w(x) F_{0i}(j,x)$ take a spatial one-cochain $a$ supported on direction $i$ at times $j+t$ for $1\le t\le H$, with value $(1-(t-1)/H) w(x)$. Then $da$ in component $0i$ has $w$ at time $j$ and $-w/H$ on each of the next $H$ slices. The average term paired against $F$ costs $O_8(1/\sqrt\beta)$ by one spatial summation by parts, now against rectangles with time side $H$, giving $C H^3 H^{-4} H/\sqrt\beta$. The spatial part of $da$ has one more difference of $w$ and tests $F$ to the same order by the preceding double summation over $H$ slices. Rapidly decaying $w$ is also allowed, by the same annular decomposition for these partial sums. We have
$$
 \|a\|_1\le CH^2,\quad \|a\|_\infty\le CH^{-2},\quad
 \|da\|_1\le CH,\quad \|da\|_2^2\le C/H .
$$
Applying (G6) against $Y^7$ for $Y=X^0(da)_u$ gives
$$
 2\|Y\|_8^8\le C H^2\sqrt{L/\beta}\,\|Y\|_8^7
                + C H^{-1}(1+L/\sqrt\beta)\|Y\|_8^6.
$$
This implies $\|Y\|_8\le C$ since $H\le CM$. The pairing of $da$ against $F$ differs from $X^0(da)/\sqrt\beta$ by $O_8(HL/\beta)$ from (G2). This finishes the per-scale estimate.

### Summing the frequency pieces without a logarithm

For a full coefficient $w$ from (G4), still translated spatially to its tested edge, take Fourier transform on $\mathbb Z^3$ and split it using a smooth low pass $\chi_{\rm lo}(Mk)$ equal to one near zero and zero outside a fixed ball, and a smooth dyadic partition of its complement. Choose the cutoffs real and even. The top frequency piece is smooth on the frequency torus and avoids zero. The low pass has inverse coefficients satisfying the rapidly decreasing version of (G4) at scale $M$ because $\|w\|_1\le CM$ and $w$ is supported in radius $CM$. Thus it costs $O_8(1/\sqrt\beta)$ as just shown.

For each remaining piece $b_H$ on its single slice, with $1\le H\le CM$ dyadic and $|k|\asymp H^{-1}$, we have
$$
                     |\partial_k^a\widehat b_H(k)|\le C_a H^{1+|a|}.
$$
Indeed a physical piece of radius $S$ in (G4) gives at most $C_{a,n}S^{1+|a|}(1+S|k|)^{-n}$ by finite summation by parts. Sum over $S$ and differentiate the cutoff by the product rule. We regard the resulting real $b_H$ as a two-cochain, allowing temporal components. In space-time put $P=\Delta^{-1} b_H$ for the coefficientwise nonnegative Laplacian $\Delta=d\delta+\delta d$. With $t$ relative time from its slice,
$$
 \widehat P(t,k)=\frac{e^{-|t|\omega}}{2\sinh\omega}\widehat b_H(k),\qquad
 2(\cosh\omega-1)=\sum_i|e^{ik_i}-1|^2 .
$$
Set $a=\delta P$, $\Theta=dP$. Then $b_H=da+\delta\Theta$. Inverting the Fourier transform gives
$$
 \begin{split}
 |b_H(x)|&\le C_n H^{-2}(1+|x|/H)^{-n},\\
 |a(t,x)|+|\Theta(t,x)|&\le C_n H^{-2} e^{-c|t|/H}(1+|x|/H)^{-n}.
 \end{split}
$$
For the second bound, $1/(2\sinh\omega)$ costs $O(H)$ and each first difference, including a temporal one through the source slice, gains $O(H^{-1})$. Derivatives after rescaling $k$ only cost powers of $1+|t|/H$ absorbed in the exponential. Spatial integration by parts gives the displayed tails. In particular $\|a\|_1+\|\Theta\|_1\le CH^2$ and $\|b_H\|_2^2\le C/H$. Also $\|da\|_2\le\|b_H\|_2$ by orthogonality. Truncate all functions in radius $O(L)$ about their center, with the same cut on the plane coefficients. Since $L/M$ grows as a positive power, the identities have arbitrarily small polynomial errors in counting $\ell^1$, including boundary differences. The sum of all cut plane pieces still recovers the original $w$ inside its support and is zero elsewhere.

Using (G6) and $X^0(\delta\Theta)=\langle d\xi^0,\Theta\rangle$ for the three-cochain term yields
$$
 (D^0_{a,u})^*1=2X^0(b_H)_u+O_8(H^2\sqrt{L/\beta}),\qquad
 D^0_{a,u} X^0(b_H)=O_8(1/H).
$$
The last bound follows from the counting second norms and $\|b_H\|_1\le CH$. Negligible truncation terms are absorbed. Testing the adjoint against the seventh power as above now gives
$$
                 \|X^0(b_H)\|_8\le C\big(H^{-1/2}+H^2\sqrt{L/\beta}\big).
$$
The right side is summable over dyadic $H\le CM$ with sum $O(1)$. On passing to $F$ the sum of the errors in (G2) is $O_8(ML/\beta)=O_8(1/\sqrt\beta)$. This proves (G5).

### The actual frame and its derivatives

Define
$$
 g_{j,v}=e^{b_j^0}e^{\tau_j(v)}g^0_{j,v},\qquad
 R'_l=g_{j,v} U_l g_{j',v'}^{-1}.
$$
The order of the two exponentials is important. At time zero $b_0^0=0$ and all spatial paths and interpolation supports used for the plane cochains stay in the required exact patch. At time $j$ write $g^0_{j,v}=T_j P_j(v)$ with the common temporal transport $T_j$ first. Then $\tau_j(v)=\operatorname{Ad}_{T_j}\tau_j^{\rm loc}(v)$, where the local expression uses only spatial links at that time. Thus $g_{j,v}=e^{b_j^0}T_j e^{\tau_j^{\rm loc}(v)}P_j(v)$. In the norm of any spatial plane sum the common factors cancel, including at the reflected plane.

In the measured box and a fixed enlargement thereof, (G2) at scale $M$ gives
$$
 \|\tau_j(v)\|_{16}+\|b_j^0\|_{16}\le C M\sqrt{M/\beta},\qquad
 \|b_{j'}^0-b_j^0\|_{16}\le C\sqrt{M/\beta}.
$$
In $R'_l$ put $B=b_{j'}^0-b_j^0$. Replace $\tau_{j'}(v')$ by $\tau_j(v)+A_l^0-B$ at cost $|(A^0-d\sigma)_l|$ by the unitary exponential Lipschitz bound. Replace $R_l$ by $e^{A_l^0}$ at cost $C|1-R_l|^2$. The resulting product differs from one by at most
$$
 C\big[|\tau_j(v)|(|A_l^0|+|B|)+|A_l^0||B|+|b_j^0||B|\big].
$$
Indeed successive uses of $|e^x e^y-e^{x+y}|\le C|x||y|$ for imaginary quaternions first replace $e^{\tau+A_l^0-B}$ by $e^{-B}e^\tau e^{A_l^0}$ so that $e^\tau e^{A_l^0}$ cancels with its inverse, and compare $e^{b_j^0}e^B$ with $e^{b_{j'}^0}$. Both exponential bounds follow by integrating the exponential derivative and using unitarity. By Hölder these extra errors are $O_8(M^2/\beta)$. We conclude
$$
                         \|1-R'_l\|_8\le C/\sqrt\beta .                  \tag{G7}
$$

For a variation $\dot U_l=q_l U_l$ let $B_v=(\dot g^0_v)(g^0_v)^{-1}$, writing $v$ here for a space-time vertex. Differentiating the original rooted links gives
$$
 \dot A_l^0=-(dB)_l+\operatorname{Ad}_{g^0_v}q_l+E_l,\qquad
 |E_l|\le C\big(|B_v|+|B_{v'}|+|q_l|\big)|1-R_l|.
$$
The linear averaging map $A^0\mapsto\sigma$ sends $dB$ exactly to $B_{j,v}-\int\eta I B_{0}$, by the spatial fundamental theorem and telescoping the temporal averages. For $\tau$ alone the identity is $B_{j,v}-\int\eta I B_j$, and the temporal primitive supplies the difference of the two averages. Each averaging map has counting $\ell^1$ coefficient norm $O(M)$ and each individual coefficient has absolute value at most one. In fact a segment is monotone in each spatial coordinate, so a single spatial edge coefficient integrates over at most one unit of that coordinate, with transverse hats bounded by one. A temporal edge occurs in at most one average.

For the derivative $\partial_l$ in any one raw unit invariant direction, $|B_v|\le1$ since the old coordinate path uses the link at most once. The exact gradient part costs $O(1)$ in the derivative of either primitive. The direct term is a singleton and the residual costs $O_8(M\sqrt{M/\beta})$. For a simultaneous variation with $|q_l|\le q$ at every link, $|B_v|\le CMq$ and the same argument gives $O_8(Mq+M^2 q\sqrt{M/\beta})$. The exponential derivative is a contraction in norm. Consequently
$$
 \|\partial_l g_v\|_8\le C,\qquad
 \|\dot g_v\|_8\le CMq,\qquad
 |\partial_l g_v|\le CM\ \text{pointwise}.                              \tag{G8}
$$
The last estimate uses only the deterministic bound on a single-link variation and the coefficient sum. The simultaneous variation may itself have field-dependent $q_l$. Its derivative on the field is first order and applies the displayed formulas at the current coefficients. The divergence, which differentiates those coefficients, uses the separate single-link estimate.

### Plane test definitions from TS

Local time zero denotes physical time $a$ on the upper facet at its center. The pulse $D$ is in the positive time direction. Use $d$ for forward coboundary and $\delta=d^*$ for its counting adjoint in the following cochain calculations. The letter $b$ here denotes the plane test, independent of the exterior radius. The symbols (6), (7) and (9) in this appendix reproduce TS numbering.

### Spatial Fourier functions and compact truncation

On $\mathbb Z^3$ use symbol $\eta_i=e^{ik_i}-1$ for a forward difference and let $\kappa=|\eta|$, $2(\cosh\omega-1)=\kappa^2$, $\omega\ge0$. Fix a real even smooth nonnegative $\chi$, nonzero, supported in $1<|k|<2$ with $k_1^2+k_2^2$ bounded below on its support. On the time-zero plane take a two-cochain $b$ with only component $12$, of Fourier transform $\chi(Dk)$. Denote its translate in time by $b_j$. We use the same estimates for plane functions $b'$ obtained by smooth uniformly bounded rescaled multipliers on this support with uniformly bounded rescaled derivatives. Symbols have the reality symmetry under $k\mapsto-k$.

For $b$ at zero define the purely spatial one-cochains
$$
 \widehat A(j,k)=D e^{-|j|\omega}\delta_{\rm sp}\widehat b(k),\qquad
 \widehat a_b(j,k)=\frac{e^{-|j|\omega}}{2\sinh\omega}\delta_{\rm sp}\widehat b(k).
$$
Here $\delta_{\rm sp}$ contracts with $\bar\eta$. Denote by $B_b$ the plane two-cochain of transform $2D\sinh\omega\,\widehat b$. Then
$$
 \delta(dA-B_b)=0,\qquad \delta(da_b-b)=0 .                             \tag{6}
$$
Both one-cochains are divergence free. On this subspace $\delta d$ is the componentwise nonnegative lattice Laplacian. Applying it in spatial Fourier variables to $e^{-|j|\omega}$ gives $2\sinh\omega$ times the point mass at time zero. In either identity the co-closed difference $w$ equals $\delta\Theta$, where
$\widehat\Theta=\kappa^{-2}d_{\rm sp}\widehat w$.
Indeed $\delta d_{\rm sp}+d_{\rm sp}\delta=\kappa^2$ on the full space-time forms, with the time term anticommuting. The same construction works for each $b'$ and for translations by $D$.

Before truncation for $a'=A,a_b$ or the analogous cochains one has
$$
 |a'(j,v)|\le C_n D^{-3} e^{-c|j|/D}(1+|v|/D)^{-n},\qquad
 |da'(j,v)|\le C_n D^{-4} e^{-c|j|/D}(1+|v|/D)^{-n}.                     \tag{7}
$$
The plane functions have the first bound on their single slice. For translated cochains shift the time origin in (7). To verify, set $\zeta=Dk$. On the fixed support $D\omega(\zeta/D)$ is bounded above and below away from zero with all fixed derivatives bounded, by $\omega=2\operatorname{arsinh}(\kappa/2)$. Spatial or first temporal differences gain $D^{-1}$. Derivatives of the exponential create polynomial factors in $|j|/D$ absorbed by reducing $c$. Integrate the spatial inverse Fourier transform by parts $n$ times. The three-cochain $\Theta$ has the first bound in (7) plus $C_n D^{-2}(1+|v|/D)^{-n}$ at its single plane, by the extra factor $\kappa^{-1}$. Thus
$$
 \sum (1+|v|+|j|)(|a'|+|\Theta|)\le C D^2,
 \quad \sum |a'|\le C D,\quad \sum|b'|\le C .
$$

Two positive scalar coefficients will be used. Uniformly for $j=0,D$,
$$
 \begin{aligned}
 \langle b_j,dA\rangle
  &=\int |\chi(Dk)|^2 D e^{-|j|\omega}(|\eta_1|^2+|\eta_2|^2)
                 \,\frac{d^3k}{(2\pi)^3}\asymp D^{-4},\\
 \langle b_j,da_b\rangle
  &=\int |\chi(Dk)|^2 \frac{e^{-|j|\omega}}{2\sinh\omega}
             (|\eta_1|^2+|\eta_2|^2)\,\frac{d^3k}{(2\pi)^3}\asymp D^{-4}.
 \end{aligned}                                                          \tag{9}
$$
These equalities are before truncation. The comparabilities persist after truncation by (7). The sign follows from adjointness of the spatial differential.

### Insertion into the projected test

Use $\xi_p=\sqrt\beta\operatorname{Im}(g_v U_p g_v^{-1})$ with the new frames. For exponents through four, the argument of (G6) now gives $\|(d\xi)_c\|_p\le C_p/\sqrt\beta$ by (G7). Keep the spatial band $|k|\asymp1/D$ and the half-space extensions $a'=A,a_b,a_c$ of (6)–(9), cutting coefficients to the box of radius $M$ by base. Their stated spatial decay and temporal exponential ensure counting $\ell^1$ errors smaller than any fixed polynomial in $\beta^{-1}$ since $M/D$ grows as a positive power. The co-closed remainder $da'-b'=\delta\Theta$ has $\|\Theta\|_1\le CD$ by (7), including its single-plane term. Thus the new (8) costs $C_p D/\sqrt\beta$.

For $\dot U_l=\beta^{-1/2}a'_l g_v^{-1}u g_v U_l$, a plane test $c$ and $2\le p\le4$, the precise replacements of (10) are
$$
 \begin{split}
 D_{a',u}^*1 &=2 X(b')_u+O_p(D/\sqrt\beta),\\
 D_{a',u} X(c)&=\langle c,da'\rangle u+O_p(M D^{-3}/\sqrt\beta).
 \end{split}                                                            \tag{G9}
$$
For the first line, the reference divergence is bounded in $L^p$ by $C\|a'\|_1/\sqrt\beta$ by (G8). The insertion error in each incident face is bounded by its rescaled chord times the sum of at most four new rooted-link chords, times $C|a'_l|$. Use (G7), Hölder and $\|a'\|_1\le CD$. The exact leading term uses the full action and the factor two. For the second line, freezing frames costs $O_p(D^{-3}/\sqrt\beta)$ since $\|a'\|_\infty\le CD^{-3}$ and $\|c\|_1\le C$. Varying a frame in a rooted face conjugation costs at most $2|\dot g_v||\xi_p|$, so (G8) with $q=CD^{-3}/\sqrt\beta$ gives the stated error. No time derivative of an unobserved frame has been dropped.

Set $\epsilon_D=D^3/\sqrt\beta\le c_0^3$. The two errors in (G9) are respectively $O_p(\epsilon_D D^{-2})$ and $O_p(\epsilon_D D^{-4})$, using $M\le D^2$ eventually. The even-power argument of (11) needs only exponents two and four. It gives $\|X(c)\|_4\le CD^{-2}$. In particular for $V=X(b)$, $V'=X(b_D)$,
$$
 E V\cdot V'=\tfrac32\langle b_D,da_b\rangle+O(\epsilon_D D^{-4})\ge c D^{-4}.
$$
As in (13)–(14) let $\Psi=(\sum_u V_u D_{A,u})^*1$. Then
$$
 \|\Psi-(2V\cdot X(B_b)-3\langle b,dA\rangle)\|_2\le C\epsilon_D D^{-4},\qquad
 E\Psi |V'|^2=2\langle b_D,dA\rangle E V\cdot V'+O(\epsilon_D D^{-8}).
$$
The two positive Fourier integrals in (9) are bounded above and below by constants times $D^{-4}$. The constants can be taken independent of small fixed $c_0$ by increasing the onset for the cutoffs, so the two leading positive terms dominate for a single sufficiently small choice.

Require the $K_0=4(2M+7)^3$ contact links in the base box of radius $M+3$ to be exact. The only contact variation is still the tangential coefficient $k_l=\beta^{-1/2}A_l g_v^{-1}V g_v$ at time zero. Its frame, both measured plane sums and the contact coefficient are determined entirely by that exact patch, and $\sum|k_l|\le C$. Although the derivation has off-plane components, they have zero component on all other contact links and hence do not differentiate any retained sign likelihood. For the pointwise divergence bound, (G8) gives $|\partial_l V|\le CM\sqrt\beta$ so $|\operatorname{div} k|\le CM$. Thus $|\Phi|\le C(\beta+M)\le C'\beta$ in (15). The orthogonal projection error in (16) remains $O(\epsilon_D D^{-4})$ in second norm. The common transport cancellation at time $D$ proved above ensures $|V'|^2$ is measurable on precisely the time-reflection plane of spatial links.

Consequently the site reflection proof, centering against the fixed comparison scores and exterior deletion in (17)–(19) apply with these scales. The retained ordinary patch energy is at least $c D^{-8}e^{-CR/D}$ for every allowed mask. Integrating the masks costs $w_{K_0}\in[1/(2K_0),1/K_0]$ in (1), a power of $\beta$, and hence
$$
 \int_{\mathcal Y}\mathcal S_{2,\rm ord}\,d\mathfrak m\ge e^{-CR/\beta^{1/6}},\qquad
 \int_{\mathcal Y}\mathcal S_2\,d\mathfrak m\ge e^{-B-CR/\beta^{1/6}} .
$$
The forced spectral width in TS §6 is $O(D^{-2})=O(\beta^{-1/3})$. These lower bounds retain the distinction between ordinary and normalized midpoint records. The lower test does not prove the upper target.

If only the per-scale estimate before the spatial Fourier split is used, replace (G5) and (G7) by $C\ell/\sqrt\beta$, the first error in (G9) by $C D\ell/\sqrt\beta$ and take $D=\lfloor c_0(\sqrt\beta/\ell)^{1/3}\rfloor$. All other bounds above continue to hold with $\epsilon_D=D^3\ell/\sqrt\beta$.

