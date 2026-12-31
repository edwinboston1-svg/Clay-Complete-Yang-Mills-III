# Signed force differences in Wilson contact records

27 December 2026. Paper proof for the F112 and F123 contact comparison. All logarithms are natural. No Lean or build claim.

## Result

Let $J$ be the number of contact links, $n$ the number of independent signs per quaternion coordinate, and $\mathcal I_\pi$ the sum in input (3) for the hybrids in a fixed replacement order $\pi$. The hybrids keep all later exact observations. At $n\asymp\beta^2\log^2(2+\beta)$ I obtain

$$
 \mathcal I_\pi=O_\delta\big(\beta J(1+\log\beta)^2\big)
$$

uniformly in the initial exterior and the order, on using the integrated ring estimate. The bound without that paper is explicit in (16). The requested $O(n)$ is open. I prove the following reductions.

* The same log affinity gain controls the energy in every order in both directions, up to constants and a vanishing error. The reverse direction uses Haar integration by parts with a polynomial approximation of the signed score.
* A single scalar signed sum of centered thermal observables, evaluated with randomly chosen sets of noisy coordinates, is necessary and sufficient for the $O(n)$ budget. The same masks give a sufficient test using the signed difference of two conditional means of **all** contact forces at once.
* At every hybrid record, keeping a single core bit and a local neighborhood too long in a spatial martingale yields a squared cost at least order $\beta$ per row. This applies to a signed integrand in the true Wilson fields. It does not lower bound $\mathcal I_\pi$.

Even a bound on (3) would compare the exact contact to its noisy version. A lower bound on the latter affinity would still be needed.

## 1. Laws, frames and records

I use the conventions of Integrated Ring's [endpoint calculation, §§1–7](https://github.com/edwinboston1-svg/III/blob/34af929792045badd73e408e0a35fc22c7490bbe/LEAN/aperanton/ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md), [strip calculation, §§6, 8–9](https://github.com/edwinboston1-svg/III/blob/34af929792045badd73e408e0a35fc22c7490bbe/LEAN/aperanton/ContactEntropiesFromWilsonStripsInAnAnnulus4D.md), [mixed path, §§5–7](https://github.com/edwinboston1-svg/III/blob/84e48a50134b597d92572511f0bce8e3d4904718/LEAN/aperanton/SphericalTransportAndTheProjectedWilsonScore4D.md) and [stopped rows, §5](https://github.com/edwinboston1-svg/III/blob/2c1824f3e619b8eb9c388961ddaf9c0819f1bcde/LEAN/aperanton/StoppedRoughRowsAndDivergenceOfTheSignedWilsonScore4D.md). The sign mechanism is WQ916 §2, applied here to the contact. The WQ916 annulus itself has other radii and a different signed site test.

Use the periodic four-torus, $4\mid N$, $N>8R+8$, probability Haar on the positive links, density proportional to $\exp(2\beta\sum_p\operatorname{Re}U_p)$, six increasing faces per base. Here $\operatorname{Re}$ is quaternion real part. At physical spacing $a_m$, let
$$
 R=\lfloor\delta/(16a_m)\rfloor,\quad
 \beta=c\log R+(51/121)c\log\log R+O_\delta(1),\quad c=11/(6\pi^2).
$$
For each fixed head $h=(1,k,l)$ with $(k,l)=(1,2)$ or $(2,3)$ and sign $\epsilon=\pm1$, use
$$
 E_h(v)=8\,\operatorname{Im}U_{01}(v)\cdot
 \operatorname{Im}[U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1}-U_{kl}(v)],\qquad
 S=\epsilon\lambda\sum_{v\in Y}(E_h(v)-\mathsf W E_h(0)),
$$
where $\mathsf W$ is the original ordinary law, $\lambda=32R/c_h$, $Y=z+\{0,\ldots,\lfloor R/2\rfloor\}^4$, $d=|Y|$. The support in link bases reaches at most $\lfloor R/2\rfloor+1$. Fix exterior links $y$ beyond $b=\lfloor4R/5\rfloor$ in base sup distance. Write $\nu_y$ for the ordinary normalized filling through $b$, $z_1(y)=\nu_y e^S$, and $y_*$ for a maximizer of this function for the particular head and sign. Define
$$
 P=\nu_y,\qquad Q=e^S\nu_{y_*}/z_1(y_*) .
$$
We compare the fillings on the same ball. The contact $C$ contains all four positive links at every base of radius $a=\lfloor3R/5\rfloor$. Thus $J=4[(2a+1)^4-(2a-1)^4]=256a^3+64a\sim55.296R^3$. The estimates are at all sufficiently late levels, uniformly in $y$, with the constants $c_h$ fixed and the level onset allowed to depend on $\delta$. No deletion of initial exteriors occurs in the estimates proved here.

For a subset $T\subset C$ replace precisely those link values by their sign strings, leaving all others exact. A string uses $n$ fresh independent signs for each coordinate with plus probability $1/2+x_i/4$. The common kernel includes no posterior redraw. Let $p_T,q_T$ be the record densities, using counting measure for strings and Haar for exact links. Put
$$
 A_T=\int\sqrt{p_Tq_T},\quad d_T=-\log A_T,\quad
 d\rho_T=\sqrt{p_Tq_T}\,d\mathrm{ref}/A_T .
$$
Let $R_T^P,R_T^Q$ draw this record and then complete the field separately from each actual endpoint posterior. They include the corresponding noise variables. For each lift the divergence to its endpoint, extended with the same noise channel, is the divergence of the record. In particular their sum is $2d_T$.

For $e\notin T$, write the record $(w,x)$ with $x=U_e$ and $w$ all other retained evidence. Orient the six incident plaquettes starting with $x$ at the edge tail, write the remaining detours as $a_i^{-1}$, and set
$$
 A_e=\beta\sum_{i=1}^6 a_i,\qquad F_e=2\Pi_x A_e .
$$
Here $\Pi_x$ takes components along the orthonormal invariant vectors $Ix,J'x,Kx$ on the sphere, with $I,J',K$ the three imaginary units. These are common raw coordinates in both fields. The frame is held fixed in each comparison. In a different measured frame transport both forces by its actual isometry, including any link inversion. Arbitrary separate gauge optimizations need not preserve the record.

Given $(w,x)$ the scores of the two record densities are
$$
 g_P=E_P[F_e\mid w,x],\quad g_Q=E_Q[F_e\mid w,x],\quad
 G_e=g_P-g_Q=\nabla_e\log(p_T/q_T).
$$
Indeed at fixed $w$ each density is an integral of $e^{2A_e\cdot x}$ against its own positive measure independent of $x$. Both the full source and the crossing difference miss $e$. Fixed pins, sign likelihoods of other links and both endpoint partition constants are in these measures. No identification of integrals at the two boundaries is made. Consequently $|\nabla\log p_T|,|\nabla\log q_T|\le12\beta$ in this coordinate and the same bounds hold for chord log Lipschitz constants by comparison before integration.

Write $B_y$ for the crossing log action at $b$ and $D_y=B_y-B_{y_*}$. On the path $d\nu_t\propto e^{(1-t)S+tD_y}d\nu_{y_*}$ the score difference has the exact sign
$$
 G_e=\int_0^1\operatorname{Cov}_{\nu_t(\cdot\mid w,x)}(F_e,D_y-S)\,dt .    \tag{1}
$$
This follows by differentiating the normalized conditional integral. Each posterior uses the actual same pins and sign likelihood, also for the intermediate action. Centering the site at every tilt with a new local mean would change the specified source.

Define
$$
 I_e(T)=E_{\rho_T}|G_e|^2,\qquad
 \mathcal I_\pi=\sum_{j=1}^J I_{\pi(j)}(T_{j-1}),\quad
 T_{j-1}=\{\pi(1),\ldots,\pi(j-1)\}.
$$
These are hybrids, not the growing exact prefix. In particular an edge that was a Haar reveal with an empty earlier history need not have zero score when later exact values are held. A fixed complete array can be read in any predictable order using independent coins and retaining the choices. This does not allow selected future events involving the current string to be treated as independent noise. The hybrids use the complete preassigned array without such selection. All bounds for orders below concern deterministic permutations, or averages over independently preselected ones.

## 2. Reverse integration by parts

Fix $T,e$, put $h=\sqrt{p_T q_T}$, $\phi=\log(p_T/q_T)$, and write $K_z(x)$ for the fresh sign likelihood. Use the joint probability $\rho_T(dw,dx)K_z(x)$. Let
$$
 V=E\operatorname{Var}(\phi\mid w,z),\qquad
 L_e(T)=\log(A_{T\cup\{e\}}/A_T).
$$
Pointwise AM–GM, with equality at the output log odds, gives
$$
 e^{L_e(T)}=\inf_f E\cosh((\phi-f(w,z))/2)\ge1+V/8 .                        \tag{2}
$$
There is also the bound $L_e(T)\le1152\beta^2/n$. For at each $w$, extend $\phi$ from the sphere to $\mathbb R^4$ with the same chord Lipschitz constant $24\beta$ by the infimum of upper cones. Evaluate at $\widehat x_i=4\overline{1_{\{+\},i}}-2$. Conditional on $x$, each centered error has moment generating function bounded by $e^{2s^2/n}$ by the bounded-range inequality. Convexity of $\cosh\sqrt u$ bounds the cosh of $12\beta|\widehat x-x|$ by the mean of the four coshes of $24\beta(\widehat x_i-x_i)$. This proves the claim, in particular $V=o(1)$ when $n/\beta^2\to\infty$.

For any smooth vector field $v(w,x)$ in the invariant frame independent of $z$, Haar integration by parts gives
$$
 E\langle G_e,v\rangle
 =-E\big[(\phi-E[\phi\mid w,z])
       (\operatorname{div}v+\nabla\log h\cdot v+\nabla\log K_z\cdot v)\big].
                                                                    \tag{3}
$$
The subtracted term integrates to zero at fixed $w,z$. Averaging the square of the second factor over $z$ gives
$$
 \|\operatorname{div}v+\nabla\log h\cdot v\|_2^2+( \text{term at most } n\|v\|_2^2/3).
$$
In fact $E[\nabla\log K_z\mid x]=0$, and its information in direction $v$ is $\sum_i n v_{i,\rm amb}^2/(4-x_i^2)$, using the ambient components of the tangent vector. All norms in (3) use the true normalized midpoint.

Here is a signed polynomial choice of $v$ and the required derivative bound. Set
$$
 \eta=R^{-3},\qquad N_0=\lceil24(e_{\rm nat}-1)\beta+3\log R\rceil,\qquad
 \epsilon_0=48\beta\eta,
$$
where $e_{\rm nat}=\exp(1)$. In the integrals for the densities and their first derivatives replace $e^{2A\cdot x}$ by
$$
 e^{-2|A|}\sum_{i=0}^{N_0}\frac{(2|A|+2A\cdot x)^i}{i!}.
$$
For derivatives multiply this by the original derivative of the exponent. This approximates the derivative integrals directly. The relative exponential error is at most $\eta$ by exponential Markov at parameter one for a Poisson variable of mean at most $24\beta$. Thus for each density $p$, the scalar error is at most $\eta p$ and the vector error at most $12\beta\eta p$, with the approximate magnitudes bounded by $p$ and $12\beta p$. Approximating $q_T\nabla p_T-p_T\nabla q_T$ this way gives a vector polynomial $P$ in $x$ of degree at most $2N_0+1$ with
$$
 v=P/(p_Tq_T),\qquad |v-G_e|\le\epsilon_0.                              \tag{4}
$$
Both signed terms are kept over the original denominator.

For a polynomial component use weight $(p_Tq_T)^{-3/2}$, since this is $h/(p_Tq_T)^2$. Its log gradient is bounded by $36\beta$. Define
$$
 l=\lceil\log_2(36\pi\beta)\rceil,\quad
 k_i=\lceil18\pi\beta/(2^i\log2)\rceil,\quad D=\sum_{i=0}^l 2^i k_i,\quad
 B_*=\sqrt3 e^{5/4}(2N_0+1+D)+12\beta .
$$
Translation by $x\mapsto e^{tI}x$ enlarges the weighted $L^2$ norm by at most $e^{18\beta|t|}$ for $|t|\le\pi$. Multiply the translated polynomial by
$\prod_{i=0}^l((1+\cos(2^it))/2)^{k_i}$.
The multiplier is one with zero derivative at zero. For $|t|\ge\pi/2^{l+1}$ one factor has $2^i|t|\in[\pi/2,\pi]$, so that factor alone is at most $e^{-18\beta|t|}$. For smaller $|t|$ the inflation is at most $e^{1/4}$. The resulting Hilbert-valued trigonometric polynomial of degree $d'=2N_0+1+D$ has derivative norm at zero at most $e^{5/4}d'$ times the original norm. Indeed scalarize against a unit functional, bound the Laurent polynomial by its real-axis supremum times $e^{d'|\operatorname{Im}t|}$ by the maximum principle on the disk and the exterior, and apply Cauchy's formula at radius $1/d'$.

Sum over the three invariant directions with Cauchy–Schwarz. Differentiating the denominator in (4) leaves $-\nabla\log h\cdot v$ when combined with the second term of (3). This proves
$$
 \|\operatorname{div}v+\nabla\log h\cdot v\|_2\le B_*\|v\|_2 .
$$
This bound is uniform in the odds and every retained $w$. From (3) and (4),
$$
 \sqrt{I_e(T)}\le\sqrt{B_*^2+n/3}\sqrt V+2\epsilon_0.
$$
Indeed bound $\|v\|_2^2$ by $E\langle G_e,v\rangle+\epsilon_0\|v\|_2$ and then use the triangle inequality. Eventually $V\le1$, so $V\le9L_e(T)$ by (2). Therefore
$$
 I_e(T)\le18(B_*^2+n/3)L_e(T)+8\epsilon_0^2.                         \tag{5}
$$
Here $B_*^2=O_\delta(\beta^2\log^2(2+\beta))$. We need no particular large leading constant for $n$ at that order.

## 3. Forward comparison and the importance of order

Write $Z_z=\int K_z(x)\,dx$ and $T_n(x,x')=\sum_z K_z(x)K_z(x')/Z_z$. This Markov kernel is used only to select a trial estimator from the Haar-prior posterior of the sign observation. The field law at the input remains the true midpoint. With $\theta$ the angle between $x,x'$,
$$
 T_n(x,x')\le K_0 n^{3/2}e^{-n\theta^2/(8\pi^2)},\qquad
 K_0=2e^{3/2}/b_0,\quad b_0=8/(3\pi^3).
$$
Indeed $\log K_z$ has Euclidean gradient norm at most $2n$ and Hessian norm at most $n$ in the unit ball. Its geodesic second derivative is at least $-3n$. On the half cap of radius $1/\sqrt n$ starting in directions of nonnegative derivative, the density is at least $e^{-3/2}K_z(x)$. The full cap has Haar mass at least $b_0 n^{-3/2}$ from the density $(2/\pi)\sin^2\theta$. Apply this at both inputs to lower bound $Z_z$, then sum the resulting square roots. One sign has affinity $\cos(\arcsin\sqrt u-\arcsin\sqrt v)$ at plus chances $u,v$. The derivative of $\arcsin\sqrt u$ is at least one. Hence the full product affinity is at most $e^{-n|x-x'|^2/32}$ and $|x-x'|\ge2\theta/\pi$.

In the minimum in (2) try $\phi(w,x')$, with $x'$ drawn using $K_z/Z_z$. Averaging over this random estimator is an upper bound. Use $\cosh u-1\le u^2e^{|u|}/2$ and integrate $\phi(x)-\phi(x')$ by Cauchy along the short geodesic. Its square is bounded by $\theta^2$ times the mean squared gradient along that arc. The exponential costs at most $e^{12\beta\theta}$. Translating the weight $h$ from the initial to any intermediate point costs at most another $e^{12\beta\theta}$. Under the Haar angular majorant each intermediate point is uniform by rotation invariance. With
$$
 C_0=(2 e K_0/\pi)\int_0^\infty t^4 e^{-t^2/(16\pi^2)}dt ,
$$
the resulting angular factor without $1/8$ is at most $C_0/n$ when $n\ge2304\pi^2\beta^2$, since $24\beta\theta-n\theta^2/(16\pi^2)\le1$. Thus
$$
 L_e(T)\le \frac{C_0}{8n}I_e(T).                                      \tag{6}
$$
This estimate uses the signed force at the exact hybrid input. It does not use a typical history transferred from one endpoint to the other.

Let $\mathcal L=\log(A_C/A_\varnothing)$, where subscript $C$ means that every link has been converted to signs. For every order the $L_e(T)$ telescope to $\mathcal L$. Put $K_n=18(B_*^2/n+1/3)$. From (5)–(6),
$$
 \boxed{\ \frac{8n}{C_0}\mathcal L\le\mathcal I_\pi
 \le K_n n\mathcal L+8J\epsilon_0^2 .\ }                                \tag{7}
$$
Here $K_n=O_\delta(1)$ on the short schedule, and $8J\epsilon_0^2=O_\delta(\beta^2 R^{-3})$. It follows that an order average is usable for a fixed specified order. Neither the observation histories nor the individual force sums are identical between orders.

## 4. Simultaneous comparison of all links at a single record

For an arbitrary set $T$ of noisy links, use the **one** midpoint $\rho_T$. At every $e$ write $\pi_e^P,\pi_e^Q$ for the conditional distributions of the exact $X_e$ given the record under the two endpoints. For $e\notin T$ they are the same point mass. Let $g_e^P(x),g_e^Q(x)$ be the endpoint means of the original force given the record and $X_e=x$. When $e\in T$, its sign likelihood is a common factor at this fixed $x$ and cancels. Thus the difference is exactly the signed score of $T\setminus\{e\}$ at $(w,x)$. Define
$$
 M_e(T)=E_{\rho_T}\int |g_e^P(x)-g_e^Q(x)|^2\,d(\pi_e^P\wedge\pi_e^Q)(x),\qquad
 M(T)=\sum_e M_e(T).
$$
The wedge takes the smaller of the two measures without renormalizing. This is a common submeasure only on the one input link, never on the hidden source. If $e\notin T$ the result is $I_e(T)$.

For $e\in T$ let $p,q$ denote the densities at $T\setminus\{e\}$ and put $p_z=\int p(w,x)K_z(x)dx$, and likewise $q_z$. The two conditional measures have densities $pK_z/p_z$ and $qK_z/q_z$. Using $\min(a,b)=\sqrt{ab}\exp(-|\log(a/b)|/2)$,
$$
 M_e(T)=\frac{A_{T\setminus\{e\}}}{A_T}
 E_{\rho_{T\setminus\{e\}}}\left[
 |G_e|^2 E_{z\mid x} \exp\big(-|\log(p/q)-\log(p_z/q_z)|/2\big)
 \right].                                                           \tag{8}
$$
The inner expectation is at most one and at least $(1+C_1\beta/\sqrt n)^{-1}$ uniformly. To prove the lower bound, $p_z/(Z_zp(w,x))$ and its reciprocal are at most $E_{x'\mid z}^{\rm Haar}e^{12\beta\theta}$, by the log slope and Jensen, and similarly for $q$. Take logs and use Jensen for the reciprocal after averaging the signs. By the bound on $T_n$,
$$
 \int T_n(x,x') (e^{12\beta\theta}-1)\,dx'\le C_1\beta/\sqrt n,\qquad
 C_1=(24eK_0/\pi)\int_0^\infty t^3 e^{-t^2/(16\pi^2)}dt .
$$
Together with the bound following (2) this proves
$$
 M_e(T)\le I_e(T\setminus\{e\})\le
 \kappa_n M_e(T),\qquad
 \kappa_n=e^{1152\beta^2/n}(1+C_1\beta/\sqrt n)=1+o(1).             \tag{9}
$$

Use a uniform random permutation of $C$ for the argument. Equivalently assign independent uniform priorities in $[0,1]$. Given the priority $t$ of $e$, its predecessors have the law of $T\setminus\{e\}$ for $T$ formed by including each link independently with probability $t$. Thus
$$
 \mathcal M=\int_0^1 E_{T\sim t}M(T)\,dt,\qquad
 \mathcal M\le E_\pi\mathcal I_\pi\le\kappa_n\mathcal M.                  \tag{10}
$$
This is an averaging device. No random set is selected by the values of the links or the read noise. Every integral uses the midpoint for the specified record, without pooling the normalizers for different $T$.

## 5. Centered Wilson identity and upper bound

Let $x_e$ be the actual field link in a lift. Set
$$
 H_e=|F_e|^2-6 A_e\cdot x_e.
$$
This is the Wilson density's spherical Laplacian in that link divided by the density, since $\Delta x_e=-3x_e$. It has zero mean conditionally on the complement in either endpoint. At a record exact at $e$, $\Delta p_T/p_T=E_P[H_e\mid\text{record}]$ and likewise for $q_T$. Using
$$
 \frac{\Delta \sqrt{p_Tq_T}}{\sqrt{p_Tq_T}}
 =\frac12\left(\frac{\Delta p_T}{p_T}+\frac{\Delta q_T}{q_T}\right)
 -\frac14|G_e|^2
$$
and integrating the Laplacian against Haar gives the exact cancellation
$$
 \boxed{ I_e(T)=2\left(E_{R_T^P} H_e+E_{R_T^Q} H_e\right),\quad e\notin T.}  \tag{11}
$$
One must not differentiate a recorded sign likelihood as though it were absent at a noisy coordinate. Using the same random priorities,
$$
 \mathcal S=\int_0^1\frac{dt}{1-t}\ E_{T\sim t}
 \left[
 E_{R_T^P}\sum_{e\notin T}H_e+E_{R_T^Q}\sum_{e\notin T}H_e
 \right]=\tfrac12 E_\pi\mathcal I_\pi.                                \tag{12}
$$
The factor $1-t$ accounts for inclusion in the exact part and cancels before integration by (11). The bracket is nonnegative after both expectations. Its separate terms may have either sign. Equivalently, for each mask multiply both full endpoint laws by $\exp(u\sum_{e\notin T}H_e)$, normalize separately and take the derivative at zero of the log record affinity. The result is half the bracket, since the two full-law derivatives of log normalization vanish at zero. This is a first derivative at the actual Wilson law.

For an upper estimate, the wedge in (8) is dominated by each conditional law. Jensen gives
$$
 M(T)\le 2\sum_{L=P,Q} E_{R_T^L}\sum_{e\in C}|F_e|^2.                    \tag{13}
$$
This is the point where the signed cancellation is lost in the unconditional upper bound. To charge all terms jointly, a single full-trace row of radius $r=|A_e|$ has axial deficit $z=1-\langle A_e/r,x_e\rangle$ with density proportional to $e^{-2rz}\sqrt{z(2-z)}$ on $(0,2)$. Relative to a gamma variable of shape $3/2$ and rate $2r$ the additional factor decreases, so $E e^{rz}\le2^{3/2}$. Since $|F_e|^2\le8r^2z\le48\beta r z$,
$$
 E[\exp(|F_e|^2/(48\beta))\mid\text{complement}]\le2^{3/2}
$$
also at $r=0$. Color a positive link by direction and parity of the sum of its three transverse coordinates. No face uses two of one color on the even torus. Given the other links the contact links of a color are independent bare rows. Applying Hölder over eight colors gives under either full endpoint
$$
 \log E\exp\left(\sum_{e\in C}|F_e|^2/(384\beta)\right)
 \le(3J/16)\log 2 .
$$
This step uses the **unobserved** endpoints with the common channel appended, integrating all noise out. The entropy inequality for the two lifts now gives
$$
 M(T)\le768\beta(2d_T+(3J/8)\log 2)
       \le768\beta(2d_\varnothing+(3J/8)\log 2).                       \tag{14}
$$
In particular the cost of the two divergences is paid once for the record, not once for each of its coordinates.

Combining (7), (10) and (12) gives for each specified order
$$
 \boxed{\quad
 \frac{16}{K_n C_0}\mathcal S-\frac{8}{K_n C_0}\,8J\epsilon_0^2
 \le \mathcal I_\pi\le
 \frac{K_n C_0}{4}\mathcal S+8J\epsilon_0^2 .
 \quad}                                                             \tag{15}
$$
Indeed apply the common lower and upper bounds in (7) also to the order average. In particular
$$
 \mathcal I_\pi\le
 96 K_n C_0\kappa_n\beta\big(2d_\varnothing+(3J/8)\log2\big)
 +8J\epsilon_0^2 .                                                    \tag{16}
$$
The strip paper gives exact contact affinity at least $\operatorname{sech}(B/2)$ with $B=C R^3(1+\log\beta)^2$ at the late physical onset, including $2\lfloor R/2000\rfloor\ge\beta^{20}$. Thus $d_\varnothing\le B/2$. This proves the stated bound. It improves on the deterministic $576\beta^2 J$ asymptotically. It still exceeds the requested order by a factor of order $J/\beta$ in this upper estimate. Its proof has not used an assumed positive contact margin.

## 6. Spatial martingale obstruction at the actual hybrid

The following tests where squaring a signed difference is permissible. It is complementary to the column obstruction in SC581, III-Wilson-Staple-Column-and-Short-Blocks-20261227-SC581.md, §§2–3 (local paper, SHA-256 e52aa9737baf1197ff188c0282773e29dedd346e5bc0171cbf6382b2826b57ab). Here there is no outgoing signed site factor and no deliberately rare incoming history. The test is conditional on every contact hybrid with $e$ exact.

Fix the record $(w,x)$. Give the two exact conditional completions equal prior probability, writing $B=1$ for the ordinary one and $B=-1$ for the tilt. Use $\mathbb E$ for this balanced experiment at the fixed record. On the common filling space let $L$ be the conditional mean of $B$ given the field. The exteriors are parameters, not extra observations of $B$. Thus $|L|\le1$, $\mathbb E L=0$ and
$$
 G_e=2\mathbb E[B F_e]=2\mathbb E[L(F_e-c)]                            \tag{17}
$$
for any vector $c$ fixed at this record. The exact hiding likelihood in $L$ includes the two evidence normalizers. The fixed contact sign likelihoods cancel at fixed field.

### The core still predicts the label

Put $Y'=\epsilon\sum_Y E_h(v)$ and $D=\{Y'\ge8d\}$. Uniformly at our record, at all sufficiently late levels,
$$
 P(D\mid w,x)\le e^{-\beta d/2},\qquad Q(D^c\mid w,x)\le e^{-4\lambda d}.   \tag{18}
$$
Here is a direct verification. Freeze the complement of the positive links based in the enlarged source cube of side $l+1$, $l=1+\lfloor R/2\rfloor$. It has at most $8d$ links eventually. The contact evidence misses it. With $D_p=2-2\operatorname{Re}U_p$, the pointwise bound $|E_h|\le8D_{01}+4D_{kl}+4D_{kl}^{\rm shifted}$ follows by Cauchy and $|\operatorname{Im}U|^2\le D_p$. Each face has total coefficient at most eight. Thus $D$ forces at least $d$ in total deficit. Strip off the constant face factors. For the ordinary denominator restrict all these links to chord radius $1/128$ about one. At most $48d$ faces touch them. A wholly internal face costs at most $(4/128)^2$. At most $6[(l+3)^4-(l-1)^4]$ crossing faces cost at most four each. This total is less than $d/4$ eventually. The Haar cost of the caps is at most $8d\log(128^3/b_0)$, less than $\beta d/4$ eventually. This proves the first bound.

For the second use angles along one fixed quaternion circle in relative coordinates,
$$
 \theta_0=0,\quad \theta_1=-(-1)^{x_0}\pi/4,\quad
 \theta_l=-\epsilon(-1)^{x_0}\pi x_k/2
$$
where the subscript $l$ here denotes the head's last direction, and the other link angles are zero. The electric, present magnetic and shifted magnetic angles are $(-1)^{x_0}(\pi/2)(1,-\epsilon,\epsilon)$ also when $k=1$. This realizes $16\epsilon$ for every head term. A cap of radius $1/R$ on each link loses at most $144/R$ per site by telescoping the words of lengths 4, 4 and 6. Using $24\beta$ log oscillation per link and the cap mass gives for $D^c$ log probability at most
$$
 -(8-144/R)\lambda d+8d(24\beta+3\log R+\log(1/b_0))\le-4\lambda d .
$$
The constant ordinary centering cancels in this quotient. Both estimates hold at fixed enlarged-cube exterior, so each can be averaged with its own posterior.

### One explicit large martingale increment

There is always an unobserved neighbor $f$ in a single detour. If the head of $e$ has radius different from $a$, take a positive transverse link based there in a forward face. Otherwise some transverse coordinate has absolute value $a$, since two consecutive axial coordinates cannot both have absolute value $a$ with all transverse coordinates strictly smaller. Take the parallel link one step away in the outward transverse direction. In each case the base of $f$ is off the contact. The star of $f$ misses the source and the exterior pins. The six detour words are disjoint in links. This is the free neighbor geometry of the endpoint paper §6.

Reveal the indicator of $D$ and the other links in the stars of $e,f$, excluding $f$, as a sigma-field $\mathcal R$. The next enlargement $\mathcal D$ adds $f$. One may include the remaining links **outside** the enlarged core before $f$ as well. Given $\mathcal R$, the law of $f$ is the same bare heat bath in either completion even if $D$ is known. This follows by first holding its whole complement and then integrating, since the staple vector is already fixed. Hence $\mathbb E[B\mid\mathcal D]=\mathbb E[B\mid\mathcal R]=b$. Testing against $2\,1_D-1$ in (18) gives
$$
 \mathbb E |b|\ge 1-\zeta,\qquad \zeta=e^{-\beta d/2}+e^{-4\lambda d}.
$$

In the common detour coordinates the random unit vector $U$ generated by $f$ has density proportional to $e^{t n\cdot U}$ with $0\le t\le12\beta$. Choose a measurable unit direction perpendicular to both the axis $n$ and $x$ (any axis at zero). Its coordinate $Y_0$ is symmetric about zero. With $X=n\cdot U$, integration by parts gives $m=EX=t v(t)$, $v(t)=E Y_0^2=E(1-X^2)/3$. The function $v$ is nonincreasing because the density of $|X|$ is weighted by $\cosh(t|X|)$ with increasing log derivative. Thus $\operatorname{Var}X=m'\le v$. Since $1=EX^2+3v\le m^2+4v\le(t+4)v$,
$$
 E Y_0^2\ge1/(t+4).
$$
Also $E Y_0^4=E(1-X^2)^2/5\le3/t^2$ for $t>0$ by integration of the derivative of $e^{tX}(1-X^2)^{5/2}$. For $t\ge4$ this is at most $12/(4+t)^2$, and for $t<4$ use $E Y_0^4\le1\le64/(4+t)^2$. Interpolation gives $E|Y_0|\ge1/(8\sqrt{4+t})$.

The martingale of the **signed** observable $2L(F_e-c)$ has increment at the last reveal
$$
 Z=2 b(F_e-\mathbb E[F_e\mid\mathcal R]).
$$
The random term in its selected direction is $4\beta bY_0$. Consequently for $\beta\ge1$,
$$
 \mathbb E|Z|^2\ge\frac{16\beta^2}{4+12\beta}(1-\zeta)^2
 \ge\beta(1-\zeta)^2,\qquad
 \mathbb E|Z|\ge\sqrt\beta(1-\zeta)/8 .                               \tag{19}
$$
The same lower bound on the first absolute moment holds for $\mathbb E[2L(F_e-c)\mid\mathcal D]$ by conditional symmetry, allowing a shift fixed before $f$. Even the minimum second moment of an importance estimate that samples this last signed integrand with a positive proposal is at least $\beta(1-\zeta)^2/64$ by Cauchy–Schwarz. This applies to estimating that integrand before the final conditional averages, not to every possible algorithm. It holds at every hybrid and thus under its true midpoint. Squaring at this stage costs at least order $\beta J$, larger than $n$ by order $J/(\beta\log^2(2+\beta))$.

There is an exact zero test. On a flat facet choose a positive normal edge whose three transverse coordinates have absolute value at most $a-2$ in coordinates centered at $z$. Its head is a unique off-shell vertex. A gauge there preserves all other contact observations, including the noisy ones, and both endpoint laws. Both predictions of the edge are Haar, so $G_e=0$ identically, whereas (19) still holds. This rules out interpreting the obstruction as a lower bound for the projected force.

### Where a spatial martingale can still work

For a filtration revealing the hidden completion let $b_i=\mathbb E[B\mid\mathcal F_i]$, $f_i=\mathbb E[F_e\mid\mathcal F_i]$. Starting at the trivial conditional record and ending with the full filling,
$$
 G_e=2\sum_i \mathbb E[\Delta b_i\,\Delta f_i] .                       \tag{20}
$$
This follows by orthogonality of distinct martingale increments. At the step in (19), $\Delta b_i=0$. In particular a proof keeping (20) might avoid all of (19). An absolute square sum of the increments of the product in (17) does not do so. The conditional means of the signed products in (20) must be added before taking their squared norm in the midpoint law. This retains both sign and spatial cross terms.

## 7. Restrictions, comparisons and exact open input

**Fixed and moving evidence.** The exterior charge tests used on the WQ916 annulus, with bases from $R+1$ through $2R-1$, are decided by the exterior beyond $b$. At a fixed retained assignment they do not alter the fresh contact density. The optimizing $y_*$ is defined over the original exteriors, even if it is not retained at some separate outer test. No probability bound on an already specified charge cube is obtained this way.

With a moving charge restriction the unnormalized marginal at $x$ contains the factor
$$
 1_{G_L(x,U)}\,\mathcal L_L(x,U)\exp\{2A_e(U)\cdot x+S_L(x,U)\}
$$
inside the endpoint integral, for each law $L$. Divide by that law's own evidence integral. A common positive $x$-only read likelihood cancels in the log ratio but still changes both distributions and can invalidate bounds for their individual derivatives. For a smooth moving multiplier insert its score. For a moving indicator the derivative contains the boundary term, in a weak formulation if needed. For example writing $\tau_L(w,x)$ for conditional retention before the cut, the new ratio gradient acquires $\nabla\log\tau_P-\nabla\log\tau_Q$ where defined. Multiplying a bound on its excluded probability by a bare score does not generally bound this term. One must also recompute the midpoint. In particular a cut of all stars simultaneously does not inherit the single-row smoothness proof.

For fixed global restrictions with their respective rejected masses $\epsilon_P,\epsilon_Q$, an output affinity can be transferred additively with error at most $\sqrt{2\epsilon_P}+\sqrt{2\epsilon_Q}$ by the square-root density triangle inequality and data processing. This need not transfer its logarithm when the affinity is tiny, or its derivatives. The star threshold $|A_e|\ge\beta/4$ alone is independent of $x_e$, so the local derivative argument works within its individual block. The simultaneous estimates (10)–(16) here use the true uncut contact laws. The previously established own-prefix harmonic removal error $4CJ e^{-1103\beta/64}$ concerns a different subtraction. It is neither a midpoint event estimate nor a derivative estimate.

**Integrated Ring.** The projected path variance in the Ring paper tests the score in the path parameter on the exact contact. Equation (1) is a mixed derivative in a contact coordinate and that parameter under the actual hybrid. The total and hidden entropies concern different quantities. A signed cross-time integral can be small even if individual spatial derivatives are large. The [second Haar integration paper](https://github.com/edwinboston1-svg/III/blob/b5e59ea47f850384e00a822140ffb6212e4a43f4/LEAN/aperanton/TwoIntegrationsByPartsForTheWilsonElectricMagneticSite4D.md) gives the ordinary site estimate $C(p/\beta)^{7/4}\log^3(2\beta/p)$ for $2\le p\le\beta$ at its stated protected radius. It uses a single ordinary field and the original torus centering. The normalized midpoint lift here is neither that ordinary conditional nor the growing-source measure alone. Its site response cannot be bounded by ordinary Jensen on this basis. I checked the [later entropy paper, (13)–(14)](https://github.com/edwinboston1-svg/III/blob/facdf2d5f8eeaf9151b2e45089dbad528d53274e/LEAN/aperanton/EntropyOfTheTwoGrowingWilsonHeadsBeforeAndAfterProjection4D.md). Its two terms of order $d\log R$ are subtracted with the starting fiber law. That integrated cancellation does not estimate the squared spatial derivative in (1). There is an exact relation using the paper's *other* interpolation. Write $X_T=\log(p_T/q_T)$ and $\bar g_{T,s}=q_T e^{sX_T}/\int q_T e^{sX_T}$. Then $\rho_T=\bar g_{T,1/2}$ and
$
 d_T=\tfrac12\int_0^1\min(s,1-s)\operatorname{Var}_{\bar g_{T,s}}X_T\,ds.
$
Indeed the log normalizer vanishes at 0 and 1 and its second derivative is the indicated variance. Integrate twice at $1/2$. Thus the scalar price $\mathcal L$ in (7) is the difference of this triangularly weighted integral for the exact and fully noisy contacts. This comparison uses neither the physical path law at $t=1/2$ in place of $\rho_T$ nor a subtraction of the leading bulk asymptotics. A fixed bound on the exact contact KL in that paper would imply $\mathcal I_\pi=O(n)$ by (7) and $2d_\varnothing\le D(Q^C\Vert P^C)$.

The sealed posterior audit on the corrected 192-path derivatives was reported in coordination. Its fixed-depth forcing result is about the next-layer curvature with buffered boundary data, and does not supply the signed contact derivative. I did not have the sealed files to check independently. No extrapolation in depth enters the present proof. The current contact is a fine Wilson experiment without a direct coarse-row likelihood.

**Open input.** In (12), with the same uncut normalized endpoints and all the link-base conventions above, prove
$$
 0\le \mathcal S\le C\beta^2\log^2(2+\beta).                            \tag{21}
$$
By (15) this is necessary and sufficient for the requested order of the signed hybrid energy. It is one signed derivative of a normalized integral, with a uniform mask parameter integrated on $[0,1]$. Only the integral is required. There is no supremum over histories, no independent completion comparison and no addition of the separate absolute thermal terms. An equivalent route is the common-mask smaller-measure integral (10). It suffices to prove (21) outside ordinary exterior mass $C_{h,\delta}e^{-\gamma R}$ with fixed rate and fixed bound for both heads and signs after their permitted onsets. A uniform estimate in $y$ would be stronger. Separate sign failures may be unioned under the same ordinary exterior law.

By (7), this input would bound the log gain from the exact to the noisy contact. To use it for the partition, also establish a fixed positive lower bound for $A_C$ in this convention, i.e. the affinity of the fully noisy contact. Then $A_\varnothing=A_Ce^{-\mathcal L}$ is bounded below and the ring identity gives $z_1(y)/z_1(y_*)\ge A_\varnothing^2$. Neither missing estimate is supplied by (16) or contradicted by (19). The site, all-label variance, uniform chart induction and continuum gap obligations are separate.
