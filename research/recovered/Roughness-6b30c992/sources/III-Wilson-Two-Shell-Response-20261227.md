# The signed Wilson response through two shells

27 December 2026. Paper proof. The target is (21) of III-Wilson-Local-Divergence-20261227.md, SHA-256 a90fdc62ee2f15fa089f0fd60cc063354f4e5b2efb01e38d501ae819ebaa2852. The earlier short-read estimates are in III-Wilson-Hybrid-Forces-20261227.md, SHA-256 bb73ec1de2565552fb62682d2aa9e0c014423e33f285e482ba2fd15b2d2c5a65.

## Conclusions

Write $\ell=1+\log\beta$. The requested estimate is $\mathcal S=O_\delta(\beta^2\ell^2)$. This paper treats the score **after the final conditional projection**.

* The signed projection is nonzero on a quantitative set of actual exteriors and records. Under ordinary records its integrated squared norm, even after the permitted exponential exterior deletion, is at least $\exp(-C R/\beta^{1/8})$. The proof uses a tangential plaquette sum localized in spatial frequency, a discrete half-space extension at scale $c\beta^{1/8}$ and site reflection positivity. It does not assume a Gaussian limit at growing distance.
* For the prescribed normalized midpoint the lower bound is $\exp(-B-C R/\beta^{1/8})$ with $B$ the oscillation price of a Wilson ring. This distinction matters. The result rules out a fixed exponential contraction uniform in the histories. It does not disprove the requested upper bound.
* A signed spectral measure for the exact two-shell interpolation has at least $cR$ ordered sign changes on the detected configurations. A one-sign spectral estimate for that measure is impossible. A nonzero contribution within $C\beta^{-1/4}$ of eigenvalue one is forced. For an upper bound a much narrower band suffices. The complementary contribution can be made smaller than the budget without an assumed gap.
* Appendix A sharpens the ring comparison to $B=O(J\ell)$. This gives $\mathcal S=O_\delta(\beta J\ell)$, improving the earlier upper order by one logarithm. Appendix B gives a second signed test using all force components on a common random mask, with the true noisy likelihood derivatives.

I do not establish the proposed operator rate or (21). No contact margin, uniform chart induction or mass gap follows.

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

Write
$$
 \mathcal A[Y]=\int_0^1\frac{dt}{1-t}\, E_{T\sim{\rm Ber}(t)^{\otimes C}}Y_T .
$$
We use $\mathcal A$ on integrable arrays vanishing when $T=C$. The target and the auxiliary ordinary test are
$$
 \mathcal S(y)=\tfrac12\mathcal A\left[E_{\rho_y}\sum_{e\notin T}|G_e|^2\right],
 \qquad
 \mathcal S_{\rm ord}(y)=\tfrac12\mathcal A\left[E_{p_y}\sum_{e\notin T}|G_e|^2\right].       \tag{1}
$$
There is no $t$ in the numerator. In particular $\mathcal A[J-|T|]=J$. On record space $\Delta p_y/p_y=E_{P_y}[|F_e|^2-6A_e\cdot x\mid z]$ and likewise for $q$. Integrating $\Delta\sqrt{p_y q}$ proves that (1) is exactly the signed sum of the two lift expectations in (21). No integration by parts on a pinned posterior link enters that identity.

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
This interpolation is formed after integrating the two ends. The physical full-action path gives the same endpoint difference but need not give these intermediate laws.

Let $B$ bound the log cross ratios of the rings used at the contact and at $r_\pm$. All widths exceed $R/16$ eventually. The cited strip paper gives $B\le C J\ell^2$ eventually, using $2\lfloor R/2000\rfloor\ge\beta^{20}$. The ring cross ratio bounds the oscillation of the induced log density ratio on the inside. Integrating a positive multiplier against two such laws bounds the change of its log expectation by the same oscillation. Thus $\operatorname{osc}L_X\le2B$ and $e^{-2B}\le p_y/q\le e^{2B}$ also after the common channel, by conditional averaging. Consequently
$$
 \int_0^1\operatorname{Var}_{\lambda_{s,z}}L_X\,ds
      =\lambda_{1,z}L_X-\lambda_{0,z}L_X\le2B,\qquad
                   p_y/\rho_y=A_y\sqrt{p_y/q}\le e^B .                    \tag{3}
$$
The first identity follows by differentiating the mean. With $K(s,z,T)=\|\operatorname{Cov}_{\lambda_{s,z}}U_T\|_{\rm op}$, (2) gives $\mathcal S\le B\mathcal A[E_{\rho_y}\int K\,ds]$. The proposed sufficient rate for this integral is $O_\delta(\beta^2/J)$.

The following families remove $4[(2a+1)^3+(2a-2)^3]$ links. In each direction take bases with that coordinate $a$, or bases with that coordinate $-a$ and all other coordinates in $[-a+2,a-1]$. The head has a unique incident contact. Gauge rotation there proves the latent Haar factor independent of the other contacts under both endpoints and at fixed remote shells. Its noisy string has the same Haar mixture for both. This removes asymptotically a quarter of the links even in (2). At any vertex, simultaneous gauge variation $x\mapsto e^{u}x$ on outgoing and $x\mapsto xe^{-u}$ on incoming exact links gives the log-ratio derivative
$$
 (E_{P_y}[\cdot\mid z]-E_Q[\cdot\mid z])
 \sum_{\text{incident noisy links}}\partial_u\log K_l .
$$
Indeed change the integrated variables by the same gauge. For one recorded sign $\sigma$, this derivative is $\sigma\partial_u x_i/(2+\sigma x_i)$. The incoming left-frame vector is $-\operatorname{Ad}_x u$. This gives exact transverse constraints at entirely exact vertices and a likelihood term at mixed ones. The response below uses tangential contact links.

## 2. An ordinary Wilson calculation at a growing spatial scale

This part constructs a test of the final projected score. Work on the top facet normal to time 0, using local coordinates $(j,v)\in\mathbb Z\times\mathbb Z^3$ with origin at its center. All estimates in this section use the original periodic $\mathsf W$. We will average over $y$ and charge the midpoint change explicitly. No assumption about roughness under an arbitrary tilted history is made.

Let $D=\lfloor c_0\beta^{1/8}\rfloor$ with $c_0$ a sufficiently small fixed constant, and put $M=D^2$. Use a box of radius $M+5$ at this origin, well inside a flat portion of the facet. Root paths go first along time, then in spatial coordinate order. With $g_v$ the product to the base of a face $p$ (including its time coordinate), put
$$
 \xi_p=\sqrt\beta\,\operatorname{Im}(g_v U_p g_v^{-1}),\qquad
 X(b)=\sum_p b_p\xi_p
$$
for real two-cochains $b$. For a plane cochain at time $j$ the norm of $X(b)$ uses only that slice, since the common initial temporal transport cancels. The cochain argument of $X(\cdot)$ is unrelated to the exterior radius or shell pair.

The [distinct-face moment theorem, lines 440–444](https://github.com/edwinboston1-svg/III/blob/615c4ab5cb2ede9106458465a810b7eafc3e7b18/LEAN/aperanton/Aperanton/LocalExponentialControlOfWilsonPlaquettesAndRetainedCells4D.lean#L440-L444) gives $\mathsf W\exp(\beta D_p/48)\le\exp((8+6\log50)/6)$ for a singleton. Its hypotheses hold since $4\mid N$ and $\beta\le N$ eventually. In all fixed finite $L^p$ norms,
$$
 \|1-U_p\|_p\le C_p/\sqrt\beta,\qquad
 \|1-g_v U_l g_{v'}^{-1}\|_p\le C_p(1+|v|)/\sqrt\beta                      \tag{4}
$$
for $l:v\to v'$. For the latter, commute a last step through the coordinate path to its sorted position. Each adjacent interchange costs one plaquette chord, and there are at most $C(1+|v|)$ interchanges. Norms of indices can be taken in sup distance.

Write $d$ for forward lattice coboundary and $\delta=d^*$ for the counting adjoint in the cochain computations. We need
$$
                     \|(d\xi)_c\|_p\le C_p(1+|c|)/\sqrt\beta               \tag{5}
$$
on elementary three-cubes. Sort a three-step word in reverse order by the two minimal sequences of adjacent swaps, first at positions $1,2,1$ and then at $2,1,2$. The product of successive path ratios on each route is the same initial path times the inverse of the final path. Each ratio is a face or inverse conjugated by its prefix of length at most one. The two routes use the opposite faces in each of the three direction pairs, once each. Subtracting the two product expansions around the identity gives the oriented alternating sum of the six imaginary parts up to a global sign. Products of two or more face errors cost $O_p(\beta^{-1})$ by (4) and Hölder. In the rooted frame each extra prefix conjugation costs $O_p((1+|c|)/\beta)$ by (4) times the face chord. Multiplying by $\sqrt\beta$ gives (5). Here $O_p$ denotes an $L^p$ estimate.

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
Truncate all these coefficients by base to the box of radius $M$. All errors in the identities including first differences at the boundary are $O(D^{-100})$ in $\ell^1$ by choosing $n$ sufficiently large in (7). This holds for the shifted functions. We absorb these errors, with the polynomial factors in $\beta\asymp D^8$ occurring below. From (5) by summing against $\Theta$,
$$
             \|X(da')-X(b')\|_p\le C_p D^2/\sqrt\beta                     \tag{8}
$$
where $b'=B_b$ for $A$ and $b'=b$ for $a_b$.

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

## 3. Wilson integration by parts and the measured test

Let $u$ run through the three unit imaginary basis elements. For a one-cochain $a'$ of (7) define the derivation $D_{a',u}$ on the **original unobserved** Wilson field by
$$
                \dot U_l=\beta^{-1/2} a'_l g_v^{-1}u g_v U_l
                      \quad(l:v\to v').
$$
Write $D_{a',u}^*$ for its adjoint in $\mathsf W$. For $b'$ paired with $a'$ as in (8) and $c$ one of the plane test cochains at $0,D$,
$$
 \begin{aligned}
 D_{a',u}^*1 &=2 X(b')_u +O_p(D^2/\sqrt\beta),\\
 D_{a',u}X(c)&=\langle c,da'\rangle u+O_p(D^{-2}/\sqrt\beta).
 \end{aligned}    \tag{10}
$$
For the first line the reference divergence costs at most $C\sum|a'_l|/\sqrt\beta$ since a coordinate path uses each varied link at most once. Differentiating $\beta D_p$ inserts a generator at the positive tail of each occurrence with its orientation sign. Cycling the face to this insertion gives $2 a'_l$ times the corresponding signed component of $\xi_p$, up to conjugation by at most four rooted links. The conjugation error in norm is at most $C_p |a'_l|(1+|v|)/\sqrt\beta$ by (4). Sum and apply (8). This computes the adjoint with the full Wilson action.

For the second line keep the frames fixed first. Replacing the factors of each transformed face in the first variation by the identity gives exactly $(da')_p u$. The error after rescaling is at most $C_p D^{-3}(1+|v|)/\sqrt\beta$ by (4), (7). Differentiating the root path itself changes the conjugation of $\xi_p$ by at most $C D^{-3}(1+|v|)|\xi_p|/\sqrt\beta$. This follows by summing over its links. The weighted first moment of $|c|$ in position is $O(D)$. Summation proves (10), including the frame derivative.

Put $\epsilon_D=D^4/\sqrt\beta\le c_0^4$. For each such plane function $c$ including $B_b$,
$$
                    \|X(c)\|_p\le C_p D^{-2} .                           \tag{11}
$$
Use $a_c$ and integrate the first line of (10) against $Y^{p-1}$ with $Y=X(c)_u$, $p$ even. From the second line, $\|D_{a_c,u}Y\|_{p/2}\le C_p D^{-4}$. Hence
$$
 2\|Y\|_p^p\le C_p \epsilon_D D^{-2}\|Y\|_p^{p-1}
               +C_p D^{-4}\|Y\|_p^{p-2}.
$$
Solving the quadratic and increasing to an even exponent as needed proves (11). The constants can be taken uniform for small fixed $c_0$ after increasing the onset for truncation. In particular $V=X(b)$ and $V'=X(b_D)$ satisfy
$$
 E_{\mathsf W} V\cdot V'
     =\tfrac32\langle b_D,da_b\rangle+O(\epsilon_D D^{-4})
     \ge c D^{-4}.                                                       \tag{12}
$$
Indeed test $D_{a_b,u}^*1$ against $V'_u$ and sum over $u$. Equations (9)–(11) suffice. The lower bound holds after choosing $c_0$ small enough.

### A measured derivative

Use the derivation $\mathcal D=\sum_u V_u D_{A,u}$ and let $\Psi=\mathcal D^*1$ in $\mathsf W$. The product rule in (10) gives
$$
 \left\|\Psi-\left(2V\cdot X(B_b)-3\langle b,dA\rangle\right)\right\|_2
                  \le C\epsilon_D D^{-4},\qquad
                       \|\Psi\|_2\le C D^{-4}.                           \tag{13}
$$
The term $-3\langle b,dA\rangle$ is essential. The error from pairing $V$ with the first remainder of (10) is controlled by (11) with exponent four. The second remainder costs $C D^{-2}/\sqrt\beta$. Further,
$$
 \begin{aligned}
 E_{\mathsf W}\Psi\,|V'|^2
    &=E_{\mathsf W}\mathcal D |V'|^2\\
    &=2\langle b_D,dA\rangle E_{\mathsf W}V\cdot V'
                         +O(\epsilon_D D^{-8})\ge c D^{-8}.
 \end{aligned}    \tag{14}
$$
For the error use the second line of (10) times the two factors in (11). Both leading coefficients have the same sign by (9).

Take masks for which all contacts in the base box of radius $M+3$ about the chosen facet point are exact. Let $K_0$ be their number of required exact links, $K_0=4(2M+7)^3$. No restriction is imposed on the other contacts. The entire expression in parentheses in (13) is measurable in $z$. The only contact component of $\mathcal D$ is on tangential exact links and has measured coefficients
$$
                    k_l(z)=\beta^{-1/2}A_l g_v^{-1} V g_v .
$$
Indeed every path at time zero stays on the bottom plane, and $A$ has no temporal component. In particular $\sum_{l\in C}|k_l|\le C$ pointwise by (7) and $|V|\le C\sqrt\beta$. The field does not differentiate a noisy likelihood. Define
$$
       \Phi(z)=E_{\mathsf W}[\Psi\mid z]
            =-\operatorname{div} k-k\cdot\nabla\log\mu .                \tag{15}
$$
The derivative on the right is on record space. To verify it, test against a smooth function of the exact coordinates and an arbitrary function of the signs. Integrate by parts before observation, keeping all the noise probabilities inside the integral. Only the displayed measured coefficients act on the test. The signs are unchanged by the variation. Integrate against the record density to obtain (15). This computation does not vary a link inside a fiber on which that link has already been fixed.

By the projection inequality from (13), $\|\Phi-\Psi\|_2\le C\epsilon_D D^{-4}$. Thus (14) and (11) give
$$
 E_{\mathsf W}\Phi |V'|^2\ge cD^{-8},\qquad
 E_{\mathsf W}\Phi=0,\qquad \|\Phi\|_2\le C D^{-4}.                     \tag{16}
$$
Here and below use the channel-augmented law for expressions involving the record. All statements are uniform over the specified masks. There is also $\|\Phi\|_\infty\le C\beta$. The exact record scores in (15) are bounded per link by $12\beta$, and the derivatives of $V$ along an individual contact generator are bounded by $C\sqrt\beta$ since each rooted face path traverses that link a bounded number of times. Sum using the plane $\ell^1$ bound on $A$.

## 4. Transmission to physical distance by reflection

Let $F$ be the conditional average of $D^4\Phi(z)$ over the signs given the full field. It is a function only of the contact, centered in $\mathsf W$, with $\|F\|_2\le C$ and $\|F\|_\infty\le C D^4\beta$. The ordinary record score used in its definition is a deterministic function of that record. In physical coordinates the contact extends from time $-a$ to at most $a+1$. Take the upper plane $a+1$ as the reference time plane. Reflection $\theta_k$ through the plane $a+1+k$ maps every oriented word to its reflected word, using inverses on reversed links. Define
$$
                     C_k=E_{\mathsf W} F\,\theta_k F .
$$
All separations below fit between that plane and its antipodal plane, since $N>8R+8$. Site reflection positivity here follows by holding the spatial links on those two planes. No plaquette crosses a plane without using its vertices. The two open halves are conditionally independent with reflected laws, and the plane weights are positive. This gives a positive semidefinite reflection pairing for arbitrary real functions of the half-lattice including its boundary spatial links.

By Cauchy in this pairing, $C_k\ge0$, $C_0\le C$, and
$$
                          C_k^2\le C_{k-1}C_{k+1}
$$
for the needed positive integers. For the last assertion use the pairing at a fixed plane with the original test placed at distances $k-1,k+1$ from it. Translation invariance gives their cross pairing $C_k$. The scalar $D^4|V'|^2$ uses only spatial links on the plane $a+D$, since the initial time transports cancel in its norm. Its second moment is bounded by (11). Thus (16) and Cauchy in the reflection pairing at exactly this plane give
$$
                              C_{D-1}\ge c>0 .
$$
The uniform bound on $C_0$ and log convexity imply $C_k\ge c'\exp(-C k/D)$ for $k\ge D-1$ in range. Indeed positivity propagates in both directions and the secant slopes of $\log C_k$ increase.

Take $k_R=\lceil (b-a+2)/2\rceil$. Every link in the reflected test has base beyond $b$, even allowing for reversals of temporal links. Put $h_T(y)=\theta_{k_R}F$. The functions $F,h_T$ are specified by genuine finite Haar integrals. The test is independent of the tilted source, for both signs and head choices. We have
$$
 E_{\mathsf W}\Phi(z)\,h_T(y)\ge cD^{-4}\exp(-C R/D),
 \qquad |h_T|\le C D^4\beta .                                          \tag{17}
$$
No assumption on transfer eigenvalues or on a limiting harmonic mode was used.

## 5. Final projection and concrete boundary tests

Let $g_y=\nabla\log p_y$, $g_\mu=\nabla\log\mu$, $g_Q=\nabla\log q$ in the exact coordinates. Differentiating the ordinary exterior mixture gives $g_\mu=E_{\mathsf W}[g_y\mid z]$. By (15) and integration against the **normalized** $p_y$,
$$
 E_{p_y}\Phi=E_{p_y}\big[k\cdot(g_y-g_\mu)\big].
$$
Consequently for every bounded exterior function $h$,
$$
 \boxed{\quad E_{\mathsf W}\Phi h=
 E_{\mathsf W}\!\left[(k\cdot G(y,z))
             \left(h-E_{\mathsf W}[h\mid z]\right)\right].\quad}          \tag{18}
$$
Indeed $g_Q$ is a fixed function of $z$ for the chosen maximizer and cancels against the conditional centering. This subtraction would be incorrect for a competing exterior selected afresh as a function of $y$. Equation (18) tests the actual final gradient in (2). It uses neither a sample force difference nor its conditional variance before final projection.

Let $\mathcal Y$ be any retained set with $\mathfrak m(\mathcal Y^c)\le C_{h,\delta}e^{-\gamma R}$, $\gamma>0$ fixed. For (17), restricting the right side of (18) costs at most $C D^4\beta^2\mathfrak m(\mathcal Y^c)$ by the deterministic bounds. This is negligible compared with (17). Since $\sum|k_l|\le C$ and $\|h_T\|_2\le C$, Cauchy gives
$$
 \int_{\mathcal Y}\mathfrak m(dy)\ E_{p_y}\sum_{l\in{\rm patch}}|G_l(y,z)|^2
                    \ge c D^{-8}\exp(-C R/D).                           \tag{19}
$$
The patch is the fixed local contact region of §3. The score in (19) includes **all** the completions and later evidence of the original record. This statement also holds simultaneously as four separate inequalities on the intersection of the four permitted exterior events. It makes no assertion that a large value for one head must occur at the same exterior as for another.

The contribution of the allowed masks at each $t$ is exactly $(1-t)^{K_0}$. Thus the integration weight is $1/K_0$, not the fraction of all masks of a given cardinality. Apply (3) before integrating and absorb the powers of $D$ into the exponential to get, eventually,
$$
 \boxed{\quad
 \int_{\mathcal Y}\mathcal S_{\rm ord}\,d\mathfrak m\ge e^{-C R/\beta^{1/8}},
 \qquad
 \int_{\mathcal Y}\mathcal S\,d\mathfrak m\ge e^{-B-C R/\beta^{1/8}} .\quad}           \tag{20}
$$
Equivalently these rule out a fixed $O(e^{-cR})$ bound on the final score squared **under ordinary records**, even after permitted deletion. The midpoint cost cannot be removed by this disintegration. In particular (20) is compatible with the requested upper rate.

Here are two explicit ways to use the test on boundaries.

1. For any mask in the stated family, including the all-exact mask, compute $h_T$ by spatial reflection of (15), averaging only its signs. Its positive and negative parts on the held side give a signed pair of exterior trials. In particular the extrema over all $y$ of the continuous Wilson integral $y\mapsto E_{p_y}\Phi$ have opposite signs or one is zero since its ordinary mean is zero. Their separation is at least $cD^{-4}e^{-CR/D}$ by (17) and $\|h_T\|_1\le C$. The same lower order for the separation holds after exterior deletion by the sup bounds and subtracting the retained mean. These are tests specified by explicit integrals, not a claim that the identity field maximizes that integral.
2. Put $B_T(y)=E_{p_y}\sum_{\rm patch}|G_l|^2$. On $\mathcal Y$ it exceeds $\exp(-C'R/D)$ on exterior mass at least $\exp(-C'R/D)$ by (19) and $B_T\le576\beta^2K_0$, increasing $C'$ if needed. The same threshold argument applies to actual pairs $(y,z)$ under the ordinary law. Thus one cannot hide the detected records in a set of mass $O(e^{-\gamma R})$. Their midpoint mass integrated over $y$ is at least $e^{-B-C'R/D}$. This is the full loss incurred here. No lower bound of polynomial size is inferred.

### A common deterministic test near identity for all four comparisons

Here is a constructive finite family of Wilson boundaries. It addresses the possibility that normalizing the two sides could annihilate every signed response even on an open set of very clean held data. Use the exact mask $T=\varnothing$ in this paragraph. For each sufficiently late level there is a **single** assignment with every held link within chord $\beta^{-1/2}$ of one such that for each of the four prescribed maximizers,
$$
                \mathcal S_i(y)\ \ge\ \exp(-C\beta J\ell).                \tag{21a}
$$
The subscript $i$ enumerates the four comparisons. Constants in this statement do not depend on which maximizer is chosen in each. Here (21a) numbers this paper's boundary test. The upper target called Eq. (21) in the question is (1) with upper order $\beta^2\ell^2$.

Take $h=h_T$ of (17), and for a real scalar $d_0$ let
$$
 Z_i(y;d_0)=E_{p_y}\big[(k\cdot G_i(y,z))
                          (d_0-E_{\mathsf W}[h\mid z])\big].
$$
Equation (18) shows that for each $i$ there is a boundary $y_i$ with $|Z_i(y_i;h(y_i))|\ge cD^{-4}e^{-CR/D}$. Only held links entering a crossing face affect this integral once $d_0=h(y_i)$ is frozen. Set all other links to one. Take shortest imaginary logarithms $u_{i,l}$ of the chosen values on these $O(J)$ links. Consider
$$
          y_l(t)=\prod_{i=1}^4 \exp(t_i u_{i,l})
$$
in the displayed order and keep the rest identity. The four coordinate unit vectors $e_i$ realize the original tests with their fixed $d_0$.

To quantify continuation, write $W(t)$ for the ordinary interior partition after dividing out all held-only factors and normalizing it to one at $t=0$. For real $t$, define $f_i(t)=W(t)Z_i(y(t);h(y_i))$. This has an entire extension in four complex variables with
$$
 \sup_{|t_j|\le 30}|f_i(t)|\le e^{C\beta J},\qquad
 |f_i(e_i)|\ge e^{-C\beta J}.                                          \tag{22}
$$
Indeed $p_y G_i=\nabla p_y-p_y\nabla\log q_i$ on these exact record coordinates. Multiplication by $W$ removes the only $y$-dependent denominator. The $q_i$ and $h(y_i)$ remain fixed. Each crossing weight uses a quaternion product with inverse extended by reversing the word and negating the logarithms. The real component is extended as the scalar coefficient of a complex quaternion. On the indicated polydisc each factor is bounded by an absolute constant, since $|u_{i,l}|\le\pi$. There are $O(J)$ such faces, and the remaining integrand is dominated by the ordinary reference integral times $e^{C\beta J}$ including bounded polynomial factors. On the real axes $e^{-C\beta J}\le W(t)\le e^{C\beta J}$. This proves (22) without treating a log of a complex partition as analytic.

Set $\epsilon=(16\pi\sqrt\beta)^{-1}$. In $[0,\epsilon]^4$ the set where $|f_i|<\exp(-C_2\beta J\ell)$ has relative volume less than $1/8$ for $C_2$ sufficiently large. Otherwise polar coordinates about $e_i$ give a ray meeting this set in radial length $m_0\ge c\epsilon^4$ within $[0,3]$, since the radial Jacobian is bounded above there. On this ray choose $d+1$ increasing points in the bad set separated by at least $m_0/(3d+3)$, using quantiles or greedy deletion. Interpolate at zero in the radial coordinate. The sum of absolute Lagrange coefficients is at most $(C/m_0)^d$ by the separation, the factorial product in the denominators, and $\sum_j1/(j!(d-j)!)=2^d/d!$. The contour remainder on $|\zeta|=15$ is at most $e^{C\beta J}4^{-d-1}$ since each node has magnitude at most three. Take $d=\lceil C_3\beta J\rceil$ first to make this less than half the lower bound in (22). Then $C_2$ large makes the interpolating polynomial smaller than the other half, a contradiction.

The four good subsets therefore intersect. Their boundaries have chord distance at most $4\pi\epsilon\le1/(4\sqrt\beta)$ linkwise. Cauchy in $p_y$ bounds $|Z_i|^2$ by $C D^8\beta^2 E_{p_y}\sum |G_i|^2$. Use (3) and the all-exact mask weight $1/J$ in (1) to obtain (21a). This proof can be turned into a finite test **without knowing** the directions $u_{i,l}$. On each crossing link take exponentials of imaginary vectors on the cubic grid of mesh $e^{-R^4}$ inside the ball of radius $1/(2\sqrt\beta)$, and set all other exterior links to one. Maximize the minimum of the four exact-mask midpoint energies on this finite grid. To check rounding, varying all crossing links by at most $\eta$ costs $C\beta J\eta$ in the log density before and after normalization, by telescoping the crossing words. At fixed contact this also bounds the log change of posterior weights. Since the force itself misses the exterior, its mean changes by $O(\beta^2 J\eta)$ per link for $\beta J\eta\le1$. Normalizing the midpoint costs the same order in log density as the input. Thus the error of an exact-mask energy is bounded by $C\beta^3 J^2\eta$, negligible here because $\beta J\ell=o(R^4)$. Rounding preserves the lower order with a changed constant.

This test specifies a finite, very large family and a selection rule. It is an existence proof, with no numerical maximizer claimed. It makes no inference about the ordinary probability of that clean grid. In the other direction, any held boundary obtained from identity by a vertex gauge supported strictly away from the contact gives **exactly the same** record density as identity, by the corresponding change of integrated variables. Merely changing exterior frames cannot give this separation. At a fully central exact contact (each value $\pm1$), a simultaneous conjugation at all incident vertices fixes the argument and rotates the three-component gradient at every tail. Consequently both endpoint scores vanish there for every exterior. This last pointwise zero has no positive Haar record mass.

## 6. Signed spectral restriction in the actual strip

This section adapts the alternating-conditional-expectation idea of III-Wilson-Divergence-and-Radial-Updates-20261227-DS642.md to the two-shell experiment. The spectral measure depends on the exact conditional law. It is distinct from the physical time transfer used in §4.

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
On the ordinary records in §5 where $|G|\ge e^{-C R/D}$, take $\tau=C_4/D^2$. For $C_4$ sufficiently large the contribution at $\lambda\le1-\tau$ in (23) is less than $|G|/2$ for late levels. Indeed $m\asymp R$ and the prefactor (24) is polynomial in $R$. Therefore the signed integral of $p_m$ on $(1-C_4/D^2,1)$ has norm at least $|G|/2$. This proves a quantitative obstruction to eliminating all the slow spectral contribution by a uniform contraction. Its width is $O(\beta^{-1/4})$.

For the upper problem instead take $\tau=(\log(2J)/(2m))^2=O((\log R/R)^2)$. The fast part has norm at most $|\nu|([0,1])/J$ and thus squared cost under $\mathcal A E_{\rho_y}$ at most $288\beta^2 B/J$ by the **exact** mask normalization. For the operator test take any unit vector $v$ and pair against arbitrary centered tests of $X$ at fixed $s$. The power identity before integrating in $s$ gives
$$
 E_s[A_s v\mid X]=E_s[p_m(K_s)P A_s v\mid X].
$$
Consequently with $E_{\rm slow}=E_s^K((1-\tau,1])$,
$$
 K(s,z,T)\le
 \| E_{\rm slow} P A_s\|_{\rm op}^2+
                          144\beta^2(J-|T|)/J^2 .                       \tag{25}
$$
Indeed take the Hilbert norm before conditional expectation and split orthogonally. The last term integrates to at most $144\beta^2/J$. The same pre-projection estimate on the first term may be stronger than necessary. No operator bound on the near-one term has been inserted.

For the signed problem an equivalent missing estimate, up to constants at the requested order, is
$$
 \mathcal A E_{\rho_y}\left|
       \int_{(1-\tau,1]}p_m(\lambda)\nu(d\lambda)\right|^2
                 \le C_\delta\beta^2\ell^2 .                            \tag{26}
$$
Indeed (23), the fast estimate and the triangle inequality in the integrated Hilbert norm work both ways. The square in (26) is after the path integral and both boundary terms. The forced band above is much wider than this remaining band.

### An alternative signed test at scale $R^{-2}$

Define $B(q)=\|\nu([1-q,1])\|_{L^2(\mathcal A\rho_y)}$, using the Euclidean norm of the vector in each mask. A sufficient condition is
$$
                B(q)\le C\beta\ell(1+Jq^{3/2}),\qquad 0\le q\le1 .      \tag{27}
$$
This need only be checked for a signed cumulative pairing. Choose even $d\asymp m$ with $3(d-1)\le m$ and take
$$
 p(1-u^2)=\left(\frac{\sin(d\arcsin u)}{du}\right)^6 .
$$
It is a polynomial of degree $3(d-1)$ in $1-u^2$ by the Chebyshev second-kind identity, and $p(0)=0$, $p(1)=1$. Fubini in (23) gives $G=\int_0^1 p'(1-q)\nu([1-q,1])\,dq$. To bound its variation, put $F(u)=\sin(d\arcsin u)/(du)$. On $[0,1/d]$ this is positive decreasing by monotonicity of $x\cot x$ up to $\pi$. On the rest $|F|\le1/(du)$ and $|F'|\le2/(u\sqrt{1-u^2})$. Thus $\int |p'|\le C$ and $\int_0^1 |p'(1-q)|q^{3/2}\,dq\le C d^{-3}$, integrating first up to $1/d$ in $u$, then to $1/2$, and finally to one. Minkowski and $J=O(d^3)$ prove the sufficiency. The elementary estimate (24) only gives $B(q)\le12\beta\sqrt{2BJ}$ independently of $q$. This identifies the scale dependence still needed.

## 7. Quantitative upper bound under the correct lifted laws

For each $s$ define the pre-record strip law $D_s$ by multiplying the ordinary strip at $y_*$ by $b_-^{1-s}b_+^s$ and dividing by its own expectation of that product. The lift of $\lambda_{s,z}$ in §6 is exactly $D_s(\cdot\mid z)$. Denote its record density by $p_s$ in this section. The two factors each have log oscillation at most $B$. Hence the log density ratio of the normalized pre-record law to the ordinary reference is bounded in absolute value by $B$. This also holds after the common channel. The midpoint is the normalized geometric mean of the two endpoint record densities. Thus $|\log(\rho_y/p_s)|\le 3B$ by comparison to the same reference record. Write $R_{T,s}=\rho_y(dz)D_s(dU\mid z)$. Its entropy relative to $D_s$ with the channel appended is the record entropy, at most $3B$.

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
All three input log densities have chord slope at most $12\beta$, by mixing the bare row against a positive measure independent of $x$. From Appendix B (N2), $A/A'=1-o(1)$ uniformly. Conditional on any latent $x$, with probability at least $11/12$ the ambient gradient of $\log K_u(x)$ has norm at most $4\sqrt n$. Its mean is zero and the second moment is $\sum_i n/(4-x_i^2)\le4n/3$. The ambient Hessian on the ball is between $-nI$ and $-nI/9$. For $d=|x'-x|$, on this event,
$$
 -4\sqrt n\,d-nd^2/2\le \log(K_u(x')/K_u(x))
                               \le4\sqrt n\,d-nd^2/18 .
$$
For each of the three densities $p'/(p K_u(x))$ and its analogues lie between $c n^{-3/2}$ and $C n^{-3/2}$. Integrate on the cap $d\le1/\sqrt n$ for the lower bound and use the radial density at most $C d^2$ with the extra $12\beta d$ in the exponent for the upper. Thus the lift ratio is bounded below there. Averaging over the fresh string bounds the old expectation of any nonnegative old completion cost by a constant times its new expectation with the old $x$ taken from the latent field.

For each $e$, $\mathcal A[1_{e\notin T}Y_{e,T}]=\int_0^1dt\,E_T Y_{e,T\setminus\{e\}}$. Use the comparison just proved for $|F_e|^2$ and then (28). For the operator use the trace bound and conditional Jensen, and for the endpoint difference use the two endpoint means. This proves
$$
 \mathcal A\!\left[E_{\rho_y}\int_0^1 K(s,z,T)\,ds\right]\le C\beta(B+J),
 \qquad
 \mathcal S(y)\le C\beta(B+J)\le C'\beta J\ell .                         \tag{29}
$$
The last step uses Appendix A. For the signed upper bound the loss of cancellation in this step is explicit. The proof does not multiply the first estimate by $B$ to obtain the second. At the proposed operator rate $O_\delta(\beta^2/J)$ the bound in §1 would suffice. With Appendix A even $O_\delta(\beta^2\ell/J)$ suffices. Neither rate follows from (29). The signed alternative (26) avoids requiring small variance in all directions.

## 8. Restrictions, comparisons and status

* Exterior charge tests with bases from $R+1$ through $2R-1$ are already decided at the held exterior. They do not alter the interior law there. They do not change the stipulated uncut maximizer. The ordinary test (17)–(20) allows any exterior deletion of the stated rate. The deterministic near-identity test by itself gives no assertion about retained mass.
* If a restriction moves with the filling, write $\tau_D(z)$ for its endpoint conditional retention before imposing it. The new record density at endpoint $D$ is $p_D(z)\tau_D(z)/E_D\tau_D$. Recompute $\rho$, both lifts and every central integral. Where differentiable the change to the exact score is $\nabla\log\tau_P-\nabla\log\tau_Q$. On a moving indicator one must account for boundary flux in the weak derivative. A cut crossing the central strip can change its common kernel or parity independence. A cut touching a varied link changes (10) or (15) unless its effect is included. A small deleted probability alone does not control any of these derivatives. No use is made of an unproved extension to simultaneous moving clean-star restrictions.
* A further recorded layer, including a normalized 192-path row, would insert its likelihood and normalizer derivatives. The short-read experiment here is the one specified in §1. No fixed-depth result for such a layer is extrapolated. The [mixed projected score](https://github.com/edwinboston1-svg/III/blob/84e48a50134b597d92572511f0bce8e3d4904718/LEAN/aperanton/SphericalTransportAndTheProjectedWilsonScore4D.md), [signed site estimate](https://github.com/edwinboston1-svg/III/blob/b5e59ea47f850384e00a822140ffb6212e4a43f4/LEAN/aperanton/TwoIntegrationsByPartsForTheWilsonElectricMagneticSite4D.md) and [two-head entropy calculation](https://github.com/edwinboston1-svg/III/blob/facdf2d5f8eeaf9151b2e45089dbad528d53274e/LEAN/aperanton/EntropyOfTheTwoGrowingWilsonHeadsBeforeAndAfterProjection4D.md) use different observables or interpolations. The normalized quotient (2) is needed before one can square here.
* The source check was against III main through [f527b2be90](https://github.com/edwinboston1-svg/III/commit/f527b2be90d62fd254f1927b03c4af5c426dd7eb). The proofs below extend the cited paper arguments. No Lean build or formal verification of these new estimates is claimed. Auxiliary arithmetic checks covered finite mask weights, the spatial multiplier identities at selected frequencies, and scale choices. They are not numerical evaluations of a Wilson partition function.

The remaining factor in the upper estimate (29) relative to the target is of order $J/(\beta\ell)$, with $J\asymp R^3$ and $\beta\asymp\log R$. The lower bound (20) concerns the final score, yet its magnitude is consistent with a bounded contact price. A separate lower bound on fully noisy affinity would still be needed for a fixed exact contact price by the earlier short-read comparison.

## Appendix A. A logarithmic cost for the Wilson ring

**Theorem (paper).** In the notation of [Contact entropies from Wilson strips in an annulus](https://github.com/edwinboston1-svg/III/blob/34af929792045badd73e408e0a35fc22c7490bbe/LEAN/aperanton/ContactEntropiesFromWilsonStripsInAnAnnulus4D.md), abbreviated IR, retain precisely its annuli, full-trace weight, link-base convention and partition integrals. For $\beta$ sufficiently large and $m=2\lfloor R/2000\rfloor\ge\beta^{20}$ we have
$$
 \left|\log\frac{\Xi_{r,s}(x,y)\Xi_{r,s}(x',y')}
 {\Xi_{r,s}(x,y')\Xi_{r,s}(x',y)}\right|\le C R^3\ell,\qquad
 \ell=1+\log\beta .                                                     \tag{A1}
$$
This replaces the squared logarithm of IR (13). The proof uses IR's transfer and cut ideas. The improvement comes from controlling the gauge error in fourth mean across frequency bands, interpolating with variable scale ratios, and stabilizing the final normalization by independent Gaussian seeds on the nested grids. Constants denoted by $C$ are absolute and may change. We use $R/2\le r<s\le9R/10$, $s-r\ge R/16$, $N>8R+8$.

### A. Rectangular input

Use the central integer cuts of IR §3, in $[r+(s-r)/4,s-(s-r)/4]$. Work in the centered lift. Fix the test region of vertices with radii between those two extremes enlarged by four. Its size is between $cR^4$ and $CR^4$. Allow all the rectangles below in this region enlarged by $1000\sqrt\beta$ in sup distance, with any axis pair, orientation and starting corner. This fits in the free annulus with room for a cube of side $m$ by the size assumption. Under **each** normalized ring law with fixed ends, for fixed rectangular sides $1\le u,v\le L\le\sqrt\beta$ and $p=4,8,12$,
$$
 R^{-4} E\sum_{\text{placements}} |1-U_{u,v}|^p
 \le C\left[\frac L{\sqrt\beta}
                    \left(1+\frac{L\ell}{\sqrt\beta}\right)\right]^p .   \tag{A2}
$$
A degenerate rectangle has zero error. Only a sum over placements is claimed.

For details, use $m$-vertex cubes on the grid of step $m/2$ as in IR §3. Every such rectangle is contained in some cube, and $O(1)$ cubes suffice, by rounding coordinate minima down to this grid. Hold the exterior of the internal links of one cube. Dropping the crossing faces costs at most $768\beta m^3$ in log density, since each such face touches a boundary vertex. In open time gauge the spatial link vectors $X_j$ have partition $\langle M,T^{m-1}M\rangle$ with
$$
 M(X)=e^{-\beta Q_{\rm sp}(X)/2},\qquad
 T(X,Y)=M(X)e^{-\beta|X-Y|^2}M(Y),
$$
where $Q_{\rm sp}$ is the sum of spatial square deficits $|1-U_p|^2$. Time links are gauged to one by fixing them first, then multiplying the spatial Haar variables on both sides. The positive semidefinite transfer factors as $A_0A_0^*$ with
$A_0(X,w)=(4\beta/\pi)^{d/4} M(X)e^{-2\beta|X-w|^2}$, $w\in\mathbb R^d$ in the ambient quaternion coordinates. The kernel is between $e^{-24\beta m^3}$ and one. A nonnegative top unit eigenfunction has minimum at least $e^{-24\beta m^3}$ by the ratio of kernel bounds and the eigen-equation. This gives the open partition lower bound $e^{-60\beta m^3}\|T\|^{m-1}$ since $M\ge e^{-6\beta m^3}$. Inserting the two multipliers $\exp(\pm\xi\cdot(X-w))$ in the two Gaussian factors proves $\|e^{\xi\cdot(X-Y)}T(X,Y)\|\le e^{|\xi|^2/(4\beta)}\|T\|$ by completing squares and operator Cauchy. Therefore for any marked interval-edge pairs on time intervals of a fixed length $h$ with disjoint interiors (many edges may share one interval),
$$
 E_{\rm open}\exp\!\left(\frac{\beta}{2h}
 \sum_{\rm marked}|X_{j+h,e}-X_{j,e}|^2\right)
 \le e^{60\beta m^3}2^{2\#\{\mathrm{marked}\}}.                                 \tag{A3}
$$
Indeed insert independent centered Gaussians with variance $\beta/h$ in their four coordinates for each marked pair, telescope over $h$ transfers, and average. This also applies with the axes interchanged because the squared differences are closed-strip deficits.

For spatial paths of length $u$ and temporal height $v$, set $\lambda=\sqrt\beta/L$. In one slice take $n$ marked straight spatial paths in one direction with starts congruent modulo $u$ along that axis. They have disjoint edges. Let $f$ sum arbitrary signed real coordinates of their products. The transfer estimate needed here is
$$
 \| e^{\lambda f}T e^{-\lambda f}\|
 \le \|T\|\exp\!\left(C\beta m^2+C n u(\lambda^2+\lambda\ell)/\beta\right).   \tag{A4}
$$
Here is the extension of IR §8 to these parameters. Replace each link by $g(w)=2w/(1+|w|^2)$ to obtain $F(w)$ in the Gaussian integral. The two factors are $A_0(X,w)e^{\pm\lambda(f(X)-F(w))}$. In each diagonal product the conditional $w_e$ are independent Gaussians of mean $(X_e+Y_e)/2$ and covariance $I/(8\beta)$. The centered exponential in $F$ costs $\exp(C n u\lambda^2/\beta)$, since $|g|\le1$ and each one-variable conditional average is 2-Lipschitz. In detail, center each martingale increment by an independent copy and use Jensen and symmetry. The moment of order $2j$ of the difference norm of two such Gaussians is $(j+1)!/(2\beta)^j$, and $(j+1)!j!\le(2j)!$ bounds the resulting cosh series. Iterate over the $nu$ variables.

For the bias bisect each path recursively to singletons, using lengths differing by at most one. On interval $I$ write $m_I=(X_I+Y_I)/2$ for the mean of the ordered products and $\Delta_I=|X_I-Y_I|^2$. At a leaf $|E g(w)-m_I|\le C/\beta+\Delta_I/4$ by Taylor's formula and bounded second derivatives. At a split $I,J$, $m_I m_J-m_{I\cup J}=-(X_I-Y_I)(X_J-Y_J)/4$ with the factors in order. Independence at the leaves and telescoping through factors of norm at most one bound both diagonal kernels by
$$
 e^{C n u(\lambda^2+\lambda)/\beta} G(X,Y),\qquad
 G=T\exp(C_1\lambda\sum_{\rm paths,I}\Delta_I).
$$
The symmetric nonnegative kernel $G$ controls the operator norm by testing absolute values. Bound $\|G\|^m$ by $\operatorname{Tr}G^m$ for even $m$. Drop one transfer in the latter integral using $T\le1$, paying at most $8C_1\lambda n u$ in the exponent for the omitted tree terms. Reinstate both open endpoint multipliers for $12\beta m^3$. The open partition is at most $\|T\|^{m-1}$, and $\|T\|\ge e^{-24\beta m^3}$. For each tree interval $I$ use (A3) with axes exchanged on its translates over all paths and times. Their transverse unit edges are distinct and the longitudinal intervals have disjoint interiors or coincide. There are $n(m-1)$ pairs. Hölder weights $2C_1\lambda |I|/\beta$ sum to at most $C\lambda u\ell/\beta\le C\ell/\sqrt\beta<1$, with unused weight on one. The log cost after taking the $m$th root is at most
$$
 C\beta m^2 + C\lambda n u/m
        + C(\lambda u\ell/\beta)(\beta m^2+n).
$$
This proves (A4) using the two diagonal products and $m\ge\beta$.

Separate starts modulo $u$ in the spatial direction and modulo $v$ in time. In one class choose any collection of $n_{\rm tot}$ rectangles and any signed coordinate of the difference of the two time-gauged products on each. If $D$ is their sum, (A4) telescoped over each occupied interval of $v$ transfers, the open partition lower bound and the conditional density comparison give
$$
 E e^{\lambda D}\le
 \exp\{C\beta m^3+C_2 n_{\rm tot}(1+L\ell/\sqrt\beta)\}.
$$
The density comparison also holds after the gauge map. For $d_i=|1-U_{{\rm rect},i}|$ a signed difference coordinate is at least $d_i/2$. Sum exponentials over selections of rectangles and the eight signs and coordinates, charging $A+t$ per rectangle with $A=C_2(1+L\ell/\sqrt\beta)$, $t\ge0$. Taking log and using Jensen then adding the $uv$ classes gives
$$
 E\sum_i(\lambda d_i/2-A-t)_+\le Cuv\beta m^3+8m^4e^{-t}.
$$
Multiply by $p(p-1)t^{p-2}$ and integrate through $\lambda$, since $\lambda d_i/2\le\lambda$. After division by $m^4\lambda^p$, the boundary error is $O(uv\beta/(m\lambda))=O(\beta^{-18})$. This proves (A2) for the cube and hence for the ring. The estimate is uniform in both held ends.

Below, spatial $L^p$ means averaging the field in that ring, the starting vertex uniformly in the test region, and all indicated extra random choices except the final Gaussian arrays. A rectangle of a given shape with starting vertex translated by a fixed vector from the sampled vertex obeys (A2) in this norm. The same is true for random shapes and translations if their relative data are independent of the field and sampled vertex, by conditioning. The grid offsets below are always uniform in their periods, so the relative random data seen from a sampled vertex have that independence. No spatial invariance of the held-end law is required.

### B. Deterministic fourth-mean Hodge estimate on a grid

Let $A$ be a real edge cochain on a grid cube of side $4B$ steps, $B\ge2$ a power of two. Reflect in every axis to a periodic grid of side $8B$, reversing the cochain sign on a reversed edge. Concretely fold coordinate $t$ to $\min(t,8B-t)$ for $0\le t\le8B$. The extended cochain has zero mean in each component, by cancellation in that axis. Use normalized counting norms. Choose the mean-zero least-squares potential $\phi$ with $A-d\phi$ divergence free, $d$ the forward difference. For any power-of-two $q$ let $C_{q,ij}$ denote the additive circulation of $A$ on the $q$ by $q$ square of directions $i,j$ at each grid point. Then
$$
 \|A-d\phi\|_4
   \le C\left(\sum_{q\ {\rm dyadic}\le 4B}
             q^{-2}\sum_{i<j}\|C_{q,ij}\|_4^2\right)^{1/2}.              \tag{A5}
$$
This also holds for imaginary quaternion cochains componentwise.

Indeed with Fourier variables $\xi$ modulo $2\pi$ use $d_i=e^{i\xi_i}-1$ and $S_q(t)=\sum_{a=0}^{q-1}e^{iat}$. Circulation has symbol
$S_q(\xi_i)S_q(\xi_j)(d_i\widehat A_j-d_j\widehat A_i)$.
Use a smooth dyadic annular partition about zero, with a high-frequency remainder away from zero. For instance subtract consecutive dilations of a smooth cutoff equal to one for $|\xi|\le1/2$ and zero for $|\xi|\ge1$, and take one minus the original cutoff. At annulus $|\xi|\asymp2^{-j}$ choose dyadic $q\asymp 2^j$ with $q|\xi|\le1$ there, using $q=1$ for the high remainder. Nonempty bands on the finite grid require only $q\le4B$, each used $O(1)$ times. For a band cutoff $\chi$ the $j'$ component of the projected band is the sum over $i$ of the circulation multipliers
$$
 \frac{\chi(\xi)\overline d_i}
      {|d|^2 S_q(\xi_i) S_q(\xi_{j'})}
$$
applied to $C_{q,ij'}$. The multiplier vanishes off its band. Its derivatives of order $a\le6$ are bounded by $C_a q^{a-1}$ since $|S_q|\ge c q$ there and $|d|\asymp1/q$. Its continuous torus Fourier coefficients are bounded by $Cq^{-5}(1+|x|/q)^{-6}$ by the support size and six integrations by parts in a largest coordinate. Hence the convolution has $\ell^1$ norm at most $C/q$, also on the finite grid by periodization.

To sum bands, for one real component write $f_j$ for the bands, $W=\max_k\|\sum_{j\ge k}f_j\|_4$ and $Q^2=\sum_j\|f_j\|_4^2$. Expand the square of any tail. Pairs less than a fixed $N_0$ bands apart cost $C Q^2$ in $L^2$ by triangle and Hölder. The other products are twice the sum of $f_j\sum_{i\ge j+N_0}f_i$ over $j$ in the tail. For fixed sufficiently large $N_0$ these products have Fourier support in enlarged annuli with bounded overlap, by the triangle inequality for distance to zero modulo $2\pi$. Plancherel and Hölder bound the $L^2$ norm of the sum by $C Q W$. Thus $W^2\le C(Q^2+QW)$, proving (A5). The term at frequency zero vanishes. The deterministic bound
$\|\phi\|_\infty\le C B^3\|A\|_\infty$
also follows from the $L^2$ Fourier bound with smallest nonzero $|d|\ge c/B$, then counting the grid points.

### C. A local gauge with fourth-mean control

Use a subgrid of spacing $l$ with links the actual straight words of length $l$, and set $\delta_l=l/\sqrt\beta$. In this step suppose
$$
 B= M^{12},\qquad M=2^k\ge2,\qquad
 4B l\le\sqrt\beta/\ell,\qquad B^{12}\delta_l\le1 .                     \tag{A6}
$$
In a cube of $4B$ grid steps, tree-gauge the field by the coordinate-ordered paths from its lower corner. Write $P_e$ for its tree-gauged links. Commuting steps in the two paths plus one edge costs at most $CB^2$ elementary grid squares per link. Thus $a=\max_e|1-P_e|$ has spatial $L^p$ norm at most $CB^3\delta_l$ for $p=8,12$. Indeed the $L^p$ norm of the maximum of $O(B^4)$ elementary square chords is at most $CB^{4/p}\delta_l$ by (A2). The bound is for a cube placed at any fixed admissible shift from the sampled vertex, or for independent relative shifts as above.

Put $A_e=\operatorname{Im}P_e$ on this cube and use (A5). A reflected square of the additive cochain folds to the oriented boundary of an axis rectangle of sides at most $q$ in the cube, possibly degenerate. Each straight side after reflection reduces by inverse cancellations, and the two opposite reduced sides have matching extents. In a product of $n$ unit quaternions each within $a$ of identity, subtracting the sum of imaginary parts from the imaginary part of the product costs at most $C n^2a^2$, by telescoping and bounding each initial partial product's distance by the sum of distances. Thus at every position on the reflected grid the spatial $L^4$ norm of the circulation is at most
$$
 C q\delta_l+C B^8\delta_l^2.
$$
The first term uses (A2) on the folded rectangle, and the second uses $q\le4B$ and the bound on $\|a\|_8$. Apply (A5) inside each cube and then Minkowski in the square sum of norms to obtain a combined spatial and normalized cube $L^4$ bound $C\sqrt{k}\delta_l+C B^8\delta_l^2$ on $A-d\phi$.

After the tree gauge take the further vertex rotations $e^{-\phi(v)}$ in the convention $U_{xy}\mapsto g_x^{-1}U_{xy}g_y$. The resulting link is $e^{\phi(x)}P_{xy}e^{-\phi(y)}$. Its difference from $1+A_{xy}-(d\phi)_{xy}$ is bounded by $C B^6 a^2$ by the deterministic bound on $\phi$, Taylor's inequality for imaginary exponentials, and $1-\operatorname{Re}P_e=|1-P_e|^2/2$. The Taylor estimate holds globally by telescoping first differences through unit factors. Write $g_v$ for the combined rotations in original coordinates. The normalized cube and spatial $L^4$ norm of $|g_x-U_{xy}g_y|$ is at most
$$
 C\sqrt k\,\delta_l+C B^{12}\delta_l^2\le C'\sqrt k\,\delta_l.          \tag{A7}
$$
Restriction to original cube edges from the reflected torus costs an absolute factor. At any specified position in the cube the spatial $L^{12}$ norm is at most $CB^6\delta_l$, directly by the linear bound $a+2\|\phi\|_\infty$.

To use (A7) at individual sites, partition the $l$-grid into half-open patches of $B$ steps with an independent uniform offset modulo $B$ in each axis. Give each patch its own containing gauge cube of side $4B$. Its lower corner is the patch lower corner minus $B$ and minus an independent uniform integer from $0$ through $B-1$ in each axis. The padding contains all sites within $B$ steps of the patch. After holding the patch offset relative to a sampled site and any selected edge in this padding (chosen independently of the extra cube shifts), (A7) holds for that edge in spatial fourth mean including the extra shifts. To see this, vary the cube shift. The edge occupies $B^4$ distinct possible positions in the cube. For each position sum over the sampled vertices first, reindexing them by the gauge cube origins. All these translates lie in the enlarged domain. By positivity one may enlarge each sum to the same admissible set of origins in that enlargement. Bound the resulting sum over positions by the full cube sum, losing only the fixed ratio of the two counts. The proof of (A7) applies unchanged to this enlarged origin sum, since the rectangle estimates above cover it (one can allocate $100\sqrt\beta$ for reindexing and the remaining enlargement for the actual cubes). This argument avoids any assumption that the law is stationary near the held boundaries.

### D. Variable scale interpolation

Let $H$ be the largest dyadic integer at most $\sqrt{\beta/\ell}$. Start at parent spacing $L=H$. At each step write $D=\log_2(\sqrt\beta/L)$. If $D<\max(1600,10\log_2\ell)$, take $k=1$ and use the simple interpolation below. Otherwise take
$$
 k=\min(\lfloor D/800\rfloor,\log_2 L)
$$
and use the patch interpolation. Set $M=2^k$, $l=L/M$ and continue from $l$ until reaching spacing one. For sufficiently large $\beta$ all steps have $k\ge1$. At patch steps $B=M^{12}$ satisfies (A6) since $B^{12}\delta_l=2^{143k-D}$ and $4Bl/\sqrt\beta=4\cdot2^{11k-D}$. All cubes used lie within the margin of (A2).

Choose the nested grids using one common uniform offset modulo $H$. Each $l$-grid child $x$ interpolates from the $L$-grid corners of its containing cell with the usual multilinear weights (independent linear rounding in the four coordinates). In a simple step transport the parent value from $X$ by the coordinate word from $x$ to $X$. In a patch step transport by $g_x g_X^{-1}$ using the gauge cube assigned to $x$, even if $X$ belongs to a different patch. Write this unit transporter as $P(x,X)$. It equals one at $X=x$. All interpolation coefficients depend only on the field, grids and patch choices.

For each hierarchy spacing $s$ take a separate independent array of standard quaternion Gaussians on the $s$-grid. Interpolate it down to unit spacing by the above steps to obtain $V_s$. For now use only its coefficient norm $\|\cdot\|_g$, the square root of the sum of squared norms of the left quaternion multipliers of the initial Gaussian variables. The norm is at most one throughout. A difference across an $l$-grid edge uses the actual straight $l$-word transporter $U_{xy}$. Couple roundings from $x,y$ by identical transverse choices. In the edge direction use common uniform rounding so that the parents $X,Y$ coincide except with probability $1/M$, when they are adjacent in the same orientation. Conditional on separation their longitudinal positions are prescribed. By triangle in coefficient norm the child difference is at most the mean of
$$
 1_{X\ne Y}\|V(X)-U_{XY} V(Y)\|_g+
             |P(x,X)U_{XY}-U_{xy}P(y,Y)|,                               \tag{A8}
$$
where $V$ denotes the values at this stage and $U_{XX}=1$.

For a common patch the second term is bounded by $|g_x-U_{xy}g_y|$ plus the parent segment defect if separated. The latter costs the sum of at most $M$ elementary grid-edge defects, multiplied by $1/M$ upon averaging the roundings. Thus the fourth mean of the averaged error is at most $C\sqrt k\,\delta_l$ by (A7). For different patches, compare each $P$ to the coordinate word by summing at most $4M$ of the assigned cube's defects. The remaining words form a loop of length $O(M)$ in grid units, bounded by $CM^2$ elementary square chords by commuting and cancelling steps. All positions can be selected independently of the field and extra cube shifts. The probability of different patches is $1/B$ over the patch offset. Thus their contribution to the fourth norm is at most
$$
 CB^{-1/4}(M\sqrt k+M^2)\delta_l\le C'\sqrt k\,\delta_l.
$$
For simple steps use just the coordinate-word argument with $M=2$. The fourth norm is at most $C\delta_l(1+\ell\delta_l)$ by (A2).

In iterating (A8) always factor out the separation probability exactly, taking the conditional mean of the parent difference given separation. The product of factors from unit spacing through spacing $l$ is $1/l$. Successive parent positions are then chosen using only offsets and auxiliary rounding coins. Relative to the initial sampled point, these choices have a distribution independent of the field and point because the residue of the sampled point relative to the common nested offset is uniform modulo $H$, and each patch offset is fresh. Consequently the same spatial error bounds apply along this random route by Jensen. Positions move by at most $2H$ in sup distance. For each fixed unit direction, averaging the base over the test region, we obtain the spatial estimate
$$
 \left\|\,\|V_s(x)-U_{xy}V_s(y)\|_g\,\right\|_{L^4}
 \le C\left[\frac1s+\frac1{\sqrt\beta}
 \left(\sum_{\rm patch}\sqrt k+\sum_{\rm simple}(1+\ell\delta_l)\right)\right]
 \le C\left(\frac1s+\sqrt{\ell/\beta}\right).                           \tag{A9}
$$
The terminal norm costs at most $2/s$. In the patch range $D$ increases by $k\ge D/1600$ except possibly at the final truncated step, and $D\le\log_2\sqrt\beta$, so the square-root sum is $O(\sqrt\ell)$ by a geometric series. In the simple range the number of steps is $O(1+\log\ell)$ and $\sum_l\ell\delta_l\le C\ell H/\sqrt\beta\le C\sqrt\ell$.

### E. Normalization on the full ring law

For a sampled vertex, write $\sigma_s=\|V_s(x)\|_g$. We claim
$$
          \Pr(\sigma_s<1/8)\le C(s/H)^{10.8}.                           \tag{A10}
$$
At a given level the interpolation paths from a vertex have at most two possible coordinates per axis, hence at most 16 possible ancestors. This follows by nested bracketing of each coordinate by its two enclosing grid coordinates. Compare any two interpolation paths ending at the same ancestor by connecting their vertices at each spacing by coordinate words of at most four grid steps. The connectors at the very first and last vertices are trivial. In one transition from $l$ to $L$, replace any patch transports in the comparison by ordinary coordinate words. This costs at most $8M$ individual assigned gauge defects. The resulting loop consisting of the two words and the two connectors has length $O(M)$ on the finer grid and is bounded by $CM^2$ elementary square chords. Since there are at most 16 choices of each vertex, taking the largest error over all such comparisons at this level costs an absolute constant in addition to those counts. In particular no union over the number of full paths is needed. The spatial $L^{12}$ norm of this maximum is at most
$$
 C M^2 B^6\delta_l\le C\delta_l^{0.9}\quad\text{in a patch step},\qquad
 C\delta_l(1+\ell\delta_l)\quad\text{in a simple step}.
$$
For the first use $M^2 B^6=2^{74k}$ and $74k\le(D+k)/10$. For the second use (A2). Telescoping the connectors and adding over spacings $l<s$ costs at most $C(s/H)^{0.9}$ in $L^{12}$ by dyadic summation and $H\le\sqrt{\beta/\ell}$. If this total comparison error is at most $1/2$, each ancestor carrying probability $p$ has coefficient of norm at least $p/2$ by comparison with any one path to that ancestor. The probabilities sum to one over at most 16 ancestors, giving $\sigma_s\ge1/8$. Markov's inequality proves (A10).

Form the Gaussian field
$$
 V(x)=\sum_{s}(s/H)^2 V_s(x),\qquad
 \sigma(x)^2=\|V(x)\|_g^2=\sum_s(s/H)^4\sigma_s^2 .
$$
The second equality uses the independent seed arrays. At spacing one $\sigma_1=1$. If the largest spacing with $\sigma_s\ge1/8$ is $s<H$, its immediately preceding parent spacing $L$ has failed. The bound $L/s\le C(H/L)^{0.002}$ is immediate for simple steps and follows in the patch range from $k\le D/800$ and $\log_2(H/L)\ge D-\frac12\log_2\ell-1$. Thus
$$
 E\sigma^{-4}\le 8^4\left(1+C\sum_{s<H}(H/s)^8(L/H)^{10.8}\right)\le C.    \tag{A11}
$$
The last sum is bounded by a convergent dyadic series because $10.8>8(1.002)$. By (A9) the spatial fourth norm of $\|V(x)-U_{xy}V(y)\|_g$ is at most $C\sqrt{\ell/\beta}$, since the weights are $(s/H)^2$ and $1/H\le2\sqrt{\ell/\beta}$.

Finally take $g_x=V(x)/|V(x)|$. Conditional on the field and offsets, the vector $V(x)/\sigma(x)$ is a standard quaternion Gaussian. The cross covariance of $(V(x)-U_{xy}V(y))/\sigma(x)$ with $V(x)/\sigma(x)$ is a left quaternion multiplication, since the coefficients are such multiplications and their transposes are multiplication by conjugates. Regression writes the difference as $p$ times the standard vector plus an independent isotropic residual. Using the inverse squared norm mean $1/2$ of a standard four-dimensional Gaussian, and $|a/|a|-b/|b||\le 2|a-b|/|a|$, gives
$$
 E_{\rm Gauss}|g_x-U_{xy}g_y|^2
 \le 8\,\|V(x)-U_{xy}V(y)\|_g^2/\sigma(x)^2 .
$$
Cauchy with (A11) and the fourth norm just proved yields
$$
 E\sum_{e\in\mathcal E}|g_x-U_e g_y|^2\le C R^4\ell/\beta,               \tag{A12}
$$
where $\mathcal E$ comprises all links of crossing faces over the central cuts. This is an average under the normalized ring at the specified ends and all auxiliary randomness. The actual rotation used for change of variables is randomized separately next.

### F. Cut comparison and normalization

Take independent normalized replicas at $(x,y)$ and $(x',y')$. Fix an integer central cut. There are at least $R/40$ possible cuts, at most $5000R^3$ crossing faces at one cut, and each face crosses at most one since base radii differ by at most one. All incident vertices have only free links. For fixed rotations at the crossing vertices in each replica, rotate the links, then exchange all links based outside the cut including the held exteriors. This is a Haar-preserving bijection of the free products to the crossed experiment. The sum of face deficits changes only on crossing faces. Writing $\Delta$ for the new minus old sum there over both replicas, the expectation of $e^{-\beta\Delta}$ equals the crossed over original partition ratio by integration.

Under a reference law keep independent Haar rotations at these vertices, independent of all fields and auxiliary data. Under the trial leave all other data unchanged and condition each rotation independently to the chord cap of radius $\beta^{-1/2}$ about the just constructed $g_v$. A cap has Haar mass at least $c\beta^{-3/2}$, hence total trial divergence is at most $CR^3\ell$. Jensen applied on the trial support bounds original over crossed log ratio by this entropy plus $\beta E_{\rm trial}\Delta$. Dropping old deficits, each new deficit is at most four times the sum of the four rotated link defects squared. Each link is counted at most six times across the cuts. The extra squared perturbation of each link from the cap choices costs at most $C/\beta$ in addition to twice its squared gauge defect. Use (A12) in each replica and average over the cuts. The total bound is
$$
                 CR^3\ell+C(\beta/R)R^4\ell/\beta\le C'R^3\ell .
$$
Start with crossed replicas to obtain the opposite inequality. This proves (A1) without a field-dependent Haar change of variables. As in IR §6, normalization at both ends and integration of any positive interior source transfer the same oscillation price to the ordinary outer and tilted inner factors separately.


## Appendix B. A comparison using the complete force vector at one mask

In this appendix write $P=P_y$, $P_z=P_y(\cdot\mid z)$, $Q_z=Q(\cdot\mid z)$, $\rho_T=\rho_y$ for the specified mask, $I_e(T)=E_{\rho_T}|G_e|^2$ for exact $e$, $B_0=B$ and $\ell=\log(2+\beta)$. The local symbol $\mu$ in this appendix denotes the input midpoint. Assume $n\ge c_* \beta^2\ell^2$ with **any fixed** $c_*>0$. Constants may depend on $c_*$ and the schedule. The proof is uniform in both signs and heads, the two held exterior assignments, the location of the observed link and the retained evidence in the uncut contact experiment. Keep the full array, including all later evidence. The only newly introduced string in the proof consists of independent signs on one latent quaternion conditional on that quaternion. Selection by the values of those new signs is excluded.

At mask $T$, including its noisy links, put
$$
 \widetilde G_e(T,z)=E_{P_z} F_e-E_{Q_z}F_e,\qquad
 \widetilde I_e(T)=E_{\rho_T}|\widetilde G_e(T,z)|^2.
$$
The components refer to the same tail frame. All posterior densities include the appropriate likelihoods and the two distinct normalizers. Write $T^-=T\setminus\{e\}$ and $\epsilon_0=48\beta R^{-3}$. Then at all sufficiently late levels,
$$
 \widetilde I_e(T)\le(1+o(1)) I_e(T^-),\qquad
 I_e(T^-)\le C\big(\widetilde I_e(T)+\epsilon_0^2\big).                 \tag{N1}
$$
For $e\notin T$ the two quantities agree. The two estimates for a noisy link require a comparison of different record laws.

### Reduction to prediction of a vector on the sphere

For $e\in T$, write the input record at $T^-$ as $(w,x)$ and the output as $(w,u)$ with likelihood $K_u(x)$ for the new string. Let $p,q$ be the input densities, $p',q'$ the output densities and $A,A'$ the corresponding affinities. Put $h=\sqrt{pq}$, $\mu=h/A$, $\rho'=\sqrt{p'q'}/A'$, and use $M=\mu(dw,dx)K_u(x)$ for the input midpoint passed through the channel. Define
$$
 \begin{gathered}
 \pi_P(dx)=p(w,x)K_u(x)dx/p'(w,u),\quad
 \pi_Q(dx)=q(w,x)K_u(x)dx/q'(w,u),\\
 a=\int\sqrt{d\pi_P d\pi_Q},\qquad
 \theta=\sqrt{d\pi_P d\pi_Q}/a.
 \end{gathered}
$$
These are conditional at the specified $(w,u)$, with $dx$ probability Haar. The output marginal of $M$ is $(A'/A)a\rho'$ and its input conditional is $\theta$. In general $\rho'$ and this output marginal differ.

Let $g_D(w,x)=E_D[F_e\mid w,x]$, $D=P,Q$, $G=g_P-g_Q$, $I=E_\mu |G|^2$. At full contact-trace normalization $|g_D|\le12\beta$. The common new likelihood at fixed $x$ is constant in the remaining coordinates, so
$$
 \widetilde G_e(T,w,u)=\pi_P g_P-\pi_Q g_Q,\qquad
 W=a\,\theta G.
$$
For each endpoint the $L^1$ distance between $\pi_D$ and the unnormalized square-root product is at most $\sqrt{2(1-a)}$ by Cauchy. Consequently
$$
 |\widetilde G_e-W|\le24\beta\sqrt{2(1-a)},\qquad
 E_{\rho'}(1-a)=1-A/A'\le C_0 I/(8n).                                \tag{N2}
$$
Here $C_0$ is the forward constant of Hybrid Forces (6). For completeness, the needed forward bound follows directly as follows. Put $\phi=\log(p/q)$, $Z_u=\int K_u(x)dx$ and draw $x'$ from $K_u(x')dx'/Z_u$. Applying AM–GM to $p'e^{-\phi(w,x')/2},q'e^{\phi(w,x')/2}$ under this auxiliary draw gives
$$
 A'/A-1\le E_M E_{x'|u}\big[\cosh((\phi(w,x)-\phi(w,x'))/2)-1\big].
$$
Writing $\gamma$ for the spherical angle, one has
$$
 \sum_u K_u(x)K_u(x')/Z_u \le K_0 n^{3/2} e^{-n\gamma^2/(8\pi^2)},
 \quad K_0=2e^{3/2}/b_0,\quad b_0=8/(3\pi^3).
$$
In fact the ambient log likelihood has gradient norm at most $2n$ and Hessian norm at most $n$. On the half cap of radius $1/\sqrt n$ with nonnegative initial derivative its decrease is at most $3/2$. The whole cap has probability at least $b_0 n^{-3/2}$ by the Haar angular density $(2/\pi)\sin^2\gamma$. Lower bound $Z_u$ at both endpoints and take the geometric mean. The remaining sum is the product affinity of the signs. One bit has affinity $\cos(\arcsin\sqrt{p_+}-\arcsin\sqrt{q_+})$, at most $e^{-(p_+-q_+)^2/2}$ since the derivative of $\arcsin\sqrt p$ is at least one. The product is bounded by $e^{-n|x-x'|^2/32}$, giving the displayed angular bound.

Use $\cosh v-1\le v^2e^{|v|}/2$ and bound the squared increment of $\phi$ by $\gamma^2$ times the average of $|G|^2$ on the shorter geodesic. Since $\log h$ and $\phi$ have slopes at most $12\beta$ and $24\beta$, the two costs for moving $h$ to the intermediate point and bounding the exponential multiply to at most $e^{24\beta\gamma}$. Each intermediate point is Haar under the rotationally invariant angular majorant at fixed $\gamma$. For $n\ge2304\pi^2\beta^2$ we have $24\beta\gamma-n\gamma^2/(16\pi^2)\le1$, and radial integration gives (N2) with $C_0=(2eK_0/\pi)\int_0^\infty t^4 e^{-t^2/(16\pi^2)}dt$.

It follows that
$$
 \begin{aligned}
 \|\widetilde G_e-W\|_{L^2(\rho')}&\le12\beta\sqrt{C_0/n}\sqrt I,\\
 I\ \ge\ \|W\|_{L^2(\rho')}^2
 &\ge(A/A')\|E_M[G\mid w,u]\|_{L^2(M)}^2
                  -576\beta^2 E_{\rho'}(1-a).
 \end{aligned}    \tag{N3}
$$
Indeed replace $a^2$ by $a-a(1-a)$ in the square and use $|\theta G|\le24\beta$ and conditional Jensen. Both error terms are of vanishing relative order since $\beta^2/n\to0$. Also $A/A'=1-o(1)$ uniformly by $I\le576\beta^2$. This proves the first half of (N1).

### Energy-bounded inputs remain detectable at every fixed leading constant

The following elementary compactness result supplies the reverse bound. Suppose $\mu(dw,dx)$ has density proportional to $h(w,x)>0$ relative to a reference in $w$ times Haar, with $\sup_{w,x}|\nabla_x\log h|=o(\sqrt n)$. For a fixed finite-dimensional vector $v(w,x)$ smooth in $x$, assume
$$
                   E_\mu|\nabla_x v|^2\le C_* n E_\mu|v|^2 .
$$
Use the full matrix norm on this derivative. For the same sign channel $M=\mu K$ there is a constant $c>0$ depending on $C_*$ and the vector dimension, eventually along any such sequence, for which
$$
            \|E_M[v\mid w,u]\|_{L^2(M)}\ \ge\ c\|v\|_{L^2(\mu)} .        \tag{N4}
$$
The constant need not be effective. No lower bound on the density of $w$ is needed.

Split the signs in each coordinate into two groups of sizes $n_1=\lfloor n/2\rfloor$, $n_2=n-n_1$. Write $u_j$ for group $j$ and $X_j$ for its four raw estimates $4\,\overline{1_+}-2$, without clipping. Conditional on $x$ their means are $x$ and the diagonal variances are $(4-x_i^2)/n_j$. In each bin $b=(w,u_1)$ write $E_b$ for conditional expectation under $M$ and set
$$
 m_b=E_b|v|^2,\qquad
 d_b=E_b\left[n^{-1}|\nabla v|^2+n|x-X_1|^2|v|^2\right].
$$
Since $n E[|x-X_1|^2\mid x]=15n/n_1\le45$ for $n\ge2$, the bins with $m_b>0$ and $d_b\le 2(C_*+45)m_b$ carry at least half the $m_b$ mass. On such bins write $f=v/\sqrt{m_b}$. We claim that $E_b|E_b[f\mid u_2]|^2$ is bounded below uniformly by a positive constant.

Otherwise take a sequence of qualifying bins with $n\to\infty$ and this quantity tending to zero. Write $a_1=X_1/|X_1|$. The bin bound and $E_b|f|^2=1$ imply $n\,\operatorname{dist}(X_1,S^3)^2\le 2(C_*+45)$, so $a_1$ is defined eventually and $\sqrt n|X_1-a_1|$ is bounded. Choose an isometry $E:\mathbb R^3\to T_{a_1}S^3$ and pass to a subsequence with $a_1\to a_0$, $E\to E_0$. Write $x=\operatorname{Exp}_{a_1}(Ey/\sqrt n)$ for $|y|<\pi\sqrt n$, missing only a Haar-null point.

In these coordinates the conditional densities of $y$ tend, on a subsequence locally uniformly, to a strictly positive probability density $g$ on $\mathbb R^3$. Here are the bounds. Divide the numerator $h(w,x)K_{u_1}(x)$ by its value at $a_1$ and use the volume factor $(\sin(|y|/\sqrt n)/(|y|/\sqrt n))^2$, omitting constants independent of $y$. The ambient gradient of $\log K_{u_1}$ at $a_1$ has entries $n_1(X_{1,i}-a_{1,i})/(4-a_{1,i}^2)$, hence norm $O(\sqrt n)$. Its ambient Hessian lies between $-n_1 I$ and $-n_1 I/9$ throughout the unit ball. These Taylor bounds, $2|y|/(\pi\sqrt n)\le|x-a_1|\le |y|/\sqrt n$ and the assumed slope of $\log h$ give the upper bound $C e^{C|y|-c_1|y|^2}$ and positive lower bounds on each fixed compact eventually. On each compact the gradients of the rescaled log likelihoods are bounded, since the coordinate derivatives of $x$ are $O(n^{-1/2})$ and the ambient gradients there are $O(\sqrt n)$. The rescaled log $h$ differences tend uniformly to zero there. Equicontinuity, diagonal selection and dominated convergence now give the assertion after normalization.

The rescaled functions $f$ are bounded in $H^1$ on every fixed ball by the derivative term in $d_b/m_b$ and the local density lower bounds. Moreover $E_b[|y|^2|f|^2]\le C$ by the chord comparison, the second term of $d_b/m_b$ and the bound on $\sqrt n|X_1-a_1|$. By compact embedding on balls and diagonal selection there is an $L^2_{\rm loc}$ limit $f_0$. The second-moment bound prevents loss of squared norm at infinity, so $\int |f_0|^2g=1$.

For each $\xi\in\mathbb R^4$ the vanishing conditional prediction implies
$$
 E_b\left[f\exp(i\xi\cdot\sqrt n(X_2-a_1))\right]\to0 .
$$
Conditionally on the rescaled $x$, the characteristic function tends uniformly on compact $y$-sets to
$$
 \exp\!\left(i\xi\cdot E_0y-\xi^\top\operatorname{diag}(4-a_{0,i}^2)\xi\right).
$$
Indeed $\sqrt n(x-a_1)=Ey+O(|y|^2/\sqrt n)$, $n/n_2\to2$, and Taylor expansion of the independent centered bounded summands gives total cubic error $O_\xi(n_2(\sqrt n/n_2)^3)=o(1)$. Pass to the limit using the local convergence and the squared-norm tail bound. The Gaussian factor is strictly positive, so the Fourier transform of $f_0g$ vanishes at every $E_0^\top\xi\in\mathbb R^3$. Uniqueness for $L^1$ contradicts its unit weighted squared norm. This proves the bin claim, and summing the qualifying bins proves (N4).

### Verification for the actual Wilson input

At the old hybrid each input density as a function of $x$ is a positive mixture of $e^{2A_e\cdot x}$, with $|A_e|\le6\beta$ and a mixing measure independent of $x$. The source and the changed exterior miss this link. This proves the slope bounds used above and $|\nabla\log h|\le12\beta=o(\sqrt n)$. The following derivative estimate extends the construction of Hybrid Forces (4) from divergence to the full gradient.

Put $\eta=R^{-3}$ and $N_0=\lceil24(e_{\rm nat}-1)\beta+3\log R\rceil$. Replace $e^{2A_e\cdot x}$ by
$$
 e^{-2|A_e|}\sum_{j=0}^{N_0}\frac{(2|A_e|+2A_e\cdot x)^j}{j!}.
$$
The relative error is bounded by $\eta$ by the exponential Markov bound at parameter one for a Poisson variable with mean at most $24\beta$. In each derivative integral use the same approximation times the exact linear invariant-frame derivative of the exponent. The density error is at most $\eta p$ and its derivative-integral error at most $12\beta\eta p$, with the same statements for $q$. Thus $q\nabla p-p\nabla q$ admits a vector polynomial approximation $P_0$ of degree at most $2N_0+1$ such that
$$
          v=P_0/(pq),\qquad |v-G|\le48\beta\eta=\epsilon_0.
$$
The two unapproximated densities remain in the denominator.

At fixed $w$ use the weight $(pq)^{-3/2}=h/(pq)^2$ for the polynomial. Its log slope is at most $36\beta$. For a unit imaginary $\omega$, the weighted $L^2$ norm of $P_0(e^{t\omega}x)$ grows by at most the factor $e^{18\beta|t|}$ for $|t|\le\pi$. Put
$$
 l=\lceil\log_2(36\pi\beta)\rceil,\qquad
 k_i=\lceil18\pi\beta/(2^i\log2)\rceil,\qquad
 D=\sum_{i=0}^l 2^i k_i.
$$
Multiply the translation by $\prod_{i=0}^l((1+\cos(2^i t))/2)^{k_i}$. The multiplier has value one and derivative zero at zero. For $\pi/2^{l+1}\le|t|\le\pi$ choose $i$ with $2^i|t|\in[\pi/2,\pi]$, whose factor is bounded by $e^{-18\beta|t|}$. At smaller $|t|$ the inflation is at most $e^{1/4}$. The resulting Hilbert-valued trigonometric polynomial has degree at most $d'=2N_0+1+D$. Its derivative at zero has norm at most $e^{5/4}d'$ times the initial polynomial norm. To see this, test against unit functionals, use the maximum principle on the disk and its exterior to bound the complex continuation by its real supremum times $e^{d'|\operatorname{Im}t|}$, and use Cauchy's estimate at radius $1/d'$.

Sum the squares over the three invariant directions, then include the derivative of $1/(pq)$ with log slope at most $24\beta$. Integrate in $w$ and normalize to get
$$
 \|\nabla v\|_{L^2(\mu)}
       \le(\sqrt3 e^{5/4}d'+24\beta)\|v\|_{L^2(\mu)}
       \le C_\delta\beta\ell\,\|v\|_{L^2(\mu)} .
$$
The derivative is taken componentwise in the specified raw frame. The last bound uses $\log R=O_\delta(\beta)$ on the physical schedule. Thus (N4) applies for every $c_*>0$. By conditional contraction and the approximation error,
$$
 \|E_M[G\mid w,u]\|_{L^2(M)}\ge c\sqrt I-(1+c)\epsilon_0 .
$$
Equations (N2)–(N3) now give $\|\widetilde G_e\|_{L^2(\rho')}\ge(c-o(1))\sqrt I-C\epsilon_0$, proving the second half of (N1).

### Consequence for the two-shell test

Let
$$
 \widetilde{\mathcal S}=\tfrac12\int_0^1 dt\,
 E_{T\sim{\rm Ber}(t)^{\otimes C}} E_{\rho_T}
                    \sum_{e\in C}|\widetilde G_e(T,z)|^2 .
$$
For each $e$ independently of the values of all records, forcing the $e$-mask bit to zero has exactly the conditional law given $e\notin T$. Therefore
$$
 2\mathcal S=\int_0^1\frac{dt}{1-t}E_{T\sim t}\sum_{e\notin T}I_e(T)
            =\int_0^1dt\,E_{T\sim t}\sum_{e\in C} I_e(T\setminus\{e\}).
$$
Applying (N1) gives
$$
 \widetilde{\mathcal S}\le(1+o(1))\mathcal S,\qquad
 \mathcal S\le C\widetilde{\mathcal S}+O(J\epsilon_0^2),\quad
 J\epsilon_0^2=O(\beta^2R^{-3}).                                      \tag{N5}
$$
This is the reason the new integral has measure $dt$. There is no alteration of the mask distribution or pooling of normalizers.

Use the two actual shells $X$, the same complete record $z$, and the normalized interpolation $\lambda_{s,z}$ of §1. Write $U_{\rm all}(X,z)$ for the conditional mean of the forces on **all** contact links in the common central integral, leaving noisy contact values latent with their full likelihoods. Then
$$
 \widetilde G(T,z)=\int_0^1\operatorname{Cov}_{\lambda_{s,z}}
                            (U_{\rm all},L_X)\,ds .
$$
This follows from the normalized quotient derivative at fixed $z$. The square in (N5) is taken after this signed integral. Since $\int_0^1\operatorname{Var}_{\lambda_{s,z}}L_X\,ds\le2B_0$, the same directional Cauchy inequality as in §1 gives
$$
 \widetilde{\mathcal S}\le B_0\int_0^1dt\,E_{T\sim t}E_{\rho_T}
       \int_0^1\|\operatorname{Cov}_{\lambda_{s,z}}(U_{\rm all},U_{\rm all})\|_{\rm op}\,ds .
$$
A uniform per-mask bound $O(\beta^2/J)$ after averaging $z,s$ would suffice with the earlier $B_0=O_\delta(J\ell^2)$. Appendix A also allows the weaker sufficient rate $O_\delta(\beta^2\ell/J)$. The operator now involves all links. This does not relax the original exact-only per-mask test without a comparison of those two operators. No such bound follows from (N5) alone.

### Ward identities including every noisy score

For the head of $e$ use the frame derivative $x\mapsto xe^{-tu}$, $u$ imaginary, and at the tail $x\mapsto e^{tu}x$. Thus in addition to $F_{e,{\rm tail}}=F_e$ use $F_{e,{\rm head}}=-\operatorname{Ad}_{x^{-1}}F_e$. On noisy links the transport is inside each posterior expectation. All comparisons above hold in the incoming frame by applying the proof to $x^{-1}$, which flips the three imaginary coordinates and merely swaps the respective sign labels. In particular the stacked vector of both frames has an integrated squared norm comparable, up to the same order of additive error, to the original signed cost.

Fix an endpoint $D$ and write $\partial_{v,u}$ for the specified infinitesimal rotation at an incident vertex $v$. For a noisy link let $K_e$ be its whole sign likelihood in the retained record. Integration by parts in this **free** coordinate, with all other evidence fixed, gives
$$
 \langle u,E_{D_z} F_{e,v}\rangle=-E_{D_z}\partial_{v,u}\log K_e.
$$
The analogous derivative on an exact link acts on its record density, where it equals $\langle u,E_{D_z} F_{e,v}\rangle$. In the marginal with exact arguments at $v$ rotated, change variables by the same gauge on every latent link. The uncut Wilson density, both sources and Haar are invariant, and $v$ is far from the held boundary. The noisy likelihood derivatives give exactly
$$
 \sum_{e\sim v,\ e\notin T}\langle u,E_{D_z}F_{e,v}\rangle
        = \sum_{e\sim v,\ e\in T}E_{D_z}\partial_{v,u}\log K_e .
$$
Here $e$ ranges over contacts. Substitution yields $\sum_{e\sim v}E_{D_z}F_{e,v}=0$ on the stacked components. This holds separately at either endpoint and inside the central strip at every $X,z$. It keeps both the noisy likelihood and the incoming transport. At a contact leaf the marginal of the latent link is independent Haar before its own channel is applied, even with all other evidence and $X$ held. The conditional force at every fixed value of that link is zero by differentiating this Haar marginal. Averaging against its own noisy posterior gives zero in both frames. These cancellations therefore persist in the all-link test.

Equivalently, rotate the arguments of the observation kernels, including the deterministic exact observation by pushforward. A Haar change of variables makes the derivative of the endpoint log record density the negative posterior mean of the corresponding force. At a noisy component it is also the posterior mean likelihood derivative displayed above. This is a derivative of a normalized family of channels in the original model. Additional moving evidence would require its own differentiation, and a moving indicator would require its boundary contribution. The proof does not silently extend the sphere-mixture bounds or the Ward equations to such cuts.
