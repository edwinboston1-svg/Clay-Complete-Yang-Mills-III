# Signed SU(2) Wilson intervals and the time scale of resampling

**27 December 2026 · 6F42 · paper proof and source ledger**

The estimate proved here on the moving schedule is a **uniform error estimate for the signed integral**. After $N$ complete Wilson sweeps the original normalized integral differs from a single signed pairing by less than every inverse power of $N$. The estimate applies to unaveraged, separated tests. It leaves the size of that pairing open. Sections 3–4 remove high modes with error at most $1/200$ in the pairing. Sections 7–8 check the discrete band diagnostic and derive an exterior covariance formula with a bounded density cost. Equation (35) bounds the error in the original normalized integral by $69888\,u/N^2$ after retaining a low band of the rectangular radial dynamics. A first failed rung would force a discrete band or terminal signal on that law. A third, unconditional **positive** integral bound holds on a fixed coupling interval. I do not have the positivity theorem at unbounded coupling or a construction of the continuum theory.

The resampling operator is auxiliary. Only the transfer in §6 measures energy. Source numbers count direct imports in `LEAN/aperanton/Aperanton.lean` from one. S denotes a statement in source, D a derivation here, O a missing estimate or construction. See §9 for paths and verification. All logs are natural.

## 1. The actual input at root 1501 (S)

`SignedWilsonIntervals4D.lean`, lines 40–88, takes a compact Hausdorff second countable topological group with its Borel structure and a `FaithfulGaugeCarrier G d`. Use `su2F` of #1676:273–274 and the defining representation of SU(2). Write $\chi=\operatorname{ReTr}_{\mathbf 2}$, with $\chi(1)=2$. A configuration has product probability Haar measure on oriented positive links. Its weight is $\exp(t\sum_p\chi(U_p))$, each unoriented elementary square counted once. In a convention with coefficient $\beta_{\rm std}/2$ in front of this trace, $t=\beta_{\rm std}/2$. No additive action constant is included. See #89:469–488,506–509,566–573,604–611,652–659,750–763,1126–1131.

For $N>0$ put $S=(2N)^3$ (three spatial sides), $H=Z(N;S)$ and $F=Z(2N;S)$ with periodic boundaries. The square $H^2$ uses two independent copies at **one common coupling**. For $t\ge0$ write
$$
 A(t,N)=\log(H^2/F),\quad
 J_N(I,r)=\int_l^u e^{-rt}(46F-45H^2)\,dt,\qquad I=[l,u].
$$
This is the raw `balance`. Changing a per-step scalar by a function of $t$ changes the measure of the integral even when it cancels pointwise in $A$.

With $c=11/(6\pi^2)$, $p=51/121$, set
$$
 N=2^m M,\qquad t_m^0=b+mc\log 2+pc\log(b/c+m\log2).
$$
Here $c_R=4$ (#2433:107–118, #492:604–620). The existential problem in #1501:122–208 is to choose **one** $M\in\mathbb N_{>0}$, **one** $b\ge2c$, and $\rho_m\to0$. For **every sufficiently large** $m$ choose $l,u,r$ with
$$
 0\le l<u,\quad t_m^0-\rho_m\le l,\quad u\le t_m^0+\rho_m,\quad
 J_{2^mM}([l,u],r)\ge0.                                      \tag{1}
$$
No uniform lower width or bound on $r\in\mathbb R$ is required. Conversely `ColdSchedule` requires $e_m\ge-c$ for all $m$, $e_m\to0$, and $A(t_m^0+e_m,2^m M)\le1/80$ for **all** $m$. Success in (1) selects $A\le\log(46/45)\le1/45$ by continuity (#1501:70–102). Coldness at $1/80$ gives a strictly positive right interval as short as desired for each tilt (79–119). The equivalence is existential in the parameters. The forward construction in source shifts by $j$ and enlarges the initial side to $2^j16M$ (143–180). It need not return the same $M$. Section 5 reduces 16 to 2.

## 2. One normalized experiment for the signed integral (D)

Let $\mu$ be the slice product Haar law and $V(x)$ the sum of spatial characters. With a consistent orientation the raw layer is
$$
 K(x,y)=e^{t(V(x)+V(y))/2}
 \int \exp\left(t\sum_{e=(v,w)}\chi(x_e q_w y_e^{-1}q_v^{-1})\right)dq .
$$
The $q$'s are time links in one slab, one per spatial vertex. Inversion of $q$ and of the plaquettes gives symmetry. Cyclic multiplication restores every spatial factor once. Thus $H=\operatorname{Tr}K^N$ and $F=\operatorname{Tr}K^{2N}$ by the kernel trace formula proved in §6. Compare #1674:402–431. Keep this raw $K$ throughout §§2–5.

On pairs use $B_i=K^i\otimes K^i$, $X=(x,u)$, $\tau X=(u,x)$ and
$$
 S_i(X,Y)=\tfrac12[B_i(X,Y)+B_i(\tau X,Y)],\qquad
 D_i(X,Y)=\tfrac12[B_i(X,Y)-B_i(\tau X,Y)] .
$$
Swap commutes with $B_i$. Take $X$ under $\mu^2$ and independent fair signs $\sigma,\omega$ **before weighting**. Let $Y_0=X^\sigma,\ Y_N=X^\omega$, where minus means swap. Give the intermediate pairs product law $\mu^2$ at each time and insert $\prod_{j=1}^N B_1(Y_{j-1},Y_j)$. Time links may be retained with their original Haar and plaquette weights. Equal signs give integrated mass $H^2$ for each choice, opposite signs give $F$ by convolution. Define
$$
 Z_\pm=(H^2\pm F)/2,\qquad \mathcal Z_+=\int_I e^{-rt}Z_+(t)\,dt>0.
$$
Include $e^{-rt}dt$ on $I$ and divide the whole experiment by $\mathcal Z_+$. Expectation and $L^2$ pairings without a subscript use this law. At fixed $t$ divide by $Z_+(t)$. In particular the law of the pin $X$ is reweighted. Both signs have mean zero conditional on $t,X$ by simultaneous interchange of the strands and reversal of both signs. Direct summation gives
$$
 \zeta_t=\mathbb E_t[\sigma\omega]=Z_-/Z_+=\tanh(A/2),\quad
 \zeta=\mathbb E[\sigma\omega],\qquad
 \boxed{J_N/\mathcal Z_+=1-91\zeta}.                            \tag{2}
$$
The law in #1674:675–702 is different. There the replica identity integrates $2\eta^2/(1+\eta^2)$ to $1-e^{-A}$. Equation (2) keeps the two signs and the tilt inside one probability law.

For $1\le i\le j<N$ set
$$
 h_i=D_i(X,Y_i)/S_i(X,Y_i),\qquad
 g_j=D_{N-j}(X,Y_j)/S_{N-j}(X,Y_j).
$$
Denominators are positive. These are gauge invariant and bounded by one. Indeed each endpoint gauge transformation is absorbed into the time Haar integral. Integrating the past up to $Y_i$ gives the two likelihoods $B_i(X,Y_i), B_i(\tau X,Y_i)$, so $h_i$ is the conditional expectation of $\sigma$ given $t,X$ and the path from $Y_i$ to the right, including $\omega$. Reversal gives the other formula. Conditional on the middle segment and $t,X$, the two outer pieces are independent. Hence
$$
 \langle h_i,g_j\rangle=\zeta,\qquad
 \|h_{N/2}\|_2^2=\zeta\quad (N\text{ even}).                 \tag{3}
$$
Each score has zero conditional mean given $t,X$. There is no supremum over pins or division by a possibly small difference of partition functions.

## 3. Uniform estimate for whole Wilson sweeps (D)

**Theorem 1.** Take $8\mid N$, $a=N/8$, $b_*=N-a$, $f=h_a$, $g=g_{b_*}$. Here $a$ is a count of layers. Retain the signs and time links. Freeze only $t,X$ permanently. Each of the following heat baths acts on functions by taking conditional expectation given everything outside the stated variables.

* Resample all the interior spatial columns of one of the four colours, at times $1,\ldots,N-1$, in both strands. Hold the signs and time links fixed during that move.
* Resample all time links given the spatial slices and signs.
* Resample the left end through $a$, including $\sigma$, slices $1,\ldots,a$ and the time links of steps $1,\ldots,a+1$, with $Y_{a+1}$ held fixed. Or do the reflected right-end move, holding $Y_{b_*-1}$ fixed.

A sweep may for instance use those seven moves in a fixed order. Let $P_1,\ldots,P_k$ be **any prescribed word** in these orthogonal projections. Write
$$
 R=\frac{e^{5u/2}}{\mathfrak m},\qquad
 h=4\lceil R\rceil,\qquad D=\lfloor(b_*-a)/h\rfloor,
$$
where $\mathfrak m$ is exactly `mass` of #1762:339–350, the positive probability-Haar integral on three independent SU(2) elements of
$\max(0,1-400\sum_i\|\mathrm{spin}(q_i)-\mathrm{spin}(1)\|)$.
For $D\ge2,\ k\ge1$, absolute $C_0,C_1>0$ and every $0<\lambda\le1/2$,
$$
 \left|\frac{J_N(I,r)}{\mathcal Z_+}-
 (1-91\langle P_k\cdots P_1 f,g\rangle)\right|
 \le 91 C_0 k \exp(-\lambda D+C_1 k\lambda^2).              \tag{4}
$$
In particular there is a $\kappa>0$ such that for $k=7N$ the right side, with optimized $\lambda$, is
$$
 O\left(N\exp\left[-\kappa
 \frac{N^{1-5c}}{(\log N)^{5pc}}\right]\right)=O_L(N^{-L})
 \quad\text{for every fixed } L>0.                          \tag{5}
$$
This holds uniformly for all intervals in (1) **without the sign hypothesis**, and all real tilts, once $M,b$ are fixed and $\rho_m\le1$. In fact $k\le N^{2-5c-\delta}$ works for each fixed $\delta>0$. No limit is taken in the number of spatial links at fixed coupling inside these bounds.

### Proof, step 1. A rate for a whole colour, conditional on its exterior

The even spatial torus admits the colouring of #1972:102–139. With site parities $x,y,z$ the three directions have colours $(y,z),(x+z,1+z),(1+y,1+x+y)$ over $\mathbb F_2$. Every spatial square has four distinct colours. A temporal square involves the same spatial bond in two successive slices. Thus fixing the exterior of a colour leaves independent chains, one per selected bond per strand. The pin and signs fix the two ends. Each interior entry has four external spatial staples (#1767:50–72) and the neighbouring temporal edges are left and right transports. Cyclicity and inversion of $\chi$ put these terms exactly in #1762:425–465. The half spatial weights on interior slices have combined to one full weight.

Integrate out the three intervening entries over four steps. The resulting kernel $L$ satisfies
$$
 L(x,z)L(y,w)\le R^2 L(x,w)L(y,z)
$$
by #1762:485–506. Arbitrary positive factors of either endpoint leave the cross ratio unchanged, including the entire past and future messages. This is the source input used below. #1763:176–190,208–243 also gives the longer product estimate with excess $R_t^2 e^{-n/R_t}$ at $4(n+1)$ steps, $R_t=e^{5t/2}/\mathfrak m$. The following $L^2$ argument avoids the prefactor.

For the conditional two-end law of a four-step piece, compare any two normalized forward rows. The density ratio $z$ has mean one under the second row and range in $[s,R^2s]$ for some $s>0$. If $s\ge1/R$ then $\min(1,z)\ge1/R$. Otherwise $z\le R$ and $\min(1,z)\ge z/R$. Hence the overlap is at least $1/R$ in both cases. The same holds backwards. Write $\alpha=1-1/R$. Both conditional operators contract the oscillation of bounded functions by $\alpha$, by removing the common part of any two probability rows.

The forward conditional operator $L_0$ from the right marginal to the left is compact on $L^2$ since the density relative to the product of the two marginals is continuous and bounded on a compact product. Its adjoint is the reverse conditional operator. A nonzero eigenvector of $L_0^* L_0$ has a bounded continuous representative. On the centered space it is nonconstant, so the oscillation bound gives eigenvalue at most $\alpha^2$. This proves centered norm at most $\alpha$. For a product of independent columns the $L^2$ tensor decomposition into constant and centered factors has at least one centered factor in every nonconstant summand. The bound is still $\alpha$, irrespective of the number of columns. By the Markov property the correlation between the entire past through $i$ and future from $j$ at fixed exterior, after subtracting their conditional means, is bounded in operator norm by
$$
 \alpha^{\lfloor(j-i)/4\rfloor}.
$$
Indeed compose the four-step conditional maps with the correct intermediate marginals, taking norm one for leftover steps and the outer conditional expectations. Use exponent zero as bound one. This argument applies to every fixed exterior. Compare #2839:191–245 for a related single-strip estimate.

### Step 2. Decay across a filtration of prefixes

Let $E_s$ project onto the information in $t,X,\sigma$, slices through $s$ and time links through step $s$. For a colour update $P$ and $a\le i<j\le b_*$,
$$
 \|(1-E_j)P E_i\|\le \alpha^{\lfloor(j-i)/4\rfloor}.          \tag{6}
$$
To see this, let $v=E_i v$. Conditional on the full exterior of the colour, take the further conditional mean of $v$ given the colour entries at $j$. Call it $v'$. This is $E_j$-measurable. The conditional density of the selected past up to $j$ with its end fixed uses only the exterior through $j$ and the fixed end. All later factors cancel. Step 1 bounds $\|v'-Pv\|_2$ by the right side of (6) times $\|v-Pv\|_2$, after integration over the exterior. Projecting onto the orthogonal complement of the prefix proves (6). Likewise, for $g=g_{b_*}$, by conditional covariance and Cauchy–Schwarz,
$$
 \|E_i(1-P)g\|_2\le \alpha^{\lfloor(b_*-i)/4\rfloor}\|g\|_2. \tag{7}
$$
Indeed test against any prefix $v$ and integrate the conditional covariance of $v,g$ over the exterior.

The time-link projection preserves each prefix because time-link integrals factor by slab given the spatial slices. It fixes $g$. The left block maps the initial prefix into the prefix through $a+1$ and preserves every later prefix, and fixes $g$. The right block fixes all prefixes ending before $b_*$, through $b_*-1$ inclusive. These assertions follow by fixing the boundary spatial slice in the conditional integral. They also give (7) with zero left side at the relevant earlier prefixes for these moves.

### Step 3. The quadratic cost of a conjugated projection

Take mutually orthogonal differences
$$
 \Delta_0=E_a,\qquad
 \Delta_l=E_{a+lh}-E_{a+(l-1)h}\quad(1\le l<D),\qquad
 \Delta_D=1-E_{a+(D-1)h}.
$$
Their sum is the identity. By (6), $\alpha^{\lceil R\rceil}\le e^{-1}$, and self-adjointness, every allowed $P$ has
$$
 \|\Delta_l P\Delta_j\|\le e^{1-|l-j|}\quad(l\ne j).
$$
For example when $l>j$ apply (6) across $(l-j-1)h$ steps, using norm one for neighbours. For the extra moves the matrix is at most tridiagonal. By (7), $\|\Delta_j(1-P)g\|_2\le e^{-(D-j)}$ for $j<D$, and the same bound holds trivially for $j=D$.

Put $W=\sum_{j=0}^D e^{\lambda j}\Delta_j$. Then
$\|W^{-1}(1-P)g\|\le C_0 e^{-\lambda D}$ with $C_0=(1-e^{-1})^{-1/2}$, by summing the squared component bounds. For $A_0=WPW^{-1}$, sum the block diagonals of $A_0-A_0^*$. The norm of a single block diagonal is the supremum of the norms on it, by orthogonality. Since $2\sinh(\lambda n)\le2\lambda n e^{\lambda n}$,
$$
 \|A_0-A_0^*\|\le C_2\lambda,\qquad C_2=4e\sum_{n\ge1} n e^{-n/2}.
$$
Every bounded idempotent has closed range. In the orthogonal splitting by that range it has block form $\left(\begin{smallmatrix}1&B\\0&0\end{smallmatrix}\right)$. Consequently $\|A_0\|^2\le1+\|A_0-A_0^*\|^2$ and $\|A_0\|\le\exp(C_1\lambda^2)$ for $C_1=C_2^2/2$. The quadratic exponent is essential to reaching $N$ sweeps.

Let $f_0=f,\ f_j=P_j f_{j-1}$. Since $W f=f$, $\|W f_j\|\le e^{C_1 j\lambda^2}$. Telescope the pairing using
$$
 \langle f_{j-1}-f_j,g\rangle
   =\langle W f_{j-1},W^{-1}(1-P_j)g\rangle .
$$
Summation and (2)–(3) give (4). Choosing $\lambda=\min(1/2,D/(2C_1 k))$ bounds the exponent by $-\min(D/4,D^2/(4C_1 k))$. In the schedule band,
$$
 u\le c\log N+pc\log\log N+O_{M,b}(1),\quad
 R=O_{M,b}\big(N^{5c/2}(\log N)^{5pc/2}\big).
$$
Thus $D$ grows at least as a constant times $N^{1-5c/2}/(\log N)^{5pc/2}$. Since $5c=55/(6\pi^2)<1$, this proves (5) and the stated range. All estimates are on the normalized *joint* integral. Multiplying (4) by $\mathcal Z_+$ gives the error in the units of the original unnormalized question. ∎

### What the estimate settles

In particular the total signed change over the first $N$ sweeps is negligible, even allowing the two end blocks to exchange the signs. This rules out a proof of (1) by a large net gain in that pairing during those sweeps. The pairing may already be small at the start. There is no lower bound here on its magnitude. #1787:252–272 `hot_sweeps` goes from a truncated low-trace excess to a persistent bounded test for a selected maximizer and pin. Here there is no excess hypothesis, no selected eigenvector, and the result controls the actual tilted pairing.

For a fixed finite cutoff, cycling all seven moves indefinitely does send $f$ to zero in $L^2$. Indeed at fixed $t,X$ the joint density for the remaining variables is bounded above and below by positive constants relative to independent Haar and fair signs. Each conditional draw therefore dominates a fixed positive multiple of the corresponding product draw. In a complete cycle the product draws overwrite every variable, including both signs. Their final distribution is product, giving a positive minorization of the conditional invariant law. The centered score contracts on repeated cycles and dominated convergence applies to the pin and tilt. The resulting minorization constant can deteriorate exponentially in $tN^4$. This argument gives no uniform decay at $N$ sweeps.

### A sharp spectral cutoff for the actual seven updates (D)

The polynomial argument below concerns a reduced path. One can also bound the **unfiltered** high spectral contribution for the Wilson updates just used, by changing the two representatives of $\zeta$. Let
$$
 \mathcal G=\sum_{P\in\mathcal P}(1-P),\quad
 D'=\lfloor N/(4h)\rfloor,\quad i_l=N/2-(D'-l)h\quad(0\le l\le D'),
$$
where $\mathcal P$ consists of the seven updates of Theorem 1. Assume $D'\ge1$. Set
$$
 V=\frac1{D'+1}\sum_{l=0}^{D'} h_{i_l},\qquad
 W_*=\frac1{D'+1}\sum_{l=0}^{D'}g_{N-i_l}.
$$
All pairs are ordered, so $\langle V,W_*\rangle=\zeta$. The two vectors have norm at most one, are exchanged by time reversal, and are odd under exchanging the two strands with the signs reversed and the pin held fixed. Their conditional means given $t,X$ vanish. For these tests we have
$$
 \langle V,\mathcal G V\rangle,\ \langle W_*,\mathcal G W_*\rangle
 \ \le\ \frac{14(1-\zeta)}{(D'+1)^2}.                         \tag{7a}
$$

Indeed put $f_l=h_{i_l}$. These are successive conditional means of the same sign with respect to decreasing future information, by §2. Orthogonality of conditional differences gives
$$
 \sum_{l<D'}\|f_l-f_{l+1}\|^2=\|f_0\|^2-\|f_{D'}\|^2\le1-\zeta.
$$
For a colour projection write $r_l=(1-P)f_l$, $v_l=\|r_l\|^2$. Step 1 applied conditionally on the exterior and then Cauchy–Schwarz give
$|\langle r_l,r_j\rangle|\le e^{-|l-j|}\sqrt{v_l v_j}$ for distinct indices. Consequently
$$
 (1-e^{-1})(v_l+v_{l+1})
 \le\|r_l-r_{l+1}\|^2\le\|f_l-f_{l+1}\|^2 .
$$
Sum over edges to bound $\sum_l v_l\le (1-\zeta)/(1-e^{-1})$. Summing the full covariance matrix by $2\sqrt{v_l v_j}\le v_l+v_j$ gives
$$
 (D'+1)^2\|(1-P)V\|^2
 \le (1+2/(e-1))\sum_l v_l
 < \tfrac72 (1-\zeta)
$$
when $\zeta<1$ (use $e>27/10$). The remaining three moves fix the tests, since the times lie between $N/4$ and $3N/4$. Sum over four colours and reflect to obtain (7a). This calculation uses the finite slab scores themselves. The conditional contraction at four-step multiples removes any need to count links or to insert a logarithmic spacing penalty.

Write $E_{\mathcal G}$ for spectral projections. The zero space consists of functions of $t,X$ by the full-cycle minorization above. For every $s>0$ the spectral theorem and Cauchy–Schwarz give
$$
 \boxed{\left|\zeta-\langle V,E_{\mathcal G}((0,s))W_*\rangle\right|
 \le\frac{14(1-\zeta)}{s(D'+1)^2}.}                           \tag{7b}
$$
At $s=2800/(D'+1)^2$ the error is $\le1/200$. For fixed $s$ it is $O_{M,b,s}(N^{-2+5c}(\log N)^{5pc})$ on the actual schedule. The low contribution is the difference of the squared norms of the projected $(V+W_*)/2$ and $(V-W_*)/2$. Its sign has been retained. The cutoff is sharp in the sense of an indicator function, with no claim of optimal constants.

A concrete sufficient estimate for ruling out the simultaneous obstruction of §5.3 would be
$$
 \|V\|^2\le (D'+1)^2\langle V,\mathcal G V\rangle/200
$$
for the displayed score averages at one of the candidate sizes in each bad band. Cauchy–Schwarz and reversal give $\zeta\le\|V\|^2$, so (7a) would imply $\zeta\le7/107<77/1000$. Establishing this restricted variance bound requires control between colours. The within-colour estimates above go in the other direction.

## 4. A numerical bound on the contribution of fast modes (D)

**Theorem 2.** Keep the same endpoints $a,b_*$ and scores. This time marginalize the signs, time links and both exterior pieces. At fixed $t,X$ the retained law is proportional to
$$
 S_a(X,Y_a)\left(\prod_{j=a+1}^{b_*} B_1(Y_{j-1},Y_j)\right) S_a(Y_{b_*},X).
$$
The marginal of $t,X$ is still the one in §2. Starting the numbering at zero on the left, let $P_o,P_e$ average the odd and even sites respectively conditional on the rest, including $t,X$. Write
$$
 d=(b_*-a)/2=3N/8,\quad U=P_oP_eP_o,\quad R_0=1-U,\quad
 v_\pm=(f\pm g)/2.
$$
These projections and $U$ act on the retained path. Let $\mu_\pm$ be the spectral measures of $R_0$ on $v_\pm$, and $\nu=\mu_+-\mu_-$. Then $\|\nu\|_{\rm TV}\le1$ and $\nu(\{0\})=0$. For any polynomial of degree at most $d$,
$$
 \int p(s)\,d\nu(s)=p(0)\zeta .                                \tag{8}
$$

Indeed $U$ is a positive self-adjoint contraction. Equality in the successive norm contractions forces every fixed vector to be fixed by both projections. Given $t,X$ the density is strictly positive relative to product, so a function of both the odd sites alone and the even sites alone is constant on the fibre. The two scores are centered on it. Polarization gives $\nu(E)=\langle f,\mathbf 1_E(R_0)g\rangle$ on the real Hilbert space and $\mu_+([0,1])+\mu_-([0,1])=(\|f\|^2+\|g\|^2)/2\le1$.

For (8), $P_o$ fixes $f$ and $g$. Averaging an individual parity has a product conditional law and enlarges the current prefix of dependence by at most one site. While the incoming prefix misses the last site, the last site's own draw can be omitted. The reduced orthogonal projection then fixes $g$, so the pairing is unchanged. From $f$, at most $2j$ effective parity updates occur in $U^j$, hence $\langle U^j f,g\rangle=\zeta$ up to and including $j=d$. This proves (8).

For $0<B<1$ take
$$
 p_B(s)=\frac{T_d((1+B-2s)/(1-B))}{T_d((1+B)/(1-B))}
$$
where $T_d(\cos\theta)=\cos(d\theta)$. It lies in $[0,1]$ on $[0,B]$. On $[B,1]$ its absolute value is at most $\operatorname{sech}(2d\,\operatorname{artanh}\sqrt B)\le2e^{-2d\sqrt B}$ by the hyperbolic cosine identity. For $N>8$, $B=64/N^2$ gives
$$
 L_I=\int_{(0,64/N^2)} p_B(s)\,d(\mu_+-\mu_-)(s),\qquad
 \boxed{\left|J_N/\mathcal Z_+-(1-91L_I)\right|
        \le182 e^{-6}<91/200.}                              \tag{9}
$$
Thus $L_I\le1/200$ suffices with normalized margin at least $9/100$. A failed interval forces $L_I>1/91-1/200$. These are uniform, including arbitrarily narrow windows and unbounded tilts. The estimate concerns a **filtered** contribution. It gives no bound of this size on the mass of the high band without the polynomial. The signed difference on the low band remains intact. In units of spacing $\ell/N$ the band is $s/(\ell/N)^2<64/\ell^2$ for a resampling generator. It cannot be identified with a particle mass interval. Compare the different signed seam tests in `LocalBlockEquationForTheSignedWilsonReturns4D.md`, lines 581–665, and `SignedSeamSpectrumAndTheCriticalWilsonWindow4D.md`, lines 456–507.

### A constructive estimate to seek on the remaining part (O)

One sufficient target uses currents obtained by conditional integration. For $w$ in the retained space seek
$$
 P_o(1-P_e)w=v_+,\qquad \|(1-P_e)w\|^2\le (d+1)^2/100.       \tag{10}
$$
The first relation means that the mean over the odd sites of a function with zero mean over the even sites realizes the symmetric source. It is legitimate to use a small residual as quantified below. No lower bound on a global spectral gap is required.

To see the cost, use the nonnegative polynomial of degree $d$
$$
 q(s)=\frac{1-T_{d+1}(1-2s)}{2(d+1)^2s},\qquad q(0)=1.
$$
Writing $s=\sin^2\theta$ gives $q=\sin^2((d+1)\theta)/((d+1)^2\sin^2\theta)$, hence $0\le q\le1$ and $s q(s)\le(d+1)^{-2}$. On the range of $P_o$ the operator $D_0=P_o(1-P_e)$ has $D_0D_0^*=R_0$ there, with domain for $D_0$ the full space. Therefore $\|q(R_0)^{1/2}D_0\|\le1/(d+1)$. For any trial $w$, (8) now gives the signed inequality
$$
 \zeta\le
 \left(\|v_+-D_0 w\|+\frac{\|(1-P_e)w\|}{d+1}\right)^2
 -\|q(R_0)^{1/2}v_-\|^2.                                    \tag{11}
$$
This keeps the negative contribution. Equation (10) implies (1) even if the subtraction is dropped. At a fixed cutoff an exact solution exists by the positive product minorization of the parity sweep on each fibre. On a compact $t$ interval the fixed-size minorization is uniform in $X,t$, so one can take $w=D_0^*R_0^{-1}v_+$ on the centered range. Its growth with $N$ is the issue. Applying (11) to a trial current needs only conditional means and quadratic integrals. A trial with norm error plus scaled cost $\le1/10$ suffices. Neither (4) nor (9) establishes that inequality.

## 5. Feeding the signed estimate into the cold ladder

### 5.1 A positive lower bound at common sides (S and D)

#2882:1514–1546 `su2_coldCoupling_upto_first_rung` states $\forall\,0\le t\le32957/100000,\ \exists n>0$ cold. Keep the size inside its proof. Lines 1539–1546 bound the centered form with allowance $804/10000$ on spatial side four. In #2851:153–173 `projectedTotals_lt_of_centred` and `eventually_excited_le_of_wilson` give, eventually in the truncation degree at each fixed $t$, normalized trace minus one at time two at most that allowance. Lines 130–145 use
$$
 1+804/10000\le1+1549/20000+(1549/20000)^2/2\le e^{1549/20000}.
$$
The limit theorem there (`FirstRungOfSU2FromTheNormalisedTraceOfTheSliceAtTheTimeTwo4D.lean`:67–74) thus gives $A(t,2)\le1549/10000$. Only pointwise removal of the degree cutoff is needed.

Here is a useful size estimate for **every** $n>0$ with $A(t,n)<31/200$, $t\ge0$. Put $d_0=32/5$. By #2850:872–905,922–934, for fixed coupling
$$
 d_0 A(t,2^j n)\le(d_0 A(t,n))^{2^j},\qquad
 A(t,n)<1/10\ \Longrightarrow\ A(t,2n)\le35/1000.
$$
Now $d_0(31/200)=124/125$ and $(124/125)^{64}<64/100$. Thus $A(t,64n)<1/10$, $A(t,128n)\le35/1000$, and
$$
 A(t,256n)\le(32/5)(35/1000)^2=49/6250<1/80.                 \tag{12}
$$
The same bound persists at every further dyadic doubling by the first inequality. With $n=2$, this proves, for $N=512\cdot 2^k$, **every** $k\ge0$, every nondegenerate interval $I\subset[0,32957/100000]$, and every $r\in\mathbb R$,
$$
 \boxed{J_N(I,r)\ \ge\ \frac{3996}{6250}\int_I e^{-rt}H(t)^2\,dt>0.} \tag{13}
$$
Indeed $46F-45H^2=H^2(46e^{-A}-45)\ge H^2(1-46A)$. Also `SwapDefectEnlargement.lean`:1243–1247 `carrier_far` gives $A(t,N)\le1/700$ for every integer $N\ge16384$ throughout this same interval, so there the factor can be $654/700$.

The zero-error center starts at $b+pc\log(b/c)\ge 2c+pc\log 2>0.425$, already outside (13). A finite initial correction is allowed. Nothing in (13) reaches arbitrarily late centers. The handoff [Cold interval and second rung](HANDOFF_2026-12-27_COLD_INTERVAL_AND_SECOND_RUNG_OF_SU2.md), lines 12–23 and 120–166, distinguishes the first interval from the paper/enumeration/numerical work on $[0.48890,0.48892]$. The latter still uses an outstanding premise in the source described there. I do not use that report as a checked extension.

### 5.2 A single doubling after root 1501 (D)

At a selected $t$ in (1), #2850 immediately gives
$$
 A(t,2N)\le (32/5)(1/45)^2=32/10125<1/80.                     \tag{14}
$$
In fact `ColdSetStructure4D.lean`:111–115 gives a whole cold interval at $2N$ for nonnegative $t'$ with
$$
 |t'-t|\le\frac{1/80-32/10125}{384(2N)^4}.
$$
Take $j$ past the exceptional prefix and large enough that $\rho_{m+j}\le c$ always. With $t_{m+j}$ selected in the old windows, set
$$
 M'=2^{j+1}M,\quad b'=b+jc\log2,\quad e'_m=t_{m+j}-t_{m+j}^0.
$$
The new center equals $t_{m+j}^0$, $|e'_m|\le\rho_{m+j}$, and (14) holds at every new base $2^m M'$. This proves all four clauses of `ColdSchedule`. If instead a direct bound on $\zeta$ is sought, the weaker $\zeta\le1/13$ makes the integral of $e^{-rt}(7F-6H^2)$ nonnegative by the same summation as (2). Selection gives $A\le\log(7/6)<31/200$ since $1+31/200+(31/200)^2/2>7/6$. Now (12) works with enlargement 256. This last argument changes the size at which a genuine 46–45 window is obtained.

### 5.3 Simultaneous obstruction on the real trajectory (D)

There is a consequence stronger than failure at one pin or one rung. Suppose **no** positive-base cold schedule exists. Fix any $b\ge2c$. For each integer $J\ge1$ there is a $\delta_J\in(0,1/J]$ and arbitrarily large $m$ such that **throughout** $|t-t_m^0|\le\delta_J$,
$$
 A(t,n)\ge31/200\quad\text{for every integer }1\le n\le 2^{m+J}.       \tag{15}
$$
To prove it take $M=8192\cdot2^J$. If for each width $1/q$, $q\ge J$, every sufficiently late rung admitted a successful subinterval in that band, choose increasing thresholds for $q$ and use width $1/q$ from its threshold until the next. This gives (1), a contradiction. Thus for some $q$ infinitely many rungs admit no such interval. Take $\delta_J=1/q$ and discard any rung meeting negative $t$. A strictly positive integrand even at one point for $r=0$ would give a successful interval by continuity. If any $n$ in (15) had $A<31/200$, (12) followed by `carrier_far` at $2^m M\ge32\cdot256 n$ would give $A\le1/700$ there and strict positivity. This proves (15).

Choose increasing $m_J\ge J$ among these rungs. At every such band and all its subintervals with any tilt, for each $8\mid n$ in (15) with $n>8$,
$$
 \zeta\ge\tanh(31/400)>77/1000,\qquad
 L_I>72/1000.                                                 \tag{16}
$$
For the strict rational inequality use $e^{31/200}>1+31/200+(31/200)^2/2$ in $(e^x-1)/(e^x+1)$. For $n\ge2^{m_J}$ the constants in (5) can be taken independent of $J$ because $u\le c\log n+pc\log\log n+O_b(1)$. Thus the score pairing **after any $7n$ permitted moves** stays above $77/1000-o(1)$ simultaneously over this entire size range and all tilts. For $n=2^{m_J}L$ with any fixed integer $L\ge1$, the spatial side in spacing $\ell/2^{m_J}$ is $2L\ell$. This rules out an explanation of failure confined to an isolated box size. It does not give a common positive lower bound on the widths $\delta_J$.

The concrete next target is to exclude (16) for these simultaneous sizes. For example, (11) with a trial error plus scaled norm at most $27/100$ gives $\zeta\le0.0729$ and contradicts (16) even without the negative term. It suffices to achieve this on one size per candidate bad band. The uncontrolled quantity is the conditional integration cost on the **joint** paired Wilson law. Neither single-colour mixing nor convergence of sweeps at each finite cutoff controls it uniformly.

## 6. From this same trace to physical energy

The [earlier transfer ledger](WILSON_TRANSFER_FROM_PERIODIC_TRACES_TO_PHYSICAL_ENERGY_2026-12-27_C51D01_6F42.md), §§1–9, treats the finite-period, all-time, leakage and reconstruction arguments separately. Here is a direct passage with the constants of the signed test and a compactness construction that also identifies possible losses of states.

### 6.1 Transfer and vacuum (D)

On $L^2(\mu)$ the unaveraged temporal kernel is the product of exponentials of real Euclidean inner products of the real and imaginary matrix entries of the two link matrices. For each link the feature is the direct sum of tensor powers of the entries with coefficients $\sqrt{t^j/j!}$. Tensor over the links and multiply by $e^{tV/2}$. The feature has bounded squared norm on this finite slice. Average the feature independently at each endpoint over the local gauge group. Invariance under simultaneous transformation turns the two integrals into the one relative integral in §2. Thus $K=L^*L$ for the Hilbert–Schmidt map $L$ integrating against the averaged feature. In particular $K$ is positive trace class and its one-step trace is the integral of the diagonal. Splitting longer products into two Hilbert–Schmidt factors gives the other cyclic traces by Fubini.

The kernel is strictly positive and continuous. A real top eigenfunction cannot change sign, since replacing it by its absolute value would strictly increase its Rayleigh quotient. The eigenfunction equation then gives an everywhere positive representative $\Omega$ of unit norm. A second orthogonal real maximizer would have to change sign. Reality gives simplicity also on complexification. The range lies in the gauge-invariant space, and the orthogonal complement of that space is killed. No constant-function identification of the vacuum is used. With top eigenvalue $\lambda_0$ write
$$
 T=K/\lambda_0,\quad Q=1-|\Omega\rangle\langle\Omega|,\quad
 R_j=\operatorname{Tr}(T^j Q),\quad Z(j;S)/\lambda_0^j=1+R_j.
$$
The symbol $R_j$ here is an excited trace, unrelated to the resampling constants. At half period $n$ on $(2n)^3$,
$$
 \log(1+R_n)\le A(t,n)=2\log(1+R_n)-\log(1+R_{2n})
            \le 2\log(1+R_n).                               \tag{17}
$$
This follows from $0\le T\le1$. Thus (15) forces $R_n\ge e^{31/400}-1$ simultaneously, with **no** inference of a lower bound on any individual excited eigenvalue from this sum.

### 6.2 The gap estimate conditional on successful intervals (D)

Keep the old index $i$ on the successful tail, $N_i=2^i M$, $t_i=t_i^0+e_i$, $e_i\to0$, $e_i\ge-c$, $a_i=\ell/N_i$ with $\ell>0$ calibrated independently. Equivalently the shifted schedule (14) uses twice this reference length to keep the same spacing. Write $y_i=b/c+i\log2$ and $\Lambda=(M/\ell)e^{-b/c}$. Then
$$
 a_i=\Lambda^{-1}e^{-t_i/c}y_i^p e^{e_i/c}
     \sim\Lambda^{-1}e^{-t_i/c}(t_i/c)^p .
$$
This specifies the sampled scale. It does not derive physical scale matching. See #471:144–157 and #492:610–620.

At this fixed $t_i$ take $H_i=2^kN_i$ and spatial side $2H_i$. Define
$$
 q=d_0\log(46/45)\le32/225<1.
$$
At the selected point use the exact logarithm in §1. #2850 and (17) give, with $T_i$ at this spatial volume,
$$
 A(t_i,H_i)\le q^{2^k}/d_0,\quad
 R_{H_i}\le e^{A(t_i,H_i)}-1\le q^{2^k},\quad
 \boxed{\|T_i^j Q_i\|\le q^{j/N_i}\quad(j\ge0).}              \tag{18}
$$
For the middle step use $e^x-1\le2x$ on $[0,1/2]$. For the last, each nonvacuum eigenvalue to power $H_i$ is bounded by the trace, then take the $H_i$-th root. No temporal fitting or bound on the number of modes is needed. If one starts only with a cold base at $1/80$, replace $q$ by $2/25$ at that base.

### 6.3 Period, observable class and volume order (D)

A bounded gauge-invariant slab insertion $F$ of width $w$ defines the operator $A_F$ by inserting the function in the $w$-step integral divided by $\lambda_0^w$. If $|F|\le W_F$, domination by $W_F T^w$ on absolute values gives $\|A_F\|\le W_F$. Use the actual reflected adjoint, obtained by reversing the path, inverting the time links and conjugating the test. For two equal-width insertions (pad on the vacuum end as needed), period $P$, separation $j$ and $s=P-2w-j\ge1$, the pair and mean are
$$
 \frac{\operatorname{Tr}(A_F^*T^j A_G T^s)}{1+R_P},
 \qquad \frac{\operatorname{Tr}(A_F T^{P-w})}{1+R_P}.
$$
Let $C_P$ subtract the product of the conjugate first mean and second mean, and put $v_F=QA_F\Omega$. Then
$$
 |C_P(F,G;j)-\langle v_F,T^j v_G\rangle|\le6W_FW_G R_s .       \tag{19}
$$
Split $T^s$ into the vacuum projection and a positive term of trace $R_s$. The normalization costs at most $R_P$ in the same units. The two errors in means together cost at most $4R_{P-w}$. Monotonicity proves (19), including at $j=0$.

One legitimate order is $P\to\infty$ at fixed space and cutoff for each $j$, then $k\to\infty$ along a common spatial subsequence at that cutoff, then $i\to\infty$. For fixed local bounded tests at fixed cutoff a diagonal subsequence for countably many pairings exists by boundedness. Uniqueness of a Gibbs limit is not needed. Alternatively take the actual cubes $P=2H_i$, $k=K(i)\ge i$. For fixed physical widths and separations, $s\ge H_i$ eventually. With $\log^+ W_{F,i}=o(1/a_i)$ for every fixed test, (18) makes the error in (19) vanish, since $2^{K(i)}\ge2^i$. This joint choice also sends the physical side to infinity. It does not prove interchangeability of arbitrary limits.

For comparison, #667:276–279,381–411,435–462 `mc_rung` is for finite real linear combinations of ordered test words with local continuous gauge-invariant, cell-reflection signed and integer-time translation covariant fields. For a cold $N$, $H=2^k N$, common locality radius $r_0$, test radius $R_1$ and lower time $t_1$, it requires $(r_0+1)a\le t_1$ and $2R_1+(4r_0+4)a+ja\le Ha$. The bound has $(17/20)^{j/N}\max(V,0)+12W^2(17/20)^{2^k}$. See also #664–665 and the transfer ledger §1.4 for the different two-slice and window classes. Equation (18) is derived from the spectrum of the exact Wilson kernel. Taking $j\to\infty$ at fixed periodic geometry in #667 would be invalid.

### 6.4 Constructing the surviving time sector, even before OS identification (D)

Here is a compactness statement for the actual Wilson vacuum vectors. It does not assume convergence to a semigroup. Take any countable list of gauge-invariant slab sequences with $\sup_i\|v_{\alpha,i}\|<\infty$ for each label (a uniform bound on the reflected diagonal plus a vanishing (19) suffices). Include the vacuum separately. On the centered space use $X_i=T_i^{1/a_i}$ by continuous functional calculus, assigning zero to the kernel. Form matrix measures on $[0,1]$
$$
 \mu_{\alpha\gamma,i}(B)=\langle v_{\alpha,i},
      \mathbf 1_B(X_i)v_{\gamma,i}\rangle .
$$
Their variations are bounded by the product of the two vector norms by Cauchy–Schwarz on partitions. Extract one subsequence on the countable pairs and a countable dense family of continuous functions, then extend by uniform approximation and represent by finite measures. Every finite matrix of limiting measures is positive by testing constant combinations against nonnegative continuous functions. Under (18) the support is contained in $[0,q^{1/\ell}]$ by testing continuous functions supported off this set.

Complete the finite sums of continuous vector-valued tests (finitely many label coordinates) in the integrated matrix form after taking its null quotient, **discarding the atom at zero**. Positivity follows first for simple functions on common partitions and then by uniform approximation. Multiplication by $x^\tau$ for $\tau\ge0$ defines a strongly continuous positive self-adjoint contraction semigroup there by dominated convergence. The vectors $x^\tau e_\alpha$ at positive rational $\tau$ already span densely after closure. Indeed integer powers approximate continuous functions vanishing at zero by polynomial approximation, and $x^{1/n}\to1$ in each retained diagonal norm. Add the one-dimensional vacuum as a direct summand fixed by the semigroup. For every fixed $\tau>0$,
$$
 \lim_i\langle v_{\alpha,i},T_i^{\lfloor\tau/a_i\rfloor}v_{\gamma,i}\rangle
       =\int_{(0,1]}x^\tau\,d\mu_{\alpha\gamma}(x),
$$
because $x^{a_i\lfloor\tau/a_i\rfloor}\to x^\tau$ uniformly on $[0,1]$. At zero the omitted atom is exactly the discrepancy with the limit of the Gram matrices. Equality there follows if the limiting positive-time diagonals tend to the limiting equal-time values. Equivalently for each label the upper limiting mass in $[0,\epsilon]$ must vanish as $\epsilon\downarrow0$, by continuous cutoffs. This is the high-energy tightness issue. No tightness assumption was used for positive times.

A sufficient survival test is a strictly positive liminf of one centered diagonal at **one positive physical time** with bounded equal-time norms. Then this sector has a nonzero centered vector. Conversely survival of any vector in the constructed centered sector forces some label to have a positive diagonal at some positive time, by positivity and density. With (18) the generator on this sector is multiplication by $-\log x$, bounded below by
$$
 m_*=\frac{-\log[(32/5)\log(46/45)]}{\ell}
      \ \ge\ \frac{\log(225/32)}{\ell}>0 .                    \tag{20}
$$
The vacuum is the unique fixed line. This is a conditional energy estimate on the surviving time sector. If all centered states disappear it says nothing about the existence of particles.

### 6.5 Physical identification still needed (O)

For the physical conclusion, construct a common normalized gauge-invariant Schwinger functional for a generating algebra of smeared positive-time words, including all cross terms, the empty word and the correct tensor reflection law. Require the convergence of the Gram, vacuum and translated pairings above with the same field renormalizations, including stability under time rounding. Require a positive surviving centered test, and that the span of these words and time translates is dense after the Osterwalder–Schrader null quotient. Then equality of all matrix elements gives a vacuum-preserving isometry on the span by polarization, onto by density, intertwining the semigroups by translation. This transfers (20) to that OS space. No density of a single measured channel has been inferred.

For a relativistic Yang–Mills conclusion one must also prove the Euclidean covariance and regularity, reflection positivity, local field reconstruction and physical gauge and normalization identities for that same limit, with positive energy and Poincaré covariance. With Lorentz-invariant joint spectrum in the forward cone the energy exclusion on the complement implies invariant-mass exclusion by boosts to rest, or arbitrarily small energies on a nonzero light ray. The construction in §6.4 alone supplies no such covariance or local field algebra.

#781:122–170 states its own conditional OS result at $\log(20/17)/\ell$ with `MCOffDiagOSHyp`, `DyadicRungFamilyConvergesTo` for all labels and orders on one strict subsequence, field bounds, reflection, shifts, shrinking locality, growing volumes and a cold base at each rung. #2908:1326–1395 `su2_complete_of_cold_schedule_with_furtherMixing` takes the cold schedule and further hypotheses. Among them are the annulus bounds, renormalization growth and normalization, and at lines 1382–1392 the joint excess variance, reflection, rotation, Ward, charge and expansion hypotheses. None follows merely from the signed comparison. The remaining obligations are separate even if (1) is proved.

## 7. The exterior session and the discrete band diagnostic

This section uses [the exterior variance paper](../III_WilsonCube_ExteriorVariance_20261227_23797073A7F5.md), §2, and [the moving-collar paper](../III_WilsonCube_TheMovingCollarAndTheCostOfOnePotential_20261227_23797073A7F5.md), §§1–4 at `beb73b709b`. I checked the underlying definitions. The calculations here use the unrestricted Wilson law. No deletion of a bad event or replacement by a Gaussian measure is implicit.

### 7.1 What can actually be transported (S and D)

#1698:99–125,182–188 defines $S_s$ as the conditional expectation of the cube observable given the exterior at base sup distance $>s$, minus its full expectation. It depends only on bases of distance in $(s,s+2]$ for $s\ge1$. The observable is
$$
 f_\square=\frac1{48}\sum_{\text{24 faces}}\chi(U_p)
$$
by `ContinuumO4Restoration4D.lean`:629–645. #1790:47–52,108–131 uses the normalized Wilson pairing, with $V_s=\|S_s\|^2$, and $\langle S_s,S_R\rangle=V_R$ for $R\ge s$. #1793:51–86,173–185,238–249 and `RegionConditionalExpectation4D.lean`:179–193 use the normalizer obtained by integrating over the refreshed links at fixed exterior. At fixed coupling and cube side the projections $P,Q$ **retain**, respectively, the even and odd collars
$$
 s+2l<\operatorname{dist}_\infty(0,\text{base})\le s+2l+2,
$$
refreshing everything else. Thus $X=t s^4 S_s$, $PX=X$, $QX=t s^4 S_{s+2}$ by conditional nesting and the collar property. Here
$C=PQP$ acts on $\operatorname{ran}P$ and $B=1-C$. The source's `step` is $(P+Q)/2$, not $C$. The moving-collar paper's (S1)–(S2) give the change of spectral variable $b=4u(1-u)$ with lower-branch weight $(1+\sqrt{1-b})/2$. The two projections' common range is constants, since the retained sets are disjoint and the finite density is strictly positive. Hence the centered $X$ has zero atom at $b=0$. Its spectral **mass** is $t^2s^8 V_s$, without division by $\|X\|^2$.

At fixed $t$ the opposite-sign branch of §2 has probability $F/(H^2+F)$. Concatenating the strands gives exactly the single cube of side $2N$, including all time links, with normalizer $F$. The equal-sign branch gives two independent rectangular tori, normalizer $H^2$. This identifies a law only at matched sizes. The exterior session's physical diagonal has side $2^{1+2j}M$ at spacing $\ell/(2^jM)$. Root 1501's input full side at rung $j$ is $2^{1+j}M$. The former is reached by $j$ additional infrared doublings at unchanged coupling, not by equating the two sizes.

Transporting the radial masks separately on the glued components leaves the component label fixed. The topology statistic $\sigma\omega$ then lies at $B=0$ and every time difference annihilates it. Neither the four-colour sweeps of §3 nor the parity averages over pairs of spatial slices of §4 are these radial projections.

There is a second exact transport, of the **scalar**. On the full torus at $2N$, $N$ even, put $L=K^{N/2}$ and read four successive quarter slices $x,y,u,v$. Set
$$
 A_1=L(x,y)L(u,v),\quad A_2=L(x,v)L(u,y),\qquad
 Y=\frac{A_1-A_2}{2\sqrt{A_1 A_2}} .
$$
Their joint density relative to four slice Haar probabilities is $A_1A_2/F$. A quarter turn interchanges $A_1,A_2$, so $\mathbb E_F Y=0$. Both $\int A_i^2=H^2$ by symmetry, while $\int A_1A_2=F$. Therefore
$$
 \|Y\|_F^2=\frac{H^2/F-1}{2},\qquad
 \boxed{J_N=\int_I e^{-rt} F(t)\big(1-90\|Y\|_F^2\big)\,dt.}   \tag{21}
$$
In particular the tilt here uses $F$, not $Z_+$. This is a genuine diagonal on the single unrestricted measure. It involves a ratio on four entire slices, with no uniform sup bound supplied. A mask estimate on $X$ cannot be used on $Y$ by changing a scalar. A radial approach to $Y$ would also have to control $\|(1-P)Y\|^2$ and all spectral mass of $PY$, including high modes.

### 7.2 The discrete test and the exact endpoint cost (D)

For either pair of projections on its own law, let $B=1-C$ on the first range, $D_n=C^n-C^{2n}$ and $f_X(k)=\langle X,C^k X\rangle$. The proposed discrete identity is exact. Expanding the square gives
$$
 \|D_n X\|^2=f_X(2n)-2f_X(3n)+f_X(4n).
$$
Indeed the multiplier of $D_n$ is $z(1-z)$, $z=(1-b)^n$. On $[1/n,2/n]$ for $n\ge4$ one has $1/16\le z\le e^{-1}$. The lower endpoint follows because $n\log(1-2/n)$ increases, by $\log(1+x)\le x$ at $x=2/(n-2)$. Thus the **norm** multiplier is at least $h_0=(1-e^{-1})/16$ and its square at least $h_0^2$. For $n_0\ge4$ integral and $n_l=2^l n_0$, bounds $\|D_{n_l} X\|\le K_0 s^4/n_l^2$ for $0\le l\le L_0$ imply
$$
 F_B(2/n_0)\le \mu_X([0,1/n_{L_0}))+
 \frac{K_0^2 s^8}{15 h_0^2}(2/n_0)^4,\qquad
 F_B(v)=\mu_X([0,v]).                                       \tag{22}
$$
Sum the squared estimates, covering the bands with possible shared endpoints. Rounding $n_0=\lfloor2/v\rfloor$ costs at most $(5/4)^4$ for $0<v\le1/2$, provided the required integer estimates are available. For the bottom mass a sufficient separate observable is $16\|C^{n_{L_0}}X\|^2$, since $(1-1/n)^n\ge1/4$ for $n\ge2$. Eliminating the zero atom at a fixed volume does not give a uniform bottom estimate. The Poissonized expression is the same spectral calculation with $z=e^{-tb}$, where here $t$ denotes update time, and lower multiplier $e^{-2}-e^{-4}$. Its power series mixes whole alternating histories.

One can charge both ends without expanding the three large terms independently. The exact expression is
$$
 \Delta=S_s-S_{s+2},\quad BX=t s^4 P\Delta,\qquad
 \|D_n X\|^2=t^2s^8\sum_{i,j=0}^{n-1}
       \langle P\Delta,C^{2n+i+j}P\Delta\rangle .
$$
This follows by factoring $1-C^n$. Each summand is nonnegative. For example a bound $t^2\langle P\Delta,C^{2n}P\Delta\rangle\le K_0^2 n^{-6}$ suffices by monotonicity. This is a genuine diagonal estimate still to prove. In §4 the corresponding differences are $f-P_e f=h_a-h_{a+1}$ and $g-P_e g=g_{b_*}-g_{b_*-1}$, by the endpoint Markov property and conditional nesting. Their projected cross terms need not be nonnegative.

### 7.3 A signed cancellation that does transfer (D)

For the exterior law take $x=S_s,\ y=S_{s+4d}$ for an integer $d\ge1$. Then $Px=x,Py=y$ and
$$
 \langle C^j x,y\rangle=\langle x,y\rangle=V_{s+4d}
 \qquad (0\le j\le d).                                     \tag{23}
$$
Group all links by their base collars, with the interior integrated into the first collar weight. The positive Wilson density factors between neighbouring collars since the bases of the links in each plaquette differ in sup distance by at most one. Conditioned on one parity the remaining collars are independent. Starting at collar zero, each effective refresh enlarges the prefix of dependence by at most one collar. Any draws outside the prefix can be omitted in evaluating that projection, leaving a conditional average that fixes the terminal test until contact. This is the prefix proof of (8) on the new law. There are $2d$ collar steps to the target. Degenerate empty terminal collars give zero. Compare the reflection version #1793:196–244. The same argument works on rectangular periodic tori with the corresponding periodic distance. On the retained pair law use instead $x=f,y=g,C=U$ and (8).

For both choices and $n\ge1$ this gives the unconditional bound
$$
 |\langle D_n x,D_n y\rangle|
 \le 16 e^{-d^2/(4n)}\|x\|\|y\|,\qquad
 \langle D_n x,D_n y\rangle=0\quad(4n\le d).                 \tag{24}
$$
Indeed if $Z_k$ is a binomial $(2k,1/2)$ variable minus $k$, expansion of $\cos^{2k}(\theta/2)$ gives $C^k=\mathbb E\,T_{|Z_k|}(2C-1)$. The terms of degree at most $d$ have unchanged pairing. Each remaining term changes it by at most $2\|x\|\|y\|$. From $\mathbb E e^{tZ_k}=\cosh(t/2)^{2k}\le e^{kt^2/4}$ the two-sided tail is $\le2 e^{-d^2/k}$. Combine $k=2n,3n,4n$ with coefficients $1,-2,1$. This proves (24) with the cancellation intact.

Charging the unit increments on both ends gains an extra inverse-square factor. In the same notation,
$$
 |\langle Bx,C^n By\rangle|
 \le \frac{4000}{(n+2)^2} e^{-d^2/(2(n+2))}\|x\|\|y\|.       \tag{25}
$$
To verify it put $k=n+2$, $p_{k,j}=4^{-k}\binom{2k}{k+j}$, zero outside its range. For $|j|\le k$, $r_k=2(k^2-j^2)/(k(2k-1))$ gives $p_{k-1,j}=r_k p_{k,j}$. Thus the coefficient of $T_{|j|}$ in the signed sum over integer $j$ for $B^2 C^n$ is
$p_{k,j}[(1-r_k)^2+r_k(r_{k-1}-r_k)]$, using the polynomial expression for $r_{k-1}$ even at $|j|=k$ where $r_k=0$. For $k\ge2$, $0\le r_k\le2$, $|1-r_k|\le 1/k+2j^2/k^2$, and direct subtraction gives $|r_k-r_{k-1}|\le4/k^2+32j^2/k^3$. Hence the absolute coefficient is at most $100p_{k,j}(1+j^4/k^2)/k^2$. The coefficients sum to zero. Subtract the constant pairing and use (23). With $A=d^2/k$, integrating the preceding binomial tail gives
$\mathbb E[(1+Z_k^4/k^2)\mathbf 1_{|Z_k|>d}]\le2(3+2A+A^2)e^{-A}\le20e^{-A/2}$.
The factor of two for the changed pairing yields (25).

Both (24) and (25) are **cross** estimates. In particular exact zero of the signed second difference through the propagation horizon on the paired path is compatible with a large $\zeta$. It cannot be used in (22) as a squared norm.

## 8. A signed derivative on a common slab and the first failed rung (D)

There is a more direct connection with exterior prediction. It uses a **rectangular** Wilson measure. No identification of an alternating transition kernel with physical time is required.

### 8.1 Exact change of density

Take $4\mid N$, with $H,F$ as in §1 and $Z_{3N}=\operatorname{Tr}K^{3N}$ on the same spatial slice. Retain the path between two time slices $x,y$ at $-N/4,N/4$ relative to the origin, including every intermediate link and the end spatial links. Denote the normalized half-period and full-period laws by $\mathbb P_H,\mathbb P_F$. The half-period torus has dimensions $N,2N,2N,2N$. On the **retained slab** the Radon–Nikodym derivative is
$$
 D=\frac{d\mathbb P_F|_{\rm slab}}{d\mathbb P_H|_{\rm slab}}
   =\frac{H}{F}\frac{K^{3N/2}(x,y)}{K^{N/2}(x,y)}.
$$
The common path weight cancels and the two missing arcs have exactly the displayed lengths. Under $\mathbb P_H$ the endpoint density is $K^{N/2}(x,y)^2/H$. Consequently
$$
 \mathbb E_H D=1,\qquad
 \boxed{\mathbb E_H D^2=\frac{H Z_{3N}}{F^2}\le e^{A/2}.}     \tag{26}
$$
The squared denominator cancels completely. For the last inequality divide every trace by the corresponding power of the same top eigenvalue. In these units $Z_{3N}\le F$ and $F\ge1$, so $H Z_{3N}/F^2\le H/\sqrt F$. The reverse density under $\mathbb P_F$ does not have this cancellation.

Translation invariance and the 24-face normalization give
$\partial_t\log Z=12\,\mathrm{Vol}\,\mathbb E f_\square$
on either torus. Each plane occurs four times and each of the six plane traces has one plaquette per site. Differentiation under the integral is valid on compact coupling intervals by boundedness of the finite action. In the rectangular law write $S_R^H$ for the centered cube conditional mean given the exterior of the ball of link bases of periodic sup radius $R$. For $1\le R<N/4$, $D$ is exterior measurable. Hence
$$
 \boxed{\partial_t A=-12(2N)^4
             \langle D-1,S_R^H\rangle_H .}                  \tag{27}
$$
This is an exact signed identity for the derivative of the logarithm behind root 1501. It uses the exterior variance, not the expected conditional variance inside the ball.

On $A>0$ put
$$
 G(A)=4\arctan\sqrt{e^{A/2}-1},\qquad
 Z_*=(D-1)/\sqrt{e^{A/2}-1}.
$$
Then $G'(A)=1/\sqrt{e^{A/2}-1}$, $\|Z_*\|_H\le1$, and
$$
 \partial_t G(A)=-12(2N)^4\langle Z_*,S_R^H\rangle_H,\qquad
 |\partial_t G(A)|\le12(2N)^4\sqrt{V_R^H}.                   \tag{28}
$$
One may integrate the continuity bound across zeros by applying it on components of $A>0$ and using $G(0)=0$. For a signed crossing below we stay strictly away from zero. Equation (28) is uniform in $t,N$ in the units displayed. It assigns a deterministic price to the outer observable. It does not upper bound the interacting predictor by the required power.

### 8.2 A necessary signed charge on a real step

Fix $b=2c$, zero errors, and take $M$ any sufficiently large power of two, $N_i=2^i M$. Add the starting value $t_{-1}=32957/100000$, then take $t_i=t_i^0$ for $i\ge0$. Each $0<t_i-t_{i-1}<1/6$. At the initial step use $2c+pc\log 2$, and for later steps use $c\log2+pc\log(1+(\log2)/2)$ as upper bound. If every $A(t_i,N_i)<1/10$, two doublings at fixed coupling give $\le49/6250$ on $4N_i$ by #2850. This is already a genuine cold schedule, and gives strictly positive signed windows at that enlarged base.

Otherwise take the first failed $i$, put $N=N_i$. At its left endpoint $A(t_{i-1},N)\le35/1000$ by #2850 if $i>0$, and by (13) and its underlying defect estimate if $i=0$. By continuity there is a subinterval $[l,u]\subset[t_{i-1},t_i]$ crossing from $35/1000$ to $1/10$ while remaining between the two bars (first arrival at the upper, last preceding visit to the lower). Thus for **every** allowed $R$,
$$
 -12(2N)^4\int_l^u\langle Z_*,S_R^H\rangle_H\,dt
 =G(1/10)-G(35/1000)>1/3.                                   \tag{29}
$$
For example $\sqrt{e^{1/20}-1}>223/1000$ and $\sqrt{e^{7/400}-1}<134/1000$ using $1+x\le e^x\le1/(1-x)$ on this range. Use $x-x^3/3\le\arctan x\le x$ on the two rational endpoints. In particular at some **one** coupling $t\in[l,u]$,
$$
 -\langle Z_*,S_R^H\rangle_H>1/[6(2N)^4]
       \quad\text{simultaneously for all }1\le R<N/4.        \tag{30}
$$
The left side is independent of $R$ by (27). This step preserves the signed integral before extracting a point. The physical spacing is fixed within the step. The coupling need not be the center, so (29) is a first-failure test, not itself a root 1501 window.

### 8.3 A discrete, scale-by-scale consequence with both endpoints charged

Run the actual annular projections of §7.1 **on this rectangular torus**. This extension is a paper argument. The density still has only neighbouring collar interactions. The proof of the collar property is unchanged since the cube is interior and every plaquette meeting the interior has all link bases within two additional layers. No assumption of spherical symmetry enters. For $1\le s\le N/16$, choose
$$
 d=\left\lfloor\frac{N/4-s-2}{4}\right\rfloor,\qquad
 m=1+\lfloor d/3\rfloor .
$$
For $0\le j\le d$ the prefix proof of (23) gives
$\langle C^j S_s^H,Z_*\rangle_H=\langle S_s^H,Z_*\rangle_H$.
In fact all incoming prefixes before these updates are strictly short of the terminal time slices, even counting the collar width, and one need not assume $P Z_*=Z_*$. Write $B=1-C$. Take the polynomial
$$
 p(b)=\left(\frac{1-T_m(1-2b)}{2m^2 b}\right)^3,\qquad
 p(0)=1,\quad 0\le p(b)\le\min(1,(m^2 b)^{-3}).
$$
Its degree is $3(m-1)\le d$. Hence at the coupling from (30),
$$
 \|p(B)S_s^H\|_H\ge |\langle p(B)S_s^H,Z_*\rangle_H|
    >1/[6(2N)^4].                                           \tag{31}
$$

Let $n_*$ be the greatest power of two at most $m^2$, eventually at least four. On this very same law and with $S=S_s^H$ **unscaled**, define
$$
 K_{\rm obs}=\max\left\{n_*^2\|C^{n_*}S\|,\quad
       \max_{4\le n\le n_*,\ n=2^l} n^2\|(C^n-C^{2n})S\|\right\}.
$$
The first term pays for the low endpoint. Then
$$
 \boxed{\|p(B)S\|\le34\,K_{\rm obs}/m^4+8/m^6.}              \tag{32}
$$
Indeed on $b<1/n_*$ the norm is bounded by $4K_{\rm obs}/n_*^2\le16K_{\rm obs}/m^4$. On $[1/n,2/n]$ the norm is at most $(n/m^2)^3 K_{\rm obs}/(h_0 n^2)$ by the discrete test. Assign shared endpoints to one band only. The orthogonal squared norms sum using $\sum n^2\le4n_*^2/3$. Since $16^2+4/(3h_0^2)<34^2$, this gives the first term. On $b>1/2$ use $8/m^6$ and $\|S\|\le1$ by conditional variance of the bounded cube. This charges all frequencies, without a logarithm or a common inverse potential.

Since $m\ge N/96$ for large $N$, (31)–(32) imply, for every sufficiently large failed base and every such $s$ at that crossing,
$$
 \boxed{K_{\rm obs}\ >\ 1/(12\cdot34\cdot192^4).}             \tag{33}
$$
Here $8/m^6\le1/[12(2N)^4]$ eventually. In particular *either* the terminal diagonal *or* an actual signed band difference must exceed this scale. This conclusion uses no hypothesis on the interacting exterior predictor. It comes from a failure on the real ladder. For the session's $X=t s^4 S$, multiply the threshold for $K_{\rm obs}$ by $t s^4$.

**What would suffice.** A uniform bound $\|D_n X\|\le C_0 s^4/n^2$ on the indicated bands **and** $\|C^{n_*}X\|\le C_0s^4/n_*^2$ would give $K_{\rm obs}\le C_0/t$. It would rule out crossings at unbounded $t$ for this rectangular law. To conclude existence from that argument one also needs a start beyond the cutoff or exclusion of bounded-coupling failures. For example, if each of the finitely many earlier centers has some cold box, `carrier_far` allows one fixed large dyadic base for all of them. The running normalization in the exterior paper is different from a uniform bound with the original $t$ at every radius. The cube estimate alone supplies neither the rectangular result nor the bottom norm. A more economical target is the signed integral (29) with an upper bound below $1/3$, since it only reads the component along the explicit slab density contrast.

### 8.4 Uniform error for the signed integral itself, starting at zero coupling (D)

The last construction can be integrated without selecting any crossing. Fix $1\le s\le N/16$, use $d$ from §8.3, and set
$$
 b_N=(3\log N/d)^2<1
$$
for sufficiently large $N$ divisible by four. Use the Chebyshev polynomial $p_{b_N}$ of §4 **of degree $d$ from §8.3**. In this paragraph $B_z=1-P_z Q_z P_z$ acts on the rectangular law at coupling $z$, with the two radial masks, and $E_z$ denotes its spectral resolution. Extend $Z_*$ by zero wherever $A=0$. Put
$$
 \mathcal L_N(t)=-12(2N)^4\int_0^t
 \left\langle Z_*(z),\ p_{b_N}(B_z)\,
             E_z((0,b_N)) S_s^H(z)\right\rangle_{H,z}\,dz .
$$
The ingredients in this signed low-frequency integral are finite Wilson conditional integrals and spectral projections. Measurability follows, for instance, by conjugating the $L^2$ spaces to Haar using the square root of the normalized density. The conjugated conditional expectation kernels along each fibre vary continuously on compact parameter intervals by strict positivity and compactness, hence so do polynomial applications to continuous vectors. Bounded continuous approximation of the indicator of the open interval and pointwise limits give measurability of the displayed pairing.

The common fixed space is constants and $S_s^H$ is centered. All polynomials of degree at most $d$ normalized at zero preserve the pairing with $Z_*$ by §8.3. On $[b_N,1]$ the chosen multiplier is bounded by $2e^{-2d\sqrt{b_N}}=2N^{-6}$. Since both test norms are at most one, (28) implies
$$
 \boxed{|G(A(t,N))-\mathcal L_N(t)|\le384\,t/N^2.}             \tag{34}
$$
Indeed $G(A(0,N))=0$. The composed function is Lipschitz at fixed $N$ by (28), including across zeros by continuity, and has derivative zero almost everywhere on its zero set. Thus integration requires no lower bound on $A$.

Finally let
$$
 \Phi(x)=1-91\,\frac{1-\cos^4(x/4)}{1+\cos^4(x/4)},\qquad
 \pi_{I,r}(dt)=\frac{e^{-rt} Z_+(t)}{\mathcal Z_+}\,dt
 \quad(t\in I).
$$
Since $\cos^4(G(A)/4)=e^{-A}$ and $|\Phi'|\le182$ on the real axis, (2) and (34) give the direct estimate
$$
 \boxed{\left|
 \frac{J_N(I,r)}{\mathcal Z_+}
    -\int_I \Phi(\mathcal L_N(t))\,\pi_{I,r}(dt)
 \right|\le 69888\,u/N^2 .}                                  \tag{35}
$$
This bound is $O_{M,b}((\log N)/N^2)$ throughout the true schedule bands including all tilts. In particular the discarded contribution is uniformly small in the units of root 1501. The remaining integral uses a signed, filtered correlation below $O((\log N)^2/N^2)$ in the **radial refresh spectrum**. Its sign is uncontrolled. Formula (35) still uses the actual tilt and the true Wilson normalizers, including those in $Z_*$. It estimates the error of discarding frequencies, and provides no independent upper bound on the low contribution.

### 8.5 Which prediction transfers between the two laws (D)

**The one-sided test is valid.** Write $Q=\rho P$, $\|\rho\|_{L^2(P)}=K_2$, $|h|\le B_0$ on a common measurable space with one sub-sigma-field $\mathcal G$. Put $m_P=\mathbb E_P[h\mid\mathcal G]$ and $L_P=\mathbb E_P\operatorname{Var}_P(h\mid\mathcal G)$. For real $h$ the variational identity, followed by Cauchy–Schwarz, gives
$$
 L_Q+\|m_Q-m_P\|_Q^2
 =\mathbb E_Q (h-m_P)^2
 \le K_2\sqrt{\mathbb E_P(h-m_P)^4}
 \le 2B_0 K_2\sqrt{L_P}.                                    \tag{36}
$$
This is about mean residual variance $L_P$. Its complementary quantity $V_P=\operatorname{Var}_P(m_P)$ is the one needed in (28).

**Precisely matched variables.** In (26) take $P$ to be the rectangular half-period law restricted to the slab, $Q$ the full cube law restricted to that same slab, and $\rho=D$. In both coordinates record the entire spatial slices at times $-N/4,\ldots,N/4$ and the forward time links at $-N/4,\ldots,N/4-1$. These sets of coordinates agree. The two missing paths have different lengths. The 24-face $h=f_\square$ at the origin reads only the unit cell and satisfies $B_0=1$. The exact constant is
$$
 K_2^2=H Z_{3N}/F^2,\qquad K_2\le e^{A/4},\qquad
 \kappa=\|D-1\|_P=\sqrt{K_2^2-1}\le\sqrt{e^{A/2}-1}.
$$
Throughout (29), $K_2\le e^{1/40}<1.026$ and $\kappa<0.227$. At a nonnegative 46–45 point $K_2\le(46/45)^{1/4}<1.006$. There is no claim of a constant this small on an entire arbitrary tilt band. In reverse the squared density norm is
$$
 \mathbb E_F D^{-2}=\frac{F}{H^2}\int
       \frac{K^{N/2}(x,y)^3}{K^{3N/2}(x,y)}\,d\mu(x)d\mu(y).
$$
It is finite at each cutoff by compact positivity. The cancellation in (26) does not bound this integral uniformly.

**Exposed data.** Let $\mathcal G_T$ be the two endpoint spatial slices and let $\mathcal G_R$ consist of *all slab coordinates* except links based at periodic sup distance at most $R$ from the origin, in all directions. For $1\le R\le N/4-2$ these excluded links, and every plaquette meeting them, are common to both slabs. Indeed bases of links on one plaquette differ by at most one in sup distance. The action factors involving only the exterior cancel in the normalized fibre of `RegionConditionalExpectation4D.lean`:179–193. The missing arc also contributes only an endpoint factor. Thus the conditional law of the excluded links is the very same local Wilson quotient for both measures. It is also the conditional law given the **entire** radial exterior on either original torus. This last assertion concerns the conditional kernel. The two complete exterior coordinate spaces are different.

Here $\mathcal G_T\subsetneq\mathcal G_R$ for these large boxes, since there are also spatial links at time zero outside the ball that are absent from $\mathcal G_T$, with strictly positive conditional densities. The two fields are not equal. Conditioning on the full complementary time path reduces to conditioning on the endpoints for functions of the common slab, by the factorization into two arcs. The narrower radial collar of #1698 suffices for the local conditional mean and second moment, since only plaquettes touching the interior enter the normalized fibre. For $R+2<N/4$ its two layers omit both endpoint slices. It need not expose $D$. Taking the full common slab exterior $\mathcal G_R$ avoids this issue.

For either $\mathcal G_T$ or $\mathcal G_R$ the density is measurable in the exposed data. Bayes' formula gives the stronger statement
$$
 m_Q=m_P=m,\qquad
 \operatorname{Var}_Q(h\mid\mathcal G)
     =\operatorname{Var}_P(h\mid\mathcal G)=v,\qquad
 L_Q=\mathbb E_P[Dv].
$$
Equality is across laws for a fixed exposure. Changing from radial to temporal exposure changes the predictor to the further conditional mean $\mathbb E_P[m_R\mid\mathcal G_T]$, with variance at most $V_P^R$. Since $0\le v\le1$ here,
$$
 L_Q\le \min\{K_2\sqrt{L_P},\ L_P+\kappa\sqrt{L_P(1-L_P)}\}. \tag{37}
$$
The first inequality uses $v^2\le v$, the second uses the covariance with $D-1$.

**The exterior variance itself.** Put $\delta=\mathbb E_Q h-\mathbb E_P h$. The common predictor gives a different exact relation
$$
 \delta=\mathbb E_P[(D-1)(m-\mathbb E_P h)],\quad
 V_Q+\delta^2=V_P+
    \mathbb E_P[(D-1)(m-\mathbb E_P h)^2].
$$
As $|m-\mathbb E_P h|\le2$, this proves
$$
 |\delta|\le\kappa\sqrt{V_P},\qquad
 V_Q+\delta^2\le
 \min\{2K_2\sqrt{V_P},\ V_P+\kappa\sqrt{4V_P-V_P^2}\}.       \tag{38}
$$
For the radial exposure these are exactly $V_P=V_R^H$, $V_Q=V_R^F$ of the respective original tori. Their means for centering need not agree. In particular (38) transfers a bound from the rectangular predictor to the cubic one with a possible square-root loss. An upper bound for the cubic predictor alone does not pay for the rectangular input to (28). The equality of a conditional kernel does not identify its two distributions of exposed data. Alternating radial updates can redraw endpoints, and the time-slice, radial and strand projections are still different operators. No signed covariance estimate follows from replacing one operator by another.

### 8.6 An ordinary two-cube consequence in physical units (D)

For $\mathcal G_T$ there is an exact calculation of the complementary variance. Let $L_h(x,y)$ denote the raw kernel for the slab of length $N/2$ with the single $h=f_\square$ inserted, and $L=K^{N/2}$. Then $m_T=L_h/L$. On the rectangular torus the two arcs conditional on $x,y$ are independent Wilson bridges of the same length. Reflect the first into the second in the plane at time $N/4$, inverting the positive time links under reversal. The reflected observable has the same conditional expectation, since each plaquette trace is invariant under inversion and the face list is reflected as a set. With $\bar h=\mathbb E_H h$, this gives
$$
 V_H^T=\frac{\|L_h-\bar h L\|_{\rm HS}^2}{H}
       =\mathbb E_H[h\,\Theta h]-\bar h^2 .                   \tag{39}
$$
For the unit cube based at time zero the reflected cube is based at $N/2-1$. The reflection fixes the spatial endpoints, and there are no shared interior links. This identity uses the matching half-period arcs of $H$. The two common endpoints cut the full torus into **unequal** arcs, for which multiplying the conditional means would instead pair two different predictors.

Because $D$ is $\mathcal G_T$-measurable, (27) holds with the centered temporal predictor in place of $S_R^H$. Thus (30) and $\|Z_*\|\le1$ force, at the same first-failure coupling,
$$
 \mathbb E_H[h\,\Theta h]-\bar h^2>\frac1{36(2N)^8}.
$$
In the scale $a_{\rm lat}=\ell/N$, the connected correlation of the two fields $a_{\rm lat}^{-4}(h-\bar h)$ is therefore greater than $1/(9216\,\ell^8)$ at center separation tending to $\ell/2$. This is a finite-volume lower bound at an intermediate coupling of a failed step. Neither a physical field renormalization nor convergence of those fields, their contact norms, or the infinite-volume limit has been established. Conversely an upper bound by that threshold throughout the candidate crossings would exclude them, without a radial-to-time identification.

## 9. Evidence and paths

I read the import list and source at `615c4ab5cb2ede9106458465a810b7eafc3e7b18` and checked the changes through `7b70c362a058ab723d445397367e47fb611f9859`. The additions to the direct roots were #2910 and #2911, both about refilling fields in boxes. The source of #1501 has blob `eb0e18456cbf80edb22eb8681247eb167d129cdc`, last source commit `97fcb728f3`. Counts are import positions in [Aperanton.lean](../LEAN/aperanton/Aperanton.lean). Additional unregistered drafts are excluded.

The following are **stored build records** in `STDLIB/build/aperanton/exothen2/unify/hand_20261210b`. They establish what was checked on those runs.

| Source | File | Observed status |
|---|---|---|
| #1501 | `build_set1218uv.verdict.txt`:1–8 | Aggregate build returned zero. The named module built without a warning naming it. Ten probe answers within `propext`, `Classical.choice` and `Quot.sound`. |
| #2850 | `build_set1224sm.verdict.txt`:1–7 | Module build returned zero and 76 standard-only answers. Separate import sample in this record has 2847 lines. |
| #2882 | `build_set1224ss.verdict.txt`:1–7 | Module build and separate 2882-line import check returned zero. 49 standard-only answers. |
| #2908 | `build_set1224kb.verdict.txt`:1–7 | Module and separate import check passed. 24 standard-only and 9 axiom-free answers. |
| #2910 | `build_set1224rv.verdict.txt`:1–7 | Module and separate 2910-line import check passed. This is not a fresh aggregate build. |

The [second-rung calculation](../LEAN/aperanton/RaisedTimeWeightForTheHighDegreesAndTheColdBoxAtTheSecondRung4D.md), lines 1–18,225–244, labels the input `hoth` of #2851:246 as a paper and program estimate. The [exterior session's signed histories](../III_WilsonCube_SignedPoissonHistoriesAndInteriorExchange_20261227_23797073A7F5.md), §§1–5, reports a decaying $O(b_j^{-1/5})$ squared bound at scheduled times for its normalized source. This does not reach the $O(s^8/n^4)$ band scale or change its cubic volume to the half-period law in §8.

An isolated working Lean draft for the common interval and one doubling is in `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/swi6f42/SignedWilsonRowsAndOneDoubling4D.lean`. The coordinated 540-second wait for the host Lean slot expired before the compiler started. The draft is unverified and outside the root list. None of the D statements in this paper is asserted to have been kernel checked. In particular no Lean result is claimed for the new signed transfer, the exterior derivative or the estimates for the mixed updates.

| Root | Source file under `LEAN/aperanton/Aperanton` |
|---|---|
| 89 | [LatticeGaugeModel4D](../LEAN/aperanton/Aperanton/LatticeGaugeModel4D.lean) |
| 471 | [TwoLoopRescaledSchedule4D](../LEAN/aperanton/Aperanton/TwoLoopRescaledSchedule4D.lean) |
| 492 | [GroundedYangMillsSimplyConnected4D](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean) |
| 664 | [TwoSliceUniformDensity4D](../LEAN/aperanton/Aperanton/TwoSliceUniformDensity4D.lean) |
| 665 | [ColdCubeWindowCluster4D](../LEAN/aperanton/Aperanton/ColdCubeWindowCluster4D.lean) |
| 667 | [MultiChannelChainWindow4D](../LEAN/aperanton/Aperanton/MultiChannelChainWindow4D.lean) |
| 781 | [MultiChannelGapFromColdBoxesCorrelatorWeld4D](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean) |
| 1501 | [SignedWilsonIntervals4D](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean) |
| 1674 | [NormalizedReplicaIdentityForTheWilsonMeasure4D](../LEAN/aperanton/Aperanton/NormalizedReplicaIdentityForTheWilsonMeasure4D.lean) |
| 1676 | [ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D](../LEAN/aperanton/Aperanton/ReplicaSecondMomentAtDoublingAndTheTwoLoopWilsonIncrement4D.lean) |
| 1698 | [FirstRetainedContributionToTheWilsonShellGains4D](../LEAN/aperanton/Aperanton/FirstRetainedContributionToTheWilsonShellGains4D.lean) |
| 1762 | [FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D](../LEAN/aperanton/Aperanton/FourStepCrossRatioForTheSU2WilsonLineInExternalFields4D.lean) |
| 1763 | [LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D](../LEAN/aperanton/Aperanton/LossOfBoundaryDependenceAlongAStapledSU2WilsonLine4D.lean) |
| 1767 | [StraightSpatialBondAsAStapledWilsonLine4D](../LEAN/aperanton/Aperanton/StraightSpatialBondAsAStapledWilsonLine4D.lean) |
| 1787 | [MixedWilsonSweepsOnTheTwoLoopIntervals4D](../LEAN/aperanton/Aperanton/MixedWilsonSweepsOnTheTwoLoopIntervals4D.lean) |
| 1790 | [AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D](../LEAN/aperanton/Aperanton/AlternatingWilsonShellsAndTheEnergyLostInOneDoubling4D.lean) |
| 1793 | [PropagationOfLocalReflectionsInWilsonAnnuli4D](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean) |
| 1972 | [FourColouringOfTheLinksOfTheSliceAndMutuallyFreeLinks4D](../LEAN/aperanton/Aperanton/FourColouringOfTheLinksOfTheSliceAndMutuallyFreeLinks4D.lean) |
| 2433 | [EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D](../LEAN/aperanton/Aperanton/EndTheoremOfSU2WithTheCarriesOfItsTwoPointAndFourPointFunctions4D.lean) |
| 2839 | [ConditionalCorrelationContractionOnWholeLayersOfTheSU2WilsonStrip4D](../LEAN/aperanton/Aperanton/ConditionalCorrelationContractionOnWholeLayersOfTheSU2WilsonStrip4D.lean) |
| 2850 | [MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean) |
| 2851 | [SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean) |
| 2877 | [SecondRungOfSU2WithTheCyclesOfTheLengthsSixAndEightPaid4D](../LEAN/aperanton/Aperanton/SecondRungOfSU2WithTheCyclesOfTheLengthsSixAndEightPaid4D.lean) |
| 2882 | [EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean) |
| 2908 | [EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean) |
| 2910 | [RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D](../LEAN/aperanton/Aperanton/RepairOfAFineFieldInACubeWithACleanSurfaceByAFlatFilling4D.lean) |
| 2911 | [AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D](../LEAN/aperanton/Aperanton/AFieldOfSU2IsRefilledInABoxAtTheCostOfTheShellRoundItByAGradedMesh4D.lean) |
