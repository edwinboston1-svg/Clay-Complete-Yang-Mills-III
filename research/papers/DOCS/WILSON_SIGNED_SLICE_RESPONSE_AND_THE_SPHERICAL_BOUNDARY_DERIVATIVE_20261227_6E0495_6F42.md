# A signed slice response and the spherical boundary derivative for Wilson SU(2)

**27 December 2026 · 6F42 · finite-volume paper proof and audit**

I continue [the signed rank paper](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md) (K, `6e0495e893`). The main result is a decomposition of its signed spectral derivative into a one-slice change of law and a nonnegative energy. I bound the energy by a centered Wilson current with a common exceptional event. Its contribution to the normalized rank score, divided by spatial volume, tends to zero on the real logarithmic schedule. There is still a large gap to the requested bound of $.4$ on the score itself.

For a first failure I also obtain signed tests of the **transfer probability outside the rank**, with a physical unit-norm normalization. A complete crossing with rank mean at most $.4$ forces the integral in (20) to exceed $.142$ after the common exceptions specified there. If the smaller rank is slow too, its integral must exceed $.348$ up to the **same upper coupling**. Neither of the requested uniform upper bounds is proved. I give the unresolved correlation and its coefficient in §6.

## 1. Independent endpoint audit

Haar is probability, $\chi=2\operatorname{Re}$ on unit quaternions, with one factor $e^{t\chi}$ per unoriented face. Use
$$
 c=\frac{11}{6\pi^2},\quad p=\frac{51}{121},\quad
 t_{-1}=.32957,\qquad
 t_i=c(2+i\log 2+p\log(2+i\log 2)),\qquad N=2^i M .
$$
Quantifiers are all dyadic $M\ge2^{22}$, $i\ge0$, and $[l,u]\subset[t_{i-1},t_i]$ of positive width $w$. Use $n=N$ or $n=N/2$ and $v=(2n)^3$. The width of either the tested interval or the entire step is below $.153$, by concavity after the first step and direct substitution on the first. The large strip is $.035\le A(t,N)\le .10$ over $[l,u]$. There is no strip premise at $N/2$. See [#492:604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) at the defining carrier, intercept $2c$ and zero correction.

### 1.1 The two starts

With $S$ the sum of the $3v$ spatial face characters, $W=e^{tS/2}$ and $k$ the intervening temporal kernel including the time-link Haar integrals, put $K=WkW$, $T=K/\lambda_0$ for the simple top, and $\pi=\Omega^2\,dx$ for its positive Haar-unit eigenvector. Denote
$$
 H=\operatorname{Tr}K^n,\quad F=\operatorname{Tr}K^{2n},\quad
 A=\log(H^2/F),\quad \sigma=\sqrt{e^{A/2}-1},\quad L=K^{n/2},\quad J=K^{3n/2}.
$$
The two common-slab densities on cuts at times $\pm n/4$ are $L(x,y)^2/H$ and $L(x,y)J(x,y)/F$. The squares and products in the densities are pointwise. The conditional bridge divides by $L(x,y)$ in either case. The ratio $D=HJ/(FL)$ is for this record and its retained slab. A different record requires marginalization. The exact starts and redraws are
$$
 \mu=K^n(x,x)/H,\quad \nu=K^{2n}(x,x)/F,\quad
 P=L(x,y)^2/K^n(x,x),\quad Q=L(x,y)J(x,y)/K^{2n}(x,x).
$$
The raw balance in [#1501:44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44) retains its exponential tilt and $46F-45H^2$. The tilt does not enter the derivative of $A$.

For the positive bond $e$ use the six inverse returns in the frame of its two endpoints, orienting each plaquette with $e$ first. Use $r_e$ for the length of their sum. Write $b_0(t)=\int e^{t\chi}$, $\mu_1=b_0'/b_0$ and
$$
 Y=\tfrac14\sum_{e\text{ based at }0}[6\mu_1(6t)-r_e\mu_1(tr_e)] .
$$
The bond conditional divides by $b_0(tr_e)$, including when $r_e=0$. Integrate each bond in its own summand. After translation, each of the six face orientations has four incidences. The mean of $Y$ equals $6\mu_1(6t)$ minus the mean action per site. Thus
$$
 A'=2nv(\mathbb E_FY-\mathbb E_HY),\quad
 n^4\int_l^u\mathcal B[b]\,dt
 =\frac{G(A(u,n))-G(A(l,n))}{16},\quad
 G(a)=4\arctan\sqrt{e^{a/2}-1},                               \tag{1}
$$
where $b$ is the common bridge mean of $Y$ and $\mathcal B[f]=(\nu Q f-\mu P f)/\sigma$. Indeed $G'=1/\sigma$ and $2nv=16n^4$. The sign is **full minus short** for the angular deficit.

The physical vacuum transition is $M_t(x,dy)=T(x,y)\Omega(y)\,dy/\Omega(x)$. Set $R=M_t^{n/2}$, $r_f=R f_x-\pi R f_x$, $u_k=\sum_{j<k}R^j r_f$, with $f_x$ a function of the second cut. Using stationarity of each start for its own redraw gives
$$
 \mathcal B[f]=\frac{\nu(Q-R)(f_x+u_k)-\mu(P-R)(f_x+u_k)}{\sigma}
               +\frac{(\nu-\mu)R^kr_f}{\sigma}.               \tag{2}
$$
On the large strip take the actual $k=\lceil12\log N\rceil$, $E=\{x:\mu(x)>N^8\Omega(x)^2\}$. The second term on $E$ for $f=b$ is exactly
$$
 \sigma^{-1}\int_E (1-\nu/\mu)\,[\pi Rb_x-R^k(Rb_\cdot)(x)]\,d\mu .
$$
This is [the held-slice paper (16a)](WILSON_JOINT_ENDPOINT_CURRENTS_AND_THE_HELD_SLICE_20261227_59EA01_6F42.md#L274). One can keep all of it without requiring $\mu(E)$ small. Set $L_0=T^{n/2}$, let $M_f$ be the kernel $L_0(x,y)f(x,y)$ and $q=(1-|\Omega\rangle\langle\Omega|)M_f\Omega$. Then $f_c=q(x)\Omega(y)/L_0(x,y)$ has zero expectation under each starting joint law by orthogonality to $\Omega$, and $r_{f_c}=q/\Omega=r_f$. Applying (2) to $f-f_c$ removes exactly the terminal term. The cancellation with the correction in the finite sum holds on the same $E$ and its complement **after stationary integration**. Neither original reference start can be removed conditionally at a fixed $x$. For a scalar spectral projection of $M_f$ as below, $q=0$ already. This argument also works for any finite $k$ at the smaller size, with no small-defect contraction assumption.

### 1.2 The rank identity and constants

For real eigenvectors $\psi_j=\Omega\varphi_j$ with positive ratios $\rho_j$ ordered with multiplicity, put
$$
 r=16384,\quad z_j=\rho_j^n,\quad X=\sum_{j\ge1}z_j,\quad
 R_r=\sum_{1\le j\le r}z_j,\quad U=X-R_r,\quad
 a_r=(r/R_r)^{1/n},\quad \Delta=R_r(a_r-1).
$$
The sums exclude the vacuum. Hereafter $j\le r$ in an excited sum means $1\le j\le r$. We use $R_r$ for the rank mass and $R$ for the auxiliary transition. The kernel is smooth and strictly positive pointwise, and positive semidefinite by the character expansion in K §2. There are infinitely many positive eigenvalues for positive $t$ by the elementary loop test in [the vacuum paper §3](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L159).

Write $D_j=\partial_t\log\rho_j$. At a repeated eigenvalue the compression of the derivative gives the one-sided slopes by min–max. The ordered eigenvalues are locally Lipschitz. At simultaneous differentiability points the compression is scalar on each tied positive block, even when the rank splits it. Take the union of the null exceptional sets for all ordered indices and all countably many sizes. For a single full-measure set supporting the conditional-law formulas use the smooth kernel versions at each parameter. The conclusions about integrals are unchanged.

For the vacuum triple with middle slice $x$ and outer slices $z,y$ let $\bar Y$ average the four positive stars over the $v$ middle bases. The outer weight $G_r=\sum_{j\le r}\rho_j^{n-2}\varphi_j(z)\varphi_j(y)-R_r$ has mean zero. Projecting onto either neighboring pair replaces $n-2$ by $n-1$, and projecting onto the middle yields $\sum_{j\le r}z_j(\varphi_j^2-1)$. The star incidences on spatial, earlier temporal and later temporal faces are $4,1,3$. By reversibility the last two give the same signed expectation per temporal insertion. With the half actions combined and the time links normalized by their kernels, this proves
$$
 \mathcal C_r=-\frac v\Delta\mathbb E_2[G_r\bar Y]
   =\frac{\sum_{j\le r}z_jD_j}{\Delta},\qquad
 \int_\alpha^\omega\mathcal C_r\,dt
 =\log\frac{1-(R_r(\alpha)/r)^{1/n}}{1-(R_r(\omega)/r)^{1/n}}. \tag{3}
$$
Indeed $R_r'=n\Delta\mathcal C_r$. This sign also follows by direct differentiation of the right side in $\omega$.

I rederived the numerical bounds from the committed text. The two sensitive steps are the same-coupling fourth moment and the retained mass at the left endpoint. If $p_j$ are all normalized transfer weights at time $n/2$ before one transverse doubling, swapping the doubled axis with time gives $A_{\rm next}=-\log\sum p_j^4-2B$, where $B\ge0$ is the transverse defect at the old time. At fixed $\sum p_j^2=s$, the minimum fourth moment is $k d^4+b^4$ for $k=\lfloor1/s\rfloor$, $b=(1-\sqrt{k((k+1)s-1)})/(k+1)$, $d=(1-b)/k$. The smaller of two distinct positive roots of the Lagrange cubic has negative constrained curvature if repeated. This yields the extremum on the positive support, including the uniform limit. Merging the tail and taking limits handles countably many entries. This verifies the scalar extremization in [K §3](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L153).

For the complete crossing, $X(l)<.01782$ and $X(u)>.05127$. At mean at most $.4$, (3) gives $R_r(u)<.040285$. If $A(u,N/2)\le.335$, three doublings give $.75249,2.202,6.6014$. For $X=X(u)$ on the large side,
$$
 R_r(u)\ge X-\frac{(e^{6.6014/2}\sqrt{1+X}-1)^2}{65536}
 >.05127-.010975=.040295 .                                  \tag{4}
$$
The subtraction uses the decreasing-list bound $U\le(\sum\rho_j^{n/2})^2/(4r)$ at the very same coupling. The right side is increasing in $X$ before the last evaluation. The margin is $.000010$ even with the displayed outward rounding. Replacing $X$ inside the square root by an independently rounded upper bound could lose the comparison.

I also recover K's $.28\Rightarrow$ rank mean $>.502$ on complete crossings, and its smaller-cell implications in §5 below. For an independent arithmetic check I used outward fixed-point intervals with $32$ decimal places, logarithms by binary reduction and the odd series for $2\operatorname{atanh}((x-1)/(x+1))$ through degree 99 on $[1,2]$, and exponentials by division by 128, Taylor through degree 24, then seven squarings. The omitted tails before squaring or rescaling are below one last-place unit for the tested arguments. This checks constants and implications, without evaluating an unknown Wilson integral.

## 2. Exact boundary derivative and the signed energy identity

### 2.1 Which kernel acts on a link

On a single open temporal chain choose temporal gauge. The unconstrained pair kernel between spatial slices is
$$
 k^\circ(x,y)=\prod_e \exp(2t x_e\cdot y_e).
$$
The intervening Haar gauge average maps this to $k$. On gauge-invariant functions the two convolutions agree by the change of variables at the far slice. The half weights and all positive eigenfunctions of $K$ are gauge invariant. Thus we may sample the open vacuum chain by the reversible transition
$$
 M^\circ(x,dy)=\frac{k^\circ(x,y)g(y)}{\lambda_0 h(x)}\,dy,
 \qquad g=W\Omega,\quad h=\Omega/W,\quad gh=\Omega^2 .
$$
Here $k^\circ g=\lambda_0 h$ by integration and $M^\circ\varphi_j=\rho_j\varphi_j$. This choice fixes a common frame along the chain. Any extra independent neighbors below are drawn conditionally in this frame. We do not replace a periodic partition by the trace of ungauged convolution, or identify $M^\circ$ with the gauge-averaged operator on noninvariant functions. Temporal links on the original periodic slabs retain the normalizers in §1.

For a smooth function $f$ on one link sphere $S^3$, extend to the unit four-ball by
$$
 (\Delta_{\mathbb R^4}-4t^2)\mathcal U_f=0,\qquad
 \mathcal U_f|_{S^3}=f,\qquad
 \mathscr D f=t^{-1}\partial_r\mathcal U_f|_{r=1}-\mu_1(t) f. \tag{5}
$$
This is the outward Dirichlet-to-Neumann operator with its constant removed. To verify its eigenvalues directly, the link convolution coefficient on degree $\ell$ is $b_\ell(t)=I_{\ell+1}(2t)/t$ with
$I_k(2t)=\sum_{m\ge0} t^{2m+k}/(m!(m+k)!)$ as in K (4a). A degree-$\ell$ matrix coefficient is a spherical harmonic of that degree, by restriction of the homogeneous spin polynomials or the spherical Laplacian eigenvalue $-\ell(\ell+2)$. Convolving its boundary values with $e^{2t X\cdot y}$ for $|X|\le1$ and dividing by $b_\ell(t)$ gives the solution with radial multiplier $b_\ell(t|X|)/b_\ell(t)$. The exponential solves the equation and the boundary multiplier is one. Thus the link eigenvalue is exactly
$$
 d_\ell=\partial_t\log(b_\ell/b_0).
$$
Alternatively the positive power series for the multiplier verifies the radial equation termwise. Smooth boundary expansions converge with their first derivatives up to the boundary since $0\le d_\ell\le\ell/t$ by K (4a), and the radial power series has nonnegative coefficients. Higher fixed derivative orders follow from the same series, whose power-index moments at fixed $t$ have polynomial growth in $\ell$. Green's identity gives self-adjointness on smooth tests. The maximum principle gives
$$
 f\ge0,\ f(x)=0\quad\Longrightarrow\quad \mathscr D f(x)\le0 .
 \tag{6}
$$
In fact the interior solution is nonnegative and its outward derivative at a zero is nonpositive. Also $\mathscr D1=0$. Write $\mathscr D_e$ for (5) acting on link $e$, $\mathscr D_\Sigma=\sum_e\mathscr D_e$. Then
$$
 \mathscr D_e k^\circ(x,y)=(2x_e\cdot y_e-\mu_1)k^\circ(x,y). \tag{7}
$$
The sum is over $m=3v=24n^3$ spatial links.

### 2.2 Splitting the diagonal without taking absolute values

Define the real slice function and nonnegative energy
$$
 \begin{aligned}
 V(x)&= S(x)+\tfrac12\left(\frac{\mathscr D_\Sigma g}{g}
                         +\frac{\mathscr D_\Sigma h}{h}\right)(x),\\
 J_j&=-\tfrac12\sum_e\int g(x)\,
    \mathscr D_{e,x'}\left[h(x')(\varphi_j(x')-\varphi_j(x))^2\right]_{x'=x}\,dx .
 \end{aligned}                                               \tag{8}
$$
Only link $e$ of $x'$ varies. The subscript $j$ in $J_j$ distinguishes it from the long slab $J$. Positivity follows immediately from (6). Then
$$
 \boxed{D_j=\int(\varphi_j^2-1)V\,d\pi+J_j.}                 \tag{9}
$$
For the proof differentiate $WkW$. The half actions contribute $\int S\psi_j^2$. By (7) and $k^\circ(g\varphi_j)=\lambda_j h\varphi_j$, the temporal contribution to the log derivative is $m\mu_1+\int g\varphi_j\mathscr D_\Sigma(h\varphi_j)$. Expand the square in (8) and move $\mathscr D_\Sigma$ by self-adjointness on the term containing $h\varphi_j^2$. The result is $J_j$ plus the expectation of the second term of $V$ in $\psi_j^2$. The vacuum has $\varphi_0=1$, $J_0=0$. Subtracting it removes $m\mu_1$ and gives (9).

The operator in (5) acts on the **entire** temporal multiplier. A sharp cutoff in $\ell$ need not preserve (6). I use positivity before any such truncation and transfer the result back to the marked low-label expression only through the error bound in §6.

## 3. A local Wilson formula and its common exceptional set

### 3.1 A centered current on three slices

Draw $x$ with law $\pi$ and $z,y$ independently by $M^\circ(x,\cdot)$. Define
$$
 g_z(x)=e^{tS(x)} k^\circ(x,z),\qquad
 B_e(z,x,y)=\frac{\mathscr D_e g_z}{g_z}(x)
            -(2x_e\cdot y_e-\mu_1),\qquad B=\sum_e B_e.       \tag{10}
$$
The conditional density of $x$ given $z,y$ is proportional to $g_z(x) k^\circ(x,y)$. Thus
$$
 \mathbb E[B_e\mid z,y,x_{\ne e}]=0 .
$$
The conditional numerator is the integral of $(\mathscr D_e g_z)k^\circ-g_z\mathscr D_e k^\circ$, zero by self-adjointness. Given $x,y$, averaging the first term in (10) over $z$ gives $\mathscr D_e g/g$, since $\int g_z(x)g(z)\,dz=\lambda_0 g(x)$. In particular the following is an **exact signed identity**,
$$
 \boxed{2\rho_j^2 J_j=
 \mathbb E\!\left[B(z,x,y)\,(\varphi_j(y)-\rho_j\varphi_j(x))^2\right].} \tag{11}
$$
To check it, abbreviate $\varphi=\varphi_j$, $\rho=\rho_j$, $A_g=\mathscr D_\Sigma g/g$, $A_h=\mathscr D_\Sigma h/h$, $E_j=\int g\varphi\mathscr D_\Sigma(h\varphi)$. The term with $\varphi(y)^2$ is zero by conditional centering. The mixed expectation $\mathbb E[B\varphi(y)\varphi(x)]$ equals $\rho(\int A_g\varphi^2d\pi-E_j)$ by (7). The expectation with $\varphi(x)^2$ is $\int(A_g-A_h)\varphi^2d\pi$. Inserting these three expressions gives (11) with the factor two and the positive sign. The mean squared innovation is $1-\rho^2$.

### 3.2 A one-sided bound and the cost of a rough conditional density

Uniformly in the three slices,
$$
 -R_t\le B_e\le12,\qquad R_t=84e^{16t}.                      \tag{12}
$$
To see this, hold the other links fixed. Up to a constant $g_z$ on link $e$ is $\exp(2t\,b\cdot X)$ on $S^3$ with $b=z_e+s$, $|s|\le4$, from four spatial staples in the bond frame. Let $X_0$ be the evaluated value of the link. If $|b|\ge1$, the same exponential in the ball is a subsolution, so the outward derivative of the solution divided by its boundary value is at most $2t b\cdot X_0$. If $|b|\le1$, choose a unit vector $w$ with the same tangential part at $X_0$ and maximal normal component. Then
$e^{2tw\cdot(X-X_0)}\le e^{2tb\cdot(X-X_0)}$
on the boundary with equality at $X_0$. Comparing the extensions gives upper bound $2t w\cdot X_0\le2t$ for that ratio. Subtracting $2X_0\cdot y_e$ after division by $t$ gives the upper side of (12).

For the lower side divide the solution by $e^{2tz_e\cdot X}$ and normalize the remaining factor to be one at $X_0$. The resulting function $u$ solves
$$
 \mathcal L u=0,\quad \mathcal L=\Delta+4t z_e\cdot\nabla,\qquad
 f(X)=e^{2ts\cdot(X-X_0)}
$$
as boundary data. Use the displayed $f$ also in the ball. Write $R_*=e^{16t}$. Then $0<u,f\le R_*$ and $|\mathcal L f|\le96t^2R_*$. In the cap $0\le d=1-X\cdot X_0\le1/(8t)$,
$$
 H_*=9R_*(1-e^{-8td}),\qquad
 \mathcal L H_*\le-(288/e)t^2R_*<-96t^2R_* .
$$
On the curved part $u=f$ and on the inner flat cut $H_*\ge R_*$. Comparison with both signs gives $|u-f|\le H_*$. Differentiating at the contact point costs at most $72tR_*$. Restoring $z_e$ gives the radial derivative divided by $t$ and boundary value at least $-10-72R_*$. Subtracting the terminal link pairing costs at most two more. This proves (12). The exponent $16t$ comes from the four spatial squares only. Paying the oscillation of all six squares in this argument would spoil the schedule estimate below.

### 3.3 A common tail bound, including the center-weighted term

For all $z,y$, set
$$
 L_*=44\log n,\qquad
 A_*=6\left(\sqrt{96 n^3 R_t L_*}+\frac23 R_t L_*\right),\qquad
 \delta=n^{-40}.
$$
Then
$$
 \mathbb P(|B|>A_*\mid z,y)\le\delta .                       \tag{13}
$$
Color the spatial links by direction and parity of the sum of the three base coordinates. There are six classes of $4n^3$ links, and no spatial square uses two links of a class. Given the two neighbors and the other classes, the links in one class are independent. Each current there depends only on its own link and the held data, including the four staples. Centering holds on that conditional product. From $(B_e+R_t)(12-B_e)\ge0$ the conditional variance is at most $12R_t$. Apply the two-sided Bernstein inequality in each class and the union bound. In detail for a centered variable of magnitude at most $R_t$, its log moment at $|\theta|<3/R_t$ is at most $\theta^2\mathbb E B_e^2/(2(1-|\theta|R_t/3))$ by the exponential series. Optimizing the resulting exponential bound, or taking $\theta=x/(V+R_t x/3)$ at class variance bound $V$, gives $2e^{-L_*}$ at $x=\sqrt{2VL_*}+2R_tL_*/3$. Hence the union costs $12n^{-44}\le\delta$. Conditioning uses the exact Wilson density without removing any bad configurations.

The event in (13) suffices for any **outer** weight $\varphi_j(y)^2$. It does not immediately suffice for $\varphi_j(x)^2$. Take two more fresh neighbors $z',y'$ independently given $x$. At the same $x$ we have the pointwise identity
$$
 B(z,x,y)=B(z,x,y')+B(z',x,y)-B(z',x,y').                    \tag{14}
$$
It follows from the separate $z$ and $y$ terms in (10), with no replacement of the central field. On $\mathcal E=\{|B(z,x,y)|>3A_*\}$ at least one right-hand term exceeds $A_*$ in modulus. For every mode,
$$
 \begin{aligned}
 \mathbb E[\varphi_j(y)^2\,1_{\mathcal E}]&\le\delta,\\
 \rho_j^2\mathbb E[\varphi_j(x)^2\,1_{\mathcal E}]
 &=\mathbb E[\varphi_j(z')\varphi_j(y')1_{\mathcal E}]
 \le 3\sqrt{\delta}.                                        \tag{15}
 \end{aligned}
$$
For each of the three bad terms use Cauchy–Schwarz with the square of the **fresh outer factor belonging to that term** on its bad event. Its expectation is at most $\delta$ by (13), since the corresponding triple has the same law as the original. The other fresh square has unconditional mean one. The equality uses the eigenfunction equation twice before the union bound. This is why the event can be common to all the modes. A union of separate modewise events, or an assumed likelihood bound at the middle, is unnecessary.

### 3.4 The quantitative energy bound

Now (11)–(15) yield
$$
 0\le 2\rho_j^2 J_j
 \le 3A_*(1-\rho_j^2)+96m\,n^{-20},\qquad m=24n^3 .          \tag{16}
$$
Indeed the exceptional innovation mass is at most $2\delta+6\sqrt\delta\le8n^{-20}$, and only the positive upper side $12m$ is needed there. We kept the full signed current up to (11).

Define the one-slice rank law $d\pi_r=R_r^{-1}\sum_{j\le r}z_j\varphi_j^2\,d\pi$. The result for the original charge is
$$
 \boxed{\begin{aligned}
 \mathcal C_r&=\frac{\pi_r V-\pi V}{a_r-1}+\mathcal J_r^{\rm en},\\
 0\le\mathcal J_r^{\rm en}
 &=\frac{\sum_{j\le r}z_jJ_j}{\Delta}\\
 &\le \tfrac32 A_*(a_r+1)
 +48m n^{-20}\left(a_r+1+\frac1{a_r-1}\right).
 \end{aligned}}                                             \tag{17}
$$
Here $\pi_r V$ denotes an expectation. The energy superscript distinguishes it from the signed sum in (2). Indeed $\sum_{j\le r}\rho_j^{n-2}\le R_r a_r^2$ by concavity. Use $(a_r^2-1)/(a_r-1)=a_r+1$ and $a_r^2/(a_r-1)=a_r+1+1/(a_r-1)$. At $R_r\le1/4$ the last reciprocal is at most $n/11$. The upper bound concerns the energy alone. Its positive sign does not imply a favorable sign for the whole rank velocity.

When $D_{1/2}=\sum_{j\ge1}\rho_j^{n/2}$ is measured one also has
$$
 0\le\frac{n\sum_{j>r} z_jJ_j}{1+U}
 \le (6 A_*+48m n^{-19})\frac{D_{1/2}}{1+U}.                \tag{18}
$$
Indeed for $b=\rho_j^{n/2}$, $b^{2-4/n}-b^2\le (4/n)b$ by concavity at one, and $b^{2-4/n}\le b$. The same argument applies to any subset in the numerator with its own corresponding half-trace. I do not bound $D_{1/2}$ all along a path by its value at $u$.

**Size on the schedule.** Put $y=2+i\log 2$. Then
$$
 \frac{R_t}{n^3}\le84 e^{32c} n^{16c-3}y^{16cp}
$$
by $t\le c(y+p\log y)$ and $e^y=e^2 2^i\le e^2 n$. Thus $A_*/v$ is
$$
 O\left(n^{-(3-16c)/2}(1+\log n)^{(1+16cp)/2}
    + n^{-(3-16c)}(1+\log n)^{1+16cp}\right).
$$
Here $16c=88/(3\pi^2)<3$. Even for arbitrarily small retained mass, [K §5.3](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L369) gives $a_r\le r^{1/n}/\rho_1\le 2\cdot10^{22}(1+t)^{12}$. This local activation estimate uses the four spatial links of one plaquette and the product convolution in the invariant sector. Consequently **$\mathcal J_r^{\rm en}/v\to0$ uniformly** on the schedule where $R_r\le1/4$. The exceptional term alone in (17) tends to zero even without division by $v$. At points with $.035\le A(t,n)\le .10$ and $A(t,n/2)\le .28$, K gives $D_{1/2}<11.29$ and $12<\log(r/R_r)<14$. There $a_r\le e^{14/n}$, so the first term in (17) is $O(n^{3/2+8c}(1+\log n)^{(1+16cp)/2})$. This is still an upper bound growing almost like $n^3$. It does not pay a constant $.4$. The exact formulas (11) and (17) specify where cancellation beyond this estimate must occur.

## 4. A transfer probability with a controlled common coupling exception

I next give a separate estimate on the **signed total** response, including the part beyond the rank. It uses the real periodic law on spatial side $2n$ and time $n$. Define probabilities $p_0=1/(1+X)$, $p_j=z_j/(1+X)$. For a fixed group of ordered indices $\mathcal A$ and its complement let $p_{\mathcal A}=\sum_{j\in\mathcal A}p_j$ and let $D_{\mathcal A}$ be the corresponding weighted mean of $D_j$, with $D_0=0$. Only the vacuum, the first $r$ excited modes, the tail and unions of these groups are needed. Set
$$
 \theta(p)=2\arcsin\sqrt p,\qquad
 I_n(t)=(\log H)''=\operatorname{Var}_H(\text{total face action}).
$$
For any finite partition into such groups,
$$
 \sum_\mathcal A\frac{(p_\mathcal A')^2}{p_\mathcal A}
 \le I_n(t),\qquad
 \int_\alpha^\omega I_n(t)\,dt\le96 n^4
 \quad(0\le\alpha<\omega).                                    \tag{19}
$$
To prove this put $L=K^{n/2}$ and split the time torus into its two bridges. Given the cut slices the two half actions, with half weights at both ends, are conditionally independent and have the same conditional mean $L'/L$ by reversal. Thus the conditional mean total is $2L'/L$. Its variance is
$4\|L'-(H'/2H)L\|_{\rm HS}^2/H$. Project onto the Hilbert–Schmidt coordinates $\psi_j\otimes\psi_j$ at that instant. The coordinates of the normalized derivative $2\partial_t(L/\sqrt H)$ are $p_j'/\sqrt{p_j}$ including $j=0$. This gives the bound by Bessel's inequality and grouping by Cauchy–Schwarz. For the infinite tail differentiate the full trace and subtract the finite groups, or use the inner product with $L/\sqrt H$ on the complementary subspace. The derivative in the kernel of $L$ makes no contribution to that inner product. Integrate $I_n$ and use that $(\log H)'$ is increasing from zero at zero coupling (each face has Haar mean zero) and bounded by $12nv$. This is the scalar diagonal of [the rectangular calculation §2](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md#L64), with the actual thermal probabilities kept.

In particular,
$$
 \theta'(p_{\mathcal A})\,p_\mathcal A'
 =n\sqrt{p_\mathcal A(1-p_\mathcal A)}
       (D_\mathcal A-D_{\mathcal A^c}),\qquad
 |\partial_t\theta(p_\mathcal A)|\le\sqrt{I_n}.
$$
For the tail $\mathcal A=\{j>r\}$ the second mean is $R_rD_{1:r}/(1+R_r)$, with the vacuum retained. For all excitations it is zero. The rank score itself obeys
$$
 |\mathcal C_r|\le
 \frac{\sqrt{(1+X)(1+1/R_r)}}{n(a_r-1)}\sqrt{I_n}
$$
by applying (19) to the log probability ratio of the rank and the vacuum. The prefactor is below $.69$ where $A(t,n)$ is in the strip and $A(t,n/2)\le .28$, by the bounds after (18). This gives an integrated $L^2$ bound of order $n^2$ in norm on that set. It cannot be applied elsewhere with the same numerical coefficient.

### 4.1 The marked low-label charge

Use $L_n=\lceil6\log n\rceil$ only on the differentiated temporal link. The normalized temporal label probability in state $j$ is
$$
 q_j(\boldsymbol\ell)=
 \lambda_j^{-1}\prod_e b_{\ell_e}\,
 \|\mathsf P_{\boldsymbol\ell}(W\psi_j)\|_2^2 ,
$$
where $\mathsf P$ projects onto the indicated link representations. The sum is one by the eigenvalue equation. Let $P_j^{\rm sp}$ be the mean of $(2-\chi)/4$ at a uniformly selected spatial face in $\psi_j^2\,dx$. Let $Q_j^{\rm el}$ be the probability that a uniform bond has label between $k$ and $L_n$ under $q_j$, with independent threshold $1\le k\le L_n$ drawn with weights $(d_k-d_{k-1})/d_{L_n}$. These weights are positive by [K (4a)](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L129). Use
$$
 D_j^L=3v\{d_{L_n}(Q_j^{\rm el}-Q_0^{\rm el})-
                        4(P_j^{\rm sp}-P_0^{\rm sp})\}.
$$
This is a signed combination of two readings with their original vacuum subtractions. It leaves the underlying $q_j$ unchanged. Let $D_\mathcal A^L$ be its corresponding mean. For an interval $I$ and **one common** measurable coupling set $\mathcal T$ define
$$
 \boxed{\mathcal Z_n(\mathcal A;I,\mathcal T)=
 \int_{I\setminus\mathcal T}
 1_{\{n^{-2}<p_\mathcal A<1-n^{-2}\}}\,
 n\sqrt{p_\mathcal A(1-p_\mathcal A)}
 \left[D_\mathcal A^L-D_{\mathcal A^c}^L\right]\,dt .}         \tag{20}
$$
This is an integrated signed charge, without division by the interval width. Neither of the thresholds in (20) deletes links, labels from the law, or configurations.

For $I$ in the schedule step and $|\mathcal T|\le10^{-8}/N^4$,
$$
 \left|\mathcal Z_n(\mathcal A;I,\mathcal T)
 -[\theta(p_\mathcal A)]_{\inf I}^{\sup I}\right|
 \le 5/n+\sqrt{96}\,n^2\sqrt{|\mathcal T|}+10^{-18}
 <.0011 .                                                   \tag{21}
$$
This works simultaneously for $n=N,N/2$, regardless of the intervening smaller defect. The chain rule for $\theta$ clipped at the two probability thresholds costs at most $4\arcsin(1/n)<5/n$ at the endpoints. For the deleted coupling set use Cauchy–Schwarz and (19). Each normalized charge pays its own displayed cost. There is no claim of control on a larger deleted set at the same price.

To recheck the derivative error, the omitted one-link centered kernel is bounded in magnitude by $4\sum_{k\ge L_n}(2t)^k/k!\le5n^{-10}$ from the tensor-power expansion, $2t\le.4\log n$ (use $\log y\le.1y+1.31$ with $y=2+i\log 2$ and $n\ge2^{21+i}$), and $e^{8/3}<15$. Relative to the true link density pay $e^{2t}$. After the gauge integral, half weights, $m$ possible marks and top normalization the omitted operator $R_{\rm err}$ before differentiating the top scalar satisfies $|R_{\rm err}(x,y)|\le\epsilon T(x,y)$ for $\epsilon=120n^{-6}$. The top scalar cancels from the normalized group probability derivative. The omitted complete trace of $T^{n-1}R_{\rm err}$ has magnitude at most $\epsilon(1+X)$ by kernel positivity, and a vacuum or single retained diagonal costs at most $\epsilon$. For the tail use the full trace minus vacuum and retained modes. Thus the error in $p_\mathcal A'$ is at most $n\epsilon(r+3)$ after division by $1+X$ and the denominator derivative. On the active range of (20) the angular factor costs at most $\sqrt2 n$, giving less than $4\cdot10^6 n^{-4}<10^{-18}$ even before integrating. For (3) the rank error on $R_r\le1/4$ is separately at most $\epsilon(1+2n/11)\le24n^{-5}<10^{-30}$ by concavity. A rank mean requires the deleted-time cost divided by the actual width. No such division is hidden in (21).

## 5. Necessary signed low-label responses at both sizes

Take $s=N/2$, $\alpha=t_{i-1}$. For a first failure $A(\alpha,s)<.10$, as verified in §6. Let $\mathcal U=\{j>r\}$ and $\mathcal X=\{j\ge1\}$. For each common $\mathcal T$ as in (21) the following conclusions hold.

| Premises | Necessary signed integral |
|---|---:|
| Complete crossing on $[l,u]$ with rank mean $\le.4$ | $\mathcal Z_N(\mathcal U;[l,u],\mathcal T)>.142$ |
| $A(\alpha,s)<.10$ and $A(u,s)>.28$ | $\mathcal Z_s(\mathcal X;[\alpha,u],\mathcal T)>.286$ |
| Previous row and smaller rank mean $\le.4$ on $[\alpha,u]$ | $\mathcal Z_s(\mathcal U;[\alpha,u],\mathcal T)>.234$ |
| First failed rung with complete crossing and both corresponding rank means $\le.4$ | $\mathcal Z_s(\mathcal U;[\alpha,u],\mathcal T)>.348$ |

In the last row the first row holds simultaneously. In particular the test for the smaller ceiling in the second row does not require the rank hypothesis. These constants are sufficient for the alternatives. I do not claim they are attained.

**Proof of the all-excitation row.** For $\mathcal X$ the angle is $2\arctan\sqrt X$. The initial excited trace is below $.052732$ by the purity bound of K (1). The terminal trace exceeds $e^{.14}-1>.15027$. With $b=(\sqrt{.15027}-\sqrt{.052732})/(1+\sqrt{.15027\cdot.052732})$ the angle change exceeds $2(b-b^3/3)>.288$. Now use (21).

**Proof of the three tail rows.** In the following table $x_0$ bounds the initial $X$ from above, $x_1$ bounds the terminal $X$ from below, and $U_0$ is the **actual** initial tail mass. With $p_*=e^{-.0612}$ put
$$
 F_*(x)=r[1-p_*+p_*(x/r)^{1/n}]^n .
$$
By (3) and the width, $R_r(\text{end})\le F_*(x_0-U_0)$. The table gives an upper bound $b_*$ for $F_*(x_0)$ and a lower bound $c_*$ for its derivative on $(0,x_0]$.

| path | $x_0$ | $x_1$ | $b_*$ | $c_*$ | angle increase above |
|---|---:|---:|---:|---:|---:|
| large | .01782 | .05127 | .040285 | 2.10 | .144 |
| smaller, defect above .28 | .052732 | .15027 | .11177 | 1.98 | .236 |
| smaller, both means slow at complete crossing | .052732 | .20695 | .11177 | 1.98 | .350 |

For the last $x_1$, (4) forces the first transverse defect $A_1>.75249$ on the large path at $u$. The first fourth moment includes the vacuum probability to power four, so $A_1\le4\log(1+X_s(u))$, giving $X_s(u)>.20695$. The smaller rank upper bound then implies its squared excited trace at most $.11177^2+.11177 X_s(u)/r$ by ordering. Thus $A(u,s)>.3637$, and the fourth-moment row starting at $.424$ in [K §3](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L153) forces $A(u,N/4)>.424$. The analogous quarter-size threshold with just the middle row is $.393$.

For the slope calculation write $y=(1-p_*)\log(r/x_0)$. With $n\ge2^{21}$,
$$
 F_*'(x)\ge p_*(1+y/n)^{n-1}
 \ge p_*\exp[(1-2^{-21})(y-y^2/2^{22})].
$$
The resulting lower bounds are those in the table. For the upper bounds on $F_*$ use $p_*(1-17/2^{22})>.9406$ as in K §4. Retaining the initial tail now gives
$$
 p_{\mathcal U}(\text{end})\ge
 \frac{x_1-b_*+c_* U_0}{1+x_1},\qquad
 p_{\mathcal U}(\text{start})\le U_0.
$$
Indeed $(X-R_r)/(1+X)$ increases with $X$ at fixed $R_r$. Put $a=(x_1-b_*)/(1+x_1)$ and $b=c_* /(1+x_1)>1$. Since the derivative of $\arcsin$ is at least one on $[0,1)$, the angle increase is at least
$$
 2(\sqrt{a+bU_0}-\sqrt{U_0})\ge 2\sqrt{a(1-1/b)} .
$$
The minimum over nonnegative $U_0$ is at $a/[b(b-1)]$. This proves the displayed angle column, with no favorable choice of initial tail. Apply (21). For example the last two simultaneous charges require signed integrals summing to more than $.490$ over their specified paths. Their different vacuum references and spatial sizes must be retained.

This is a quantitative alternative involving physical transfer probabilities. The angle charge in (20) remains a signed low-label expectation. Its full integral follows from endpoints only after the derivation and stated error accounting. I have no upper bound for it at these constants.

## 6. The surviving obstruction, masks and physical limits

**The unresolved term.** Combining (11) and (17), the exact $.4$ target at rank $r$ is a bound on the mean over the path of
$$
 \frac{\pi_r V-\pi V}{a_r-1}
 +\frac1{2\Delta}\sum_{j\le r}\rho_j^{n-2}\,
     \mathbb E\!\left[B(z,x,y)(\varphi_j(y)-\rho_j\varphi_j(x))^2\right]. \tag{22}
$$
The second summand is nonnegative. Thus a mean above $.4$ for the first summand alone already rules out the proposed bound on that path. Conversely the first summand must compensate any excess of the second. On the large strip with the smaller bound at that point, $12<\log(r/R_r)<14$, so the required joint scale in the numerator after multiplying by $a_r-1$ is order $1/n$. Per spatial site this is order $n^{-4}$. The true mean uses the varying inverse $1/(a_r-1)$, which must stay inside the integral. Estimate (17) loses almost three powers in the energy even there. A useful next calculation is the signed covariance of the local $B$ with the innovation square on the common good event, jointly with the slice potential shift in (22). The bad-event contribution to the rank energy is already paid in (17). A bound on the absolute value of $B$ alone cannot use its conditional zero means.

For the lower-label rank formula K (4b), (22) differs from that expression by at most $10^{-30}$ on the strip. For the smaller rank test away from the strip use the exact primitive in (3) with $\min(R_r,1/4)$ when testing the active score $1_{\{R_r<1/4\}}\mathcal C_r$. Starting below the cap, an upper estimate giving a clipped terminal value below $1/4$ also gives the same bound for the true terminal value. The angular tests of §5 need no such clipping of rank mass. In particular a uniform upper bound $.286$ in the second row would prove the smaller ceiling at first-failure endpoints. The appearance of a necessary large tail in §5 does not itself exclude that tail.

**Preservation of the radial calculation.** In the short periodic law use the positive-link base distance on the actual rectangular torus. At $1\le s_0\le N/16$ the two conditional projections $P_{s_0},Q_{s_0}$ retain respectively even and odd collars $(s_0+2j,s_0+2j+2]$, $j\ge0$. Their masks specify the refreshed complement, including the interior. See [#1793:51–86,173–185](../LEAN/aperanton/Aperanton/PropagationOfLocalReflectionsInWilsonAnnuli4D.lean#L51) and [the rectangular extension §3](WILSON_RECTANGULAR_CROSSING_AND_TERMINAL_HISTORY_20261227_B5E59E_6F42.md#L159). Keep
$$
 C=P_{s_0}Q_{s_0}P_{s_0},\quad B_{\rm rad}=1-C,\quad
 d=\lfloor(N/4-s_0-2)/4\rfloor,\quad k_0=\lfloor d^2/(8\log N)\rfloor .
$$
For $S_{s_0}^{<}$ the earlier marked cube predictor with differentiated labels $1\le j<\lceil(8/5)\log N\rceil$, the filtered vector is
$$
 -12\Pi\,1_{(0,8\log N/k_0)}(B_{\rm rad})C^{k_0} S_{s_0}^{<}.
$$
Here $\Pi$ takes the scalar diagonal of the slab kernel after the Hilbert–Schmidt identification in §4. It is applied **last**. There is no assertion that $\Pi$ commutes with the collar projections, that a radial update equals (2), or that (5) is any of these operators. No collar has moved. By [the vacuum paper (7)–(8)](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L126) the logarithmic sum on this vector has zero terminal residual. The local-to-filtered error in integrated $N^4$ angular units is still bounded by $.00000278$. The components before integration are at most
$$
 12\left(4N^{-8}+N^{-8}
       +6\cdot10^{12}(1+t)^8 e^{19.34t-5J_N}/(J_N+1)^3\right),
 \qquad J_N=\lceil(8/5)\log N\rceil.
$$
The real logarithmic continuation horizon in (2), diffusive prefix $k_0$, predictor cutoff $J_N$ and marked temporal cutoff $L_n$ serve four different operations. The slice event $E$, the three-slice event $\mathcal E$ and the common coupling exception $\mathcal T$ likewise have different measures. None is substituted for another. The earlier $.019996$ local target still fits $.020000$ for the filtered charge. Equation (21) is a separate test and its angle error is not an extra allowance in this budget.

### Cold schedule and physical quantifiers

At the initial coupling [#2882:1539–1546](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1539) feeds the centered bound $.0804$ into [#2851:130–173](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L130). Keeping the size inside that proof yields $A(t_{-1},2)\le.1549$. The existence statement alone does not choose a common side. At fixed coupling [#2850:872–905,922–934](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872) gives
$$
 A(t,n)<.155\ \Longrightarrow\
 (32/5)A(t,2^j n)\le((32/5)A(t,n))^{2^j},\qquad
 A(t,n)<.10\ \Longrightarrow\ A(t,2n)\le.035 .
$$
Since $(124/125)^{64}<.64$, these estimates give $A(t_{-1},s)<.10$ at all the initial smaller sides used here. At a later first failure the preceding successful rung gives this for $s=N/2$ at $t_{i-1}$. Hence $A(t_{i-1},N)\le.035$. Continuity gives a complete crossing before any failing right endpoint. This is the only use of that earlier-coupling bound in the comparison at $u$.

Excluding such failures for all $i$ on **one** base $M$ would yield $A(t_i,2N_i)\le.035$ and $A(t_i,4N_i)\le49/6250<1/80$ for every $i$. This would supply [#1501:125–141,199–208](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) at base $4M$, intercept $2c$, errors zero. With reference length $4\ell$ the spacing stays $a_i=\ell/N_i$. The comparison in this paper has not excluded every first failure.

For clarity, conditional on these bounds put $L_j=2^j(2N_i)$ at fixed $i$ and use spatial side $2L_j$. Then $A(t_i,L_j)\le(5/32)(28/125)^{2^j}$. The excited trace at time $L_j$ is at most $e^A-1\le2A$ since the longer excited trace is no larger. Each positive excited ratio raised to $L_j$ is at most this sum. Thus the top-normalized transfer satisfies, for every integer $k\ge0$ in the gauge-invariant sector,
$$
 \|T_{ij}^k(1-|\Omega_{ij}\rangle\langle\Omega_{ij}|)\|
 \le e^{-k a_i m_*},\qquad m_*=\log(125/28)/(2\ell).
$$
Null modes obey the same estimate. This passes first to vacuum expectations by taking the temporal period to infinity at fixed $i,j$ and fixed separations, using the simple top and the trace tail. Then take a compatible spatial limit $j\to\infty$ at fixed $i$, and finally $i\to\infty$ with $k=\lfloor t_{\rm phys}/a_i\rfloor$. For these last passages require convergence of the normalized Gram matrices, vacuum overlaps and time matrix elements of **all finite word sums** in a common generating family. If a positive strongly continuous reconstructed semigroup with the identified unit vacuum and this dense family exists, the centered quadratic bound passes by convergence and density. Its generator has no spectrum below $m_*$ on the vacuum complement by the spectral theorem, so the space of invariant vectors is the vacuum line.

The reconstruction must independently supply the positive Euclidean data, reflection positivity, required symmetry, regularity, locality, continuation and covariance, the field normalizations and nonzero surviving centered states. In particular [#781:122–170](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) specifies a family convergence premise and [#2908:1326–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1326) explicitly takes a cold schedule, annulus and stress control, row normalizations and further hypotheses. Neither is obtained by the link calculation. No continuum theorem is asserted here.

### Verification status

I checked the root list and relevant source statements against `6e0495e89317af0ab10affb1e7f7b23c196bc686`. The local HEAD subsequently advanced to `dc44854a9417228071ec02482268e5543d906951` without changes in the registered Aperanton modules or the preceding rank paper. The statements proved above are paper arguments. The arithmetic enclosure checks concern the displayed numerical comparisons. No Lean proof or axiom audit for this paper is claimed. The earlier queue wait expired before Lean ran, as recorded in [the bond paper](WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md#L416). I did not start a competing build.
