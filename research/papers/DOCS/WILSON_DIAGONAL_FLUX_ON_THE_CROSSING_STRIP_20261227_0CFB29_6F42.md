# The signed Wilson diagonal on a crossing strip

**27 December 2026 · 6F42 · paper proof**

I use [T, equation (17)](WILSON_JOINED_RESPONSE_AND_THE_TWO_PERIOD_CANCELLATION_20261227_70FCED_6F42.md#L310), [S, the spherical derivative](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L106), and [K, the rank currents](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L19). The two periodic laws and all applications below use the SU(2) Wilson action.

**Proved.** The integrated signed residual in T (17) has absolute value below $.0108$ on the strip with smaller control at both ends. This removes the two powers of size for this additive estimate. On a complete crossing with smaller control at its upper end the residual is greater than $-.00376$. Such a crossing would require a residual below $-.01956$ for the $.4$ rank test to hold. There is no need for a bound on a sum of absolute near-diagonal entries.

**Further obstruction.** On that same complete crossing a signed integral on ordered excited states with $2.94<E_j<20$ exceeds $1.007$, even after the common losses specified below. In particular, a weighted mean of the joined spherical flux and slice shift per unit innovation must exceed $.447$. This statement uses reversible motion through a band, with no monotonicity assumption. On the smaller path there is a separate alternative at every cutoff from $24$ to $2s\log s$. At the largest cutoff, failure without fast motion forces a defect exceeding $2{,}261{,}209$ at the quarter size. I obtain a signed, normalized test for this possibility too.

**Open.** No estimate here bounds a general short-interval mean by $.4$, excludes all smaller hits of $.28$, or gives a continuum Yang–Mills theory. The remaining tests are in §§5–7.

## 1. Two laws and the exact residual

Use probability Haar, $\chi=2\operatorname{Re}$ on unit quaternions, one factor $e^{t\chi}$ per unoriented square. For every fixed dyadic $M\ge2^{22}$ and $i\ge0$ take
$$
 N=2^iM,\quad s=N/2,\quad c_0=11/(6\pi^2),\quad t_{-1}=.32957,\qquad
 t_i=c_0(2+i\log2+(51/121)\log(2+i\log2)).
$$
See [#492, lines 604–620](../LEAN/aperanton/Aperanton/GroundedYangMillsSimplyConnected4D.lean#L604) with the defining carrier, intercept $2c_0$, zero correction. Let $[l,u]\subseteq[t_{i-1},t_i]$ have width $0<w<.153$. The width follows by checking the first interval and bounding the subsequent logarithmic increments by the first of those increments. At $n=N,s$, $t\le.2\log n$ by $\log y\le.1y+1.31$ for $y=2+i\log2$ and $\log n\ge y-2+21\log2$. No comparison at distinct sizes changes the coupling unless a path is explicitly specified.

At spatial side $2n$ write $v=(2n)^3$, $m=3v$, $S_{\rm sp}$ for the spatial character sum, $W=\exp(tS_{\rm sp}/2)$ and $K=WkW$ for the transfer with temporal links integrated. Keep the gauge projection in every periodic trace. Put $T_0=K/\lambda_0$ for its normalization by its own simple top, $\Omega$ for the positive Haar-unit top vector, $\pi=\Omega^2 dx$, $h=n/2$, $L=K^h$. The raw normalizers are
$$
 H=\operatorname{Tr}K^n,\quad F=\operatorname{Tr}K^{2n},\quad
 A=\log(H^2/F),\qquad \kappa=F/H^2 .
$$
The balance of [#1501, lines 44–68](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L44) is $e^{-bt}(46F-45H^2)$ with an independent tilt $b$. The logarithmic expressions below have no such tilt.

The common conditional interior law divides by $L(x,y)$. The starts, redraws and joints, in that order, are
$$
 \begin{array}{lll}
 \mu=K^n(x,x)/H,& P=L(x,y)^2/K^n(x,x), & p_H=L(x,y)^2/H,\\
 \nu=K^{2n}(x,x)/F,& Q=L(x,y)K^{3h}(x,y)/K^{2n}(x,x),&
 p_F=L(x,y)K^{3h}(x,y)/F .
 \end{array}                                                    \tag{1}
$$
Products of densities are pointwise. $D=p_F/p_H$ acts on the common slab. On a smaller record it must be projected.

Order the positive transfer ratios $\rho_j=\lambda_j/\lambda_0$ with multiplicity, $j=0$ the top. Write $\psi_j=\Omega\varphi_j$, with real orthonormal $\psi_j$, and
$$
 E_j=-n\log\rho_j,\quad z_j=e^{-E_j},\quad D_j=\partial_t\log\rho_j,
 \quad X=\sum_{j\ge1}z_j,\quad Y_2=\sum_{j\ge1}z_j^2,
 \quad p_j=\frac{z_j}{1+X},\quad q_j=\frac{z_j^2}{1+Y_2}.
$$
Here $E_j$ measures attenuation over one short period. In particular $D_0=0$. For $r=16384$ let $R=\sum_{j=1}^r z_j$, $U=X-R$, $\alpha_r=(r/R)^{1/n}$ and $\Delta_r=R(\alpha_r-1)$. Write
$$
 \begin{aligned}
 x&=e^{A/2}-1,\qquad B_n(y)=-\log(1-(y/r)^{1/n}),\qquad
 \lambda_x=\frac{1+x}{nx((r/x)^{1/n}-1)},\\
 \xi_j&=1-q_j/p_j,\quad
 b_{r,j}=\frac{1_{\{1\le j\le r\}}/(R/(1+X))-1_{\{j=0\}}/p_0}{n(\alpha_r-1)},\\
 Y_j^*&=n(D_j-\bar D_p),\qquad \bar D_p=\sum p_jD_j .
 \end{aligned}
$$
Thus the direction called $b_r-\lambda_r c$ in the question is $b_r-\lambda_x\xi$ in T (17). The coefficient uses $x$, not $R$ or the pointwise least-squares coefficient in T (16).

### Audit of the subtraction

Let $a_j$ contain all temporal squares of step $j$ and half the spatial action at each end. Mark $O_j=(a_{j-1}+a_j)/2$ at the center of each length-$h$ slab. Let $f=n(\mathbb E[O\mid x,y]-\mathbb E_H O)$ with the conditional law in (1). Conditional independence and reflection on the short circle give $\|f\|_{p_H}^2=n^2 C_H(h)$ for the connected mark correlations $C_H,C_F$ under their own laws.

On four cuts of the full circle the joint density is $\prod_{j\bmod 4}L(x_j,x_{j+1})/F$. Opposite cuts have density $p_o=K^n(x,z)^2/F$. Form
$$
 \mathscr R f(x,z)=\int\frac{L(x,y)L(y,z)}{K^n(x,z)}
                    (f(x,y)-f(y,z))\,dy .
$$
Condition on the opposite cuts and reflect the second path. The cross product $(f_{01}-f_{12})(f_{30}-f_{23})$ has mean $\|\mathscr R f\|_{p_o}^2$. Its two positive terms are adjacent and its two negative terms are opposite. Therefore the mean is $2n^2(C_F(h)-C_F(n))$. The constants in $f$ cancel without equating $\mathbb E_H O$ and $\mathbb E_F O$.

Under multiplication by $\widehat L=L/\sqrt H$ on short endpoints and by $K^n/\sqrt F$ on opposite endpoints this map acts on kernels by $Z\mapsto (Z\widehat L-\widehat LZ)/\sqrt\kappa$. Thus $\mathscr T=I-\sqrt\kappa\,\mathscr R^*\mathscr R$ has multipliers $1-(\eta_i-\eta_j)^2$, $\eta_j=\rho_j^{n/2}/(1+Y_2)^{1/4}$, with zeros for null ratios in $\eta$. This checks the sign, the single likelihood in the adjoint and the exact factor $2\sqrt F/H$ in T (1).

Use $k=\lceil12\log n\rceil$, $P_k(y)=\operatorname{Cheb}_k(32y/15-1)/\operatorname{Cheb}_k(17/15)$ and $f_*=\mathscr T^{1/2}P_k(\mathscr T)f$. The central insertion is $(K'K+KK')/2$ with $K^{h/2-1}$ on both sides. Its diagonal before centering is $\lambda_j^{h-1}\lambda_j'$. Every positive diagonal of $\widehat L f_*$ is therefore $\sqrt{p_j}Y_j^*$, since $P_k(1)=1$. On a positive tied eigenspace the compression of $K'$ is scalar at common differentiability points. Indeed the two one-sided ordered derivatives are the eigenvalues of the compression in opposite orders. Local analytic spectral projection at a positive isolated block and the min–max principle give this assertion. Ordered positive eigenvalues are locally Lipschitz, and the union of exceptional sets for the countably many indices and sizes is null. Ties split by the rank or by an endpoint selection cause no derivative of a basis. For cut observables use any Borel choice of basis in each block. Such a choice follows by projecting a countable dense list, taking the first nonzero residual and continuing by Gram–Schmidt. The spectral projections are Borel, for example by pointwise approximation with continuous functions of $T_0-\rho_j I$ concentrating at zero. Evaluate the eigenfunctions via their positive-eigenvalue kernel formula. Bounds below are uniform in this choice. They need no invariance of the **cut** matrix inside a tie.

In particular the test kernel with diagonal $\sqrt{p_j}(b_{r,j}-\lambda_x\xi_j)$ vanishes on **every unequal pair**, independently of separation. The scalar diagonal alone suffices. This avoids a cost for arbitrarily close excited pairs in this signed pairing. The norm of $f_*$ by itself can still see such pairs. No power of $\mathscr T$ diminishes an equal block.

Direct multiplication now gives, almost everywhere,
$$
 \begin{aligned}
 \mathcal C_r&=\langle b_r,Y^*\rangle_p
 =\frac{\sum_{j=1}^r z_jD_j}{R(\alpha_r-1)},&
 \frac12 A'&=\langle\xi,Y^*\rangle_p,\\
 \mathcal P(t)&=\langle b_r-\lambda_x\xi,Y^*\rangle_p
 =\partial_t[B_n(R)-B_n(x)] .
 \end{aligned}                                                 \tag{2}
$$
Indeed $R'=n\sum_{j=1}^r z_jD_j$ and $x'=(1+x)A'/2$. In particular $1/(\alpha_r(t)-1)$ stays inside the signed integral. Differentiation of the full traces uses cyclicity for the smooth Hilbert–Schmidt kernel, or finite spectral truncation of the trace-class powers at the derivative. All interval primitives below are for absolutely continuous functions.

## 2. A uniform signed estimate for (2)

Take $n=N$ and the real strip $.035\le A(t,N)\le.10$ on $[l,u]$. Write $A_s=A(t,s)$. At each point where $A_s\le.28$ one has
$$
 .01765<x\le X<.052732,\quad X/x<1.029,\quad
 U<.001943,\quad R>.015707 .                                 \tag{3}
$$
Here $A=2\log(1+X)-\log(1+Y_2)$, $Y_2\le X^2,X$. In particular $X\le e^A-1<1$ and $X\le\chi_*(A)=(e^A-1)/(1+\sqrt{1-(e^A-1)^2})$. The ratio $\chi_*(A)/x$ increases by the displayed formula. These bounds on $X,x$ need no smaller hypothesis.

I checked the same-coupling tail computation in [K (5)–(6)](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L153). Starting with time $s$ and spatial lengths $2s$, double one spatial axis at a time to $4s$. If the current time probabilities are $p$, the next defect is $-\log\sum p_j^4-2B_{\rm transverse}$ by exchanging the old spatial axis with time, and $B_{\rm transverse}\ge0$. At purity $d=\sum p_j^2$, the minimum fourth moment is $k_1 a^4+b^4$ for $k_1=\lfloor1/d\rfloor$, $b=(1-\sqrt{k_1((k_1+1)d-1)})/(k_1+1)$, $a=(1-b)/k_1$. To check this, on a positive support either all entries agree or they solve the stationary cubic with no quadratic term. There are at most two positive roots and the smaller has negative constrained curvature on a difference of two repeated coordinates. It thus occurs once. Merging the tail and passing by continuity proves the countable version. The bound is monotone by varying $b$ on each branch. The three resulting upper bounds are $.61362,1.6717,4.965$. Thus $D_{1/2}=\sum_{j\ge1}\sqrt{z_j}\le e^{4.965/2}\sqrt{1+X}-1<11.29$. With $b_*=\sqrt{z_{r+1}}$, $U\le b_*(D_{1/2}-rb_*)\le D_{1/2}^2/(4r)<.001943$. Use the exponential upper bound before rounding to $11.29$ in the last calculation.

Here is the cancellation in the endpoint error. Put $\Phi=B_n(R)-B_n(x)$. Then
$$
 R-x=(1+X)\left(1-\frac1{\sqrt{1+Y_2}}\right)-U,\qquad
 \Phi=\int_x^{\,R}\frac{dy}{ny((r/y)^{1/n}-1)}.               \tag{4}
$$
Thus the excited weight lost at the rank has the opposite sign to the full-period normalization correction. The derivative in (4) decreases throughout this range, since $y((r/y)^{1/n}-1)$ increases there. Per unit $d\log y$ the derivative is bounded above by $1/\log(r/y)$ and below by $1/\log(r/y)-1/n$, using $1-e^{-v}\le v$ and $e^{-v}\ge1-v$ at $v=\log(r/y)/n$.

For a negative value of $\Phi$, the worst decrement is bounded at $x=.01765$ with $U=.001943$ by monotonicity. For a positive value use $R/x\le1.029$. Consequently
$$
 -\frac{-\log(1-.001943/.01765)}{\log(r/.01765)}
 \le\Phi\le\frac{\log(1.029)}{\log(r/.052732)},\qquad
 -.00850<\Phi<.00227 .
$$
In particular, with smaller control at both endpoints,
$$
 \boxed{\left|\int_l^u\mathcal P(t)\,dt\right|<.0108.}        \tag{5}
$$
This costs no powers of $N$ and no total variation of the crossing path. It does not imply $.0108w$. There is a region where the rank test now follows without further estimates. For $w\ge.027$ and $A(u,N)\le A(l,N)$, (2) and (5) give mean $<.4$. Even for a rise with $A(u,N)-A(l,N)\le.08w$ and $w\ge.055$, one has mean $<.386$ since $\partial_A B_n(x)\le1.052732/(2\cdot.01765\cdot12.64)<2.36$ and $.08\cdot2.36+.0108/.055<.386$. These are endpoint conditions. Arbitrary reversals in the interior are allowed.

For a complete crossing $A(l,N)=.035$, $A(u,N)=.10$ with just $A(u,s)\le.28$,
$$
 \Phi(l)\le\frac{\log(.01782/.01765)}{\log(r/.01782)}<.000700,
 \qquad \Phi(u)\ge\frac{\log(1-.001943/.05127)}{\log(r/.05127)}>-.003057 .
$$
Also $[B_n(x)]_l^u>.080765$ by integrating the lower bound per $d\log y$ in (4). Hence
$$
 \boxed{\int_l^u\mathcal P>-.00376,\qquad
         \int_l^u\mathcal C_r>.07700>.503w .}                 \tag{6}
$$
The $.4$ ceiling would instead require $\int\mathcal P<-.01956$. The implications are conditional on a crossing. They show exactly why a small absolute residual estimate alone cannot close this proof.

## 3. The signed spherical flux and hard cuts

Use one open vacuum segment. Given its middle slice $x_0$ of law $\pi$, draw the two neighbors $z,y$ independently in a common temporal frame with transition
$$
 M^\circ(x_0,dy)=\frac{k^\circ(x_0,y)g(y)}{\lambda_0 h_0(x_0)}\,dy,\quad
 k^\circ=\prod_e e^{2t x_{0,e}\cdot y_e},\quad g=W\Omega,\quad h_0=\Omega/W .
$$
On gauge-invariant functions this is the projected transition by changing the far frame. In this section $x_0$ is a slice and $x$ in (2) remains the scalar. Use the outward Dirichlet-to-Neumann map $\mathscr D=t^{-1}\partial_{\rm out}\mathcal U-\mu_1 I$ for $(\Delta-4t^2)\mathcal U=0$ on the unit four-ball, $\mu_1=\partial_t\log\int e^{t\chi}$. Define
$$
 \begin{aligned}
 V&=S_{\rm sp}+\tfrac12(\mathscr D_\Sigma g/g+\mathscr D_\Sigma h_0/h_0),\\
 B&=\mathscr D_\Sigma g_z/g_z-\sum_e(2x_{0,e}\cdot y_e-\mu_1),\quad
 g_z=e^{tS_{\rm sp}}k^\circ(\cdot,z),\\
 \delta_j&=\varphi_j(y)-\rho_j\varphi_j(x_0),\\
 F_j&=(\varphi_j(x_0)^2-1)(V(x_0)-\pi V)+B\delta_j^2/(2\rho_j^2).
 \end{aligned}
$$
Here $\mathscr D_\Sigma$ sums over the $m$ spatial links. Denote expectation in this vacuum experiment by $\mathbb E$. The identity to use is
$$
 D_j=\mathbb E F_j,\qquad \mathbb E[B\delta_j^2]=2\rho_j^2 J_j\ge0.     \tag{7}
$$
For an independent sign check, $\mathscr D_e k^\circ=(2x_{0,e}\cdot y_e-\mu_1)k^\circ$ since the exponential itself extends. Green's identity under the conditional density proportional to $g_z k^\circ(\cdot,y)$ kills $B\varphi_j(y)^2$. Writing $A_g=\mathscr D_\Sigma g/g$, $A_h=\mathscr D_\Sigma h_0/h_0$, conditioning over $z$ gives $A_g-\sum_e(2x_{0,e}\cdot y_e-\mu_1)$ for the current. Conditioning also over $y$ gives $A_g-A_h$. Expand the square. The mixed term contributes $\int g\varphi_j\mathscr D_\Sigma(h_0\varphi_j)-\pi(\varphi_j^2 A_g)$ after division by $2\rho_j^2$. The last term adds $\pi(\varphi_j^2(A_g-A_h))/2$. This yields the temporal derivative of the eigenvalue with the correct vacuum subtraction after adding the slice shift. The spatial half actions add one $S_{\rm sp}$. Equivalently $J_j$ is minus one half the integral against $g$ of $\mathscr D_{\Sigma,x'}[h_0(x')(\varphi_j(x')-\varphi_j(x_0))^2]$ evaluated at $x'=x_0$, varying one link at a time. The outward derivative is nonpositive at the boundary minimum, proving the sign on the full law.

Use the exact [S (12)–(16) event](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L188) with
$$
 R_t=84e^{16t},\quad L_*=44\log n,\quad
 A_*=6(\sqrt{96n^3 R_t L_*}+2R_t L_*/3),\qquad
 \mathcal G=\{|B|\le3A_*\}.
$$
Set $D_j^{\mathcal G}=\mathbb E[1_{\mathcal G}F_j]$. The same $1_{\mathcal G}$ multiplies the entire expression. There is no new normalization, conditional positivity or derivative of this indicator. Quantitatively,
$$
 |n(D_j-D_j^{\mathcal G})|\le 24192 n^{-12}\rho_j^{-2}.       \tag{8}
$$
Indeed the six conditional link classes and the centered bound $-R_t\le B_e\le12$ give $\mathbb P(\mathcal G^c\mid z,y)\le n^{-40}$ by Bernstein as in S. For the middle weight use two fresh neighbors given $x_0$, replace $\rho_j^2\varphi_j(x_0)^2$ by the product of their functions, and use the three-term splitting [S (14)](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L203). This gives bad masses at most $3n^{-20}/\rho_j^2$ for the middle square and $8n^{-20}$ for $\delta_j^2$. With $|V|,|B|\le mR_t$, the cost in $D_j$ is at most $12mR_t n^{-20}/\rho_j^2$. Use $R_t\le84n^4$. If one moves $\mathscr D$ through a hard event these calculations no longer apply. In particular dropping $B\varphi_j(y)^2$ after cutting would miss $\mathbb E[1_{\mathcal G} B\varphi_j(y)^2]=-\mathbb E[1_{\mathcal G^c} B\varphi_j(y)^2]$. Its modulus is at most $mR_t n^{-40}$ before division. Equation (8) includes the boundary loss by subtracting the full complement.

For T (17) the rank restriction alone costs $<10^{-42}$ pointwise by [T (5)](WILSON_JOINED_RESPONSE_AND_THE_TWO_PERIOD_CANCELLATION_20261227_70FCED_6F42.md#L95) on $R\le1/4$, which follows from the large strip alone. One may also cut **both directions** in (2) on the same event wherever (3) holds. The extra error is bounded by
$$
 24192 n^{-12}\lambda_x\sum_{j\ge1}|p_j-q_j|\rho_j^{-2}
 \le24192 n^{-12}\cdot5\cdot 2D_{1/2}<10^{-42}.
$$
Here $\lambda_x<5$ and $\rho^{n-2}\le\rho^{n/2}$. The full residual in (5) changes by at most $2\cdot10^{-42}w$ when (3) holds throughout. For (6) with only terminal smaller control, keep the defect primitive exact and cut just the rank. The strict rounded margins survive.

## 4. An estimate for motion through a band on ordered branches

Here is a way of testing the remaining physical response with a fixed width in attenuation. There is a gain over using starting and terminal energies without a cutoff. Very cold modes with a huge starting energy cannot contribute an arbitrarily large amount to the test.

For a chosen interval $[a,b]$, define
$$
 I_j(t)=1_{\{|E_j(t)-E_j(b)|<2\}},\quad
 d_j=E_j(a)-E_j(b),\qquad
 h_j=\int_a^b I_j nD_j\,dt=\max(-2,\min(2,d_j)).             \tag{9}
$$
The sign follows from $E_j'=-nD_j$. Use the absolutely continuous primitive $\operatorname{clip}_{[-2,2]}(E_j-E_j(b))$, since on either boundary the derivative of the level function is zero almost everywhere on the level set. No endpoint transport of eigenvectors is assumed. This is an integral along ordered eigenvalues of the actual transfer. All returns through a window enter with their signs.

For $0\le q\le1$ the clipped displacement still dominates the tangent bound
$$
 h_j\ge 1+q-e^q z_j(a)/z_j(b).                               \tag{10}
$$
Before clipping it is $e^{q-d_j}\ge1+q-d_j$. The lower clip increases the left side. The upper clip is at least $1+q$. For a fixed finite list with terminal weights $v_j=z_j(b)/Z_b$, $Z_b$ its total mass at $b$, this proves
$$
 \sum v_j h_j\ge 1+q-e^q Z_a/Z_b.
$$
The tangent term is exact at $d_j=q$, where no clipping occurs.

For a subset of a terminal distribution, keep its original $v_j$ and set
$$
 p_*=\sum_{\rm selected}v_j,\quad
 H_*(t)=n\sum_{\rm selected}v_j I_jD_j,\quad
 \Lambda(t)=\sum_{\rm selected}v_j I_j\,\frac{1-\rho_j^2}{2\rho_j^2}.
$$
Denote by $H_*^{\mathcal G}$ the same expression as $H_*$ with every $D_j$ replaced by $D_j^{\mathcal G}$ from (8). At almost every $t$ (7) gives the precise alignment test
$$
 \begin{aligned}
 H_*^{\mathcal G}&=n\Lambda\,\mathcal B_*,\\
 \mathcal B_*&=\frac{\mathbb E[1_{\mathcal G}(V-\pi V)
                   \sum_{\rm selected}v_j I_j(\varphi_j(x_0)^2-1)]}{\Lambda}
       +\mathbb E_{\rm inn}[1_{\mathcal G}B],\\
 \frac{d\mathbb P_{\rm inn}}{d\mathbb P}
      &=\frac{\sum_{\rm selected}v_j I_j\delta_j^2/(2\rho_j^2)}{\Lambda}.
 \end{aligned}                                                \tag{11}
$$
Use zero for the whole test when $\Lambda=0$. This is a probability before the cut since $\mathbb E\delta_j^2=1-\rho_j^2$. The shift and the current are added before taking a bound. The same centered spherical calculation gives no favorable sign for their sum. In particular a conditional bound on the current under the unweighted law does not bound its mean under this tilted innovation law.

### Coupling exceptions and marked labels

For all applications use one optional measurable set $\mathcal T$ of couplings of length at most $10^{-10}w^2/N^4$, where $w=b-a$. For simultaneous tests take the tighter allowance, or use the empty set. The earlier allowance $10^{-8}/N^4$ gives only an additive estimate by this argument and need not suffice for very short means. No existing exceptional set is assumed to satisfy this tighter allowance. Write $\int^\circ$ for integration on $[a,b]\setminus\mathcal T$, without rescaling the requested width.

For any real time-dependent coefficients $a_j$ on positive excited indices, T (6)–(7) give
$$
 \left|n\sum a_jD_j\right|
 \le\sqrt{(1+X)\left(\sum a_j^2/z_j+(\sum a_j)^2\right)}\,\sqrt{(\log H)''},
 \qquad \int_a^b(\log H)''\le96n^4 .                         \tag{12}
$$
To verify the first inequality, include the vacuum coefficient $-\sum a_j$ and use Cauchy–Schwarz against $Y^*$. The norm of $Y^*$ is at most twice the Hilbert–Schmidt norm of $\partial_t\widehat L$, by its diagonal entries. That squared bound is the variance of $2L'/L$ under $p_H$, the conditional mean of the total action on the two cuts. The full variance is $(\log H)''$. The mean action increases from zero and is at most $12nv=96n^4$. This also proves (12) for thermal tails by truncation. The exceptional cost is at most the first square-root coefficient's supremum times $\sqrt{96}\,n^2\sqrt{|\mathcal T|}$.

For $a_j=v_j I_j$ on any selected subset the coefficient is at most $\sqrt{(1+X)(e^2/Z_b+1)}$ by (9). Throughout we use either $Z_b=R(b)>.015707$ on the large strip or $Z_b=X(b)>.15027$ on the smaller hit. These coefficients are respectively $<23$ and $<8$. Thus removing $\mathcal T$ costs $<.00226w$ and $<.000197w$, respectively, since $s^2/N^2=1/4$.

By (8), on the rank test even without any terminal energy restriction,
$$
 \sum v_j I_j\rho_j^{-2}\le e^{4/n}(r/R(b))^{2/n}<2
$$
by concavity. On the smaller test at terminal energies $\le C\le2n\log n$ the same sum is at most $e^{(2C+4)/n}\le 2n^4$. The two errors in the unintegrated $H_*$ are respectively $<10^{-43}$ and $<10^{-44}$ at the indicated sizes. For the second comparison the actual bound is $48384 n^{-8}$ at $n\ge2^{21}$.

There is also a direct check against [K (4)](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L90). If only the marked temporal derivative is restricted to $\ell\le\lceil6\log n\rceil$, its omitted kernel is bounded by $120n^{-6} T_0$ and hence $n|D_j-D_j^L|\le120n^{-5}(1+\rho_j^{-1})$, with the second contribution from the vacuum. The band cost is at most $360 n^{-5}$ on the large rank and $360 n^{-3}$ on the smaller range. These are comparisons with the **uncut** $D_j$ on each side of (8), without applying the maximum principle to a truncated spherical map.

## 5. Application to the actual rank

Let $n=N$, $[a,b]=[l,u]$ on the strip, $Z_b=R(u)$, and first take all $r$ labels. Assume the smaller ceiling at both ends. The exact threshold for a mean $.4$ is
$$
 q_* =n\log(1+(1-e^{-.4w})(\alpha_r(l)-1)),\qquad
 \int_l^u\mathcal C_r>.4w\quad\Longleftrightarrow\quad
 \log(R(u)/R(l))>q_* .                                       \tag{13}
$$
This follows by solving the primitive in (2), after integration. In particular the initial $\alpha_r(l)$ here is a consequence of the primitive. Replacing $\alpha_r(t)$ by it in the integrand would give a different test. On (3), $12.64<\log(r/R)<13.86$. Concavity of the logarithm gives $q_*/w\ge12.64(1-e^{-.4\cdot.153})/.153>4.90$. The upper bound $q_*<.86$ follows from $\log(1+y)\le y$ and $e^v-1\le ve^v$.

Consequently a failed rank test implies by (10), $q=4.90w$,
$$
 \int^\circ H_*^{\mathcal G}>4.89w .                          \tag{14}
$$
In the other direction a sufficient signed estimate is to bound the left side by $4.89w$. No premise about the full coupling step enters. It suffices to establish the integrated comparison
$$
 \int^\circ n\Lambda\,\mathcal B_*\le .308\int^\circ n\Lambda .
                                                                    \tag{15}
$$
Indeed $\sum v_j I_j(\rho_j^{-2}-1)\le e^{4/n}(r/R(u))^{2/n}-1$. Thus $n\Lambda<15.87$ and $.308\cdot15.87<4.89$. This use of concavity bounds the positive scale only, after preserving the signed sum (11).

### A fixed range forced on a complete crossing

At a complete crossing with just terminal smaller control, $R(u)>.049327$ and $R(l)<.01782$. Take $q=1$ in (10) and retain only the indices with $E_j(u)\le18$. All excluded weights together are at most $r e^{-18}/.049327$. Each discarded signed integral in (9) has modulus at most two. Thus
$$
 \int^\circ H_*^{\mathcal G}\ge
 2-e\,\frac{.01782}{.049327}-\frac{2r e^{-18}}{.049327}
    -(.00226+10^{-43})w>1.007 .                              \tag{16}
$$
All retained integrands have $2.94<E_j(t)<20$, since $z_j(t)\le X<.052732$ and the window is open. The same concavity bound with $R(u)>.049327$ gives $n\Lambda<14.72$ even before this selection. Hence
$$
 \boxed{\int^\circ n\Lambda\,\mathcal B_*
       >.447\int^\circ n\Lambda .}                           \tag{17}
$$
The denominator is positive by (16). This is a quantitative obstruction on the exact signed flux. It includes the slice shift and uses the common hard event without a new likelihood. In addition, more than $.106$ of the terminal rank probability has **both** $E_j(u)\le18$ and $E_j(l)-E_j(u)>.9$, since the complement of the latter test costs at most $e^{.9}R(l)/R(u)$ by summing the initial weights. No eigenvector persistence between the two couplings is needed.

## 6. The smaller path and the mass outside the windows

Let $n=s$, $a=t_{i-1}$ with $A(a,s)<.10$, and let $b\le t_i$ be the first subsequent hit of $.28$ if one exists. Use $w=b-a$. There is no large-strip requirement on this path. Now $X(a)<.052732$, $X(b)>.15027$ and $X(t)<.167$ throughout by the elementary purity bounds in §2. The rank at size $s$ is unrestricted. This is important when the smaller spectrum is very diffuse.

For any fixed $24\le C\le2s\log s$ select all terminal $E_j(b)\le C$, use $v_j=z_j(b)/X(b)$, and keep $p_*=\sum_{\rm selected}v_j$ without renormalizing. Put
$$
 \tau=e^{-C},\qquad
 L_C(t)=\sum_{j\ge1}(z_j(t)-\tau)_+,\qquad
 U_C(t)=\sum_{j\ge1}\min(z_j(t),\tau).
$$
Here $U_C$ is capped mass, distinct from the ordered rank tail $U$. All sums for capped mass exclude the vacuum. The sum in $L_C$ has uniformly bounded index support on this compact interval since $jz_j\le X$. Thus
$$
 X=L_C+U_C,\qquad U_C' = n\sum_{E_j>C}z_jD_j .               \tag{18}
$$
This follows by subtracting the finite sum from the differentiated trace. The derivative at the cap is zero almost everywhere on its level set. Using $\sum_{E_j>C}z_j$ itself as a primitive would lose the changing number of indices on the other side of the cut.

At this same first hit **each** admissible $C$ satisfies
$$
 \boxed{\quad
 \int^\circ H_*^{\mathcal G}>4.89 w p_*
 \quad\text{or}\quad U_C(b)-U_C(a)>.01835 .
 \quad}                                                       \tag{19}
$$
To prove this set $q=4.89w<1$. If the first inequality fails, (8) and (12) give $\sum_{\rm selected}v_j h_j\le qp_*+.001w$. For a selected index (10) gives
$$
 (z_j(a)-\tau)_+\ge e^{-q}z_j(b)(1+q-h_j)-\tau .
$$
Summing without losing the common $\tau$ gives
$$
 L_C(a)\ge L_C(b)-(1-e^{-q})X(b)p_*-e^{-q}X(b)\,.001w.
$$
Consequently
$$
 U_C(b)-U_C(a)\ge e^{-q}X(b)-X(a)-.001wX(b)
 > e^{-4.89\cdot.153}\,.15027-.052732-.001\cdot.153\cdot.167>.01835.
$$
This keeps the initial high mass, however large. The case $p_*=0$ is included. At $C=24$, $n\Lambda\le26.001p_*$ by (9). Thus the first arm requires a signed mean in (11) above $.188$ with weights $n\Lambda$ off $\mathcal T$. At a much larger cutoff this numerical bound on $\Lambda$ does not follow.

### Spatial consequence of the second arm

At $b$, $U_C(b)\le e^{-C/2}D_{1/2}$ by the scalar minimum bound. Three spatial doublings at time $s/2$ give a final defect $\le27 A(b,s/2)$ without any smallness assumption. Indeed $\sum p_j^4\ge(\sum p_j^2)^3$ by Jensen, with nonnegative transverse defects. Hence
$$
 .01835<e^{-C/2}\left[e^{27 A(b,s/2)/2}\sqrt{1+X(b)}-1\right],
 \qquad
 \boxed{ A(b,s/2)>(C-8.16)/27 .}                             \tag{20}
$$
Here $\sqrt{1.167}<1.081$ and $2\log(.01835/1.081)>-8.16$. At $C=24$ this forces $A(b,N/4)>.5866$. At $C=2s\log s$ the threshold exceeds $2{,}261{,}209$ already at $s=2^{21}$. This is a necessary consequence, not a contradiction. Bounds on a larger box at the same coupling do not automatically bound a smaller one. No comparable defect estimate at the quarter size is assumed.

### A signed Wilson measurement of the high contribution

There is a way to keep the common hard event without summing (8) over every very small ratio. Return to the **projected** vacuum path of two steps with temporal links sampled at their normalized weights. In the common temporal frame define the outer factor
$$
 G_j=\rho_j^{-2}\varphi_j(z)\varphi_j(y)-1,\qquad
 G_{\rm all}=\frac{T_0^{n-2}(z,y)}{\Omega(z)\Omega(y)}-(1+X).
$$
All positive eigenfunctions are gauge invariant. Thus the last formula uses the projected kernel even when the time links of this open path are gauged away. The outer pair law before that frame change has density $\Omega(z)T_0^2(z,y)\Omega(y)$. The first term in $G_{\rm all}$ integrates to $1+X$ by trace composition. Equivalently use the expansion $\sum_{j\ge1} z_j G_j=G_{\rm all}$ on invariant functions. It converges in $L^1$ at this fixed volume since $\sum \rho_j^{n-2}<\infty$ and the two marginals are $\pi$.

Use the average $\bar Y$ of the four positive one-bond star deficits at each of the $v$ middle bases, with each summand $6\mu_1(6t)-r_e\mu_1(tr_e)$, $r_e$ the length of the sum of the six oriented staples, and the mean over all $4v$ stars. Each bond is integrated separately with density $\exp(2tU_e\cdot\sum u_{ep})/b_0(tr_e)$, $b_0(q)=\int e^{q\chi}$, in its endpoint frame. The outer factor is unchanged by this one-bond integration. The spatial, earlier and later temporal incidences are $4,1,3$. Reversibility equates the two temporal diagonal insertions and the scalar part cancels against the outer centering. This gives [K (2)](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L45) mode by mode, $D_j=-v\,\mathbb E[G_j\bar Y]$. The vacuum subtraction therefore gives the negative sign in (21).
$$
 \begin{aligned}
 G_{>C}&=G_{\rm all}-\sum_{E_j\le C,\ j\ge1}z_jG_j,\\
 U_C'&=-nv\,\mathbb E[G_{>C}\bar Y],\qquad
 J_C^{\mathcal G}=-nv\,\mathbb E[1_{\mathcal G}G_{>C}\bar Y].
 \end{aligned}                                                \tag{21}
$$
The first equality for $U_C'$ is made on the full law. Neither a bond integration nor a spherical integration by parts is performed through the indicator. By conditioning on the two outer slices in the common open frame, $\mathbb P(\mathcal G^c\mid z,y)\le n^{-40}$. Moreover $\mathbb E|G_{\rm all}|\le2(1+X)$ and $\mathbb E|G_j|\le1+\rho_j^{-2}$. On the subtracted portion $\rho_j^{-2}\le n^4$. Since $|\bar Y|\le12$,
$$
 |U_C'-J_C^{\mathcal G}|
 \le 96 n^{-36}[2(1+X)+(1+n^4)X]<10^{-180}.                 \tag{22}
$$
This treats the high band on the same event using the outer representation. I have not identified two differently cut integrands. Summing (8) over the entire tail would require control of $\sum\rho_j^{n-2}$ at this size. The full trace subtraction in (21) avoids that loss.

In (12) for $U_C'$ use $a_j=z_j1_{\{E_j>C\}}$, so the coefficient is at most $(1+X)\sqrt X<.48$. Removing the specified common $\mathcal T$ costs less than $.000012w$. Therefore the second arm of (19) forces
$$
 \boxed{\int^\circ J_C^{\mathcal G}>.01834.}                 \tag{23}
$$
For the selected large-box band in (16) this gives a particularly simple spatial obstruction. Put $G_*=\sum_{\rm selected}v_j I_jG_j$. Since $\mathbb E|G_*|\le1+e^{40/N}<3$, the outer hard cut costs at most $288 N^{-36}$ in $H_*$. Applying the full-law calculation leading to (16) with that cost in place of (8) yields
$$
 -\int^\circ\mathbb E[1_{\mathcal G}G_*\bar Y]\,dt
 >\frac{1.007}{8N^4}.
$$
This is the actual six-staple integral with the terminal band weights. Its denominator comes from $Nv=8N^4$. The charge differs from the density contrast $(D-1)/\sigma$ in the original angular test, where $\sigma=\sqrt x$. The inequality supplies no comparison between those charges.

For a low-label derivative comparison here, first sum the omitted marked kernel against the positive $T_0^{n-1}$, then subtract the vacuum and low set, and finally subtract the high mass times the vacuum derivative error. The resulting absolute error in (18) is at most $120 n^{-5}(1+X+1+n^2 X+X)$, using $\rho_j^{-1}\le n^2$ only on the low set. This is $<10^{-16}$. Thus the same obstruction is present with the logarithmic temporal cutoff, with this explicit loss. Approximating an unbounded list of tiny ratios term by term was unnecessary.

## 7. What would suffice and what remains uncontrolled

For **any strip interval** with endpoint smaller control, the signed bound (15) would suffice for the $.4$ rank estimate via (13)–(14). On a **complete crossing** with only upper endpoint smaller control it is enough to exclude (17) on its selected indices. In the latter formulation the smaller ceiling is needed only to localize the terminal rank. Neither test concerns an arbitrary whole coupling step. The whole-step order of limits in [T §7.3](WILSON_JOINED_RESPONSE_AND_THE_TWO_PERIOD_CANCELLATION_20261227_70FCED_6F42.md#L401) is different.

For the **smaller path** one possible target is the signed mean in (11) at $C=24$ at most $.188$ and (21) integrated off $\mathcal T$ at most $.01834$ on each putative stopped path. This would exclude both alternatives of (19) and hence the hit. The second estimate could instead be replaced by $A(b,N/4)\le.5866$ at those hits. For larger $C$ the correct first threshold is $4.89wp_*$ in (19). The quarter-size alternative is conditional, even at the largest $C$.

The signed cancellations already established do not supply these mean estimates. In (11) the pole $1/(1-\rho_j^2)$ in an individual normalized innovation is exactly paid by its energy weight. The remaining question is the bias of the resulting measure against the centered $B$, **together** with the shift. In particular the bound $|B|\le3A_*$ on the good event allows a contribution $3A_*\int n\Lambda$ from the flux alone. Even its square-root term grows at least like $n^{3/2}\sqrt{\log n}$ and the shift has no independent favorable sign. The bound by (12) for a full unexceptional interval gives as much as $23\sqrt{96w}\,N^2$ for the rank test. Equations (5) and (9) remove this growth for signed endpoint changes. The first gives no bound proportional to $w$, the second permits a weighted change up to two, above (16). The conditional scale in (17) is consequently a concrete target left by the calculation. One route is to estimate the difference between the current mean under the tilted innovation density in (11) and the negative of its slice shift, on precisely the indicated windows. Both expectations are in the same three-slice experiment. Even control there leaves the independent high alternative (23) for the smaller path unless it is excluded by spatial information.

### Masks, cuts and starting laws that were held fixed

The previous auxiliary continuation on the two starts (1) uses $R_0(x,dy)=T_0^{N/2}(x,y)\Omega(y)\,dy/\Omega(x)$. For an endpoint insertion $b_0^*$ let $r_0=R_0 b_{0,x}^*-\pi R_0 b_{0,x}^*$ and $u_k=\sum_{j<k}R_0^j r_0$ at $k=\lceil12\log N\rceil$. Stationarity and telescoping give
$$
 \nu Q b_0^*-\mu P b_0^*=
 \nu(Q-R_0)(b_{0,x}^*+u_k)-\mu(P-R_0)(b_{0,x}^*+u_k)
   +(\nu-\mu)R_0^k r_0.
$$
The exceptional slice is $\{\mu>N^8\Omega^2\}$. The earlier [vacuum column subtraction (4)–(7)](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L78) cancels the terminal term against its correction, keeping both pieces of the slice split. It does not set $\mu=\nu$.

For the short rectangular exterior calculation retain the two parities of collars $(s_0+2j,s_0+2j+2]$ on positive link bases with $1\le s_0\le N/16$. Refresh the complement. With the corresponding conditional projections put $C_0=P_{s_0}Q_{s_0}P_{s_0}$, $d_0=\lfloor(N/4-s_0-2)/4\rfloor$, $k_0=\lfloor d_0^2/(8\log N)\rfloor$. Keep the original projected charge
$$
 -12\Pi\,1_{(0,8\log N/k_0)}(1-C_0)\ C_0^{k_0}S_{s_0}^{<},
 \qquad 1\le j<J_N=\lceil(8/5)\log N\rceil
$$
for the predictor labels. The scalar diagonal $\Pi$ stays last. The radial mask differs from the time cut, and $C_0$, $R_0$, $P$, $Q$ and $\mathscr T$ are distinct. The [prior local-to-filtered estimate](WILSON_VACUUM_CANCELLATION_AND_THE_ONE_STEP_RESPONSE_20261227_1CA667_6F42.md#L145) is $12[4N^{-8}+N^{-8}+6\cdot10^{12}(1+t)^8e^{19.34t-5J_N}/(J_N+1)^3]$ before integration, with cost below $.00000278$ in integrated $N^4$ angular units. That comparison leaves $.019996+.00000278<.020000$. No angular estimate follows by calling a rank velocity an angular integral. For that separate route apply [K §4.1](WILSON_SIGNED_RANK_CURRENTS_AND_THE_SMALLER_CELL_20261227_93A37B_6F42.md#L224) on every relevant strip interval, where the local signed angular integral in those units is $[4\arctan\sqrt x]_l^u/16$ and a violation under rank mean $\le.4$ would imply $A(u,s)>.30$. The temporal mark errors (K (4), §§4 and 6 above), the optional probability-angle cut of [S (20)–(21)](WILSON_SIGNED_SLICE_RESPONSE_AND_THE_SPHERICAL_BOUNDARY_DERIVATIVE_20261227_6E0495_6F42.md#L287) with cost $.0011$ in angle units, and the configuration and coupling exceptions above are different comparisons. No such angle cut enters (9).

[Root 2918, lines 762–885](../LEAN/aperanton/Aperanton/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D.lean#L762) supplies the order and charged identities on its own Wilson cube. The rectangular version remains a paper calculation. The [exterior first-crossing calculation §5](WILSON_FIRST_CROSSING_STRIP_AND_SIGNED_COLLAR_SPECTRUM_20261227_01A2B685.md#L290) tests another strip, $1/1000$ to $1/80$, and its fixed-rank test uses $2^{49}$. Nothing in that identification supplies (15), (17) or (23) here.

## 8. The full induction and the separate reconstruction

At $t_{-1}$ the centered allowance $.0804$ in [#2882, lines 1539–1546](../LEAN/aperanton/Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean#L1539) and the side-two deduction in [#2851, lines 130–173](../LEAN/aperanton/Aperanton/SecondRungOfSU2AtTheBarThirtyOneTwoHundredthsWithEveryCycleOfTheLengthSixPaid4D.lean#L130) give the starting estimate $A(t_{-1},2)\le.1549$ as detailed in [the windows paper §5.1](WILSON_SIGNED_WINDOWS_AND_TRANSFER_PURITY_20261227_615C4A_6F42.md#L271). The side matters. An existential cold coupling alone would not suffice for this induction. The two assertions in [#2850, lines 872–905](../LEAN/aperanton/Aperanton/MirrorsOfTheSliceAndTheBarThirtyOneTwoHundredths4D.lean#L872) square $(32/5)A$ on doubling under $.155$, and take $A<.10$ to $A\le.035$. Since $(124/125)^{64}<.64$, they give $A(t_{-1},M/2)<.10$ for every stated initial base.

Fix one such $M$ throughout. At rung $i$ start with $A(t_{i-1},s)<.10$. For $i=0$ this is the preceding initialization. For each $i>0$ it is exactly the previous success at the same base. If both smaller alternatives for one admissible $C$ have been excluded on the putative first-hit paths, $A(t,s)<.28$ on this step. At its start $A(t_{i-1},N)\le.035$. A first hit of $.10$ at $N$ then gives a complete strip from the last visit to $.035$. Either (15) leading to the $.4$ mean and (6), or a direct exclusion of (17), gives a contradiction. Thus $A(t_i,N)<.10$. **The exclusions are open at general $i$.**

Under this induction $A(t_i,4N)\le(32/5)(.035)^2=49/6250<1/80$. This supplies [#1501, lines 125–141 and 199–208](../LEAN/aperanton/Aperanton/SignedWilsonIntervals4D.lean#L125) at base $4M$, intercept $2c_0$, errors identically zero. Rescale the length to $4\ell$ to keep $a_i=\ell/(2^i M)$, $\ell>0$. At each fixed $i$ take $n_j=2^j(2N)$, spatial sides $2n_j$. The same mirrors give $A(t_i,n_j)\le(5/32)(28/125)^{2^j}$, whence $X\le e^A-1\le2A$ and $\rho_1^{n_j}\le (28/125)^{2^j}$. With the own-vacuum projection removed on each gauge-invariant slice,
$$
 \|T_0^k(I-|\Omega\rangle\langle\Omega|)\|
 \le\exp[-a_i k\log(125/28)/(2\ell)],\qquad k\ge0 .
$$
This conditional bound uses all integer times. Extract the vacuum from periodic data by first sending the temporal period to infinity at fixed cutoff, spatial side and separation, using the simple top and the trace tail. Take compatible spatial volumes to infinity at each cutoff, then $i\to\infty$ at times $\lfloor\tau/a_i\rfloor$. A simultaneous sequence needs its own uniform error bounds.

Require convergence of the Gram forms, normalized vacuum overlaps and positive-time matrix elements on all finite sums of a generating family of gauge-invariant observables. Identify the limiting vacuum and a strongly continuous positive self-adjoint time semigroup on the completed physical space. Density passes the inequality to the vacuum complement, and the spectral theorem then gives uniqueness of that vacuum and gap at least $\log(125/28)/(2\ell)$. This implication still needs actual convergence, Osterwalder–Schrader positivity and regularity, locality and Euclidean symmetry, continuation and covariance, normalization and a nonzero surviving centered field. A collapsing family cannot certify a nontrivial theory. See [#781, lines 122–170](../LEAN/aperanton/Aperanton/MultiChannelGapFromColdBoxesCorrelatorWeld4D.lean#L122) and [#2908, lines 1375–1395](../LEAN/aperanton/Aperanton/EndTheoremOfSU2OnTheTowerOfScalarLoopRowsWithFreeMixingOfItsCurvatureRows4D.lean#L1375) for concrete hypothesis lists. Neither the physical input nor the induction has been inferred from a registered implication.

## 9. Checks

T is commit 0cfb29cda0. I checked the relevant sources in the tree through d6592c1a89. The [stored module report for #2918](../LEAN/aperanton/Probes/TheWilsonCubeOnThePhysicalAnnulusAndItsCompressedHeatBath4D/Verification.txt) records its build and its separate 69-declaration standard-axiom probe. The historical 540-second transfer request expired before Lean began. No isolated kernel check or registered root for this paper is claimed. A concurrent build was active and I did not launch a competing one.

The [standalone arithmetic checker](../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/swi6f42/WilsonDiagonalArithmetic_0CFB29_6F42.cjs) uses 32-place outward integer intervals, square roots by integer bisection, logarithms by binary reduction and the odd atanh series through degree 99, exponentials divided by 128 with Taylor degree 24 followed by seven squarings, and an alternating series with remainder for the earlier arctangents. Thresholds are rounded out. I ran 178 interval comparisons including the earlier constants and checked 12 deliberately tightened thresholds. All 12 failed their intended inequalities. The checks concern the constants and implications. They do not evaluate a Wilson expectation.
