# Pairwise angular cancellation and the retained scalar in the Wilson shell transfer

27 December 2026. A finite-volume calculation for CG418 (10), (11), (14), (51). The result below controls simultaneous replacement terms in two ways. At a single step their unsigned density costs can be large under the child kernel itself. After integrating the parallel partners, the signed terms have an orthogonal expansion under the same kernel. The estimate includes all angular degrees, with a uniform weaker estimate even on unfavorable pairs. A contribution through the conditioned links remains.

I use the geometry and notation of [Signed shell loss §§1, 6, 9](SignedShellLossAndCollectiveWilsonScalars4D.md) (H), [Slow angular modes](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md) (S) and [One separating belt](WilsonCurrentsThroughOneJointSeparatingLayer4D.md). The calculations here use no bound on a different contact or bridge law.

## 1. Trial and child

Fix the head normalizations, separation range, target leading constant and exponent before the ordered tuple of length $n$, with repetitions, and $\delta$. Use [CG418](https://chatgpt.com/library/file/libfile_fde3_f-5814aea28ffc8191bf55796f76e9a944_78ed59bab5b08191b94c49438ccfef53), [RC327](https://chatgpt.com/library/file/libfile_fde3_f-652a7704e3ac819193e03b90bfff8c17_78ed59bab5b08191b94c49438ccfef53) and the [LF274](https://chatgpt.com/library/file/libfile_fde3_f-ceeb4fe57d308191a926bce2f5e440e4_78ed59bab5b08191b94c49438ccfef53) exposure on the schedule of H. All onsets below may depend on that tuple. We take $n\ge1$ since the empty sum is zero.

Fix the placement, signs, entire incoming history $h$ at the actual stopping prefix, residual pivot and trial $z$ in the common isometric frame. Keep the paths, earlier boxes, known tethers, solves and ancillary gauges. Integrate everything undisclosed including the rest of an incomplete record. No future acceptance enters the kernel. For both F112 and F123 use the ordinarily centered periodic $\psi_{h_j}$ of S §1, with magnetic faces $12,23$ respectively and electric face $01$. Use
$$
 H_0=\lfloor R/2\rfloor,\quad u_j=32R\epsilon_j/c_{h_j},\qquad
 X=(H_0+1)^4\sum_j u_j\psi_{h_j}(z_j),\quad
 S_0=\sum_j u_j\sum_{x\in z_j+[0,H_0]^4}\psi_{h_j}(x).
$$
At the original pinned ordinary weight $w=w_h(z,U)$, with probability Haar references, put
$$
 (a,b,x)=\int w(1,e^{S_0},X)\,dU,\qquad
 (A_0,B_0,X_0)=\int(a,b,x)\,dz .
$$
The incoming laws use $w/A_0,we^{S_0}/B_0$, the trial densities $a/A_0,b/B_0$. Keep the held factors in these normalizers. The first increment is $\log(b/a)-\log(B_0/A_0)$ and the second is $x/a-X_0/A_0$ minus that increment. Form $p=w/a$, $q=we^{S_0}/b$ and $\mu=(p+q)dU/2$ at this child. Set
$$
 F_0=\nabla_z\log w-E_\mu\nabla_z\log w,\qquad
 b_L=2(q-p)/(p+q),\quad b_G=2p(X-x/a)/(p+q),\quad b_C=b_G-b_L .
$$
In this Pauli frame $D=E_\mu[F_0 b_D]$ for $D=L,G,C$ with $C=G-L$. The bounds in H (1) are $12\beta$ for $\|F_0\|_2$ and $B_L=2$, $B_C=2+A_X/\sqrt2$ for $\|b_D\|_2$, where $A_X=32(H_0+1)^4\sum_j |u_j|$. Use $B_G=A_X/\sqrt2$. In particular signs are combined before normalizing the tilt and before forming the difference.

For one nonzero test square the law throughout is
$$
 \rho_{i,\phi}(dz)\,\mu_{h,z}(dU),\qquad
 \rho_{i,\phi}(dz)=\frac{\phi(z)^2\widetilde H_i(z)^2\,dz}{Z_{i,\phi}},\qquad
 Z_{i,\phi}=\int\phi^2\widetilde H_i^2\,dz,\quad
 \widetilde H_i=\tilde a_i^2\tilde b_i .                         \tag{1}
$$
Use exactly the cavity polynomials and degree in H §9. Everything in §§2–7 is conditional on $z$. Thus the trial weight cancels inside each further conditional kernel and remains unchanged in the outer integral. Null squares give zero forms.

Take the complete tangential layers $Y_s$ at minimum vertex sup radius $s$ in $[a_0,b_0]=[H_0+3,R-2]$. Use $T_s f=E[f(Y_s)\mid Y_{s-1}]$, $a_0<s\le b_0$. By the separation of the inner and outer raw links given $Y_s$ in H §1,
$$
 f_s=E[F_0\mid Y_s],\quad v_s=E[b_D\mid Y_s],\qquad
 T_s f_s=f_{s-1},\quad T_s^* v_{s-1}=v_s,\quad
 D=E[f_s v_{s-1}].                                               \tag{2}
$$
The tilt, site and trial miss the links selected below. The single-step argument will apply to any pair $f(Y_s),g(Y_{s-1})$ under these same marginal norms. We use $f_s,v_{s-1}$ for the telescoping estimates.

## 2. Conditioning on the complement of pairs

In each box at the negative 1-face take the positive 0-links at coordinate $-s$ in direction 1, with the other three base coordinates multiples of four of absolute value at most $\lfloor(s-1)/2\rfloor$. Pair each with its parallel inward translate by one unit. There are
$$
 N_s=n(2\lfloor(s-1)/8\rfloor+1)^3\ \ge\ nR^3/4096
$$
pairs eventually. Both links are ordinary free tangents, including at the two extremal steps. The lifted cubes and collars are separate by the spacing of H §1. No face meets two pairs by the spacing four. Within a pair precisely one face meets both links. These assertions only concern the designated flat part of the face. All other links, including every corner and normal, are kept in the conditioning.

Let $\mathcal Z$ be the sigma field of **all** free coordinates except the $2N_s$ links, together with the fixed data at (1), and write $Z$ for those coordinates. Identify SU(2) with the unit sphere in $\mathbb R^4$. Transport the inner link by the two normals of the shared face, using inversion if required, so the shared half trace is $x_i\cdot y_i$. This is a $\mathcal Z$-measurable choice of Haar isometry on that coordinate. The other five faces at each link give linear half traces summing to $A_i\cdot x_i$ and $B_i\cdot y_i$, where $|A_i|,|B_i|\le5$. The letter $x_i$ here is a quaternion, unrelated to the site mass $x$.

The exact joint law given $Z$ is
$$
 \prod_{i=1}^{N_s}
 \frac{\exp[2\beta(A_i\cdot x_i+B_i\cdot y_i+x_i\cdot y_i)]}
      {C_i(Z)}\,d\lambda(x_i)d\lambda(y_i),                       \tag{3}
$$
where $\lambda$ is probability Haar and $C_i$ integrates the displayed exponential in the two arguments. Indeed the child has density $w(1/a+e^{S_0}/b)/2$. Every factor involving a selected link is in (3). Hence the marginal of $Z$ includes the untouched ordinary factors times $(1/a+e^{S_0}/b)\prod_i C_i/2$ in the original Haar coordinates. This also proves the conditional formula with either child separately and its own marginal. Omitting the integrated factors from the marginal would change the answer.

Put $J(t)=\int e^{t e_1\cdot u}\,d\lambda(u)$. The two conditional marginals and one conditional channel are
$$
 \begin{aligned}
 m_i(x)&=e^{2\beta A_i\cdot x}J(2\beta|B_i+x|)/C_i,\\
 n_i(y)&=e^{2\beta B_i\cdot y}J(2\beta|A_i+y|)/C_i,\\
 k_i^y(x)&=e^{2\beta(A_i+y)\cdot x}/J(2\beta|A_i+y|),\qquad
 K_i f(y)=\int f(x)k_i^y(x)\,d\lambda(x).
 \end{aligned}                                                   \tag{4}
$$
The adjoint has $A_i,B_i$ interchanged. The conditional spaces use $m_i,n_i$, respectively. Given $Z$, $f$ reads just the $x$'s, $g$ just the $y$'s with the inverse transports understood. Their other coefficients may read arbitrary retained links appropriate to their walls. Statements for the conditional spaces allow even arbitrary $Z$-dependent coefficients. The later projection onto wall functions uses the wall dependence in (2).

## 3. Cost of unsigned replacements

Call a pair good when $|A_i|,|B_i|\ge9/2$, a test on $Z$. Write $M$ for their number. Fix a family of reference probabilities $r_i(Z)$ before drawing the partners, for instance $m_i\,d\lambda$. Define
$$
 \kappa_i(y_i)=\int\left(\frac{dr_i}{d(k_i^{y_i}\lambda)}-1\right)^2
                  k_i^{y_i}\,d\lambda ,
$$
with infinite cost in case of singular mass. The following probability bound holds for every such choice individually, with constants uniform in the choice. It makes no assertion for references adapted to the newly drawn $y_i$.

For a good pair put $t=2\beta|A_i+y_i|\ge7\beta$, $e=(A_i+y_i)/|A_i+y_i|$. Under $k_i^{y_i}$ the mean is $a(t)e$, $a(t)=J'(t)/J(t)$, and each unit transverse variance is $a(t)/t\le1/t$ by differentiation in the field vector. If $d=1-e\cdot x$, its density is proportional to $e^{-td}d^{1/2}\sqrt{2-d}$ on $[0,2]$. The last factor, extended by zero, is decreasing. Its covariance with each increasing power of $d$ under the gamma density is nonpositive by the independent-copy identity. Therefore
$$
 E d\le3/(2t),\qquad E d^2\le15/(4t^2).                         \tag{5}
$$
In particular $a(t)\ge3/4$ eventually. If $\kappa_i\le c=10^{-12}$ then for $r=\int x\,dr_i$,
$$
 |r-a(t)e|\le\sqrt c,\qquad |P_{e^\perp}r|\le\sqrt{c/t}.
$$
Use Cauchy with the centered unit projection in the direction of each difference. Thus $|r|\ge1/2$ and
$$
 |P_{r^\perp}(A_i+y_i)|\le12\sqrt{c/(7\beta)} .
$$
If $|r|<1/2$ the small-cost event is already empty.

Given $Z$ and **all** $x_i$, the $y_i$ are independent, with individual tilt length $\tau=2\beta|B_i+x_i|\le12\beta$. Choose a unit vector $v$ perpendicular to both $r$ and that tilt. For $q=\sqrt{1-u^2}$ the density at $u$ of $v\cdot y_i$ is
$$
 \frac{2}{\pi}q\,\frac{\sinh(\tau q)}{\tau q J(\tau)}
       \le128\sqrt{1+\tau}.
$$
This follows by the conditional two-sphere integral, $\sinh(t)/t\le2e^t/(1+t)$, $q/(1+\tau q)\le1/(1+\tau)$ and $J(\tau)\ge e^\tau/[32(1+\tau)^{3/2}]$ by the cap in H (15). The small-cost interval about $-v\cdot A_i$ then has probability at most $24\cdot128\sqrt{13/7}\,10^{-6}<1/4$ for $\beta\ge1$. Apply Markov's inequality to three raised to the number of small costs among good pairs. Except on a conditional event of probability at most $(\sqrt3/2)^M$,
$$
 \sum_{\rm good}\kappa_i\ge cM/2,\qquad
 \prod_{\rm good}(1+\kappa_i)\ge (1+c)^{M/2}.                  \tag{6}
$$
For densities the product is the second moment of simultaneous replacement relative to the product of the $k_i^{y_i}$ at fixed $Z,y$. Expanding the product also gives at least $\binom{\lfloor M/2\rfloor}{d} c^d$ in order $d$. Nothing here lower bounds a signed coefficient.

### Availability and weight

Take an interval $[u,v]$ as in H §6, of length $b'=v-u\ge2^{34}$, fixing endpoint tangents and everything outside the intervening normals and internal tangents. Use only $u+1<s<v$ for this count so both links of each pair are internal. At a step with $M<N_s/2$, at least $N_s/2$ pairs have a field of length below $9/2$. The five nonshared faces at that link then have total charge $2-\operatorname{Re}\operatorname{tr}$ summed over the faces at least $10-2(9/2)=1$. Choose one failing link per such pair. Within that step the charges are disjoint. Across steps any face is counted at most three times, since its levels belong to $\{r,r+1\}$ for some $r$ and a counted link is at level $s$ or $s-1$. At least $b'/4$ failing steps therefore cost at least $b'nR^3/98304$ in charge on the touching faces.

For the conditional partition function in the convention $e^{-\beta\,\mathrm{charge}}$ the product caps of radius $\beta^{-1/2}$ give the log lower bound
$$
 -20736\beta nR^3-82944 b'nR^3
       -3456 b'nR^3\log(3\pi^3\beta^{3/2}/8).
$$
Indeed there are at most $5184nR^3$ end faces with arbitrary charge at most four, $5184b'nR^3$ touching faces with the others costing at most $16/\beta$, and $3456b'nR^3$ free links, by H §6. Untouched factors cancel. This estimate applies to both children and their mixture. Weakening the numerator exponent to $1/163840$ and using $20736/2^{34}<1/(4\cdot163840)$, the conditional probability that at least $b'/4$ steps fail availability or that (6) fails at any available internal step is eventually at most
$$
 e^{-\beta b'nR^3/327680}+b'(\sqrt3/2)^{nR^3/8192}.           \tag{7}
$$
The endpoint conditioning is contained in $\mathcal Z$ for the selected steps, so (6) applies before the union bound. The same estimate integrates against (1). It describes an unsigned cost of order at least wall area on many steps. We will keep every configuration in the signed estimates, even those on the exceptional side of (7). None of (7) is charged to the ordinary history budget.

## 4. Contraction for all surrounding links

For one pair drop the subscript. Write $\lambda_2(K)$ for the norm from centered $L^2(m)$ to centered $L^2(n)$. This section proves
$$
 \lambda_2(K)\le
 \begin{cases}
  1/3 &\text{on good pairs for }\beta\ge196,\\
  \theta=(1+1/P_\beta)^{-1/2} &\text{on every pair for }\beta\ge1,
 \end{cases}
 \qquad P_\beta=10^9\beta^5 .                                  \tag{8}
$$
Both are bounds in the actual conditional inner products. The numerical constant in the second line is deliberately loose.

### Good pairs

Use the geodesic distance. For a smooth scalar $f$, differentiate $Kf$ along a unit speed path of $y$. The pole $e=(A+y)/|A+y|$ moves at speed at most $2/7$. Rotate in the plane of the pole and its derivative. This rotates each point with speed at most the pole speed and contributes at most $(2/7)\operatorname{Lip}(f)$. The change of tilt length contributes at most $2\beta|\mathrm{Cov}(f(x),e\cdot x)|$. As $\mathrm{dist}(e,x)^2\le\pi^2(1-e\cdot x)/2$, (5) gives
$$
 \operatorname{Lip}(K f)\le
 \left[\frac27+2\beta\sqrt{\frac{15}{4t^2}\frac{3\pi^2}{4t}}\right]
 \operatorname{Lip}(f)
 \le(2/7+0.58/\sqrt\beta)\operatorname{Lip}(f)
$$
using the worst $t\ge7\beta$ in the first bound. The same proof applies to $K^*$ by the other field test. At $\beta\ge196$ both constants are below $1/3$. The centered $K^*K$ is compact with smooth kernel with respect to $m$. If its norm is positive a corresponding eigenfunction is smooth and nonconstant. Apply the two Lipschitz bounds to that eigenfunction and cancel its positive Lipschitz seminorm. This proves the first line of (8) including the entire centered space.

### All pairs

There is a short path between any two values $x,x'$ on which $m$ stays at least $\min(m(x),m(x'))$. To see this, project to a fixed two-plane containing $A,B$. On its closed unit disk the log density from (4), as a function of the projection $p$, is
$$
 2\beta A\cdot p+\log J(2\beta\sqrt{|B|^2+1+2B\cdot p})-\log C .
$$
It is concave. Indeed $J(t)=\sum_{j\ge0}(t^2/4)^j/[j!(j+1)!]$ by polar integration. The derivative of $\log J(\sqrt w)$ in $w$ is the mean of $1/[4(j+2)]$ under these summands normalized at $t=\sqrt w$. Its derivative in $\log w$ is the covariance of this decreasing sequence with $j$, hence nonpositive. Use continuity at zero. Lift the straight chord of projections, with perpendicular component of length $\sqrt{1-|p|^2}$ in a fixed direction agreeing with $x$ when nonzero. This arc lies on a semicircle of radius at most one, of length at most $\pi$. Rotate at the end in the perpendicular two-plane to reach $x'$ with length at most $\pi$. Coincident projections need just the rotation. This proves the path claim also at the boundary of the disk.

Let $l_x$ denote the law of $y$ given $x$ in (3), $h(x)=\int g\,dl_x$, $V(x)=\mathrm{Var}_{l_x}g$, and $E_0=\int m V\,d\lambda$. Directly from the positive normalized exponentials,
$$
 |\log(m(x')/m(x))|\le12\beta\,\mathrm{dist}(x,x'),\qquad
 |\log(dl_{x'}/dl_x)|\le4\beta\,\mathrm{dist}(x,x') .
$$
At distance at most $a=1/(12\beta)$ one has $V(x')\ge e^{-1/3}V(x)$ by the infimum over constants, and $|h(x')-h(x)|^2\le V(x)$ by Cauchy since $|dl_{x'}/dl_x-1|\le e^{1/3}-1<1$. The Haar cap of radius $a$ has mass at least $8a^3/(3\pi^3)$. Consequently
$$
 m(x)V(x)\le e^{4/3}\frac{3\pi^3}{8a^3}E_0 .
$$
Subdivide the preceding path into at most $\lceil24\pi\beta\rceil\le77\beta$ arcs of length at most $a$. The triangle inequality and this last estimate give
$$
 |h(x)-h(x')|^2
 \le \frac{(77\beta)^2 e^{4/3}3\pi^3 E_0}
           {8a^3\min(m(x),m(x'))}.
$$
Average against $m(x)m(x')\,d\lambda(x)d\lambda(x')/2$. The integral of the product divided by the minimum is at most two, since the maximum is bounded by the sum. The prefactor $(77)^2 e^{4/3}3\pi^3 12^3/8$ is less than $10^9$. We get $\mathrm{Var}_m(K^*g)\le P_\beta E_0$. Adding $E_0$ gives $\mathrm{Var}_n(g)$ on the variance decomposition side, proving the second assertion of (8) for $K^*$ and hence for $K$. No assumption on field directions or on a global gap was used.

## 5. Simultaneous support and the conditional means

For $\beta\ge196$, at fixed $Z$ take the orthogonal decompositions
$$
 f=\sum_{T\subseteq[N_s]} F_T,\qquad
 g=\sum_{T\subseteq[N_s]} G_T
$$
by product integration in every coordinate off $T$ and subtraction of the coordinate mean at every index in $T$. Use the $m_i$ on the first side and the $n_i$ on the second. These operations commute at this $Z$ by (3). Distinct components are orthogonal by integration in an index of the symmetric difference. The empty components $F_\varnothing,G_\varnothing$ are conditional means given $Z$. The centered channel in each coordinate preserves centering in the other marginal. Thus, for $K=\bigotimes_i K_i$,
$$
 E[f g\mid Z]=F_\varnothing G_\varnothing+
              \sum_{T\ne\varnothing}\langle K F_T,G_T\rangle_n,\qquad
 \|K F_T\|_n\le 3^{-|T\cap J|}\theta^{|T\setminus J|}\|F_T\|_m , \tag{9}
$$
where $J=J(Z)$ is the set of good indices. Here $m,n$ in norms denote products. Use the real pairing componentwise, or the complex Hilbert pairing for norm estimates. To prove the bound apply (8) with every other variable fixed, integrate their squares, and iterate. This proves tensorization for every simultaneous support, with the worst single-pair norm sufficient on the conditional centered space. It includes functions of all pairs, and imposes no product assumption on the input functions. The test for $J$ uses only $Z$.

In the full joint norm let $U_f=E_Z\sum_{T\ne\varnothing}\|F_T\|_m^2$ and $U_f^+$ be the same sum restricted to $T\cap J\ne\varnothing$. Define $U_g,U_g^+$ in the opposite marginal. Put
$$
 d_f=\|f\|^2-\|T_s f\|^2,\qquad d_g=\|g\|^2-\|T_s^* g\|^2 .
$$
Prediction given $(Z,y)$ has error no greater than prediction given $Y_{s-1}$. Its squared error is $E_Z\sum_T(\|F_T\|_m^2-\|K F_T\|_n^2)$. Reverse the roles for $g$. Thus
$$
 U_f\le(1+P_\beta)d_f,\qquad U_f^+\le(9/8)d_f,\qquad
 U_g\le(1+P_\beta)d_g,\qquad U_g^+\le(9/8)d_g .               \tag{10}
$$
The predictions used to define $d_f,d_g$ were taken **before** these additional coordinates were held. No redraw is passed through a conditional expectation.

In particular for the inputs of (2), write $H_{D,s}=E[F_\varnothing G_\varnothing]$. Then
$$
 \begin{aligned}
 |D-H_{D,s}|&\le\theta\sqrt{U_f U_g},\\
 \sum_s|D-H_{D,s}|&\le\theta(1+P_\beta)\,12\beta B_D .
 \end{aligned}                                                   \tag{11}
$$
Indeed (9) and Cauchy give the first line, and $\sum_s d_f\le (12\beta)^2$, $\sum_s d_g\le B_D^2$ telescope in opposite directions by (2). If only the terms meeting $J$ are removed, the corresponding sum of errors is at most $(3/8)12\beta B_D$ by (9)–(10). These are alternative estimates. We have no telescope of the $H_{D,s}$ themselves.

### The scalar in the actual retained law

For precision let $V$ be the union of the two tangential walls minus the selected pairs. This is a subfield of $\mathcal Z$. With $P_V$ denoting prediction on $V$,
$$
 H_{D,s}=E[(P_V f)(P_V g)]
      +E[(F_\varnothing-P_V f)(G_\varnothing-P_V g)].           \tag{12}
$$
The middle two cross terms are zero by conditioning on $V$. The second term can arise even if all nonempty components in (9) are small. Its absolute value is at most
$$
 \sqrt{\big(\|f-P_V f\|^2-U_f\big)
             \big(\|g-P_V g\|^2-U_g\big)} .
$$
This follows by nested orthogonal projections in the original $\mu$. The second term is the covariance of integrated means under the actual remaining law of hidden fields given $V$, including $\prod C_i$. The first term also includes collective correlations among the retained tangents. Neither term is a sum of diagonal coordinate variances.

Explicitly let $p_-,q_-$ be the two normalized wall densities at $s-1$ and $m_-=E_p[X\mid Y_{s-1}]-x/a$. In (2) one uses
$$
 g_L=\frac{2(q_--p_-)}{p_-+q_-},\qquad
 g_C=\frac{2(p_-m_-+p_--q_-)}{p_-+q_-}.
$$
Integrate these functions in the transported coordinates against $\prod n_i$ to obtain $G_\varnothing$. The analogous $f$ first uses the conditional prediction of $F_0$ at $Y_s$ and then $\prod m_i$. In general $G_\varnothing$ is **not** $E[b_D\mid Z]$. In fact $Z$ already contains the core. The product of the two conditioned means in (12) cannot be discarded by centering $b_D$ or by gauge invariance.

## 6. Signed replacement terms at one step

Here is a cancellation for the large costs of (6) when the reference is the partner-integrated marginal. At fixed $Z,y$ put
$$
 a_S(y)=\int f(x)\prod_{i\in S}(m_i-k_i^{y_i})(x_i)
                    \prod_{i\notin S} k_i^{y_i}(x_i)\,d\lambda^{N_s}(x).
$$
At this volume the densities are bounded above and below, so all operations hold on the conditional $L^2$ spaces. For any nonempty $S$,
$$
 a_S=(-1)^{|S|}\sum_{T\supseteq S} K F_T .                    \tag{13}
$$
An index in $S$ outside $T$ kills the term by equal total masses. At an index in $S\cap T$, integration against $m_i$ gives zero by conditional centering. In particular $\sum_{S\ne\varnothing}a_S=F_\varnothing-Kf$. For another fixed product reference its full replacement also has constant output in $y$, so the same total pairing with $g-G_\varnothing$ results when the integrals exist. The formula for individual orders uses precisely $m_i$.

Restrict replacements to the good coordinates. For every integer $d\ge0$,
$$
 \sum_{\substack{S\subseteq J\\ |S|>d}} a_S
     =(-1)^{d+1}\sum_{|T\cap J|>d}
          \binom{|T\cap J|-1}{d} K F_T .                      \tag{14}
$$
This is the alternating binomial partial sum. By conditional orthogonality, (9), and $\sum_{j>d}\binom{j-1}{d}3^{-j}=2^{-d-1}$, the norm is at most $2^{-d-1}(\sum_{T\cap J\ne\varnothing}\|F_T\|_m^2)^{1/2}$. Only the matching $G_T$ enter the pairing. Therefore for the actual inputs of (2),
$$
 \sum_s\left| E\left[g\sum_{\substack{S\subseteq J\\ |S|>d}}a_S\right]\right|
 \le (9/8)2^{-d-1}\,12\beta B_D .                             \tag{15}
$$
Use (10) and the same two telescopes. These sums are taken at **one** pivot and trial. The absolute value is outside each signed sum. Summing norms of the individual replacements would lose the alternating cancellation. In particular (6) for $r_i=m_i\,d\lambda$ is compatible with (15).

When $\theta$ is near one, the binomial sum with $\theta$ in place of $1/3$ does not give this bound. For the whole family one can sum in the orthogonal order first. The nonempty correction to the constant output is then $-\sum_{T\ne\varnothing}K F_T$, whose part with $|T|\ge k$ costs at most $\theta^k\sqrt{U_f U_g}$ after the pairing. This is an order in the support of the conditional angular functions, different from the order of the individual density replacements.

## 7. Consecutive intervals passing only the conditional means

For each step define the polynomial of operators from the outer to the inner wall by
$$
 \langle T_s(\zeta) f,g\rangle =
 E_Z\sum_T\zeta^{|T|}\langle K F_T,G_T\rangle_n,\qquad
 H_s=T_s(0),\qquad T_s(1)=T_s .                               \tag{16}
$$
Use the complex pairing linear in the first argument. With $r=1/\theta$ all these operators are contractions on $|\zeta|\le r$, by (9) and Cauchy in the direct sum and then in $Z$. They preserve constants and the centered spaces, by testing one of the arguments against one. Equivalently the embeddings into the conditional spaces have norm one, conditional integration with the weights $\zeta^{|T|}$ is contractive on the orthogonal components, and the adjoint of the output embedding is a contraction. At zero one first predicts on $\mathcal Z$, then projects back onto the inner wall. In particular $H_s$ uses the full contribution (12). All steps use their own $Z$. Composition is through the **original** marginal spaces of $Y_s$. There is no simultaneous conditioning on several different complements.

For the product from $b_0$ down to $a_0$ take the same $\zeta$ at all steps and pair with the data of (2) at the two ends. The vector polynomial has norm at most $12\beta B_D$ on the disk. Cauchy's bound gives, for $k_0=\lceil 40\log R/\log r\rceil$, the following bound for the sum at $\zeta=1$ of all coefficients of total support at least $k_0$,
$$
 12\beta B_D\frac{R^{-40}}{1-\theta}.                          \tag{17}
$$
In particular $k_0=O_\delta((\log R)^6)$, even though there are of order $nR^4$ available pairs across the steps. If one counts only support meeting good coordinates, giving weight $\zeta^{|T\cap J|}$ instead, the same proof uses radius three and $k_0=\lceil40\log R/\log 3\rceil$, with denominator $2/3$. The low terms still include the empty components. A sum of absolute values over all paths of small support would be expensive.

Here is a way to control the low terms without summing such paths. It uses the entire polynomial again and therefore **does not** incur (17) as an additional error. For a consecutive interval $I$ of steps put $T_I(\zeta)$ equal to their ordered product, $H_I=T_I(0)$. Define
$$
 p_0=\frac{1-\theta}{1+\theta},\qquad
 P(t)=\frac{1-\theta^2}{1-2\theta\cos t+\theta^2}.
$$
For every such interval,
$$
 T_I(1)=p_0 H_I+
       \int_0^{2\pi} [P(t)-p_0]T_I(r e^{it})\,\frac{dt}{2\pi}. \tag{18}
$$
Indeed the Fourier moments of $P$ of orders $j\ge0$ equal $\theta^j$ by geometric summation. The average without $P$ keeps only the constant. The minimum of $P$ is $p_0$, so all coefficients in (18) are nonnegative with total mass one. This identity extracts an interval of **arbitrary length** with only the held means at every step, at the cost of one factor $p_0$, independent of its length.

Partition the $L_0=b_0-a_0$ steps into $q_0=\lceil400\log R/p_0\rceil$ consecutive intervals of lengths differing by at most one. Eventually $q_0\le L_0/2$ since $p_0^{-1}=(1+\theta)^2(1+P_\beta)$. Independently use (18) in each interval, calling the atom at zero a marked interval. This randomness is just integration of the finite operator identity. It changes no physical variables. If $N$ counts the marks, then
$$
 \Pr\{N<q_0p_0/2\}\le e^{-q_0p_0/8}\le R^{-50} .
$$
Indeed $E[2^{-N}]=(1-p_0/2)^{q_0}$ and $(1-\log 2)/2>1/8$. Let $D'$ be the **unnormalized** integral of the endpoint pairing on $N\ge q_0p_0/2$. Symmetry under conjugation gives a real vector on real inputs. Contractions on every interval prove
$$
 \begin{aligned}
 |D-D'|&\le 12\beta B_D R^{-50},\\
 |D'|&\le12\beta B_D\,E\left[
  1_{\{N\ge q_0p_0/2\}}\prod_{I\ \mathrm{marked}}\|H_I\|_{\rm cen}
                              \right].                         \tag{19}
 \end{aligned}
$$
Every retained product contains at least $200\log R$ marked intervals with at least $L_0/(2q_0)$ consecutive steps each. These estimates apply to the vector by testing against arbitrary unit directions or by the direct sum of three copies of the same operator. The mark event is independent of the signs, fields and trials. The first error in (19) is a bound on an integral at **each trial**, with no cost in ordinary probability.

### How much does the held prediction lose?

We give a bound covering the entire held space, including collective and invariant scalars. For centered unit $f,g$ in (9) put $h=|\langle H_s f,g\rangle|$. Then $h\le\sqrt{(1-U_f)(1-U_g)}\le1-(U_f+U_g)/2$ and
$$
 h\le\|T_s\|_{\rm cen}+\theta\sqrt{U_fU_g}
               \le\|T_s\|_{\rm cen}+\theta(1-h).
$$
The crossing face comparison of H (25) gives $\|T_s\|_{\rm cen}\le\sqrt{1-\alpha}$ with
$$
 M_\partial=6n[(2R+1)^4-(2R-3)^4],\qquad
 \alpha=\exp(-4\beta M_\partial).
$$
Indeed the conditional input law at a fixed output dominates a common probability times $\alpha$ by deleting the crossing factors and comparing both numerator and denominator. Its common part contributes zero against a centered output, and the remaining pairing is bounded by Cauchy with one unchanged marginal of mass $1-\alpha$ relative to the output law. Hence
$$
 \|H_I\|_{\rm cen}
 \le \left(1-\frac{1-\sqrt{1-\alpha}}{1+\theta}\right)^{|I|},
 \qquad
 |D'|\le12\beta B_D
 \left(1-\frac{1-\sqrt{1-\alpha}}{1+\theta}\right)^{p_0 L_0/4}. \tag{20}
$$
The direct crossing comparison on the original product gives a stronger estimate. It exhibits the loss available on the surviving scalar with the above argument. Its exponent is far too small at the physical parameters. For example (19) would instead gain $R^{-10}$ if each marked interval had centered norm at most $e^{-1/20}$. This last numerical comparison is only a scale check. Such a uniform loss on arbitrary centered fields has not been shown and the signed endpoint target need not require it.

### A correction on the actual held scalar

One can also correct the conditional means in (12) directly in the joint space of (3). This gives a quantitative check on the scope of a Haar-average argument. It requires no favorable fields. Choose the first $m_*=\lceil20480\beta\log R\rceil$ pairs of the step in a fixed order, eventually available, and put
$$
 B_x=\prod_{i\le m_*}(1-(A_i+y_i)\cdot x_i/8),\qquad
 B_y=\prod_{i\le m_*}(1-(B_i+x_i)\cdot y_i/8).
$$
Both are gauge invariant by their face definitions. Conditional on $Z$ they have degree at most $2m_*$ in the selected links together and degree at most $m_*$ in either side alone. The $x$ Haar integral of $B_x$ is one for every $Z,y$ and the reverse holds for $B_y$.

Under (3), uniformly in $Z$,
$$
 E[B_x^2\mid Z],\ E[B_y^2\mid Z]\le R^{-80}.                  \tag{20a}
$$
To see this let $u=|A_i+y_i|$ and $W=(A_i+y_i)\cdot x_i$. By the series calculation in §4, $a(t)/t$ decreases, with its limiting value at zero. Equation (5) gives $a(12\beta)\ge7/8$ for $\beta\ge1$. Thus $E[W\mid Z,y_i]\ge(7/48)u^2$ and $W^2\le u^2$. It follows that $E[(1-W/8)^2\mid Z,y_i]\le1-u^2/48$. Given $Z,x_i$ the sum of the three transverse variances of $y_i$ is at least $3a(12\beta)/(12\beta)\ge7/(32\beta)$, including the zero-field case by continuity. Consequently $E[u^2\mid Z]\ge7/(32\beta)$. Each squared factor has expectation at most $1-1/(256\beta)$, and the product estimate follows by (3). Interchange $x$ and $y$ for the other side.

With $\mathsf{cen}$ subtracting the full child mean, set $\mathcal J_x U=\mathsf{cen}[(1-B_x)U]$ on centered functions of $Z$, and likewise $\mathcal J_y$. For **every** such $U$, multiplication and (20a) before integrating in $Z$ give
$$
 \|\Delta_x U\|,\ \|\Delta_y U\|\le R^{-40}\|U\|,\qquad
 \Delta_x=\mathcal J_x-1,\quad \Delta_y=\mathcal J_y-1.
$$
The corresponding selected-link Haar averages after centering are scalar constants. For centered wall inputs $f,g$, their conditional means $F_\varnothing,G_\varnothing$ are centered. Define $\widehat H_s$ on centered walls by pairing the corrected means in $L^2(\mu)$. The change from $H_s$ is exactly the sum
$$
 \langle\Delta_x F_\varnothing,G_\varnothing\rangle+
 \langle F_\varnothing,\Delta_y G_\varnothing\rangle+
 \langle\Delta_x F_\varnothing,\Delta_y G_\varnothing\rangle .
$$
Thus $\|\widehat H_s-H_s\|\le 2R^{-40}+R^{-80}$. Replacing every marked step in (19) by this operator costs at most
$$
 12\beta B_D\big[(1+R^{-40})^{2L_0}-1\big]\le12\beta B_D\,4R^{-39}
                                                                    \tag{20b}
$$
eventually. Expand in subsets of changed steps and use contractivity for each unchanged step. This pays also products of changes at different steps. The signed difference is linear throughout.

These corrected means live on the joint space and can read partner links. They are not single-wall inputs to the rotation bound of [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md). Their degree is also beyond its useful interpolation range. Equation (20a) shows explicitly that even an arbitrary collective scalar of $Z$ can survive this joint correction almost unchanged. It gives no orthogonality to the force.

## 8. Both Gram forms at the original square

In (1) retain the CG418 trial degree $l$, tolerance $\varepsilon=R^{-16}/[10^6(1+\beta)(1+A_X)]$ and cavity cutoff $\lceil48e\beta+\log_2(4/\varepsilon)+2\rceil$. The same kernels, conditional projections and interval integral act linearly on $b_G,b_L,b_C$ for this trial and sign. Thus $C'=G'-L'$. Put $u_D=\widetilde J_D/\widetilde H-D'$ using the CG418 numerators, with $\widetilde J_G=\widetilde J_C+\widetilde J_L$. We have $u_C=u_G-u_L$ and from CG418 (13) and (19) for $D=L,C$,
$$
 \|u_D\|_{\rho_{i,\phi}}\le E_D:=R^{-16}+12\beta B_D R^{-50}.
$$
In the following identities every inner product includes the same trial, three components, and (1). The two normalized Gram numerators are exactly
$$
 \begin{aligned}
 Z_{i,\phi}^{-1}\int\phi^2|\widetilde J_L|^2\,dz
    &=\|L'\|^2+2\langle L',u_L\rangle+\|u_L\|^2,\\
 Z_{i,\phi}^{-1}\int\phi^2|\widetilde J_C|^2\,dz
    &=\|G'\|^2+\|L'\|^2-2\langle G',L'\rangle\\
    &\quad+2\langle G',u_G\rangle-2\langle G',u_L\rangle
       -2\langle L',u_G\rangle+2\langle L',u_L\rangle\\
    &\quad+\|u_G\|^2+\|u_L\|^2-2\langle u_G,u_L\rangle .
 \end{aligned}                                                   \tag{21}
$$
If using (20b), use the corresponding corrected $D'$ instead, replace $R^{-50}$ throughout the price errors by $R^{-50}+4R^{-39}$, and add $576\sqrt n\,\beta R^2 B_*\,4R^{-39}$ to the upper bound for the retained price below. The same expansion includes all products of the correction with the omitted integral and the Taylor error. The eventual numerical error bounds are unchanged.

In particular the mixed term at $r_i\ge6R/5$ is at one argument. Take the norm of the **integrated** $D'$ in these formulas. Replacing that norm by an integral of squares is unnecessary. The right sides are bounded by $(\|D'\|+E_D)^2$, including the cross term between the cavity error and the omitted integral in $u_D$.

The primary calculation (16)–(20) and (21) needs no Haar correction. For comparison, on the single retained-wall subspace of H §8 its correction adds $\Delta$ to the identity with $\|\Delta\|\le\varepsilon_B=\exp(-\beta\lceil\log R\rceil/2)$ on that subspace, using the original marginal. For two such inputs $f,g$ and an intervening contraction $Q$ the exact change of the pairing is
$$
 \langle Q\Delta f,g\rangle+\langle Q f,\Delta g\rangle+
 \langle Q\Delta f,\Delta g\rangle .
$$
Its bound is $(2\varepsilon_B+\varepsilon_B^2)\|f\|\|g\|$, and (21) applies to this change too. H §8 applies to functions of the specified retained tangents. In (12) the conditioning also holds the normals and other links, and even the integrated $n_i$ can read neighboring fields. For (12) we proved (20a) separately. In particular the correction provides no gain on a scalar already predictable from the unselected wall.

For the actual list put $p_{D,i}=\sup_\phi\|D'_i\|_{\rho_{i,\phi}}$ and
$$
 \begin{aligned}
 \omega_i&=(r_i-R)/R=(R+1-j(i))/R,\qquad
 B_*=\sqrt{B_L^2+B_C^2},\\
 \mathcal P^2&=\sum_i(\omega_i p_{L,i}^2+\omega_i^2 p_{C,i}^2),\\
 E_*&=576\sqrt n\,\beta R^2 B_* R^{-50}+48\sqrt{2n}\,R^{-14}.
 \end{aligned}
$$
Prices $p_{D,i}+E_D$ suffice for the two matrix inequalities by testing every allowed square. Let $\mathcal T$ be the optimum weighted Gram norm. The reverse triangle inequality at each square gives the two-sided price comparison after taking the supremum within that pivot. Use $N_p\le2304nR^4$ and $0<\omega_i\le1$ only **after** that step, giving
$$
 \begin{aligned}
 |\mathcal T-\mathcal P|&\le E_*\le(48\sqrt2+1)\sqrt n\,R^{-14},\\
 \mathcal P&\le576\sqrt n\,\beta R^2 B_*
 \left(1-\frac{1-\sqrt{1-\alpha}}{1+\theta}\right)^{p_0 L_0/4},\\
 |\mathcal T^2-\mathcal P^2|&\le 2\mathcal P E_*+E_*^2\le nR^{-6}.
 \end{aligned}                                                   \tag{22}
$$
The final inequalities hold eventually using $A_X=O_{n,h}(R^5)$ and $\beta=O_\delta(\log R)$. They hold also with the separate tail choice (17) in place of (19), using $R^{-40}/(1-\theta)$ in the error and the bound of H (25) with this error in place of its tail for the retained price. The two decompositions are alternatives. In particular no variance loss is summed over different pivots, even if some records happen to coincide.

**Unpaid term.** The second line for the interval calculation still allows a factor of order $\beta R^2 B_*$ beyond $\sqrt n$, since $L_0\alpha\to0$. The marked products of the conditional means (12) can carry retained-link correlations independent of the signed cancellation of the other terms. Even a configuration where all pairs pass the field test still has this component. For a desired price $C_* n$ in (51) it would suffice to bound $\mathcal P/\sqrt n$ by $\sqrt{C_*}-(48\sqrt2+1)R^{-14}$. The leading $C_*$ and $\gamma>0$ must be fixed before the tuple. The estimate must hold at the prescribed histories for the whole sign family outside a single ordinary event per placement of mass at most $C_{n,h,\delta}e^{-\gamma R}$. A union from individual sign events would cost a factor $2^n$ in the prefactor. No estimate above requires such an exclusion. The conditional probability (7) and the integration in (19) do not use this budget.

Keep the source moving cuts at the endpoints. With $k_c=\lfloor R/8\rfloor$, $v_c=6k_c^4$, $M_c\le n(4R+1)^4$, use the CG418 (43)–(45) retentions $R_t\ge1-M_c e^{-3v_c}$ at the inherited data. Add
$\log R_1(h,z)-\log R_0(h,z)-\log R_1(h)+\log R_0(h)$
to the likelihood, and take the site difference using $(x-d_x)/(aR_0(h,z))$ and $(X_0-d_{X_0})/(A_0R_0(h))$ with the respective deleted masses. Keep the original periodic centers and subtract the corrected likelihood. The lower event costs $M_c e^{-4v_c}$ once. Use the source band estimate $4u e^{-3v_c}$ for $u\le1$ and speed $12$ for the additional square-root compensator price $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$. Imposing the moving indicator in (3) would require a different factorization proof.

These are finite-volume paper estimates. The uniform signed physical price, persistence, continuum existence and a mass gap do not follow. No new Lean root is asserted.
