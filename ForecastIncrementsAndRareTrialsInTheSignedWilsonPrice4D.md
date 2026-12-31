# Forecast increments and rare trials in the signed Wilson price

27 December 2026. The estimate below sums **over the stopped list**. It gives a smaller price on a range of actual trial densities without imposing any degree bound on the test polynomial. The rest is priced with the same test, including very small ordinary trial densities. The result does not give the leading bound in CG418 (51).

## 1. Law and filtration

Use [Held exterior §§3–5](HeldExteriorAndTheSignedScalarOfThePinnedWilsonTrial4D.md) (H), [Local angular loss](LocalAngularLossInTheInvariantWilsonTransfer4D.md) (A), CG418, RC327 and LF274. Keep both ordered transported heads F112 and F123, the ordinary periodic centers, $H_0=\lfloor R/2\rfloor$, $u_j=32R\epsilon_j/c_{h_j}$, $X=(H_0+1)^4\sum_j u_j\psi_{h_j}(z_j)$ and $S_0=\sum_j u_j\sum_{x\in z_j+[0,H_0]^4}\psi_{h_j}(x)$ with a **single** exponential. Write $A_X=32(H_0+1)^4\sum_j |u_j|$.

For each placement work under the ordinary periodic process, including the auxiliary randomization in the prescribed order. Use the sigma fields of what is disclosed, not the variables left to be solved. Start before the initial disclosures. At a residual trial let $\mathcal H_{i-}$ be all information before the fresh link and $\mathcal H_i$ the enlargement by that link in its prescribed frame. Include all intervening updates in order even if they will not be priced. In particular information only disclosed later in an incomplete record stays integrated. The comparisons below use uncut conditional laws. At a stop determined by the prefix pad with identity steps. Equivalently price any sublist of the full uncut disclosure process before such a stop. The stopped law does not condition the trial on acceptance of the moving cut. The process only reveals information outside the separating inner wall, with the pins and all incident trial faces outside the small patches of H. Independent randomization and functions of data already disclosed do not change these facts.

At each actual fresh trial $z$, the pinned reference $w$ uses all previously held links, including fully held plaquettes. Put $(a,b,x)=\int w(1,e^{S_0},X)dU$ and $(A_0,B_0,X_0)=\int(a,b,x)dz$. Thus the predictive densities are $P=a/A_0,Q=b/B_0$ relative to probability Haar, with separately normalized children $p=w/a,q=we^{S_0}/b$. The two processes on **the same filtration** are
$$
 U_j=E_0[X\mid\mathcal H_j],\qquad
 \Lambda_j=E_0[e^{S_0}\mid\mathcal H_j]/E_0 e^{S_0}.
$$
At an active trial the changes in $U$ and $\log\Lambda$ are
$$
 g(z)=x/a-X_0/A_0,\qquad
 l(z)=\log(Q/P)=\log(b/a)-\log(B_0/A_0).
$$
Their angular derivatives in the common Pauli frame are $G,L$, and $C=G-L$. In particular these two changes use the **actual** incoming normalizers. They are valid for a random past by the conditional density formula and the trial isometry. No common trial density across different pivots is required.

## 2. A single ordinary event

Use $M=A_X\epsilon_\beta$ from H (4). All $U_j$ lie in the same interval of length $M$ for this placement and sign vector. Indeed take the conditional expectation of H (3) on all data off the free patches first, including the auxiliary variables. The projection there is $m$, which uses only the incident free-patch exterior, independent of the trial. The tower property gives each forecast by averaging $m$.

Write $V_{G,i}=\operatorname{Var}_{P_i}g_i$. Over all updates use the conditional second moment of the corresponding martingale increment. Starting at **any** stopping prefix the conditional expected remaining sum of these predictable variances is at most $M^2$, by the martingale square identity and the interval bound. When $M>0$ start a new segment each time the accumulated variance since the preceding start reaches $2M^2$. Each completed segment costs at most $3M^2$ since each step costs at most $M^2$. Conditional on starting a segment, its probability of completion is at most $1/2$ by Markov. Thus with $k=\lceil\gamma R/\log2\rceil$ the probability of $k$ completions is at most $e^{-\gamma R}$. Off that event $\sum_i V_{G,i}\le3k M^2$. This includes the case $M=0$ trivially.

For the likelihood define $h_i=1-E_0[\sqrt{\Lambda_i/\Lambda_{i-}}\mid\mathcal H_{i-}]$. At a trial this is $1-\int\sqrt{P_i Q_i}\,dz$. Each $h_i$ is in $[0,1)$. The process $\sqrt{\Lambda_j}\prod_{i\le j}(1-h_i)^{-1}$ is a positive mean-one martingale. To bound it below take $s=H_0+3$ and omit the crossing plaquettes between $s-1$ and $s$. Their number is $J=24n(2s-1)^3$ as counted in [Parallel chains §6](ParallelChainsAndTheRemainingWilsonLoopPrediction4D.md). With this omission the inside containing $e^{S_0}$ is independent of all the record data. Each deleted weight is between $e^{-2\beta}$ and $e^{2\beta}$. Reinstating them therefore changes both a conditional and an unconditional mean of the positive exponential by factors in $[e^{-4\beta J},e^{4\beta J}]$. Thus $\Lambda_j\ge e^{-8\beta J}$ at every such prefix. Markov on the final martingale value gives
$$
          \sum_i h_i\le\gamma R+4\beta J
$$
off another event of mass at most $e^{-\gamma R}$. No estimate on the inner tilt divided by the minimum of its pointwise weight is needed. The count here is for a comparison of normalizers, not a mixing exponent.

For $V_{L,i}=\operatorname{Var}_{P_i} l_i$ one has $V_{L,i}\le2(2+48\beta)^2 h_i$. The six incident traces give $|\log P|,|\log Q|\le24\beta$ by comparison at two trials and normalization. For $|\log r|\le48\beta$, $|\log r|\le(2+48\beta)|1-\sqrt r|$ by $e^t\ge1+t$ with $t=|\log r|/2$. Square and integrate. The same estimate holds for $\operatorname{Var}_{Q_i}l_i$ by inversion. Finally define
$$
 V_{C,i}=\operatorname{Var}_{P_i}(g_i-l_i)
   =V_{G,i}+V_{L,i}-2\operatorname{Cov}_{P_i}(g_i,l_i).
$$
On a single common ordinary event of success, with failure probability at most $2^{n+1}e^{-\gamma R}$ by union over the signs,
$$
 \begin{aligned}
 \sum_i V_{G,i}&\le S_G=3kM^2,\\
 \sum_i V_{L,i}&\le S_L=2(2+48\beta)^2(\gamma R+4\beta J),\\
 \sum_i V_{C,i}&\le S_C=(\sqrt{S_G}+\sqrt{S_L})^2 .             \tag{1}
 \end{aligned}
$$
The last bound is Cauchy on the entire mixed sum. Nonnegative contributions from unpriced steps can be dropped. No union over individual histories or trial arguments occurs.

## 3. From the process to every trial argument

Use $\beta\ge1$, $R\ge2$. Work at one actual prefix and drop the index. Put $f_G=g$, $f_L=l-E_P l$ and $f_C=g-l+E_P l$. Define
$$
 D_0=\lceil64\log_2 R\rceil,\quad h=1/(1200\beta),\quad
 K_0=200(D_0+1)^8 h^{-5},\quad
 A_G=2M,\quad A_L=98\beta,\quad A_C=2M+98\beta .
$$
These degrees concern a local analytic estimate, independent of the polynomial test space. For $D=G,L,C$ the following is pointwise at **each** angular argument,
$$
               |D(z)|^2\le K_0\left(V_D/P(z)+A_D^2 R^{-128}\right).       \tag{2}
$$

To see this, use coordinates $z\exp(i\sum_j y_j\sigma_j)$ with the prescribed frame. At complex $|y_j|\le4h$ the exponential matrix differs from the identity in operator norm by at most $\exp(12h)-1$. In every incident trace use the analytic matrix product or its inverse and extend the real fundamental trace by the trace itself, which agrees on $SU(2)$. Every trial ratio of Wilson weights relative to $z$ is within $\exp(12\beta(\exp(12h)-1))-1<1/4$ of one. This uses the six faces including held faces and the bound two for the trace norm of a unitary two by two matrix. Both mass ratios $a(y)/a(0)$ and $b(y)/b(0)$ have the same bound by positive averaging, since the source misses the trial. In particular both analytic logarithms of the ratios have modulus less than $1/2$ on this polydisk.

The function $x(y)/a(y)-X_0/A_0$ can be computed by inserting $m-X_0/A_0$ in the ordinary integral. Indeed the complex change of weight reads only the exterior of the small patches and the identity holds by first integrating the patches. Its absolute value is at most $(5/3)M$. The log increment differs from its real value at $z$ by at most one, and its real value and its ordinary trial mean are bounded by $48\beta$. This proves $|f_D(y)|\le A_D$ throughout.

Take the total Taylor polynomial $T$ of degree $D_0$ about zero. On the real cube $[-h,h]^3$ its error is at most $4A_D R^{-64}$ by the Cauchy coefficient bound. Indeed $\sum_{j>D_0}\binom{j+2}2 4^{-j}\le 2^{-D_0-1}\sum_{j\ge0}\binom{j+2}2 2^{-j}=4\cdot2^{-D_0}$. Its gradient at zero equals the actual gradient. Probability Haar has density $(\sin |y|/|y|)^2/(2\pi^2)\ge1/(8\pi^2)$ in the cube, and $P(y)\ge3P(z)/4$ there. With normalized uniform measure on that cube it follows that
$$
              \|T\|_2^2\le4\pi^2 V_D/(h^3 P(z))+32 A_D^2R^{-128}.
$$
In one variable the normalized Legendre basis is $\sqrt{2j+1}\,P_j(y/h)$. At zero $|P_j(0)|\le1$, $P'_j(0)=jP_{j-1}(0)$ for $j\ge1$ by the Legendre derivative identity, also directly from Rodrigues' formula. Hence the sum of squares of the values through $D_0$ is bounded by $(D_0+1)^2$, and for derivatives by $(D_0+1)^4/h^2$. Tensorize on the real cube, including the total degree subspace, and apply Cauchy to the three derivative evaluations. This gives $|\nabla T(0)|^2\le3(D_0+1)^8\|T\|_2^2/h^2$ and proves (2). This basis is used only on an auxiliary cube with the **displayed** change of measure. It is not asserted to be orthogonal in a Wilson law.

For $L$ one can repeat with $Q$ as the trial density and subtract $E_Q l$ instead. Thus in (2) use $\max(P,Q)$ for that channel with the common upper bound $v_{L,i}=2(2+48\beta)^2 h_i$ in place of the variance. For $C$ use $v_{C,i}=V_{C,i}$ and $P$. This retains the signed covariance before any bound. Denote the two lower densities being tested by $p_{L,i}=\max(P_i,Q_i)$ and $p_{C,i}=P_i$. Neither is substituted for a Gram measure.

## 4. The weighted list including the complementary arguments

For the original tests put $\rho_{i,\phi}=\phi^2\widetilde H_i^2 dz/\int\phi^2\widetilde H_i^2 dz$, $\widetilde H_i=\tilde a_i^2\tilde b_i$. Keep the original degree and Taylor prescription in H §5. Write $w_{L,i}=\omega_i=(r_i-R)/R=(R+1-j(i))/R$ and $w_{C,i}=\omega_i^2$ with at most $N_p\le2304nR^4$ active pivots. Define
$$
 B_L=2,\quad B_G=A_X/\sqrt2,\quad B_C=2+B_G,\quad
 \bar B_L=2,\qquad\bar B_C=2+M/\sqrt2 .
$$
A full, finite upper price at the original square is given by
$$
 Y_{D,i}=\sup_\phi\int \min\left\{(12\beta\bar B_D)^2,\,
 K_0\left(\frac{v_{D,i}}{p_{D,i}(z)}+A_D^2 R^{-128}\right)\right\}d\rho_{i,\phi}(z).
                                                                    \tag{3}
$$
The first bound is H (6) applied in the true normalized mixture. This includes all retained supports and arbitrarily small positive collar modes, using H (7). No estimate in (3) assumes independent arguments for the signed terms.

With $u_D=\widetilde J_D/\widetilde H-D$, use $\widetilde J_G=\widetilde J_C+\widetilde J_L$. The integrand for the likelihood numerator ratio is $|L|^2+2L\cdot u_L+|u_L|^2$. For $C$ it is
$$
 |G|^2+|L|^2-2G\cdot L+
 2G\cdot u_G-2G\cdot u_L-2L\cdot u_G+2L\cdot u_L+
 |u_G|^2+|u_L|^2-2u_G\cdot u_L .
$$
Thus (3) and CG418 (13) give the two Gram prices $\sqrt{Y_{D,i}}+R^{-16}$, including $r_i\ge6R/5$, with zero squares automatic. For the exact $\mathcal P$ of A (24) and the optimal Gram norm $\mathcal T$,
$$
 \begin{aligned}
 Y&=\sum_{D=L,C}\sum_i w_{D,i}Y_{D,i},\\
 \mathcal P&\le\sqrt Y+576\sqrt n\,\beta R^2\sqrt{B_L^2+B_C^2}\ b_{\rm err},\\
 \mathcal T&\le\sqrt Y+48\sqrt{2n}R^{-14}.                         \tag{4}
 \end{aligned}
$$
Use A (20) in the first comparison and the uncorrected currents directly in the second. Squaring adds $2\sqrt Y$ times the respective error and its square. The optimizing tests and histories may all differ.

For any $0<\tau_D\le1$ split the integral in (3) at $p_{D,i}(z)=\tau_D$ and write
$$
 \mathcal R_D(\tau_D)=\sum_i w_{D,i}\sup_\phi
                        \rho_{i,\phi}\{p_{D,i}<\tau_D\}.
$$
Then on the single event of §2 the true list satisfies
$$
 Y\le\sum_{D=L,C}\left[
   K_0\left(\frac{S_D}{\tau_D}+2304n R^{-124} A_D^2\right)
   +(12\beta\bar B_D)^2\,\mathcal R_D(\tau_D)\right].             \tag{5}
$$
This split is entirely **inside** the original polynomial squares. For example at $\tau_D=R^{-1/2}$, on the two-loop schedule the contributions from the larger densities are at most
$O_\delta((1+\log R)^{16}[nR^{7/2}+M^2 R^{3/2}])$ for fixed $\gamma$. This improves the powers in the separate all-pivot envelope on those arguments. The explicit constants before the tuple are in (1)–(5).

For the smaller densities the estimates available here are $\mathcal R_D\le2304nR^4$ and $p_{D,i}\ge e^{-24\beta}$. Although $P_i\{P_i<\tau\}\le\tau$, the same inference does not hold with an arbitrary optimizing $\rho_{i,\phi}$. We do **not** discard those terms as rare histories. In (5) even the bound on the first region is too large. This does not establish the sufficient budget $\mathcal P/\sqrt n\le\sqrt{C_*}-(48\sqrt2+1)R^{-14}$ for a leading $C_*$ chosen before the ordered list, the two head choices and the separation. There is no lower bound on a signed coefficient from this shortfall.

Keep $\gamma$ and the head constants fixed before those choices. The common event of §2 is at one placement under the ordinary law. If used with the moving cuts of H §5 add the single lower failure $M_c e^{-4v_c}$, not one copy per sign. The likelihood correction uses the four retention logs, and both ordinary site means use their own deleted mass divided by their own retained denominator before subtracting the corrected likelihood. Retain the CG418 (43)–(45) square-root motion cost $(\pi/2)\sqrt{N_p}(10A_X+4)(24\beta+48)M_c e^{-3v_c}$. No moving cutoff was included in the analytic trial extension. This is a finite-volume statement only.

## 5. A common event without an exponential prefactor

This sharpens §2 and specifies the stopping convention. Use the following $S_G,S_L,S_C$ in (1)–(5). In particular there is **no** $2^n$ in the ordinary failure budget. The site square can be controlled for all signs by a single trace. The likelihood estimate charges $n\log 2$ inside a log bound.

**Terminal observables and laws.** Fix the placement and the entire ordered tuple before any reveal. On the full probability space put the ordinary normalized periodic Wilson field together with the prescribed auxiliary randomness. Each of the $n$ coordinates
$$
                 Y_j=\psi_{h_j}(z_j)
$$
is a fixed function of that field, with the specified electric face $01$ and the transported time difference of $12$ or $23$. The two periodic ordinary means are fixed before the disclosures. The $z_j$ here are placement sites and do not move with the fresh-link argument $z$. For each sign vector $\sigma$, the two fixed terminal observables are $X^\sigma=(H_0+1)^4\sum_j u_j^\sigma Y_j$ and $T^\sigma=e^{S_0^\sigma}$ with **all** the boxes of §1 included from the start. They are measurable on the full field. If the recorded list ends earlier, one can adjoin a final revelation of the whole field to identify the terminal variables. None of the variance or likelihood charges below run through that extra revelation.

The ordinary law is $\mathbb P_0$. The tilted law on that very space is $d\mathbb P_\sigma=T^\sigma d\mathbb P_0/E_0 T^\sigma$, with no change in the conditional randomization mechanism. In particular the tilt applies to the field, not independently to each revealed transition. Given the entire incoming data $\mathcal H_0$, use the conditional law $\mathbb P_0(\cdot\mid\mathcal H_0)$ and tilt it by $T^\sigma/E_0[T^\sigma\mid\mathcal H_0]$. Include in $\mathcal H_0$ the designated paths and all other earlier record data actually available before the residual run. A missing item is not conditioned on. Equivalently one can start from trivial information and count the preliminary disclosures. Both conventions give the same fresh-link comparisons.

Index all subsequent disclosures, including cost-free ones, by $i$. Enlarge $\mathcal H_{i-1}$ by precisely the next announced item, including any auxiliary variable then made available, to obtain $\mathcal H_i$. Retain all past data. A deterministic solve does not enlarge the field. Split off a fresh link into its own step before any later item, so $\mathcal H_{i-}=\mathcal H_{i-1}$ at a priced step. Use the prescribed order and the same physical data for all signs. Stop only at a stopping time for this filtration. The decision whether the $i$th observation is still to be made is measurable in $\mathcal H_{i-1}$. After stopping the sigma fields stay fixed and all increments are zero. A decision calculated from observation $i$ can stop later observations but cannot retroactively change the law at $i$. The inequalities for the full uncut list also hold for its sublists by nonnegativity of the priced quantities. They are not statements about a new process conditioned to survive.

Use the two processes
$$
 W_{j,i}=E_0[Y_j\mid\mathcal H_i],\qquad
 D_i^\sigma=\frac{E_0[T^\sigma\mid\mathcal H_i]}
                  {E_0[T^\sigma\mid\mathcal H_0]} .
$$
The tower property holds for **each fixed $j$** and for each fixed $\sigma$. In particular $U_i^\sigma=(H_0+1)^4\sum_j u_j^\sigma W_{j,i}$ is the prediction of the same terminal site sum at all indices. A diagonal $W_{i,i}$ would not have this justification. For any $B\in\mathcal H_i$, $E_0[1_B D_i^\sigma\mid\mathcal H_0]=\mathbb P_\sigma(B\mid\mathcal H_0)$ by conditional Bayes. On the fresh-link step, $D_i^\sigma/D_{i-1}^\sigma=(b/a)/(B_0/A_0)=Q_i/P_i$. The held factors in $w$ and the two normalizers in each ratio are the ones in §1. The information update need not give the same conditional density at later pivots.

**Site process.** Put $K=(H_0+1)^4\sum_j |u_j^\sigma|$ and $v_j=|u_j^\sigma|/\sum_l |u_l^\sigma|$, independent of the signs. If $K=0$ take the site process and its charges to be zero. Otherwise form the vector $Z_i=(K\sqrt{v_j}\,W_{j,i})_j$. Then $U_i^\sigma$ is a scalar product with a unit vector whose entries are $\sqrt{v_j}\operatorname{sgn}u_j^\sigma$ (norm at most one also suffices). Section 3 of H gives a common coordinate interval of length $32\epsilon_\beta$ for each $W_{j,i}$. Indeed first condition on the complement of the site patches and all auxiliary randomness, then on the disclosed data, which are measurable there. Thus $\|Z_i-Z_0\|\le M=32K\epsilon_\beta$. Define
$$
 d_i=E_0[\|Z_i-Z_{i-1}\|^2\mid\mathcal H_{i-1}],\qquad
 B_i=2-\|Z_i-Z_0\|^2/M^2 .
$$
For $M>0$, $1\le B_i\le2$ and $E_0[B_i\mid\mathcal H_{i-1}]=B_{i-1}-d_i/M^2$. Therefore
$$
              L_i^G=(B_i/2)\exp\!\left(\sum_{j\le i}d_j/(2M^2)\right)
$$
is a nonnegative ordinary supermartingale starting at one, since $1-x\le e^{-x}$ and $B_{i-1}\le2$. Use $L_i^G=1$ for $M=0$. The predictable variance of **every** signed site increment is at most $d_i$ by Cauchy.

**Likelihood process.** Write $h_i^\sigma=1-E_0[\sqrt{D_i^\sigma/D_{i-1}^\sigma}\mid\mathcal H_{i-1}]$. It is in $[0,1)$ by strict positivity and Jensen. As before $L_i^\sigma=\sqrt{D_i^\sigma}\prod_{j\le i}(1-h_j^\sigma)^{-1}$ is a mean-one ordinary martingale. The crossing deletion proof of §2 applies to both conditional means in $D_i^\sigma$. It gives $\log D_i^\sigma\ge-8\beta J$ on every recorded prefix, including after padding. Thus
$$
             \log L_i^\sigma\ge-4\beta J+\sum_{j\le i}h_j^\sigma .
$$
This identity uses the same tilt at every step and the exact Hellinger affinity of the two normalized predictions.

**Single test.** The nonnegative supermartingale
$$
                 L_i^*=\tfrac12 L_i^G+\tfrac12\,2^{-n}\sum_\sigma L_i^\sigma
$$
starts at one. Stop at its first value at least $e^{\gamma R}$ or the end of the padded finite sequence. Conditional expectation given $\mathcal H_0$ bounds the ordinary crossing probability by $e^{-\gamma R}$. Off this one event, at all prefixes $L_i^G<2e^{\gamma R}$ and $L_i^\sigma<2^{n+1}e^{\gamma R}$ simultaneously. Consequently use
$$
 \boxed{\begin{aligned}
 S_G &=2M^2(\gamma R+\log4),\\
 S_L &=2(2+48\beta)^2\big(4\beta J+\gamma R+(n+1)\log2\big),\\
 S_C &=(\sqrt{S_G}+\sqrt{S_L})^2 .
 \end{aligned}}                                                   \tag{6}
$$
This is a logarithmic charge for likelihood selection, not an assertion that the different likelihood paths are independent. It is an existence bound and does not require enumerating policies or sign vectors on the machine. The event remains common on integrating $\mathcal H_0$. The lower cube failure $M_c e^{-4v_c}$ is added once if the endpoint transfer is used.

These bounds replace the sums in (5), not the local mixed term $V_{C,i}$ in (3). In particular the two signed Gram comparisons (4) use the same $Y_{D,i}$ with the same polynomial square and original two child denominators. The coefficients in (6) precede the ordered tuple. The deterministic bound for the small-density part and the high price allowed even on the other part remain as in §4. The supermartingale alone does not turn either into a leading $O(n)$ estimate.

## 6. Price of sign selection and a construction without a sign mixture

**Scale check.** In (6) let $S_L^0$ have $n\log2$ removed from the parentheses, retaining the $\log2$ for splitting the two tests. Set
$$
        b_n=2(2+48\beta)^2 n\log2 .
$$
On the high-density side of (5) the extra upper allowance in the two squared prices, divided by $n$, is exactly
$$
 \frac{K_0}{n}\left[
  \frac{b_n}{\tau_L}
  +\frac{b_n+2\sqrt{S_G}(\sqrt{S_L^0+b_n}-\sqrt{S_L^0})}{\tau_C}
             \right].                                          \tag{7}
$$
This is the change of the **bound**, not a lower bound on the currents. We did not charge the selection term once per pivot. It enters once in the summed forecast variance and also affects the upper bound on the signed cross term. For $0<\tau_L,\tau_C\le1$ its first term alone is at least $2K_0(2+48\beta)^2\log2$. With the displayed choice of $K_0$ and $\beta$ of order $\log R$ this grows as $(\log R)^{15}$ even at $\tau_L=1$. At $\tau_L=R^{-1/2}$ there is a further $\sqrt R$. In contrast after the Taylor change one sufficient allowance for $Y/n$ in (4) is $(\sqrt{C_*}-48\sqrt2R^{-14})^2$, eventually positive. In particular no fixed leading price $C_*$ pays (7) by this calculation. Absorbing $n\log2$ into $\gamma R$ by delaying onset would not fix this conversion. Even the base term $4\beta J$ in $S_L^0$ is too large. This distinguishes the ordinary probability guarantee from a paid Gram estimate.

**Wall instead of signs.** Here is a different test, with the same scalar and vector forecast processes on the ordinary space of §5. Fix the full tangents $Y$ of the $s=H_0+3$ wall in every box as a hidden random variable. Conditional on $Y$ the core is independent of the entire exterior record process under the ordinary law, since plaquettes have radial span at most one. Stopping according to disclosed exterior data preserves this conditional factorization. Thus all signs use the **same** conditional exterior kernels. Take
$$
 \nu=\mathcal L_0(Y\mid\mathcal H_0),\quad
 f_i=\frac{d\mathcal L_0(Y\mid\mathcal H_i)}{d\nu},\quad
 t_\sigma(y)=E_0[T^\sigma\mid Y=y],\quad
 q^\sigma_i(dy)=\frac{f_i(y)t_\sigma(y)\nu(dy)}
                      {\int f_i t_\sigma\,d\nu}.
$$
The normalizer here is the actual prediction $E_0[T^\sigma\mid\mathcal H_i]$. It does not factor into expectations for different boxes. For this comparison delete the crossing from $s$ to $s+1$, so the hidden tangents are on the **inner** side. Use $J'=24n(2s+1)^3$ and $B=8\beta J'$. The omitted model makes $Y$ independent of the previous and future record data. The uncut probability density of $Y$ at each prefix relative to this common omitted marginal is between $e^{-4\beta J'}$ and $e^{4\beta J'}$ by numerator and denominator comparison. Consequently $e^{-B}\le f_i\le e^B$ at every prefix. These comparisons refer to compatible prefixes under the actual ordinary law. They do not assert independence of the retained walls.

Put $r_i(y)=f_i(y)/f_{i-1}(y)$ evaluated at the data just observed, and
$$
 H_i(y)=1-E_0[\sqrt{r_i(y)}\mid\mathcal H_{i-1}].
$$
For $\nu$-almost all $y$, $f_i(y)$ is a conditional density martingale starting at one. To verify this integrate it over a Borel set of $y$ and use the conditional expectation tower. Disintegration given $\mathcal H_0$ and a countable generating class give the assertion on the chart of each initial history. Equivalently $r_i(y)$ is the likelihood ratio of the next disclosed data conditional on $y$ against their ordinary prediction. At a priced step $r_i(y,z)$ is the ratio of trial densities, using the ordinary normalized kernel conditioned on the same wall $y$ and the full ordinary prediction $P_i(z)$. Then
$$
 \frac{Q_i^\sigma(z)}{P_i(z)}=\int r_i(y,z)\,q^\sigma_{i-1}(dy),\qquad
 h_i^\sigma\le\int H_i(y)\,q^\sigma_{i-1}(dy).                   \tag{8}
$$
The identity follows by Bayes using $q^\sigma_{i-1}$. The inequality is concavity of the square root, keeping the **incoming** tilted wall law inside the expectation. In particular (8) uses the same $b/B_0$ as §1. It also holds for nonpriced observations in likelihood-ratio form.

A single nonnegative mean-one martingale for the wall is
$$
           W_i=\int \sqrt{f_i(y)}
                     \prod_{j\le i}(1-H_j(y))^{-1}\,\nu(dy).
$$
Each integrand is a conditional mean-one martingale and conditional Tonelli applies. Use $(W_i+L_i^G)/2$ for the common test in §5. Off **one** ordinary event of mass at most $e^{-\gamma R}$ the site bound $S_G$ in (6) holds and at every prefix $k$,
$$
 \log\int\exp\left(\sum_{i\le k}H_i(y)\right)d\nu(y)
         \le\gamma R+\log2+B/2=:D_0' .
$$
Indeed $\sqrt{f_k}\ge e^{-B/2}$ and $(1-H)^{-1}\ge e^H$. On that event, for **every** probability $\eta$ absolutely continuous relative to $\nu$, even one chosen after reading the list,
$$
          \sum_{i\le k} E_\eta H_i\le D_0'+\mathrm{KL}(\eta\Vert\nu).     \tag{9}
$$
This follows by Jensen on the log of the exponential divided by $d\eta/d\nu$ under $\eta$, with the usual restriction to positive density. It uses no hypothesis count.

The $q_{i-1}^\sigma$ in (8) can change at every step. To avoid treating them as one law set $\eta^\sigma=q^\sigma_0$, and define the actual relative densities and their pathwise maximum by
$$
 u_i^\sigma=\frac{f_i}{E_{\eta^\sigma}f_i},\qquad
 u_*^\sigma=\max_{i\le k}u_{i-1}^\sigma,\qquad
 M_*^\sigma=E_{\eta^\sigma}u_*^\sigma .
$$
Include the initial value one in the maximum. The empty history has cost zero. For a nonempty path $1\le M_*^\sigma\le\min(k,e^{2B})$ when the first index is one, and $u_*^\sigma\le e^{2B}$. The initial tilt density $d\eta^\sigma/d\nu$ is bounded by $e^{8\beta J}$, since deleting the crossing from $s-1$ to $s$ separates $T^\sigma$ from $Y$ and the full exterior. Compare the two predictions of that positive terminal variable as in §2. In particular no inverse minimum of the exponential tilt is used.

Take $\eta=u_*^\sigma\eta^\sigma/M_*^\sigma$ in (9). For any sign, (8)–(9) now give
$$
 \sum_{i\le k} h_i^\sigma
   \le M_*^\sigma\left(D_0'+2B+8\beta J-\log M_*^\sigma\right).         \tag{10}
$$
The right side contains no charge for selecting one sign from a family. The price for the changed wall laws is explicit. A second bound with no factor $M_*^\sigma$ is
$$
 \sum_{i\le k} h_i^\sigma
 \le D_0'+8\beta J+
       \sum_{i\le k}\int H_i(y)(u_{i-1}^\sigma(y)-1)\,d\eta^\sigma(y).   \tag{11}
$$
Here use (9) at $\eta^\sigma$ and retain the entire signed change. Its $i$th summand equals $\operatorname{Cov}_{\eta^\sigma}(H_i,f_{i-1})/E_{\eta^\sigma}f_{i-1}$. It is at most the total variation between $q^\sigma_{i-1}$ and $\eta^\sigma$, hence at most $(e^B-1)/(e^B+1)$ by the two-sided ratio bound on $f_{i-1}$ and the chord argument of Two free walls §5. It cannot be set to zero on the strength of $E_{\eta^\sigma}u_{i-1}^\sigma=1$.

In (5) one may therefore use $S_L$ equal to $2(2+48\beta)^2$ times the minimum of (10), (11) and $k$, with $S_C=(\sqrt{S_G}+\sqrt{S_L})^2$. The bounds hold simultaneously, with the same trial denominators, mixed terms, weights, moving-cut corrections and single additional lower failure as before. There is no sum over signs in the construction of $W_i$. The wall estimate handles arbitrary positive core evidence, including both signs of either head. The issue is now quantitatively different. Even setting $M_*^\sigma=1$ in (10) would still allow an area-sized charge. The unconditional maximum and covariance bounds here can be larger. This alternative removes sign selection from the event and estimate, but does not pay the required leading price.
