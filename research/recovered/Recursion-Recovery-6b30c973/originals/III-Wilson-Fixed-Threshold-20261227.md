# Fixed thresholds and the signed Wilson readings

**III · 27 December 2026 · Continuation of Projected Wilson Comparisons**

The fixed-rate test (59) is still open. I can pay a family of genuine nonforest readings uniformly in the incoming noise, and identify a different family on which a separate comparison to Haar would lose order $nR^4\log\log R$. The latter lower bound is on the **observed, projected likelihoods**, with the physical simultaneous tilt. The leading losses cancel in the signed test. This distinction prevents using that obstruction to claim a negative answer to (59).

For (17) I get an upper estimate at one Wilson step with the **same fixed threshold** on both sides, even allowing twice that chord on the held side. It is uniform over the exterior of a sufficiently large box. It uses a finite integer certificate for the signed linear response and an energy argument for its nonlinear basin. I give the remaining signed comparison for integrated weights explicitly. I have no proof that it holds up to physical depth.

## 1. Which conditionals are involved

I checked [III at 1ca667de](https://github.com/edwinboston1-svg/III/commit/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743). The [import list](https://github.com/edwinboston1-svg/III/blob/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743/LEAN/aperanton/Aperanton.lean) ends at 2917. I use 469 (stapledPathHolonomy, stapledLinkAct), 845 (towerLevelWeight_step), 471 (twoLoopBetaSchedule), 1690 (joint_moment), 2912 (chanceOn_le_of_resampled, recursion_closes), and the mark and cube constructions of 2914 and 2917. The two different downstream questions are spelled out in [the recursion page §§1, 6, 11](https://github.com/edwinboston1-svg/III/blob/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743/DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md) and [the four-point handoff](https://github.com/edwinboston1-svg/III/blob/1ca667de1b9b43d7861ad6d0cdaa7fcbe4acd743/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/handoff_1227/c917.md). For the observations I use WQ916 §§1–4,7 and the separate 6C4C54 (19). The convolution argument below follows JC862 §7.2. The cut calculation builds on LF274 §6.2.

Haar has mass one on unit quaternions. Write $D_p=|1-U(\partial p)|^2=2-\operatorname{ReTr}U(\partial p)=2d_p$, once per increasing plane and base. A bare Wilson density is proportional to $e^{-\beta\sum D_p}$. At a step from fine $U$ to held $V$, $A_e$ is the arithmetic mean of 192 transports. Start at $2x$, choose a mask with longitudinal bit zero, apply its selected steps in one of 24 orders, advance twice along the link axis, then reverse the transverse word. All eight masks and all orders have equal weight including duplications. With $a=b\beta$ the row is exactly
$$
 k_e(U,V_e)=\frac{e^{-a h_e}}{z(a|A_e|)},\qquad
 h_e=2(|A_e|-V_e\cdot A_e),\qquad
 z(t)=\int e^{-t|1-g|^2}\,dg . \tag{61}
$$
This is $e^{2aV_e\cdot A_e}$ divided by its Haar integral, also at zero mean. The coefficient called $a$ in a formula using $a\langle M,W\rangle$ instead is $2a$ here.

In a resampling region normalize $W(U)\prod_e k_e$ over the free $U$ links for **each** held complement and $V$. Call this $Q$. At an integrated step $W$ integrates the whole finer tower including normalized rows producing $U$. In contrast, $q_j(d)$ of the recursion page conditions on the exterior of level $j$ alone. The bit experiment below starts again from the static Wilson law or its specified exterior kernel. Its bits do not secretly insert (61).

For one free face edge $x$, let $z_0$ denote the other input links, $T=T(z_0)$ the closing value and $F=\{|x-T|\ge r\}$. Let $\Delta$ be the maximum conditional log density minus its maximum on $F$. For the ordinary transition and bounded dimensionless sharpnesses,
$$
 c(1+\beta)^{-3}\mathcal A\le Q(F)\le C(1+\beta)^3\mathcal A,\qquad
 \mathcal A=E_{Q_{-x}}e^{-\Delta}. \tag{17}
$$
The marginal integrates the row. Each incident Wilson face costs at most $2\beta$ in log derivative. In the integrated case the producing log derivative is the actual conditional average of a linear score of norm at most $2a'$. The reading derivative pairs $2a\,dA$ with $V-\bar v(A)$ where $\bar v$ is the normalized row mean. The sum of weighted occurrences at any link is bounded by five. Thus the log density is $O(\beta)$-Lipschitz. Integrate in an angular ball of radius $c/(1+\beta)$ around the maximizing point. On the adverse side first move that point away from $T$ up to two such radii to fit the ball if necessary, possible for $r\le1$. Each ball has Haar mass at least $c'(1+\beta)^{-3}$. Bounding the opposite integral by its maximum proves (17). Additional direct observations require their own derivative costs.

## 2. Audit of the reverse two-crossing argument

The odd longitudinal edges at $2p+\hat\mu+\xi$ for zero or singleton transverse $\xi$ occur in exactly 24 words of one reading row and nowhere else. A transverse segment stays within a block in the direction of that segment. A two-step longitudinal segment uses one odd crossing, and its other base bits specify the mask. For a singleton or empty mask the order does not affect the transport. The remaining left and right multipliers of these variables are fixed when moving the pair. Work on a patch with these distinct edges and ordinary unrepeated plaquettes.

Use the two transported variables $x,y$ and sample a unit $n$ uniformly perpendicular to them. Put $u=\cos t,v=\sin t$ with $0<t<\pi/2$, and $x'=ux+vn,\ y'=uy-vn$. At a producing step condition first on the entire finer field and any repair draw on it. The two output log numerators have coefficient norms at most $2a'$ each. Their denominators stay fixed. The reading mean changes by $(u-1)(x+y)/8$. Numerator and denominator logs are each $2a$-Lipschitz in the unprojected mean, including at zero. Jensen and then integration prove for the actual density $f$
$$
 E_n f(x',y')\ge e^{-K} f(x,y),\qquad K=(4a'+a)(1-u). \tag{62}
$$
At the Wilson input one can take $K=(28\beta+a)(1-u)$ even if the parallel edges share a face. A one-hit face loses at most $2\beta(1-u)$ in mean log. A two-hit face has bilinear scalar part, with the new mean $u^2$ times the old scalar plus $v^2$ times a scalar of modulus at most one. The loss is at most $4\beta v^2\le8\beta(1-u)$. There is at most one such face in the embedded geometry, leaving ten other incidences. Without sharing, $24\beta$ suffices.

For $c=x\cdot y$, $d=\sqrt{(1-c)/2}$ one has $1+c'=u^2(1+c)$ and $(d')^2=u^2d^2+v^2$. Haar has dot density proportional to $\sqrt{1-c^2}$ and uniform orthogonal midpoint and difference directions conditional on $c$. The operation preserves this uniformity at the new dot by orthogonal equivariance. The image density is $d/(u^3 d')$ on its range, zero elsewhere. Given the image, the old difference direction runs uniformly on a reverse circle by the stabilizer of the image frame. Its angle has sine $v/d'$ so the old $x$ has circle radius $dv/d'$. The fraction in a radius-$r$ ball about a fixed target is at most $C\min(1,rd'/(dv))$ by the chord formula. This cancels the potentially small radius against the image density. Parallel pairs have zero Haar mass.

For $p=Q(F)$ the target must miss the compensator. Integration on the clean ball gives $1-p\le C e^K r/(u^3v)$. With $t=3r$, $r\le1/4$, the whole clean ball goes to failure because $2\sin(t/2)\ge2r$. Hence
$$
 1-p\le C_B\sqrt{1+\beta}\,r,\qquad
 p\ge\frac{u^3e^{-K}}{1+u^3e^{-K}}\quad(t=3r\text{ in the lower bound}). \tag{63}
$$
For the first estimate take $t=(1+\beta)^{-1/2}$. These bounds persist at arbitrary remaining depth with bounded $a'/\beta,a/\beta$. If actual direct bit factors on the two moved links are included, each log factor has bounded second derivative along the great circles, with zero first derivative after averaging $n$. There is an additional $O(s_{\rm pair}t^2)$ in $K$ for $s_{\rm pair}$ bits. A hard pin can invalidate the change of variables altogether. In particular the unmodified floor cannot be applied to the last noisy history of a fully queried pair.

For the projected extension use the zero-mask pivot and its two positive $\mu\nu_1,\mu\nu_2$ faces. At distance $\ge2r$ between closing values a common unrestricted maximizer cannot be clean in both tests. At least one gap is zero. Hold even the pivot for the moment, use the $\nu_1$ singleton crossing and compensate with the third singleton $\nu_3$. The first closing value is an isometry of that crossing, the second uses neither. Apply (63) at $2r$ and integrate back over the pivot. For $r\le1/8$, the larger of the two $\mathcal A$ is at least half the resulting failure lower bound. This needs the three indicated free variables, and gives no such choice of a prescribed gap. For the true face probabilities (63) applies individually with a suitable free pair.

**Repair audit.** For 2914's product marks and 2917's cubesOf assume $2(s+1)+1<N_\mu$, $2s+4\le q$, chord length, ask threshold $r_a>0$ with zero probability at or below $r_a/2$, sure at or above $r_a$, and the stated secondary threshold $0\le r'\le r_a$. Let $C_d$ require all raw faces based within sup distance $q+6$ of $2p$ to have chord below $d\le\min(r_a/32,1/16)$. For $t=\min((1+\beta)^{-1/2},r_a/8)$ or $3d$, the patch stays below $r_a/2$ since a face changes by at most $2t$. All asks there are off. Only marks within three of $2p$ can change and none is within $q$ of any possible asking site. With other bits fixed, the isolated sites, their friends and the representative choices therefore agree for all completions of the changed bits. All repair cubes miss the moved links and the complete reading row, and use the same own inputs. Here one needs locality of the actual cube repair in addition to its output guarantee. Sum over the varying product marks first. Their probabilities sum to one at either configuration. The other factors are identical and (62) applies at starting configurations in $C_d$. The same image bounds give
$$
 Q'(C_d)\le C_B d(\sqrt{1+\beta}+1/r_a),\qquad
 Q'(F_d)\ge\cos^3(3d)e^{-K(3d)}Q'(C_d). \tag{64}
$$
Here $F_d$ tests the designated raw face. This proves a patch statement. It does not prove a projected-mode floor for the full repaired row or an upper bound for a repaired-only failure. In general the correction is the input density ratio times $\sum_i w_i K(R_iU,V)/K(U,V)$, divided in expectations by its own posterior mean. Extra output weights require their forward normalizers too.

At $R=\lfloor\delta/(16a_m)\rfloor$, $a_m=\ell/(2^mM_1)$, $N=2^{1+K(m)+m}M_1$, $K(m)\ge m$, the convergent-remainder schedule gives
$$
 \beta=c_1\log R+(51/121)c_1\log\log R+O_\delta(1).
$$
A cutoff $O(R^{-\alpha})$, $\alpha>0$, forces $p\to1$ under (63). At fixed $r$ the lower bound has scale at least $c\exp[-(9/2)(4b'+b)\beta r^2]$ at an integrated step. This still permits a slower exponentially small upper bound in $\beta$. No near-flat input or linearization has been used in (62)–(64).

## 3. Fixed-threshold estimate at the Wilson input

**Theorem.** Take the ordinary unrepaired row (61), $|b-1|\le10^{-6}$, and the bare Wilson input. There is no restriction on the held fine complement outside the indicated box. For $0<r\le10^{-48}$ fixed, assume coarse chords at most $2r$ on that box and a margin of ten coarse cells. Use
$$
 t_0=10^{-13},\quad d_*=10^{-14}r^2,\quad
 n_*=\lceil100\log(1/r)\rceil,\quad H=24(n_*+2),\quad L_*=H+6\cdot10^{15}.
$$
Require an embedded box with all fine links based in coarse cells of sup radius $L_*+4$ free about the cell of the target. A larger free region works by disintegration. Then
$$
 Q(F)\le \exp\{C_r\log(2+\beta)-\beta d_*\},\qquad
 \mathcal A\le C(1+\beta)^3\exp\{C_r\log(2+\beta)-\beta d_*\}. \tag{65}
$$
$C_r$ is finite independent of volume. These intentionally large radii and small thresholds are sufficient constants. They matter for applicability. The result does not require a radius growing with physical depth.

### 3.1 A finite response certificate

Use tree frames in each block $2x+\{0,1\}^4$, setting to identity the internal paths from $2x$ in increasing coordinate order. This leaves 49 columns of the 64 positive links per cell. Let $D$ in this subsection be the linear oriented fine curl on these columns, $B$ the signed linear path mean and $d,d_2$ the coarse coboundaries on links and faces. Let $P$ lift a coarse link onto the eight odd longitudinal crossings in its direction, zero on internal links. Let $J$ lift a coarse face to the four fine faces with both active bits odd. Then
$$
 BP=1,\qquad DP=Jd .
$$
Indeed all transverse connectors are internal and exactly one longitudinal crossing is read. A fine face at two odd active bits traverses the coarse face. With exactly one odd active bit its two crossings cancel, and with neither it is internal. The analogous multiplicative lift assigns the group identity on internal links and the coarse link itself on crossings.

For every target face $p$ there are a real link array $l$ of radius ten cells and a real coarse triple array $\chi$ of radius five with
$$
 \begin{aligned}
 e&=(D^*D+B^*B)l-D^*\delta_p,&
 K&=J^*(\delta_p-Dl)+d_2^*\chi,\\
 \|l\|_1&\le18,& \|\chi\|_1&\le2,\\
 \|e\|_1&\le1/2500,&\|K\|_1&\le435/1000 . \tag{66}
 \end{aligned}
$$
Adjoints use counting measure. For $f=Dz+Jg$, $E=D^*f+B^*Bz$, exact expansion yields
$$
 f_p=K\cdot g+l\cdot E-e\cdot z-\chi\cdot d_2g,\qquad
 Bz=P^*E-(DP)^*f . \tag{67}
$$
The last identity bounds a row by $8\sup|E|+24\sup|f|$. The first is componentwise with the same scalar coefficients on all imaginary directions. The term in $d_2g$ is essential. At face 72 the uncorrected absolute sum is above 2.86, the corrected one below 0.298.

**Verification of (66).** VerifyResponse.py constructs the integer stencils. It counts transverse connectors at the initial cell positively and the end cell negatively, both longitudinal steps positively, over all 192 choices. Multiplicities divide by eight leaving denominator 24. Absolute row and column bounds are $(4,6)$ for curl and $(5,5)$ for the average. Coordinates can be permuted anew for each target before choosing the tree, since both chord tests and norms of invariant derivatives are gauge invariant. Mapping the active plane to 01 and sorting the two active and the two passive bits gives nine tests. The proposal uses Fourier inversion on 21 cells per axis and a local correction to the coarse coefficients. **Only** the replay with integers decides acceptance. The arrays use denominator $2^{43}$ and the Euler residual uses $576\cdot2^{43}$. Padding to 25 cells permits the two nearest-neighbor operations with no wrap. The upper outer slices of $\chi$ vanish in its cropped cube, so its backward differences are the zero-extended ones.

Before application each proposed entry is bounded by two and the total norm of $l$ is checked. Absolute partial sums for the residual fit in signed 64 bits by $576((24+25)18+4)2^{43}<2^{63}$ using the two matrix bounds. The other stencil sums are smaller. The initial norm sums use blocks of 4096 and then Python integers. Certificate.txt records all nine integer rows, including a rejected reverse-sign control. For example the largest corrected numerator is $3806496370455$, the largest residual numerator $1836558292483$. This is a finite computer-assisted inequality. No precision assumption on the proposed inverse, infinite-volume Fourier inversion or spectral gap enters it.

### 3.2 Nonlinear estimate on a small patch

Put $T_b=\sum D_p+b\sum h_e$, now with $D_p$ again the squared chord. Let $G_b$ be half its derivative in unit left-rotation coordinates on a fine link. In a radius-24 neighborhood bound all fine chords by $M$ and all $\sqrt h$ by $32M$, with $r\le M\le t_0$. Assume $|G_b|\le r/1000$ throughout the inner radius 18. Then at the central cell
$$
 \max\{|1-U_p|,\sqrt{h_e}/32\}\le .96 M . \tag{68}
$$

Here are details of the error margins. In block tree frames internal links are within $3M$ of identity by commuting the new direction back through at most three selected steps. For a crossing, the increasing-mask word has tree connectors and an initial internal longitudinal edge. The crossing differs from this word by at most $3M$. Each word differs from the straight transport by at most $6M$ by swapping two longitudinal steps across at most three transverse ones. Thus $1-|A|\le18M^2$ by dotting with the straight transport. With $A^\circ=A/|A|$,
$\sqrt h=\sqrt{|A|}|A^\circ-V|$. The crossing differs from $V$ by at most $15M+18M^2+2\sqrt h\le80M$. This estimate used no smallness of the coarse links themselves.

Choose the remaining corner frames in the coarse box of radius 20 by the increasing-coordinate tree from its low corner. Each coarse edge there differs from identity by at most $3\cdot40\cdot2r\le256r$ by the same swap count. Transform the whole blocks accordingly. On all needed words the fine and coarse factors are within $s_0=400M$ of identity. Put
$$
 z=\operatorname{Im}U-P\operatorname{Im}V,\qquad g=\operatorname{Im}V(\partial\cdot).
$$
In particular $|z|\le80M$, $|g|\le2r$. For (67) on this patch,
$$
 \big||1-U_p|-|f_p|\big|,\quad
 \big|\sqrt h-|Bz|\big|,\quad |d_2g|,\quad |G_1-E|
     \ \le\ 10^9 M^2 . \tag{69}
$$

To verify (69), a word of length $m$ differs from one plus the signed sum of the imaginary parts by at most $m^2s_0^2/2$. Telescope the products, using $|1-\operatorname{Re}u|=|1-u|^2/2$. The derivative error per occurrence from its signed unit imaginary vector is at most $ms_0$, also for an inverse. Fine and coarse face errors each cost $8s_0^2$, and $d_2d=0$ leaves six coarse errors for a cube. The row $A-V$ has linearization $Bz$ with error at most $33s_0^2$. Passing to $A^\circ$ costs $18M^2$ and the square-root prefactor costs at most $36M^2$. For half a face derivative the comparison to $f$ costs at most $(16+16)s_0^2$ per incidence by the product rule and $|1-U_p|\le4s_0$. There are six incidences. Half a row derivative is $(A^\circ-V)\cdot\partial A$. Replacing this vector by $Bz$ and its derivative factor by the signed insertion costs at most $(34+10\cdot8)s_0^2$ per weighted occurrence. The column count of five yields $(6\cdot32+5\cdot114)400^2<10^9$. The extra term in $G_b-G_1$ costs at most $10^{-6}5\cdot64M<M/1000$.

Consequently (67) gives for the fine chord and the row error respectively
$$
 .435(2r)+.0004(80M)+18(r/1000+M/1000)+10^{11}M^2,\qquad
 24M+8(r/1000+M/1000)+10^{11}M^2 .
$$
For the second estimate use (69) also on neighboring faces. The first expression is at most $.948 M$ and the second is below $32\cdot.96M$. This proves (68). Tree choices only evaluate derivatives at the given field in gauge-related frames. There is no differentiation of a field-dependent gauge.

### 3.3 Entry into the small patch by replacements

Assign to each coarse cell $x$ its 96 fine faces by base and its four reading rows, with total energy $T_x\le401$. Write $a(l)=\sum_{\|x\|_\infty\le l}T_x$ about the target. Consider the moves that replace every fine link based in cells of radius $\le l+1$ by the multiplicative lift of $V$ in block tree frames, and return to the old frames. This operation leaves the complement fixed. Restoring the frames is essential at the seam. If this move does not save $d_*$ in $T_b$, then
$$
 a(l)\le 1000r^2(2l+13)^4+10^{12}(a(l+6)-a(l))+d_* . \tag{70}
$$

Indeed anchors through radius $l$ now have zero row error and only 24 potentially nonzero fine faces per cell, each of squared chord $\le4r^2$. Only anchors through $l+2$ can change. For a surviving link based in cell $y$ in a changed term, compare it to the lift by the block estimate with the square root of the sum of the original energies in cells within one of $y$. If this sum is $\ge1/1000$, $80$ times its square root already exceeds two. Otherwise the same swaps use fine chords at most the square root, $1-|A|\le18/1000$ and $|A^\circ-V|\le2\sqrt h$. This gives the factor 80 with ample room even dividing the row energy by $b$. All such neighborhoods are outside radius $l$ and inside $l+6$, since the surviving base has radius at least $l+2$. For each belt face with discrepancies $\epsilon_i$, use $(2r+\sum\epsilon_i)^2\le8r^2+8\sum\epsilon_i^2$. For a row use $h\le\operatorname{avg}|V-\mathrm{word}|^2\le8\operatorname{avg}\sum\epsilon_i^2$. Bound each sum using all shell energies within two of the anchor. A cell appears for at most $5^4$ anchors. The coefficient is below $5^4(96\cdot32+4\cdot65)80^2<10^{12}$. Dropping old belt energies proves (70).

Allow all centers of radius at most $H$ about the original target and radii $l=6i$, $0\le i<10^{15}$. All moves fit the indicated box. If any fine chord or $\sqrt h/32$ in radius $H$ exceeds $t_0$, center the comparison at that cell. Then $a(0)\ge10^{-26}$. Throughout this list the first and last terms of (70) together are at most
$$
 [1000(12\cdot10^{15}+13)^4+10^{-14}]r^2<3\cdot10^{-29}.
$$
Thus if no move saved $d_*$ the energy would grow by a factor at least $1+1/(2\cdot10^{12})$ per shell. By Bernoulli's inequality in 500 groups of $2\cdot10^{12}$ steps the final lower bound is $10^{-26}2^{500}$, larger than $401(12\cdot10^{15}+1)^4$. This contradiction gives entry to the small patch uniformly in $r$.

If all these moves fail to save $d_*$, test single links inside radius $H-3$ wherever the adjacent words are in the small patch. When $|G_b|>r/1000$, turn downhill by $r/10^6$. Along this turn $|A|\ge1/2$ on the affected rows. The action second derivative is bounded by 1000. In fact each word here hits a link at most once, the total weighted incidence is at most five, and $|(|A|)''|\le|A''|+2|A'|^2$ with $|A'|,|A''|$ bounded by the row incidence. The six Wilson faces add at most 12. The descent saves at least $2r^2/10^9-500r^2/10^{12}>d_*$. Otherwise apply (68) to successive inner collars of width 24, starting with radius $H-4$. Their maxima $u_i$ of the two tests satisfy
$$
 u_{i+1}\le .96\max(r,u_i),\qquad
 u_{n_*}\le\max(.96r,.96^{n_*} t_0)<r .
$$
Thus every failing field admits a saving by a specified local move. No estimate of a field with many arbitrary interior pins is required.

### 3.4 From descent to (17) and the actual missing term

At fixed complement of the entire comparison box, compare a failing density to the density near its better configuration. The reciprocal radial factors cost at most $C_r\log(2+\beta)$ in log since $c(1+t)^{-3/2}\le z(t)\le1$ by the ball at the identity. Only rows touching moved links enter. The exact log density is separately $C\beta$-Lipschitz. Integrate a product of angular balls of radius $(1+\beta)^{-1}$ about the competitor over all free links of the comparison box. The log mass loss and Lipschitz cost are at most $C_r\log(2+\beta)$, where one can take a constant times the number of links in the enlarged box. This lower bounds the same conditional normalizer for **each** starting point. The Haar mass of possible starting points is at most one. There is no multiplicity or change-of-variables assumption. This proves (65) and then (17) gives its second assertion.

For general positive integrated $W$ set
$$
 \Lambda(U)=\log W(U)+\beta\sum D_p(U),\qquad
 C(U,U')=\beta[T_b(U)-T_b(U')]+\Lambda(U')-\Lambda(U).
$$
Take the explicit box moves above and all one-link turns of the specified length in that region, including the identity as an option. Let $\mathcal D$ be the event that their maximum $C$ is below $\beta d_*/2$. This definition tests signed work without any projection onto the adverse face. Equivalently one may intersect with $F$ below for a weaker requirement. All moves are continuous in their arguments using fixed ordered trees. Repeating the denominator proof gives
$$
 Q(F)\le Q(F\cap\mathcal D)+
        \exp\{C_r\log(2+\beta)-\beta d_*/2\}. \tag{71}
$$
The ball bound holds at arbitrary depth in the ordinary tower by the producing-row bound in §1. At a nonbare step the correction along a smooth path is the integral of
$$
 2a'\sum_e E[B_e\mid U]\cdot \dot U_e+\beta\,\partial_{\dot U}\sum_p D_p .
$$
$B_e$ here denotes the **finer producing mean**, conditional with all the finer weights and all rows producing $U$, divided by their common integral. The two terms must be kept together. In particular the $+\beta$ term cancels the reference Wilson action in $C$. The radial factors of the current step are still paid separately. If using the repaired mixture of §2, include its log ratio in $\Lambda$ and verify the local integral about the competitor anew. Threshold continuity or positive lower mass in the required cap does not follow just from the support theorem. (71) is proved for the ordinary tower.

### 3.5 Compatibility and limits of the recursion

Use the *same* rough chord $r$ in every single-place test. A retained field clean at $r$ satisfies the $2r$ premise, with no repeated shrinkage. Take $g=e^{-\beta d_*/16}$. For fixed $r$ the second term of (71) is eventually $\le g^4$ even multiplied by any fixed power of $1+\beta$. Thus a sufficient all-level input is $Q(F\cap\mathcal D)\le g^2$ for every admissible complement and retained field. It is zero at the Wilson step. At this price even $\mathcal A\le 2g/[C(1+\beta)^3]$ eventually by (17), leaving room for either version of that test.

With $N_0\ge1$ places independent of physical depth, $10N_0^2g\le1$ eventually. Root 2912 needs $B(p)\subseteq S$, positivity and regularity, its measurable no-read cover of $F_{\rm big}\cap R(p)$ by $E(p)$, and both clean parts bounded by $\phi$. Its $hq$ is uniform over all held complements at the specified $V$. If these inputs and the two-place term are available with $q\le2g$ and $\nu+\phi\le g$, the numerical step is
$$
 \nu+\phi+N_0q(\phi+N_0q)+N_0^2q^2
 \le g+10N_0^2g^2\le2g .
$$
Here the first product uses $\phi\le N_0g$. For a larger required resampling distance choose it fixed before taking $\beta$ large, then recompute the place count. A resampling set too small for the comparison box is not covered. One cannot enlarge a set through a no-read constraint without checking the cover again. Nor can one obtain the exterior-only $q_j$ by taking a supremum just over clean $V$.

If the handoff noise is used with $N'$ required links and minimum concentration $k_{\min}=2\beta b_{\min}t_{\min}$ on the requisite clean draws, its stated price is $(2\sqrt2)^{N'}e^{-k_{\min}\epsilon/4}$. Indeed $z(t/2)/z(t)\le2^{3/2}$ by the increasing scaled integral $t^{3/2}z(t)$, using Haar density proportional to $\sqrt{y(2-y)}$ in $y=1-\operatorname{Re}g$. Condition successively on finer levels for predictable tests and apply Markov. For fixed counts and positive fixed $t_{\min}$ replace $d_*/16$ in the definition of $g$ by
$$
 \sigma=\min(d_*/16,\ b_{\min}t_{\min}\epsilon/4).
$$
Then $\beta\sigma\ge N'\log(2\sqrt2)+\log2$ suffices for $\nu\le g/2$. One still needs $\phi\le g/2$ or the corresponding combined budget. In particular the handoff's quoted $\epsilon\sim10^{-127.1}r_a^2$ cannot silently be assigned the faster exponent $d_*/16$. At $r_a\simeq3.8\cdot10^{-14}$ its secondary scale $10^{-35.3}r_a$ is about $1.9\cdot10^{-49}$, within the numerical range of (65) **if the retained bound is at that scale**. Cleanliness at $r_a$ does not imply it. The theorem does not cover $r=r_a$ at that value. The choice $|b-1|\le10^{-6}$ is within $[1/2,2]$ for an input block coefficient. It gives no license to use that coefficient as the small next chart ratio in 2727. For example the earlier sufficient chart condition $746560\alpha\le c$ would need $c\ge746560(1-10^{-6})$ even at this lower end.

On the physical schedule $g=\Theta_\delta(R^{-c_1\sigma}(\log R)^{-(51/121)c_1\sigma})$. For $2^J\asymp R$ the smallest side $N/2^J$ grows at least as a constant times $R$ since $K(m)\ge m$. Thus at fixed $r$ even this large box eventually embeds at each of those levels. This does not ensure that the prescribed free set contains it. A sum over $O(\log R)$ levels still tends to zero at fixed parameters. This is neither $e^{-\gamma R}$ nor a union bound over $R^4$ sites. If a caller uses running couplings $\kappa_j$, one must compare its required $g_j$ and $a_j/\beta$ explicitly. Nothing above proves that all physical levels have the same bare action, that the repaired kernel has the required comparison, or that $N_0,N'$ remain fixed if its geometric parameters grow.

## 4. Signed experiment and legal order

At separated centers $a_m d_\infty(z_i,z_k)\ge\delta/3$, take both heads $h=(1,k,l)=112,123$ with either sign and any allowed tuple. Define
$$
 E_h(x)=8\operatorname{Im}U_{01}(x)\cdot\operatorname{Im}
 \big(U_0(x)U_{kl}(x+\hat0)U_0(x)^{-1}-U_{kl}(x)\big),\quad
 \psi_h=E_h-P E_h(0).
$$
$P$ is the ordinary torus probability. Let $Y_i=z_i+\{0,\ldots,\lfloor R/2\rfloor\}^4$, $d=|Y_i|$, $u_i=\pm32R/c_{h_i}$, $X=d\sum_i u_i\psi_{h_i}(z_i)$ and $S=\sum_i u_i\sum_{x\in Y_i}\psi_{h_i}(x)$. Keep $X$ and the full simultaneous $S$ through every conditional integration. Both have norm at most $C_c nR^5$. Write $P^o=P$ and $b_0=\log P e^S$ in the joint test. Separately take $P^o=Q_{*,W}$ in the ball of base radius $2R+1$ with held exterior $W$, and $b_0=\log\sup_{W'} Q_{*,W'} e^S$ in the single-origin test. The subtraction in $\psi$ always uses $P$.

For an actual bit record $h$ let
$$
 L_h=\prod_{(e,a,y)\in h}\frac{1+yU_{e,a}/2}{2},\quad
 Z_t(h)=\frac{P^o[L_h e^{tS}]}{P^o L_h},\quad
 P^o_{t,h} f=\frac{P^o[L_h e^{tS}f]}{P^o[L_h e^{tS}]},\quad
 m(h)=P^o_{0,h}X .
$$
Write $p_i,q_i$ for the probabilities of the **realized** next record block under $P^o_{0,h},P^o_{1,h}$ and the channel. This notation subsumes single bits. Then $\log(q_i/p_i)=\Delta\log Z_1$ exactly. Replacing 1 by $t$ gives the same formula. In particular $P^o_{t,h}$ uses the entire old evidence, and the channel probability of a continuation $a$ is $P^o[L_h L_a e^{tS}]/P^o[L_h e^{tS}]$. If a history is already given, every ratio starts at that actual history. One may use $b_0=\log Z_1(h_{\rm in})$ when the continuation is itself normalized there. This does not pay its prefix.

Use the layers $j=1,\ldots,R$ of base radius $b_j=2R+1-j$. Every link has $s_f=\lceil\beta^2R^{12}\rceil$ independent sign queries per coordinate. Within a layer take $s=\lceil\beta^2R^8\rceil$ queries per coordinate of each interface edge before any of the remaining bits, as in (44) with $\eta=1$. The interface consists of the layer links of faces meeting the strict interior by base. Finish **all** remaining readings before going inward. The weight is $\omega_j=(R-j+1)/R$. In the early score the initial term is $m(\varnothing)+b_0-\log Z_1(\varnothing)$. Add $\omega_j(\Delta m_i-\log(q_i/p_i))$ on selected blocks. All full prefixes, also unselected pieces, stay in subsequent predictions. Using all blocks instead gives exactly $R^{-1}\sum_j[m(h_j^f)+b_0-\log Z_1(h_j^f)]$. The present comparison concerns (59) directly and does not rely on a new claim about passing from the full to the early score.

**Geometry.** Write $h_0=2b_j-1$ and $J=[-b_j+1,b_j-1]\cap\mathbb Z$. On one high side and three coordinates in $J$ take three tangential links. On one low side and three coordinates in $J$ take all four links. At one low and one high coordinate take only the inward low normal. This follows by inspecting the three bases of a plaquette meeting the strict interior. It gives $28h_0^3+12h_0^2$ edges. Take a tree on each high tangential $J^3$, attached from a low-high corner, plus one incoming low normal for each interior vertex with at least one coordinate $-b_j+1$. This uses $4h_0^3+h_0^4-(h_0-1)^4$ edges. All nonroot vertices are fresh. A previous layer can reach this layer only at a low coordinate. The outside pins miss the fresh vertices.

First read this forest. Independent Haar rotations at nonroots preserve every older likelihood, $X,S$, and the charge cut below. Given an old field, exposing rotations in tree order makes the new tree links independent Haar, independent of all these invariant data. Consequently the forest score vanishes for every history within it, even for repeated readings. The tree data are retained. There are still $20h_0^3+18h_0^2-4h_0+1$ early nonforest edges per box and layer, or $600R^4+168R^3-72R^2-5R$ per box after summation.

**Choice of high-side tree.** In one high grid use coordinates $(a,b,c)$ numbered $0,\ldots,h_0-1$. Take a connected backbone of all even-$c$ planes and their joins at $(a,b)=(0,0)$, with a spanning tree rooted at the low corner entry. In odd planes use $a\ge1$ and pairs of rows $b=2i,2i+1$. On $c=1\bmod4$ pack vertex-disjoint rectangles of length
$$
 L=\lceil10^5(1+12\beta)\log R\rceil
$$
along $a$ and width one along $b$ using consecutive blocks of $L+1$ vertices. On $c=3\bmod4$ pack unit squares using blocks of two vertices. Remove one end rung from each perimeter, attach the resulting tree by one link at a corner to the preceding even plane and attach leftover vertices individually to that plane. All these edges are tangential members of the interface. The removed rungs are actual nonforest readings. A root path to another designated rectangle never enters this pendant subtree. The other high grids can use arbitrary spanning trees.

After the forest, read the early blocks of long rungs, then short rungs, then other nonforest edges. Complete each early edge block before the next. This is one deterministic permutation for all signs. The long and short counts are respectively $\Theta(nR^4/L)$ and $M_s=\Theta(nR^4)$ on the physical schedule since $L=o(R)$. The sum $W_s$ of the short weights also satisfies $W_s=\Theta(nR^4)$ by using the first half of the layers. These counts follow by multiplying the plane, row-pair and block counts in the construction. Each short square is a different action plaquette, and each of its four links has its own early bits by its completion.

## 5. A uniform signed estimate on actual long closures

First omit the hard cut. At the start of any long rung, represent the gauge average by the raw field and independent Haar tree links as above. Conditioning on the noisy forest reweights just these tree links. Solving for the vertex rotations along the tree expresses the transformed rung by tree link factors and the raw perimeter product, conjugated through the path to the attachment. The latter path is common up to the branch point, so the raw perimeter is read **once**. In particular a whole long side occurs once and no edge of that side enters a previous designated rung. A convenient choice is to attach at an endpoint of the deleted rung. This proves the required noninterference even though the actual tree readings are noisy.

Freeze the tree variables and raw complement of that long side, before the first bit of the rung. Earlier layers, previously read rungs and the sources miss its raw edges. The $L$ collinear links share no action plaquette in pairs. The conditional factors are therefore independent $f(g)\propto e^{v\cdot g}$ with $|v|\le12\beta$ by the six Wilson faces. This argument permits any values of the incoming records following the specified order, all $t\in[0,1]$, the original exterior or any permitted fixed $W$. It needs the absence of other evidence on those private raw links.

For completeness put $K=1+12\beta$. Integration by parts on a unit invariant rotation gives $\int f(D\log f)^2=-\int fD^2\log f\le K$. The total variation from a translate at distance $a$ is at most $a\sqrt K/2$. Let $T=\int f(g)U_g\,dg$ in the regular representation. For mean-zero $w$ put $D_0=\|w\|_2^2-\|Tw\|_2^2=\int f\|U_gw-Tw\|_2^2$. If $|v|_{\rm geo}\le K^{-1/2}$, the overlap of $f(g)$ with $f(gv)$ is at least $1/2$. Integrating the squared triangle inequality around $Tw$ against the minimum yields $\|w-U_vw\|^2\le8D_0$. Split any rotation into at most $5\sqrt K$ steps and average over Haar. Then $2\|w\|^2\le200KD_0$, hence $\|Tw\|\le e^{-1/(200K)}\|w\|$. The density maximum is at most $C K^{3/2}$ using a cap of radius $K^{-1/2}$ at its maximum, where the log falls by at most $1/2$. Cauchy using the first and last factors in $L^2$ and the middle contractions bounds the perimeter density error from one by
$$
 \varepsilon=C K^{3/2}e^{-(L-2)/(200K)}=O(R^{-490}). \tag{72}
$$
Inversions and fixed factors preserve the estimates.

For any prefix of the current rung, integrate its exact product likelihood against this density. The answer lies between $1\pm\varepsilon$ times the fresh Haar channel probability, uniformly in the frozen variables. This holds even if the prefix is extremely unlikely. Since $X$ misses the raw side, its change at that prefix from the rung start is at most $2\|X\|_\infty\varepsilon/(1-\varepsilon)$. The log likelihood ratio change has magnitude at most $\log[(1+\varepsilon)/(1-\varepsilon)]$. For starts partway through that rung take differences of these prefix bounds. Thus the entire long contribution to the selected score costs at most $C_c n^2 R^9\varepsilon=o(1)$ uniformly for fixed tuples. This pays $\Theta(n R^4/(\beta\log R))$ nonforest edge blocks, including their original centered responses. Their bits remain in the entropy and the posterior of every subsequent step.

## 6. An obstruction on the short closures

Write $h_i$ here for the probability of the realized short-rung bit block if that one edge had a fresh Haar value shared by all its bits. It is a comparison density only. At the start of a short rung, conditioning on all other actual field values gives the six-staple law, since the rung itself has not been directly observed. Thus for the uncut laws
$$
 e^{-24\beta}\le p_i/h_i,\ q_i/h_i\le C(1+12\beta)^{3/2}. \tag{73}
$$
Both bounds apply to both ratios. They follow by mixing the one-link bounds, without any independence between successive rungs.

On one ordinary record event, uniformly over signs, one has
$$
 \begin{aligned}
 \sum_{\rm short}\omega_i\log(p_i/h_i)
 &=\tfrac32 W_s\log\beta+O(M_s),\\
 \sum_{\rm short}\omega_i\log(q_i/h_i)
 &=\tfrac32 W_s\log\beta+O(M_s). \tag{74}
 \end{aligned}
$$
The event can have complement at most $C_{n,\delta}e^{-A R^3\log R}$ for **any fixed** $A$ at sufficiently large $R$. It can be shared by all outer assignments in the local test. Here is a proof that retains the likelihood projections.

Estimate each of the four links by twice its coordinatewise mean of the early signs, projected radially to the unit sphere with any fixed tie rule. Each projected error is at most twice the unprojected error. Hoeffding gives probability at most $8e^{-s u^2/128}$ of error above $u$. Let $\widehat D_i$ be the squared chord of the estimated square. Under $h_i$ the other three estimates are fixed. Except with probability $8e^{-s/(128\beta)}$ the estimated closing link is within $\beta^{-1/2}$ of a Haar link. Since $(x-y)_+^2\ge x^2/2-y^2$, Haar cap integration gives
$$
 E_{h_i}e^{-\beta\widehat D_i}\le e\,z(\beta/2)+8e^{-s/(128\beta)}\le C\beta^{-3/2}.
$$
Here $z(t)\le C(1+t)^{-3/2}$ follows by integrating the sphere density at the identity. Under the global ordinary experiment, with failure at most $e^{-cM_s}+32 M_s e^{-s/(128\beta)}$,
$$
 \beta\sum_{\rm short}\omega_i\widehat D_i\le C M_s .
$$
Indeed on the empirical event $\widehat D_i\le2D_i+32/\beta$. The true plaquettes are distinct, so 1690 bounds $P e^{(\beta/48)\sum D_i}$ by $e^{C_* M_s/6}$ for $C_*=8+6\log50$, $4\mid N$, $\beta\le N$. Markov at $48(C_*/6+1)M_s/\beta$ suffices.

Use the global ordinary predictions $p_i^G$ first. The product over short blocks of
$$
 \left[\frac{h_i}{p_i^G}
 \exp\{-\beta\widehat D_i+\tfrac32\log\beta-\log C\}\right]^{\omega_i}
$$
has ordinary expectation at most one by conditional expectation and concavity. The probabilities here are of entire bit strings. The tower includes all intervening records. Markov at $e^{A R^3\log R}$ gives the first lower bound for $p_i^G$ since $R^3\log R=o(M_s)$. The upper bound is (73).

To transfer the lower bound let $q_i^*$ denote any one of the actual tilted or exterior predictions, including exterior ordinary. On the **whole** tree put $r_i=q_i^*/p_i^G$. The full product is at least $e^{-C n\beta R^3}$ pathwise. For the tilt, fix the outside of the radius-$R$ inner balls. Only $6[(2R+3)^4-(2R-1)^4]$ crossing faces per box can change the interior density between exteriors, each at log cost $4\beta$, doubled by normalization. The positive interior tilt integral has the same ratio bound after mixing, since all observations are outside. To compare an outer kernel to the global one, apply the same surface argument at $2R+1$ to the record likelihood and mix over the true exterior. The estimates compose, including at $t=0$. Meanwhile $\prod r_i^{1-\theta_i}$ has ordinary expectation at most one, where $\theta_i=\omega_i$ on the short blocks and zero otherwise. Thus outside probability $e^{-A R^3\log R}$,
$$
 \sum_{\rm short}\omega_i\log r_i
 \ge -C n\beta R^3-A R^3\log R .
$$
This proves the second lower bound without changing the sampling law. In fact the upper tail of $\sum\theta_i\log r_i$ obeys the same Markov bound from $\prod r_i^{\theta_i}$.

For the exterior supremum, only $O(R^3)$ exterior links entering boundary faces matter. Use a maximum-metric $R^{-20}$ net of cardinality $\exp(O(R^3\log R))$. Changing such data by distance $\rho$ changes every prefix log mass by at most $C\beta R^3\rho$, by comparing normalized positive integrals. The sum on short blocks costs at most twice this per block. The interpolation $t$ can also be netted at spacing $R^{-20}$ with prefix Lipschitz constant $2\|S\|_\infty$. Increase $A$ before taking the union and include all signs. This proves (74) on one event. Its failure cost can also be made negligible under each held start by the outer surface bound. No such density transfer is asserted for an arbitrary exceptional set of merely $e^{-\gamma R}$ probability.

**Consequence for (59).** In a method replacing only the short $q_i$ by independent fresh-Haar predictions, keeping every actual ordinary prediction, every other tilted prediction and the exact site increments, the value at terminal density one already diverges. The selected site increments have zero ordinary expectation. Every other selected log contribution has nonnegative ordinary mean by relative entropy. By (73)–(74) the new short contribution is at least $\frac32 W_s\log\beta-O(M_s)$ in mean. This is order $n R^4\log\log R$ at any fixed positive rate. Polynomial ceilings on the score make any allowed ordinary deletion negligible for this mean, and restricted Jensen gives divergence of the corresponding exponential. More generally let a proposed prediction at each such observed block have density at most $C\beta^\eta$ relative to $h_i$, for a fixed $\eta<3/2$, at every actual parent. This includes a noisy prediction from any such bounded density on the link, by positivity of the channel. On every path the modified score is at least the Haar-substituted score minus $W_s(\eta\log\beta+\log C)$. Apply restricted Jensen to that polynomially bounded lower surrogate. The loss is at least
$$
  (3/2-\eta)W_s\log\beta-O(M_s)
$$
even if the proposed prediction itself is extremely small on some other records. This rules out a whole class of comparisons with insufficient concentration in the true conditional link frame. The same leading obstruction hits a bound that pays the two log comparisons separately in absolute value. It persists for the single-origin supremum by integrating over the actual outer marginal, with the initial log slack nonnegative and the initial centered mean averaging to zero. The cut transfer below has negligible cost.

For the actual signed increments the short contribution is instead
$$
 \omega_i\left[\Delta m_i+\log(p_i/h_i)-\log(q_i/h_i)\right]. \tag{75}
$$
The two leading terms in (74) cancel. Even their $O(M_s)$ error is too big. For the joint uncut log difference alone the product argument gives an upper bound $C n\beta R^3+A R$ outside probability $e^{-AR}$ for a fixed sign, with the reverse tail bounded by $AR$. This does not control its cancellation against the site part in a tilted exponential. This obstructs **separate** charging. It leaves the true (59) undecided.

## 7. Hard cut, trials and boundary terms

Use the actual lower and upper cuts. For $k=\lfloor R/8\rfloor$, $v=6k^4$, take all translates of $\{0,\ldots,k\}^4$ contained in each base annulus $R+1$ through $2R-1$. The charge $D_C$ sums six deficits at each base of the smaller $k^4$ cube. The lower threshold is $T=48(C_*/6+4)v/\beta$, the upper $2T$. Write $G^-,G^+$ for passing every corresponding test. By 1690 the ordinary probability of each lower failure is at most $e^{-4v}$.

At a fixed history and fixed outside of a cube all its internal bit likelihoods are the same across exterior choices. The source misses the cube. Normalized densities for the inside differ by factors at most $e^{a_c}$ with
$$
 a_c=48\beta[(k+3)^4-(k-1)^4]=o(v)
$$
because at most six faces per base in the displayed shell cross the boundary, each costing $4\beta$ and normalization doubling this. Integrate outside this comparison. In the global ordinary record filtration the conditional expected count of lower failures is a nonnegative martingale. Stopping at $e^{-v-a_c}$ leaves ordinary exceptional mass at most $n(4R+1)^4 e^{-3v+a_c}$. Off that set every visited prefix has total lower failure probability at most $e^{-v}$ simultaneously for all signs, $t$, and exterior values at the same local observations. The optional exact base layer at $2R+1$ is outside the cubes, so the same bound holds if additionally fixed for event selection. It is never inserted into $m,Z_t$. A single further binary child has bound $4e^{-v}$ since every branch has probability at least $1/4$.

For $C_+=G^+$, restriction multiplies $Z_t(h)$ by $P^o_{t,h}(C_+)/P^o_{0,h}(C_+)$. The change of the normalized prefix log ratio is
$$
 \log\frac{P^o_{t,h}(C_+)P^o(C_+)}
               {P^o_{0,h}(C_+)P^o_{t,\varnothing}(C_+)}. \tag{76}
$$
The exterior supremum of log integrals changes at most by the uniform bound on their changes, without identifying the maximizing exteriors. Site errors are at most $\operatorname{osc}X\,e^{-v}$. The sampling density of the record changes by $P^o_{0,h}(C_+)/P^o(C_+)$. Every block sum used above therefore changes by a polynomial times $e^{-v}$ on this event. On its complement all bit likelihoods are between $1/4$ and $3/4$ conditionally, so even bit-by-bit ranges are polynomial for purposes of the capped-density test. This transfer is an ordinary high-probability result. In particular (72) has not been proved conditionally on an arbitrary history under the cut.

### Differentiating a moving trial

Here is a way to retain the boundary flux even if auxiliary links have already been read. Fix a bounded number $m_0$ of trial shell links with values $z$, missing the source and site. Use the uncut normalized conditional law $\nu_z$ on all remaining links at a visited prefix, under any one of the tilts above. Direct likelihoods on the pinned links cancel in this law. For any two pins, the remaining densities compare by $e^{48m_0\beta}$ by six incident faces per link and normalization. A charge changes by at most $24m_0$. For large $R$ an upper failure at a trial therefore has probability $\le e^{48m_0\beta-v}$ by comparison with the pretrial law on the common event.

In each cube choose two other unpinned outgoing edges $x,y$ of one interior plaquette in different directions at the same base. Their shared action face is unique. Conditional on the remaining variables the cube charge has the form
$$
 c-2(x\cdot O y+a\cdot x+b\cdot y)
$$
for orthogonal $O$ and fixed other coefficients. Neither link enters $S$. The conditional pair density relative to product Haar is bounded by $C(1+\beta+s_f)^6$, by separate log Lipschitz bounds $C(\beta+s_f)$ on Wilson and direct likelihood terms and denominator caps in dimension six. Under Haar the band of half-width $\iota$ about $2T$ has probability at most $C\iota$. At fixed $y$ the scalar projection density gives $2\iota/(\pi |O y+a|)$ and the reciprocal integrates uniformly. Indeed if $|a|\notin[1/2,2]$ it is bounded, and otherwise $|O y+a|^2=(1-|a|)^2+|a||O y+a/|a||^2$ and the inverse chord is integrable.

Crucially, if the band is attainable at any $x,y$ for given remaining variables, then $D_C>T$ for **all** values of those two links and the $m_0$ pins, since $T>24(m_0+2)+1$ eventually for $\iota\le1$. Comparison to the pretrial law on the remaining variables now gives
$$
 \nu_z\{|D_C-2T|\le\iota\}
 \le C\iota(1+\beta+s_f)^6 e^{48m_0\beta-v}. \tag{77}
$$
The factor $\iota$ and the rare mass are multiplied. A minimum of two unrelated bounds would give no such derivative estimate.

Let $J_z$ be the product of all passing indicators. In a unit rotation of one trial link let $L$ denote the unnormalized log derivative on the remaining variables, dropping constant direct factors. Then $|L|\le12\beta$. For bounded smooth trial observables $f$, write $M_z=\nu_z(fJ_z)/\nu_z J_z$. At a fixed trial,
$$
 \partial M_z=
 \frac{\nu_z[J_z(\partial f+(f-M_z)L)]}{\nu_zJ_z}
 -\frac{1}{\nu_z J_z}\sum_C
 \nu_z\!\left[(f-M_z)\,\delta(D_C-2T)\,\partial D_C
                    \prod_{D\ne C}1_{D_D\le2T}\right]. \tag{78}
$$
Here the delta denotes density in the charge variable with the indicated test inserted. In particular $\partial\log\nu_z J_z$ has the covariance term $\nu_z[J_z(L-\nu_z L)]/\nu_z J_z$ and the same negative flux with test one. For the log normalizer ratio one subtracts the expression at zero tilt from that at $t$ and includes the uncut derivatives. No derivative of the supremum in $b_0$ is needed.

For clarity, the flux formula follows pointwise for these finite cubes. Telescope the difference of the indicators one cube at a time. For the active cube use the polar coordinate of $x$ along $O y+a$ evaluated at the starting trial. Its charge is affine in this coordinate with slope $-2|O y+a|$. The coefficient vanishes on a Haar-null set of $y$. The moving difference is supported in a band of width $O(|\Delta z|)$, since $|\partial D_C|\le12$. Away from polar endpoints, rescale the coordinate difference from the boundary by $|\Delta z|$ and use continuity of the smooth factors. Integration of the limiting step difference gives the signed derivative with the reciprocal slope. At an endpoint the sphere projection density vanishes and the limit is zero. A dominating integral is supplied by the reciprocal bound above times a finite density maximum at fixed schedule.

Other cube boundaries have zero mass in this polar slice. For a distinct translated cube choose an axis in which its base interval protrudes beyond the active one. On an exclusive slab of that other cube take an unpinned link normal to the slab and its parallel neighbor in a tangential direction, away from any trial pins. Neither can occur in an active charge face, because a normal link can occur only at the same normal base coordinate. There are arbitrarily many choices for large $k$. The second charge is affine in the first link with coefficient containing an isometry of the second from their unique shared face. Conditional on the rest this coefficient is nonzero almost everywhere in the second link. Both links remain absolutely continuous on the first polar slice since they miss the active charge. Thus the second equality has measure zero. Disjoint boxes are easier by the same argument. This justifies both the telescoping limit and the product of the other indicators in (78). The argument requires free smoothing links, available here because the records are noisy. It need not apply to a set of exact pins filling the cube.

By (77), $|\partial D_C|\le12$ and the bound on $\nu_z(1-J_z)$, for $f=X$ the difference from the corresponding uncut derivative is at most
$$
 C\,\operatorname{osc}X\,[\beta+n(4R+1)^4(1+\beta+s_f)^6]\,
 \frac{e^{48m_0\beta-v}}{1-e^{48m_0\beta-v}} .
$$
If the unnormalized density of the trial values themselves is needed, multiply back their direct likelihoods and include their direct log derivatives. They cancel in the conditional law used in (78). For log restriction derivatives omit $\operatorname{osc}X$ and double for differences. Thus the cost is $\exp[-\Omega(R^4)]$ on the stated common records. This uses a fixed number of trial substitutions. A large simultaneous deformation or a different cut needs its own band estimate.

## 8. What remains in the fixed-rate inequality

Let $\mathcal I$ comprise the early nonforest blocks **other than** the designated long closures. In particular all the short closures remain in $\mathcal I$. For a full terminal record density $H$ under the global ordinary channel, write $\mathsf R_i$ for the conditional distribution of block $i$ at its actual parent under this reweighting. Use $\mathsf P_i,\mathsf Q_i$ for the actual ordinary and simultaneously tilted predictive distributions, with masses $p_i,q_i$. At parents of zero $H$-mass the corresponding integrals are zero. At $P^o=P$ the initial term is zero by ordinary centering. The remaining joint inequality for fixed $\lambda>0$ is
$$
 \boxed{
 \sup_{0\le H\le e^{\kappa R},\ E_0H=1}
 \left[
 \lambda E_H\sum_{i\in\mathcal I}\omega_i
       \left(\Delta m_i-\log(q_i/p_i)\right)
 -\sum_{i\ {\rm all}} E_H D_{\rm KL}(\mathsf R_i\Vert\mathsf P_i)
 \right]\le C n .} \tag{79}
$$
This differs from (59) by $o(1)$ in value for fixed tuples in the uncut experiment. Block grouping is exact by telescoping and the entropy chain rule, since selection and weight are constant within each block. At bit resolution write $p,q,r$ for the three plus probabilities in ordinary, tilted and $H$ order. Then the conditional summand before the weight is
$$
 D_{\rm KL}(p\Vert q)+
 \left(\frac{\operatorname{Cov}_{P^o_{0,h}}(X,U_{e,a})}{4p(1-p)}
 -\operatorname{logit}q+\operatorname{logit}p\right)(r-p).
$$
This follows by binary regression and subtracting the two log likelihoods. It includes the signed correlation and every normalizer. Here $r$ refers to the reweighted prediction. Each sign and tuple may have its own maximizing $H$. The query order is common. No spatial or interpolation cross term is dropped. For example, with $g$ the queried coordinate,
$$
 \partial_t P^o_{t,h}g=\sum_b u_b\sum_{y\in Y_b}\operatorname{Cov}_{P^o_{t,h}}(g,\psi_{h_b}(y)),
 \qquad
 \partial_t^2\log Z_t(h)=
 \sum_{a,b}u_au_b\!\!\sum_{x\in Y_a,\,y\in Y_b}
 \operatorname{Cov}_{P^o_{t,h}}(\psi_{h_a}(x),\psi_{h_b}(y)).
$$
These follow by differentiating the same numerator and denominator. In particular a diagonal or a single-source interpolation would need an additional estimate. For the fixed cut use (76) and the common-event comparison, or work throughout with the cut starting law and its own entropy. Under any capped ordinary $H$ the exceptional probability cost is at most $e^{\kappa R}$ times the ordinary cost, harmless for (74) and (77). This fact by itself does not identify entropies for different starting measures.

For the separate single-origin version add $m(\varnothing)+b_0-\log P^o e^S$ to the selected score. One needs a **single** local event with deletion measured under the ordinary law, on which the restricted exponential has bounded integral under every $Q_{*,W}$ and its channel. The auxiliary exact base layer is allowed for selecting this event only. Optimizing capped densities and deleting separately for each $W$ would change this requirement.

In the joint case, for score $U$ in (79), the bracket equals $E_H(\lambda U-\log H)$. If (79) holds, choose $H=\min(e^{\kappa R},e^{\lambda U}/z)$ of mean one. Existence follows by continuity, and $\lambda U-\log H\ge\log z$ gives $z\le e^{Cn}$. Discard the saturated set of mass at most $e^{-\kappa R}$. Intersect the resulting events over signs, with $\kappa>\gamma$ for a desired deletion exponent $\gamma$. Conversely, a common restricted integral at exponent $\gamma>\kappa$ bounds the bracket by $Cn+O(1)$ using the entropy inequality on the good part and a polynomial score ceiling times $O(e^{-(\gamma-\kappa)R})$ on its complement, with binary entropy cost at most $\log 2$. The polynomial ceiling follows by telescoping the contiguous selected parts of each layer and bounding the ranges of $m,\log Z$. This explains precisely why a rare incoming history is not a license to restart the experiment with a new common event. A record event of probability $e^{-432\beta-O(\log\beta)}$ still exceeds the deletion scale and can be tested with its normalized indicator in (79). Its allowable signed conditional mean is only $(Cn+432\beta+O(\log\beta))/\lambda$ at that probability. A rough pinned plaquette does not measure this mean.

### Rates that can be proved without (79)

Here is a direct check, also giving a uniform vanishing rate for the single-origin test. Use the uncut laws first. For full or early endpoints the log ratio to the starting integral is bounded by $C n\beta R^3$ by the interior surface comparison of §6. The same comparison handles $b_0$ in the exterior case. The sum of the late log contributions is at most $C n\beta R^4$. Conditional on the interface at a fixed layer, previously observed exterior factors cancel. The inside ordinary site prediction $M_j$ is then a sum over boxes. Its separate chord Lipschitz constants are at most $C_c\beta R^5$ by differentiation of the normalized inside integral in one link, using the six faces and the range of the site term of its box. The early and completed site values are the corresponding posterior means of $M_j$.

For a self-contained estimate call an early record regular when all vectors of twice the empirical sign means are within $1/256$ of the sphere. Hoeffding and a union bound give failure $\le CnR^4 e^{-c s}$ under each fresh start. Against Haar let $\pi$ be the product of the normalized direct early likelihoods on the interface. For each regular one the negative log per round has gradient entries $(x_a-w_a)/(4-x_a^2)$ on the ball for empirical vector $w$, and Hessian between $1/9$ and $1$ from the two sign logs. At a nearest spherical point the gradient norm is at most $1/(3\cdot256)$. Strong convexity places any sphere minimum within $6/256$ of it. There the gradient is radial of norm below $1/32$. Taylor gives rise between $|x-x_*|^2/32$ and $|x-x_*|^2$ from the minimum $x_*$. Haar cap integration yields $\pi_e e^{s|x-x_*|^2/64}\le C$. For a function with separate chord constants $L_e$, symmetrize in one link by an independent copy. The symmetric difference has bounded exponential of its square divided by $256 L_e^2/s$. Expand in even powers using $(2k)!\ge(k!)^2$ and use Jensen against the copy. Iterating conditional means on the product gives
$$
 \log\pi e^{t(f-\pi f)}\le t^2 v(f),\qquad v(f)=C\sum L_e^2/s .
$$
The actual posterior relative to $\pi$ is proportional to $e^W$ with separate constants $12\beta$ for $W$ by comparing integrands before integrating all other readings. Cauchy and Jensen bound the centered log moment under the posterior by $C(v(W)+t^2v(f))$. Indeed its entropy relative to $\pi$ is at most $4v(W)$ by the log partition at 1 and 2, so the mean shift is at most $4\sqrt{v(f)v(W)}$ by the entropy inequality. Thus $v(W)\le C nR^{-5}$ and $v(M_j)\le C_c nR^5$.

Conditionally at each regular early entrance, Jensen gives this same centered bound for the late site increment since completion projects $M_j$ again. At irregular entrances replace that increment by zero for this estimate only. Iterating through the full histories gives the two-sided tail
$$
 P^o\left(\left|\sum_j\omega_j(m_j^f-m_j^s)\right|>n\beta R^4,\
        \text{all entrances regular}\right)\le 2 e^{-c_c n\beta^2 R^2}
$$
eventually, by optimizing the sum of $R$ proxies. All constants are uniform over held outer values. The late logs and this site error cost $O_c(n\beta R^4)$ on the good event. The deterministic $O_c(nR^6)$ ceiling for the early score suffices on the complement at both rates below, since the scaled ceiling is at most $O_c(n\beta R)$.

For the global law $|E_h|\le8D_{01}+4D_{kl}+4D_{kl}^{\rm shifted}$ by the square inequality. Apply 1690 to at most $3n$ distinct faces and Jensen for centering. Then
$P\exp[(\beta/384)\sum_i|\psi_{h_i}(z_i)|]\le e^{C_*n}$.
Conditional Jensen for each full endpoint, followed by Jensen over layers, bounds the exponential of the absolute full score at
$$
 \lambda_R=\frac{\beta}{384d\max_i|u_i|}
  =\frac{\min_i c_{h_i}}{768}\frac{\beta}{R^5}(1+O(R^{-1})).
$$
The full log cost at this rate is $o(n)$. The late shift costs $O_c(n\beta^2/R)$ and the long closures cost $o(1)$. Thus (79) holds at this **vanishing** rate with $C_*+O(1)$ in place of $C$, even by the unrestricted entropy inequality. For every single-origin exterior, the full score is deterministically $O_c(R^5+\beta R^3)$. The same late calculation gives a uniform exponential bound at $R^{-5}$ for the early score including the initial term. It does not require a Wilson moment theorem under arbitrary exterior data. The cut transfers at these rates by (76) and the polynomial ceiling since $v\asymp R^4$. For the **uncut** continuation there is an additional all-history statement. Restart at any actual prefix, keep the rest of its layer in the experiment, and use the actual conditional start in each ratio. The remaining selected blocks in that layer form at most one interval in this order, so their site cost is at most $2\|X\|_\infty$ and the log cost at most $2\|S\|_\infty$. For the wholly fresh later layers the preceding proof of regularity and the conditional late estimates works under this incoming law. The corresponding sum with all future increments kept telescopes by decreasing weights to a combination of endpoint values with total absolute coefficients at most two. These values have the same deterministic ranges regardless of the history. The same exponential bound at $R^{-5}$ therefore holds for the remaining selected score, with at most $e^{C_c n}$ cost, including any of the specified initial terms. This argument gives neither the extra factor $\beta$ from the ordinary field moment nor the cut transfer at an arbitrary prescribed history. These rates go to zero. The allowed fixed-rate tests remain stronger.

## 9. Verification boundary

The archive contains the finite replay and its integer totals, the standalone Lean file, its audit and a patch. The Lean declarations in namespace Aperanton.FixedThreshold4D are response (the two scalar margins), iterate (collar iteration), collar (one growth implication), retained_reset (a division inequality), recursion_budget (the numerical implication also present at 2912), haar_obstruction (elementary weighted algebra), signed_transfer (the log identity in (75)), projected_word (normalized finite predictive shift under a relative likelihood bound), and corrected_gain (finite adjoint cancellation for the coarse correction in (67)). AuditGeometry.py independently enumerates the 768 directed word choices and 96 oriented faces, checks selected grid constructions and replays the scalar margins. The finite grid checks illustrate the combinatorial proof and are not a simulation of the physical schedule. AuditLean.py builds in a temporary directory, probes axioms directly and after reimport, and checks a falsified version of each declaration for an error in its own proof. These declarations do not formalize the stencil, its interpretation, the geometric moves, the posterior estimates, the hard boundary calculation or the fixed-rate result. No full III build is claimed.

The two unpaid inputs are the signed work probability in (71) for the true level weights with the actual compatible geometry and thresholds, and (79) at fixed positive rate together with its separate common-exterior version. The other hypotheses of the rough-place induction remain independent requirements. No tower anisotropy, invariant sharpness interval for LevelBounds, or continuum gap follows here.
