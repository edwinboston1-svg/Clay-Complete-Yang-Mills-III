# Weighted removal of nearly aligned plaquettes in two Wilson spectra

27 December 2026. III/master, Integrated Ring. Paper proof. I bound the mass of the full low spectral subspace on the exceptional walls, including tests depending on the wall itself. I treat the Wilson band Laplacian and the Gaussian-section redraw generator separately. A covariant estimate for imaginary quaternion fields follows. This does not bound the surviving gauge-invariant scalar response.

## 1. Wilson band with the true conditional normalization

Use [Simultaneous layer fluctuations](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md#L9) at `c3d716b689b996501f038a4b69cd61ae1d3431f2`, denoted by L. In L §§1–3 at the fixed prefix and trial one integrates undisclosed links, normalizes $p=w/a$ and $q=w e^S/b$ separately, then uses $\mu=(p+q)/2$ and its whole band marginal $\mu_I$. In particular the incoming and outgoing partitions are already included. Write $H_I$ for the nonnegative weighted Laplacian of [L (7)–(8)](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md#L102) with round metrics of radius one. In this section all expectations and norms refer to this marginal. The proof works equally for a normalized ordinary law, either sign of the actual simultaneous interpolation, or the mixed laws of [G §1](InformationAcrossGaussianSectionsOfTheWilsonContactRing4D.md#L5) on a free intermediate band. Here G is at `430571dc15`. It is not necessary to identify the auxiliary mixture with any of the interpolations.

Require that the pairs of squares below and all faces incident to their selected pivot links are in the free band or have the remaining arguments fixed. Specifically, each selected link has, given the rest of the band, the normalized six-face Wilson row with log weight $b\cdot u$ in its frame, $|b|\le12\beta$. The full convention is $2\beta\operatorname{Re} U_p$, $\beta\ge1$. This conditional assertion follows by factoring the six faces before outer integration when the pivot lies in an intermediate layer and the adjacent layers are retained. Every other factor, including the two separate trial normalizers, is constant in the pivot. This is the case on the free intermediate layers of L with the stated pin geometry. No appeal to this rule is made for a link directly observed, in a source, reading the survival mask, or at a band end with unintegrated dependence on an omitted neighbor. When the outer observations are represented just by links based at radii at least $R+1$, they miss the band used in G. I do not infer that representation for arbitrary auxiliary observations.

Take $m$ pairs on an intermediate tangent wall, each of two elementary squares based at one vertex. Pairs have disjoint links, and each square has a pivot outside the other square. Squares in a pair can share an edge as in [L §7](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md#L269). Put
$$
 r_0=\frac1{32\sqrt{1+12\beta}},\qquad
 d(a,b)=\frac{|a\times b|}{\max(|a|,|b|)}
$$
with value zero at the zero pair. Here $a,b$ are the two imaginary holonomy parts, reusing the letters locally. $d$ is the smaller of the two transverse lengths when the axes are defined. Call a pair bad if $d\le r_0$. Let $B$ be the event that at least half of the pairs are bad. This includes L's failure and the equality case. Define
$$
 L_0=10^6\sqrt\beta,\quad N=\lfloor m/(20 L_0)\rfloor,\qquad
 P=\mathbf 1_{[0,\Lambda]}(H_I),\qquad \Lambda\le m/(400\pi^2).
$$
Then for any $f=P f$,
$$
 \|1_B f\|_2^2\le 2^{-N}\|f\|_2^2,\qquad
 E[1_B|\nabla f|^2]\le 4m\,2^{-N}\|f\|_2^2.                              \tag{1}
$$
This includes arbitrary linear combinations and the constant space. No boundedness or separation of the test from the bad set is assumed. In L notation, for $k\ge1$ intermediate layers one needs $\Lambda=7/c_k=1512\beta/[k(k+1)]$. This fits eventually even at $k=1$ with $m=P_s$ of L §7, since $P_s$ has order $R^3$ while $\beta$ has order $\log R$. The bound also fits smaller tiles as below.

### Proof

For a unit quaternion under the normalized row, and any two-plane, the probability of distance at most $r\le1/4$ from the plane is at most $128(1+|b|) r^2$. This is [L (16)](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md#L260). The perpendicular projection of Haar is uniform on the disk. At a fixed projected point of norm at most $1/4$, the remaining circular average of the weight is at most $4 e^{|b|}/\sqrt{1+|b|}$. Indeed if the axial direction projects onto the remaining plane in length at least $1/2$, the circular exponent has amplitude at least $|b|/4$ and integration of $1-\cos u\ge 2u^2/\pi^2$ gives this bound after including the projected exponent. Otherwise use $e^{3|b|/4}$. The denominator is at least $e^{|b|}/(32(1+|b|)^{3/2})$ by a polar cap of angular radius $(1+|b|)^{-1/2}$. Left and right products and inversion of the link preserve the estimate.

For each pair take a function equal to one on $d\le r_0$, zero on $d\ge9r_0/8$ and linear between. Let $S_0$ be the sum of these functions. Each support is covered by two tube events at radius $9r_0/8$, one in each pivot with the other holonomy fixed. The plane is spanned by the real axis and the imaginary direction of the other word, with a fixed fallback for the zero axis. When one vector is zero the tube for that zero vector suffices. Conditional probability of each tube is at most $81/512$.

For any function $g$ in the form domain subtract its conditional row mean, and apply $(u+v)^2\le(5/4)u^2+5v^2$ with the mean first. Conditional Jensen on the mean and the row Poincaré inequality with constant $\pi^2$ from [the function-size paper §3](FromAngularDerivativesToFunctionSizeOnWilsonContactLayers4D.md#L59) give
$$
 E[S_0 g^2]\le (405/1024)m\|g\|^2+5\pi^2 E|\nabla g|^2.
$$
The pivot derivatives sum with no multiplicity. Therefore functions supported on $S_0\ge .45m$ have energy at least $m\|g\|^2/(100\pi^2)$.

The function $d$ is 3-Lipschitz for the maximum of the two input changes. To see it, compare the two cross products with the larger denominator first. Their difference costs at most twice that denominator times the maximum change, and changing the reciprocal costs at most one further change. The zero case follows by continuity. Each pivot or other edge varies each word it enters at unit speed, even for a shared edge. Hence in the product metric
$$
 |\nabla S_0|^2\le 8m(24/r_0)^2\le 6.2\cdot10^7\beta m
$$
almost everywhere. Lipschitz multipliers can be used in the Sobolev form by approximation or the weak product rule.

Put $a(h)=\|1_{\{S_0\ge h\}}P\|_{2\to2}$. Start at $h=.45m$. Let $\chi$ increase linearly from zero at $h$ to one at $h+L_0$, as a function of $S_0$, constant outside. For $f=P f$ of norm one, the exact identity is
$$
 E|\nabla(\chi f)|^2
   =\langle\chi^2 f,H_I f\rangle+E[f^2|\nabla\chi|^2]
   \le(\Lambda+6.2\cdot10^7\beta m/L_0^2)a(h)^2 .
$$
Indeed $H_I f$ is in the same spectral space and has norm at most $\Lambda$. This is what permits iteration for the **operator norm**, without any eigenvalue count. The lower bound on supported functions gives $a(h+L_0)^2\le a(h)^2/2$. Iterate $N$ times. On $B$, $S_0\ge m/2$. For the gradient use the last step, on whose plateau $\nabla(\chi f)=\nabla f$ almost everywhere, and use the global energy bound if $N=0$. This proves (1).

For one wall the cost of multiplication by its bad indicator **after** $P$ is at most $2^{-N/2}$. For a finite list of wall tests one may sum the squared bounds for the union if the inputs are the same. An insertion $T1_B P U$ between contractions has norm bounded by $2^{-N/2}$, so a telescoping sum of such removals is legitimate. A coefficient extraction with other operator norms must still include those norms. In particular (1) does not move $P$ across an intervening multiplication, nor does [L (24)](SimultaneousLayerFluctuationsInThePinnedWilsonReturns4D.md#L340) say the full singular vector is in the range of $P$.

## 2. The Gaussian section with its own redraw spectrum

Now use [G (3)–(7)](InformationAcrossGaussianSectionsOfTheWilsonContactRing4D.md#L44). At fixed physical interpolation $t$ and fixed passage, the section parameter is $s\in[.49,.51]$. Use the **joint** Wilson field and split vectors of G. The marginal law of the vectors is $\rho_s$, and
$$
 \mathcal A=\sum_e(I-P_e),\qquad P_e f=E_{\rho_s}[f\mid Z_{\ne e}].
$$
One coordinate is the four-vector of one split face. This is not the Wilson band Laplacian. Here $e$ ranges over every crossing face of that passage, and all projections use the same section density. The $P_e$ are not independent. At fixed other coordinates each vector is a mixture of normals with mean norm at most one and covariance $\sigma_s^2 I$ with $.12/\beta\le\sigma_s^2\le .125/\beta$. This follows by conditioning first on the latent field in the normalized joint law, then averaging with its posterior at the other readings.

Use a flat part of a facet, staying at least three steps from its edges, at a passage between consecutive integer radii. On each tangential edge consider the crossing plaquette with the facet normal. On the positive facet the **lone** link in one arc is the tangential link at the larger radius. On the negative facet it is at the smaller radius. This follows from the two repeated positive bases and the single shifted base in the normal direction. Orient both arcs to read the lone link positively, conjugating the section coordinate if necessary. Conjugation here is quaternion inversion on unit words and the corresponding real orthogonal map on a Gaussian coordinate. Let one array of links be the actual lone links of the Wilson field. Let the displayed array have the corresponding unit quaternions $Z_e/|Z_e|$, defined arbitrarily on the null set of zeros. Each edge in these arrays uses a distinct crossing face. Inside this facet the lone link meets no other split face of this passage.

Use $m$ disjoint patches of paired squares as in §1. Call a displayed patch bad if one of its at most eight vectors has norm above 16 or its displayed $d$ is at most
$$
 r_* = 1/(4096\sqrt\beta).
$$
Write $S_1$ for the count of bad patches and $P_*=\mathbf1_{[0,m/64]}(\mathcal A)$. Let $B_*$ be the event that fewer than $m/4$ patches are simultaneously good on display and have actual $d>r_*$. For **every** section function $f=P_* f$,
$$
 E_{\rm joint}[1_{B_*}|f(Z)|^2]\le
  \left(2^{-\lfloor m/96\rfloor}+2^{-m/4}\right)\|f\|_{2,\rho_s}^2.         \tag{2}
$$

### Proof on the display

Each bad event is covered by at most eight tail tests and two tube tests. At fixed other coordinates a tail costs at most $1/450$ by the Gaussian second moment about the mean and radius 15. For the two tubes use the designated pivots as before. On $|Z_e|\le16$ a transverse length at most $r_*$ forces the projection of $Z_e$ onto a specified two-plane to have norm at most $16 r_*$. Its conditional chance is at most $(16 r_*)^2/(2\sigma_s^2)$ by the maximum two-dimensional normal density, uniformly in the mixing distribution. The total of the ten upper bounds per patch is below $1/32$.

For any $g$, split into $P_e g$ and $(I-P_e)g$ at the coordinate of each test. Use the inequality with coefficients $2,2$. Each coordinate occurs at most twice so that
$$
 E[S_1 g^2]\le(m/16)\|g\|^2+4\langle g,\mathcal A g\rangle.
$$
On support $S_1\ge m/3$ this forces energy at least $m\|g\|^2/16$. Use the operator iteration of §1 with integer threshold $h\ge\lfloor m/3\rfloor$ and a linear transition over 16 units of $S_1$. Resampling one vector changes the count by at most one, and at most $8m$ coordinates can affect it. The exact identity at a redraw pair $(Z,Z')$ uses
$$
 (\chi f-\chi'f')^2-(\chi^2 f-\chi'^2 f')(f-f')=(\chi-\chi')^2 f f'.
$$
Average with factor $1/2$ over each stationary conditional redraw and sum. For integer $h$ the transition error is at most $4m/16^2$ times $\|1_{\{S_1\ge h\}}f\|^2$ by symmetry and $2|ff'|\le f^2+f'^2$. In fact on a nonzero difference both counts are at least $h$. Start at the integer $\lfloor m/3\rfloor$ and take integer steps of 16. The supported function $\chi f$ still vanishes through $\lfloor m/3\rfloor$, hence has support above $m/3$. For unit $f=P_* f$ put $a(h)=\|1_{\{S_1\ge h\}}P_*\|$. Then
$$
 a(h+16)^2\le(16/m)\big(m/64+4m/16^2\big)a(h)^2=a(h)^2/2 .
$$
Iterating $\lfloor m/96\rfloor$ times bounds the weighted probability of $S_1\ge m/2$ by the first summand of (2).

### Proof at the actual tangents

Now hold the entire section fixed. At a displayed good patch, the selected Wilson pivot lies in a single split face. In the joint density (3) of G the old face is **replaced** by the two heat kernels. The five unsplit faces contribute vector norm at most $10\beta$ in the real exponent. The Gaussian at the lone link contributes at most $2\beta\cdot16/.49$ since its squared norm is one. Thus the single-link conditional density is normalized with $|b|\le76\beta$. One must not use the old $12\beta$ row at this pin. The other arc does not contain that link. All other tilt and boundary terms miss it. The two tube probabilities for the actual patch are together at most $256(1+76\beta) r_*^2<1/32$, even conditioning on all links outside the patch. This uses §1 with the new parameter. When $S_1<m/2$, fewer than $m/4$ simultaneous successes require at least $m/4$ actual failures among displayed good patches. At fixed display these patches are specified. Successive conditioning, then summing over subsets, costs at most $2^m(1/32)^{m/4}=2^{-m/4}$. Multiply by the display weight and integrate. This proves (2).

The use of the exact arc and conditional normalization is important. The estimate would fail as an argument if the likelihood also pinned the latent pivots, or if an indicator reading them were inserted before their normalized conditional integration.

## 3. What this buys for the whole interpolation

Use G (7) without changing its score, center, density, sign or time weights. Recall the original prediction is the globally centered signed insertion multiplied by the clean flag in the numerator against the bare row, divided by the **full** predictive density, then minus the corresponding prefix mean. G uses the whole projection at a buffering pair to bound this vector, including the rough term under its true conditional law. Let
$$
 f_s(Z)=E[X_t\mid Z],\quad g_s=e^{-\tau\mathcal A} f_s,\quad
 \tau=R^{1/4}/2,\quad \lambda=(2\tau A_\beta)^{-1},\quad
 A_\beta=5\beta e^{10000\beta/2499}.
$$
Use the concatenated section variable $x$ and interval length $T$ of [G (7)](InformationAcrossGaussianSectionsOfTheWilsonContactRing4D.md#L106). At each such section choose disjoint tiles as below, each with $m$ pairs. Let $G_*$ require at least $m/4$ simultaneous successes on **each** of these tiles. With $m\ge K\log R$ for sufficiently large absolute $K$, at the common late onset,
$$
 \int_0^1 D_j(t)^2dt
 \le C n R^{-2}
    +4\int_0^T \lambda e^{-\lambda x}
      \int_0^1 E_{\rm joint}\!\left[1_{G_*}|P_* g_s|^2\right]dt\,dx.       \tag{3}
$$
Here the section generator and all joint expectations vary with the actual passage and time. The hard indicator in (3) appears **after** both conditional integrations and the return. It has not been inserted into any Wilson or section normalizer. The two experiments are the signed mixed comparisons at fixed exteriors and the simultaneous torus source, each as specified in G §1. Both F112 and F123, either sign in each slot, the two-loop schedule and the fixed-tuple separation and onset there are unchanged.

Indeed the squared high part is at most $\exp(-2\tau m/64)\|f_s\|^2$. Orthogonality separates the two parts before using (2). The low part restricted to the union of failures costs at most the coefficient of (2) times the number of tiles, at most $C n R^3$ per section, times $\|f_s\|^2$. With $m\ge 10^4\log R$ the latter coefficient including the union is below $R^{-8}$ eventually for fixed $n$. In integrating over the sections use $\|f_s\|^2\le E_t X_t^2$ and $\int E_t X_t^2dt\le C nR^5$ from G (1). The section weights have mass below one. This proves (3) with no restriction on the unknown size of the low modes. Tensoring by a finite vector of test components uses the same bounds by summing squares.

### Nonconstant axes

Take a whole tangential cube of side $l=4k$ vertices within the flat region and one pair in each $4^3$ subcube, based one step in from its three lower faces. One can use two squares sharing an edge, for instance in planes $(1,2)$ and $(1,3)$ in tangential coordinates. There are $m=k^3$ pairs. The property below holds for **arbitrary varying** imaginary fields $v_x$ on the cube, with no fixed length or fixed direction. Write
$$
 \mathcal Q_U(v)=\sum_{e=(x,y)\ {\rm internal}} |v_x-\operatorname{Ad}(U_e)v_y|^2.
$$
If at least $m/4$ of the pairs have $d>r$, then
$$
 \sum_x|v_x|^2\le (513 l^2+2048/r^2)\mathcal Q_U(v).                      \tag{4}
$$
For a unit direction $n$, $|a\times b|\le |a||b\times n|+|b||a\times n|$. At least one loop therefore displaces $n$ in adjoint norm by at least $r$, since that displacement equals twice the norm of the cross product with its imaginary part. Telescoping around the loop and squaring costs at most four times the sum of squared edge discrepancies. Disjoint patches yield $\sum_{\rm good\ bases}|v_x|^2\le4\mathcal Q_U(v)/r^2$. On the entire cube use scalar Poincaré on $|v_x|$ with constant $l^2$, by independent uniform coordinates and telescoping on each line. Its gradient square is bounded by the edge discrepancies. Bound the square of the average by twice the average of $|v_x|^2$ on good bases plus twice the average of the squared deviation there. The good bases occupy at least $1/256$ of the vertices, giving (4).

For the section let every component $v_x$ belong to $\operatorname{ran}P_*$. Equation (2) summed over the components and (4) give
$$
 (1-2^{-\lfloor m/96\rfloor}-2^{-m/4})\,
 E\sum_x |v_x|^2
 \le(513 l^2+2048/r_*^2)E_{\rm joint}\mathcal Q_U(v).                      \tag{5}
$$
Here $U$ may be either the display or the actual tangents. For the Wilson band use (1) in place of (2), $P$ in place of $P_*$, factor $1-2^{-N}$ and $r_0$ in place of $r_*$. Both bounds are of order $\beta$ on the right for $l$ an adequately large fixed multiple of $\sqrt\beta$ rounded up to a multiple of four. For example in the band $N$ then grows at least linearly in $\beta$ and the multiple can be chosen so that even the union over polynomially many such tiles costs $O(R^{-10})$ on the given schedule. The sizes are eventual. These cubes can be chosen on all flat facets. The argument does not impose a boundary condition on their edges or assert that they cover the corners.

## 4. Transfer and limits of the conclusion

The Wilson result uses the exact marginal generator with round gradient and the section result uses the normalized vector redraws. Their projections have different spectra and cannot replace one another. In L's geometry a scalar trial weight evaluated at the pivot is constant in the conditional integrations on the intermediate free patch. Thus the uniform fixed-trial bounds can still be integrated against that weight with the original trial normalization. A test depending on the intermediate variables themselves is covered by (1) only with its indicated spectral support, or by bounding any additional multiplier separately. The statements do not verify the full record representation in LF274. No radius or width is optimized after seeing the fields.

The remaining term in (3) is a genuine signed **scalar** projection even when all the indicated patches are good. Equations (4)–(5) control the covariant differences of site vectors. A scalar gauge-invariant function on configurations is not such a site vector. Differentiating a scalar need not preserve spectral support, and gauge invariance constrains a divergence rather than giving a gradient representation for the scalar. No estimate above bounds the remaining term by $O(n)$. The required constant must precede the tuple, signs and physical separation, with only the onset and exceptional prefactor allowed to depend on the fixed data. The full contact estimate, the site and the all-channel hypotheses remain open. This paper registers no Lean root.
