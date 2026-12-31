# Contact entropies from Wilson strips in an annulus

Paper proof on the finite lattice. Lean source snapshot `615c4ab5cb2ede9106458465a810b7eafc3e7b18`. This note treats the integrated contact laws of 23BEDC, lines 18–74, and the two signs of C51D01, lines 12–55. Section 7 records the local paper references separately. The proof has no Lean verification.

## 1. Result and scope

For fundamental SU(2) write a link as a unit quaternion. Use product probability Haar and give each positively indexed plaquette the weight
$$
 e^{2\beta\operatorname{Re}U_p}=e^{2\beta}e^{-\beta D_p},
 \qquad D_p=|1-U_p|^2.
$$
A face of directions $i<j$ reads $U_i(x)U_j(x+\hat i)U_i(x+\hat j)^{-1}U_j(x)^{-1}$. Radii classify the **bases** of positive links by periodic sup distance to a common center. Write $N$ for the periodic side. Suppose
$$
 R\ge 10^6,\quad N>8R+8,\quad \beta\ge1,\quad
 m=2\lfloor R/2000\rfloor,\quad h=\lceil\beta^{1/3}\rceil,\quad
 16\beta h\le m.                                                       \tag{1}
$$
Use integers $R/2\le r<s\le9R/10$, $s-r\ge R/16$. Fix all links through $r$ at $x$ and all links beyond $s$ at $y$. Let $\Xi_{r,s}(x,y)$ integrate the product of the Wilson weights of faces reading at least one link with base in $(r,s]$, over just those free links. Multiplying the integral by any positive factor of $x$ alone or $y$ alone makes no difference below.

**Integrated ring bound.** For all four assignments, with $B=10^{14} R^3\beta^{1/3}$,
$$
 \left|\log\frac{\Xi_{r,s}(x,y)\Xi_{r,s}(x',y')}
                        {\Xi_{r,s}(x,y')\Xi_{r,s}(x',y)}\right|\le B .      \tag{2}
$$

For $\beta$ sufficiently large and $m\ge\beta^{20}$, §§8–9 improve this to $B'=C R^3(1+\log\beta)^2$ with an absolute constant. This sharper bound holds eventually on the physical schedule of §6. The condition is imposed on the **local cube** side $m$ of (1), independently of the total torus side.

These estimates improve the coupling power in A70D15, lines 103–132, which gives $10^{13}R^3\beta^{2/3}$ on its stated side and coupling range. One can take the minimum wherever the bounds apply. The proof here uses a transfer kernel in **open subcubes**, the exact cost of restoring their boundary interactions, and random gauge rotations just at an exchange. It does not use a periodic charge estimate or mixing of the two endpoints.

For either head and either growing sign, §6 gives a contact affinity at least $\operatorname{sech}(B/2)$ and
$$
 K_R e^S \ge e^{-B}\sup_W K_{2R+1,W} e^S
$$
at every exterior. The price $B$ still grows. In particular this is **not** a fixed-price result for the partition or a bound of order $R^{-5}$ on the conditional site mean.

## 2. Wilson strips in an open cube with arbitrary surroundings

Consider $m^4$ vertices forming a cube of side $m$ vertices inside the free ring, and the links with **both ends** in this cube. Hold every other link fixed. A face using one of the internal links but not entirely internal contains a boundary vertex. There are at most $8m^3$ boundary vertices and 24 faces incident to a vertex. Dropping those crossing weights gives the open Wilson law on the internal links. Since the sum of the dropped log weights has oscillation at most $768\beta m^3$, either normalized density against the other is bounded above by $e^{768\beta m^3}$. This comparison is conditional at each outside assignment.

Take any coordinate as time. Gauge along each open time column starting at the initial slice, making the time links one. At fixed time links this acts on every spatial link by fixed left and right multiplications. Haar integration on the spatial links is unchanged, and the open gauge-invariant integrals no longer depend on the time links. Write $X_j$ for the spatial links on slice $j=0,\ldots,m-1$ as a vector in $\mathbb R^d$, $d=12(m-1)m^2$, and $Q_{\rm sp}$ for the sum of deficits of the spatial faces on one slice. Define
$$
 M(X)=e^{-\beta Q_{\rm sp}(X)/2},\qquad
 T(X,Y)=M(X)e^{-\beta|X-Y|^2}M(Y).
$$
The open partition with the constants $e^{2\beta}$ removed is $\langle M,T^{m-1}M\rangle$ in $L^2$ of product probability Haar. Indeed a temporal face has deficit the squared distance between corresponding spatial links. More generally $|X_{j+k}-X_j|^2$ is the sum of the deficits of **all** rectangular Wilson loops of width one spatial link and time length $k$ starting at $j$. Such a deficit is $|1-U_{\rm rect}|^2$. The equality follows by cancellation of the time links in this gauge and holds for these loop observables before gauge fixing.

### An operator bound with the same normalization

For $\xi\in\mathbb R^d$ let $T_\xi(X,Y)=e^{\xi\cdot(X-Y)}T(X,Y)$. On Lebesgue space in the middle variable $w\in\mathbb R^d$ put
$$
 A_\xi(X,w)=(4\beta/\pi)^{d/4}M(X)
   e^{-2\beta|X-w|^2+\xi\cdot(X-w)} .
$$
Gaussian integration gives $T_\xi=A_\xi A_{-\xi}^*$ and
$A_\xi A_\xi^*=e^{|\xi|^2/(4\beta)}T$. In the second integral the linear term is $-2\xi\cdot(w-(X+Y)/2)$ against the Gaussian with exponent $-4\beta|w-(X+Y)/2|^2$. Consequently
$$
 \|T_\xi\|\le e^{|\xi|^2/(4\beta)}\|T\| .                                   \tag{3}
$$
In particular $T$ is positive semidefinite. Its kernel is continuous, bounded by one and at least $e^{-24\beta m^3}$ since both $Q_{\rm sp}$ and $|X-Y|^2$ are at most $12m^3$. A top unit eigenfunction can be taken nonnegative by maximizing the quadratic form of the compact self-adjoint operator and taking absolute values. The integral equation gives a positive continuous representative with maximum at most $e^{24\beta m^3}$ times its minimum. Thus its minimum is at least $e^{-24\beta m^3}$. Using also $M\ge e^{-6\beta m^3}$ and nonnegative spectrum gives
$$
 \langle M,T^{m-1}M\rangle\ \ge\
 e^{-60\beta m^3}\|T\|^{m-1}.                                               \tag{4}
$$
The cost of the open ends is paid once per cube experiment.

### Simultaneous control of the strips

Fix $1\le k\le h$. Partition the starts $j$ with $0\le j\le m-1-k$ by their residue modulo $k$. In one class $\mathcal J$, the intervals $[j,j+k]$ have disjoint interiors. Put $D_{\mathcal J}=\sum_{j\in\mathcal J}|X_{j+k}-X_j|^2$. To estimate $E\exp(\beta D_{\mathcal J}/(2k))$, introduce independent Gaussians $\xi_j$ of coordinate variance $\beta/k$. The exponentiated linear test is $\exp(\sum_{j\in\mathcal J}\xi_j\cdot(X_j-X_{j+k}))$. It replaces each of the $k$ transfers for interval $j$ by $T_{\xi_j}$. Endpoint sharing is allowed, since each step belongs to at most one interval.

By (3), (4) and $\|M\|_2\le1$, the open expectation for fixed vectors is at most
$$
 e^{60\beta m^3}\exp\left(\frac{k}{4\beta}\sum_{j\in\mathcal J}|\xi_j|^2\right).
$$
Averaging costs $2^{d|\mathcal J|/2}$. Restore the dropped boundary factors after this gauge-invariant test has been formed. For every conditional cube law,
$$
 \log E\exp\big(\beta D_{\mathcal J}/(2k)\big)
       \le 1000\beta m^3+\tfrac12 d|\mathcal J|\log2 .                     \tag{5}
$$
The factor $1000$ covers $768+60$. Jensen and summing over all $k$ residues, using at most $m$ starts in total, give
$$
 E\sum_{j=0}^{m-1-k}|X_{j+k}-X_j|^2
 \le 2000 k^2 m^3+12 k m^4/\beta
 \le 2100 k m^4/\beta .                                                    \tag{6}
$$
The last comparison uses (1). The linear power of strip length here is useful. Squaring the sum of the $k$ elementary face errors would give a quadratic power.

## 3. The central part of the ring

Choose a cut $d'$ from the integers in $[r+(s-r)/4,s-(s-r)/4]$. There are at least $R/40$ such integers. A crossing face reads link bases on both sides of $d'$. Their radii differ by at most one. Thus each face crosses **at most one** integer cut, and its vertices are within two steps in radius of that cut. At each cut there are at most $5000 R^3$ crossing faces. Indeed the base of such a face is on one of two adjacent shells, each having at most $216R^3$ vertices by differencing fourth powers, and each base has six faces.

Let $\mathcal E$ consist of the positive links in all these crossing faces. Its size is at most $324R^4$ by the enclosing cube. Work in a lift centered at zero. All vertices within distance $h+2$ of a vertex of a crossing face are inside the ring with room for a cube of side $m$ containing such a vertex. In fact $m+h+6<R/64$ by (1). The lift and these neighborhoods are unambiguous by the side assumption.

Use cubes of side $m$ vertices with lower corners on the grid of step $m/2$ in the lift. Retain cubes meeting the central region just described and containing only vertices in the ring. Every rectangle with coordinate spans at most $h$ in that region belongs to at least one such cube. Round the coordinate minima down to the grid, using $h\le m/16$. The number of cubes needed is at most $6000^4$, since $m\ge R/1100$ and the region is in $[-R,R]^4$. For a fixed pair of axes and fixed length $1\le k\le h$, sum the deficits of all distinct unit-by-$k$ rectangles in that region, with the long axis specified. Equation (6), conditional on the complement of each cube and then integrated, bounds the expectation under **each normalized ring law** by
$$
 6000^4\cdot2100 k m^4/\beta\le 3\cdot10^6 kR^4/\beta .                   \tag{7}
$$
Overcounting by cubes is harmless by positivity. Orientations and changes of starting corner preserve the deficit.

## 4. Gauge rotations selected by smoothed parallel transport

For a signed coordinate displacement use the path in order $0,1,2,3$ with each segment straight. Write $U_{x\to z}$ for its transporter. Normalize the lattice tent
$$
 \phi(v)=c\prod_{i=0}^3(1-|v_i|/h)_+,\qquad \sum_v\phi(v)^2=1 .
$$
In one dimension the unnormalized squared norm is $(2h^2+1)/(3h)$ and the squared norm of the first difference is $2/h$. Hence $\sum_v|\phi(v)-\phi(v-\hat i)|^2\le3/h^2$.

Fix the ring field for now. At all required vertices use the **same array** of independent standard real four-dimensional Gaussians $\zeta_z$, viewed as quaternions, to set
$$
 V_x=\sum_z\phi(z-x) U_{x\to z}\zeta_z,\qquad g_x=V_x/|V_x|.
$$
Choose any unit value at a zero. Each $V_x$ is a standard four-dimensional Gaussian, since unit quaternion multiplication is orthogonal. At a link $e=(x,i)$, $y=x+\hat i$, the difference $V_x-U_eV_y$ has covariance $d_e I_4$, where
$$
 \begin{aligned}
 d_e&=\sum_z|\phi(z-x)U_{x\to z}-\phi(z-y)U_eU_{y\to z}|^2\\
 &\le 6/h^2+2\sum_z\phi(z-y)^2|U_{x\to z}-U_eU_{y\to z}|^2 .
 \end{aligned}                                                              \tag{8}
$$
Indeed left multiplication by any quaternion $q$ has matrix $L_q$ with $L_q L_q^\top=|q|^2 I_4$. The covariance of the difference with $V_x$ is also a left multiplication $L_p$ by linearity and $L_q^\top=L_{\bar q}$. Gaussian regression therefore writes the difference as $pV_x$ plus an independent centered residual of covariance $(d_e-|p|^2)I_4$. Since $E|V_x|^{-2}=1/2$ by the four-dimensional Gaussian radial integral, the elementary normalization inequality for two nonzero vectors gives
$$
 \begin{aligned}
 E_\zeta |g_x-U_e g_y|^2
 &\le4 E_\zeta\frac{|V_x-U_eV_y|^2}{|V_x|^2}\\
 &=4\big[|p|^2+2(d_e-|p|^2)\big]\le8d_e .                                  \tag{9}
 \end{aligned}
$$

The word error in (8) compares two paths with the same endpoints. Commute the initial positive $i$ step in $e$ past each earlier coordinate segment of the path from $y$, one **whole segment** at a time. Each commutation changes the path by one rectangular loop based up to conjugation, width one and length the absolute segment length. After these moves, combining the $i$ segments includes cancellation for a negative step count. The paths now coincide. The squared word error is at most three times the sum of at most three such rectangular deficits by the Euclidean triangle inequality and Cauchy. Each rectangle has length at most $h$ for $\phi(z-y)\ne0$ and lies in the region of §3. For fixed $z-y$, link direction and segment index, changing $x$ just translates the specified rectangle, so each distinct rectangle is counted at most once. Zero segments cost nothing.

Sum (8) over $\mathcal E$, using (7) for each displacement before averaging with $\phi^2$. There are four link directions. Under any of the normalized ring laws,
$$
 E\sum_{e\in\mathcal E}d_e
 \le 6|\mathcal E|/h^2+2\cdot4\cdot3\cdot3\cdot 3\cdot10^6 hR^4/\beta
 \le 3\cdot10^8 R^4(h^{-2}+h/\beta).                                      \tag{10}
$$
The Gaussians select rotations of the true Wilson fields. They do not replace the fields themselves.

## 5. A change of measure at a cut

Start with independent normalized ring fillings at $(x,y)$ and $(x',y')$. For fixed $d'$ rotate each replica at the vertices of its crossing faces by $U_e\mapsto k_v^{-1}U_e k_w$ for endpoints $v,w$ of each link. Take identity elsewhere. Every incident link is free, so the action and product Haar law are invariant for **fixed** choices of $k$. Exchange the links based beyond $d'$ between the rotated replicas, including the prescribed exteriors. At fixed rotations this is a bijection on the free link products preserving Haar. All face weights outside the crossing set have unchanged product. In particular the treatment of the held exterior does not require a probability density for its prescribed value. Let $\Delta Q_{d'}$ be the new minus old sum of crossing deficits in the two replicas. The integral identity is
$$
 E\exp(-\beta\Delta Q_{d'})=
 \frac{\Xi_{r,s}(x,y')\Xi_{r,s}(x',y)}
      {\Xi_{r,s}(x,y )\Xi_{r,s}(x',y')} .                                  \tag{11}
$$

For a reference law, adjoin independent Gaussian arrays for §4 and independent Haar rotations at the selected vertices in each replica, all independent of the fillings. Identity (11) still holds. For a trial law leave the fillings and Gaussian arrays unchanged, then condition each rotation independently to lie in the chord cap of radius $1/h$ about its $g_v$ from §4. A Haar cap of radius $0<t\le1$ has mass at least $b_0 t^3$, $b_0=8/(3\pi^3)$. Integrate $(2/\pi)\sin^2\theta$ over $[0,t]$ using $\sin\theta\ge2\theta/\pi$ and chord at most angle. The relative entropy of the trial against the reference is at most
$$
 8\cdot5000R^3\log(h^3/b_0).
$$
The factor eight allows four vertices and two replicas per face. By Jensen on the trial support, the original-over-crossed log ratio in (2) is bounded above by this entropy plus $\beta E_{\rm trial}\Delta Q_{d'}$. This step is essential because a rotation chosen from the filling need not itself preserve Haar.

Drop the nonnegative old charge. By (9) and the two cap errors, the expected squared distance of a rotated link from one, conditional on its filling, is at most $16d_e+8/h^2$. The new deficit of each crossing face is at most four times the sum of its four rotated link defects, regardless of which replica supplied each link. A link enters at most six faces. Across the two outputs a given input link contributes once per incident crossing face. Summing the upper bounds on expected new charges over all $d'$ therefore costs at most
$$
 24\sum_{\text{two replicas}}\left(16 E\sum_{e\in\mathcal E}d_e+
                                           8|\mathcal E|/h^2\right).
$$
This uses that a face crosses at most one integer cut. The trial need not be the same at different cuts since the log ratio on the left is common.

Average over the cuts, then apply (10) and $h^{-2}+h/\beta\le3\beta^{-2/3}$. The upper bound is at most
$$
 40000R^3\log(h^3/b_0)
 +40\cdot24\cdot2\,(16\cdot 9\cdot10^8+8\cdot324)\,R^3\beta^{1/3}
 <10^{14}R^3\beta^{1/3}.
$$
Here $\log(h^3/b_0)\le10\beta^{1/3}$ follows from $h\le2\beta^{1/3}$. Start instead with the crossed fillings to obtain the opposite sign. This proves (2).

## 6. The two actual contact laws

Let $K_r$ be normalized conditional expectation in the ordinary periodic Wilson law $\mathsf W$ holding all links with bases beyond radius $r$. The kernels are defined at each held value by positive finite Haar integrals. Take a positive slope $c_1$, a two-loop schedule with vanishing remainder, and
$$
 a_j=\ell_{\rm conf}/(2^jM_1),\quad
 N=2^{1+K(j)+j}M_1,\quad K(j)\ge j,\quad
 R=\lfloor\delta/(16a_j)\rfloor .
$$
Fix the positive constants $c_{112},c_{123},r_*$ before the head and $0<\delta\le r_*$. At each fixed choice $\beta=c_1\log R+O_\delta(1+\log\log R)$, so (1) holds at all sufficiently late levels. The threshold is independent of sign, placement and exterior. Nothing here constructs a cold schedule.

Take $\alpha=(1,k,l)$ with $(k,l)=(1,2)$ for F112 or $(2,3)$ for F123. Put $H=\lfloor R/2\rfloor$, $L=H+1$, $a=\lfloor3R/5\rfloor$, $b=\lfloor4R/5\rfloor$. With $z$ the center, define
$$
 \begin{aligned}
 E_\alpha(v)&=8\,\operatorname{Im}U_{01}(v)\cdot
   \operatorname{Im}\big[U_0(v)U_{kl}(v+\hat0)U_0(v)^{-1}-U_{kl}(v)\big],\\
 S&=\epsilon\,\frac{32R}{c_\alpha}
       \sum_{v\in z+\{0,\ldots,H\}^4}\big[E_\alpha(v)-\mathsf W E_\alpha(0)\big],
       \qquad \epsilon\in\{-1,1\}.
 \end{aligned}
$$
In the fundamental representation a face minus its inverse is twice its imaginary quaternion, and minus the real trace of the product gives the displayed factor eight. The switched loop powers cancel as $a_j^5a_j^{-5}$ on these late rows. The source retains its ordinary centering. Relative to $v$, the electric link bases are among $0,\hat0,\hat1$, the untransported magnetic bases among $0,\hat k,\hat l$, and the additional transported ones among $\hat0,\hat0+\hat k,\hat0+\hat l$. In F112 the last pair of sums is $\hat0+\hat1,\hat0+\hat2$, in F123 it is $\hat0+\hat2,\hat0+\hat3$. All these offsets have sup norm at most one, even when a direction is shared. Consequently $e^S$ is positive and supported as a function of the links through radius $L$ in all four cases. Both $(L,a-1]$ and $(a,b]$ meet the width and radius conditions of (2).

Write $z(y)=K_{b,y}e^S$ and fix one maximizer $y_*$ for this sign at this level, using compactness and continuity. Denote the ordinary law through $a$ at exterior $y$ beyond $b$ by $\sigma_y$. The contact $c$ consists of all links based at radius $a$. Use
$$
 \mu=\sigma_{y_*}^c,\qquad
 Q_y=\sigma_y^c=f_y\mu,\qquad
 P=(e^S\sigma_{y_*}/z(y_*))^c=T_c\mu .
$$
Here the superscript means taking the contact marginal. A plaquette cannot skip a layer of link bases. Thus $d\sigma_y/d\sigma_{y_*}$ is the ratio $\Xi_{a,b}(x,y)/\Xi_{a,b}(x,y_*)$ times its normalizing constant, and depends on $x$ through $c$ alone. The conditional interior through $a-1$ given $c$ is the ordinary kernel at $c$. It follows exactly that
$$
 T_c=K_{a-1,c}e^S/z(y_*),\qquad \frac{z(y)}{z(y_*)}=\mu(T_c f_y)\le1 .
                                                                            \tag{12}
$$
These are the normalized laws after integrating both sides of the contact.

For any two exterior assignments beyond $b$, (2) says the log density ratio on the inside through $a$ has oscillation at most $B$. Normalization puts its range in $[-B,B]$. In particular $\operatorname{osc}\log f_y\le B$ and $e^{-B}\le f_y\le e^B$. Apply the same argument to the ring $(L,a-1]$ for any two contacts. The ordinary normalized laws through $L$ have density ratio between $e^{-B}$ and $e^B$ at every field. Integrating the positive multiplier $e^S$ against those two laws proves $\operatorname{osc}\log T_c\le B$ and hence $e^{-B}\le T_c\le e^B$. This comparison uses no bound on $|S|$ uniform in the cutoff.

Each contact KL divergence is at most $2B$, and $\operatorname{osc}\log(dP/dQ_y)\le2B$. For clarity write $a_0,b_0'$ for the minimum and maximum of $\sqrt{dP/dQ_y}$. Its second moment under $Q_y$ is one. The chord inequality $v^2\le(a_0+b_0')v-a_0 b_0'$ on that interval gives
$$
 \operatorname{Aff}(P,Q_y)
 \ge\frac{1+a_0 b_0'}{a_0+b_0'}
 \ge\frac{2\sqrt{a_0 b_0'}}{a_0+b_0'}
 \ge \operatorname{sech}(B/2).
$$
For the partition use $f_y\ge e^{-B}$ and $\mu T_c=1$ directly in (12). Thus $z(y)\ge e^{-B}z(y_*)$ everywhere. By nesting, both $K_R e^S$ and $K_{2R+1}e^S$ are ordinary conditional averages of $z(y)$. This holds pointwise by finite disintegration, giving the claim of §1 with no exceptional mass. The simultaneous conclusion for two heads and two signs uses their own maximizers. The proof would also allow any positive continuous multiplier depending only on the links through $L$.

The improvement in (2) still leaves the factor $R^3$, even before the remaining growth in $\beta$. The transfer bound estimates average strip displacements inside a normalized ring. It does not estimate how much two far boundary changes cancel after the last integration at the contact. A fixed positive affinity, a fixed upper bound on $-\log(z(y)/z(y_*))$ off exponentially small ordinary mass, and the signed site projection in 23BEDC, lines 428–467 remain open here.

## 7. Source checks

The following Lean sources are at the opening pin. The inequalities (2)–(11) above are paper arguments.

| Source | Conventions |
|---|---|
| [LatticeGaugeModel4D.lean](Aperanton/LatticeGaugeModel4D.lean#L334), lines 334–342, 566–576 and 604–611 | Fundamental representation, oriented face, gauge transformation and sign of the Boltzmann exponent. |
| [IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean](Aperanton/IdentityCoverNonPrimaryReflAsympAnd18ChannelWeld4D.lean#L162), lines 162–178, 456–464 and 4696–4708 | Transported minus present product, loop combination and canonical exponent. |
| [TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean](Aperanton/TowerWithAScalarRowAtEveryLoopMonomialAndFreeRowsOfTheAuxiliaryLoops4D.lean#L329), lines 329–335 and 369–381, [OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean](Aperanton/OutrightZeroPremiseKinds12356AndHypercubicSectorTower4D.lean#L913), lines 913–919 and 1743–1758 | Centering, powers and the specified electric-magnetic mixing. |
| [TwoLoopRescaledSchedule4D.lean](Aperanton/TwoLoopRescaledSchedule4D.lean#L144), lines 144–153, 246–264 and 439–442, [UVCompositeOperatorLocalization4D.lean](Aperanton/UVCompositeOperatorLocalization4D.lean#L369), lines 369–374, 501–508 and 2426–2427 | Spacing, running coupling, periodic side, link-base predicate, normalized ball kernel and radius. |

The three local papers were outside the Git index at inspection. They identify the comparison and previous bound. The proof of (2) and its application do not require those files to be available.

| III root file | SHA-256 at inspection |
|---|---|
| `SKYDIVE_WILSON_CONTACT_QUANTILES_AND_HIDDEN_LAYERS_20261227_23BEDC.md` | `D3FC3BA9A939C408825FACD7698936AC90D0B680D23B05DDCE029BC0893C7251` |
| `SKYDIVE_WILSON_MAXIMIZING_EXTERIOR_20261227_C51D01.md` | `E9B855D937B9531556E13FCEFB61BC369CE05E2121F229BC6DEBEBB7FFC9CA8A` |
| `SKYDIVE_WILSON_INTEGRATED_RING_OVERLAP_20261227_A70D15.md` | `35A445C29E9DF0800DB9E23E9B2886EBB420881AE2171C9ED22C8BD7288F6A16` |

## 8. An asymptotic improvement from square loops

**Paper result.** On the annuli of §1, if $\beta$ is sufficiently large and $m\ge\beta^{20}$, one may replace $B$ throughout (2) and §6 by
$$
 B'=C R^3(1+\log\beta)^2 .                                                 \tag{13}
$$
Here and below $C$ denotes an absolute constant, allowed to increase from line to line. This extra size condition holds eventually on the schedule of §6. The explicit bound (2) also covers much smaller rings. Equation (13) still has the surface factor $R^3$.

Put $L_\beta=1+\log\beta$ and $H_*=\lfloor\sqrt\beta/L_\beta\rfloor$. This length scale is distinct from the source radius $H$ in §6. We first prove that in the open cube experiment of §2, including its arbitrary surrounding field, the sum over placements of a fixed orientation of $l$ by $l$ Wilson square satisfies
$$
 E\sum_{\text{placements}} |1-U_{\rm square}|^2
             \le C m^4 l^2/\beta,\qquad 1\le l\le H_* .             \tag{14}
$$
We adapt the Gaussian midpoint calculation of [WilsonElectricMagneticSiteAndNarrowRectangles4D, §7](WilsonElectricMagneticSiteAndNarrowRectangles4D.md) to a family of paths with a boundary cost. The details below do not require a rectangle bound for any frozen value of a periodic exterior.

### A simultaneous strip inequality

For any collection of disjoint-interior time intervals $[j,j+k]$ of length $k$ in the open cube, mark any subset of the spatial edges on each interval. Write $\mathcal A$ for the set of marked interval-edge pairs. The proof of (5) using Gaussian vectors on just the marked coordinates gives
$$
 E_{\rm open}\exp\left(\frac{\beta}{2k}
     \sum_{(j,e)\in\mathcal A}|X_{j+k,e}-X_{j,e}|^2\right)
 \le e^{60\beta m^3} 2^{2|\mathcal A|}.                                    \tag{15}
$$
Here $X_{j,e}$ is a single quaternion. The same formula applies with any coordinate as time because these squared differences are invariant strip deficits. This bound uses only (3) and (4).

### The effect of tilting a product

Take the height of the proposed squares as time. In a spatial slice fix one axis and a family $\mathcal P$ of $n$ straight paths of length $l$ along it. Require the starts to be congruent modulo $l$ in that axis. These paths have disjoint edges. Let $f(X)$ sum over the paths a real linear functional of norm one of each path product. The functional can differ between paths. For $\lambda=\sqrt\beta/l$ we prove
$$
 \left\|e^{\lambda f}T e^{-\lambda f}\right\|
 \le \|T\|\exp\left(C\beta m^2+
               C n(\lambda^2+\lambda L_\beta)l/\beta\right).                \tag{16}
$$
The first term in the exponent will be paid for each transfer. It is negligible after the spatial sums at the stated cube size.

Let $g(z)=2z/(1+|z|^2)$ on quaternions. It has norm at most one, derivative norm at most two and bounded second derivatives, by differentiation. Form $F(w)$ by the rule for $f$ with each marked link replaced by $g(w_e)$. In the Gaussian factorization of (3) use
$$
 B_\pm(X,w)=A_0(X,w)\exp\big(\pm\lambda(f(X)-F(w))\big).
$$
The mixed product is the operator on the left of (16). For the diagonal products $B_\pm B_\pm^*$ the multiplier of $T(X,Y)$ is the expectation of
$\exp(\pm\lambda[f(X)+f(Y)-2F(w)])$ under independent Gaussians of means $(X_e+Y_e)/2$ and covariance $I_4/(8\beta)$.

The centered part of this exponential costs at most $\exp(C n l\lambda^2/\beta)$. To see this reveal the $nl$ marked Gaussian variables one by one. Each martingale difference of conditional means of $F$ is a centered 2-Lipschitz function of one variable with earlier values fixed. Jensen with an independent copy bounds its exponential moment at $\theta$ by $E\cosh(2\theta |Z-Z'|)$ for two such variables. Their difference has covariance $I_4/(4\beta)$, so its moment of order $2j$ is $(j+1)!/(2\beta)^j$ by polar integration. Since $(j+1)!j!\le(2j)!$, the series is bounded by $e^{2\theta^2/\beta}$. Iterate at $\theta=\pm2\lambda$.

For the remaining bias split the index interval of a path into a binary tree $\mathcal T$ of consecutive intervals by halving with lengths differing by at most one until reaching singletons. Use the same splits on every path. For a subinterval $J$ on path $p$ denote the two products by $X_{p,J},Y_{p,J}$, their mean by $m_{p,J}$ and their squared difference by $\Delta_{p,J}$. At a leaf,
$$
 |E g(w_e)-m_{p,J}|\le C/\beta+\Delta_{p,J}/4
$$
by Taylor's formula at the mean and $1-|m_{p,J}|^2=\Delta_{p,J}/4$. At a split into consecutive intervals $I,J$,
$$
 m_{p,I}m_{p,J}-m_{p,I\cup J}
   =-\tfrac14(X_{p,I}-Y_{p,I})(X_{p,J}-Y_{p,J}).
$$
Its norm is at most $(\Delta_{p,I}+\Delta_{p,J})/8$. The expected product of the independent $g$ values is the product of the expectations, in order. Telescoping up this tree through factors of norm at most one bounds both diagonal kernels pointwise by
$$
 e^{C n l(\lambda^2+\lambda)/\beta}\,G(X,Y),\qquad
 G(X,Y)=T(X,Y)\exp\left(C_1\lambda
                          \sum_{p\in\mathcal P,J\in\mathcal T}\Delta_{p,J}\right),       \tag{17}
$$
where the sum is over $p\in\mathcal P$ and $J\in\mathcal T$, and $C_1$ is absolute.

The symmetric kernel $G$ is pointwise nonnegative. Its operator norm bounds the norm of any kernel dominated in absolute value by $G$, by testing absolute values of vectors. Also $\|G\|^m\le\operatorname{Tr}G^m$ since $m$ is even and $G$ is Hilbert–Schmidt. In the cyclic integral drop the last transfer by $T\le1$ and $\Delta_{p,J}\le4$. Reinstate the two endpoint multipliers $M$ for the open cube, costing at most $e^{12\beta m^3}$. The open partition is at most $\|T\|^{m-1}$. Since $\|T\|\ge e^{-24\beta m^3}$, this gives
$$
 \frac{\operatorname{Tr}G^m}{\|T\|^m}
 \le e^{36\beta m^3+8 C_1\lambda nl}
 E_{\rm open}\exp\left(C_1\lambda\sum_{J\in\mathcal T}
               \sum_{p\in\mathcal P}\sum_{t=0}^{m-2}\Delta_{p,J}(X_t,X_{t+1})\right).    \tag{18}
$$
Here the inner sum ranges over all $p\in\mathcal P$ and all displayed $t$. It contains genuine closed strips of width $|J|$ and height one.

For each fixed $J$, interchange the two axes in (15). The new time intervals are the distinct translates of $J$ along the path axis. The start congruence ensures disjoint interiors for distinct intervals. At a common interval the path locations in the other two spatial coordinates and the former time $t$ select distinct transverse edges. Thus $|\mathcal A|=n(m-1)$ in (15). Apply Hölder to (18) with weights $2 C_1\lambda|J|/\beta$ and the constant one for the unused weight. Their sum is at most
$$
 2 C_1\lambda l(1+\lceil\log_2 l\rceil)/\beta \le C L_\beta/\sqrt\beta<1
$$
eventually. The log of the expectation in (18) is at most this sum times $60\beta m^3+2nm\log2$. Take $m$th roots, use $m\ge\beta$, and combine (17) with $\|B_+B_-^*\|\le\|B_+\|\|B_-\|$. This proves (16).

### Marking uncommon squares

Group the time starts modulo $l$, and the starts along the spatial path axis modulo $l$. Within one of the $l^2$ classes, take **any** set of $n_{\rm tot}$ squares. For each one choose any signed coordinate of the difference of its two path products in open time gauge. Write $D$ for the sum of the chosen coordinates. Each time interval of length $l$ uses the same $f$ for its $l$ successive transfers, so (16) applies with telescoping exponentials, exactly as in §2. Sum the costs over the intervals, then restore the arbitrary surroundings as at (5). The density ratio comparison holds for every observable in the open time gauge as well, since it holds before applying that map. This gives
$$
 E e^{\lambda D}\le
 \exp\left(C\beta m^3+C n_{\rm tot}(1+lL_\beta/\sqrt\beta)\right)
 \le\exp\left(C\beta m^3+C_2 n_{\rm tot}\right).                    \tag{19}
$$
Here $lL_\beta\le\sqrt\beta$. The sign and the chosen coordinate can vary between squares. No coordinates are chosen after observing the field in (19).

For each square $i$ put $d_i=|1-U_i|$ for the chord of its holonomy $U_i$ from one and $v_i=\lambda d_i/2$. At least one of the eight signed coordinates of the corresponding product difference is at least $d_i/2$. For $u\ge0$ take the maximum inside the integral over all choices of subset and signed coordinates, with penalty $C_2+u$ for each selected square. Bounding the exponential of the maximum by the sum of exponentials in (19) costs $(1+8e^{-u})^{n_{\rm class}}$ times the common factor $e^{C\beta m^3}$, where $n_{\rm class}$ is the number of placements in the class. Jensen, then summing over the $l^2$ classes, gives
$$
 E\sum_{i\text{ in cube}}(v_i-C_2-u)_+
 \le C l^2\beta m^3+8m^4 e^{-u}.
$$
Integrate $u$ from zero to $\lambda$. Since $v_i\le\lambda$ this bounds half the expected sum of $(v_i-C_2)_+^2$ by $C\lambda l^2\beta m^3+8m^4\le C' m^4$. Taking $C_2$ positive, $v_i^2\le2C_2^2+2(v_i-C_2)_+^2$, proving (14).

We need a separate count. Call a square of side $l$ bad if $d_i>C_3 L_\beta\, l/\sqrt\beta$ with $C_3=2(C_2+21)$. Each bad square contributes at least one to the positive part for $u=20 L_\beta$. Thus the expected count is at most $C m^4\beta^{-18}$ since $m\ge\beta^{20}$ and $l^2\le\beta$. This is a bound on a sum of probabilities, with no independence assertion.

The covering argument of (7) now gives $C R^4 l^2/\beta$ for the expected sum of square deficits and $C R^4\beta^{-18}$ for the expected bad count over all placements and orientations near the cuts. We can enlarge the central region to distance $20H_*+10$ from the crossing vertices, since $20H_*+m+20<R/64$ at these sizes.

## 9. A gauge using successively finer grids

All estimates in this section apply separately to **each** normalized ring law at fixed ends. Choose a fixed $0<c_0\le1$ with $256 C_3 c_0\le1/2$, and put
$$
 H_0=2^{\lfloor\log_2(c_0\sqrt\beta/L_\beta)\rfloor}.
$$
This is eventually at least two and at most $H_*$. Use one offset uniform modulo $H_0$ in each coordinate, shared by the nested grids with spacings between one and $H_0$ in powers of two. Write $J_0=1+\log_2 H_0$. At a vertex $x$ of interest let $a_l(x)$ be the maximum chord $|1-U_Q|$ of a square $Q$ of side $l$ on the corresponding grid whose low corner is within sup distance $12l$ of $x$. An empty maximum is zero. For each cut link we use this definition at both endpoints. Averaging over the offset and the field,
$$
 E\sum_x a_l(x)^2\le C R^4 l^2/\beta,\qquad
 E\#\{x:a_l(x)> C_3 L_\beta l/\sqrt\beta\}\le C R^4\beta^{-18}.              \tag{20}
$$
Each candidate square occurs with probability $l^{-4}$ and contributes to at most $(24l+1)^4$ vertices. Apply (14) and the bad count in the enlarged region. The sums over $x$ here are over endpoints of links in $\mathcal E$.

### Linear interpolation with transport

Use independent standard quaternion Gaussians on the vertices of the coarsest grid of spacing $s=H_0$. From this array form $V_s$ on the unit grid by the following linear interpolation, retaining values already on a coarser grid. In passing from spacing $2l$ to $l$, a child vertex averages its nearest $2l$-grid corners with equal weights. In each coordinate already on the parent grid there is just one choice, otherwise the two new neighbors are equally weighted. Transport each parent value to the child frame by left multiplication by the word **from child to parent**, in coordinate order along edges of length $l$. Use only the needed portion in the lift.

At fixed field and offset, each interpolated value is a sum of left quaternion multiples of the initial Gaussians. Write $\|V\|_g$ for the square root of the sum of squared coefficient norms, its standard deviation per real component. The triangle inequality gives $\|V\|_g\le1$. For a unit link $e:x\to y$ we have
$$
 \|V_s(x)-U_e V_s(y)\|_g
 \le C\left(\frac1s+\sum_{l<s}\frac{a_l(x)}l\right).                       \tag{21}
$$
The sums over scales here and below are dyadic. To verify (21), consider an edge in the $l$ grid during the interpolation, using the straight edge transporter of length $l$. Couple the two corner selections with identical choices transverse to the edge. In its own axis one endpoint already has a parent coordinate and the other is a midpoint. Half the time the selected parents coincide and half the time they are adjacent in the $2l$ grid. In the latter case insert the straight parent edge to compare the two paths. The resulting loop consists of the child edge, two paths of at most four grid edges each and at most two grid edges along the parent link. Reducing an axis word of length at most eleven by sorting the axes then cancelling opposite steps uses at most 121 square interchanges. In these particular loops all vertices of the original paths lie in the same parent cell. Equivalently one may bound locations during the sorting as follows. Start the loop at the first child, whose distance from the original $x$ is less than $l$ by the sum of the earlier displacements. Every partial sum in each coordinate lies between minus and plus half the loop length in grid steps, even after reordering since the word closes. Thus all used squares have low corners within $12l$ of $x$. Each interchange changes the word by at most $a_l(x)$. The child difference in coefficient norm is at most $121 a_l(x)$ plus half the maximum parent difference among the possible adjacent parents. For the next step one may always follow the parent of the first child as the starting vertex, with displacement at most $l$. At the initial grid an edge difference costs at most two. Iteration proves (21).

We also need a lower bound on the standard deviation before normalizing. Call $x$ good when $a_l(x)\le C_3 L_\beta l/\sqrt\beta$ at every dyadic $l<s$. At each good $x$ we have
$$
 \|V_s(x)\|_g\ge 1/8 .                                                       \tag{22}
$$
To prove this, expand the successive interpolations as an average over paths from $x$ to its possible $s$-grid ancestors. At each scale $l$ a reached vertex is within strictly less than $l$ of $x$ and has at most two possible coordinates per axis. Thus there are at most 16 ancestors. Two paths ending at the same ancestor have transporter difference at most $256\sum_{l<s}a_l(x)\le256 C_3 L_\beta H_0/\sqrt\beta\le1/2$. For the comparison connect their vertices at each scale by the straight coordinate-order path on that grid. Each coordinate of two such vertices differs by at most one grid step. At the next scale connect again. In the finer units the connecting words have lengths at most four and eight, and the two climb words have length at most four each. They form a loop inside the coordinate box of points at distance less than $2l$ from $x$, of length at most 20. To fill it, move each vertex of the loop to a fixed corner of that box in grid coordinates by the same coordinate order. The box of the loop vertices has at most three grid steps in each axis. Comparing the corner paths at the ends of a single edge uses at most nine elementary squares by the segment commutation of §4. This gives at most 180 squares per loop, all within $8l$. Summing the chord errors (allowing 256) across the scales cancels the connectors by the triangle inequality and invariance under left and right multiplication. The first and last connectors are trivial. If an ancestor carries path weight $p$, its Gaussian coefficient consequently has norm at least $p/2$. The sum of these weights is one, proving (22) by Cauchy.

### Regression and the final comparison

Set $g_x=V_s(x)/|V_s(x)|$ with an arbitrary unit value at a zero. At a good starting vertex $x$, the Gaussian identity (9) applies after dividing both $V_s(x)$ and $U_e V_s(y)$ by $\|V_s(x)\|_g$. Their cross covariance is still a left multiplication and only the first variable needs to be standard. If the second variable has zero variance, the trivial squared bound four also satisfies the resulting inequality since the normalized difference has variance one per component. Thus by (21), (22) and Cauchy,
$$
 E_{\rm Gauss}|g_x-U_e g_y|^2
 \le C\left(H_0^{-2}+J_0\sum_{l<H_0}a_l(x)^2/l^2\right).
$$
At every other starting vertex use four. Summing over all involved links, with at most four positive links per starting vertex, (20) gives
$$
 E\sum_{e=(x\to y)\in\mathcal E}|g_x-U_e g_y|^2
 \le C R^4 \left(H_0^{-2}+J_0^2/\beta+J_0\beta^{-18}\right)
 \le C R^4 L_\beta^2/\beta .                                               \tag{23}
$$

Use the rotations of §5 with independent offsets and initial arrays in each replica, taking caps of radius $1/H_0$. The reference rotations are independent Haar and only the trial rotations read the field. Their total relative entropy at one cut is at most $C R^3 L_\beta$. The cap errors add at most $C R^4/H_0^2$ to the sum of mean link defects in (23). Averaging over the cuts with the face and incidence counts of §5 costs at most $C\beta/R$ times these sums. Both directions of the resulting comparison are bounded by $C R^3 L_\beta^2$, as asserted in (13).

This improves the price of the normalized contact and partition estimates for both growing signs. It still leaves surface growth. Neither a fixed physical price nor the conditional site estimate follows from this comparison.
