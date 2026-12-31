# The shared Wilson record and finite signed angular tests with the full denominator

27 December 2026. Paper proof continuing [the tree-end argument](TheExactWilsonPinStabilizerAndZeroSignedVisitsAtTreeEnds4D.md) at 5c5989682b. I specify what is glued in each experiment, give the residual scalar tests and price the truncation for all eligible prefixes.

## 1. Pins and shared records

Keep the geometry and signed $P_u$ of [the two experiments](TestingBothSignedEndsOfTheWilsonStripBySmoothNearWallFunctions4D.md#L19). In [the original product of fillings](IntegratedWilsonWallDensitiesAndTheLossOfSignedScalarsInDisjointChambers4D.md#L25) there is one free field per origin. The anchor exterior $y_{*i}$ and comparison exterior $y_i$ are prescribed parameters, not two independent fields glued at some links. The two crossing exponents are functions of the **same** free field. In the $u$ orientation the exponent relative to the anchor is $uS_i+(1-u)\Delta_i$, and the divisor is the anchor expectation of its exponential. Use a single gauge per filling fixing both exterior assignments. The torus experiment has a single field, with one divisor for the aggregate.

The mask [ballLinkPred](Aperanton/UVCompositeOperatorLocalization4D.lean#L371) selects bases within $b=\lfloor4R/5\rfloor$. On either exterior mask the complement has base radius at least $b+1$, hence terminal radius at least $b$. At a seam this remains true by the triangle inequality for cyclic distance on the changed coordinate and taking the maximum. Near vertices have radius $a\pm i_0$ with $a=\lfloor3R/5\rfloor$ and $i_0=\lceil R/14\rceil$. Even $a+\lfloor R/12\rfloor\le b-1$ eventually. All incident fixed edges are therefore excluded. In a product of distinct boxes use this test in the appropriate copy, on the torus use disjoint neighborhoods. The common stabilizer equations, the transported-loop conjugations, covariance of the coordinate sigma fields and invariance of both gradient forms are proved in [§§1–2](TheExactWilsonPinStabilizerAndZeroSignedVisitsAtTreeEnds4D.md#L5). The following are additional requirements when a record is shared.

* In [the two-branch representation of (80)](ElectricFaceTestsAndTheSignedWilsonCoefficientsAtPositiveEnergy4D.md#L1158) and (83), $C=Y_0$ is **all** initial near tangents in both collars of every origin. It is drawn once at the actual marginal. The two strips are sampled independently conditional on this same $C$. If $p$ is the joint strip density, the density against Haar on $(C,z_1,z_2)$ is $p(C,z_1)p(C,z_2)/p_C(C)$, $p_C(C)=\int p(C,z)\,dz$. Equivalently each fiber has its own $p_C(C)$ divisor and the shared record contributes one numerator. The same description with $k$ branches has power $k-1$ in the divisor. Given an initial strip, all transitions and the normalized extension at the terminal strip are separate per branch. A spectral cutoff itself is not a sampling kernel.
* For that experiment a near gauge moving $C$ acts **diagonally** on the shared links, with the same induced transformation in all branches. The full density is invariant and $p_C(gC)=p_C(C)$ by changing free variables. The conditional kernel at $C$ is carried to that at $gC$. All subsequent parity heat kernels intertwine this same fixed action by invariance of their forms. Terminal extensions have the same covariance by their conditional quotients. At a *fixed* $C$, use only rotations fixing every one of its edges. Extensions differing by such stabilizers can be performed separately. If we instead average a single near test against a gauge invariant function as in [the dual calculation](SharingTheLowBandAndTheGaugeRestrictionOnTheWilsonTest4D.md#L30), invariance is used before disintegrating at a fixed value, or diagonally in this product. There is no claim that independent rotations moving the shared record preserve a gluing.
* In [the midpoint experiment](TwoActualConditionalProjectionsAndADelayedWilsonCurrent4D.md#L5) the second observation is $(i,t,z')$, the chosen parity, shared time and full intermediate configuration. Conditional on this triple, the incoming configuration and an independently drawn continuation have kernel $S_{i,t}(z',\cdot)$ by reversibility. Its unchanged coordinates are **pins**. A gauge moving the midpoint acts diagonally on both steps. A separate action must preserve the midpoint kernel at that observation. These two conditional projections are unrelated to multiplying by a latent detour flag.

## 2. What is glued in a predictive square

At a fixed $u$, hold the past $C$ including the chosen predictable edge $e$, independent coins and every previous disclosed value. The rule must not have seen $e$ or future links. Write $z$ for the undisclosed field except $q=U_e$. The conditional density before drawing $q$ has the form
$$
 \xi_C(dz) k_z(q)dq,\quad
 k_z(q)=e^{2\beta q\cdot v_z}/Z_z,\quad
 Z_z=\int e^{2\beta q\cdot v_z}dq,\quad p(q)=\int k_z(q)\xi_C(dz).
$$
The law $\xi_C$ includes $Z_z$ in its numerator and the integral of that numerator in its denominator. It is not obtained by deleting the row. The full stars at the original visits are free and miss the source and changed crossing terms. Write $A(z)=(T-P_u T)1_G$, $G$ either $|v_z|>s_0$ or its complement, $s_0=1/10$ or $1/4$. Then $A$ omits $q$, $\bar A=\xi_C A$, and
$$
 D(q)=\int (A(z)-\bar A) k_z(q)\xi_C(dz),\qquad
 \mathcal D(C)=\int \frac{D(q)^2}{p(q)}\,dq .
$$
Here the global centering precedes the flag, and the second subtraction is the exact prediction before this visit. Neither can be dropped.

The two-copy representation of this last square draws $q$ **once** from $p(q)dq$, then draws $z,z'$ independently with kernel $\xi_C(dz) k_z(q)/p(q)$. The product of the two centered tests has mean $\mathcal D(C)$. In base coordinates the two kernel factors leave exactly **one** divisor $p(q)$ after the shared draw. At the pre-visit prefix a rooted tree rotation fixes $C$ and sends $q$ to $hq$ or $qh^{-1}$. Apply it in the single-copy integral, or diagonally on the two replicas with the same new $q$. At fixed $(C,q)$ a separate rotation must also fix $q$. This distinction gives precisely the tree-end cancellation, without transporting just one copy to a different fresh value. Branch-dependent choices tied to the newly observed value are not used to prove conditional Haar invariance.

## 3. Remaining scalar tests

If $x,z_0$ are the endpoints of $e$ in the same tree of previously disclosed links, let $W$ be the path product from $x$ to $z_0$. The rotations preserving that tree induce conjugation of $qW^{-1}$ by an arbitrary root rotation. Hence $D,p$ are functions of $r=\operatorname{Re}(qW^{-1})$ alone. Other components may have cycles. With the same symbols for the resulting functions, the exact price is
$$
             \frac{2}{\pi}\int_{-1}^1\frac{D(r)^2}{p(r)}\sqrt{1-r^2}\,dr .
$$
The measure is the unit three-sphere marginal, with its Jacobian. When $e$ joins distinct unanchored cyclic components, the two central signs still act independently on the pre-visit record. In particular $p,D$ are even in $q$. If each component has one independent noncentral loop, let $a,b$ be the unit imaginary axes transported to the respective endpoints. The centralizers are their two quaternion circles. The functions then depend only on $r=a\cdot(q b q^{-1})$. Indeed rotations about $a$ are transitive on each latitude, and the fiber over a direction is a right coset of the circle fixing $b$. Haar induces $dr/2$ here, since the direction is uniform on the two-sphere. Degenerate latitudes are allowed. If a component has only central holonomies its root stabilizer is the full group and the joining price vanishes. None of these scalar reductions assumes independent staples. With more cycles one must retain the actual common centralizer, possibly only the center.

## 4. A finite angular truncation with uniform error

Put $s=12\beta$ in full-trace convention. For every $z$, $|2\beta q\cdot v_z|\le s$. Take integer $m\ge\max(2,10s)$ and replace the exponential in the row **numerator** by its Taylor polynomial through degree $m-1$, then normalize that polynomial by its own Haar integral to obtain $k_{z,m}$. For a scalar argument $x\in[-s,s]$ the relative Taylor error is at most
$$
 e^{2s}s^m/m!\le e^{2s}(es/m)^m\le e^{-m}.
$$
Use $\log(m!)\ge\int_1^m\log v\,dv$ and $\log 10>2.2$. This includes $s=0$ directly. The polynomial is strictly positive and the same relative error holds for its integral. Thus $|k_{z,m}/k_z-1|\le 2e^{-m}/(1-e^{-m})\le3e^{-m}$. Define $D_m$ by replacing $k_z$ in $D$ only, keeping the exact $\xi_C$, $\bar A$ and the **full original $p$** in the price. In particular there is no alternate path law. We have
$$
 \int D_m\,dq=0,\quad
 |D-D_m|\le6H e^{-m}p,\quad
 \left|\sqrt{\mathcal D(C)}-\left(\int D_m^2/p\right)^{1/2}\right|
       \le6H e^{-m}.                                                    \tag{1}
$$
Here $H=C_H nR^5$ bounds the global centered score, $|A-\bar A|\le2H$, and $\int p=1$. All Haar identities survive the truncation by endpoint covariance and separate row normalization. In particular the zero mode of the polynomial **numerator** vanishes, including at a tree end where the whole polynomial is zero. A weighted quotient $D_m/p$ need not be a finite harmonic expansion.

For a fixed branch the coefficients are the true signed posterior moments
$$
  \frac{(2\beta)^j}{j!}\int
        (A(z)-\bar A)\frac{v_z^{\otimes j}}
          {\int\sum_{i=0}^{m-1}(2\beta u\cdot v_z)^i/i!\,du}\,\xi_C(dz),
       \quad 0\le j<m .
$$
Contract with $q^{\otimes j}$ and sum **before** squaring. The monomial of degree zero need not vanish by itself. The absence of a constant spherical harmonic concerns the full polynomial including its traces. For a first closure in a tree the polynomial is a polynomial of degree at most $m-1$ in the real coordinate, since conjugation averaging pairs imaginary components and their squared length is $1-r^2$. Between two components all odd terms cancel by the center.

Finally use the triangle inequality in the direct sum over visits and the integral over the original prefix distributions and $u$. Take one norm on all these variables. If the number of candidate visits is at most $B$ in total, the difference of the two square-root prices is at most $6H\sqrt B\, e^{-m}$. One can replace $B$ by the integrated expected bound on remaining visits from [§4 of the tree argument](TheExactWilsonPinStabilizerAndZeroSignedVisitsAtTreeEnds4D.md#L48) when its assumptions hold. For six original lists use $B=3840 nR^3$ at fixed-tuple onset. Taking $m\ge\max(2,120\beta,\log(6H\sqrt{B/n}/\varepsilon))$ pays at most $\varepsilon\sqrt n$, with only logarithmic degree at fixed tuple. Adding $\gamma R$ to that degree buys the extra factor $e^{-\gamma R}$ in this approximation. The same numerical bound works for all eligible prefixes, signs, exteriors and parameters at the given cutoff. It does not transfer an exceptional event to another law or yield the exponential tails for the common ordinary event. The integrated squared price of the remaining signed moments with the true denominator still needs an order-$n$ estimate.
