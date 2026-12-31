# Signed occupation exchange under a joint change of the six incident faces

The target is [the occupied exchange (8)](SignedOccupiedWilsonExchangeAndSixCouplingContact_B75A.md) on the [fixed-base schedule](Aperanton/PhysicalWilsonTraceOnTheSignedTwoLoopSchedule4D.lean), at $0.0099975$. The following estimates are for the actual periodic Wilson laws. They cover restricted ranges. The unrestricted first-crossing bound remains open.

## A single reflection plane for the whole star

Use the orientation and trace convention of [the Ward calculation, §3](../../DOCS/WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md). For $X=H$ use periods $(N,2N,2N,2N)$ and for $X=F$ use $(2N)^4$. The total $X$ integrates $\exp(t\mathcal S)$ against product probability Haar on positive links, with $\mathcal S$ the sum of the six positively based plaquette traces per site, each $\chi=2\operatorname{Re}$. At a positive link $e$ set $x=tT_e$. Here $T_e$ is the sum of its six incident traces. Starting the loop at $e$ after reversing it when necessary gives $T_e=2U_e\cdot S_e$ with the inverse returns summed in that field's frame. In particular $|x|\le12t$ for $t\ge0$.

For a direction of extent $2m\ge4$, translate the link base to coordinate $m-1$ in that direction. Both faces in each transverse direction cross this plane. The negative-side face changes its base in the transverse coordinate only. [The first module](Aperanton/JointSixFaceTiltOfTheWilsonOccupation4D.lean) uses this geometry in the [joint Gaussian domination theorem](Aperanton/ReflectionPlaneGaussianDominationAndBianchi4D.lean) with crossing couplings $yt$ on those six faces and $t$ elsewhere, for $y\ge0$. Set
\[
 W_y=e^{(y-1)x},\qquad R_X(y)=E_{X,t} W_y,\qquad J_X(y)=E_{X,t}[W_y yx/2].
\]
For $0\le\theta<1$ the estimate is
\[
 E_{X,t}[W_y e^{\theta y(12t-x)}]\le (1-\theta)^{-12} R_X(y).
\]
The exponent twelve is six faces times two from the quaternion embedding. The denominator inside the domination theorem is the **changed** partition $X R_X(y)$. The outside $X$ is the original one. The tilt depends on the marked link, which is integrated with the tilt throughout. The proof uses full boxes, so both cuts and their joint bridge remain integrated. There is no assertion about a fixed exterior and no factorization of the faces.

The linear lower bound on the exponential followed by the right derivative bound at zero gives
\[
 0\le6ytR_X-J_X\le6R_X.
\]
Taking the initial coupling to be $t$ and $\theta=1-y$ gives, for $0<y\le1$,
\[
 0<R_X(y)\le b_t(y):=\min(1,y^{-12}e^{-12(1-y)t}).
\]
The cap one follows from even projection after deletion. This uses only the central flip of the marked link.

## Signed exchange and the retained last coefficient

Let $p_a^X=E_{X,t}[e^{-x} x^{2a}/(2a)!]$, $k=\lceil5\log N\rceil+1$, and $P_X(z)=\sum_{a<k}p_a^X z^a$. Set $C_X(z)=\sum_{a<k}a(a+1)p_a^X z^a$, $D=C_H P_F-P_H C_F$. For $p_y^X(a)=y^{2a}p_a^X$, the [finite primitive](Aperanton/SignedWilsonExchangeInsideTheChangedStar4D.lean) is
\[
 \int_0^{y^2}D(z)\,dz=y^2 K_k(p_y^H,p_y^F),\qquad
 K_k(p,q)=\sum_{b<a<k}(a-b)(p_a q_b-q_a p_b).
\]
This keeps the $+a$ contact, the last level and the outside $y^2$. The full occupation mass and first moment at $y$ are $R_X,J_X$. In $J_H R_F-J_F R_H$ the two terms $6ytR_H R_F$ cancel exactly. The two remainders are both in $[0,6R_H R_F]$ before subtraction. The lost mass and first moment in each law are bounded by $\epsilon=e^{36t}/16^k$ and $24t\epsilon$, respectively, by the series at four times the argument. Each product loses between zero and $30t\epsilon$. The sign is retained through subtraction, giving
\[
 \left|\int_0^{y^2}D(z)\,dz\right|\le y^2(6R_H R_F+30t\epsilon).
\]

The associated kernel $\mathcal K=\int_0^1zP_H P_F\,dz$ obeys
\[
 \frac{1-4\epsilon}{12t+2}\le\mathcal K\le\frac1{12t-23}\qquad(t\ge2).
\]
For the upper bound, $s=(1+z)/2$ satisfies $z\le s^2$, so $P_X(z)\le R_X(s)\le\exp((6t-12)(z-1))$ using $-\log s\le1-z$. Use $z\le\exp(z-1)$ for the remaining factor. For the lower bound apply $d^2/r\ge 2d-r$ with $d=12t+2$ and $r=a+b+2$ to each positive product coefficient. The product mass is at least $1-2\epsilon$ and each first moment is at most $6t$. Thus $t\mathcal K$ tends to $1/12$ along the schedule. This determines the scale of the positive kernel only.

## Direct integration and the gap

Write $B_y$ for (8) with each inner integral stopped at $y^2$. The [outer integral](Aperanton/IntegratingTheSignedWilsonStarExchange4D.lean) has density $N^4\sum_\mu\int_0^{y^2}D_\mu(z)\,dz/(4t\sigma)$ with $\sigma=\sqrt{\exp(A/2)-1}$ and $A=2\log H-\log F$. At $y=1$ it is precisely the original signed balance. On the source strip $0.035\le A\le0.10$, $0.32957\le l\le t\le u\le0.19\log N$, $u-l\le1/6$, $N$ even and $N\ge2^{22}$, one has $\sigma\ge0.13$, $\epsilon\le1/(16N^7)$, hence
\[
 |B_y|\le\frac{6N^4}{0.13l}\, b_l(y)^2 (u-l)+10^{-18}.
\]
In particular $|B_1|<0.0099975$ if $N^4(u-l)\le0.0002166\,l$. The established complete-crossing cost $>0.01132249$ forces $N^4(u-l)>0.0002453\,l$ on any such crossing.

For each fixed base $2^{22+j}$, every $i\ge200(22+j)$ has $\log N\ge1024$ and $l\ge0.184\log N$. At $y=1/16$ the two suppressions together give $N^4 b_l(y)^2\le 2^{96}e^{-0.14\log N}\le2^{-80}$. Thus $|B_{1/16}|<2\cdot10^{-18}$ on the entire admissible width. This covers $0\le z\le1/256$. It leaves the region $1/256<z\le1$ at those heights and the unrestricted widths at earlier heights. At $y=1$ both ratios equal one. The upper bound proved here then grows as $N^4(u-l)/l$. The angular and signed identities do not supply the missing inverse volume in the difference of the two normalized occupations.

These statements concern the wider strip. They use no averaging over histories, no geometric swap of a three-versus-three split, and no hypothesis from (11). They establish no continuum limit or physical mass gap.


## Occupied pairs at the original coupling

There is also an estimate for the determinant at $y=1$ that is independent of stopping the inner integral early. Write $L=\log N$ and $B^{[d]}$ for the same integral with just $b<a<d$. The Lean proof includes interval integrability for every partial sum and activation. The original $H,F$ are kept even for these sub-sums. For the low indices, the auxiliary activation $1/64$ gives for either box
\[
  \sum_{a<d} p_a^X
  \le 2^{12d}R_X(1/64)
  \le b:=2^{12d+72}e^{-12(63/64)t}.
\]
Each of the two nonnegative products of first moment and mass belongs to $[0,db^2]$. Subtracting them costs at most $db^2$. If $100d\le L$, $L\ge1024$ and $l\ge0.184L$, then
\[
  \log(N^4 b^2) \le (4+0.24\log 2-24(63/64)0.184)L+144\log 2
  \le -80\log 2.
\]
Since $d\le t$, the absolute rate is at most $2^{-80}/0.13$. Integration gives $|B^{[d]}|<10^{-20}$.

For $D\le k$ satisfying $2.77D\ge4L+36u+70$, the high terms have $N^4 e^{36t}/16^D\le 2^{-100}$. Apply the signed loss estimate at $D$ and $k$ against the same complete first moment. Thus $|B_m-B^{[D]}|<10^{-26}$ throughout the original strip whenever this index condition holds, including at earlier steps.

For every $j$, every $i\ge200(22+j)$, and every candidate interval at that step, take $d=\lfloor L/100\rfloor$ and $D=\lceil4L\rceil$. The theorem `central_pairs` proves
\[
 \left|B_m-N^4\int_l^u\frac{\sum_{\mu}\sum_{d\le a<D}\sum_{b<a}
 (a-b)(p_a^\mu q_b^\mu-q_a^\mu p_b^\mu)}{4t\sigma}\,dt\right|<2\cdot10^{-20}.
\]
Here $p$ is the half box and $q$ the full box. The smaller index $b$ still starts at zero. To establish (8) by this estimate one needs the middle integral including its prefactor to be at most $0.0099975-2\cdot10^{-20}$ and a separate bound at earlier steps. This error and the initial $z$ segment are overlapping estimates. They are not two disjoint deductions from the exchange. A genuine complete crossing would force the middle integral above $0.01132249-2\cdot10^{-20}$ at the indicated heights.


## A uniform interval with no candidate lower endpoint

The [initial-interval proof](Aperanton/AUniformInitialIntervalBeforeAnySignedWilsonStarCrossing4D.lean) uses the [centred walk table](Aperanton/EveryCouplingOfSU2FromZeroToTheFirstRungIsCold4D.lean), the [square-root slope](Aperanton/ColdSublevelSuperExpSlopeAndFeynmanHellmann4D.lean), [mirror doubling](Aperanton/CommonWilsonSeedAndColdDoublings4D.lean) and the [independent-start calculation](Aperanton/AllTimesForTheCenteredWilsonTransferAtOneColdBox4D.lean). These have the same fundamental trace and coupling as the occupation problem.

At $b_0=0.32957$ use the spin level $0.1618759\le T\le0.1619$ and $\rho=1$. Adding the square root of the pairs bound to the trace allowance and subtracting the floor gives
\[
 1.0003(1+0.41305)-1-(237.6-45.88)T^4
 \ \in [0,0.281832].
\]
Its square is below $0.07943$. The projected trace at time two consequently costs at most $1+0.07943$. Apply the quadratic exponential lower bound at $0.15288/16$ and take the eighth power, giving $1+0.07943\le e^{0.15288/2}$. The exact normalized trace theorem yields $A(2,b_0)\le0.15288$.

For $n=2$ the square root of $A$ has Lipschitz constant $1536$. Transport $0.391$ for $0.00000175$ to get at most $0.393688$. Its square is below $0.154991$. Mirror doubling now gives $A(4,t)\le 6.4(0.154991)^2\le0.39212^2$. Move the side-four square root with constant $24576$ another $0.00000006$. Thus $A(4,t)<31/200$ up to $0.32957181$. Six doublings reach $A(256,t)<1/10$, and two more give $A(1024,t)\le49/6250$. At earlier couplings through $0.32957$ the closed-interval seed supplies the same conclusion.

This proves $A(2^{22+j+i},t)\le49/6250$ for every $j,i\ge0$ and $0\le t\le0.32957181$. The lower equality in a candidate first crossing forces $l>0.32957181$. On any spatial cube of side $2H$ with $H\ge1024$, the exact excited trace for integer period $p\ge H$ is at most $((28/125)^2)^{p/1024}$. The independent-start probability on the original wider box is at least $0.99999$ at scale at least $2097152$, with the event and draws of [the vacuum calculation](../../DOCS/WILSON_VACUUM_AND_THE_BOXES_BELOW_A_FAILED_OVERLAP_20261227_6F42.md). The initial exclusion does not cover the full first step.
