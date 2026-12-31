# Saturation and normalized pressure of the growing Wilson electric–magnetic sources

27 December 2026. Integrated Ring, III/master. Paper proof for both signs. This sharpens the energy interval, pressure and entropy estimates in [Entropy of the two growing heads](EntropyOfTheTwoGrowingWilsonHeadsBeforeAndAfterProjection4D.md#L11), here called K, at `facdf2d5f8eeaf9151b2e45089dbad528d53274e`. The source, ordinary centering and final tests are [E §§1, 8](ProjectedWilsonHeatBathAndThePriceOfRoughContactRows4D.md#L9) at `34af929792045badd73e408e0a35fc22c7490bbe`. The statement below also covers the entire contact held at an arbitrary value. It leaves the order-one comparison between different contacts open.

## 1. Result

Take the internal edges of $\Lambda=z+\{0,\ldots,M\}^4$, $M=\lfloor R/2\rfloor+1$, $d=M^4$. Wilson uses product probability Haar on unit quaternions with density proportional to $\exp(2\beta\sum_p\operatorname{Re}U_p)$. Write $\mathcal Q$ for the sum of $|1-U_p|^2$ on internal positive faces. In a gauge with the temporal links equal to one on the open cube, at each of the $d$ bases of the source let
$$
 A_j(x)=U_1^{j+1}(x)(U_1^j(x))^{-1},\quad B_j(x)=U_{kl}^j(x),\qquad
 E_h=8\,\operatorname{Im}A_j\cdot\operatorname{Im}(B_{j+1}-B_j).
$$
The pairs $(k,l)$ are $(1,2),(2,3)$ for F112, F123. In the original field the later face is transported by the positive temporal link. Fix $\epsilon=\pm1$ and put
$$
 F=\sum_v F_v=\sum_v(16-\epsilon E_h(v)),\qquad
 S=\lambda(16d-\epsilon d\,\mathsf W E_h(0)-F),\qquad \lambda=32R/c_h .
$$
Here $\mathsf W$ is the ordinary periodic probability, $c_h>0$ fixed. No posterior recentering is made.

For sufficiently large $\beta$, $w\ge\beta^2$, $M\ge 2\lceil\beta\rceil$ and $\log w\le M$, the **normalized** price obeys
$$
 \mathcal F(w):=-\log\mathbf E_{\rm base}e^{-wF}
 = \beta e_h d+3d\log(w/\beta)+O(d),\qquad
 e_{112}=4,\qquad \boxed{e_{123}=8-2\sqrt2}.                             \tag{1}
$$
The constants are absolute. The base can be the ordinary filling at every fixed outside of the internal edges (with the undeleted crossing faces), or any mixture of such fillings. Thus it includes all the bases of K (2), also at fixed contact and with the mixed outer action. A positive exterior weight or a positive-probability retention determined off the internal edges just changes the mixture. Hard pins or evidence depending on internal edges require another argument.

Take a periodic side $N>8R+8$ for this application. The estimate is local and independent of larger volume. In E §1 take $4\mid N$, the stated two-loop schedule $\beta=c_1\log R+(51c_1/121)\log\log R+O_\delta(1)$, $c_1=11/(6\pi^2)$. Its fixed head, sign and $\delta$ give (1) eventually at $w=\lambda$ and throughout $\beta^2\le w\le\lambda$. For a fixed tuple, labels and separation $\delta$, take an onset so $a_m d_\infty\ge\delta/3$ makes all the lifted cubes disjoint without a common face. Other core sources are then exterior to each cube. All conclusions apply at that common cutoff and later, including simultaneous choices of signs.

## 2. The transverse energy at saturation

By K (6), $F_v$ controls the squared real parts of $A_j,B_j,B_{j+1}$ and $|B_j+B_{j+1}|^2$ up to absolute factors. In particular 01 and the present magnetic plane supply $4d-C\sqrt{dF}$ in energy. With F123 define $\theta_e\in[0,\pi]$ to be the angular distance between a direction 2 or 3 edge on successive slices in time gauge. These are the angles of the corresponding temporal plaquettes. On each 23 face, telescope its four factors and use the spherical metric. The sum of those four angles is at least
$$
 {\rm dist}(B_j,B_{j+1})=\pi-{\rm dist}(B_j,-B_{j+1})\ge \pi-C\sqrt{F_v}.
$$
For $g(\theta)=2-2\cos\theta$, $b=\pi/4$,
$$
 g(\theta)\ge g(b)+\sqrt2(\theta-b)+(\theta-b)^2/100 .
$$
Indeed the quadratic remainder coefficient is $\int_0^1(1-s)2\cos(b+s(\theta-b))\,ds$, decreasing on this interval of $\theta$. At $\pi$ it equals $(4-g(b)-3\pi\sqrt2/4)/(3\pi/4)^2>1/100$. Each temporal edge cost occurs at most twice. Set
$$
 G_{123}=\mathcal Q_{12}+\mathcal Q_{13}
             +\frac1{200}\sum_v\sum_{e\in\partial(23)_v}(\theta_e-b)^2,\qquad
 G_{112}=\mathcal Q_{02}+\mathcal Q_{03}+\mathcal Q_{13}+\mathcal Q_{23}
$$
using all internal faces for each subscript of $\mathcal Q$. We have proved simultaneously
$$
 \mathcal Q\ \ge\ e_h d+G_h-C\sqrt{dF}.                                    \tag{2}
$$

Here is an attaining field up to the surface of the open cube. Use a fixed circle with angles in radians. At spatial coordinate $(x_1,y,z')$ set $\sigma=(-1)^{y+z'}$. All time links are one. Alternate the following spatial slices, starting with $U$.
$$
\begin{array}{c|rrr}
 &1&2&3\\ \hline
 U&0&0&-\epsilon y\pi/2\\
 V&\pi/2&\sigma\pi/4&-\epsilon y\pi/2-\sigma\pi/4
\end{array}                                                               \tag{3}
$$
The change in the 23 angle is $\sigma\pi$, since both transverse shifts reverse $\sigma$. Thus $B_U=-\epsilon i$, $B_V=\epsilon i$, $A=i$ on even steps, and the reversed step also has $\epsilon E_h=16$. The 12 and 13 angles vanish. The 02 and 03 angles have absolute value $\pi/4$. The six costs at a bulk base sum to $4+2(2-\sqrt2)$. This proves equality in the limiting F123 cell problem of K §3 by restricting (3) to two slices. For F112 use the field of K lines 83–89 with $a_j=(-1)^{j+y}\pi/2$, angles $(-a_j/2+1_{\epsilon=-1}\pi y,0,0)$. The 01 and 12 angles are $a_j,-\epsilon a_j$ and all others vanish. In both constructions $F=0$ and $\mathcal Q=e_h d+O(M^3)$.

## 3. Upper bounds on integrals and the ordinary denominator

Deleting the crossing faces changes the log of a normalized ratio by $O(\beta M^3)=O(d)$ uniformly at every outside. Gauge away time links on the open cube after this deletion, as in K §2. Write $J(w)=\int e^{-wF-\beta\mathcal Q}dU$ in the remaining spatial product Haar. Each of the $3d+O(M^3)$ independent spatial increments along time costs a factor at most $C\beta^{-3/2}$ from its temporal plaquette. Conversely restrict all spatial links to chord $h_0=\beta^{-1/2}$ about one. This gives
$$
 \log J(0)=-\tfrac92 d\log\beta+O(d).                                       \tag{4}
$$
Here and below a Haar ball of small radius $r$ costs a factor between $c r^3$ and $C r^3$ by spherical volume. Equation (2) and $w\ge\beta^2$ give
$$
 J(w)\le e^{-\beta e_h d+Cd}\int e^{-w F/2-\beta G_h}dU .
$$
We can also halve the remaining $G_h$ coefficient and use $w F/4$ in place of $w F/2$. Use the product Haar coordinates of K (5)–(7). For F112 first use the 03 increments of direction 3, absent from $F$. For F123 keep 12, change direction 3 to the magnetic plaquettes at given 1 and 2, then integrate the direction 2 links along direction 1. **At each fixed direction 1 field** the 12 plaquettes along these lines have independent Haar coordinates by the same recursion (5) of K. The magnetic coordinates already selected have product Haar law independent of directions 1 and 2. Either retained plane gives at least $d$ factors $C\beta^{-3/2}$. The remaining $B_0,A_0,B_1,\ldots,A_{M-1},B_M$ chains give $2d$ factors $C w^{-3/2}$ by successive leaf integration. Consequently
$$
 J(w)\le \exp[-\beta e_h d-3d\log w-\tfrac32 d\log\beta+Cd].                \tag{5}
$$
The same upper bound holds with $wF/2+\beta G_h/2$ **added** in the original exponent, by absorbing $C\beta\sqrt{d F}$ in $wF/4+Cd$.

It remains to match (5) from below. Set $r=w^{-1/2}\le h_0^2$. For F112 restrict the directions 1 and 2 to chord $r$ about their targets and direction 3 to $h_0$. The source costs $O(w d r^2)$ by K (6), the 01 and 12 energies move by $O(dr)$ on their measured faces and all formerly flat planes cost $O(d h_0^2)$. Surface faces can always cost $O(M^3)$. This proves the lower bound because there are $d+O(M^3)$ links per direction and $\log w\le M$.

## 4. Lower volume at F123

Restrict direction 1 to chord $r$ of (3). We construct a set of direction 2 and 3 links of Haar measure at least
$$
 e^{-Cd} (h_0^3 r^3)^d                                                       \tag{6}
$$
on which every 23 face is within $C r$ of target and the **sum** of squared chord deviations of these links from (3) is at most $C d h_0^2$. We need a sum estimate because paying every individual phase drift by its worst case would change the power of $\beta$ in (6).

Work separately on each $(j,x_1)$ plane. Group its $M+1$ columns $y$ into consecutive groups of $n=\lceil\beta\rceil$ vertices, the last possibly shorter. First omit crossing direction 2 links from last to next first column. Call all other links of directions 2 and 3 regular. At regular links use
$$
 q=\sqrt{1-|u|^2}\,e^{i\theta}+u\,\mathbf j,\quad u\in\mathbb C,\qquad
 dq=\frac{d^2u}{\pi}\frac{d\theta}{2\pi}.
$$
Here $\mathbf j$ anticommutes with $i$. The formula for Haar follows from the two polar angles in $\mathbb C^2$ and the uniform squared radius in one coordinate. Independently restrict each $u$ to its disk of radius $h_0$. Let target phases have superscript $*$.

### Phases and the accumulated error

At each vertex of the first column of a group put $\phi=0$. At every other vertex take independent uniform $\phi\in[-h_0,h_0]$. For a regular oriented edge $(x,x')$ of direction 2 take $\theta_2=\theta_2^*+\phi(x)-\phi(x')$. This change from vertex phases after the initial pins has unit absolute Jacobian and is injective modulo $2\pi$ on these small intervals, by recursion. In direction 3 use the same formula plus an error $e_{y,z'}$. Take the initial error at the first column independently uniform on $[-h_0,h_0]$ for each row of edges. Given an error $e=e_{y,z'}$, the next error is
$$
 e_{y+1,z'}=e+\Delta+\tau,\qquad |\tau|\le r ,
$$
where all $\tau$ are independent centered uniforms on this interval, also independent of transverse coordinates and vertex phases. Choose $\Delta$ so that the real part of the 23 plaquette is zero before adding $\tau$. This choice uses only the four local transverse coordinates, vertex phases and $e$. The map from the noises to the new phases is triangular, translates each new noise interval at the fixed past and is injective modulo $2\pi$ by sequential recovery from the first column. Its volume cost is $r/\pi$ per regular square.

Here is the uniform justification of the root and the error bound. At next error $e+\Delta$, the real part of the face is
$$
 \left(\prod_{a=1}^4\sqrt{1-|u_a|^2}\right)\cos(\theta^*_{23}+\Delta)
       + P_2+O(h_0^4).
$$
The sum of vertex differences vanishes, as does the common $e$ on opposite sides. Terms with an odd number of transverse insertions are perpendicular to the circle. $P_2$ is bilinear in pairs of distinct transverse variables with smooth bounded trigonometric coefficients depending on the phases, using unit diagonal amplitudes. The remainder and its $\Delta$ derivative are bounded by $C h_0^4$ from the finite product. The derivative at zero of the cosine is $\pm1$. Thus there is a unique small root $|\Delta|\le C h_0^2$ by monotonicity on a fixed interval about zero, uniformly in the previous error. More precisely
$$
 \Delta=D_{y,z'}+O(h_0^2(h_0+|e|)),\qquad
 D_{y,z'}=P_2(\theta^*,u)/\sin\theta^*_{23}.                                \tag{7}
$$
For (7) use the mean value bound on the bilinear coefficients, setting $\phi,e,\Delta$ to zero in them and absorbing $O(h_0^4)$. After adding the noise the real part is bounded by $C r$.

In a fixed row each $D_{y,z'}$ has mean zero, is bounded by $C h_0^2$, and terms at column distance at least two are independent under these auxiliary product choices. Adjacent squares can share an edge. Thus a sum of $k$ consecutive terms has $L^2$ norm at most $C\sqrt k h_0^2$. In a group, numbering columns from zero and writing $a_k=\|e_{k,z'}\|_2$, iteration of (7) and the triangle inequality give
$$
 a_k\le h_0+C\sqrt k(h_0^2+r)+C k h_0^3+C h_0^2\sum_{l<k}a_l
       \le C' h_0+C h_0^2\sum_{l<k}a_l .
$$
Since $k\le n\le 2 h_0^{-2}$, induction gives $a_k\le C'h_0(1+C h_0^2)^k\le C''h_0$. These are bounds under normalized **parameter volume** before weighting. Hence on at least half that volume the total squared chord deviation of all regular links is at most $C d h_0^2$, by Markov on the single sum.

### Completing the squares and their orientations

Every regular face already has imaginary direction within $C h_0$ of its target, uniformly even without the squared deviation test. Indeed the diagonal term has argument $\theta^*_{23}+\Delta+\tau$ and the terms with transverse insertions have norm at most $C h_0$. At crossing columns both neighboring columns of direction 3 links are known. Take an initial crossing direction 2 link free and set successive crossing links by specifying the 23 faces within chord $r$ of target. With base $x$, this uses
$$
 U_2(x+\hat3)=U_3(x)^{-1}B(x)^{-1}U_2(x)U_3(x+\hat2)
$$
by K (9), a Haar isometry in $B$. All crossing links together cost at most $C d/n$ in squared deviations, regardless of their values.

Finally, **on links of directions 2 and 3 only**, apply an independent vertex rotation in each plane at each regular face base, identity at the other vertices. At each selected vertex take probability Haar in a chord cap of radius $L h_0$ about one for a sufficiently large fixed $L$. For fixed rotations this transformation preserves full product Haar of those links. Each 23 word is conjugated only at its base. For any previous choice in the good half volume the conditional probability of bringing a given regular word to chord $C r$ of target is at least $c r^2/h_0^2$. To see this, choose a conjugator of chord at most $L h_0/4$ taking its imaginary axis to target. Multiply on the left by an angle of length at most $L h_0/4$ in the target circle and a transverse rotation of size at most $c r$. In the local circle and two transverse coordinates these rotations occupy Haar volume at least $c' h_0 r^2$. The cap has volume at most $C h_0^3$. The real part was already $O(r)$, so the desired chord follows. The tests are independent in the rotations for the fixed field. Crossing bases have identity rotation. The squared deviation sum remains at most $C d h_0^2$ under every allowed rotation. Averaging this success probability against Haar restricted to the initial parameter set gives a lower bound for the Haar measure of the final event, by invariance at each fixed array of rotations. There is no assertion of invariance of the Wilson density under this partial operation.

For clarity, let $m$ be the number of all 23 squares and $m_g$ the regular count. The number of regular links is $l_g$ and $m_0$ counts initial direction 3 phases. Apart from $\exp(-Cd)$ the volume just obtained is bounded below by
$$
 h_0^{2 l_g}\, h_0^{l_g-m_g}\, r^{m_g}\, r^{3(m-m_g)}
       (r^2/h_0^2)^{m_g}
    = h_0^{3(l_g-m_g)} r^{3m}.
$$
Here $l_g-m_g$ counts all regular direction 2 links and the $m_0$ initial direction 3 phases. We have $m=d+O(M^3)$ and $l_g-m_g=d+O(M^3+d/n)$. Thus (6) follows by $\log w\le M$ and $\log\beta\le n$. The exponent does not charge both the variables of an entire face and the links solved from that face.

### The linear energy variation

It is essential to price the final rotated configurations. The temporal 02 and 03 faces in (3) have nonzero first derivatives. On a transverse square write $\xi_{j,e}$ for the $i$ component of the imaginary part of the link multiplied on the right by its target inverse. Use the four positive edges in boundary order, with incidence signs $s=(+,+,-,-)$. The first variation of the real part of $B_j$ is $-\sin\theta^*_{23}\sum_e s_e\xi_{j,e}$. The remainder is bounded by $C$ times the sum of squared link deviations there. Indeed telescope the product to first order, use $\operatorname{Re}(q-1)=-|q-1|^2/2$ on each relative link and observe that a single transverse insertion has zero real part. These bounds also hold for the unrestricted crossing links after enlarging $C$. Because $B_j$ is within $C r$ of target,
$$
 \left|\sum_e s_e\xi_{j,e}\right|\le C r+C\sum_e|U_e^j-U_e^{j,*}|^2 .
$$
In the four temporal costs above that square the linear terms sum to
$2\sum_e\sin(\theta_e^{j+1,*}-\theta_e^{j,*})(\xi_{j+1,e}-\xi_{j,e})$.
The four sine coefficients are one common signed factor times $s_e$ by (3), including reversed time steps. This bounds the linear sum by $C r$ plus both slices' squared deviations. The quadratic remainders have that same squared bound. Sum with weight one half over all squares, allowing $O(M^3)$ for missing multiplicities at the boundary. The 12 and 13 faces start flat and cost only squared deviations by telescoping. The 01 and 23 faces move by $O(r)$, so
$$
 \mathcal Q\le e_h d+C(d h_0^2+dr+M^3),\qquad F\le C d r^2 .
$$
The latter uses the sum of squares in K (6), including both time slices. With the direction 1 caps this proves the matching lower bound in (5). Equations (4) and (5), with crossing costs restored, prove (1).

## 5. What the tilted posterior actually pays

Let $P_w$ be the normalized law with factor $e^{-wF}$ over the specified base. The strengthened (5) divided by the lower bound, uniformly before any mixing of outside values, gives
$$
 E_{P_w}\exp((wF+\beta G_h)/2)\le e^{C d},
 \qquad P_w(wF+\beta G_h>2Cd+2s)\le e^{-s}\quad(s\ge0).                   \tag{8}
$$
In particular $w E_{P_w}F\le C'd$. In the physical range $\beta^2\le w\le\lambda$ it is also at least $c d$. Indeed compare (1) at $w$ and $Lw$ with $L$ a sufficiently large absolute constant. The difference is at least $(3\log L-2C_0)d$ for the absolute error constant $C_0$ in (1), and is at most $(L-1)w\mathcal F'(w)$ by concavity. The size condition for $Lw$ holds eventually. This proves, uniformly even at held contact,
$$
 c/w\le16-\frac{\epsilon}{d}E_{P_w}\sum_v E_h(v)\le C/w .
$$
These are signed statements on the **sum** of actual tilted sites. For $\psi_h$ subtract the original $\epsilon\mathsf W E_h(0)$ on the mean side. The estimate cannot be used to bound the ordinary centered site at the origin.

Use $C$ for all positive links based at periodic sup radius $\lfloor3R/5\rfloor$ about the source origin $z$. For $\lambda=32R/c_h$, at the maximizing exterior $y_*$ of E for this sign, tilt the ordinary law $\nu_*$ by $e^S$. Compare with the ordinary law at any exterior $y$ beyond radius $\lfloor4R/5\rfloor$. For the whole filling, and separately for its disintegration at **each** value of the contact $C$ at radius $\lfloor3R/5\rfloor$, the tilted-first entropy is
$$
 D_{\rm full}\ \text{or}\ D_{\rm fiber}(c)
  = \beta e_h d+3d\log(\lambda/\beta)+O(d)
  = (3+c_1 e_h)d\log R+
     (51 c_1 e_h/121-3)d\log\log R+O_{h,\delta}(d).                           \tag{9}
$$
Indeed the normalizer has log $\lambda(16d-\epsilon d\mathsf W E_h(0))-\mathcal F(\lambda)$ and the same deterministic term cancels from entropy, leaving $\mathcal F(\lambda)-\lambda E_{P_\lambda}F$. The change in ordinary boundary costs at most $\operatorname{osc}D_y=O(\beta R^3)$ for $D_y=B_y-B_{y_*}$, the change of crossing log weights. This is the same argument as K §5 with (1), (8). Formula (9) identifies a second bulk term that cancels from the contact KL after averaging the fiber entropy against the **tilted starting contact**. It does not allow cancellation of the $O(d)$ error. For a simultaneous separated source, condition first on the exterior of the disjoint cubes to apply (1), (8) separately. The conditional integral factors. The joint normalizer is the average of this product, with one common exterior. Multiplying separately averaged normalizers would require another identity.

## 6. An absolute bound on the projected score over the actual mixed path

Keep K (1), with normalized full path $\nu_t\propto e^{(1-t)S+tD_y}\nu_*$, $A=D_y-S$ and $\mu=\nu_*^C$. Let $g_t=d\nu_t^C/d\mu$, $S_t=\partial_t\log g_t=E_t[A\mid C]-E_t A$. For every fixed $y$, both signs and heads on the schedule, let $B=C_*R^3(1+\log\beta)^2$ be the eventual bound of [the integrated ring comparison](ContactEntropiesFromWilsonStripsInAnAnnulus4D.md#L234), §§8–9. Then
$$
 \int_0^1\sup_{0\le s\le1}(E_s S_t^2)^{1/2}\,dt
 \le\int_0^1\|S_t\|_\infty\,dt
 \le C_{h,\delta}\sqrt{Bd}\log R .                                         \tag{10}
$$
The supremum norm includes every fixed contact. The bound is polynomial and $o(d)$, with no lower bound assumed on the same-time projected variance. It is an absolute comparison and gives no constant ratio to the same-time Fisher speed.

To prove (10), at contact $c$ let $p_c(u)=-\log E_{\rm inside,c}\exp(-uF)$, with the ordinary interior through radius $\lfloor3R/5\rfloor-1$. The interior and exterior are conditionally independent given this contact by the face geometry. Consequently the conditional $A$ mean at $t$ is the sum of the exterior $D_y$ mean, an irrelevant constant and $\lambda p_c'((1-t)\lambda)$. For every real $u$, $0\le p_c'(u)\le32d$, $p_c''(u)\le0$ and
$$
 |p_c(u)-p_{c'}(u)|\le B .
$$
The last inequality uses the ring through the interval $(M,\lfloor3R/5\rfloor-1]$ and the **same positive test** $e^{-uF}$ at both ends, as in the proof of K (14). It remains true at negative $u$. Fix $c_0$, put $p=p_{c_0}$, and sandwich the derivative by secants. For every $h'>0$,
$$
 \operatorname{osc}_c p_c'(u)
   \le p'(u-h')-p'(u+h')+4B/h' .
$$
Let $\alpha=\sqrt{B/d}<1/2$ eventually. On $[0,1]$ take $h'=\alpha$ and integrate, paying at most $64\alpha d+4B/\alpha$. On $[1,\lambda]$ take $h'=\alpha u$. The integral of the derivative difference there is at most
$$
 \big((1-\alpha)^{-1}-(1+\alpha)^{-1}\big)p((1+\alpha)\lambda)
 \le C\alpha d\log R .
$$
Indeed its integrand is nonnegative, so extend the interval to $[0,\lambda]$, change variables and use monotonicity, $p(0)=0$ and (1). The other cost is $4B\log\lambda/\alpha$. Changing variables back to $t$ proves (10) since the exterior term contributes at most $O(\beta R^3)$. No derivative of a moving optimizing contact was used.

For comparison the same-time length alone is at most $C_{h,\delta}\sqrt d\log R$. Let $\Psi(t)=\log\nu_*\exp((1-t)S+tD_y)$, so $\Psi''=\operatorname{Var}_t A\ge E_t S_t^2$. The chain rule for this exponential family gives $\int_0^1(1-t)\Psi''(t)\,dt=D_{\rm full}$ from (9). Cauchy up to $1-1/\lambda$ gives length at most $\sqrt{D_{\rm full}\log\lambda}$. On the rest use $\int\Psi''\le\operatorname{osc}A\le C\lambda d$ and Cauchy. This comparison requires no assertion that the full score approximates the observed one.

### Scope and checks

* Direct substitution of (3) on one periodic array of periods $(4,4,8,8)$ gives $\epsilon E_h=16$ at every base. Negating the sign of the change of the direction 3 link gives mean loss 16. Deleting $z'$ from $\sigma$ gives mean loss 8. Both changes preserve the six-plane energy, providing controls on orientation. I checked all 1024 bases for each of the two signs in quaternion arithmetic. Maximum absolute deviation for the unchanged field from the prescribed source and energy was below $2\cdot10^{-14}$. The analytic proof uses (3), independent of rounding.
* Formula (8) controls the source and the additional curvature cost inside the tilted cube. It does not bound the difference between coupled contact staples on two different fillings. The star exception with threshold $\beta/4$ in [the stopped row paper §5](StoppedRoughRowsAndDivergenceOfTheSignedWilsonScore4D.md#L123) fits only on free patches away from the source and the held boundary.
* K (13) keeps the signed cross-time covariance. The signed integral is bounded above by $2B$ from the ring theorem, stronger for that purpose than discarding its sign in (10). Neither estimate supplies a fixed upper price off ordinary exterior mass $C_{h,\delta}e^{-\gamma R}$. The separate ordinary site objective is $K R^{-5}$ at that loss. The ordinary [two integrations by parts](TwoIntegrationsByPartsForTheWilsonElectricMagneticSite4D.md#L5) and (8) refer to different laws. The head, tuple and physical gap obligations remain open.
