# A field that cannot save is the least field: one block step of side `L`

2026-12-27. BY HAND. Subject: statement (G_L) of section 11.12 of `DOCS/THE_CHANCE_OF_A_ROUGH_PLACE_AT_EVERY_OUTSIDE_RECURSION_WITH_A_HEALING_STEP_2026-12-26.md`. The letters are those of that section.

WHAT IT HOLDS. Two statements on one block step of side `L`, with constants that see neither `L` nor the number of cells.
THEOREM 1 (ENERGY): over a `t`-clean coarse field, a fine field that no change within `R` coarse steps can lower by `δ` has near the middle an energy at most `C (t² r⁴ + δ)`, up to `e^(−cR) R⁴ L⁴`. Nothing is asked of the fine field.
THEOREM 2 (ONE FIELD): two such fields over the same coarse field agree near the middle, up to gauge, within `C (δ + e^(−cR) R⁴ L⁴)^(1/2)` at every link.
Together they give (G_L), with every negative power of `x` in the place of `T_r/C`. They use two properties of the finer action, (P1) and (P2) of section 0. Wilson's energy has both. The least field of (K_L) is not used; its uniqueness follows (section 5).
STATUS: one road; a second reading, line by line, on 2026-12-27 at 10:00 found no fault, and its five remarks are worked in. In the kernel of what is used: roots 2907, 2911 (the refilled cells), 2913 (the clean cut-off). Section 6 has the programs.

## 0. Letters

The fine lattice is `Z⁴`, or a torus whose sides are multiples of `L` and above `8 R L`; fields are unit quaternions on its links; `f(p) = |U(∂p) − 1|`; `E(A)` is the sum of `f(p)²` over the plaquettes in `A`. The coarse sites are `y ∈ L Z⁴`; `|y|` is the largest `|y_i|/L`, the LEVEL of `y`; `|z| ≤ ρ L` for fine sites.
`B_y` is the cube `|z − y| ≤ 3L/2`, `b_y` the cube `|z − y| ≤ L/2` with the product weights `w_y`, sum one. For a frame `s_y` on `B_y`: `Q_y = ∑ |s_y(z)^(−1) U_e s_y(z') − 1|²` over the links of `B_y`. For a coarse link `ℓ = (y, y')`, `y' = y + L e_ν`:

    M_ℓ = ∑_z w_y(z) s_y(z)^(−1) U(z → z + L e_ν) s_(y')(z + L e_ν),      N_ℓ = |M_ℓ| − Re(M_ℓ* V_ℓ) ≥ 0.

THE FUNCTIONAL. `Φ_V(U, s) = S(U) + ∑_ℓ 2 N_ℓ + ∑_y X_y`, with `X_y = (μ/κ)(Q_y(U, s_y) − min Q_y(U, ·))`, `κ L^(−2) ≤ μ ≤ κ`. For least frames `X_y = 0`, only their rotations are free, and this is the functional of 11.12. Theorem 1 holds for all frames; theorem 2 is proved for least frames, and the remark at its end carries it to all frames.
`−log` of the kernel of 11.12 is `κ Φ_V` up to `C L⁴ log κ`: the normalisation of a frame against `μ min Q_y`, and that of a noise against `2 a |M_ℓ|`. So the functional is off by `C L⁴ (log κ)/κ`, below every power of `x`.
A pair `(U, s)` CANNOT SAVE `δ` WITHIN `R` if `Φ_V(U', s') ≥ Φ_V(U, s) − δ` for every pair that is equal to it on the links with an end beyond `R L` and at the coarse sites beyond `R`.
`C`, `c` are absolute; they may change from line to line. A field is `t`-clean where its plaquettes are at most `t`.

(P1) `S` PAYS AND IS FILLED. If `U, U'` are equal off a region `G` and `U'` is clean near it, `S(U') − S(U) ≤ C₂ E(U'; G⁺) − c₂ E(U; G)`, `G⁺` the points within `L` of `G`.
(P2) `S` IS SMOOTH AT SMALL ENERGY. Used in section 4 only and stated there.
For Wilson's energy `S = ∑ (1 − Re U(∂p)) = ½ ∑ f(p)²`, so (P1) holds at every field with `c₂ = C₂ = ½`. For the least chain energy of the finer levels (P1) is the comparison at the end of section 11.3 (roots 2904 and 2907), at clean `U'` and at `U` that is `T_r`-clean near `G`, with an error `κ^(−1/4) polylog`; so there `δ` has to stay above this, as every power of `x` does.

FROM 11.12, for every field and all frames:
(L8) `min Q_y(U, ·) ≤ C L² E(B_y)` (lemma 8 with no hole). So `Q_y(U, s_y) ≤ C L² (E(B_y) + X_y)`, because `κ/μ ≤ L²`.
(L9) Put `r = s_y^(−1) s_(y')` on `B_y ∩ B_(y')`. In a box of side at least `L/2` in this intersection `r` is in the mean within `C L^(−1) (Q_y + Q_(y'))^(1/2)` of its mean over the box, and `M_ℓ` is within the same number of this mean. So `1 − |M_ℓ|` is at most this number too, and the product of the four `M` round a coarse plaquette is within `C L^(−1) ∑ Q^(1/2)` of the unit.
Also `|M_ℓ − V_ℓ|² = (1 − |M_ℓ|)² + 2 N_ℓ`, so `2 N_ℓ ≤ |M_ℓ − V_ℓ|²`, and `N_ℓ ≤ 2` always.

## 1. Theorem 1: the energy of a field that cannot save

`A(ρ) = c₂ E(U; |z| ≤ ρ L) + ∑ 2 N_ℓ + ∑ X_y`, the sums over the coarse links and sites with levels at most `ρ`.

THEOREM 1. There are absolute `C₀` and `θ < 1` with the following property. Let `V` be `t`-clean within `R` coarse steps of `0`, `t ≤ 1`, and let `(U, s)` be a pair that cannot save `δ` within `R`. Then for `12 ≤ r ≤ R`

    A(r)  ≤  C₀ (t² r⁴ + δ)  +  C₀ θ^(R − r) R⁴ L⁴ .

So with `L = x^(C₅)` and `R − r ≥ C (1 + C₅ + a) log x` the energy is at most `C₀ (t² r⁴ + δ + x^(−a))`.

THE IDEA. Take a box of half side `ρ`. Inside put a smooth field that carries `V`; next to the wall put cells of the sides `1, 2, 4, …, L` that keep the old products on their edges. Over the `L⁴` positions of the grid this costs in the mean a number times the old energy near the wall. A frame is only defined up to a rotation, and the rotations of the new frames are carried inward from the old ones.

PROOF.
STEP 1 (THE CELLS). Let `J = log₂ L`, `z₀ ∈ {0, …, L − 1}⁴`, `Λ = z₀ + [−ρL, ρL]⁴` and `Λ_i = z₀ + [−ρL − 2L + 2·2^i, ρL + 2L − 2·2^i]⁴`, so `Λ_J = Λ`, and `Λ_0` lies in `|z| ≤ (ρ + 3) L`. For `i = 1, …, J − 1` refill `Λ_i` with cells of the side `2^i` of the grid through `z₀`. This is the mesh of root 2911 (`exists_refill`, `Stage.succ`); a step works in every box that is a union of its cells, so the last box may have any number of them.
The field stays on the lines of the grid of each step, so all products along coarse lines through `z₀ + L Z⁴` are the old ones: `W_ℓ = U(y + z₀ → y' + z₀)`. In the shell between `Λ_i` and `Λ_(i+1)` a cell of the side `2^i` costs at most `C 4^i` times the sum of `f²` over the old plaquettes within `3 · 2^i` of it on the planes of the grid of the side `2^(i−1)`.
STEP 2 (THE LAST REFILL, WITH NEW COARSE EDGES). Before `Λ` is refilled with cells of the side `L`, change one link on each of certain coarse edges far inside `Λ`, so that the product along the edge of `ℓ` becomes a number `Ŵ_ℓ` to be chosen (step 4). The refill reads the products round the squares of the side `L` and the field on the boundary of `Λ`, nothing else inside. So in a cell `c` of the side `L` the new plaquettes are at most `C D_c L^(−2)`, `D_c ≤ 2` the largest product `|Ŵ(∂P) − 1|` round its squares (for a cell at the boundary of `Λ` also `L²` times the plaquettes there), and the cell costs `C D_c²`.
The filling of a face is chosen as a function of the field on its boundary. So the new field `U'` in a cell reads the edges of this cell only.
STEP 3 (ONE GOOD POSITION). Call LAYER the points and coarse sites with levels between `ρ − 10` and `ρ + 6`. A plaquette lies on the planes of the grid of the side `2^(i−1)` and within `4 · 2^i` of the wall of `Λ_i` for a share at most `C 4^(−i) 2^i/L` of the positions `z₀`: if an axis across the wall is one of the two that the grid fixes, there are at most `C` admissible values out of `L` for it. So the shell number `i` costs in the mean `C (2^i/L) E(layer)`, all shells `C E(layer)`.
A square of the side `L` has `D² ≤ L² ∑ f²` over its plaquettes, and a plaquette lies in a square of the grid for a share `L^(−2)` of the positions. So the cells of the side `L` in the layer with old edges cost `C E(layer)` in the mean as well. Fix a `z₀` where the sum of both is at most its mean.
STEP 4 (THE ROTATIONS, FROM THE WALL INWARD). Write `ẑ(y) = y + z₀`. Let `D(y) ≤ 2` be the largest `D_c` of the cells that meet `B_y`.
(a) LEVELS FROM `ρ + 5` ON. `B_y` does not meet `Λ_0`. The frame `s_y` stays.
(b) LEVELS `ρ + 3` AND `ρ + 4`. `s'_y` is a least frame of `U'`. The part `D_y` of `B_y` with `|z| ≥ (ρ + 3) L` is a connected union of boxes with sides at least `L/2`, of finitely many shapes, and `U' = U` there. Turn `s'_y` so that the mean of `s_y^(−1) s'_y` over `D_y` is real and not negative.
(c) LEVELS FROM `ρ + 2` DOWN TO `ρ − 5`. Let `p(y)` be `y` moved one step outward along the first axis on which `|y_i|` is largest; from then on this axis is the only largest one, so the paths of `p` are straight. `s'_y` is a least frame of `U'`, turned so that `N' = 0` on the link `(y, p(y))`. These cubes meet cells with old coarse edges only, as long as the edges changed in step 2 have an end at a level at most `ρ − 9`.
(d) THE NUMBERS `c_y`. For a level at most `ρ − 3` the cube `B_y` meets cells of the side `L` only, so on it the comb frame `σ_y` from `ẑ(y)` has `|σ_y(z)^(−1) U'_e σ_y(z') − 1| ≤ C D(y)/L`, hence `Q(U', σ_y) ≤ C L² D(y)²`. So the least frames of `U'` on `B_y` are `σ_y` times a constant, up to `C D(y)` in the mean. Let `c_y` be the constant that belongs to `s'_y` when the level is `ρ − 5`, `ρ − 4` or `ρ − 3`.
For the levels `ρ − 6, ρ − 7, ρ − 8` choose `c_y` one after the other so that `c_y^(−1) W_((y, p(y))) c_(p(y)) = V_((y, p(y)))`. For levels at most `ρ − 9` put `c_y = 1`.
THE NEW COARSE EDGES of step 2: `Ŵ_ℓ = c_y V_ℓ c_(y')^(−1)` if an end of `ℓ` has a level at most `ρ − 9`, and `Ŵ_ℓ = W_ℓ` otherwise. The numbers `c_y` were found from `U'` outside of these edges, so nothing is defined twice.
(e) LEVELS UP TO `ρ − 6`. `s'_y` is a least frame of `U'`, turned so that its constant is `c_y`.
For all new frames `X'_y = 0`.
STEP 5 (THE NEW NOISES). Put `η_y² = L^(−2) (Q_y(U, s_y) + Q_y(U', s'_y))`. Claim: for every coarse link with a new noise

    2 N'_ℓ  ≤  C ∑ (η_y² + N_ℓ' + D(y)² + t²)   over the layer within 60 coarse steps of ℓ,     and   2 N'_ℓ ≤ C t²   if its ends are at levels at most ρ − 13 .

If the sum on the right is above a small constant there is nothing to prove, because `N' ≤ 2`. So let it be small, and let `e_ℓ = |M'_ℓ − V_ℓ|`; `2 N'_ℓ ≤ e_ℓ²`.
(i) BOTH ENDS AT LEVELS FROM `ρ + 3` ON. On `D_y` the function `s_y^(−1) s'_y` moves along a link by at most the two frame errors of the link, because both are frames of the same field there; so by Poincaré it is in the mean within `C η_y` of a constant, by (b) of `1`. The two ends share an axis `i` with `|y_i|, |y'_i| ≥ (ρ + 3) L`, so `D_y ∩ D_(y')` contains a box of side `L/2`, and there `s'_y^(−1) s'_(y')` is in the mean within `C (η_y + η_(y'))` of `s_y^(−1) s_(y')`.
By (L9), for both pairs of frames, `|M'_ℓ − M_ℓ| ≤ C (η_y + η_(y'))`. With `|M_ℓ − V_ℓ|² ≤ 2 N_ℓ + C (η_y + η_(y'))²` this is the claim.
(ii) LEVELS FROM `ρ − 5` ON. On the links `(y, p(y))` of (c), `N' = 0` and `e_ℓ = |1 − |M'_ℓ|| ≤ C (η_y + η_(p(y)))`. Any other link `ℓ = (y, y')` closes a loop of at most 60 links with the paths of `p` from its two ends to the level `ρ + 3` and a path that joins them at the levels `ρ + 3, ρ + 4`. The layer near `ℓ` is one of finitely many shapes, all without a hole that a loop could go round, so the loop bounds at most `C` coarse plaquettes of the layer.
By (L9) the product of the `M'` round each of them is within `C ∑ η` of the unit, and that of the `V` within `t`. So `e_ℓ ≤ C ∑ (e over the other links of the loop) + C ∑ (η + t)`.
(iii) LEVELS UP TO `ρ − 3`. By (d) every line product of `U'` from `b_y`, read in the frames `σ`, is within `C (D(y) + D(y'))` of the one from `ẑ(y)`: the field is smooth on the scale `L` there. So `|M'_ℓ − c_y^(−1) Ŵ_ℓ c_(y')| ≤ C (D(y) + D(y'))`. For links with an end at a level at most `ρ − 9` the middle number is `V_ℓ`. At the level `ρ − 5` it is `V_ℓ` up to `e_ℓ + C (D(y) + D(y'))` by (ii). At the levels `ρ − 6` to `ρ − 8` it is `V_ℓ` on the links `(y, p(y))`, and on the others the loop argument of (ii) gives it, now with the coarse plaquettes of `W`, which are within `D` of the unit.
(iv) THE CELLS WITH NEW EDGES. The errors of (iii) at the levels `ρ − 8` and up contain the `D` of cells with old edges only, so there is no circle. The order is: cells with old edges, frames from the level `ρ − 5` on, `e_ℓ` there, `c_y` at the levels `ρ − 6` to `ρ − 8`, new edges, `D` of the cells with new edges. A square of a cell with new edges has edges with `c^(−1) Ŵ c = V`, and edges at the levels `ρ − 8` and up with the error just bounded. So `D_c ≤ t + C ∑ (errors of (iii) near c)`, and `D_c ≤ t` when all vertices are at levels at most `ρ − 9`.
STEP 6 (THE SUM). By (L8) `η_y² ≤ C (E(U; B_y) + X_y + E(U'; B_y))`. Each term of the claim is used at most `C` times. With step 3

    C₂ E(U'; Λ_0⁺) + ∑ 2 N'_ℓ  ≤  C (E(U; layer) + ∑_(layer) (N_ℓ + X_y) + t² ρ⁴) .

STEP 7 (THE LAW OF GROWTH). The new pair is equal to the old one from the level `ρ + 5` on. By (P1) with `G = Λ_0`, and because the old pair cannot save `δ`,

    −δ  ≤  Φ_V(U', s') − Φ_V(U, s)  ≤  C₁ (A(ρ + 6) − A(ρ − 10)) + C₁ t² ρ⁴ − A(ρ − 10) .

So `A(ρ − 10) ≤ θ₁ A(ρ + 6) + C₁ t² ρ⁴ + δ` with `θ₁ = C₁/(1 + C₁)`, for `22 ≤ ρ ≤ R − 6`. Use this from `r` outward in steps of 16: the terms `θ₁^i (r + 16 i + 10)⁴ t²` have a sum at most `C r⁴ t²`, and `A(R) ≤ C R⁴ L⁴`, because `f ≤ 2`, `N ≤ 2` and `X_y ≤ 4 · (number of links of B_y)`. ∎

WHAT THE PROOF DOES NOT ASK. It asks no bound of the plaquettes of `U` for Wilson's energy, and no smallness of the energy at any stage: the refill costs a multiple of the old energy whatever its size, and a noise is at most 2. For the finer levels (P1) needs `U'` clean: if `U` is `T_r`-clean, `U'` is `C T_r`-clean by `mesh_small` of root 2911, and `C D_c/L² ≤ T_r` as soon as `L² T_r ≥ C`.
THE CONSTANT that decides the width of the layers is `C₁`, the cost of one cut. It is an absolute number.

## 2. The least frame of a field of small energy

For a frame `s` on a cube `B` put `u_e = s(z)^(−1) U_e s(z')` and let `ū` be its imaginary part, a field of vectors on the links of `B`; `d*ū(z)` is the sum of `ū` over the links of `B` that end at `z` minus the sum over those that start there. Norms are sums over links and sites; for a field on a cube with `n` sites a side

    ‖w‖_H  =  ‖∇w‖₂ + ‖w‖₄ + n^(−1) ‖w‖₂ .

THREE FACTS, each uniform in `n`.
(S) SOBOLEV. `‖w‖₄ ≤ C (‖∇w‖₂ + n^(−1) ‖w‖₂)` on a cube with `n` sites a side, and `‖w − w̄‖₄ ≤ C ‖∇w‖₂`, `w̄` the mean. Four is the dimension, so no power of `n` enters.
(R) REFLECTION. Continue `ū` to the torus of side `2n` by reflection in the two mirrors half a link outside of `B`, for each axis, with the value zero on the links across a mirror. A sum over the links of `B` at a boundary site is then the sum over all links there, and a plaquette across a mirror has curl zero. So `d*` and `d` of the continued field are the continued `d*ū`, `dū`, and on a torus `‖∇w‖₂² = ‖dw‖₂² + ‖d*w‖₂²`.
(M) THE LARGEST VALUE. `sup |w − w̄| ≤ C (1 + log n)^(3/4) ‖∇w‖₄` and `sup |w − w̄| ≤ C (1 + log n)^(1/2) (‖∇²w‖₂ + n^(−1) ‖∇w‖₂)`, by the kernel `|z|^(−3)` and Hölder.

LEMMA A (A CERTIFICATE). Let `s` be a frame on `B` with `d*ū = 0`, `Re u_e ≥ 3/4` and `‖ū‖₄ ≤ c₁`. Then `s` is a least frame of `U` on `B`, and every least frame is `s h` with a constant `h`.
PROOF. Every frame is `sχ` with unit quaternions `χ(z)`, and with `u₀ = Re u`

    Q(U, sχ) − Q(U, s)  =  ∑_e ( u₀ |χ(z) − χ(z')|² − 2 Re(χ(z)* ū_e χ(z')) ) .

Since `Re(χ* ū χ) = 0` for one `χ`, the second term is `2 Re(χ(z)* ū_e (χ(z') − χ(z)))`. For a constant `q` the sum of `Re(q* ū_e (χ(z') − χ(z)))` is `Re(q* ∑_z d*ū(z) χ(z)) = 0`. Take for `q` the mean of `χ`: the sum of the second terms is at most `2 ‖χ − q‖₄ ‖ū‖₄ ‖∇χ‖₂ ≤ C c₁ ‖∇χ‖₂²` by (S). So the difference is at least `½ ‖∇χ‖₂²` for small `c₁`, and zero for constant `χ` only. ∎

LEMMA B (THE SIZE). For `s` as in lemma A: `‖ū‖_H ≤ C E(B)^(1/2)`.
PROOF. The imaginary part of the product round a plaquette is `dū` up to `C ∑ |ū|²` over its four links, so `|dū| ≤ f + C ∑ |ū|²`. By (R) and `d*ū = 0`: `‖∇ū‖₂ ≤ C (E^(1/2) + ‖ū‖₄²)`. The component `ū_μ` is zero across the two walls in its own direction, and `∇ū` holds the differences to these zeros; so `‖ū‖₂ ≤ n ‖∇ū‖₂` along the lines in this direction. With (S) `‖ū‖₄ ≤ C ‖∇ū‖₂ ≤ C E^(1/2) + C c₁ ‖ū‖₄`, and the last term goes to the left. ∎

LEMMA C (IT EXISTS). There is an absolute `c₂` such that if `E(B) ≤ c₂`, there is a frame as in lemma A. So the least frame is one up to a constant, `‖ū‖_H ≤ C E(B)^(1/2)`, and `|ū_e| ≤ C E(B)^(1/2)` at every link.
Lemmas A and B hold with the same constants on boxes whose sides are `n` or `n + 1`. Go from a cube to the next one by adding one layer of sites at a time; the claim is shown for each of these boxes in turn, with one `c₂`. A single site has nothing to show.
PROOF. (i) ONE LAYER MORE. Let `B'` be `B` with one more layer in the direction `μ`, and `s` the least frame on `B`. For a new site `z' = z + e_μ` let `g(z')` be `s(z)` carried along the link, so that `v = g^(−1) U g'` is the unit on the new links in the direction `μ`. On a new link `(z', z' + e_ν)` the product `v` is that of `u` on `(z, z + e_ν)` times a plaquette, so `|v − 1| ≤ |u − 1| + f` there. Since `∑ f⁴ ≤ (∑ f²)²`,

    ‖v − 1‖₄  ≤  C (‖ū‖₄ + ‖f‖₄)  ≤  C E(B')^(1/2)  ≤  c₃ .

(ii) ALONG A PATH. For `0 ≤ θ ≤ 1` let `v_θ` be `1 + θ (v − 1)` divided by its length. To the first order its plaquettes are `θ` times those of `v`, so `E(v_θ) ≤ C (E(B') + ‖v − 1‖₄⁴) ≤ C E(B')`. Every least frame has `d*ū = 0`, the first variation of `Q`. By lemma B a least frame of `v_θ` with `‖u − 1‖₄ ≤ c₁` has in fact `‖u − 1‖₄ ≤ C E(B')^(1/2) ≤ c₁/2`.
Let `T` be the set of `θ` with a least frame for which `‖u − 1‖₄ ≤ c₁/2`, and `T'` the set of those with a least frame for which `‖u − 1‖₄ ≥ c₁`. A least frame exists, so `T ∪ T' = [0, 1]`. By lemma A all least frames of one `θ` in `T` differ by constants and have the same `‖u − 1‖₄`, so `T` and `T'` are disjoint. Both are closed, because the frames form a compact set. `0` is in `T`. So `T = [0, 1]`. ∎
The constant in lemma B is the same for every box, so nothing is lost from layer to layer.
WHAT IT IS. The least frame is the Coulomb gauge, and lemma C is the lattice form of the gauge theorem for connections of small energy in four dimensions, with constants free of the spacing. It is stated for every cube, so it holds at each level of a tower.

## 3. The gauge of the frames

From here on the frames are least frames. `V` is `t`-clean within `R` coarse steps of `0`, in the coarse comb gauge from `0`, so `|V_ℓ − 1| ≤ 3 R t` there. `(U, s)` cannot save `δ` within `R`. By theorem 1 with `r = R/2`

    A(R/2)  ≤  ε² ,       ε² = C (t² R⁴ + δ + e^(−cR) R⁴ L⁴) ,       and I assume   ε (1 + log L)^b ≤ c   with absolute `b, c`.

In the recursion `t = x^(−P_c)`, `R = C log x`, `log L = C₅ log x`, so `ε` is a negative power of `x` and every power of `log L` is harmless against it. All constants below that decide a rate are free of `log L`.
For a function on a cube of side `3L` put `‖w‖_(**) = ‖∇²w‖₂ + ‖∇w‖₄ + L^(−1) ‖∇w‖₂ + L^(−2) ‖w‖₂`. By (M) its largest value is at most `C (1 + log L)^(1/2) ‖w‖_(**)`, and `‖w w'‖_(**) ≤ C (1 + log L)^(1/2) ‖w‖_(**) ‖w'‖_(**)`.
1. By lemma C the least frame `s_y`, `|y| ≤ R/2 − 2`, is one up to a rotation, and `‖ū_y‖_H ≤ C ε` on `B_y`. Powers of `log L` enter from here on only, through the largest value of functions.
2. Let `y, y'` be at most two coarse steps apart in each axis, `r = s_y^(−1) s_(y')` on `B_y ∩ B_(y')`. Then `r(z') = u_y^(−1) r(z) u_(y')` along a link, so the differences of `r` are bounded by those of `ū_y, ū_(y')`. For a coarse link the mean of `r` is within `C ε` of `M_ℓ` by (L9), hence of `V_ℓ`, hence of the unit; for other pairs follow a coarse path. So `‖r − 1‖_(**) ≤ C ε`.
3. Let `χ_y` be a partition of unity on the fine sites with `χ_y = 0` for `|z − y| ≥ L`, `|∇χ_y| ≤ C/L`, `|∇²χ_y| ≤ C/L²`. Put `g = ∑ χ_y s_y / |∑ χ_y s_y|` and turn `U` and all frames by `g`. `Φ_V` does not change. In the new gauge `∑ χ_y s_y` is a positive number at every site, so with `U = e^a`

    (G)   ∑_y χ_y(z) Im s_y(z) = 0 at every z,        ‖a‖_H + ‖Im s_y‖_(**) ≤ C ε on every B_y with |y| ≤ R/2 − 4 ,

because in this gauge `s_y` is the inverse of the normalised `∑_(y') χ_(y') s_y^(−1) s_(y')`. I call it THE GAUGE OF THE FRAMES. It is local: `a` at a link reads the frames of the cubes near the link. A Coulomb gauge for the whole region would leave the rotations of the frames as a field without a mass, with an influence that falls like a power; here every number is tied to its place.

## 4. Theorem 2: two fields that cannot save are one

(P2) For Wilson's energy, with `‖a‖_H ≤ ε` on the cubes near the supports, `D²S(e^a)[w, w'] = ∑_p dw · dw' + O(ε) ∑_y ‖w‖_(H(B_y)) ‖w'‖_(H(B_y))`: the terms that are left are at most `f |w| |w'|`, `|a| |w| |∇w'|`, `|a| |w'| |∇w|`, `|a|² |w| |w'|`, and each is a product of norms of `‖·‖₂` and `‖·‖₄`. For a finer level the same is asked with `D²S(1)` in the place of the sum: a form with a fall over a bounded number of fine links and `D²S(1)[w, w] ≥ c ‖dw‖₂²`.

THEOREM 2. Let `(U₁, s₁)` and `(U₂, s₂)` be two pairs with least frames over the same `V`, neither of which can save `δ` within `R`, and let `ε` be as in section 3. In the gauges of the frames, `U_i = e^(a_i)`: for `r ≤ R/8`

    ∑_(|z| ≤ rL) ( |∇(a₁ − a₂)|² + L^(−2) |a₁ − a₂|² )  +  ( ∑_(|z| ≤ rL) |a₁ − a₂|⁴ )^(1/2)  ≤  C (δ + e^(−cR)) .

So `|a₁ − a₂| ≤ C (δ + e^(−cR))^(1/2)` at every link within `r L`, with no power of `L`, and the plaquettes of the two fields differ by at most four times this.

VARIABLES. `a` on the links and a vector `κ_y` for every coarse site: the least frame is `s_y = e^(φ_y(a)) e^(κ_y)` with `φ_y` of mean zero on `B_y`. A direction is `Z = (w, ζ)`, `‖Z‖²_(y) = ‖w‖²_(H(B_y)) + |ζ_y|²`. For a field `w` on the links let `λ_y(w)` be the function with mean zero on `B_y` for which `ŵ_y = w + dλ_y` has `d*ŵ_y = 0` on `B_y`, and `λ̃_y = λ_y(w) + ζ_y`. By (R), and because every component of the continued `ŵ_y` is odd in its own axis and so has mean zero,

    ‖∇ŵ_y‖₂ + L^(−1) ‖ŵ_y‖₂  ≤  C ‖dw‖₂ on B_y ,        ‖λ_y(w)‖_(**) ≤ C ‖w‖_H .                                  (1)

LEMMA D (THE FRAMES AS FUNCTIONS OF THE FIELD). For `‖a‖_H ≤ C ε`: `‖Dφ_y(a)[w] − λ_y(w)‖_(**) ≤ C ε (1 + log L)^b ‖w‖_H` and `‖D²φ_y(a)[w, w']‖_(**) ≤ C (1 + log L)^b ‖w‖_H ‖w'‖_H`.
PROOF. `φ_y` is smooth by lemma C and the positive form of lemma A. Let `v` be the derivative of `ū = Im(e^(−φ) e^a e^(φ'))` in the direction `w`, `ψ = Dφ_y(a)[w]`. Then `d*v = 0` on `B_y`. The product of `u` round a plaquette is that of `e^a`, turned by `e^φ`; so `|dv| ≤ |dw| + C (|a| |w| + |ū| |v| + |ψ| f)`, and by (R) `‖v‖_H ≤ C ‖w‖_H + C ε (1 + log L)^(1/2) ‖ψ‖_(**)`.
Also `dψ = v − w` up to terms at most `C (|φ| |w| + |a| |w| + |φ| |dψ| + |ū| |ψ|)`. So `‖ψ‖_(**) ≤ C ‖w‖_H`, and `dψ − dλ_y(w)` is the difference of `v` and `ŵ_y`, whose curl is small and whose `d*` is zero, up to such terms. The second derivative is the same computation once more. ∎

LEMMA E (THE SECOND DERIVATIVE). With

    m_ℓ(Z) = ∑_z w_y(z) ( ∑_(e on the line from z) ŵ_y(e) + (λ̃_(y') − λ̃_y)(z + L e_ν) ) ,        B(Z, Z') = ∑_p dw · dw' + 2 ∑_ℓ m_ℓ(Z) · m_ℓ(Z') ,

`|D²Φ_V(a, κ)[Z, Z'] − B(Z, Z')| ≤ C ε (1 + log L)^b ∑_y ‖Z‖_(y) ‖Z'‖_(y)`, and `|B(Z, Z')| ≤ C ∑_y ‖Z‖_(y) ‖Z'‖_(y)`, term by term near each cube.
PROOF. For `S` this is (P2). For the noises: a link lies on at most `L` lines from `b_y`, with weights at most `C L^(−4)`, so by Hölder along the line

    ( ∑_z w_y(z) ( ∑_(e on the line) |w_e| )⁴ )^(1/4)  ≤  C ‖w‖₄ ,        and   L^(−1) ‖ψ‖₄ ≤ C ‖ψ‖_(**)  for functions.

So `M_ℓ` as a function of `(a, κ)` has the derivative `m_ℓ(Z)` up to `C ε (1 + log L)^b ‖Z‖` near `ℓ` and a second derivative at most `C (1 + log L)^b ‖Z‖ ‖Z'‖`; for the linear part insert `w = ŵ_y − dλ_y`. As a function of `M` near the unit `2 N = 2 (|M| − Re(M* V))` has a gradient at most `C ε`, because `|M_ℓ − V_ℓ| ≤ C ε`, and the second derivative `2 Im · Im + O(ε)`. ∎

LEMMA F (IT IS COERCIVE CELL BY CELL). Put `ω = ∑_y χ_y λ̃_y`. For every `y`, with sums over the plaquettes, coarse links and sites within four coarse steps of `y`:

    ‖Z‖²_(y)  ≤  C ( ∑ |dw|² + ∑ |m_ℓ(Z)|² + ‖ω‖²_(**) ) .

PROOF. Let `β²` be the first two sums. On `B_y ∩ B_(y')`, `(y, y')` a coarse link, `d(λ̃_(y') − λ̃_y) = ŵ_(y') − ŵ_y`, which has the size `C β` in the norms of (1). By the definition of `m_ℓ` the mean of `λ̃_(y') − λ̃_y` is at most `|m_ℓ| + C L^(−1) ‖ŵ_y‖₂ ≤ C β`. So `‖λ̃_(y') − λ̃_y‖_(**) ≤ C β`, and by coarse paths the same holds for all pairs whose cubes meet near `y`.
On `B_y` we have `λ̃_y = ω + ∑_(y') χ_(y') (λ̃_y − λ̃_(y'))`. So `‖λ̃_y‖_(**) ≤ ‖ω‖_(**) + C β`. Then `w = ŵ_y − dλ̃_y` has `‖w‖_H ≤ C (β + ‖ω‖_(**))`, and `ζ_y` is the mean of `λ̃_y`. ∎

PROOF OF THEOREM 2. `Z = (a₁ − a₂, κ₁ − κ₂)`, `‖Z‖_(y) ≤ C ε`. Both fields satisfy (G). Subtract: by lemma D `‖ω‖_(**) ≤ C ε (1 + log L)^b max ‖Z‖` near `y`. Let `d²(ρ)` be the sum of `‖Z‖²_(y)` over `|y| ≤ ρ`.
THE TEST. Let `χ` be a cut-off on the coarse scale, one for `|z| ≤ ρ L` and zero for `|z| ≥ (ρ + 1) L`, and `Z' = χ² Z`; `‖Z'‖_(y) ≤ C ‖Z‖` near `y`. The first pair moved by `−τ Z'`, `0 < τ ≤ 1`, with the least frames that belong to it, is equal to the old one off `(ρ + 3)`; so it lowers `Φ_V` by at most `δ`. With lemma E `DΦ_V(a₁, κ₁)[Z'] ≤ δ/τ + C τ ∑ ‖Z'‖²`, and the best `τ` gives at most `C (δ + δ^(1/2) d(ρ + 4))`. The second pair moved by `+τ Z'` gives the same bound for `−DΦ_V(a₂, κ₂)[Z']`. The sum of the two is an integral of the second derivative along the segment from the second pair to the first:

    ∫₀¹ D²Φ_V(a₂ + σ w, κ₂ + σ ζ)[Z, χ² Z] dσ  ≤  C (δ + δ^(1/2) d(ρ + 4)) .

By lemma E the left side is at least `B(Z, χ² Z) − C ε (1 + log L)^b d²(ρ + 4)`. A term of `B` that reads only places with `|z| ≤ ρ L` is `|dw|²` or `2 |m_ℓ(Z)|²`; one that reads none with `|z| ≤ (ρ + 1) L` is zero; the others are at most `C (d²(ρ + 4) − d²(ρ − 4))` together. By lemma F the first ones have a sum at least `c d²(ρ − 8) − C ε² (1 + log L)^(2b) d²(ρ + 4)`. So

    c d²(ρ − 8)  ≤  C (d²(ρ + 4) − d²(ρ − 8))  +  C ε (1 + log L)^b d²(ρ + 4)  +  C (δ + δ^(1/2) d(ρ + 4)) ,

and `d²(ρ − 8) ≤ θ₂ d²(ρ + 4) + C δ` with an absolute `θ₂ < 1`. Use it from `r` outward up to `R/4`, where `d² ≤ C R⁴`; the factor `θ₂^(cR)` is stronger than `R⁴`. The last sentence of the theorem is (S) and `|w_e| ≤ ‖w‖₄`. ∎

REMARK (ALL FRAMES). The law of 11.12 draws the frames, so its classical functional is the least value of `Φ_V` over fields AND frames, and at such a point the frames differ from least frames by a term of the second order. Theorem 2 holds for pairs with any frames. Write `s_y = e^(φ_y(a)) e^(κ_y) e^(ξ_y)`, the weighted mean of `ξ_y` zero. By the formula in lemma A `X_y` is `(μ/κ) ∑_e (u₀ |χ(z) − χ(z')|² − 2 Re(χ(z)* ū_e (χ(z') − χ(z))))` with `χ = e^(ξ_y)`,
at least `c (μ/κ) ‖∇ξ_y‖₂²`, and theorem 1 bounds it by `ε²`. Add `ξ̇_y` to a direction, `(μ/κ) ‖∇ξ̇_y‖₂²` to `‖Z‖²_(y)` and `2 (μ/κ) ∑_y ⟨∇ξ̇_y, ∇ξ̇'_y⟩` to `B`. Because `d*ū = 0`, and `d*` of its derivative is zero as well, `D²X_y` is this form up to `C ε (1 + log L)^b ‖Z‖_(y) ‖Z'‖_(y)`. In `M_ℓ` the first derivative in `ξ` is a weighted mean of `ξ̇`, which is zero, up to products with the mean of the squares of `ξ̇`;
and `(avg |ξ̇_y|²)^(1/2) ≤ C L^(−1) ‖∇ξ̇_y‖₂ ≤ C (μ/κ)^(1/2) ‖∇ξ̇_y‖₂`, because `μ ≥ κ L^(−2)`. So lemmas E and F and the proof hold with the new term, which has the good sign.

## 5. What follows for one block step

(1) STATEMENT (G_L). Let `V` be `T_c`-clean within `2R` of a cell, and let `U` be any field over it (`T_r`-clean, if the finer action is not Wilson's). Let `V°` be equal to `V` within `R` and flat farther than `4 R`, `C T_c`-clean everywhere (root 2913), and `U°` a least field over `V°`. Within `R` the two functionals are the same, so `U°` cannot save anything there. Theorem 2 with `δ = x^(−a)`, `R = C (1 + C₅ + a) log x`:

    if U is not within C x^(−a/2) of U° on the links of the cell, up to gauge, a change within R lowers Φ_V by x^(−a) .

With `a = 2 P_r + 2` this is (G_L). `a` may be chosen after `C₅`, since `κ x^(−a)` stays above every power of `x`.
THE ENERGY ALONE: a field over a `t`-clean `V` that cannot save `x^(−a)` within `R` has an energy at most `C (t² + x^(−a))` in the cell, by theorem 1 with `r = 12`.
(2) THE LEAST FIELD IS ONE. Over a `V°` that is `t`-clean and flat off a box of a side `x^C`, with `x^C t` small, two least fields have a small energy on the whole torus, by theorem 1. The proof of theorem 2 with `χ = 1` and `δ = 0` gives `c ∑ ‖Z‖² ≤ C ε (1 + log L)^b ∑ ‖Z‖²`, so `Z = 0`. The same two lemmas give `D²Φ_V[Z, Z] ≥ c ∑ ‖Z‖²_(y)` near it for the directions with `ω = 0`, that is, for all directions up to gauge.
(3) THE INFLUENCE OF ONE COARSE LINK. Let `V₁, V₂` be equal off one coarse link `ℓ₀`, both as in (2). The difference of the two least fields has `∑ ‖Z‖² ≤ C |V₁ − V₂|²`, because the two gradients differ in a term at `ℓ₀` only; with cut-offs that are zero near `ℓ₀` the proof of theorem 2 gives `‖Z‖_(y) ≤ C e^(−c |y − ℓ₀|) |V₁ − V₂|`.
(4) WHAT THIS GIVES OF (K_L). Uniqueness, the convexity, the fall `e^(−c dist)`, and the size `L^(−2)` of the curl of the least field and of its change IN THE MEAN SQUARE OVER A COARSE CELL. What (K_L) asks beyond this is the same size at every single plaquette, and `L^(−3) log L` for the next difference. That is an estimate inside one coarse cell, for a field that is near the unit there in the norm `‖·‖_H`.
(5) THE FINER LEVELS. (P1) and (P2) are asked of the action of the finer level. For the least energy `S_n` of a chain of `n` steps they are proposition 5 of `DOCS/THE_CLASSICAL_TOWER_OF_FRAMED_BLOCK_STEPS_OVER_WILSONS_ENERGY_2026-12-27.md`, with constants free of `n` (by hand). For the full action they are part of what the recursion carries: (P1) at clean fields from roots 2904 and 2907, (P2) from the identity by four mirrors (step 1 of 11.11): each density `Γ_n`, read in the radial gauge at `n`, gives the terms that (P2) allows, times `x^(a₀) g`. A bound `|D³F| ≤ C κ` alone does not give it, because `∑ |a| |w| |w'| ≤ ‖a‖₂ ‖w‖₄ ‖w'‖₄` loses a factor `L` against `‖a‖_H`. For the first step above Wilson's law nothing is asked.

## 6. Checks

Folder `H/proofplan_1219/ro/mg/gl`, `H` the folder `hand_20261210b`.
`coercive.c` (`coercive.exe L 1 p₁ p₂ p₃ p₄`): the least value of `(B(Z, Z) + ‖ω‖²)/‖Z‖²` over all Bloch waves of one coarse momentum `p π`, with `‖ω‖² = L^(−4) ‖ω‖₂² + L^(−2) ‖∇ω‖₂² + ‖∇²ω‖₂²` and `‖Z‖² = ‖∇w‖₂² + L^(−2) ‖w‖₂² + |ζ|²`. This is lemma F, summed over the cells.

    p =        (0,0,0,0)   (1,0,0,0)   (1,1,0,0)   (0.3,0,0,0)
    L = 2        .941        .178        .189         .474
    L = 4        .237        .138        .146         .206
    L = 8        .167        .130        .137         .158
    L = 16       .146        .128          –            –

The values settle as `L` grows; none falls like a power of `L`. The least one is at `p = (1,0,0,0)`.
Control without the gauge of the frames (second argument 0): the least value is zero to 30 digits, a gauge direction.
`least_frame.c` (`least_frame.exe n amplitude kind starts seed`): fields of unit quaternions on a cube, turned by a random gauge, their least frame by relaxation from a comb and from random starts. For fields that are smooth on the scale of the cube, `n = 6, 12, 20`: all starts end at the same least frame, `max |d*ū| ≤ 10^(−8)`, and

    ‖ū‖₄/E^(1/2) = .153, .141, .136      ‖∇ū‖₂/E^(1/2) = .991, .992, .993      ‖ū‖₂/(n E^(1/2)) = .167, .153, .147 .

For fields that are rough at every link the numbers are smaller. Control: at large energy (`n = 8`, amplitude 6, `E = 3·10⁴`) eight starts end at different values, and `Re u` is negative at some links, so a bound on the energy is needed in lemma C.
WHAT WOULD REFUTE IT: a coarse field and a fine field over it with a small energy, no saving, and a distance from the least field that does not fall with `R`; or a least value in the first table that falls like a power of `L`.
WHERE A READER SHOULD START: step 4 of theorem 1 (the rotations), then lemma C and lemma F.
