# dioskouroi.awk -- ΔΙΟΣΚΟΥΡΟΙ, THE TWINS FOR EXPORT.  The two 13-vertex sphere triangulations that are the first cospectral
# pair of the whole catalog (ΠΡΟΣΗΓΟΡΙΑ, 2026-08), verified from their face lists ALONE by gawk -M (GNU awk with arbitrary
# precision): the triangulation checked, the adjacency rebuilt, the characteristic polynomials of A, L = D - A and Q = D + A
# computed exactly (Faddeev-LeVerrier, every division exact), the spanning-tree count by a fraction-free determinant (Bareiss)
# of the reduced Laplacian, and the entanglement census of the graph state -- the rank over F_p of every k-window's crossing
# matrix, k = 2..5, p = 2, 3 -- whose histograms tie through k = 4 and PART at k = 5 (ΔΙΔΥΜΟΨΙΣ).  No III, no git, no float.
#
# Every subtraction of a possibly-zero integer is written 0 - x, never -x: gawk -M turns the negation of an MPZ zero into an
# MPFR -0.0 and rounds every product through it (the tower's recorded trap, 2026-09-16).
#
#   gawk -M -v FA=twin_a.faces -v FB=twin_b.faces -v EXP=expected.txt -f dioskouroi.awk
#
# Exit 0: every structural check held, every expected value met, the twins cospectral in A, L and Q, tree-tied, census-tied
# to k = 4 and parted at k = 5.  Exit 1: a check failed (said on its line).  Exit 2: an input refused by name.

function die(msg) { print "DIOSKOUROI REFUSED: " msg; exit 2 }

function read_faces(file, t,    line, n, parts, k, i, seen) {
  n = 0
  while ((getline line < file) > 0) {
    sub(/\r$/, "", line)
    if (line ~ /^[ \t]*(#|$)/) continue
    k = split(line, parts, /[ \t,]+/)
    if (k != 3) die(t ": a face line is not three vertices: [" line "]")
    for (i = 1; i <= 3; i++) if (parts[i] !~ /^[0-9]+$/) die(t ": a vertex is not a number: [" line "]")
    if (parts[1] == parts[2] || parts[2] == parts[3] || parts[1] == parts[3]) die(t ": a degenerate face: [" line "]")
    FACE[t, n, 0] = parts[1] + 0; FACE[t, n, 1] = parts[2] + 0; FACE[t, n, 2] = parts[3] + 0
    n++
  }
  close(file)
  if (n == 0) die(t ": no faces read from " file)
  NFACE[t] = n
}

# the 1-skeleton from the faces: V, E, every edge in exactly two faces, Euler 2, every vertex link one cycle -- a closed
# triangulated SPHERE (every link a cycle makes a closed surface; chi = 2 makes it the sphere)
function skeleton(t,    f, a, b, c, e, i, j, v, maxv, nE, bad, key, lk, lv, deg, start, q, qh, qt, seen, cnt, x, y, w, ok) {
  maxv = 0 - 1
  for (f = 0; f < NFACE[t]; f++) for (i = 0; i < 3; i++) if (FACE[t, f, i] > maxv) maxv = FACE[t, f, i]
  NV[t] = maxv + 1
  for (v = 0; v < NV[t]; v++) PRESENT[t, v] = 0
  nE = 0; bad = 0
  for (f = 0; f < NFACE[t]; f++) {
    for (i = 0; i < 3; i++) {
      a = FACE[t, f, i]; b = FACE[t, f, (i + 1) % 3]
      PRESENT[t, a] = 1
      if (a < b) key = a "," b; else key = b "," a
      if (!((t, key) in EMULT)) { EMULT[t, key] = 0; EDGE[t, nE] = key; nE++ }
      EMULT[t, key]++
      ADJ[t, a, b] = 1; ADJ[t, b, a] = 1
    }
  }
  NE[t] = nE
  for (v = 0; v < NV[t]; v++) if (!PRESENT[t, v]) die(t ": vertex " v " appears in no face (the labels are not 0..V-1)")
  for (e = 0; e < nE; e++) if (EMULT[t, EDGE[t, e]] != 2) bad++
  EDGEBAD[t] = bad
  # degrees
  for (v = 0; v < NV[t]; v++) { deg = 0; for (w = 0; w < NV[t]; w++) if ((t, v, w) in ADJ) deg++; DEG[t, v] = deg }
  # links: for each v the graph on the opposite edges of the faces containing v must be one cycle (every link vertex of
  # link-degree 2, and connected)
  ok = 1
  for (v = 0; v < NV[t]; v++) {
    delete lk; delete lv; cnt = 0
    for (f = 0; f < NFACE[t]; f++) {
      if (FACE[t, f, 0] == v) { x = FACE[t, f, 1]; y = FACE[t, f, 2] }
      else if (FACE[t, f, 1] == v) { x = FACE[t, f, 0]; y = FACE[t, f, 2] }
      else if (FACE[t, f, 2] == v) { x = FACE[t, f, 0]; y = FACE[t, f, 1] }
      else continue
      lk[x, y] = 1; lk[y, x] = 1; lv[x]++; lv[y]++; cnt++
    }
    for (x in lv) if (lv[x] != 2) ok = 0
    # connectivity of the link by a walk from one link vertex
    delete seen; qh = 0; qt = 0
    for (x in lv) { start = x; break }
    q[qt++] = start; seen[start] = 1
    while (qh < qt) { x = q[qh++]; for (y in lv) if (((x, y) in lk) && !(y in seen)) { seen[y] = 1; q[qt++] = y } }
    for (x in lv) if (!(x in seen)) ok = 0
    if (cnt != DEG[t, v]) ok = 0
  }
  LINKS[t] = ok
  EULER[t] = NV[t] - NE[t] + NFACE[t]
}

# the characteristic polynomial of the n x n integer matrix M (row-major in array Mx with key (t, kind, i, j)) by
# Faddeev-LeVerrier: c[n] = 1, N_0 = 0; for k = 1..n: N_k = M N_{k-1} + c[n-k+1] I, c[n-k] = (0 - tr(M N_k)) / k.
# Every division is exact over the integers (the theorem), and gawk -M performs it exactly.
function charpoly(t, kind, n,    i, j, l, k, Nn, Nk, tr, s) {
  C[t, kind, n] = 1
  for (i = 0; i < n; i++) for (j = 0; j < n; j++) Nn[i, j] = 0
  for (k = 1; k <= n; k++) {
    # Nk = M * Nn + c[n-k+1] * I
    for (i = 0; i < n; i++) for (j = 0; j < n; j++) {
      s = 0
      for (l = 0; l < n; l++) s = s + MAT[t, kind, i, l] * Nn[l, j]
      if (i == j) s = s + C[t, kind, n - k + 1]
      Nk[i, j] = s
    }
    tr = 0
    for (i = 0; i < n; i++) for (l = 0; l < n; l++) tr = tr + MAT[t, kind, i, l] * Nk[l, i]
    C[t, kind, n - k] = (0 - tr) / k
    for (i = 0; i < n; i++) for (j = 0; j < n; j++) Nn[i, j] = Nk[i, j]
  }
}

# the determinant of the reduced Laplacian (row 0 and column 0 deleted) by Bareiss with row swaps: the spanning-tree count
function trees(t,    n, m, i, j, k, B, prev, piv, tmp, sign) {
  n = NV[t]; m = n - 1
  for (i = 0; i < m; i++) for (j = 0; j < m; j++) B[i, j] = MAT[t, "L", i + 1, j + 1]
  prev = 1; sign = 1
  for (k = 0; k < m - 1; k++) {
    if (B[k, k] == 0) {
      piv = 0 - 1
      for (i = k + 1; i < m; i++) if (B[i, k] != 0) { piv = i; break }
      if (piv < 0) return 0
      for (j = 0; j < m; j++) { tmp = B[k, j]; B[k, j] = B[piv, j]; B[piv, j] = tmp }
      sign = 0 - sign
    }
    for (i = k + 1; i < m; i++) for (j = k + 1; j < m; j++) B[i, j] = (B[i, j] * B[k, k] - B[i, k] * B[k, j]) / prev
    prev = B[k, k]
  }
  return sign * B[m - 1, m - 1]
}

# the rank over F_p of the crossing matrix A[W, W^c] of the window W (a bitmask over the vertices)
function cutrank(t, W, p,    n, rows, cols, i, j, r, c, piv, tmp, f, inv, M, rank, nr, nc, ii, jj) {
  n = NV[t]; nr = 0; nc = 0
  for (i = 0; i < n; i++) if (int(W / (2 ^ i)) % 2 == 1) rows[nr++] = i; else cols[nc++] = i
  for (i = 0; i < nr; i++) for (j = 0; j < nc; j++) M[i, j] = ((t, rows[i], cols[j]) in ADJ) ? 1 : 0
  rank = 0
  for (c = 0; c < nc && rank < nr; c++) {
    piv = 0 - 1
    for (i = rank; i < nr; i++) if (M[i, c] % p != 0) { piv = i; break }
    if (piv < 0) continue
    if (piv != rank) for (j = 0; j < nc; j++) { tmp = M[rank, j]; M[rank, j] = M[piv, j]; M[piv, j] = tmp }
    inv = 1; f = M[rank, c] % p
    while ((inv * f) % p != 1) inv++
    for (j = 0; j < nc; j++) M[rank, j] = (M[rank, j] * inv) % p
    for (i = 0; i < nr; i++) if (i != rank && M[i, c] % p != 0) {
      f = M[i, c] % p
      for (j = 0; j < nc; j++) M[i, j] = ((M[i, j] - f * M[rank, j]) % p + p) % p
    }
    rank++
  }
  return rank
}

function popcount(W,    c) { c = 0; while (W > 0) { c = c + (W % 2); W = int(W / 2) }; return c }

# ---- ADDENDUM I (ΕΠΙΝΕΜΗΣΙΣ Ε12, 2026-10-26): THE BRANCHED CENSUS -- what parts the twins in ONE integer per pair.
# For a non-adjacent pair {u, w} of a sphere triangulation, the branched double cover ramified at u and w has
# tau(cover) = 2 tau(X) det L_1, where L_1 is the Dirichlet Laplacian on V minus {u, w} with the FULL degrees on
# the diagonal, -1 on an edge and +1 on an edge CROSSED by a dual path of faces from a face at u to a face at w
# whose interior faces avoid both (ΠΕΡΙΕΛΙΞΙΣ, T-750; the path's choice does not move det L_1: two paths differ
# by a dual cycle, a coboundary on the sphere, so the two matrices are conjugate by diag(+-1)).  The sorted
# multiset of det L_1 over the 45 pairs is THE BRANCHED NAME (T-752); the twins' names part at their second
# entry while every census above ties through k = 4.  Bareiss in gawk -M: exact.
# the two faces of edge key (a "," b): EF[t, key, 0/1]; the dual path from u to w flags CROSS[key] = 1
function dual_path(t, u, w,    f, i, a, b, key, qh, qt, q, seen, par, via, cur, g, k, e, found, p, x, y, has_u, has_w) {
  delete CROSS; delete seen; delete par; delete via
  qh = 0; qt = 0
  for (f = 0; f < NFACE[t]; f++) if (FACE[t, f, 0] == u || FACE[t, f, 1] == u || FACE[t, f, 2] == u) { q[qt++] = f; seen[f] = 1; par[f] = 0 - 1 }
  found = 0 - 1
  while (qh < qt && found < 0) {
    cur = q[qh++]
    has_u = (FACE[t, cur, 0] == u || FACE[t, cur, 1] == u || FACE[t, cur, 2] == u)
    for (k = 0; k < 3 && found < 0; k++) {
      x = FACE[t, cur, k]; y = FACE[t, cur, (k + 1) % 3]
      if (has_u && (x == u || y == u)) continue            # from a source face only the edge opposite u leaves the star of u
      if (x < y) key = x "," y; else key = y "," x
      g = (EF[t, key, 0] == cur) ? EF[t, key, 1] : EF[t, key, 0]
      if (FACE[t, g, 0] == u || FACE[t, g, 1] == u || FACE[t, g, 2] == u) continue
      has_w = (FACE[t, g, 0] == w || FACE[t, g, 1] == w || FACE[t, g, 2] == w)
      if (has_w) {
        CROSS[key] = 1
        for (p = cur; par[p] >= 0; p = par[p]) CROSS[via[p]] = 1
        found = g
      } else if (!(g in seen)) { seen[g] = 1; par[g] = cur; via[g] = key; q[qt++] = g }
    }
  }
  return (found >= 0)
}
# det L_1^(u,w) by Bareiss (exact in gawk -M), rows and columns u and w deleted, the crossed edges' sign flipped
function branch_det(t, u, w,    n, m, i, j, k, B, pv, piv, tmp, sign, idx, r, key, e, a, b, ab) {
  if (!dual_path(t, u, w)) return 0 - 1
  n = NV[t]; m = 0
  for (i = 0; i < n; i++) if (i != u && i != w) idx[i] = m++
  for (i = 0; i < m; i++) for (j = 0; j < m; j++) B[i, j] = 0
  for (i = 0; i < n; i++) if (i != u && i != w) B[idx[i], idx[i]] = DEG[t, i]
  for (e = 0; e < NE[t]; e++) {
    key = EDGE[t, e]; split(key, ab, ","); a = ab[1] + 0; b = ab[2] + 0
    if (a == u || a == w || b == u || b == w) continue
    B[idx[a], idx[b]] = (key in CROSS) ? 1 : 0 - 1
    B[idx[b], idx[a]] = B[idx[a], idx[b]]
  }
  pv = 1; sign = 1
  for (k = 0; k < m - 1; k++) {
    if (B[k, k] == 0) {
      piv = 0 - 1
      for (i = k + 1; i < m; i++) if (B[i, k] != 0) { piv = i; break }
      if (piv < 0) return 0
      for (j = 0; j < m; j++) { tmp = B[k, j]; B[k, j] = B[piv, j]; B[piv, j] = tmp }
      sign = 0 - sign
    }
    for (i = k + 1; i < m; i++) for (j = k + 1; j < m; j++) B[i, j] = (B[i, j] * B[k, k] - B[i, k] * B[k, j]) / pv
    pv = B[k, k]
  }
  return sign * B[m - 1, m - 1]
}
# the branched name of twin t: the sorted multiset of det L_1 over the non-adjacent pairs, into NAME[t, 0..] with NNAME[t]
function branch_name(t,    n, u, w, cnt, d, i, j, tmp, e, key, ab) {
  n = NV[t]
  for (e = 0; e < NE[t]; e++) { key = EDGE[t, e]; EF[t, key, 0] = 0 - 1; EF[t, key, 1] = 0 - 1 }
  for (i = 0; i < NFACE[t]; i++) for (j = 0; j < 3; j++) {
    u = FACE[t, i, j]; w = FACE[t, i, (j + 1) % 3]
    if (u < w) key = u "," w; else key = w "," u
    if (EF[t, key, 0] < 0) EF[t, key, 0] = i; else EF[t, key, 1] = i
  }
  cnt = 0; BRANCHREF[t] = 0
  for (u = 0; u < n; u++) for (w = u + 1; w < n; w++) {
    if ((t, u, w) in ADJ) continue
    d = branch_det(t, u, w)
    if (d <= 0) BRANCHREF[t]++
    NAME[t, cnt++] = d
  }
  NNAME[t] = cnt
  for (i = 1; i < cnt; i++) for (j = i; j > 0 && NAME[t, j - 1] > NAME[t, j]; j--) { tmp = NAME[t, j - 1]; NAME[t, j - 1] = NAME[t, j]; NAME[t, j] = tmp }
  return cnt
}
function name_str(t,    s, i) { s = NAME[t, 0]; for (i = 1; i < NNAME[t]; i++) s = s "," NAME[t, i]; return s }

function joinc(t, kind, n,    s, k) { s = C[t, kind, 0]; for (k = 1; k <= n; k++) s = s "," C[t, kind, k]; return s }
function hist_str(t, k, p, rmax,    s, r) { s = HIST[t, k, p, 0] + 0; for (r = 1; r <= rmax; r++) s = s "," (HIST[t, k, p, r] + 0); return s }

BEGIN {
  if (FA == "" || FB == "" || EXP == "") die("usage: gawk -M -v FA=twin_a.faces -v FB=twin_b.faces -v EXP=expected.txt -f dioskouroi.awk")
  read_faces(FA, "a"); read_faces(FB, "b")
  fails = 0
  # ---- the triangulations
  for (t = "a"; t != ""; t = (t == "a" ? "b" : "")) {
    skeleton(t)
    ok = (NV[t] == 13 && NFACE[t] == 22 && NE[t] == 33 && EDGEBAD[t] == 0 && EULER[t] == 2 && LINKS[t] == 1)
    if (!ok) fails++
    printf "DIOSKOUROI FACES %s V=%d F=%d E=%d euler=%d edges_not_in_two_faces=%d links_cycles=%d %s\n", t, NV[t], NFACE[t], NE[t], EULER[t], EDGEBAD[t], LINKS[t], (ok ? "[OK]" : "[FAIL]")
    n = NV[t]
    for (i = 0; i < n; i++) for (j = 0; j < n; j++) {
      a = ((t, i, j) in ADJ) ? 1 : 0
      MAT[t, "A", i, j] = a
      MAT[t, "L", i, j] = (i == j ? DEG[t, i] : 0) - a
      MAT[t, "Q", i, j] = (i == j ? DEG[t, i] : 0) + a
    }
    charpoly(t, "A", n); charpoly(t, "L", n); charpoly(t, "Q", n)
    TAU[t] = trees(t)
  }
  if (NV["a"] != NV["b"]) die("the twins have different vertex counts")
  n = NV["a"]
  # ---- cospectrality in A, L, Q
  for (kind = "A"; kind != ""; kind = (kind == "A" ? "L" : (kind == "L" ? "Q" : ""))) {
    tie = 1
    for (k = 0; k <= n; k++) if (C["a", kind, k] != C["b", kind, k]) tie = 0
    if (!tie) fails++
    printf "DIOSKOUROI CHARPOLY %s tie=%d coeffs_a=%s coeffs_b=%s %s\n", kind, tie, joinc("a", kind, n), joinc("b", kind, n), (tie ? "[OK]" : "[FAIL]")
  }
  ttie = (TAU["a"] == TAU["b"])
  if (!ttie) fails++
  printf "DIOSKOUROI TREES a=%d b=%d tie=%d %s\n", TAU["a"], TAU["b"], tie, (tie ? "[OK]" : "[FAIL]")
  # ---- ADDENDUM I: the branched census -- the sorted multiset of det L_1 over the 45 non-adjacent pairs of each twin;
  #      the twins PART at the first differing entry (T-752: their second entries), with no refusal on any pair
  branch_name("a"); branch_name("b")
  for (t = "a"; t != ""; t = (t == "a" ? "b" : "")) {
    ok = (NNAME[t] == 45 && BRANCHREF[t] == 0)
    if (!ok) fails++
    printf "DIOSKOUROI BRANCH %s pairs=%d refused=%d name=%s %s\n", t, NNAME[t], BRANCHREF[t], name_str(t), (ok ? "[OK]" : "[FAIL]")
  }
  bidx = 0 - 1
  for (i = 0; i < NNAME["a"] && i < NNAME["b"]; i++) if (NAME["a", i] != NAME["b", i]) { bidx = i; break }
  bparted = (bidx >= 0 || NNAME["a"] != NNAME["b"])
  if (!bparted) fails++
  printf "DIOSKOUROI BRANCH-PARTING parted=%d first_differing_index=%d a=%s b=%s %s\n", bparted, bidx, (bidx >= 0 ? NAME["a", bidx] : "-"), (bidx >= 0 ? NAME["b", bidx] : "-"), (bparted ? "[OK]" : "[FAIL]")
  # ---- the entanglement census: k = 2..5, p = 2, 3; histograms by rank, the differing histogram cells (ΔΙΔΥΜΟΨΙΣ's parting), the windows that differ under the shared labels, the first witness
  total = 2 ^ n
  for (W = 1; W < total - 1; W++) {
    k = popcount(W)
    if (k < 2 || k > 5) continue
    for (p = 2; p <= 3; p++) {
      ra = cutrank("a", W, p); rb = cutrank("b", W, p)
      HIST["a", k, p, ra]++; HIST["b", k, p, rb]++
      CUTS[k]++
      if (ra != rb) { PART[k, p]++; if (!((k, p) in WIT)) { WIT[k, p] = W; WITR[k, p] = ra "," rb } }
    }
  }
  for (k = 2; k <= 5; k++) for (p = 2; p <= 3; p++) {
    tie = 1; cells = 0
    for (r = 0; r <= k; r++) if ((HIST["a", k, p, r] + 0) != (HIST["b", k, p, r] + 0)) { tie = 0; cells++ }
    HTIE[k, p] = tie; PCELLS[k, p] = cells
    wit = ""
    if ((k, p) in WIT) { wit = ""; for (i = 0; i < n; i++) if (int(WIT[k, p] / (2 ^ i)) % 2 == 1) wit = wit (wit == "" ? "" : ",") i; wit = " witness=" wit " ranks=" WITR[k, p] }
    printf "DIOSKOUROI CENSUS k=%d p=%d cuts=%d hist_a=%s hist_b=%s tie=%d parting_cells=%d windows_differ=%d%s\n", k, p, CUTS[k] / 2, hist_str("a", k, p, k), hist_str("b", k, p, k), tie, PCELLS[k, p], PART[k, p] + 0, wit
  }
  parted = (HTIE[5, 2] == 0 && HTIE[5, 3] == 0)
  tied4 = (HTIE[2, 2] && HTIE[3, 2] && HTIE[4, 2] && HTIE[2, 3] && HTIE[3, 3] && HTIE[4, 3])
  if (!parted || !tied4) fails++
  # ---- the expected values, each from a committed record of the tree named in expected.txt
  met = 0; missed = 0
  while ((getline line < EXP) > 0) {
    sub(/\r$/, "", line); sub(/[ \t]*#.*$/, "", line)
    if (line ~ /^[ \t]*$/) continue
    nf = split(line, fld, /[ \t]+/)
    if (fld[1] == "CHARPOLY-L" || fld[1] == "CHARPOLY-A" || fld[1] == "CHARPOLY-Q") {
      kind = substr(fld[1], 10, 1); got = joinc("a", kind, n); want = fld[2]; for (i = 3; i <= nf; i++) want = want "," fld[i]
      if (got == want) met++; else { missed++; print "DIOSKOUROI EXPECTED MISS " fld[1] " got=" got " want=" want }
    } else if (fld[1] == "TAU") {
      if (TAU["a"] == fld[2] + 0 && TAU["b"] == fld[2] + 0) met++; else { missed++; print "DIOSKOUROI EXPECTED MISS TAU got=" TAU["a"] "/" TAU["b"] " want=" fld[2] }
    } else if (fld[1] == "CENSUS") {
      k = fld[2] + 0; p = fld[3] + 0
      got = hist_str("a", k, p, k) " " hist_str("b", k, p, k) " " (PCELLS[k, p] + 0)
      want = fld[4] " " fld[5] " " fld[6]
      if (got == want) met++; else { missed++; print "DIOSKOUROI EXPECTED MISS CENSUS k=" k " p=" p " got=" got " want=" want }
    } else if (fld[1] == "BRANCH") {
      got = name_str(fld[2]); want = fld[3]
      if (got == want) met++; else { missed++; print "DIOSKOUROI EXPECTED MISS BRANCH " fld[2] " got=" got " want=" want }
    } else die("expected.txt: an unknown key " fld[1])
  }
  close(EXP)
  if (missed > 0) fails++
  printf "DIOSKOUROI EXPECTED met=%d missed=%d\n", met, missed
  printf "DIOSKOUROI VERDICT %s%s%s%s%s%s faces=22+22 fails=%d\n", (fails == 0 ? "" : "FAIL "), "COSPECTRAL-A-L-Q", (ttie ? " TREES-TIE" : " TREES-PART"), (tied4 ? " CENSUS-TIE-TO-k4" : " CENSUS-PARTS-BELOW-k5"), (parted ? " PARTED-AT-k5" : " NOT-PARTED-AT-k5"), (bparted ? " COVERS-PARTED" : " COVERS-TIE"), fails
  exit (fails == 0 ? 0 : 1)
}
