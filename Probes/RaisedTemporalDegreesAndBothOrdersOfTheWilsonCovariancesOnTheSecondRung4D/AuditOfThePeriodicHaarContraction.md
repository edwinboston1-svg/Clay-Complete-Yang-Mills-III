# The two-period and four-period Wilson products at 12223/25000

## Execution record

[Lean source](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean) · [All axiom rows](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out) · [Root 2931](../../Aperanton/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D.lean#L750) · [Calculations and open estimate](../../PairedTemporalFacesAndRationalWilsonContractionsF93C3D63B3.md#25-the-four-odd-edge-part-of-degree-ten)

The checked file is a probe of root 2931. It supplies an exact rational functional and the orientation of its required sign. It does not evaluate that sign. The paper's support counts, the conditional estimates and the residual in (55) are separate from the kernel results below.

The shared FIFO job `codex-haar-ep27-haarA` entered the queue on 2026-12-27 at 09:10:33 EST and acquired the slot at 12:40:25 on `8d8013a39351446194eabfaea47eee04202410a3`. Its script and logs are local in `STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/haarEndpoint27Manual`. Toolchain `leanprover/lean4:v4.35.0`. The working directory for Lean was `III/LEAN/aperanton`. The script obtained `lens=$(lake env printenv LEAN_PATH)`, copied each revision to a snapshot, and used this command inside the slot.

```sh
LEAN_PATH="$lens" timeout 320 lean -Dweak.linter.mathlibStandardSet=true -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$src" > "$base/$run$n.out" 2>&1
```

For the passing snapshot, `src` was the absolute path of `haarA5.lean`, `run=haarA`, `n=5`. The four preceding snapshots exited 1. They were corrected. The final record in `haarA.log` reads

```text
scratch5 Sun Dec 27 12:49:44 EST 2026
1cbfd20e5fbdce63297911f517754944e56d0176565726116978bcad42ee003f */c/Users/Edwin Boston/OneDrive/Desktop/III/STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/haarEndpoint27Manual/haarA5.lean
LEAN_RC=0 Sun Dec 27 12:50:49 EST 2026
clean 5
```

The queue process itself returned 0. No warning, error or sorryAx occurred in that output. All 48 printed names and 48 distinct output names matched. Each line names exactly propext, Classical.choice, Quot.sound. Five direct Aperanton import sources matched the slot-start blobs. The run used installed imports through LEAN_PATH. It was a single-file Lean check. There was no clean rebuild of the transitive library and no change to Aperanton.lean.

## Post-check exit 1

This is the complete PowerShell command as dispatched from LEAN/aperanton, including the shell preamble. It is a historical record. It contains a destination-absence guard and a copy step, so do not rerun it over the saved pair.

```powershell
$w='../../STDLIB/build/aperanton/exothen2/unify/hand_20261210b'; $s="$w/proofplan_1219/sw"; [Console]::OutputEncoding=[System.Text.Encoding]::UTF8; $PSDefaultParameterValues['Get-Content:Encoding']='utf8'; $ErrorActionPreference="Stop"; $a='../../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/haarEndpoint27Manual/haarA5';$b='Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D';$o=Get-Content "$a.out"; $s=Get-Content "$a.lean";$nm=@($s | Where-Object {$_ -match '^#print axioms '} | ForEach-Object { $_.Substring(14) }); $rows=@($o|ForEach-Object { if($_ -notmatch "^'([.\w]+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]$"){throw $_};$Matches[1] }); if(($rows.Count -ne 48) -or (Compare-Object $nm $rows) -or (($rows|Sort-Object -Unique).Count -ne $rows.Count)){throw "coverage $($rows.Count) $($nm.Count)"}; if($s|Select-String -Pattern '(\bsorry\b|\badmit\b|^axiom |^unsafe |\bnative_decide\b)'){throw "proof escape"};foreach($ext in @(".lean",".out")) { if(Test-Path -LiteralPath ($b+$ext)){throw 'occupied'}; Copy-Item -LiteralPath ($a+$ext) -Destination ($b+$ext);$dig=(Get-FileHash -LiteralPath ($a+$ext)).Hash;if((Get-FileHash -LiteralPath ($b+$ext)).Hash -ne $dig){throw 'copy'};"$ext $dig"}; "clean probes $($rows.Count)"; $s|Select-String -Pattern '^import Aperanton[.]'|ForEach-Object { $f=($_.Line.Substring(7).Replace('.','/')+'.lean'); $base=git rev-parse "8d8013a39351446194eabfaea47eee04202410a3:LEAN/aperanton/$f";$blob=git hash-object "$f"; if($blob -ne $base){throw "changed $f"};"$blob $f"};git check-ignore -v "$b.lean" "$b.out";
```

Full captured output, including the two hashes before the clean count and all five dependency hashes, follows. The final Git invocation printed no diagnostic.

```text
.lean 1CBFD20E5FBDCE63297911F517754944E56D0176565726116978BCAD42EE003F
.out 92A226BEFAAAEA3421E24624B127A615331BBAA6243B834FDB97F3D86EE3C741
clean probes 48
9528e9984549c34df1b5e4279628caee46093286 Aperanton/CentreFluxSU2Sectors4D.lean
6b4ad9ef763f819f8a71409a2d8257476d3e79c5 Aperanton/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D.lean
4868161f866889e04bfc242678c315935c0a13bb Aperanton/ClassesOfThePairsOfSquaresOfTheSliceOfSideFourAndTheSharperSumOverThePairs4D.lean
70d72592a7c617841c0827e0e31cc036f5405026 Aperanton/HaarIntegralOfAProductOfCharactersOnSU2ByItsFirstFactorAtEveryNumberOfFactors4D.lean
74ad9fc8f7abe7046494933549ff875f00c71bfa Aperanton/MeanOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D.lean
```

The command card returned 1. Its last native command was `git check-ignore -v "$b.lean" "$b.out"`. Neither path matched an ignore rule. That invocation returned 1 with zero output rows. An isolated replay with the copy and occupancy check removed reproduced both the output above and exit 1. The preceding Lean invocation ran in a different process. An explicit read-only audit checked the hashes against the actual successful snapshot, validated every printed name, required this Git status and two listed paths, and returned 0. Here is its command and complete output. It applies to the local tree retaining the job snapshots.

```powershell
$w='../../STDLIB/build/aperanton/exothen2/unify/hand_20261210b'; $s="$w/proofplan_1219/sw"; [Console]::OutputEncoding=[System.Text.Encoding]::UTF8; $PSDefaultParameterValues['Get-Content:Encoding']='utf8'; $ErrorActionPreference="Stop"; $a='../../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/sw/haarEndpoint27Manual/haarA5';$b='Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D';$o=Get-Content "$a.out"; $s=Get-Content "$a.lean";$nm=@($s | Where-Object {$_ -match '^#print axioms '} | ForEach-Object { $_.Substring(14) }); $rows=@($o|ForEach-Object { if($_ -notmatch "^'([.\w]+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]$"){throw $_};$Matches[1] }); if(($rows.Count -ne 48) -or (Compare-Object $nm $rows) -or (($rows|Sort-Object -Unique).Count -ne $rows.Count)){throw "coverage $($rows.Count) $($nm.Count)"}; if($s|Select-String -Pattern '(\bsorry\b|\badmit\b|^axiom |^unsafe |\bnative_decide\b)'){throw "proof escape"};foreach($ext in @(".lean",".out")) { $dig=(Get-FileHash -LiteralPath ($a+$ext)).Hash;if((Get-FileHash -LiteralPath ($b+$ext)).Hash -ne $dig){throw 'copy'};"$ext $dig"}; "clean probes $($rows.Count)"; $s|Select-String -Pattern '^import Aperanton[.]'|ForEach-Object { $f=($_.Line.Substring(7).Replace('.','/')+'.lean'); $base=git rev-parse "8d8013a39351446194eabfaea47eee04202410a3:LEAN/aperanton/$f";$blob=git hash-object "$f"; if($blob -ne $base){throw "changed $f"};"$blob $f"};$resp = @(git check-ignore -v "$b.lean" "$b.out" 2>&1);$rc=$LASTEXITCODE; "git check-ignore rc=$rc, output rows=$($resp.Count)"; if($rc -ne 1 -or $resp.Count -ne 0){throw 'unexpected ignore status'}; $paths=@(git ls-files --cached --others --exclude-standard -- "$b.lean" "$b.out");if($LASTEXITCODE -ne 0 -or $paths.Count -ne 2){throw 'source pair'};$paths;"AUDIT_RC=0";exit 0
```

```text
.lean 1CBFD20E5FBDCE63297911F517754944E56D0176565726116978BCAD42EE003F
.out 92A226BEFAAAEA3421E24624B127A615331BBAA6243B834FDB97F3D86EE3C741
clean probes 48
9528e9984549c34df1b5e4279628caee46093286 Aperanton/CentreFluxSU2Sectors4D.lean
6b4ad9ef763f819f8a71409a2d8257476d3e79c5 Aperanton/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D.lean
4868161f866889e04bfc242678c315935c0a13bb Aperanton/ClassesOfThePairsOfSquaresOfTheSliceOfSideFourAndTheSharperSumOverThePairs4D.lean
70d72592a7c617841c0827e0e31cc036f5405026 Aperanton/HaarIntegralOfAProductOfCharactersOnSU2ByItsFirstFactorAtEveryNumberOfFactors4D.lean
74ad9fc8f7abe7046494933549ff875f00c71bfa Aperanton/MeanOfTheCharacterOfASquareOfSU2OnTheSliceAtTheWindowOfTheSecondRung4D.lean
git check-ignore rc=1, output rows=0
Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean
Probes/RaisedTemporalDegreesAndBothOrdersOfTheWilsonCovariancesOnTheSecondRung4D/RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out
AUDIT_RC=0
```

Since the source and output are byte-identical to the successful snapshot, no extra queue position was taken. To reproduce the Lean check under a future shared slot use the same flags above with the saved source as `src`, redirect to a fresh file, require exit 0, and compare the complete output to the saved .out. Neither the old snapshot files nor Git ignore status are dependencies of the proof.

## Statement map

These are the declaration headers of the checked source, with the local binder context stated separately. The namespace is `Aperanton.WilsonHaarContraction4D`. Each link gives the proof location, the print command and the corresponding output row in print order. No numeric witness for `0 ≤ credit` is among the 48 statements.

* The global notations at lines 31–32 use `χ = charPlaq SU2Group su2FundRep` and `μH = probHaar SU2Group`. See lines 35–57 for the coordinate moments and 198–221 for contraction and product Haar.
* `integral_eq_contract` includes section parameters `{E : Type} [Fintype E]`. `read_polynomial` includes `{B : Fin 4 → ℕ} [∀ i, NeZero (B i)]`. The face, positive-link tensor, polynomial, endpoint and credit are defined at lines 270, 288, 310 and 313. The imported Taylor product is at root 2931 lines 750 and 776. Its comparison to the exponential measure appears at 781 and 838.
* `charge_le` uses `{X I : Type} [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [Fintype I]` from lines 426–427. The two unnormalized determinants in each square supply four powers of the density normalization.
* In the slice statements `Λ = fun _ : Fin 3 ↦ 2 * 2`, `Ω = Link3D Λ → SU2Group`, `μ₃ = sliceHaar3D SU2Group Λ`. The notation `W` inside full_trial is the exponential `wilsonP χ (endpoint : ℝ)`. Its upper bound retains the factor 1.00000154 in front of the Taylor denominator. The paper also uses the letter W for an unpaid sum. Those quantities are different.
* The actual unnormalized polynomial spatial density is on line 539. The normalized density, centered source and row are at 1126–1136. Patterns take values in Fin 13, small patterns in Fin 5. The site masks at 1610–1615 erase 38 of 64 on the fixed-count Wilson test. The projector is a product Haar projector applied to a function already containing the specified density. Neither Haar independence of the Wilson links nor independence of two repeated readings is a premise.
* Lines 1910–1918 distinguish the two residuals. The Haar formulas have explicit translated variables. The Wilson identity on line 2075 accepts any continuous path maps and retains the fourth power of the common integral. No assertion of zero conditional mean on the interacting law follows.
* Lines 2163–2213 compare real numbers or arrays. The two class sizes in neutral_trade are the argument types. Their identification with graph orbits and the bounds used to price those orbits are in the paper and arithmetic checks. No theorem below assumes those price estimates to prove the sign.

### 1. `integral_row`

[Source 125–126](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L125) · [Axiom command 2223](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2223) · [Result 1](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L1)

```lean
theorem integral_row (d : Fin 4 → ℕ) :
    (∫ τ, ∏ i, column τ i ^ d i ∂μH) = (row d : ℝ)
```

### 2. `integral_eq_contract`

[Source 250–251](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L250) · [Axiom command 2224](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2224) · [Result 2](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L2)

```lean
theorem integral_eq_contract (p : Tensor E) :
    (∫ U, readAt U p ∂haar E) = (contract p : ℝ)
```

### 3. `read_polynomial`

[Source 292–294](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L292) · [Axiom command 2225](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2225) · [Result 3](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L3)

```lean
lemma read_polynomial (b : ℚ) (U : Link4D B → SU2Group) :
    readAt U (polynomial b B) =
      ∏ p : Plaquette4D B, faceTwelve ((b : ℝ) * χ (plaquetteHolonomy4D U p))
```

### 4. `taylorTotal_eq_contract`

[Source 305–306](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L305) · [Axiom command 2226](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2226) · [Result 4](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L4)

```lean
theorem taylorTotal_eq_contract (b : ℚ) (B : Fin 4 → ℕ) [∀ i, NeZero (B i)] :
    taylorTotal b B = (contract (polynomial b B) : ℝ)
```

### 5. `endpoint_difference`

[Source 317–320](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L317) · [Axiom command 2227](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2227) · [Result 5](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L5)

```lean
theorem endpoint_difference :
    (credit : ℝ) =
      3176 * taylorTotal (12223/25000) (boxFull4D 2) -
      3125 * taylorTotal (12223/25000) (boxHalf4D 2) ^ 2
```

### 6. `endpoint_sign`

[Source 326–328](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L326) · [Axiom command 2228](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2228) · [Result 6](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L6)

```lean
theorem endpoint_sign :
    taylorTotal (12223/25000) (boxHalf4D 2) ^ 2 ≤
      1.01632 * taylorTotal (12223/25000) (boxFull4D 2) ↔ 0 ≤ credit
```

### 7. `face_moment`

[Source 341–342](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L341) · [Axiom command 2229](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2229) · [Result 7](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L7)

```lean
theorem face_moment (b : ℝ) (m : ℕ) :
    (∫ g, faceTwelve (b * χ g) * spinChar m g ∂μH) = tiltPoly 13 m b
```

### 8. `fundamental_window`

[Source 363–364](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L363) · [Axiom command 2230](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2230) · [Result 8](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L8)

```lean
theorem fundamental_window :
    0.23526 ≤ fundamental ∧ fundamental ≤ 0.23527
```

### 9. `separate_prices`

[Source 384–388](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L384) · [Axiom command 2231](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2231) · [Result 9](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L9)

```lean
theorem separate_prices :
    1.01632 * (sliceFloor fundamental * (1 + 768 * fundamental ^ 6)) ^ 4 <
        ((1 + 256 * fundamental ^ 6) ^ 8) ^ 2 ∧
    1.04606 * (sliceFloor fundamental * 1.1362) ^ 4 < floorAt fundamental ^ 2 ∧
    1.01632 * (sliceFloor fundamental * 1.14442) ^ 4 < floorAt fundamental ^ 2
```

### 10. `charge_le`

[Source 506–509](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L506) · [Axiom command 2232](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2232) · [Result 10](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L10)

```lean
theorem charge_le {ρ σ : X → ℝ} {c : ℝ} (hρ : Continuous ρ) (hσ : Continuous σ)
    (hn : ∀ x, 0 ≤ ρ x) (hc : ∀ x, ρ x ≤ c * σ x) {f : I → X → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    charge μ ρ f ≤ c ^ 4 * charge μ σ f
```

### 11. `joint_charge`

[Source 634–638](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L634) · [Axiom command 2233](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2233) · [Result 11](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L11)

```lean
theorem joint_charge (s t : ℝ) {J K : Type} [Fintype J] [Fintype K]
    {f : J → Ω → ℝ} {g : K → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    (s * t) * charge μ₃ spatial (Sum.elim f g) ≤
      (s + t) * t * charge μ₃ spatial f + (s + t) * s * charge μ₃ spatial g
```

### 12. `ordered_four_walks`

[Source 592–594](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L592) · [Axiom command 2234](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2234) · [Result 12](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L12)

```lean
theorem ordered_four_walks :
    fundamental ^ 8 * charge μ₃ spatial walkFam ≤
      0.006031 * (∫ V, spatial V ∂μ₃) ^ 4
```

### 13. `periodic_floor`

[Source 846–848](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L846) · [Axiom command 2235](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2235) · [Result 13](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L13)

```lean
theorem periodic_floor :
    (vacuum * (∫ V, spatial V ∂μ₃)) ^ 4 ≤
      1.00000315 * taylorTotal endpoint (boxFull4D 2)
```

### 14. `walkBlock_full`

[Source 871–872](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L871) · [Axiom command 2236](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2236) · [Result 14](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L14)

```lean
theorem walkBlock_full :
    walkBlock ≤ 0.006032 * Real.sqrt (taylorTotal (12223/25000) (boxFull4D 2))
```

### 15. `mixed_tail`

[Source 1146–1149](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1146) · [Axiom command 2237](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2237) · [Result 15](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L15)

```lean
theorem mixed_tail {f : Ω → ℝ} (hf : Continuous f) (N : ℕ) (S : Finset Pattern)
    (hS : ∀ m ∈ S, N ≤ ∑ e, (m e : ℕ)) :
    ∑ m ∈ S, (∏ e, eigen (m e)) * mixedRow f m ≤
      0.23527 ^ N * ∫ U, (density U * (f U - ∫ V, density V * f V ∂μ₃)) ^ 2 ∂μ₃
```

### 16. `eigen_repeated`

[Source 1115–1116](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1115) · [Axiom command 2238](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2238) · [Result 16](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L16)

```lean
theorem eigen_repeated (m : Fin 13) :
    eigen m ≤ (0.23527 : ℝ) ^ (m : ℕ) * (17 / 25) ^ ((m : ℕ) - 1)
```

### 17. `mask_identity`

[Source 1407–1410](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1407) · [Axiom command 2239](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2239) · [Result 17](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L17)

```lean
theorem mask_identity {g : Ω → ℝ} (hg : Continuous g) (S : Finset Pattern) (i : Fin 3) :
    (∑ m ∈ S, (∏ e, if e.2 = i ∧ m e ≠ 0 then (13/20 : ℝ) else 1)^3 *
        ∫ X, readBlock g m X ^ 2 ∂μ₃) =
      ∑ b : Bits, maskWeight b * ∑ m ∈ S, ∫ X, readBlock (eraseMean g i b) m X ^ 2 ∂μ₃
```

### 18. `masked_squared_density`

[Source 1191–1195](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1191) · [Axiom command 2240](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2240) · [Result 18](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L18)

```lean
theorem masked_squared_density (f : Ω → ℝ) (i : Fin 3) (b : Bits) :
    (∫ X, (eraseMean (fun Y ↦ density Y * f Y) i b X)^2 ∂μ₃) =
    ∫ X, ∫ U, ∫ V,
      (density (X * twist i b U) * f (X * twist i b U)) *
      (density (X * twist i b V) * f (X * twist i b V)) ∂μ₃ ∂μ₃ ∂μ₃
```

### 19. `weighted_projection`

[Source 1450–1453](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1450) · [Axiom command 2241](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2241) · [Result 19](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L19)

```lean
theorem weighted_projection {g : Ω → ℝ} (hg : Continuous g) (N : ℕ) (S : Finset Pattern)
    (hS : ∀ m ∈ S, N ≤ ∑ e, (m e : ℕ)) :
    ∑ m ∈ S, (∏ e, eigen (m e)) * (∫ X, readBlock g m X ^ 2 ∂μ₃) ≤
      (0.23527 / (13 / 20)) ^ N * subsetCost g
```

### 20. `projection_forty`

[Source 1476–1479](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1476) · [Axiom command 2242](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2242) · [Result 20](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L20)

```lean
theorem projection_forty {g : Ω → ℝ} (hg : Continuous g) (S : Finset Pattern)
    (hS : ∀ m ∈ S, 40 ≤ ∑ e, (m e : ℕ)) :
    (1.166 : ℝ) * (∑ m ∈ S, (∏ e, eigen (m e)) * (∫ X, readBlock g m X ^ 2 ∂μ₃)) ≤
      (0.23527 / (13 / 20)) ^ 40 * subsetCost g
```

### 21. `mixed_subset_tail`

[Source 1518–1521](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1518) · [Axiom command 2243](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2243) · [Result 21](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L21)

```lean
theorem mixed_subset_tail {f : Ω → ℝ} (hf : Continuous f) (N : ℕ) (S : Finset Pattern)
    (hS : ∀ m ∈ S, N ≤ ∑ e, (m e : ℕ)) :
    ∑ m ∈ S, (∏ e, eigen (m e)) * mixedRow f m ≤
      (0.23527 / (13 / 20)) ^ N * subsetCost (source f)
```

### 22. `raw_subset_tail`

[Source 1526–1530](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1526) · [Axiom command 2244](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2244) · [Result 22](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L22)

```lean
theorem raw_subset_tail {f : Ω → ℝ} (hf : Continuous f) (N : ℕ) (S : Finset Pattern)
    (hS : ∀ m ∈ S, N ≤ ∑ e, (m e : ℕ)) :
    ∑ m ∈ S, (∏ e, eigen (m e)) *
      (∫ X, readBlock (fun V ↦ density V * f V) m X ^ 2 ∂μ₃) ≤
      (0.23527 / (13 / 20)) ^ N * subsetCost (fun V ↦ density V * f V)
```

### 23. `odd_axis_vanishes`

[Source 1577–1579](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1577) · [Axiom command 2245](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2245) · [Result 23](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L23)

```lean
theorem odd_axis_vanishes (m : Pattern) (i : Fin 3) (U V : Ω)
    (ho : Odd (∑ e, if e.2 = i then (m e : ℕ) else 0)) :
    physicalBlock m U V = 0
```

### 24. `erasedMasks_card`

[Source 1617–1617](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1617) · [Axiom command 2246](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2246) · [Result 24](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L24)

```lean
theorem erasedMasks_card (l : ℕ) : (erasedMasks l).card = Nat.choose 64 l
```

### 25. `fixed_count_identity`

[Source 1643–1648](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1643) · [Axiom command 2247](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2247) · [Result 25](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L25)

```lean
theorem fixed_count_identity {g : Ω → ℝ} (hg : Continuous g) (S : Finset Pattern)
    (i : Fin 3) (l : ℕ) :
    (∑ m ∈ S, (Nat.choose (vacant i m).card l : ℝ) *
      ∫ X, readBlock g m X ^ 2 ∂μ₃) =
    ∑ R ∈ erasedMasks l, ∑ m ∈ S, ∫ X,
      readBlock (eraseMean g i (erasureBits R)) m X ^ 2 ∂μ₃
```

### 26. `fixed_count_wilson`

[Source 1666–1671](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1666) · [Axiom command 2248](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2248) · [Result 26](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L26)

```lean
theorem fixed_count_wilson (f : Ω → ℝ) (hf : Continuous f) (S : Finset Pattern)
    (i : Fin 3) :
    (∑ m ∈ S, (Nat.choose (vacant i m).card 38 : ℝ) * mixedRow f m) /
        (Nat.choose 64 38 : ℝ) ≤
    (∑ R ∈ erasedMasks 38, ∫ X, eraseMean (source f) i (erasureBits R) X ^ 2 ∂μ₃) /
        (Nat.choose 64 38 : ℝ)
```

### 27. `fusion_kernel`

[Source 1709–1711](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1709) · [Axiom command 2249](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2249) · [Result 27](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L27)

```lean
theorem fusion_kernel (a b : SmallPattern) (X Y : Ω) :
    blockKernel (expanded a) X Y * blockKernel (expanded b) X Y =
      ∑ m : Pattern, multiplier a b m * blockKernel m X Y
```

### 28. `jointRaw_fusion`

[Source 1729–1731](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1729) · [Axiom command 2250](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2250) · [Result 28](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L28)

```lean
theorem jointRaw_fusion (a b : SmallPattern) :
    jointRaw a b = ∑ m : Pattern, multiplier a b m *
      (∫ X, readBlock density m X ^ 2 ∂μ₃)
```

### 29. `cut_density`

[Source 1799–1799](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1799) · [Axiom command 2251](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2251) · [Result 29](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L29)

```lean
theorem cut_density (i : Fin 3) (X : Ω) : density (cutFlip i * X) = density X
```

### 30. `cut_read`

[Source 1807–1808](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1807) · [Axiom command 2252](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2252) · [Result 30](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L30)

```lean
theorem cut_read (i : Fin 3) (m : Pattern) (g : Ω → ℝ) (X : Ω) :
    readBlock g m (cutFlip i * X) = (-1 : ℝ)^cutCount i m * readBlock g m X
```

### 31. `odd_cut_mean`

[Source 1823–1824](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1823) · [Axiom command 2253](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2253) · [Result 31](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L31)

```lean
theorem odd_cut_mean (i : Fin 3) (m : Pattern) (g : Ω → ℝ) (ho : Odd (cutCount i m)) :
    ∫ X, density X * readBlock g m X ∂μ₃ = 0
```

### 32. `unequal_cut_product`

[Source 1831–1833](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1831) · [Axiom command 2254](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2254) · [Result 32](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L32)

```lean
theorem unequal_cut_product (i : Fin 3) (m n : Pattern) (f g : Ω → ℝ)
    (ho : Odd (cutCount i m + cutCount i n)) :
    ∫ X, density X * (readBlock f m X * readBlock g n X) ∂μ₃ = 0
```

### 33. `double_line`

[Source 1863–1865](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1863) · [Axiom command 2255](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2255) · [Result 33](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L33)

```lean
theorem double_line (s : Site3D Λ) (i : Fin 3) :
    (∫ X, density X * χ (walkVal (lineWalk s i 4) X * walkVal (lineWalk s i 4) X) ∂μ₃)
      ≤ -0.962
```

### 34. `directed_join`

[Source 1927–1930](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1927) · [Axiom command 2256](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2256) · [Result 34](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L34)

```lean
theorem directed_join (A b B : SU2Group) :
    joined A b B = χ (A * B) ∧ repeated A b B = χ (A * b * B⁻¹ * b) ∧
    edgeResidual A b B = repeated A b B + joined A b B / 2 ∧
    halfDifference A b B = 3/4 * joined A b B - edgeResidual A b B / 2
```

### 35. `common_edge_haar`

[Source 1947–1949](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L1947) · [Axiom command 2257](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2257) · [Result 35](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L35)

```lean
theorem common_edge_haar (A B : SU2Group) :
    (∫ b, edgeResidual A b B ∂μH) = 0 ∧
    (∫ b, halfDifference A b B ∂μH) = 3/4 * χ (A * B)
```

### 36. `same_bond_two_norms`

[Source 2013–2015](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2013) · [Axiom command 2258](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2258) · [Result 36](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L36)

```lean
theorem same_bond_two_norms (b : SU2Group) :
    (∫ A, ∫ B, edgeResidual A b B ^ 2 ∂μH ∂μH) = 3/4 ∧
    (∫ A, ∫ B, halfDifference A b B ^ 2 ∂μH ∂μH) = 3/4
```

### 37. `two_private_haar`

[Source 2042–2043](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2042) · [Axiom command 2259](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2259) · [Result 37](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L37)

```lean
theorem two_private_haar (s t : Bool) (L R M N b : SU2Group) :
    (∫ u, ∫ v, edgeResidual (orient s L R u) b (orient t M N v) ^ 2 ∂μH ∂μH) = 3/4
```

### 38. `spatial_center`

[Source 2054–2056](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2054) · [Axiom command 2260](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2260) · [Result 38](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L38)

```lean
theorem spatial_center (x y : Ω → ℝ) (hx : Continuous x) (hy : Continuous y) :
    (∫ V, source x V * y V ∂μ₃) =
      covariance μ₃ spatial x y / (∫ V, spatial V ∂μ₃)^2
```

### 39. `edge_spatial_orders`

[Source 2075–2080](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2075) · [Axiom command 2261](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2261) · [Result 39](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L39)

```lean
theorem edge_spatial_orders (A b B : Ω → SU2Group)
    (hA : Continuous A) (hb : Continuous b) (hB : Continuous B) :
    let x := fun V ↦ χ (A V * b V)
    let y := fun V ↦ edgeResidual (A V) (b V) (B V)
    (∫ V, source x V * y V ∂μ₃)^2 + (∫ V, source y V * x V ∂μ₃)^2 =
      2 * (covariance μ₃ spatial x y)^2 / (∫ V, spatial V ∂μ₃)^4
```

### 40. `common_probability`

[Source 2095–2096](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2095) · [Axiom command 2262](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2262) · [Result 40](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L40)

```lean
theorem common_probability :
    0 < (∫ V, spatial V ∂μ₃) ∧ (∫ V, density V ∂μ₃) = 1
```

### 41. `squareSum_eq`

[Source 2110–2112](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2110) · [Axiom command 2263](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2263) · [Result 41](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L41)

```lean
theorem squareSum_eq {I : Type} [Fintype I] {f : I → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    squareSum f = charge μ₃ spatial f / (∫ V, spatial V ∂μ₃)^4
```

### 42. `common_law_joint`

[Source 2123–2127](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2123) · [Axiom command 2264](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2264) · [Result 42](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L42)

```lean
theorem common_law_joint (s t : ℝ) {J K : Type} [Fintype J] [Fintype K]
    {f : J → Ω → ℝ} {g : K → Ω → ℝ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ j, Continuous (g j)) :
    (s * t) * squareSum (Sum.elim f g) ≤
      (s+t) * t * squareSum f + (s+t) * s * squareSum g
```

### 43. `unequal_cut_centered`

[Source 2136–2138](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2136) · [Axiom command 2265](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2265) · [Result 43](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L43)

```lean
theorem unequal_cut_centered (i : Fin 3) (m n : Pattern) (f g : Ω → ℝ)
    (ho : Odd (cutCount i m + cutCount i n)) :
    ∫ X, source (readBlock f m) X * readBlock g n X ∂μ₃ = 0
```

### 44. `short_trade`

[Source 2163–2165](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2163) · [Axiom command 2266](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2266) · [Result 44](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L44)

```lean
theorem short_trade (x : ℝ) :
    40 * fundamental ^ 12 * ((1:ℝ)/2 * |x| + 0.113)^2 ≤
      40 * 0.23527 ^ 12 * 0.01505 + 0.0112 * (fundamental ^ 6 * x^2)
```

### 45. `four_period_trade`

[Source 2181–2183](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2181) · [Axiom command 2267](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2267) · [Result 45](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L45)

```lean
theorem four_period_trade (z : ℝ) :
    102262 * 10100 * (0.00849365 + 0.0112*z^2) + 102262 * 92162 * 0.0101^2 <
      92162 * 10100 * (0.0081264 * (1.1382 + 0.7*z^2)^2 - 0.00006939)
```

### 46. `endpoint_ratio`

[Source 2187–2190](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2187) · [Axiom command 2268](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2268) · [Result 46](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L46)

```lean
theorem endpoint_ratio :
    0 < taylorTotal (12223/25000) (boxFull4D 2) ∧
    (taylorTotal (12223/25000) (boxHalf4D 2)^2 /
      taylorTotal (12223/25000) (boxFull4D 2) ≤ 3176/3125 ↔ 0 ≤ credit)
```

### 47. `neutral_trade`

[Source 2199–2203](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2199) · [Axiom command 2269](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2269) · [Result 47](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L47)

```lean
theorem neutral_trade (x : Fin 1152 → ℝ) (y : Fin 256 → ℝ) :
    (∑ i, 40 * fundamental ^ 12 * ((1:ℝ)/2 * |x i| + 0.113)^2) +
      (∑ i, 36 * fundamental ^ 12 * ((1:ℝ)/2 * |y i| + 0.113)^2) ≤
    0.000023934748 + 0.0112 *
      ((∑ i, fundamental ^ 6 * (x i)^2) + ∑ i, fundamental ^ 6 * (y i)^2)
```

### 48. `full_trial`

[Source 899–901](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L899) · [Axiom command 2270](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.lean#L2270) · [Result 48](RationalContractionOfTheTwoPeriodicWilsonHaarProducts4D.out#L48)

```lean
theorem full_trial (f : Ω → ℝ) (hf : Continuous f) :
    kernelForm SU2Group Λ W f ^ 4 ≤
      (∫ V, f V * f V ∂μ₃)^4 * (1.00000154 * taylorTotal endpoint (boxFull4D 2))
```
