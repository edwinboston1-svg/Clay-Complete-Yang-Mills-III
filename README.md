# ClayMasterAssembly4D: the verification folder

Main file: `Aperanton/ClayMasterAssembly4D.lean` (Lean 4.35.0, Mathlib at the revision pinned in
`lake-manifest.json`). Library commit: `c7e30cbd82e885a0e7221cc0450163de875ceb9a`, 2026-12-16.
The main file is the library's file as of commit `8fe940b75e1997b5697f10452d5dea5f543e1365`.

The [index](INDEX.md) links all 1,246 Lean modules. Its first table lists the 246 files
beyond the first 1,000 shown on GitHub.

The [sparse Wilson comparison](Aperanton/SparseWilson4D.lean) accompanies Sections 6.2
and 6.4 of the preprint. The [axiom report](Probes/SparseWilson4D/Axioms_SparseWilson4D.out)
covers its 35 theorems and lemmas. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

The main file is one module: 45 theorems, 13 definitions and 13 aliases, in 19 pieces. Its header
lists the pieces in order. The comment above each statement says what the statement is proved
from, and the statement itself, with every hypothesis it takes, is what `#check` prints (step 5
below).

## 1. What is in the folder

* `Aperanton/`: 1,246 library modules. 914 are the main module and every library module it
  imports, down to Mathlib. 332 more are the modules cited beside the main file that it does not
  import, with their imports; among them are the roots entered after the main file (section 4).
  `MODULES.tab.txt` lists every module with its root line in the library and its place.
* `Aperanton.lean`: the root file. It imports the main module, then the cited modules.
* `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the package files of the library.
* `Probes/`: for each module that has one, the axiom probe `Axioms_<Module>.lean` and its
  record `Axioms_<Module>.out` (1,210 files).
* `records/`: the records of the five entries of the main module (the root builds, the probe
  runs, the compiles of the text alone before the entries).
* `The mass gap of four-dimensional Yang-Mills theory from the Wilson lattice - Edwin Boston III - 2026-12-12.md`:
  the preprint, as its text stood on 2026-12-16. Each statement it marks **Proven** names the
  Lean declarations that state it.
* `MANIFEST.sha256.txt`: every file with its SHA-256, its size and, for a library file, its git
  blob at the library commit above. `SHA256SUMS`: the same digests in the form `sha256sum -c`
  reads.

The library files and probes come from the pinned revision above. `SparseWilson4D` and its
probe are published here alongside that revision. The module list follows both `import` and
`public import` declarations. The main assembly file is unchanged.

## 2. How to verify

1. Install `elan` (the Lean toolchain manager). The file `lean-toolchain` selects Lean 4.35.0.
2. In this folder: `lake exe cache get` (the compiled files of Mathlib at the pinned revision).
3. `lake build Aperanton.ClayMasterAssembly4D` compiles the main module and the 913 library
   modules it imports. `lake build` compiles all 1,246.
4. The axioms: `lake env lean Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.lean`.
   Compare the output with `Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.out`:
   58 statements; 57 depend on `propext`, `Classical.choice`, `Quot.sound` and one
   (`le_walkSide`) on `propext` alone. No statement depends on `sorryAx` or on an added axiom.
5. A statement with all of its hypotheses: in a file that begins
   `import Aperanton.ClayMasterAssembly4D`, the line
   `#check @Aperanton.ClayMasterAssembly4D.completeTheory_of_either_route`
   prints it. The same for any other name of the main file.
6. The files: `sha256sum -c SHA256SUMS`.

For the sparse comparison run `lake build Aperanton.SparseWilson4D` followed by
`lake env lean Probes/SparseWilson4D/Axioms_SparseWilson4D.lean`. The recorded output
includes the exit code on the last line.

* `orbit_cost` proves absolute summability of the change in the integrated signed tilt
  increment when configurations with too many rough plaquettes in a ball are excluded.
* `wall_iff_sparseStarts` gives the finite-path cost criterion for the Wilson cold route.
  The same bound must hold for every horizon.
* `orbit_obstruction` shows that any sufficiently late failed step on the exact orbit
  forces the two rescaled conditional responses to exceed `1/1920` and `1/960` at one
  intermediate coupling.

## 3. The records of the library's own run

* `records/build_root1264_ClayMasterAssembly4D_bolstered.verdict.txt`: the root build of the
  library with the main module in its present text (2026-12-13 03:08 to 03:09 EST): the module
  built, the build completed, no warning that names the module, the probe of 58 statements.
* `records/bolster_1213y.log`: that entry (Piece 19), commit `8fe940b75e`.
* `records/bolster_1213x.log`: the entry before it (six comments written again; no line outside
  a comment changed), commit `458f03fc3c`.
* `records/bolster_1213w.log`: the entry of Pieces 14 to 18, commit `197cb6de46`.
* `records/bolster_1212u.out`: the entry of Piece 13, commit `b894484a13`.
* `records/enter_1212t.out`: the first entry of the main module (Pieces 1 to 12), commit
  `4eade36bbf`.
* `records/ClayMasterAssembly4D.*.out`: the text put to the kernel alone before each entry, with
  one `#print axioms` line for each statement in the later ones (`LEAN_RC=0`).

A build of this folder from an empty `.lake` directory was not run before the folder was
written. The files are the library's, every import of a file of the folder is a file of the
folder or of a pinned dependency (Mathlib, Batteries), and the library's root build at the commit
above is the build of record.

## 4. The roots entered after the main file

The library's root file has 1,394 lines at the commit above; the main file is root 1264. The
130 modules of the roots 1265 to 1394 are in this folder with their imports and their probes.
Each probe record `Probes/<Module>/Axioms_<Module>.out` lists the axioms of every statement of
its module; for the roots 1338 to 1394 every statement depends on `propext`,
`Classical.choice` and `Quot.sound` only.

The roots entered on 2026-12-15:

* 1338 `CurrentStateToMillennium4D`: four criteria for cold boxes at unbounded couplings, the
  step of one scale above a threshold (`UVTwoLoopDyadicStep4D`), five routes to the cold
  sequences, the statement `millennium_master_assembly_4D` from one route and the four
  statements on the fields, and nine statements of the library in one structure
  (`currentAperantonState4D`).
* 1339: the variance of the action and the zeros of the box totals.
* 1340 `HardPartsProved4D`, 1341 `RemainingPillarsProved4D`: shells and the one-loop shift,
  the explicit form of a sequence with summable two-loop steps, a determinant bound relative
  to the matrix, sums over pieces that exclude one another, pairs of paths, the traces of the
  powers of a symmetric matrix, a twist through a plane, a bound of the gap from a surviving
  correlation.
* 1342 to 1345: the Hessian of a block near the flat field, the commutators of a frame of a
  Lie subalgebra, the second order of the deficit carried to an integral, the third order of
  the deficit of a square.
* 1346 `WeitzenbockSplitAndHaarJacobian4D`: on every periodic box, for every field of unitary
  matrices on the links, the curl form plus the gauge-fixing form is the Bochner form plus the
  Weitzenböck form; the frames of so(3) and u(1); the commutators of an element with a frame.
* 1347 `BalabanBlockPropagatorCoercivity4D`, 1348
  `BalabanShermanMorrisonAndTomboulisDecimation4D`: the flat form with a block average on
  blocks of sixteen sites between `min 2 γ` and `16 + γ` times the square norm, at every
  size of the box; the inverse of a diagonal matrix plus a rank-one matrix in closed form; the
  lattice symbol against `|k|²`.
* 1349 to 1355 (`Aperanton.WilsonStepControl`): one blocking step of the stapled weight to
  second order with a cubic bound, and the comparison along a ladder as a sum of signed moment
  sums (`uv_iff_moments`: `UVTwoLoopDyadicStep4D` as an equivalence).
* 1356 to 1361 (`Aperanton.SignedWilson`): the comparison `D` of a faithful carrier at the
  two-loop coupling `T y`, with `c` its one-loop slope. `half_drop`: `D(y, 2N) ≤ D(y, N) / 2`
  for `D(y, N) ≤ 1/80`. `increment_abs`: `|D(z, m) - D(y, m)| ≤ ((z - y)/y) (2m)⁴ P(d, y)` for
  `0 < y ≤ z`. `uniform_window`, `signed_window`: for `y ≥ 4c` and
  `n⁴ ≤ y / (81920 c P(d, y))`, `|D(T y, 2n) - D(y, 2n)| ≤ 1/160`, and from `D(y, n) ≤ 1/80`
  the signed mean at rung zero, `D(T y, 2n) - D(y, n)`, is at most `1/80 - D(y, n)`.
  `uniform_matching`: for `y ≥ 4c` and `D(y, n) ≤ 1/80` the signed mean is at most
  `areaCost F n - D(y, n) / 2`. `failure_contact`: for `D(y, N) ≤ 1/80`, `0 < h`, `2h < y` and
  `D(y + h, 2N) > 1/80` there is `x = y + h t` with `-2 < t < 1`, `D(x, 2N) < 1/80`,
  `h D'(x, 2N) = (2t + 5)/960` and `h² D''(x, 2N) ≥ 1/480`.

The roots entered after those, to 2026-12-16 (1362 to 1394). Each module's header states its
statements with every hypothesis they take, and the table below lists the modules. The roots
1389 to 1394 are on the integral over one block of the lattice:

* 1389 `UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D`: the smooth background of the
  unit coarse field is the unit field, and the block Hessian at the unit field is bounded below
  by `min (β / 46208) (a / 32) + c_R / 12` times the square norm.
* 1390 `CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D`: the block Hessian
  is bounded below by `min (β / 2691840) (a / 192) + c_R / 12` times the square norm at every
  background whose links inside the blocks are within `δ` of one, `52 δ ≤ 1`, with no
  condition on the links that leave a block; the same at the smooth background of a coarse
  field with small Wilson deficit. A field on the non-tree links with plaquettes within `ε` of
  one and stapled deficits at most `a τ²` is within `20 τ + 3 ε + (27/2) s` of the smooth
  background; outside the chart set the integrand of the block integral is at most
  `exp (2 a d |L_c|) · exp (−min (β ε² / 2) (a τ²))`. The chart set around the smooth
  background lies between two chart sets around the block background, and its complement
  under the block integrand lies inside the tail `stepStapledNonChartTail`.
* 1391 `BlockIntegralRankMTailAndLinearTransport4D`: the Gaussian integral over a product of
  balls with the tail factor `|I| (1 − θ)^(−m/2) exp (−(θ c / 2) r²)`, the determinant-ratio
  sandwich with that tail, and the two-sided bound of the forms of the block Hessian at a
  background with every link within `ε` of one.
* 1392 `VolumeFreeComparisonPerturbationAndBulkCancellation4D`: a common number in the
  logarithms of the totals of the two boxes cancels from the comparison, with the bounds
  `768 M / a⁴` and `768 ε / a⁴`; a two-phase pair in which a cold box is not cold after a shift
  of the setting of order `N⁻⁴`.
* 1393 `TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D`: at a background
  with every link within `ε` of one, `2 n log (1 − η₀) ≤ log det H_U − log det H_1 ≤
  2 n log (1 + η₀)` and `|tr (Y^(j+1))| ≤ n (3 η₀)^(j+1)`,
  `η₀ = sqrt ((384 β + 320000 a) ε² / c₁)`.
* 1394 `CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D`: the saddle pullback and the
  determinant-ratio sandwich under a bound `η_g` of the covariant differences of the coarse
  curvature; the determinant ratio of the smooth background against the block background at
  every coarse field with small shifts; `det H_{g·U} = det H_U` for every gauge transformation
  `g`; and, for the weight `W` of the step at the Wilson fine weight,
  `|log (W(V) / W(1)) − (−β S_W − (1/2) (log det H_V − log det H_1))| ≤ E_g + E_1 −
  log (1 − δ_tail) + C / I_block(V) + C / I_block(1)`.

Root 1319 (`covSmoothQuarter_stapledPath_reduction_of_gradBound`,
`covSmoothQuarter_stapledWireDeficit_eighth_le_of_gradBound`) and root 1321
(`curvedQuadHessMat_quadForm_exists`, `posDef_logDet_and_trace_bounds_of_form_sandwich`) carry
statements added on 2026-12-15 and 2026-12-16.

| root | module |
|---|---|
| 1265 | `OneColdBoxGivesOneClusteringRateOnEveryLargerTorus4D` |
| 1266 | `PlaquetteEnergySumsClusterInTheVarianceFormOnEveryLargeTorus4D` |
| 1267 | `WilsonExpectationAsANormalisedDensityOnFieldsWrittenSiteBySite4D` |
| 1268 | `ConvergenceOnADenseSetWithOneSeminormBoundIsConvergenceEverywhere` |
| 1269 | `OutsideStatementOfTheContinuumLimitOfSU2AndItsLatticeMeasure4D` |
| 1270 | `ColdBoxesAlongTheOutsideCouplingsGiveTheGapOfTheOutsideLimit4D` |
| 1271 | `SeparatedTensorsOfTheOutsideStatementAreFlatAtCollisions4D` |
| 1272 | `TheGapOfTheOutsideLimitAlongItsOwnTimeAxis4D` |
| 1273 | `TheReflectedPairingOfTheOutsideStatementIsASymmetricPositiveForm4D` |
| 1274 | `TheSchwingerFunctionsOfTheOutsideStatementGrowPolynomiallyAlongTimeTranslations4D` |
| 1275 | `TheOsterwalderSchraderDatumOfTheOutsideLimitAndItsMassGap4D` |
| 1276 | `ColdBoxesAlongTheOutsideCouplingsAreColdBoxesAtUnboundedCouplings4D` |
| 1277 | `TheOsterwalderSchraderDatumOfTheOutsideLimitIsNotTheVacuumAlone4D` |
| 1278 | `ThePartialDerivativesOfTheOutsideStatementPassThroughSumsAndConvolutions4D` |
| 1279 | `TestsCarriedByDistinctPointsAreLimitsOfSumsOfSeparatedTensors4D` |
| 1280 | `IteratedLineDerivativesAlongListsAndTheirProductBound4D` |
| 1281 | `FlatTestsOfTheOutsideStatementAreLimitsOfTestsCarriedByDistinctPoints4D` |
| 1282 | `TheOutsideLimitOnEveryFlatTestIsFixedByItsLatticeMoments4D` |
| 1283 | `OneColdBoxAboveTheThresholdIsTheAnchorOfTheTarget4D` |
| 1284 | `UVAveragedDobrushinAndWeylAnisotropy4D` |
| 1285 | `FreeLandingColdCrossoverAndBulkCoexistenceFoil4D` |
| 1286 | `DynamicCenteredDuhamelFTC4D` |
| 1287 | `PureUVCellAveragedSymanzikIsotropyAndUrsell4D` |
| 1288 | `S3MeridianW1AndKeptDobrushinRow4D` |
| 1289 | `KeptWireFatBlockRGKernel4D` |
| 1290 | `MultiscaleWeylMidpointAndStressWardNoetherBridge4D` |
| 1291 | `BoostTRDVZeroInteriorEntropyAndSchur4D` |
| 1292 | `MetricLipschitzDobrushinAndS3Meridian4D` |
| 1293 | `KantorovichDobrushinAndS3Hessian4D` |
| 1294 | `UVBrillingerCumulantAndGoodEventAF4D` |
| 1295 | `SquareRootPlaquetteCurvatureAndTask6Fix4D` |
| 1296 | `PeriodicWalshTwistAndSUNFrustratedBarrier4D` |
| 1297 | `StapledPolymerTwoLoopTrajectoryAndTransfer4D` |
| 1298 | `CentrelessFluxVoidAndE8Group4D` |
| 1299 | `Su2HeatBathTuran` |
| 1300 | `AdaptiveResolventAndFrobeniusSphereDominance4D` |
| 1301 | `MultiChannelTensorSO4Dim6Suppression4D` |
| 1302 | `PerfectDecimationBesselConcavityAndBCStarNematic4D` |
| 1303 | `ColdStepContractReading4D` |
| 1304 | `MCLU4aAndUrsellBridge` |
| 1305 | `FluxSurfaceGasStarTableAndColdWindowStatement4D` |
| 1306 | `SingleStepCurvedSaddleAndClusterPushforward4D` |
| 1307 | `DyadicWrappingMonotonicityAndPolymerReblockStep4D` |
| 1308 | `SmallFieldPolymerReblockAndFormBWeld4D` |
| 1309 | `IteratedFineCubeScheduleAndColdBoxFloor4D` |
| 1310 | `IntrinsicOrbitLaplacianAndBanachStep4D` |
| 1311 | `CoarseSmallFieldCutoffAndPeierlsMismatch4D` |
| 1312 | `BalabanThreeZoneCutoffAndDressedAnnulus4D` |
| 1313 | `SymanzikRectDominationAndDressedCutoffRemoval4D` |
| 1314 | `NonTreeChartLocalizationAndSaddleSplit4D` |
| 1315 | `CoarseBlockBackgroundActionAndChartCutoff4D` |
| 1316 | `LocalCellPolymerPartitionAndVolumeFreeNonChart4D` |
| 1317 | `SmoothQuarterAngleBackgroundAndSaddleRelaxation4D` |
| 1318 | `CovariantQuarterSaddleActionAndNonlinearRelaxation4D` |
| 1319 | `CurvedQuarterSaddleFluctuationExpansion4D` |
| 1320 | `CurvedStapledKernelNormalizationAndGaussianSaddle4D` |
| 1321 | `CurvedGaussianDetEvaluationAndOddTaylorFlow4D` |
| 1322 | `AdjointRPAndPfaffianTwistDeletion4D` |
| 1323 | `TwoLoopSandwichIncrementWindowAndThresholdAboveALargeStep4D` |
| 1324 | `StandingWaveOfTheBoxRelativeToTheUprightConfiguration4D` |
| 1325 | `ComparisonOfABoxReadThroughAnIsometryOfItsWaveSpace4D` |
| 1326 | `TwistRatioOfTheIsingGaugeTotalFallsWithTheDial4D` |
| 1327 | `ForwardStepAtTheLastColdCouplingsGivesColdBoxesAtUnboundedCouplings4D` |
| 1328 | `ComparisonContinuedToComplexCouplingsGivesColdBoxesAtUnboundedCouplings4D` |
| 1329 | `PartitionFunctionsFreeOfZerosNearTheRealCouplingsGiveColdBoxesAtUnboundedCouplings4D` |
| 1330 | `AbsenceOfZerosOfThePartitionFunctionsAloneGivesColdBoxesAtUnboundedCouplings4D` |
| 1331 | `ColdBoxesAtUnboundedCouplingsOrZerosAccumulatingAtTheFirstCouplingThatIsNotCold4D` |
| 1332 | `ExactCurvedWilsonHessianAndParamagneticSplit4D` |
| 1333 | `ZerosAtTheFirstCouplingWithNoColdBoxAndTheLastColdCouplingsOfTheLadder4D` |
| 1334 | `InverseSquareKnabeAndPinnedBoxBismutWard4D` |
| 1335 | `ZeroModeCommutatorSimonBartaGap4D` |
| 1336 | `LocalAxialGaugeCurvatureBoundAndHessianPerturbation4D` |
| 1337 | `ParamagneticResolventFloorAndSpectralLogDetSplit4D` |
| 1338 | `CurrentStateToMillennium4D` |
| 1339 | `VarianceOfTheActionKeepsTheZerosOfTheBoxTotalsOffTheRealAxisAndTheDensityReadings4D` |
| 1340 | `HardPartsProved4D` |
| 1341 | `RemainingPillarsProved4D` |
| 1342 | `CurvedBlockHessianCubicControlAndLocalBoxStability4D` |
| 1343 | `GeneralSimpleLieParaSplit4D` |
| 1344 | `Section5ToIntegralBridge4D` |
| 1345 | `SquareDeficitThirdOrderAndFrames4D` |
| 1346 | `WeitzenbockSplitAndHaarJacobian4D` |
| 1347 | `BalabanBlockPropagatorCoercivity4D` |
| 1348 | `BalabanShermanMorrisonAndTomboulisDecimation4D` |
| 1349 | `LogBlock` |
| 1350 | `WilsonBlock` |
| 1351 | `WilsonRemainder` |
| 1352 | `WilsonTilt` |
| 1353 | `WilsonInduction` |
| 1354 | `WilsonAccuracy` |
| 1355 | `WilsonTrace` |
| 1356 | `SignedContact` |
| 1357 | `SignedTwoLoop` |
| 1358 | `SignedArea` |
| 1359 | `SignedUniform` |
| 1360 | `SignedDensity` |
| 1361 | `SignedWindow` |
| 1362 | `ObstructionsAAndBFrontier4D` |
| 1363 | `CurlChannelOfTheBoxAndBlockForm4D` |
| 1364 | `FinalCurrentStateToClayStandard4D` |
| 1365 | `AssemblyLimitDataOnTheComplexNumbers4D` |
| 1366 | `ColdBoxesAlongTheOrbitAtEverySize4D` |
| 1367 | `ColdOrbitOfTheWilsonComparison4D` |
| 1368 | `TwoWallsToClayStandard4D` |
| 1369 | `FinishLineUnificationAndReduction4D` |
| 1370 | `UnifiedColdRouteAtTheWilsonComparison4D` |
| 1371 | `SectorSplitOfABlockMatrixAndTheGainAtSecondOrder4D` |
| 1372 | `TwoWallsAtTheWilsonComparison4D` |
| 1373 | `TwoWallsToClayMillennium4D` |
| 1374 | `ParamagneticWholeFieldOfALieSubalgebraFrame4D` |
| 1375 | `TwoWallsToClayMillenniumAtTheWilsonComparison4D` |
| 1376 | `ComparisonStepFromTheLogarithmsOfTheTwoTotals4D` |
| 1377 | `AffineNodeDeletionAndRankFourBuildingHecke` |
| 1378 | `TwoHalvesOfATwoFormAndAxisReflection4D` |
| 1379 | `BoxFluctuation` |
| 1380 | `WilsonSixPairs` |
| 1381 | `FiniteWilsonCost` |
| 1382 | `OSSupport` |
| 1383 | `PositiveTimeMillennium4D` |
| 1384 | `SlopeAtTheBarFromTheSizesOfTheTwoTotalsOffTheDial4D` |
| 1385 | `TheTwoTotalsNearTheDialAndAFourthPowerGain4D` |
| 1386 | `WilsonChart` |
| 1387 | `WilsonCosine` |
| 1388 | `WilsonDeterminant` |
| 1389 | `UnitBackgroundAndReferenceCoercivityOfTheBlockHessian4D` |
| 1390 | `CoercivityOfTheBlockHessianAtBackgroundsNearOneInsideTheBlocks4D` |
| 1391 | `BlockIntegralRankMTailAndLinearTransport4D` |
| 1392 | `VolumeFreeComparisonPerturbationAndBulkCancellation4D` |
| 1393 | `TraceTermsOfTheBlockHessianAtBackgroundsWithEveryLinkNearOne4D` |
| 1394 | `CurvedBlockIntegralFullStepAndLargeGaugeSpectral4D` |

