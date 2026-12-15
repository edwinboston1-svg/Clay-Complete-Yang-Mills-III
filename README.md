# ClayMasterAssembly4D: the verification folder

Main file: `Aperanton/ClayMasterAssembly4D.lean` (Lean 4.35.0, Mathlib at the revision pinned in
`lake-manifest.json`). Library commit: `fe7e86127d74fdbe36650097b7064d20dcfd0e49`, 2026-12-15.
The main file is the library's file as of commit `8fe940b75e1997b5697f10452d5dea5f543e1365`.

On GitHub the web page of `Aperanton/` lists the first 1,000 of its 1,126 files and says that 126
entries were left out of the list. All 1,126 files are in the repository. `INDEX.md` links every
one of them, the 126 unlisted files first.

The main file is one module: 45 theorems, 13 definitions and 13 aliases, in 19 pieces. Its header
lists the pieces in order. The comment above each statement says what the statement is proved
from, and the statement itself, with every hypothesis it takes, is what `#check` prints (step 5
below).

## 1. What is in the folder

* `Aperanton/`: 1,126 library modules. 830 are the main module and every library module it
  imports, down to Mathlib. 296 more are the modules cited beside the main file that it does not
  import, with their imports; among them are the roots entered after the main file (section 4). `MODULES.tab.txt` lists every module with its root line in the
  library and its place.
* `Aperanton.lean`: the root file. It imports the main module, then the cited modules.
* `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: the package files of the library.
* `Probes/`: for each module that has one, the axiom probe `Axioms_<Module>.lean` and its
  record `Axioms_<Module>.out` (1,140 files).
* `records/`: the records of the five entries of the main module (the root builds, the probe
  runs, the compiles of the text alone before the entries).
* `MANIFEST.sha256.txt`: every file with its SHA-256, its size and, for a library file, its git
  blob at the library commit above. `SHA256SUMS`: the same digests in the form `sha256sum -c`
  reads.

Every file under `Aperanton/` and `Probes/` and the three package files are byte for byte the
files of the library at the commit above.

## 2. How to verify

1. Install `elan` (the Lean toolchain manager). The file `lean-toolchain` selects Lean 4.35.0.
2. In this folder: `lake exe cache get` (the compiled files of Mathlib at the pinned revision).
3. `lake build Aperanton.ClayMasterAssembly4D` compiles the main module and the 829 library
   modules it imports. `lake build` compiles all 1,126.
4. The axioms: `lake env lean Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.lean`.
   Compare the output with `Probes/ClayMasterAssembly4D/Axioms_ClayMasterAssembly4D.out`:
   58 statements; 57 depend on `propext`, `Classical.choice`, `Quot.sound` and one
   (`le_walkSide`) on `propext` alone. No statement depends on `sorryAx` or on an added axiom.
5. A statement with all of its hypotheses: in a file that begins
   `import Aperanton.ClayMasterAssembly4D`, the line
   `#check @Aperanton.ClayMasterAssembly4D.completeTheory_of_either_route`
   prints it. The same for any other name of the main file.
6. The files: `sha256sum -c SHA256SUMS`.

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

The library's root file has 1,361 lines at the commit above; the main file is root 1264. The
97 modules of the roots 1265 to 1361 are in this folder with their imports and their probes.
Each probe record `Probes/<Module>/Axioms_<Module>.out` lists the axioms of every statement of
its module; for the roots 1338 to 1361 every statement depends on `propext`,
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
* 1356 to 1361 (`Aperanton.SignedWilson`): the comparison `D` at the two-loop coupling
  `T y`. `increment_abs`: `|D(z, m) - D(y, m)| ≤ ((z - y)/y) (2m)⁴ P(d, y)` for
  `0 < y ≤ z`. `uniform_window`, `signed_window`: for `y ≥ 4c` and
  `n⁴ ≤ y / (81920 c P(d, y))`, `|D(T y, 2n) - D(y, 2n)| ≤ 1/160`, and a cold box of side
  `n` at `y` has signed mean at most `1/80 - D(y, n)`. `failure_contact`: what a failure of
  the step at a side forces on the slope and the curvature of `D` in the coupling. These
  statements on the step are for the sides in the stated range.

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

