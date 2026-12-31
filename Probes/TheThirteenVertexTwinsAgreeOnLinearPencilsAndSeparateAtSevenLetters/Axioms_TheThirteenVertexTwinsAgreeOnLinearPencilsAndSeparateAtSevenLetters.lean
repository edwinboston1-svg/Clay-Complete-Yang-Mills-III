import Aperanton.TheThirteenVertexTwinsAgreeOnLinearPencilsAndSeparateAtSevenLetters

/-! Axiom dependencies of the root and its supporting declarations. -/

set_option autoImplicit false

-- TwoThirteenVertexTriangulationsFirstDifferAtSevenLetters
#print axioms ThirteenVertexTwins.Vertex
#print axioms ThirteenVertexTwins.Square
#print axioms ThirteenVertexTwins.Faces
#print axioms ThirteenVertexTwins.firstFaces
#print axioms ThirteenVertexTwins.secondFaces
#print axioms ThirteenVertexTwins.adjacency
#print axioms ThirteenVertexTwins.degreeMatrix
#print axioms ThirteenVertexTwins.Letter
#print axioms ThirteenVertexTwins.orderedProduct
#print axioms ThirteenVertexTwins.orderedTrace
#print axioms ThirteenVertexTwins.forward
#print axioms ThirteenVertexTwins.backward
#print axioms ThirteenVertexTwins.rotations
#print axioms ThirteenVertexTwins.forwardValues
#print axioms ThirteenVertexTwins.backwardValues
#print axioms ThirteenVertexTwins.shortWordsAgree
#print axioms ThirteenVertexTwins.sevenLetterClassification
#print axioms ThirteenVertexTwins.distinctRotations
#print axioms ThirteenVertexTwins.traceRecord
#print axioms ThirteenVertexTwins.exceptionalRecords
#print axioms ThirteenVertexTwins.liftEntries
#print axioms ThirteenVertexTwins.traceLift
#print axioms ThirteenVertexTwins.productIntertwines
#print axioms ThirteenVertexTwins.noSimultaneousSimilarity

-- AllLinearPencilsOfTheThirteenVertexTwinsHaveEqualDeterminants
#print axioms ThirteenVertexTwins.pencil
#print axioms ThirteenVertexTwins.movingMatrix
#print axioms ThirteenVertexTwins.movingMatrixIntertwines
#print axioms ThirteenVertexTwins.universalPencilIdentity
#print axioms ThirteenVertexTwins.allLinearPencilsAgree

-- ArbitraryAttachmentsToTheSixCoreVerticesPreservePencilEquality
#print axioms ThirteenVertexTwins.movingMatrixOnCore
#print axioms ThirteenVertexTwins.Enlarged
#print axioms ThirteenVertexTwins.inCore
#print axioms ThirteenVertexTwins.attachedPencil
#print axioms ThirteenVertexTwins.attachedPencilEntry
#print axioms ThirteenVertexTwins.arbitraryCoreDeterminant

-- EveryCommonIntertwinerOfTheThirteenVertexTwinsVanishes
#print axioms ThirteenVertexTwins.degreeFilter
#print axioms ThirteenVertexTwins.filteredWalk
#print axioms ThirteenVertexTwins.returnInFirst
#print axioms ThirteenVertexTwins.noReturnInSecond
#print axioms ThirteenVertexTwins.everyCommonIntertwinerVanishes

-- TheThirteenVertexTwinsAgreeOnLinearPencilsAndSeparateAtSevenLetters
#print axioms ThirteenVertexTwins.exceptionalTermsCancel
#print axioms ThirteenVertexTwins.firstDifferenceAtSeven
#print axioms ThirteenVertexTwins.pencilAgreementAndZeroCommonIntertwiner
