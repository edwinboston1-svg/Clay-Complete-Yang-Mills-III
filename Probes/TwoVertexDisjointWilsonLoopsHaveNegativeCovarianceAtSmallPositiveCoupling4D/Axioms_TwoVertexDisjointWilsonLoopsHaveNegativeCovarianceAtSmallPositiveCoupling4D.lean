import Aperanton.TwoVertexDisjointWilsonLoopsHaveNegativeCovarianceAtSmallPositiveCoupling4D

/-! Axiom dependencies of the root and its supporting declarations. -/

set_option autoImplicit false

-- UnitQuaternionTrace4D
#print axioms WilsonStrip.Link
#print axioms WilsonStrip.Link.ext
#print axioms WilsonStrip.Link.mul_a
#print axioms WilsonStrip.Link.mul_b
#print axioms WilsonStrip.Link.mul_c
#print axioms WilsonStrip.Link.mul_d
#print axioms WilsonStrip.Link.one_def
#print axioms WilsonStrip.Link.inv_def
#print axioms WilsonStrip.Link.tr
#print axioms WilsonStrip.Link.i
#print axioms WilsonStrip.Link.j
#print axioms WilsonStrip.Link.k
#print axioms WilsonStrip.Link.tr_one
#print axioms WilsonStrip.Link.tr_inv
#print axioms WilsonStrip.Link.tr_swap
#print axioms WilsonStrip.Link.tr_conjugate
#print axioms WilsonStrip.Link.trace_sandwich
#print axioms WilsonStrip.Link.four_translates
#print axioms WilsonStrip.Link.translated_pair
#print axioms WilsonStrip.Link.translated_sandwich

-- HaarTraceContractions4D
#print axioms WilsonStrip.Link.coordinates
#print axioms WilsonStrip.Link.coordinates_measurable
#print axioms WilsonStrip.Link.measurable_a
#print axioms WilsonStrip.Link.measurable_b
#print axioms WilsonStrip.Link.measurable_c
#print axioms WilsonStrip.Link.measurable_d
#print axioms WilsonStrip.Link.measurable_of_coordinates
#print axioms WilsonStrip.Link.measurable_tr
#print axioms WilsonStrip.Link.abs_tr_le
#print axioms WilsonStrip.Link.integrate_four
#print axioms WilsonStrip.Link.haar_trace_pair
#print axioms WilsonStrip.Link.haar_trace_sandwich
#print axioms WilsonStrip.Link.haar_trace_second_moment

-- CompactUnitQuaternionLinks4D
#print axioms WilsonStrip.Link.inducing_coordinates
#print axioms WilsonStrip.Link.embedding_coordinates
#print axioms WilsonStrip.Link.continuous_coordinates
#print axioms WilsonStrip.Link.continuous_a
#print axioms WilsonStrip.Link.continuous_b
#print axioms WilsonStrip.Link.continuous_c
#print axioms WilsonStrip.Link.continuous_d
#print axioms WilsonStrip.Link.continuous_tr
#print axioms WilsonStrip.Link.continuous_of_coordinates
#print axioms WilsonStrip.U
#print axioms WilsonStrip.continuous_U
#print axioms WilsonStrip.change_one_link

-- NormalizedHaarProbabilityOnLinks4D
#print axioms WilsonStrip.linkHaar
#print axioms WilsonStrip.unique_link_probability
#print axioms WilsonStrip.productHaar
#print axioms WilsonStrip.product_haar_translations

-- UnitQuaternionsAsSpecialUnitaryMatrices4D
#print axioms WilsonStrip.Link.matrix
#print axioms WilsonStrip.Link.matrix_trace
#print axioms WilsonStrip.Link.matrix_det
#print axioms WilsonStrip.Link.matrix_mul
#print axioms WilsonStrip.Link.matrix_one
#print axioms WilsonStrip.Link.matrix_inv
#print axioms WilsonStrip.Link.matrix_mem
#print axioms WilsonStrip.Link.matrix_injective
#print axioms WilsonStrip.Link.matrix_onto
#print axioms WilsonStrip.Link.matrixEquivalence
#print axioms WilsonStrip.Link.continuous_matrix_representation
#print axioms WilsonStrip.Link.matrixHomeomorphism
#print axioms WilsonStrip.Link.matrix_haar

-- TwistedWilsonSlice4D
#print axioms WilsonStrip.firstLoop
#print axioms WilsonStrip.secondLoop
#print axioms WilsonStrip.middleSquare
#print axioms WilsonStrip.first_arm_contraction
#print axioms WilsonStrip.two_arm_contraction
#print axioms WilsonStrip.twisted_slice_integral

-- WilsonStripContraction4D
#print axioms WilsonStrip.stripIntegral
#print axioms WilsonStrip.transported
#print axioms WilsonStrip.transported_length
#print axioms WilsonStrip.transported_product
#print axioms WilsonStrip.closeTime
#print axioms WilsonStrip.transported_trace
#print axioms WilsonStrip.closedStrip
#print axioms WilsonStrip.glue_edge
#print axioms WilsonStrip.strip_contraction
#print axioms WilsonStrip.closed_strip_contraction

-- NegativeWeightOfBothTwistedWilsonStrips4D
#print axioms WilsonStrip.reverseArm
#print axioms WilsonStrip.reverse_arm_product
#print axioms WilsonStrip.firstEdges
#print axioms WilsonStrip.secondEdges
#print axioms WilsonStrip.loopLength
#print axioms WilsonStrip.first_edges_length
#print axioms WilsonStrip.second_edges_length
#print axioms WilsonStrip.first_edges_trace
#print axioms WilsonStrip.second_edges_trace
#print axioms WilsonStrip.firstFilling
#print axioms WilsonStrip.secondFilling
#print axioms WilsonStrip.first_filling_integral
#print axioms WilsonStrip.second_filling_integral
#print axioms WilsonStrip.joint_leading_coefficient
#print axioms WilsonStrip.length_for_the_box
#print axioms WilsonStrip.example_degree_fifteen

-- JointHaarWeightOfTwistedWilsonStrips4D
#print axioms WilsonStrip.Fresh
#print axioms WilsonStrip.Joins
#print axioms WilsonStrip.JointFilling
#print axioms WilsonStrip.Joins.integral
#print axioms WilsonStrip.JointFilling.integral

-- JoiningTheFacesOfAWilsonStripInOrder4D
#print axioms WilsonStrip.Box.Letter
#print axioms WilsonStrip.Box.Word
#print axioms WilsonStrip.Box.Piece
#print axioms WilsonStrip.Box.IndependentTranslations
#print axioms WilsonStrip.Box.readLink
#print axioms WilsonStrip.Box.walk
#print axioms WilsonStrip.Box.traceWord
#print axioms WilsonStrip.Box.walk_append
#print axioms WilsonStrip.Box.walk_cons
#print axioms WilsonStrip.Box.avoids
#print axioms WilsonStrip.Box.unchanged
#print axioms WilsonStrip.Box.traces
#print axioms WilsonStrip.Box.square
#print axioms WilsonStrip.Box.squares
#print axioms WilsonStrip.Box.withStrip
#print axioms WilsonStrip.Box.check
#print axioms WilsonStrip.Box.square_factors_unchanged
#print axioms WilsonStrip.Box.traces_unchanged
#print axioms WilsonStrip.Box.join_in_order
#print axioms WilsonStrip.Box.fresh_word

-- CentralSignOfAnArbitraryWilsonWord4D
#print axioms WilsonStrip.Box.centralFlip
#print axioms WilsonStrip.Box.centralFlip_comm
#print axioms WilsonStrip.Box.centralFlip_inv
#print axioms WilsonStrip.Box.centralFlip_twice
#print axioms WilsonStrip.Box.centralFlip_tr
#print axioms WilsonStrip.Box.centralFlip_walk
#print axioms WilsonStrip.Box.IndependentTranslations.word_parity

-- MinimalFillingsOfTwoDisjointFourteenLinkWilsonLoops4D
#print axioms WilsonLoopFillings4D.Mask
#print axioms WilsonLoopFillings4D.weight
#print axioms WilsonLoopFillings4D.boundary
#print axioms WilsonLoopFillings4D.Target
#print axioms WilsonLoopFillings4D.loopX
#print axioms WilsonLoopFillings4D.loopY
#print axioms WilsonLoopFillings4D.joint
#print axioms WilsonLoopFillings4D.Filling
#print axioms WilsonLoopFillings4D.stripX
#print axioms WilsonLoopFillings4D.stripY
#print axioms WilsonLoopFillings4D.slab0
#print axioms WilsonLoopFillings4D.slab1
#print axioms WilsonLoopFillings4D.slab3
#print axioms WilsonLoopFillings4D.slab2
#print axioms WilsonLoopFillings4D.Closes
#print axioms WilsonLoopFillings4D.area
#print axioms WilsonLoopFillings4D.boundary_xor
#print axioms WilsonLoopFillings4D.weight_zero
#print axioms WilsonLoopFillings4D.stripX_valid
#print axioms WilsonLoopFillings4D.stripY_valid
#print axioms WilsonLoopFillings4D.strips_distinct
#print axioms WilsonLoopFillings4D.joint_minimum_iff
#print axioms WilsonLoopFillings4D.joint_lower_bound
#print axioms WilsonLoopFillings4D.loopX_lower_bound
#print axioms WilsonLoopFillings4D.loopY_lower_bound

-- IncidenceSignsForTwoDisjointFourteenLinkWilsonLoops4D
#print axioms WilsonLoopFillings4D.Face
#print axioms WilsonLoopFillings4D.Edge
#print axioms WilsonLoopFillings4D.card_face
#print axioms WilsonLoopFillings4D.card_edge
#print axioms WilsonLoopFillings4D.transverse
#print axioms WilsonLoopFillings4D.slabs
#print axioms WilsonLoopFillings4D.inSlice
#print axioms WilsonLoopFillings4D.chosen
#print axioms WilsonLoopFillings4D.faceSet
#print axioms WilsonLoopFillings4D.stripFacesX
#print axioms WilsonLoopFillings4D.stripFacesY
#print axioms WilsonLoopFillings4D.encode_faces
#print axioms WilsonLoopFillings4D.card_faceSet
#print axioms WilsonLoopFillings4D.card_slabs
#print axioms WilsonLoopFillings4D.bitSign
#print axioms WilsonLoopFillings4D.target
#print axioms WilsonLoopFillings4D.targetX
#print axioms WilsonLoopFillings4D.targetY
#print axioms WilsonLoopFillings4D.sideMask
#print axioms WilsonLoopFillings4D.incident
#print axioms WilsonLoopFillings4D.signs
#print axioms WilsonLoopFillings4D.signs_pm
#print axioms WilsonLoopFillings4D.target_pm
#print axioms WilsonLoopFillings4D.joined
#print axioms WilsonLoopFillings4D.product_signs
#print axioms WilsonLoopFillings4D.target_joint
#print axioms WilsonLoopFillings4D.Matches
#print axioms WilsonLoopFillings4D.singleX_card
#print axioms WilsonLoopFillings4D.singleY_card
#print axioms WilsonLoopFillings4D.joint_card
#print axioms WilsonLoopFillings4D.stripFaces_distinct
#print axioms WilsonLoopFillings4D.stripFacesX_valid
#print axioms WilsonLoopFillings4D.stripFacesY_valid
#print axioms WilsonLoopFillings4D.joint_strips_iff

-- OrientedFacesAndTwoDisjointFourteenLinkLoops4D
#print axioms WilsonLoopFillings4D.Letter
#print axioms WilsonLoopFillings4D.edgeId
#print axioms WilsonLoopFillings4D.parity
#print axioms WilsonLoopFillings4D.loopWordX
#print axioms WilsonLoopFillings4D.loopWordY
#print axioms WilsonLoopFillings4D.faceWord
#print axioms WilsonLoopFillings4D.facesX
#print axioms WilsonLoopFillings4D.facesY
#print axioms WilsonLoopFillings4D.faceParity
#print axioms WilsonLoopFillings4D.loopParityX
#print axioms WilsonLoopFillings4D.loopParityY
#print axioms WilsonLoopFillings4D.facesX_set
#print axioms WilsonLoopFillings4D.facesY_set
#print axioms WilsonLoopFillings4D.facesX_nodup
#print axioms WilsonLoopFillings4D.facesY_nodup
#print axioms WilsonLoopFillings4D.facesX_length
#print axioms WilsonLoopFillings4D.facesY_length
#print axioms WilsonLoopFillings4D.loopWordX_length
#print axioms WilsonLoopFillings4D.loopWordY_length
#print axioms WilsonLoopFillings4D.faceWord_length
#print axioms WilsonLoopFillings4D.loopWordX_nodup
#print axioms WilsonLoopFillings4D.loopWordY_nodup
#print axioms WilsonLoopFillings4D.faceWord_nodup
#print axioms WilsonLoopFillings4D.loopLinksDisjoint
#print axioms WilsonLoopFillings4D.edgeId_injective
#print axioms WilsonLoopFillings4D.edgeId_lt
#print axioms WilsonLoopFillings4D.linkEnds
#print axioms WilsonLoopFillings4D.forwardNeighbor
#print axioms WilsonLoopFillings4D.linksIncreasing
#print axioms WilsonLoopFillings4D.linksDistinct
#print axioms WilsonLoopFillings4D.linkStart
#print axioms WilsonLoopFillings4D.linkEnd
#print axioms WilsonLoopFillings4D.simpleClosedWord
#print axioms WilsonLoopFillings4D.loopX_simple
#print axioms WilsonLoopFillings4D.loopY_simple
#print axioms WilsonLoopFillings4D.loopVerticesDisjoint
#print axioms WilsonLoopFillings4D.loopLayers
#print axioms WilsonLoopFillings4D.facesSimple
#print axioms WilsonLoopFillings4D.faceCorners
#print axioms WilsonLoopFillings4D.distinctFaceCorners
#print axioms WilsonLoopFillings4D.followsLoop
#print axioms WilsonLoopFillings4D.facesX_inOrder
#print axioms WilsonLoopFillings4D.facesY_inOrder
#print axioms WilsonLoopFillings4D.facesX_middle
#print axioms WilsonLoopFillings4D.facesY_middle
#print axioms WilsonLoopFillings4D.combinedLinks
#print axioms WilsonLoopFillings4D.pairedLinksX
#print axioms WilsonLoopFillings4D.pairedLinksY
#print axioms WilsonLoopFillings4D.boxLinks
#print axioms WilsonLoopFillings4D.allLinks
#print axioms WilsonLoopFillings4D.boxSquares
#print axioms WilsonLoopFillings4D.allSquares

-- MatchingBothStripsToTheirPlaquetteProducts4D
#print axioms WilsonStrip.Box.back
#print axioms WilsonStrip.Box.walk_back
#print axioms WilsonStrip.Box.align
#print axioms WilsonStrip.Box.trace_align
#print axioms WilsonStrip.Box.alignAll
#print axioms WilsonStrip.Box.traces_align
#print axioms WilsonStrip.Box.faceOfPiece
#print axioms WilsonStrip.Box.traces_strip
#print axioms WilsonStrip.Box.strip_start
#print axioms WilsonStrip.Box.piecesX
#print axioms WilsonStrip.Box.choicesX
#print axioms WilsonStrip.Box.middleX
#print axioms WilsonStrip.Box.armAX
#print axioms WilsonStrip.Box.armBX
#print axioms WilsonStrip.Box.connectorPX
#print axioms WilsonStrip.Box.connectorQX
#print axioms WilsonStrip.Box.connectorRX
#print axioms WilsonStrip.Box.connectorSX
#print axioms WilsonStrip.Box.matchesX
#print axioms WilsonStrip.Box.piecesY
#print axioms WilsonStrip.Box.choicesY
#print axioms WilsonStrip.Box.middleY
#print axioms WilsonStrip.Box.armAY
#print axioms WilsonStrip.Box.armBY
#print axioms WilsonStrip.Box.connectorPY
#print axioms WilsonStrip.Box.connectorQY
#print axioms WilsonStrip.Box.connectorRY
#print axioms WilsonStrip.Box.connectorSY
#print axioms WilsonStrip.Box.matchesY
#print axioms WilsonStrip.Box.projectionX
#print axioms WilsonStrip.Box.finishX
#print axioms WilsonStrip.Box.projectionY
#print axioms WilsonStrip.Box.finishY
#print axioms WilsonStrip.Box.presentationX
#print axioms WilsonStrip.Box.presentationY

-- TheFirstNonzeroTermOfTwoDisjointWilsonLoops4D
#print axioms Aperanton.WilsonLoopLeadingTerm4D.expRate
#print axioms Aperanton.WilsonLoopLeadingTerm4D.continuous_expRate
#print axioms Aperanton.WilsonLoopLeadingTerm4D.evenPart
#print axioms Aperanton.WilsonLoopLeadingTerm4D.oddRate
#print axioms Aperanton.WilsonLoopLeadingTerm4D.exp_split
#print axioms Aperanton.WilsonLoopLeadingTerm4D.sector
#print axioms Aperanton.WilsonLoopLeadingTerm4D.exp_sectors
#print axioms Aperanton.WilsonLoopLeadingTerm4D.continuous_sector
#print axioms Aperanton.WilsonLoopLeadingTerm4D.moment
#print axioms Aperanton.WilsonLoopLeadingTerm4D.moment_expansion
#print axioms Aperanton.WilsonLoopLeadingTerm4D.Flips
#print axioms Aperanton.WilsonLoopLeadingTerm4D.Matches
#print axioms Aperanton.WilsonLoopLeadingTerm4D.Transforms
#print axioms Aperanton.WilsonLoopLeadingTerm4D.vanishes_of_mismatch
#print axioms Aperanton.WilsonLoopLeadingTerm4D.rawWeight
#print axioms Aperanton.WilsonLoopLeadingTerm4D.factor_moment
#print axioms Aperanton.WilsonLoopLeadingTerm4D.covariance
#print axioms Aperanton.WilsonLoopLeadingTerm4D.continuous_partition
#print axioms Aperanton.WilsonLoopLeadingTerm4D.order_fifteen
#print axioms Aperanton.WilsonLoopLeadingTerm4D.negative_for_small_positive_coupling

-- TwoVertexDisjointWilsonLoopsHaveNegativeCovarianceAtSmallPositiveCoupling4D
#print axioms WilsonStrip.Box.Field
#print axioms WilsonStrip.Box.plaquette
#print axioms WilsonStrip.Box.first
#print axioms WilsonStrip.Box.second
#print axioms WilsonStrip.Box.loopCovariance
#print axioms WilsonStrip.Box.independent
#print axioms WilsonStrip.Box.continuous_walk
#print axioms WilsonStrip.Box.continuous_word
#print axioms WilsonStrip.Box.continuous_face
#print axioms WilsonStrip.Box.center_flips
#print axioms WilsonStrip.Box.weight_of_strip
#print axioms WilsonStrip.Box.weightX
#print axioms WilsonStrip.Box.weightY
#print axioms WilsonStrip.Box.leading_term
#print axioms WilsonStrip.Box.normalized_limit
#print axioms WilsonStrip.Box.negative_covariance
#print axioms WilsonStrip.Box.two_disjoint_loops
