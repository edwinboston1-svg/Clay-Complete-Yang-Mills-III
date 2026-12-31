import Aperanton.CoarseTimeSeamDefectComparison4D

/- THE AXIOMS OF THE ELEVENTH PART OF THE HAND ENTRY (2026-12-10): the module of the swap defect
   through the ladder (Stage 1, the third bridge of the operator's plan for S2). The partition
   function through the ladder at a reference field (`CTS1`), the split of the swap defect
   into the seam defect and the defect of the coarse marginals (`CTS2`), two values of the
   coarse weight (`CTS3`), Piece 2 with no hypothesis and the seesaw (`CTS4`), the bottom rung
   through the coarse-time slabs (`CTS5`). Each set must be inside `propext`,
   `Classical.choice`, `Quot.sound`. -/

#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.iterStapledBoltzmann4D_pos'
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.continuous_iterStapledBoltzmann4D'
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.ladderMarginalRatio_eq
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.log_wilsonPartition4D_scaleBox_eq
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.swapDefect4D_eq_seamDefect_add_marginalDefect
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.stapledBlockKer_ge_exp_mul
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.stepStapledWeight_ge_exp_mul
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.abs_log_integral_div_le_of_ratio
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.abs_log_ladderMarginalRatio_le
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.abs_marginalDefect_le
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.abs_swapDefect4D_sub_seamDefect_le
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.swapDefect4D_le_of_seamDefect_le
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.seamDefect_eq_swapDefect4D_of_zero_sharpness
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.stepStapledWeight_eq_integral_prod_coarseTimeSlabs
#print axioms
  Aperanton.CoarseTimeSeamDefectComparison4D.iterStapledBoltzmann4D_succ_eq_integral_prod_coarseTimeSlabs
