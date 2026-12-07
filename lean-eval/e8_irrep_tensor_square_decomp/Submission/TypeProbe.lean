import Submission.TensorCharacterUniqueness
import Mathlib.Algebra.DirectSum.Module

#check IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp
#check DFinsupp.mapRange.linearEquiv
#check finsuppLequivDFinsupp
#check Finsupp.linearEquivFunOnFinite
#check LieModule.map_genWeightSpace_eq
#check LinearEquiv.finrank_eq
#check Module.finrank_pi
#synth LieRingModule (Submission.E8HighestWeight.E8Lie)
  (Fin 3 → Submission.E8Complex.AdjointSpace)
#synth LieModule ℂ (Submission.E8HighestWeight.E8Lie)
  (Fin 3 → Submission.E8Complex.AdjointSpace)
