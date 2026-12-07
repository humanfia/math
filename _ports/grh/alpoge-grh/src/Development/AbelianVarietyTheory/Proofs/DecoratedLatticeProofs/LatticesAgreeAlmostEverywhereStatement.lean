import Mathlib
import Development.AbelianVarietyTheory.Proofs.DecoratedLatticeProofs.LatticesAgreeAlmostEverywhere
import Development.AbelianVarietyTheory.Definitions.LatticeFrames.IsSumFrame
import BuildAid.OldIsLattice
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
set_option maxHeartbeats 1000000 in
theorem _root_.GlobalTheory.T.lattices_agree_almost_everywhere : ∀ (D : D7) (S : HSp D) (L M : Lat S), Submodule.IsLatticeOld D.host.E L → Submodule.IsLatticeOld D.host.E M → ∃ T : Finset (Pl D), ∀ v, v ∉ T → latV S L (· = v) = latV S M (· = v) := by
  first | exact @GlobalTheory.FinPl.latV_eq_off_finite | exact GlobalTheory.FinPl.latV_eq_off_finite | (intros; apply GlobalTheory.FinPl.latV_eq_off_finite <;> assumption)
