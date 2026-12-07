import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.KirbyBands
import Submission.Lib.LeeComputation
import Submission.Obl.Piccirillo__leeBoundariesAreCycles
import Submission.Obl.Piccirillo__leeKnotHomologyDimension
import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures
import Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
import Submission.Obl.Piccirillo__conwayCompanionPictures

namespace Submission.Obl.Piccirillo__conwayKirbyLeeData

open Lib.KirbyBands Lib.KirbyPictures

private theorem certifyStep {d e : Diagram} (s : Step BalancedCone d e) : Step ZeroLink d e := by
  have link := Piccirillo.zeroLinkOfBalancedCone
  cases s with
  | elementary h => exact .elementary h
  | motion h => exact .motion h
  | blue surface h₁ h₂ h₃ => exact .blue surface (link _ _ h₁) (link _ _ h₂) (link _ _ h₃)
  | green surface h₁ h₂ h₃ => exact .green surface (link _ _ h₁) (link _ _ h₂) (link _ _ h₃)

theorem reductionOfPicture {d : Diagram} {P : LeanEval.KnotTheory.PLKnot}
    (h : Presents BalancedCone d P) : Reduces d P := by
  obtain ⟨valid, last, survivor, finalKnot, steps, cancel, finish, vertices⟩ := h
  apply Piccirillo.reducesOfPolygonalPictures
  refine ⟨valid, last, survivor, finalKnot, ?_, cancel, finish, vertices⟩
  exact Relation.ReflTransGen.mono (fun _ _ s => ⟨certifyStep s.1, s.2⟩) _ _ steps

open Lib.BraidLee Lib.LeeFiltered Lib.LeeComputation Lib.SparseLeePairing

theorem nonunitOfPairing {b : KnotBraid} {c : Certificate} (hc : check b c = true) :
    (evaluateRank b).value ≠ 1 := by
  obtain ⟨F, onto, image_eq⟩ := Piccirillo.leeHomologyOfSparsePairing b c hc
  have sameDim : Module.finrank ℚ (homology b) = Module.finrank ℚ (Fin 2 → ℚ) := by
    rw [Piccirillo.leeKnotHomologyDimension b]
    simp
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank sameDim).mpr onto
  have dimension := (Submodule.equivMapOfInjective F inj (filteredHomology b)).finrank_eq
  rw [image_eq] at dimension
  rw [evaluateRank_eq, rankAtOne_eq_finrank_filteredHomology b (Piccirillo.leeBoundariesAreCycles b),
    dimension]
  cases c.lowDual <;> simp

end Submission.Obl.Piccirillo__conwayKirbyLeeData

theorem Submission.Piccirillo.conwayKirbyLeeData : ∃ (d : Submission.Lib.KirbyBands.Diagram) (b : Submission.Lib.BraidLee.KnotBraid), Submission.Lib.KirbyBands.Reduces d LeanEval.KnotTheory.conwayKnot ∧ Submission.Lib.KirbyBands.Reduces d (Submission.Lib.BraidLee.KnotBraid.toPL b) ∧ Submission.Lib.LeeComputation.RankTerms.value (Submission.Lib.LeeComputation.evaluateRank b) ≠ 1 := by
  obtain ⟨d, b, c, first, second, pairing⟩ := conwayCompanionPictures
  exact ⟨d, b, Obl.Piccirillo__conwayKirbyLeeData.reductionOfPicture first,
    Obl.Piccirillo__conwayKirbyLeeData.reductionOfPicture second,
    Obl.Piccirillo__conwayKirbyLeeData.nonunitOfPairing pairing⟩
