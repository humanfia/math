import Mathlib
import ChallengeDeps
import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Lib.SolidTorusSlopes
import Submission.Obl.Piccirillo__realizeTorusWindingPL.Formulas
import Submission.Obl.Piccirillo__realizeTorusWindingPL.Winding

/-! Signed triangular winding matrices on the marked square solid torus. -/

open Submission.Obl.Piccirillo__realizeTorusWindingPL in
theorem Submission.Piccirillo.realizeTorusWindingPL : ∀ (e d : ℤˣ) (k : ℤ), ∃ (p : (Submission.Lib.PolyhedralTorus.tube ≃ₜ Submission.Lib.PolyhedralTorus.tube)) (c : (Submission.Lib.SolidTorusSlopes.Torus ≃ₜ Submission.Lib.SolidTorusSlopes.Torus)), Submission.Lib.SolidTorusSlopes.IsBoundaryAction p c ∧ ContinuousMap.Homotopic (c : C(Submission.Lib.SolidTorusSlopes.Torus, Submission.Lib.SolidTorusSlopes.Torus)) (Submission.Lib.SolidTorusSlopes.slope e d k) ∧ Submission.Lib.PolyhedralPairs.Carries p Submission.Lib.PolyhedralTorus.core Submission.Lib.PolyhedralTorus.core ∧ Submission.Lib.PolyhedralTorus.HasAffineFormulas p Submission.Lib.PolyhedralTorus.tube := by
  intro e d k
  refine ⟨filling e d k, boundaryMap e d k, ?_, boundary_homotopic e d k,
    filling_core e d k, filling_affine e d k⟩
  intro z
  obtain ⟨q,rfl⟩ := marking.surjective z
  have h : boundaryMap e d k (marking q) = marking (triangular e d k q) := by
    simp [boundaryMap]
  rw [h, marking_spec, marking_spec, filling_apply, twist_rim]
