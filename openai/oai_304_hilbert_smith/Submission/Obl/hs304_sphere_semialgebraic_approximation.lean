import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304Averaging
import Submission.Obl.hs304_sphere_semialgebraic_approximation.Approx
import Submission.Obl.hs304_sphere_semialgebraic_approximation.Graph
set_option linter.unusedVariables false

/-!
# `Submission.hs304_sphere_semialgebraic_approximation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_sphere_semialgebraic_approximation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_sphere_semialgebraic_approximation/`
belong to this obligation.

Proof: approximate the ambient coordinates of `f` by polynomials (Stone--Weierstrass,
`Approx.lean`) within distance less than one, and normalize radially. The normalized
straight segment is a homotopy (`HS304Averaging.normalizeMap_homotopyRel`), and the graph
of the normalized polynomial map is cut out by polynomial conditions (`Graph.lean`).
-/

theorem Submission.hs304_sphere_semialgebraic_approximation : ∀ (d : ℕ) (f : C(Submission.Lib.HS304LocalInterfaces.Sphere (d), Submission.Lib.HS304LocalInterfaces.Sphere (d))), ∃ g : C(Submission.Lib.HS304LocalInterfaces.Sphere (d), Submission.Lib.HS304LocalInterfaces.Sphere (d)), f.Homotopic g ∧ Submission.Lib.HS304SphereWittInputs.PolynomialSet (Fin ((d) + 1) ⊕ Fin ((d) + 1)) {x | ∃ y : Submission.Lib.HS304LocalInterfaces.Sphere (d), (∀ i, x (Sum.inl i) = y.val i) ∧ ∀ i, x (Sum.inr i) = (g y).val i} := by
  intro d f
  obtain ⟨q, hq⟩ :=
    Submission.Obl.hs304_sphere_semialgebraic_approximation.exists_polyMap_close d f
  have hv := Submission.Obl.hs304_sphere_semialgebraic_approximation.polyMap_ne_zero d f q hq
  refine ⟨Submission.Lib.HS304Averaging.normalizeMap
    (Submission.Obl.hs304_sphere_semialgebraic_approximation.polyMap d q) hv, ?_, ?_⟩
  · obtain ⟨H⟩ := Submission.Lib.HS304Averaging.normalizeMap_homotopyRel f _ hq hv ∅ (by simp)
    exact ⟨H.toHomotopy⟩
  · exact Submission.Obl.hs304_sphere_semialgebraic_approximation.normalizeMap_polynomialSet_graph
      q _ (fun y i => rfl) hv
