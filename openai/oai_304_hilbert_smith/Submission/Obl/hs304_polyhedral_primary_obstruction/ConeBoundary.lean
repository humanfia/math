module

public import Mathlib
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_polyhedral_primary_obstruction.YSide
import all Submission.Obl.hs304_polyhedral_primary_obstruction.BoundaryFilling

namespace Submission.Obl.hs304_polyhedral_primary_obstruction

open Mathoverflow1973 HigherHurewicz.SimplexGeometry

noncomputable section

/-- The sign convention for a last-vertex cone cancels a rational coboundary. -/
theorem exists_cone_boundary_filler (d : ℕ) {Y : Type} [TopologicalSpace Y]
    (y : Y) (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)
    (q : C(Cube (d + 2), Simplex (d + 2))) (hq : q = prefixQuotient (d + 2))
    (c : RationalChains Y (d + 2) →ₗ[ℚ] ℚ)
    (hc : c.comp ((rationalSingularComplex Y).d (d + 3) (d + 2)).hom = 0)
    (hnorm : NormalizedCochain d y e q c)
    (bottom : BasedSimplex (d + 2) y)
    (sides : Fin (d + 3) → BasedSimplex (d + 2) y) (a : Fin (d + 3) → ℚ)
    (hside : ∀ i, legacyCochain c (sides i).val = (-1 : ℚ) ^ (d + 2) * a i)
    (hbottom : legacyCochain c bottom.val =
      ∑ i : Fin (d + 3), (-1 : ℚ) ^ i.val * a i) :
    ∃ G : C(FirstHurewicz.Simplex (d + 3), Y),
      G.comp (FirstHurewicz.simplexFace (d + 2) (Fin.last (d + 3))) = bottom.val ∧
      ∀ i : Fin (d + 3),
        G.comp (FirstHurewicz.simplexFace (d + 2) i.castSucc) = (sides i).val := by
  let τ : Fin (d + 4) → BasedSimplex (d + 2) y := Fin.lastCases bottom sides
  have hsum : (∑ i : Fin (d + 4), (-1 : ℚ) ^ i.val * legacyCochain c (τ i).val) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [τ, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.val_castSucc, Fin.val_last, hside]
    have hs : (∑ i : Fin (d + 3), (-1 : ℚ) ^ i.val * ((-1 : ℚ) ^ (d + 2) * a i)) =
        (-1 : ℚ) ^ (d + 2) * ∑ i : Fin (d + 3), (-1 : ℚ) ^ i.val * a i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs, ← hbottom]
    have hp : (-1 : ℚ) ^ (d + 3) = -((-1 : ℚ) ^ (d + 2)) := by
      rw [show d + 3 = (d + 2) + 1 by omega, pow_succ]
      ring
    rw [hp]
    ring
  obtain ⟨G, hG⟩ := exists_fill_of_normalized_cocycle d y e q hq c hc hnorm τ hsum
  refine ⟨G, ?_, fun i => ?_⟩
  · apply ContinuousMap.ext
    intro s
    simpa only [τ, Fin.lastCases_last, ContinuousMap.comp_apply] using hG (Fin.last (d + 3)) s
  · apply ContinuousMap.ext
    intro s
    simpa only [τ, Fin.lastCases_castSucc, ContinuousMap.comp_apply] using hG i.castSucc s

end

end Submission.Obl.hs304_polyhedral_primary_obstruction
