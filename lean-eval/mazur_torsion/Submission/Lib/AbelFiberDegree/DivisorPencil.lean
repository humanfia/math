import Submission.Lib.CurvePicard.CurvePoints
import Submission.Lib.CuspidalDivisorCriterion.DivisorConstant
import Submission.Lib.DominantDivisorFamily
namespace Submission.Lib.AbelFiberDegree
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicard Submission.Lib.GeometricDivisors
open Submission.Lib.CuspidalDivisorCriterion
noncomputable section
namespace OrderedDivisor
variable {P : Type*} {n : ℕ}
abbrev degree : (P →₀ ℤ) →+ ℤ := Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℤ
def ofTuple (t : Fin n → P) : P →₀ ℤ := ∑ i, Finsupp.single (t i) 1
/-- Every effective divisor can be ordered on an index set of size its degree. -/
theorem exists_tuple (D : P →₀ ℤ) (hD : ∀ x, 0 ≤ D x) (hn : degree D = n) :
    ∃ t : Fin n → P, ofTuple t = D := by
  classical
  induction n generalizing D with
  | zero =>
    use Fin.elim0
    have hz : ∑ x ∈ D.support, D x = 0 := by
      change ∑ x ∈ D.support, D x = (0 : ℕ) at hn
      simpa using hn
    ext x
    simp only [ofTuple, Finset.univ_eq_empty, Finset.sum_empty, Finsupp.zero_apply]
    by_cases hx : x ∈ D.support
    · exact ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hD y).mp hz x hx).symm
    · exact (Finsupp.notMem_support_iff.mp hx).symm
  | succ n ih =>
    have hne : D ≠ 0 := by rintro rfl; simp at hn; omega
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hne
    let E := D - Finsupp.single x 1
    have hE (y : P) : 0 ≤ E y := by
      change 0 ≤ D y - Finsupp.single x 1 y
      by_cases h : x = y
      · subst y
        rw [Finsupp.single_eq_same]
        have := hD x
        change D x ≠ 0 at hx
        omega
      · simpa [Finsupp.single_apply, h] using hD y
    have hdeg : degree E = n := by
      dsimp only [E]
      rw [map_sub, hn]
      simp only [degree, Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply]
      omega
    obtain ⟨s, hs⟩ := ih E hE hdeg
    refine ⟨Fin.cons x s, ?_⟩
    rw [ofTuple, Fin.sum_univ_succ]
    change Finsupp.single x 1 + ofTuple s = D
    rw [hs]
    dsimp only [E]
    abel
end OrderedDivisor
namespace DivisorPencil
universe u
variable {K : Type u} [Field K] (C : Over (Spec (.of K)))
variable [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
abbrev geometricCurve := pullback C.hom (geometricPoint K)
abbrev projection := pullback.snd C.hom (geometricPoint K)
local instance : IsIntegral (geometricCurve C) :=
  pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := C.hom)) _ _
local instance : IsLocallyNoetherian (geometricCurve C) :=
  LocallyOfFiniteType.isLocallyNoetherian (projection C)
local instance : AlgebraicGeometry.IsNoetherian (geometricCurve C) :=
  have := QuasiCompact.compactSpace_of_compactSpace (projection C)
  {}
abbrev curvePoint (x : Points C) := pointsEquiv C (geometricPoint K) x
abbrev scalar := curveConstant (projection C)
open OrderedDivisor
end DivisorPencil
end
end Submission.Lib.AbelFiberDegree
