-- Adapted from: here:o050
import Submission.Lib.PrimeEisensteinQuotient
namespace Submission.Lib.AbelianImageQuotient
open CategoryTheory AlgebraicGeometry MonObj Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.PointedAlbanese
noncomputable section
/-- Each element of the Hecke ring acts by a group endomorphism defined over ℚ. -/
theorem exists_hecke_endomorphism {p : ℕ} (M : Model p) (t : M.T) :
    ∃ h : M.J.group ⟶ M.J.group, M.action t = onPoints h := by
  have := M.J.commutative
  have ht : t ∈ Subring.closure (M.op '' {r : ℕ | r.Prime}) := by rw [M.generated]; trivial
  induction ht using Subring.closure_induction with
  | mem _ hr =>
    obtain ⟨r, hr, rfl⟩ := hr
    obtain ⟨h, he, _⟩ := M.primeAction r hr
    exact ⟨h, he⟩
  | zero =>
    refine ⟨1, ?_⟩
    ext x
    rw [map_zero]
    exact (comp_one (M := M.J.group.X) (show Points M.J.group.X from x)).symm
  | one =>
    refine ⟨𝟙 _, ?_⟩
    ext x
    rw [map_one]
    exact (Category.comp_id _).symm
  | add a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨u * v, ?_⟩
    rw [map_add, hu, hv]
    ext x
    exact (comp_mul x u.hom.hom v.hom.hom).symm
  | neg a _ ha =>
    obtain ⟨u, hu⟩ := ha
    refine ⟨u⁻¹, ?_⟩
    rw [map_neg, hu]
    ext x
    exact (GrpObj.comp_inv x u.hom.hom).symm
  | mul a b _ _ ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    refine ⟨v ≫ u, ?_⟩
    rw [map_mul, hu, hv]
    ext x
    exact Category.assoc (show Points M.J.group.X from x) v.hom.hom u.hom.hom
end
end Submission.Lib.AbelianImageQuotient
