import Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point
import Submission.Obl.Mazur__five_integral_j_of_prime_isogeny
open WeierstrassCurve.Affine
namespace Submission.Mazur
theorem prime_point_order_le_thirteen :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : WeierstrassCurve.Affine.Point E),
      Nat.Prime (addOrderOf P) → addOrderOf P ≤ 13 := by
  classical
  intro E _ P hp
  by_contra! hlarge
  have hpole := five_dvd_j_den_of_large_prime_point E P hp (by omega)
  let ι := Point.baseChange (W' := E) ℚ (AlgebraicClosure ℚ)
  have hord : addOrderOf (ι P) = addOrderOf P :=
    addOrderOf_injective ι (Point.map_injective _) P
  have hstable (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
      Point.map σ.toAlgHom (ι P) ∈ AddSubgroup.zmultiples (ι P) := by
    rw [Point.map_baseChange (W' := E) σ.toAlgHom P]
    exact AddSubgroup.mem_zmultiples _
  exact five_integral_j_of_prime_isogeny E (ι P) (hord.symm ▸ hp)
    (hord.symm ▸ hlarge) hstable hpole
end Submission.Mazur
