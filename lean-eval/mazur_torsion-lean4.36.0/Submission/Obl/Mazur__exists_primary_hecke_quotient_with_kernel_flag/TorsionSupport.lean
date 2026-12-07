import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.FiniteHeckeImage
import Submission.Lib.AbelianImageQuotient.Universal
import Submission.Obl.Mazur__abelian_hom_of_geometric_divisor_relations
import Submission.Lib.AbelianQuotientPoints
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ChartQuotient
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open CategoryTheory AlgebraicGeometry MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.CuspidalTorsion
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.ModularCuspChart
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.AbelianImageQuotient
/-- The same cyclic constituent can be valued in any cyclic group of the same order. -/
theorem fixedCyclicSubquotient_change_target {A B C Idx : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {σ : Idx → (A →+ A)} {ℓ : ℕ} {b : B} {c : C}
    (he : addOrderOf b = addOrderOf c) (h : HasFixedCyclicSubquotient σ ℓ b) :
    HasFixedCyclicSubquotient σ ℓ c := by
  obtain ⟨S, hS, hs, φ, hφ, hfix⟩ := h
  let e : AddSubgroup.zmultiples b ≃+ AddSubgroup.zmultiples c :=
    addEquivOfAddCyclicCardEq (by simpa only [Nat.card_zmultiples] using he)
  exact ⟨S, hS, hs, e.toAddMonoidHom.comp φ, e.surjective.comp hφ,
    fun i x y hy ↦ congrArg e (hfix i x y hy)⟩
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
