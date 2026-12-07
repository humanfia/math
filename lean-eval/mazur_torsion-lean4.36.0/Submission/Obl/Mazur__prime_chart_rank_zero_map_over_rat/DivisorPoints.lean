import Submission.Lib.CuspidalTorsion
import Submission.Lib.GeometricDivisorDescent
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.GeometricDivisors Submission.Lib.CuspidalTorsion
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisorDescent
namespace Submission.Obl.Mazur__prime_chart_rank_zero_map_over_rat
variable {K : Type} [Field K] {C : Over (Spec (.of K))} (A : AbelianScheme (Spec (.of K)))
    (a : C ⟶ A.group.X)
private noncomputable abbrev restriction (K : Type) [Field K] :
    Over.mk (geometricPoint K) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
  Over.homMk (geometricPoint K) (Category.comp_id _)
/-- Equality to the identity can be tested after extending the field. -/
private theorem eq_one_of_geometric {B : AbelianScheme (Spec (.of K))}
    {t : Over.mk (𝟙 (Spec (.of K))) ⟶ B.group.X} (ht : restriction K ≫ t = 1) : t = 1 := by
  have : Epi (geometricPoint K) := Flat.epi_of_flat_of_surjective _
  apply Over.OverMorphism.ext
  apply (cancel_epi (geometricPoint K)).mp
  change (restriction K ≫ t).left = (restriction K ≫ 1).left
  rw [ht, comp_one]
private theorem value_multiple (D : DivisorZero C) (n : ℕ) :
    value A a (n • D) = value A a D ^ n :=
  map_pow (valueHom A a) (Multiplicative.ofAdd D) n
/-- A nonprincipal difference whose positive multiple is principal gives rational
prime-order torsion when the Abel map has precisely the principal relations. -/
theorem prime_torsion_of_relations [GeometricallyIntegral C.hom] [LocallyOfFiniteType C.hom]
    (hrel : relations A a = {D | IsPrincipal D})
    (x y : Over.mk (𝟙 (Spec (.of K))) ⟶ C) (n : ℕ) (hn : 0 < n)
    (hmul : IsPrincipal (n • difference x y)) (hnon : ¬ IsPrincipal (difference x y)) :
    ∃ ℓ : ℕ, Nat.Prime ℓ ∧ ℓ ∣ n ∧ HasPointOfOrder A ℓ := by
  let r := (x ≫ a) / (y ≫ a)
  have hval : value A a (difference x y) = restriction K ≫ r := by
    change value A a (pointDifference (geometric x) (geometric y)) = _
    rw [value_pointDifference, GrpObj.comp_div]
    rfl
  have hv : value A a (n • difference x y) = 1 := by
    change _ ∈ relations A a
    rwa [hrel]
  have hpow : r ^ n = 1 := by
    rw [value_multiple, hval, ← comp_pow] at hv
    exact eq_one_of_geometric (B := A) hv
  have hne : r ≠ 1 := by
    intro h
    apply hnon
    change _ ∈ {D | IsPrincipal D}
    rw [← hrel]
    change value A a _ = 1
    rw [hval, h, comp_one]
  have hd := orderOf_dvd_of_pow_eq_one hpow
  have hd0 : orderOf r ≠ 0 := by
    intro h
    simp [h, hn.ne'] at hd
  have hd1 : orderOf r ≠ 1 := fun h ↦ hne (orderOf_eq_one_iff.mp h)
  let ℓ := (orderOf r).minFac
  have hℓ : ℓ ∣ orderOf r := Nat.minFac_dvd _
  exact ⟨ℓ, Nat.minFac_prime hd1, hℓ.trans hd, r ^ (orderOf r / ℓ),
    orderOf_pow_orderOf_div hd0 hℓ⟩
/-- A nonzero homomorphism remains nonzero after a map that generates its source
by geometric divisor values. -/
theorem nonzero_of_divisor_generation {J B : AbelianScheme (Spec (.of K))}
    (a : C ⟶ J.group.X) (hgen : Function.Surjective (value J a))
    (h : J.group ⟶ B.group) (hne : h.hom.hom ≠ 1) : a ≫ h.hom.hom ≠ 1 := by
  intro heq
  apply hne
  have := J.smooth
  have := B.proper
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme J
  apply hom_ext_on_points
  intro z
  obtain ⟨D, rfl⟩ := hgen z
  rw [value_comp a h.hom.hom, heq, comp_one]
  have := B.commutative
  simp [value]
end Submission.Obl.Mazur__prime_chart_rank_zero_map_over_rat
