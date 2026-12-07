import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.GeometricResidual
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor
import Submission.Lib.EtaleTorsionQuotient
import Submission.Lib.EtaleGroupPower
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeEisensteinQuotient Submission.Lib.AbelianTorsionPoints
open Submission.Lib.EtaleGroupPower
/-- A quotient with connected geometric fibers lifts every geometric
torsion point without changing its annihilating integer. -/
theorem lift_torsion_of_connected {A B : AbelianScheme baseQ} (q : A.group ⟶ B.group)
    [GeometricallyConnected q.hom.hom.left] {n : ℕ} (hn : n ≠ 0)
    (b : geometricGroup B) (hb : n • b = 0) :
    ∃ x : geometricGroup A, n • x = 0 ∧ onPoints q x = b := by
  let f := q.hom.hom
  let e := 𝟙 baseQ
  let t := (Submission.Lib.AbelianSchemeTorsion.map n f (inferInstanceAs (IsMonHom q.hom.hom))).hom.hom
  let := A.commutative
  let := B.commutative
  have := A.smooth
  have := B.smooth
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have : GeometricallyConnected ((Over.pullback e).map f).left :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected)
      (Submission.Lib.GroupHomExtension.base_change_square e f).flip ‹GeometricallyConnected q.hom.hom.left›
  have : Surjective ((Over.pullback e).map t).left :=
    Submission.Lib.EtaleTorsionQuotient.surjective_torsion_of_etale_multiplication e f inferInstance n
      (etale_power_on_field_fiber e _ n hnQ) (etale_power_on_field_fiber e _ n hnQ)
  let Y := (Submission.Lib.AbelianSchemeTorsion.subgroup n B).X
  let X := (Submission.Lib.AbelianSchemeTorsion.subgroup n A).X
  have : Surjective (pullback.fst Y.hom e) := inferInstanceAs (Surjective (pullback.fst Y.hom (𝟙 _)))
  have hc : Surjective (((Over.pullback e).map t).left ≫ pullback.fst Y.hom e) := inferInstance
  rw [(Submission.Lib.GroupHomExtension.base_change_square e t).w] at hc
  have := Surjective.of_comp (pullback.fst X.hom e) t.left
  have : Etale X.hom := MorphismProperty.of_isPullback (P := @Etale)
    ((isPullback_torsionInclusion A n).map (Over.forget _)) (etale_power_of_invertible _ n hnQ)
  have : LocallyOfFiniteType (t.left ≫ Y.hom) := t.w ▸ inferInstanceAs (LocallyOfFiniteType X.hom)
  have := locallyOfFiniteType_of_comp t.left Y.hom
  let F := Over.mk (geometricPoint ℚ)
  let b' := (torsionPointsEquiv B n F).symm ⟨(show Points B.group.X from b), hb⟩
  obtain ⟨a, ha⟩ := lift_geometric_points_of_surjective t (geometricPoint ℚ) b'
  refine ⟨(show geometricGroup A from ((torsionPointsEquiv A n F) a).val),
    ((torsionPointsEquiv A n F) a).property, ?_⟩
  change (a ≫ torsionInclusion A n) ≫ f = _
  rw [Category.assoc, ← torsionMap_comp_inclusion n f inferInstance, ← Category.assoc]
  change (a ≫ t) ≫ torsionInclusion B n = _
  exact (congrArg (fun v : F ⟶ Y ↦ v ≫ torsionInclusion B n) ha).trans
    (congrArg Subtype.val ((torsionPointsEquiv B n F).apply_symm_apply _))
/-- Through any nonzero surjection, a geometric point of prime order
has a prime-power torsion lift of a nonzero multiple. -/
theorem primaryLift_of_surjective_hom {A B : AbelianScheme baseQ} (h : A.group ⟶ B.group)
    (hn : h.hom.hom ≠ 1) (hs : Surjective h.hom.hom.left)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (b : geometricGroup B) (hb : addOrderOf b = ℓ) :
    HasPrimaryLift (onPoints h) ℓ b := by
  obtain ⟨D, q, m, _, hqm, hconn, hfin, _⟩ :=
    Submission.Mazur.abelian_hom_connected_finite_factor A B h hn
  have : Surjective (q.hom.hom.left ≫ m.hom.hom.left) := by
    change Surjective (q ≫ m).hom.hom.left
    rwa [hqm]
  have := Surjective.of_comp q.hom.hom.left m.hom.hom.left
  have : Finite (onPoints m).ker := finite_fieldPoint_fiber m.hom.hom (geometricPoint ℚ) 1
  have surj : Function.Surjective (onPoints m) :=
    lift_geometric_points_of_surjective m.hom.hom (geometricPoint ℚ)
  obtain ⟨n, d, hd, hdb, hdne⟩ := primaryLift_of_isogeny (onPoints m) surj ℓ hℓ b hb
  obtain ⟨x, hx, hxd⟩ := lift_torsion_of_connected q (pow_ne_zero n hℓ.ne_zero) d hd
  have he : onPoints h x = onPoints m d := by
    rw [← hqm, ← hxd]
    exact (Category.assoc (show Points A.group.X from x) q.hom.hom m.hom.hom).symm
  exact ⟨n, x, hx, he ▸ hdb, he ▸ hdne⟩
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
