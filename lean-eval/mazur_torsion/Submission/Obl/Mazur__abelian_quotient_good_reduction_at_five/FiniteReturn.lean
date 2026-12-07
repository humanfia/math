import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.CoverGroup
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.PowerSection
import Submission.Lib.EtaleGroupPower
import Submission.Lib.GeometricDivisors
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open AlgebraicGeometry CategoryTheory Limits MonObj CartesianMonoidalCategory
open scoped CategoryTheory.Obj
open Submission.Lib.PointedAlbanese Submission.Lib.GroupHomExtension Submission.Lib.AbelianHomExtension
universe u
/-- A positive-power section of a quotient of abelian varieties in
characteristic zero is finite, since the positive-power map is étale and proper. -/
theorem exists_finite_return {K : Type u} [Field K] [CharZero K]
    (J D : AbelianScheme (Spec (.of K))) (q : J.group ⟶ D.group) [Surjective q.hom.hom.left] :
    ∃ m : D.group ⟶ J.group, IsFinite m.hom.hom.left := by
  obtain ⟨n, hn, m, he⟩ := positive_power_section J D q
  have := D.smooth
  have := D.proper
  have := J.proper
  have := D.commutative
  let t := (𝟙 D.group.X : D.group.X ⟶ D.group.X) ^ n
  have : Etale t.left := Submission.Lib.EtaleGroupPower.etale_power_of_invertible _ n
    (Nat.cast_ne_zero.mpr hn.ne')
  have : LocallyQuasiFinite t.left := by
    constructor
    intro U hU V hV e
    let := (t.left.appLE U V e).hom.toAlgebra
    have : Algebra.Etale Γ(D.group.X.left, U) Γ(D.group.X.left, V) := t.left.etale_appLE hU hV e
    exact inferInstanceAs (Algebra.QuasiFinite Γ(D.group.X.left, U) Γ(D.group.X.left, V))
  have : IsProper (t.left ≫ D.group.X.hom) := by rw [t.w]; exact D.proper
  have := IsProper.of_comp t.left D.group.X.hom
  have hfin := IsFinite.of_isProper_of_locallyQuasiFinite t.left
  have : IsFinite (m.hom.hom.left ≫ q.hom.hom.left) := by change IsFinite (m.hom.hom ≫ q.hom.hom).left; rwa [he]
  have : IsSeparated (q.hom.hom.left ≫ D.group.X.hom) := q.hom.hom.w ▸ inferInstanceAs (IsSeparated J.group.X.hom)
  have := IsSeparated.of_comp q.hom.hom.left D.group.X.hom
  exact ⟨m, IsFinite.of_comp m.hom.hom.left q.hom.hom.left⟩
set_option backward.isDefEq.respectTransparency false in
/-- A finite homomorphism back into a good abelian scheme gives a relatively
normal finite model. The quotient from the good source forces its geometric
fibers to be reduced, and hence the resulting group scheme is smooth. -/
theorem good_reduction_of_finite_return {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] [Field K] [Algebra R K] [IsFractionRing R K]
    (J B : AbelianScheme (Spec (.of R))) (D : AbelianScheme (Spec (.of K)))
    (q : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj J.group ⟶ D.group)
    [Surjective q.hom.hom.left]
    (m : D.group ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj B.group)
    [IsFinite m.hom.hom.left] :
    ∃ A : AbelianScheme (Spec (.of R)),
      Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj A.group ≅ D.group) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let F := Over.pullback i
  have hsd := generic_point_schematically_dense R K
  have : QuasiCompact i := inferInstanceAs (QuasiCompact (Spec.map _))
  have := J.smooth
  have := J.proper
  have := B.proper
  have := D.smooth
  have := D.connected
  have := D.proper
  have := integral_smooth_connected_group K D.group.X
  obtain ⟨A, v, e, hv, hf, hn, he⟩ := exists_finite_cover_model B.group.X D.group.X m.hom.hom
  have : IsSeparated A.hom := by rw [← v.w]; infer_instance
  have : LocallyOfFiniteType A.hom := by rw [← v.w]; infer_instance
  have hqm : IsMonHom (q ≫ m).hom.hom := (q ≫ m).hom.isMonHom_hom
  obtain ⟨h, _, hh⟩ := extend_abelian_hom_over_dvr R K J B (q ≫ m).hom.hom
  obtain ⟨p, hp, -⟩ := extend_generic_lift v h (q.hom.hom ≫ e.hom) (by rw [Category.assoc, he, hh]; rfl)
  have hiso : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  have hiso' : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have hsur : Surjective (F.map p).left := by rw [hp, Over.comp_left]; infer_instance
  have := surjective_of_surjective_generic_map i p hsur
  have : AlgebraicGeometry.IsReduced (pullback A.hom i) := isReduced_of_isOpenImmersion e.inv.left
  have : AlgebraicGeometry.IsReduced A.left := IsSchemeTheoreticallyDominant.isReduced (pullback.fst A.hom i)
  have hprop : IsProper (p.left ≫ A.hom) := p.w ▸ J.proper
  have := IsProper.of_comp p.left A.hom
  have : IsSchemeTheoreticallyDominant p.left := (isSchemeTheoreticallyDominant_iff_isDominant _).mpr inferInstance
  have : Smooth (p.left ≫ A.hom) := p.w ▸ J.smooth
  have := geometricallyReduced_of_proper_cover (K := K) A.hom p.left
  obtain ⟨grp, eg, heg⟩ := group_of_integral_return B.group D.group A v m e he
  let G : Grp (Over (Spec (.of R))) := Grp.mk A
  have : Smooth G.X.hom := smooth_of_flat_geometricallyReduced_group G
  exact good_reduction_of_mapping_model J D G eg q ‹_› p (by rw [heg, hp, Category.assoc, e.hom_inv_id, Category.comp_id])
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
