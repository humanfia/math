import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.RealizedAction
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SmoothFiberDimension
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusImageDimension
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory Limits IsLocalRing Topology
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient Submission.Lib.GroupHomExtension
open Kummer FiberTranscendence
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Submission.Lib.SplitToricReduction.Model.smooth
variable {R F : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    {A : AbelianScheme baseQ} (N : MarkedModel R F A)
    {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (T : TorusComponent ((Over.pullback (toResidue R)).mapGrp.obj N.group) L)
omit [ValuationRing R] in
private theorem generic_generization :
    ∃ x : ((generic F).obj N.group.X).left, ∀ y : N.group.X.left,
      pullback.fst N.group.X.hom (test R F).hom x ⤳ y := by
  let t := (test R F).hom
  let j := (Grp.forget _ ⋙ Over.forget _).mapIso N.mark
  let A' := Submission.Lib.GeometricDivisors.baseChange (test ℚ F).hom A
  have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A'
  have : Subsingleton (test ℚ F).left := inferInstanceAs (Subsingleton ↥(Spec (.of F)))
  have : IsIntegral (test ℚ F).left := inferInstanceAs (IsIntegral (Spec (.of F)))
  have := GeometricallyIntegral.isIntegral_of_subsingleton A'.group.X.hom
  have : IrreducibleSpace ↥(pullback N.group.X.hom t) :=
    j.hom.homeomorph.irreducibleSpace_iff.mpr (inferInstanceAs (IrreducibleSpace A'.group.X.left))
  have : IsSchemeTheoreticallyDominant t := generic_point_schematically_dense R F
  have : QuasiCompact t := inferInstanceAs (QuasiCompact (Spec.map _))
  let i := pullback.fst N.group.X.hom t
  refine ⟨genericPoint ↥(pullback N.group.X.hom t),fun y ↦ ?_⟩
  apply ((genericPoint_spec _).image i.continuous).specializes
  rw [Set.image_univ,i.denseRange.closure_range]
  trivial
/-- An endomorphism factoring generically through a d-dimensional smooth variety
acts on the special torus with lattice-image rank at most d. -/
theorem operator_rank_le (f : A.group ⟶ A.group) (U : Over baseQ) {d : ℕ}
    (hd : SmoothOfRelativeDimension d U.hom) (a : A.group.X ⟶ U) (b : U ⟶ A.group.X)
    (hab : a ≫ b = f.hom.hom) : Module.finrank ℤ (RealizedAction.operator N T f).range ≤ d := by
  let gt := (test R F).hom
  let st := toResidue R
  let G := (generic F).obj N.group.X
  let S := (Over.pullback st).obj N.group.X
  let i := pullback.fst N.group.X.hom gt
  let j := pullback.fst N.group.X.hom st
  let u := (N.extendEnd f).hom.hom
  let ug := (generic F).map u
  let us := (Over.pullback st).map u
  let s := (Over.pullback st).mapGrp.map (N.extendEnd f)
  let E := RealizedAction.operator N T f
  obtain ⟨z,hz⟩ := SplitTorus.point_of_image_rank (ResidueField R) L E
  obtain ⟨x,hx⟩ := generic_generization N
  let y := T.inclusion.hom.hom.left z
  have eqg : ug.left ≫ i = i ≫ u.left := (base_change_square gt u).w
  have eqs : us.left ≫ j = j ≫ u.left := (base_change_square st u).w
  have hgen : i (ug.left x) ⤳ j (us.left y) := by
    change (ug.left ≫ i) x ⤳ (us.left ≫ j) y
    rw [eqg,eqs]
    exact (hx (j y)).map u.left.continuous
  have : IsClosedImmersion st := IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  have : SurjectiveOnStalks j := inferInstanceAs (SurjectiveOnStalks (pullback.fst _ _))
  have lift := degree_le_of_specializes (residue R) N.group.X G S i j
    (pullback.condition ..) (pullback.condition ..) (ug.left x) (us.left y) hgen
  let inc := T.inclusion.hom.hom
  have : IsOpenImmersion inc.left := T.immersion
  have eqy : us.left y = inc.left ((SplitTorus.map _ E.toAddMonoidHom).hom.hom.left z) :=
    congrArg (fun v ↦ v.hom.hom.left z) (T.onCharacters_spec s).symm
  have hs : degree S (us.left y) = Module.finrank ℤ E.range := by
    rw [eqy]
    exact (degree_image_eq inc _).trans hz
  let mark := (Grp.forget _).mapIso N.mark
  let a' := mark.hom ≫ (generic F).map a
  let b' := (generic F).map b ≫ mark.inv
  have fac : ug = a' ≫ b' := by
    apply (cancel_mono mark.hom).mp
    change ug ≫ mark.hom = (mark.hom ≫ (generic F).map a) ≫ ((generic F).map b ≫ mark.inv) ≫ mark.hom
    rw [Category.assoc _ mark.inv mark.hom,mark.inv_hom_id,Category.comp_id,Category.assoc,
      ← Functor.map_comp,hab]
    exact congrArg (fun v ↦ v.hom.hom) (N.extendEnd_spec f)
  have eqx : ug.left x = b'.left (a'.left x) := congrArg (fun v : G ⟶ G ↦ v.left x) fac
  have hd' : SmoothOfRelativeDimension d ((generic F).obj U).hom :=
    inferInstanceAs (SmoothOfRelativeDimension d (pullback.snd _ _))
  rw [hs,eqx] at lift
  have hh := lift.trans ((degree_image_le b' _).trans (degree_le_dimension _ hd' (a'.left x)))
  exact_mod_cast hh
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
