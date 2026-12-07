import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.HeckeTorus
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.PrimaryReduction
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Kummer PrimaryDivisible Submission.Lib.EisensteinWeakDescent.FieldKernel
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] AbelianScheme.commutative Submission.Lib.SplitToricReduction.Model.commutative Submission.Lib.SplitToricReduction.Model.smooth Submission.Lib.SplitToricReduction.Model.qc
variable {R F : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F]
    {A : AbelianScheme baseQ} (N : MarkedModel R F A)
    {L : Type} [AddCommGroup L] [Module.Free ℤ L]
private abbrev special := (Over.pullback (toResidue R)).mapGrp.obj N.group
private abbrev S := (special N).X
private abbrev r := specialReduction R N.group.X
private abbrev U := identityComponentPoints (S N)
variable (T : TorusComponent (special N) L) {ℓ : ℕ}
local instance : IsCommMonObj (S N) :=
  Functor.isCommMonObj_obj (F := Over.pullback (toResidue R)) (M := N.group.X)
local instance (Z : Over (Spec (.of (ResidueField R)))) :
    CommGroup (Z ⟶ (Over.pullback (toResidue R)).obj N.group.X) :=
  @CategoryTheory.Hom.commGroup _ _ _ _ _ _ _
    (Functor.isCommMonObj_obj (F := Over.pullback (toResidue R)) (M := N.group.X))
omit [IsDomain R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [IsFractionRing R F] in
private theorem finite_components : (U N).FiniteIndex := by
  have : LocallyOfFiniteType (S N).hom := inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd _ _))
  have : QuasiCompact (S N).hom := inferInstanceAs (QuasiCompact (Limits.pullback.snd _ _))
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr (finite_geometricComponents (S N))
omit [IsDomain R] [IsNoetherianRing R] [IsAlgClosed (ResidueField R)] [IsFractionRing R F] in
private theorem red_onto : Function.Surjective (r N) :=
  (fiberEquiv (toResidue R) N.group.X).surjective.comp (sectionReduction_surjective R N.group.X)
omit [IsAlgClosed (ResidueField R)] in
private theorem unit_on_congruence (hu : IsUnit (ℓ : R)) :
    Function.Bijective (fun a : (r N).ker ↦ a^ℓ) := by
  let f := (𝟙 N.group.X : N.group.X ⟶ _)^ℓ
  have : IsMonHom f := by
    simpa only [Grp.Hom.hom_pow,Mon.Hom.hom_pow,Grp.id_hom_hom,f] using
      ((𝟙 N.group : N.group ⟶ N.group)^ℓ).hom.isMonHom_hom
  have := N.connectedSpace
  have : Etale f.left := etale_unit_power N.group.X ℓ hu
  let a := EndomorphismIndex.onKernel (r N) (IsMonHom.monoidHom f (𝟙_ _))
    (IsMonHom.monoidHom ((Over.pullback (toResidue R)).map f) (𝟙_ _)) (specialReduction_comp R N.group.X f)
  have eq : (fun z : (r N).ker ↦ a z) = (fun z : (r N).ker ↦ z^ℓ) := by
    funext z
    apply Subtype.ext
    change z.val ≫ (𝟙 N.group.X : N.group.X ⟶ _)^ℓ = z.val^ℓ
    rw [comp_pow,Category.comp_id]
  exact eq ▸ (bijective_etale_congruence R N.group.X f)
include T in
omit [IsDomain R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [IsFractionRing R F] in
private theorem divisible_component (hn : ℓ ≠ 0) : Function.Surjective (fun a : U N ↦ a^ℓ) := by
  let c := powMonoidHom (α := Multiplicative L) ℓ
  have hi : Function.Injective c := by
    intro x y he
    change ℓ • x.toAdd = ℓ • y.toAdd at he
    apply_fun Multiplicative.toAdd
    exact smul_right_injective L (Int.natCast_ne_zero.mpr hn) (by simpa only [Nat.cast_smul_eq_nsmul] using he)
  intro a
  obtain ⟨b,hb⟩ := TorusCharacters.surjective_of_injective (ResidueField R) c hi (T.pointsEquiv.symm a)
  have hb' : b^ℓ = T.pointsEquiv.symm a := by
    rw [← hb]
    exact MonoidHom.ext fun x ↦ (MonoidHom.pow_apply ..).trans (map_pow b x ℓ).symm
  exact ⟨T.pointsEquiv b,(map_pow T.pointsEquiv b ℓ).symm.trans ((congrArg T.pointsEquiv hb').trans (T.pointsEquiv.apply_symm_apply a))⟩
include T in
/-- The local-field group has an ℓ-divisible subgroup of finite index. -/
theorem exists_finiteIndex_divisible (hℓ : ℓ.Prime) (hu : IsUnit (ℓ : R)) :
    ∃ V : Subgroup (test ℚ F ⟶ A.group.X), V.FiniteIndex ∧ Function.Surjective (fun a : V ↦ a^ℓ) := by
  have := finite_components N
  let W := (U N).comap (r N)
  let e := N.sectionsEquiv
  have hw := restricted_power (r N) (U N) (red_onto N) (unit_on_congruence N hu).2 (divisible_component N T hℓ.ne_zero)
  let V := W.map e.toMonoidHom
  have eq := (W.equivMapOfInjective e.toMonoidHom e.injective)
  refine ⟨V,⟨(W.index_map_equiv e).trans_ne (Subgroup.FiniteIndex.index_ne_zero (H := W))⟩,?_⟩
  intro x
  obtain ⟨y,hy⟩ := hw (eq.symm x)
  exact ⟨eq y,(map_pow eq y ℓ).symm.trans ((congrArg eq hy).trans (eq.apply_symm_apply x))⟩
/-- The intrinsic divisible primary torsion of the abelian variety is the primary
torsion in the characters of its special torus. -/
def primaryCoordinates (hℓ : ℓ.Prime) (hu : IsUnit (ℓ : R)) :
    primary (test ℚ F ⟶ A.group.X) ℓ ≃* CommGroup.primaryComponent (Multiplicative L →* (ResidueField R)ˣ) ℓ := by
  have := finite_components N
  exact (primaryCongr N.sectionsEquiv.symm ℓ).trans
    ((reductionEquiv (r N) (U N) hℓ (red_onto N) (unit_on_congruence N hu) (divisible_component N T hℓ.ne_zero)).trans
      (torsionCongr T.pointsEquiv.symm ℓ))
private theorem coordinates_val (hℓ : ℓ.Prime) (hu : IsUnit (ℓ : R))
    (z : primary (test ℚ F ⟶ A.group.X) ℓ) :
    (T.pointsEquiv ((primaryCoordinates N T hℓ hu z).val)).val = r N (N.sectionsEquiv.symm z.val.val) := by
  change (T.pointsEquiv (T.pointsEquiv.symm _)).val = _
  rw [T.pointsEquiv.apply_symm_apply]
  rfl
/-- The identification is equivariant for every rational endomorphism, with the
contravariant action induced on the integral character group. -/
theorem primaryCoordinates_map (hℓ : ℓ.Prime) (hu : IsUnit (ℓ : R)) (f : A.group ⟶ A.group)
    (z : primary (test ℚ F ⟶ A.group.X) ℓ) :
    (primaryCoordinates N T hℓ hu (mapPrimary (testGroupMap f.hom.hom F) ℓ z)).val =
      (primaryCoordinates N T hℓ hu z).val.comp
        (T.onCharacters ((Over.pullback (toResidue R)).mapGrp.map (N.extendEnd f))).toMultiplicative := by
  let v := N.extendEnd f
  let w := (Over.pullback (toResidue R)).mapGrp.map v
  apply T.pointsEquiv.injective
  rw [T.pointsEquiv_map w]
  apply Subtype.ext
  change (T.pointsEquiv _).val = (T.pointsEquiv _).val ≫ w.hom.hom
  rw [coordinates_val,coordinates_val]
  have eq (x : test ℚ F ⟶ A.group.X) : N.sectionsEquiv.symm (x ≫ f.hom.hom) = N.sectionsEquiv.symm x ≫ v.hom.hom := by
    apply N.sectionsEquiv.injective
    rw [N.sectionsEquiv.apply_symm_apply,N.sectionsEquiv_map f,N.sectionsEquiv.apply_symm_apply]
  change r N (N.sectionsEquiv.symm (z.val.val ≫ f.hom.hom)) = _
  rw [eq]
  exact specialReduction_comp R N.group.X v.hom.hom _
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
