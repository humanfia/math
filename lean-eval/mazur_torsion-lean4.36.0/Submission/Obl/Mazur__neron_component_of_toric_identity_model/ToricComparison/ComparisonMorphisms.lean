import Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison.ModelMap
import Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison.Immersion
import Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison.FiberInjection
import Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison.TorsionSpecialization
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SpecialComponent
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.TorusDimension
namespace Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
open AlgebraicGeometry CategoryTheory Limits MonObj MonoidalCategory IsLocalRing
open Submission.Lib.PointedAlbanese Submission.Lib.SplitToricReduction
open Submission.Lib.ToricIdentityModel Submission.Lib.GroupHomExtension
open Submission.Lib.EisensteinWeakDescent.FieldKernel
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
open scoped CategoryTheory.Obj
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Presentation.smooth Presentation.separated Presentation.qc
  Presentation.commutative Presentation.addGroup Presentation.free Presentation.finite
  Model.smooth Model.separated Model.qc Model.commutative
private theorem fiberEquiv_natural {S T : Scheme} (i : T ⟶ S) {G H : Over S}
    [GrpObj G] [GrpObj H] (f : G ⟶ H) (a : Over.mk i ⟶ G) :
    fiberEquiv i H (a ≫ f) = fiberEquiv i G a ≫ (Over.pullback i).map f := by
  change _ ≫ (Over.pullback i).map (a ≫ f) = (_ ≫ (Over.pullback i).map a) ≫ _
  rw [Functor.map_comp,Category.assoc]
variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
    [IsAdicComplete (maximalIdeal R) R] [IsAlgClosed (ResidueField R)]
    {A : AbelianScheme (Spec (.of ℚ))} (I : Presentation R K A) (N : Model R K A)
/-- The generic marking and a special fiber with prime-to-characteristic
torsion points force the comparison homomorphism to be an open immersion. -/
theorem immersion (f : I.group ⟶ N.group)
    (hf : (genericFiber (B := R) K).mapGrp.map f = I.mark.hom ≫ N.mark.inv)
    (ht : ∀ x : Over.mk (toResidue R) ⟶ I.group.X, ∃ n : ℕ, IsUnit (n : R) ∧ x^n = 1) :
    IsOpenImmersion f.hom.hom.left := by
  let h := f.hom.hom
  let i := toResidue R
  have : IsIso ((genericFiber K).mapGrp.map f) := hf ▸ inferInstanceAs (IsIso (I.mark.hom ≫ N.mark.inv))
  have hg : IsIso ((genericFiber K).map h) := inferInstanceAs
    (IsIso ((Grp.forget _).map ((genericFiber K).mapGrp.map f)))
  have hg' : IsIso ((genericFiber K).map h).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((genericFiber K).map h)))
  have := connected_of_mark I.group I.mark
  have := connected_of_mark N.group N.mark
  have := f.hom.isMonHom_hom
  have hs := special_injective R h (injective_sections (K := K) h) ht
  have hj : Function.Injective (fun a : Over.mk (𝟙 (Spec (.of (ResidueField R)))) ⟶ (Over.pullback i).obj I.group.X ↦
      a ≫ (Over.pullback i).map h) := by
    intro a b hab
    obtain ⟨x,rfl⟩ := (fiberEquiv i I.group.X).surjective a
    obtain ⟨y,rfl⟩ := (fiberEquiv i I.group.X).surjective b
    apply congrArg (fiberEquiv i I.group.X)
    apply hs
    apply (fiberEquiv i N.group.X).injective
    simpa only [fiberEquiv_natural] using hab
  have : Smooth (h.left ≫ N.group.X.hom) := h.w ▸ I.smooth
  have : IsSeparated (h.left ≫ N.group.X.hom) := h.w ▸ I.separated
  have := locallyOfFiniteType_of_comp h.left N.group.X.hom
  have := IsSeparated.of_comp h.left N.group.X.hom
  have sq := base_change_square i h
  have : LocallyOfFiniteType ((Over.pullback i).map h).left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq.flip inferInstance
  have : IsSeparated ((Over.pullback i).map h).left :=
    MorphismProperty.of_isPullback (P := @IsSeparated) sq.flip inferInstance
  have : LocallyOfFiniteType ((Over.pullback i).obj I.group.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd I.group.X.hom i))
  have := universallyInjective_of_points ((Over.pullback i).map h) hj
  have := LocallyQuasiFinite.of_injective (f := h.left) (injective_of_fibers K h
    ((genericFiber K).map h).left.injective ((Over.pullback i).map h).left.injective)
  exact openImmersion_of_generic_iso K h hg'
/-- A connected open subgroup over an algebraically closed field has the
identity component as its underlying set. -/
theorem range_identity {k : Type} [Field k] [IsAlgClosed k] {G H : Grp (Over (Spec (.of k)))}
    [ConnectedSpace G.X.left] [LocallyOfFiniteType H.X.hom] (g : G ⟶ H)
    [IsOpenImmersion g.hom.hom.left] : Set.range g.hom.hom.left =
    connectedComponent (geomCenter (1 : 𝟙_ (Over (Spec (.of k))) ⟶ H.X)) := by
  have := g.hom.isMonHom_hom
  have h1 : geomCenter (1 : 𝟙_ (Over (Spec (.of k))) ⟶ H.X) ∈ Set.range g.hom.hom.left :=
    ⟨geomCenter (1 : 𝟙_ _ ⟶ G.X),congrArg geomCenter (one_comp g.hom.hom)⟩
  exact Set.Subset.antisymm ((isConnected_range g.hom.hom.left.continuous).subset_connectedComponent h1)
    ((isClopen_range_of_smooth_groupHom g.hom.hom).connectedComponent_subset h1)
/-- The special torus presents the Néron identity component as soon as all
source residue points have exponent invertible in the trait. -/
theorem component_of_exponent
    (ht : ∀ x : Over.mk (toResidue R) ⟶ I.group.X, ∃ n : ℕ, IsUnit (n : R) ∧ x^n = 1) :
    Nonempty (Component ((Over.pullback (toResidue R)).mapGrp.obj N.group) I.lattice) := by
  obtain ⟨f,hf⟩ := comparison_hom I N
  have := immersion I N f hf ht
  let F := Over.pullback (toResidue R)
  let g := I.special.hom ≫ F.mapGrp.map f
  have : IsOpenImmersion (F.map f.hom.hom).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (base_change_square _ _).flip
      (inferInstanceAs (IsOpenImmersion f.hom.hom.left))
  have : IsIso I.special.hom.hom.hom.left :=
    inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map I.special.hom))
  have hg : IsOpenImmersion g.hom.hom.left := inferInstanceAs
    (IsOpenImmersion (I.special.hom.hom.hom.left ≫ (F.map f.hom.hom).left))
  refine ⟨⟨g,hg,?_⟩⟩
  have : IsDomain (AddMonoidAlgebra (ResidueField R) I.lattice) := (SplitTorus.domain_and_trdeg (ResidueField R) I.lattice).1
  have : ConnectedSpace (splitTorus (ResidueField R) I.lattice).X.left :=
    inferInstanceAs (ConnectedSpace ↥(Spec (.of (AddMonoidAlgebra (ResidueField R) I.lattice))))
  have : LocallyOfFiniteType (F.mapGrp.obj N.group).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd N.group.X.hom (toResidue R)))
  exact range_identity g
end
end Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
