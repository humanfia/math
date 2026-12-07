import Mathlib
import Submission.Lib.FinitaryPresentation

/-! Exact colimits commute with pointwise kernels of functors. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section
universe w v u vJ uJ vK uK vD uD
namespace Submission.Lib.FinitaryPresentationTools
open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]
    {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
    [HasColimitsOfShape J C] [HasLimitsOfShape K C]
    [PreservesLimitsOfShape K (colim (J := J) (C := C))]

/-- If colimits of shape `J` commute with limits of shape `K`, the limit functor
preserves colimits of shape `J`. -/
lemma lim_preservesColimitsOfShape : PreservesColimitsOfShape J (lim (J := K) (C := C)) := by
  constructor
  intro F
  let e := HasColimit.isoOfNatIso (limitFlipIsoCompLim F).symm ≪≫ colimitLimitIso F.flip
  have he : colimit.post F lim = e.hom := by
    apply colimit.hom_ext
    intro j
    apply limit.hom_ext
    intro k
    simp only [Category.assoc]
    rw [colimit.ι_post_assoc]
    change limMap (colimit.ι F j) ≫ limit.π (colimit F) k = _
    rw [limMap_π]
    dsimp only [e, Iso.trans_hom]
    simp only [Category.assoc]
    rw [HasColimit.ι_isoOfNatIso_hom_assoc]
    have hjk := ι_colimitLimitIso_limit_π F.flip j k
    simp only [Functor.flip_flip] at hjk
    rw [hjk]
    simp [limitFlipIsoCompLim_inv_app, Category.assoc]
  have : IsIso (colimit.post F lim) := by
    rw [he]
    infer_instance
  exact preservesColimit_of_isIso_post _ _


/-- Limits of colimit-preserving functors preserve a colimit shape whenever the
corresponding colimits commute with those limits in the target category. -/
lemma functorLimit_preservesColimitsOfShape {A : Type*} [Category* A]
    (F : K ⥤ A ⥤ C) (hF : ∀ k, PreservesColimitsOfShape J (F.obj k)) :
    PreservesColimitsOfShape J (limit F) := by
  have : PreservesColimitsOfShape J F.flip := by
    apply preservesColimitsOfShape_of_evaluation
    intro k
    change PreservesColimitsOfShape J (F.obj k)
    exact hF k
  have := lim_preservesColimitsOfShape (C := C) (J := J) (K := K)
  have : PreservesColimitsOfShape J (F.flip ⋙ lim) := inferInstance
  exact preservesColimitsOfShape_of_natIso (limitFlipIsoCompLim F.flip).symm

section Kernels
variable [Abelian C]

/-- A pointwise kernel of functors preserving exact colimits preserves those colimits too. -/
lemma functorKernel_preservesColimitsOfShape {A : Type*} [Category* A]
    [HasExactColimitsOfShape J C] {R S : A ⥤ C}
    (p : R ⟶ S) [PreservesColimitsOfShape J R] [PreservesColimitsOfShape J S] :
    PreservesColimitsOfShape J (kernel p) := by
  change PreservesColimitsOfShape J (limit (parallelPair p 0))
  apply functorLimit_preservesColimitsOfShape
  rintro (_ | _) <;> assumption

end Kernels


section FilteredKernels
variable [Abelian C] [HasColimitsOfSize.{w, w} C] [AB5OfSize.{w} C]

/-- In an AB5 category, a pointwise kernel of finitary functors is finitary. -/
lemma functorKernel_preservesFilteredColimits {A : Type*} [Category* A]
    {R S : A ⥤ C} (p : R ⟶ S)
    [PreservesFilteredColimitsOfSize.{w, w} R]
    [PreservesFilteredColimitsOfSize.{w, w} S] :
    PreservesFilteredColimitsOfSize.{w, w} (kernel p) := by
  constructor
  intro J _ _
  exact functorKernel_preservesColimitsOfShape (J := J) p

/-- The natural kernel presentation of an objectwise epimorphism of functors. -/
def presentationShortComplex {A : Type*} [Category* A] {R S : A ⥤ C} (p : R ⟶ S) :
    ShortComplex (A ⥤ C) :=
  ShortComplex.mk (kernel.ι p) p (kernel.condition p)

omit [HasColimitsOfSize.{w, w} C] [AB5OfSize.{w} C] in
lemma presentationShortComplex_shortExact {A : Type*} [Category* A] {R S : A ⥤ C}
    (p : R ⟶ S) [∀ X, Epi (p.app X)] : (presentationShortComplex p).ShortExact := by
  have : Epi p := NatTrans.epi_of_epi_app p
  have : Mono (presentationShortComplex p).f := inferInstanceAs (Mono (kernel.ι p))
  have : Epi (presentationShortComplex p).g := inferInstanceAs (Epi p)
  exact { exact := ShortComplex.exact_kernel p }

end FilteredKernels

section Copowers
open Submission.Lib.FinitaryPresentation
variable {I : Type w} (G : I → C) {D : Type uD} [Category.{vD} D]
    [HasCoproducts.{w} C] [HasCoproducts.{w} D]
    (T : C ⥤ D)

/-- A coproduct-preserving functor commutes with the copowers of a generating family. -/
def generatorCopowersComparison :
    generatorCopowers (fun i => T.obj (G i)) ⟶ generatorCopowers G ⋙ T where
  app U := Limits.Sigma.map (fun i => sigmaComparison T (fun _ : U.obj ⟨i⟩ => G i)) ≫
    sigmaComparison T (fun i : I => ∐ fun _ : U.obj ⟨i⟩ => G i)
  naturality U V a := by
    apply Sigma.hom_ext
    intro i
    apply Sigma.hom_ext
    intro x
    simp only [Category.assoc, generatorCopowers, Limits.Sigma.map',
      Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_map, Sigma.ι_comp_desc_assoc,
      ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc, ← T.map_comp,
      Category.id_comp, Functor.comp_map]

lemma generatorCopowersComparison_isIso
    (hT : ∀ (α : Type w), PreservesColimitsOfShape (Discrete α) T) :
    IsIso (generatorCopowersComparison G T) := by
  let (α : Type w) : PreservesColimitsOfShape (Discrete α) T := hT α
  rw [NatTrans.isIso_iff_isIso_app]
  intro U
  change IsIso (Limits.Sigma.map
    (fun i => sigmaComparison T (fun _ : U.obj ⟨i⟩ => G i)) ≫
      sigmaComparison T (fun i : I => ∐ fun _ : U.obj ⟨i⟩ => G i))
  infer_instance

/-- The canonical comparison is a natural isomorphism. -/
def generatorCopowersIso
    (hT : ∀ (α : Type w), PreservesColimitsOfShape (Discrete α) T) :
    generatorCopowers (fun i => T.obj (G i)) ≅ generatorCopowers G ⋙ T :=
  have := generatorCopowersComparison_isIso G T hT
  asIso (generatorCopowersComparison G T)


/-- Composing a generator cover with a coproduct-preserving functor changes only its generators. -/
def generatorCoverCompIso
    (hT : ∀ (α : Type w), PreservesColimitsOfShape (Discrete α) T)
    (H : I → C ⥤ Type w) :
    generatorSections H ⋙ generatorCopowers (fun i => T.obj (G i)) ≅
      generatorCover G H ⋙ T :=
  Functor.isoWhiskerLeft (generatorSections H) (generatorCopowersIso G T hT) ≪≫
    (Functor.associator _ _ _).symm

/-- Even if `T` does not preserve filtered colimits, its composite with the generator
cover does, provided `T` preserves coproducts and the section functors are finitary. -/
lemma generatorCoverComp_preservesFilteredColimits [LocallySmall.{w} D]
    (hT : ∀ (α : Type w), PreservesColimitsOfShape (Discrete α) T)
    (H : I → C ⥤ Type w)
    (hH : ∀ i, PreservesFilteredColimitsOfSize.{w, w} (H i)) :
    PreservesFilteredColimitsOfSize.{w, w} (generatorCover G H ⋙ T) := by
  let H' : I → D ⥤ Type w := fun i => shrinkCoyoneda.obj (Opposite.op (T.obj (G i)))
  let h' (i : I) : (H' i).CorepresentableBy (T.obj (G i)) :=
    shrinkCoyonedaCorepresentableBy _
  have : PreservesColimitsOfSize.{w, w}
      (generatorCopowers (fun i => T.obj (G i))) :=
    (generatorAdjunction _ H' h').leftAdjoint_preservesColimits
  constructor
  intro J _ _
  have : PreservesColimitsOfShape J (generatorSections H) := by
    apply preservesColimitsOfShape_of_evaluation
    intro i
    change PreservesColimitsOfShape J (H i.as)
    have := hH i.as
    infer_instance
  have : PreservesColimitsOfShape J
      (generatorSections H ⋙ generatorCopowers (fun i => T.obj (G i))) := inferInstance
  exact preservesColimitsOfShape_of_natIso (generatorCoverCompIso G T hT H)

end Copowers

end Submission.Lib.FinitaryPresentationTools
