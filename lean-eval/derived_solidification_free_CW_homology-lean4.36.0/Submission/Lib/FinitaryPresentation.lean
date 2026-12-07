import Mathlib

/-! A functorial coproduct cover from a small family of corepresentable section functors. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section
universe w v u
namespace Submission.Lib.FinitaryPresentation
open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {I : Type w}
    (G : I → C) (H : I → C ⥤ Type w)
    (h : ∀ i, (H i).CorepresentableBy (G i))
    [HasCoproducts.{w} C]

/-- The family of section sets on the chosen generators. -/
def generatorSections : C ⥤ Discrete I ⥤ Type w where
  obj X := Discrete.functor (fun i => (H i).obj X)
  map f := Discrete.natTrans (fun i => (H i.as).map f)
  map_id X := by ext i x; exact ConcreteCategory.congr_hom ((H i.as).map_id X) x
  map_comp f g := by ext i x; exact ConcreteCategory.congr_hom ((H i.as).map_comp f g) x

/-- The coproduct of copowers of the generators by a family of sets. -/
def generatorCopowers : (Discrete I ⥤ Type w) ⥤ C where
  obj U := ∐ fun i : I => ∐ fun _ : U.obj ⟨i⟩ => G i
  map a := Limits.Sigma.map (fun i =>
    Limits.Sigma.map' (a.app ⟨i⟩) (fun _ => 𝟙 (G i)))
  map_id U := by
    apply Sigma.hom_ext
    intro i
    apply Sigma.hom_ext
    intro x
    simp [Limits.Sigma.map']
  map_comp a b := by
    apply Sigma.hom_ext
    intro i
    apply Sigma.hom_ext
    intro x
    simp [Limits.Sigma.map']

/-- Copowers represent families of sections. -/
def generatorHomEquiv (U : Discrete I ⥤ Type w) (X : C) :
    ((generatorCopowers G).obj U ⟶ X) ≃ (U ⟶ (generatorSections H).obj X) where
  toFun f := Discrete.natTrans fun i =>
    ↾fun x => (h i.as).homEquiv
      (Sigma.ι (fun _ : U.obj i => G i.as) x ≫
        Sigma.ι (fun j : I => ∐ fun _ : U.obj ⟨j⟩ => G j) i.as ≫ f)
  invFun a := Sigma.desc fun i => Sigma.desc fun x => (h i).homEquiv.symm (a.app ⟨i⟩ x)
  left_inv f := by
    apply Sigma.hom_ext
    intro i
    apply Sigma.hom_ext
    intro x
    simp
  right_inv a := by
    ext i x
    simp

/-- The generator copower functor is left adjoint to taking all sections. -/
def generatorAdjunction : generatorCopowers G ⊣ generatorSections H :=
  Adjunction.mkOfHomEquiv {
    homEquiv := generatorHomEquiv G H h
    homEquiv_naturality_left_symm := by
      intro U V X a b
      apply Sigma.hom_ext
      intro i
      apply Sigma.hom_ext
      intro x
      simp [generatorHomEquiv, generatorCopowers, Limits.Sigma.map']
    homEquiv_naturality_right := by
      intro U X Y a b
      ext i x
      change (h i.as).homEquiv (_ ≫ _ ≫ (a ≫ b)) =
        (H i.as).map b ((h i.as).homEquiv (_ ≫ _ ≫ a))
      simpa only [Category.assoc] using (h i.as).homEquiv_comp b
        (Sigma.ι (fun _ : U.obj i => G i.as) x ≫
          Sigma.ι (fun j : I => ∐ fun _ : U.obj ⟨j⟩ => G j) i.as ≫ a) }

/-- The coproduct of all maps from the generating family to an object. -/
def generatorCover : C ⥤ C := generatorSections H ⋙ generatorCopowers G

/-- The canonical evaluation map from the generator cover. -/
def generatorCoverπ : generatorCover G H ⟶ 𝟭 C :=
  (generatorAdjunction G H h).counit

@[reassoc (attr := simp)]
lemma generatorCover_ι_π (X : C) (i : I) (x : (H i).obj X) :
    Sigma.ι (fun _ : (H i).obj X => G i) x ≫
      Sigma.ι (fun i : I => ∐ fun _ : (H i).obj X => G i) i ≫
        (generatorCoverπ G H h).app X = (h i).homEquiv.symm x := by
  change _ ≫ _ ≫ (generatorHomEquiv G H h _ X).symm (𝟙 _) = _
  simp [generatorHomEquiv, Sigma.ι_comp_desc]

/-- A separating generating family makes every evaluation map epimorphic. -/
lemma generatorCoverπ_epi
    (hG : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
      (∀ (i : I) (a : G i ⟶ X), a ≫ f = a ≫ g) → f = g) (X : C) :
    Epi ((generatorCoverπ G H h).app X) := by
  constructor
  intro Y f g hfg
  apply hG
  intro i a
  have h' := congrArg (fun t =>
    Sigma.ι (fun _ : (H i).obj X => G i) ((h i).homEquiv a) ≫
      Sigma.ι (fun i : I => ∐ fun _ : (H i).obj X => G i) i ≫ t) hfg
  simpa only [generatorCover_ι_π_assoc, Equiv.symm_apply_apply] using h'

include h

/-- If the section functors preserve a colimit shape, so does the canonical cover. -/
lemma generatorCover_preservesColimitsOfShape (J : Type w) [SmallCategory J]
    (hH : ∀ i, PreservesColimitsOfShape J (H i)) :
    PreservesColimitsOfShape J (generatorCover G H) := by
  have hS : PreservesColimitsOfShape J (generatorSections H) := by
    apply preservesColimitsOfShape_of_evaluation
    intro i
    change PreservesColimitsOfShape J (H i.as)
    exact hH i.as
  have : PreservesColimitsOfSize.{w, w} (generatorCopowers G) :=
    (generatorAdjunction G H h).leftAdjoint_preservesColimits
  exact inferInstanceAs (PreservesColimitsOfShape J (generatorSections H ⋙ generatorCopowers G))

/-- Finitely presented generators give a cover functor preserving filtered colimits. -/
lemma generatorCover_preservesFilteredColimits
    (hH : ∀ i, PreservesFilteredColimitsOfSize.{w, w} (H i)) :
    PreservesFilteredColimitsOfSize.{w, w} (generatorCover G H) := by
  constructor
  intro J _ _
  exact generatorCover_preservesColimitsOfShape G H h J (fun i => by have := hH i; infer_instance)

end Submission.Lib.FinitaryPresentation
