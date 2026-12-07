import Mathlib
import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# Calculus of pairing-compatible comparisons

`CompatibleIso` between duality-preserving functors is reflexive, symmetric
and transitive, and is stable under whiskering on either side. Composition of
duality functors is associative and unital up to compatible isomorphism, the
structures `IdentityComparison` and `CompositionComparison` are compatible
isomorphisms to the identity and from a composite, and a compatible
isomorphism after a fully faithful duality functor descends to one before it.
-/

namespace Submission.Obl.hs304_compactification_image_descent

open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt

universe v₀ u₀ v₁ u₁ v₂ u₂ v₃ u₃

variable {C₀ : Type u₀} [Category.{v₀} C₀] [Preadditive C₀] [HasShift C₀ ℤ]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁] [HasShift C₁ ℤ]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂] [HasShift C₂ ℤ]
  {C₃ : Type u₃} [Category.{v₃} C₃] [Preadditive C₃] [HasShift C₃ ℤ]

/-- The identity functor, with the identity duality comparison. -/
def dualityId (D : Duality C₁) : DualityFunctor D D where
  functor := 𝟭 C₁
  comparison := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    simp)
  coherent := by
    intro X
    simp

theorem dualityId_functor (D : Duality C₁) : (dualityId D).functor = 𝟭 C₁ := rfl

theorem dualityId_compare (D : Duality C₁) (X : C₁) :
    (dualityId D).compare X = Iso.refl _ := rfl

attribute [local simp] dualityId_functor dualityId_compare

namespace CompatibleIso

variable {D₀ : Duality C₀} {D₁ : Duality C₁} {D₂ : Duality C₂} {D₃ : Duality C₃}

/-- The coherence of a compatible isomorphism, in the form used for rewriting. -/
theorem coherent' {F G : DualityFunctor D₁ D₂} (φ : DualityFunctor.CompatibleIso F G)
    (X : C₁) :
    (φ.iso.hom.app (D₁.obj X)) ≫ (G.compare X).hom ≫ D₂.map (φ.iso.hom.app X) =
      (F.compare X).hom :=
  φ.coherent X

/-- A compatible isomorphism with the identity components. -/
def refl (F : DualityFunctor D₁ D₂) : DualityFunctor.CompatibleIso F F where
  iso := Iso.refl _
  coherent := by
    intro X
    simp

/-- The inverse of a compatible isomorphism is compatible. -/
def symm {F G : DualityFunctor D₁ D₂} (φ : DualityFunctor.CompatibleIso F G) :
    DualityFunctor.CompatibleIso G F where
  iso := φ.iso.symm
  coherent := by
    intro X
    have h := φ.coherent X
    simp only [Iso.app_hom, Iso.symm_hom] at h ⊢
    rw [← h]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Duality.map_comp, Iso.inv_hom_id_app, Duality.map_id, Category.comp_id]

/-- Compatible isomorphisms compose. -/
def trans {F G H : DualityFunctor D₁ D₂} (φ : DualityFunctor.CompatibleIso F G)
    (ψ : DualityFunctor.CompatibleIso G H) : DualityFunctor.CompatibleIso F H where
  iso := φ.iso ≪≫ ψ.iso
  coherent := by
    intro X
    have h₁ := φ.coherent X
    have h₂ := ψ.coherent X
    simp only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app] at h₁ h₂ ⊢
    rw [← h₁, ← h₂]
    simp only [Duality.map_comp, Category.assoc]

/-- Whiskering a compatible isomorphism by a later duality functor. -/
def whiskerRight {F G : DualityFunctor D₁ D₂} (φ : DualityFunctor.CompatibleIso F G)
    (K : DualityFunctor D₂ D₃) :
    DualityFunctor.CompatibleIso (F.comp K) (G.comp K) where
  iso := Functor.isoWhiskerRight φ.iso K.functor
  coherent := by
    intro X
    have h := φ.coherent X
    have hn := K.naturality (φ.iso.hom.app X)
    simp only [DualityFunctor.comp, Iso.app_hom, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Functor.mapIso_hom, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app] at h hn ⊢
    rw [← h]
    simp only [Functor.map_comp, Category.assoc]
    rw [← hn]

/-- Whiskering a compatible isomorphism by an earlier duality functor. -/
def whiskerLeft (K : DualityFunctor D₀ D₁) {F G : DualityFunctor D₁ D₂}
    (φ : DualityFunctor.CompatibleIso F G) :
    DualityFunctor.CompatibleIso (K.comp F) (K.comp G) where
  iso := Functor.isoWhiskerLeft K.functor φ.iso
  coherent := by
    intro X
    have h := φ.coherent (K.functor.obj X)
    have hn := φ.iso.hom.naturality (K.compare X).hom
    simp only [DualityFunctor.comp, Iso.app_hom, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Functor.mapIso_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app] at h hn ⊢
    rw [← h, reassoc_of% hn]
    simp only [Category.assoc]

/-- Composition of duality functors is associative. -/
def assoc (F : DualityFunctor D₀ D₁) (G : DualityFunctor D₁ D₂) (H : DualityFunctor D₂ D₃) :
    DualityFunctor.CompatibleIso ((F.comp G).comp H) (F.comp (G.comp H)) where
  iso := Iso.refl _
  coherent := by
    intro X
    simp only [DualityFunctor.comp, Iso.app_hom, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Functor.mapIso_hom, Iso.refl_hom, NatTrans.id_app, Functor.comp_obj, Functor.comp_map,
      Functor.map_comp, Duality.map_id, Category.id_comp, Category.comp_id, Category.assoc]

/-- The identity duality functor is a left unit. -/
def idComp (F : DualityFunctor D₁ D₂) :
    DualityFunctor.CompatibleIso ((dualityId D₁).comp F) F where
  iso := Iso.refl _
  coherent := by
    intro X
    simp [DualityFunctor.comp, dualityId]

/-- The identity duality functor is a right unit. -/
def compId (F : DualityFunctor D₁ D₂) :
    DualityFunctor.CompatibleIso (F.comp (dualityId D₂)) F where
  iso := Iso.refl _
  coherent := by
    intro X
    simp [DualityFunctor.comp, dualityId]

/-- Compatible isomorphisms on both factors give one on the composite. -/
def comp {F F' : DualityFunctor D₀ D₁} {G G' : DualityFunctor D₁ D₂}
    (φ : DualityFunctor.CompatibleIso F F') (ψ : DualityFunctor.CompatibleIso G G') :
    DualityFunctor.CompatibleIso (F.comp G) (F'.comp G') :=
  trans (whiskerRight φ G) (whiskerLeft F' ψ)

/-- An identity comparison is a compatible isomorphism to the identity. -/
def ofIdentityComparison {F : DualityFunctor D₁ D₁}
    (φ : DualityFunctor.IdentityComparison F) :
    DualityFunctor.CompatibleIso F (dualityId D₁) where
  iso := φ.iso
  coherent := by
    intro X
    have h := φ.coherent X
    simpa using h

/-- A compatible isomorphism to the identity is an identity comparison. -/
def toIdentityComparison {F : DualityFunctor D₁ D₁}
    (φ : DualityFunctor.CompatibleIso F (dualityId D₁)) :
    DualityFunctor.IdentityComparison F where
  iso := φ.iso
  coherent := by
    intro X
    have h := φ.coherent X
    simpa using h

/-- A composition comparison is a compatible isomorphism from the composite. -/
def ofCompositionComparison {F : DualityFunctor D₀ D₁} {G : DualityFunctor D₁ D₂}
    {K : DualityFunctor D₀ D₂} (φ : DualityFunctor.CompositionComparison F G K) :
    DualityFunctor.CompatibleIso (F.comp G) K where
  iso := φ.iso
  coherent := φ.coherent

/-- A compatible isomorphism from the composite is a composition comparison. -/
def toCompositionComparison {F : DualityFunctor D₀ D₁} {G : DualityFunctor D₁ D₂}
    {K : DualityFunctor D₀ D₂} (φ : DualityFunctor.CompatibleIso (F.comp G) K) :
    DualityFunctor.CompositionComparison F G K where
  iso := φ.iso
  coherent := φ.coherent

/-- Descent of a compatible isomorphism through a fully faithful duality functor,
for an isomorphism of the underlying composites given with its coherence. -/
def cancelRightOfIso {F G : DualityFunctor D₁ D₂} (K : DualityFunctor D₂ D₃)
    (hK : K.functor.FullyFaithful) (ψ : F.functor ⋙ K.functor ≅ G.functor ⋙ K.functor)
    (hψ : ∀ X : C₁, ψ.hom.app (D₁.obj X) ≫
        (K.functor.map (G.compare X).hom ≫ (K.compare (G.functor.obj X)).hom) ≫
          D₃.map (ψ.hom.app X) =
        K.functor.map (F.compare X).hom ≫ (K.compare (F.functor.obj X)).hom) :
    DualityFunctor.CompatibleIso F G where
  iso := NatIso.ofComponents (fun X => hK.preimageIso (ψ.app X)) (by
    intro X Y f
    show F.functor.map f ≫ hK.preimage (ψ.hom.app Y) =
      hK.preimage (ψ.hom.app X) ≫ G.functor.map f
    apply hK.map_injective
    rw [Functor.map_comp, Functor.map_comp, hK.map_preimage, hK.map_preimage]
    exact ψ.hom.naturality f)
  coherent := by
    intro X
    show hK.preimage (ψ.hom.app (D₁.obj X)) ≫ (G.compare X).hom ≫
        D₂.map (hK.preimage (ψ.hom.app X)) = (F.compare X).hom
    have hn := K.naturality (hK.preimage (ψ.hom.app X))
    apply hK.map_injective
    rw [← cancel_mono (K.compare (F.functor.obj X)).hom, ← hψ X, Functor.map_comp,
      Functor.map_comp, hK.map_preimage, Category.assoc, Category.assoc, hn, hK.map_preimage]
    simp only [Category.assoc]

/-- A compatible isomorphism after a fully faithful duality functor descends. -/
def cancelRight {F G : DualityFunctor D₁ D₂} (K : DualityFunctor D₂ D₃)
    (hK : K.functor.FullyFaithful) (φ : DualityFunctor.CompatibleIso (F.comp K) (G.comp K)) :
    DualityFunctor.CompatibleIso F G :=
  cancelRightOfIso K hK φ.iso φ.coherent

end CompatibleIso

/-! Versions for `Nonempty`, the form in which the comparisons are asserted. -/

section Rel

variable {D₀ : Duality C₀} {D₁ : Duality C₁} {D₂ : Duality C₂} {D₃ : Duality C₃}

/-- Two duality functors are related when a compatible isomorphism exists. -/
def Compat (F G : DualityFunctor D₁ D₂) : Prop :=
  Nonempty (DualityFunctor.CompatibleIso F G)

namespace Compat

theorem refl (F : DualityFunctor D₁ D₂) : Compat F F := ⟨CompatibleIso.refl F⟩

theorem symm {F G : DualityFunctor D₁ D₂} (h : Compat F G) : Compat G F :=
  h.elim fun φ => ⟨CompatibleIso.symm φ⟩

theorem trans {F G H : DualityFunctor D₁ D₂} (h₁ : Compat F G) (h₂ : Compat G H) :
    Compat F H :=
  h₁.elim fun φ => h₂.elim fun ψ => ⟨CompatibleIso.trans φ ψ⟩

theorem whiskerRight {F G : DualityFunctor D₁ D₂} (h : Compat F G)
    (K : DualityFunctor D₂ D₃) : Compat (F.comp K) (G.comp K) :=
  h.elim fun φ => ⟨CompatibleIso.whiskerRight φ K⟩

theorem whiskerLeft (K : DualityFunctor D₀ D₁) {F G : DualityFunctor D₁ D₂}
    (h : Compat F G) : Compat (K.comp F) (K.comp G) :=
  h.elim fun φ => ⟨CompatibleIso.whiskerLeft K φ⟩

theorem comp {F F' : DualityFunctor D₀ D₁} {G G' : DualityFunctor D₁ D₂}
    (h₁ : Compat F F') (h₂ : Compat G G') : Compat (F.comp G) (F'.comp G') :=
  trans (whiskerRight h₁ G) (whiskerLeft F' h₂)

theorem assoc (F : DualityFunctor D₀ D₁) (G : DualityFunctor D₁ D₂)
    (H : DualityFunctor D₂ D₃) : Compat ((F.comp G).comp H) (F.comp (G.comp H)) :=
  ⟨CompatibleIso.assoc F G H⟩

theorem assoc_symm (F : DualityFunctor D₀ D₁) (G : DualityFunctor D₁ D₂)
    (H : DualityFunctor D₂ D₃) : Compat (F.comp (G.comp H)) ((F.comp G).comp H) :=
  symm (assoc F G H)

theorem idComp (F : DualityFunctor D₁ D₂) : Compat ((dualityId D₁).comp F) F :=
  ⟨CompatibleIso.idComp F⟩

theorem compId (F : DualityFunctor D₁ D₂) : Compat (F.comp (dualityId D₂)) F :=
  ⟨CompatibleIso.compId F⟩

theorem cancelRight {F G : DualityFunctor D₁ D₂} (K : DualityFunctor D₂ D₃)
    (hK : K.functor.FullyFaithful) (h : Compat (F.comp K) (G.comp K)) : Compat F G :=
  h.elim fun φ => ⟨CompatibleIso.cancelRight K hK φ⟩

theorem of_identityComparison {F : DualityFunctor D₁ D₁}
    (h : Nonempty (DualityFunctor.IdentityComparison F)) : Compat F (dualityId D₁) :=
  h.elim fun φ => ⟨CompatibleIso.ofIdentityComparison φ⟩

theorem identityComparison {F : DualityFunctor D₁ D₁} (h : Compat F (dualityId D₁)) :
    Nonempty (DualityFunctor.IdentityComparison F) :=
  h.elim fun φ => ⟨CompatibleIso.toIdentityComparison φ⟩

theorem of_compositionComparison {F : DualityFunctor D₀ D₁} {G : DualityFunctor D₁ D₂}
    {K : DualityFunctor D₀ D₂} (h : Nonempty (DualityFunctor.CompositionComparison F G K)) :
    Compat (F.comp G) K :=
  h.elim fun φ => ⟨CompatibleIso.ofCompositionComparison φ⟩

theorem compositionComparison {F : DualityFunctor D₀ D₁} {G : DualityFunctor D₁ D₂}
    {K : DualityFunctor D₀ D₂} (h : Compat (F.comp G) K) :
    Nonempty (DualityFunctor.CompositionComparison F G K) :=
  h.elim fun φ => ⟨CompatibleIso.toCompositionComparison φ⟩

end Compat

end Rel

end Submission.Obl.hs304_compactification_image_descent
