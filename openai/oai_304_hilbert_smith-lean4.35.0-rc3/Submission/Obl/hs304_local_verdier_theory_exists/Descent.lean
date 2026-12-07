import Submission.Obl.hs304_local_verdier_theory_exists.ReflexiveFunctor
import Submission.Obl.hs304_open_core_image_duality.OpenRestrictionUniqueness
import Mathlib.CategoryTheory.Localization.Opposite

/-! Descent of comparisons preserving possibly noninvertible evaluation. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory Opposite
open CategoryTheory.Functor
open CategoryTheory.Pretriangulated.Opposite

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
  {B : Type u₂} [Category.{v₂} B] {A : Type u₃} [Category.{v₃} A]
  {D : Submission.Lib.HS304CategoricalForms.Biduality C}
  {E : Submission.Lib.HS304CategoricalForms.Biduality B}
  {T : Submission.Lib.HS304CategoricalForms.Biduality A}

namespace BidualityFunctor

variable (F : BidualityFunctor D E)

abbrev compare (X : C) : F.functor.obj (D.obj X) ≅ E.obj (F.functor.obj X) :=
  F.comparison.app (op X)

@[reassoc] theorem naturality {X Y : C} (f : X ⟶ Y) :
    F.functor.map (D.map f) ≫ (F.compare X).hom =
      (F.compare Y).hom ≫ E.map (F.functor.map f) :=
  F.comparison.hom.naturality f.op

/-- Comparisons compose using their given components and their given evaluation. -/
def comp (G : BidualityFunctor E T) : BidualityFunctor D T where
  functor := F.functor ⋙ G.functor
  comparison := NatIso.ofComponents
    (fun X => G.functor.mapIso (F.compare X.unop) ≪≫ G.compare (F.functor.obj X.unop)) (by
      intro X Y f
      change G.functor.map (F.functor.map (D.map f.unop)) ≫
          (G.functor.map (F.compare Y.unop).hom ≫
            (G.compare (F.functor.obj Y.unop)).hom) = _
      calc
        _ = G.functor.map (F.functor.map (D.map f.unop) ≫
              (F.compare Y.unop).hom) ≫ (G.compare (F.functor.obj Y.unop)).hom := by
          rw [G.functor.map_comp, Category.assoc]
        _ = G.functor.map ((F.compare X.unop).hom ≫ E.map (F.functor.map f.unop)) ≫
              (G.compare (F.functor.obj Y.unop)).hom := by rw [F.naturality]
        _ = _ := by
          rw [G.functor.map_comp, Category.assoc, G.naturality]
          simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map,
            Functor.op_map, Submission.Lib.HS304CategoricalForms.Biduality.map,
            Category.assoc])
  coherent X := by
    change G.functor.map (F.functor.map (D.evaluation.app X)) ≫
        (G.functor.map (F.compare (D.obj X)).hom ≫
          (G.compare (F.functor.obj (D.obj X))).hom) =
      T.evaluation.app (G.functor.obj (F.functor.obj X)) ≫
        T.map (G.functor.map (F.compare X).hom ≫ (G.compare (F.functor.obj X)).hom)
    calc
      _ = G.functor.map (F.functor.map (D.evaluation.app X) ≫
            (F.compare (D.obj X)).hom) ≫
            (G.compare (F.functor.obj (D.obj X))).hom := by
        rw [G.functor.map_comp, Category.assoc]
      _ = G.functor.map (E.evaluation.app (F.functor.obj X) ≫
            E.map (F.compare X).hom) ≫
            (G.compare (F.functor.obj (D.obj X))).hom := by rw [F.coherent]
      _ = G.functor.map (E.evaluation.app (F.functor.obj X)) ≫
            (G.compare (E.obj (F.functor.obj X))).hom ≫
            T.map (G.functor.map (F.compare X).hom) := by
        rw [G.functor.map_comp, Category.assoc, G.naturality]
      _ = T.evaluation.app (G.functor.obj (F.functor.obj X)) ≫
            T.map (G.compare (F.functor.obj X)).hom ≫
            T.map (G.functor.map (F.compare X).hom) := by
        simpa only [Category.assoc] using congrArg
          (fun z => z ≫ T.map (G.functor.map (F.compare X).hom))
          (G.coherent (F.functor.obj X))
      _ = _ := by
        simp only [Category.assoc, Submission.Lib.HS304CategoricalForms.Biduality.map,
          op_comp, Functor.map_comp]

/-- Changing the underlying functor by an isomorphism transports its specified
comparison, without making another choice of evaluation. -/
def transport {G : C ⥤ B} (p : F.functor ≅ G) : BidualityFunctor D E where
  functor := G
  comparison := NatIso.ofComponents
    (fun X => (p.app (D.obj X.unop)).symm ≪≫ F.compare X.unop ≪≫
      E.functor.mapIso (p.app X.unop).symm.op) (by
      intro X Y f
      change G.map (D.map f.unop) ≫
          ((p.app (D.obj Y.unop)).inv ≫ (F.compare Y.unop).hom ≫
            E.map (p.app Y.unop).inv) =
        ((p.app (D.obj X.unop)).inv ≫ (F.compare X.unop).hom ≫
            E.map (p.app X.unop).inv) ≫ E.map (G.map f.unop)
      simp only [Iso.app_inv, Category.assoc]
      rw [p.inv.naturality_assoc]
      rw [F.naturality_assoc]
      rw [← E.functor.map_comp, ← op_comp, ← p.inv.naturality]
      simp only [op_comp, E.functor.map_comp, Category.assoc])
  coherent X := by
    change G.map (D.evaluation.app X) ≫
        ((p.app (D.obj (D.obj X))).inv ≫ (F.compare (D.obj X)).hom ≫
          E.map (p.app (D.obj X)).inv) =
      E.evaluation.app (G.obj X) ≫ E.map
        ((p.app (D.obj X)).inv ≫ (F.compare X).hom ≫ E.map (p.app X).inv)
    have hp : G.map (D.evaluation.app X) ≫ (p.app (D.obj (D.obj X))).inv =
        (p.app X).inv ≫ F.functor.map (D.evaluation.app X) := p.inv.naturality _
    have hn : (p.app X).inv ≫ E.evaluation.app (F.functor.obj X) =
        E.evaluation.app (G.obj X) ≫ E.map (E.map (p.app X).inv) :=
      E.evaluation.naturality (p.app X).inv
    calc
      _ = (p.app X).inv ≫
          (F.functor.map (D.evaluation.app X) ≫ (F.compare (D.obj X)).hom) ≫
          E.map (p.app (D.obj X)).inv := by
        simpa only [Category.assoc] using congrArg
          (fun z => z ≫ (F.compare (D.obj X)).hom ≫ E.map (p.app (D.obj X)).inv) hp
      _ = (p.app X).inv ≫
          (E.evaluation.app (F.functor.obj X) ≫ E.map (F.compare X).hom) ≫
          E.map (p.app (D.obj X)).inv := by rw [F.coherent]
      _ = (E.evaluation.app (G.obj X) ≫ E.map (E.map (p.app X).inv)) ≫
          E.map (F.compare X).hom ≫ E.map (p.app (D.obj X)).inv := by
        simpa only [Category.assoc] using congrArg
          (fun z => z ≫ E.map (F.compare X).hom ≫ E.map (p.app (D.obj X)).inv) hn
      _ = _ := by
        simp only [Category.assoc, Submission.Lib.HS304CategoricalForms.Biduality.map,
          op_comp, Functor.map_comp]

end BidualityFunctor

/-- The two sides of the comparison/evaluation equation are natural even
when neither evaluation is invertible. -/
def comparisonEvaluationLeft (H : B ⥤ A)
    (c : E.functor ⋙ H ≅ H.op ⋙ T.functor) :
    H ⟶ E.functor.rightOp ⋙ H.op ⋙ T.functor where
  app Y := H.map (E.evaluation.app Y) ≫ (c.app (op (E.obj Y))).hom
  naturality X Y f := by
    change H.map f ≫ (H.map (E.evaluation.app Y) ≫ _) =
      (H.map (E.evaluation.app X) ≫ _) ≫ T.map (H.map (E.map f))
    have hn := E.evaluation.naturality f
    dsimp at hn
    rw [← H.map_comp_assoc, hn, H.map_comp]
    simp only [Category.assoc]
    exact congrArg (fun g => H.map (E.evaluation.app X) ≫ g)
      (c.hom.naturality (E.map f).op)

def comparisonEvaluationRight (H : B ⥤ A)
    (c : E.functor ⋙ H ≅ H.op ⋙ T.functor) :
    H ⟶ E.functor.rightOp ⋙ H.op ⋙ T.functor where
  app Y := T.evaluation.app (H.obj Y) ≫ T.map (c.app (op Y)).hom
  naturality X Y f := by
    change H.map f ≫ (T.evaluation.app (H.obj Y) ≫ _) =
      (T.evaluation.app (H.obj X) ≫ _) ≫ T.map (H.map (E.map f))
    have hn := T.evaluation.naturality (H.map f)
    dsimp at hn
    rw [← Category.assoc, hn]
    simp only [Category.assoc]
    congr 1
    change T.map (T.map (H.map f)) ≫ T.map (c.app (op Y)).hom = _
    rw [← T.functor.map_comp, ← op_comp]
    have h : H.map (E.map f) ≫ (c.app (op X)).hom =
        (c.app (op Y)).hom ≫ T.map (H.map f) := c.hom.naturality f.op
    rw [← h]
    simp only [Submission.Lib.HS304CategoricalForms.Biduality.map,
      op_comp, Functor.map_comp]

/-- Evaluation compatibility can be checked on any essentially surjective
family of models. -/
theorem comparison_coherent_of_essSurj (L : C ⥤ B) [L.EssSurj]
    (H : B ⥤ A) (c : E.functor ⋙ H ≅ H.op ⋙ T.functor)
    (h : ∀ X : C, H.map (E.evaluation.app (L.obj X)) ≫
      (c.app (op (E.obj (L.obj X)))).hom =
        T.evaluation.app (H.obj (L.obj X)) ≫ T.map (c.app (op (L.obj X))).hom)
    (Y : B) : H.map (E.evaluation.app Y) ≫ (c.app (op (E.obj Y))).hom =
      T.evaluation.app (H.obj Y) ≫ T.map (c.app (op Y)).hom := by
  let a := comparisonEvaluationLeft H c
  let b := comparisonEvaluationRight H c
  let p := L.objObjPreimageIso Y
  change a.app Y = b.app Y
  apply (cancel_epi (H.map p.hom)).mp
  rw [a.naturality, b.naturality]
  have heq : a.app (L.obj (L.objPreimage Y)) = b.app (L.obj (L.objPreimage Y)) := h _
  rw [heq]

/-- A coherent comparison before an essentially surjective functor can be
cancelled from the coherence of the composite. -/
theorem comparison_coherent_of_comp (Q : BidualityFunctor D E) [Q.functor.EssSurj]
    (H : B ⥤ A) (c : E.functor ⋙ H ≅ H.op ⋙ T.functor)
    (h : ∀ X : C,
      H.map (Q.functor.map (D.evaluation.app X)) ≫
        (H.map (Q.compare (D.obj X)).hom ≫
          (c.app (op (Q.functor.obj (D.obj X)))).hom) =
        T.evaluation.app (H.obj (Q.functor.obj X)) ≫
          T.map (H.map (Q.compare X).hom ≫
            (c.app (op (Q.functor.obj X))).hom)) (Y : B) :
    H.map (E.evaluation.app Y) ≫ (c.app (op (E.obj Y))).hom =
      T.evaluation.app (H.obj Y) ≫ T.map (c.app (op Y)).hom := by
  apply comparison_coherent_of_essSurj Q.functor H c
  intro X
  have hq := congrArg H.map (Q.coherent X)
  simp only [Functor.map_comp] at hq
  have hc : H.map (E.map (Q.compare X).hom) ≫
      (c.app (op (Q.functor.obj (D.obj X)))).hom =
      (c.app (op (E.obj (Q.functor.obj X)))).hom ≫
        T.map (H.map (Q.compare X).hom) :=
    c.hom.naturality (Q.compare X).hom.op
  apply (cancel_mono (T.map (H.map (Q.compare X).hom))).mp
  calc
    _ = H.map (E.evaluation.app (Q.functor.obj X)) ≫
        (H.map (E.map (Q.compare X).hom) ≫
          (c.app (op (Q.functor.obj (D.obj X)))).hom) := by
      simp only [Category.assoc]
      rw [hc]
    _ = H.map (Q.functor.map (D.evaluation.app X)) ≫
        (H.map (Q.compare (D.obj X)).hom ≫
          (c.app (op (Q.functor.obj (D.obj X)))).hom) := by
      rw [← Category.assoc, ← hq, Category.assoc]
    _ = T.evaluation.app (H.obj (Q.functor.obj X)) ≫
        T.map (H.map (Q.compare X).hom ≫
          (c.app (op (Q.functor.obj X))).hom) := h X
    _ = _ := by
      simp only [Submission.Lib.HS304CategoricalForms.Biduality.map,
        op_comp, Functor.map_comp, Category.assoc]

/-- The comparison on models whose descent is required for an actual functor. -/
def comparisonDescentModel (Q : BidualityFunctor D E)
    (K : BidualityFunctor D T) (H : B ⥤ A) (p : K.functor ≅ Q.functor ⋙ H) :
    Q.functor.op ⋙ (E.functor ⋙ H) ≅ Q.functor.op ⋙ (H.op ⋙ T.functor) :=
  (Functor.associator Q.functor.op E.functor H).symm ≪≫
    isoWhiskerRight Q.comparison.symm H ≪≫
    Functor.associator D.functor Q.functor H ≪≫
    (K.transport p).comparison ≪≫
    isoWhiskerRight (Functor.opComp Q.functor H) T.functor ≪≫
    Functor.associator Q.functor.op H.op T.functor

@[simp]
theorem comparisonDescentModel_app (Q : BidualityFunctor D E)
    (K : BidualityFunctor D T) (H : B ⥤ A) (p : K.functor ≅ Q.functor ⋙ H)
    (X : C) :
    (comparisonDescentModel Q K H p).hom.app (op X) =
      H.map (Q.compare X).inv ≫ ((K.transport p).compare X).hom := by
  simp [comparisonDescentModel, BidualityFunctor.compare, BidualityFunctor.transport]

/-- Full precomposition of the opposite models descends the comparison. -/
def descendedComparison (Q : BidualityFunctor D E)
    (K : BidualityFunctor D T) (H : B ⥤ A) (p : K.functor ≅ Q.functor ⋙ H)
    (hQ : ((whiskeringLeft Cᵒᵖ Bᵒᵖ A).obj Q.functor.op).FullyFaithful) :
    E.functor ⋙ H ≅ H.op ⋙ T.functor :=
  hQ.preimageIso (comparisonDescentModel Q K H p)

/-- The descended comparison has exactly the prescribed components on models. -/
theorem descendedComparison_comp (Q : BidualityFunctor D E)
    (K : BidualityFunctor D T) (H : B ⥤ A) (p : K.functor ≅ Q.functor ⋙ H)
    (hQ : ((whiskeringLeft Cᵒᵖ Bᵒᵖ A).obj Q.functor.op).FullyFaithful)
    (X : C) :
    H.map (Q.compare X).hom ≫
      ((descendedComparison Q K H p hQ).app (op (Q.functor.obj X))).hom =
        ((K.transport p).compare X).hom := by
  have h := congr_app (hQ.map_preimage (comparisonDescentModel Q K H p).hom) (op X)
  change ((descendedComparison Q K H p hQ).app (op (Q.functor.obj X))).hom = _ at h
  rw [comparisonDescentModel_app] at h
  rw [h]
  simp

/-- A coherent duality comparison on models descends with its actual evaluation
square. No reflexivity or invertibility of evaluation is assumed. -/
def descendedBidualityFunctor (Q : BidualityFunctor D E) [Q.functor.EssSurj]
    (K : BidualityFunctor D T) (H : B ⥤ A) (p : K.functor ≅ Q.functor ⋙ H)
    (hQ : ((whiskeringLeft Cᵒᵖ Bᵒᵖ A).obj Q.functor.op).FullyFaithful) :
    BidualityFunctor E T where
  functor := H
  comparison := descendedComparison Q K H p hQ
  coherent := by
    apply comparison_coherent_of_comp Q H
    intro X
    rw [descendedComparison_comp, descendedComparison_comp]
    exact (K.transport p).coherent X

/-- The localization case uses Mathlib's fully faithful precomposition; the
underlying functor and the model comparison remain the supplied ones. -/
def localizedBidualityFunctor (Q : BidualityFunctor D E)
    (W : MorphismProperty C) [Q.functor.IsLocalization W]
    (K : BidualityFunctor D T) (H : B ⥤ A) (p : K.functor ≅ Q.functor ⋙ H) :
    BidualityFunctor E T := by
  letI := Localization.essSurj Q.functor W
  exact descendedBidualityFunctor Q K H p
    (Localization.fullyFaithfulWhiskeringLeft Q.functor.op W.op A)

namespace BidualityFunctor

/-- The pairing square for a natural isomorphism makes sense before restricting
to objects with invertible evaluation. -/
structure CompatibleIso (F G : BidualityFunctor D E) where
  iso : F.functor ≅ G.functor
  coherent : ∀ X : C,
    (iso.app (D.obj X)).hom ≫ (G.compare X).hom ≫ E.map (iso.app X).hom =
      (F.compare X).hom

/-- An identity isomorphism must preserve the specified comparison. -/
structure IdentityComparison (F : BidualityFunctor D D) where
  iso : F.functor ≅ 𝟭 C
  coherent : ∀ X : C,
    (iso.app (D.obj X)).hom ≫ D.map (iso.app X).hom = (F.compare X).hom

/-- Compatibility of a given natural isomorphism is detected on any essentially
surjective family of models, using naturality of the comparison. -/
def compatibleIsoOfModels (L : A ⥤ C) [L.EssSurj]
    (F G : BidualityFunctor D E) (e : F.functor ≅ G.functor)
    (h : ∀ X : A,
      (e.app (D.obj (L.obj X))).hom ≫ (G.compare (L.obj X)).hom ≫
        E.map (e.app (L.obj X)).hom = (F.compare (L.obj X)).hom) :
    CompatibleIso F G where
  iso := e
  coherent Y := by
    let c : D.functor ⋙ F.functor ≅ F.functor.op ⋙ E.functor :=
      isoWhiskerLeft D.functor e ≪≫ G.comparison ≪≫
        isoWhiskerRight (NatIso.op e) E.functor
    let p := (L.objObjPreimageIso Y).op
    change c.hom.app (op Y) = F.comparison.hom.app (op Y)
    apply (cancel_mono ((F.functor.op ⋙ E.functor).map p.hom)).mp
    rw [← c.hom.naturality, ← F.comparison.hom.naturality]
    have hx : c.hom.app (op (L.obj (L.objPreimage Y))) =
        F.comparison.hom.app (op (L.obj (L.objPreimage Y))) := h _
    rw [hx]

/-- Identity carries the original dual comparison with no scalar modification. -/
def id (D : Submission.Lib.HS304CategoricalForms.Biduality C) : BidualityFunctor D D where
  functor := 𝟭 C
  comparison := Functor.rightUnitor D.functor ≪≫ (Functor.leftUnitor D.functor).symm
  coherent X := by
    simp [Submission.Lib.HS304CategoricalForms.Biduality.map]

/-- A compatible isomorphism with the identity gives the requested identity law. -/
def IdentityComparison.ofCompatible {F : BidualityFunctor D D}
    (e : CompatibleIso F (id D)) : IdentityComparison F where
  iso := e.iso
  coherent X := by
    simpa [id, BidualityFunctor.compare] using e.coherent X

/-- Compatibility cancels through a preceding coherent comparison. -/
def compatibleIsoOfComp (Q : BidualityFunctor D E) [Q.functor.EssSurj]
    (F G : BidualityFunctor E T) (e : F.functor ≅ G.functor)
    (h : CompatibleIso (Q.comp F) (Q.comp G))
    (he : isoWhiskerLeft Q.functor e = h.iso) : CompatibleIso F G :=
  compatibleIsoOfModels Q.functor F G e (by
    intro X
    have hx := h.coherent X
    rw [← he] at hx
    change (e.app (Q.functor.obj (D.obj X))).hom ≫
        (G.functor.map (Q.compare X).hom ≫ (G.compare (Q.functor.obj X)).hom) ≫
        T.map (e.app (Q.functor.obj X)).hom =
      F.functor.map (Q.compare X).hom ≫ (F.compare (Q.functor.obj X)).hom at hx
    have hn : F.functor.map (Q.compare X).hom ≫
        (e.app (E.obj (Q.functor.obj X))).hom =
      (e.app (Q.functor.obj (D.obj X))).hom ≫ G.functor.map (Q.compare X).hom :=
      e.hom.naturality (Q.compare X).hom
    apply (cancel_epi (F.functor.map (Q.compare X).hom)).mp
    calc
      _ = (e.app (Q.functor.obj (D.obj X))).hom ≫
          (G.functor.map (Q.compare X).hom ≫ (G.compare (Q.functor.obj X)).hom) ≫
          T.map (e.app (Q.functor.obj X)).hom := by
        simpa only [Category.assoc] using congrArg
          (fun z => z ≫ (G.compare (Q.functor.obj X)).hom ≫
            T.map (e.app (Q.functor.obj X)).hom) hn
      _ = _ := hx)

/-- A compatible natural isomorphism descends from the model category, with
its given components rather than a separately chosen isomorphism. -/
def descendedCompatibleIso (Q : BidualityFunctor D E) [Q.functor.EssSurj]
    (F G : BidualityFunctor E T) (h : CompatibleIso (Q.comp F) (Q.comp G))
    (hQ : ((whiskeringLeft C B A).obj Q.functor).FullyFaithful) : CompatibleIso F G :=
  compatibleIsoOfComp Q F G (hQ.preimageIso h.iso) h
    (by apply Iso.ext; exact hQ.map_preimage h.iso.hom)

/-- Identity, composition and base-change isomorphisms all use this same
localization descent of their pairing square. -/
def localizedCompatibleIso (Q : BidualityFunctor D E)
    (W : MorphismProperty C) [Q.functor.IsLocalization W]
    (F G : BidualityFunctor E T) (h : CompatibleIso (Q.comp F) (Q.comp G)) :
    CompatibleIso F G := by
  letI := Localization.essSurj Q.functor W
  exact descendedCompatibleIso Q F G h
    (Localization.fullyFaithfulWhiskeringLeft Q.functor W A)

section NativeComparisons

variable [Preadditive C] [HasShift C ℤ] [Preadditive B] [HasShift B ℤ]
  [D.functor.Additive] [D.functor.CommShift ℤ] [D.reflexive.IsStableUnderShift ℤ]
  [E.functor.Additive] [E.functor.CommShift ℤ] [E.reflexive.IsStableUnderShift ℤ]

/-- The same compatible isomorphism restricts to the full reflexive categories. -/
def CompatibleIso.native {F G : BidualityFunctor D E} (a : CompatibleIso F G) :
    Submission.Lib.HS304SheafWitt.DualityFunctor.CompatibleIso F.native G.native where
  iso := NatIso.ofComponents
    (fun X => ObjectProperty.isoMk E.reflexive (a.iso.app X.obj)) (by
      intro X Y f
      apply E.reflexive.ι.map_injective
      exact a.iso.hom.naturality f.hom)
  coherent X := by
    apply E.reflexive.ι.map_injective
    exact a.coherent X.obj

/-- Identity coherence restricts with its given natural isomorphism. -/
def IdentityComparison.native {F : BidualityFunctor D D} (a : IdentityComparison F) :
    Submission.Lib.HS304SheafWitt.DualityFunctor.IdentityComparison F.native where
  iso := NatIso.ofComponents
    (fun X => ObjectProperty.isoMk D.reflexive (a.iso.app X.obj)) (by
      intro X Y f
      apply D.reflexive.ι.map_injective
      exact a.iso.hom.naturality f.hom)
  coherent X := by
    apply D.reflexive.ι.map_injective
    exact a.coherent X.obj

end NativeComparisons
end BidualityFunctor

section ComparisonShift

variable [HasShift C ℤ] [HasShift B ℤ] [HasShift A ℤ]
    (Q : BidualityFunctor D E) (K : BidualityFunctor D T)
    (H : B ⥤ A) (p : K.functor ≅ Q.functor ⋙ H)
    [Q.functor.CommShift ℤ] [H.CommShift ℤ]
    [E.functor.CommShift ℤ] [T.functor.CommShift ℤ]

/-- The accepted shift-reflection theorem applies to the exact comparison
chosen by descent, through the same opposite localization of models. -/
theorem descendedComparison_commShift
    (hQ : ((whiskeringLeft Cᵒᵖ Bᵒᵖ A).obj Q.functor.op).FullyFaithful)
    (h : NatTrans.CommShift (comparisonDescentModel Q K H p).hom ℤ) :
    NatTrans.CommShift (descendedComparison Q K H p hQ).hom ℤ := by
  letI := hQ.faithful
  apply Submission.Obl.hs304_open_core_image_duality.shiftCompatible_of_precomp
    Q.functor.op
  rw [show whiskerLeft Q.functor.op (descendedComparison Q K H p hQ).hom =
      (comparisonDescentModel Q K H p).hom from
    hQ.map_preimage (comparisonDescentModel Q K H p).hom]
  exact h

end ComparisonShift

end
end Submission.Obl.hs304_local_verdier_theory_exists
