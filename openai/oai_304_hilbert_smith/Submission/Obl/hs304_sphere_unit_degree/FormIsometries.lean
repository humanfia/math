import Submission.Lib.HS304SheafWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe u₁ v₁ u₂ v₂

section Algebra

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
    {B : Type u₂} [Category.{v₂} B] [Preadditive B] [HasShift B ℤ]
    {D : Duality C} {E : Duality B}

def formIsometrySymm {A B : D.Form} (e : A.Isometry B) : B.Isometry A where
  iso := e.iso.symm
  preserves := by
    change e.iso.inv ≫ A.pairing.hom ≫ D.map e.iso.inv = B.pairing.hom
    rw [← e.preserves]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← D.map_comp,
      Iso.inv_hom_id, D.map_id, Category.comp_id]

def formIsometryTrans {A B F : D.Form} (e : A.Isometry B) (f : B.Isometry F) :
    A.Isometry F where
  iso := e.iso ≪≫ f.iso
  preserves := by
    change (e.iso.hom ≫ f.iso.hom) ≫ F.pairing.hom ≫
      D.map (e.iso.hom ≫ f.iso.hom) = A.pairing.hom
    rw [D.map_comp]
    calc
      _ = e.iso.hom ≫ (f.iso.hom ≫ F.pairing.hom ≫ D.map f.iso.hom) ≫
          D.map e.iso.hom := by simp only [Category.assoc]
      _ = _ := by rw [f.preserves, e.preserves]

def mapFormIsometry (F : DualityFunctor D E) {A B : D.Form} (e : A.Isometry B) :
    (F.mapForm A).Isometry (F.mapForm B) where
  iso := F.functor.mapIso e.iso
  preserves := by
    change F.functor.map e.iso.hom ≫
      (F.functor.map B.pairing.hom ≫ (F.compare B.obj).hom) ≫
        E.map (F.functor.map e.iso.hom) =
      F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom
    calc
      _ = F.functor.map e.iso.hom ≫ F.functor.map B.pairing.hom ≫
          ((F.compare B.obj).hom ≫ E.map (F.functor.map e.iso.hom)) := by
            simp only [Category.assoc]
      _ = F.functor.map e.iso.hom ≫ F.functor.map B.pairing.hom ≫
          (F.functor.map (D.map e.iso.hom) ≫ (F.compare A.obj).hom) := by
            rw [F.naturality e.iso.hom]
      _ = F.functor.map (e.iso.hom ≫ B.pairing.hom ≫ D.map e.iso.hom) ≫
          (F.compare A.obj).hom := by simp only [Functor.map_comp, Category.assoc]
      _ = _ := by rw [e.preserves]

def compatibleIsoFormIsometry {F G : DualityFunctor D E}
    (e : F.CompatibleIso G) (A : D.Form) : (F.mapForm A).Isometry (G.mapForm A) where
  iso := e.iso.app A.obj
  preserves := by
    change (e.iso.app A.obj).hom ≫
      (G.functor.map A.pairing.hom ≫ (G.compare A.obj).hom) ≫
        E.map (e.iso.app A.obj).hom =
      F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom
    calc
      _ = ((e.iso.app A.obj).hom ≫ G.functor.map A.pairing.hom) ≫
          (G.compare A.obj).hom ≫ E.map (e.iso.app A.obj).hom := by
            simp only [Category.assoc]
      _ = (F.functor.map A.pairing.hom ≫ (e.iso.app (D.obj A.obj)).hom) ≫
          (G.compare A.obj).hom ≫ E.map (e.iso.app A.obj).hom := by
            exact congrArg
              (fun t => t ≫ (G.compare A.obj).hom ≫ E.map (e.iso.app A.obj).hom)
              (e.iso.hom.naturality A.pairing.hom).symm
      _ = F.functor.map A.pairing.hom ≫
          ((e.iso.app (D.obj A.obj)).hom ≫ (G.compare A.obj).hom ≫
            E.map (e.iso.app A.obj).hom) := by simp only [Category.assoc]
      _ = _ := by rw [e.coherent A.obj]

variable {C₃ : Type*} [Category* C₃] [Preadditive C₃] [HasShift C₃ ℤ]
    {H : Duality C₃}

def compFormIsometry (F : DualityFunctor D E) (G : DualityFunctor E H) (A : D.Form) :
    ((F.comp G).mapForm A).Isometry (G.mapForm (F.mapForm A)) where
  iso := Iso.refl _
  preserves := by
    change 𝟙 _ ≫
      (G.functor.map (F.functor.map A.pairing.hom ≫ (F.compare A.obj).hom) ≫
        (G.compare (F.functor.obj A.obj)).hom) ≫ H.map (𝟙 _) =
      G.functor.map (F.functor.map A.pairing.hom) ≫
        (G.functor.map (F.compare A.obj).hom ≫ (G.compare (F.functor.obj A.obj)).hom)
    simp only [Functor.map_comp, H.map_id, Category.id_comp, Category.comp_id, Category.assoc]

end Algebra

local instance formIsometriesDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance formIsometriesTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance formIsometriesLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- Proper open base change identifies the actual form, including its pairing,
with the pushforward of its restriction over the same pullback square. -/
def properOpenBaseChangeFormIsometry {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (hpb : IsPullback (TopCat.ofHom i) (TopCat.ofHom g)
      (TopCat.ofHom f) (TopCat.ofHom k))
    (A : (M.duality X).Form) :
    ((M.restrict Y V k hk).toDualityFunctor.mapForm
      ((M.proper X Y f hf).toDualityFunctor.mapForm A)).Isometry
    ((M.proper U V g hg).toDualityFunctor.mapForm
      ((M.restrict X U i hi).toDualityFunctor.mapForm A)) := by
  let e := Classical.choice (M.properOpenBaseChange X Y U V f g i k hf hg hi hk hpb)
  exact formIsometryTrans
    (formIsometryTrans
      (formIsometrySymm (compFormIsometry _ _ A))
      (compatibleIsoFormIsometry e A))
    (compFormIsometry _ _ A)

/-- The open restriction of an actual compact-source pushed form agrees,
as a form, with the local proper push of the original restricted form. -/
def geometryOpenPushFormIsometry {j : ℕ} (T : Geometry j)
    (X Y U V : TestSpace)
    (f : C(X.top, Y.top)) (g : C(U.top, V.top))
    (i : C(U.top, X.top)) (k : C(V.top, Y.top))
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hi : Topology.IsOpenEmbedding i) (hk : Topology.IsOpenEmbedding k)
    (hpb : IsPullback (TopCat.ofHom i) (TopCat.ofHom g)
      (TopCat.ofHom f) (TopCat.ofHom k))
    (A : (T.duality X).Form) :
    ((T.localTheory.restrict Y V k hk).toDualityFunctor.mapForm
      ((T.inclusionDuality Y).toDualityFunctor.mapForm ((T.push X Y f).mapForm A))).Isometry
    ((T.localTheory.proper U V g hg).toDualityFunctor.mapForm
      ((T.localTheory.restrict X U i hi).toDualityFunctor.mapForm
        ((T.inclusionDuality X).toDualityFunctor.mapForm A))) := by
  let e := Classical.choice (T.inclusionProper X Y f hf)
  let e₀ := formIsometryTrans
    (formIsometryTrans (formIsometrySymm (compFormIsometry _ _ A))
      (compatibleIsoFormIsometry e A))
    (compFormIsometry _ _ A)
  exact formIsometryTrans
    (mapFormIsometry (T.localTheory.restrict Y V k hk).toDualityFunctor e₀)
    (properOpenBaseChangeFormIsometry T.localTheory X Y U V f g i k hf hg hi hk hpb
      ((T.inclusionDuality X).toDualityFunctor.mapForm A))

/-- Push one clopen piece of a restricted source form. The two actual
composition comparisons identify it with the direct push from that piece. -/
def localPiecePushFormIsometry {j : ℕ}
    {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)
    (X W P N : TestSpace)
    (i : C(W.top, X.top)) (a : C(P.top, W.top)) (k : C(P.top, X.top))
    (F : C(W.top, N.top)) (f : C(P.top, N.top))
    (hi : Topology.IsOpenEmbedding i) (ha : Topology.IsOpenEmbedding a)
    (hk : Topology.IsOpenEmbedding k)
    (haP : IsProperMap a) (hF : IsProperMap F) (hf : IsProperMap f)
    (hbase : i.comp a = k) (hover : F.comp a = f)
    (A : (M.duality X).Form) :
    ((M.proper W N F hF).toDualityFunctor.mapForm
      ((M.proper P W a haP).toDualityFunctor.mapForm
        ((M.restrict W P a ha).toDualityFunctor.mapForm
          ((M.restrict X W i hi).toDualityFunctor.mapForm A)))).Isometry
    ((M.proper P N f hf).toDualityFunctor.mapForm
      ((M.restrict X P k hk).toDualityFunctor.mapForm A)) := by
  subst k
  subst f
  let r := Classical.choice (M.restrictionComposition X W P i a hi ha hk)
  let er := formIsometryTrans
    (formIsometrySymm (compFormIsometry _ _ A))
    (compatibleIsoFormIsometry r A)
  let B := (M.restrict W P a ha).toDualityFunctor.mapForm
    ((M.restrict X W i hi).toDualityFunctor.mapForm A)
  let p := Classical.choice (M.properComposition P W N a F haP hF hf)
  let ep := formIsometryTrans
    (formIsometrySymm (compFormIsometry _ _ B))
    (compatibleIsoFormIsometry p B)
  exact formIsometryTrans ep (mapFormIsometry (M.proper P N (F.comp a) hf).toDualityFunctor er)

end

end Submission.Obl.hs304_sphere_unit_degree
