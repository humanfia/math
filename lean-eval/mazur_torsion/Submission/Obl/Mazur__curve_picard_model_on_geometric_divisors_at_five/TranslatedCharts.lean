import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ConjugateCharts
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace OpenChart
open AlgebraicGeometry CategoryTheory Limits Opposite TotalPresheaf
universe u
noncomputable section
variable {S B : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
def baseChart (H : OpenChart F) (q : B ⟶ S) : OpenChart (overFunctor F q) := by
  let d := Over.mapPullbackAdj q
  let p := d.counit.app H.space
  let v := F.map p.op H.value
  have eq {T : Over B} (f : T ⟶ (Over.pullback q).obj H.space) :
      (overFunctor F q).map f.op v = F.map ((d.homEquiv T H.space).symm f).op H.value := by
    rw [Adjunction.homEquiv_symm_apply, op_comp, Functor.map_comp_apply]
    rfl
  exact {
    space := (Over.pullback q).obj H.space
    value := v
    injective := fun T a b h => (d.homEquiv T H.space).symm.injective
      (H.injective _ <| (eq a).symm.trans (h.trans (eq b)))
    locus := fun {T} a => H.locus (T := (Over.map q).obj T) a
    factors := fun {T V} g a => by
      rw [← show _ ↔ Set.range g.left ⊆ _ from H.factors ((Over.map q).map g) a]
      constructor
      · rintro ⟨f,h⟩
        exact ⟨_,(eq f).symm.trans h⟩
      · rintro ⟨f,h⟩
        exact ⟨(d.homEquiv V H.space) f, (eq _).trans (by rw [Equiv.symm_apply_apply]; exact h)⟩ }
variable (G : (Over S)ᵒᵖ ⥤ GrpCat.{u})
abbrev underlying := G ⋙ forget _
abbrev productAt (T : Over S) (a b : G.obj (op T)) : G.obj (op T) := a * b
def translate (H : OpenChart (underlying G)) (β : ∀ T : Over S, G.obj (op T))
    (hβ : ∀ {T V : Over S} (f : V ⟶ T), G.map f.op (β T) = β V) : OpenChart (underlying G) where
  space := H.space
  value := productAt G H.space H.value (β H.space)⁻¹
  injective T f g h := H.injective T <| by
    change G.map f.op (_ * _) = G.map g.op (_ * _) at h
    change G.map f.op H.value = G.map g.op H.value
    simpa only [map_mul,map_inv,hβ,mul_left_inj] using h
  locus {T} a := H.locus (productAt G T a (β T))
  factors {T V} f a := by
    rw [← H.factors f (productAt G T a (β T))]
    apply exists_congr
    intro g
    change G.map g.op (_ * _) = G.map f.op a ↔ G.map g.op H.value = G.map f.op (_ * _)
    simp only [map_mul,map_inv,hβ,mul_inv_eq_iff_eq_mul]
variable (Q : Over S)
def toBasePoint (T : Over Q.left) : (Over.map Q.hom).obj T ⟶ Q := Over.homMk T.hom
def translatedBaseChart (H : OpenChart (underlying G)) (β : G.obj (op Q)) :
    OpenChart (overFunctor (underlying G) Q.hom) :=
  translate ((Over.map Q.hom).op ⋙ G) (H.baseChart Q.hom)
    (fun T => G.map (toBasePoint Q T).op β) (fun {T V} f => by
      change G.map ((Over.map Q.hom).map f).op (G.map (toBasePoint Q T).op β) = _
      rw [← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun j : (Over.map Q.hom).obj V ⟶ Q => G.map j.op β) (Over.OverMorphism.ext f.w))
def liftAt {X : Scheme.{u}} {t : X ⟶ S} (b : Over.mk t ⟶ Q) (v : G.obj (op (Over.mk t))) :
    Element (overFunctor (underlying G) Q.hom) X :=
  withBase _ _ b.left (element _ (Over.mk t) v) b.w.symm
theorem forget_liftAt {X : Scheme.{u}} {t : X ⟶ S} (b : Over.mk t ⟶ Q) (v : G.obj (op (Over.mk t))) :
    forgetBase (underlying G) Q.hom (liftAt G Q b v) = element _ (Over.mk t) v :=
  forget_withBase ..
theorem translated_locus_lift {X : Scheme.{u}} {t : X ⟶ S} (b : Over.mk t ⟶ Q)
    (v : G.obj (op (Over.mk t))) (H : OpenChart (underlying G)) (β : G.obj (op Q)) :
    (translatedBaseChart G Q H β).locusOf (liftAt G Q b v) = H.locus (productAt G _ v (G.map b.op β)) := by
  obtain ⟨f,w,rfl⟩ := Over.homMk_surjective b
  change X ⟶ Q.left at f
  change f ≫ Q.hom = t at w
  subst t
  rfl
theorem translated_affine (H : OpenChart (underlying G)) (β : G.obj (op Q))
    [IsAffine S] [IsAffine H.space.left] [IsAffine Q.left] :
    IsAffine (translatedBaseChart G Q H β).space.left := by
  change IsAffine (pullback H.space.hom Q.hom)
  infer_instance
theorem translated_smooth (H : OpenChart (underlying G)) (β : G.obj (op Q)) [Smooth H.space.hom] :
    Smooth (translatedBaseChart G Q H β).space.hom :=
  inferInstanceAs (Smooth (pullback.snd H.space.hom Q.hom))
end
end OpenChart
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
