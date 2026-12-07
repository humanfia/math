import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartQuotient
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Opposite Limits TotalPresheaf
universe u
noncomputable section
variable {S B X Y Z : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {q : B ⟶ S}
    {G : Type*} [Group G] [Fintype G] {A : DeckAction q G}
namespace ChartQuotient
variable {H : EquivariantChart (F := F) A} (Q : ChartQuotient H) (torsor : A.FiniteTorsor)
    (d : GaloisSheaf F G)
def pulled (a : Element F X) : Element (overFunctor F q) (pullback q a.base) :=
  withBase F q (pullback.fst q a.base) (restrict F (pullback.snd q a.base) a) pullback.condition.symm
def locus (a : Element F X) : X.Opens :=
  let t := pullback.snd q a.base
  let V := H.chart.locusOf (pulled (q := q) a)
  have := torsor.finite
  have : IsFinite t := inferInstanceAs (IsFinite (pullback.snd q a.base))
  ⟨(t '' V.1ᶜ)ᶜ,(t.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
theorem range_iff (t : Y ⟶ X) (g : Z ⟶ X) (U : Set Y) :
    Set.range (pullback.fst t g) ⊆ U ↔ Set.range g ⊆ (t '' Uᶜ)ᶜ := by
  rw [Scheme.Pullback.range_fst]
  constructor
  · rintro hi x hx ⟨y,hy,rfl⟩
    exact hy (hi hx)
  · intro hi y hy
    by_contra h
    exact hi hy ⟨y,h,rfl⟩
include d torsor in
theorem restrict_factors (g : Z ⟶ X) (a : Element F X) :
    (∃ f : Z ⟶ Q.space, restrict F f Q.point = restrict F g a) ↔ Set.range g ⊆ (locus (H := H) torsor a).1 := by
  let t := pullback.snd q a.base
  let p := pullback.fst q a.base
  let r := pullback.fst t g
  let j := pullback.snd t g
  have sq : IsPullback (r ≫ p) j q (restrict F g a).base :=
    (IsPullback.of_hasPullback t g).paste_horiz (IsPullback.of_hasPullback q a.base)
  let L := pulled (q := q) a
  have hL : forgetBase F q L = restrict F t a := forget_withBase ..
  have hr : restrict F r (forgetBase F q L) = restrict F j (restrict F g a) := by
    rw [hL, restrict_comp, restrict_comp, show r ≫ t = j ≫ g from pullback.condition]
  rw [Q.factors_iff torsor d _ sq]
  change _ ↔ Set.range g ⊆ (t '' (H.chart.locusOf L).1ᶜ)ᶜ
  rw [← show Set.range r ⊆ (H.chart.locusOf L).1 ↔ _ from
    range_iff t g (H.chart.locusOf L).1, ← show (∃ k, restrict (overFunctor F q) k H.chart.universal =
      restrict (overFunctor F q) r L) ↔ Set.range r ⊆ (H.chart.locusOf L).1 from H.chart.restrict_factors r L]
  constructor
  · rintro ⟨k,hk,lk⟩
    exact ⟨k,ext_over F q hk (by rw [forget_restrict, forget_restrict, hr, lk])⟩
  · rintro ⟨k,hk⟩
    refine ⟨k,congrArg Element.base hk,?_⟩
    exact (forget_restrict F q _ _).symm.trans ((congrArg (forgetBase F q) hk).trans
      ((forget_restrict F q r L).trans hr))
def chart : OpenChart F := OpenChart.ofElement Q.point (Q.injective torsor)
  (locus (H := H) torsor) (Q.restrict_factors torsor d)
theorem smooth [Smooth H.chart.space.hom] : Smooth (Q.chart torsor d).space.hom := by
  have := torsor.surjective
  have := torsor.finite
  have := torsor.etale
  change Smooth Q.point.base
  rw [Q.point_base]
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) Q.square ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩
    (inferInstanceAs (Smooth H.chart.space.hom))
end ChartQuotient
namespace OpenChart
variable (A) (torsor : A.FiniteTorsor) (d : GaloisSheaf F G) [IsAffine S] [IsAffine B]
    (H : OpenChart (overFunctor F q)) [IsAffine H.space.left] [Smooth H.space.hom]
include torsor d in
theorem affine_chart_of_conjugates {K : Type u} [Field K] (a : Element (overFunctor F q) (Spec (.of K)))
    (ha : ∀ g, IsLocalRing.closedPoint K ∈ H.locusOf (twist A g a)) :
    ∃ P : OpenChart F, IsAffine P.space.left ∧ Smooth P.space.hom ∧
      ∃ f : Spec (.of K) ⟶ P.space.left, restrict F f P.universal = forgetBase F q a := by
  obtain ⟨E,hE,sE,f,hf⟩ := H.exists_equivariant_affine A a ha
  obtain ⟨Q,hQ⟩ := E.quotient_exists torsor d
  refine ⟨Q.chart torsor d,hQ,Q.smooth torsor d, f ≫ Q.projection,?_⟩
  change restrict F (f ≫ Q.projection) Q.point = _
  rw [← restrict_comp, Q.pull_point, ← forget_restrict, hf]
end OpenChart
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
