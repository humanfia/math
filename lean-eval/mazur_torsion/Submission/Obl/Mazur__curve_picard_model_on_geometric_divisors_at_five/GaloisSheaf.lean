import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardGaloisDescent
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardSheaf
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.AffineGaloisQuotient
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Opposite Limits TotalPresheaf
universe u
noncomputable section
def GaloisSheaf {S : Scheme.{u}} (F : (Over S)ᵒᵖ ⥤ Type u) (G : Type*) [Group G] [Fintype G] : Prop :=
  ∀ {X Y : Scheme.{u}} {q : Y ⟶ X} (A : DeckAction q G), A.FiniteTorsor →
    ∀ (s : X ⟶ S) (L : Element F Y), L.base = q ≫ s → (∀ g, restrict F (A.hom g) L = L) →
      ∃! M : Element F X, M.base = s ∧ restrict F q M = L
theorem GaloisSheaf.injective {S X Y : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {G : Type*} [Group G] [Fintype G] (d : GaloisSheaf F G) {q : Y ⟶ X}
    (A : DeckAction q G) (torsor : A.FiniteTorsor) : Function.Injective (restrict F q) := by
  have := torsor.finite
  have := torsor.etale
  have := torsor.surjective
  intro a b h
  have hb : a.base = b.base := (cancel_epi q).mp (congrArg Element.base h)
  apply (d A torsor a.base (restrict F q a) rfl (fun g => by rw [restrict_comp, A.over])).unique
  exacts [⟨rfl,rfl⟩,⟨hb.symm,h.symm⟩]
namespace PicardDescent
open Submission.Lib.CurvePicard RelativePicard
variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {C : Over (Spec (.of R))} [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [GeometricallyIntegral C.hom] (c : Over.mk (𝟙 _) ⟶ C)
theorem isGaloisSheaf (G : Type*) [Group G] [Fintype G] : GaloisSheaf (relFunctor c) G := by
  intro X Y q A torsor t p h inv
  let F := relFunctor c
  let T := Over.mk t
  let V := Over.mk (q ≫ t)
  let j : V ⟶ T := Over.homMk q
  let L : classes c V := ofBase F p h
  have hL : element F V L = p := element_ofBase F _ _
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have hp := GlobalFunctions.isoOnSections C c V.hom _ _ (IsPullback.of_hasPullback C.hom V.hom)
  obtain ⟨M, hM, unique⟩ := galois_glue j A c torsor hp L fun g => by
    apply element_inj F V
    change element F V (F.map (deckHom j A g).op L) = element F V L
    rw [← restrict_element, hL]
    exact inv g
  refine ⟨element F T M, ⟨rfl,?_⟩, ?_⟩
  · exact (restrict_element F j _).trans ((congrArg (element F V) hM).trans hL)
  · rintro z ⟨hz,hzq⟩
    let N : classes c T := ofBase F z hz
    have hN : element F T N = z := element_ofBase F _ _
    rw [← hN]
    apply congrArg (element F T)
    apply unique N
    apply element_inj F V
    change element F V (F.map j.op N) = element F V L
    rw [← restrict_element, hN, hL]; exact hzq
end PicardDescent
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
