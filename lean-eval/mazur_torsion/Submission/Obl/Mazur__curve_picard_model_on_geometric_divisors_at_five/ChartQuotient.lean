import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.StableCharts
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.GaloisSheaf
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Opposite Limits TotalPresheaf
universe u
noncomputable section
variable {S B X Y : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {q : B ⟶ S}
    {G : Type*} [Group G] {A : DeckAction q G} (H : EquivariantChart (F := F) A)
structure ChartQuotient where
  space : Scheme.{u}
  base : space ⟶ S
  projection : H.chart.space.left ⟶ space
  square : IsPullback H.chart.space.hom projection q base
  invariant (g : G) : H.action.hom g ≫ projection = projection
  point : Element F space
  point_base : point.base = base
  pull_point : restrict F projection point = forgetBase F q H.chart.universal
namespace EquivariantChart
variable [Fintype G]
theorem quotient_exists (torsor : A.FiniteTorsor) (d : GaloisSheaf F G)
    [IsAffine S] [IsAffine B] [IsAffine H.chart.space.left] :
    ∃ Q : ChartQuotient H, IsAffine Q.space := by
  obtain ⟨P,hP,t,v,sq,inv⟩ := A.exists_affine_quotient torsor H.chart.space.hom H.action H.hom_base
  let E := A.baseChange sq
  have D (g : G) : E.hom g = H.action.hom g :=
    sq.hom_ext ((A.baseChangeHom_fst sq g).trans (H.hom_base g).symm)
      ((A.baseChangeHom_snd sq g).trans (inv g).symm)
  obtain ⟨p,⟨pt,pv⟩,-⟩ := d E (torsor.baseChange A sq) t (forgetBase F q H.chart.universal) sq.w
    (fun g => by rw [D, H.hom_forget])
  exact ⟨⟨P,t,v,sq,inv,p,pt,pv⟩,hP⟩
end EquivariantChart
namespace ChartQuotient
variable {H} (Q : ChartQuotient H)
theorem lift_exists (a : Element F X) (f : X ⟶ Q.space) (hf : restrict F f Q.point = a)
    {p : Y ⟶ B} {t : Y ⟶ X} : p ≫ q = t ≫ a.base →
    ∃ k : Y ⟶ H.chart.space.left, k ≫ Q.projection = t ≫ f ∧
      k ≫ H.chart.space.hom = p ∧ restrict F k (forgetBase F q H.chart.universal) = restrict F t a := by
  intro w
  have fb : f ≫ Q.base = a.base := Q.point_base ▸ congrArg Element.base hf
  let k := Q.square.lift p (t ≫ f) (by rw [Category.assoc,fb,w])
  refine ⟨k,Q.square.lift_snd .., Q.square.lift_fst .., ?_⟩
  rw [← Q.pull_point, restrict_comp, show k ≫ Q.projection = t ≫ f from Q.square.lift_snd ..,
    ← restrict_comp,hf]
variable [Fintype G] (torsor : A.FiniteTorsor)
include torsor in
theorem injective (X : Scheme.{u}) : Function.Injective (fun f : X ⟶ Q.space => restrict F f Q.point) := by
  intro f g eq
  let a := restrict F f Q.point
  let sq := IsPullback.of_hasPullback q a.base
  obtain ⟨k,hk,bk,pk⟩ := Q.lift_exists a f rfl sq.w
  obtain ⟨l,hl,bl,pl⟩ := Q.lift_exists a g eq.symm sq.w
  have kl := H.chart.restrict_injective _ (a₁ := k) (a₂ := l) <| ext_over F q (bk.trans bl.symm) (by
    rw [forget_restrict, forget_restrict, pk, pl])
  have h := torsor.baseChange A sq
  have := h.finite
  have := h.etale
  have := h.surjective
  exact (cancel_epi (pullback.snd q a.base)).mp (hk.symm.trans (kl ▸ hl))
variable (d : GaloisSheaf F G)
include d torsor in
theorem factors_iff (a : Element F X) {p : Y ⟶ B} {t : Y ⟶ X} (sq : IsPullback p t q a.base) :
    (∃ f : X ⟶ Q.space, restrict F f Q.point = a) ↔
      ∃ k : Y ⟶ H.chart.space.left, k ≫ H.chart.space.hom = p ∧
        restrict F k (forgetBase F q H.chart.universal) = restrict F t a := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨k,-,hk⟩ := Q.lift_exists a f hf sq.w
    exact ⟨k,hk⟩
  · rintro ⟨k,sk,hk⟩
    let E := A.baseChange sq
    have D := torsor.baseChange A sq
    have := D.finite
    have := D.etale
    have := D.surjective
    have eq (g : G) : E.hom g ≫ k = k ≫ H.action.hom g := by
      have ks : E.hom g ≫ p = p ≫ A.hom g := A.baseChangeHom_fst sq g
      have kt : E.hom g ≫ t = t := A.baseChangeHom_snd sq g
      apply H.chart.restrict_injective Y
      apply ext_over F q
      · change (E.hom g ≫ k) ≫ H.chart.space.hom = (k ≫ H.action.hom g) ≫ H.chart.space.hom
        rw [Category.assoc, sk, ks, Category.assoc, H.hom_base, ← Category.assoc, sk]
      · rw [forget_restrict, forget_restrict, ← restrict_comp, ← restrict_comp, H.hom_forget, hk, restrict_comp, kt]
    obtain ⟨f,hf⟩ := E.exists_desc_morphism D.transitive (k ≫ Q.projection) (fun g => by
      rw [← Category.assoc, eq, Category.assoc, Q.invariant])
    exact ⟨f, d.injective E D (by rw [restrict_comp, hf, ← restrict_comp, Q.pull_point, hk])⟩
end ChartQuotient
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
