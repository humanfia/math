import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SpreadDivisor
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.AffineSpreading
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardSheaf
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart.AffineOpen
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite
open Submission.Lib.CurvePicard FrameSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {C : Over (Spec (.of R))}
    [GeometricallyIntegral C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsProper C.hom]
    [IsNoetherianRing R] [Algebra.FiniteType R A] {a : A} {n : ℕ}
    (W : AffineOpen C A) (P : PencilCover C.hom)
    (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
    (c : Over.mk (𝟙 (Spec (.of R))) ⟶ C) (D : Reference C n)
    (hm : W.AvoidsMark c) (hw : Set.range W.j ⊆ (P.l.U : Set C.left))
local notation "H" => W.parameterSpace (n := n) P hu hf
local notation "V" => W.parameterValue P hu hf c D
include hm in
private theorem affine_injective_over (T : Over (Spec (.of R))) [IsAffine T.left] :
    Function.Injective (fun f : T ⟶ H => RelativePicard.pull c f V) := by
  intro f g h
  let e := T.left.isoSpec
  let := (Spec.preimage (e.inv ≫ T.hom)).hom.toAlgebra
  let i : affineTest R Γ(T.left,⊤) ⟶ T := Over.homMk e.inv (Spec.map_preimage _).symm
  let j : T ⟶ affineTest R Γ(T.left,⊤) := Over.homMk e.hom (by
    rw [← i.w,← Category.assoc]
    change (e.hom ≫ e.inv) ≫ T.hom = T.hom
    rw [e.hom_inv_id,Category.id_comp])
  have hj : j ≫ i = 𝟙 T := Over.OverMorphism.ext e.hom_inv_id
  have hfg : i ≫ f = i ≫ g := W.affine_injective P hu hf c D hm (by
    change RelativePicard.pull c (i ≫ f) V = RelativePicard.pull c (i ≫ g) V
    rw [← pull_pull,← pull_pull]
    exact congrArg (RelativePicard.pull c i) h)
  simpa only [← Category.assoc,hj,Category.id_comp] using congrArg (j ≫ ·) hfg
include hm hw in
private theorem spreads_over (T : Over (Spec (.of R))) (L : RelativePicard.classes c T)
    (k : Type u) [Field k] (t : Spec (.of k) ⟶ Spec (.of R)) (b : Over.mk t ⟶ T) (f : Over.mk t ⟶ H)
    (he : RelativePicard.pull c f V = RelativePicard.pull c b L) :
    ∃ U : T.left.Opens, b.left (IsLocalRing.closedPoint k) ∈ U ∧
      ∃ l : PicardDescent.openObject T U ⟶ H, RelativePicard.pull c l V =
        RelativePicard.pull c (PicardDescent.inclusion T U) L := by
  obtain ⟨t,rfl⟩ := Spec.map_surjective t
  let := t.hom.toAlgebra
  have hh := (W.affine_factors P hu hf c D hm (RelativePicard.pull c b L)).mp ⟨f,he⟩
  obtain ⟨p,hn,hp⟩ := hh
  obtain ⟨B,_,_,i,hi,v,hv,q,hq,hL⟩ := W.spread_line P hu hf hw c hm (D.lineOf c L) b p hn
    ((D.lineOf_pull c L b).trans hp.symm)
  obtain ⟨l,hl⟩ := (W.affine_factors P hu hf c D hm (RelativePicard.pull c i L)).mpr
    ⟨q,hq,hL.trans (D.lineOf_pull c L i)⟩
  let U := i.left.opensRange
  let j := PicardDescent.inclusion T U
  have hU : Set.range j.left ⊆ Set.range i.left := by
    change Set.range U.ι ⊆ _
    rw [Scheme.Opens.range_ι]
    exact Set.Subset.rfl
  let z := PicardDescent.lift i j hU
  have hj : z ≫ i = j := PicardDescent.lift_fac .. 
  refine ⟨U,⟨v.left (IsLocalRing.closedPoint k),congr($(congrArg Over.Hom.left hv) (IsLocalRing.closedPoint k))⟩,z ≫ l,?_⟩
  rw [← pull_pull,hl,pull_pull,hj]
def divisorChart (hF : Presheaf.IsSheaf Scheme.zariskiTopology (PicardDescent.presheaf c)) :
    OpenChart (PicardDescent.relFunctor c) :=
  AffineSpreading.ofRelative hF H V (W.affine_injective_over P hu hf c D hm)
    (fun T _ L k _ _ t b f => W.spreads_over P hu hf c D hm hw T L k t b f)
theorem divisorChart_smooth (hF : Presheaf.IsSheaf Scheme.zariskiTopology (PicardDescent.presheaf c)) :
    Smooth (W.divisorChart P hu hf c D hm hw hF).space.hom := W.parameter_smooth P hu hf
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart.AffineOpen
