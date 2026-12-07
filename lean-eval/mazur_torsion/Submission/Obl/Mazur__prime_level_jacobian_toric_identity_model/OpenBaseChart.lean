import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartCoverage
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.OpenBaseChart
open AlgebraicGeometry CategoryTheory Opposite
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {S B : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    (i : B ⟶ S) [IsOpenImmersion i] {Y : Over B}
    (r : ((Over.map i).op ⋙ F).RepresentableBy Y)
private def value : F.obj (op ((Over.map i).obj Y)) := r.homEquiv (𝟙 Y)
/-- A test mapping into the open base has exactly one map classifying each value. -/
private theorem bijective {Z : Scheme.{u}} (v : Z ⟶ B) :
    Function.Bijective (fun f : Over.mk (v ≫ i) ⟶ (Over.map i).obj Y ↦ F.map f.op (value i r)) := by
  let V := Over.mk v
  let restrict (f : Over.mk (v ≫ i) ⟶ (Over.map i).obj Y) : V ⟶ Y :=
    Over.homMk f.left ((cancel_mono i).mp ((Category.assoc ..).trans f.w))
  have eq (f : V ⟶ Y) : F.map ((Over.map i).map f).op (value i r) = r.homEquiv f := by
    change ((Over.map i).op ⋙ F).map f.op (r.homEquiv (𝟙 Y)) = r.homEquiv f
    rw [← r.homEquiv_comp, Category.comp_id]
  have recover (f : Over.mk (v ≫ i) ⟶ (Over.map i).obj Y) : (Over.map i).map (restrict f) = f :=
    Over.OverMorphism.ext rfl
  constructor
  · intro f g h
    have h' : r.homEquiv (restrict f) = r.homEquiv (restrict g) :=
      (eq (restrict f)).symm.trans (by rw [recover, ← eq, recover]; exact h)
    rw [← recover f, ← recover g, r.homEquiv.injective h']
  · intro a
    exact ⟨(Over.map i).map ((r.homEquiv (X := V)).symm a), (eq _).trans (r.homEquiv.apply_symm_apply _)⟩
private theorem on_open (T : Over S) (h : Set.range T.hom ⊆ Set.range i) :
    Function.Bijective (fun f : T ⟶ (Over.map i).obj Y ↦ F.map f.op (value i r)) := by
  let v := IsOpenImmersion.lift i T.hom h
  have e : v ≫ i = T.hom := IsOpenImmersion.lift_fac ..
  obtain ⟨Z,t,rfl⟩ := Over.mk_surjective T
  change v ≫ i = t at e
  let j : Over.mk (v ≫ i) ≅ Over.mk t := Over.isoMk (Iso.refl _) (by simpa using e.symm)
  have eq (f : Over.mk t ⟶ (Over.map i).obj Y) :
      F.map (j.hom ≫ f).op (value i r) = F.map j.hom.op (F.map f.op (value i r)) := by
    rw [op_comp, Functor.map_comp_apply]
  have h₀ := bijective i r v
  constructor
  · intro f g hfg
    exact (cancel_epi j.hom).mp (h₀.injective ((eq f).trans
      ((congrArg (fun z ↦ F.map j.hom.op z) hfg).trans (eq g).symm)))
  · intro a
    obtain ⟨g,hg⟩ := h₀.surjective (F.map j.hom.op a)
    change F.map g.op _ = _ at hg
    refine ⟨j.inv ≫ g, ?_⟩
    change F.map (j.inv ≫ g).op _ = a
    rw [op_comp, Functor.map_comp_apply, hg, ← Functor.map_comp_apply, ← op_comp,
      j.inv_hom_id, op_id, Functor.map_id_apply]
def chart : OpenChart F where
  space := (Over.map i).obj Y
  value := value i r
  injective T f g h := by
    have inc : Set.range T.hom ⊆ Set.range i := by
      rintro _ ⟨x,rfl⟩
      exact ⟨Y.hom (f.left x), congrArg (fun q : T.left ⟶ S ↦ q x) f.w⟩
    exact (on_open i r T inc).injective h
  locus {T} _ := T.hom ⁻¹ᵁ i.opensRange
  factors {T V} g a := by
    constructor
    · rintro ⟨f,_⟩ _ ⟨x,rfl⟩
      exact ⟨Y.hom (f.left x), congrArg (fun q : V.left ⟶ S ↦ q x) (f.w.trans g.w.symm)⟩
    · intro hg
      apply (on_open i r V _).surjective (F.map g.op a)
      rintro _ ⟨x,rfl⟩
      rw [← g.w]
      exact hg (Set.mem_range_self x)
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.OpenBaseChart
