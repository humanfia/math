-- Adapted from: here:o200
-- Finite coefficient and reflection helpers developed by x0769.
import Submission.Lib.HS304SemialgebraicWitt

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304FiniteCoefficientForms

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Duality C} {A : D.Form}

/-- Transport a lagrangian along an isomorphism of its object, keeping the
full distinguished triangle and its connecting self-duality square. -/
def reindexLagrangian (L : A.Lagrangian) {M : C} (e : M ≅ L.obj) : A.Lagrangian := by
  letI := D.commShift
  let i := e.hom ≫ L.inclusion
  let δ := D.map e.inv ≫ L.connecting ≫ (shiftFunctor C (1 : ℤ)).map e.inv
  let S := A.lagrangianTriangle M i δ
  let S₀ := A.lagrangianTriangle L.obj L.inclusion L.connecting
  let t : S ≅ S₀ := Triangle.isoMk _ _ e (Iso.refl _) (D.functor.mapIso e.symm.op) (by
      change (e.hom ≫ L.inclusion) ≫ 𝟙 _ = e.hom ≫ L.inclusion
      exact Category.comp_id _) (by
      change (A.pairing.hom ≫ D.map (e.hom ≫ L.inclusion)) ≫ D.map e.inv =
        𝟙 _ ≫ (A.pairing.hom ≫ D.map L.inclusion)
      rw [Duality.map_comp, Category.id_comp, Category.assoc, Category.assoc,
        ← Duality.map_comp, Iso.inv_hom_id, Duality.map_id, Category.comp_id]) (by
      change (D.map e.inv ≫ L.connecting ≫ (shiftFunctor C (1 : ℤ)).map e.inv) ≫
        (shiftFunctor C (1 : ℤ)).map e.hom = D.map e.inv ≫ L.connecting
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id])
  refine
    { obj := M
      inclusion := i
      connecting := δ
      distinguished := isomorphic_distinguished _ L.distinguished _ t
      selfdual := ?_ }
  letI : (Submission.Lib.HS304SemialgebraicWitt.categoricalDuality D).functor.CommShift ℤ :=
    D.commShift
  let s := (Submission.Lib.HS304SemialgebraicWitt.categoricalLagrangian A L).selfdualIso
  let k := t.hom ≫ s.hom ≫
    (Submission.Lib.HS304SemialgebraicWitt.categoricalDuality D).dualTriangleFunctor.map t.hom.op
  have hk₁ : k.hom₁ = (D.eta M).hom := by
    change e.hom ≫ (D.eta L.obj).hom ≫ D.map (D.map e.inv) = (D.eta M).hom
    have he : e.hom ≫ (D.eta L.obj).hom =
        (D.eta M).hom ≫ D.map (D.map e.hom) := D.bidual.hom.naturality e.hom
    rw [← Category.assoc, he, Category.assoc,
      ← Duality.map_comp, ← Duality.map_comp, Iso.hom_inv_id,
      Duality.map_id, Duality.map_id, Category.comp_id]
  have hk₃ : k.hom₃ = 𝟙 _ := by
    change D.map e.inv ≫ 𝟙 _ ≫ D.map e.hom = 𝟙 _
    rw [Category.id_comp, ← Duality.map_comp, Iso.hom_inv_id, Duality.map_id]
  have hk := k.comm₃
  rw [hk₁, hk₃, Category.id_comp] at hk
  exact hk

end
end Submission.Lib.HS304FiniteCoefficientForms
