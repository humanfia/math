-- Adapted from: here:o173
-- Native and semialgebraic category/presentation proofs developed by x0633.
import Submission.Lib.HS304SemialgebraicWitt.NativeFunctor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Lib.HS304SemialgebraicWitt

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

variable {C B : Type*} [Category* C] [Category* B]
  [Preadditive C] [Preadditive B] [HasShift C ℤ] [HasShift B ℤ]
  [HasZeroObject C] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated C] [Pretriangulated B]

/-- The native exactness condition is an isomorphism of full bidual triangles. -/
def nativeBidualTriangleIso (D : Duality C) (hD : D.IsExact) (S : Triangle C) :
    S ≅ D.dualTriangle (D.dualTriangle S) :=
  Triangle.isoMk _ _ (D.eta S.obj₁) (D.eta S.obj₂) (D.eta S.obj₃)
    (D.bidual.hom.naturality S.mor₁) (D.bidual.hom.naturality S.mor₂) (hD.2 S)

/-- Exact duality restricts through a full faithful exact duality functor.
Both distinguished triangles and the bidual connecting square are reflected. -/
theorem native_exact_of_full_faithful {D : Duality C} {E : Duality B}
    (F : ExactDualityFunctor D E) [F.functor.Full] [F.functor.Faithful]
    (hE : E.IsExact) : D.IsExact := by
  letI : F.functor.CommShift ℤ := F.commShift
  letI : F.functor.IsTriangulated := ⟨F.distinguished⟩
  letI : (categoricalDuality E).functor.CommShift ℤ := E.commShift
  constructor
  · intro S hS
    apply (F.functor.map_distinguished_iff _).mp
    exact isomorphic_distinguished _ (hE.1 _ (F.distinguished S hS)) _
      (nativeDualTriangleComparison F S)
  · intro S
    let c₁ := nativeDualTriangleComparison F S
    let c₂ := nativeDualTriangleComparison F (D.dualTriangle S)
    let k := nativeBidualTriangleIso E hE (F.functor.mapTriangle.obj S) ≪≫
      (categoricalDuality E).dualTriangleFunctor.mapIso c₁.op ≪≫ c₂.symm
    have hk₁ : k.hom.hom₁ = F.functor.map (D.eta S.obj₁).hom := by
      change (E.eta (F.functor.obj S.obj₁)).hom ≫ E.map c₁.hom.hom₃ ≫
        c₂.inv.hom₁ = _
      rw [(nativeDualTriangleComparison_components F S).2]
      rw [← Category.assoc, ← F.coherent S.obj₁]
      have hc : c₂.hom.hom₁ = (F.toDualityFunctor.compare (D.obj S.obj₁)).hom :=
        (nativeDualTriangleComparison_components F (D.dualTriangle S)).1
      rw [← hc]
      rw [Category.assoc, Iso.hom_inv_id_triangle_hom₁]
      exact Category.comp_id _
    have hk₃ : k.hom.hom₃ = F.functor.map (D.eta S.obj₃).hom := by
      change (E.eta (F.functor.obj S.obj₃)).hom ≫ E.map c₁.hom.hom₁ ≫
        c₂.inv.hom₃ = _
      rw [(nativeDualTriangleComparison_components F S).1]
      rw [← Category.assoc, ← F.coherent S.obj₃]
      have hc : c₂.hom.hom₃ = (F.toDualityFunctor.compare (D.obj S.obj₃)).hom :=
        (nativeDualTriangleComparison_components F (D.dualTriangle S)).2
      rw [← hc]
      rw [Category.assoc, Iso.hom_inv_id_triangle_hom₃]
      exact Category.comp_id _
    let s := F.functor.mapTriangle.preimageIso k
    have hs : F.functor.mapTriangle.map s.hom = k.hom := Functor.map_preimage _ _
    have hs₁ : s.hom.hom₁ = (D.eta S.obj₁).hom :=
      F.functor.map_injective ((congrArg TriangleMorphism.hom₁ hs).trans hk₁)
    have hs₃ : s.hom.hom₃ = (D.eta S.obj₃).hom :=
      F.functor.map_injective ((congrArg TriangleMorphism.hom₃ hs).trans hk₃)
    have hc := s.hom.comm₃
    rw [hs₁, hs₃] at hc
    exact hc

end
end Submission.Lib.HS304SemialgebraicWitt
