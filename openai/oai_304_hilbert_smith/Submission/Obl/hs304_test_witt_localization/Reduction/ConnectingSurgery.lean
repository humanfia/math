-- Adapted from LOT tree oai_304_hilbert_smith, obligation o238, session x0851,
-- commit d8a80319012a12eaf8b3472bda8bc7309a5ba842, file Submission/Obl/hs304_localization_sublagrangian_reduction/ConnectingSurgery.lean.
-- Original same-tree source credits below are retained unchanged.
-- The surgery fixed-point argument is by this LOT tree o238, session x0928,
-- commit 7a75d89. Connecting transpose and neutral completion reuse the
-- same-tree neutral-lifting helpers, with their original attributions.
import Submission.Obl.hs304_localization_neutral_form_lift.ConnectingTranspose

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_test_witt_localization.Reduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_localization_neutral_form_lift

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] (D : Duality C)

/-- Dualizing the connecting map once more is governed by the exact
biduality square, independently of the other two arrows of the triangle. -/
theorem connectingTranspose_dualTriangle_mor₃ (hD : D.IsExact) (T : Triangle C) :
    connectingTranspose D (D.dualTriangle T).mor₃ =
      (D.eta T.obj₃).inv ≫ T.mor₃ := by
  change (D.dualTriangle (D.dualTriangle T)).mor₃ ≫
      (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).inv = _
  calc
    _ = (D.eta T.obj₃).inv ≫
        ((D.eta T.obj₃).hom ≫ (D.dualTriangle (D.dualTriangle T)).mor₃) ≫
          (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).inv := by simp
    _ = (D.eta T.obj₃).inv ≫
        (T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).hom) ≫
          (shiftFunctor C (1 : ℤ)).map (D.eta T.obj₁).inv := by rw [hD.2 T]
    _ = _ := by
      simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id]
      rw [(shiftFunctor C (1 : ℤ)).map_id, Category.comp_id]

/-- The third square of a symmetric triangle morphism makes the surgery
connecting map symmetric. Only the transpose identity on the endpoints is
needed; no assertion about an enhanced cone is used here. -/
theorem surgeryConnecting_fixed (hD : D.IsExact) (T : Triangle C)
    (s : T ⟶ D.dualTriangle T)
    (hs : s.hom₃ = (D.eta T.obj₃).hom ≫ D.map s.hom₁) :
    connectingTranspose D ((D.eta T.obj₃).inv ≫ T.mor₃ ≫
      (shiftFunctor C (1 : ℤ)).map s.hom₁) =
      (D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map s.hom₁ := by
  have hδ : (D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map s.hom₁ =
      D.map s.hom₁ ≫ (D.dualTriangle T).mor₃ := by
    calc
      _ = (D.eta T.obj₃).inv ≫ (s.hom₃ ≫ (D.dualTriangle T).mor₃) :=
        congrArg (fun f => (D.eta T.obj₃).inv ≫ f) s.comm₃
      _ = _ := by simp only [hs, Category.assoc, Iso.inv_hom_id_assoc]
  calc
    _ = connectingTranspose D (D.map s.hom₁ ≫ (D.dualTriangle T).mor₃) :=
      congrArg (connectingTranspose D) hδ
    _ = connectingTranspose D (D.dualTriangle T).mor₃ ≫
        (shiftFunctor C (1 : ℤ)).map s.hom₁ :=
      connectingTranspose_pre_dual D s.hom₁ (D.dualTriangle T).mor₃
    _ = _ := by rw [connectingTranspose_dualTriangle_mor₃ D hD, Category.assoc]

/-- The symmetric triangle morphism supplies an actual neutral completion
with lagrangian the dual of its third object and with the exact surgery
connecting map. -/
theorem exists_neutral_surgery [HasBinaryBiproducts C] [Linear ℚ C]
    (hD : D.IsExact) (T : Triangle C) (s : T ⟶ D.dualTriangle T)
    (hs : s.hom₃ = (D.eta T.obj₃).hom ≫ D.map s.hom₁) :
    ∃ (N : D.Form) (r : D.obj T.obj₃ ⟶ N.obj),
      N.lagrangianTriangle (D.obj T.obj₃) r
        ((D.eta T.obj₃).inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map s.hom₁)
          ∈ distTriang C ∧ N.IsNeutral := by
  obtain ⟨N, r, hN, hδ, hneutral⟩ := exists_neutral_of_connecting D hD _
    (surgeryConnecting_fixed D hD T s hs)
  exact ⟨N, r, hN, hneutral⟩

end Submission.Obl.hs304_test_witt_localization.Reduction
