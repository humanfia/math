-- Adapted from this LOT tree, o168, session x0894, commit
-- 53c63a566d0223a1d46dc30d44fe7edb6d4e2282,
-- Submission/Obl/hs304_normalized_reflexive_verdier/Contravariant/LeftOpShift.lean.
-- Original source credits are retained below.
import Mathlib.CategoryTheory.Triangulated.Opposite.OpOp

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Contravariant

open CategoryTheory Functor
open CategoryTheory.Pretriangulated.Opposite

noncomputable section

variable {C B : Type*} [Category* C] [Category* B]
    [HasShift C ℤ] [HasShift B ℤ]

/-- The left-opposite functor has the native negative opposite shifts. -/
scoped instance leftOpCommShift (F : C ⥤ Bᵒᵖ) [F.CommShift ℤ] : F.leftOp.CommShift ℤ := by
  change (F.op ⋙ unopUnop B).CommShift ℤ
  infer_instance

/-- Native left opposites preserve the shift equation of a natural map. -/
scoped instance leftOpNatTransCommShift {F G : C ⥤ Bᵒᵖ}
    [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G) [NatTrans.CommShift τ ℤ] :
    NatTrans.CommShift τ.leftOp ℤ := by
  change NatTrans.CommShift (whiskerRight (NatTrans.op τ) (unopUnop B)) ℤ
  infer_instance

/-- Take left opposites of a natural comparison without changing its components. -/
def leftOpNatIso {F G : C ⥤ Bᵒᵖ} (e : F ≅ G) : G.leftOp ≅ F.leftOp :=
  isoWhiskerRight (NatIso.op e) (unopUnop B)

scoped instance leftOpNatIso_commShift {F G : C ⥤ Bᵒᵖ}
    [F.CommShift ℤ] [G.CommShift ℤ] (e : F ≅ G) [NatTrans.CommShift e.hom ℤ] :
    NatTrans.CommShift (leftOpNatIso e).hom ℤ := by
  change NatTrans.CommShift (whiskerRight (NatTrans.op e.hom) (unopUnop B)) ℤ
  infer_instance

end

end Submission.Obl.hs304_local_verdier_theory_exists.Contravariant
