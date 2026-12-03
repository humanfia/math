import Submission.Obl.hs304_local_verdier_theory_exists.Descent

/-! Opposite precomposition inherits full faithfulness by reversing natural transformations. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory
noncomputable section
variable {C B A : Type*} [Category* C] [Category* B] [Category* A]

def fullyFaithfulPrecompositionOp (L : C ⥤ B)
    (h : ((Functor.whiskeringLeft C B Aᵒᵖ).obj L).FullyFaithful) :
    ((Functor.whiskeringLeft Cᵒᵖ Bᵒᵖ A).obj L.op).FullyFaithful where
  preimage {F G} a := NatTrans.leftOp
    (h.preimage (X := G.rightOp) (Y := F.rightOp) (NatTrans.rightOp a))
  map_preimage {F G} a := by
    ext X
    exact congrArg Quiver.Hom.unop (congr_app (h.map_preimage (X := G.rightOp) (Y := F.rightOp) (NatTrans.rightOp a)) X.unop)
  preimage_map {F G} a := by
    ext X
    exact congrArg Quiver.Hom.unop (congr_app (h.preimage_map (X := G.rightOp) (Y := F.rightOp) (NatTrans.rightOp a)) X.unop)

end
end Submission.Obl.hs304_local_verdier_theory_exists
