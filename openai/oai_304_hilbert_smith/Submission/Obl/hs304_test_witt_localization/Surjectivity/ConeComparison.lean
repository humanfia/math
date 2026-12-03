-- Adapted from LOT tree oai_304_hilbert_smith, obligation o186, session x0833,
-- commit 2472c500ea975cb0266bc9337ad6bba51ccd2b4d, file Submission/Obl/hs304_contractible_open_witt_surjectivity/ConeComparison.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_test_witt_localization.Surjectivity.ReverseCone
import Submission.Lib.HS304TranslatedDuality.SymmetricCone

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

namespace Submission.Obl.hs304_test_witt_localization.Surjectivity

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open Submission.Lib.HS304TranslatedDuality

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]

/-- View the neighboring pairing on a shifted cone as the comparison
from the shifted first object to its original dual. -/
noncomputable def neighborConeComparisonIso (D : Duality C) (hD : D.IsExact)
    {N : C} (b : N⟦(1 : ℤ)⟧ ≅ (neighborDuality D hD).obj (N⟦(1 : ℤ)⟧)) :
    N⟦(1 : ℤ)⟧ ≅ D.obj N :=
  b ≪≫ ((dualConnectingIso D).app (op N)).symm

/-- The symmetry of the neighboring form gives the first cone-duality square. -/
theorem neighborConeComparison_square (D : Duality C) (hD : D.IsExact)
    {N X : C} (n : N ⟶ X) (v : D.obj X ⟶ N⟦(1 : ℤ)⟧)
    (b : N⟦(1 : ℤ)⟧ ≅ (neighborDuality D hD).obj (N⟦(1 : ℤ)⟧))
    (hb : b.hom = ((neighborDuality D hD).eta (N⟦(1 : ℤ)⟧)).hom ≫
      (neighborDuality D hD).map b.hom)
    (hv : b.hom ≫ (neighborDuality D hD).map v =
      -(shiftFunctor C (1 : ℤ)).map n ≫ (shiftFunctor C (1 : ℤ)).map (D.eta X).hom) :
    v ≫ (neighborConeComparisonIso D hD b).hom = D.map n := by
  let E := neighborDuality D hD
  let κ := dualConnectingIso D
  have hleft : v ≫ b.hom = (E.eta (D.obj X)).hom ≫
      E.map (-(shiftFunctor C (1 : ℤ)).map n ≫
        (shiftFunctor C (1 : ℤ)).map (D.eta X).hom) := by
    have h := (parentDuality E).transpose_left_square v _ b.hom hv
    change v ≫ ((E.eta (N⟦(1 : ℤ)⟧)).hom ≫ E.map b.hom) = _ at h
    rw [← hb] at h
    exact h
  rw [neighbor_eta_hom, neighbor_map] at hleft
  simp only [D.map_comp, Dual.map_neg', Functor.map_neg, Functor.map_comp,
    Preadditive.neg_comp, Preadditive.comp_neg, neg_neg] at hleft
  have hη := κ.hom.naturality (D.eta X).hom.op
  change D.map (D.eta X).hom ≫ κ.hom.app (op X) = κ.hom.app (op (D.obj (D.obj X))) ≫
    (shiftFunctor C (1 : ℤ)).map (D.map ((shiftFunctor C (1 : ℤ)).map (D.eta X).hom)) at hη
  have hcore : v ≫ b.hom = D.map n ≫ κ.hom.app (op N) := by
    calc
      _ = (D.eta (D.obj X)).hom ≫
          (κ.hom.app (op (D.obj (D.obj X))) ≫
            (shiftFunctor C (1 : ℤ)).map (D.map ((shiftFunctor C (1 : ℤ)).map (D.eta X).hom))) ≫
          (shiftFunctor C (1 : ℤ)).map (D.map ((shiftFunctor C (1 : ℤ)).map n)) := by
        simpa only [E, κ, Category.assoc] using hleft
      _ = (D.eta (D.obj X)).hom ≫
          (D.map (D.eta X).hom ≫ κ.hom.app (op X)) ≫
          (shiftFunctor C (1 : ℤ)).map (D.map ((shiftFunctor C (1 : ℤ)).map n)) := by
        rw [← hη]
      _ = κ.hom.app (op X) ≫
          (shiftFunctor C (1 : ℤ)).map (D.map ((shiftFunctor C (1 : ℤ)).map n)) := by
        have hc : (D.eta (D.obj X)).hom ≫ D.map (D.eta X).hom = 𝟙 (D.obj X) :=
          D.coherence X
        simpa only [Category.assoc, Category.id_comp] using congrArg
          (fun z => z ≫ κ.hom.app (op X) ≫
            (shiftFunctor C (1 : ℤ)).map (D.map ((shiftFunctor C (1 : ℤ)).map n))) hc
      _ = _ := (κ.hom.naturality n.op).symm
  calc
    _ = (v ≫ b.hom) ≫ ((dualConnectingIso D).app (op N)).inv := by
      simp only [neighborConeComparisonIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    _ = (D.map n ≫ κ.hom.app (op N)) ≫ (κ.app (op N)).inv := by rw [hcore]
    _ = _ := by
      change (D.map n ≫ (κ.app (op N)).hom) ≫ (κ.app (op N)).inv = D.map n
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The neighboring right square is the full connecting square required
by the original-duality doubled-gluing construction. -/
theorem neighborConeComparison_connecting (D : Duality C) (hD : D.IsExact)
    {N X : C} (n : N ⟶ X) (p : X ⟶ D.obj X) (v : D.obj X ⟶ N⟦(1 : ℤ)⟧)
    (b : N⟦(1 : ℤ)⟧ ≅ (neighborDuality D hD).obj (N⟦(1 : ℤ)⟧))
    (hv : b.hom ≫ (neighborDuality D hD).map v =
      -(shiftFunctor C (1 : ℤ)).map n ≫ (shiftFunctor C (1 : ℤ)).map (D.eta X).hom) :
    -(shiftFunctor C (1 : ℤ)).map n ≫ (shiftFunctor C (1 : ℤ)).map (D.eta X).hom =
      (neighborConeComparisonIso D hD b).hom ≫ (D.dualTriangle (Triangle.mk n p v)).mor₃ := by
  rw [dualTriangle_mor₃]
  change _ = (b.hom ≫ ((dualConnectingIso D).app (op N)).inv) ≫
    (((dualConnectingIso D).app (op N)).hom ≫
      (shiftFunctor C (1 : ℤ)).map (D.map v))
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [neighbor_map] using hv.symm


/-- A neighboring lagrangian gives a second original-degree symmetric
morphism with the same cone comparison, as required by doubled gluing. -/
theorem repaired_cone_of_neighbor_lagrangian (D : Duality C) (hD : D.IsExact)
    {N : C} (b : N⟦(1 : ℤ)⟧ ≅ (neighborDuality D hD).obj (N⟦(1 : ℤ)⟧))
    (hb : b.hom = ((neighborDuality D hD).eta (N⟦(1 : ℤ)⟧)).hom ≫
      (neighborDuality D hD).map b.hom)
    (L : (⟨N⟦(1 : ℤ)⟧, b, hb⟩ : (neighborDuality D hD).Form).Lagrangian) :
    ∃ (n : N ⟶ D.obj L.obj) (p : D.obj L.obj ⟶ D.obj (D.obj L.obj)),
      p = (D.eta (D.obj L.obj)).hom ≫ D.map p ∧
      Triangle.mk n p ((D.eta L.obj).inv ≫ L.inclusion) ∈ distTriang C ∧
      ((D.eta L.obj).inv ≫ L.inclusion) ≫ (neighborConeComparisonIso D hD b).hom =
        D.map n := by
  let B : (neighborDuality D hD).Form := ⟨N⟦(1 : ℤ)⟧, b, hb⟩
  obtain ⟨p, hp, hT, hv⟩ := symmetric_morphism_of_neighbor_lagrangian D hD B L
  let w : N⟦(1 : ℤ)⟧ ⟶ (D.obj L.obj)⟦(1 : ℤ)⟧ :=
    b.hom ≫ (neighborDuality D hD).map L.inclusion
  let n : N ⟶ D.obj L.obj := -(shiftFunctor C (1 : ℤ)).preimage w
  have hn : -(shiftFunctor C (1 : ℤ)).map n = w := by
    simp only [n, Functor.map_neg, neg_neg, Functor.map_preimage]
  refine ⟨n, p, hp, ?_, ?_⟩
  · apply (Pretriangulated.rotate_distinguished_triangle _).mpr
    change Triangle.mk p ((D.eta L.obj).inv ≫ L.inclusion)
      (-((shiftFunctor C (1 : ℤ)).map n)) ∈ distTriang C
    rw [hn]
    exact hT
  · apply neighborConeComparison_square D hD n ((D.eta L.obj).inv ≫ L.inclusion) b hb
    have hv₀ : b.hom ≫ (neighborDuality D hD).map ((D.eta L.obj).inv ≫ L.inclusion) =
        w ≫ (shiftFunctor C (1 : ℤ)).map (D.eta (D.obj L.obj)).hom := hv
    have hfinal := hv₀.trans (congrArg
      (fun z => z ≫ (shiftFunctor C (1 : ℤ)).map (D.eta (D.obj L.obj)).hom) hn.symm)
    simpa only [Preadditive.neg_comp] using hfinal

end Submission.Obl.hs304_test_witt_localization.Surjectivity
