-- Adapted from this LOT tree, o239 `hs304_native_orbit_generator_isometry`,
-- session x0976, commit 82d0bd2c (branch x1000 at 207751e7),
-- Submission/Obl/hs304_native_orbit_generator_isometry/DerivedSquarePasting.lean.
-- Only the namespace was renamed into this obligation's namespace.
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedCompositionNaturality
import Submission.Obl.hs304_orbit_generator_eq_punctured_deck.DerivedCompositionCoherence

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Submission.Obl.hs304_orbit_generator_eq_punctured_deck

open CategoryTheory
open Submission.Lib.HS304DerivedSheaves
open scoped Submission.Lib.HS304DerivedSheaves

noncomputable section

private theorem comparisonSquareRatio {Q : Type*} [Category* Q]
    {A B C D : Q} (a : A ≅ B) (b : B ≅ D) (c : A ≅ C) (d : C ≅ D)
    (h : a ≪≫ b = c ≪≫ d) : a.symm ≪≫ c = b ≪≫ d.symm := by
  have hh := congrArg (fun z => a.symm ≪≫ z ≪≫ d.symm) h
  simpa only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.self_symm_id,
    Iso.trans_refl] using hh.symm

variable {A B C A' B' C' : Type*}
    [Category* A] [Category* B] [Category* C]
    [Category* A'] [Category* B'] [Category* C']
    [Abelian A] [Abelian B] [Abelian C]
    [Abelian A'] [Abelian B'] [Abelian C']
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    [HasDerivedCategory A'] [HasDerivedCategory B'] [HasDerivedCategory C']
    [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
    [EnoughInjectives A'] [EnoughInjectives B']

/-- The actual derived comparison of an ordinary invertible square, using
the prescribed derived composition isomorphisms on both sides. -/
def deriveSquareIso (F : A ⥤ B) (G : A' ⥤ B') (I : A ⥤ A') (K : B ⥤ B')
    [F.Additive] [G.Additive] [I.Additive] [K.Additive]
    [F.PreservesInjectiveObjects] [I.PreservesInjectiveObjects]
    (e : F ⋙ K ≅ I ⋙ G) :
    F.rightDerivedFunctorPlus ⋙ K.rightDerivedFunctorPlus ≅
      I.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  (derivedCompositionIso F K).symm ≪≫ derivedPlusNatIso e ≪≫ derivedCompositionIso I G

omit [EnoughInjectives B'] in
private theorem derivedPlusNatIso_trans {F G H : A ⥤ B'}
    [F.Additive] [G.Additive] [H.Additive] (e : F ≅ G) (d : G ≅ H) :
    derivedPlusNatIso (e ≪≫ d) = derivedPlusNatIso e ≪≫ derivedPlusNatIso d := by
  apply Iso.ext
  exact NatTrans.rightDerivedFunctorPlus_comp e.hom d.hom

private theorem derivedCompositionIso_assoc_iso
    (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ C')
    [F.Additive] [G.Additive] [H.Additive]
    [F.PreservesInjectiveObjects] [G.PreservesInjectiveObjects] :
    derivedCompositionIso (F ⋙ G) H ≪≫
        Functor.isoWhiskerRight (derivedCompositionIso F G) H.rightDerivedFunctorPlus =
      derivedCompositionIso F (G ⋙ H) ≪≫
        Functor.isoWhiskerLeft F.rightDerivedFunctorPlus (derivedCompositionIso G H) := by
  apply Iso.ext
  apply NatTrans.ext
  funext V
  simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id] using
    congrArg (fun z => z.app V) (derivedCompositionIso_assoc F G H)

/-- Deriving an ordinary square respects horizontal pasting, including the
canonical composition comparisons on the two outside horizontal maps. -/
theorem deriveSquareIso_pasting
    (F : A ⥤ B) (H : B ⥤ C) (F' : A' ⥤ B') (H' : B' ⥤ C')
    (I : A ⥤ A') (K : B ⥤ B') (L : C ⥤ C')
    [F.Additive] [H.Additive] [F'.Additive] [H'.Additive]
    [I.Additive] [K.Additive] [L.Additive]
    [F.PreservesInjectiveObjects] [H.PreservesInjectiveObjects]
    [F'.PreservesInjectiveObjects] [I.PreservesInjectiveObjects]
    [K.PreservesInjectiveObjects]
    (e : F ⋙ K ≅ I ⋙ F') (d : H ⋙ L ≅ K ⋙ H') :
    deriveSquareIso (F ⋙ H) (F' ⋙ H') I L
        (Functor.isoWhiskerLeft F d ≪≫ Functor.isoWhiskerRight e H') =
      Functor.isoWhiskerRight (derivedCompositionIso F H) L.rightDerivedFunctorPlus ≪≫
        Functor.isoWhiskerLeft F.rightDerivedFunctorPlus (deriveSquareIso H H' K L d) ≪≫
        Functor.isoWhiskerRight (deriveSquareIso F F' I K e) H'.rightDerivedFunctorPlus ≪≫
        Functor.isoWhiskerLeft I.rightDerivedFunctorPlus (derivedCompositionIso F' H').symm := by
  have hn₂ :
      derivedCompositionIso F (H ⋙ L) ≪≫
          Functor.isoWhiskerLeft F.rightDerivedFunctorPlus (derivedPlusNatIso d) =
        derivedPlusNatIso (Functor.isoWhiskerLeft F d) ≪≫
          derivedCompositionIso F (K ⋙ H') := by
    apply Iso.ext
    exact derivedCompositionIso_naturality_right F d.hom
  have hn₁ :
      derivedCompositionIso (F ⋙ K) H' ≪≫
          Functor.isoWhiskerRight (derivedPlusNatIso e) H'.rightDerivedFunctorPlus =
        derivedPlusNatIso (Functor.isoWhiskerRight e H') ≪≫
          derivedCompositionIso (I ⋙ F') H' := by
    apply Iso.ext
    exact derivedCompositionIso_naturality_left H' e.hom
  have he₂ : derivedPlusNatIso (Functor.isoWhiskerLeft F d) =
      derivedCompositionIso F (H ⋙ L) ≪≫
        Functor.isoWhiskerLeft F.rightDerivedFunctorPlus (derivedPlusNatIso d) ≪≫
          (derivedCompositionIso F (K ⋙ H')).symm := by
    have hh := congrArg (fun z => z ≪≫ (derivedCompositionIso F (K ⋙ H')).symm) hn₂
    simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using hh.symm
  have he₁ : derivedPlusNatIso (Functor.isoWhiskerRight e H') =
      derivedCompositionIso (F ⋙ K) H' ≪≫
        Functor.isoWhiskerRight (derivedPlusNatIso e) H'.rightDerivedFunctorPlus ≪≫
          (derivedCompositionIso (I ⋙ F') H').symm := by
    have hh := congrArg (fun z => z ≪≫ (derivedCompositionIso (I ⋙ F') H').symm) hn₁
    simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using hh.symm
  have ha₁ := comparisonSquareRatio _ _ _ _ (derivedCompositionIso_assoc_iso F H L)
  have ha₂ := comparisonSquareRatio _ _ _ _ (derivedCompositionIso_assoc_iso F K H').symm
  have ha₃ := comparisonSquareRatio _ _ _ _ (derivedCompositionIso_assoc_iso I F' H')
  dsimp only [deriveSquareIso]
  rw [derivedPlusNatIso_trans, he₂, he₁]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (derivedCompositionIso (F ⋙ H) L).symm
    (derivedCompositionIso F (H ⋙ L)), ha₁]
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc (derivedCompositionIso F (K ⋙ H')).symm
    (derivedCompositionIso (F ⋙ K) H'), ha₂]
  simp only [Iso.trans_assoc]
  rw [ha₃]
  simp only [Functor.isoWhiskerLeft_trans, Functor.isoWhiskerRight_trans,
    Functor.isoWhiskerLeft_symm, Functor.isoWhiskerRight_symm, Iso.trans_assoc]

end
end Submission.Obl.hs304_orbit_generator_eq_punctured_deck
