import Submission.Obl.hs304_local_verdier_theory_exists.OpenBoundedness

/-! Exact open restriction preserves bounds on arbitrary cochain models. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- An exact additive coefficient functor preserves bounded cohomology
of arbitrary cochain complexes; no term bounds are needed. -/
theorem exactFunctor_model_bounded (I : CochainComplex C ℤ)
    (hI : DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj I)) :
    DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I)) := by
  let J : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj I
  have hex (r : ℤ) (h : I.ExactAt r) : J.ExactAt r := by
    rw [HomologicalComplex.exactAt_iff' _ (r - 1) r (r + 1) (by simp) (by simp)] at h ⊢
    exact h.map F
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hI
  have hIa : I.IsGE a := (DerivedCategory.isGE_Q_obj_iff I a).mp ha
  have hIb : I.IsLE b := (DerivedCategory.isLE_Q_obj_iff I b).mp hb
  have hJa : J.IsGE a := (CochainComplex.isGE_iff J a).mpr
    (fun r hr => hex r (I.exactAt_of_isGE a r hr))
  have hJb : J.IsLE b := (CochainComplex.isLE_iff J b).mpr
    (fun r hr => hex r (I.exactAt_of_isLE b r hr))
  exact ⟨⟨a, (DerivedCategory.isGE_Q_obj_iff J a).mpr hJa⟩,
    ⟨b, (DerivedCategory.isLE_Q_obj_iff J b).mpr hJb⟩⟩

end General

local instance openModelDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

local instance openModelAdditive {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).Additive :=
  openRestrictionAdditive i hi

local instance openModelExact {X U : TestSpace} (i : C(U.top, X.top))
    (hi : Topology.IsOpenEmbedding i) : (openSheafRestriction i hi).PreservesHomology :=
  Submission.Lib.HS304TestTopology.openRestriction_exact ℝ (TopCat.ofHom i) hi

/-- The SAME actual open-restriction model operation preserves bounded
cohomology without imposing a lower bound on the terms. -/
theorem openRestriction_model_bounded (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i)
    (I : CochainComplex (RealSheaf X.top) ℤ)
    (hI : DerivedCategory.TStructure.t.bounded (DerivedCategory.Q.obj I)) :
    DerivedCategory.TStructure.t.bounded
      (DerivedCategory.Q.obj
        (((openSheafRestriction i hi).mapHomologicalComplex (.up ℤ)).obj I)) :=
  exactFunctor_model_bounded (openSheafRestriction i hi) I hI

end
end Submission.Obl.hs304_local_verdier_theory_exists
