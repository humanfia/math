/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/ConeLowerRows.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.Cone

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type*} [Category* C] [Abelian C]
  {K L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- Lower E2 rows of a horizontal cone vanish if the positive lower
vertical homology groups vanish and the vertical H0 map is an isomorphism. -/
theorem homotopyCofiber_lower_e2_vanish (φ : K ⟶ L) (n : ℕ)
    (h₀ : ∀ s, IsIso (homologyMap (φ.f s) 0))
    (hK : ∀ s t, 0 < t → t < n → IsZero ((K.X s).homology t))
    (hL : ∀ s t, 0 < t → t < n → IsZero ((L.X s).homology t))
    (s t : ℕ) (ht : t < n) :
    IsZero ((((homologyFunctor C (ComplexShape.down ℕ) t).mapHomologicalComplex
      (ComplexShape.down ℕ)).obj (homotopyCofiber φ)).homology s) := by
  rcases t with _ | t
  · let V := homologyFunctor C (ComplexShape.down ℕ) 0
    let ψ := (V.mapHomologicalComplex (ComplexShape.down ℕ)).map φ
    haveI (j : ℕ) : IsIso (ψ.f j) := h₀ j
    haveI : IsIso ψ := HomologicalComplex.Hom.isIso_of_components ψ
    have hE : (homotopyCofiber ψ).ExactAt s :=
      homotopyCofiber_exactAt_of_isIso_homologyMap ψ
        (fun j => by
          change IsIso ((homologyFunctor C (ComplexShape.down ℕ) j).map ψ)
          infer_instance) s
    exact (hE.of_iso (homotopyCofiber.mapHomologicalComplexObjIso φ V).symm).isZero_homology
  · let V := homologyFunctor C (ComplexShape.down ℕ) (t + 1)
    let ψ := (V.mapHomologicalComplex (ComplexShape.down ℕ)).map φ
    have hX : IsZero ((homotopyCofiber ψ).X s) :=
      homotopyCofiber.isZero_X ψ s (hL s (t + 1) (Nat.succ_pos t) ht)
        (fun j _ => hK j (t + 1) (Nat.succ_pos t) ht)
    have hE : (homotopyCofiber ψ).ExactAt s := HomologicalComplex.ExactAt.of_isZero hX
    exact (hE.of_iso (homotopyCofiber.mapHomologicalComplexObjIso φ V).symm).isZero_homology

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
