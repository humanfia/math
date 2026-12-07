-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/HomogeneousLineDiagram.lean.
-- Original source attributions are retained below.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.LineIsomorphism
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Sets.Opens

/-! Compact generation and homogeneous transport force restriction maps between lines to be invertible. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

variable {X : TopCat.{0}}

/-- A reindexing equivalence of a diagram gives the required invertible
transport square between two opens carried to one another. -/
theorem diagram_move_of_reindexing_iso (F : Opens X ⥤ ModuleCat.{0} ℝ)
    (T : Opens X ⥤ Opens X) (hTop : T.obj ⊤ = ⊤) (e : T ⋙ F ≅ F)
    {U V : Opens X} (hV : T.obj V = U) :
    ∃ a : F.obj U ≅ F.obj V, ∃ b : F.obj ⊤ ≅ F.obj ⊤,
      a.hom ≫ F.map (homOfLE (show V ≤ ⊤ from le_top)) =
        F.map (homOfLE (show U ≤ ⊤ from le_top)) ≫ b.hom := by
  let a := F.mapIso (eqToIso hV.symm) ≪≫ e.app V
  let b := F.mapIso (eqToIso hTop.symm) ≪≫ e.app ⊤
  refine ⟨a, b, ?_⟩
  have hm : eqToHom hV.symm ≫ T.map (homOfLE (show V ≤ ⊤ from le_top)) =
      homOfLE (show U ≤ ⊤ from le_top) ≫ eqToHom hTop.symm := Subsingleton.elim _ _
  change (F.map (eqToHom hV.symm) ≫ e.hom.app V) ≫ F.map (homOfLE (show V ≤ ⊤ from le_top)) =
    F.map (homOfLE (show U ≤ ⊤ from le_top)) ≫ (F.map (eqToHom hTop.symm) ≫ e.hom.app ⊤)
  rw [Category.assoc, ← e.hom.naturality, Functor.comp_map, ← Category.assoc, ← F.map_comp, hm,
    F.map_comp, Category.assoc]

/-- A formal criterion for the top cohomology diagram: every class on the
whole space comes from a basis open, all values are real lines, and basis
to-whole maps are transported by invertible squares between any two basis opens. -/
theorem homogeneousLineDiagram_to_top_isIso
    (F : Opens X ⥤ ModuleCat.{0} ℝ) (P : Opens X → Prop)
    (eTop : F.obj ⊤ ≅ ModuleCat.of ℝ ℝ)
    (eP : ∀ U : Opens X, P U → (F.obj U ≅ ModuleCat.of ℝ ℝ))
    (hGen : ∀ c : F.obj ⊤, ∃ U : Opens X, P U ∧ ∃ b : F.obj U,
      F.map (homOfLE (show U ≤ ⊤ from le_top)) b = c)
    (hMove : ∀ U V : Opens X, P U → P V →
      ∃ a : F.obj U ≅ F.obj V, ∃ b : F.obj ⊤ ≅ F.obj ⊤,
        a.hom ≫ F.map (homOfLE (show V ≤ ⊤ from le_top)) =
          F.map (homOfLE (show U ≤ ⊤ from le_top)) ≫ b.hom)
    (U : Opens X) (hU : P U) : IsIso (F.map (homOfLE (show U ≤ ⊤ from le_top))) := by
  have hc : eTop.inv (1 : ℝ) ≠ 0 := by
    intro h
    have he : eTop.inv (1 : ℝ) = eTop.inv 0 := h.trans (map_zero eTop.inv.hom).symm
    exact one_ne_zero (eTop.symm.toLinearEquiv.injective he)
  obtain ⟨V, hV, c, hcV⟩ := hGen (eTop.inv 1)
  have hVne : F.map (homOfLE (show V ≤ ⊤ from le_top)) ≠ 0 := by
    intro h
    apply hc
    rw [h] at hcV
    exact hcV.symm
  obtain ⟨a, b, hab⟩ := hMove V U hV hU
  have hUne : F.map (homOfLE (show U ≤ ⊤ from le_top)) ≠ 0 := by
    intro h
    apply hVne
    apply (cancel_mono b.hom).mp
    rw [h, comp_zero] at hab
    rw [zero_comp]
    exact hab.symm
  exact moduleLine_isIso_of_ne_zero (eP U hU) eTop _ hUne

/-- Once every basis-to-whole map is invertible, every inclusion between
basis opens is invertible by functoriality. -/
theorem homogeneousLineDiagram_map_isIso
    (F : Opens X ⥤ ModuleCat.{0} ℝ) (P : Opens X → Prop)
    (hTop : ∀ U : Opens X, P U → IsIso (F.map (homOfLE (show U ≤ ⊤ from le_top))))
    {U V : Opens X} (hUV : U ≤ V) (hU : P U) (hV : P V) :
    IsIso (F.map (homOfLE hUV)) := by
  letI := hTop U hU
  letI := hTop V hV
  have hcomp : F.map (homOfLE hUV) ≫ F.map (homOfLE (show V ≤ ⊤ from le_top)) =
      F.map (homOfLE (show U ≤ ⊤ from le_top)) := by
    rw [← F.map_comp]
    rfl
  haveI : IsIso (F.map (homOfLE hUV) ≫ F.map (homOfLE (show V ≤ ⊤ from le_top))) := by
    rw [hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.map (homOfLE (show V ≤ ⊤ from le_top)))

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
