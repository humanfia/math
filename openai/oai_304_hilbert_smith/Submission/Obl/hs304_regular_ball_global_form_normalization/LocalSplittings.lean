import Submission.Obl.hs304_regular_ball_global_form_normalization.CoefficientMaps

/-! Local splittings onto sheaves with finite constant frames. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

variable {X : TopCat.{0}}

/-- A stalk-surjective sheaf map onto a finite framed sheaf has a section
on every sufficiently small open neighbourhood. -/
theorem locally_split_epi_of_frame_on_subopens {F G : RealSheaf X} (p : F ⟶ G)
    (W : Opens X) (x : X) (hx : x ∈ W)
    (hp : Function.Surjective (stalkL p x))
    {ι : Type} [Fintype ι] (s : ι → G.presheaf.obj (op W)) (hs : IsFrame G W s) :
    ∃ (N : Opens X), x ∈ N ∧ N ≤ W ∧
      ∀ (Q : Opens X), Q ≤ N →
        ∃ t : (coefficientRestriction ℝ Q).obj G ⟶ (coefficientRestriction ℝ Q).obj F,
          t ≫ (coefficientRestriction ℝ Q).map p = 𝟙 _ := by
  obtain ⟨N, hNW, hxN, t, ht⟩ := finite_sections_lift_near p W x hx hp s
  refine ⟨N, hxN, hNW, ?_⟩
  intro Q hQN
  let b := localCoefficientMap F Q (fun i => resL F hQN (t i))
  let e := localCoefficientMap G Q (fun i => resL G (hQN.trans hNW) (s i))
  have he : IsIso e := localCoefficientMap_isIso_of_frame _ _ _ (hs.mono (hQN.trans hNW))
  have hQ (i : ι) : appL p Q (resL F hQN (t i)) =
      resL G (hQN.trans hNW) (s i) := by
    rw [appL_resL, ht]
    change (G.presheaf.map (homOfLE hNW).op ≫
      G.presheaf.map (homOfLE hQN).op).hom (s i) = _
    rw [← Functor.map_comp]
    rfl
  have hb : b ≫ (coefficientRestriction ℝ Q).map p = e := by
    rw [localCoefficientMap_comp]
    exact congrArg (localCoefficientMap G Q) (funext hQ)
  refine ⟨inv e ≫ b, ?_⟩
  rw [Category.assoc, hb, IsIso.inv_hom_id]

/-- A stalk-surjective sheaf map onto a finite framed sheaf has an actual
section on a neighbourhood of that point. -/
theorem locally_split_epi_of_frame {F G : RealSheaf X} (p : F ⟶ G)
    (W : Opens X) (x : X) (hx : x ∈ W)
    (hp : Function.Surjective (stalkL p x))
    {ι : Type} [Fintype ι] (s : ι → G.presheaf.obj (op W)) (hs : IsFrame G W s) :
    ∃ (N : Opens X), x ∈ N ∧ N ≤ W ∧
      ∃ t : (coefficientRestriction ℝ N).obj G ⟶ (coefficientRestriction ℝ N).obj F,
        t ≫ (coefficientRestriction ℝ N).map p = 𝟙 _ := by
  obtain ⟨N, hxN, hNW, hN⟩ := locally_split_epi_of_frame_on_subopens p W x hx hp s hs
  exact ⟨N, hxN, hNW, hN N le_rfl⟩

/-- A sheaf epimorphism onto a finite constant sheaf splits on every
sufficiently small open set near a specified point. -/
theorem locally_split_epi_to_constant_on_subopens (V : FGModuleCat.{0} ℝ)
    {F : RealSheaf X} (p : F ⟶ constSheaf V.obj) [Epi p] (x : X) :
    ∃ (N : Opens X), x ∈ N ∧ ∀ (Q : Opens X), Q ≤ N →
      ∃ t : (coefficientRestriction ℝ Q).obj (constSheaf V.obj) ⟶
          (coefficientRestriction ℝ Q).obj F,
        t ≫ (coefficientRestriction ℝ Q).map p = 𝟙 _ := by
  obtain ⟨ι, _, s, hs⟩ := isConstOn_constSheaf (Y := X) V.obj
  have hp : Function.Surjective (stalkL p x) :=
    (Submission.Lib.HS304SheafCharacters.moduleSheaf_epi_iff_surjective_stalks p).mp
      inferInstance x
  obtain ⟨N, hxN, _, hN⟩ :=
    locally_split_epi_of_frame_on_subopens p ⊤ x (memTop x) hp s hs
  exact ⟨N, hxN, hN⟩

/-- A sheaf epimorphism onto a finite constant sheaf splits near every point. -/
theorem locally_split_epi_to_constant (V : FGModuleCat.{0} ℝ)
    {F : RealSheaf X} (p : F ⟶ constSheaf V.obj) [Epi p] (x : X) :
    ∃ (N : Opens X), x ∈ N ∧
      ∃ t : (coefficientRestriction ℝ N).obj (constSheaf V.obj) ⟶
          (coefficientRestriction ℝ N).obj F,
        t ≫ (coefficientRestriction ℝ N).map p = 𝟙 _ := by
  obtain ⟨N, hxN, hN⟩ := locally_split_epi_to_constant_on_subopens V p x
  exact ⟨N, hxN, hN N le_rfl⟩

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
