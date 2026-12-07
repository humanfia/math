import Submission.P2M.Context_aa3a7de997994067a6e9d0eeaffb3be1
import Submission.Theorems.Thm_Geometry_Equichordal_isCoveringMapOn_pullback
import Submission.Theorems.Thm_Geometry_Equichordal_affine_root_cover_homeomorph
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Tactic
                                                                 
                                                                     
                                           
                     

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_29abcc9bdc6b46d08afd808f13438395.solution (b : ℂ) :
    IsCoveringMapOn (fun w : affineCartesianSet b => w.val.1)
      {p | affineDiscriminant b p ≠ 0} := by
  have hc : Continuous (affineDiscriminant b) := by
    unfold affineDiscriminant
    fun_prop
  have hroot : IsCoveringMapOn (fun z : affineRootSet b => z.val.1)
      {p | affineDiscriminant b p ≠ 0} :=
    isCoveringMapOn_pullback (fun r : ℂ => r ^ 2) (affineDiscriminant b) hc
      {0}ᶜ (isCoveringMapOn_npow 2 (by norm_num))
  obtain ⟨_, _, e, he, _⟩ := affine_root_cover_homeomorph b
  have hcov : IsCoveringMap
      ({p | affineDiscriminant b p ≠ 0}.restrictPreimage
        (fun w : affineCartesianSet b => w.val.1)) := by
    have hcomp := hroot.isCoveringMap_restrictPreimage.comp_homeomorph e
    have heq : ({p | affineDiscriminant b p ≠ 0}.restrictPreimage
        (fun w : affineCartesianSet b => w.val.1)) =
        ({p | affineDiscriminant b p ≠ 0}.restrictPreimage
        (fun z : affineRootSet b => z.val.1)) ∘ e := by
      funext w
      apply Subtype.ext
      exact (congrArg Prod.fst (he w)).symm
    rw [heq]
    exact hcomp
  apply IsCoveringMapOn.of_isCoveringMap_restrictPreimage _ _ _ hcov
  · exact isOpen_ne.preimage hc
  · exact (isOpen_ne.preimage hc).preimage (continuous_fst.comp continuous_subtype_val)

