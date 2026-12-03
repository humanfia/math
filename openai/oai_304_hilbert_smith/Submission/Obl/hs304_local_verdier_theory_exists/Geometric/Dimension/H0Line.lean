-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/H0Line.lean.
-- Original source attributions are retained below.
-- Reused from this LOT obligation o164, session x0609, commit f431ab1,
-- Submission/Obl/hs304_compact_source_duality/Dimension/H0Line.lean.
import Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension.GlobalSections

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

noncomputable section

def locallyConstantEvalLinearEquiv {T : Type} [TopologicalSpace T]
    [PreconnectedSpace T] (t : T) : LocallyConstant T ℝ ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective (LocallyConstant.evalₗ ℝ t) (by
    constructor
    · intro f g h
      ext x
      exact (IsLocallyConstant.apply_eq_of_preconnectedSpace f.isLocallyConstant x t).trans
        (h.trans (IsLocallyConstant.apply_eq_of_preconnectedSpace g.isLocallyConstant x t).symm)
    · intro r
      exact ⟨LocallyConstant.const T r, rfl⟩)

variable {X : TopCat.{0}} [CompactSpace X] [T2Space X]

/-- The canonical degree-zero derived unit identifies actual global sections
with actual H^0. -/
def H0GlobalSectionLinearEquiv (G : RealSheaf X) :
    G.obj.obj (op ⊤) ≃ₗ[ℝ] (H 0 X).obj G :=
  LinearEquiv.ofBijective ((ε G).hom.comp (secPt G))
    ((ε_bijective G).comp (secPt_bijective G))

/-- The actual degree-zero cohomology line of a nonempty preconnected subset,
normalized by evaluation of global constant functions. -/
def H0PreconnectedLine {W : Set X} (hW : IsPreconnected W) (w : W) :
    (H 0 X).obj (L W) ≃ₗ[ℝ] ℝ := by
  letI : PreconnectedSpace (Pre W ⊤) := preconnected_pre_top hW
  let e : LocallyConstant (Pre W ⊤) ℝ ≃ₗ[ℝ] ℝ :=
    locallyConstantEvalLinearEquiv (⟨w, trivial⟩ : Pre W ⊤)
  exact (H0GlobalSectionLinearEquiv (L W)).symm.trans
    e

theorem H0PreconnectedLine_apply {W : Set X} (hW : IsPreconnected W) (w : W)
    (s : sec (L W) ⊤) :
    H0PreconnectedLine hW w (ε (L W) (secPt (L W) s)) = lc s ⟨w, trivial⟩ := by
  letI : PreconnectedSpace (Pre W ⊤) := preconnected_pre_top hW
  change locallyConstantEvalLinearEquiv (⟨w, trivial⟩ : Pre W ⊤)
    ((H0GlobalSectionLinearEquiv (L W)).symm ((H0GlobalSectionLinearEquiv (L W)) s)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem H0PreconnectedLine_restriction {W W' : Set X} (h : W' ⊆ W)
    (hW : IsPreconnected W) (hW' : IsPreconnected W') (w : W')
    (c : (H 0 X).obj (L W)) :
    H0PreconnectedLine hW' w ((H 0 X).map (res h) c) =
      H0PreconnectedLine hW ⟨w.val, h w.property⟩ c := by
  obtain ⟨s, rfl⟩ := H0_eq_ε (L W) c
  rw [← ε_apply_naturality, secPt_naturality, H0PreconnectedLine_apply, H0PreconnectedLine_apply]
  rfl

theorem H0_res_bijective_preconnected {W W' : Set X} (h : W' ⊆ W)
    (hW : IsPreconnected W) (hW' : IsPreconnected W') (w : W') :
    Function.Bijective ((H 0 X).map (res h)) := by
  let e := H0PreconnectedLine hW ⟨w.val, h w.property⟩
  let e' := H0PreconnectedLine hW' w
  constructor
  · intro c d hcd
    apply e.injective
    rw [← H0PreconnectedLine_restriction h hW hW' w c,
      ← H0PreconnectedLine_restriction h hW hW' w d, hcd]
  · intro c
    refine ⟨e.symm (e' c), ?_⟩
    apply e'.injective
    rw [H0PreconnectedLine_restriction h hW hW' w]
    exact e.apply_symm_apply (e' c)

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
