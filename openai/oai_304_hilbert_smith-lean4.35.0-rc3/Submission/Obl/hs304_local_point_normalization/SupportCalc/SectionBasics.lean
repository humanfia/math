-- Additional cocycle bookkeeping adapted from this LOT tree, o181/x0840,
-- commit 6d4f582, Submission/Lib/HS304LocalCohomology/SectionBasics.lean.
-- The accepted o167 section API is imported and re-exported, without copying its proofs.
import Submission.Obl.hs304_compact_source_bounded.SectionDimension

set_option autoImplicit false
open CategoryTheory TopologicalSpace Opposite
namespace Submission.Obl.hs304_local_point_normalization.SupportCalc

export Submission.Obl.hs304_compact_source_bounded
  (res_res d_res d_d d_shape bot_subsingleton pres_res_res glue₂ mv_glue
    IsCocycle IsCoboundaryOn LocallyExactAt)

noncomputable section
variable {K : TopCat.{0}} {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}

lemma isCocycle_res {q : ℤ} {W W' : Opens K} (h : W' ≤ W) {s : (I.X q).obj.obj (op W)}
    (hs : IsCocycle I s) : IsCocycle I ((I.X q).obj.map (homOfLE h).op s) := by
  intro q'
  rw [d_res, hs q', map_zero]

lemma isCocycle_d {p q : ℤ} {W : Opens K} (t : (I.X p).obj.obj (op W)) :
    IsCocycle I ((I.d p q).hom.app (op W) t) := fun _ => d_d t

end
end Submission.Obl.hs304_local_point_normalization.SupportCalc
