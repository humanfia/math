-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/ClippedExterior.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CoreExterior
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LevelDisks

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab (Space ProductOn)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Replace the part of the marked surface inside the block by the part of the
block boundary on the chosen solid side. -/
def exteriorChild (P S C : Set R3) : Set R3 :=
  (S \ interior C) ∪ (frontier C ∩ P)

/-- In the open interval, clipping at the two end planes leaves the interior
and frontier of the block unchanged at the point. -/
theorem clip_at_middle (q : Frame) {T : Set R3} (hT : IsClosed T) {x : R3} {l u : ℝ}
    (hx : height q x ∈ Ioo l u) :
    let C := T ∩ (height q) ⁻¹' Icc l u
    (x ∈ interior C ↔ x ∈ interior T) ∧ (x ∈ frontier C ↔ x ∈ frontier T) := by
  let Z := (height q) ⁻¹' Icc l u
  have hn : x ∈ interior ((height q) ⁻¹' Ioo l u) :=
    (isOpen_Ioo.preimage (height q).continuous_of_finiteDimensional).interior_eq.symm ▸ hx
  have hz : x ∈ interior Z := interior_mono (preimage_mono Ioo_subset_Icc_self) hn
  have hzc : IsClosed Z := isClosed_Icc.preimage (height q).continuous_of_finiteDimensional
  have hi : x ∈ interior (T ∩ Z) ↔ x ∈ interior T := by
    rw [interior_inter,mem_inter_iff,and_iff_left hz]
  refine ⟨hi,?_⟩
  change x ∈ frontier (T ∩ Z) ↔ x ∈ frontier T
  rw [(hT.inter hzc).frontier_eq,hT.frontier_eq,mem_sdiff,mem_sdiff,mem_inter_iff,
    and_iff_left (interior_subset hz : x ∈ Z),hi]

/-- Membership in the exterior child is stationary on each open-slab fiber.
Only the original exterior solid and wall and the core rim enter the formula. -/
theorem exterior_child_product (q : Frame) (G : Space ≃ₜ R3)
    (hg : ∀ p, height q (G p) = p.2) {l u c : ℝ} (hc : c ∈ Ioo l u)
    {P S T : Set R3} (hT : IsClosed T)
    (hs : ProductOn G q (Ioo l u) c (S \ interior T))
    (hp : ProductOn G q (Ioo l u) c (P \ interior T))
    (hr : ProductOn G q (Ioo l u) c (frontier T)) :
    ProductOn G q (Ioo l u) c (exteriorChild P S (T ∩ (height q) ⁻¹' Icc l u)) := by
  let C := T ∩ (height q) ⁻¹' Icc l u
  have test {x : R3} (hx : height q x ∈ Ioo l u) : x ∈ exteriorChild P S C ↔
      x ∈ S \ interior T ∨ x ∈ frontier T ∧ x ∈ P \ interior T := by
    obtain ⟨hi,hf⟩ := clip_at_middle q hT hx
    constructor
    · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
      · exact Or.inl ⟨hx,fun h => hy (hi.mpr h)⟩
      · exact Or.inr ⟨hf.mp hx,hy,(hf.mp hx).2⟩
    · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
      · exact Or.inl ⟨hx,fun h => hy (hi.mp h)⟩
      · exact Or.inr ⟨hf.mpr hx,hy.1⟩
  intro w t ht
  have hbase : height q (q.symm (w,c)) = c := height_level q c w
  exact (test ((hg (w,t)).symm ▸ ht)).trans <|
    (or_congr (hs w t ht) (and_congr (hr w t ht) (hp w t ht))).trans (test (hbase.symm ▸ hc)).symm

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
