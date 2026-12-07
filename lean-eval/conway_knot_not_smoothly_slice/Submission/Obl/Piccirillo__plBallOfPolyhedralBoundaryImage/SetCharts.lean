-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SetCharts.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

open Set
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {P : Set E} {Q : Set F} {R : Set G}

/-- The map on a subset takes its values from finitely many affine maps between the
ambient vector spaces. In particular the domain and codomain may have different dimensions. -/
def ChartFormulas (e : P ≃ₜ Q) : Prop :=
  ∃ A : Finset (E →ᵃ[ℝ] F), ∀ x, ∃ L ∈ A, (e x).val = L x.val

theorem ChartFormulas.trans {d : P ≃ₜ Q} {e : Q ≃ₜ R} (hd : ChartFormulas d) (he : ChartFormulas e) :
    ChartFormulas (d.trans e) := by
  classical
  obtain ⟨A,hA⟩ := hd
  obtain ⟨B,hB⟩ := he
  refine ⟨Finset.image₂ AffineMap.comp B A, fun x => ?_⟩
  obtain ⟨L,hL,hl⟩ := hA x
  obtain ⟨M,hM,hm⟩ := hB (d x)
  exact ⟨M.comp L,Finset.mem_image₂.mpr ⟨M,hM,L,hL,rfl⟩,hm.trans (congrArg M hl)⟩

theorem ChartFormulas.of_ambient {d : P ≃ₜ Q} {f : E → F}
    (hf : Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas f)
    (he : ∀ x, (d x).val = f x.val) : ChartFormulas d := by
  obtain ⟨A,hA⟩ := hf
  exact ⟨A,fun x => by rw [he]; exact hA x⟩

end

/-- Restrict a continuous injection on a compact set to its specified image. -/
noncomputable def compactImageChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {P : Set X} {Q : Set Y} (hP : IsCompact P) (f : X → Y)
    (hc : ContinuousOn f P) (hi : InjOn f P) (hQ : f '' P = Q) : P ≃ₜ Q :=
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let hb : BijOn f P Q := ⟨image_subset_iff.mp hQ.subset, hi,hQ.symm.subset⟩
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb.bijective) (hc.mapsToRestrict hb.mapsTo)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
