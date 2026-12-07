-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/OrientTube.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/OrientTube.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/OrientTube.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.CapRays

/-! Independent choices of the two transverse directions in a marked tube. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open SpatialPrism (square)

noncomputable section

/-- Choose which sign along one axis points out of a planar cap. -/
def orientedAxis (keep : Bool) : ℝ ≃L[ℝ] ℝ :=
  if keep then ContinuousLinearEquiv.refl ℝ ℝ else ContinuousLinearEquiv.neg ℝ

theorem twice_oriented (s : Bool) (t : ℝ) : orientedAxis s (orientedAxis s t) = t := by
  cases s <;> simp [orientedAxis]

theorem oriented_mem_interval (s : Bool) {ε t : ℝ} (h : t ∈ Icc (-ε) ε) : orientedAxis s t ∈ Icc (-ε) ε := by
  cases s
  · change -ε ≤ -t ∧ -t ≤ ε
    exact ⟨neg_le_neg h.2,neg_le.mp h.1⟩
  · exact h

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Y → E} {K P : Set Y} {ε : ℝ}

def orientPair (s t : Bool) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (orientedAxis s).prodCongr (orientedAxis t)

private def orientMark (s t : Bool) : (K ×ˢ square ε) ≃ₜ (K ×ˢ square ε) := by
  let apply (x : K ×ˢ square ε) : K ×ˢ square ε := ⟨(x.val.1,orientPair s t x.val.2),
    x.property.1,oriented_mem_interval s x.property.2.1,oriented_mem_interval t x.property.2.2⟩
  have inv (x : K ×ˢ square ε) : apply (apply x) = x :=
    Subtype.ext (Prod.ext rfl (Prod.ext (twice_oriented s _) (twice_oriented t _)))
  have cont : Continuous apply := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((orientPair s t).continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  exact ⟨⟨apply,apply,inv,inv⟩,cont,cont⟩

namespace ProjectedTube

variable (T : ProjectedTube q K P ε)

/-- Reflect either transverse coordinate while keeping the marked core and
the same geometric tube. Both physical coordinate expressions remain affine
on the pieces used before the reflection. -/
def oriented (s t : Bool) : ProjectedTube q K P ε := by
  classical
  let S := orientMark (K := K) (ε := ε) s t
  let M : E × (ℝ × ℝ) →ᵃ[ℝ] E × (ℝ × ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ E).prodCongr (orientPair s t)).toLinearEquiv.toAffineEquiv
  refine ⟨S.trans T.chart,?_,?_⟩
  · obtain ⟨F,hF⟩ := T.forward
    refine ⟨F.image (fun L => L.comp M),fun x => ?_⟩
    obtain ⟨L,hL,eq⟩ := hF (S x)
    exact ⟨_,Finset.mem_image.mpr ⟨L,hL,rfl⟩,eq⟩
  · obtain ⟨F,hF⟩ := T.backward
    refine ⟨F.image (fun L => M.comp L),fun x => ?_⟩
    obtain ⟨L,hL,eq⟩ := hF x
    exact ⟨_,Finset.mem_image.mpr ⟨L,hL,rfl⟩,congrArg M eq⟩

theorem oriented_axes (s t : Bool) (y : P) :
    ((T.oriented s t).chart.symm y).val.2 = orientPair s t (T.chart.symm y).val.2 := rfl

end ProjectedTube

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
