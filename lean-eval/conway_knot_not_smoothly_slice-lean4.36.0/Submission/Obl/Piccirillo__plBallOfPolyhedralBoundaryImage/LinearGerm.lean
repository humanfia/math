-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/LinearGerm.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

open Set Filter Metric AffineMap
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a single neighborhood of a point all the affine pieces that occur
agree with the value at that point. -/
theorem linear_selections_near {f : E → F} (hc : Continuous f) (hf : Formulas f) (p : E) :
    ∃ S : Finset (E →ₗ[ℝ] F), ∀ᶠ x in 𝓝 p, ∃ L ∈ S, f x - f p = L (x-p) := by
  classical
  obtain ⟨A,hA⟩ := hf
  let Z (L : E →ᵃ[ℝ] F) := {x | f x = L x}
  let B := A.filter (fun L => f p ≠ L p)
  have hcl : IsClosed (⋃ L ∈ B, Z L) := B.finite_toSet.isClosed_biUnion
    (fun L _ => isClosed_eq hc L.continuous_of_finiteDimensional)
  have hp : p ∉ ⋃ L ∈ B, Z L := by
    rintro h
    obtain ⟨L,hL,he⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp hL).2 he
  refine ⟨A.image AffineMap.linear,?_⟩
  filter_upwards [hcl.isOpen_compl.mem_nhds hp] with x hx
  obtain ⟨L,hL,he⟩ := hA x
  have hep : f p = L p := by
    by_contra hn
    exact hx (mem_iUnion₂.mpr ⟨L,Finset.mem_filter.mpr ⟨hL,hn⟩,he⟩)
  exact ⟨L.linear,Finset.mem_image_of_mem _ hL,by rw [he,hep]; exact (L.linear_apply_vsub x p).symm⟩

/-- Every continuous finite affine selection preserves radial interpolation
with its central value throughout a sufficiently small ball. -/
theorem linear_on_short_rays {f : E → F} (hc : Continuous f) (hf : Formulas f) (p : E) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball p r, ∀ t ∈ Icc (0:ℝ) 1,
      f (lineMap p x t) = lineMap (f p) (f x) t := by
  classical
  obtain ⟨S,hS⟩ := linear_selections_near hc hf p
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨r,hr,fun x hx t ht => ?_⟩
  let g (a : ℝ) := a⁻¹ • (f (lineMap p x a) - f p)
  let I := Ioc (0:ℝ) 1
  have cg : ContinuousOn g I := ((continuousOn_id (s := I)).inv₀ (fun a ha => ha.1.ne')).smul
    ((hc.comp (lineMap (k := ℝ) p x).continuous_of_finiteDimensional).continuousOn.sub continuousOn_const)
  have hs : g '' I ⊆ (fun L : E →ₗ[ℝ] F => L (x-p)) '' (S : Set (E →ₗ[ℝ] F)) := by
    rintro _ ⟨a,ha,rfl⟩
    have hin : lineMap p x a ∈ ball p r := (convex_ball ..).segment_subset (mem_ball_self hr) hx
      (lineMap_mem_segment ℝ p x ⟨ha.1.le,ha.2⟩)
    obtain ⟨L,hL,he⟩ := hu hin
    refine ⟨L,hL,?_⟩
    change L (x-p) = a⁻¹ • (f (lineMap p x a)-f p)
    rw [he,lineMap_apply_module',add_sub_cancel_right,map_smul,inv_smul_smul₀ ha.1.ne']
  have sub := (isPreconnected_Ioc.image g cg).isDiscrete_iff_subsingleton.mp
    (((S.finite_toSet.image _).subset hs).isDiscrete)
  rcases ht.1.eq_or_lt with ht0 | hpos
  · simp [← ht0]
  have he : g t = g 1 := sub ⟨t,⟨hpos,ht.2⟩,rfl⟩ ⟨1,⟨zero_lt_one,le_rfl⟩,rfl⟩
  have val : f (lineMap p x t) - f p = t • (f x - f p) := by
    simpa only [g,inv_one,one_smul,lineMap_apply_one,smul_inv_smul₀ hpos.ne'] using
      congrArg (fun w : F => t • w) he
  rw [lineMap_apply_module' (f p) (f x)]
  exact sub_eq_iff_eq_add.mp val

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
