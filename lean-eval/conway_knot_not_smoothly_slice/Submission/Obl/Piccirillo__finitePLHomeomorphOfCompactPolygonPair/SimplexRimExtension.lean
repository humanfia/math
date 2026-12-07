import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RimCone
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DiskMarkings

open Set Function Topology AffineMap
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RimCone
noncomputable section
open scoped Pointwise

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private def centered {S : Set E} (comp : IsCompact S) (cv : Convex ℝ S)
    {c : E} (inside : c ∈ interior S) : Body E where
  region := (-c) +ᵥ S
  compact := comp.vadd (-c)
  convex := cv.vadd (-c)
  center := by
    apply mem_interior_iff_mem_nhds.mp
    rw [interior_vadd]
    exact ⟨c,inside,neg_add_cancel c⟩

private def shiftRim {S : Set E} (c : E) : frontier S ≃ₜ frontier ((-c) +ᵥ S) :=
  let m := Homeomorph.addLeft (-c)
  (m.image (frontier S)).trans (Homeomorph.setCongr ((m.image_frontier S).trans
    (congrArg frontier (image_vadd (a := -c) (t := S)))))

private theorem rim_rays {S : Set E} (comp : IsCompact S) (cv : Convex ℝ S)
    {a : E} (inside : a ∈ interior S) (ne : (frontier S).Nonempty) (x : E) :
    ∃ (y : frontier S) (t : ℝ), 0 ≤ t ∧ lineMap a y.val t = x := by
  by_cases eq : x = a
  · obtain ⟨y,hy⟩ := ne
    exact ⟨⟨y,hy⟩,0,le_rfl,(lineMap_apply_zero ..).trans eq.symm⟩
  let K := centered comp cv inside
  have nz : -a+x ≠ 0 := by simpa [add_comm,← sub_eq_add_neg] using sub_ne_zero.mpr eq
  let u := K.direction _ nz
  let y := (shiftRim (S := S) a).symm u
  have back : -a+y.val = u.val := congrArg Subtype.val ((shiftRim a).apply_symm_apply u)
  have rep := K.radius_direction _ nz
  refine ⟨y,gauge K.region (-a+x),gauge_nonneg _,?_⟩
  rw [lineMap_apply_module',sub_eq_add_neg,add_comm y.val,back]
  change gauge K.region (-a+x) • (K.direction (-a+x) nz).val+a = _
  rw [rep]
  abel

private theorem whole_cone {S : Set E} {T : Set H} {a : E} {b : H}
    (cS : IsCompact S) (vS : Convex ℝ S) (ia : a ∈ interior S)
    (cT : IsCompact T) (vT : Convex ℝ T) (ib : b ∈ interior T)
    (f : frontier S ≃ₜ frontier T) :
    ∃ G : E ≃ₜ H, ∀ (y : frontier S) (t : ℝ), 0 ≤ t →
      G (lineMap a y.val t) = lineMap b (f y).val t := by
  let K := centered cS vS ia
  let Q := centered cT vT ib
  let s := shiftRim (S := S) a
  let e : frontier K.region ≃ₜ frontier Q.region := (s.symm.trans f).trans (shiftRim b)
  let G := ((Homeomorph.addLeft (-a)).trans (ambient e)).trans (Homeomorph.addLeft b)
  refine ⟨G,fun y t ht => ?_⟩
  have src : -a + lineMap a y.val t = t • (s y).val := by
    change -a+lineMap a y.val t = t • (-a+y.val)
    rw [lineMap_apply_module',sub_eq_add_neg,add_comm y.val]
    abel
  have dst : (e (s y)).val = -b+(f y).val := by
    change -b+(f (s.symm (s y))).val = _
    rw [s.symm_apply_apply]
  change b+extend e (-a+lineMap a y.val t) = lineMap b (f y).val t
  rw [src,extend_ray e (s y) t ht,dst,lineMap_apply_module',sub_eq_add_neg,add_comm (f y).val,add_comm]

/-- Every finite-affine boundary marking between full simplices extends to
an ambient homeomorphism affine on finitely many cones. -/
theorem simplex_rim_extension {ι : Type*} [Fintype ι] [Nonempty ι]
    [Nontrivial E] [FiniteDimensional ℝ E] (B : AffineBasis ι ℝ E)
    {T : Set H} (ct : IsCompact T) (vt : Convex ℝ T) (nt : (interior T).Nonempty)
    (f : frontier (convexHull ℝ (range B)) ≃ₜ frontier T) (hf : ChartFormulas f) :
    ∃ G : E ≃ₜ H, Formulas G ∧ ∀ y : frontier (convexHull ℝ (range B)), G y.val = (f y).val := by
  classical
  let S := convexHull ℝ (range B)
  let a := Finset.univ.centroid ℝ B
  have ca : a ∈ interior S := B.centroid_mem_interior_convexHull
  have cs : IsCompact S := (finite_range B).isCompact_convexHull ℝ
  have vs : Convex ℝ S := convex_convexHull .. 
  obtain ⟨b,bt⟩ := nt
  obtain ⟨G,rays⟩ := whole_cone cs vs ca ct vt bt f
  obtain ⟨F,form⟩ := hf
  have pos (i : ι) : 0 < B.coord i a :=
    (B.interior_convexHull ▸ ca : a ∈ {x | ∀ j, 0 < B.coord j x}) i
  have zero_coord (y : frontier S) : ∃ i, B.coord i y.val = 0 := by
    have hy := cs.isClosed.frontier_subset y.2
    have nonneg := (congrArg (y.val ∈ ·) B.convexHull_eq_nonneg_coord).mp hy
    have hn := y.2.2
    change y.val ∉ interior (convexHull ℝ (range B)) at hn
    rw [B.interior_convexHull] at hn
    by_contra! no
    exact hn (fun i => lt_of_le_of_ne (nonneg i) (no i).symm)
  let corr (i : ι) (L : E →ᵃ[ℝ] H) := (B.coord i a)⁻¹ • (b-L a)
  let M (i : ι) (L : E →ᵃ[ℝ] H) := L +
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (corr i L)).toAffineMap.comp (B.coord i)
  refine ⟨G,⟨(Finset.univ ×ˢ F).image (fun p => M p.1 p.2),fun x => ?_⟩,fun y => ?_⟩
  · have ne := nonempty_frontier_iff.mpr ⟨⟨a,interior_subset ca⟩,cs.ne_univ⟩
    obtain ⟨y,t,ht,rfl⟩ := rim_rays cs vs ca ne x
    obtain ⟨i,hi⟩ := zero_coord y
    obtain ⟨L,hL,he⟩ := form y
    refine ⟨M i L,Finset.mem_image_of_mem _ (Finset.mk_mem_product (Finset.mem_univ i) hL),?_⟩
    rw [rays y t ht]
    change lineMap b (f y).val t = L (lineMap a y.val t) + B.coord i (lineMap a y.val t) • corr i L
    rw [he,L.apply_lineMap,(B.coord i).apply_lineMap,hi]
    simp only [lineMap_apply_module,smul_eq_mul,mul_zero,add_zero,corr,smul_smul,
      mul_assoc,mul_inv_cancel₀ (pos i).ne',mul_one,smul_sub]
    abel
  · simpa only [lineMap_apply_one] using rays y 1 zero_le_one

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RimCone
