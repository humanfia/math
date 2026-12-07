import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolygonOfAffineRim

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Set Metric Filter Function AffineMap LeanEval.KnotTheory
open scoped Topology

private theorem radial_neighborhood {S W : Set R3} (compact : IsCompact S)
    (op : IsOpen W) (inc : S ⊆ W) (c : R3) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc r 1, ∀ x ∈ S, lineMap c x s ∈ W := by
  let f := fun p : ℝ × R3 => lineMap c p.2 p.1
  have cf : Continuous f := by
    simp only [f,lineMap_apply_module]
    fun_prop
  have cover : ({1} : Set ℝ) ×ˢ S ⊆ f ⁻¹' W := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    have : s = 1 := hs
    simpa [f,this] using inc hx
  obtain ⟨I,J,oi,_,one,ss,incW⟩ := generalized_tube_lemma isCompact_singleton compact (op.preimage cf) cover
  obtain ⟨ε,pos,ballI⟩ := isOpen_iff.mp oi 1 (one (mem_singleton 1))
  let δ := min (ε/2) (1/2)
  have small : 0 < δ := lt_min (half_pos pos) (by norm_num)
  have half : δ ≤ 1/2 := min_le_right ..
  have eps : δ < ε := (min_le_left ..).trans_lt (half_lt_self pos)
  refine ⟨1-δ,⟨by linarith,by linarith⟩,fun s hs x hx => ?_⟩
  apply incW (a := (s,x))
  refine ⟨ballI ?_,ss hx⟩
  rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2)]
  linarith [hs.1]

/-- A band of concentric meridian curves lies in one affine neighborhood
of the marking. Each image curve is a simple polygon. All band points on the
inner side of the original rim are in the open image tetrahedron. -/
theorem meridian_polygon_band (t : Fin 4 → R3) (ind : AffineIndependent ℝ t)
    (D : Set R3) (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3))
    (h : R3 ≃ₜ R3) (nearby : ∀ x ∈ D ∩ frontier (solid t), ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ L ∈ F, h y = L y) :
    ∃ (c : R3) (r : ℝ) (F : Finset (R3 →ᵃ[ℝ] R3)),
      c ∈ D ∩ interior (solid t) ∧ r ∈ Ioo (0 : ℝ) 1 ∧
      ∀ s ∈ Icc r 1,
        (∃ P : PLKnot, P.IsSimple ∧ P.image = (fun x => h (lineMap c x s)) '' (D ∩ frontier (solid t))) ∧
        ∀ x ∈ D ∩ frontier (solid t), lineMap c x s ∈ D ∧
          (∃ L ∈ F, h (lineMap c x s) = L (lineMap c x s)) ∧
          (s < 1 → h (lineMap c x s) ∈ h '' interior (solid t)) := by
  classical
  obtain ⟨a,m,_,im,loc⟩ := tetrahedron_meridian_chart t ind
  obtain ⟨z,hz⟩ : (interior (convexHull ℝ (range a))).Nonempty :=
    ⟨_,a.centroid_mem_interior_convexHull⟩
  let c := m z
  have cD : c ∈ D := (im.trans mid.symm) ▸ mem_image_of_mem m (interior_subset hz)
  have ci : c ∈ interior (solid t) := (loc z (interior_subset hz)).1.mpr hz
  have cd : IsCompact D :=
    mid ▸ (((finite_singleton (t 3)).insert (t 2)).insert _).isCompact_convexHull ℝ
  have cv : Convex ℝ D := mid ▸ convex_convexHull ..
  let S := D ∩ frontier (solid t)
  have hs : IsCompact S := cd.inter_right isClosed_frontier
  obtain ⟨W,F,op,inc,sel⟩ := compact_rim_formula_neighborhood hs nearby
  obtain ⟨r,hr,band⟩ := radial_neighborhood hs op inc c
  refine ⟨c,r,F,⟨cD,ci⟩,hr,fun s hsr => ?_⟩
  have pos : 0 < s := hr.1.trans_le hsr.1
  have hband (x : R3) (hx : x ∈ S) := band s hsr x hx
  constructor
  · let k := AffineEquiv.homothetyUnitsMulHom c (Units.mk0 s pos.ne')
    let e := (AffineEquiv.toContinuousAffineEquiv k).toHomeomorph
    have eq (x : R3) : e x = lineMap c x s := homothety_eq_lineMap c s x
    have germ (x : R3) (hx : x ∈ S) : ∃ G : Finset (R3 →ᵃ[ℝ] R3),
        ∀ᶠ y in 𝓝 x, ∃ L ∈ G, (e.trans h) y = L y := by
      refine ⟨F.image (fun L => L.comp (homothety c s)),?_⟩
      have hw : e x ∈ W := (eq x).symm ▸ hband x hx
      filter_upwards [e.continuous.continuousAt (op.mem_nhds hw)] with y hy
      obtain ⟨L,hl,he⟩ := sel _ hy
      exact ⟨_,Finset.mem_image_of_mem _ hl,he⟩
    obtain ⟨P,simple,image⟩ := meridian_polygon_of_local_formulas t ind D mid (e.trans h) germ
    exact ⟨P,simple,image.trans (image_congr fun x _ => congrArg h (eq x))⟩
  · intro x hx
    refine ⟨cv.segment_subset cD hx.1 (lineMap_mem_segment ℝ c x ⟨pos.le,hsr.2⟩),
      sel _ (hband x hx),fun slt => mem_image_of_mem h ?_⟩
    have inSolid : x ∈ solid t := ((finite_range t).isCompact_convexHull ℝ).isClosed.frontier_subset hx.2
    exact (convex_convexHull ℝ (range t)).openSegment_interior_self_subset_interior ci inSolid
      (lineMap_mem_openSegment ℝ c x ⟨pos,slt⟩)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
