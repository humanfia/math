-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/DoublePyramid.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PolytopeBall

open Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
noncomputable section

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof

abbrev RoofSpace := ModelPlane × ℝ

/-- The region between two graphs, including the two graphs wherever they meet. -/
def between (f g : ModelPlane → ℝ) : Set RoofSpace := {x | f x.1 ≤ x.2 ∧ x.2 ≤ g x.1}

theorem between_closed {f g : ModelPlane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsClosed (between f g) :=
  (isClosed_le (hf.comp continuous_fst) continuous_snd).inter (isClosed_le continuous_snd (hg.comp continuous_fst))

theorem between_interior {f g : ModelPlane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    interior (between f g) = {x | f x.1 < x.2 ∧ x.2 < g x.1} := by
  refine Subset.antisymm ?_ (interior_maximal (fun x h => ⟨h.1.le,h.2.le⟩)
    ((isOpen_lt (hf.comp continuous_fst) continuous_snd).inter (isOpen_lt continuous_snd (hg.comp continuous_fst))))
  rintro ⟨z,t⟩ ht
  have he : ∀ᶠ s : ℝ in 𝓝 t, (z,s) ∈ between f g :=
    (continuous_const.prodMk continuous_id : Continuous (fun s : ℝ => (z,s))).continuousAt
      (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨s,hs,hm⟩ := he.exists_lt
  obtain ⟨r,hr,hn⟩ := he.exists_gt
  exact ⟨lt_of_le_of_lt hm.1 hs,lt_of_lt_of_le hr hn.2⟩

theorem between_frontier {f g : ModelPlane → ℝ} (hf : Continuous f) (hg : Continuous g) (x : RoofSpace) :
    x ∈ frontier (between f g) ↔ x ∈ between f g ∧ (x.2 = f x.1 ∨ x.2 = g x.1) := by
  rw [(between_closed hf hg).frontier_eq,between_interior hf hg]
  change (_ ∧ _) ∧ ¬ (_ ∧ _) ↔ _ ∧ _
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,(not_and_or.mp hn).imp (fun n => le_antisymm (not_lt.mp n) h.1)
      (fun n => le_antisymm h.2 (not_lt.mp n))⟩
  · rintro ⟨h,e|e⟩
    · exact ⟨h,fun n => n.1.ne' e⟩
    · exact ⟨h,fun n => n.2.ne e⟩

def doublePyramid (c : AffineBasis (Fin 3) ℝ ModelPlane) : Set RoofSpace :=
  between (fun z => - height c z) (height c)

def upperPyramid (c : AffineBasis (Fin 3) ℝ ModelPlane) : Set RoofSpace :=
  between (fun _ => 0) (height c)

theorem height_nonneg (c : AffineBasis (Fin 3) ℝ ModelPlane) (z : ModelPlane) :
    0 ≤ height c z ↔ z ∈ (trianglePolygon c).closedRegion := by
  rw [le_height,trianglePolygon_region,c.convexHull_eq_nonneg_coord]
  rfl

theorem height_zero (c : AffineBasis (Fin 3) ℝ ModelPlane) (z : ModelPlane) :
    height c z = 0 ↔ z ∈ (trianglePolygon c).carrier := by
  rw [← (trianglePolygon c).frontier_closedRegion,(trianglePolygon c).isCompact_closedRegion.isClosed.frontier_eq,
    Set.mem_sdiff,← height_nonneg,trianglePolygon_region,← height_pos]
  exact ⟨fun e => ⟨e.ge,e.not_gt⟩,fun h => le_antisymm (not_lt.mp h.2) h.1⟩

theorem compact_doublePyramid (c : AffineBasis (Fin 3) ℝ ModelPlane) : IsCompact (doublePyramid c) := by
  apply ((trianglePolygon c).isCompact_closedRegion.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset
    (between_closed (continuous_height c).neg (continuous_height c))
  intro x hx
  obtain ⟨h₁,h₂⟩ := hx
  change - height c x.1 ≤ x.2 at h₁
  have bound := height_le_one c x.1
  exact ⟨(height_nonneg c _).mp (by linarith),by linarith,by linarith⟩

/-- The six side inequalities of the two tetrahedral roofs, normalized at zero. -/
theorem doublePyramid_walls (c : AffineBasis (Fin 3) ℝ ModelPlane)
    (hc : (0:ModelPlane) ∈ interior (convexHull ℝ (range c))) :
    ∃ W : Finset ConvexPolytope.Wall, ConvexPolytope.body W = Pyramid.pack '' doublePyramid c := by
  classical
  let p := Pyramid.pack.symm.toAffineEquiv.toAffineMap
  let a (i : Fin 3) := (c.coord i).comp (AffineMap.fst.comp p)
  let t := (AffineMap.snd : RoofSpace →ᵃ[ℝ] ℝ).comp p
  let F := (Finset.univ.image (fun i => a i - t)) ∪ (Finset.univ.image (fun i => a i + t))
  have pos (i : Fin 3) : 0 < c.coord i 0 := (c.interior_convexHull.subset hc) i
  have hF (v) (hv : v ∈ F) : 0 < v 0 := by
    rcases Finset.mem_union.mp hv with hm|hm <;> obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    · change 0 < c.coord i (Pyramid.pack.symm 0).1 - (Pyramid.pack.symm 0).2
      simpa using pos i
    · change 0 < c.coord i (Pyramid.pack.symm 0).1 + (Pyramid.pack.symm 0).2
      simpa using pos i
  obtain ⟨W,test⟩ := ConvexPolytope.centered_walls F 0 hF
  refine ⟨W,?_⟩
  ext y
  obtain ⟨x,rfl⟩ := Pyramid.pack.surjective y
  rw [Pyramid.pack.injective.mem_set_image]
  have ht := test (Pyramid.pack x)
  rw [sub_zero] at ht
  rw [← ht]
  change (∀ L ∈ F, 0 ≤ L (Pyramid.pack x)) ↔ -height c x.1 ≤ x.2 ∧ x.2 ≤ height c x.1
  have ha (i) : a i (Pyramid.pack x) = c.coord i x.1 := by
    change c.coord i (Pyramid.pack.symm (Pyramid.pack x)).1 = _; rw [LinearEquiv.symm_apply_apply]
  have hz : t (Pyramid.pack x) = x.2 := congrArg Prod.snd (Pyramid.pack.symm_apply_apply x)
  have sub (i) : (a i - t) (Pyramid.pack x) = c.coord i x.1 - x.2 := congrArg₂ (· - ·) (ha i) hz
  have add (i) : (a i + t) (Pyramid.pack x) = c.coord i x.1 + x.2 := congrArg₂ (· + ·) (ha i) hz
  rw [neg_le,le_height,le_height]
  simp only [F,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,
    forall_exists_index,forall_apply_eq_imp_iff,or_imp,forall_and,sub,add]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun i => by linarith only [k i],fun i => by linarith only [h i]⟩
  · rintro ⟨h,k⟩
    exact ⟨fun i => by linarith only [k i],fun i => by linarith only [h i]⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.FacetRoof
