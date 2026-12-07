-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/NondegenerateInterpolation.lean.
-- Adapted from o150/x0392 at 715ed45, NondegenerateInterpolation.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SingularDisk
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.GenericVertices
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SimplexInjections

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ isOpen_germ)
open Set Metric Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

set_option maxHeartbeats 1000000 in
/-- Interpolation can preserve a neighborhood of a compact PL mark and have
nondegenerate images for every simplex, even when the mark meets the boundary
of the domain. -/
theorem interpolate_nondegenerate {D C : Set R3} (hd : IsCompact D) (cut : HasCutPlanes D)
    (hc : IsCompact C) (h : R3 ≃ₜ R3) (good : ∀ x ∈ C, Germ h x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (q : R3 → R3) (K : SimplicialComplex ℝ R3) (W : Set R3),
      K.faces.Finite ∧ K.space = D ∧ ContinuousOn q D ∧
      (∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn q L (convexHull ℝ (s : Set R3)) ∧
        InjOn q (convexHull ℝ (s : Set R3))) ∧
      IsOpen W ∧ C ⊆ W ∧ EqOn q h (D ∩ W) ∧ ∀ x ∈ D, dist (q x) (h x) < ε := by
  classical
  obtain ⟨A,ca,_,inside,ag⟩ := polyhedral_neighborhood hc (isOpen_germ h) good
  let M := h '' C
  obtain ⟨ρ,hρ,clear⟩ := (hc.image h.continuous).exists_cthickening_subset_open
    (h.isOpenMap _ isOpen_interior) (image_mono inside)
  let r := min (ε / 4) (ρ / 6)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have rε : r ≤ ε / 4 := min_le_left ..
  have rρ : r ≤ ρ / 6 := min_le_right ..
  obtain ⟨P,K,J,_,inP,fin,space,sub,patch,aff,small⟩ :=
    relative_mesh hd cut ca h h.continuous (fun x hx => ag hx) hr
  let hull (s : Finset R3) := convexHull ℝ (s : Set R3)
  have hullD {s} (hs : s ∈ K.faces) : hull s ⊆ D := space ▸ K.convexHull_subset_space hs
  have diam {s} (hs : s ∈ K.faces) {x y} (hx : x ∈ hull s) (hy : y ∈ hull s) :
      dist (h x) (h y) < 2*r := by
    obtain ⟨z,hz⟩ := small s hs
    have xz := mem_ball.mp (hz hx)
    have zy : dist z (h y) < r := (dist_comm ..).trans_lt (mem_ball.mp (hz hy))
    linarith [dist_triangle (h x) z (h y)]
  have sheltered {s} (hs : s ∈ K.faces) {x} (hx : x ∈ hull s)
      (hm : h x ∈ thickening (3*r) M) : hull s ⊆ A := by
    obtain ⟨z,hz,dz⟩ := mem_thickening_iff.mp hm
    intro y hy
    have d := diam hs hy hx
    have yz : dist (h y) z ≤ ρ := by linarith [dist_triangle (h y) (h x) z]
    exact interior_subset (h.injective.mem_set_image.mp (clear
      (mem_cthickening_of_dist_le _ z _ _ hz yz)))
  obtain ⟨base,_,hb⟩ := interpolate_mesh K fin h
  have base_eq : EqOn base h (D ∩ A) := by
    intro x hx
    have inJ : x ∈ J.space := patch ▸ ⟨hx.1,interior_subset (inP hx.2)⟩
    obtain ⟨s,hs,here⟩ := J.mem_space_iff.mp inJ
    obtain ⟨L,eq,vertices⟩ := hb s (sub hs)
    obtain ⟨B,form⟩ := aff s hs
    have agree : EqOn L B (s : Set R3) := vertices.trans (form.mono (subset_convexHull ℝ _))
    exact (eq here).trans ((AffineMap.eqOn_affineSpan agree (convexHull_subset_affineSpan _ here)).trans
      (form here).symm)
  let F := fin.toFinset.biUnion id
  let V := F.filter fun x => h x ∉ thickening (3*r) M
  have inF {s} (hs : s ∈ K.faces) : s ⊆ F :=
    fun x hx => Finset.mem_biUnion.mpr ⟨s,fin.mem_toFinset.mpr hs,hx⟩
  obtain ⟨p,keep,near,generic⟩ := perturb_free_vertices F V h hr
  have indep {s} (hs : s ∈ K.faces) : AffineIndepOn ℝ p (s : Set R3) := by
    have hc := (K.indep hs).card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    apply generic s (inF hs) (by simpa using hc)
    let T := (s : Set R3) \ (V : Set R3)
    change AffineIndepOn ℝ h T
    rcases T.eq_empty_or_nonempty with e | ⟨v,hv⟩
    · simp [e]
    have hfix : h v ∈ thickening (3*r) M := by
      by_contra n
      exact hv.2 (Finset.mem_filter.mpr ⟨inF hs hv.1,n⟩)
    have inside := sheltered hs (subset_convexHull ℝ _ hv.1) hfix
    obtain ⟨L,eq,_⟩ := hb s hs
    have same : EqOn h L (hull s) := fun x hx =>
      (base_eq ⟨hullD hs hx,inside hx⟩).symm.trans (eq hx)
    have inj : InjOn L (hull s) := by
      intro x hx y hy e
      exact h.injective ((same hx).trans (e.trans (same hy).symm))
    have onFace := (affine_independent_iff_injOn_hull (K.indep hs) L).mpr inj
    exact (onFace.mono sdiff_subset).congr (same.symm.mono (sdiff_subset.trans (subset_convexHull ℝ _)))
  obtain ⟨q,cont,samples⟩ := interpolate_mesh K fin p
  let W := h ⁻¹' thickening r M
  refine ⟨q,K,W,fin,space,space ▸ cont,?_,isOpen_thickening.preimage h.continuous,
    fun x hx => self_subset_thickening hr _ (mem_image_of_mem h hx),?_,?_⟩
  · intro s hs
    obtain ⟨L,eq,vert⟩ := samples s hs
    have inj := (affine_independent_iff_injOn_hull (K.indep hs) L).mp ((indep hs).congr vert.symm)
    exact ⟨L,eq,fun x hx y hy e => inj hx hy ((eq hx).symm.trans (e.trans (eq hy)))⟩
  · intro x hx
    obtain ⟨s,hs,hxS⟩ := K.mem_space_iff.mp (space.symm ▸ hx.1)
    obtain ⟨z,hm,xz⟩ := (mem_thickening_iff (δ := r) (E := M) (x := h x)).mp hx.2
    have fix {v} (hv : v ∈ s) : v ∉ V := by
      intro vV
      change v ∈ F.filter (fun a => h a ∉ thickening (3*r) M) at vV
      apply (Finset.mem_filter.mp vV).2
      apply mem_thickening_iff.mpr
      refine ⟨z,hm,?_⟩
      have vv := diam hs (subset_convexHull ℝ _ hv) hxS
      linarith [dist_triangle (h v) (h x) z]
    obtain ⟨L,eq,vert⟩ := samples s hs
    obtain ⟨B,eb,vb⟩ := hb s hs
    have same : EqOn L B (s : Set R3) := fun v hv => (vert hv).trans ((keep (fix hv)).trans (vb hv).symm)
    have hxa := sheltered hs hxS (mem_thickening_iff.mpr ⟨z,hm,by linarith⟩) hxS
    exact (eq hxS).trans ((AffineMap.eqOn_affineSpan same (convexHull_subset_affineSpan _ hxS)).trans
      ((eb hxS).symm.trans (base_eq ⟨hx.1,hxa⟩)))
  · intro x hx
    obtain ⟨s,hs,hxS⟩ := K.mem_space_iff.mp (space.symm ▸ hx)
    obtain ⟨L,eq,vert⟩ := samples s hs
    obtain ⟨z,hz⟩ := small s hs
    have values : L '' (s : Set R3) ⊆ ball z (2*r) := by
      rintro _ ⟨v,hv,rfl⟩
      rw [vert hv,mem_ball]
      have d := mem_ball.mp (hz (subset_convexHull ℝ _ hv))
      linarith [near v,dist_triangle (p v) (h v) z]
    have lx : L x ∈ convexHull ℝ (L '' (s : Set R3)) := by
      rw [← L.image_convexHull]
      exact mem_image_of_mem _ hxS
    have dl := mem_ball.mp (convexHull_min values (convex_ball z _) lx)
    have dh := mem_ball.mp (hz hxS)
    rw [eq hxS]
    linarith [dist_triangle_right (L x) (h x) z]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
