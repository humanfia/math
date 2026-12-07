-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PolarSeams.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ShellIncidence
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ScalarMesh

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open scoped Topology Classical
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (thirds vertex_of_face)
open Submission.Lib.EdgeCirclePolygon (connected_subset_face image_interval_in_segment)

/-- The old boundary edge containing every observed endpoint on one pole of
a common vertex-free radial window. The complete edge stays on that side. -/
structure PolarSeam {h : R3 ≃ₜ R3} (S : MeasurableShell h) (σ l r : ℝ) where
  first : R3
  last : R3
  different : first ≠ last
  edge : ({first,last} : Finset R3) ∈ S.boundary.faces
  valence : (thirds S.mesh first last).ncard = 1
  inside : ∀ t ∈ Icc l r, h (axialPoint (σ*t)) ∈ openSegment ℝ first last
  side : ∀ y ∈ segment ℝ first last, 0 < σ * (h.symm y) 1

private theorem continuous_polar_path (h : R3 ≃ₜ R3) (σ : ℝ) : Continuous (fun u : ℝ => h (axialPoint (σ*u))) := by
  have ca : Continuous axialPoint := by unfold axialPoint; fun_prop
  exact h.continuous.comp (ca.comp (continuous_const.mul continuous_id))

/-- A common interval of true radii avoiding the old vertex radii lies in
one open boundary edge for each sign. No straightness of the clock on an
edge is required. -/
theorem MeasurableShell.polar_seam {h : R3 ≃ₜ R3} (S : MeasurableShell h)
    (polar : ∀ y ∈ S.boundary.space, h.symm y ∈ range axialPoint ∧ 0 < ‖h.symm y‖)
    {l r : ℝ} (lr : l ≤ r) (window : Icc l r ⊆ Ioo (1-S.width) 1 \ S.vertexRadii)
    (σ : ℝ) (unit : |σ| = 1) : Nonempty (PolarSeam S σ l r) := by
  classical
  let read (y : R3) := (h.symm y) 1
  have cr : Continuous read := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp h.symm.continuous
  have clock {y : R3} (hy : y ∈ S.boundary.space) : h.symm y = axialPoint (read y) := by
    obtain ⟨u,eq⟩ := (polar y hy).1
    have val : u = read y := congrArg (fun x : R3 => x 1) eq
    exact eq.symm.trans (congrArg axialPoint val)
  have inj : InjOn read S.boundary.space := fun y hy z hz eq =>
    h.symm.injective ((clock hy).trans ((congrArg axialPoint eq).trans (clock hz).symm))
  have dim := faces_of_scalar_coordinate S.boundary read cr inj
  let γ (u : ℝ) := h (axialPoint (σ*u))
  have cg : Continuous γ := continuous_polar_path h σ
  have up {u : ℝ} (hu : u ∈ Icc l r) : 0 < u := (sub_pos.mpr S.bounds.2).trans (window hu).1.1
  have unorm {u : ℝ} (hu : u ∈ Icc l r) : ‖axialPoint (σ*u)‖ = u := by
    rw [axial_norm,abs_mul,unit,one_mul,abs_of_pos (up hu)]
  have shell {u : ℝ} (hu : u ∈ Icc l r) : axialPoint (σ*u) ∈ radialShell S.width := by
    change ‖axialPoint (σ*u)‖ ∈ Icc (1-S.width) (1+S.width)
    rw [unorm hu]
    exact ⟨(window hu).1.1.le,by linarith [(window hu).1.2,S.bounds.1]⟩
  have boundary {u : ℝ} (hu : u ∈ Icc l r) : γ u ∈ S.boundary.space :=
    (S.identifies _ (shell hu)).mpr (mem_range_self _)
  have off {u : ℝ} (hu : u ∈ Icc l r) : γ u ∉ S.boundary.vertices := by
    intro vertex
    have owned : γ u ∈ S.mesh.vertices := S.subcomplex vertex
    exact (window hu).2 ⟨γ u,owned,by simpa only [γ,h.symm_apply_apply] using unorm hu⟩
  obtain ⟨s,hs,card,all⟩ := connected_subset_face (S.finite.subset S.subcomplex) dim
    ((isConnected_Icc lr).image γ cg.continuousOn) (image_subset_iff.mpr (fun _ hu => boundary hu))
    (Set.disjoint_left.mpr (by rintro _ ⟨u,hu,rfl⟩; exact off hu))
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp card
  have edge : segment ℝ a b ⊆ S.boundary.space := by
    simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using S.boundary.convexHull_subset_space hs
  have full (u : ℝ) (hu : u ∈ Icc l r) : γ u ∈ openSegment ℝ a b := by
    have hit := all (mem_image_of_mem γ hu)
    apply mem_openSegment_of_ne_left_right (x := a) (y := b) (z := γ u)
      (fun e => off hu (e ▸ vertex_of_face hs (by simp : a ∈ ({a,b}:Finset R3))))
      (fun e => off hu (e ▸ vertex_of_face hs (by simp : b ∈ ({a,b}:Finset R3))))
    simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using hit
  have left := left_mem_Icc.mpr lr
  obtain ⟨u,hu,eu⟩ := (openSegment_eq_image_lineMap ℝ a b ▸ full l left)
  have yS : γ l ∈ S.mesh.space := S.mesh.convexHull_subset_space (S.subcomplex hs) (all (mem_image_of_mem γ left))
  have ch := S.regular (γ l) yS (by simpa only [γ,h.symm_apply_apply] using shell left)
  have chart : ShellPointChart S.mesh.space (AffineMap.lineMap a b u) true := by
    rw [eu]
    simpa only [decide_eq_true (boundary left)] using ch
  have one := shell_incident_triangles S.mesh S.finite a b ab (S.subcomplex hs) hu true chart
  refine ⟨⟨a,b,ab,hs,one,full,?_⟩⟩
  let g (y : R3) := σ * read y
  have c : Continuous g := continuous_const.mul cr
  have ns : σ ≠ 0 := fun e => by simp [e] at unit
  have nz {y : R3} (hy : y ∈ segment ℝ a b) : g y ≠ 0 := by
    apply mul_ne_zero ns
    intro zero
    have norm := (polar y (edge hy)).2
    rw [clock (edge hy),axial_norm,zero,abs_zero] at norm
    exact (lt_irrefl _ norm)
  have good : 0 < g (γ l) := by
    change 0 < σ * (h.symm (h (axialPoint (σ*l)))) 1
    rw [h.symm_apply_apply]
    change 0 < σ*(σ*l)
    have ss : σ*σ=1 := by nlinarith [sq_abs σ,unit]
    rw [←mul_assoc,ss,one_mul]
    exact up left
  intro y hy
  change 0 < g y
  by_contra! neg
  have conn := ((convex_segment a b).isPreconnected.image g c.continuousOn).ordConnected
  have found := conn.out (mem_image_of_mem _ hy) (mem_image_of_mem _
    (openSegment_subset_segment ℝ a b (full l left))) (show (0:ℝ) ∈ Icc (g y) (g (γ l)) from ⟨neg,good.le⟩)
  obtain ⟨z,hz,ez⟩ := found
  exact nz hz ez

/-- The original polar connector traverses the complete closed subsegment
between any two prescribed radii in its window. -/
theorem PolarSeam.connector {h : R3 ≃ₜ R3} {S : MeasurableShell h} {σ l r : ℝ}
    (W : PolarSeam S σ l r) (ns : σ ≠ 0) {a b : ℝ} (ab : a ≤ b) (la : l ≤ a) (br : b ≤ r) :
    (fun t => h (axialPoint (σ*t))) '' Icc a b =
      segment ℝ (h (axialPoint (σ*a))) (h (axialPoint (σ*b))) := by
  refine image_interval_in_segment ab (continuous_polar_path h σ).continuousOn ?_ W.different ?_
  · intro x _ y _ eq
    exact mul_left_cancel₀ ns (congrArg (fun z : R3 => z 1) (h.injective eq))
  · intro u hu
    exact openSegment_subset_segment ℝ W.first W.last (W.inside u ⟨la.trans hu.1,hu.2.trans br⟩)

theorem PolarSeam.edge_subset {h : R3 ≃ₜ R3} {S : MeasurableShell h} {σ l r : ℝ}
    (W : PolarSeam S σ l r) : segment ℝ W.first W.last ⊆ S.boundary.space := by
  simpa only [Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using S.boundary.convexHull_subset_space W.edge

/-- The two old polar edges are disjoint even at their vertices. -/
theorem polar_seams_disjoint {h : R3 ≃ₜ R3} {S : MeasurableShell h} {l r : ℝ}
    (N : PolarSeam S (-1) l r) (P : PolarSeam S 1 l r) :
    Disjoint (segment ℝ N.first N.last) (segment ℝ P.first P.last) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  linarith [N.side x hx,P.side x hy]

/-- Each crosscut meets its two complete coarse polar edges exactly at the
corresponding start and finish. -/
theorem polar_seam_hits {h : R3 ≃ₜ R3} {S : MeasurableShell h} {l r c : ℝ}
    (N : PolarSeam S (-1) l r) (P : PolarSeam S 1 l r) (hc : c ∈ Icc l r) (f : ℝ → R3)
    (start : f 0 = h (axialPoint (-c))) (finish : f 1 = h (axialPoint c))
    (proper : Disjoint (f '' Ioo 0 1) S.boundary.space) :
    ∀ t ∈ Icc (0:ℝ) 1, (f t ∈ segment ℝ N.first N.last ↔ t = 0) ∧
      (f t ∈ segment ℝ P.first P.last ↔ t = 1) := by
  have n0 : f 0 ∈ segment ℝ N.first N.last := by
    rw [start]
    simpa only [neg_one_mul] using openSegment_subset_segment ℝ _ _ (N.inside _ hc)
  have p1 : f 1 ∈ segment ℝ P.first P.last := by
    rw [finish]
    simpa only [one_mul] using openSegment_subset_segment ℝ _ _ (P.inside _ hc)
  have sep := Set.disjoint_left.mp (polar_seams_disjoint N P)
  intro t ht
  rcases ht.1.eq_or_lt with e | lo
  · subst t
    exact ⟨iff_of_true n0 rfl,iff_of_false (sep n0) zero_ne_one⟩
  rcases ht.2.eq_or_lt with e | hi
  · subst t
    exact ⟨iff_of_false (fun hh => sep hh p1) one_ne_zero,iff_of_true p1 rfl⟩
  have off := Set.disjoint_left.mp proper (mem_image_of_mem f (show t ∈ Ioo 0 1 from ⟨lo,hi⟩))
  exact ⟨iff_of_false (fun hit => off (N.edge_subset hit)) lo.ne',iff_of_false (fun hit => off (P.edge_subset hit)) hi.ne⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
