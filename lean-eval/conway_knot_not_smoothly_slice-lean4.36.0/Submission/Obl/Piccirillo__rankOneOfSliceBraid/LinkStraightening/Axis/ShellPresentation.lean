-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ShellPresentation.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarSeams
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CoarseValence
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.FaceTiling
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RefinedFaceCuts

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds)

/-- A family of physical crosscuts on one fixed shell, measured on a common
refinement. Both marked sides use the same interval of true source radii. -/
structure ShellCuts {h : R3 ≃ₜ R3} (S : MeasurableShell h) (n : ℕ) where
  m : MeasuredLevels S.marks S.mesh.space (polarMark h S.width)
    (fun y => ‖h.symm y‖) S.radius S.vertexRadii (1-S.width) 1 n
  cuts : SurfaceCuts S.mesh n
  l : ℝ
  r : ℝ
  ordered : l < r
  window : Icc l r ⊆ Ioo (1-S.width) 1 \ S.vertexRadii
  margin : ∀ i, l < m.level i-m.error ∧ m.level i+m.error < r
  neg : PolarSeam S (-1) l r
  pos : PolarSeam S 1 l r
  start : ∀ i, cuts.path i 0 = h (axialPoint (-(m.level i)))
  finish : ∀ i, cuts.path i 1 = h (axialPoint (m.level i))
  inside : ∀ i, MapsTo (cuts.path i) (Icc 0 1) S.mesh.space
  level : ∀ i t, t ∈ Icc (0:ℝ) 1 → m.height (cuts.path i t) = m.level i
  proper : ∀ i, Disjoint (cuts.path i '' Ioo 0 1) S.boundary.space

theorem MeasurableShell.surface_cuts {h : R3 ≃ₜ R3} (S : MeasurableShell h)
    (dim : ∀ s ∈ S.mesh.faces, s.card ≤ 3)
    (polar : ∀ y ∈ S.boundary.space, h.symm y ∈ range axialPoint ∧ 0 < ‖h.symm y‖)
    (n : ℕ) : Nonempty (ShellCuts S n) := by
  classical
  obtain ⟨m,p,_,spec⟩ := S.sample_crosscuts shell_edge_parity n
  obtain ⟨l,r,lr,window,margin⟩ := m.common_window
  obtain ⟨N⟩ := S.polar_seam polar lr.le window (-1) (by norm_num)
  obtain ⟨P⟩ := S.polar_seam polar lr.le window 1 (by norm_num)
  have center (i : Fin n) : m.level i ∈ Icc l r :=
    ⟨by linarith [(margin i).1,m.pos],by linarith [(margin i).2,m.pos]⟩
  have inside (i : Fin n) : MapsTo (p i) (Icc 0 1) S.mesh.space :=
    fun _ ht => m.space ▸ ((spec i).2.2.2.2.2.1 ht).1
  have level (i : Fin n) (t : ℝ) (ht : t ∈ Icc 0 1) : m.height (p i t) = m.level i :=
    ((spec i).2.2.2.2.2.1 ht).2
  have off (i : Fin n) (t : ℝ) (ht : t ∈ Icc 0 1) : p i t ∉ S.mesh.vertices :=
    fun hv => (m.window i (Ioo_subset_Icc_self (m.measured_band i (inside i ht) (level i t ht)))).2
      (mem_image_of_mem _ hv)
  have mark (s : Finset R3) (hs : s ∈ S.mesh.faces) :
      ∃ J : Mesh, J ≤ m.K ∧ J.space = convexHull ℝ (s : Set R3) := by
    obtain ⟨sub,eq⟩ := m.mark (some ⟨s,hs⟩)
    exact ⟨_,sub,eq.trans (inter_eq_right.mpr (S.mesh.convexHull_subset_space hs))⟩
  have start (i : Fin n) : p i 0 ∈ edgeSkeleton S.mesh := by
    refine ⟨_,_,S.subcomplex N.edge,?_⟩
    rw [(spec i).2.2.1]
    simpa only [neg_one_mul] using openSegment_subset_segment ℝ _ _ (N.inside _ (center i))
  have finish (i : Fin n) : p i 1 ∈ edgeSkeleton S.mesh := by
    refine ⟨_,_,S.subcomplex P.edge,?_⟩
    rw [(spec i).2.2.2.1]
    simpa only [one_mul] using openSegment_subset_segment ℝ _ _ (P.inside _ (center i))
  have mono : StrictMono m.level := fun i j ij => by linarith [m.separated i j ij,m.pos]
  have dis (i j : Fin n) (ij : i ≠ j) : Disjoint (p i '' Icc 0 1) (p j '' Icc 0 1) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    exact ij (mono.injective ((level i u hu).symm.trans ((congrArg m.height eq.symm).trans (level j v hv))))
  let D : SurfaceCuts S.mesh n :=
    ⟨p,fun i => (face_gaps_of_refinement S.finite dim m.finite mark m.affine (m.regular i)
       (spec i).1 (spec i).2.2.2.2.1 (inside i) (level i) (off i)).some,
      fun i => (spec i).1, fun i => (spec i).2.1, fun i => (spec i).2.2.2.2.1,
      start,finish,off,dis⟩
  exact ⟨⟨m,D,l,r,lr,window,margin,N,P,fun i => (spec i).2.2.1,fun i => (spec i).2.2.2.1,
    inside,level,fun i => (spec i).2.2.2.2.2.2⟩⟩

theorem exists_shell_cuts (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1)))
    (pos : PLAt h (axialPoint 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : MeasurableShell h, S.width ≤ δ ∧
      (∀ p q : R3, p ≠ q → ({p,q} : Finset R3) ∈ S.mesh.faces → (thirds S.mesh p q).ncard ≤ 2) ∧
      ∀ n : ℕ, Nonempty (ShellCuts S n) := by
  obtain ⟨S⟩ := exists_measurable_shell h neg pos
  obtain ⟨T,w,dim,polar,deg⟩ := S.restrict_with_polar_valence hδ
  exact ⟨T,w,deg,T.surface_cuts dim polar⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
