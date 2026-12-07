import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.AffineWall
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PreparedMeridian

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Geometry Topology Filter LeanEval.KnotTheory
open Lib.PolyhedralRegions Lib.CubicalNeighborhood Lib.PolyhedralPairs
open Piccirillo__collarTriangulatedRegion (Formulas)

theorem inverse_germ (h : R3 ≃ₜ R3) {x : R3} (hx : AffineGerm h x) : AffineGerm h.symm (h x) := by
  obtain ⟨c,r,_,inside,good,compact,reg,_⟩ := exists_boxRegion (isCompact_singleton (x := x))
    (affineGerm_open h) (singleton_subset_iff.mpr hx)
  let B := boxRegion c r
  obtain ⟨F,form⟩ := formulas_on_compact h compact (fun _ hy => good hy)
  let H := h.image B
  obtain ⟨G,agree⟩ := inverse_formulas_of_regular_source H compact reg F (fun y => form y.val y.property)
  refine ⟨G,?_⟩
  have ev := (h.isOpenMap _ (isOpen_interior (s := B))).mem_nhds (mem_image_of_mem h (inside (mem_singleton x)))
  filter_upwards [ev] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  obtain ⟨L,hL,eq⟩ := agree (H ⟨z,interior_subset hz⟩)
  rw [H.symm_apply_apply] at eq
  exact ⟨L,hL,(h.symm_apply_apply z).trans eq⟩

private theorem formulas_after_germ (g : R3 → R3) {f : R3 → R3} (fg : Formulas g) {x : R3}
    (good : AffineGerm f x) : AffineGerm (g ∘ f) x := by
  classical
  obtain ⟨F,ef⟩ := good
  obtain ⟨G,eg⟩ := fg
  refine ⟨Finset.image₂ AffineMap.comp G F,?_⟩
  filter_upwards [ef] with y hy
  obtain ⟨A,hA,a⟩ := hy
  obtain ⟨B,hB,b⟩ := eg (f y)
  exact ⟨B.comp A,Finset.mem_image₂.mpr ⟨B,hB,A,hA,rfl⟩,b.trans (congrArg B a)⟩

/-- A physical mesh patch on which a single ambient coordinate change makes
the wall planar. Its individual simplices carry affine formulas for the chart. -/
structure WallPatch (P : Set R3) where
  chart : R3 ≃ₜ R3
  normal : R3 →ᵃ[ℝ] ℝ
  nonzero : normal.linear ≠ 0
  mesh : SimplicialComplex ℝ R3
  finite : mesh.faces.Finite
  affine : ∀ s ∈ mesh.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn chart A (convexHull ℝ (s : Set R3))
  models : ∀ y ∈ mesh.space, (y ∈ P ↔ 0 ≤ normal (chart y)) ∧ (y ∈ frontier P ↔ normal (chart y) = 0)

namespace PreparedMeridian
variable {D B U : Set R3} {h : R3 ≃ₜ R3} (A : PreparedMeridian D B U h)

theorem patch_agrees {y : R3} (hy : y ∈ A.wallPatch) :
    (y ∈ A.side ↔ y ∈ h '' B) ∧ (y ∈ frontier A.side ↔ y ∈ frontier (h '' B)) := by
  have eq : A.side ∩ A.wallPatch = (h '' B) ∩ A.wallPatch := by
    exact Subset.antisymm (inter_subset_inter_left _ (A.within.trans inter_subset_left))
      (fun _ hx => ⟨A.sameSide hx,hx.2⟩)
  have fr : frontier A.side ∩ A.wallPatch = frontier (h '' B) ∩ A.wallPatch := by
    rw [← frontier_inter_open_inter A.openPatch,eq,frontier_inter_open_inter A.openPatch]
  exact ⟨⟨fun hz => (eq.subset ⟨hz,hy⟩).1,fun hz => (eq.symm.subset ⟨hz,hy⟩).1⟩,
    ⟨fun hz => (fr.subset ⟨hz,hy⟩).1,fun hz => (fr.symm.subset ⟨hz,hy⟩).1⟩⟩

end PreparedMeridian

/-- Triangulate one physical wall chart on a compact neighborhood. -/
private theorem wall_patch_of_germ {P : Set R3} (e : R3 ≃ₜ R3) (l : R3 →ᵃ[ℝ] ℝ) (nz : l.linear ≠ 0)
    {x : R3} (germ : AffineGerm e x)
    (model : ∀ᶠ y in 𝓝 x, (y ∈ P ↔ 0 ≤ l (e y)) ∧ (y ∈ frontier P ↔ l (e y) = 0)) :
    ∃ C : WallPatch P, x ∈ interior C.mesh.space := by
  obtain ⟨W,inside,opened,wx⟩ := eventually_nhds_iff.mp model
  let V := W ∩ {y | AffineGerm e y}
  obtain ⟨c,r,_,xin,good,compact,_,_⟩ := exists_boxRegion (isCompact_singleton (x := x))
    (opened.inter (affineGerm_open e)) (singleton_subset_iff.mpr (show x ∈ V from ⟨wx,germ⟩))
  obtain ⟨F,cut,_⟩ := boxRegion_cuts c r
  have poly : HasCutPlanes (boxRegion c r) := ⟨F,fun T hT z hz w hw => cut z hz w (fun l hl => hw l (hT hl))⟩
  have disp := scaled_displacement_of_germs e e.continuous compact (fun _ hz => (good hz).2)
  obtain ⟨M,finite,space,forms,_⟩ := disp.triangulation compact poly (fun _ : Unit => boxRegion c r)
    (fun _ => Subset.rfl) (fun _ => poly)
  refine ⟨⟨e,l,nz,M,finite,forms,fun y hy => inside y (good (space.subset hy)).1⟩,?_⟩
  simpa [space] using xin (mem_singleton x)

/-- The whole singular rim can be marked by finitely many physical
triangulated wall charts before selecting the lifted regular neighborhood. -/
theorem meridian_wall_atlas {D U : Set R3} (b : AffineBasis (Fin 4) ℝ R3) (h : R3 ≃ₜ R3)
    (A : PreparedMeridian D (solid b) U h) (hd : IsCompact D)
    (germs : ∀ x ∈ D ∩ frontier (solid b), AffineGerm h x) :
    ∃ (n : ℕ) (C : Fin n → WallPatch A.side),
      A.flatDisk '' (D ∩ frontier (solid b)) ⊆ ⋃ i, interior (C i).mesh.space := by
  classical
  let R := A.flatDisk '' (D ∩ frontier (solid b))
  have comp : IsCompact R := (hd.inter_right isClosed_frontier).image A.flatDisk.continuous
  have each (y : R) : ∃ C : WallPatch A.side, y.val ∈ interior C.mesh.space := by
    obtain ⟨x,hx,ex⟩ := y.property
    have center : h x = y.val := (A.fixed (A.rimInCollar hx)).symm.trans ex
    obtain ⟨g,l,fg,_,nz,models⟩ := tetrahedral_wall_chart b hx.2
    let e := h.symm.trans g
    have good : AffineGerm e (h x) := formulas_after_germ g fg (inverse_germ h (germs x hx))
    have ev : ∀ᶠ z in 𝓝 (h x), (h.symm z ∈ solid b ↔ 0 ≤ l (e z)) ∧
        (h.symm z ∈ frontier (solid b) ↔ l (e z) = 0) := by
      have t : Tendsto h.symm (𝓝 (h x)) (𝓝 x) := by simpa using h.symm.continuous.tendsto (h x)
      exact t.eventually models
    have patch := A.openPatch.mem_nhds (A.original (mem_image_of_mem h hx.1))
    rw [← center]
    apply wall_patch_of_germ e l nz good
    filter_upwards [ev,patch] with z hz zp
    obtain ⟨side,front⟩ := A.patch_agrees zp
    have read (S : Set R3) : z ∈ h '' S ↔ h.symm z ∈ S := by rw [h.image_eq_preimage_symm]; rfl
    rw [← h.image_frontier] at front
    exact ⟨side.trans ((read _).trans hz.1),front.trans ((read _).trans hz.2)⟩
  choose C around using each
  obtain ⟨I,cover⟩ := comp.elim_finite_subcover (fun i : R => interior (C i).mesh.space)
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,around ⟨x,hx⟩⟩)
  let e := Fintype.equivFin I
  refine ⟨_,fun i => C (e.symm i).val,?_⟩
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (cover hx)
  exact mem_iUnion.mpr ⟨e ⟨i,hi⟩,by simpa using hx⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
