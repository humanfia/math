-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/VertexBlock.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CriticalBlock
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TangentChart
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Flatten

open Set Filter Metric Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Topology
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

private noncomputable def coordinates3 : Submission.Obl.Piccirillo__collarTriangulatedRegion.Coordinates ≃ₗ[ℝ] R3 where
  toFun p := WithLp.toLp 2 ![p.1.1,p.1.2,p.2]
  invFun p := ((p 0,p 1),p 2)
  left_inv _ := rfl
  right_inv p := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

/-- The germ of a triangulated surface boundary and its specified closed
side are simultaneously cones in homogeneous two-sided PL coordinates. -/
theorem surface_cone {P : Set R3} (hr : closure (interior P) = P)
    (B : SimplicialComplex ℝ R3) (hB : B.faces.Finite) (hs : B.space = frontier P)
    (hat : Nonempty (ChartedSpace ModelPlane (frontier P))) (p : R3) (hp : p ∈ frontier P) :
    ∃ (g : R3 ≃ₜ R3) (r : ℝ), AffineCharts g ∧ g 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, g (t • x) = t • g x) ∧ 0 < r ∧
      ∀ x ∈ ball (0:R3) r, (x+p ∈ P ↔ 0 ≤ g x 2) ∧ (x+p ∈ frontier P ↔ g x 2 = 0) := by
  obtain ⟨T,ht⟩ := patch_of_planeGerm hr hp (frontier_planeGerm P B hr hat hB hs p hp)
  have inbox (x : R3) (hx : 0 < T.height x) : T.coord x ∈ patchBox T.radius := by
    by_contra hn
    exact hx.ne' (tent_of_not_box T.pos hn)
  have top : (T.coord p).2 = 0 := (T.edge _ (inbox _ ht)).mp (by simpa using hp)
  let J := coordinates3.toContinuousLinearEquiv.toHomeomorph
  have hJ : AffineCharts J := ⟨Formulas.affine coordinates3.toLinearMap.toAffineMap,
    Formulas.affine coordinates3.symm.toLinearMap.toAffineMap⟩
  let e := T.coord.trans J
  obtain ⟨g,hg,hg0,hom,hnear⟩ := tangent_chart e (T.formulas.trans hJ) p
  have hy : Tendsto (fun x : R3 => x+p) (𝓝 0) (𝓝 p) := by
    have h : Continuous (fun x : R3 => x+p) := continuous_id.add continuous_const
    simpa only [zero_add] using (h.continuousAt (x := 0)).tendsto
  have hh := (T.continuous_height.continuousAt.tendsto.comp hy).eventually (lt_mem_nhds ht)
  have germ : ∀ᶠ x in 𝓝 (0:R3), (x+p ∈ P ↔ 0 ≤ g x 2) ∧ (x+p ∈ frontier P ↔ g x 2 = 0) := by
    filter_upwards [hh,hnear] with x htx he
    have hz : g x 2 = (T.coord (x+p)).2 := by
      rw [he]
      change (T.coord (x+p)).2 - (T.coord p).2 = _
      rw [top,sub_zero]
    rw [hz]
    simpa only [Homeomorph.symm_apply_apply] using
      And.intro (T.half _ (inbox (x+p) htx)) (T.edge _ (inbox (x+p) htx))
  obtain ⟨r,hr',hsub⟩ := Metric.mem_nhds_iff.mp germ
  exact ⟨g,r,hg,hg0,hom,hr',fun _ hx => hsub hx⟩

/-- Every sufficiently small convex polyhedral block about a boundary
point, of arbitrary aspect ratio, has a standard tetrahedral halfspace
model. The global PL chart marks both the solid and its boundary disk. -/
theorem vertex_block {P : Set R3} (hr : closure (interior P) = P)
    (B : SimplicialComplex ℝ R3) (hB : B.faces.Finite) (hs : B.space = frontier P)
    (hat : Nonempty (ChartedSpace ModelPlane (frontier P))) (p : R3) (hp : p ∈ frontier P) :
    ∃ r : ℝ, 0 < r ∧ ∀ W : Finset ConvexPolytope.Wall, IsCompact (ConvexPolytope.body W) →
      ConvexPolytope.body W ⊆ ball (0:R3) r →
      ∃ (b : AffineBasis (Fin 4) ℝ R3) (E : R3 ≃ₜ R3), (0:R3) ∈ interior (solid b) ∧
        AffineCharts E ∧ (∀ x, E x - p ∈ ConvexPolytope.body W ↔ x ∈ solid b) ∧
        ∀ x ∈ solid b, (E x ∈ P ↔ 0 ≤ x 2) ∧ (E x ∈ frontier P ↔ x 2 = 0) := by
  obtain ⟨g,r,hg,g0,hom,hr',hh⟩ := surface_cone hr B hB hs hat p hp
  refine ⟨r,hr',fun W wc wh => ?_⟩
  obtain ⟨b,E,hb,hE,hh'⟩ := ambient_conical_block p W wc g hg g0 hom
  refine ⟨b,E,hb,hE,fun x => (hh' x).1,fun x hx => ?_⟩
  have h := hh (E x-p) (wh ((hh' x).1.mpr hx))
  rw [sub_add_cancel] at h
  have hz : g (E x-p) 2 = 0 ↔ x 2 = 0 := by
    rw [le_antisymm_iff,le_antisymm_iff,(hh' x).2.1,(hh' x).2.2]
  exact ⟨h.1.trans (hh' x).2.1,h.2.trans hz⟩

/-- The solid inside the small block has an intrinsic ball chart with
finite affine formulas in both directions. -/
theorem intrinsic_vertex_block {P : Set R3} (hr : closure (interior P) = P)
    (B : SimplicialComplex ℝ R3) (hB : B.faces.Finite) (hs : B.space = frontier P)
    (hat : Nonempty (ChartedSpace ModelPlane (frontier P))) (p : R3) (hp : p ∈ frontier P) :
    ∃ r : ℝ, 0 < r ∧ ∀ W : Finset ConvexPolytope.Wall, IsCompact (ConvexPolytope.body W) →
      ConvexPolytope.body W ⊆ ball (0:R3) r →
      ∃ (b : AffineBasis (Fin 4) ℝ R3)
        (e : solid b ≃ₜ (P ∩ {x | x-p ∈ ConvexPolytope.body W} : Set R3)), ChartFormulas e ∧ ChartFormulas e.symm := by
  obtain ⟨g,r,hg,g0,hom,hr',hh⟩ := surface_cone hr B hB hs hat p hp
  exact ⟨r,hr',fun W wc wh => chart_conical_block p W wc g hg g0 hom (fun x hx => (hh x (wh hx)).1)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
