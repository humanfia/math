-- From this LOT tree, o157/x0400 at aaf2016, Submission/Obl/Piccirillo__extendProperDiskAcrossCutBall/SurfaceHeight.lean.
-- Adapted from o150, session x0355, commit 4210663, Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/SurfaceHeight.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.SelectionMesh
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Flatten

open Set Filter Function Topology Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall

/-- A single ambient piecewise affine shear gives every direction in a finite
family of proper tangent spaces positive height. -/
theorem raise_directions {ι : Type*} [Finite ι] [Nonempty ι] (V : ι → Submodule ℝ R3)
    (small : ∀ i, V i ≠ ⊤) (p : R3) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ G p = 0 ∧
      ∀ i y, y-p ∈ V i → y ≠ p → 0 < G y 2 := by
  classical
  obtain ⟨q,hq⟩ := VertexShear.transverse_coordinates V small
  obtain ⟨k,hk⟩ := VertexShear.exists_raise (fun i => (V i).map q.toLinearMap) hq
  let a := (AffineEquiv.constVAdd ℝ R3 (-p)).trans q.toAffineEquiv
  let b := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  let G := (a.toContinuousAffineEquiv.toHomeomorph.trans (VertexShear.raise k)).trans b.toHomeomorph
  have aev (y : R3) : a y = q (y-p) := by change q (-p+y) = _; rw [sub_eq_add_neg,add_comm]
  have pf (s : ℝ) : Formulas (VertexShear.raise s) := by
    obtain ⟨F,hF⟩ := VertexShear.raise_formulas s
    refine ⟨F.image LinearMap.toAffineMap,fun y => ?_⟩
    obtain ⟨L,hL,eq⟩ := hF y
    exact ⟨_,Finset.mem_image_of_mem _ hL,eq⟩
  have sh : AffineCharts (VertexShear.raise k) := ⟨pf k,VertexShear.raise_symm k ▸ pf (-k)⟩
  have ac : AffineCharts a.toContinuousAffineEquiv.toHomeomorph :=
    ⟨Formulas.affine a.toAffineMap,Formulas.affine a.symm.toAffineMap⟩
  have bc : AffineCharts b.toHomeomorph := ⟨Formulas.affine b.toLinearEquiv.toLinearMap.toAffineMap,
    Formulas.affine b.symm.toLinearEquiv.toLinearMap.toAffineMap⟩
  refine ⟨G,(ac.trans sh).trans bc,?_,?_⟩
  · change b (VertexShear.raise k (a p)) = 0
    rw [aev,sub_self,map_zero,VertexShear.raise_zero,map_zero]
  · intro i y hy he
    change 0 < VertexShear.raise k (a y) 2
    rw [aev,VertexShear.raise_height]
    exact hk i _ ⟨y-p,hy,rfl⟩ ((map_ne_zero_iff _ q.injective).mpr (sub_ne_zero.mpr he))

set_option maxHeartbeats 450000 in
/-- The image of a parametrized polyhedral surface admits a positive-height
chart at any point where the parametrization has finite affine formulas. -/
theorem surface_image_height {S : Set R3} (T : Finset (Fin 3 → R3))
    (ind : ∀ t ∈ T, AffineIndependent ℝ t) (surface : S = ⋃ t ∈ T, convexHull ℝ (range t))
    (f : R3 → R3) (cont : ContinuousOn f S) {p : R3} (hp : p ∈ S)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (form : ∀ᶠ x in 𝓝 p, x ∈ S → ∃ L ∈ F, f x = L x) :
    ∃ G : R3 ≃ₜ R3, AffineCharts G ∧ G (f p) = 0 ∧
      ∀ᶠ y in 𝓝 p, y ∈ S → f y ≠ f p → 0 < G (f y) 2 := by
  classical
  obtain ⟨t,ht,_⟩ := mem_iUnion₂.mp (surface ▸ hp)
  obtain ⟨L,hL,_⟩ := form.self_of_nhds hp
  let : Nonempty (T × F) := ⟨(⟨t,ht⟩,⟨L,hL⟩)⟩
  let V (i : T × F) := (vectorSpan ℝ (range i.1.val)).map i.2.val.linear
  have small (i : T × F) : V i ≠ ⊤ := by
    have dim := Submodule.finrank_map_le i.2.val.linear (vectorSpan ℝ (range i.1.val))
    rw [(ind _ i.1.2).finrank_vectorSpan (by simp : Fintype.card (Fin 3) = 2+1)] at dim
    intro eq
    change Module.finrank ℝ (V i) ≤ 2 at dim
    rw [eq] at dim
    norm_num [R3] at dim
  obtain ⟨G,charts,gp,up⟩ := raise_directions V small (f p)
  have active (L : F) : ∀ᶠ x in 𝓝 p, x ∈ S → f x = L.val x → f p = L.val p := by
    by_cases h : f p = L.val p
    · exact .of_forall fun _ _ _ => h
    · apply eventually_nhdsWithin_iff.mp
      have ne := ((cont p hp).sub L.val.continuous_of_finiteDimensional.continuousWithinAt).eventually_ne (sub_ne_zero.mpr h)
      exact ne.mono fun _ hn he => (hn (sub_eq_zero.mpr he)).elim
  have incident (u : T) : ∀ᶠ x in 𝓝 p, x ∈ convexHull ℝ (range u.val) → p ∈ convexHull ℝ (range u.val) := by
    by_cases h : p ∈ convexHull ℝ (range u.val)
    · exact .of_forall fun _ _ => h
    · filter_upwards [((finite_range u.val).isCompact_convexHull ℝ).isClosed.isOpen_compl.mem_nhds h] with y hy
      exact fun he => (hy he).elim
  refine ⟨G,charts,gp,?_⟩
  filter_upwards [eventually_all.mpr active,eventually_all.mpr incident,form] with y hy hi hs
  intro hys hne
  obtain ⟨u,hu,huy⟩ := mem_iUnion₂.mp (surface ▸ hys)
  obtain ⟨M,hM,eq⟩ := hs hys
  have eqp := hy ⟨M,hM⟩ hys eq
  refine up (⟨u,hu⟩,⟨M,hM⟩) _ ?_ hne
  refine ⟨y-p,?_,?_⟩
  · change y-p ∈ vectorSpan ℝ (range u)
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan _ huy)
      (convexHull_subset_affineSpan _ (hi ⟨u,hu⟩ huy))
  rw [eq,eqp]
  exact M.linear_apply_vsub y p

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall
