-- Adapted from: here:o042
import Submission.Lib.CubicalNeighborhood.Boxes

namespace Submission.Lib.CubicalNeighborhood

open Set Filter Metric LeanEval.KnotTheory
open scoped Topology

/-- A half-space model for the germ of a set makes its frontier a surface. -/
theorem surface_of_halfSpace_charts {X : Type*} [TopologicalSpace X] (P : Set X)
    (hP : ∀ p ∈ frontier P, ∃ e : X ≃ₜ Coordinates,
      ∀ᶠ x in 𝓝 p, x ∈ P ↔ e x 0 ≤ 0) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier P)) := by
  classical
  suffices h : ∀ p : frontier P, ∃ c : OpenPartialHomeomorph (frontier P)
      (EuclideanSpace ℝ (Fin 2)), p ∈ c.source by
    choose c hc using h
    exact ⟨⟨range c, c, hc, mem_range_self⟩⟩
  intro p
  obtain ⟨e, hg⟩ := hP _ p.2
  obtain ⟨U, hU, ho, hpU⟩ := eventually_nhds_iff.mp hg
  let d : X → ℝ := fun x => e x 0
  have hlevel : frontier (d ⁻¹' Iic 0) = d ⁻¹' {0} := by
    have hd : IsOpenMap d := (isOpenMap_eval (X := fun _ : Fin 3 => ℝ) 0).comp e.isOpenMap
    rw [← hd.preimage_frontier_eq_frontier_preimage ((continuous_apply _).comp e.continuous),
      frontier_Iic]
  have hreg : P ∩ U = (d ⁻¹' Iic 0) ∩ U := by
    ext x
    exact and_congr_left (hU x)
  have hfr : frontier P ∩ U = (d ⁻¹' {0}) ∩ U := by
    rw [← frontier_inter_open_inter (s := P) ho, hreg, frontier_inter_open_inter ho, hlevel]
  have hl {x : X} (hx : x ∈ U) : x ∈ frontier P ↔ e x 0 = 0 := by
    simpa [hx, d] using Set.ext_iff.mp hfr x
  let π (x : X) : Fin 2 → ℝ := Fin.tail (e x)
  let j (y : Fin 2 → ℝ) : X := e.symm (Fin.cons 0 y)
  have hπ : Continuous π := continuous_pi fun i => (continuous_apply i.succ).comp e.continuous
  have hj : Continuous j := by
    refine e.symm.continuous.comp (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun k => ?_) i
    · exact continuous_const
    · exact continuous_apply k
  have hπj (y : Fin 2 → ℝ) : π (j y) = y := by simp [π, j]
  have hjπ (x : frontier P) (hx : x.val ∈ U) : j (π x.val) = x.val := by
    dsimp [j, π]
    rw [← (hl hx).mp x.2, Fin.cons_self_tail, e.symm_apply_apply]
  have hjfront {y : Fin 2 → ℝ} (hy : j y ∈ U) : j y ∈ frontier P :=
    (hl hy).mpr (by simp [j])
  let inv (y : Fin 2 → ℝ) : frontier P := if h : j y ∈ U then ⟨j y, hjfront h⟩ else p
  let c : OpenPartialHomeomorph (frontier P) (Fin 2 → ℝ) :=
    { toFun := fun x => π x
      invFun := inv
      source := Subtype.val ⁻¹' U
      target := j ⁻¹' U
      map_source' := fun {x} hx => by change j (π x.val) ∈ U; rwa [hjπ x hx]
      map_target' := fun {y} (hy : j y ∈ U) => by change (inv y).val ∈ U; simp [inv, hy]
      left_inv' := fun {x} hx => by
        have hy : j (π x.val) ∈ U := by rwa [hjπ x hx]
        exact Subtype.ext (by simpa only [inv, dite_eq_left hy] using hjπ x hx)
      right_inv' := fun {y} (hy : j y ∈ U) => by
        simp only [inv, dite_eq_left hy, hπj]
      open_source := ho.preimage continuous_subtype_val
      open_target := ho.preimage hj
      continuousOn_toFun := (hπ.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        apply continuous_induced_rng.mpr
        exact (hj.comp continuous_subtype_val).congr fun y =>
          by change j y.val = (inv y.val).val; simp only [inv, dite_eq_left (show j y.val ∈ U from y.property)] }
  let E := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  exact ⟨c.trans E.symm.toOpenPartialHomeomorph, by simpa [c] using hpU⟩

/-- The cubical neighborhood in Euclidean coordinates. -/
noncomputable def boxRegion (C : Finset Coordinates) (r : ℝ) : Set R3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' boxes C r

theorem exists_boxRegion {S U : Set R3} (hS : IsCompact S) (ho : IsOpen U) (hu : S ⊆ U) :
    ∃ (C : Finset Coordinates) (r : ℝ), 0 < r ∧
      S ⊆ interior (boxRegion C r) ∧ boxRegion C r ⊆ U ∧ IsCompact (boxRegion C r) ∧
      closure (interior (boxRegion C r)) = boxRegion C r ∧
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (frontier (boxRegion C r))) := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  obtain ⟨C, r, hr, hsep, hin, hout⟩ := choose_boxes (hS.image e.continuous)
    (e.isOpenMap _ ho) (image_mono hu)
  have hP : boxRegion C r = e ⁻¹' boxes C r := rfl
  have hcompact : IsCompact (boxes C r) :=
    C.finite_toSet.isCompact_biUnion fun c _ => isCompact_closedBall c r
  have hregular : closure (interior (boxes C r)) = boxes C r := by
    refine (hcompact.isClosed.closure_subset_iff.mpr interior_subset).antisymm ?_
    refine iUnion₂_subset fun c hc => ?_
    rw [← closure_ball c hr.ne']
    apply closure_mono
    apply interior_maximal _ isOpen_ball
    exact fun x hx => mem_iUnion₂.mpr ⟨c, hc, ball_subset_closedBall hx⟩
  refine ⟨C, r, hr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP, ← e.preimage_interior]
    exact fun x hx => hin (mem_image_of_mem e hx)
  · rw [hP]
    exact (preimage_mono hout).trans_eq (e.toEquiv.preimage_image _)
  · rw [hP]
    exact e.isCompact_preimage.mpr hcompact
  · rw [hP, ← e.preimage_interior, ← e.preimage_closure, hregular]
  · apply surface_of_halfSpace_charts
    intro p hp
    rw [hP, ← e.preimage_frontier] at hp
    obtain ⟨a, _, ha⟩ := boxes_chart C r hsep hp
    exact ⟨e.trans a, e.continuous.continuousAt.eventually ha⟩

end Submission.Lib.CubicalNeighborhood
