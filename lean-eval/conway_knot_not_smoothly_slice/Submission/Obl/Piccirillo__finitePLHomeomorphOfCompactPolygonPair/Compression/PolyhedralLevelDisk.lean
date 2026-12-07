-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PolyhedralLevelDisk.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.MarkedCarriers
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.AffineDiskTower

/-! Polyhedral coordinates for a one-sided disk whose rim is essential in
a marked level. A finite simplicial approximation preserves that obstruction
and stays inside the specified open neighborhood of the original disk. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

def flatDiskChart : Disk ≃ₜ flatSquare 2 where
  toFun w := ⟨planeInclusion ((2:ℝ) • w.val), by
    constructor
    · rw [horizontal_planeInclusion, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith [mem_closedBall_zero_iff.mp w.property]
    · rfl⟩
  invFun x := ⟨(1/2:ℝ) • horizontal x.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [x.property.1])⟩
  left_inv w := by
    apply Subtype.ext
    change (1/2:ℝ) • horizontal (planeInclusion ((2:ℝ) • w.val)) = w.val
    rw [horizontal_planeInclusion, smul_smul]
    norm_num
  right_inv x := by
    apply Subtype.ext
    change planeInclusion ((2:ℝ) • (1/2:ℝ) • horizontal x.val) = x.val
    rw [smul_smul]
    norm_num
    exact planeInclusion_horizontal x.property.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact planeInclusion.continuous_of_finiteDimensional.comp (continuous_subtype_val.const_smul (2:ℝ))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_horizontal.comp continuous_subtype_val).const_smul (1/2:ℝ)

/-- Finite affine replacement in an arbitrary ambient chart taking both
the level and its selected side to polyhedra. The new rim is still essential
in the original level, with its entire motion contained in that level. -/
theorem affine_disk_in_level_side (e : R3 ≃ₜ R3) (S M : Set R3)
    (cuts : HasCutPlanes (e '' S)) (cutM : HasCutPlanes (e '' M))
    {O : Set R3} (openO : IsOpen O) (d : C(Disk,R3))
    (inside : range d ⊆ O) (side : range d ⊆ M) (rim : ∀ z, d (includeSquare z) ∈ S)
    (essential : ¬∃ c : C(Disk,S), ∀ z, (c (includeSquare z)).val = d (includeSquare z)) :
    ∃ (K : SimplicialComplex ℝ R3) (g : C(R3,R3)), K.faces.Finite ∧ K.space = flatSquare 2 ∧
      (∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn g A (convexHull ℝ (s : Set R3))) ∧
      MapsTo g (flatSquare 2) (e '' O) ∧ MapsTo g (flatSquare 2) (e '' M) ∧
      (∀ z : Square, e.symm (g (flatDiskChart (includeSquare z)).val) ∈ S) ∧
      ¬∃ c : C(Disk,S), ∀ z, (c (includeSquare z)).val = e.symm (g (flatDiskChart (includeSquare z)).val) := by
  let : TietzeExtension.{0,0} R3 := TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  let input : C(flatSquare 2,R3) := ⟨fun x => e (d (flatDiskChart.symm x)),
    e.continuous.comp (d.continuous.comp flatDiskChart.symm.continuous)⟩
  obtain ⟨h,extend⟩ := input.exists_restrict_eq (compact_flatSquare 2).isClosed
  have values (z : Disk) : h (flatDiskChart z).val = e (d z) := by
    have atz := congrArg (fun g : C(flatSquare 2,R3) => g (flatDiskChart z)) extend
    exact atz.trans (congrArg (fun w => e (d w)) (flatDiskChart.symm_apply_apply z))
  have all (x : flatSquare 2) : h x.val = e (d (flatDiskChart.symm x)) :=
    congrArg (fun g : C(flatSquare 2,R3) => g x) extend
  let marks (i : Bool) := if i then e '' S else e '' M
  have cut (i : Bool) : HasCutPlanes (marks i) := by cases i <;> simp [marks, cuts, cutM]
  obtain ⟨K,g,fin,space,aff,pathO,path⟩ := approximate_preserving_polyhedra marks cut
    (compact_flatSquare 2) (cuts_flatSquare 2) (e.isOpenMap O openO) h (by
      intro x hx
      rw [all ⟨x,hx⟩]
      exact mem_image_of_mem e (inside (mem_range_self _)))
  have physical {x : R3} {D : Set R3} (hx : x ∈ e '' D) : e.symm x ∈ D := by
    obtain ⟨v,hv,rfl⟩ := hx
    simpa using hv
  have pathRim (z : Square) : segment ℝ (e (d (includeSquare z)))
      (g (flatDiskChart (includeSquare z)).val) ⊆ e '' S := by
    rw [← values]
    apply path true _ (flatDiskChart (includeSquare z)).property
    change h _ ∈ e '' S
    rw [values]
    exact mem_image_of_mem e (rim z)
  let source : C(Square,Disk) := ⟨includeSquare,continuous_subtype_val.subtype_mk _⟩
  let a := d.comp source
  let b : C(Square,R3) := ⟨fun z => e.symm (g (flatDiskChart (includeSquare z)).val),
    e.symm.continuous.comp (g.continuous.comp (continuous_subtype_val.comp
      (flatDiskChart.continuous.comp source.continuous)))⟩
  refine ⟨K,g,fin,space,aff,fun x hx => pathO x hx (right_mem_segment ℝ _ _),?_,
    fun z => physical (pathRim z (right_mem_segment ℝ _ _)), ?_⟩
  · intro x hx
    apply path false x hx _ (right_mem_segment ℝ _ _)
    change h x ∈ e '' M
    rw [all ⟨x,hx⟩]
    exact mem_image_of_mem e (side (mem_range_self _))
  · apply essential_of_rim_segments S e a b _ essential
    intro z
    change segment ℝ (e (d (includeSquare z))) (e (e.symm _)) ⊆ _
    rw [e.apply_symm_apply]
    exact pathRim z

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
