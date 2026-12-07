-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SquareCap.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.PeripheralTwist
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RelativeApproximation

/-! A fixed polyhedral disk model with a vertical collar and a square lid. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.PolyhedralRegions
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

/-- The sides and the lid together are the disk obtained from the boundary
of a rectangular solid by removing the interior of its bottom face. -/
def capSides : Set R3 := {x | ‖horizontal x‖ = 2 ∧ x 2 ∈ Icc 0 1}
def capLid : Set R3 := {x | ‖horizontal x‖ ≤ 2 ∧ x 2 = 1}
def squareCap : Set R3 := capSides ∪ capLid
def lowerSides : Set R3 := capSides ∩ {x | x 2 ≤ 1/2}

theorem cuts_half (L : R3 →ᵃ[ℝ] ℝ) : HasCutPlanes {x | 0 ≤ L x} :=
  ⟨{L},fun _ h _ hx _ hy => hy L (h (Finset.mem_singleton_self L)) hx⟩

theorem cuts_inter {S T : Set R3} (hS : HasCutPlanes S) (hT : HasCutPlanes T) :
    HasCutPlanes (S ∩ T) := by
  classical
  obtain ⟨F,hF⟩ := hS
  obtain ⟨G,hG⟩ := hT
  exact ⟨F ∪ G, fun A ha x hx => subset_inter (hF A (Finset.subset_union_left.trans ha) x hx.1)
    (hG A (Finset.subset_union_right.trans ha) x hx.2)⟩

private def coordForm (i : Fin 3) : R3 →ᵃ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap.toAffineMap

private theorem cuts_coord_ge (i : Fin 3) (r : ℝ) : HasCutPlanes {x : R3 | r ≤ x i} := by
  convert cuts_half (coordForm i - AffineMap.const ℝ R3 r) using 1
  ext x
  exact (sub_nonneg (b := r) (a := x i)).symm

private theorem cuts_coord_le (i : Fin 3) (r : ℝ) : HasCutPlanes {x : R3 | x i ≤ r} := by
  convert cuts_half (AffineMap.const ℝ R3 r - coordForm i) using 1
  ext x
  exact (sub_nonneg (b := x i) (a := r)).symm

private theorem cuts_coord_interval (i : Fin 3) (r s : ℝ) :
    HasCutPlanes {x : R3 | x i ∈ Icc r s} :=
  cuts_inter (cuts_coord_ge i r) (cuts_coord_le i s)

theorem cuts_coord_eq (i : Fin 3) (r : ℝ) : HasCutPlanes {x : R3 | x i = r} := by
  convert cuts_coord_interval i r r using 1
  ext x
  simp

theorem cuts_horizontal_le (r : ℝ) : HasCutPlanes {x : R3 | ‖horizontal x‖ ≤ r} := by
  convert cuts_inter (cuts_coord_interval 0 (-r) r) (cuts_coord_interval 1 (-r) r) using 1
  ext x
  change max |x 0| |x 1| ≤ r ↔ _
  simp [max_le_iff,abs_le]

theorem cuts_horizontal_ge (r : ℝ) : HasCutPlanes {x : R3 | r ≤ ‖horizontal x‖} := by
  convert ((cuts_coord_ge 0 r).union (cuts_coord_le 0 (-r))).union
    ((cuts_coord_ge 1 r).union (cuts_coord_le 1 (-r))) using 1
  ext x
  change r ≤ max |x 0| |x 1| ↔ _
  simp only [le_max_iff,le_abs,mem_union,mem_ofPred_eq]
  have neg (v : ℝ) : r ≤ -v ↔ v ≤ -r := by constructor <;> intro h <;> linarith
  simp only [neg]

theorem cuts_capSides : HasCutPlanes capSides := by
  have eq : {x : R3 | ‖horizontal x‖ = 2} =
      {x : R3 | ‖horizontal x‖ ≤ 2} ∩ {x : R3 | 2 ≤ ‖horizontal x‖} := by
    ext x
    exact le_antisymm_iff
  change HasCutPlanes ({x : R3 | ‖horizontal x‖ = 2} ∩ {x : R3 | x 2 ∈ Icc 0 1})
  rw [eq]
  exact cuts_inter (cuts_inter (cuts_horizontal_le _) (cuts_horizontal_ge _)) (cuts_coord_interval ..)

theorem cuts_capLid : HasCutPlanes capLid :=
  cuts_inter (cuts_horizontal_le 2) (cuts_coord_eq 2 1)

theorem closed_capSides : IsClosed capSides :=
  (isClosed_eq continuous_horizontal.norm continuous_const).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj 2).continuous)

theorem closed_capLid : IsClosed capLid :=
  (isClosed_le continuous_horizontal.norm continuous_const).inter
    (isClosed_eq (EuclideanSpace.proj 2).continuous continuous_const)

theorem compact_squareCap : IsCompact squareCap := by
  let q := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  apply (q.isCompact_preimage.mpr (isCompact_Icc (a := fun _ : Fin 3 => (-2:ℝ))
    (b := fun _ => (2:ℝ)))).of_isClosed_subset (closed_capSides.union closed_capLid)
  intro x hx
  have b : ‖horizontal x‖ ≤ 2 ∧ x 2 ∈ Icc (0:ℝ) 1 := by
    rcases hx with hs|hl
    · exact ⟨hs.1.le,hs.2⟩
    · exact ⟨hl.1,by rw [hl.2]; simp⟩
  obtain ⟨b0,b1⟩ := max_le_iff.mp (show max |x 0| |x 1| ≤ 2 from b.1)
  have bz : |x 2| ≤ 2 := by rw [abs_of_nonneg b.2.1]; linarith [b.2.2]
  constructor <;> intro i <;> fin_cases i
  all_goals first | exact (abs_le.mp b0).1 | exact (abs_le.mp b1).1 | exact (abs_le.mp bz).1
                  | exact (abs_le.mp b0).2 | exact (abs_le.mp b1).2 | exact (abs_le.mp bz).2

theorem compact_capSides : IsCompact capSides :=
  compact_squareCap.of_isClosed_subset closed_capSides subset_union_left

theorem compact_capLid : IsCompact capLid :=
  compact_squareCap.of_isClosed_subset closed_capLid subset_union_right

theorem compact_lowerSides : IsCompact lowerSides :=
  compact_capSides.inter_right (isClosed_le (EuclideanSpace.proj 2).continuous continuous_const)

theorem capSide_depth {x : R3} (hx : x ∈ capSides) : depth x = x 2 := by
  change max |‖horizontal x‖ - 2| |x 2| = x 2
  rw [hx.1,sub_self,abs_zero,abs_of_nonneg hx.2.1,max_eq_right hx.2.1]

theorem sides_in_tube : capSides ⊆ tube := fun _ hx =>
  (capSide_depth hx).trans_le hx.2.2

theorem core_in_sides : core ⊆ capSides := by
  intro x hx
  have h : max |‖horizontal x‖ - 2| |x 2| ≤ 0 := (show depth x = 0 from hx).le
  obtain ⟨hr,hz⟩ := max_le_iff.mp h
  exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hr),by rw [abs_nonpos_iff.mp hz]; simp⟩

/-- Read a point of the upper square as a point of the standard square disk. -/
def lidParameter : C(R3,Disk) :=
  ⟨fun x => ballRetract ((1/2 : ℝ) • horizontal x),
    continuous_ballRetract.comp ((continuous_const (y := (1/2:ℝ))).smul continuous_horizontal)⟩

private theorem half_horizontal (x : R3) :
    ‖(1/2 : ℝ) • horizontal x‖ = (1/2 : ℝ)*‖horizontal x‖ := by
  rw [norm_smul,Real.norm_of_nonneg (by norm_num)]

theorem lidParameter_on {x : R3} (hx : x ∈ capLid) :
    (lidParameter x).val = (1/2 : ℝ) • horizontal x := by
  apply ballRetract_of_norm_le
  rw [half_horizontal]
  linarith [hx.1]

theorem lidParameter_seam {x : R3} (hs : x ∈ capSides) (ht : x ∈ capLid) :
    ∃ z : Square, lidParameter x = includeSquare z ∧ (modelParallel z).val = x := by
  let z : Square := ⟨(1/2 : ℝ) • horizontal x,mem_sphere_zero_iff_norm.mpr (by
    rw [half_horizontal,hs.1]; norm_num)⟩
  refine ⟨z,Subtype.ext (lidParameter_on ht),?_⟩
  have hpoint : (modelParallel z).val = point z (0,1) := by
    change point z ((1 : ℝ) • ((0,1) : Plane)) = _
    rw [one_smul]
  rw [hpoint]
  apply PiLp.ext
  intro i
  fin_cases i
  · change (2+0) * ((1/2 : ℝ) * x 0) = x 0
    ring
  · change (2+0) * ((1/2 : ℝ) * x 1) = x 1
    ring
  · exact ht.2.symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
