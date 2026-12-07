-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/ProjectiveChains.lean.
-- Adapted from o004/x0003 7c25b66, Submission/Obl/Piccirillo__rankOneOfSliceBraid/ProjectiveChains.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.ArcFollowing
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.ProjectiveStar
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Piecewise

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Piccirillo__readOpenedGridByVertexMotions (Partition LinearOn PL Splittable)
open SaddleReading.SaddleGerm
open scoped unitInterval

noncomputable section

/-- The parameter is allowed to run nonlinearly along the segment. -/
def SegmentOn (f : ℝ → R3) (a b : ℝ) : Prop := f '' Icc a b = segment ℝ (f a) (f b)

theorem ArcChain.of_partition {R : R3 → R3 → Prop} {f : ℝ → R3} {a b : ℝ}
    (p : Partition (fun s t => R (f s) (f t) ∧ SegmentOn f s t) a b) :
    ArcChain R (f a) (f b) (f '' Icc a b) := by
  induction p with
  | single lt eq => exact .step ⟨eq.1,eq.2⟩
  | join u v ih jh =>
    rw [← Icc_union_Icc_eq_Icc u.lt.le v.lt.le,image_union]
    exact ih.join jh

theorem ArcChain.of_cuts {R : R3 → R3 → Prop} (f : ℝ → R3) {n : ℕ}
    (c : Fin (n+1) ↪o ℝ) (parts : ∀ i : Fin n, ArcChain R (f (c i.castSucc)) (f (c i.succ))
      (f '' Icc (c i.castSucc) (c i.succ))) :
    ArcChain R (f (c 0)) (f (c (Fin.last n))) (f '' Icc (c 0) (c (Fin.last n))) := by
  have all (j : Fin (n+1)) : ArcChain R (f (c 0)) (f (c j)) (f '' Icc (c 0) (c j)) := by
    induction j using Fin.induction with
    | zero =>
      simpa using (Lib.RelativeGraphBraiding.DirectedPath.point
        (edge := fun x y S => R x y ∧ S = segment ℝ x y) (f (c 0)))
    | succ i ih =>
      rw [← Icc_union_Icc_eq_Icc (c.monotone (Fin.zero_le i.castSucc)) (c.monotone i.castSucc_le_succ),image_union]
      exact ih.join (parts i)
  exact all _

private theorem linear_interpolate {f : ℝ → ℝ} {a b : ℝ} (h : LinearOn f a b) (ab : a ≤ b) {t : ℝ}
    (ht : t ∈ Icc 0 1) : f (lineMap a b t) = (1-t)*f a + t*f b := by
  have mem : lineMap a b t ∈ Icc a b := segment_eq_Icc ab ▸ lineMap_mem_segment ℝ a b ht
  obtain ⟨m,q,e⟩ := h
  rw [e _ mem,e _ ⟨le_rfl,ab⟩,e _ ⟨ab,le_rfl⟩,lineMap_apply_ring']
  ring

/-- Positive homogeneous coordinates affine on an interval describe exactly
one oriented straight segment after division by the last coordinate. -/
theorem projective_segment_on {N : ℝ → R3} {D : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (coords : ∀ i, LinearOn (fun t => N t i) a b) (denom : LinearOn D a b)
    (positive : ∀ s ∈ Icc a b, 0 < D s) :
    SegmentOn (fun t => (D t)⁻¹ • N t) a b := by
  let x := D a
  let y := D b
  have px : 0 < x := positive a ⟨le_rfl,ab⟩
  have py : 0 < y := positive b ⟨ab,le_rfl⟩
  let d (t : ℝ) := (1-t)*x + t*y
  let k (t : ℝ) := t*y/(d t)
  have pd {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < d t := by
    rw [show d t = D (lineMap a b t) from (linear_interpolate denom ab ht).symm]
    exact positive _ (segment_eq_Icc ab ▸ lineMap_mem_segment ℝ a b ht)
  have zero : k 0 = 0 := by simp [k]
  have one : k 1 = 1 := by simp [k,d,py.ne']
  have sur : k '' Icc 0 1 = Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      refine ⟨div_nonneg (mul_nonneg ht.1 py.le) (pd ht).le,(div_le_one (pd ht)).mpr ?_⟩
      dsimp [d]; linarith [mul_nonneg (sub_nonneg.mpr ht.2) px.le]
    · have cd : Continuous d := by dsimp [d]; fun_prop
      have ck : ContinuousOn k (Icc 0 1) := (continuous_id.mul continuous_const).continuousOn.div
        cd.continuousOn (fun t ht => (pd ht).ne')
      simpa only [zero,one] using intermediate_value_Icc (a := (0:ℝ)) (b := 1) zero_le_one ck
  let v (t : ℝ) := (D t)⁻¹ • N t
  have maps {t : ℝ} (ht : t ∈ Icc 0 1) : v (lineMap a b t) = lineMap (v a) (v b) (k t) := by
    have val : N (lineMap a b t) = (1-t) • N a + t • N b := by
      ext i; exact linear_interpolate (coords i) ab ht
    have e : D (lineMap a b t) = d t := linear_interpolate denom ab ht
    have c₀ : (d t)⁻¹*(1-t) = (1-k t)*x⁻¹ := by
      dsimp only [k]; field_simp [(pd ht).ne',px.ne']; dsimp only [d]; ring
    have c₁ : (d t)⁻¹*t = k t*y⁻¹ := by
      dsimp only [k]; field_simp [(pd ht).ne',py.ne']
    change (D (lineMap a b t))⁻¹ • N (lineMap a b t) = lineMap (x⁻¹ • N a) (y⁻¹ • N b) (k t)
    rw [val,e,lineMap_apply_module,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,c₀,c₁]
  change v '' Icc a b = segment ℝ (v a) (v b)
  rw [←segment_eq_Icc ab,segment_eq_image_lineMap,segment_eq_image_lineMap,image_image]
  conv_rhs => rw [←sur,image_image]
  exact image_congr fun _ ht => maps ht

/-- A positive common piecewise affine denominator preserves the existence
of finite directed segment subdivisions. -/
theorem projective_partition (N : ℝ → R3) (D : ℝ → ℝ) (coords : ∀ i, PL (fun s => N s i))
    (denom : PL D) (positive : ∀ s, 0 < D s) : Splittable (SegmentOn (fun s => (D s)⁻¹ • N s)) := by
  have pieces := Piccirillo__readOpenedGridByVertexMotions.Splittable.all coords
    (fun _ => Piccirillo__readOpenedGridByVertexMotions.LinearOn.localize _)
  have res : Piccirillo__readOpenedGridByVertexMotions.IntervalLocal
      (fun a b => ∀ i, LinearOn (fun s => N s i) a b) :=
    fun H l r i => Piccirillo__readOpenedGridByVertexMotions.LinearOn.localize _ (H i) l r
  intro a b ab
  exact (pieces.and denom res a b ab).bind (fun _ _ _ _ lt h =>
    .single lt (projective_segment_on lt.le h.1 h.2 (fun t _ => positive t)))

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
