-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PolarSegments.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PointModel
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SupportedTrace

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology

/-- The restriction of a finite-affine ambient germ to each outgoing ray
has one affine scalar formula, including the initial point. -/
theorem affine_initial_ray (h : R3 ≃ₜ R3) {p : R3} (pl : PLAt h p) (v : R3) :
    ∃ (r : ℝ) (A : ℝ →ᵃ[ℝ] R3), 0 < r ∧
      ∀ t ∈ Icc 0 r, h (t • v+p) = A t := by
  obtain ⟨M,_,_,hom,near⟩ := conical_point_chart h p pl
  let f (t : ℝ) := t • v
  have cf : Continuous f := continuous_id.smul continuous_const
  have tend : Tendsto f (𝓝 0) (𝓝 0) := by simpa [f] using cf.tendsto 0
  obtain ⟨r,hr,good⟩ := Metric.mem_nhds_iff.mp (near.comp_tendsto tend)
  let A := (LinearMap.toSpanSingleton ℝ R3 (M v)).toAffineMap + AffineMap.const ℝ ℝ (h p)
  refine ⟨r/2,A,half_pos hr,fun t ht => ?_⟩
  have mem : t ∈ ball 0 r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    linarith [ht.2]
  have eq : M (t • v) = h (t • v+p)-h p := good mem
  change h (t • v+p) = t • M v+h p
  rw [← hom _ ht.1,eq,sub_add_cancel]

theorem straight_polar_segments (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1)))
    (pos : PLAt h (axialPoint 1)) :
    ∃ (d : ℝ) (A B : ℝ →ᵃ[ℝ] R3), d ∈ Ioo 0 1 ∧
      ∀ t ∈ Icc (1-d) 1, h (axialPoint (-t)) = A t ∧ h (axialPoint t) = B t := by
  obtain ⟨a,P,ha,pa⟩ := affine_initial_ray h neg (axialPoint 1)
  obtain ⟨b,Q,hb,pb⟩ := affine_initial_ray h pos (axialPoint (-1))
  obtain ⟨d,hd,dl⟩ := exists_between (lt_min (lt_min ha hb) zero_lt_one)
  let rev := AffineMap.const ℝ ℝ (1:ℝ) - AffineMap.id ℝ ℝ
  have revt (t : ℝ) : rev t = 1-t := rfl
  have add (t u : ℝ) : axialPoint t + axialPoint u = axialPoint (t+u) := by
    ext i
    fin_cases i <;> simp [axialPoint]
  refine ⟨d,P.comp rev,Q.comp rev,⟨hd,(lt_min_iff.mp dl).2⟩,fun t ht => ?_⟩
  have bounds := lt_min_iff.mp (lt_min_iff.mp dl).1
  have nonneg : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have left := pa (1-t) ⟨nonneg,by linarith [ht.1,bounds.1]⟩
  have right := pb (1-t) ⟨nonneg,by linarith [ht.1,bounds.2]⟩
  rw [axial_smul,add,show (1-t)*1+(-1) = -t by ring] at left
  rw [axial_smul,add,show (1-t)*(-1)+1=t by ring] at right
  exact ⟨left,right⟩

/-- Any separating radius in the inner polar collar works for the original
unit diameter. The support stays inside the smaller ball, and both added
tails are straight segments with the original parametrization. -/
theorem extend_inner_polar_trace (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1)))
    (pos : PLAt h (axialPoint 1)) :
    ∃ d ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioo (1-d) 1, ∀ w : R3 ≃ₜ R3,
      SupportedIn w (ball 0 r) →
      TraceFormulasOn (fun t : ℝ => h (w (axialPoint t))) (Icc (-r) r) →
      SupportedIn w (ball 0 1) ∧
        TraceFormulasOn (fun t : ℝ => h (w (axialPoint t))) (Icc (-1) 1) := by
  classical
  obtain ⟨d,A,B,hd,tails⟩ := straight_polar_segments h neg pos
  refine ⟨d,hd,fun r hr w sw poly => ⟨sw.mono (ball_subset_ball hr.2.le),?_⟩⟩
  let P := A.comp (-AffineMap.id ℝ ℝ)
  obtain ⟨F,fits⟩ := poly
  refine ⟨insert P (insert B F),fun t ht => ?_⟩
  by_cases mid : t ∈ Icc (-r) r
  · obtain ⟨L,hL,eq⟩ := fits t mid
    exact ⟨L,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hL),eq⟩
  · have outside : axialPoint t ∉ ball 0 r := by
      rw [mem_ball_zero_iff,axial_norm,abs_lt]
      exact fun h => mid ⟨h.1.le,h.2.le⟩
    have fixed := sw.eq_off outside
    by_cases left : t < -r
    · have eq := (tails (-t) ⟨by linarith [hr.1],by linarith [ht.1]⟩).1
      refine ⟨P,Finset.mem_insert_self ..,?_⟩
      change h (w (axialPoint t)) = A (-t)
      simpa only [fixed,neg_neg] using eq
    · have rt : r < t := lt_of_not_ge (fun le => mid ⟨le_of_not_gt left,le⟩)
      exact ⟨B,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
        (congrArg h fixed).trans (tails t ⟨hr.1.le.trans rt.le,ht.2⟩).2⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
