import Submission.Lib.MeridianLinks.PlaneMeridians
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.PartitionOfUnity

open scoped Manifold ContDiff Topology
open Set Metric

namespace Submission.Lib.MeridianLinks.PlaneMeridians

noncomputable section

/-- Parametrize one lap around the unit circle. -/
def lap : Path (1 : Circle) 1 where
  toFun t := AddCircle.homeomorphCircle (T := 1) one_ne_zero (t.val : AddCircle (1 : ℝ))
  continuous_toFun := (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
  source' := by simp [AddCircle.homeomorphCircle_apply]
  target' := by simp [AddCircle.homeomorphCircle_apply, AddCircle.coe_period]

private def descend {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) : C(Circle, X) := by
  let f := AddCircle.liftIco (1 : ℝ) 0 γ.extend
  have hf : Continuous f := AddCircle.liftIco_zero_continuous
    (γ.extend_zero.trans γ.extend_one.symm) γ.extend.continuous.continuousOn
  exact ⟨f ∘ (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm, hf.comp (Homeomorph.continuous _)⟩

private theorem descend_lap {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) (t : unitInterval) :
    descend γ (lap t) = γ t := by
  change AddCircle.liftIco (1 : ℝ) 0 γ.extend
    ((AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm ((AddCircle.homeomorphCircle (T := 1) one_ne_zero) (t.val : AddCircle (1 : ℝ)))) = γ t
  rw [Homeomorph.symm_apply_apply]
  by_cases ht : t = 1
  · subst t
    change AddCircle.liftIco (1 : ℝ) 0 γ.extend ((1 : ℝ) : AddCircle (1 : ℝ)) = γ 1
    rw [AddCircle.coe_period, ← AddCircle.coe_zero, AddCircle.liftIco_zero_coe_apply
      (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, zero_lt_one⟩), γ.extend_zero, γ.target]
  · rcases t with ⟨v, hv⟩
    rw [AddCircle.liftIco_zero_coe_apply ⟨hv.1, lt_of_le_of_ne hv.2 (fun h ↦ ht (Subtype.ext h))⟩,
      γ.extend_apply hv]

/-- A smooth complex map on the circle representing a given based loop in the
twice-punctured plane. The homotopy is relative to the chosen point. -/
theorem smoothCircleRepresentative (γ : Path origin origin) :
    ∃ g : C(Circle, Base), ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun a ↦ (g a).val) ∧
      ∃ h : g 1 = origin, γ.Homotopic ((lap.map g.continuous).cast h.symm h.symm) := by
  let f (v : Circle) := (descend γ v).val
  have hf : Continuous f := continuous_subtype_val.comp (descend γ).continuous
  have h₁ : f 1 = 0 := by
    have hx := descend_lap γ 0
    rw [lap.source, γ.source] at hx
    exact congrArg Subtype.val hx
  let m (v : Circle) := min (dist (f v) 1) (dist (f v) (-1))
  have hm : Continuous m := (hf.dist continuous_const).min (hf.dist continuous_const)
  obtain ⟨v₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hm.continuousOn
  let d := m v₀
  have hd : 0 < d := lt_min (dist_pos.mpr (descend γ v₀).prop.1) (dist_pos.mpr (descend γ v₀).prop.2)
  have hreg (v : Circle) {z : ℂ} (hz : dist z (f v) < d) : z ∈ regular := by
    have H : d ≤ m v := hmin (mem_univ v)
    constructor <;> rintro rfl <;> rw [dist_comm] at hz
    · exact (not_lt_of_ge (H.trans (min_le_left ..))) hz
    · exact (not_lt_of_ge (H.trans (min_le_right ..))) hz
  obtain ⟨s, hs⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) (𝓡 1)
    (t := fun v : Circle ↦ ball (f v) (d/3)) (fun v ↦ convex_ball _ _)
    (fun x ↦ ⟨f x, by
      have he := hf.continuousAt.preimage_mem_nhds (ball_mem_nhds (f x) (by positivity : 0 < d/3))
      filter_upwards [he] with v hv
      exact mem_ball_comm.mp hv⟩)
  let q (v : Circle) := s v - s 1
  have hq (v) : dist (q v) (f v) < d := by
    have hbase := hs 1
    rw [h₁, mem_ball_zero_iff] at hbase
    have hl := mem_ball.mp (hs v)
    have tri := dist_triangle (q v) (s v) (f v)
    have he : dist (q v) (s v) = ‖s 1‖ := by
      rw [dist_eq_norm]
      change ‖s v - s 1 - s v‖ = _
      rw [show s v - s 1 - s v = -s 1 by abel, norm_neg]
    linarith [he]
  let g : C(Circle, Base) := ⟨fun v ↦ ⟨q v, hreg v (hq v)⟩,
    (s.contMDiff.continuous.sub continuous_const).subtype_mk _⟩
  have hg : g 1 = origin := Subtype.ext (sub_self _)
  refine ⟨g, s.contMDiff.sub contMDiff_const, hg, ?_⟩
  let mix (v : unitInterval × unitInterval) := (1 - (v.1 : ℝ)) • f (lap v.2) + (v.1 : ℝ) • q (lap v.2)
  have hmixed (v : unitInterval × unitInterval) : mix v ∈ regular := by
    apply hreg (lap v.2)
    exact (convex_ball (f (lap v.2)) d) (mem_ball_self hd) (hq _) (sub_nonneg.mpr v.1.2.2)
      v.1.2.1 (sub_add_cancel 1 _)
  refine ⟨{ toFun := fun v ↦ ⟨mix v, hmixed v⟩
            continuous_toFun := Continuous.subtype_mk ?_ _
            map_zero_left := fun t ↦ ?_
            map_one_left := fun t ↦ ?_
            prop' := ?_ }⟩
  · have hqc : Continuous q := s.contMDiff.continuous.sub continuous_const
    unfold mix
    fun_prop
  · apply Subtype.ext
    change (1 - ((0 : unitInterval) : ℝ)) • f (lap t) + (((0 : unitInterval) : ℝ)) • q (lap t) = _
    simp [f, descend_lap]
  · apply Subtype.ext
    change (1 - ((1 : unitInterval) : ℝ)) • f (lap t) + (((1 : unitInterval) : ℝ)) • q (lap t) = q (lap t)
    simp
  · intro u t ht
    rcases (show t = 0 ∨ t = 1 from ht) with rfl | rfl <;> apply Subtype.ext
    · change (1 - (u : ℝ)) • f (lap 0) + (u : ℝ) • q (lap 0) = (γ 0).val
      rw [lap.source, γ.source, h₁]; simp [q, origin]
    · change (1 - (u : ℝ)) • f (lap 1) + (u : ℝ) • q (lap 1) = (γ 1).val
      rw [lap.target, γ.target, h₁]; simp [q, origin]

end
end Submission.Lib.MeridianLinks.PlaneMeridians
