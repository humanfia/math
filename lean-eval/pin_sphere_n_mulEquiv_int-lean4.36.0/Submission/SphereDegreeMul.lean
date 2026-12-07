import Submission.SpherePolynomialDegree
import Submission.SphereSplit

open scoped ContDiff Topology unitInterval

noncomputable section

namespace Submission.SphereDegreeMul

open Filter MeasureTheory Set
open Submission.SmoothSphereApprox
open Submission.SphereDegreeIntegral
open Submission.SphereFineApprox
open Submission.SphereRegularApprox

variable {m : ℕ}
variable {p q : GenLoop (Fin (m + 1)) (UnitSphere m)
  (SphereGenerator.canonicalBasepoint m)}

local instance : Nonempty (Fin (m + 1)) :=
  ⟨⟨0, Nat.zero_lt_succ m⟩⟩

private def loopClass
    (r : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    HomotopyGroup.Pi (m + 1) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m) :=
  Quotient.mk' r

theorem normalized_eq_basepoint_on_collar
    (a : SphereFineApprox.Approximation p) {v : CubeAmbient m}
    (hv : v ∈ ambientClosedCollar (Fin (m + 1))) :
    normalized a v =
      (SphereGenerator.canonicalBasepoint m : Target m) := by
  unfold normalized
  rw [a.raw_eq_basepoint_on_collar v hv]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one
    (SphereGenerator.sphere_norm_eq_one m
      (SphereGenerator.canonicalBasepoint m))

/-- Expand the first coordinate onto the left half of the cube. -/
def leftStretch (v : CubeAmbient m) : CubeAmbient m :=
  Function.update v 0 (2 * v 0)

/-- Expand the first coordinate onto the right half of the cube. -/
def rightStretch (v : CubeAmbient m) : CubeAmbient m :=
  Function.update v 0 (2 * v 0 - 1)

@[fun_prop]
theorem contDiff_leftStretch :
    ContDiff ℝ ∞ (leftStretch (m := m)) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp [leftStretch]
    fun_prop
  · simp [leftStretch, hi]
    fun_prop

@[fun_prop]
theorem contDiff_rightStretch :
    ContDiff ℝ ∞ (rightStretch (m := m)) := by
  rw [contDiff_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp [rightStretch]
    fun_prop
  · simp [rightStretch, hi]
    fun_prop

/-- Join two normalized representatives across the middle of the first
cubical coordinate.  The second representative occurs on the left because
`HomotopyGroup.mul_spec` uses the convention `transAt i q p` for `p * q`. -/
def joinedMap (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) : Target m :=
  if v 0 ≤ 1 / 2 then
    normalized b (leftStretch v)
  else
    normalized a (rightStretch v)

theorem joinedMap_eq_left
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    {v : CubeAmbient m} (hv : v 0 ≤ 1 / 2) :
    joinedMap a b v = normalized b (leftStretch v) := by
  rw [joinedMap, if_pos hv]

theorem joinedMap_eq_right
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    {v : CubeAmbient m} (hv : ¬v 0 ≤ 1 / 2) :
    joinedMap a b v = normalized a (rightStretch v) := by
  rw [joinedMap, if_neg hv]

theorem joinedMap_eq_basepoint_near_cut
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    {v : CubeAmbient m}
    (hlow : 7 / 16 < v 0) (hupp : v 0 < 9 / 16) :
    joinedMap a b v =
      (SphereGenerator.canonicalBasepoint m : Target m) := by
  by_cases hv : v 0 ≤ 1 / 2
  · rw [joinedMap_eq_left a b hv]
    apply normalized_eq_basepoint_on_collar
    refine ⟨0, Or.inr ?_⟩
    simp [leftStretch]
    linarith
  · rw [joinedMap_eq_right a b hv]
    apply normalized_eq_basepoint_on_collar
    refine ⟨0, Or.inl ?_⟩
    simp [rightStretch]
    linarith

@[fun_prop]
theorem contDiff_joinedMap
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    ContDiff ℝ ∞ (joinedMap a b) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_trichotomy (v 0) (1 / 2) with hv | hv | hv
  · have heq :
        joinedMap a b =ᶠ[𝓝 v]
          fun w => normalized b (leftStretch w) := by
      filter_upwards [
        (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hv] with w hw
      exact joinedMap_eq_left a b hw.le
    exact
      ((contDiff_normalized b).comp contDiff_leftStretch).contDiffAt
        |>.congr_of_eventuallyEq heq
  · have hnear :
        {w : CubeAmbient m | 7 / 16 < w 0 ∧ w 0 < 9 / 16} ∈ 𝓝 v := by
      have h1 : ∀ᶠ w in 𝓝 v, (7 / 16 : ℝ) < w 0 :=
        (continuous_apply 0).continuousAt.eventually
          (lt_mem_nhds (by norm_num [hv]))
      have h2 : ∀ᶠ w in 𝓝 v, w 0 < (9 / 16 : ℝ) :=
        (continuous_apply 0).continuousAt.eventually
          (gt_mem_nhds (by norm_num [hv]))
      exact h1.and h2
    have heq :
        joinedMap a b =ᶠ[𝓝 v]
          fun _ => (SphereGenerator.canonicalBasepoint m : Target m) := by
      filter_upwards [hnear] with w hw
      exact joinedMap_eq_basepoint_near_cut a b hw.1 hw.2
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have heq :
        joinedMap a b =ᶠ[𝓝 v]
          fun w => normalized a (rightStretch w) := by
      filter_upwards [
        (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hv)] with w hw
      exact joinedMap_eq_right a b (not_le.mpr hw)
    exact
      ((contDiff_normalized a).comp contDiff_rightStretch).contDiffAt
        |>.congr_of_eventuallyEq heq

theorem norm_joinedMap
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) :
    ‖joinedMap a b v‖ = 1 := by
  by_cases hv : v 0 ≤ 1 / 2
  · rw [joinedMap_eq_left a b hv]
    exact norm_normalized b _
  · rw [joinedMap_eq_right a b hv]
    exact norm_normalized a _

theorem joinedMap_ne_zero
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (v : CubeAmbient m) :
    joinedMap a b v ≠ 0 := by
  intro hzero
  have hnorm := norm_joinedMap a b v
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm

theorem joinedMap_eq_basepoint_of_boundary
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q)
    (t : Fin (m + 1) → I)
    (ht : t ∈ Cube.boundary (Fin (m + 1))) :
    joinedMap a b (cubeCoe t) =
      (SphereGenerator.canonicalBasepoint m : Target m) := by
  obtain ⟨i, hi | hi⟩ := ht
  · by_cases hzero : i = 0
    · subst i
      rw [joinedMap_eq_left a b (by norm_num [cubeCoe, hi])]
      apply normalized_eq_basepoint_on_collar
      refine ⟨0, Or.inl ?_⟩
      norm_num [leftStretch, cubeCoe, hi]
    · by_cases hhalf : (cubeCoe t) 0 ≤ 1 / 2
      · rw [joinedMap_eq_left a b hhalf]
        apply normalized_eq_basepoint_on_collar
        refine ⟨i, Or.inl ?_⟩
        simp [leftStretch, cubeCoe, hzero, hi]
      · rw [joinedMap_eq_right a b hhalf]
        apply normalized_eq_basepoint_on_collar
        refine ⟨i, Or.inl ?_⟩
        simp [rightStretch, cubeCoe, hzero, hi]
  · by_cases hone : i = 0
    · subst i
      rw [joinedMap_eq_right a b (by norm_num [cubeCoe, hi])]
      apply normalized_eq_basepoint_on_collar
      refine ⟨0, Or.inr ?_⟩
      norm_num [rightStretch, cubeCoe, hi]
    · by_cases hhalf : (cubeCoe t) 0 ≤ 1 / 2
      · rw [joinedMap_eq_left a b hhalf]
        apply normalized_eq_basepoint_on_collar
        refine ⟨i, Or.inr ?_⟩
        norm_num [leftStretch, cubeCoe, hone, hi]
      · rw [joinedMap_eq_right a b hhalf]
        apply normalized_eq_basepoint_on_collar
        refine ⟨i, Or.inr ?_⟩
        norm_num [rightStretch, cubeCoe, hone, hi]

/-- The joined ambient map restricted to the cube. -/
def joinedGenLoop (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    GenLoop (Fin (m + 1)) (SphereRegularApprox.UnitSphere m)
      (SphereGenerator.canonicalBasepoint m) := by
  refine ⟨⟨fun t =>
      ⟨joinedMap a b (cubeCoe t), ?_⟩, ?_⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right]
    exact norm_joinedMap a b _
  · apply Continuous.subtype_mk
    exact (contDiff_joinedMap a b).continuous.comp continuous_cubeCoe
  · intro t ht
    exact Subtype.ext (joinedMap_eq_basepoint_of_boundary a b t ht)

theorem joinedGenLoop_eq_transAt
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    joinedGenLoop a b =
      GenLoop.transAt (0 : Fin (m + 1))
        b.toApproximation.representative
        a.toApproximation.representative := by
  apply GenLoop.ext
  intro t
  apply Subtype.ext
  change joinedMap a b (cubeCoe t) =
    (((GenLoop.transAt (0 : Fin (m + 1))
      b.toApproximation.representative
      a.toApproximation.representative) t :
        SphereRegularApprox.UnitSphere m) :
      SphereRegularApprox.Target m)
  rw [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs with ht
  · rw [joinedMap_eq_left (v := cubeCoe t) a b ht]
    rw [b.toApproximation.representative_apply]
    congr 1
    funext i
    by_cases hi : i = 0
    · subst i
      simp [leftStretch, cubeCoe, Function.update]
      rw [projIcc_of_mem]
      constructor <;> linarith [(t 0).property.1]
    · simp [leftStretch, cubeCoe, Function.update, hi]
  · rw [joinedMap_eq_right (v := cubeCoe t) a b ht]
    rw [a.toApproximation.representative_apply]
    congr 1
    funext i
    by_cases hi : i = 0
    · subst i
      simp [rightStretch, cubeCoe, Function.update]
      rw [projIcc_of_mem]
      constructor
      · linarith [(t 0).property.1]
      · linarith [(t 0).property.2]
    · simp [rightStretch, cubeCoe, Function.update, hi]

theorem joinedGenLoop_class
    (a : SphereFineApprox.Approximation p)
    (b : SphereFineApprox.Approximation q) :
    loopClass (joinedGenLoop a b) =
      loopClass p * loopClass q := by
  rw [joinedGenLoop_eq_transAt]
  calc
    loopClass
        (GenLoop.transAt (0 : Fin (m + 1))
          b.toApproximation.representative
          a.toApproximation.representative) =
        loopClass a.toApproximation.representative *
          loopClass b.toApproximation.representative :=
      (HomotopyGroup.mul_spec (i := (0 : Fin (m + 1)))).symm
    _ =
        loopClass p * loopClass q := by
      have ha :
          loopClass a.toApproximation.representative = loopClass p := by
        change
          (Quotient.mk' a.toApproximation.representative :
              HomotopyGroup.Pi (m + 1) (SphereRegularApprox.UnitSphere m)
                (SphereGenerator.canonicalBasepoint m)) =
            Quotient.mk' p
        exact Quotient.sound a.toApproximation.homotopic.symm
      have hb :
          loopClass b.toApproximation.representative = loopClass q := by
        change
          (Quotient.mk' b.toApproximation.representative :
              HomotopyGroup.Pi (m + 1) (SphereRegularApprox.UnitSphere m)
                (SphereGenerator.canonicalBasepoint m)) =
            Quotient.mk' q
        exact Quotient.sound b.toApproximation.homotopic.symm
      rw [ha, hb]

end Submission.SphereDegreeMul
