-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/BallPrism.lean, DifferentialGeometry/Topology/Homotopy/BallHomotopyExtension.lean, DifferentialGeometry/Topology/Simplex/HomotopyExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Submission.DG.Topology.ClosedCover
import Submission.DG.Topology.Simplex.Coordinates
import Submission.DG.Topology.Simplex.BoundaryGluing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/BallPrism.lean ======
section


noncomputable section
open Set Function Metric
open scoped Topology
namespace DifferentialGeometry.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ballPrismScale (z : unitInterval × closedBall (0 : E) 1) : ℝ :=
  max ‖(z.2 : E)‖ (1 - z.1.val / 2)

omit [NormedSpace ℝ E] in
theorem half_le_ballPrismScale (z : unitInterval × closedBall (0 : E) 1) :
    (1 / 2 : ℝ) ≤ ballPrismScale z := by
  apply le_trans _ (le_max_right _ _)
  linarith [z.1.property.2]

omit [NormedSpace ℝ E] in
theorem ballPrismScale_pos (z : unitInterval × closedBall (0 : E) 1) : 0 < ballPrismScale z :=
  lt_of_lt_of_le (by norm_num) (half_le_ballPrismScale z)

omit [NormedSpace ℝ E] in
theorem continuous_ballPrismScale : Continuous (ballPrismScale (E := E)) :=
  continuous_norm.comp (continuous_subtype_val.comp continuous_snd) |>.max
    (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2))

omit [NormedSpace ℝ E] in
theorem ballPrismScale_le_one (z : unitInterval × closedBall (0 : E) 1) :
    ballPrismScale z ≤ 1 := by
  apply max_le
  · simpa only [Metric.mem_closedBall, dist_zero_right] using z.2.property
  · linarith [z.1.property.1]

def ballPrismTime (z : unitInterval × closedBall (0 : E) 1) : unitInterval :=
  ⟨2 - (2 - z.1.val) / ballPrismScale z, by
    have hr := ballPrismScale_pos z
    have hlow : 1 - z.1.val / 2 ≤ ballPrismScale z := le_max_right _ _
    have hhigh := ballPrismScale_le_one z
    have hdiv0 : (2 - z.1.val) / ballPrismScale z ≤ 2 :=
      (div_le_iff₀ hr).mpr (by linarith)
    have hdiv1 : 1 ≤ (2 - z.1.val) / ballPrismScale z :=
      (le_div_iff₀ hr).mpr (by linarith [z.1.property.2])
    exact ⟨by linarith, by linarith⟩⟩

def ballPrismPosition (z : unitInterval × closedBall (0 : E) 1) : closedBall (0 : E) 1 :=
  ⟨(ballPrismScale z)⁻¹ • (z.2 : E), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg (ballPrismScale_pos z).le]
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (ballPrismScale_pos z)).mpr (by
      simpa only [one_mul, ballPrismScale] using (le_max_left ‖(z.2 : E)‖ (1 - z.1.val / 2)))⟩

def ballPrismRetract (z : unitInterval × closedBall (0 : E) 1) :
    unitInterval × closedBall (0 : E) 1 := (ballPrismTime z, ballPrismPosition z)

theorem continuous_ballPrismRetract :
    Continuous (ballPrismRetract (E := E)) := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact continuous_const.sub
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (continuous_ballPrismScale (E := E)) (fun z => (ballPrismScale_pos z).ne'))
  · apply Continuous.subtype_mk
    exact ((continuous_ballPrismScale (E := E)).inv₀
      (fun z => (ballPrismScale_pos z).ne')).smul
        (continuous_subtype_val.comp continuous_snd)

theorem ballPrismRetract_bottom (v : closedBall (0 : E) 1) :
    ballPrismRetract (0, v) = (0, v) := by
  have hs : ballPrismScale (0, v) = 1 := by
    change max ‖(v : E)‖ (1 - (0 : ℝ) / 2) = 1
    simpa only [zero_div, sub_zero] using
      max_eq_right (show ‖(v : E)‖ ≤ 1 by
        simpa only [Metric.mem_closedBall, dist_zero_right] using v.property)
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - (0 : ℝ)) / ballPrismScale (0, v) = 0
    rw [hs]
    norm_num
  · apply Subtype.ext
    change (ballPrismScale (0, v))⁻¹ • (v : E) = (v : E)
    rw [hs, inv_one, one_smul]

theorem ballPrismRetract_side (t : unitInterval) (v : closedBall (0 : E) 1)
    (hv : (v : E) ∈ sphere (0 : E) 1) : ballPrismRetract (t, v) = (t, v) := by
  have hn : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have hs : ballPrismScale (t, v) = 1 := by
    change max ‖(v : E)‖ (1 - t.val / 2) = 1
    rw [hn]
    exact max_eq_left (by linarith [t.property.1])
  apply Prod.ext
  · apply Subtype.ext
    change 2 - (2 - t.val) / ballPrismScale (t, v) = t.val
    rw [hs]
    ring
  · apply Subtype.ext
    change (ballPrismScale (t, v))⁻¹ • (v : E) = (v : E)
    rw [hs, inv_one, one_smul]

theorem ballPrismRetract_time_zero (z : unitInterval × closedBall (0 : E) 1)
    (h : ‖(z.2 : E)‖ ≤ 1 - z.1.val / 2) : (ballPrismRetract z).1 = 0 := by
  have hr := ballPrismScale_pos z
  have hs : ballPrismScale z = 1 - z.1.val / 2 := max_eq_right h
  have hd : (2 - z.1.val) / ballPrismScale z = 2 :=
    (div_eq_iff hr.ne').mpr (by rw [hs]; ring)
  apply Subtype.ext
  change 2 - (2 - z.1.val) / ballPrismScale z = 0
  rw [hd, sub_self]

theorem ballPrismRetract_position_sphere (z : unitInterval × closedBall (0 : E) 1)
    (h : 1 - z.1.val / 2 ≤ ‖(z.2 : E)‖) :
    ((ballPrismRetract z).2 : E) ∈ sphere (0 : E) 1 := by
  have hr := ballPrismScale_pos z
  have hs : ballPrismScale z = ‖(z.2 : E)‖ := max_eq_left h
  apply mem_sphere_zero_iff_norm.mpr
  change ‖(ballPrismScale z)⁻¹ • (z.2 : E)‖ = 1
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← hs, inv_mul_cancel₀ hr.ne']

theorem ballPrismRetract_image (z : unitInterval × closedBall (0 : E) 1) :
    (ballPrismRetract z).1 = 0 ∨ ((ballPrismRetract z).2 : E) ∈ sphere (0 : E) 1 := by
  rcases le_total ‖(z.2 : E)‖ (1 - z.1.val / 2) with h | h
  · exact Or.inl (ballPrismRetract_time_zero z h)
  · exact Or.inr (ballPrismRetract_position_sphere z h)

theorem ballPrismRetract_idempotent (z : unitInterval × closedBall (0 : E) 1) :
    ballPrismRetract (ballPrismRetract z) = ballPrismRetract z := by
  rcases ballPrismRetract_image z with h | h
  · have heq : ballPrismRetract z = (0, (ballPrismRetract z).2) := Prod.ext h rfl
    rw [heq]
    exact ballPrismRetract_bottom _
  · exact ballPrismRetract_side _ _ h

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/BallPrism.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/BallHomotopyExtension.lean ======
section


noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

theorem exists_continuous_ball_homotopy_extension
    (f : C(closedBall (0 : E) 1, X))
    (H : C(unitInterval × sphere (0 : E) 1, X))
    (hH : ∀ x : sphere (0 : E) 1, H (0, x) = f ⟨x.val, sphere_subset_closedBall x.property⟩) :
    ∃ F : C(unitInterval × closedBall (0 : E) 1, X),
      (∀ x, F (0, x) = f x) ∧
      ∀ t (x : sphere (0 : E) 1), F (t, ⟨x.val, sphere_subset_closedBall x.property⟩) = H (t, x) := by
  let P := unitInterval × closedBall (0 : E) 1
  let S : Bool → Set P := fun b => if b then {z | 1 - z.1.val / 2 ≤ ‖(z.2 : E)‖}
    else {z | ‖(z.2 : E)‖ ≤ 1 - z.1.val / 2}
  let φ : ∀ b, C(S b, X) := fun b => by
    cases b
    · exact ⟨fun z => f (ballPrismRetract z.val).2,
        f.continuous.comp ((continuous_ballPrismRetract (E := E)).snd.comp continuous_subtype_val)⟩
    · exact ⟨fun z => H ((ballPrismRetract z.val).1,
        ⟨((ballPrismRetract z.val).2 : E), ballPrismRetract_position_sphere z.val z.property⟩), by
        apply H.continuous.comp
        exact (((continuous_ballPrismRetract (E := E)).fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk
            (continuous_subtype_val.comp
              ((continuous_ballPrismRetract (E := E)).snd.comp continuous_subtype_val)) _))⟩
  have hφ : ∀ (i j : Bool) (z : P) (hi : z ∈ S i) (hj : z ∈ S j),
      φ i ⟨z, hi⟩ = φ j ⟨z, hj⟩ := by
    intro i j z hi hj
    cases i <;> cases j
    · rfl
    · change f (ballPrismRetract z).2 = H ((ballPrismRetract z).1, _)
      rw [ballPrismRetract_time_zero z hi]
      exact (hH ⟨((ballPrismRetract z).2 : E), ballPrismRetract_position_sphere z hj⟩).symm
    · change H ((ballPrismRetract z).1, _) = f (ballPrismRetract z).2
      rw [ballPrismRetract_time_zero z hj]
      exact hH ⟨((ballPrismRetract z).2 : E), ballPrismRetract_position_sphere z hi⟩
    · rfl
  have hcov : ⋃ b, S b = univ := by
    apply eq_univ_of_forall
    intro z
    rcases le_total ‖(z.2 : E)‖ (1 - z.1.val / 2) with h | h
    · exact mem_iUnion.mpr ⟨false, h⟩
    · exact mem_iUnion.mpr ⟨true, h⟩
  have hclosed : ∀ b, IsClosed (S b) := by
    intro b
    cases b <;> apply isClosed_le
    · exact continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
    · exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
    · exact continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)
    · exact continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
  let F := ContinuousMap.liftClosedCover S φ hφ hcov hclosed (locallyFinite_of_finite _)
  refine ⟨F, ?_, ?_⟩
  · intro x
    have hx : (0, x) ∈ S false := by
      change ‖(x : E)‖ ≤ 1 - (0 : ℝ) / 2
      simpa only [zero_div, sub_zero, mem_closedBall, dist_zero_right] using x.property
    have hf := ContinuousMap.liftClosedCover_coe (S := S) (φ := φ)
      (hφ := hφ) (hcov := hcov) (hclosed := hclosed)
      (hfinite := locallyFinite_of_finite _) (i := false) ⟨(0, x), hx⟩
    change F (0, x) = f (ballPrismRetract (0, x)).2 at hf
    simpa only [ballPrismRetract_bottom] using hf
  · intro t x
    have hx : (t, (⟨x.val, sphere_subset_closedBall x.property⟩ : closedBall (0 : E) 1)) ∈ S true := by
      change 1 - t.val / 2 ≤ ‖x.val‖
      rw [mem_sphere_zero_iff_norm.mp x.property]
      linarith [t.property.1]
    have hf := ContinuousMap.liftClosedCover_coe (S := S) (φ := φ)
      (hφ := hφ) (hcov := hcov) (hclosed := hclosed)
      (hfinite := locallyFinite_of_finite _) (i := true) ⟨_, hx⟩
    change F (t, _) = H ((ballPrismRetract (t, _)).1, _) at hf
    have hr := ballPrismRetract_side t
      (⟨x.val, sphere_subset_closedBall x.property⟩ : closedBall (0 : E) 1) x.property
    apply hf.trans
    apply congrArg H
    apply Prod.ext
    · exact congrArg (fun z : unitInterval × closedBall (0 : E) 1 => z.1) hr
    · apply Subtype.ext
      exact congrArg (fun z : unitInterval × closedBall (0 : E) 1 => (z.2 : E)) hr

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/BallHomotopyExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Simplex/HomotopyExtension.lean ======
section


noncomputable section

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {X : Type*} [TopologicalSpace X]

theorem exists_continuous_homotopy_extension (n : ℕ)
    (f : C(coordinateSet ℝ (Fin (n + 1)), X))
    (H : C(unitInterval × boundary (Fin (n + 1)), X))
    (hH : ∀ x : boundary (Fin (n + 1)), H (0, x) = f x.val) :
    ∃ F : C(unitInterval × coordinateSet ℝ (Fin (n + 1)), X),
      (∀ x, F (0, x) = f x) ∧
      ∀ t (x : boundary (Fin (n + 1))), F (t, x.val) = H (t, x) := by
  let e := stdSimplexNormedBoundarySphereHomeomorph
    (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ))
  let b := stdSimplexNormedBallHomeomorph
    (ContinuousLinearEquiv.refl ℝ (Fin n → ℝ))
  let g : C(Metric.closedBall (0 : Fin n → ℝ) 1, X) :=
    f.comp ⟨b.symm, b.symm.continuous⟩
  let K : C(unitInterval × Metric.sphere (0 : Fin n → ℝ) 1, X) :=
    H.comp ⟨fun z => (z.1, e.symm z.2),
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
  have hK : ∀ x : Metric.sphere (0 : Fin n → ℝ) 1,
      K (0, x) = g ⟨x.val, Metric.sphere_subset_closedBall x.property⟩ := by
    intro x
    exact hH (e.symm x)
  obtain ⟨G, hG, hside⟩ := Topology.exists_continuous_ball_homotopy_extension g K hK
  refine ⟨G.comp ⟨fun z => (z.1, b z.2),
    continuous_fst.prodMk (b.continuous.comp continuous_snd)⟩, ?_, ?_⟩
  · intro x
    change G (0, b x) = f x
    rw [hG]
    exact congrArg f (b.symm_apply_apply x)
  · intro t x
    have h := hside t (e x)
    change G (t, b x.val) = H (t, e.symm (e x)) at h
    change G (t, b x.val) = H (t, x)
    rw [e.symm_apply_apply] at h
    exact h

theorem exists_continuous_homotopy_extension_of_faces (n : ℕ)
    (f : C(coordinateSet ℝ (Fin (n + 3)), X))
    (H : Fin (n + 3) → C(unitInterval × coordinateSet ℝ (Fin (n + 2)), X))
    (hH : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (t : unitInterval) (p : coordinateSet ℝ (Fin (n + 1))),
      H i (t, coordinateMap j.succAbove p) =
        H (i.succAbove j) (t, coordinateMap (j.predAbove i).succAbove p))
    (h₀ : ∀ (i : Fin (n + 3)) (p : coordinateSet ℝ (Fin (n + 2))),
      H i (0, p) = f (coordinateMap i.succAbove p)) :
    ∃ F : C(unitInterval × coordinateSet ℝ (Fin (n + 3)), X),
      (∀ x, F (0, x) = f x) ∧
      ∀ (i : Fin (n + 3)) (t : unitInterval) (p : coordinateSet ℝ (Fin (n + 2))),
        F (t, coordinateMap i.succAbove p) = H i (t, p) := by
  let K (i : Fin (n + 3)) : C(coordinateSet ℝ (Fin (n + 2)), C(unitInterval, X)) :=
    ((H i).comp ContinuousMap.prodSwap).curry
  have hK : ∀ (i : Fin (n + 3)) (j : Fin (n + 2))
      (p : coordinateSet ℝ (Fin (n + 1))),
      K i (coordinateMap j.succAbove p) =
        K (i.succAbove j) (coordinateMap (j.predAbove i).succAbove p) := by
    intro i j p
    ext t
    exact hH i j t p
  let G : C(unitInterval × boundary (Fin (n + 3)), X) :=
    (boundaryDesc K hK).uncurry.comp ContinuousMap.prodSwap
  have hface (i : Fin (n + 3)) (t : unitInterval)
      (p : coordinateSet ℝ (Fin (n + 2))) :
      G (t, ⟨coordinateMap i.succAbove p,
        ⟨i, map_succAbove_apply_pivot i p⟩⟩) = H i (t, p) := by
    change boundaryDesc K hK ⟨coordinateMap i.succAbove p,
      ⟨i, map_succAbove_apply_pivot i p⟩⟩ t = H i (t, p)
    rw [boundaryDesc_face]
    rfl
  have hG : ∀ x : boundary (Fin (n + 3)), G (0, x) = f x.val := by
    intro x
    obtain ⟨i, hi⟩ := x.property
    let p := faceDelete i ⟨x.val, hi⟩
    have hp : coordinateMap i.succAbove p = x.val :=
      congrArg Subtype.val (faceInsert_faceDelete i ⟨x.val, hi⟩)
    have hx : (⟨coordinateMap i.succAbove p,
        ⟨i, map_succAbove_apply_pivot i p⟩⟩ : boundary (Fin (n + 3))) = x :=
      Subtype.ext hp
    rw [← hx, hface, h₀]
  obtain ⟨F, hF, hside⟩ := exists_continuous_homotopy_extension (n + 2) f G hG
  refine ⟨F, hF, ?_⟩
  intro i t p
  exact (hside t ⟨coordinateMap i.succAbove p,
    ⟨i, map_succAbove_apply_pivot i p⟩⟩).trans (hface i t p)

end DifferentialGeometry.Simplex
end
end
-- ====== end DifferentialGeometry/Topology/Simplex/HomotopyExtension.lean ======
