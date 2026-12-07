-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderModel/CoverCoordinates.lean.
-- Adapted from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CoverCoordinates.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.SlabFactors
import Submission.Obl.Piccirillo__nestedBallAnnulusChart.Germs

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization

open Set Metric
open Submission.Obl.Piccirillo__nestedBallAnnulusChart

abbrev Plane := ℝ × ℝ

/-- Normalize only the two transverse coordinates, leaving the
longitudinal cover and its translations intact. -/
noncomputable def flatten (B : ℝ) (pos : 0 < B) : Cover Plane ≃ₜ E where
  toFun x := ![x.1,(x.2.1/B+1)/8,(x.2.2/B+1)/8]
  invFun y := (y 0,( (8*y 1-1)*B,(8*y 2-1)*B))
  left_inv x := by
    ext <;> simp <;> field_simp <;> ring
  right_inv y := by
    funext i
    fin_cases i <;> simp [pos.ne']
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by fun_prop

theorem flatten_add (B : ℝ) (pos : 0 < B) (x : Cover Plane) (n : ℤ) :
    flatten B pos (moveOrigin (n:ℝ) x) = flatten B pos x+Pi.single 0 (n:ℝ) := by
  funext i
  fin_cases i <;> simp [flatten,Pi.single_eq_of_ne]

theorem flatten_inverse_add (B : ℝ) (pos : 0 < B) (y : E) (n : ℤ) :
    (flatten B pos).symm (y+Pi.single 0 (n:ℝ)) = moveOrigin (n:ℝ) ((flatten B pos).symm y) := by
  apply (flatten B pos).injective
  rw [flatten_add,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

theorem normalize_transverse {K : Set (Cover Plane)} (hc : IsCompact K) :
    ∃ (B : ℝ) (pos : 0 < B), ∀ x ∈ K, flatten B pos x 1 ∈ Ico (0:ℝ) (1/4) ∧
      flatten B pos x 2 ∈ Ico (0:ℝ) (1/4) := by
  obtain ⟨B,pos,inside⟩ := hc.isBounded.subset_ball_lt 0 0
  refine ⟨B,pos,fun x hx => ?_⟩
  have h := mem_ball_zero_iff.mp (inside hx)
  change max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖) < B at h
  have small (p : ℝ) (hp : ‖p‖ < B) : (p/B+1)/8 ∈ Ico (0:ℝ) (1/4) := by
    have e := abs_lt.mp (show |p| < B from hp)
    have l : -1 < p/B := (lt_div_iff₀ pos).mpr (by linarith [e.1])
    have u : p/B < 1 := (div_lt_iff₀ pos).mpr (by linarith [e.2])
    constructor <;> linarith
  exact ⟨small _ (max_lt_iff.mp (max_lt_iff.mp h).2).1,small _ (max_lt_iff.mp (max_lt_iff.mp h).2).2⟩

theorem unflatten_bound (B : ℝ) (pos : 0 < B) {x y : E} {D : ℝ} (hd : ‖x-y‖ ≤ D) :
    ‖(flatten B pos).symm x - (flatten B pos).symm y‖ ≤ max D (8*B*D) := by
  have bound (i : Fin 3) : |x i-y i| ≤ D := (norm_le_pi_norm (x-y) i).trans hd
  have normal (s t : ℝ) (h : |s-t| ≤ D) :
      |(8*s-1)*B - (8*t-1)*B| ≤ 8*B*D := by
    rw [show (8*s-1)*B-(8*t-1)*B = (8*B)*(s-t) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 8*B)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  apply max_le ((bound 0).trans (le_max_left ..))
  exact (max_le (normal _ _ (bound 1)) (normal _ _ (bound 2))).trans (le_max_right ..)

end Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization
