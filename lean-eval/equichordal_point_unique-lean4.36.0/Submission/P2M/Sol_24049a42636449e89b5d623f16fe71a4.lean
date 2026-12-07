import Submission.P2M.Context_ac7badef80f24be992fa6acbb059d183
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Mathlib.Tactic
                                                      
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_24049a42636449e89b5d623f16fe71a4.solution (b : ℂ) (p q : Fin 3 → ℂ)
    (a c : ℂ) (ha : a ≠ 0) (hc : c ≠ 0) :
    CartesianHomogeneousEquationsOn b (a • p) (c • q) ↔
      CartesianHomogeneousEquationsOn b p q := by
  have hcircle : cartesianCircleForm (a • p) (c • q) =
      (a*c)^2 * cartesianCircleForm p q := by
    simp [cartesianCircleForm, Pi.smul_apply, smul_eq_mul]
    ring
  have hcross : cartesianCrossForm b (a • p) (c • q) =
      (a*c) * cartesianCrossForm b p q := by
    simp [cartesianCrossForm, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [CartesianHomogeneousEquationsOn, hcircle, hcross,
    mul_eq_zero, pow_eq_zero_iff (by omega : 2 ≠ 0), ha, hc,
    or_self, false_or]


