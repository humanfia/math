import Mathlib
import ChallengeDeps
import Submission.Obl.iso_angle_conv
import Submission.Obl.lam_nv
import Submission.Obl.chi_core_lin
import Submission.Obl.chi_core_const
import Submission.Obl.chi_elim
import Submission.Obl.chi_bridge

set_option linter.unusedVariables false

/-!
# `Submission.lam_core`

The lambda core is the mirror image of the chi core (`o039`): the frozen
hypotheses carry the sine-rule data `D` with the lambda cot law of the triangle
`AKL` and the two elimination relations `RK`, `RL`; by mirroring the variables
(`a1 <-> a2`, `be <-> ga`, `k <-> l`, `b <-> c`, `chi -> lam`) the four children
`o053`-`o056` of the accepted split `s014` of `o039` apply here by
instantiation. The only configuration-level statement they use is `chi_nv`,
which is tied to the chi cot law; its lambda counterpart `lam_nv` supplies the
non-vanishing side conditions below.
-/

theorem Submission.lam_core : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → (dist A K * Real.sin (EuclideanGeometry.angle K B A + EuclideanGeometry.angle B A K) = dist A B * Real.sin (EuclideanGeometry.angle K B A) ∧ dist A L * Real.sin (EuclideanGeometry.angle A C L + EuclideanGeometry.angle C A L) = dist A C * Real.sin (EuclideanGeometry.angle A C L) ∧ dist A C * Real.sin (EuclideanGeometry.angle A C B) = dist A B * Real.sin (EuclideanGeometry.angle A B C) ∧ EuclideanGeometry.angle K A L + EuclideanGeometry.angle B A K + EuclideanGeometry.angle C A L = EuclideanGeometry.angle B A C ∧ EuclideanGeometry.angle B A C + EuclideanGeometry.angle A B C + EuclideanGeometry.angle A C B = Real.pi ∧ dist A K * Real.sin (EuclideanGeometry.angle K A L) * Real.cos (EuclideanGeometry.angle A L K) = (dist A L - dist A K * Real.cos (EuclideanGeometry.angle K A L)) * Real.sin (EuclideanGeometry.angle A L K)) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) - Real.cos (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) = Real.sin (EuclideanGeometry.angle A C B) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle K B A) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) * (2 * Real.sin (EuclideanGeometry.angle B A K) * Real.sin (EuclideanGeometry.angle K B A))) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) - Real.cos (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) = Real.sin (EuclideanGeometry.angle A B C) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) → Real.cos (EuclideanGeometry.angle A L K) * Real.sin (EuclideanGeometry.angle K B A) * Real.sin (EuclideanGeometry.angle A C B - EuclideanGeometry.angle K B A - EuclideanGeometry.angle B A K) = Real.sin (EuclideanGeometry.angle A L K) * Real.sin (EuclideanGeometry.angle B A K) * Real.cos (EuclideanGeometry.angle A C B) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hD hRK hRL
  -- Non-degeneracy: the three sines and the AKL denominator are nonzero.
  obtain ⟨hsin_al, hsin_x, hsin_ga, hden⟩ :=
    Submission.lam_nv A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3 hD hRK hRL
  -- `AB ≠ 0` and `AC ≠ 0`.
  have hneABC : A ≠ B ∧ A ≠ C ∧ B ≠ C :=
    Submission.Obl.iso_angle_conv.ne_of_not_collinear_abc hABC
  have hb : dist A B ≠ 0 := (dist_pos.mpr hneABC.1).ne'
  have hc : dist A C ≠ 0 := (dist_pos.mpr hneABC.2.1).ne'
  -- The two angle sums, in the order used by the bridge.
  have hsum : EuclideanGeometry.angle B A C + EuclideanGeometry.angle A B C +
      EuclideanGeometry.angle A C B = Real.pi := hD.2.2.2.2.1
  have hsum' : EuclideanGeometry.angle B A C + EuclideanGeometry.angle A C B +
      EuclideanGeometry.angle A B C = Real.pi := by linarith
  have hmu : EuclideanGeometry.angle K A L + EuclideanGeometry.angle B A K +
      EuclideanGeometry.angle C A L = EuclideanGeometry.angle B A C := hD.2.2.2.1
  have hmu' : EuclideanGeometry.angle K A L + EuclideanGeometry.angle C A L +
      EuclideanGeometry.angle B A K = EuclideanGeometry.angle B A C := by linarith
  -- The sine rule in `ACL`, with `∠ACL` rewritten to `x = ∠KBA`.
  have hsinACL : dist A L * Real.sin (EuclideanGeometry.angle A C L +
      EuclideanGeometry.angle C A L) = dist A C * Real.sin (EuclideanGeometry.angle A C L) :=
    hD.2.1
  have hD2 : dist A L * Real.sin (EuclideanGeometry.angle K B A +
      EuclideanGeometry.angle C A L) = dist A C * Real.sin (EuclideanGeometry.angle K B A) := by
    rw [← h1] at hsinACL
    exact hsinACL
  -- The two elimination relations, in the form of the permuted variables.
  have hKform := sub_eq_zero.mpr hRK
  have hLform := by
    rw [← h1] at hRL
    exact sub_eq_zero.mpr hRL
  -- The two trigonometric coefficient identities, with `a1 <-> a2` and `be <-> ga`.
  have hlin := Submission.chi_core_lin (EuclideanGeometry.angle K B A)
    (EuclideanGeometry.angle C A L) (EuclideanGeometry.angle B A K)
    (EuclideanGeometry.angle B A C) (EuclideanGeometry.angle A C B)
    (EuclideanGeometry.angle A B C) hsum'
  have hconst := Submission.chi_core_const (EuclideanGeometry.angle K B A)
    (EuclideanGeometry.angle C A L) (EuclideanGeometry.angle B A K)
    (EuclideanGeometry.angle B A C) (EuclideanGeometry.angle A C B)
    (EuclideanGeometry.angle A B C) hsum'
  -- The elimination: from the two quadratics and the two identities to the reduced lambda form.
  have helim := Submission.chi_elim (EuclideanGeometry.angle K B A)
    (EuclideanGeometry.angle C A L) (EuclideanGeometry.angle B A K)
    (EuclideanGeometry.angle B A C) (EuclideanGeometry.angle A C B)
    (EuclideanGeometry.angle A B C) hlin hconst hLform hKform
  have hfac : (2 * Real.sin (EuclideanGeometry.angle B A C) *
      Real.sin (EuclideanGeometry.angle K B A) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hsin_al) (pow_ne_zero 2 hsin_x)
  have hG := (mul_eq_zero.mp helim).resolve_left hfac
  -- The bridge: the reduced form plus the sine-rule data gives the frozen conclusion.
  exact Submission.chi_bridge
    (k := dist A L) (l := dist A K) (b := dist A B) (c := dist A C)
    (x := EuclideanGeometry.angle K B A)
    (a1 := EuclideanGeometry.angle C A L) (a2 := EuclideanGeometry.angle B A K)
    (al := EuclideanGeometry.angle B A C) (be := EuclideanGeometry.angle A C B)
    (ga := EuclideanGeometry.angle A B C)
    (mu := EuclideanGeometry.angle K A L) (chi := EuclideanGeometry.angle A L K)
    hsum' hmu' hD2 hD.1 hD.2.2.1.symm hD.2.2.2.2.2 hb hc hsin_x hsin_ga hden hG
