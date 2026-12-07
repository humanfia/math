/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/JointModulus.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/JointModulus.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/JointModulus.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- Separate the final label coordinate from the data depths. -/
def depthTimeSplit {d : ℕ} (x : Fin (d + 1) → ℝ) : (Fin d → ℝ) × ℝ :=
  (fun i => x i.castSucc, x (Fin.last d))

lemma depthTimeSplit_dist_le {d : ℕ} (x y : Fin (d + 1) → ℝ) :
    dist (depthTimeSplit x) (depthTimeSplit y) ≤ dist x y := by
  rw [Prod.dist_eq]
  apply max_le
  · change ‖(fun i : Fin d => x i.castSucc) - (fun i => y i.castSucc)‖ ≤ ‖x - y‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr
    intro i
    exact norm_le_pi_norm (x - y) i.castSucc
  · simpa only [depthTimeSplit, dist_eq_norm, Pi.sub_apply] using
      norm_le_pi_norm (x - y) (Fin.last d)

/-- Data capacities hold without an admissibility restriction. Thus two
admissible observations can be compared at their common finer label clock;
the same modulus holds on all closed faces of the depth domain. -/
lemma joint_profile_modulus {d : ℕ}
    (F : (Fin d → ℝ) → ℝ → ℝ) (S : Set ((Fin d → ℝ) × ℝ))
    {k eData eLabel : ℝ} (hk : 0 ≤ k)
    (hdata : ∀ v x y, |F x v - F y v| ≤ (d : ℝ) * dist x y + eData)
    (hlabel : ∀ L a b, (L, a) ∈ S → a ≤ b →
      -eLabel ≤ F L b - F L a ∧ F L b - F L a ≤ k * (b - a) + eLabel)
    (x y : (Fin d → ℝ) × ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    |F x.1 x.2 - F y.1 y.2| ≤
      ((d : ℝ) + k) * dist x y + eData + eLabel := by
  have hone (x y : (Fin d → ℝ) × ℝ) (hx : x ∈ S) (hy : y ∈ S) :
      F x.1 x.2 - F y.1 y.2 ≤
        (d : ℝ) * dist x.1 y.1 + k * |x.2 - y.2| + eData + eLabel := by
    by_cases hab : x.2 ≤ y.2
    · have hc := (hlabel x.1 x.2 y.2 hx hab).1
      have hd := (abs_le.mp (hdata y.2 x.1 y.1)).2
      have hkabs := mul_nonneg hk (abs_nonneg (x.2 - y.2))
      linarith
    · have hab' : y.2 ≤ x.2 := le_of_not_ge hab
      have hc := (hlabel y.1 y.2 x.2 hy hab').2
      have hd := (abs_le.mp (hdata x.2 x.1 y.1)).2
      rw [abs_of_nonneg (sub_nonneg.mpr hab')]
      linarith
  have hxy := hone x y hx hy
  have hyx := hone y x hy hx
  rw [dist_comm y.1 x.1, abs_sub_comm y.2 x.2] at hyx
  have habs : |F x.1 x.2 - F y.1 y.2| ≤
      (d : ℝ) * dist x.1 y.1 + k * |x.2 - y.2| + eData + eLabel :=
    abs_le.mpr ⟨by linarith, hxy⟩
  have hd : dist x.1 y.1 ≤ dist x y := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hv : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  have hdd := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hvv := mul_le_mul_of_nonneg_left hv hk
  nlinarith

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
