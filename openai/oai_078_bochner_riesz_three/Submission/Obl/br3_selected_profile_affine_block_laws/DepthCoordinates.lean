/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/DepthCoordinates.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/DepthCoordinates.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/DepthCoordinates.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.JointModulus
import Mathlib.Data.Fin.Tuple.Basic

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

lemma depthTimeSplit_snoc {d : ℕ} (L : Fin d → ℝ) (v : ℝ) :
    depthTimeSplit (Fin.snoc L v) = (L, v) := by
  simp [depthTimeSplit]

lemma snoc_depthTimeSplit {d : ℕ} (z : Fin (d + 1) → ℝ) :
    Fin.snoc (depthTimeSplit z).1 (depthTimeSplit z).2 = z := by
  exact Fin.snoc_init_self z

lemma depthTimeSplit_add_label {d : ℕ} (z : Fin (d + 1) → ℝ) (t : ℝ) :
    depthTimeSplit (z + t • Pi.single (Fin.last d) 1) =
      ((depthTimeSplit z).1, (depthTimeSplit z).2 + t) := by
  apply Prod.ext
  · funext i
    simp [depthTimeSplit, Pi.single_apply]
  · simp [depthTimeSplit, Pi.single_apply]

lemma depthTimeSplit_add_data {d : ℕ} (z : Fin (d + 1) → ℝ) (i : Fin d) (t : ℝ) :
    depthTimeSplit (z + t • Pi.single i.castSucc 1) =
      (Function.update (depthTimeSplit z).1 i ((depthTimeSplit z).1 i + t),
        (depthTimeSplit z).2) := by
  apply Prod.ext
  · funext k
    by_cases hki : k = i
    · subst k
      simp [depthTimeSplit, Pi.single_apply]
    · simp [depthTimeSplit, Pi.single_apply, hki]
  · simp [depthTimeSplit, Pi.single_apply]

lemma coordinate_update_min_max {d : ℕ} (L : Fin d → ℝ) (i j : Fin d) (hij : i ≠ j)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (fun k => min ((Function.update L i (L i + t)) k)
      ((Function.update L j (L j + s)) k)) = L ∧
    (fun k => max ((Function.update L i (L i + t)) k)
      ((Function.update L j (L j + s)) k)) =
        Function.update (Function.update L i (L i + t)) j (L j + s) := by
  constructor <;> funext k
  all_goals
    by_cases hki : k = i
    · subst k
      simp [Function.update, hij, min_eq_right (by linarith : L i ≤ L i + t),
        max_eq_left (by linarith : L i ≤ L i + t)]
    · by_cases hkj : k = j
      · subst k
        simp [Function.update, hki, min_eq_left (by linarith : L j ≤ L j + s),
          max_eq_right (by linarith : L j ≤ L j + s)]
      · simp [Function.update, hki, hkj]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
