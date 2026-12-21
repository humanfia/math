/-
Adapted from: here:o062
Original proof: o062/x0511, 09164211221fe8418dcb8abf2e1115a02cd44642, Submission/Obl/k4_scalar_mesh_projection/PotentialStateOverlap.lean.
Counts original fine-state choices using real windows, without exact grid coarsening.
-/

import Submission.Lib.K4ScalarCoreAssembly.PotentialInterceptGroups

namespace Submission.Lib.K4ScalarCoreAssembly

open Set MvPolynomial
open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching

/-- One fine original physical state meets only a bounded number of
potential intercepts. The hidden window uses its actual center; no exact
coarsening identity between the fine and intercept grids is required. -/
theorem exists_potential_intercept_state_overlap_constant (D : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ Q : MvPolynomial (Fin 2) ℝ,
      Q.totalDegree ≤ D → ∀ scale K σ : ℝ,
      0 < scale → 1 ≤ K → 0 < σ → σ ≤ scale →
      (∀ z ∈ Icc (-1 : Fin 2 → ℝ) 1, |eval z Q| ≤ K) →
      ∀ (center : Fin 2 → ℝ) (hiddenCenter : ℝ) (G : Finset ℤ),
      center ∈ Icc (-1 : Fin 2 → ℝ) 1 →
      (∀ C ∈ G, ∃ b : Fin 5 → ℝ, ∃ t : ℝ,
        (![t, scalarY b t] : Fin 2 → ℝ) ∈ Icc (-1 : Fin 2 → ℝ) 1 ∧
        (∀ d : Fin 2, |(![t, scalarY b t] : Fin 2 → ℝ) d - center d| ≤ σ) ∧
        |scalarX b t - hiddenCenter| ≤ scale ∧
        |scalarX b t - eval ![t, scalarY b t] Q - interceptCenter scale C| ≤ K * scale) →
      (G.card : ℝ) ≤ L * K := by
  obtain ⟨V, hV, hvariation⟩ := exists_symmetric_square_variation_constant D
  refine ⟨13 + 8 * V, by positivity, ?_⟩
  intro Q hQ scale K σ hscale hK hσ hσscale hnorm center hiddenCenter G hcenter hwitness
  have hK0 : 0 ≤ K := le_trans (by norm_num) hK
  have hcount : (G.card : ℝ) ≤ 4 * (K + 1 / 2) + 4 * (2 * V * K) + 7 := by
    apply intercept_groups_at_joint_cell_card_le G (fun z : Fin 2 → ℝ => eval z Q)
      hiddenCenter (eval center Q) scale (K + 1 / 2) (2 * V * K)
      hscale (by positivity) (by positivity)
    intro C hC
    obtain ⟨b, t, hz, hdist, hhidden, hfit⟩ := hwitness C hC
    let z : Fin 2 → ℝ := ![t, scalarY b t]
    refine ⟨z, scalarX b t, hhidden, ?_, ?_⟩
    · calc
        |eval z Q - eval center Q| ≤ V * K * (|z 0 - center 0| + |z 1 - center 1|) :=
          hvariation Q hQ K hK0 hnorm center hcenter z hz
        _ ≤ V * K * (2 * σ) := mul_le_mul_of_nonneg_left
          (by linarith [hdist 0, hdist 1]) (by positivity)
        _ = (2 * V * K) * σ := by ring
        _ ≤ (2 * V * K) * scale := mul_le_mul_of_nonneg_left hσscale (by positivity)
    · calc
        |scalarX b t - eval z Q - scale * (C : ℝ)| =
            |(scalarX b t - eval z Q - interceptCenter scale C) + scale / 2| := by
              congr 1
              dsimp [interceptCenter]
              ring
        _ ≤ |scalarX b t - eval z Q - interceptCenter scale C| + |scale / 2| := abs_add_le _ _
        _ ≤ K * scale + scale / 2 :=
          add_le_add hfit (le_of_eq (abs_of_nonneg (by positivity)))
        _ = (K + 1 / 2) * scale := by ring
  nlinarith

end Submission.Lib.K4ScalarCoreAssembly
