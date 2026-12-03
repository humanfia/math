/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/LocalScores.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalSystems
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalScores
import Submission.Obl.br3_isotropic_uniform_rate_gap.ObsCongruence

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport Submission.Lib.BR3RateModel Submission.Lib.BR3RootSupremum
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- The exact constant-shape score, expressed on its original finite law. -/
theorem apertureTableScore_constant {n m : ℕ} (γ ρ b a : ℝ)
    (c : Fin m → ℝ) (p : Fin n → Fin m → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : (∑ i, ∑ j, p i j) = 1) :
    apertureTableScore γ ρ (fun _ => b) (fun _ => a) c p =
      apertureWeight γ b a +
        (2 * Obs.condEnt (Function.uncurry p) (fun ω => c ω.2) Prod.fst -
          Obs.mutInf (Function.uncurry p) Prod.fst Prod.snd) / Real.log (1 / ρ) := by
  have heq := Obs.frozen_score_sum_eq p (fun i => ∑ j, p i j)
    (fun j => ∑ i, p i j) c hp (fun _ => rfl) (fun _ => rfl)
  unfold apertureTableScore logTransport
  rw [← sum_mul, sum_comm, hp1, one_mul, heq]
  rw [show Obs.tableLaw p = Function.uncurry p from rfl]
  ring

/-- Translating and rescaling the actual time leaves its observation
partition unchanged under every conditional particle law. -/
theorem conditional_time_affine {Ω T : Type*} [Fintype Ω] [DecidableEq T]
    (p : Ω → ℝ) (c : Ω → ℝ) (particle : Ω → T)
    (c₀ P : ℝ) (hP : P ≠ 0) :
    Obs.condEnt p (fun ω => (c ω - c₀) / P) particle =
      Obs.condEnt p c particle := by
  classical
  apply Obs.condEnt_congr
  · intro ω ω'
    simp only [div_left_inj' hP, sub_left_inj]
  · intro ω ω'
    rfl

/-- Identify the actual normalized local aperture score without changing
the sampled endpoint time or introducing an independent copy. -/
theorem conditionalLocalAperture_score {γ ρ t L b a : ℝ}
    (F : ApertureTable γ ρ t L b a) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hba : b ≤ a)
    (N : ℕ) (q : CoarseObservation N (ρ ^ b) F.V F.A₀ F.c)
    (hq : 0 < fiberMass (Function.uncurry F.p)
      (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) q) :
    let G := conditionalLocalAperture F hρ hρ1 hba N q hq
    let p := Obs.condLaw (Function.uncurry F.p)
      (coarseObservation N (ρ ^ b) F.V F.A₀ F.c) q
    apertureTableScore γ ρ G.b G.a G.c G.p =
      apertureWeight γ 0 (a - b) +
        (2 * Obs.condEnt p (fun ω => F.c ω.2) Prod.fst -
          Obs.mutInf p Prod.fst Prod.snd) / Real.log (1 / ρ) := by
  classical
  dsimp only
  let G := conditionalLocalAperture F hρ hρ1 hba N q hq
  have hs := apertureTableScore_constant γ ρ 0 (a - b) G.c G.p G.nonneg G.prob
  change apertureTableScore γ ρ (fun _ => 0) (fun _ => a - b) G.c G.p = _
  rw [hs]
  have ht := conditional_time_affine (Function.uncurry G.p)
    (fun ω => F.c ω.2) Prod.fst ((q.val.1 : ℝ) / (2 : ℝ) ^ N)
    (dyadicTimeWidth N) (dyadicTimeWidth_pos N).ne'
  change apertureWeight γ 0 (a - b) +
    (2 * Obs.condEnt (Function.uncurry G.p)
        (fun ω => (F.c ω.2 - (q.val.1 : ℝ) / (2 : ℝ) ^ N) / dyadicTimeWidth N)
        Prod.fst - Obs.mutInf (Function.uncurry G.p) Prod.fst Prod.snd) /
        Real.log (1 / ρ) = _
  rw [ht]
  rfl

end Submission.Obl.br3_selected_profile_affine_block_laws
