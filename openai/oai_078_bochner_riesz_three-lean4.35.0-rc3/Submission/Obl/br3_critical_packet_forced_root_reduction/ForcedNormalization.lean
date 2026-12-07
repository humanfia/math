/-
Adapted from this LOT tree, obligation o139, session x0504, branch x0504,
commit bb4ed41dae14dc461623b104317f3f4c1eecbcc8, file Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/ForcedNormalization.lean.
Earlier source attribution, where present, is preserved below.
-/

/-
Adapted from this LOT tree, obligation o111, session x0400, branch x0400
at 681a76dccef51c90264f9c2c0e1edfd7169cc3b9, file Submission/Obl/br3_critical_packet_repayment_chains/ForcedNormalization.lean.
The earlier provenance in the source is preserved below.
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.RootWideReclock
import Submission.Obl.br3_critical_packet_forced_root_reduction.NormalizedSaturation
import Submission.Obl.br3_critical_packet_forced_root_reduction.Nonzero

/-!
Uniform forced-root gaps for actual duration-normalized score tests.
The nonzero root coefficient needed for the supremum is derived from the
physical endpoint law, rather than imposed as another analytic hypothesis.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open Filter

namespace ScoreTest

theorem root_gap_unitDuration_uniform {T : ScoreTest} {B : ClassBounds}
    {γ α κ D : ℝ} (hB : B.Valid) (hT : T.Valid B γ)
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hD : T.system.t ≤ D)
    (hgap : κ ≤ (PacketSystem.rootLevel T.system) γ - (PacketSystem.rootWideLevel T.system) γ α) :
    κ / D ≤ (PacketSystem.rootLevel (ScoreTest.unitDuration T).system) γ -
      (PacketSystem.rootWideLevel (ScoreTest.unitDuration T).system) γ (α / D) := by
  have ht := PacketSystem.t_pos_of_inClass hB hT.1
  have hHP : 0 ≤ T.system.HP := ht.le.trans hT.1.2.2.2.2.2.2.1
  have hco := PacketSystem.nonzero_coeff_of_endpointLaw hT.2.2
  exact PacketSystem.root_gap_reclock_uniform hT.1.1 ht hD hγ
    (PacketSystem.ℓ_pos_of_inClass hT.1) hHP hα hκ hco hgap

/-- All inner rows retain one fixed analytic class and their precision
limit. A common duration bound preserves the same gap/window constants
across the entire outer array, even when the classes vary with its rows. -/
theorem forced_array_unitDuration
    {bounds : ℕ → ClassBounds} {tests : ℕ → ℕ → ScoreTest}
    {γ α κ D : ℝ}
    (hB : ∀ j, (bounds j).Valid)
    (hvalid : ∀ j n, (tests j n).Valid (bounds j) γ)
    (hlim : ∀ j, Tendsto (fun n => (tests j n).system.ε) atTop (nhds 0))
    (hγ : 0 ≤ γ) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hduration : ∀ j n, (tests j n).system.t ≤ D)
    (hgap : ∀ j n, κ ≤ (PacketSystem.rootLevel (tests j n).system) γ -
      (PacketSystem.rootWideLevel (tests j n).system) γ α) :
    (∀ j, (ClassBounds.unitDuration (bounds j)).Valid) ∧
      (∀ j, Tendsto (fun n => (ScoreTest.unitDuration (tests j n)).system.ε) atTop (nhds 0)) ∧
      ∀ j n, (ScoreTest.unitDuration (tests j n)).Valid (ClassBounds.unitDuration (bounds j)) γ ∧
        (ScoreTest.unitDuration (tests j n)).system.t = 1 ∧
        κ / D ≤ (PacketSystem.rootLevel (ScoreTest.unitDuration (tests j n)).system) γ -
          (PacketSystem.rootWideLevel (ScoreTest.unitDuration (tests j n)).system) γ (α / D) := by
  refine ⟨fun j => ClassBounds.valid_unitDuration (hB j), ?_, ?_⟩
  · intro j
    exact precision_tendsto_unitDuration (hB j) (tests j) (hvalid j) (hlim j)
  · intro j n
    exact ⟨valid_unitDuration (hB j) (hvalid j n),
      duration_unitDuration (hB j) (hvalid j n),
      root_gap_unitDuration_uniform (hB j) (hvalid j n) hγ hα hκ
        (hduration j n) (hgap j n)⟩

end ScoreTest

end Submission.Obl.br3_critical_packet_forced_root_reduction
