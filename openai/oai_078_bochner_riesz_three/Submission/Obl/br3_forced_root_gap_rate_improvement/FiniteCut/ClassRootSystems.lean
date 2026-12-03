-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/ClassRootSystems.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CoefficientClasses
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.ClassRootBound
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RootSubsets

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators

namespace GreedyCoefficientClasses

/-- Every positive-output retained synthesis has an actual coefficient
root certificate, including the norm option, obtained from its whole
greedy class cap counts. No retained assigned-fiber closure is required. -/
theorem rootBoundedS_restrictRoots {S : PacketSystem} {B : ClassBounds} {γ ξ : ℝ}
    {nm ng : ℕ}
    (C : GreedyCoefficientClasses S.V S.X S.co Finset.univ S.ε S.ℓ γ (S.HP / 2) ξ nm ng)
    (hB : B.Valid) (hS : S.InClass B) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ : 0 < ξ)
    (j : Fin nm × Fin ng) (ret : Finset (Fin S.n)) (hret : ret ⊆ C.whole j)
    (O : Fin S.m)
    (hpos : 0 < (Cut.PacketSystem.restrictRoots S ret).mass O) :
    (Cut.PacketSystem.restrictRoots S ret).RootBoundedS γ
      ((Real.log ret.card + (3 / 2 : ℝ) * Real.log (C.mass j.1) +
        (1 / 2 : ℝ) * ((j.2.val : ℝ) * ξ + 2 * ξ) * S.ℓ +
          (1 / 2 : ℝ) * Real.log ((⌈B.R⌉₊ : ℝ) ^ 4)) / S.ℓ) := by
  classical
  let T := Cut.PacketSystem.restrictRoots S ret
  have he := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.energy_pos_of_mass_pos
    (S := T) hpos
  have hsupp : ∀ i : Fin S.n, T.co i ≠ 0 → i ∈ ret := by
    intro i hi
    by_contra hn
    apply hi
    simp [T, Cut.PacketSystem.restrictRoots, hn]
  have hcoeff : ∀ i : Fin S.n, i ∈ ret → ‖T.co i‖ ^ 2 ≤ C.mass j.1 := by
    intro i hi
    simpa only [T, Cut.PacketSystem.restrictRoots, if_pos hi] using
      (C.whole_mass_bounds j i (hret hi)).2
  have hne : ret.Nonempty := by
    by_contra hn
    have hz : ∀ i, T.co i = 0 := fun i => by
      by_contra hi
      exact hn ⟨i, hsupp i hi⟩
    have heq : (∑ i, ‖T.co i‖ ^ 2) = 0 := by simp [hz]
    rw [heq] at he
    exact lt_irrefl _ he
  have hell : 0 < S.ℓ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ell_pos hS
  have hHP : 0 ≤ S.HP := (hB.2.1.le.trans hB.2.2.1).trans hS.2.2.2.1
  apply PacketSystem.rootBoundedS_of_class_cap_counts T ret hne hell hHP
    (C.mass_pos j.1) hB.2.2.2.2.1 he hsupp hcoeff
  · intro i _
    have hi := hS.2.2.2.2.2.2.2.2.2.2.1 i
    exact ⟨hi.1, hi.2.1⟩
  · intro U z w b a hb hba ha
    change ((capAtoms S.V S.X ret U z w (S.ε ^ b) (S.ε ^ a)).card : ℝ) ≤
      Real.exp ((((j.2.val : ℝ) * ξ + 2 * ξ) - apWeight γ b a) * S.ℓ)
    exact (show ((capAtoms S.V S.X ret U z w (S.ε ^ b) (S.ε ^ a)).card : ℝ) ≤
        ((capAtoms S.V S.X (C.whole j) U z w (S.ε ^ b) (S.ε ^ a)).card : ℝ) from
      by exact_mod_cast Finset.card_le_card (capAtoms_mono_pop S.V S.X hret U z w _ _)).trans
        (C.cap_count hS.1 hS.2.1 hξ hγ hγ1 hell j U z w hb hba ha)

end GreedyCoefficientClasses

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
