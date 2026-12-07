import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentCertificates

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators Classical

/-- The winner's mass is the original integral over its literal retained
coefficient population. No change of root atoms or windows is involved. -/
theorem winningSystem_mass_superpos {S : PacketSystem} {B : ClassBounds}
    (hS : S.InClass B) {q : ℕ} (prep : Fin S.n → Fin q) (j : Fin q) (O : Fin S.m) :
    (winningSystem S prep j).mass O =
      ‖S.pairing O (S.superpos (Finset.univ.filter (fun i => prep i = j)) S.co)‖ ^ 2 := by
  change (RootCut.restrictScale S _ 1).mass O = _
  rw [RootCut.mass_restrictScale hS, one_pow, one_mul,
    RootCut.pairing_superpos_eq_subPairing hS]

/-- Removing coefficients outside the selected class does not change a
candidate integral whose atoms already belong to that class. -/
theorem winningSystem_pairing_subset {S : PacketSystem} {q : ℕ}
    (prep : Fin S.n → Fin q) (j : Fin q) (cand : Finset (Fin S.n))
    (hsub : cand ⊆ Finset.univ.filter (fun i => prep i = j)) (O : Fin S.m) :
    (winningSystem S prep j).pairing O
        ((winningSystem S prep j).superpos cand (winningSystem S prep j).co) =
      S.pairing O (S.superpos cand S.co) := by
  change S.pairing O ((winningSystem S prep j).superpos cand (winningSystem S prep j).co) = _
  apply congrArg (S.pairing O)
  funext v
  change (∑ i ∈ cand, (winningSystem S prep j).co i * S.atom i v) = _
  apply Finset.sum_congr rfl
  intro i hi
  rw [winningSystem_co, if_pos (hsub hi)]

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
