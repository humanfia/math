import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleCandidates
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NativeSigma
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.NormalizedSigma

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : Cut.GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : Cut.GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

set_option backward.isDefEq.respectTransparency false in
/-- The literal native local candidate extension is the occupied row of
the normalized one-law completion, including its exact finite table. -/
theorem native_candidate_row_eq {R' θ : ℝ}
    (shift : Cut.GeometricIndex S r bstar → Fin 16)
    (off : Cut.GeometricIndex S r bstar → Fin 4 → ℝ)
    (j : Cut.GeometricIndex S r bstar × Fin q) (hj : 0 < W.currentProb j) :
    let T := winningSystem (F.localSystem j.1) (prep j.1) j.2
    let p := W.localLaw j hj
    let width := 64 * ((2 * R' + 1) * T.ρt)
    let query := fun ω => LocalStrip.query T width (shift j.1) (off j.1) (p.site ω)
    let cand := LocalStrip.candidates T width (shift j.1) (off j.1)
      ((S.ε ^ (-θ) + 2 * R' + 1) * T.ρ0) (W.retained j)
    ∀ (hne : ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty)
      (hpop : ∀ J : Cut.GeometricIndex S r bstar × Fin q,
        Nonempty (Fin (winningSystem (F.localSystem J.1) (prep J.1) J.2).n)),
    (p.candidateExtension query cand hne).probability =
      normalizedCandRow W (nativeCand W R' θ shift off) hpop j := by
  dsimp only
  intro hne hpop
  rw [normalizedCandRow_pos W (nativeCand W R' θ shift off) hpop j hj]
  funext z
  dsimp only [ExtendedLaw.candidateExtension]
  unfold Submission.Lib.BR3PacketAssembly.candidateTable
    Submission.Lib.BR3PacketCredit.uniformCandidateLaw
  rw [W.localLaw_probability j hj]
  simp only [nativeCand, winningSystem, W.localLaw_site] <;>
    (split_ifs <;> rfl)

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
