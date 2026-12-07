import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteMenu
import Submission.Obl.br3_forced_root_gap_rate_improvement.SampleCandidates
import Submission.Lib.BR3PacketScore.ScoreLogSum

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Submission.Lib.BR3PacketScore

/-- Exact finite recoding of a physical query fiber, including all
physical sites whether or not the current sample gives them positive mass. -/
theorem coarsenMass_finiteMenu {I Q : Type*} [Fintype I] [DecidableEq Q]
    {query : I → Q} (N : FiniteMenu query) (mass : I → ℝ) (i : I) :
    coarsenMass N.index mass (N.index i) =
      ∑ i' ∈ Finset.univ.filter (fun i' => query i' = query i), mass i' := by
  unfold coarsenMass
  congr 1
  ext i'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, N.index_eq_iff]

/-- The same physical fiber identity at every encoded query, including
unused values of an arbitrary supplied finite menu. -/
theorem coarsenMass_finiteMenu_decode {I Q : Type*} [Fintype I] [DecidableEq Q]
    {query : I → Q} (N : FiniteMenu query) (mass : I → ℝ) (q : Fin N.count) :
    coarsenMass N.index mass q =
      ∑ i ∈ Finset.univ.filter (fun i => query i = N.decode q), mass i := by
  unfold coarsenMass
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← N.decode_index i]
  exact N.decode_injective.eq_iff.symm

namespace ExtendedLaw

/-- Encoding an actual query does not change the candidate probability
law on the full old sample times the original source alphabet. -/
theorem candidateExtension_encode_probability
    {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
    {Ω Q T : Type*} [Fintype Ω] [Fintype T] [DecidableEq Q]
    (p : ExtendedLaw S D Ω) {query : Fin S.m → Q} (N : FiniteMenu query)
    (cand : Q → Finset T)
    (hne : ∀ ω, 0 < p.probability ω → (cand (query (p.site ω))).Nonempty)
    (hne' : ∀ ω, 0 < p.probability ω →
      (cand (N.decode (N.index (p.site ω)))).Nonempty) :
    (p.candidateExtension (fun ω => N.index (p.site ω)) (fun q => cand (N.decode q)) hne').probability =
      (p.candidateExtension (fun ω => query (p.site ω)) cand hne).probability := by
  funext z
  change (if z.2 ∈ cand (N.decode (N.index (p.site z.1))) then
      p.probability z.1 / (cand (N.decode (N.index (p.site z.1)))).card else 0) =
    (if z.2 ∈ cand (query (p.site z.1)) then p.probability z.1 /
      (cand (query (p.site z.1))).card else 0)
  rw [N.decode_index]

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
