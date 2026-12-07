import Submission.Obl.br3_forced_root_gap_rate_improvement.ExtendedLaw
import Submission.Lib.BR3PacketAssembly.CandidateInformation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3PacketAssembly
open Submission.Lib.BR3PacketFinite.Information

namespace ExtendedLaw

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture}
  {Ω Q T : Type*} [Fintype Ω] [Fintype T] [DecidableEq Q]

/-- Adjoin a uniform member of the ACTUAL current query candidate set.
The first coordinate remains the entire old stochastic sample. -/
noncomputable def candidateExtension (p : ExtendedLaw S D Ω)
    (query : Ω → Q) (cand : Q → Finset T)
    (hne : ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty) :
    ExtendedLaw S D (Ω × T) := by
  have hs := Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec
    p.probability query cand p.nonneg p.total hne
  refine ⟨candidateTable p.probability query cand, fun z => p.site z.1, fun z => p.label z.1,
    fun z => hs.1 z.1 z.2, ?_, ?_⟩
  · simpa only [Fintype.sum_prod_type, candidateTable] using hs.2.2.1
  · intro z hz
    apply p.support z.1
    rw [← hs.2.1 z.1]
    exact hz.trans_le (Finset.single_le_sum (fun t _ => hs.1 z.1 t) (Finset.mem_univ z.2))

theorem candidateExtension_support (p : ExtendedLaw S D Ω)
    (query : Ω → Q) (cand : Q → Finset T)
    (hne : ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty)
    {z : Ω × T} (hz : 0 < (p.candidateExtension query cand hne).probability z) :
    0 < p.probability z.1 ∧ z.2 ∈ cand (query z.1) := by
  have hs := Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec
    p.probability query cand p.nonneg p.total hne
  have hp : 0 < p.probability z.1 := by
    rw [← hs.2.1 z.1]
    exact hz.trans_le (Finset.single_le_sum (fun t _ => hs.1 z.1 t) (Finset.mem_univ z.2))
  refine ⟨hp, ?_⟩
  by_contra hn
  change 0 < Submission.Lib.BR3PacketCredit.uniformCandidateLaw p.probability query cand z.1 z.2 at hz
  simp only [Submission.Lib.BR3PacketCredit.uniformCandidateLaw, ite_eq_right hn, lt_self_iff_false] at hz

/-- Every joint law of old incoming labels survives uniform candidate
sampling exactly. The physical sites have no new copies or mass factors. -/
theorem candidateExtension_old_table (p : ExtendedLaw S D Ω)
    (query : Ω → Q) (cand : Q → Finset T)
    (hne : ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty)
    {A B : Type*} [Fintype A] [Fintype B] (a : Ω → A) (b : Ω → B) :
    FiniteObservations.table (p.candidateExtension query cand hne).probability
      (fun z => a z.1) (fun z => b z.1) = FiniteObservations.table p.probability a b := by
  have hs := Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec
    p.probability query cand p.nonneg p.total hne
  funext x y
  unfold FiniteObservations.table fiberMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hxy : (a ω, b ω) = (x, y)
  · simp only [hxy, ite_true]
    exact hs.2.1 ω
  · simp [hxy]

@[simp] theorem candidateExtension_physicalTable (p : ExtendedLaw S D Ω)
    (query : Ω → Q) (cand : Q → Finset T)
    (hne : ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty) :
    (p.candidateExtension query cand hne).physicalTable = p.physicalTable :=
  p.candidateExtension_old_table query cand hne p.site p.label

@[simp] theorem candidateExtension_score (p : ExtendedLaw S D Ω)
    (query : Ω → Q) (cand : Q → Finset T)
    (hne : ∀ ω, 0 < p.probability ω → (cand (query ω)).Nonempty) (γ : ℝ) :
    (p.candidateExtension query cand hne).score γ = p.score γ := by
  unfold score
  rw [candidateExtension_physicalTable]

end ExtendedLaw

end Submission.Obl.br3_forced_root_gap_rate_improvement
