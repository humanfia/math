import Submission.Obl.Piccirillo__leeRankStabilization.Image
import Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.Marked
import Submission.Lib.LeeSaddles.Saddle

namespace Submission.Obl.Piccirillo__extremalChainOfPositiveRank

open Submission.Lib BraidLee
open Submission.Obl.Piccirillo__leeRankStabilization (rank_reached mem_nonempty)
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain
open scoped Classical

noncomputable section

local instance (b : KnotBraid) : Fintype (Enhancement b) := Fintype.ofFinite _

variable {b : KnotBraid}

private theorem rationalWitness (dual : Bool) (k : ℤ)
    (h : 0 < LeeMovieRank.rank (diagram b) dual k) :
    ∃ (x : Enhancement b → ℚ) (o : Bool),
      (∀ a, x a ≠ 0 → homDegree a = 0 ∧ k ≤ if dual then -quantumDegree a else quantumDegree a) ∧
      (∀ z, ∑ a, edge dual z a * x a = 0) ∧
      ∑ a, orientationRow b o a * x a ≠ 0 := by
  rw [rank_reached] at h
  obtain ⟨y, hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp h
  obtain ⟨x, hs, hc, hr⟩ := (mem_nonempty (d := diagram b) (word_pos b) dual k y.val).mp y.property
  have ho : ∃ o, y.val o ≠ 0 := by
    by_contra! hz
    exact hy (Subtype.ext (funext hz))
  obtain ⟨o, ho⟩ := ho
  exact ⟨x, o, hs, hc, fun hz => ho ((congrFun hr o).symm.trans hz)⟩

private theorem edge_residue (dual : Bool) (z a : Enhancement b) (he : edge dual z a ≠ 0) :
    quantumDegree z % 4 = quantumDegree a % 4 := by
  cases dual
  · have h := LeeSaddles.quantumDegree_of_coefficient_ne_zero
      (show coefficient a z ≠ 0 from he)
    omega
  · have h := LeeSaddles.quantumDegree_of_coefficient_ne_zero
      (show coefficient z a ≠ 0 from he)
    omega

/-- Some residue summand of the rational cycle is detected by an orientation row.
Every summand is closed since the differential preserves quantum degree modulo four. -/
theorem homogeneousWitness (dual : Bool) (k : ℤ) (h : 0 < LeeMovieRank.rank (diagram b) dual k) :
    ∃ (x : Enhancement b → ℚ) (o : Bool) (r : ℤ),
      (∀ a, x a ≠ 0 → homDegree a = 0 ∧
        (k ≤ if dual then -quantumDegree a else quantumDegree a) ∧ quantumDegree a % 4 = r) ∧
      (∀ z, ∑ a, edge dual z a * x a = 0) ∧
      ∑ a, orientationRow b o a * x a ≠ 0 := by
  obtain ⟨x, o, hs, hc, ho⟩ := rationalWitness dual k h
  let residue (a : Enhancement b) := quantumDegree a % 4
  let residues := Finset.univ.image residue
  let part (r : ℤ) (a : Enhancement b) := if residue a = r then x a else 0
  have total (a : Enhancement b) : ∑ r ∈ residues, part r a = x a := by
    have hm : residue a ∈ residues := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [part, hm]
  have detected : ∑ r ∈ residues, ∑ a, orientationRow b o a * part r a ≠ 0 := by
    rw [Finset.sum_comm]
    simpa only [← Finset.mul_sum, total] using ho
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero detected
  refine ⟨part r, o, r, ?_, ?_, hr⟩
  · intro a ha
    by_cases hres : residue a = r
    · have hx : x a ≠ 0 := by simpa [part, hres] using ha
      exact ⟨(hs a hx).1, (hs a hx).2, hres⟩
    · simp [part, hres] at ha
  · intro z
    have term (a : Enhancement b) : edge dual z a * part r a =
        if residue z = r then edge dual z a * x a else 0 := by
      by_cases he : edge dual z a = 0
      · simp [he]
      · have hz : residue z = residue a := edge_residue dual z a he
        simp [part, hz, mul_ite]
    simp_rw [term]
    by_cases hz : residue z = r <;> simp [hz, hc]

end
end Submission.Obl.Piccirillo__extremalChainOfPositiveRank
