import Submission.Obl.Piccirillo__shearedGridReducedLeeRank.Leading

namespace Submission.Obl.Piccirillo__shearedGridReducedLeeRank.Quantum

open Submission.Lib BraidLee
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain (diagram)
open scoped Classical
noncomputable section

local instance {b : KnotBraid} (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

variable {b : KnotBraid}

abbrev D (b : KnotBraid) := ordinaryMatrix b ℚ

theorem entry (a z : Enhancement b) :
    D b z a = if quantumDegree z = quantumDegree a then coefficient a z else 0 := by
  simp [D, ordinaryMatrix, leading]

private theorem degree_step {a z : Enhancement b} (hn : coefficient a z ≠ 0) :
    homDegree z = homDegree a + 1 :=
  Submission.Obl.Piccirillo__leeRankStabilization.edge_degree (d := diagram b) hn

theorem image_grade (h : ℤ) (x : Enhancement b → ℚ)
    (hx : ∀ a, x a ≠ 0 → TopBidegree b h a) (z : Enhancement b)
    (hz : (D b).mulVec x z ≠ 0) : TopBidegree b (h + 1) z := by
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨hm, hx'⟩ := mul_ne_zero_iff.mp ha
  change D b z a ≠ 0 at hm
  rw [entry (b := b) a z] at hm
  split_ifs at hm with hq
  · obtain ⟨hh, hg⟩ := hx a hx'
    exact ⟨(degree_step hm).trans (congrArg (· + 1) hh), hq.trans hg⟩
  · exact (hm rfl).elim

/-- A vector in the kernel of the zero-padded top block gives a homogeneous
ordinary cycle with the same values in its source bidegree. -/
theorem homogeneous_cycle (x : Enhancement b → ℚ) (hx : (topBlock b 0).mulVec x = 0) :
    ∃ v : Enhancement b → ℚ, (∀ a, v a ≠ 0 → TopBidegree b 0 a) ∧
      (D b).mulVec v = 0 ∧ (∀ a, TopBidegree b 0 a → v a = x a) := by
  let v (a : Enhancement b) : ℚ := if TopBidegree b 0 a then x a else 0
  have hv (a : Enhancement b) (hn : v a ≠ 0) : TopBidegree b 0 a :=
    of_not_not (fun h => hn (ite_eq_right h))
  refine ⟨v, hv, ?_, fun a ha => ite_eq_left ha⟩
  funext z
  by_cases h : TopBidegree b (0 + 1) z
  · rw [← hx]
    apply Finset.sum_congr rfl
    intro a _
    change D b z a * v a = topBlock b 0 z a * x a
    rw [entry (b := b) a z]
    by_cases e : TopBidegree b 0 a
    · rw [ite_eq_left (h.2.trans e.2.symm), show v a = x a from ite_eq_left e, topBlock, ite_eq_left ⟨e,h⟩]
    · rw [show v a = 0 from ite_eq_right e, mul_zero, topBlock, ite_eq_right (fun k => e k.1), zero_mul]
  · exact of_not_not (fun hn => h (image_grade 0 v hv z hn))

theorem unit_boundary (x : Enhancement b → ℚ) : (D b).mulVec x (allUnit b) = 0 := by
  have hz (a : Enhancement b) : D b (allUnit b) a = 0 := by
    simpa [unitRow, Matrix.mul_apply] using congrFun (congrFun (unitRow_closed b ℚ) ()) a
  simp [Matrix.mulVec, dotProduct, hz]

theorem unit_grade (b : KnotBraid) : TopBidegree b 0 (allUnit b) :=
  ⟨Submission.Obl.Piccirillo__leeFusionRetraction.vertical_degree b _, allUnit_quantum b⟩

end
end Submission.Obl.Piccirillo__shearedGridReducedLeeRank.Quantum
