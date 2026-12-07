import Submission.Obl.Piccirillo__leeKnotHomologyDimension.Matching
import Submission.Obl.Piccirillo__leeKnotHomologyDimension.MatrixRanks

namespace Submission.Obl.Piccirillo__leeKnotHomologyDimension

open Submission.Lib.BraidLee

noncomputable section

variable {b : KnotBraid}

local instance (b : KnotBraid) (i : ℤ) : Fintype (Basis b i) := Fintype.ofFinite _

/-- The differential between consecutive degrees contains the diagonal minor
given by the distinguished colored edges. -/
theorem matching_rank {i k : ℤ} (hk : k = i + 1) (A : Matrix (Basis b k) (Basis b i) ℂ)
    (hA : ∀ z a, A z a ≠ 0 ↔ ColoredEdge a.val z.val) :
    Nat.card (Lower b i) ≤ A.rank ∧ Nat.card (Upper b k) ≤ A.rank := by
  classical
  let e := matching (b := b) i k hk
  have he (a : Lower b i) : (e a).val.val = partner a.val.val a.property.1 := rfl
  have hr : Nat.card (Lower b i) ≤ A.rank := by
    apply card_le_rank_of_matching A (fun a : Lower b i => (e a).val) Subtype.val
    intro x y
    rw [hA]
    constructor
    · intro h
      apply e.injective
      apply Subtype.ext
      apply Subtype.ext
      rw [he y]
      exact unique_partner h y.property.1 y.property.2 (e x).property.2
    · rintro rfl
      rw [he]
      exact edge_to_partner _ x.property.2
  exact ⟨hr, (Nat.card_congr e).symm ▸ hr⟩

theorem colored_rank_sum
    (B : Matrix (Basis b 1) (Basis b 0) ℂ) (A : Matrix (Basis b 0) (Basis b (-1)) ℂ)
    (hB : ∀ z a, B z a ≠ 0 ↔ ColoredEdge a.val z.val)
    (hA : ∀ z a, A z a ≠ 0 ↔ ColoredEdge a.val z.val)
    (hBA : B * A = 0) :
    A.rank + B.rank + 2 = Nat.card (Basis b 0) := by
  classical
  have hrA := (matching_rank (by decide : (0 : ℤ) = -1+1) A hA).2
  have hrB := (matching_rank (by decide : (1 : ℤ) = 0+1) B hB).1
  have hp := card_partition b
  let P (a : Basis b 0) := ¬ Isolated a.val
  have hrow (z : Basis b 0) (hz : ¬P z) (a : Basis b (-1)) : A z a = 0 := by
    by_contra hn
    obtain ⟨hc, j, he⟩ := (hA z a).mp hn
    have hf := free_of_edge he hc
    rw [hc] at hf
    exact hz (fun hi => hi j hf)
  have hcol (a : Basis b 0) (ha : ¬P a) (z : Basis b 1) : B z a = 0 := by
    by_contra hn
    obtain ⟨hc, j, he⟩ := (hB z a).mp hn
    exact ha (fun hi => hi j (free_of_edge he hc))
  have hs := rank_sum_le_complement B A P hBA hrow hcol
  have hcard : 2 + Nat.card (Subtype P) = Nat.card (Basis b 0) := by
    rw [← card_isolated b, ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _)
  omega

end

end Submission.Obl.Piccirillo__leeKnotHomologyDimension
