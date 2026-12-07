import Submission.Tower.IndexPCore
import Submission.Tower.GolodShafarevichQuotient

/-!
# Golod--Shafarevich after rank-preserving prime killing
-/

set_option linter.style.haveILetI false

namespace Submission.Tower

/-- If the killed elements lie in the index-three core, generator rank does
not drop.  A sharp relation bound on the original group and the finite
five-term estimate therefore give `r(Q) ≤ d(Q)+2+k`; a single numerical
inequality at a lower bound for `d(Q)` forces the quotient to be infinite. -/
theorem infinite_closedNormalClosure_quotient_of_core_rank_bounds
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup 3 G)
    (hG2 : H2Finite 3 G)
    {k : ℕ} (g : Fin k → G)
    (hg : ∀ i, g i ∈ indexPCore 3 G)
    (hshaf : relationRank 3 G ≤ generatorRank G + 2)
    (dmin : ℕ) (hdmin : 2 ≤ dmin)
    (hgen : dmin ≤ generatorRank (G ⧸ closedNormalClosureRange g))
    (hnumeric : 4 * (dmin + 2 + k) ≤ dmin ^ 2)
    [Nontrivial (G ⧸ closedNormalClosureRange g)] :
    Infinite (G ⧸ closedNormalClosureRange g) := by
  rw [← not_finite_iff_infinite]
  intro hQfin
  letI : CompactSpace G := hG.compactSpace
  letI : T2Space G := hG.t2Space
  letI : TotallyDisconnectedSpace G := hG.totallyDisconnectedSpace
  letI : IsClosed (closedNormalClosureRange g : Set G) :=
    closedNormalClosureRange.isClosed g
  letI : T1Space (G ⧸ closedNormalClosureRange g) :=
    QuotientGroup.instT1Space
  letI : T2Space (G ⧸ closedNormalClosureRange g) := inferInstance
  letI : Finite (G ⧸ closedNormalClosureRange g) := hQfin
  letI : DiscreteTopology (G ⧸ closedNormalClosureRange g) :=
    Finite.instDiscreteTopology
  have hrank :
      generatorRank (G ⧸ closedNormalClosureRange g) = generatorRank G :=
    generatorRank_quotient_eq_of_range_mem_indexPCore 3 G hG g hg
  have hrelKill :
      relationRank 3 (G ⧸ closedNormalClosureRange g) ≤
        relationRank 3 G + k :=
    FiniteQuotientFiveTerm.relationRank_closedNormalClosure_quotient_le_of_finite
      3 G hG2 g
  have hrelQ :
      relationRank 3 (G ⧸ closedNormalClosureRange g) ≤
        generatorRank (G ⧸ closedNormalClosureRange g) + 2 + k := by
    calc
      relationRank 3 (G ⧸ closedNormalClosureRange g) ≤
          relationRank 3 G + k := hrelKill
      _ ≤ (generatorRank G + 2) + k := Nat.add_le_add_right hshaf k
      _ = generatorRank (G ⧸ closedNormalClosureRange g) + 2 + k := by
        rw [hrank]
  have hQp : IsPGroup 3 (G ⧸ closedNormalClosureRange g) := by
    let Q : ProPQuotient 3 G := proPQuotientOfElements G 3 hG g
    letI : DiscreteTopology Q.Q := by
      change DiscreteTopology (G ⧸ closedNormalClosureRange g)
      infer_instance
    have h := Q.isProP (⊥ : Subgroup Q.Q) (isOpen_discrete _)
    exact h.of_equiv QuotientGroup.quotientBot
  have hgs := Submission.FiniteGS.finite_golod_shafarevich_inequality
    3 (G ⧸ closedNormalClosureRange g) hQp
      (inferInstance : Nontrivial (G ⧸ closedNormalClosureRange g))
  have hrelReal :
      (relationRank 3 (G ⧸ closedNormalClosureRange g) : ℝ) ≤
        generatorRank (G ⧸ closedNormalClosureRange g) + 2 + k := by
    exact_mod_cast hrelQ
  have hnumericReal :
      (4 * (dmin + 2 + k) : ℕ) ≤ (dmin : ℝ) ^ 2 := by
    exact_mod_cast hnumeric
  have hgenReal : (dmin : ℝ) ≤
      generatorRank (G ⧸ closedNormalClosureRange g) := by
    exact_mod_cast hgen
  have hdminReal : (2 : ℝ) ≤ dmin := by exact_mod_cast hdmin
  have hmonotoneProduct :
      0 ≤
        ((generatorRank (G ⧸ closedNormalClosureRange g) : ℝ) - dmin) *
          ((generatorRank (G ⧸ closedNormalClosureRange g) : ℝ) + dmin - 4) :=
    mul_nonneg (sub_nonneg.mpr hgenReal) (by linarith)
  push_cast at hrelReal hnumericReal
  norm_num [pow_two] at hgs hnumericReal
  nlinarith

end Submission.Tower
