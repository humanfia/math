/-
The numerical argument is adapted from `logical-intelligence/erdos-unit-distance`,
commit `b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ProPGroups/GolodShafarevichTower.lean`.

Unlike that conditional source theorem, this file uses the finite
Golod--Shafarevich inequality already proved in `Submission.FiniteGS` and
records the exact addition-only relation bound needed by the non-Frattini
quotient route.
-/

import Submission.FiniteGS
import Submission.Tower.Cohomology.FiniteQuotientFiveTerm
import Submission.Tower.GeneratorRankQuotientBound

set_option linter.style.haveILetI false

namespace Submission.Tower

/-- The elementary numerical estimate used after killing the `3t` Frobenius
elements, where `t = (ℓ - 1)^2 / 100` uses natural-number division. -/
theorem gsd_numeric_threshold (ℓ d : ℕ) (hℓ : 8 ≤ ℓ) (hd : ℓ - 1 ≤ d) :
    4 * (d + 2 + 3 * ((ℓ - 1) ^ 2 / 100)) ≤ d ^ 2 := by
  have hd7 : 7 ≤ d := by omega
  have hfloor : 100 * ((ℓ - 1) ^ 2 / 100) ≤ d ^ 2 := by
    have h₁ : 100 * ((ℓ - 1) ^ 2 / 100) ≤ (ℓ - 1) ^ 2 :=
      Nat.mul_div_le _ 100
    have h₂ : (ℓ - 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
    exact h₁.trans h₂
  nlinarith [hfloor, sq_nonneg d, sq_nonneg (d - 7), hd7]

/-- The slightly looser numerical estimate used with the weak five-term
bound.  The extra factor of two accounts for the possible drop in generator
rank after killing the `3t` Frobenius elements. -/
theorem gsd_numeric_threshold_weak (ℓ d : ℕ) (hℓ : 8 ≤ ℓ)
    (hd : ℓ - 1 ≤ d) :
    4 * (d + 2 + 6 * ((ℓ - 1) ^ 2 / 100)) ≤ d ^ 2 := by
  have hd7 : 7 ≤ d := by omega
  have hfloor : 100 * ((ℓ - 1) ^ 2 / 100) ≤ d ^ 2 := by
    have h₁ : 100 * ((ℓ - 1) ^ 2 / 100) ≤ (ℓ - 1) ^ 2 :=
      Nat.mul_div_le _ 100
    have h₂ : (ℓ - 1) ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
    exact h₁.trans h₂
  nlinarith [hfloor, sq_nonneg d, sq_nonneg (d - 7), hd7]

/-- A pro-`3` group with the exact generator and relation bounds produced by
the tower construction cannot be finite.  This packages only the final
finite-group contradiction and introduces no arithmetic or cohomological
assumption. -/
theorem infinite_of_gs_rank_bounds
    (ℓ : ℕ) (Q : Type)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (hℓ : 8 ≤ ℓ) (hQp : IsPGroup 3 Q) (hQne : Nontrivial Q)
    (hgen : ℓ - 1 ≤ generatorRank Q)
    (hrel : relationRank 3 Q ≤
      generatorRank Q + 2 + 3 * ((ℓ - 1) ^ 2 / 100)) :
    Infinite Q := by
  rw [← not_finite_iff_infinite]
  intro hQfin
  letI : Finite Q := hQfin
  letI : Nontrivial Q := hQne
  letI : DiscreteTopology Q := Finite.instDiscreteTopology
  have hgs := Submission.FiniteGS.finite_golod_shafarevich_inequality
    3 Q hQp hQne
  have hrelReal :
      (relationRank 3 Q : ℝ) ≤
        (generatorRank Q + 2 + 3 * ((ℓ - 1) ^ 2 / 100) : ℕ) := by
    exact_mod_cast hrel
  have hthreshold := gsd_numeric_threshold ℓ (generatorRank Q) hℓ hgen
  have hthresholdReal :
      (4 * (generatorRank Q + 2 + 3 * ((ℓ - 1) ^ 2 / 100)) : ℕ) ≤
        (generatorRank Q : ℝ) ^ 2 := by
    exact_mod_cast hthreshold
  push_cast at hrelReal
  norm_num [pow_two] at hgs hrelReal hthresholdReal
  nlinarith

/-- The finite Golod--Shafarevich contradiction with the weak five-term
estimate `r(Q) ≤ d(Q) + 2 + 2k`, specialized to `k = 3t`. -/
theorem infinite_of_gs_rank_bounds_weak
    (ℓ : ℕ) (Q : Type)
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    (hℓ : 8 ≤ ℓ) (hQp : IsPGroup 3 Q) (hQne : Nontrivial Q)
    (hgen : ℓ - 1 ≤ generatorRank Q)
    (hrel : relationRank 3 Q ≤
      generatorRank Q + 2 + 6 * ((ℓ - 1) ^ 2 / 100)) :
    Infinite Q := by
  rw [← not_finite_iff_infinite]
  intro hQfin
  letI : Finite Q := hQfin
  letI : Nontrivial Q := hQne
  letI : DiscreteTopology Q := Finite.instDiscreteTopology
  have hgs := Submission.FiniteGS.finite_golod_shafarevich_inequality
    3 Q hQp hQne
  have hrelReal :
      (relationRank 3 Q : ℝ) ≤
        (generatorRank Q + 2 + 6 * ((ℓ - 1) ^ 2 / 100) : ℕ) := by
    exact_mod_cast hrel
  have hthreshold := gsd_numeric_threshold_weak ℓ (generatorRank Q) hℓ hgen
  have hthresholdReal :
      (4 * (generatorRank Q + 2 + 6 * ((ℓ - 1) ^ 2 / 100)) : ℕ) ≤
        (generatorRank Q : ℝ) ^ 2 := by
    exact_mod_cast hthreshold
  push_cast at hrelReal
  norm_num [pow_two] at hgs hrelReal hthresholdReal
  nlinarith

/-- Killing `3 * ((ℓ - 1) ^ 2 / 100)` arbitrary elements of a finitely
generated pro-`3` group still leaves an infinite quotient, provided the
quotient retains generator rank at least `ℓ - 1` and the original group
satisfies the cubic Shafarevich bound `r(G) ≤ d(G) + 2`.

The relation-rank estimate is needed only after assuming that the quotient is
finite.  This is exactly the setting of
`FiniteQuotientFiveTerm.relationRank_closedNormalClosure_quotient_le_of_finite`;
no continuous section of a general infinite profinite quotient is used. -/
theorem infinite_closedNormalClosure_quotient_of_rank_bounds_weak
    (ℓ : ℕ) (hℓ : 8 ≤ ℓ)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup 3 G)
    (hG2 : H2Finite 3 G)
    {k : ℕ} (g : Fin k → G)
    (hk : k = 3 * ((ℓ - 1) ^ 2 / 100))
    (hshaf : relationRank 3 G ≤ generatorRank G + 2)
    (hgen : ℓ - 1 ≤ generatorRank (G ⧸ closedNormalClosureRange g))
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
  have hrelKill :
      relationRank 3 (G ⧸ closedNormalClosureRange g) ≤
        relationRank 3 G + k :=
    FiniteQuotientFiveTerm.relationRank_closedNormalClosure_quotient_le_of_finite
      3 G hG2 g
  have hdrop :
      generatorRank G ≤
        generatorRank (G ⧸ closedNormalClosureRange g) + k :=
    generatorRank_le_quotient_add_k 3 G hG g
  have hrel :
      relationRank 3 (G ⧸ closedNormalClosureRange g) ≤
        generatorRank (G ⧸ closedNormalClosureRange g) + 2 +
          6 * ((ℓ - 1) ^ 2 / 100) := by
    calc
      relationRank 3 (G ⧸ closedNormalClosureRange g)
          ≤ relationRank 3 G + k := hrelKill
      _ ≤ (generatorRank G + 2) + k := Nat.add_le_add_right hshaf k
      _ ≤ (generatorRank (G ⧸ closedNormalClosureRange g) + k + 2) + k := by
        omega
      _ = generatorRank (G ⧸ closedNormalClosureRange g) + 2 +
          6 * ((ℓ - 1) ^ 2 / 100) := by omega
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
        (generatorRank (G ⧸ closedNormalClosureRange g) + 2 +
          6 * ((ℓ - 1) ^ 2 / 100) : ℕ) := by
    exact_mod_cast hrel
  have hthreshold := gsd_numeric_threshold_weak ℓ
    (generatorRank (G ⧸ closedNormalClosureRange g)) hℓ hgen
  have hthresholdReal :
      (4 * (generatorRank (G ⧸ closedNormalClosureRange g) + 2 +
        6 * ((ℓ - 1) ^ 2 / 100)) : ℕ) ≤
        (generatorRank (G ⧸ closedNormalClosureRange g) : ℝ) ^ 2 := by
    exact_mod_cast hthreshold
  push_cast at hrelReal
  norm_num [pow_two] at hgs hrelReal hthresholdReal
  nlinarith

/-- Version of the killed-quotient argument using an absolute upper bound
`b` for the relation rank of `G`.  In this form no comparison between
`generatorRank G` and the class-group rank is needed: the finite-quotient
five-term estimate gives `r(G/N) ≤ b + k` directly. -/
theorem infinite_closedNormalClosure_quotient_of_absolute_relation_bound
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hG : IsFinitelyGeneratedProPGroup 3 G)
    (hG2 : H2Finite 3 G)
    {k : ℕ} (g : Fin k → G)
    (b dmin : ℕ)
    (hrel : relationRank 3 G ≤ b)
    (hgen : dmin ≤ generatorRank (G ⧸ closedNormalClosureRange g))
    (hnumeric : 4 * (b + k) ≤ dmin ^ 2)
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
  have hrelKill :
      relationRank 3 (G ⧸ closedNormalClosureRange g) ≤
        relationRank 3 G + k :=
    FiniteQuotientFiveTerm.relationRank_closedNormalClosure_quotient_le_of_finite
      3 G hG2 g
  have hrelQ :
      relationRank 3 (G ⧸ closedNormalClosureRange g) ≤ b + k :=
    hrelKill.trans (Nat.add_le_add_right hrel k)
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
      (relationRank 3 (G ⧸ closedNormalClosureRange g) : ℝ) ≤ b + k := by
    exact_mod_cast hrelQ
  have hnumericReal : (4 * (b + k) : ℕ) ≤ (dmin : ℝ) ^ 2 := by
    exact_mod_cast hnumeric
  have hgenReal : (dmin : ℝ) ≤
      generatorRank (G ⧸ closedNormalClosureRange g) := by
    exact_mod_cast hgen
  push_cast at hrelReal hnumericReal
  norm_num [pow_two] at hgs hnumericReal
  nlinarith [sq_nonneg
    ((generatorRank (G ⧸ closedNormalClosureRange g) : ℝ) - dmin)]

end Submission.Tower
