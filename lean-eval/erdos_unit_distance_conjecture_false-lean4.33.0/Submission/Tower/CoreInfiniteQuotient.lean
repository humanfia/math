import Submission.Tower.CoreKilledAuxiliaryData
import Submission.Tower.FrattiniGolodShafarevich

/-!
# The infinite quotient from core-valued splitting detectors
-/

set_option linter.style.haveILetI false

namespace Submission.Tower

open NumberField

/-- The complete group-theoretic and auxiliary-prime construction using the
sharp relation bound and rank-preserving index-three-core killing. -/
theorem exists_infinite_auxiliary_quotient_of_core_relation_bound
    (F : Type) [Field F] [NumberField F]
    (t dmin : ℕ)
    (hcubic : Module.finrank ℚ F = 3)
    (hdmin : 2 ≤ dmin)
    (hgenG : dmin ≤
      generatorRank (MaxUnramifiedProPGaloisGroup F 3))
    (hG2 : H2Finite 3 (MaxUnramifiedProPGaloisGroup F 3))
    (hrel : relationRank 3 (MaxUnramifiedProPGaloisGroup F 3) ≤
      generatorRank (MaxUnramifiedProPGaloisGroup F 3) + 2)
    (hnumeric : 4 * (dmin + 2 + 3 * t) ≤ dmin ^ 2) :
    ∃ (q : Fin t → ℕ)
      (Q : ProPQuotient 3 (MaxUnramifiedProPGaloisGroup F 3)),
      Function.Injective q ∧
      (∀ b, (q b).Prime) ∧
      (∀ b, q b % 4 = 1) ∧
      (∀ b,
        (∀ 𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
            𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
          ((Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
            Module.finrank ℚ F) ∧
      Infinite Q.Q ∧
      (∀ b (𝔭 : Ideal (𝓞 F)) (h𝔭 : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
        𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
          Q.map (splittingDetectorAt F 3 𝔭 h𝔭 hne) = 1) := by
  classical
  let G := MaxUnramifiedProPGaloisGroup F 3
  let hG : IsFinitelyGeneratedProPGroup 3 G :=
    FiniteTopologicalRank.hyp_FiniteTopologicalRank_proved F 3
  obtain ⟨q, g, hqinj, hqprime, hqmod, hqsplitF, hgcore, hgcover⟩ :=
    exists_core_killed_auxiliary_data F hcubic t
  have hrank :
      generatorRank (G ⧸ closedNormalClosureRange g) = generatorRank G :=
    generatorRank_quotient_eq_of_range_mem_indexPCore 3 G hG g hgcore
  have hgenQ : dmin ≤
      generatorRank (G ⧸ closedNormalClosureRange g) := by
    rw [hrank]
    exact hgenG
  have hQnotSubsingleton :
      ¬ Subsingleton (G ⧸ closedNormalClosureRange g) := by
    intro hsub
    letI : Subsingleton (G ⧸ closedNormalClosureRange g) := hsub
    have hrankZero :
        generatorRank (G ⧸ closedNormalClosureRange g) = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply Nat.sInf_le
      exact ⟨∅, rfl, Subsingleton.elim _ _⟩
    omega
  letI : Nontrivial (G ⧸ closedNormalClosureRange g) :=
    not_subsingleton_iff_nontrivial.mp hQnotSubsingleton
  have hinfinite : Infinite (G ⧸ closedNormalClosureRange g) :=
    infinite_closedNormalClosure_quotient_of_core_rank_bounds
      G hG hG2 g hgcore hrel dmin hdmin hgenQ
        (by simpa [Nat.add_assoc] using hnumeric)
  let Q : ProPQuotient 3 G := proPQuotientOfElements G 3 hG g
  have hQInfinite : Infinite Q.Q := by
    simpa [Q, G, proPQuotientOfElements] using hinfinite
  have hQKilled : ∀ b (𝔭 : Ideal (𝓞 F))
      (h𝔭 : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
      𝔭 ∈ (Ideal.span {(q b : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
        Q.map (splittingDetectorAt F 3 𝔭 h𝔭 hne) = 1 := by
    intro b 𝔭 h𝔭 hne hmem
    obtain ⟨i, hi⟩ := hgcover b 𝔭 h𝔭 hne hmem
    rw [← hi]
    simp [Q, G, proPQuotientOfElements_map_generator G 3 hG g i]
  exact ⟨q, Q, hqinj, hqprime, hqmod, hqsplitF,
    hQInfinite, hQKilled⟩

end Submission.Tower
