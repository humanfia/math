import Submission.Tower.GeneratorRankQuotientBound
import Submission.Tower.BurnsideBasis

/-!
If the elements killed in a closed-normal-closure quotient already vanish in
an elementary abelian quotient, that elementary quotient factors through the
killed quotient.  Consequently the corresponding generator-rank lower bound
is retained exactly.
-/

namespace Submission.Tower

set_option linter.style.haveILetI false

theorem generatorRank_closedNormalClosure_ge_of_elementary_quotient
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) [Fact p.Prime]
    (hG : IsFinitelyGeneratedProPGroup p G)
    {m d : ℕ} (g : Fin m → G)
    (φ : G →* Multiplicative (Fin d → ZMod p))
    (hφsurj : Function.Surjective φ)
    (hφcont : Continuous φ)
    (hkill : ∀ i, φ (g i) = 1) :
    d ≤ generatorRank (G ⧸ closedNormalClosureRange g) := by
  classical
  let N : Subgroup G := closedNormalClosureRange g
  have hkerClosed : IsClosed (φ.ker : Set G) := by
    change IsClosed {x : G | φ x = 1}
    exact isClosed_eq hφcont continuous_const
  have hNker : N ≤ φ.ker := by
    apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.normalClosure_le_normal
      rintro x ⟨i, rfl⟩
      exact hkill i
    · exact hkerClosed
  let φQ : (G ⧸ N) →* Multiplicative (Fin d → ZMod p) :=
    QuotientGroup.lift N φ hNker
  have hφQsurj : Function.Surjective φQ := by
    intro y
    obtain ⟨x, rfl⟩ := hφsurj y
    exact ⟨(x : G ⧸ N), QuotientGroup.lift_mk N hNker x⟩
  have hφQcont : Continuous φQ := by
    apply QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
    change Continuous (fun x : G => φQ (QuotientGroup.mk x))
    convert hφcont using 1
    funext x
    exact QuotientGroup.lift_mk' N hNker x
  let Q : ProPQuotient p G := proPQuotientOfElements G p hG g
  have hQfg : IsFinitelyGeneratedProPGroup p (G ⧸ N) := by
    simpa [Q, N, proPQuotientOfElements] using Q.isFinitelyGenerated hG
  exact burnside_basis (G ⧸ N) p hQfg d (Fin d → ZMod p)
    (by simp) φQ hφQsurj hφQcont

theorem nontrivial_closedNormalClosure_of_elementary_quotient
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : ℕ) [Fact p.Prime]
    {m d : ℕ} (g : Fin m → G) (hd : 0 < d)
    (φ : G →* Multiplicative (Fin d → ZMod p))
    (hφsurj : Function.Surjective φ)
    (hφcont : Continuous φ)
    (hkill : ∀ i, φ (g i) = 1) :
    Nontrivial (G ⧸ closedNormalClosureRange g) := by
  classical
  let N : Subgroup G := closedNormalClosureRange g
  have hkerClosed : IsClosed (φ.ker : Set G) := by
    change IsClosed {x : G | φ x = 1}
    exact isClosed_eq hφcont continuous_const
  have hNker : N ≤ φ.ker := by
    apply Subgroup.topologicalClosure_minimal
    · apply Subgroup.normalClosure_le_normal
      rintro x ⟨i, rfl⟩
      exact hkill i
    · exact hkerClosed
  let φQ : (G ⧸ N) →* Multiplicative (Fin d → ZMod p) :=
    QuotientGroup.lift N φ hNker
  have hφQsurj : Function.Surjective φQ := by
    intro y
    obtain ⟨x, rfl⟩ := hφsurj y
    exact ⟨(x : G ⧸ N), QuotientGroup.lift_mk N hNker x⟩
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  exact hφQsurj.nontrivial

end Submission.Tower
