import ChallengeDeps
import Submission.Helpers
import Submission.Obl.hs304_lie_of_no_padic
import Submission.Obl.hs304_chart_reduction
import Submission.Obl.hs304_local_toolkit
import Submission.Obl.hs304_local_exclusion


open scoped Manifold ContDiff

namespace Submission

/-- Root glue (4 children R1–R4): R1 reduces the Lie conclusion to excluding continuous injective
homomorphisms `Multiplicative ℤ_[p] →* G`; such a `φ` gives a faithful continuous
`ℤ_[p]`-action on `M`, which R2 localises to a chart subset O ⊆ ℝⁿ and R4 (fed with the toolkit R3) excludes. Uses the children alone. The statement is the
starter `Submission.lean`'s, unchanged. -/
theorem hilbert_smith {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (n : ℕ) (hn : 1 ≤ n) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [MulAction G M] [ContinuousSMul G M] [FaithfulSMul G M] :
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) G),
      LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ G := by
  refine Submission.hs304_lie_of_no_padic (G := G) (M := M) n hn ?_
  intro p hp φ hφc hφi
  -- the ℤ_[p]-action on `M` through `φ`: `a +ᵥ x = φ (ofAdd a) • x`
  letI act : AddAction (PadicInt p) M :=
    { vadd := fun a x => φ (Multiplicative.ofAdd a) • x
      zero_vadd := fun x => by
        change φ (Multiplicative.ofAdd 0) • x = x
        rw [ofAdd_zero, map_one, one_smul]
      add_vadd := fun a b x => by
        change φ (Multiplicative.ofAdd (a + b)) • x =
          φ (Multiplicative.ofAdd a) • φ (Multiplicative.ofAdd b) • x
        rw [ofAdd_add, map_mul, mul_smul] }
  haveI : ContinuousVAdd (PadicInt p) M := by
    refine ⟨?_⟩
    change Continuous fun q : PadicInt p × M => φ (Multiplicative.ofAdd q.1) • q.2
    exact (hφc.comp (continuous_ofAdd.comp continuous_fst)).smul continuous_snd
  haveI : FaithfulVAdd (PadicInt p) M := by
    refine ⟨fun {a b} h => ?_⟩
    have hab : φ (Multiplicative.ofAdd a) = φ (Multiplicative.ofAdd b) :=
      FaithfulSMul.eq_of_smul_eq_smul fun x => h x
    exact Multiplicative.ofAdd.injective (hφi hab)
  obtain ⟨O, T, hO, hOc, hmaps, h0, hadd, hTc, hfa⟩ :=
    Submission.hs304_chart_reduction n p M hn
  exact Submission.hs304_local_exclusion Submission.hs304_local_toolkit n p O T hn hO hOc
    hmaps h0 hadd hTc hfa

end Submission
