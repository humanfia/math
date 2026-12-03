import Submission.Obl.hs304_escape_cutoff_decay.VariationalKernel
import Submission.Obl.hs304_escape_cutoff_decay.KernelAssembly

namespace Submission.Obl.hs304_escape_cutoff_decay

open MeasureTheory MeasureTheory.Measure Set Filter Topology

/-- The variational Haar kernel and the finite-window bootstrap give the
normalized escape-rate cutoff. -/
theorem escape_cutoff_decay
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (K : Set G) (hK : IsCompact K) (hKnhds : K ∈ nhds (1 : G))
    (hKsym : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hKnss : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥) :
    ∃ (f : G → ℝ) (D : ℝ), f 1 = 1 ∧
      (∀ x : G, x ∉ K → f x = 0) ∧ 1 ≤ D ∧ Continuous f ∧
      (∀ (x y : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) →
        ((n : ℝ) + 1) * |f (x * y) - f y| ≤ D) := by
  classical
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨u, v, η, c, hu, hcu, hv, hcv, hvbound, hprod, hη, hc, heq, huone⟩ :=
    exists_positive_part_kernel μ K hKnhds
  exact escape_cutoff_decay_of_positive_part μ K hK hKnhds hKsym hKnss u v hu hcu
    hv hcv hvbound hprod hη hc heq huone

end Submission.Obl.hs304_escape_cutoff_decay
