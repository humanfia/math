import Mathlib

/-!
# Variational solutions in a Dirichlet completion

The input space may have only a seminorm: completion takes care of identifying
functions of zero energy. A Poincare estimate supplies the continuous map into
`L²` when this construction is applied to smooth functions on the manifold.
-/

open Filter Topology UniformSpace

namespace Submission.Obl.SphereFlow__PoissonSurface__weak_solution

section Extension

variable {V F : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Extend a bounded map out of the energy space to its completion. -/
noncomputable def energyExtension (J : V →L[ℝ] F) : Completion V →L[ℝ] F :=
  J.extend Completion.toComplL

lemma energyExtension_coe (J : V →L[ℝ] F) (v : V) :
    energyExtension J (v : Completion V) = J v :=
  J.extend_eq Completion.denseRange_coe (Completion.isUniformInducing_coe V) v

end Extension

section Completion

variable {V F : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Riesz representation of the forcing term in the Dirichlet completion. -/
noncomputable def variationalVector (J : V →L[ℝ] F) (f : F) : Completion V :=
  (InnerProductSpace.toDual ℝ (Completion V)).symm
    (-(innerSL ℝ f).comp (energyExtension J))

lemma variationalVector_spec (J : V →L[ℝ] F) (f : F) (v : Completion V) :
    inner ℝ (variationalVector J f) v = -inner ℝ f (energyExtension J v) := by
  exact InnerProductSpace.toDual_symm_apply

lemma variationalVector_test (J : V →L[ℝ] F) (f : F) (v : V) :
    inner ℝ (variationalVector J f) (v : Completion V) = -inner ℝ f (J v) := by
  rw [variationalVector_spec, energyExtension_coe]

/-- A Green identity on the dense space extends to its energy completion. -/
lemma green_identity_completion (J : V →L[ℝ] F) (v : V) (L : F)
    (hgreen : ∀ w : V, inner ℝ (J w) L = -inner ℝ w v)
    (z : Completion V) :
    inner ℝ (energyExtension J z) L = -inner ℝ z (v : Completion V) := by
  refine Completion.induction_on z ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro w
    simpa only [energyExtension_coe, Completion.inner_coe] using hgreen w

/-- The variational solution satisfies the transposed equation whenever the
smooth test function has a Green identity. -/
lemma variationalVector_weak (J : V →L[ℝ] F) (f : F) (v : V) (L : F)
    (hgreen : ∀ w : V, inner ℝ (J w) L = -inner ℝ w v) :
    inner ℝ (energyExtension J (variationalVector J f)) L = inner ℝ f (J v) := by
  rw [green_identity_completion J v L hgreen, variationalVector_test, neg_neg]

/-- Smooth approximants can be chosen for every vector in the energy completion. -/
lemma exists_energy_approximants (z : Completion V) :
    ∃ s : ℕ → V, Tendsto (fun n => (s n : Completion V)) atTop (𝓝 z) := by
  classical
  have hz : z ∈ closure (Set.range (Completion.coe' : V → Completion V)) :=
    Completion.denseRange_coe z
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp hz
  choose v hv using hs
  exact ⟨v, by simpa only [hv] using ht⟩

/-- A single sequence approximates both the solution and all bounded local
observables, such as derivatives restricted to a compact part of a chart. -/
lemma exists_variational_approximants (J : V →L[ℝ] F) (f : F) :
    ∃ s : ℕ → V,
      Tendsto (fun n => J (s n)) atTop
        (𝓝 (energyExtension J (variationalVector J f))) ∧
      (∀ v : V, Tendsto (fun n => inner ℝ (s n) v) atTop (𝓝 (-inner ℝ f (J v)))) ∧
      CauchySeq s := by
  obtain ⟨s, hs⟩ := exists_energy_approximants (variationalVector J f)
  refine ⟨s, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, energyExtension_coe] using
      (energyExtension J).continuous.continuousAt.tendsto.comp hs
  · intro v
    have hc : Continuous (fun z : Completion V => inner ℝ z (v : Completion V)) :=
      continuous_id.inner continuous_const
    have h := hc.continuousAt.tendsto.comp hs
    simpa only [Function.comp_def, Completion.inner_coe, variationalVector_test] using
      (h : Tendsto (fun n => inner ℝ (s n : Completion V) (v : Completion V)) atTop
        (𝓝 (inner ℝ (variationalVector J f) (v : Completion V))))
  · apply (Completion.isUniformInducing_coe V).cauchy_map_iff.mp
    simpa only [CauchySeq, Filter.map_map, Function.comp_def] using hs.cauchySeq

end Completion

end Submission.Obl.SphereFlow__PoissonSurface__weak_solution
