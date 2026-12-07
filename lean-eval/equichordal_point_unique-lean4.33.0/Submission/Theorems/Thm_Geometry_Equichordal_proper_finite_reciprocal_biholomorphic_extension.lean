import Submission.P2M.Sol_170cd0af336d4abaab04c7dbd495175b
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Set Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_finite_reciprocal_biholomorphic_extension {M N A B C D : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D]
    (p : M → A × B) (q : N → C × D)
    (hp : IsProperMap p) (hq : IsProperMap q)
    (hpf : ∀ y, (p ⁻¹' {y}).Finite) (hqf : ∀ y, (q ⁻¹' {y}).Finite)
    (f : A → C) (g : D → B) (hf : IsProperMap f) (hg : IsProperMap g)
    (hff : ∀ y, (f ⁻¹' {y}).Finite) (hgf : ∀ y, (g ⁻¹' {y}).Finite)
    (e : OpenPartialHomeomorph M N)
    (hsource : IsDiscrete e.sourceᶜ) (htarget : IsDiscrete e.targetᶜ)
    (he : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source)
    (hrecip : ∀ x ∈ e.source,
      (q (e x)).1 = f (p x).1 ∧ g (q (e x)).2 = (p x).2) :
    ∃! E : M ≃ₜ N,
      EqOn E e e.source ∧ EqOn E.symm e.symm e.target ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E.symm ∧
      (∀ x, (q (E x)).1 = f (p x).1 ∧ g (q (E x)).2 = (p x).2) ∧
      E '' e.sourceᶜ = e.targetᶜ := by
  first
    | (revert M N A B C D p q hp hq hpf hqf f g hf hg hff hgf e hsource htarget he hrecip; exact @_root_.P2M_Sol_170cd0af336d4abaab04c7dbd495175b.solution)
    | (revert M N A B C D p q hp hq hpf hqf f g hf hg hff hgf e hsource htarget he hrecip; exact no_implicit_lambda% _root_.P2M_Sol_170cd0af336d4abaab04c7dbd495175b.solution)
    | (revert M N A B C D p q hp hq hpf hqf f g hf hg hff hgf e hsource htarget he hrecip; exact _root_.P2M_Sol_170cd0af336d4abaab04c7dbd495175b.solution)
    | (apply _root_.P2M_Sol_170cd0af336d4abaab04c7dbd495175b.solution <;> assumption)
    | exact _root_.P2M_Sol_170cd0af336d4abaab04c7dbd495175b.solution
    | (intros; apply _root_.P2M_Sol_170cd0af336d4abaab04c7dbd495175b.solution <;> assumption)
