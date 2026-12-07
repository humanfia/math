import Submission.P2M.Sol_5d399fd7933a49fd862235ef7620e74f
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.DiscreteSubset
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.RemovableSingularity

open Filter Topology Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_finite_curve_biholomorphic_extension {M N A B : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [TopologicalSpace A] [TopologicalSpace B]
    (p : M → A) (q : N → B) (hp : IsProperMap p) (hq : IsProperMap q)
    (h : A ≃ₜ B) (e : OpenPartialHomeomorph M N)
    (hsource : IsDiscrete e.sourceᶜ) (htarget : IsDiscrete e.targetᶜ)
    (he : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source)
    (hcomm : EqOn (q ∘ e) (h ∘ p) e.source)
    (hfinite_q : ∀ a ∈ e.sourceᶜ, (q ⁻¹' {h (p a)}).Finite)
    (hfinite_p : ∀ b ∈ e.targetᶜ, (p ⁻¹' {h.symm (q b)}).Finite) :
    ∃! E : M ≃ₜ N, EqOn E e e.source ∧ EqOn E.symm e.symm e.target ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω E.symm ∧
      q ∘ E = h ∘ p ∧ E '' e.sourceᶜ = e.targetᶜ := by
  first
    | (revert M N A B p q hp hq h e hsource htarget he hcomm hfinite_q hfinite_p; exact @_root_.P2M_Sol_5d399fd7933a49fd862235ef7620e74f.solution)
    | (revert M N A B p q hp hq h e hsource htarget he hcomm hfinite_q hfinite_p; exact no_implicit_lambda% _root_.P2M_Sol_5d399fd7933a49fd862235ef7620e74f.solution)
    | (revert M N A B p q hp hq h e hsource htarget he hcomm hfinite_q hfinite_p; exact _root_.P2M_Sol_5d399fd7933a49fd862235ef7620e74f.solution)
    | (apply _root_.P2M_Sol_5d399fd7933a49fd862235ef7620e74f.solution <;> assumption)
    | exact _root_.P2M_Sol_5d399fd7933a49fd862235ef7620e74f.solution
    | (intros; apply _root_.P2M_Sol_5d399fd7933a49fd862235ef7620e74f.solution <;> assumption)
