import Submission.Lib.FramedHeatTrace
import Submission.Obl.Weinstein__hessianSpectralWindows

/-! # Smooth physical eigenmodes from the integrated fixed-operator resolution -/

noncomputable section

namespace Submission.Obl.Weinstein__abelianDiracGradingAsymptotic

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedHeatTrace Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert MeasureTheory Set
open scoped Manifold ContDiff RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Transfer the complete smooth Hessian basis to measured L² and reindex it
by the pointwise representatives used in the heat trace. -/
theorem exists_physical_modes (r : ℝ) (u : Configuration I M)
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (s : ℝ) :
    ∃ m : Modes g r u s, ∀ i, WeakEigen g r u s (m.ev i) (m.basis i) := by
  classical
  obtain ⟨R⟩ := hessian_resolution_of_weak_eigen g hu r s
    (fun e _ he => weakEigen_smooth_rep g r u s e hu he)
  let f := field g ∘ R.vector
  have hf : Function.Injective f := by
    intro i j h
    apply R.basis.orthonormal.linearIndependent.injective
    rw [← R.included, ← R.included, (field_injective g h : R.vector i = R.vector j)]
  let e := Equiv.ofInjective f hf
  let b : HilbertBasis R.Index ℝ (SectionL2 g) :=
    ⟨(physicalEquiv g).symm.trans R.basis.repr⟩
  have hb (i : R.Index) : b i = physicalEquiv g (R.basis i) := by
    rw [← b.repr_symm_single i, ← R.basis.repr_symm_single i]
    rfl
  let v := b ∘ e.symm
  have ho : Orthonormal ℝ v := b.orthonormal.comp e.symm e.symm.injective
  have hd : ⊤ ≤ (Submodule.span ℝ (range v)).topologicalClosure := by
    simp only [v, e.symm.surjective.range_comp, b.dense_span, le_refl]
  let b' := HilbertBasis.mk ho hd
  have heq (i) : b' (e i) = physicalEquiv g (R.basis i) := by
    rw [show ⇑b' = v from HilbertBasis.coe_mk ho hd]
    exact (congrArg b (e.symm_apply_apply i)).trans (hb i)
  let m : Modes g r u s :=
    { carrier := range f
      ev := R.value ∘ e.symm
      basis := b'
      eigen := by
        intro i
        obtain ⟨j,rfl⟩ := e.surjective i
        change Eigen g r u s (R.value (e.symm (e j))) (field g (R.vector j))
        rw [e.symm_apply_apply]
        exact (mem_eigenspace_iff g hu r s _ _).mp (Module.End.mem_eigenspace_iff.mpr (R.eigen j))
      represents := by
        intro i
        obtain ⟨j,rfl⟩ := e.surjective i
        rw [heq, ← R.included]
        change (fun x => physicalEquiv g (R.vector j : L2 g) x) =ᵐ[g.vol]
          fun x => fiberEquiv (field g (R.vector j) x)
        rw [physicalEquiv_coe]
        exact smoothAsLp_ae g (R.vector j) }
  refine ⟨m, fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  change WeakEigen g r u s (R.value (e.symm (e j))) (b' (e j))
  rw [e.symm_apply_apply, heq, ← weakFirst_iff, ← R.included]
  intro z
  change ⟪inclusion g (R.vector j), inclusion g (operator g hu r s z)⟫ =
    R.value j * ⟪inclusion g (R.vector j), inclusion g z⟫
  rw [(inclusion g).inner_map_map, (inclusion g).inner_map_map,
    ← operator_symmetric g hu r s (R.vector j) z, R.eigen, real_inner_smul_left]

end Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
