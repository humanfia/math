-- Adapted from this LOT tree, o008/x0023 at cdadef8, SmoothResolution.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.GraphSpectrum
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianCompact

/-! # Discrete smooth Hessian resolution from regularity of weak square modes -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open Set UniformSpace Module
open scoped RealInnerProductSpace Topology

universe u

namespace DiscreteSpectral

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →ₗ[ℝ] V)

/-- Orthonormalize the algebraic smooth eigenspaces in each finite spectral
band, then assemble them using density in the physical completion. -/
theorem resolution_of_dense (h : A.IsSymmetric)
    (hf : ∀ R, FiniteDimensional ℝ (band A {e | |e| ≤ R}))
    (hd : ((band A univ).map (Completion.toComplₗᵢ (𝕜 := ℝ)).toLinearMap).topologicalClosure = ⊤) :
    Nonempty (Resolution A) := by
  classical
  let W (e : ℝ) := Module.End.eigenspace A e
  let instW (e : ℝ) : FiniteDimensional ℝ (W e) := by
    let S := band A {f | |f| ≤ |e|}
    let : FiniteDimensional ℝ S := hf |e|
    have leS : W e ≤ S := fun _ hv => Submodule.subset_span ⟨e,(show |e| ≤ |e| from le_rfl),Module.End.mem_eigenspace_iff.mp hv⟩
    exact FiniteDimensional.of_injective (Submodule.inclusion leS) (Submodule.inclusion_injective leS)
  let B e := stdOrthonormalBasis ℝ (W e)
  let J := (e : ℝ) × Fin (Module.finrank ℝ (W e))
  let N := ULift.{u} J
  let v (i : N) : V := B i.down.1 i.down.2
  let j : V →ₗᵢ[ℝ] Completion V := Completion.toComplₗᵢ
  have ortho : Orthonormal ℝ v := (h.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun e => (B e).orthonormal)).comp ULift.down ULift.down_injective
  have eigen (i : N) : A (v i) = i.down.1 • v i :=
    Module.End.mem_eigenspace_iff.mp (B i.down.1 i.down.2).property
  have sp : band A univ ≤ Submodule.span ℝ (range v) := by
    apply Submodule.span_le.mpr
    rintro x ⟨e,_,he⟩
    let y : W e := ⟨x,Module.End.mem_eigenspace_iff.mpr he⟩
    have heq : (∑ i, (B e).repr y i • v (ULift.up ⟨e,i⟩)) = x := by
      simpa only [v,map_sum,map_smul,Submodule.subtype_apply,y] using congrArg (W e).subtype ((B e).sum_repr y)
    rw [← heq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩))
  have dense : ⊤ ≤ (Submodule.span ℝ (range (j ∘ v))).topologicalClosure := by
    rw [← hd,Set.range_comp]
    apply Submodule.topologicalClosure_mono
    exact (Submodule.map_mono (f := j.toLinearMap) sp).trans_eq (Submodule.map_span j.toLinearMap (range v))
  refine ⟨⟨N,HilbertBasis.mk (ortho.comp_linearIsometry j) dense,v,fun i => i.down.1,?_,eigen,?_⟩⟩
  · intro i
    exact (congrFun (HilbertBasis.coe_mk (ortho.comp_linearIsometry j) dense) i).symm
  · intro R
    let s := {i : N | |i.down.1| ≤ R}
    let S := band A {e | |e| ≤ R}
    let : FiniteDimensional ℝ S := hf R
    have ort := ortho.comp ((↑) : s → N) Subtype.val_injective
    have hs (i : s) : v i.val ∈ S := Submodule.subset_span ⟨i.val.down.1,i.property,eigen i.val⟩
    let : Finite s := (ort.codRestrict S hs).linearIndependent.finite
    exact Set.toFinite s

end DiscreteSpectral

namespace GraphHilbert

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (A : V →ₗ[ℝ] V)

theorem resolution_of_weak_regular (h : A.IsSymmetric) (hc : IsCompactOperator (inclusion A))
    (hr : WeakSquareRegular A) : Nonempty (DiscreteSpectral.Resolution A) :=
  DiscreteSpectral.resolution_of_dense A h
    (fun R => finite_band_of_compact A h hc _ R (fun _ h => h)) (dense_band_of_regular A h hc hr)

end GraphHilbert

namespace VariationHilbert

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]

/-- The compact graph theorem and Green identity leave exactly weak elliptic
regularity for the construction of the discrete smooth Hessian resolution. -/
theorem hessian_resolution_of_weak_regular {u : Configuration I M}
    (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)
    (hr : GraphHilbert.WeakSquareRegular (operator g hu r t)) :
    Nonempty (DiscreteSpectral.Resolution (operator g hu r t)) :=
  GraphHilbert.resolution_of_weak_regular _ (operator_symmetric g hu r t)
    (hessian_graph_inclusion_compact g hu r t) hr

end VariationHilbert

end Submission.Obl.Weinstein__hessianSpectralWindows
