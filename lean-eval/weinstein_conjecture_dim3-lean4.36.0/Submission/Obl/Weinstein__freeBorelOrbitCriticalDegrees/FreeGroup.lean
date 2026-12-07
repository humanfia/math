-- From this LOT tree, o064/x0166 at 150d5db, FreeGroup.lean.
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FreePhysicalSlice
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FreeNegativePair
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedQuadraticModel
import Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.BorelDegree

/-! The two possible nonzero degrees in the local relative pair at a free critical orbit. -/

noncomputable section
namespace Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FreePhysicalSlice

open Set Module ProjectiveCell PresentationCharts MorseCongruence SliceHessian CellHomology
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration
open scoped ContDiff Classical

variable {b c N : ℕ} {Y : Type*} [TopologicalSpace Y]

theorem degree (B : Presentation b c N Y) (f : State b c → ℝ) (x : State b c) (n : ℕ) (hn : 0 < n)
    (hf : ContDiff ℝ ∞ f) (inv : ∀ z : ℂ, ‖z‖ = 1 → ∀ v, f (rotate z v) = f v)
    (crit : critical f x) (reg : regularOrbit f x) (free : x.2 ≠ 0) :
    ¬ B.localExact f x n → BorelDegree.FreeDegree (index f x) n N := by
  classical
  obtain ⟨l,hl⟩ := normalized free
  let S := slicePlane b l
  let y := center l x hl
  let g (v : S) := f v.val
  have hg : ContDiff ℝ ∞ g := hf.comp (slicePlane b l).subtypeL.contDiff
  have critg : fderiv ℝ g y = 0 := by
    rw [show fderiv ℝ g y = (fderiv ℝ f x).comp (slicePlane b l).subtypeL from
      ((hf.differentiable (by simp) x).hasFDerivAt.comp y (slicePlane b l).subtypeL.hasFDerivAt).fderiv]
    rw [crit,ContinuousLinearMap.zero_comp]
  let H := fderiv ℝ (fderiv ℝ g) y
  let x' : BorelLift.slice (E := E b) l := ⟨x,by simp [BorelLift.slice,hl]⟩
  have ht : BorelLift.sliceForm (E₀ := E b) l (phase x) ≠ 0 := BorelLift.transverse_phase l x'
  have hi : H.IsInvertible := hessian_slice f hf (phase x) _ ht y reg
  have sig : negativeIndex H = index f x := by
    rw [show H = SliceHessian.restrict (slicePlane b l) (fderiv ℝ (fderiv ℝ f) x) from hessian_restrict _ f hf y]
    exact negativeIndex_slice _ (phase x) ((reg _).mpr (Submodule.subset_span (by simp)))
      (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ ht
  have hinj : Function.Injective H := by
    obtain ⟨T,hT⟩ := hi
    rw [← hT]
    exact T.injective
  obtain ⟨D,e,form,dim⟩ := FixedDiagonal.real_model H (hg.contDiffAt.isSymmSndFDerivAt (by simp)) hinj
  cases n with
  | zero => omega
  | succ k =>
    have physical := local_pair B f inv x l hl k
    have quadratic := morse_pair (Sphere N) g hg y critg hi k
    have normal := negative_pair (Sphere N) (fun v => H v v) e form k
    have h := (physical.trans quadratic).trans normal
    intro hn'
    have hmodel : ¬ ExactMod (RealCell.exitSet (EuclideanSpace ℝ D) (∅ : Set (Sphere N))) k :=
      fun hz => hn' (h.exactness.mpr ((exactMod_pair _ _).mp hz))
    have dimC : finrank ℝ (Cx N) = 2*N := by simp [Cx,Module.finrank_pi_fintype]; omega
    have d := BorelDegree.free_degree_of_nonzero (EuclideanSpace ℝ D) (Cx N) dimC hmodel
    have rankE : finrank ℝ (EuclideanSpace ℝ D) = index f x := calc
      _ = D.ncard := by rw [finrank_euclideanSpace,Set.fintypeCard_eq_ncard]
      _ = _ := dim.symm
      _ = negativeIndex H := (FixedSignature.negative_dimension H).symm
      _ = _ := sig
    simpa only [rankE,Nat.cast_succ] using d

end Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FreePhysicalSlice
