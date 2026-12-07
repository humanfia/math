import Submission.Obl.SphereFlow__pic2_rounding.TensorDerivativeAlgebra
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FrameRegularity

/-! A canonical smooth covariant derivative for the tensor representation. -/

open Bundle Set Filter Finset Function
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
open SystemGeometry

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

section Frame

variable {ι : Type} [Fintype ι] (F : SmoothSpanningFrame (I := I) (M := M) ι)

noncomputable def tensorFrameCoefficient (U : Fields I M) (a : ι) : Scalars I M :=
  ⟨fun x => F.coefficients x (U x) a, F.smooth_coefficients a U⟩

theorem tensorFrame_expansion (U : Fields I M) :
    U = ∑ a, fmul (tensorFrameCoefficient F U a) (F.field a) := by
  ext x
  change U x = Submission.Obl.SphereFlow__ScalarEvolution__contracted_bianchi.fieldEval x (∑ a, fmul (tensorFrameCoefficient F U a) (F.field a))
  rw [map_sum]
  exact (F.reconstruct x (U x)).symm

include F in
/-- Smooth-function homogeneity forces a multilinear field evaluation to
depend only on values at a point. -/
theorem multilinear_tensorial_of_fmul {k : ℕ}
    (P : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Fields I M) (Scalars I M))
    (hP : ∀ (X : Fin k → Fields I M) (i : Fin k) (f : Scalars I M) (U : Fields I M),
      P (update X i (fmul f U)) = f * P (update X i U))
    (x : M) (X Y : Fin k → Fields I M) (hXY : ∀ i, X i x = Y i x) :
    P X x = P Y x := by
  classical
  have hslot (Z : Fin k → Fields I M) (i : Fin k) (U V : Fields I M)
      (hUV : U x = V x) : P (update Z i U) x = P (update Z i V) x := by
    rw [tensorFrame_expansion F U, tensorFrame_expansion F V,
      P.map_update_sum, P.map_update_sum]
    change (ContMDiffMap.evalRingHom x) (∑ a, P (update Z i
      (fmul (tensorFrameCoefficient F U a) (F.field a)))) =
        (ContMDiffMap.evalRingHom x) (∑ a, P (update Z i
          (fmul (tensorFrameCoefficient F V a) (F.field a))))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hP, hP]
    change F.coefficients x (U x) a * P (update Z i (F.field a)) x =
      F.coefficients x (V x) a * P (update Z i (F.field a)) x
    rw [hUV]
  let Z (s : Finset (Fin k)) : Fin k → Fields I M := fun i => if i ∈ s then Y i else X i
  have hreplace (s : Finset (Fin k)) : P (Z s) x = P X x := by
    induction s using Finset.induction_on with
    | empty => simp [Z]
    | @insert i s hi ih =>
      have he : Z (insert i s) = update (Z s) i (Y i) := by
        funext j
        by_cases h : j = i
        · subst j; simp [Z]
        · simp [Z, h]
      rw [he]
      have hv : Y i x = Z s i x := by
        simp only [Z, ite_eq_right hi]
        exact (hXY i).symm
      have hs := hslot (Z s) i (Y i) (Z s i) hv
      rw [Function.update_eq_self] at hs
      exact hs.trans ih
  have h := hreplace Finset.univ
  simpa only [Z, Finset.mem_univ, ite_true] using h.symm

end Frame

/-- A normalized finite atlas provides a global spanning family with smooth
linear coefficient functions. -/
theorem exists_tensor_spanning_frame [CompactSpace M] :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (SmoothSpanningFrame (I := I) (M := M) ι) := by
  classical
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] Sys.Rn n := ContinuousLinearEquiv.ofFinrankEq (by simp [Sys.Rn, n])
  obtain ⟨A, p, hchart, _, hsm⟩ := exists_system_atlas (I := I) (M := M) e
  letI : Fintype A.ι := A.instFintype
  have hsupp (a : A.ι) : tsupport (A.σ a) ⊆ (chartAt H (p a)).source := by
    have h := A.σ_supp a
    simpa only [hchart a, euclideanChart_source] using h
  exact ⟨A.ι × Fin n, inferInstance,
    ⟨partitionSpanningFrame (Module.finBasis ℝ E) p A.σ hsm hsupp A.σ_sum⟩⟩

variable [CompactSpace M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [cov.ContMDiffCovariantDerivative ∞]

/-- The covariant derivative is again a smooth pointwise tensor. -/
noncomputable def SmoothTensor.covariantDerivative {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k) : SmoothTensor (I := I) (M := M) (k + 1) where
  eval := tensorDerivativeEval cov T
  tensorial := by
    obtain ⟨ι, hι, ⟨F⟩⟩ := exists_tensor_spanning_frame (I := I) (M := M)
    letI := hι
    exact multilinear_tensorial_of_fmul F (tensorDerivativeEval cov T)
      (tensorDerivativeEval_fmul cov T)

theorem SmoothTensor.covariantDerivative_cons {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k) (A : Fields I M) (X : Fin k → Fields I M) :
    (T.covariantDerivative cov).eval (Fin.cons A X) =
      dir A (T.eval X) - ∑ i, T.eval (update X i (nabla cov A (X i))) :=
  tensorDerivativeEval_cons cov T A X

/-- The constructed tensor satisfies the covariant Leibniz identity. -/
theorem SmoothTensor.isDerivative_covariantDerivative {k : ℕ}
    (T : SmoothTensor (I := I) (M := M) k) : T.IsDerivative cov (T.covariantDerivative cov) := by
  intro A X x
  have h := congrArg (fun f : Scalars I M => f x) (T.covariantDerivative_cons cov A X)
  change (T.covariantDerivative cov).eval (Fin.cons A X) x =
    dir A (T.eval X) x - (ContMDiffMap.evalRingHom x)
      (∑ i, T.eval (update X i (nabla cov A (X i)))) at h
  rw [map_sum] at h
  exact (eq_sub_iff_add_eq.mp h).symm

end Submission.Obl.SphereFlow__pic2_rounding
