import Mathlib
import ChallengeDeps
import Submission.Obl.Clifford__areaFormulas.ConeJac
import Submission.Obl.Clifford__radialParametrizations.Inverse

/-!
# Inverting the differential on the tangent space of a cone

The inverse Gram operator gives a smooth left inverse on injective maps. The
normal equations put the residual in the orthogonal complement of the range,
which for a hypersurface is the line spanned by the gradient.
-/

open CliffordGaussianReturn Filter Module
open Submission.Obl.Clifford__areaFormulas
open scoped RealInnerProductSpace Topology

namespace Submission.Obl.Clifford__coneTangentInverse

variable {U V : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The least-squares left inverse, used where the Gram operator is invertible. -/
noncomputable def gramLeftInverse (A : U →L[ℝ] V) : V →L[ℝ] U :=
  (A.adjoint.comp A).inverse.comp A.adjoint

theorem gramLeftInverse_spec {A : U →L[ℝ] V} (hi : Function.Injective A) :
    ContDiffAt ℝ 1 gramLeftInverse A ∧ Function.LeftInverse (gramLeftInverse A) A ∧
      (A.adjoint.comp A).comp (gramLeftInverse A) = A.adjoint := by
  have hg : (A.adjoint.comp A).IsInvertible :=
    Clifford__radialParametrizations.invertible (A.adjoint_comp_self_injective_iff.mpr hi)
  refine ⟨?_, hg.inverse_apply_self, ContinuousLinearMap.ext fun w =>
    hg.self_apply_inverse (A.adjoint w)⟩
  have hadj : ContDiffAt ℝ 1 (fun T : U →L[ℝ] V => T.adjoint) A :=
    (ContinuousLinearMap.adjoint : (U →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] U)).contDiff.contDiffAt
  have hgram : ContDiffAt ℝ 1 (fun T : U →L[ℝ] V => T.adjoint.comp T) A :=
    hadj.clm_comp contDiffAt_id
  have hinv := ContDiffAt.comp (f := fun T : U →L[ℝ] V => T.adjoint.comp T) A
    hg.contDiffAt_map_inverse hgram
  exact hinv.clm_comp hadj

/-- In codimension one the normal equations determine the entire projection. -/
theorem projection_of_normal_eq {A : U →L[ℝ] V} {R : V →L[ℝ] U} {n : V}
    (hd : finrank ℝ V = finrank ℝ U + 1) (hi : Function.Injective A)
    (he : (A.adjoint.comp A).comp R = A.adjoint)
    (hn : n ≠ 0) (ht : ∀ v, ⟪n, A v⟫ = 0) (w : V) :
    (A.comp R) w = w - (⟪n, w⟫ / ⟪n, n⟫) • n := by
  have hr : A.range = (ℝ ∙ n)ᗮ := by
    have : Fact (finrank ℝ V = finrank ℝ U + 1) := ⟨hd⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ht v)
    · exact (LinearMap.finrank_range_of_inj (f := A.toLinearMap) hi).trans
        (Submodule.finrank_orthogonal_span_singleton hn).symm
  have hm : w - A (R w) ∈ ℝ ∙ n := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ n), ← hr, A.orthogonal_range,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    exact sub_eq_zero.mpr (congrArg (fun T : V →L[ℝ] U => T w) he.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have hcoeff : c = ⟪n, w⟫ / ⟪n, n⟫ := by
    apply (eq_div_iff (inner_self_ne_zero.mpr hn)).mpr
    rw [← real_inner_smul_right, hc, inner_sub_right, ht, sub_zero]
  rw [← hcoeff, hc, sub_sub_cancel, ContinuousLinearMap.comp_apply]

/-- The coordinate gradient represents the differential in the Euclidean metric. -/
theorem inner_grad {ι : Type} [Fintype ι] [DecidableEq ι] (B : E ι → ℝ) (y : E ι)
    (v : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (grad B y), v⟫ = fderiv ℝ B y v.ofLp := by
  rw [real_inner_comm, inner_dot]
  have h := congrArg (fderiv ℝ B y) ((Pi.basisFun ℝ ι).sum_repr v.ofLp)
  simpa only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr, Pi.basisFun_apply,
    dot, grad, axis, WithLp.ofLp_toLp] using h

end Submission.Obl.Clifford__coneTangentInverse

open Submission.Obl.Clifford__coneTangentInverse

theorem Submission.Clifford.coneTangentInverse :
    ∀ (k : ℕ) (B : CliffordGaussianReturn.W k → ℝ)
      (F : EuclideanSpace ℝ (Fin (k + 4)) → EuclideanSpace ℝ (Fin 5 ⊕ Fin k)),
    CliffordGaussianReturn.cone k B →
    (∀ u : EuclideanSpace ℝ (Fin (k + 4)), u ≠ 0 →
      ContDiffAt ℝ 2 F u ∧ Function.Injective (fderiv ℝ F u) ∧ F u ≠ 0 ∧ B (F u).ofLp = 0) →
    ∃ R : EuclideanSpace ℝ (Fin (k + 4)) →
        EuclideanSpace ℝ (Fin 5 ⊕ Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 4)),
    ∀ u : EuclideanSpace ℝ (Fin (k + 4)), u ≠ 0 →
      ContDiffAt ℝ 1 R u ∧ Function.LeftInverse (R u) (fderiv ℝ F u) ∧
      ((fderiv ℝ F u).adjoint.comp (fderiv ℝ F u)).comp (R u) = (fderiv ℝ F u).adjoint ∧
      (∀ n : EuclideanSpace ℝ (Fin 5 ⊕ Fin k),
        n = WithLp.toLp 2 (CliffordGaussianReturn.grad B (F u).ofLp) →
        ∀ w : EuclideanSpace ℝ (Fin 5 ⊕ Fin k),
          ((fderiv ℝ F u).comp (R u)) w = w - (inner ℝ n w / inner ℝ n n) • n) := by
  intro k B F hB hF
  refine ⟨gramLeftInverse ∘ fderiv ℝ F, ?_⟩
  intro u hu
  obtain ⟨hf, hi, hy, hz⟩ := hF u hu
  obtain ⟨hR, hl, he⟩ := gramLeftInverse_spec hi
  refine ⟨hR.comp u (hf.fderiv_right (by norm_num)), hl, he, ?_⟩
  rintro n rfl
  have hy' : (F u).ofLp ≠ 0 := mt (WithLp.ofLp_eq_zero 2).mp hy
  refine projection_of_normal_eq ?_ hi he ?_ ?_
  · simp
    omega
  · apply (inner_self_ne_zero (𝕜 := ℝ)).mp
    rw [inner_dot]
    exact (hB.2.2.2.2.1 _ hy' hz).1.ne'
  · -- Differentiate the level-set identity in a neighborhood avoiding the vertex.
    have hb : DifferentiableAt ℝ B (forgetT k (F u)) :=
      (hB.1.differentiableOn (by simp)).differentiableAt
        (isOpen_compl_singleton.mem_nhds hy')
    have hcomp := hb.hasFDerivAt.comp u
      ((forgetT k).hasFDerivAt.comp u (hf.differentiableAt (by norm_num)).hasFDerivAt)
    have hzero : B ∘ (forgetT k ∘ F) =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_ne_nhds hu] with x hx
      exact (hF x hx).2.2.2
    have hc := hcomp.unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).congr_of_eventuallyEq hzero)
    intro v
    rw [inner_grad]
    exact DFunLike.congr_fun hc v
