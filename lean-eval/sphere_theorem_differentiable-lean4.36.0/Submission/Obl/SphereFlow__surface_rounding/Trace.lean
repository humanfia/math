import Submission.Obl.SphereFlow__surface_rounding.Gradient
import Submission.Obl.SphereFlow__quarter_pinched_pic2.Geometry

/-!
# Two-dimensional Parseval and smooth divergence

The trace of the derivative of a vector field is independent of the choice of
orthonormal frame. In dimension two its expression is a sum of two diagonal
entries; Parseval cancels the quadratic gradient terms in conformal curvature.
-/

open Bundle ContinuousLinearMap Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthonormal pair in dimension two is an orthonormal basis. -/
theorem exists_orthonormalBasis_pair (hdim : Module.finrank ℝ V = 2)
    (u v : V) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ V, b 0 = u ∧ b 1 = v := by
  let w : Fin 2 → V := ![u, v]
  have ho : Orthonormal ℝ w := by
    apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j
    · exact hu
    · exact huv
    · exact (real_inner_comm v u).symm.trans huv
    · exact hv
  let b := basisOfOrthonormalOfCardEqFinrank ho (by simpa using hdim.symm)
  have hb : Orthonormal ℝ b := by
    simpa only [b, coe_basisOfOrthonormalOfCardEqFinrank] using ho
  refine ⟨b.toOrthonormalBasis hb, ?_, ?_⟩ <;>
    simp [b, w, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

/-- Parseval in an arbitrary orthonormal pair on a two-dimensional space. -/
theorem inner_sq_add_inner_sq_of_finrank_two (hdim : Module.finrank ℝ V = 2)
    (u v w : V) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) :
    inner ℝ w u ^ 2 + inner ℝ w v ^ 2 = inner ℝ w w := by
  obtain ⟨b, hb₀, hb₁⟩ := exists_orthonormalBasis_pair hdim u v hu hv huv
  have h := b.sum_inner_mul_inner w w
  simpa only [Fin.sum_univ_two, hb₀, hb₁, real_inner_comm u w,
    real_inner_comm v w, pow_two] using h

/-- A trace is the same diagonal sum in every orthonormal pair in dimension two. -/
theorem trace_eq_pair_of_finrank_two (hdim : Module.finrank ℝ V = 2)
    (L : V →ₗ[ℝ] V) (u v : V) (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (huv : inner ℝ u v = 0) :
    LinearMap.trace ℝ V L = inner ℝ (L u) u + inner ℝ (L v) v := by
  obtain ⟨b, hb₀, hb₁⟩ := exists_orthonormalBasis_pair hdim u v hu hv huv
  simpa only [Fin.sum_univ_two, hb₀, hb₁, real_inner_comm u (L u),
    real_inner_comm v (L v)] using LinearMap.trace_eq_sum_inner L b

end Algebra

section Trace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Trace as a continuous linear functional on endomorphisms. -/
noncomputable def endomorphismTrace : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))

theorem endomorphismTrace_apply (L : E →L[ℝ] E) :
    endomorphismTrace L = LinearMap.trace ℝ E L.toLinearMap := rfl

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The trace of a smooth field of tangent endomorphisms is smooth. -/
theorem contMDiff_trace {L : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    (hL : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E))) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E) x (L x))) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞
      (fun x => LinearMap.trace ℝ (TangentSpace I x) (L x).toLinearMap) := by
  intro x
  have h := (contMDiffAt_hom_bundle _).mp (hL x) |>.2
  have ht := (endomorphismTrace (E := E)).contDiff.comp_contMDiffAt h
  apply ht.congr_of_eventuallyEq
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  let a := e.continuousLinearEquivAt ℝ y hy
  have heq : (inCoordinates E (TangentSpace I) E (TangentSpace I) x y x y (L y)).toLinearMap =
      a.toLinearEquiv.conj (L y).toLinearMap := by
    rw [inCoordinates_eq hy hy]
    rfl
  change LinearMap.trace ℝ (TangentSpace I y) (L y).toLinearMap =
    LinearMap.trace ℝ E (inCoordinates E (TangentSpace I) E (TangentSpace I) x y x y (L y)).toLinearMap
  rw [heq, LinearMap.trace_conj']

/-- The divergence of a vector field for a connection is the trace of its
covariant derivative. -/
noncomputable def divergence
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (cov A x).toLinearMap

variable [CompleteSpace E]

/-- A smooth connection gives a smooth divergence of every smooth vector field. -/
theorem contMDiff_divergence
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {A : (x : M) → TangentSpace I x}
    (hA : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (A x))) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (divergence cov A) :=
  contMDiff_trace (Submission.Obl.SphereFlow__quarter_pinched_pic2.smooth_cov cov ⟨A, hA⟩)

variable [RiemannianBundle (TangentSpace I : M → Type _)]

/-- In dimension two divergence is the sum of diagonal covariant derivatives
in any orthonormal pair. -/
theorem divergence_eq_pair (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x) (x : M) (u v : TangentSpace I x)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    divergence cov A x = inner ℝ (cov A x u) u + inner ℝ (cov A x v) v := by
  have h := trace_eq_pair_of_finrank_two (V := TangentSpace I x) hdim (cov A x).toLinearMap
    u v hu hv huv
  exact h

/-- The two-dimensional scalar correction in conformal curvature is minus
the divergence; the quadratic terms cancel by Parseval. -/
theorem surface_conformal_trace_correction (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (A : (x : M) → TangentSpace I x) (x : M) (u v : TangentSpace I x)
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    -inner ℝ (cov A x u) u - inner ℝ (cov A x v) v +
        inner ℝ (A x) u ^ 2 + inner ℝ (A x) v ^ 2 - inner ℝ (A x) (A x) =
      -divergence cov A x := by
  have hp := inner_sq_add_inner_sq_of_finrank_two (V := TangentSpace I x) hdim u v (A x) hu hv huv
  rw [divergence_eq_pair hdim cov A x u v hu hv huv]
  linarith

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Laplacian with the divergence-of-gradient sign convention. -/
noncomputable def laplacian
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (u : M → ℝ) : M → ℝ :=
  divergence cov (gradient (I := I) u)

theorem contMDiff_laplacian
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (laplacian cov u) :=
  contMDiff_divergence cov (contMDiff_gradient hu)

theorem laplacian_eq_pair (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (u : M → ℝ) (x : M) (v w : TangentSpace I x)
    (hv : inner ℝ v v = 1) (hw : inner ℝ w w = 1) (hvw : inner ℝ v w = 0) :
    laplacian cov u x = inner ℝ (cov (gradient (I := I) u) x v) v +
      inner ℝ (cov (gradient (I := I) u) x w) w :=
  divergence_eq_pair hdim cov (gradient (I := I) u) x v w hv hw hvw

/-- A diagonal Hessian entry is a second directional derivative minus the
connection correction. This identifies the gradient trace with the scalar
formula in the Liouville-equation obligation. -/
theorem gradient_cov_inner
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    (X : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x))) (x : M) :
    inner ℝ (cov (gradient (I := I) u) x (X x)) (X x) =
      mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) -
        mvfderiv I u x (cov X x (X x)) := by
  have h := hmet (gradient (I := I) u) X (contMDiff_gradient hu) hX x (X x)
  simp only [gradient_inner] at h
  linarith

/-- The coordinate-free Laplacian agrees with the scalar second-derivative
expression in any smooth orthonormal pair at the evaluation point. -/
theorem laplacian_eq_second_derivatives (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x))) (x : M)
    (hx : inner ℝ (X x) (X x) = 1) (hy : inner ℝ (Y x) (Y x) = 1)
    (hxy : inner ℝ (X x) (Y x) = 0) :
    laplacian cov u x =
      (mvfderiv I (fun y => mvfderiv I u y (X y)) x (X x) -
        mvfderiv I u x (cov X x (X x))) +
      (mvfderiv I (fun y => mvfderiv I u y (Y y)) x (Y x) -
        mvfderiv I u x (cov Y x (Y x))) := by
  rw [laplacian_eq_pair hdim cov u x (X x) (Y x) hx hy hxy,
    gradient_cov_inner cov hmet hu X hX x, gradient_cov_inner cov hmet hu Y hY x]

end Trace

end Submission.Obl.SphereFlow__surface_rounding
