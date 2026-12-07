import Submission.Obl.SphereFlow__pic2_rounding.Frames
import Submission.Obl.SphereFlow__pic2_rounding.Cone
import Submission.Obl.SphereFlow__quarter_pinched_pic2

/-!
Linear extension of tangent vectors to smooth fields and pullback of the curvature
four-form. This gives a finite-dimensional PIC2 form to which the compact cone lemmas
apply. Independence of the chosen extension is not used or asserted here.
-/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__pic2_rounding

/-- Multilinear forms on a finite-dimensional real space are continuous, by basis expansion. -/
theorem continuous_multilinear_finiteDimensional
    {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (R : MultilinearMap (RingHom.id ℝ) (fun _ : ι ↦ V) ℝ) :
    Continuous R := by
  classical
  let e := Module.finBasis ℝ V
  have heq : (fun X ↦ R X) = fun X : ι → V ↦
      ∑ r : ι → Fin (Module.finrank ℝ V),
        (∏ j, e.repr (X j) (r j)) * R (fun j ↦ e (r j)) := by
    funext X
    calc
      R X = R (fun j ↦ ∑ i, e.repr (X j) i • e i) :=
        congrArg R (funext fun j ↦ (e.sum_repr (X j)).symm)
      _ = _ := by simp only [R.map_sum, R.map_smul_univ, smul_eq_mul, RingHom.id_apply]
  rw [show (R : (ι → V) → ℝ) = _ from heq]
  apply continuous_finsetSum
  intro r _
  apply Continuous.mul _ continuous_const
  apply continuous_finsetProd
  intro j _
  exact (e.coord (r j)).continuous_of_finiteDimensional.comp (continuous_apply j)

open Submission.Obl.SphereFlow__quarter_pinched_pic2

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Evaluation of a smooth vector field is linear. -/
def fieldEvaluation (x : M) : Fields I M →ₗ[ℝ] TangentSpace I x where
  toFun X := X x
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [CompleteSpace E] in
/-- Tangent-vector extension may be chosen linearly. -/
theorem exists_linear_smooth_extension (x : M) :
    ∃ S : TangentSpace I x →ₗ[ℝ] Fields I M, ∀ v, S v x = v := by
  classical
  let e := Module.finBasis ℝ (TangentSpace I x)
  have he (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      ∃ X : Fields I M, X x = e i := by
    obtain ⟨X, hX, hXx⟩ :=
      Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (e i)
    exact ⟨⟨X, hX⟩, hXx⟩
  choose X hX using he
  let S := e.constr ℝ X
  have hS : (fieldEvaluation (I := I) x).comp S = LinearMap.id := by
    apply e.ext
    intro i
    simpa only [LinearMap.comp_apply, S, Module.Basis.constr_basis, LinearMap.id_apply, fieldEvaluation,
      LinearMap.coe_mk, AddHom.coe_mk]
      using hX i
  exact ⟨S, fun v ↦ congrArg (fun L : TangentSpace I x →ₗ[ℝ] TangentSpace I x ↦ L v) hS⟩

variable [hBundle : RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Pull the smooth-field curvature four-form back along a linear extension at a point. -/
noncomputable def pulledCurvatureForm (x : M) (S : TangentSpace I x →ₗ[ℝ] Fields I M) :
    CurvatureForm (TangentSpace I x) := by
  let R : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 ↦ TangentSpace I x) ℝ :=
    { toFun := fun U ↦ curvatureForm cov x (S (U 0)) (S (U 1)) (S (U 2)) (S (U 3))
      map_update_add' := by
        intro d U i u v
        cases Subsingleton.elim d (instDecidableEqFin 4)
        fin_cases i <;> simp [Function.update, map_add, LinearMap.add_apply]
      map_update_smul' := by
        intro d U i c u
        cases Subsingleton.elim d (instDecidableEqFin 4)
        fin_cases i <;> simp [Function.update, map_smul, LinearMap.smul_apply] }
  exact ⟨R, continuous_multilinear_finiteDimensional R⟩

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem pulledCurvatureForm_apply (x : M) (S : TangentSpace I x →ₗ[ℝ] Fields I M)
    (U : Fin 4 → TangentSpace I x) :
    pulledCurvatureForm cov x S U =
      inner ℝ (curvature cov (S (U 0)) (S (U 1)) (S (U 2)) x) (S (U 3) x) := rfl

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- The manifold PIC2 hypothesis gives strict PIC2 for every linear right inverse of evaluation. -/
theorem pulledCurvatureForm_strictPIC2 (htor : cov.torsion = 0)
    (hpic : StrictPIC2 hBundle.g cov) (x : M)
    (S : TangentSpace I x →ₗ[ℝ] Fields I M) (hS : ∀ v, S v x = v) :
    StrictAlgebraicPIC2 (pulledCurvatureForm cov x S) := by
  intro p hp
  let X : Fin 4 → (y : M) → TangentSpace I y := fun i ↦ S (p.1 i)
  have hX : ∀ i, CMDiff ∞ (T% (X i)) := fun i ↦ (S (p.1 i)).contMDiff
  have hframe : ∀ i j, hBundle.g.inner x (X i x) (X j x) = if i = j then 1 else 0 := by
    intro i j
    change inner ℝ (S (p.1 i) x) (S (p.1 j) x) = if i = j then 1 else 0
    rw [hS, hS]
    exact orthonormal_iff_ite.mp hp.1 i j
  have h := hpic X hX x hframe p.2.1 p.2.2 hp.2.1 hp.2.2
  have heq (u v w z : TangentSpace I x) :
      pulledCurvatureForm cov x S ![u, v, w, z] =
        hBundle.g.inner x (LeanEval.Geometry.SphereTheorem.curv cov (S u) (S v) (S w) x)
          (S z x) := by
    change inner ℝ (curvature cov (S u) (S v) (S w) x) (S z x) = _
    rw [curvature_eq cov htor]
    rfl
  simpa only [pic2Value, heq, X] using h

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
theorem pulledCurvatureForm_quad (x : M) (S : TangentSpace I x →ₗ[ℝ] Fields I M)
    (u v w z : TangentSpace I x) :
    pulledCurvatureForm cov x S ![u, v, w, z] =
      curvatureForm cov x (S u) (S v) (S w) (S z) := rfl

omit [T2Space M] in
theorem pulledCurvatureForm_first (x : M) (S : TangentSpace I x →ₗ[ℝ] Fields I M)
    (u v w z : TangentSpace I x) :
    pulledCurvatureForm cov x S ![u, v, w, z] =
      -pulledCurvatureForm cov x S ![v, u, w, z] := by
  simp only [pulledCurvatureForm_quad]
  exact curvatureForm_first cov x (S u) (S v) (S w) (S z)

omit [T2Space M] in
theorem pulledCurvatureForm_cyclic (htor : cov.torsion = 0)
    (x : M) (S : TangentSpace I x →ₗ[ℝ] Fields I M) (u v w z : TangentSpace I x) :
    pulledCurvatureForm cov x S ![u, v, w, z] +
      pulledCurvatureForm cov x S ![v, w, u, z] +
      pulledCurvatureForm cov x S ![w, u, v, z] = 0 := by
  simp only [pulledCurvatureForm_quad]
  exact curvatureForm_cyclic cov htor x (S u) (S v) (S w) (S z)

omit [T2Space M] in
theorem pulledCurvatureForm_last (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (S : TangentSpace I x →ₗ[ℝ] Fields I M) (hS : ∀ v, S v x = v)
    (u v w z : TangentSpace I x) :
    pulledCurvatureForm cov x S ![u, v, w, z] =
      -pulledCurvatureForm cov x S ![u, v, z, w] := by
  simp only [pulledCurvatureForm_quad]
  by_cases hz : z = 0
  · simp [hz]
  · exact curvatureForm_last cov htor hmet (S z) x (by simpa only [hS] using hz)
      (S u) (S v) (S w) (S z)

omit [T2Space M] in
theorem pulledCurvatureForm_pair_exchange (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (x : M) (S : TangentSpace I x →ₗ[ℝ] Fields I M) (hS : ∀ v, S v x = v)
    (u v w z : TangentSpace I x) :
    pulledCurvatureForm cov x S ![u, v, w, z] =
      pulledCurvatureForm cov x S ![w, z, u, v] := by
  simp only [pulledCurvatureForm_quad]
  by_cases hz : z = 0
  · simp [hz]
  · exact pair_exchange (curvatureForm cov x) (curvatureForm_first cov x)
      (curvatureForm_last cov htor hmet (S z) x (by simpa only [hS] using hz))
      (curvatureForm_cyclic cov htor x) (S u) (S v) (S w) (S z)

omit [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- At each point, choose a linear extension and a positive round-curvature margin.
The margin is uniform over the point's four-frames and PIC2 parameters. -/
theorem exists_pointwise_pic2_margin (htor : cov.torsion = 0)
    (hpic : StrictPIC2 hBundle.g cov) (x : M) :
    ∃ S : TangentSpace I x →ₗ[ℝ] Fields I M, (∀ v, S v x = v) ∧
      ∃ ε : ℝ, 0 < ε ∧ AlgebraicPIC2 (pulledCurvatureForm cov x S - ε • roundForm) := by
  obtain ⟨S, hS⟩ := exists_linear_smooth_extension (I := I) x
  refine ⟨S, hS, ?_⟩
  exact (strictAlgebraicPIC2_iff_sub_round _).mp
    (pulledCurvatureForm_strictPIC2 cov htor hpic x S hS)

end Manifold

end Submission.Obl.SphereFlow__pic2_rounding
