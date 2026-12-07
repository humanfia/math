import Submission.Obl.SphereFlow__surface_rounding.Algebra
import Submission.Obl.SphereFlow__quarter_pinched_pic2.Algebra
import Submission.Obl.SphereFlow__quarter_pinched_pic2.Geometry
import Submission.Seed.SphereBridge

open Bundle
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (htor : cov.torsion = 0)
  (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)

omit [CompleteSpace E]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
/-- A pointwise orthonormal pair extends to globally smooth fields; no global
frame or orientability assumption is involved. -/
theorem exists_orthonormal_fields (hdim : Module.finrank ℝ E = 2) (x : M) :
    ∃ U V : Fields I M,
      metricForm x U U = 1 ∧ metricForm x V V = 1 ∧ metricForm x U V = 0 := by
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)
  obtain ⟨u, hu, hux⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
    (I := I) (b 0)
  obtain ⟨v, hv, hvx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
    (I := I) (b 1)
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_, ?_, ?_⟩
  · change inner ℝ (u x) (u x) = 1
    rw [hux, b.inner_eq_ite]; simp
  · change inner ℝ (v x) (v x) = 1
    rw [hvx, b.inner_eq_ite]; simp
  · change inner ℝ (u x) (v x) = 0
    rw [hux, hvx, b.inner_eq_ite]; simp

include htor hmet

omit [T2Space M] in
/-- Curvature symmetries transfer the manifest pointwise dependence of the
last slot to the other three slots. -/
theorem curvatureForm_congr (U : Fields I M) (x : M) (hU : U x ≠ 0)
    (X X' Y Y' Z Z' W W' : Fields I M)
    (hX : X x = X' x) (hY : Y x = Y' x)
    (hZ : Z x = Z' x) (hW : W x = W' x) :
    curvatureForm cov x X Y Z W = curvatureForm cov x X' Y' Z' W' := by
  let R := curvatureForm cov x
  have hl := curvatureForm_last cov htor hmet U x hU
  have hp := pair_exchange R (curvatureForm_first cov x) hl
    (curvatureForm_cyclic cov htor x)
  have hc (A B C D D' : Fields I M) (hD : D x = D' x) :
      R A B C D = R A B C D' := by
    change inner ℝ (curvature cov A B C x) (D x) =
      inner ℝ (curvature cov A B C x) (D' x)
    rw [hD]
  have hc₃ (A B C C' D : Fields I M) (hC : C x = C' x) :
      R A B C D = R A B C' D := by
    rw [hl A B C D, hl A B C' D]
    exact congrArg Neg.neg (hc A B D C C' hC)
  change R X Y Z W = R X' Y' Z' W'
  calc
    R X Y Z W = R Z W X Y := hp X Y Z W
    _ = R Z W X Y' := hc Z W X Y Y' hY
    _ = R Z W X' Y' := hc₃ Z W X X' Y' hX
    _ = R X' Y' Z W := hp Z W X' Y'
    _ = R X' Y' Z W' := hc X' Y' Z W W' hW
    _ = R X' Y' Z' W' := hc₃ X' Y' Z Z' W' hZ

/-- At each point of a surface, the curvature is determined by one scalar.
This statement deliberately makes no local constancy assertion. -/
theorem exists_gaussianCurvature_at (hdim : Module.finrank ℝ E = 2) (x : M) :
    ∃ K : ℝ, ∀ X Y : Fields I M,
      curvatureForm cov x X Y Y X = K *
        (metricForm x X X * metricForm x Y Y - metricForm x X Y ^ 2) := by
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)
  obtain ⟨u, hu, hux⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
    (I := I) (b 0)
  obtain ⟨v, hv, hvx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq
    (I := I) (b 1)
  let U : Fields I M := ⟨u, hu⟩
  let V : Fields I M := ⟨v, hv⟩
  have hU : U x = b 0 := hux
  have hV : V x = b 1 := hvx
  have hUne : U x ≠ 0 := by
    rw [hU]
    exact b.toBasis.ne_zero 0
  have hUU : metricForm x U U = 1 := by
    change inner ℝ (U x) (U x) = 1
    rw [hU, b.inner_eq_ite]; simp
  have hVV : metricForm x V V = 1 := by
    change inner ℝ (V x) (V x) = 1
    rw [hV, b.inner_eq_ite]; simp
  have hUV : metricForm x U V = 0 := by
    change inner ℝ (U x) (V x) = 0
    rw [hU, hV, b.inner_eq_ite]; simp
  have hVU : metricForm x V U = 0 := by
    change inner ℝ (V x) (U x) = 0
    rw [hV, hU, b.inner_eq_ite]; simp
  refine ⟨curvatureForm cov x U V V U, ?_⟩
  intro X Y
  let X' : Fields I M := b.repr (X x) 0 • U + b.repr (X x) 1 • V
  let Y' : Fields I M := b.repr (Y x) 0 • U + b.repr (Y x) 1 • V
  have hX : X' x = X x := by
    change b.repr (X x) 0 • U x + b.repr (X x) 1 • V x = X x
    rw [hU, hV]
    simpa only [Fin.sum_univ_two] using b.sum_repr (X x)
  have hY : Y' x = Y x := by
    change b.repr (Y x) 0 • U x + b.repr (Y x) 1 • V x = Y x
    rw [hU, hV]
    simpa only [Fin.sum_univ_two] using b.sum_repr (Y x)
  have h := sectional_span_two (curvatureForm cov x) (metricForm x)
    (curvatureForm_first cov x) (curvatureForm_last cov htor hmet U x hUne)
    U V hUU hVV hUV hVU
    (b.repr (X x) 0) (b.repr (X x) 1) (b.repr (Y x) 0) (b.repr (Y x) 1)
  change curvatureForm cov x X' Y' Y' X' = curvatureForm cov x U V V U *
    (metricForm x X' X' * metricForm x Y' Y' - metricForm x X' Y' ^ 2) at h
  rw [curvatureForm_congr cov htor hmet U x hUne X' X Y' Y Y' Y X' X hX hY hY hX] at h
  simpa only [metricForm_apply, hX, hY] using h

/-- The Gaussian curvature of the supplied connection and metric on a surface. -/
noncomputable def gaussianCurvature (hdim : Module.finrank ℝ E = 2) (x : M) : ℝ :=
  Classical.choose (exists_gaussianCurvature_at cov htor hmet hdim x)

theorem gaussianCurvature_identity (hdim : Module.finrank ℝ E = 2)
    (x : M) (X Y : Fields I M) :
    curvatureForm cov x X Y Y X = gaussianCurvature cov htor hmet hdim x *
      (metricForm x X X * metricForm x Y Y - metricForm x X Y ^ 2) :=
  Classical.choose_spec (exists_gaussianCurvature_at cov htor hmet hdim x) X Y

/-- Although its definition uses pointwise choices, Gaussian curvature is
smooth: locally it is a smooth sectional numerator divided by a nonzero Gram
determinant. -/
theorem contMDiff_gaussianCurvature (hdim : Module.finrank ℝ E = 2) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (gaussianCurvature cov htor hmet hdim) := by
  intro x
  obtain ⟨U, V, hUU, hVV, hUV⟩ := exists_orthonormal_fields (I := I) hdim x
  let D : M → ℝ := fun y => metricForm y U U * metricForm y V V - metricForm y U V ^ 2
  let N : M → ℝ := fun y => curvatureForm cov y U V V U
  have hD : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ D :=
    ((pairing U U).contMDiff.mul (pairing V V).contMDiff).sub
      ((pairing U V).contMDiff.pow 2)
  have hN : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ N :=
    (pairing (curvature cov U V V) U).contMDiff
  have hDx : D x ≠ 0 := by
    change metricForm x U U * metricForm x V V - metricForm x U V ^ 2 ≠ 0
    rw [hUU, hVV, hUV]
    norm_num
  have hne : ∀ᶠ y in nhds x, D y ≠ 0 := hD.continuous.continuousAt.eventually_ne hDx
  apply ((hN x).div₀ (hD x) hDx).congr_of_eventuallyEq
  filter_upwards [hne] with y hy
  exact (eq_div_iff hy).mpr (gaussianCurvature_identity cov htor hmet hdim y U V).symm

theorem gaussianCurvature_pos (hdim : Module.finrank ℝ E = 2)
    (hpos : ∀ X Y : Fields I M, ∀ x : M,
      metricForm x X X = 1 → metricForm x Y Y = 1 → metricForm x X Y = 0 →
      0 < curvatureForm cov x X Y Y X) (x : M) :
    0 < gaussianCurvature cov htor hmet hdim x := by
  obtain ⟨U, V, hUU, hVV, hUV⟩ := exists_orthonormal_fields (I := I) hdim x
  have h := hpos U V x hUU hVV hUV
  rw [gaussianCurvature_identity cov htor hmet hdim, hUU, hVV, hUV] at h
  simpa using h

end Submission.Obl.SphereFlow__surface_rounding
