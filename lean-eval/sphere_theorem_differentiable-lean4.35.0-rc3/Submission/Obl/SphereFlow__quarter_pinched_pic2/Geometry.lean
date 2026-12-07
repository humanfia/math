import Mathlib
import ChallengeDeps

/-!
Curvature identities on globally smooth vector fields. Bundling the fields makes the
covariant derivative an ordinary real bilinear map. Torsion identifies its commutator
with the Lie bracket. Jacobi then gives Bianchi and, through the bracket product rule,
the commutator identity for directional derivatives. Metric compatibility gives the
remaining skew symmetry. No pointwise extension or tensoriality theorem is needed.
-/
set_option linter.unusedSectionVars false

open Bundle VectorField
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev Fields (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] := ContMDiffSection I E ∞ (TangentSpace I : M → Type _)

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

lemma smooth_cov (Y : Fields I M) :
    ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E))) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (cov Y x)) := by
  have h := hc.contMDiff.contMDiff (σ := Y) (by simpa using Y.contMDiff.contMDiffOn)
  exact contMDiffOn_univ.mp h

noncomputable def nabla : Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] Fields I M where
  toFun X :=
    { toFun := fun Y ↦ ⟨fun x ↦ cov Y x (X x), (smooth_cov cov Y).clm_bundle_apply X.contMDiff⟩
      map_add' := by
        intro Y Z
        ext x
        exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L (X x))
          (cov.isCovariantDerivativeOnUniv.add Y.mdifferentiableAt Z.mdifferentiableAt)
      map_smul' := by
        intro c Y
        ext x
        exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L (X x))
          (cov.isCovariantDerivativeOnUniv.smul_const c Y.mdifferentiableAt) }
  map_add' := by
    intro X Y
    ext Z x
    exact map_add (cov Z x) (X x) (Y x)
  map_smul' := by
    intro c X
    ext Z x
    exact map_smul (cov Z x) c (X x)

@[simp] lemma nabla_apply (X Y : Fields I M) (x : M) :
    nabla cov X Y x = cov Y x (X x) := rfl

noncomputable def bracket : Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] Fields I M :=
  nabla cov - (nabla cov).flip

@[simp] lemma bracket_apply (X Y : Fields I M) :
    bracket cov X Y = nabla cov X Y - nabla cov Y X := rfl

lemma bracket_eq (htor : cov.torsion = 0) (X Y : Fields I M) :
    ⇑(bracket cov X Y) = mlieBracket I X Y := by
  funext x
  exact (cov.torsion_eq_zero_iff.mp htor) X.mdifferentiableAt Y.mdifferentiableAt

lemma bracket_skew (X Y : Fields I M) : bracket cov X Y = -bracket cov Y X := by
  simp only [bracket_apply]
  abel

lemma bracket_jacobi (htor : cov.torsion = 0) (X Y Z : Fields I M) :
    bracket cov X (bracket cov Y Z) =
      bracket cov (bracket cov X Y) Z + bracket cov Y (bracket cov X Z) := by
  apply ContMDiffSection.coe_injective
  simp only [ContMDiffSection.coe_add, bracket_eq cov htor]
  have : IsManifold I (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 3 M)
  apply leibniz_identity_mlieBracket
  · exact X.contMDiff.of_le (by simp)
  · exact Y.contMDiff.of_le (by simp)
  · exact Z.contMDiff.of_le (by simp)

noncomputable def curvature (X Y Z : Fields I M) : Fields I M :=
  nabla cov X (nabla cov Y Z) - nabla cov Y (nabla cov X Z) -
    nabla cov (bracket cov X Y) Z

lemma curvature_eq (htor : cov.torsion = 0) (X Y Z : Fields I M) (x : M) :
    curvature cov X Y Z x = LeanEval.Geometry.SphereTheorem.curv cov X Y Z x := by
  simp only [curvature, ContMDiffSection.coe_sub, Pi.sub_apply, nabla_apply,
    LeanEval.Geometry.SphereTheorem.curv]
  rw [bracket_eq cov htor]
  rfl

lemma curvature_skew (X Y Z : Fields I M) :
    curvature cov X Y Z = -curvature cov Y X Z := by
  rw [curvature, curvature, bracket_skew cov X Y]
  simp only [map_neg, LinearMap.neg_apply]
  abel

lemma curvature_bianchi (htor : cov.torsion = 0) (X Y Z : Fields I M) :
    curvature cov X Y Z + curvature cov Y Z X + curvature cov Z X Y = 0 := by
  have h := bracket_jacobi cov htor X Y Z
  simp only [bracket_apply, map_sub, LinearMap.sub_apply] at h
  simp only [curvature, bracket_apply, map_sub, LinearMap.sub_apply]
  have h' := sub_eq_zero.mpr h
  convert h' using 1
  abel


abbrev Scalars (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] := ContMDiffMap I (modelWithCornersSelf ℝ ℝ) M ℝ ∞

noncomputable def fmul (f : Scalars I M) (X : Fields I M) : Fields I M :=
  ⟨fun x ↦ f x • X x, f.contMDiff.smul_section X.contMDiff⟩

@[simp] lemma fmul_apply (f : Scalars I M) (X : Fields I M) (x : M) :
    fmul f X x = f x • X x := rfl

noncomputable def direction (X : Fields I M) (f : Scalars I M) : Scalars I M :=
  ⟨fun x ↦ mvfderiv I f x (X x), by
    have ht := f.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)
    exact (contMDiff_snd_tangentBundle_modelSpace ℝ (modelWithCornersSelf ℝ ℝ)).comp
      (ht.comp X.contMDiff)⟩

@[simp] lemma direction_apply (X : Fields I M) (f : Scalars I M) (x : M) :
    direction X f x = mvfderiv I f x (X x) := rfl

lemma bracket_fmul (htor : cov.torsion = 0) (X Y : Fields I M) (f : Scalars I M) :
    bracket cov X (fmul f Y) = fmul (direction X f) Y + fmul f (bracket cov X Y) := by
  ext x
  simp only [ContMDiffSection.coe_add, Pi.add_apply, fmul_apply, direction_apply,
    bracket_eq cov htor]
  exact mlieBracket_smul_right (f.contMDiff.mdifferentiable (by simp) x) Y.mdifferentiableAt

lemma direction_bracket_aux (htor : cov.torsion = 0)
    (X Y Z : Fields I M) (f : Scalars I M) (x : M) :
    direction X (direction Y f) x • Z x =
      (direction (bracket cov X Y) f x + direction Y (direction X f) x) • Z x := by
  have h := bracket_jacobi cov htor X Y (fmul f Z)
  simp only [bracket_fmul cov htor, map_add] at h
  have h := congrArg (fun W : Fields I M ↦ W x) h
  simp only [ContMDiffSection.coe_add, Pi.add_apply, fmul_apply] at h
  have hj := congrArg (fun W : Fields I M ↦ f x • W x) (bracket_jacobi cov htor X Y Z)
  simp only [ContMDiffSection.coe_add, Pi.add_apply, smul_add] at hj
  rw [add_smul]
  have heq : direction X (direction Y f) x • Z x -
      (direction (bracket cov X Y) f x • Z x + direction Y (direction X f) x • Z x) = 0 := by
    calc
      _ = (direction X (direction Y f) x • Z x + direction Y f x • bracket cov X Z x +
          (direction X f x • bracket cov Y Z x + f x • bracket cov X (bracket cov Y Z) x)) -
          (direction (bracket cov X Y) f x • Z x + f x • bracket cov (bracket cov X Y) Z x +
          (direction Y (direction X f) x • Z x + direction X f x • bracket cov Y Z x +
          (direction Y f x • bracket cov X Z x + f x • bracket cov Y (bracket cov X Z) x))) -
          (f x • bracket cov X (bracket cov Y Z) x -
          (f x • bracket cov (bracket cov X Y) Z x + f x • bracket cov Y (bracket cov X Z) x)) := by abel
      _ = 0 := by rw [h, hj]; abel
  exact sub_eq_zero.mp heq


lemma direction_bracket (htor : cov.torsion = 0)
    (X Y U : Fields I M) (f : Scalars I M) (x : M) (hU : U x ≠ 0) :
    direction X (direction Y f) x =
      direction (bracket cov X Y) f x + direction Y (direction X f) x :=
  smul_left_injective ℝ hU (direction_bracket_aux cov htor X Y U f x)

lemma direction_add (X : Fields I M) (f g : Scalars I M) :
    direction X (f + g) = direction X f + direction X g := by
  ext x
  exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x))
    (mvfderiv_add (f.contMDiff.mdifferentiable (by simp) x)
      (g.contMDiff.mdifferentiable (by simp) x))


lemma curvature_add_left (X X' Y Z : Fields I M) :
    curvature cov (X + X') Y Z = curvature cov X Y Z + curvature cov X' Y Z := by
  simp only [curvature, map_add, LinearMap.add_apply]
  abel

lemma curvature_add_middle (X Y Y' Z : Fields I M) :
    curvature cov X (Y + Y') Z = curvature cov X Y Z + curvature cov X Y' Z := by
  simp only [curvature, map_add, LinearMap.add_apply]
  abel

lemma curvature_add_right (X Y Z Z' : Fields I M) :
    curvature cov X Y (Z + Z') = curvature cov X Y Z + curvature cov X Y Z' := by
  simp only [curvature, map_add]
  abel

lemma curvature_smul_left (c : ℝ) (X Y Z : Fields I M) :
    curvature cov (c • X) Y Z = c • curvature cov X Y Z := by
  simp only [curvature, map_smul, LinearMap.smul_apply, smul_sub]

lemma curvature_smul_middle (c : ℝ) (X Y Z : Fields I M) :
    curvature cov X (c • Y) Z = c • curvature cov X Y Z := by
  simp only [curvature, map_smul, LinearMap.smul_apply, smul_sub]

lemma curvature_smul_right (c : ℝ) (X Y Z : Fields I M) :
    curvature cov X Y (c • Z) = c • curvature cov X Y Z := by
  simp only [curvature, map_smul, smul_sub]

section Metric
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

noncomputable def pairing (X Y : Fields I M) : Scalars I M :=
  ⟨fun x ↦ inner ℝ (X x) (Y x), ContMDiff.inner_bundle (E := TangentSpace I) X.contMDiff Y.contMDiff⟩

@[simp] lemma pairing_apply (X Y : Fields I M) (x : M) :
    pairing X Y x = inner ℝ (X x) (Y x) := rfl

lemma pairing_symm (X Y : Fields I M) : pairing X Y = pairing Y X := by
  ext x
  exact (real_inner_comm (X x) (Y x)).symm

lemma direction_pairing (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (X Y Z : Fields I M) :
    direction X (pairing Y Z) = pairing (nabla cov X Y) Z + pairing Y (nabla cov X Z) := by
  ext x
  exact hmet Y Z Y.contMDiff Z.contMDiff x (X x)

lemma curvature_metric_skew (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (U X Y Z W : Fields I M) (x : M) (hU : U x ≠ 0) :
    inner ℝ (curvature cov X Y Z x) (W x) +
      inner ℝ (Z x) (curvature cov X Y W x) = 0 := by
  have h := direction_bracket cov htor X Y U (pairing Z W) x hU
  simp only [direction_pairing cov hmet, direction_add] at h
  simp only [ContMDiffMap.coe_add, Pi.add_apply, pairing_apply] at h
  simp only [curvature, ContMDiffSection.coe_sub, Pi.sub_apply, inner_sub_left, inner_sub_right]
  linarith


noncomputable def curvatureForm (x : M) :
    Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y ↦
        { toFun := fun Z ↦
            { toFun := fun W ↦ inner ℝ (curvature cov X Y Z x) (W x)
              map_add' := by intros; simp [inner_add_right]
              map_smul' := by intros; simp [inner_smul_right] }
          map_add' := by
            intro Z Z'; ext W
            simp only [curvature_add_right, ContMDiffSection.coe_add, Pi.add_apply, inner_add_left,
              LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          map_smul' := by
            intro c Z; ext W
            simp only [curvature_smul_right, ContMDiffSection.coe_smul, Pi.smul_apply,
              real_inner_smul_left, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk] }
      map_add' := by
        intro Y Y'; ext Z W
        simp only [curvature_add_middle, ContMDiffSection.coe_add, Pi.add_apply, inner_add_left,
          LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := by
        intro c Y; ext Z W
        simp only [curvature_smul_middle, ContMDiffSection.coe_smul, Pi.smul_apply,
          real_inner_smul_left, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk] }
  map_add' := by
    intro X X'; ext Y Z W
    simp only [curvature_add_left, ContMDiffSection.coe_add, Pi.add_apply, inner_add_left,
      LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
  map_smul' := by
    intro c X; ext Y Z W
    simp only [curvature_smul_left, ContMDiffSection.coe_smul, Pi.smul_apply,
      real_inner_smul_left, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk]

@[simp] lemma curvatureForm_apply (x : M) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W = inner ℝ (curvature cov X Y Z x) (W x) := rfl


noncomputable def metricForm (x : M) : Fields I M →ₗ[ℝ] Fields I M →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y ↦ inner ℝ (X x) (Y x)
      map_add' := by intros; simp [inner_add_right]
      map_smul' := by intros; simp [inner_smul_right] }
  map_add' := by
    intro X Y; ext Z
    simp [inner_add_left]
  map_smul' := by
    intro c X; ext Y
    simp [real_inner_smul_left]

@[simp] lemma metricForm_apply (x : M) (X Y : Fields I M) :
    metricForm x X Y = inner ℝ (X x) (Y x) := rfl

lemma curvatureForm_first (x : M) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W = -curvatureForm cov x Y X Z W := by
  simp only [curvatureForm_apply]
  rw [curvature_skew cov X Y Z]
  simp

lemma curvatureForm_last (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (U : Fields I M) (x : M) (hU : U x ≠ 0) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W = -curvatureForm cov x X Y W Z := by
  have h := curvature_metric_skew cov htor hmet U X Y Z W x hU
  rw [real_inner_comm (curvature cov X Y W x) (Z x)] at h
  simp only [curvatureForm_apply]
  linarith

lemma curvatureForm_cyclic (htor : cov.torsion = 0) (x : M) (X Y Z W : Fields I M) :
    curvatureForm cov x X Y Z W + curvatureForm cov x Y Z X W +
      curvatureForm cov x Z X Y W = 0 := by
  have h := congrArg (fun U : Fields I M ↦ inner ℝ (U x) (W x))
    (curvature_bianchi cov htor X Y Z)
  simpa [inner_add_left] using h

end Metric

end Submission.Obl.SphereFlow__quarter_pinched_pic2
