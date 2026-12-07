import Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay.PullbackMetric
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Naturality
import Submission.Obl.SphereFlow__surface_poisson_normalization.Hessian

/-!
# Naturality for maps between two different manifolds

The accepted Ricci-flow library supplies the Koszul formula and its self-map
version. Here the source and target may differ, as they do for a covering map.
-/

open Bundle Set VectorField
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]
  {p : N → M} (hp : IsLocalDiffeomorph J I ∞ p)

/-- Pullback on globally smooth fields for a local diffeomorphism. -/
noncomputable def pullFields : Fields I M →ₗ[ℝ] Fields J N where
  toFun X := ⟨mpullback J I p X,
    X.contMDiff.mpullback_vectorField hp.contMDiff
      (hp.isInvertible_mfderiv (by simp)) (by simp)⟩
  map_add' X Y := by ext y; exact mpullback_add_apply
  map_smul' a X := by ext y; exact mpullback_const_smul_apply

@[simp] theorem pullFields_apply (X : Fields I M) (y : N) :
    pullFields hp X y = (mfderiv J I p y).inverse (X (p y)) := rfl

@[simp] theorem mfderiv_pullFields (X : Fields I M) (y : N) :
    mfderiv J I p y (pullFields hp X y) = X (p y) :=
  (hp.isInvertible_mfderiv (by simp) y).self_apply_inverse _

theorem mfderiv_bracket_pullFields (X Y : Fields I M) (y : N) :
    mfderiv J I p y (mlieBracket J (pullFields hp X) (pullFields hp Y) y) =
      mlieBracket I X Y (p y) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  have : IsManifold J (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold J 2 N)
  change mfderiv J I p y (mlieBracket J (mpullback J I p X) (mpullback J I p Y) y) = _
  rw [← mpullback_mlieBracket X.mdifferentiableAt Y.mdifferentiableAt
    (hp.contMDiff y) (by simp)]
  exact (hp.isInvertible_mfderiv (by simp) y).self_apply_inverse _

theorem mvfderiv_comp_pullFields (X : Fields I M) (a : M → ℝ)
    (ha : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ a) (y : N) :
    mvfderiv J (a ∘ p) y (pullFields hp X y) = mvfderiv I a (p y) (X (p y)) := by
  rw [mvfderiv_comp_apply y (ha.mdifferentiable (by simp) (p y))
    (hp.mdifferentiable (by simp) y), mfderiv_pullFields]

variable
  (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
  (gN : RiemannianMetric (TangentSpace J : N → Type _)) (hgN : SmoothMetric gN)
  (hiso : ∀ y (u v : TangentSpace J y),
    gN.inner y u v = g.inner (p y) (mfderiv J I p y u) (mfderiv J I p y v))

include hg hiso in
theorem metricKoszul_lift (X Y Z : Fields I M) (y : N) :
    metricKoszul gN (pullFields hp X) (pullFields hp Y) (pullFields hp Z) y =
      metricKoszul g X Y Z (p y) := by
  have hpair (U V : Fields I M) :
      (fun y => gN.inner y (pullFields hp U y) (pullFields hp V y)) =
        (fun x => g.inner x (U x) (V x)) ∘ p := by
    funext z
    rw [hiso, mfderiv_pullFields, mfderiv_pullFields]
    rfl
  unfold metricKoszul
  rw [hpair Y Z, hpair Z X, hpair X Y,
    mvfderiv_comp_pullFields hp X _ (hg.pair_fields Y Z),
    mvfderiv_comp_pullFields hp Y _ (hg.pair_fields Z X),
    mvfderiv_comp_pullFields hp Z _ (hg.pair_fields X Y)]
  simp only [hiso, mfderiv_pullFields, mfderiv_bracket_pullFields]

variable
  (c : CovariantDerivative I E (TangentSpace I : M → Type _))
  (cN : CovariantDerivative J F (TangentSpace J : N → Type _))
  (htor : c.torsion = 0) (htorN : cN.torsion = 0)
  (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
    (RiemannianBundle.mk g) c)
  (hmetN : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible F _ _ K _ J N _ _ _
    (RiemannianBundle.mk gN) cN)

include hg hgN hiso htor htorN hmet hmetN in
/-- A smooth local isometry intertwines the Levi-Civita connections. -/
theorem connection_natural (X Y : Fields I M) (y : N) :
    mfderiv J I p y (cN (pullFields hp Y) y (pullFields hp X y)) =
      c Y (p y) (X (p y)) := by
  apply metric_inner_ext g (p y)
  intro z
  let Z := smoothExtension (I := I) (p y) z
  have hZ : Z (p y) = z := smoothExtension_apply (I := I) (p y) z
  rw [← hZ]
  calc
    _ = gN.inner y (cN (pullFields hp Y) y (pullFields hp X y)) (pullFields hp Z y) := by
      rw [hiso, mfderiv_pullFields]
    _ = metricKoszul gN (pullFields hp X) (pullFields hp Y) (pullFields hp Z) y / 2 :=
      metric_koszul gN hgN cN htorN hmetN _ _ _ y
    _ = metricKoszul g X Y Z (p y) / 2 := by
      rw [metricKoszul_lift hp g hg gN hiso]
    _ = _ := (metric_koszul g hg c htor hmet X Y Z (p y)).symm

end Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay
