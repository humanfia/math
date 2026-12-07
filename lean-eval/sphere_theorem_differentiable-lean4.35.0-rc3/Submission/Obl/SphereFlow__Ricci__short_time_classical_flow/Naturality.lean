import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Pullback

/-! Naturality of the metric connection under a smooth local diffeomorphism. -/

open Bundle Set VectorField
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

open Submission.Obl.SphereFlow__quarter_pinched_pic2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Pullback on globally smooth vector fields, also for maps without a global inverse. -/
noncomputable def pullFields (f : M → M) (hf : ContMDiff I I ∞ f)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible) : Fields I M →ₗ[ℝ] Fields I M where
  toFun X := ⟨mpullback I I f X,
    X.contMDiff.mpullback_vectorField hf hi (by simp)⟩
  map_add' X Y := by ext x; exact mpullback_add_apply
  map_smul' a X := by ext x; exact mpullback_const_smul_apply

@[simp] lemma pullFields_apply (f : M → M) (hf : ContMDiff I I ∞ f)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible) (X : Fields I M) (x : M) :
    pullFields f hf hi X x = (mfderiv I I f x).inverse (X (f x)) := rfl

@[simp] lemma mfderiv_pullFields (f : M → M) (hf : ContMDiff I I ∞ f)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible) (X : Fields I M) (x : M) :
    mfderiv I I f x (pullFields f hf hi X x) = X (f x) :=
  (hi x).self_apply_inverse _

lemma mfderiv_bracket_pullFields (f : M → M) (hf : ContMDiff I I ∞ f)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible) (X Y : Fields I M) (x : M) :
    mfderiv I I f x
      (mlieBracket I (pullFields f hf hi X) (pullFields f hf hi Y) x) =
        mlieBracket I X Y (f x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  change mfderiv I I f x (mlieBracket I (mpullback I I f X) (mpullback I I f Y) x) = _
  rw [← mpullback_mlieBracket X.mdifferentiableAt Y.mdifferentiableAt (hf x) (by simp)]
  exact (hi x).self_apply_inverse _

lemma mvfderiv_comp_pullFields (f : M → M) (hf : ContMDiff I I ∞ f)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible) (X : Fields I M)
    (a : M → ℝ) (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (x : M) :
    mvfderiv I (a ∘ f) x (pullFields f hf hi X x) = mvfderiv I a (f x) (X (f x)) := by
  rw [mvfderiv_comp_apply x (ha.mdifferentiable (by simp) (f x))
    (hf.mdifferentiable (by simp) x), mfderiv_pullFields]

/-- The right side of the Koszul formula, with the factor two cleared. -/
noncomputable def metricKoszul (g : RiemannianMetric (TangentSpace I : M → Type _))
    (X Y Z : Fields I M) (x : M) : ℝ :=
  mvfderiv I (fun y => g.inner y (Y y) (Z y)) x (X x) +
  mvfderiv I (fun y => g.inner y (Z y) (X y)) x (Y x) -
  mvfderiv I (fun y => g.inner y (X y) (Y y)) x (Z x) -
  g.inner x (Y x) (mlieBracket I X Z x) -
  g.inner x (Z x) (mlieBracket I Y X x) +
  g.inner x (X x) (mlieBracket I Z Y x)

lemma metric_koszul (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : SmoothMetric g) (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : c.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) c)
    (X Y Z : Fields I M) (x : M) :
    g.inner x (c Y x (X x)) (Z x) = metricKoszul g X Y Z x / 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  exact (Submission.Seed.SphereBridge.isLeviCivitaConnection c htor hmet).apply_eq I
    X.mdifferentiableAt Y.mdifferentiableAt Z.mdifferentiableAt

lemma SmoothMetric.pair_fields
    {g : RiemannianMetric (TangentSpace I : M → Type _)} (hg : SmoothMetric g)
    (X Y : Fields I M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => g.inner x (X x) (Y x)) := by
  intro x
  exact (contMDiffAt_totalSpace.mp
    (hg.clm_bundle_apply₂ X.contMDiff Y.contMDiff x)).2

lemma metricKoszul_pullback (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : SmoothMetric g) (f : M → M) (hf : ContMDiff I I ∞ f)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible) (X Y Z : Fields I M) (x : M) :
    metricKoszul (pullbackMetric f hi g) (pullFields f hf hi X)
      (pullFields f hf hi Y) (pullFields f hf hi Z) x = metricKoszul g X Y Z (f x) := by
  have hpair (U V : Fields I M) :
      (fun y => (pullbackMetric f hi g).inner y
        (pullFields f hf hi U y) (pullFields f hf hi V y)) =
      (fun y => g.inner y (U y) (V y)) ∘ f := by
    funext y
    simp only [pullbackMetric_inner, mfderiv_pullFields, Function.comp_apply]
  unfold metricKoszul
  rw [hpair Y Z, hpair Z X, hpair X Y,
    mvfderiv_comp_pullFields f hf hi X _ (hg.pair_fields Y Z),
    mvfderiv_comp_pullFields f hf hi Y _ (hg.pair_fields Z X),
    mvfderiv_comp_pullFields f hf hi Z _ (hg.pair_fields X Y)]
  simp only [pullbackMetric_inner, mfderiv_pullFields, mfderiv_bracket_pullFields]

/-- Nondegeneracy, stated with the metric rather than a chosen norm instance. -/
lemma metric_inner_ext (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    {v w : TangentSpace I x} (h : ∀ z, g.inner x v z = g.inner x w z) : v = w := by
  by_contra hvw
  have hp := g.pos x (v - w) (sub_ne_zero.mpr hvw)
  have hz : g.inner x (v - w) (v - w) = 0 := by
    simp only [map_sub, sub_apply, h, sub_self]
  linarith

variable [I.Boundaryless] [CompactSpace M]

/-- The metric connection commutes with pullback on smooth vector fields. -/
lemma connection_pullback (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : SmoothMetric g) (f : M → M) (hf : ContMDiff I I ∞ f)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible)
    {c c' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R R' : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hG : GeometryWitness g c R) (hP : GeometryWitness (pullbackMetric f hi g) c' R')
    (X Y : Fields I M) (x : M) :
    mfderiv I I f x (c' (pullFields f hf hi Y) x (pullFields f hf hi X x)) =
      c Y (f x) (X (f x)) := by
  apply metric_inner_ext g (f x)
  intro z
  let Z := smoothExtension (I := I) (f x) z
  have hZ : Z (f x) = z := smoothExtension_apply (E := E) (I := I) (f x) z
  rw [← hZ]
  calc
    _ = (pullbackMetric f hi g).inner x
        (c' (pullFields f hf hi Y) x (pullFields f hf hi X x)) (pullFields f hf hi Z x) := by
      rw [pullbackMetric_inner, mfderiv_pullFields]
    _ = metricKoszul (pullbackMetric f hi g) (pullFields f hf hi X)
        (pullFields f hf hi Y) (pullFields f hf hi Z) x / 2 :=
      metric_koszul _ (hg.pullbackMetric f hf hi) c' hP.2.1 hP.2.2.1 _ _ _ x
    _ = metricKoszul g X Y Z (f x) / 2 := by rw [metricKoszul_pullback g hg]
    _ = _ := (metric_koszul g hg c hG.2.1 hG.2.2.1 X Y Z (f x)).symm

section Bundled

variable (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
  (f : M → M) (hf : ContMDiff I I ∞ f)
  (hi : ∀ x, (mfderiv I I f x).IsInvertible)
  {c c' : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [c.ContMDiffCovariantDerivative ∞] [c'.ContMDiffCovariantDerivative ∞]
  {R R' : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  (hG : GeometryWitness g c R) (hP : GeometryWitness (pullbackMetric f hi g) c' R')

include hg hG hP

lemma pullFields_nabla (X Y : Fields I M) :
    pullFields f hf hi (nabla c X Y) =
      nabla c' (pullFields f hf hi X) (pullFields f hf hi Y) := by
  ext x
  apply (hi x).injective
  rw [mfderiv_pullFields]
  exact (connection_pullback g hg f hf hi hG hP X Y x).symm

lemma pullFields_bracket (X Y : Fields I M) :
    pullFields f hf hi (bracket c X Y) =
      bracket c' (pullFields f hf hi X) (pullFields f hf hi Y) := by
  simp only [bracket_apply, map_sub, pullFields_nabla g hg f hf hi hG hP]

lemma pullFields_curvature (X Y Z : Fields I M) :
    pullFields f hf hi (curvature c X Y Z) =
      curvature c' (pullFields f hf hi X) (pullFields f hf hi Y) (pullFields f hf hi Z) := by
  simp only [curvature, map_sub, pullFields_nabla g hg f hf hi hG hP,
    pullFields_bracket g hg f hf hi hG hP]

end Bundled

/-- Naturality of the pointwise Riemann tensor under a smooth local diffeomorphism. -/
lemma curvature_pullback (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : SmoothMetric g) (f : M → M) (hf : ContMDiff I I ∞ f)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible)
    {c c' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R R' : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hG : GeometryWitness g c R) (hP : GeometryWitness (pullbackMetric f hi g) c' R')
    (x : M) (u v w : TangentSpace I x) :
    mfderiv I I f x (R' x u v w) =
      R (f x) (mfderiv I I f x u) (mfderiv I I f x v) (mfderiv I I f x w) := by
  let : c.ContMDiffCovariantDerivative ∞ := hG.1
  let : c'.ContMDiffCovariantDerivative ∞ := hP.1
  let S := fun a : TangentSpace I x => smoothExtension (I := I) (f x) (mfderiv I I f x a)
  have hS (a : TangentSpace I x) : S a (f x) = mfderiv I I f x a :=
    smoothExtension_apply _ _
  have hPS (a : TangentSpace I x) : pullFields f hf hi (S a) x = a := by
    rw [pullFields_apply, hS, (hi x).inverse_apply_self]
  have hcurv := congrArg (fun X : Fields I M => mfderiv I I f x (X x))
    (pullFields_curvature g hg f hf hi hG hP (S u) (S v) (S w))
  rw [mfderiv_pullFields, curvature_eq c hG.2.1,
    curvature_eq c' hP.2.1] at hcurv
  rw [← hG.2.2.2 (S u) (S v) (S w) (S u).contMDiff (S v).contMDiff (S w).contMDiff,
    ← hP.2.2.2 (pullFields f hf hi (S u)) (pullFields f hf hi (S v))
      (pullFields f hf hi (S w)) (pullFields f hf hi (S u)).contMDiff
      (pullFields f hf hi (S v)).contMDiff (pullFields f hf hi (S w)).contMDiff,
    hS, hS, hS, hPS, hPS, hPS] at hcurv
  exact hcurv.symm

/-- Trace is unchanged by an invertible intertwining map. -/
lemma trace_eq_of_intertwining (A B : E →ₗ[ℝ] E) (e : E ≃ₗ[ℝ] E)
    (h : ∀ u, e (A u) = B (e u)) : LinearMap.trace ℝ E A = LinearMap.trace ℝ E B := by
  have he : e.conj A = B := by
    ext u
    change e (A (e.symm u)) = B u
    rw [h, e.apply_symm_apply]
  rw [← he, LinearMap.trace_conj']

/-- The Ricci quadratic form is natural under any smooth local diffeomorphism. -/
theorem ricciForm_pullback (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : SmoothMetric g) (f : M → M) (hf : ContMDiff I I ∞ f)
    (hi : ∀ x, (mfderiv I I f x).IsInvertible) (x : M) (v : TangentSpace I x) :
    ricciForm (pullbackMetric f hi g) (hg.pullbackMetric f hf hi) x v =
      ricciForm g hg (f x) (mfderiv I I f x v) := by
  let G := metricGeometry g hg
  let P := metricGeometry (pullbackMetric f hi g) (hg.pullbackMetric f hf hi)
  change LinearMap.trace ℝ E (((P.curvature x).flip v).flip v) =
    LinearMap.trace ℝ E (((G.curvature (f x)).flip (mfderiv I I f x v)).flip
      (mfderiv I I f x v))
  obtain ⟨e, he⟩ := hi x
  apply trace_eq_of_intertwining (E := E) _ _ (e.toLinearEquiv : E ≃ₗ[ℝ] E)
  intro u
  change e (P.curvature x u v v) = G.curvature (f x) (e u)
    (mfderiv I I f x v) (mfderiv I I f x v)
  have h := curvature_pullback g hg f hf hi G.property P.property x u v v
  simpa only [← he, ContinuousLinearEquiv.coe_coe] using h

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
