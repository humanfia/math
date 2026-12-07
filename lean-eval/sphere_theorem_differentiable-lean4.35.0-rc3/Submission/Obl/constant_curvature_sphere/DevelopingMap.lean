import Submission.Obl.constant_curvature_sphere.SphericalPairs

open Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff

namespace Submission.Obl.constant_curvature_sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}

omit [IsManifold I ∞ M] [RiemannianBundle (TangentSpace I : M → Type _)] in
/-- The spherical connection has rank one more than the tangent bundle. -/
theorem finrank_sphericalFiber (x : M) :
    Module.finrank ℝ (WithLp 2 (ℝ × TangentSpace I x)) = Module.finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × TangentSpace I x)).finrank_eq, Module.finrank_prod,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, Module.finrank_self]
  omega

/-- An orthonormal frame of spherical parallel sections gives a smooth immersion into a sphere. -/
theorem exists_sphere_immersion_of_spherical_frame
    (p : Fin (Module.finrank ℝ E + 1) → SphericalPair cov)
    (hp : ∀ x, Orthonormal ℝ (fun i ↦ (p i).value x)) :
    ∃ f : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1,
      ContMDiff I (𝓡 (Module.finrank ℝ E)) ∞ f ∧
      ∀ x, Function.Injective (mfderiv I (𝓡 (Module.finrank ℝ E)) f x) := by
  classical
  let n := Module.finrank ℝ E
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let b (x : M) : OrthonormalBasis (Fin (n + 1)) ℝ (WithLp 2 (ℝ × TangentSpace I x)) :=
    OrthonormalBasis.mk (hp x) ((hp x).linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simpa only [Fintype.card_fin] using (finrank_sphericalFiber (I := I) x).symm)).ge
  have hb (x : M) (i : Fin (n + 1)) : b x i = (p i).value x := by
    simp only [b, OrthonormalBasis.coe_mk]
  let f₀ : M → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ WithLp.toLp 2 (fun i ↦ (p i).scalar x)
  have hf₀ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f₀ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)).symm.contDiff.contMDiff.comp
      (contMDiff_pi_space.mpr (fun i ↦ (p i).scalar_smooth))
  have hre (x : M) : f₀ x = (b x).repr (WithLp.toLp 2 ((1 : ℝ), (0 : TangentSpace I x))) := by
    ext i
    rw [OrthonormalBasis.repr_apply_apply, hb]
    simp [f₀, SphericalPair.value, WithLp.prod_inner_apply]
  have hmem (x : M) : f₀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hre, LinearIsometryEquiv.norm_map]
    have h : ‖WithLp.toLp 2 ((1 : ℝ), (0 : TangentSpace I x))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ((1 : ℝ), (0 : TangentSpace I x)))]
  let f := Set.codRestrict f₀ _ hmem
  have hf : ContMDiff I (𝓡 n) ∞ f := hf₀.codRestrict_sphere hmem
  refine ⟨f, hf, ?_⟩
  intro x
  have hker (v : TangentSpace I x) (hv : mfderiv I (𝓡 n) f x v = 0) : v = 0 := by
    have hi (i : Fin (n + 1)) : inner ℝ v ((p i).vector x) = 0 := by
      let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ :=
        fun y ↦ y.val i
      have hq : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ q :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp
          (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n) (m := ∞))
      have h := mvfderiv_comp_apply x ((hq (f x)).mdifferentiableAt (by simp))
        ((hf x).mdifferentiableAt (by simp)) v
      change mvfderiv I (p i).scalar x v = mvfderiv (𝓡 n) q (f x) (mfderiv I (𝓡 n) f x v) at h
      simpa only [(p i).scalar_deriv, hv, map_zero] using h
    have hzero : (b x).repr (WithLp.toLp 2 (0, v)) = 0 := by
      ext i
      rw [OrthonormalBasis.repr_apply_apply, hb]
      simp only [SphericalPair.value, WithLp.prod_inner_apply]
      simp [real_inner_comm v ((p i).vector x), hi i]
    have hz : WithLp.toLp 2 (0, v) = (0 : WithLp 2 (ℝ × TangentSpace I x)) :=
      (b x).repr.injective (by simpa only [map_zero] using hzero)
    exact congrArg (fun z : WithLp 2 (ℝ × TangentSpace I x) ↦ z.ofLp.2) hz
  intro v w hvw
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hvw, sub_self]

variable [T2Space M] [I.Boundaryless] [PreconnectedSpace M]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Global spherical pairs through arbitrary data at one point produce the developing immersion. -/
theorem exists_sphere_immersion_of_global_spherical_pairs
    (hmet : IsMetricCompatible cov) (x₀ : M)
    (hext : ∀ a : ℝ, ∀ v : TangentSpace I x₀, ∃ p : SphericalPair cov,
      p.scalar x₀ = a ∧ p.vector x₀ = v) :
    ∃ f : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) 1,
      ContMDiff I (𝓡 (Module.finrank ℝ E)) ∞ f ∧
      ∀ x, Function.Injective (mfderiv I (𝓡 (Module.finrank ℝ E)) f x) := by
  classical
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E + 1)) ℝ
      (WithLp 2 (ℝ × TangentSpace I x₀)) :=
    (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × TangentSpace I x₀))).reindex
      (finCongr (finrank_sphericalFiber (I := I) x₀))
  choose p hps hpv using fun i ↦ hext (b₀ i).ofLp.1 (b₀ i).ofLp.2
  have hp₀ (i : Fin (Module.finrank ℝ E + 1)) : (p i).value x₀ = b₀ i := by
    change WithLp.toLp 2 ((p i).scalar x₀, (p i).vector x₀) = b₀ i
    rw [hps, hpv]
  apply exists_sphere_immersion_of_spherical_frame p
  intro x
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [SphericalPair.inner_value_eq hmet (p i) (p j) x x₀, hp₀, hp₀]
  exact b₀.inner_eq_ite i j

end Submission.Obl.constant_curvature_sphere
