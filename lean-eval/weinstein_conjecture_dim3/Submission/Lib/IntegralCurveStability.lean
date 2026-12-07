-- Adapted from: here:root
import Submission.Lib.ReebDynamics

namespace Submission.Lib.IntegralCurveStability

open LeanEval.Geometry.WeinsteinConjecture3DProblem Submission.Lib.ReebDynamics
open Filter Function Set Topology
open scoped Manifold ContDiff NNReal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

section TestFunction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}

/-- Differential of a test function, as a continuous function on the whole tangent bundle. -/
private noncomputable def testDifferential (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) :
    C(TangentBundle I M, F) where
  toFun v := mfderiv I 𝓘(ℝ, F) f v.1 v.2
  continuous_toFun := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.snd).comp
    (hf.continuous_tangentMap (by simp))

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_test_of_integralCurve (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {R : (x : M) → TangentSpace I x} {γ : ℝ → M} (hγ : IsMIntegralCurve γ R) (t : ℝ) :
    HasDerivAt (f ∘ γ) (testDifferential hf ⟨γ t, R (γ t)⟩) t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply ((hf.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t (hγ t)).congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  simp [testDifferential]
  exact (one_smul ℝ (mfderiv I 𝓘(ℝ, F) f (γ t) (R (γ t)) : F)).symm

end TestFunction

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- The velocities of a convergent sequence of fields, tested against a fixed smooth map,
are uniformly bounded on the compact manifold. -/
private theorem exists_lipschitzWith_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f)
    {V : ℕ → SmoothVectorField I (M := M)} {R : SmoothVectorField I (M := M)}
    (hV : Tendsto (fun n ↦ sectionMap I M (V n)) atTop (𝓝 (sectionMap I M R)))
    {γ : ℕ → ℝ → M} (hγ : ∀ n, IsMIntegralCurve (γ n) (V n)) :
    ∃ K : ℝ≥0, ∀ n, LipschitzWith K (f ∘ γ n) := by
  let S := insert (sectionMap I M R) (range fun n ↦ sectionMap I M (V n))
  have hS : IsCompact S := hV.isCompact_insert_range
  let A (p : C(M, TangentBundle I M) × M) := testDifferential hf (p.1 p.2)
  have hA : Continuous A := (testDifferential hf).continuous.comp continuous_eval
  have hb := ((hS.prod (isCompact_univ (X := M))).image hA).isBounded
  obtain ⟨k, hk⟩ := hb.exists_norm_le
  refine ⟨k.toNNReal, fun n ↦ lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_test_of_integralCurve hf (hγ n) t).differentiableAt) (fun t ↦ ?_)⟩
  rw [(hasDerivAt_test_of_integralCurve hf (hγ n) t).deriv]
  apply NNReal.coe_le_coe.mp
  apply le_trans _ (Real.le_coe_toNNReal k)
  exact hk _ ⟨(sectionMap I M (V n), γ n t), ⟨Or.inr ⟨n, rfl⟩, trivial⟩, rfl⟩

/-- Uniform speed in a Whitney embedding makes each pointwise ultralimit of trajectories
continuous, with joint convergence in the index and the time variable. -/
private theorem exists_jointLimit
    {V : ℕ → SmoothVectorField I (M := M)} {R : SmoothVectorField I (M := M)}
    (hV : Tendsto (fun n ↦ sectionMap I M (V n)) atTop (𝓝 (sectionMap I M R)))
    {γ : ℕ → ℝ → M} (hγ : ∀ n, IsMIntegralCurve (γ n) (V n)) (u : Ultrafilter ℕ) :
    ∃ g : ℝ → M, Continuous g ∧ ∀ t, Tendsto (uncurry γ) (↑u ×ˢ 𝓝 t) (𝓝 (g t)) := by
  obtain ⟨m, e, hs, he, _⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_test hs hV hγ
  let g (t : ℝ) := (u.map (γ · t)).lim
  have hpoint (t : ℝ) : Tendsto (γ · t) u (𝓝 (g t)) := (u.map (γ · t)).le_nhds_lim
  have hp (t : ℝ) := (hs.continuous.tendsto (g t)).comp (hpoint t)
  have hLip : LipschitzWith K (e ∘ g) := LipschitzWith.of_dist_le_mul fun s t ↦
    le_of_tendsto ((hp s).dist (hp t)) (.of_forall fun n ↦ (hK n).dist_le_mul s t)
  refine ⟨g, he.isInducing.continuous_iff.mpr hLip.continuous, fun t ↦ ?_⟩
  apply he.isInducing.tendsto_nhds_iff.mpr
  apply ((hp t).comp tendsto_fst).congr_dist
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ (hK p.1).dist_le_mul t p.2) ?_
  simpa using (tendsto_const_nhds (x := (K : ℝ))).mul
    (tendsto_const_nhds (x := t) |>.dist (tendsto_snd (f := (u : Filter ℕ)) (g := 𝓝 t)))

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_test_of_jointLimit
    {V : ℕ → SmoothVectorField I (M := M)} {R : SmoothVectorField I (M := M)}
    {l : Filter ℕ} [l.NeBot]
    (hV : Tendsto (fun n ↦ sectionMap I M (V n)) l (𝓝 (sectionMap I M R)))
    {γ : ℕ → ℝ → M} (hγ : ∀ n, IsMIntegralCurve (γ n) (V n))
    {g : ℝ → M} (hc : Continuous g)
    (hg : ∀ t, Tendsto (uncurry γ) (l ×ˢ 𝓝 t) (𝓝 (g t)))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (t : ℝ) :
    HasDerivAt (f ∘ g) (testDifferential hf (sectionMap I M R (g t))) t := by
  let D (n : ℕ) (s : ℝ) := testDifferential hf (sectionMap I M (V n) (γ n s))
  let d (s : ℝ) := testDifferential hf (sectionMap I M R (g s))
  have hd : Continuous d := (testDifferential hf).continuous.comp
    ((sectionMap I M R).continuous.comp hc)
  have hD : Tendsto (uncurry D) (l ×ˢ 𝓝 t) (𝓝 (d t)) :=
    (testDifferential hf).continuous.continuousAt.tendsto.comp
      (continuous_eval.continuousAt.tendsto.comp ((hV.comp tendsto_fst).prodMk_nhds (hg t)))
  apply hasDerivAt_of_tendstoUniformlyOnFilter (f := fun n ↦ f ∘ γ n) (f' := D) (g' := d) (l := l)
  · apply Metric.tendstoUniformlyOnFilter_iff.mpr
    intro ε hε
    have hdist := ((hd.tendsto t).comp (tendsto_snd (f := l))).dist hD
    exact hdist.eventually_lt_const (by simpa using hε)
  · exact .of_forall fun p ↦ hasDerivAt_test_of_integralCurve hf (hγ p.1) p.2
  · exact .of_forall fun s ↦ (hf.continuous.tendsto (g s)).comp
      ((hg s).comp (tendsto_id.prodMk (tendsto_const_nhds (x := s))))

set_option backward.isDefEq.respectTransparency false in
private theorem isMIntegralCurve_jointLimit
    {V : ℕ → SmoothVectorField I (M := M)} {R : SmoothVectorField I (M := M)}
    {l : Filter ℕ} [l.NeBot]
    (hV : Tendsto (fun n ↦ sectionMap I M (V n)) l (𝓝 (sectionMap I M R)))
    {γ : ℕ → ℝ → M} (hγ : ∀ n, IsMIntegralCurve (γ n) (V n))
    {g : ℝ → M} (hc : Continuous g)
    (hg : ∀ t, Tendsto (uncurry γ) (l ×ˢ 𝓝 t) (𝓝 (g t))) :
    IsMIntegralCurve g R := by
  intro t
  let x := g t
  let e := extChartAt I x
  let b := Classical.arbitrary (SmoothBumpFunction I x)
  let f (y : M) := b y • e y
  have hf : ContMDiff I 𝓘(ℝ, E) ∞ f := b.contMDiff_smul contMDiffOn_extChartAt
  have heq : f =ᶠ[𝓝 x] e := b.eventuallyEq_one.mono fun y hy ↦ by simp [f, hy]
  have hid : HasMFDerivAt I 𝓘(ℝ, E) e x (ContinuousLinearMap.id ℝ E) := by
    simpa only [e, mfderiv_extChartAt_self] using!
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).hasMFDerivAt
  have hderiv := hasDerivAt_test_of_jointLimit hV hγ hc hg hf t
  change HasDerivAt (f ∘ g) (mfderiv I 𝓘(ℝ, E) f x (R x)) t at hderiv
  rw [(hid.congr_of_eventuallyEq_abuse heq).mfderiv] at hderiv
  refine ⟨hc.continuousAt, HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps, hasDerivWithinAt_univ]
  exact hderiv.congr_of_eventuallyEq (heq.symm.comp_tendsto (hc.tendsto t))

/-- Continuous dependence of trajectories on the smooth autonomous field, on the
initial point, and on time. Fields converge in the compact-open topology on sections. -/
theorem integralCurve_tendsto_of_sectionMap_tendsto [I.Boundaryless]
    {V : ℕ → SmoothVectorField I (M := M)} {R : SmoothVectorField I (M := M)}
    (hV : Tendsto (fun n ↦ sectionMap I M (V n)) atTop (𝓝 (sectionMap I M R)))
    {γ : ℕ → ℝ → M} (hγ : ∀ n, IsMIntegralCurve (γ n) (V n))
    {g : ℝ → M} (hg : IsMIntegralCurve g R)
    (h₀ : Tendsto (γ · 0) atTop (𝓝 (g 0)))
    {s : ℕ → ℝ} {t : ℝ} (ht : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n ↦ γ n (s n)) atTop (𝓝 (g t)) := by
  apply (tendsto_iff_ultrafilter ..).mpr
  intro u hu
  obtain ⟨c, hc, hj⟩ := exists_jointLimit hV hγ u
  have hint := isMIntegralCurve_jointLimit (hV.mono_left hu) hγ hc hj
  have heq₀ : c 0 = g 0 := tendsto_nhds_unique
    ((hj 0).comp (tendsto_id.prodMk (tendsto_const_nhds (x := (0 : ℝ))))) (h₀.mono_left hu)
  have heq := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
    (R.contMDiff.of_le (by simp)) hint hg heq₀
  exact heq ▸ (hj t).comp (tendsto_id.prodMk (ht.mono_left hu))

end Submission.Lib.IntegralCurveStability
