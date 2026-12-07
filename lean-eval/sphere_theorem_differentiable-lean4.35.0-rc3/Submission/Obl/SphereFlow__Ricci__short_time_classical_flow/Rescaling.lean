import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Scaling

/-! Parabolic rescaling of an existing classical Ricci flow. -/

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

lemma JointlySmooth.reparam
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)} {D D' : Set ℝ}
    (hg : JointlySmooth g D') (τ : ℝ → ℝ) (hτ : ContDiffOn ℝ ∞ τ D)
    (hmap : Set.MapsTo τ D D') : JointlySmooth (fun t => g (τ t)) D := by
  exact hg.comp
    ((hτ.contMDiffOn.comp contMDiffOn_fst (fun _ h => h.1)).prodMk contMDiffOn_snd)
    (fun _ h => ⟨hmap h.1, h.2⟩)

lemma mapsTo_div_timeDomain (a T : ℝ) (ha : 0 < a) :
    Set.MapsTo (fun t : ℝ => t / a) (timeDomain ((a * T : ℝ) : WithTop ℝ))
      (timeDomain (T : WithTop ℝ)) := by
  simp only [timeDomain_coe]
  intro t ht
  exact ⟨div_nonneg ht.1 ha.le, (div_lt_iff₀ ha).mpr (by simpa [mul_comm] using ht.2)⟩

/-- The metric `a * g(t/a)` solves the same Ricci equation, on a time interval
whose length is multiplied by `a`. The (1,3) curvature is only reparametrized. -/
theorem ClassicalFlow.parabolic_rescale
    {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (hF : ClassicalFlow (T : WithTop ℝ) g c R) (a : ℝ) (ha : 0 < a) :
    ClassicalFlow ((a * T : ℝ) : WithTop ℝ)
      (fun t => scaleMetric (g (t / a)) a ha)
      (fun t => c (t / a)) (fun t => R (t / a)) := by
  rw [classicalFlow_iff] at hF ⊢
  have hmap := mapsTo_div_timeDomain a T ha
  have hτ : ContDiffOn ℝ ∞ (fun t : ℝ => t / a)
      (timeDomain ((a * T : ℝ) : WithTop ℝ)) := by fun_prop
  refine ⟨(hF.1.reparam _ hτ hmap).scaleMetric (fun _ => a) (fun _ => ha)
    contDiffOn_const, ?_⟩
  intro t ht
  obtain ⟨hG, hDeriv⟩ := hF.2 (t / a) (hmap ht)
  refine ⟨hG.scaleMetric (hF.1.slice (hmap ht)) a ha, ?_⟩
  intro x v
  change HasDerivWithinAt (fun s => a * (g (s / a)).inner x v v)
    (-2 * LinearMap.trace ℝ E (((R (t / a) x).flip v).flip v)) _ t
  have hchain := (hDeriv x v).comp t ((hasDerivAt_id t).div_const a).hasDerivWithinAt hmap
  have hscaled := hchain.const_mul a
  convert hscaled using 1
  · rfl
  · field_simp

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
