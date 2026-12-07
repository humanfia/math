import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular

/-! A smooth normalized scalar trace for a fixed weakly smooth metric. -/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__pic2_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The accepted scalar-trace construction applies to a constant family and
therefore gives a smooth scalar trace without any flow assumption. -/
theorem exists_static_normalized_scalar (hn : 2 ≤ Module.finrank ℝ E)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hsm : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => g.inner x (X x) (Y x)))
    (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) cov) :
    ∃ κ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ κ ∧
      ∀ e : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
        (∀ i, ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (e i x))) →
        ∀ x, (∀ i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) →
        (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1) * κ x =
          ∑ i, ∑ j, g.inner x (LeanEval.Geometry.SphereTheorem.curv cov (e i) (e j) (e j) x)
            (e i x) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨R, hRsm, hRtrace⟩ :=
    Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.main
      (fun _ => g) (fun _ => cov) 1 (by norm_num)
      (fun _ _ => ⟨htor, hmet⟩)
      (fun X Y hX hY => ((hsm X Y hX hY).comp contMDiff_snd).contMDiffOn)
  have hR0 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (R 0) := by
    apply contMDiffOn_univ.mp
    exact hRsm.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (by intro x _; exact ⟨⟨le_rfl, by norm_num⟩, trivial⟩)
  let d : ℝ := (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 1)
  have hd : d ≠ 0 := by
    have hn' : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    exact ne_of_gt (mul_pos (by linarith) (by linarith))
  refine ⟨fun x => R 0 x / d, hR0.div_const d, ?_⟩
  intro e he x hON
  change d * (R 0 x / d) = _
  rw [mul_div_cancel₀ _ hd]
  exact hRtrace 0 ⟨le_rfl, by norm_num⟩ e he x hON

end Submission.Obl.SphereFlow__pic2_rounding
