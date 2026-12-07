import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Existence
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.DeTurckField
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.LowDimension

/-!
# Gauged existence (Ricci–DeTurck flow)

`gauged_existence`: for a smooth metric `g₀` on a compact manifold with `2 ≤ finrank ℝ E`, the
conclusion of `GaugedExistenceStatement` (`GaugeStatements.lean`): a time `T > 0`, a jointly
smooth family of metrics `g` on `[0, T)` with `g 0 = g₀`, Levi-Civita witnesses `c t`, `R t`, and a
jointly smooth vector field `W` (the DeTurck field of `g t` relative to `g₀`) such that
`∂ₜ g(v, v) = -2 Ric(g t)(v, v) + 2 g t (∇_v W, v)`.

It is `gauged_existence_of_deTurckData` (`RDF/Existence.lean`) with the DeTurck field of
`RDF/DeTurckField.lean` (`deTurckData`).

`gaugedExistenceStatement`: the closed statement `GaugedExistenceStatement` itself, in every
dimension (in dimension `≤ 1` the classical flow of `LowDimension.lean` with `W = 0`).
-/

open Bundle Set
open scoped Manifold ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] {d : ℕ}

/-- The DeTurck vector field (`RDF/DeTurckField.lean`) supplies `DeTurckData`. -/
noncomputable def deTurckData (b : Module.Basis (Fin d) ℝ E)
    (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) (hg₀ : SmoothMetric g₀) :
    DeTurckData I M b g₀ where
  W h := deTurckField b h g₀
  smooth h hh := deTurckField_contMDiff b h g₀ hh hg₀
  jet0 h hh x₀ _ hy := fldJ0_deTurckField b h g₀ hh hg₀ x₀ hy
  jet1 h hh x₀ _ hy := fldJ1_deTurckField b h g₀ hh hg₀ x₀ hy
  joint _ _ hg := deTurckField_jointlySmoothField b hg g₀ hg₀

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

/-- **Gauged existence** (Ricci–DeTurck flow): the conclusion of `GaugedExistenceStatement` for a
fixed smooth initial metric `g₀`, in dimension at least `2`. -/
theorem RDF.gauged_existence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E) (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg₀ : ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ)))
      (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x))) :
    ∃ (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (W : ℝ → (x : M) → TangentSpace I x),
      0 < T ∧ g 0 = g₀ ∧
      (fun (L : WithTop ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
          (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
          (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (W : ℝ → (x : M) → TangentSpace I x) =>
        ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
          (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
          (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
            (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2))
          (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧
        ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
          (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun p : ℝ × M => Bundle.TotalSpace.mk' E p.2 (W p.1 p.2))
          (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧
        (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L},
          (CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧
            (c t).torsion = 0 ∧
            @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
              (Bundle.RiemannianBundle.mk (g t)) (c t) ∧
            (∀ X Y Z : (x : M) → TangentSpace I x,
              ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
                (fun x => Bundle.TotalSpace.mk' E x (X x)) →
              ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
                (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
              ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
                (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
              ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)) ∧
          (∀ x (v : TangentSpace I x), HasDerivWithinAt
              (fun s => (g s).inner x v v)
              (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v) +
                2 * (g t).inner x ((c t) (W t) x v) v)
              ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t)))
        (T : WithTop ℝ) g c R W := by
  obtain ⟨T, g, c, R, W, hT, hg0, hflow⟩ :=
    RDF.gauged_existence_of_deTurckData hdim g₀ hg₀ (fun b => RDF.deTurckData b g₀ hg₀)
  exact ⟨T, g, c, R, W, hT, hg0, hflow⟩

universe u v w

/-- **`GaugedExistenceStatement` holds**: in dimension `≥ 2` by `RDF.gauged_existence`, in
dimension `≤ 1` by the classical flow of `short_time_of_finrank_le_one` with `W = 0`. -/
theorem RDF.gaugedExistenceStatement : GaugedExistenceStatement.{u, v, w} := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hg₀
  by_cases hdim : 2 ≤ Module.finrank ℝ E
  · exact RDF.gauged_existence hdim g₀ hg₀
  · obtain ⟨T, g, c, R, hT, hg0, hflow⟩ := short_time_of_finrank_le_one g₀ hg₀ (by omega)
    refine ⟨T, g, c, R, fun _ _ => 0, hT, hg0, hflow.1, ?_, fun t ht => ⟨⟨(hflow.2 t ht).1,
      (hflow.2 t ht).2.1, (hflow.2 t ht).2.2.1, (hflow.2 t ht).2.2.2.1⟩, fun x v => ?_⟩⟩
    · exact ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp
        contMDiff_snd).contMDiffOn
    · have h0 : (c t) (fun _ => 0) = 0 := (c t).zero
      have hd := (hflow.2 t ht).2.2.2.2 x v
      simp only [h0, Pi.zero_apply, zero_apply, map_zero, mul_zero, add_zero]
      exact hd

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
