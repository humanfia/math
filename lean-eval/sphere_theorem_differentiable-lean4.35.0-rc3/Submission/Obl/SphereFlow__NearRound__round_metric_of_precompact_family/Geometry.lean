-- Adapted from session x0233's o103 helper `SphereFlow__Rounding__near_round_metric/Geometry.lean`
-- (o103 branch x0233, commit ae0dd02; shared in its 2026-10-12T00:32Z post), namespace renamed.
import Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family.Algebra
import Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family.Defs
import Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.Geometry
import Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.Tensor

set_option backward.isDefEq.respectTransparency false

open Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family

open Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Remove the orthonormality restriction from a near-round sectional bound. -/
theorem field_sectional_defect
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g)
    (c : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htor : c.torsion = 0) (hmet : Compatible g c)
    (κ η : ℝ) (hη : 0 ≤ η) (hsec : SectionalCloseTo g c κ η)
    (X Y : (x : M) → TangentSpace I x) (hX : SmoothField X) (hY : SmoothField Y) (x : M) :
    |g.inner x (LeanEval.Geometry.SphereTheorem.curv c X Y Y x) (X x) -
      κ * (g.inner x (X x) (X x) * g.inner x (Y x) (Y x) - g.inner x (X x) (Y x) ^ 2)| ≤
      η * g.inner x (X x) (X x) * g.inner x (Y x) (Y x) := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl h =>
      let : Subsingleton (TangentSpace I x) := h
      have hzero : X x = 0 := Subsingleton.elim _ _
      simp [hzero]
  | inr h =>
      have hg' := Submission.SphereFlow.metric_regularity g hg
      obtain ⟨R, hR⟩ :=
        Submission.Obl.SphereFlow__RicciFlow__scalar_trace_regular.exists_curvTensor_of_metric
          g hg' c htor hmet
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
        ⟨g.inner, hg', fun _ _ _ => rfl⟩
      let : CovariantDerivative.ContMDiffCovariantDerivative c ∞ :=
        Submission.SphereFlow.connection_regularity g hg' c htor hmet
      obtain ⟨hf, hl, _⟩ := lowerCurvature_symmetries c htor hmet R hR x
      have hs (u v : TangentSpace I x) (hu : inner ℝ u u = 1)
          (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
          |lowerCurvature (V := TangentSpace I x) (R x) u v v u - κ| ≤ η := by
        obtain ⟨U, hU, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq u
        obtain ⟨V, hV, rfl⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq v
        erw [lowerCurvature_apply, hR U V V hU hV hV x]
        exact hsec U V hU hV x hu hv huv
      have hb := sectional_defect_bound (V := TangentSpace I x) (lowerCurvature (R x))
        hf hl κ η hη hs (X x) (Y x)
      erw [lowerCurvature_apply, hR X Y Y hX hY hY x] at hb
      exact hb

/-- A weakly smooth positive metric has a smooth torsion-free compatible connection. -/
theorem exists_smooth_connection
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (hg : SmoothMetric g) :
    ∃ c : CovariantDerivative I E (TangentSpace I : M → Type _),
      CovariantDerivative.ContMDiffCovariantDerivative c ∞ ∧ c.torsion = 0 ∧ Compatible g c := by
  have hg' := Submission.SphereFlow.metric_regularity g hg
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg', fun _ _ _ => rfl⟩
  let c := CovariantDerivative.leviCivitaConnection I M
  have ht : c.torsion = 0 := Submission.Seed.SphereBridge.torsion_leviCivitaConnection
  have hm : Compatible g c := Submission.Seed.SphereBridge.isMetricCompatible_leviCivitaConnection
  exact ⟨c, Submission.SphereFlow.connection_regularity g hg' c ht hm, ht, hm⟩

end Submission.Obl.SphereFlow__NearRound__round_metric_of_precompact_family
