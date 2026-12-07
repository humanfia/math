import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.FlowTypeI
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.CompactScalarProfile

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The scalar curvature of a pinched finite maximal flow has the canonical extinction
profile, with a strictly positive error exponent. -/
theorem pinched_flow_scalar_profile
    (h121 : GeodesicInterfaces.MinimizingCurveExists I M)
    (h122 : GeodesicInterfaces.MyersLengthBound I M)
    (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1)
    (hF : FlowHyp T g D R)
    (hpinch : ∀ t ∈ Ico 0 T, PointPowerPinching (g t) (R t) ε)
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, scalarTrace (g t) (R t) x ≤ B) :
    ∃ a ∈ Ico 0 T, T - a ≤ 1 ∧ ∃ γ : ℝ, 0 < γ ∧
      γ ≤ 1 - pinchingExponent (Module.finrank ℝ E) / 2 ∧
      ∃ B P : ℝ, 0 < B ∧ 0 ≤ P ∧ ∀ t ∈ Ico a T, ∀ x,
        (T - t) * scalarTrace (g t) (R t) x ≤ B ∧
        |(T - t) * scalarTrace (g t) (R t) x - 1 / (2 / Module.finrank ℝ E : ℝ)| ≤
          P * (T - t) ^ γ := by
  have hclose := static_closing_of_geodesics h121 h122 (by omega)
  obtain ⟨a, ha, A, B, hA, hB, htype⟩ := pinched_flow_typeI hclose hn hε hε1 hsmall hF hpinch hblow
  obtain ⟨C, hC, hgrad⟩ := powerPinching_flow_gradient hn hε (by linarith) hsmall hF hpinch
  have hp := pinchingExponent_bounds hn
  let p := pinchingExponent (Module.finrank ℝ E)
  let q : ℝ := 3 - 3 * (2 - p) / 4
  have hq : 0 ≤ q := by dsimp [q, p]; linarith
  obtain ⟨K, hK, hosc⟩ := pinched_flow_scaled_oscillation h121 h122 hn hε hε1 hF hpinch
    ha hA hB hC.le hq htype hgrad
  let a' := max a (T - 1)
  have haa : a ≤ a' := le_max_left _ _
  have ha'T : a' < T := max_lt ha.2 (by linarith)
  have ha' : a' ∈ Ico 0 T := ⟨ha.1.trans haa, ha'T⟩
  have ha'1 : T - a' ≤ 1 := by have := le_max_right a (T - 1); dsimp [a'] at *; linarith
  have hsub : Ico a' T ⊆ Ico a T := fun t ht => ⟨haa.trans ht.1, ht.2⟩
  have hsub0 : Ico a' T ⊆ Ico 0 T := fun t ht => ⟨ha'.1.trans ht.1, ht.2⟩
  have hsuboo : Ioo a' T ⊆ Ioo 0 T := fun t ht => ⟨ha'.1.trans_lt ht.1, ht.2⟩
  let γ : ℝ := (3 - q) / 2
  have hγ : 0 < γ := by dsimp [γ, q, p]; linarith
  have hγp : γ ≤ 2 - p := by dsimp [γ, q, p]; linarith
  have hγp' : γ ≤ 1 - p / 2 := by dsimp [γ, q, p]; linarith
  have hnR : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨P, hP, hprofile⟩ := scalar_power_profile_of_typeI
    (fun t x => scalarTrace (g t) (R t) x) ha'T ha'1
    (show 0 < (2 / Module.finrank ℝ E : ℝ) by positivity) hA hB
    (show 0 ≤ (2 * Module.finrank ℝ E * ε ^ 2 : ℝ) by positivity) hK hp.2.le hγ.le hγp
    ((continuousOn_scalarTrace hF).mono (prod_mono hsub0 subset_rfl))
    (fun t ht x => lt_of_lt_of_le zero_lt_one
      (pointPowerPinching_scalar_ricci hn (g t) (R t) (hpinch t (hsub0 ht)) x).1)
    (fun t ht x => htype t (hsub ht) x)
    (fun t ht x hx => scalar_minimum_lower hF (by omega) (hsuboo ht) x hx)
    (fun t ht x hx => pinched_scalar_maximum_power hn hF hpinch (hsuboo ht) x hx)
    (fun t ht x y => hosc t (hsub ht) x y)
  exact ⟨a', ha', ha'1, γ, hγ, hγp', B, P, hB, hP,
    fun t ht x => ⟨(htype t (hsub ht) x).2, hprofile t ht x⟩⟩

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
