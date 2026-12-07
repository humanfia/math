import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Scaling
import Submission.Obl.SphereFlow__Blowup__shi_controlled_slices.Contraction

set_option backward.isDefEq.respectTransparency false

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Blowup__shi_controlled_slices

open Submission.Obl.SphereFlow__quarter_pinched_pic2
open Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
open Shi Shi.Intr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Joint smoothness supplies smooth scalar pairings in each time slice. -/
theorem flow_smooth_pairings
    {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E} {T t : ℝ}
    (hF : Shi.Flow T g D R) (ht : t ∈ Ico 0 T) : SmoothPairings (g t) := by
  intro X Y
  have hg := Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_slice_smooth
    g (Ico 0 T) hF.sm ht
  have hXY := hg.clm_bundle_apply₂ X.contMDiff Y.contMDiff
  intro x
  exact (contMDiffAt_totalSpace.mp (hXY x)).2

/-- Record slices, normalized to maximal absolute sectional curvature one, have uniform second derivatives. -/
theorem controlled_slices_core
    (hn : 2 ≤ Module.finrank ℝ E)
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (T : ℝ)
    (hg : MetricTests g (Ico 0 T)) (hD : ConnectionTests g D (Ico 0 T))
    (hev : RicciTests g D (Ico 0 T))
    (hlarge : ∀ A : ℝ, ∃ t ∈ Ico (0 : ℝ) T, ∃ r, SectionalValue (g t) (D t) r ∧ A < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, ∃ t ∈ Ico (0 : ℝ) T, ∃ Q : ℝ, 0 < Q ∧ B ≤ Q ∧
      ∃ h : RiemannianMetric (TangentSpace I : M → Type _),
        (∀ x v w, h.inner x v w = Q * (g t).inner x v w) ∧ SmoothPairings h ∧
        (D t).torsion = 0 ∧
        @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
          (RiemannianBundle.mk h) (D t) ∧
        (∀ r, SectionalValue h (D t) r → r ≤ 1) ∧ SectionalValue h (D t) 1 ∧
        ∀ U V X Y Z W : Fields I M, ∀ x,
          h.inner x (U x) (U x) = 1 → h.inner x (V x) (V x) = 1 →
          h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
          h.inner x (Z x) (Z x) = 1 → h.inner x (W x) (W x) = 1 →
          |rawR6 h (D t) U V X Y Z W x| ≤ C := by
  classical
  obtain ⟨R, hF⟩ := flow_of_tests g D T hg hD hev
  let b := Module.finBasis ℝ E
  obtain ⟨L, hL, hestimate⟩ := sectional_short_interval_bound b hF
  refine ⟨(Module.finrank ℝ E : ℝ) ^ 6 * Real.sqrt L + 1, by positivity, ?_⟩
  intro B
  obtain ⟨t, ht, Q, hQ, hB, ha, hatt, hrecord⟩ := arbitrarily_large_records T
    (fun t r => SectionalValue (g t) (D t) r)
    (fun s hs hsT => isCompact_sectional_values hn g D T hg hD hev hs hsT) hlarge B
  have ht' : t ∈ Ico (0 : ℝ) T := ⟨ht.1.le, ht.2⟩
  have hend : t - 1 / Q + 1 / Q = t := by ring
  have henergy (x : M) : uI b hF 2 t x ≤ L * Q ^ 4 := by
    rw [← hend]
    apply hestimate (t - 1 / Q) Q ha hQ (by rw [hend]; exact ht.2)
    intro s hs X Y hX hY y hXX hYY hXY
    apply hrecord s ⟨by linarith [hs.1], by simpa only [hend] using hs.2⟩
    exact ⟨y, X, Y, hX, hY, hXX, hYY, hXY, rfl⟩
  let : (D t).ContMDiffCovariantDerivative ∞ := hF.cs t ht'
  have hg' : SmoothPairings (g t) := flow_smooth_pairings hF ht'
  let h := scaledMetric (g t) Q hQ
  have hscale : ∀ x v w, h.inner x v w = Q * (g t).inner x v w := scaledMetric_inner (g t) Q hQ
  have hh : SmoothPairings h := smooth_pairings_scale (g t) h hg' Q hscale
  have htor := hF.tor t ht'
  refine ⟨t, ht', Q, hQ, hB, h, hscale, hh, htor,
    compatible_scale (g t) h hg' (D t) (hF.met t ht') Q hscale, ?_, ?_, ?_⟩
  · intro r hr
    have hback : ∀ x v w, (g t).inner x v w = Q⁻¹ * h.inner x v w := by
      intro x v w
      rw [hscale]
      field_simp
    have hr' := sectional_value_rescale h (D t) htor (g t) Q⁻¹ (inv_pos.mpr hQ) hback hr
    have hbound := hrecord t ⟨ht.1.le, le_rfl⟩ (r / Q⁻¹) hr'
    rw [div_inv_eq_mul] at hbound
    nlinarith
  · have hr := sectional_value_rescale (g t) (D t) htor h Q hQ hscale hatt
    simpa only [div_self hQ.ne'] using hr
  · intro U V X Y Z W x hU hV hX hY hZ hW
    let F : Fin 6 → Fields I M := ![U, V, X, Y, W, Z]
    have hvals (i : Fin 6) : Q * (g t).inner x (F i x) (F i x) = 1 := by
      rw [← hscale]
      fin_cases i <;> first | exact hU | exact hV | exact hX | exact hY | exact hW | exact hZ
    have hident := intrinsic_eq_fieldTensor b hF ht hg' 2 F x x (mem_chart_source H x)
    change Sml b hF 2 t x (fun i => F i x) = fieldTensor (g t) (D t) hg' 2 F x at hident
    have hscaled := congrArg (fun f : Scalars I M => f x)
      (fieldTensor_scale (g t) h (D t) hg' hh Q hscale 2 F)
    change fieldTensor h (D t) hh 2 F x = Q * fieldTensor (g t) (D t) hg' 2 F x at hscaled
    rw [← fieldTensor_two_raw h (D t) hh htor U V X Y Z W]
    change |fieldTensor h (D t) hh 2 F x| ≤ _
    rw [hscaled, ← hident]
    exact (scaled_second_contraction b hF ht hQ hL x (henergy x) _ hvals).trans (by linarith)

end Submission.Obl.SphereFlow__Blowup__shi_controlled_slices
