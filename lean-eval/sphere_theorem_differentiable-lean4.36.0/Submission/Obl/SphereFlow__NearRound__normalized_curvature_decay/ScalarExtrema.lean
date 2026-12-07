import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientCoordinates

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

set_option maxHeartbeats 800000

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime LocAlg
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching
open GradFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

set_option synthInstance.maxHeartbeats 400000 in
/-- Scalar evolution with the sign of its spatial diffusion at extrema. -/
theorem scalar_evolution_test (hF : FlowHyp T g D R) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) :
    ∃ d l : ℝ, HasDerivAt (fun s => scalarTrace (g s) (R s) x) d t ∧
      d = l + 2 * tensorNormSq (I := I) (g t) x (ricBil (R t) x) ∧
      ((∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x) → l ≤ 0) ∧
      ((∀ y, scalarTrace (g t) (R t) x ≤ scalarTrace (g t) (R t) y) → 0 ≤ l) := by
  let b := Module.finBasis ℝ E
  have hx : x ∈ (chartAt H x).source := mem_chart_source H x
  have hy : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hxy : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have hp : (t, extChartAt I x x) ∈ domO I T x := ⟨ht, hy⟩
  let φ := evAt (domO I T x) ⟨(t, extChartAt I x x), hp⟩
  let Sr := scal (fun k => ⇑(dS (T := T) b x k)) (gRing b hF x) (pRing b hF x)
  let Nr := ricSq (fun k => ⇑(dS (T := T) b x k)) (gRing b hF x) (pRing b hF x)
  have hval (q : domO I T x) : evAt (domO I T x) q Sr =
      scalarTrace (g q.1.1) (R q.1.1) ((extChartAt I x).symm q.1.2) :=
    ring_scal_value hF rfl x b q
  have hN : φ Nr = tensorNormSq (I := I) (g t) x (ricBil (R t) x) := by
    rw [show φ Nr = evAt (domO I T x) ⟨(t, extChartAt I x x), hp⟩ Nr from rfl,
      ring_ricSq_value hF rfl x b]
    dsimp only
    rw [hxy]
  have hPpd : (Matrix.of fun i j => φ (pRing b hF x i j)).PosDef := by
    change (Matrix.of fun i j => gco b g x i j (t, extChartAt I x x))⁻¹.PosDef
    exact (gram_frame_posDef b g x t hx).inv
  have hev := scal_evolution_abstract (dS b x) (dTm x) (dS_comm b x) (dTm_dS_comm b x)
    (gRing b hF x) (pRing b hF x) (gRing_symm b hF x) (pRing_symm b hF x)
    (gRing_mul_pRing b hF x) (pRing_mul_gRing b hF x) (gRing_flow b hF x)
  refine ⟨φ (dTm x Sr), φ (lap (fun k => ⇑(dS (T := T) b x k)) (gRing b hF x) (pRing b hF x) Sr),
    ?_, ?_, ?_, ?_⟩
  · apply (hasDerivAt_time_evAt (isOpen_domO x) Sr hp).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [extU_apply_mem Sr (show (s, extChartAt I x x) ∈ domO I T x from ⟨hs, hy⟩),
      ← evAt_apply, hval]
    dsimp only
    rw [hxy]
  · have h := congrArg φ hev
    simp only [map_add, map_mul, map_ofNat] at h
    change φ (dTm x Sr) = _ + 2 * φ Nr at h
    rwa [hN] at h
  · intro hmax
    apply lap_nonpos_of_isLocalMax_evAt (isOpen_domO x) (⇑b) (gRing b hF x) (pRing b hF x) Sr hp ?_ hPpd
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hy] with y hy'
    rw [extU_apply_mem Sr (show (t, y) ∈ domO I T x from ⟨ht, hy'⟩), extU_apply_mem Sr hp,
      ← evAt_apply, ← evAt_apply, hval, hval]
    dsimp only
    rw [hxy]
    exact hmax _
  · intro hmin
    apply lap_nonneg_of_isLocalMin_evAt (isOpen_domO x) (⇑b) (gRing b hF x) (pRing b hF x) Sr hp ?_ hPpd
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds hy] with y hy'
    rw [extU_apply_mem Sr (show (t, y) ∈ domO I T x from ⟨ht, hy'⟩), extU_apply_mem Sr hp,
      ← evAt_apply, ← evAt_apply, hval, hval]
    dsimp only
    rw [hxy]
    exact hmin _

/-- The sharp lower Riccati inequality at scalar minima. -/
theorem scalar_minimum_lower (hF : FlowHyp T g D R) (hn : 0 < Module.finrank ℝ E)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hmin : ∀ y, scalarTrace (g t) (R t) x ≤ scalarTrace (g t) (R t) y) :
    ∃ d, HasDerivAt (fun s => scalarTrace (g s) (R s) x) d t ∧
      (2 / Module.finrank ℝ E : ℝ) * scalarTrace (g t) (R t) x ^ 2 ≤ d := by
  obtain ⟨d, l, hd, heq, _, hl⟩ := scalar_evolution_test hF ht x
  have hU := tracefreeRicciSq_nonneg (g t) (R t) x
  rw [tracefreeRicciSq_decomposition _ _ hn] at hU
  refine ⟨d, hd, ?_⟩
  have := hl hmin
  simp only [div_eq_mul_inv] at hU ⊢
  nlinarith only [heq, hU, this]

/-- At scalar maxima the excess over the round Riccati equation is twice the Ricci defect. -/
theorem scalar_maximum_upper (hF : FlowHyp T g D R) (hn : 0 < Module.finrank ℝ E)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    (hmax : ∀ y, scalarTrace (g t) (R t) y ≤ scalarTrace (g t) (R t) x) :
    ∃ d, HasDerivAt (fun s => scalarTrace (g s) (R s) x) d t ∧
      d ≤ (2 / Module.finrank ℝ E : ℝ) * scalarTrace (g t) (R t) x ^ 2 +
        2 * tracefreeRicciSq (g t) (R t) x := by
  obtain ⟨d, l, hd, heq, hl, _⟩ := scalar_evolution_test hF ht x
  refine ⟨d, hd, ?_⟩
  have := hl hmax
  rw [tracefreeRicciSq_decomposition _ _ hn]
  simp only [div_eq_mul_inv]
  nlinarith only [heq, this]

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
