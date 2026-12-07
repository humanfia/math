import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.CurvatureCoordinates
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientRegularity
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.HamiltonBarrier

/-! The geometric maximum step, adapted and generalized from same-tree o083/x0300. -/
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime LocAlg
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching

namespace GradFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] {n : ℕ}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

set_option maxHeartbeats 1000000 in
/-- The local step on the flow: at a spatial maximum of the test function at a time
`t ∈ (0, T)`, its time derivative is bounded by the reaction. -/
theorem flow_local_step (hF : FlowHyp T g c R) (hn : 3 ≤ n) (hdim : Module.finrank ℝ E = n)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ∈ Ico 0 T, ∀ x (e : Fin n → E),
      (∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) →
      ∀ i j k l, |(g t).inner x (R t x (e i) (e j) (e k)) (e l)| ≤
        B * scalarTrace (g t) (R t) x)
    {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1) {t : ℝ} (ht : t ∈ Ioo 0 T) (x₀ : M)
    (hshift : (576 * n : ℝ) * tracefreeRicciSq (g t) (R t) x₀ ≤ (scalarTrace (g t) (R t) x₀ + K) ^ 2)
    (hmax : ∀ y, testF (I := I) g R K η t y ≤ testF (I := I) g R K η t x₀) :
    ∃ d, HasDerivAt (fun s => testF (I := I) g R K η s x₀) d t ∧
      d ≤ (512 * n : ℝ) * (4 * (n : ℝ) ^ 2 * B + 6) * (scalarTrace (g t) (R t) x₀ + K) * scalarTrace (g t) (R t) x₀
        * tracefreeRicciSq (g t) (R t) x₀ - 6 / n * η * scalarTrace (g t) (R t) x₀ ^ 4 := by
  have hxs : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxb : x₀ ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
    mem_baseSet_of_mem_chart hxs
  set e := onBasis (I := I) hdim (g t) x₀ with he
  have hon : ∀ i j, (g t).inner x₀ (e i) (e j) = if i = j then 1 else 0 :=
    onBasis_orthonormal (I := I) hdim (g t) x₀
  let L := (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ x₀ hxb
  let b : Module.Basis (Fin n) ℝ E := e.map L.toLinearEquiv
  have hb : ∀ i, frameMap I x₀ x₀ (b i) = e i := by
    intro i
    have h1 : L (e i) =
        (trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearMapAt ℝ x₀ (e i) :=
      congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ) _ hxb) (e i)
    simp only [b, Module.Basis.map_apply, frameMap]
    change (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ x₀ (L (e i)) = e i
    rw [h1]
    exact (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL_continuousLinearMapAt
      (R := ℝ) hxb (e i)
  have hW : IsOpen (domO I T x₀) := isOpen_domO x₀
  have hy₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hsy₀ : (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ := extChartAt_to_inv x₀
  have hp : (t, extChartAt I x₀ x₀) ∈ domO I T x₀ := ⟨ht, hy₀⟩
  set φ := evAt (domO I T x₀) ⟨(t, extChartAt I x₀ x₀), hp⟩ with hφ
  set Fr := GradLocal.Fr (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) K η
    with hFr
  have hFval : ∀ q : domO I T x₀, evAt (domO I T x₀) q Fr =
      testF (I := I) g R K η q.1.1 ((extChartAt I x₀).symm q.1.2) :=
    fun q => ring_testF_value (by omega) hF hdim x₀ b K η q
  -- the chart basis is orthonormal at the point
  have hφg : ∀ i j, φ (gRing b hF x₀ i j) = if i = j then 1 else 0 := by
    intro i j
    rw [hφ, evAt_apply, gRing_apply]
    show gco b g x₀ i j (t, extChartAt I x₀ x₀) = _
    rw [gco_eq_frame b g x₀ t hxs i j, frameBasis_apply, frameBasis_apply, hb, hb]
    exact hon i j
  -- nonnegative Ricci at the point
  have hric : ∀ i j, φ (ricci (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀)
      (pRing b hF x₀) i j) = ricInt (R t) x₀ (e i) (e j) := by
    intro i j
    rw [hφ, evAt_apply, ricRing_apply b hF x₀ ⟨(t, extChartAt I x₀ x₀), hp⟩ i j]
    have h := ricInt_frame_T b hF x₀ (Ioo_subset_Ico_self ht) hxs i j
    rw [hb, hb] at h
    exact h.symm
  have hsym : ∀ i j, ricInt (R t) x₀ (e i) (e j) = ricInt (R t) x₀ (e j) (e i) := by
    intro i j
    rw [← hric, ← hric, ricci_symm_abstract (dS b x₀) (dS_comm b x₀) (gRing b hF x₀)
      (pRing b hF x₀) (gRing_symm b hF x₀) (pRing_symm b hF x₀) (gRing_mul_pRing b hF x₀)
      (pRing_mul_gRing b hF x₀) i j]
  have hpsd : Matrix.PosSemidef (fun i j => φ (ricci (fun k => ⇑(dS (T := T) b x₀ k))
      (gRing b hF x₀) (pRing b hF x₀) i j)) := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hric]
      exact hsym j i
    intro v
    simp only [dotProduct, Matrix.mulVec, star_trivial, hric, Finset.mul_sum]
    set w : E := ∑ i, v i • e i with hw
    have hsum : ∑ i, ∑ j, v i * (ricInt (R t) x₀ (e i) (e j) * v j) = ricBil (R t) x₀ w w := by
      simp only [hw, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        ricBil_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]; ring
    rw [hsum, ricBil_apply]
    by_cases hw0 : w = 0
    · simp [hw0, ricInt]
    · exact (hpos t (Ioo_subset_Ico_self ht) x₀ w hw0).le
  -- the values at the point
  have hSφ : φ (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)) =
      scalarTrace (g t) (R t) x₀ := by
    rw [hφ, ring_scal_value hF hdim x₀ b]; dsimp only; rw [hsy₀]
  have hUφ : φ (GradLocal.Ur (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)) =
      tracefreeRicciSq (g t) (R t) x₀ := by
    rw [hφ, ring_Ur_value (by omega) hF hdim x₀ b]; dsimp only; rw [hsy₀]
  have hRm : ∀ i j k l,
      |φ (riemLow (fun a => ⇑(dS (T := T) b x₀ a)) (gRing b hF x₀)
        (pRing b hF x₀) i j k l)| ≤
      B * φ (scal (fun a => ⇑(dS (T := T) b x₀ a)) (gRing b hF x₀) (pRing b hF x₀)) := by
    intro i j k l
    rw [hSφ]
    have hv := riemRing_frame b hF x₀ ht hxs i j k l
    rw [hb, hb, hb, hb] at hv
    change |evAt (domO I T x₀) ⟨(t, extChartAt I x₀ x₀), hp⟩ _| ≤ _
    rw [hv]
    exact hbound t (Ioo_subset_Ico_self ht) x₀ e hon i j k l
  -- the spatial maximum in the chart
  have hlocmax : IsLocalMax (fun y' => LocAlg.extU (domO I T x₀) (Fr : domO I T x₀ → ℝ) (t, y'))
      (extChartAt I x₀ x₀) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy₀] with y hy
    rw [extU_apply_mem Fr (show (t, y) ∈ domO I T x₀ from ⟨ht, hy⟩), extU_apply_mem Fr hp,
      ← evAt_apply, ← evAt_apply, hFval, hFval]
    dsimp only
    rw [hsy₀]
    exact hmax _
  have hPpd : (Matrix.of fun i j => φ (pRing b hF x₀ i j)).PosDef := by
    have h1 : (Matrix.of fun i j => φ (pRing b hF x₀ i j)) = 1 := by
      ext i j
      rw [Matrix.of_apply, GradLocal.phi_P (gRing b hF x₀) (pRing b hF x₀)
        (gRing_mul_pRing b hF x₀) φ hφg i j, Matrix.one_apply]
    rw [h1]; exact Matrix.PosDef.one
  have hlap : φ (lap (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) Fr) ≤ 0 :=
    lap_nonpos_of_isLocalMax_evAt hW (⇑b) (gRing b hF x₀) (pRing b hF x₀) Fr hp hlocmax hPpd
  have hshift' : (576 * n : ℝ) * φ (GradLocal.Ur (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀)
      (pRing b hF x₀)) ≤ (φ (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀)
        (pRing b hF x₀)) + K) ^ 2 := by
    rw [hSφ, hUφ]; exact hshift
  have hloc := GradLocal.local_gradient_max (R := smoothAlg (domO I T x₀)) (dS b x₀) (dTm x₀)
    (dS_comm b x₀) (dTm_dS_comm b x₀)
    (gRing b hF x₀) (pRing b hF x₀) (gRing_symm b hF x₀) (pRing_symm b hF x₀)
    (gRing_mul_pRing b hF x₀) (pRing_mul_gRing b hF x₀) (gRing_flow b hF x₀) φ hφg hn K η B hK hη
    hη1 hB (by convert hpsd using 0) (by convert hRm using 0) (by convert hshift' using 0) (by convert hlap using 0)
  refine ⟨φ (dTm x₀ Fr), ?_, ?_⟩
  swap
  · rw [← hSφ, ← hUφ]
    convert hloc using 0
  have h1 := hasDerivAt_time_evAt hW Fr hp
  apply h1.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [extU_apply_mem Fr (show (s, extChartAt I x₀ x₀) ∈ domO I T x₀ from ⟨hs, hy₀⟩),
    ← evAt_apply, hFval]
  dsimp only
  rw [hsy₀]


/-- Full quantitative scalar-gradient estimate from subquadratic Ricci pinching. -/
theorem gradient_power [CompactSpace M]
    (hF : FlowHyp T g c R) (hn : 3 ≤ Module.finrank ℝ E)
    {p B C : ℝ} (hp : 0 ≤ p) (hp2 : p < 2) (hB : 0 ≤ B)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hbound : ∀ t ∈ Ico 0 T, ∀ x (e : Fin (Module.finrank ℝ E) → E),
      (∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) →
      ∀ i j k l, |(g t).inner x (R t x (e i) (e j) (e k)) (e l)| ≤
        B * scalarTrace (g t) (R t) x)
    (hS : ∀ t ∈ Ico 0 T, ∀ x, 1 ≤ scalarTrace (g t) (R t) x)
    (hpinch : ∀ t ∈ Ico 0 T, ∀ x,
      tracefreeRicciSq (g t) (R t) x ≤ C * scalarTrace (g t) (R t) x ^ p) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ico 0 T, ∀ x,
      scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x ≤
        D * scalarTrace (g t) (R t) x ^ (3 - 3 * (2 - p) / 4) := by
  have hnR : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  apply hamilton_gradient_power_of_barrier
    (fun t x => scalarTrace (g t) (R t) x)
    (fun t x => tracefreeRicciSq (g t) (R t) x)
    (fun t x => scalarGradientSq (I := I) (g t) (scalarTrace (g t) (R t)) x)
    (B := C) (b := 36 * Module.finrank ℝ E) (A := 512 * Module.finrank ℝ E)
    (L := 512 * Module.finrank ℝ E * (4 * (Module.finrank ℝ E : ℝ) ^ 2 * B + 6))
    (a := 6 / Module.finrank ℝ E)
    hF.pos hp hp2 (by positivity) (by positivity) (by positivity) (by positivity)
    (continuousOn_scalarTrace hF) (continuousOn_tracefreeRicciSq hF (by omega))
    (continuousOn_scalarGradientSq hF) hS
    (fun t _ x => tracefreeRicciSq_nonneg (g t) (R t) x) hpinch
  intro K η hK hη hη1 t ht x hshift hmax
  have hs : (576 * Module.finrank ℝ E : ℝ) * tracefreeRicciSq (g t) (R t) x ≤
      (scalarTrace (g t) (R t) x + K) ^ 2 := by nlinarith only [hshift]
  exact flow_local_step hF hn rfl hpos hB hbound hK hη hη1 ht x hs hmax

end GradFlow
end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
