import Submission.P2M.Context_9a0efc8d68694c5597255d67ac915be4
import Submission.Theorems.Thm_Geometry_Equichordal_closed_open_map_locally_analytic_exceptional_values
import Submission.Theorems.Thm_Geometry_Equichordal_projectiveHomogeneousZeroLocus_local_equations
import Submission.Theorems.Thm_Geometry_Equichordal_closed_open_map_connected_components_fiber_bound
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_zero_parameter_axial_phases
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_rescaled_parameter_fiber
                                                                                            
                                                                                       
                                                                                         
                                                                                            
                                                                                         

open Geometry.Equichordal Filter Metric Set Topology
open scoped Manifold

theorem _root_.P2M_Sol_95a1d6268cd74458b625f73d56bff4f6.solution {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) (n : ℕ)
    (q : M → ball (0 : ℂ) D.r) (hclosed : IsClosedMap q) (hopen : IsOpenMap q)
    (H : M → BoundaryAnchoredHistory D n)
    (hparam : ∀ x, anchoredHistoryParameter (H x) = q x)
    (hlifts : ∀ i : Fin (n + 1), HasLocalHolomorphicProjectiveLifts 2
      (fun x => anchoredHistoryPhase (H x) i)) :
    let Z : Fin (n + 1) → Set M := fun i =>
      {x | anchoredHistoryPhase (H x) i ∈ cartesianProjectiveExceptionalLocus (cfg.b : ℂ)}
    let S : Set M := ⋃ i, Z i
    let E : Set (ball (0 : ℂ) D.r) := q '' S
    (InjOn H (q ⁻¹' {⟨0, by simpa using D.r_pos⟩}) →
      Finite (ConnectedComponents M) ∧ Nat.card (ConnectedComponents M) ≤ 2 ^ n) ∧
    (∀ i x, ¬ ∀ᶠ t in 𝓝 x, t ∈ Z i) ∧
    IsClosed S ∧ IsDiscrete S ∧ IsClosed E ∧ IsDiscrete E ∧ IsOpen Eᶜ ∧ Dense Eᶜ ∧
    (⟨0, by simpa using D.r_pos⟩ : ball (0 : ℂ) D.r) ∉ E ∧
    (∀ K : Set (ball (0 : ℂ) D.r), IsCompact K → (K ∩ E).Finite) ∧
    (∃ r : ℝ, 0 < r ∧ r ≤ D.r ∧ ∀ y : ball (0 : ℂ) D.r, ‖y.val‖ < r → y ∉ E) ∧
    (∀ y ∉ E, ∀ x, q x = y → ∀ i (v : Fin 3 → ℂ) (hv : v ≠ 0),
      projectivizeVector 2 v hv = anchoredHistoryPhase (H x) i →
      v 2 ≠ 0 ∧ (v 0 - (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2 ≠ 0 ∧
        (v 0 + (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2 ≠ 0) := by
  let Δ : (Fin 3 → ℂ) → ℂ := fun v =>
    v 2 * ((v 0 - (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2) *
      ((v 0 + (cfg.b : ℂ) * v 2) ^ 2 + v 1 ^ 2)
  let Z : Fin (n + 1) → Set M := fun i =>
    {x | anchoredHistoryPhase (H x) i ∈ cartesianProjectiveExceptionalLocus (cfg.b : ℂ)}
  let z₀ : ball (0 : ℂ) D.r := ⟨0, by simpa using D.r_pos⟩
  let : PreconnectedSpace (ball (0 : ℂ) D.r) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) D.r).isPreconnected
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have hHzero : ∀ x, q x = z₀ → (anchoredHistoryParameter (H x)).val = 0 := by
    intro x hx
    rw [hparam x, hx]
  have hcomponents : InjOn H (q ⁻¹' {z₀}) →
      Finite (ConnectedComponents M) ∧ Nat.card (ConnectedComponents M) ≤ 2 ^ n := by
    intro hHinj
    obtain ⟨_, hZfinite, hZcard⟩ := boundaryAnchoredHistory_rescaled_parameter_fiber
      cfg D n 0 (by simpa using D.r_pos)
    have hmaps : MapsTo H (q ⁻¹' {z₀})
        {a : BoundaryAnchoredHistory D n |
          (anchoredHistoryParameter a).val = (D.B.μ : ℂ) ^ n * 0} := by
      intro x hx
      simpa only [mem_ofPred_eq, mul_zero] using hHzero x hx
    have hqfinite : (q ⁻¹' {z₀}).Finite := hZfinite.of_injOn hmaps hHinj
    have hqcard : (q ⁻¹' {z₀}).ncard ≤ 2 ^ n :=
      (ncard_le_ncard_of_injOn H hmaps hHinj hZfinite).trans_eq hZcard
    obtain ⟨hfinite, hcard⟩ :=
      (closed_open_map_connected_components_fiber_bound q hclosed hopen).2.2 z₀ hqfinite
    exact ⟨hfinite, hcard.trans hqcard⟩
  have hΔ : ∀ v ≠ 0, AnalyticAt ℂ Δ v := by
    intro v _
    have heval : ∀ j : Fin 3, AnalyticAt ℂ (fun w : Fin 3 → ℂ => w j) v :=
      fun j => (ContinuousLinearMap.proj j : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt v
    exact ((heval 2).mul (((heval 0).sub (analyticAt_const.mul (heval 2))).pow 2 |>.add
      ((heval 1).pow 2))).mul
      (((heval 0).add (analyticAt_const.mul (heval 2))).pow 2 |>.add ((heval 1).pow 2))
  have hhom : ∀ (c : ℂ) (v : Fin 3 → ℂ), c ≠ 0 → Δ (c • v) = c ^ 5 * Δ v := by
    intro c v _
    simp only [Δ, Pi.smul_apply, smul_eq_mul]
    ring
  have hmodel := fun i => projectiveHomogeneousZeroLocus_local_equations 2 5 Δ hΔ hhom
    (fun x => anchoredHistoryPhase (H x) i) (hlifts i)
  have hrep := (hmodel 0).1
  have hlocal : ∀ i x, ∃ f : ℂ → ℂ,
      AnalyticAt ℂ f ((chartAt ℂ x) x) ∧
      ∀ᶠ z in 𝓝 ((chartAt ℂ x) x), (chartAt ℂ x).symm z ∈ Z i ↔ f z = 0 :=
    fun i => (hmodel i).2
  have havoid : ∀ x, q x = z₀ → ∀ i, x ∉ Z i := by
    intro x hx i hi
    obtain ⟨k, hk, hminus, hplus⟩ :=
      boundaryAnchoredHistory_zero_parameter_axial_phases cfg D n (H x) (hHzero x hx) i
    have hm : fanHalfCenter k - (cfg.b : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hminus
      linarith [cfg.b_lt_half]
    have hp : fanHalfCenter k + (cfg.b : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hplus
      linarith [cfg.b_lt_half]
    change anchoredHistoryPhase (H x) i ∈ projectiveHomogeneousZeroLocus 2 Δ at hi
    rw [hk] at hi
    have hz := (hrep ![fanHalfCenter k, 0, 1] (by
      intro h
      have ht := congrFun h 2
      simp at ht)).mp hi
    have hnonzero : Δ ![fanHalfCenter k, 0, 1] ≠ 0 := by
      simpa only [Δ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.head_cons, Fin.isValue, Matrix.cons_val_fin_one, one_mul, mul_one,
        zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
        mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hp)
    exact hnonzero hz
  obtain ⟨hgerms, hSclosed, hSdiscrete, hEclosed, hEdiscrete, hEopen, hEdense,
    hEzero, hcompact, hgood⟩ :=
    closed_open_map_locally_analytic_exceptional_values q hclosed hopen Z hlocal z₀ havoid
  have hradius : ∃ r : ℝ, 0 < r ∧ r ≤ D.r ∧
      ∀ y : ball (0 : ℂ) D.r, ‖y.val‖ < r → y ∉ q '' (⋃ i, Z i) := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hEopen.mem_nhds hEzero)
    refine ⟨min r D.r, lt_min hr D.r_pos, min_le_right _ _, ?_⟩
    intro y hy
    apply hball
    change dist y z₀ < r
    simpa only [Subtype.dist_eq, z₀, dist_zero_right] using
      (lt_of_lt_of_le hy (min_le_left r D.r))
  refine ⟨hcomponents, hgerms,
    hSclosed, hSdiscrete, hEclosed, hEdiscrete, hEopen, hEdense, hEzero, hcompact, hradius, ?_⟩
  intro y hy x hx i v hv heq
  have hne : Δ v ≠ 0 := by
    intro hzero
    apply hgood y hy x hx i
    change anchoredHistoryPhase (H x) i ∈ projectiveHomogeneousZeroLocus 2 Δ
    rw [← heq]
    exact (hrep v hv).mpr hzero
  change _ * _ * _ ≠ 0 at hne
  exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).1,
    (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).2, (mul_ne_zero_iff.mp hne).2⟩

