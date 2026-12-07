import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_basin_geometry
import Submission.Obl.marked_parabolic_fatou_reflection
import Submission.Obl.fatou_reflection_basin_model
import Submission.Obl.symmetric_basin_petal_gluing

set_option linter.unusedVariables false

/-! The four children separate basin geometry, the marked Fatou coordinate,
the internal basin model, and analytic gluing at the parabolic point. -/

theorem Submission.marked_germ_immediate_basin : ∀ (c z : ℂ) (h : ℂ → ℂ), Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → AnalyticAt ℂ h z → deriv h z ≠ 0 → h z = starRingEnd ℂ z → Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (h w)) (nhds z) → (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c)) → ∃ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c ∧ (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) ∧ ∃ e : OpenPartialHomeomorph ℂ ℂ, (U ⊆ e.source ∧ z ∈ e.source ∧ IsConnected e.source ∧ e.target = (starRingEnd ℂ) '' e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target ∧ (fun w : ℂ => e w) '' U = (starRingEnd ℂ) '' U ∧ e z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ e.source → starRingEnd ℂ (e (starRingEnd ℂ (e w))) = w) ∧ (∀ w : ℂ, w ∈ U → e (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (e w))) ∧ Filter.Eventually (fun w : ℂ => e w = h w) (nhds z) := by
  intro c z h hi hz hperiod hd hdd ht ha hderiv hvalue hconj hmark
  obtain ⟨U, hU, hbasin, hattach⟩ :=
    Submission.parabolic_basin_geometry c z hi hz hperiod hd hdd ht
  obtain ⟨hinvol, p, R, hchart⟩ :=
    Submission.marked_parabolic_fatou_reflection c z h hi hz hperiod hd hdd ht
      ha hderiv hvalue hconj hmark U hU hbasin
  obtain ⟨b, hbsource, hbtarget, hbana, hbinvana, hbinvol, hbconj, hbpetal⟩ :=
    Submission.fatou_reflection_basin_model c z hi hz hperiod hd hdd ht U hU
      hbasin h p R hchart
  obtain ⟨hcU, hUopen, hUconn, hUbounded, hzfront, hFinv⟩ := hbasin
  have hzclosure : z ∈ closure U := frontier_subset_closure hzfront
  obtain ⟨e, hesym, heU, heh⟩ :=
    Submission.symmetric_basin_petal_gluing U p.source z h hUopen hUconn
      hzclosure hattach p.open_source hchart.1 hchart.2.2.1 ha hvalue hinvol b
      hbsource hbtarget hbana hbinvana hbinvol hbpetal
  obtain ⟨hUe, hze, heconn, hetarget, heana, heinvana, heimage, hez, heinvol⟩ := hesym
  refine ⟨U, hU, ⟨hcU, hUopen, hUconn, hUbounded, hzfront, hFinv⟩,
    e, ⟨hUe, hze, heconn, hetarget, heana, heinvana, heimage, hez, heinvol, ?_⟩, heh⟩
  intro w hw
  exact (heU (hFinv hw)).trans ((hbconj w hw).trans
    (congrArg (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10)
      (heU hw).symm))
