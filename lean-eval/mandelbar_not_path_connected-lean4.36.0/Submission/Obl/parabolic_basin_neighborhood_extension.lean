import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.parabolic_basin_jordan_extension
import Submission.Obl.parabolic_basin_boundary_dynamics
import Submission.Obl.parabolic_boundary_conjugacy_germs
import Submission.Obl.symmetric_biholomorphic_boundary_gluing

set_option linter.unusedVariables false

/-! The parent follows from boundary topology, boundary dynamics, local germ
propagation, and symmetric compact gluing. -/

theorem Submission.parabolic_basin_neighborhood_extension : ∀ c z : ℂ, Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n 0) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 5 z = z → (∀ n : ℕ, 0 < n → n < 5 → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) n z ≠ z) → deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) z = 1 → deriv (deriv (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10)) z ≠ 0 → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c) Filter.atTop (nhds z) → ∀ U : Set ℂ, U = connectedComponentIn (interior {w : ℂ | Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10 * n) w) Filter.atTop (nhds z)}) c → (c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧ Set.MapsTo (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10) U U) → ∀ e : OpenPartialHomeomorph ℂ ℂ, (U ⊆ e.source ∧ z ∈ e.source ∧ IsConnected e.source ∧ e.target = (starRingEnd ℂ) '' e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e w) e.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => e.symm w) e.target ∧ (fun w : ℂ => e w) '' U = (starRingEnd ℂ) '' U ∧ e z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ e.source → starRingEnd ℂ (e (starRingEnd ℂ (e w))) = w) ∧ (∀ w : ℂ, w ∈ U → e (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (e w))) → ∃ E : OpenPartialHomeomorph ℂ ℂ, (closure U ⊆ E.source ∧ IsConnected E.source ∧ E.target = (starRingEnd ℂ) '' E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E w) E.source ∧ AnalyticOnNhd ℂ (fun w : ℂ => E.symm w) E.target ∧ (fun w : ℂ => E w) '' U = (starRingEnd ℂ) '' U ∧ E z = starRingEnd ℂ z ∧ (∀ w : ℂ, w ∈ E.source → starRingEnd ℂ (E (starRingEnd ℂ (E w))) = w) ∧ (∀ w : ℂ, w ∈ U → E (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) 10 w) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10 (E w))) ∧ Set.EqOn (fun w : ℂ => E w) (fun w : ℂ => e w) U ∧ Filter.Eventually (fun w : ℂ => E w = e w) (nhds z) := by
  intro c z hcrit hperiod hexact hmult hsimple hconv U hU hbasin e he
  rcases hbasin with ⟨hcU, hUopen, hUconn, hUbdd, hzfront, hF⟩
  rcases he with ⟨hUe, hze, heconn, hetarget, heana, heinv, heimage, hez, heinvol, heconj⟩
  obtain ⟨hJordan, b, hbcont, hbbij, hbe⟩ :=
    Submission.parabolic_basin_jordan_extension c z hcrit hperiod hexact hmult hsimple
      hconv U hU ⟨hcU, hUopen, hUconn, hUbdd, hzfront, hF⟩ e
      ⟨hUe, heana, heinv, heimage⟩
  obtain ⟨hboundary, hnoncritical, hcover⟩ :=
    Submission.parabolic_basin_boundary_dynamics c z hcrit hperiod hexact hmult hsimple
      hconv U hU ⟨hcU, hUopen, hUconn, hUbdd, hzfront, hF⟩
  have hcharts :=
    Submission.parabolic_boundary_conjugacy_germs c z U e b hUopen hUconn hUbdd
      hzfront hJordan hF hboundary hnoncritical hcover
      ⟨hUe, hze, heana, heinv, heimage, heconj⟩ hbcont hbbij hbe
  obtain ⟨E, hE, hagree, hgerm⟩ :=
    Submission.symmetric_biholomorphic_boundary_gluing U z e b hUopen hUconn hUbdd
      hzfront ⟨hUe, hze, heconn, hetarget, heana, heinv, heimage, hez, heinvol⟩
      hbcont hbbij hbe hcharts
  rcases hE with ⟨hEsource, hEconn, hEtarget, hEana, hEinv, hEimage, hEz, hEinvol⟩
  refine ⟨E, ⟨hEsource, hEconn, hEtarget, hEana, hEinv, hEimage, hEz, hEinvol, ?_⟩,
    hagree, hgerm⟩
  intro w hw
  exact (hagree (hF hw)).trans
    ((heconj w hw).trans (congrArg
      (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) 10)
      (hagree hw).symm))
