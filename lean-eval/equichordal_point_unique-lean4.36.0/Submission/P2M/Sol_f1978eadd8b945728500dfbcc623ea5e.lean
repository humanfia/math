import Submission.P2M.Context_3f0c36962d1242c0afbb207c407cac7b
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnalyticChart_pullback
                                                                       

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_f1978eadd8b945728500dfbcc623ea5e.solution {C : Set Plane}
    (T : C ≃ₜ C) (f g : Plane → Plane)
    (hf : ∀ q : C, (T q : Plane) = f q)
    (hg : ∀ q : C, (T.symm q : Plane) = g q)
    (hfAnalytic : AnalyticOnNhd ℝ f C)
    (hgAnalytic : AnalyticOnNhd ℝ g C)
    (a b : C) (A B : BoundaryAnalyticChart C)
    (ha : A.center = a) (hb : B.center = b)
    (hlimit : ∀ q : C, q ≠ b →
      Tendsto (fun n : ℕ ↦ (T^[n]) q) atTop (𝓝 a)) :
    ∀ q : C, ∃ D : BoundaryAnalyticChart C, D.center = q := by
  have hiter : ∀ n : ℕ, ∃ D : BoundaryAnalyticChart C,
      D.target = (T^[n]) ⁻¹' A.target := by
    intro n
    induction n with
    | zero => exact ⟨A, rfl⟩
    | succ n ih =>
      obtain ⟨D, hD⟩ := ih
      obtain ⟨D', _, hD', _, _, _⟩ := boundaryAnalyticChart_pullback D T f g hf hg hfAnalytic hgAnalytic
      refine ⟨D', ?_⟩
      rw [hD', hD]
      ext q
      change (T^[n]) (T q) ∈ A.target ↔ (T^[n + 1]) q ∈ A.target
      rw [Function.iterate_succ_apply]
  intro q
  by_cases hqb : q = b
  · exact ⟨B, hb.trans hqb.symm⟩
  · have haTarget : a ∈ A.target := ha ▸ A.center_mem_target
    have hEventually := (hlimit q hqb).eventually (A.target_open.mem_nhds haTarget)
    obtain ⟨n, hn⟩ := hEventually.exists
    obtain ⟨D, hD⟩ := hiter n
    have hqTarget : q ∈ D.target := by
      rw [hD]
      exact hn
    exact ⟨{ D with center := q, center_mem_target := hqTarget }, rfl⟩

