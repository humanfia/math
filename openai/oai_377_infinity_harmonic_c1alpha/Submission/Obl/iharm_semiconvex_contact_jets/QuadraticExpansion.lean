import Mathlib

noncomputable section
open Set Filter
open scoped Topology

namespace Submission.Obl.iharm_semiconvex_contact_jets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A two-sided quadratic expansion, expressed with continuous bilinear forms. -/
def HasQuadraticTaylor (f : V → ℝ) (z : V) (p : V →L[ℝ] ℝ)
    (A : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : V, ‖h‖ < δ →
    |f (z + h) - (f z + p h + A h h / 2)| ≤ ε * ‖h‖ ^ 2

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma HasQuadraticTaylor.comp_linear {f : W → ℝ} {x : V}
    {p : W →L[ℝ] ℝ} {A : W →L[ℝ] W →L[ℝ] ℝ} (L : V →L[ℝ] W)
    (hf : HasQuadraticTaylor f (L x) p A) :
    HasQuadraticTaylor (fun y => f (L y)) x (p.comp L) (A.bilinearComp L L) := by
  intro ε hε
  have hC : 0 < ‖L‖ ^ 2 + 1 := by positivity
  obtain ⟨δ, hδ, hb⟩ := hf (ε / (‖L‖ ^ 2 + 1)) (div_pos hε hC)
  have hnear : ∀ᶠ h in 𝓝 (0 : V), ‖L h‖ < δ := by
    have ht : Tendsto L (𝓝 (0 : V)) (𝓝 (0 : W)) := by
      simpa only [map_zero] using L.continuous.tendsto (0 : V)
    simpa only [Metric.mem_ball, dist_zero_right] using
      ht.eventually (Metric.ball_mem_nhds (0 : W) hδ)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨r, hr, fun h hh => ?_⟩
  have hlδ := hball (by simpa only [dist_zero_right] using hh)
  have hbound := hb (L h) hlδ
  simp only [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.bilinearComp_apply]
  calc
    |f (L x + L h) - (f (L x) + p (L h) + A (L h) (L h) / 2)|
      ≤ ε / (‖L‖ ^ 2 + 1) * ‖L h‖ ^ 2 := hbound
    _ ≤ ε / (‖L‖ ^ 2 + 1) * (‖L‖ * ‖h‖) ^ 2 := by
      gcongr
      exact L.le_opNorm h
    _ ≤ ε / (‖L‖ ^ 2 + 1) * ((‖L‖ ^ 2 + 1) * ‖h‖ ^ 2) := by
      rw [mul_pow]
      gcongr
      linarith
    _ = ε * ‖h‖ ^ 2 := by field_simp

lemma HasQuadraticTaylor.sub_bilinear {f : V → ℝ} {x : V}
    {p : V →L[ℝ] ℝ} {A : V →L[ℝ] V →L[ℝ] ℝ}
    (hf : HasQuadraticTaylor f x p A) (Q : V →L[ℝ] V →L[ℝ] ℝ) :
    HasQuadraticTaylor (fun y => f y - Q y y) x
      (p - Q x - Q.flip x) (A - (2 : ℝ) • Q) := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hf ε hε
  refine ⟨δ, hδ, fun h hh => ?_⟩
  convert hb h hh using 1
  congr 1
  simp only [map_add, add_apply, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply]
  ring

end Submission.Obl.iharm_semiconvex_contact_jets
