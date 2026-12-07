import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.Interpolation
import Submission.Obl.transit_gate_passage.UnitContinuity

/-!
# Limits of residues as two roots coalesce

Derivative continuity controls the divided difference without any lower bound
on the separation of the two roots.
-/

open Filter Topology Metric

namespace Submission.Obl.transit_gate_passage

/-- A divided difference is close to a constant when all derivatives on the segment are. -/
theorem norm_dslope_sub_le_of_deriv_close {f : ℂ → ℂ} {S : Set ℂ} {D : ℂ} {M : ℝ}
    (hS : Convex ℝ S) (hf : ∀ v ∈ S, DifferentiableAt ℂ f v)
    (hM : ∀ v ∈ S, ‖deriv f v - D‖ ≤ M) {s t : ℂ} (hs : s ∈ S) (ht : t ∈ S) :
    ‖dslope f s t - D‖ ≤ M := by
  let g : ℂ → ℂ := fun w => f w - D * w
  have hd (v : ℂ) (hv : v ∈ S) : HasDerivAt g (deriv f v - D) v := by
    convert (hf v hv).hasDerivAt.sub ((hasDerivAt_id v).const_mul D) using 1 <;> simp [g]
    rfl
  have hbound := norm_dslope_le_of_deriv_bound hS
    (fun v hv => (hd v hv).differentiableAt)
    (fun v hv => by rw [(hd v hv).deriv]; exact hM v hv) hs ht
  have heq : dslope g s t = dslope f s t - D := by
    by_cases hts : t = s
    · subst t
      simpa only [dslope_same] using (hd s hs).deriv
    · rw [dslope_of_ne _ hts, dslope_of_ne _ hts]
      simp only [slope_def_field, g]
      field_simp
      ring
  rwa [heq] at hbound

/-- Joint derivative continuity also gives joint continuity of divided differences at a diagonal. -/
theorem continuousAt_family_dslope {P : Type*} [PseudoMetricSpace P]
    {f : P → ℂ → ℂ} {c : P} {z : ℂ} {R : ℝ}
    (hR : 0 < R)
    (hF : ∀ a w, dist a c < R → dist w z < R → DifferentiableAt ℂ (f a) w)
    (hD : ContinuousAt (fun p : P × ℂ => deriv (f p.1) p.2) (c, z)) :
    ContinuousAt (fun p : P × ℂ × ℂ => dslope (f p.1) p.2.1 p.2.2) (c, z, z) := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδD⟩ := Metric.continuousAt_iff.mp hD (ε / 2) (by positivity)
  let d := min R δ
  have hd : 0 < d := lt_min hR hδ
  refine ⟨d, hd, ?_⟩
  rintro ⟨a, s, t⟩ hp
  have ha : dist a c < d := (le_max_left _ _).trans_lt hp
  have hst : max (dist s z) (dist t z) < d := (le_max_right _ _).trans_lt hp
  have hs : s ∈ ball z d := (le_max_left _ _).trans_lt hst
  have ht : t ∈ ball z d := (le_max_right _ _).trans_lt hst
  have hFd : ∀ v ∈ ball z d, DifferentiableAt ℂ (f a) v := fun v hv =>
    hF a v (ha.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))
  have hderiv : ∀ v ∈ ball z d, ‖deriv (f a) v - deriv (f c) z‖ ≤ ε / 2 := by
    intro v hv
    have hh : dist (a, v) (c, z) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨ha.trans_le (min_le_right _ _), hv.trans_le (min_le_right _ _)⟩
    simpa only [dist_eq_norm] using (hδD hh).le
  have hb := norm_dslope_sub_le_of_deriv_close (convex_ball z d) hFd hderiv hs ht
  simpa only [dslope_same, dist_eq_norm] using hb.trans_lt (by linarith : ε / 2 < ε)

/-- A neighborhood form of the same divided-difference continuity criterion. -/
theorem continuousAt_family_dslope_of_eventually {P : Type*} [PseudoMetricSpace P]
    {f : P → ℂ → ℂ} {c : P} {z : ℂ}
    (hF : ∀ᶠ p : P × ℂ in 𝓝 (c, z), DifferentiableAt ℂ (f p.1) p.2)
    (hD : ContinuousAt (fun p : P × ℂ => deriv (f p.1) p.2) (c, z)) :
    ContinuousAt (fun p : P × ℂ × ℂ => dslope (f p.1) p.2.1 p.2.2) (c, z, z) := by
  obtain ⟨R, hR, hRb⟩ := Metric.eventually_nhds_iff.mp hF
  apply continuousAt_family_dslope hR ?_ hD
  intro a w ha hw
  apply hRb (y := (a, w))
  simpa only [Prod.dist_eq, max_lt_iff] using And.intro ha hw

/-- The sum of the corrected residues is the continuous extension of a divided difference. -/
theorem residueWeight_sum_dslope {Q : ℂ → ℂ} {s t : ℂ}
    (hs : DifferentiableAt ℂ Q s) (ht : DifferentiableAt ℂ Q t) (hst : s ≠ t) :
    residueWeight (deriv (splitMap Q s t) s) + residueWeight (deriv (splitMap Q s t) t) =
      1 + dslope (fun w => (Q w)⁻¹) s t := by
  rw [residueWeight_sum hs ht, dslope_of_ne _ hst.symm]
  simp only [slope_def_field]
  field_simp
  ring

end Submission.Obl.transit_gate_passage
