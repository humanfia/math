import Submission.Port.RealIrreducible
import Mathlib
import Submission.Seed.TauCeti.Topology.Circle.Metric

namespace Submission.Obl.jordan_biholomorph_uniform_continuity

open Set Metric

/-- Points of the circle near `Circle.exp θ` lie on the arc of angular radius `α` around it. -/
lemma mem_circleExp_image_Icc_of_dist_lt {θ α : ℝ} {t : Circle}
    (ht : dist (Circle.exp θ) t < 2 / Real.pi * α) :
    t ∈ Circle.exp '' Icc (θ - α) (θ + α) := by
  set s := Circle.exp θ with hs
  have hmin := Submission.Seed.TauCeti.min_angleDiff_le_pi_div_two_mul_dist s t
  have hb : Real.pi / 2 * dist s t < α := by
    have hπ := Real.pi_pos
    calc Real.pi / 2 * dist s t < Real.pi / 2 * (2 / Real.pi * α) := by gcongr
      _ = α := by field_simp
  rcases min_le_iff.mp (hmin.trans hb.le) with h | h
  · refine ⟨θ + Circle.angleDiff s t,
      ⟨by linarith [Circle.angleDiff_nonneg s t, hb], by linarith⟩, ?_⟩
    rw [Circle.exp_add, mul_comm, ← hs]
    exact Circle.exp_angleDiff_mul
  · refine ⟨θ - Circle.angleDiff t s,
      ⟨by linarith, by linarith [Circle.angleDiff_nonneg t s]⟩, ?_⟩
    obtain ⟨d, hd⟩ : ∃ d, d = Circle.angleDiff t s := ⟨_, rfl⟩
    have h1 : Circle.exp d * t = s := hd ▸ Circle.exp_angleDiff_mul
    rw [← hd, Circle.exp_sub, ← hs]
    calc s / Circle.exp d = (Circle.exp d * t) / Circle.exp d := by rw [h1]
      _ = t := mul_div_cancel_left _ _

/-- **Uniformly small arcs of a Jordan curve.** For a curve parametrized injectively by the
circle, every point `y` has a compact connected subarc of diameter scale `η` containing all
points of the curve within a uniform distance `ρ` of `y`. -/
lemma exists_small_arc_cover {Γ : Set ℂ}
    (hJ : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = Γ)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ y ∈ Γ, ∃ Λ ⊆ Γ, IsCompact Λ ∧ IsPreconnected Λ ∧
      Γ ∩ closedBall y ρ ⊆ Λ ∧ Λ ⊆ closedBall y η := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
  have huc := CompactSpace.uniformContinuous_of_continuous hγ
  obtain ⟨κ, hκ, hκγ⟩ := Metric.uniformContinuous_iff.mp huc η hη
  set α := κ / 2 with hα
  have hαpos : 0 < α := by positivity
  set c := 2 / Real.pi * α with hc
  have hcpos : 0 < c := by have := Real.pi_pos; positivity
  obtain ⟨ρ, hρ, hρc⟩ : ∃ ρ > 0, ∀ s t : Circle, dist (γ s) (γ t) ≤ ρ → dist s t < c := by
    set K := {p : Circle × Circle | c ≤ dist p.1 p.2} with hKdef
    have hK : IsCompact K :=
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, one_pos, fun s t _ => ?_⟩
      by_contra h
      have hmem : (s, t) ∈ K := not_lt.mp h
      rw [hKe] at hmem
      exact hmem
    · have hcont : Continuous fun p : Circle × Circle => dist (γ p.1) (γ p.2) :=
        (hγ.comp continuous_fst).dist (hγ.comp continuous_snd)
      obtain ⟨p, hpK, hpmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
      have hp : 0 < dist (γ p.1) (γ p.2) := by
        rw [dist_pos]
        intro h
        have h' : dist p.1 p.2 = 0 := by rw [hinj h, dist_self]
        have hpK' : c ≤ dist p.1 p.2 := hpK
        linarith
      refine ⟨dist (γ p.1) (γ p.2) / 2, by positivity, fun s t hst => ?_⟩
      by_contra h
      have hmem : (s, t) ∈ K := not_lt.mp h
      have hle : dist (γ p.1) (γ p.2) ≤ dist (γ s) (γ t) := hpmin hmem
      linarith
  refine ⟨ρ, hρ, ?_⟩
  rintro y ⟨s, rfl⟩
  set θ := Complex.arg (s : ℂ)
  have hs : Circle.exp θ = s := Circle.exp_arg s
  refine ⟨γ '' (Circle.exp '' Icc (θ - α) (θ + α)), image_subset_range _ _, ?_, ?_, ?_, ?_⟩
  · exact (isCompact_Icc.image Circle.exp.continuous).image hγ
  · exact (isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn).image _
      hγ.continuousOn
  · rintro _ ⟨⟨t, rfl⟩, ht⟩
    refine mem_image_of_mem γ (mem_circleExp_image_Icc_of_dist_lt ?_)
    rw [hs, dist_comm]
    exact hρc t s (mem_closedBall.mp ht)
  · rintro _ ⟨u, ⟨φ, hφ, rfl⟩, rfl⟩
    rw [mem_closedBall]
    apply le_of_lt
    apply hκγ
    rw [← hs]
    calc dist (Circle.exp φ) (Circle.exp θ)
        ≤ 1 * dist φ θ := Submission.Seed.TauCeti.lipschitzWith_one_circleExp.dist_le_mul φ θ
      _ ≤ α := by
        rw [one_mul, Real.dist_eq, abs_le]
        constructor <;> linarith [hφ.1, hφ.2]
      _ < κ := by linarith

end Submission.Obl.jordan_biholomorph_uniform_continuity
