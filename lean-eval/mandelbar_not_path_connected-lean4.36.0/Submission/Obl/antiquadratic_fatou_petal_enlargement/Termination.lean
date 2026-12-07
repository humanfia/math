import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_fatou_petal_enlargement.Step

namespace Submission.Obl.antiquadratic_fatou_petal_enlargement

open Set Filter Topology Complex Metric
open scoped ComplexConjugate

noncomputable section

/-- A bounded domain cannot support compatible inverse charts on arbitrarily wide half-planes. -/
lemma not_all_extensions {U : Set ℂ} {T : ℂ → ℂ} {p : OpenPartialHomeomorph ℂ ℂ}
    {R : ℝ} (hU : Bornology.IsBounded U) (hp : Petal U T R p) :
    ¬ (∀ n : ℕ, ∃ q : OpenPartialHomeomorph ℂ ℂ,
      Petal U T (R - (n : ℝ) / 2) q ∧ Extends p q) := by
  intro hall
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp hU
  let B : ℝ := max C 1
  have hB : ∀ w ∈ U, ‖w‖ ≤ B := fun w hw => (hC w hw).trans (le_max_left _ _)
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let t : ℂ := (R + 1 : ℝ)
  have ht : t ∈ p.target := by rw [hp.target]; simp [t, HalfPlane]
  have hd : 0 < ‖deriv (fun z => p.symm z) t‖ := norm_pos_iff.mpr
    (chart_deriv_ne_zero p.symm hp.analytic_symm hp.analytic ht)
  let r : ℝ := (B + 1) / ‖deriv (fun z => p.symm z) t‖
  have hr : 0 < r := div_pos (by linarith) hd
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * r)
  obtain ⟨q, hq, hext⟩ := hall n
  have hball : closedBall t r ⊆ q.target := by
    intro z hz
    rw [hq.target]
    change R - (n : ℝ) / 2 < z.re
    have hzr : t.re - z.re ≤ r := by
      have h1 : t.re - z.re ≤ ‖t - z‖ := by
        simpa only [sub_re] using Complex.re_le_norm (t - z)
      have h2 : ‖t - z‖ ≤ r := by
        simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz
      exact h1.trans h2
    have htval : t.re = R + 1 := by simp [t]
    rw [htval] at hzr
    linarith
  have hdc : DiffContOnCl ℂ (fun z => q.symm z) (ball t r) := by
    apply DifferentiableOn.diffContOnCl
    apply hq.analytic_symm.differentiableOn.mono
    rw [closure_ball t (ne_of_gt hr)]
    exact hball
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc
    (fun z hz => hB (q.symm z) (hq.sub (q.map_target (hball (sphere_subset_closedBall hz)))))
  have hagree : (fun z => q.symm z) =ᶠ[𝓝 t] (fun z => p.symm z) := by
    filter_upwards [p.open_target.mem_nhds ht] with z hz
    exact hext.symm_eqOn hz
  rw [hagree.deriv_eq] at hbound
  have hmul : ‖deriv (fun z => p.symm z) t‖ * r ≤ B := (le_div_iff₀ hr).mp hbound
  have heq : ‖deriv (fun z => p.symm z) t‖ * r = B + 1 := by
    dsimp [r]
    field_simp [ne_of_gt hd]
  linarith

lemma exists_extension_containing_value {U : Set ℂ} {T : ℂ → ℂ} {v : ℂ}
    {a b p : OpenPartialHomeomorph ℂ ℂ} {R : ℝ}
    (hU : Bornology.IsBounded U) (hc : DiscCover U T v a b) (hp : Petal U T R p) :
    ∃ (q : OpenPartialHomeomorph ℂ ℂ) (S : ℝ),
      Petal U T S q ∧ Extends p q ∧ v ∈ q.source := by
  classical
  by_contra h
  have habsent (q : OpenPartialHomeomorph ℂ ℂ) (S : ℝ)
      (hq : Petal U T S q) (hext : Extends p q) : v ∉ q.source :=
    fun hv => h ⟨q, S, hq, hext, hv⟩
  apply not_all_extensions hU hp
  intro n
  induction n with
  | zero =>
    exact ⟨p, by simpa using hp, Extends.refl p⟩
  | succ n ih =>
    obtain ⟨q, hq, hqext⟩ := ih
    obtain ⟨e, he, hext⟩ := extend_one_step hc hq (habsent q _ hq hqext)
    refine ⟨e, ?_, hqext.trans hext⟩
    have hR : R - ((n + 1 : ℕ) : ℝ) / 2 = (R - (n : ℝ) / 2) - 1 / 2 := by
      push_cast
      ring
    simpa only [hR] using he

lemma Petal.im_zero_of_iterate {U : Set ℂ} {T : ℂ → ℂ}
    {p : OpenPartialHomeomorph ℂ ℂ} {R : ℝ} (hp : Petal U T R p)
    (n : ℕ) {w : ℂ} (hw : w ∈ p.source)
    (h : (p (T^[n] w)).im = 0) : (p w).im = 0 := by
  induction n generalizing w with
  | zero => simpa using h
  | succ n ih =>
    have hh : (p (T^[n] (T w))).im = 0 := by
      simpa only [Function.iterate_succ_apply] using h
    have hz := ih (hp.maps hw) hh
    rw [hp.coord w hw] at hz
    simpa using hz

end
end Submission.Obl.antiquadratic_fatou_petal_enlargement
