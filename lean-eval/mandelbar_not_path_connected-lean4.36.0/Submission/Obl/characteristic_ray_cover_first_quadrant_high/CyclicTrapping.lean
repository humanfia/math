import Submission.Port.RealIrreducible
import Mathlib

/-! Simultaneous backward trapping of a family of curves with cyclic dynamics. -/

open Set Metric

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

/-- A cycle of spheres which map strictly outside the next sphere traps every
earlier dyadic band of a family of continuous radial curves. The index type and
the successor map are arbitrary; neither finiteness nor a common radius is
needed. -/
theorem cyclic_radial_curves_trapped {ι X : Type*} [PseudoMetricSpace X]
    {f : X → X} {next : ι → ι} {γ : ι → ℝ → X} {v : ι → X} {r : ι → ℝ}
    {a : ℝ} (ha : 0 < a)
    (hcont : ∀ j, ContinuousOn (γ j) (Ioi 0))
    (hstep : ∀ j t, 0 < t → f (γ j t) = γ (next j) (2 * t))
    (hboundary : ∀ j w, dist w (v j) = r j → r (next j) < dist (f w) (v (next j)))
    (htop : ∀ j t, t ∈ Icc a (2 * a) → dist (γ j t) (v j) < r j) :
    ∀ j t, 0 < t → t ≤ 2 * a → dist (γ j t) (v j) < r j := by
  have hbands : ∀ n : ℕ, ∀ j t, a / 2 ^ n ≤ t → t ≤ 2 * a →
      dist (γ j t) (v j) < r j := by
    intro n
    induction n with
    | zero =>
      intro j t ht htu
      exact htop j t ⟨by simpa using ht, htu⟩
    | succ n ih =>
      intro j t ht htu
      have hpow : 0 < (2 : ℝ) ^ n := by positivity
      have hpow1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hla : a / 2 ^ n ≤ a := (div_le_iff₀ hpow).mpr (by nlinarith)
      by_cases hn : a / 2 ^ n ≤ t
      · exact ih j t hn htu
      have htn : t ≤ a / 2 ^ n := le_of_not_ge hn
      have htpos : 0 < t := (div_pos ha (by positivity)).trans_le ht
      have hval : dist (γ j (a / 2 ^ n)) (v j) < r j :=
        ih j _ le_rfl (by linarith)
      by_contra hbad
      have hge : r j ≤ dist (γ j t) (v j) := le_of_not_gt hbad
      have hγc : ContinuousOn (γ j) (Icc t (a / 2 ^ n)) :=
        (hcont j).mono (fun u hu => htpos.trans_le hu.1)
      have hc : ContinuousOn (fun u => dist (γ j u) (v j)) (Icc t (a / 2 ^ n)) :=
        continuous_dist.comp_continuousOn (hγc.prodMk continuousOn_const)
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc' htn hc ⟨hval.le, hge⟩
      have heq : 2 * (a / 2 ^ (n + 1)) = a / 2 ^ n := by
        rw [pow_succ]
        field_simp
      have hnext : dist (γ (next j) (2 * u)) (v (next j)) < r (next j) :=
        ih (next j) _ (by linarith [hu.1]) (by linarith [hu.2])
      have hout := hboundary j (γ j u) he
      rw [hstep j u (htpos.trans_le hu.1)] at hout
      exact (not_lt_of_ge hnext.le) hout
  intro j t ht htu
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / t) (by norm_num : (1 : ℝ) < 2)
  apply hbands n j t ?_ htu
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  rw [div_lt_iff₀ ht] at hn
  nlinarith

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
