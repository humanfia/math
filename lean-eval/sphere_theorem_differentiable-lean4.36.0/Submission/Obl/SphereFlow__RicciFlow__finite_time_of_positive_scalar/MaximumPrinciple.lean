import Mathlib

open Set

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar

/-- At a minimum on a time interval, the left derivative is nonpositive. -/
theorem derivative_nonpos_of_min_on {f : ℝ → ℝ} {d t T : ℝ}
    (ht : 0 < t) (htT : t ≤ T) (hmin : IsMinOn f (Icc 0 T) t)
    (hd : HasDerivWithinAt f d (Icc 0 T) t) : d ≤ 0 := by
  have hdir : 0 - t ∈ posTangentConeAt (Icc (0 : ℝ) T) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) T).segment_subset ⟨ht.le, htT⟩ ⟨le_rfl, ht.le.trans htT⟩)
  have h := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hdir
  have hprod : 0 ≤ (0 - t) * d := by simpa using h
  nlinarith

/-- A compact-space maximum principle requiring only a time derivative inequality
at spatial minima. -/
theorem le_of_derivative_nonneg_at_min {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {a T : ℝ} (hT : 0 ≤ T) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hinit : ∀ x, a ≤ u 0 x)
    (hderiv : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (∀ y, u t x ≤ u t y) →
      ∃ d : ℝ, HasDerivWithinAt (fun s => u s x) d (Icc 0 T) t ∧ 0 ≤ d) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, a ≤ u t x := by
  intro t ht x
  by_contra hval
  have hval : u t x < a := lt_of_not_ge hval
  have htpos : 0 < t := by
    by_contra h
    have heq : t = 0 := le_antisymm (le_of_not_gt h) ht.1
    subst t
    exact (not_lt_of_ge (hinit x)) hval
  let ε : ℝ := (a - u t x) / (2 * t)
  have hε : 0 < ε := div_pos (sub_pos.mpr hval) (mul_pos (by norm_num) htpos)
  have hεeq : ε * (2 * t) = a - u t x :=
    div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) htpos))
  let v : ℝ × M → ℝ := fun p => u p.1 p.2 + ε * p.1
  have hv : ContinuousOn v (Icc 0 T ×ˢ (univ : Set M)) :=
    hu.add (continuousOn_const.mul continuous_fst.continuousOn)
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    (show (Icc (0 : ℝ) T ×ˢ (univ : Set M)).Nonempty from ⟨(0, x), ⟨⟨le_rfl, hT⟩, trivial⟩⟩) hv
  have hpval : v p < a := by
    have hle := hmin (show (t, x) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set M) from ⟨ht, trivial⟩)
    change v p ≤ u t x + ε * t at hle
    nlinarith
  have hppos : 0 < p.1 := by
    by_contra h
    have hpzero : p.1 = 0 := le_antisymm (le_of_not_gt h) hp.1.1
    have h := hinit p.2
    simp only [v, hpzero, mul_zero, add_zero] at hpval
    exact (not_lt_of_ge h) hpval
  have hspace : ∀ y, u p.1 p.2 ≤ u p.1 y := by
    intro y
    have h := hmin (show (p.1, y) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set M) from ⟨hp.1, trivial⟩)
    change u p.1 p.2 + ε * p.1 ≤ u p.1 y + ε * p.1 at h
    linarith
  obtain ⟨d, hd, hdpos⟩ := hderiv p.1 ⟨hppos, hp.1.2⟩ p.2 hspace
  have htime : IsMinOn (fun s => u s p.2 + ε * s) (Icc 0 T) p.1 := by
    intro s hs
    exact hmin (show (s, p.2) ∈ Icc (0 : ℝ) T ×ˢ (univ : Set M) from ⟨hs, trivial⟩)
  have hd' : HasDerivWithinAt (fun s => u s p.2 + ε * s) (d + ε) (Icc 0 T) p.1 := by
    convert! hd.add ((hasDerivWithinAt_id p.1 (Icc 0 T)).const_mul ε) using 1
    simp
  have hnonpos := derivative_nonpos_of_min_on hppos hp.1.2 htime hd'
  linarith

end Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar
