import Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar.MaximumPrinciple

open Set

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar

/-- The scalar reaction inequality at spatial minima controls the reciprocal.
The compact maximum principle is used first on `u`, then on `-u⁻¹ - c * t`. -/
theorem scalar_reciprocal_estimate {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {a c S : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hS : 0 ≤ S) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 S ×ˢ univ))
    (hinit : ∀ x, a ≤ u 0 x)
    (hderiv : ∀ t ∈ Ioc (0 : ℝ) S, ∀ x, (∀ y, u t x ≤ u t y) →
      ∃ d : ℝ, HasDerivWithinAt (fun s => u s x) d (Icc 0 S) t ∧ c * (u t x) ^ 2 ≤ d) :
    ∀ t ∈ Icc (0 : ℝ) S, ∀ x,
      a ≤ u t x ∧ c * t + (u t x)⁻¹ ≤ a⁻¹ := by
  have hlower : ∀ t ∈ Icc (0 : ℝ) S, ∀ x, a ≤ u t x := by
    apply le_of_derivative_nonneg_at_min hS u hu hinit
    intro t ht x hmin
    obtain ⟨d, hd, hle⟩ := hderiv t ht x hmin
    exact ⟨d, hd, (mul_nonneg hc (sq_nonneg _)).trans hle⟩
  have hpos : ∀ t ∈ Icc (0 : ℝ) S, ∀ x, 0 < u t x :=
    fun t ht x => ha.trans_le (hlower t ht x)
  let v : ℝ → M → ℝ := fun t x => -(u t x)⁻¹ - c * t
  have hv : ContinuousOn (fun p : ℝ × M => v p.1 p.2) (Icc 0 S ×ˢ univ) :=
    (hu.inv₀ (fun p hp => (hpos p.1 hp.1 p.2).ne')).neg.sub
      (continuousOn_const.mul continuous_fst.continuousOn)
  have hvinit : ∀ x, -a⁻¹ ≤ v 0 x := by
    intro x
    have h := (inv_le_inv₀ (hpos 0 ⟨le_rfl, hS⟩ x) ha).mpr (hinit x)
    dsimp [v]
    simpa using neg_le_neg h
  have hvderiv : ∀ t ∈ Ioc (0 : ℝ) S, ∀ x, (∀ y, v t x ≤ v t y) →
      ∃ d : ℝ, HasDerivWithinAt (fun s => v s x) d (Icc 0 S) t ∧ 0 ≤ d := by
    intro t ht x hmin
    have htx : 0 < u t x := hpos t ⟨ht.1.le, ht.2⟩ x
    have humin : ∀ y, u t x ≤ u t y := by
      intro y
      apply (inv_le_inv₀ (hpos t ⟨ht.1.le, ht.2⟩ y) htx).mp
      have h := hmin y
      dsimp [v] at h
      linarith
    obtain ⟨d, hd, hdle⟩ := hderiv t ht x humin
    refine ⟨d / (u t x) ^ 2 - c, ?_, ?_⟩
    · convert! (hd.inv htx.ne').neg.sub
        ((hasDerivWithinAt_id t (Icc 0 S)).const_mul c) using 1
      simp [neg_div]
    · exact sub_nonneg.mpr ((le_div_iff₀ (sq_pos_of_pos htx)).mpr hdle)
  have hvbound := le_of_derivative_nonneg_at_min hS v hv hvinit hvderiv
  intro t ht x
  refine ⟨hlower t ht x, ?_⟩
  have h := hvbound t ht x
  dsimp [v] at h
  linarith

/-- On a compact nonempty space, a scalar reaction inequality with positive
initial data prevents survival past `1 / (c * a)`. -/
theorem compact_scalar_lifespan
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    {a c T : ℝ} (ha : 0 < a) (hc : 0 < c) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Ico 0 T ×ˢ univ))
    (hinit : ∀ x, a ≤ u 0 x)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, (∀ y, u t x ≤ u t y) →
      ∃ d : ℝ, HasDerivAt (fun s => u s x) d t ∧ c * (u t x) ^ 2 ≤ d) :
    T ≤ 1 / (c * a) := by
  by_contra hT
  have hT : 1 / (c * a) < T := lt_of_not_ge hT
  let S : ℝ := 1 / (c * a)
  have hS : 0 < S := one_div_pos.mpr (mul_pos hc ha)
  have huS : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 S ×ˢ univ) :=
    hu.mono (fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_lt hT⟩, hp.2⟩)
  have hdS : ∀ t ∈ Ioc (0 : ℝ) S, ∀ x, (∀ y, u t x ≤ u t y) →
      ∃ d : ℝ, HasDerivWithinAt (fun s => u s x) d (Icc 0 S) t ∧ c * (u t x) ^ 2 ≤ d := by
    intro t ht x hmin
    obtain ⟨d, hd, hle⟩ := hderiv t ⟨ht.1, ht.2.trans_lt hT⟩ x hmin
    exact ⟨d, hd.hasDerivWithinAt, hle⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨hax, hbound⟩ := scalar_reciprocal_estimate ha hc.le hS.le u huS hinit hdS
    S ⟨hS.le, le_rfl⟩ x
  have hpos : 0 < (u S x)⁻¹ := inv_pos.mpr (ha.trans_le hax)
  have heq : c * S = a⁻¹ := by
    dsimp [S]
    field_simp [hc.ne', ha.ne']
  rw [heq] at hbound
  linarith

end Submission.Obl.SphereFlow__RicciFlow__finite_time_of_positive_scalar
