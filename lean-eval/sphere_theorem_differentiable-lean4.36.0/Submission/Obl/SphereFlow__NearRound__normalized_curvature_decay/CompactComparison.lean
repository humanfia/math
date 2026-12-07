import Mathlib

/-! Relocated from the same-tree o083/x0300 shared development.

Scalar comparison on a compact spatial domain, formulated at spatial extrema. -/

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The strict compact minimum principle only needs time derivatives at spatial minima. -/
theorem compact_minimum_strict
    (f : ℝ → X → ℝ) {a b A : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc a b ×ˢ univ))
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, f t x ≤ f t y) →
      ∃ d, HasDerivWithinAt (fun s => f s x) d (Icc a b) t ∧ 0 < d)
    (hinit : ∀ x, A ≤ f a x) (x : X) : A ≤ f b x := by
  by_contra hbad
  have hbad : f b x < A := lt_of_not_ge hbad
  obtain ⟨⟨s, y⟩, hsy, hglobal⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    ⟨(a, x), ⟨⟨le_rfl, hab⟩, mem_univ _⟩⟩ hcont
  rw [isMinOn_iff] at hglobal
  have hlow : f s y ≤ f b x := hglobal (b, x) ⟨⟨hab, le_rfl⟩, mem_univ x⟩
  have hsa : a < s := by
    have hs := hsy.1.1
    by_contra hn
    have hs' : s = a := le_antisymm (le_of_not_gt hn) hs
    subst s
    linarith [hinit y]
  have hspatial : ∀ z, f s y ≤ f s z := fun z => hglobal (s, z) ⟨hsy.1, mem_univ z⟩
  obtain ⟨d, hd, hdpos⟩ := hmin s ⟨hsa, hsy.1.2⟩ y hspatial
  have htime : IsMinOn (fun t => f t y) (Icc a b) s := by
    rw [isMinOn_iff]
    intro t ht
    exact hglobal (t, y) ⟨ht, mem_univ y⟩
  have hdir : a - s ∈ posTangentConeAt (Icc a b) s :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset hsy.1 ⟨le_rfl, hab⟩)
  have hnonneg := htime.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt hdir
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hnonneg
  have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hsa) hdpos
  linarith

/-- The compact minimum principle for nonnegative derivatives at spatial minima. -/
theorem compact_minimum
    (f : ℝ → X → ℝ) {a b A : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc a b ×ˢ univ))
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, f t x ≤ f t y) →
      ∃ d, HasDerivWithinAt (fun s => f s x) d (Icc a b) t ∧ 0 ≤ d)
    (hinit : ∀ x, A ≤ f a x) (x : X) : A ≤ f b x := by
  have hperturb (ε : ℝ) (hε : 0 < ε) : A ≤ f b x + ε * (b - a) := by
    apply compact_minimum_strict (fun t y => f t y + ε * (t - a)) hab
    · exact hcont.add ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn)
    · intro t ht y hspatial
      have hspatial' : ∀ z, f t y ≤ f t z := fun z => by linarith [hspatial z]
      obtain ⟨d, hd, hdnonneg⟩ := hmin t ht y hspatial'
      refine ⟨d + ε, ?_, by linarith⟩
      convert hd.add (((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul ε) using 1 <;>
        first | rfl | simp
    · intro y
      simpa only [sub_self, mul_zero, add_zero] using hinit y
  have hlim : Tendsto (fun ε : ℝ => f b x + ε * (b - a)) (𝓝[>] 0) (𝓝 (f b x)) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (hid.mul_const (b - a)).const_add (f b x)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  exact hperturb ε hε

/-- The dual compact maximum principle. -/
theorem compact_maximum
    (f : ℝ → X → ℝ) {a b A : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc a b ×ˢ univ))
    (hmax : ∀ t ∈ Ioc a b, ∀ x, (∀ y, f t y ≤ f t x) →
      ∃ d, HasDerivWithinAt (fun s => f s x) d (Icc a b) t ∧ d ≤ 0)
    (hinit : ∀ x, f a x ≤ A) (x : X) : f b x ≤ A := by
  have h := compact_minimum (fun t y => -f t y) hab hcont.neg (A := -A)
    (by
      intro t ht y hspatial
      have hs : ∀ z, f t z ≤ f t y := fun z => neg_le_neg_iff.mp (hspatial z)
      obtain ⟨d, hd, hdnonpos⟩ := hmax t ht y hs
      exact ⟨-d, hd.neg, neg_nonneg.mpr hdnonpos⟩)
    (fun y => neg_le_neg (hinit y)) x
  exact neg_le_neg_iff.mp h

/-- A lower derivative bound at spatial minima gives an affine lower barrier. -/
theorem compact_linear_lower
    (f : ℝ → X → ℝ) {a b A C : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc a b ×ˢ univ))
    (hmin : ∀ t ∈ Ioc a b, ∀ x, (∀ y, f t x ≤ f t y) →
      ∃ d, HasDerivWithinAt (fun s => f s x) d (Icc a b) t ∧ -C ≤ d)
    (hinit : ∀ x, A ≤ f a x) (x : X) : A - C * (b - a) ≤ f b x := by
  have h : A ≤ f b x + C * (b - a) := by
    apply compact_minimum (fun t y => f t y + C * (t - a)) hab
    · exact hcont.add ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn)
    · intro t ht y hspatial
      have hs : ∀ z, f t y ≤ f t z := fun z => by linarith [hspatial z]
      obtain ⟨d, hd, hdC⟩ := hmin t ht y hs
      refine ⟨d + C, ?_, by linarith⟩
      convert hd.add (((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul C) using 1 <;>
        first | rfl | simp
    · intro y
      simpa only [sub_self, mul_zero, add_zero] using hinit y
  linarith

/-- An upper derivative bound at spatial maxima gives an affine upper barrier. -/
theorem compact_linear_upper
    (f : ℝ → X → ℝ) {a b A c : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc a b ×ˢ univ))
    (hmax : ∀ t ∈ Ioc a b, ∀ x, (∀ y, f t y ≤ f t x) →
      ∃ d, HasDerivWithinAt (fun s => f s x) d (Icc a b) t ∧ d ≤ -c)
    (hinit : ∀ x, f a x ≤ A) (x : X) : f b x ≤ A - c * (b - a) := by
  have h : f b x + c * (b - a) ≤ A := by
    apply compact_maximum (fun t y => f t y + c * (t - a)) hab
    · exact hcont.add ((continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn)
    · intro t ht y hspatial
      have hs : ∀ z, f t z ≤ f t y := fun z => by linarith [hspatial z]
      obtain ⟨d, hd, hdc⟩ := hmax t ht y hs
      refine ⟨d + c, ?_, by linarith⟩
      convert hd.add (((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul c) using 1 <;>
        first | rfl | simp
    · intro y
      simpa only [sub_self, mul_zero, add_zero] using hinit y
  linarith

/-- Extremal derivative bounds, vanishing at the terminal time, and a spatial ratio bound
pin down the linear extinction rate. This applies to reciprocals of scalar curvature. -/
theorem compact_terminal_bounds
    (f : ℝ → X → ℝ) {a T c C η : ℝ} (ha : a < T) (hη : 0 ≤ η)
    (hcont : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Ico a T ×ˢ univ))
    (hmin : ∀ t ∈ Ioo a T, ∀ x, (∀ y, f t x ≤ f t y) →
      ∃ d, HasDerivWithinAt (fun s => f s x) d (Ico a T) t ∧ -C ≤ d)
    (hmax : ∀ t ∈ Ioo a T, ∀ x, (∀ y, f t y ≤ f t x) →
      ∃ d, HasDerivWithinAt (fun s => f s x) d (Ico a T) t ∧ d ≤ -c)
    (hlim : ∀ x, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 0))
    (hratio : ∀ x y, f a x ≤ (1 + η) * f a y) (x : X) :
    c * (T - a) / (1 + η) ≤ f a x ∧ f a x ≤ (1 + η) * C * (T - a) := by
  have hηpos : 0 < 1 + η := by linarith
  have hsub {b : ℝ} (hb : b < T) : Icc a b ⊆ Ico a T :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt hb⟩
  have hlow (b : ℝ) (hb : b ∈ Ico a T) :
      f a x / (1 + η) - C * (b - a) ≤ f b x := by
    apply compact_linear_lower f hb.1 (hcont.mono (prod_mono (hsub hb.2) subset_rfl))
    · intro t ht y hs
      obtain ⟨d, hd, hdc⟩ := hmin t ⟨ht.1, ht.2.trans_lt hb.2⟩ y hs
      exact ⟨d, hd.mono (hsub hb.2), hdc⟩
    · intro y
      exact (div_le_iff₀ hηpos).mpr (by simpa only [mul_comm] using hratio x y)
  have hupp (b : ℝ) (hb : b ∈ Ico a T) :
      f b x ≤ (1 + η) * f a x - c * (b - a) := by
    apply compact_linear_upper f hb.1 (hcont.mono (prod_mono (hsub hb.2) subset_rfl))
    · intro t ht y hs
      obtain ⟨d, hd, hdc⟩ := hmax t ⟨ht.1, ht.2.trans_lt hb.2⟩ y hs
      exact ⟨d, hd.mono (hsub hb.2), hdc⟩
    · intro y
      exact hratio y x
  have hid : Tendsto (fun b : ℝ => b) (𝓝[<] T) (𝓝 T) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  have hloLim : f a x / (1 + η) - C * (T - a) ≤ 0 :=
    le_of_tendsto_of_tendsto
      (((hid.sub_const a).const_mul C).const_sub (f a x / (1 + η))) (hlim x)
      (Filter.mem_of_superset (Ico_mem_nhdsLT ha) (fun b hb => hlow b hb))
  have hupLim : 0 ≤ (1 + η) * f a x - c * (T - a) :=
    le_of_tendsto_of_tendsto (hlim x)
      (((hid.sub_const a).const_mul c).const_sub ((1 + η) * f a x))
      (Filter.mem_of_superset (Ico_mem_nhdsLT ha) (fun b hb => hupp b hb))
  constructor
  · apply (div_le_iff₀ hηpos).mpr
    nlinarith
  · have hdiv : f a x / (1 + η) ≤ C * (T - a) := by linarith
    have hmul := (div_le_iff₀ hηpos).mp hdiv
    nlinarith

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
