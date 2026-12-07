import Mathlib

open Set

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- A continuous real function crossing a level has a first crossing, with the preceding
closed interval entirely below that level. -/
theorem exists_first_crossing {f : ℝ → ℝ} {a b R : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < R) (hb : R ≤ f b) :
    ∃ t ∈ Icc a b, f t = R ∧ ∀ s ∈ Icc a t, f s ≤ R := by
  let S : Set (Icc a b) := {t | f t = R}
  have hfc : Continuous (fun t : Icc a b => f t) := continuousOn_iff_continuous_restrict.mp hf
  have hS : IsCompact S := (isClosed_eq hfc continuous_const).isCompact
  obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc hab hf ⟨ha.le, hb⟩
  have hSne : S.Nonempty := ⟨⟨t₀, ht₀⟩, hft₀⟩
  obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn hSne continuous_subtype_val.continuousOn
  refine ⟨t, t.property, ht, ?_⟩
  intro s hs
  by_cases hst : s = (t : ℝ)
  · simpa only [hst] using ht.le
  have hstlt : s < t := lt_of_le_of_ne hs.2 hst
  by_contra hfs
  have hfS : ContinuousOn f (Icc a s) := hf.mono (Icc_subset_Icc le_rfl (hs.2.trans t.property.2))
  obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc hs.1 hfS ⟨ha.le, (lt_of_not_ge hfs).le⟩
  have hub : u ∈ Icc a b := ⟨hu.1, hu.2.trans (hs.2.trans t.property.2)⟩
  have htu : (t : ℝ) ≤ u := hmin (show (⟨u, hub⟩ : Icc a b) ∈ S from hfu)
  exact (not_lt_of_ge (htu.trans hu.2)) hstlt

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
