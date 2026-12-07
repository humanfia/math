import Submission.Obl.qsec_triangle_average_isotopy.Average

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant (period_pos)

namespace Submission.Obl.qsec_triangle_average_isotopy

noncomputable def wrap (t : ℝ) : ℝ := toIcoMod period_pos 0 t

lemma wrap_floor (t : ℝ) : wrap t = t - (⌊t / period⌋ : ℝ) * period := by
  simp [wrap, toIcoMod, toIcoDiv_eq_floor, zsmul_eq_mul]

noncomputable def periodize {E : Type*} (f : ℝ → E) (t : ℝ) : E := f (wrap t)

lemma periodize_periodic {E : Type*} (f : ℝ → E) :
    Function.Periodic (periodize f) period := by
  intro t
  simp only [periodize, wrap, toIcoMod_add_right]

lemma periodize_eq {E : Type*} (f : ℝ → E) {t : ℝ} (ht : t ∈ Set.Ico 0 period) :
    periodize f t = f t := by
  rw [periodize, wrap, (toIcoMod_eq_self period_pos).mpr (by simpa using ht)]

lemma periodize_eq_Icc {E : Type*} (f : ℝ → E) (hf : f 0 = f period)
    {t : ℝ} (ht : t ∈ Set.Icc 0 period) : periodize f t = f t := by
  rcases ht.2.eq_or_lt with rfl | ht'
  · rw [show period = 0 + period from (zero_add _).symm, periodize_periodic f 0]
    simpa only [zero_add] using (periodize_eq f ⟨le_rfl, period_pos⟩).trans hf
  · exact periodize_eq f ⟨ht.1, ht'⟩

lemma periodize_continuous {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc 0 period)) (hends : f 0 = f period) :
    Continuous (periodize f) := by
  let : Fact (0 < period) := ⟨period_pos⟩
  have h := (AddCircle.liftIco_zero_continuous hends hf).comp (AddCircle.continuous_mk' period)
  convert h using 1
  funext t
  simp only [periodize, wrap, Function.comp_def, AddCircle.liftIco, AddCircle.equivIco,
    Set.domRestrict_apply]
  change f (toIcoMod period_pos 0 t) =
    f ((QuotientAddGroup.equivIcoMod period_pos 0) (t : AddCircle period)).val
  rw [QuotientAddGroup.equivIcoMod_coe]

noncomputable def polygonBase (δ t : ℝ) : ℝ × ℝ :=
  if t ≤ δ then (t / δ, 1 - t / δ)
  else if t ≤ period - δ then ((Real.pi - t) / (Real.pi - δ), 0)
  else ((t - period) / δ, 1 + (t - period) / δ)

noncomputable def polygon (δ : ℝ) : ℝ → ℝ × ℝ := periodize (polygonBase δ)

lemma polygonBase_continuous {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    Continuous (polygonBase δ) := by
  have hc : Continuous (fun t : ℝ =>
      if t ≤ period - δ then ((Real.pi - t) / (Real.pi - δ), (0 : ℝ))
      else ((t - period) / δ, 1 + (t - period) / δ)) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro t ht
    change t = period - δ at ht
    subst t
    have hD : Real.pi - δ ≠ 0 := (sub_pos.mpr hδπ).ne'
    apply Prod.ext <;> dsimp <;> unfold period <;> field_simp [hδ.ne', hD] <;> ring
  refine Continuous.if_le (by fun_prop) hc continuous_id continuous_const ?_
  intro t ht
  change t = δ at ht
  subst t
  rw [ite_eq_left (by unfold period; linarith)]
  simp [hδ.ne', (sub_pos.mpr hδπ).ne']

lemma polygonBase_ends {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    polygonBase δ 0 = polygonBase δ period := by
  simp [polygonBase, hδ.le, show ¬ period ≤ δ by unfold period; linarith,
    show ¬ period ≤ period - δ by linarith]

lemma polygon_continuous {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    Continuous (polygon δ) :=
  periodize_continuous (polygonBase_continuous hδ hδπ).continuousOn (polygonBase_ends hδ hδπ)

lemma polygon_periodic (δ : ℝ) : Function.Periodic (polygon δ) period :=
  periodize_periodic _

lemma polygon_eq {δ t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (ht : t ∈ Set.Icc 0 period) : polygon δ t = polygonBase δ t :=
  periodize_eq_Icc _ (polygonBase_ends hδ hδπ) ht

lemma polygon_zero {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    polygon δ 0 = (0,1) := by
  rw [polygon_eq hδ hδπ ⟨le_rfl, period_pos.le⟩]
  simp [polygonBase, hδ.le]

lemma polygon_central {δ t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (ht : t ∈ Set.Icc (-δ) δ) :
    polygon δ t = (t / δ, 1 - |t| / δ) := by
  by_cases ht0 : 0 ≤ t
  · rw [polygon_eq hδ hδπ ⟨ht0, by unfold period; linarith [ht.2]⟩]
    simp only [polygonBase, ite_eq_left ht.2, abs_of_nonneg ht0]
  · have htp : t + period ∈ Set.Icc 0 period := by
      constructor <;> unfold period <;> linarith [ht.1]
    rw [← polygon_periodic δ t, polygon_eq hδ hδπ htp]
    have hfirst : ¬ t + period ≤ δ := by unfold period; linarith [ht.1]
    by_cases he : t = -δ
    · subst t
      dsimp only [polygonBase]
      rw [ite_eq_right hfirst, ite_eq_left (by linarith)]
      apply Prod.ext <;> dsimp
      all_goals try simp only [abs_neg, abs_of_pos hδ]
      all_goals try unfold period
      all_goals field_simp [hδ.ne', (sub_pos.mpr hδπ).ne']; ring
    · have hstrict : -δ < t := lt_of_le_of_ne ht.1 (Ne.symm he)
      have hsecond : ¬ t + period ≤ period - δ := by linarith
      simp only [polygonBase, ite_eq_right hfirst, ite_eq_right hsecond,
        add_sub_cancel_right, abs_of_neg (lt_of_not_ge ht0), neg_div, sub_neg_eq_add]

lemma polygon_bottom {δ t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (ht : t ∈ Set.Icc δ (period - δ)) :
    polygon δ t = ((Real.pi - t) / (Real.pi - δ),0) := by
  rw [polygon_eq hδ hδπ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  rcases ht.1.eq_or_lt with rfl | ht'
  · simp [polygonBase, hδ.ne', (sub_pos.mpr hδπ).ne']
  · simp only [polygonBase, ite_eq_right (not_le.mpr ht'), ite_eq_left ht.2]

lemma polygon_reflection {δ t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (ht : t ∈ Set.Icc 0 period) :
    polygon δ (period - t) = (-(polygon δ t).1, (polygon δ t).2) := by
  have hr : period - t ∈ Set.Icc 0 period := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  by_cases htδ : t ≤ δ
  · have hn := polygon_central hδ hδπ
      (show -t ∈ Set.Icc (-δ) δ from ⟨by linarith, by linarith [ht.1]⟩)
    have hp := polygon_central hδ hδπ
      (show t ∈ Set.Icc (-δ) δ from ⟨by linarith [ht.1], htδ⟩)
    rw [show period - t = -t + period by ring, polygon_periodic δ (-t), hn, hp]
    simp only [neg_div, abs_neg]
  · by_cases htD : t ≤ period - δ
    · rw [polygon_bottom hδ hδπ ⟨by linarith, htD⟩,
        polygon_bottom hδ hδπ ⟨by linarith, by linarith⟩]
      apply Prod.ext <;> dsimp
      · unfold period
        ring
    · have hn := polygon_central hδ hδπ
        (show t - period ∈ Set.Icc (-δ) δ from ⟨by linarith, by linarith [ht.2]⟩)
      have hp := polygon_central hδ hδπ
        (show period - t ∈ Set.Icc (-δ) δ from ⟨by linarith [ht.2], by linarith⟩)
      rw [hp, ← (polygon_periodic δ).sub_eq t, hn]
      apply Prod.ext <;> dsimp
      · ring
      · rw [show period - t = -(t - period) by ring, abs_neg]

lemma polygon_parity {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) (t : ℝ) :
    polygon δ (-t) = (-(polygon δ t).1, (polygon δ t).2) := by
  have hp : Function.Periodic (fun t => (polygon δ t, polygon δ (-t))) period := by
    intro t
    apply Prod.ext (polygon_periodic δ t)
    change polygon δ (-(t + period)) = polygon δ (-t)
    rw [neg_add, ← sub_eq_add_neg, (polygon_periodic δ).sub_eq]
  obtain ⟨u, hu, he⟩ := hp.exists_mem_Ico₀ period_pos t
  have h := polygon_reflection hδ hδπ ⟨hu.1,hu.2.le⟩
  rw [show period - u = -u + period by ring, polygon_periodic δ (-u)] at h
  have he1 : polygon δ t = polygon δ u := congrArg Prod.fst he
  have he2 : polygon δ (-t) = polygon δ (-u) := congrArg Prod.snd he
  rw [he2, h, he1]

end Submission.Obl.qsec_triangle_average_isotopy
