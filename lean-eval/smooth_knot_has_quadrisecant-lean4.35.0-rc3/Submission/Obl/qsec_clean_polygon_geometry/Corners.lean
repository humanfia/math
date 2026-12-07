import Submission.Obl.qsec_clean_polygon_geometry.ArcProjection

open LeanEval.KnotTheory.Quadrisecant
open Submission.Seed.Quadrisecant
open scoped RealInnerProductSpace

namespace Submission.Obl.qsec_clean_polygon_geometry

lemma unit_sum_ne_zero {e f : Space} (he : e ≠ 0) (hf : f ≠ 0)
    (hanti : ∀ c : ℝ, 0 < c → f ≠ -(c • e)) : unit e + unit f ≠ 0 := by
  intro h
  have heq : unit f = - unit e := by
    apply add_left_cancel (a := unit e)
    simpa only [add_neg_cancel] using h
  apply hanti (‖f‖ / ‖e‖) (div_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr he))
  calc
    f = ‖f‖ • unit f := (norm_smul_unit f).symm
    _ = -((‖f‖ / ‖e‖) • e) := by rw [heq, unit, smul_neg, smul_smul]; congr 2

noncomputable def bisector (e f : Space) : Space := unit (unit e + unit f)

lemma bisector_spec {e f : Space} (he : e ≠ 0) (hf : f ≠ 0)
    (hanti : ∀ c : ℝ, 0 < c → f ≠ -(c • e)) :
    ‖bisector e f‖ = 1 ∧ 0 < ⟪bisector e f, e⟫ ∧ 0 < ⟪bisector e f, f⟫ := by
  have hne := unit_sum_ne_zero he hf hanti
  have hh := real_inner_self_pos.mpr hne
  rw [inner_add_add_self, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_unit he, norm_unit hf, real_inner_comm (unit e) (unit f)] at hh
  have h₁ : 0 < ⟪unit e + unit f, unit e⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_unit he,
      real_inner_comm (unit e) (unit f)]
    nlinarith
  have h₂ : 0 < ⟪unit e + unit f, unit f⟫ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_unit hf]
    nlinarith
  have h₃ : 0 < ⟪unit e + unit f, e⟫ := by
    have : ⟪unit e + unit f, e⟫ = ‖e‖ * ⟪unit e + unit f, unit e⟫ := by
      rw [← inner_smul_right, norm_smul_unit]
    rw [this]
    exact mul_pos (norm_pos_iff.mpr he) h₁
  have h₄ : 0 < ⟪unit e + unit f, f⟫ := by
    have : ⟪unit e + unit f, f⟫ = ‖f‖ * ⟪unit e + unit f, unit f⟫ := by
      rw [← inner_smul_right, norm_smul_unit]
    rw [this]
    exact mul_pos (norm_pos_iff.mpr hf) h₂
  refine ⟨norm_unit hne, ?_, ?_⟩ <;>
    simp only [bisector, unit, real_inner_smul_left] <;>
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) (by assumption)

lemma continuousOn_unit {S : Type*} [TopologicalSpace S] {e : S → Space} {K : Set S}
    (he : ContinuousOn e K) (he₀ : ∀ s ∈ K, e s ≠ 0) :
    ContinuousOn (fun s => unit (e s)) K :=
  (he.norm.inv₀ (fun s hs => norm_ne_zero_iff.mpr (he₀ s hs))).smul he

lemma uniform_bisector {e f : ℝ → Space}
    (he : ContinuousOn e (Set.Icc 0 1)) (hf : ContinuousOn f (Set.Icc 0 1))
    (he₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, e s ≠ 0)
    (hf₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≠ 0)
    (hanti : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c : ℝ, 0 < c → f s ≠ -(c • e s)) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ v : Space, ‖v‖ = 1 ∧ m ≤ ⟪v, e s⟫ ∧ m ≤ ⟪v, f s⟫ := by
  have hspec := fun s hs => bisector_spec (he₀ s hs) (hf₀ s hs) (hanti s hs)
  have hbs : ContinuousOn (fun s => bisector (e s) (f s)) (Set.Icc 0 1) :=
    continuousOn_unit ((continuousOn_unit he he₀).add (continuousOn_unit hf hf₀))
      (fun s hs => unit_sum_ne_zero (he₀ s hs) (hf₀ s hs) (hanti s hs))
  have hc₁ : ContinuousOn (fun s => ⟪bisector (e s) (f s), e s⟫) (Set.Icc 0 1) := hbs.inner he
  have hc₂ : ContinuousOn (fun s => ⟪bisector (e s) (f s), f s⟫) (Set.Icc 0 1) := hbs.inner hf
  have hc := continuous_min.comp_continuousOn (hc₁.prodMk hc₂)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, zero_le_one⟩) hc
  refine ⟨_, lt_min (hspec s₀ hs₀).2.1 (hspec s₀ hs₀).2.2, fun s hs =>
    ⟨bisector (e s) (f s), (hspec s hs).1, ?_, ?_⟩⟩
  · exact (hmin hs).trans (min_le_left _ _)
  · exact (hmin hs).trans (min_le_right _ _)

lemma uniform_corner_directions {r : ℝ → Space} (hr : IsSmoothKnot r) (C : Control r)
    {δ : ℝ} (hδ : 0 < δ) (hδlam : δ < C.lam / 2)
    (hδsep : 4 * C.M * δ < C.κ * C.lam)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * δ ≤ b s - a s ∧ b s - a s < period)
    (hclean : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ m ∈ Set.Icc (a s + δ) (b s - δ),
      r m ∉ openSegment ℝ (r (a s)) (r (b s))) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∃ v : Space, ‖v‖ = 1 ∧ m ≤ ⟪v, r (a s + δ) - r (a s)⟫ ∧
        m ≤ ⟪v, r (a s) - r (b s)⟫) ∧
      (∃ v : Space, ‖v‖ = 1 ∧ m ≤ ⟪v, r (b s) - r (b s - δ)⟫ ∧
        m ≤ ⟪v, r (a s) - r (b s)⟫) := by
  have hrc := Knot.continuous hr
  have hn₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, r (a s + δ) - r (a s) ≠ 0 := by
    intro s hs
    exact sub_ne_zero.mpr (Knot.apply_ne_of_lt hr (by linarith : a s < a s + δ)
      (by linarith [(hw s hs).1, (hw s hs).2] : a s + δ < a s + period)).symm
  have hn₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, r (b s) - r (b s - δ) ≠ 0 := by
    intro s hs
    exact sub_ne_zero.mpr (Knot.apply_ne_of_lt hr (by linarith : b s - δ < b s)
      (by linarith [(hw s hs).1, (hw s hs).2] : b s < b s - δ + period)).symm
  have hn₃ : ∀ s ∈ Set.Icc (0 : ℝ) 1, r (a s) - r (b s) ≠ 0 := by
    intro s hs
    exact sub_ne_zero.mpr (Knot.apply_ne_of_lt hr
      (by linarith [(hw s hs).1] : a s < b s) (by linarith [(hw s hs).2] : b s < a s + period))
  have havoid := fun s hs => short_endpoints_avoid hr C hδ hδlam hδsep (hw s hs).1 (hw s hs).2
  obtain ⟨m₀, hm₀, hv₀⟩ := uniform_bisector
    (((hrc.comp (ha.add_const δ)).sub (hrc.comp ha)).continuousOn)
    (((hrc.comp ha).sub (hrc.comp hb)).continuousOn) hn₀ hn₃ (by
      intro s hs c hc heq
      apply no_positive_ray (havoid s hs).1 (hclean s hs (a s + δ) ⟨le_rfl, by linarith [(hw s hs).1]⟩) hc
      change r (a s) - r (b s) = -(c • (r (a s + δ) - r (a s))) at heq
      calc
        r (b s) - r (a s) = -(r (a s) - r (b s)) := by abel
        _ = c • (r (a s + δ) - r (a s)) := by rw [heq, neg_neg])
  obtain ⟨m₂, hm₂, hv₂⟩ := uniform_bisector
    (((hrc.comp hb).sub (hrc.comp (hb.sub continuous_const))).continuousOn)
    (((hrc.comp ha).sub (hrc.comp hb)).continuousOn) hn₂ hn₃ (by
      intro s hs c hc heq
      have hav : r (a s) ∉ segment ℝ (r (b s)) (r (b s - δ)) := by
        simpa only [segment_symm] using (havoid s hs).2
      have hcl : r (b s - δ) ∉ openSegment ℝ (r (b s)) (r (a s)) := by
        rw [openSegment_symm]
        exact hclean s hs (b s - δ) ⟨by linarith [(hw s hs).1], le_rfl⟩
      apply no_positive_ray hav hcl hc
      change r (a s) - r (b s) = -(c • (r (b s) - r (b s - δ))) at heq
      simpa only [smul_sub, neg_sub] using heq)
  refine ⟨min m₀ m₂, lt_min hm₀ hm₂, fun s hs => ?_⟩
  obtain ⟨v₀, hn₀, h₀, h₃⟩ := hv₀ s hs
  obtain ⟨v₂, hn₂, h₂, h₃'⟩ := hv₂ s hs
  exact ⟨⟨v₀, hn₀, (min_le_left _ _).trans h₀, (min_le_left _ _).trans h₃⟩,
    ⟨v₂, hn₂, (min_le_right _ _).trans h₂, (min_le_right _ _).trans h₃'⟩⟩

end Submission.Obl.qsec_clean_polygon_geometry
