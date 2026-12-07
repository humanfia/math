import Submission.Obl.qsec_triangle_average_isotopy.Polygon
import Submission.Obl.qsec_triangle_average_isotopy.Symmetry

open LeanEval.KnotTheory.Quadrisecant

namespace Submission.Obl.qsec_triangle_average_isotopy

noncomputable def avgX (δ ε : ℝ) : ℝ → ℝ := average ε (fun t => (polygon δ t).1)
noncomputable def avgY (δ ε : ℝ) : ℝ → ℝ := average ε (fun t => (polygon δ t).2)

lemma polygon_y {δ t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (ht : t ∈ Set.Icc (-δ) (period - δ)) :
    (polygon δ t).2 = max (δ - |t|) 0 / δ := by
  by_cases htδ : t ≤ δ
  · rw [polygon_central hδ hδπ ⟨ht.1,htδ⟩]
    have ha : |t| ≤ δ := abs_le.mpr ⟨ht.1,htδ⟩
    rw [max_eq_left (sub_nonneg.mpr ha)]
    dsimp
    field_simp <;> ring
  · rw [polygon_bottom hδ hδπ ⟨le_of_not_ge htδ,ht.2⟩]
    have ht0 : 0 ≤ t := le_trans hδ.le (le_of_not_ge htδ)
    rw [abs_of_nonneg ht0, max_eq_right (by linarith)]
    simp

lemma polygon_x_pos {δ t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (ht : t ∈ Set.Ioo 0 Real.pi) : 0 < (polygon δ t).1 := by
  by_cases htδ : t ≤ δ
  · rw [polygon_central hδ hδπ ⟨by linarith [ht.1], htδ⟩]
    exact div_pos ht.1 hδ
  · rw [polygon_bottom hδ hδπ ⟨le_of_not_ge htδ, by unfold period; linarith [ht.2]⟩]
    exact div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hδπ)

lemma avgX_central {δ ε t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hε : 0 < ε) (ht : |t| + ε ≤ δ) : avgX δ ε t = t / δ := by
  have h := average_affine (t := t) (a := δ⁻¹) (b := 0) hε (f := fun u => (polygon δ u).1)
  have hu : ∀ u ∈ Set.Icc (t - ε) (t + ε), (polygon δ u).1 = δ⁻¹ * u + 0 := by
    intro u hu
    have hab := abs_le.mp (show |t| ≤ δ - ε by linarith)
    rw [polygon_central hδ hδπ ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    dsimp
    ring
  simpa only [avgX, add_zero, div_eq_mul_inv, mul_comm] using h hu

lemma avgX_bottom {δ ε t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hε : 0 < ε) (ht : t ∈ Set.Icc (δ + ε) (period - δ - ε)) :
    avgX δ ε t = (Real.pi - t) / (Real.pi - δ) := by
  have hu : ∀ u ∈ Set.Icc (t - ε) (t + ε),
      (polygon δ u).1 = -(Real.pi - δ)⁻¹ * u + Real.pi / (Real.pi - δ) := by
    intro u hu
    rw [polygon_bottom hδ hδπ ⟨by linarith [ht.1,hu.1], by linarith [ht.2,hu.2]⟩]
    dsimp
    ring
  have h := average_affine hε hu
  change avgX δ ε t = _ at h
  rw [h]
  ring

lemma avgX_deriv_zero {δ ε : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hε : 0 < ε) (hεδ : ε < δ) : deriv (avgX δ ε) 0 = δ⁻¹ := by
  rw [avgX, average_deriv (polygon_continuous hδ hδπ).fst]
  rw [polygon_central hδ hδπ (by constructor <;> linarith :
      0 + ε ∈ Set.Icc (-δ) δ),
    polygon_central hδ hδπ (by constructor <;> linarith :
      0 - ε ∈ Set.Icc (-δ) δ)]
  dsimp
  field_simp
  <;> ring

lemma avgX_deriv_bottom {δ ε t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi)
    (hε : 0 < ε) (ht : t ∈ Set.Icc (δ + ε) (period - δ - ε)) :
    deriv (avgX δ ε) t = -(Real.pi - δ)⁻¹ := by
  rw [avgX, average_deriv (polygon_continuous hδ hδπ).fst,
    polygon_bottom hδ hδπ (by constructor <;> linarith [ht.1, ht.2] :
      t + ε ∈ Set.Icc δ (period - δ)),
    polygon_bottom hδ hδπ (by constructor <;> linarith [ht.1, ht.2] :
      t - ε ∈ Set.Icc δ (period - δ))]
  dsimp
  field_simp
  <;> ring

lemma avgY_deriv_formula {δ ε t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hε : 0 < ε) (hεδ : ε < δ / 2) (ht : t ∈ Set.Icc 0 Real.pi) :
    deriv (avgY δ ε) t = (2 * ε)⁻¹ *
      (max (δ - (t + ε)) 0 / δ - max (δ - |t - ε|) 0 / δ) := by
  have hδπ' : δ < Real.pi := by linarith
  rw [avgY, average_deriv (polygon_continuous hδ hδπ').snd]
  rw [polygon_y hδ hδπ' (by constructor <;> (try dsimp [period]) <;>
      linarith [ht.1,ht.2] : t + ε ∈ Set.Icc (-δ) (period - δ)),
    polygon_y hδ hδπ' (by constructor <;> (try dsimp [period]) <;>
      linarith [ht.1,ht.2] : t - ε ∈ Set.Icc (-δ) (period - δ)),
    abs_of_pos (by linarith [ht.1] : 0 < t + ε)]
  rfl

lemma avgY_deriv_nonpos {δ ε t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hε : 0 < ε) (hεδ : ε < δ / 2) (ht : t ∈ Set.Icc 0 Real.pi) :
    deriv (avgY δ ε) t ≤ 0 := by
  rw [avgY_deriv_formula hδ hδπ hε hεδ ht]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by positivity))
  apply sub_nonpos.mpr
  apply div_le_div_of_nonneg_right _ hδ.le
  apply max_le_max_right
  have ha : |t - ε| ≤ t + ε := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
  linarith

lemma avgY_deriv_neg {δ ε t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hε : 0 < ε) (hεδ : ε < δ / 2) (ht : t ∈ Set.Ioo 0 (δ + ε)) :
    deriv (avgY δ ε) t < 0 := by
  rw [avgY_deriv_formula hδ hδπ hε hεδ ⟨ht.1.le, by linarith [ht.2]⟩]
  apply mul_neg_of_pos_of_neg (inv_pos.mpr (by positivity))
  apply sub_neg.mpr
  apply (div_lt_div_iff_of_pos_right hδ).mpr
  have ha : |t - ε| < δ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb : |t - ε| < t + ε := abs_lt.mpr ⟨by linarith [ht.1], by linarith⟩
  rw [max_eq_left (by linarith : 0 ≤ δ - |t - ε|)]
  exact max_lt_iff.mpr ⟨by linarith, by linarith⟩

lemma avgX_pos {δ ε t : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hε : 0 < ε) (hεδ : ε < δ / 2) (ht : t ∈ Set.Ioo 0 Real.pi) :
    0 < avgX δ ε t := by
  have hδπ' : δ < Real.pi := by linarith
  by_cases htε : t ≤ ε
  · rw [avgX_central hδ hδπ' hε (by rw [abs_of_pos ht.1]; linarith)]
    exact div_pos ht.1 hδ
  · by_cases htA : δ + ε ≤ t
    · rw [avgX_bottom hδ hδπ' hε ⟨htA, by unfold period; linarith [ht.2]⟩]
      exact div_pos (sub_pos.mpr ht.2) (sub_pos.mpr hδπ')
    · apply average_pos (polygon_continuous hδ hδπ').fst hε
      intro u hu
      apply polygon_x_pos hδ hδπ'
      constructor <;> linarith [hu.1,hu.2]

lemma smoothed_triangle_isotopic {δ ε : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 2)
    (hε : 0 < ε) (hεδ : ε < δ / 2) :
    Isotopic (fun t => (avgX δ ε t,avgY δ ε t)) (fun t => (Real.sin t,Real.cos t)) := by
  have hδπ' : δ < Real.pi := by linarith
  have hx : ContDiff ℝ 1 (avgX δ ε) := average_contDiff (polygon_continuous hδ hδπ').fst ε
  have hy : ContDiff ℝ 1 (avgY δ ε) := average_contDiff (polygon_continuous hδ hδπ').snd ε
  have hxp : Function.Periodic (avgX δ ε) period :=
    average_periodic (fun t => congrArg Prod.fst (polygon_periodic δ t)) ε
  have hyp : Function.Periodic (avgY δ ε) period :=
    average_periodic (fun t => congrArg Prod.snd (polygon_periodic δ t)) ε
  have hxo : ∀ t, avgX δ ε (-t) = -avgX δ ε t :=
    average_odd (fun t => congrArg Prod.fst (polygon_parity hδ hδπ' t)) ε
  have hye : ∀ t, avgY δ ε (-t) = avgY δ ε t :=
    average_even (fun t => congrArg Prod.snd (polygon_parity hδ hδπ' t)) ε
  have hxpos := fun t ht => @avgX_pos δ ε t hδ hδπ hε hεδ ht
  have hyneg := fun t ht => @avgY_deriv_neg δ ε t hδ hδπ hε hεδ ht
  have hyn := fun t (ht : t ∈ Set.Ioo 0 Real.pi) =>
    avgY_deriv_nonpos hδ hδπ hε hεδ ⟨ht.1.le,ht.2.le⟩
  have hxneg (t : ℝ) (ht : t ∈ Set.Icc (δ + ε) Real.pi) : deriv (avgX δ ε) t < 0 := by
    rw [avgX_deriv_bottom hδ hδπ' hε ⟨ht.1, by unfold period; linarith [ht.2]⟩]
    exact neg_neg_of_pos (inv_pos.mpr (sub_pos.mpr hδπ'))
  have hx0 : 0 < deriv (avgX δ ε) 0 := by
    rw [avgX_deriv_zero hδ hδπ' hε (by linarith)]
    exact inv_pos.mpr hδ
  have hxπ := hxneg Real.pi ⟨by linarith,le_rfl⟩
  have hi := half_inj_of_derivatives hx hy (by linarith : 0 < δ + ε)
    (by linarith : δ + ε < Real.pi) hyneg hyn
    (fun t ht => hxneg t ⟨ht.1.le,ht.2.le⟩)
  have hr : Regular (fun t => (avgX δ ε t,avgY δ ε t)) := by
    apply symmetric_regular hx hy hxp hyp hxo hye hxpos hi
    intro t ht he
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact hx0.ne' (congrArg Prod.fst he)
    by_cases htA : t < δ + ε
    · exact (hyneg t ⟨ht0,htA⟩).ne (congrArg Prod.snd he)
    · exact (hxneg t ⟨le_of_not_gt htA,ht.2⟩).ne (congrArg Prod.fst he)
  exact symmetric_isotopy hr hx hy hxo hye hxpos hyn hx0 hxπ

end Submission.Obl.qsec_triangle_average_isotopy
