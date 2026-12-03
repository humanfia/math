import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.StripRegions
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Wedge
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TimeTrace

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter MeasureTheory Set
open scoped Topology

/-- The analytic local regions hold under the frozen hypotheses of o128. -/
theorem localRegions_holds {γ β m L : ℝ} {c : Fin 4 → ℝ} {W : Set (ℝ × ℝ)} {K : NNReal}
    {a : Fin 4 → (ℝ × ℝ) → ℝ} {D Φ : (ℝ × ℝ) → ℝ} {b S : ℝ → ℝ} {M : ℝ}
    (hL : L = 1 + m) (hc : c = ![0, 1, m, L]) (hW : W = {q | q.2 ∈ Ioo (0:ℝ) 1})
    (hm : 0 < m) (hΦ : LipschitzWith K Φ) (hb : LipschitzWith K b) (hS : LipschitzWith K S)
    (ha : ∀ j, Measurable (a j)) (hD : Measurable D)
    (hM : ∀ q, (∀ j, 0 ≤ a j q ∧ a j q ≤ 1) ∧ 0 ≤ D q ∧ D q ≤ M)
    (hweak : ∀ φ : (ℝ × ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      (∫ q, Φ q * (fderiv ℝ φ q) (1, 0)) = -(∫ q, (∑ j, a j q) * φ q))
    (hb_range : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ b u ∧ b u + L * u ≤ L)
    (hobst : ∀ q ∈ W, 0 ≤ q.1 → q.1 + L * q.2 ≤ L →
      2 * q.1 + (1 - γ) * m * q.2 + 2 * S q.2 - β * q.2 ≤ Φ q)
    (hcontact : ∀ u ∈ Ioo (0:ℝ) 1, Φ (b u, u) = 2 * b u + (1 - γ) * m * u + 2 * S u - β * u)
    (hwedge : ∀ l : ℝ, 0 < l → l < min 1 m → ∀ u ∈ Ioo (0:ℝ) 1, ∃ e : ℝ, 0 < e ∧ e < u ∧
      ∀ᵐ h ∂volume.restrict (Ioo (0:ℝ) e), γ * l * h ≤ ∫ i in Icc (b u) (b u + l * h), a 0 (i, u - h)) :
    LocalRegions γ L c a D b S := by
  have hcap : ∀ q j, 0 ≤ a j q ∧ a j q ≤ 1 := fun q j => (hM q).1 j
  have hab : ∀ j q, |a j q| ≤ 1 := fun j q =>
    abs_le.mpr ⟨by linarith [(hcap q j).1], (hcap q j).2⟩
  have hc0 : c 0 = 0 := by rw [hc]; rfl
  set H : ℝ → ℝ := fun t => (1 - γ) * m * t + 2 * S t - β * t with hH
  have hb0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ b t := fun t ht => (hb_range t ht).1
  have hbL : ∀ t ∈ Ioo (0:ℝ) 1, b t + L * t ≤ L := fun t ht => (hb_range t ht).2
  have hobst' : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, 0 ≤ y → y + L * t ≤ L → 2 * y + H t ≤ Φ (y, t) := by
    intro t ht y hy hyL
    have := hobst (y, t) (by rw [hW]; exact ht) hy hyL
    simp only [hH]
    linarith
  have hcontact' : ∀ t ∈ Ioo (0:ℝ) 1, Φ (b t, t) = 2 * b t + H t := by
    intro t ht
    rw [hcontact t ht]
    simp only [hH]
    ring
  -- the weak horizontal identity on almost every horizontal slice
  have hgloc : LocallyIntegrable (fun q : ℝ × ℝ => ∑ j, a j q) (volume : Measure (ℝ × ℝ)) := by
    apply (locallyIntegrable_const (4:ℝ)).mono
      (Finset.measurable_sum _ (fun j _ => ha j)).aestronglyMeasurable
    refine Eventually.of_forall fun q => ?_
    have h0 : 0 ≤ ∑ j, a j q := Finset.sum_nonneg (fun j _ => (hcap q j).1)
    have h4 : ∑ j, a j q ≤ 4 := by
      calc ∑ j, a j q ≤ ∑ _j : Fin 4, (1:ℝ) := Finset.sum_le_sum (fun j _ => (hcap q j).2)
        _ = 4 := by norm_num
    simp only [Real.norm_eq_abs, abs_of_nonneg h0]
    norm_num
    exact h4
  have hWopen : IsOpen W := by rw [hW]; exact isOpen_Ioo.preimage continuous_snd
  have hslices := ae_slice_deriv hΦ hgloc hWopen hweak
  rw [hW] at hslices
  have hdiff : ∀ᵐ u ∂(volume : Measure ℝ), DifferentiableAt ℝ b u := hb.ae_differentiableAt
  have htime := ae_deriv_hasTimeMeanTrace hS
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hdiff,
    ae_restrict_of_ae htime] with u hu hdu htu
  intro A d htr hp0 hpL
  have hdu' : HasDerivAt b (-(-deriv b u)) u := by
    rw [neg_neg]; exact hdu.hasDerivAt
  have htrA : ∀ k j, c j ≠ -deriv b u → HalfTrace (a j) (b u) u (-deriv b u) (A k j) k :=
    fun k j hj => (htr k).2 j hj
  have hW' := wedge_conclusions (γ := γ) (p := -deriv b u) (A := A) hL hm hc0 hu
    (hb0 u hu) (hbL u hu) ha hab hS htu htrA (fun l hl hlm => hwedge l hl hlm u hu)
  refine ⟨?_, ?_, ?_, hW'.2⟩
  · intro k
    exact halfTrace_nonneg hD (fun x => ⟨(hM x).2.1, (hM x).2.2⟩) (htr k).1
  · intro hp
    exact ⟨hW'.1 hp, minus_regions hΦ ha hcap hS c hslices hb0 hbL hobst' hcontact' hu hdu' hp
      hpL htu (A 0) (htrA 0)⟩
  · intro hpL'
    exact plus_regions hΦ ha hcap hS c hslices hb0 hbL hobst' hcontact' hu hdu' hp0 hpL' htu
      (A 1) (htrA 1)

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
