import Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces.Defs

/-!
# From the frozen order-zero bounds to product-test bounds in straightened coordinates

Written by session x0380 (o104 branch x0380) for o126.
-/

noncomputable section

namespace Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

/-- A point where a sum of products does not vanish lies in the product of the supports. -/
private lemma xfer_mem_of_ne_zero {n : ℕ} {χ Θ : Fin n → ℝ → ℝ} {t₁ t₂ τ₁ τ₂ : ℝ}
    (hχs : ∀ k, tsupport (χ k) ⊆ Icc t₁ t₂) (hΘs : ∀ k, tsupport (Θ k) ⊆ Icc τ₁ τ₂)
    {x y : ℝ} (h : ∑ k, χ k x * Θ k y ≠ 0) : x ∈ Icc t₁ t₂ ∧ y ∈ Icc τ₁ τ₂ := by
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hk
  exact ⟨hχs k (subset_tsupport _ h1), hΘs k (subset_tsupport _ h2)⟩

/-- Directional derivative of `q ↦ ∑ χ_k (a q) Θ_k (b q)` along a direction `v` in which `a`
is constant and `b` increases at unit speed. -/
private lemma xfer_fderiv_apply {n : ℕ} {χ Θ : Fin n → ℝ → ℝ} (hχ : ∀ k, ContDiff ℝ 1 (χ k))
    (hΘ : ∀ k, ContDiff ℝ 1 (Θ k)) {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (v : ℝ × ℝ) (hav : ∀ q (s : ℝ), a (q + s • v) = a q)
    (hbv : ∀ q (s : ℝ), b (q + s • v) = b q + s) (q : ℝ × ℝ) :
    fderiv ℝ (fun q => ∑ k, χ k (a q) * Θ k (b q)) q v =
      ∑ k, χ k (a q) * deriv (Θ k) (b q) := by
  set φ : ℝ × ℝ → ℝ := fun q => ∑ k, χ k (a q) * Θ k (b q) with hφdef
  have hφ : ContDiff ℝ 1 φ :=
    ContDiff.sum fun k _ => ((hχ k).comp ha).mul ((hΘ k).comp hb)
  have h1 : HasDerivAt (φ ∘ fun s : ℝ => q + s • v) (fderiv ℝ φ q v) 0 := by
    apply HasFDerivAt.comp_hasDerivAt_of_eq
    · exact (hφ.differentiable one_ne_zero q).hasFDerivAt
    · simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
    · simp
  have h2 : HasDerivAt (φ ∘ fun s : ℝ => q + s • v) (∑ k, χ k (a q) * deriv (Θ k) (b q)) 0 := by
    have : (φ ∘ fun s : ℝ => q + s • v) = fun s => ∑ k, χ k (a q) * Θ k (b q + s) := by
      funext s
      simp only [Function.comp, hφdef, hav, hbv]
    rw [this]
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.const_mul _ ?_
    refine HasDerivAt.comp_const_add (b q) 0 ?_
    rw [add_zero]
    exact ((hΘ k).differentiable one_ne_zero (b q)).hasDerivAt
  exact h1.unique h2

/-- The shear `(t, τ) ↦ (t - c τ, τ)` preserves Lebesgue measure. -/
private lemma xfer_shear_measurePreserving (c : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => (p.1 - c * p.2, p.2)) volume volume := by
  have hT : MeasurePreserving (fun p : ℝ × ℝ => (id p.1, (fun τ t => t - c * τ) p.1 p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (by fun_prop)
      (ae_of_all _ fun τ => (measurePreserving_sub_right volume (c * τ)).map_eq)
  exact (Measure.measurePreserving_swap.comp hT).comp Measure.measurePreserving_swap

/-- Direction `(-c, 1)`: straighten by `(t, τ) ↦ (t - c τ, τ)`. -/
theorem rectBound_char {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ q, |f q| ≤ C)
    {c : ℝ}
    (hBV : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ {q | q.2 ∈ Ioo (0:ℝ) 1} → ∃ M : ℝ,
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q, |φ q| ≤ 1) →
        |∫ q, f q * (fderiv ℝ φ q) (-c, 1)| ≤ M)
    {t₁ t₂ τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : τ₂ < 1) :
    ∃ M, RectBound (fun p => f (p.1 - c * p.2, p.2)) t₁ t₂ τ₁ τ₂ M := by
  set A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - c * p.2, p.2) with hA
  have hAc : Continuous A := by fun_prop
  set Q := A '' (Icc t₁ t₂ ×ˢ Icc τ₁ τ₂) with hQ
  have hQc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image hAc
  have hQs : Q ⊆ {q | q.2 ∈ Ioo (0:ℝ) 1} := by
    rintro _ ⟨p, ⟨-, hp2⟩, rfl⟩
    exact ⟨hτ₁.trans_le hp2.1, hp2.2.trans_lt hτ₂⟩
  obtain ⟨M, hM⟩ := hBV Q hQc hQs
  refine ⟨M, ?_⟩
  intro n χ Θ hχ hΘ hχs hΘs hb
  set φ : ℝ × ℝ → ℝ := fun q => ∑ k, χ k (q.1 + c * q.2) * Θ k q.2 with hφ
  have hφc : ContDiff ℝ 1 φ := ContDiff.sum fun k _ =>
    ((hχ k).comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))).mul
      ((hΘ k).comp contDiff_snd)
  have hφs : tsupport φ ⊆ Q := by
    refine closure_minimal (fun q hq => ?_) hQc.isClosed
    obtain ⟨h1, h2⟩ := xfer_mem_of_ne_zero hχs hΘs hq
    refine ⟨(q.1 + c * q.2, q.2), ⟨h1, h2⟩, ?_⟩
    simp [A]
  have hφb : ∀ q, |φ q| ≤ 1 := fun q => hb _ _
  have key := hM φ hφc hφs hφb
  have hder : ∀ q, fderiv ℝ φ q (-c, 1) = ∑ k, χ k (q.1 + c * q.2) * deriv (Θ k) q.2 :=
    xfer_fderiv_apply hχ hΘ (a := fun q => q.1 + c * q.2) (b := fun q => q.2)
      (contDiff_fst.add (contDiff_const.mul contDiff_snd)) contDiff_snd (-c, 1)
      (fun q s => by simp; ring) (fun q s => by simp)
  have hAm : MeasurePreserving A volume volume := xfer_shear_measurePreserving c
  have hgm : Measurable (fun q : ℝ × ℝ => f q * ∑ k, χ k (q.1 + c * q.2) * deriv (Θ k) q.2) :=
    hf.mul (Finset.measurable_sum _ fun k _ =>
      (((hχ k).continuous.measurable).comp (by fun_prop)).mul
        ((measurable_deriv _).comp measurable_snd))
  have hcv := integral_map hAm.measurable.aemeasurable
    (hAm.map_eq ▸ hgm.aestronglyMeasurable :
      AEStronglyMeasurable (fun q : ℝ × ℝ => f q * ∑ k, χ k (q.1 + c * q.2) * deriv (Θ k) q.2)
        (Measure.map A volume))
  rw [hAm.map_eq] at hcv
  calc |∫ p : ℝ × ℝ, f (p.1 - c * p.2, p.2) * ∑ k, χ k p.1 * deriv (Θ k) p.2|
      = |∫ q, f q * fderiv ℝ φ q (-c, 1)| := by
        congr 1
        simp_rw [hder, hcv, A]
        simp
    _ ≤ M := key

/-- Direction `(1, 0)`: straighten by swapping the coordinates. -/
theorem rectBound_horiz {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ q, |f q| ≤ C)
    (hBV : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ {q | q.2 ∈ Ioo (0:ℝ) 1} → ∃ M : ℝ,
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ Q → (∀ q, |φ q| ≤ 1) →
        |∫ q, f q * (fderiv ℝ φ q) (1, 0)| ≤ M)
    {t₁ t₂ τ₁ τ₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : t₂ < 1) :
    ∃ M, RectBound (fun p => f (p.2, p.1)) t₁ t₂ τ₁ τ₂ M := by
  set Q := Icc τ₁ τ₂ ×ˢ Icc t₁ t₂ with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQs : Q ⊆ {q | q.2 ∈ Ioo (0:ℝ) 1} := by
    rintro q ⟨-, hq2⟩
    exact ⟨ht₁.trans_le hq2.1, hq2.2.trans_lt ht₂⟩
  obtain ⟨M, hM⟩ := hBV Q hQc hQs
  refine ⟨M, ?_⟩
  intro n χ Θ hχ hΘ hχs hΘs hb
  set φ : ℝ × ℝ → ℝ := fun q => ∑ k, χ k q.2 * Θ k q.1 with hφ
  have hφc : ContDiff ℝ 1 φ := ContDiff.sum fun k _ =>
    ((hχ k).comp contDiff_snd).mul ((hΘ k).comp contDiff_fst)
  have hφs : tsupport φ ⊆ Q := by
    refine closure_minimal (fun q hq => ?_) hQc.isClosed
    obtain ⟨h1, h2⟩ := xfer_mem_of_ne_zero hχs hΘs hq
    exact ⟨h2, h1⟩
  have hφb : ∀ q, |φ q| ≤ 1 := fun q => hb _ _
  have key := hM φ hφc hφs hφb
  have hder : ∀ q, fderiv ℝ φ q (1, 0) = ∑ k, χ k q.2 * deriv (Θ k) q.1 :=
    xfer_fderiv_apply hχ hΘ (a := fun q => q.2) (b := fun q => q.1) contDiff_snd contDiff_fst
      (1, 0) (fun q s => by simp) (fun q s => by simp)
  calc |∫ p : ℝ × ℝ, f (p.2, p.1) * ∑ k, χ k p.1 * deriv (Θ k) p.2|
      = |∫ q, f q * fderiv ℝ φ q (1, 0)| := by
        congr 1
        simp_rw [hder]
        exact integral_prod_swap (fun q : ℝ × ℝ => f q * ∑ k, χ k q.2 * deriv (Θ k) q.1)
    _ ≤ M := key

end Submission.Obl.br3_directional_bv_transverse_curve_traces.Traces
