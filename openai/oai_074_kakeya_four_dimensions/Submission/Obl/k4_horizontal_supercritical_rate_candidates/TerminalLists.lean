import Submission.Obl.k4_horizontal_supercritical_rate_candidates.Grid

namespace Submission.Obl.k4_horizontal_supercritical_rate_candidates

noncomputable section

def scalarBaseGrid (σ : ℝ) : Finset (Fin 2 → ℤ) :=
  (intervalBins σ 0 1).biUnion fun a => (intervalBins σ 0 3).image fun b => ![a, b]

theorem mem_scalarBaseGrid {σ t R : ℝ} (hσ : 0 < σ) (ht : |t| ≤ 1) (hR : |R| ≤ 3) :
    ![⌊t / σ⌋, ⌊R / σ⌋] ∈ scalarBaseGrid σ := by
  apply Finset.mem_biUnion.mpr
  refine ⟨⌊t / σ⌋, mem_intervalBins hσ (by simpa using ht), Finset.mem_image.mpr ?_⟩
  exact ⟨⌊R / σ⌋, mem_intervalBins hσ (by simpa using hR), rfl⟩

/-- The scalar base grid has uniformly bounded mesh-normalized size. -/
theorem card_scalarBaseGrid {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) :
    ((scalarBaseGrid σ).card : ℝ) * σ ^ 2 ≤ 77 := by
  have hinner (a : ℤ) :
      (((intervalBins σ 0 3).image fun b => ![a, b]).card : ℝ) ≤ 6 / σ + 5 := by
    exact (Nat.cast_le.mpr Finset.card_image_le).trans
      (by simpa only [show (2 : ℝ) * 3 = 6 by norm_num] using
        card_intervalBins hσ (by norm_num : (0 : ℝ) ≤ 3) 0)
  have hcard : ((scalarBaseGrid σ).card : ℝ) ≤ (2 / σ + 5) * (6 / σ + 5) := by
    calc
      _ ≤ ∑ a ∈ intervalBins σ 0 1,
          (((intervalBins σ 0 3).image fun b => ![a, b]).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ intervalBins σ 0 1, (6 / σ + 5) := Finset.sum_le_sum (fun a _ => hinner a)
      _ = ((intervalBins σ 0 1).card : ℝ) * (6 / σ + 5) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa using card_intervalBins hσ (by norm_num : (0 : ℝ) ≤ 1) 0) (by positivity)
  have hT : (2 / σ + 5) * σ ≤ 7 := by
    have heq : (2 / σ + 5) * σ = 2 + 5 * σ := by field_simp
    rw [heq]
    linarith only [hσ₁]
  have hY : (6 / σ + 5) * σ ≤ 11 := by
    have heq : (6 / σ + 5) * σ = 6 + 5 * σ := by field_simp
    rw [heq]
    linarith only [hσ₁]
  calc
    _ ≤ ((2 / σ + 5) * (6 / σ + 5)) * σ ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = ((2 / σ + 5) * σ) * ((6 / σ + 5) * σ) := by ring
    _ ≤ 7 * 11 := mul_le_mul hT hY (by positivity) (by norm_num)
    _ = 77 := by norm_num

def terminalHiddenList {ι : Type*} (Q : Finset (Fin 2 → ℤ))
    (I : (Fin 2 → ℤ) → Finset ι) (center : (Fin 2 → ℤ) → ι → ℝ) (a B : ℝ) :
    Finset ((Fin 2 → ℤ) × ℤ) :=
  Q.biUnion fun q => (I q).biUnion fun i =>
    (intervalBins a (center q i) (B * a)).image (Prod.mk q)

theorem mem_terminalHiddenList {ι : Type*} (Q : Finset (Fin 2 → ℤ))
    (I : (Fin 2 → ℤ) → Finset ι) (center : (Fin 2 → ℤ) → ι → ℝ)
    {a B x : ℝ} (ha : 0 < a) {q : Fin 2 → ℤ} (hq : q ∈ Q)
    {i : ι} (hi : i ∈ I q) (hx : |x - center q i| ≤ B * a) :
    (q, ⌊x / a⌋) ∈ terminalHiddenList Q I center a B := by
  apply Finset.mem_biUnion.mpr
  refine ⟨q, hq, Finset.mem_biUnion.mpr ?_⟩
  refine ⟨i, hi, Finset.mem_image.mpr ?_⟩
  exact ⟨⌊x / a⌋, mem_intervalBins ha hx, rfl⟩

/-- A finite number of contacting true labels per scalar base cell gives
the actual finite terminal list required by the scalar theorem. -/
theorem card_terminalHiddenList {ι : Type*} (Q : Finset (Fin 2 → ℤ))
    (I : (Fin 2 → ℤ) → Finset ι) (center : (Fin 2 → ℤ) → ι → ℝ)
    {a B M : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hI : ∀ q ∈ Q, ((I q).card : ℝ) ≤ M) :
    ((terminalHiddenList Q I center a B).card : ℝ) ≤ (Q.card : ℝ) * M * (2 * B + 5) := by
  have hinner (q : Fin 2 → ℤ) (i : ι) :
      (((intervalBins a (center q i) (B * a)).image (Prod.mk q)).card : ℝ) ≤ 2 * B + 5 := by
    calc
      _ ≤ ((intervalBins a (center q i) (B * a)).card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ 2 * (B * a) / a + 5 := card_intervalBins ha (by positivity) _
      _ = _ := by field_simp
  have hcell (q : Fin 2 → ℤ) (hq : q ∈ Q) :
      (((I q).biUnion fun i => (intervalBins a (center q i) (B * a)).image (Prod.mk q)).card : ℝ) ≤
        M * (2 * B + 5) := by
    calc
      _ ≤ ∑ i ∈ I q, (((intervalBins a (center q i) (B * a)).image (Prod.mk q)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I q, (2 * B + 5) := Finset.sum_le_sum (fun i _ => hinner q i)
      _ = ((I q).card : ℝ) * (2 * B + 5) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hI q hq) (by positivity)
  calc
    _ ≤ ∑ q ∈ Q,
        (((I q).biUnion fun i => (intervalBins a (center q i) (B * a)).image (Prod.mk q)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, M * (2 * B + 5) := Finset.sum_le_sum hcell
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The terminal list is a genuine finite support for any incidence law
covered by the cell-wise true-label predictor bands. -/
theorem finite_terminal_support {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (code : Ω → Fin 2 → ℤ) (signal : Ω → ℝ)
    (Q : Finset (Fin 2 → ℤ)) (I : (Fin 2 → ℤ) → Finset ι)
    (center : (Fin 2 → ℤ) → ι → ℝ)
    {a B σ M Q₀ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hQ : (Q.card : ℝ) * σ ^ 2 ≤ Q₀)
    (hI : ∀ q ∈ Q, ((I q).card : ℝ) ≤ M)
    (hcover : ∀ᵐ p ∂μ, code p ∈ Q ∧
      ∃ i ∈ I (code p), |signal p - center (code p) i| ≤ B * a) :
    ∃ F : Finset ((Fin 2 → ℤ) × ℤ),
      (F.card : ℝ) * σ ^ 2 ≤ Q₀ * M * (2 * B + 5) ∧
      ∀ᵐ p ∂μ, (code p, ⌊signal p / a⌋) ∈ F := by
  refine ⟨terminalHiddenList Q I center a B, ?_, ?_⟩
  · calc
      _ ≤ ((Q.card : ℝ) * M * (2 * B + 5)) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right (card_terminalHiddenList Q I center ha hB hI) (sq_nonneg _)
      _ = ((Q.card : ℝ) * σ ^ 2) * (M * (2 * B + 5)) := by ring
      _ ≤ Q₀ * (M * (2 * B + 5)) := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = _ := by ring
  · filter_upwards [hcover] with p hp
    obtain ⟨hq, i, hi, hx⟩ := hp
    exact mem_terminalHiddenList Q I center ha hq hi hx

end

end Submission.Obl.k4_horizontal_supercritical_rate_candidates
