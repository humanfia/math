import Submission.Obl.k4_horizontal_supercritical_three_projections.RawInterface

namespace Submission.Obl.k4_horizontal_supercritical_three_projections

open Set MeasureTheory Filter

/-- A positive true packet fixes the global horizontal potential and
contact law under the unchanged original incidence measure. -/
theorem horizontal_normalization_of_valid {α : Type} [MeasurableSpace α]
    (m : HorizontalModel α) (hm : m.Valid) :
    ∀ᶠ k in atTop, m.P k = MvPolynomial.X (3 : Fin 4) ∧
      ∀ᵐ p ∂m.μ k, |m.b k p.1 4 + m.b k p.1 0| ≤ m.N k ^ (-m.e₀) := by
  let R := 2 + (m.U)⁻¹
  have hR : 1 < R := by dsimp [R]; linarith [inv_pos.mpr hm.U_pos]
  have hRU : R⁻¹ ≤ m.U := by
    apply (inv_le_iff_one_le_mul₀ (by linarith : 0 < R)).mpr
    have hUinv : m.U * (m.U)⁻¹ = 1 := mul_inv_cancel₀ hm.U_pos.ne'
    dsimp [R]
    nlinarith [hm.U_pos]
  filter_upwards [hm.prepared R hR] with k hprep
  have hdep := hprep m.U hRU le_rfl
  obtain ⟨hb, hν, hπ, hμdom, hρμ, hμsupp, hρmass, hdeg, hparams, hfit⟩ := hm.basic k
  have : IsProbabilityMeasure (m.ν k) := hν
  have hK : 0 < m.K k := by linarith [hm.K_ge k]
  have hμpos : 0 < m.μ k univ :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hK)).trans_le (hρmass.trans (hρμ _))
  obtain ⟨_, _, _, _, hblocks, hcover, _⟩ := hdep
  have hcov : m.μ k {p | ∃ i, p.1 ∈ m.B k m.U i ∧
      p.2 ∈ HorizontalModel.I (m.T k m.U) (m.j k m.U i)} = m.μ k univ := by
    apply measure_congr
    filter_upwards [hcover] with p hp
    apply propext
    exact ⟨fun _ => mem_univ _, fun _ => hp⟩
  obtain ⟨p, hp⟩ := nonempty_of_measure_ne_zero (hcov.trans_ne hμpos.ne')
  obtain ⟨i, _, _⟩ := hp
  obtain ⟨hP, hcontact, _⟩ := (hblocks i).2.2.2.2.2.2.2.2 rfl
  exact ⟨hP, hcontact⟩

/-- The original full-time law is carried by bounded contact trajectories. -/
theorem original_good_of_valid {α : Type} [MeasurableSpace α]
    (m : HorizontalModel α) (hm : m.Valid) :
    OriginalGood m.N m.K m.e₀ m.b m.μ := by
  filter_upwards [horizontal_normalization_of_valid m hm] with k hk
  obtain ⟨hP, hcontact⟩ := hk
  obtain ⟨hb, hν, hπ, hμdom, hρμ, hμsupp, hρmass, hdeg, hparams, hfit⟩ := hm.basic k
  have : IsProbabilityMeasure (m.ν k) := hν
  have hK : 0 < m.K k := by linarith [hm.K_ge k]
  have hparams' : ∀ᵐ p ∂m.μ k,
      |m.b k p.1 0| + |m.b k p.1 1| + |m.b k p.1 3| + |m.b k p.1 4| ≤ m.K k := by
    apply ae_mono hμdom
    apply Measure.ae_smul_measure
    exact Measure.quasiMeasurePreserving_fst.ae hparams
  filter_upwards [hparams', hfit, hcontact] with p hp hfit hcontact
  have h₂ : |m.b k p.1 2| ≤ m.K k := by
    have h := (hfit.1 0 (by constructor <;> norm_num)).1
    simpa [hP, HorizontalModel.x] using h
  have h₂₅ : |m.b k p.1 2 + m.b k p.1 5| ≤ m.K k := by
    have h := (hfit.1 1 (by constructor <;> norm_num)).1
    simpa [hP, HorizontalModel.x] using h
  have h₅ : |m.b k p.1 5| ≤ 2 * m.K k := by
    calc
      _ = |(m.b k p.1 2 + m.b k p.1 5) - m.b k p.1 2| := by congr 1; ring
      _ ≤ |m.b k p.1 2 + m.b k p.1 5| + |m.b k p.1 2| := abs_sub _ _
      _ ≤ _ := by linarith
  have h₀ : |m.b k p.1 0| ≤ m.K k := by
    linarith [abs_nonneg (m.b k p.1 1), abs_nonneg (m.b k p.1 3), abs_nonneg (m.b k p.1 4)]
  have h₁ : |m.b k p.1 1| ≤ m.K k := by
    linarith [abs_nonneg (m.b k p.1 0), abs_nonneg (m.b k p.1 3), abs_nonneg (m.b k p.1 4)]
  have h₃ : |m.b k p.1 3| ≤ m.K k := by
    linarith [abs_nonneg (m.b k p.1 0), abs_nonneg (m.b k p.1 1), abs_nonneg (m.b k p.1 4)]
  have h₄ : |m.b k p.1 4| ≤ m.K k := by
    linarith [abs_nonneg (m.b k p.1 0), abs_nonneg (m.b k p.1 1), abs_nonneg (m.b k p.1 3)]
  refine ⟨?_, h₀, h₃, hcontact⟩
  intro e
  fin_cases e
  · change |m.b k p.1 0| ≤ 3 * m.K k
    linarith only [h₀, hK]
  · change |m.b k p.1 1| ≤ 3 * m.K k
    linarith only [h₁, hK]
  · change |m.b k p.1 2| ≤ 3 * m.K k
    linarith only [h₂, hK]
  · change |m.b k p.1 3| ≤ 3 * m.K k
    linarith only [h₃, hK]
  · change |m.b k p.1 4| ≤ 3 * m.K k
    linarith only [h₄, hK]
  · change |m.b k p.1 5| ≤ 3 * m.K k
    linarith only [h₅, hK]

end Submission.Obl.k4_horizontal_supercritical_three_projections
