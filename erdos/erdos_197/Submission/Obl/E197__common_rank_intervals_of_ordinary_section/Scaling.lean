import Submission.Lib.RankComponents

namespace Submission.Obl.E197__common_rank_intervals_of_ordinary_section

open Submission.Lib.RankComponents
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section

/-- Real-section properties used in the linked comparison. -/
structure SectionTests (p : RankSection) : Prop where
  comp : p.HasComplementaryWeights
  reflect : p.HasReflectionInequality
  pure_rank : ∀ c (a b : ℝ), 0 ≤ a → a < b →
    (∀ᵐ x ∂volume.restrict (Ioo a b), p c x univ = 1) → p.IsConstantRankOn c (Ioo a b)

/-- Read the real kernel at the original coordinate t*x. -/
def scaledSection (p : RankSection) (t : ℝ) : RankSection :=
  fun c ↦ (p c).comap (fun x ↦ t*x) (measurable_const.mul measurable_id)

theorem ae_scaled_interval {a b t : ℝ} (ht : 0 < t) (P : ℝ → Prop) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), P (t*x)) ↔
      ∀ᵐ y ∂volume.restrict (Ioo (t*a) (t*b)), P y := by
  have hf : QuasiMeasurePreserving (fun x : ℝ ↦ t*x) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul ht.ne'
  have hg : QuasiMeasurePreserving (fun x : ℝ ↦ t⁻¹*x) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul (inv_ne_zero ht.ne')
  simp only [ae_restrict_iff' measurableSet_Ioo]
  constructor
  · intro h
    filter_upwards [hg.ae h] with y hy hym
    have hs : ∀ z : ℝ, t⁻¹*(t*z) = z := fun z ↦ by simp [ht.ne']
    have h₁ := mul_lt_mul_of_pos_left hym.1 (inv_pos.mpr ht)
    have h₂ := mul_lt_mul_of_pos_left hym.2 (inv_pos.mpr ht)
    rw [hs] at h₁ h₂
    simpa only [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] using hy ⟨h₁,h₂⟩
  · intro h
    filter_upwards [hf.ae h] with y hy hym
    exact hy ⟨mul_lt_mul_of_pos_left hym.1 ht, mul_lt_mul_of_pos_left hym.2 ht⟩

theorem SectionTests.scale {p : RankSection} (hp : SectionTests p) {t : ℝ} (ht : 0 < t) :
    SectionTests (scaledSection p t) := by
  have hf : QuasiMeasurePreserving (fun x : ℝ ↦ t*x) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul ht.ne'
  constructor
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [hf.ae ((ae_restrict_iff' measurableSet_Ioi).mp hp.comp)] with x hx hpos
    exact hx (mul_pos ht hpos)
  · intro k r
    filter_upwards [(hf.prodMap hf).ae (hp.reflect k r)] with z hz
    dsimp only [Prod.map] at hz
    rw [show 2*(t*z.1)-t*z.2 = t*(2*z.1-z.2) by ring] at hz
    intro hx hy hlast
    exact hz (mul_pos ht hx) (mul_pos ht hy) (mul_pos ht hlast)
  · intro k a b ha hab h
    have h' := (ae_scaled_interval (a := a) (b := b) ht (fun x ↦ p k x univ = 1)).mp h
    obtain ⟨v,hv⟩ := hp.pure_rank k _ _ (mul_nonneg ht.le ha) (mul_lt_mul_of_pos_left hab ht) h'
    exact ⟨v, (ae_scaled_interval ht (fun x ↦ p k x {v}ᶜ = 0)).mpr hv⟩

theorem weight_sum_and_finite {p : RankSection} (hw : p.HasComplementaryWeights) (k : Bool) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 < x →
      p.weight k x + p.weight (!k) x = 1 ∧ p k x univ ≠ ⊤ := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hw] with x hx hpos
  have he := hx hpos
  have hfin := ENNReal.add_ne_top.mp (he.trans_ne ENNReal.one_ne_top)
  have hsum := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hfin.1 hfin.2, ENNReal.toReal_one] at hsum
  cases k
  · exact ⟨hsum, hfin.1⟩
  · exact ⟨(add_comm _ _).trans hsum, hfin.2⟩

end
end Submission.Obl.E197__common_rank_intervals_of_ordinary_section
