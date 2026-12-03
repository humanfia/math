import Submission.Lib.RankedDilation

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace Submission.Obl.E197__two_varying_layer_ranks_null

open Submission.Lib.RankedDilation

/-- A band is absent at a phase exactly when almost all its layers have zero weight there. -/
theorem ae_mem_absent_iff_weight_zero {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod H)
    (c : Bool) {I : Set ℝ} (hI : MeasurableSet I) :
    ∀ᵐ p ∂H, p ∈ absent P H c I ↔
      ∀ᵐ x ∂(expMeasure 1).restrict I, weight P H c (x, p) = 0 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let Q := Measure.map Prod.fst (layerRanks P c)
  let B := Measure.map Prod.fst (bandRanks P c I)
  let μ := (expMeasure 1).prod H
  let F := Q.rnDeriv μ
  have hF : Measurable F := Measure.measurable_rnDeriv ..
  have hle : Q ≤ μ := by
    dsimp only [Q, μ]
    rw [layerRanks, Measure.map_map measurable_fst (by fun_prop), ← hbase]
    exact Measure.map_mono Measure.restrict_le_self measurable_fst
  have : IsFiniteMeasure Q := isFiniteMeasure_of_le μ hle
  have hband (T : Set Phase) (hm : MeasurableSet T) : B T = Q (I ×ˢ T) := by
    dsimp only [B, Q]
    rw [bandRanks, layerRanks, Measure.map_map measurable_fst (by fun_prop),
      Measure.map_map measurable_fst (by fun_prop), Measure.map_apply (by fun_prop) hm,
      Measure.map_apply (by fun_prop) (hI.prod hm), Measure.restrict_apply (hm.preimage (by fun_prop)),
      Measure.restrict_apply ((hI.prod hm).preimage (by fun_prop))]
    congr 1
    ext u
    change (_ ∈ T ∧ _ ∈ I ∧ _ = c) ↔ (_ ∈ I ∧ _ ∈ T) ∧ _ = c
    tauto
  let G := fun p : Phase => ∫⁻ x in I, F (x,p) ∂expMeasure 1
  have hG : Measurable G := hF.lintegral_prod_left'
  have hB : B = H.withDensity G := by
    ext T hm
    rw [hband T hm, ← Measure.withDensity_rnDeriv_eq Q μ (Measure.absolutelyContinuous_of_le hle),
      withDensity_apply _ (hI.prod hm), withDensity_apply _ hm]
    exact setLIntegral_prod_symm _ hF.aemeasurable
  have hGder : B.rnDeriv H =ᵐ[H] G := hB ▸ Measure.rnDeriv_withDensity H hG
  have hfin := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Measure.rnDeriv_lt_top Q μ))
  filter_upwards [hGder, hfin] with p hp hpt
  change B.rnDeriv H p = 0 ↔ _
  rw [hp]
  dsimp only [G]
  rw [lintegral_eq_zero_iff (f := fun x : ℝ => F (x,p))
    (hF.comp (measurable_id.prodMk measurable_const))]
  apply eventually_congr
  filter_upwards [ae_restrict_of_ae hpt] with x hx
  change F (x,p) = 0 ↔ (F (x,p)).toReal = 0
  have htop : F (x,p) ≠ ∞ := hx.ne
  simp [ENNReal.toReal_eq_zero_iff, htop]

/-- In a regular model, absence of a colour on a phase-dependent initial
interval implies absence on the whole axis, in terms of the layer weights. -/
theorem ae_weight_zero_of_origin {m : Model} {e : Bool → ℕ → ℕ}
    (hreal : m.Realizes e)
    (hinitial : ∀ b : ℚ, 0 < b → Inherits m.law m.law m.haar (Ioo 0 (b : ℝ))) :
    ∀ᵐ p ∂m.haar, ∀ c : Bool,
      (∃ b : ℚ, 0 < b ∧ ∀ᵐ x ∂(expMeasure 1).restrict (Ioo 0 (b : ℝ)),
        weight m.law m.haar c (x,p) = 0) →
      ∀ᵐ x ∂expMeasure 1, weight m.law m.haar c (x,p) = 0 := by
  obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, _⟩ := hreal
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  apply ae_all_iff.2
  intro c
  have h0 (b : ℚ) : ∀ᵐ p ∂m.haar, 0 < b →
      (∀ᵐ x ∂(expMeasure 1).restrict (Ioo 0 (b : ℝ)), weight m.law m.haar c (x,p) = 0) →
      p ∈ absent m.law m.haar c univ := by
    by_cases hb : 0 < b
    · filter_upwards [(hinitial b hb c), ae_mem_absent_iff_weight_zero hbase c
        (measurableSet_Ioo (a := 0) (b := (b : ℝ)))] with p hp hf
      exact fun _ hz => hp.1 (hf.mpr hz)
    · exact .of_forall fun _ h => (hb h).elim
  filter_upwards [ae_all_iff.mpr h0, ae_mem_absent_iff_weight_zero hbase c
      MeasurableSet.univ] with p hp hglobal
  rintro ⟨b, hb, hnear⟩
  simpa using hglobal.mp (hp b hb hnear)

end Submission.Obl.E197__two_varying_layer_ranks_null
