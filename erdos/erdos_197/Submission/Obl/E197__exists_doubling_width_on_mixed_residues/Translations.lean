import Submission.Obl.E197__exists_doubling_width_on_mixed_residues.Width

namespace Submission.Obl.E197__exists_doubling_width_on_mixed_residues

open Set MeasureTheory Filter
open scoped Topology ENNReal symmDiff

private theorem small_dyadic : Tendsto (fun k : ℤ ↦ (2 : ℝ)^k) atBot (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ .of_forall fun k ↦ ha.trans (by positivity), ?_⟩
  intro ε hε
  obtain ⟨n, hn, -⟩ := exists_mem_Ico_zpow hε (by norm_num : (1:ℝ) < 2)
  refine eventually_atBot.mpr ⟨n - 1, fun k hk ↦ lt_of_lt_of_le ?_ hn⟩
  exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mpr (by omega)

section

variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]

private def translate (u : ℝ →+ K) (t : ℝ) : C(K,K) := ⟨fun p ↦ p + u t, continuous_add_const _⟩

private theorem continuous_translate {u : ℝ →+ K} (hu : Continuous u) :
    Continuous (translate u) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.add (hu.comp continuous_fst))

variable [MeasurableSpace K] [BorelSpace K] [R1Space K]
  {ν : Measure K} [IsFiniteMeasure ν] [ν.InnerRegularCompactLTTop]

/-- Any failure of translation invariance on a real flow can be detected at a dyadic time. -/
private theorem exists_dyadic_not_period {u : ℝ →+ K} (hu : Continuous u)
    (hpres : ∀ t, MeasurePreserving (translate u t) ν ν) {E : Set K} (hE : MeasurableSet E)
    (hnon : ∃ t, ¬ (translate u t) ⁻¹' E =ᵐ[ν] E) :
    ∃ k : ℤ, ¬ (translate u ((2:ℝ)^k)) ⁻¹' E =ᵐ[ν] E := by
  let H : AddSubgroup ℝ :=
    { carrier := {t | (translate u t) ⁻¹' E =ᵐ[ν] E}
      zero_mem' := by simp [translate]
      add_mem' := by
        intro a b ha hb
        filter_upwards [ha, (hpres a).quasiMeasurePreserving.ae hb] with p h₁ h₂
        change (p + u a ∈ E) ↔ (p ∈ E) at h₁
        change (p + u a + u b ∈ E) ↔ (p + u a ∈ E) at h₂
        simpa only [translate, ContinuousMap.coe_mk, mem_preimage, map_add, add_assoc] using
          h₂.trans h₁
      neg_mem' := by
        intro a ha
        filter_upwards [(hpres (-a)).quasiMeasurePreserving.ae ha] with p hp
        change (p + u (-a) + u a ∈ E) ↔ (p + u (-a) ∈ E) at hp
        simpa [translate] using hp.symm }
  have hclosed : IsClosed (H : Set ℝ) :=
    isClosed_setOfPred_preimage_ae_eq (continuous_translate hu) hpres E hE.nullMeasurableSet
      (measure_ne_top _ _)
  by_contra! hall
  have hdense : Dense (H : Set ℝ) := H.dense_of_not_isolated_zero (by
    intro ε hε
    obtain ⟨k, hk⟩ := (small_dyadic.eventually_lt_const hε).exists
    exact ⟨(2:ℝ)^k, hall k, by positivity, hk⟩)
  obtain ⟨t, ht⟩ := hnon
  exact ht (hclosed.closure_eq ▸ (hdense t) : t ∈ (H : Set ℝ))

/-- The mass of the symmetric difference between the colour set and its translate. -/
noncomputable def dyadicChange (ν : Measure K) (u : ℝ →+ K) (E : Set K) (k : ℤ) : ℝ :=
  (ν (((fun p ↦ p + u ((2 : ℝ)^k)) ⁻¹' E) ∆ E)).toReal

/-- Numerical tests for one fibre. They can be taken through Fubini before choosing the
residue and layer because they have only countably many indices. -/
theorem dyadicChange_tests (u : ℝ →+ K) (hu : Continuous u)
    (htrans : ∀ t : ℝ, MeasurePreserving (fun p ↦ p + u t) ν ν)
    {E F : Set K} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hmoves : ∃ t : ℝ, ¬ (fun p ↦ p + u t) ⁻¹' E =ᵐ[ν] E)
    (hflip : ∃ a : K, MeasurePreserving (fun p ↦ p + p + a) ν ν ∧
      (fun p ↦ p + p + a) ⁻¹' F =ᵐ[ν] Eᶜ) :
    BddAbove (range (dyadicChange ν u E)) ∧ Tendsto (dyadicChange ν u E) atBot (𝓝 0) ∧
    (∃ k, 0 < dyadicChange ν u E k) ∧
    ∀ k, dyadicChange ν u F (k + 1) = dyadicChange ν u E k := by
  refine ⟨⟨(ν univ).toReal, forall_mem_range.mpr fun k ↦
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))⟩, ?_, ?_, ?_⟩
  · have h := tendsto_measure_symmDiff_preimage_nhds_zero
      ((continuous_translate hu).continuousAt.tendsto.comp small_dyadic)
      (.of_forall fun k : ℤ ↦ htrans ((2:ℝ)^k)) (htrans 0) hE.nullMeasurableSet
      (measure_ne_top _ _)
    unfold dyadicChange
    simpa [translate, Function.comp_def] using
      (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).comp h
  · obtain ⟨k,hk⟩ := exists_dyadic_not_period hu htrans hE hmoves
    exact ⟨k, ENNReal.toReal_pos (hk ∘ measure_symmDiff_eq_zero_iff.mp) (measure_ne_top _ _)⟩
  · obtain ⟨a, hpres, hcompl⟩ := hflip
    intro k
    let T (p : K) := p + p + a
    let moved (A : Set K) (l : ℤ) := ((translate u ((2:ℝ)^l)) ⁻¹' A) ∆ A
    have hmoved : MeasurableSet (moved F (k + 1)) :=
      ((translate u _).continuous.measurable hF).symmDiff hF
    have hinv : T ⁻¹' moved F (k + 1) =ᵐ[ν] moved E k := by
      filter_upwards [hcompl, (htrans ((2:ℝ)^k)).quasiMeasurePreserving.ae hcompl] with p h₁ h₂
      have commutes : T (p + u ((2:ℝ)^k)) = T p + u ((2:ℝ)^(k+1)) := by
        rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0), mul_two, map_add]
        dsimp [T]
        abel
      change (T p ∈ F) ↔ (p ∉ E) at h₁
      change (T (p + u ((2:ℝ)^k)) ∈ F) ↔ (p + u ((2:ℝ)^k) ∉ E) at h₂
      rw [commutes] at h₂
      simp only [mem_preimage, moved, mem_symmDiff, translate, ContinuousMap.coe_mk, h₁, h₂]
      tauto
    exact congrArg ENNReal.toReal
      ((hpres.measure_preimage hmoved.nullMeasurableSet).symm.trans (measure_congr hinv))

end
end Submission.Obl.E197__exists_doubling_width_on_mixed_residues
