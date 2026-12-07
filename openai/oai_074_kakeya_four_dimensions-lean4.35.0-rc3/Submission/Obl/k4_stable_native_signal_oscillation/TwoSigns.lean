import Mathlib
import Submission.Obl.k4_stable_native_signal_oscillation.SublevelCore

namespace Submission.Obl.k4_stable_native_signal_oscillation
open Set MeasureTheory
open scoped ENNReal

lemma two_sign_partition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G Bad : Set X) (hG : MeasurableSet G) (hBad : MeasurableSet Bad)
    (f : X → ℝ) (hf : Measurable f) (hne : ∀ p ∈ G, f p ≠ 0) :
    ∃ E : Fin 2 → Set X,
      (∀ i, MeasurableSet (E i)) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) ∧
      (∀ i, E i ⊆ G \ Bad) ∧
      μ (⋃ i, E i)ᶜ ≤ μ Gᶜ + μ Bad ∧
      ∀ i, ∀ p ∈ E i, ∀ q ∈ E i, 0 < f p * f q := by
  let U := G \ Bad
  let E : Fin 2 → Set X := ![U ∩ {p | 0 < f p}, U ∩ {p | f p < 0}]
  have hU : MeasurableSet U := hG.diff hBad
  have hE : ∀ i, MeasurableSet (E i) := by
    intro i
    fin_cases i
    · exact hU.inter (measurableSet_lt measurable_const hf)
    · exact hU.inter (measurableSet_lt hf measurable_const)
  have hsub : ∀ i, E i ⊆ U := by
    intro i
    fin_cases i <;> exact inter_subset_left
  have hUnion : (⋃ i, E i) = U := by
    apply subset_antisymm
    · exact iUnion_subset hsub
    · intro x hx
      rcases lt_or_gt_of_ne (hne x hx.1) with hxneg | hxpos
      · exact mem_iUnion.mpr ⟨1, hx, hxneg⟩
      · exact mem_iUnion.mpr ⟨0, hx, hxpos⟩
  refine ⟨E, hE, ?_, hsub, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact Set.disjoint_left.mpr (by
        intro x hx hy
        have hxpos : 0 < f x := hx.2
        have hyneg : f x < 0 := hy.2
        linarith)
    · exact Set.disjoint_left.mpr (by
        intro x hx hy
        have hypos : 0 < f x := hy.2
        have hxneg : f x < 0 := hx.2
        linarith)
    · exact False.elim (hij rfl)
  · rw [hUnion]
    have hu : Uᶜ ⊆ Gᶜ ∪ Bad := by
      intro x hx
      by_cases hxG : x ∈ G
      · right
        by_contra hb
        exact hx ⟨hxG, hb⟩
      · exact Or.inl hxG
    exact (measure_mono hu).trans (measure_union_le _ _)
  · intro i p hp q hq
    fin_cases i
    · exact mul_pos hp.2 hq.2
    · exact mul_pos_of_neg_of_neg hp.2 hq.2

lemma base_volume_floor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ρ : Measure Y)
    (base : X → Y) (hb : Measurable base) {K : ℝ} (hK : 0 < K)
    (hmap : μ.map base ≤ ENNReal.ofReal K • ρ)
    (E : Set Y) (hE : MeasurableSet E) (hae : ∀ᵐ p ∂μ, base p ∈ E) :
    ENNReal.ofReal K⁻¹ ≤ ρ E := by
  have hfull : μ (base ⁻¹' E) = 1 := by
    calc
      μ (base ⁻¹' E) = μ univ := measure_congr (by
        filter_upwards [hae] with p hp
        simp [hp])
      _ = 1 := measure_univ
  have horder : 1 ≤ ENNReal.ofReal K * ρ E := by
    have hh := hmap E
    rw [Measure.map_apply hb hE, hfull, Measure.smul_apply, smul_eq_mul] at hh
    exact hh
  calc
    ENNReal.ofReal K⁻¹ = ENNReal.ofReal K⁻¹ * 1 := by simp
    _ ≤ ENNReal.ofReal K⁻¹ * (ENNReal.ofReal K * ρ E) := mul_le_mul' le_rfl horder
    _ = ρ E := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hK.ne',
        ENNReal.ofReal_one, one_mul]

/-- A base exceptional-set budget transports to the disjoint two-sign partition. -/
lemma two_sign_partition_with_base_exception {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : Set X) (hG : MeasurableSet G) (hnull : μ Gᶜ = 0)
    (base : X → EuclideanSpace ℝ (Fin 3)) (hb : Measurable base)
    (K : ℝ) (hK : 0 < K) (A : ℕ)
    (hmap : μ.map base ≤ ENNReal.ofReal K • volume)
    (W : Set (EuclideanSpace ℝ (Fin 3))) (hW : MeasurableSet W)
    (hsmall : volume W ≤ ENNReal.ofReal ((K ^ (A + 1))⁻¹))
    (f : X → ℝ) (hf : Measurable f) (hne : ∀ p ∈ G, f p ≠ 0) :
    ∃ E : Fin 2 → Set X,
      (∀ i, MeasurableSet (E i)) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) ∧
      (∀ i, E i ⊆ G \ (base ⁻¹' W)) ∧
      μ (⋃ i, E i)ᶜ ≤ ENNReal.ofReal ((K ^ A)⁻¹) ∧
      ∀ i, ∀ p ∈ E i, ∀ q ∈ E i, 0 < f p * f q := by
  obtain ⟨E, hEm, hEd, hEsub, hmass, hsign⟩ :=
    two_sign_partition μ G (base ⁻¹' W) hG (hW.preimage hb) f hf hne
  refine ⟨E, hEm, hEd, hEsub, ?_, hsign⟩
  apply hmass.trans
  rw [hnull, zero_add]
  exact bad_base_mass μ base hb K hK A hmap W hW hsmall

end Submission.Obl.k4_stable_native_signal_oscillation
