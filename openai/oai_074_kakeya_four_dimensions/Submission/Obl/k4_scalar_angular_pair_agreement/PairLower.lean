import Submission.Obl.k4_scalar_angular_pair_agreement.AllPairs
import Submission.Obl.k4_scalar_angular_pair_agreement.Dyadic
import Submission.Obl.k4_scalar_terminal_chart_packet_extraction.TrueSystem

namespace Submission.Obl.k4_scalar_angular_pair_agreement

open Set MeasureTheory
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split

/-- The original dyadic two-time law has at least the square of the selected original
one-time mass. This includes block identification and finiteness of the input mass. -/
theorem dyadic_original_pair_lower
    (W n T T₁ : ℕ) (ω : Fin W → ℝ) (ν : Fin W → Measure (ℕ × (Fin 5 → ℝ)))
    (γ : Fin n → Fin W) (j : Fin n → Fin (2 ^ T))
    (C : Fin n → Set ((ℕ × (Fin 5 → ℝ)) × ℝ))
    (hT : T₁ ≤ T) (hω0 : ∀ w, 0 ≤ ω w) (hω1 : ∑ w, ω w = 1)
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hC : ∀ i, MeasurableSet (C i))
    (hCsub : ∀ i, C i ⊆ univ ×ˢ I T (j i)) :
    (∑ w : Fin W, ENNReal.ofReal (ω w) *
      ((ν w).prod volume) {q | ∃ i, γ i = w ∧ q ∈ C i}) ^ 2 ≤
    ∑ w : Fin W, ∑ b : Fin (2 ^ T₁), ENNReal.ofReal (ω w) * ENNReal.ofReal ((2 : ℝ) ^ T₁) *
      ((ν w).prod (volume.prod volume))
        {z | z.2.1 ∈ I T₁ b ∧ z.2.2 ∈ I T₁ b ∧ ∃ i i', γ i = w ∧ γ i' = w ∧
          I T (j i) ⊆ I T₁ b ∧ I T (j i') ⊆ I T₁ b ∧ (z.1, z.2.1) ∈ C i ∧
          (z.1, z.2.2) ∈ C i'} := by
  classical
  let : ∀ w, IsProbabilityMeasure (ν w) := hν
  let U : Fin W → Set ((ℕ × (Fin 5 → ℝ)) × ℝ) := fun w => {q | ∃ i, γ i = w ∧ q ∈ C i}
  let D : Fin W → Fin (2 ^ T₁) → Set ((ℕ × (Fin 5 → ℝ)) × ℝ) := fun w b =>
    ⋃ i ∈ Finset.univ.filter (fun i => γ i = w ∧ I T (j i) ⊆ I T₁ b), C i
  have hD : ∀ w b, MeasurableSet (D w b) := fun w b =>
    Finset.measurableSet_biUnion _ (fun i _ => hC i)
  have hweights : ∑ w : Fin W, ENNReal.ofReal (ω w) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => hω0 w), hω1]
    norm_num
  have hUunit (w : Fin W) : U w ⊆ univ ×ˢ Icc (0 : ℝ) 1 := by
    rintro q ⟨i, _, hq⟩
    refine ⟨trivial, ?_⟩
    have hunit : I T (j i) ⊆ Icc (0 : ℝ) 1 := by
      simpa only [I, Submission.Obl.k4_scalar_terminal_chart_packet_extraction.block] using
        Submission.Obl.k4_scalar_terminal_chart_packet_extraction.block_subset_unit T (j i)
    exact hunit (hCsub i hq).2
  have hUle (w : Fin W) : ((ν w).prod volume) (U w) ≤ 1 := by
    calc
      _ ≤ ((ν w).prod volume) (univ ×ˢ Icc (0 : ℝ) 1) := measure_mono (hUunit w)
      _ = 1 := by rw [Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc]; norm_num
  have hfinite : (∑ w : Fin W, ENNReal.ofReal (ω w) * ((ν w).prod volume) (U w)) ≠ ⊤ := by
    have hle : (∑ w : Fin W, ENNReal.ofReal (ω w) * ((ν w).prod volume) (U w)) ≤ 1 := by
      calc
        _ ≤ ∑ w : Fin W, ENNReal.ofReal (ω w) * 1 := by
          apply Finset.sum_le_sum
          intro w _
          gcongr
          exact hUle w
        _ = 1 := by simpa only [mul_one] using hweights
    exact ne_top_of_le_ne_top (by simp) hle
  have hunion (w : Fin W) : (⋃ b : Fin (2 ^ T₁), D w b) = U w := by
    ext q
    simp only [D, U, mem_iUnion, mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, i, ⟨hγ, _⟩, hq⟩
      exact ⟨i, hγ, hq⟩
    · rintro ⟨i, hγ, hq⟩
      obtain ⟨b, hb⟩ := exists_coarse hT (j i)
      exact ⟨b, i, ⟨hγ, hb⟩, hq⟩
  have hmass : (∑ w : Fin W, ENNReal.ofReal (ω w) * ((ν w).prod volume) (U w)) ≤
      ∑ w : Fin W, ∑ b : Fin (2 ^ T₁), ENNReal.ofReal (ω w) * ((ν w).prod volume) (D w b) := by
    apply Finset.sum_le_sum
    intro w _
    rw [← Finset.mul_sum]
    gcongr
    rw [← hunion w]
    simpa only [tsum_fintype] using (measure_iUnion_le (μ := (ν w).prod volume)
      (fun b : Fin (2 ^ T₁) => D w b))
  have hkernel := all_pairs_lower (X := ℕ × (Fin 5 → ℝ)) (by positivity : 0 < 2 ^ T₁)
    (fun w => ENNReal.ofReal (ω w)) hweights ν D hD hfinite hmass
  have hsets (w : Fin W) (b : Fin (2 ^ T₁)) : pairSet (D w b) (D w b) =
      {z | z.2.1 ∈ I T₁ b ∧ z.2.2 ∈ I T₁ b ∧ ∃ i i', γ i = w ∧ γ i' = w ∧
        I T (j i) ⊆ I T₁ b ∧ I T (j i') ⊆ I T₁ b ∧ (z.1, z.2.1) ∈ C i ∧
        (z.1, z.2.2) ∈ C i'} := by
    ext z
    change ((z.1, z.2.1) ∈ D w b ∧ (z.1, z.2.2) ∈ D w b) ↔ _
    constructor
    · rintro ⟨hs, ht⟩
      simp only [D, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
      obtain ⟨i, ⟨hγ, hsub⟩, hzi⟩ := hs
      obtain ⟨i', ⟨hγ', hsub'⟩, hzi'⟩ := ht
      exact ⟨hsub (hCsub i hzi).2, hsub' (hCsub i' hzi').2,
        i, i', hγ, hγ', hsub, hsub', hzi, hzi'⟩
    · rintro ⟨_, _, i, i', hγ, hγ', hsub, hsub', hzi, hzi'⟩
      constructor <;> simp only [D, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      · exact ⟨i, ⟨hγ, hsub⟩, hzi⟩
      · exact ⟨i', ⟨hγ', hsub'⟩, hzi'⟩
  have hcast : ((2 ^ T₁ : ℕ) : ENNReal) = ENNReal.ofReal ((2 : ℝ) ^ T₁) := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simpa only [hsets, hcast] using hkernel

end Submission.Obl.k4_scalar_angular_pair_agreement
