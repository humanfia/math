import Submission.Obl.k4_scalar_noisy_block_packets.DirectAngular
import Submission.Obl.k4_scalar_noisy_block_packets.CommonBlock

namespace Submission.Obl.k4_scalar_noisy_block_packets

open MeasureTheory Set Filter
open scoped ENNReal

def boundedCoeffs (B : ℝ) : Set Line := {l | ∀ e, |l.2 e| ≤ B}

lemma measurableSet_boundedCoeffs (B : ℝ) : MeasurableSet (boundedCoeffs B) := by
  change MeasurableSet {l : Line | ∀ e, |l.2 e| ≤ B}
  simp_rw [ofPred_forall]
  exact MeasurableSet.iInter fun e : Fin 5 => measurableSet_le
    (show Measurable (fun l : Line => |l.2 e|) from
      ((measurable_pi_apply e).comp measurable_snd).abs) measurable_const

/-- Exact packets in one world give noisy packets of width one, after removing null
coefficient outliers. The numerical losses are stated separately. -/
theorem direct_noisy_of_exact (N d s m c ε fL h δ B : ℝ) (μ : Measure Inc)
    (hN : 1 ≤ N) (hδε : δ ≤ ε)
    (hwidth : N ^ (-m) / N ^ ε ≤ 1) (hwidth' : 1 ≤ N ^ ε)
    (hq : N ^ (-ε) ≤ (N ^ h)⁻¹)
    (hB : 2 * B ≤ N ^ ε)
    (hfloor : c * (N ^ (-s)) ^ d / N ^ ε ≤ N ^ (-fL) / N ^ δ)
    (hmass : N ^ (-ε) * N ^ h ≤ N ^ (-δ))
    (hbound : ∀ᵐ p ∂μ, p.1 ∈ boundedCoeffs B)
    (hout : ExactOutput N s fL h δ μ) :
    NoisyOutput N d s m c ε true μ := by
  classical
  rcases hout with ⟨T, n, j, A, P, hb, hA, hdis, hfit, hdense⟩
  let A' : Fin n → Set Line := fun i => A i ∩ boundedCoeffs B
  have hNpos : 0 < N := by linarith
  have hpow : N ^ δ ≤ N ^ ε := Real.rpow_le_rpow_of_exponent_le hN hδε
  have htime (i : Fin n) (t : ℝ) (ht : t ∈ blockInterval T (j i)) :
      t ∈ Icc (0 : ℝ) 1 :=
    ⟨(blockLeft_nonneg T (j i)).trans ht.1, ht.2.trans (blockRight_le_one T (j i))⟩
  have hAeq (i : Fin n) :
      μ (A' i ×ˢ blockInterval T (j i)) = μ (A i ×ˢ blockInterval T (j i)) := by
    apply measure_congr
    filter_upwards [hbound] with p hp
    simp only [A', mem_prod, mem_inter_iff, hp, and_true]
  have hUeq : μ {p | ∃ i, p.1 ∈ A' i ∧ p.2 ∈ blockInterval T (j i)} =
      μ {p | ∃ i, p.1 ∈ A i ∧ p.2 ∈ blockInterval T (j i)} := by
    apply measure_congr
    filter_upwards [hbound] with p hp
    simp only [A', mem_inter_iff]
    aesop
  apply noisyOutput_of_blocks N d s m c ε 1 true μ T n j A' (fun _ => 0) (fun _ => 0) P
  · exact hq.trans (inv_anti₀ (by positivity) hb)
  · exact hwidth
  · exact hwidth'
  · intro _
    rw [Real.rpow_neg hNpos.le]
    exact inv_le_one_of_one_le₀ hwidth'
  · exact fun i => (hA i).inter (measurableSet_boundedCoeffs B)
  · intro i i' hne hji
    exact (hdis i i' hne hji).mono inter_subset_left inter_subset_left
  · intro i
    rcases hfit i with ⟨hdeg, hnorm, happrox, _⟩
    refine ⟨by simpa using Real.rpow_nonneg hNpos.le ε, hdeg, ?_, ?_⟩
    · intro t ht w hw
      simpa using (hnorm t ((blockInterval_eq T (j i)) ▸ ht) w hw).trans hpow
    · intro l hl t ht
      have ht01 := htime i t ht
      have hcoeff := hl.2
      have hy : |y l t| ≤ 2 * B := by
        calc
          |y l t| ≤ |l.2 0| + |t * l.2 1| := abs_add_le _ _
          _ = |l.2 0| + |t| * |l.2 1| := by rw [abs_mul]
          _ ≤ B + 1 * B := add_le_add (hcoeff 0)
            (mul_le_mul (by simpa [abs_of_nonneg ht01.1] using ht01.2)
              (hcoeff 1) (abs_nonneg _) (by norm_num))
          _ = 2 * B := by ring
      refine ⟨by simpa using hy.trans hB, ?_⟩
      exact (happrox l hl.1 t ((blockInterval_eq T (j i)) ▸ ht)).trans
        (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hNpos.le _))
  · intro i
    rw [hAeq i, blockInterval_eq]
    apply le_trans (ENNReal.ofReal_le_ofReal ?_) (hfit i).2.2.2
    have hmul := mul_le_mul_of_nonneg_right hfloor (le_of_lt (show 0 < ((2 : ℝ) ^ T)⁻¹ by positivity))
    simpa only [blockLength] using (show
      ((2 : ℝ) ^ T)⁻¹ * c * (N ^ (-s)) ^ d * 1 / N ^ ε ≤
      N ^ (-fL) / (N ^ δ * (2 : ℝ) ^ T) by
      convert hmul using 1 <;> ring)
  · rw [hUeq]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))).2
    have hdense' : ENNReal.ofReal (N ^ (-δ)) ≤
        μ {p | ∃ i, p.1 ∈ A i ∧ p.2 ∈ blockInterval T (j i)} := by
      simpa only [blockInterval_eq] using hdense
    apply le_trans _ hdense'
    have hb' : (2 : ℝ) ^ T ≤ N ^ h := hb
    have hc := (mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg hNpos.le (-ε))).trans hmass
    have he : ENNReal.ofReal ((2 : ℝ) ^ T) = (2 : ENNReal) ^ T := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le (-ε)), he,
      Nat.cast_pow, Nat.cast_ofNat] using ENNReal.ofReal_le_ofReal hc

end Submission.Obl.k4_scalar_noisy_block_packets
