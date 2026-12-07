import Submission.ChenTheorem.DyadicInterval.SwitchedDyadicDecomposition

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

open Chen.BombieriVinogradov

/-!
# High-conductor assembly for the switched triples

Only dyadic rectangles meeting the shifted product interval contribute.  On
such a rectangle the product of its lower endpoints is comparable with `x`,
while the two separated variables retain the lower bounds forced by their
prime-factor ranges.  This converts the generic large-sieve rectangle bound
into a fixed power saving, uniformly in the complementary coprimality mask.
-/

/-- A dyadic variable rectangle meets the separated triple support. -/
def unorderedDyadicPairActive (x : ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ u ∈ Ioc (2 ^ p.1) (2 ^ p.1 + 2 ^ p.1),
    ∃ n ∈ Ioc (2 ^ p.2) (2 ^ p.2 + 2 ^ p.2),
      unorderedPairMultiplicity x u ≠ 0 ∧
        n ∈ unorderedLastPrimes x ∧ u * n ∈ tripleSupport x

theorem card_unorderedDyadicPairs (x : ℕ) :
    ((typeIIDyadicIndices (x * x)) ×ˢ typeIIDyadicIndices x).card =
      (Nat.log 2 (x * x) + 1) * (Nat.log 2 x + 1) := by
  simp [typeIIDyadicIndices]

private theorem unorderedPairMultiplicity_witness
    {x u : ℕ} (hu : unorderedPairMultiplicity x u ≠ 0) :
    ∃ q ∈ unorderedFirstPairs x, q.1 * q.2 = u := by
  unfold unorderedPairMultiplicity at hu
  have hpos : 0 < ((unorderedFirstPairs x).filter
      (fun q => q.1 * q.2 = u)).card := Nat.pos_of_ne_zero hu
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
  exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩

/-- Geometric information carried by every contributing rectangle. -/
theorem unorderedActiveDyadicPair_geometry
    {x : ℕ} (hx : 1 ≤ x) {p : ℕ × ℕ}
    (hp : unorderedDyadicPairActive x p) :
    let M := 2 ^ p.1
    let K := 2 ^ p.2
    (x : ℝ) ≤ 8 * ((M : ℝ) * K) ∧
      (x : ℝ) ^ ((11 : ℝ) / 24) < 2 * (M : ℝ) ∧
      (x : ℝ) ^ ((1 : ℝ) / 3) < 2 * (K : ℝ) := by
  rcases hp with
    ⟨u, huBlock, n, hnBlock, huCoeff, hnPrime, hprod⟩
  obtain ⟨q, hq, hqu⟩ := unorderedPairMultiplicity_witness huCoeff
  rcases (Finset.mem_filter.mp hq).2 with
    ⟨_hqPrime, _hqPrime', hqLower, _hqUpper, hqLower'⟩
  have hnLower := (Finset.mem_filter.mp hnPrime).2.2
  have huData := Finset.mem_Ioc.mp huBlock
  have hnData := Finset.mem_Ioc.mp hnBlock
  have hprodData := Finset.mem_Icc.mp hprod
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hpairLower :
      (x : ℝ) ^ ((11 : ℝ) / 24) < (u : ℝ) := by
    calc
      (x : ℝ) ^ ((11 : ℝ) / 24) =
          (x : ℝ) ^ ((1 : ℝ) / 8) *
            (x : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        norm_num
      _ < (q.1 : ℝ) * q.2 :=
        mul_lt_mul hqLower hqLower'.le (by positivity) (by positivity)
      _ = (u : ℝ) := by exact_mod_cast hqu
  have hxLower : x ≤ 2 * (u * n) := by
    have hceil : x ≤ 2 * lowerEndpoint x := by
      unfold lowerEndpoint
      omega
    have hlower : lowerEndpoint x ≤ u * n := by
      unfold lowerTripleEndpoint at hprodData
      omega
    exact hceil.trans (Nat.mul_le_mul_left 2 hlower)
  have hbox : u * n ≤ 4 * ((2 ^ p.1) * (2 ^ p.2)) := by
    calc
      u * n ≤ (2 ^ p.1 + 2 ^ p.1) * (2 ^ p.2 + 2 ^ p.2) :=
        Nat.mul_le_mul huData.2 hnData.2
      _ = 4 * ((2 ^ p.1) * (2 ^ p.2)) := by ring
  dsimp only
  constructor
  · have hnat : x ≤ 8 * ((2 ^ p.1) * (2 ^ p.2)) := by
      nlinarith [hxLower.trans (Nat.mul_le_mul_left 2 hbox)]
    exact_mod_cast hnat
  constructor
  · have huUpper : (u : ℝ) ≤ 2 * (2 ^ p.1 : ℕ) := by
      exact_mod_cast (show u ≤ 2 * 2 ^ p.1 by omega)
    exact hpairLower.trans_le (by simpa using huUpper)
  · have hnUpper : (n : ℝ) ≤ 2 * (2 ^ p.2 : ℕ) := by
      exact_mod_cast (show n ≤ 2 * 2 ^ p.2 by omega)
    exact hnLower.trans_le (by simpa using hnUpper)

theorem unorderedRestrictedIntervalRectangle_eq_zero_of_not_active
    {h : ℕ} (x k : ℕ) (p : ℕ × ℕ)
    (ψ : DirichletCharacter ℂ h) (hx : 2 ≤ x)
    (hp : ¬unorderedDyadicPairActive x p) :
    unorderedRestrictedIntervalRectangle x k (2 ^ p.1) (2 ^ p.2) ψ = 0 := by
  rw [unorderedRestrictedIntervalRectangle_eq_sum x k
    (2 ^ p.1) (2 ^ p.2) ψ hx]
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro n hn
  by_cases hsupport : u * n ∈ tripleSupport x
  · rw [ite_eq_left hsupport]
    by_cases hpair : unorderedPairMultiplicity x u = 0
    · simp [unorderedRestrictedPairCoefficient, unorderedPairCoefficient, hpair]
    · by_cases hlast : n ∈ unorderedLastPrimes x
      · exact (hp ⟨u, hu, n, hn, hpair, hlast, hsupport⟩).elim
      · simp [unorderedRestrictedLastCoefficient,
          unorderedLastPrimeCoefficient, hlast]
  · rw [ite_eq_right hsupport]

/-- Algebraic form of the large-sieve rectangle ratio on a conductor
doubling interval. -/
theorem switchedRectangleRatio_double_eq
    (H M K : ℕ) (hH : 1 ≤ H) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    ((((2 * H : ℕ) : ℝ) + (M : ℝ) / H) / M) *
        ((((2 * H : ℕ) : ℝ) + (K : ℝ) / H) / K) =
      4 * (H : ℝ) ^ 2 / ((M : ℝ) * K) +
        2 / (K : ℝ) + 2 / (M : ℝ) + 1 / (H : ℝ) ^ 2 := by
  push_cast
  field_simp [show (H : ℝ) ≠ 0 by exact_mod_cast (show H ≠ 0 by omega),
    show (M : ℝ) ≠ 0 by exact_mod_cast (show M ≠ 0 by omega),
    show (K : ℝ) ≠ 0 by exact_mod_cast (show K ≠ 0 by omega)]
  ring

/-- A contributing rectangle has a power-saving large-sieve ratio. -/
theorem switchedRectangleRatio_le
    {x H : ℕ} (hx : 1 ≤ x) (hH : 1 ≤ H) {p : ℕ × ℕ}
    (hp : unorderedDyadicPairActive x p) :
    ((((2 * H : ℕ) : ℝ) + ((2 ^ p.1 : ℕ) : ℝ) / H) /
          (2 ^ p.1 : ℕ)) *
        ((((2 * H : ℕ) : ℝ) + ((2 ^ p.2 : ℕ) : ℝ) / H) /
          (2 ^ p.2 : ℕ)) ≤
      32 * (H : ℝ) ^ 2 / (x : ℝ) +
        4 / (x : ℝ) ^ ((1 : ℝ) / 3) +
        4 / (x : ℝ) ^ ((11 : ℝ) / 24) +
        1 / (H : ℝ) ^ 2 := by
  rcases unorderedActiveDyadicPair_geometry hx hp with
    ⟨hproduct, hpair, hlast⟩
  have hproduct' :
      (x : ℝ) ≤ 8 *
        (((2 ^ p.1 : ℕ) : ℝ) * ((2 ^ p.2 : ℕ) : ℝ)) := by
    simpa using hproduct
  have hpair' :
      (x : ℝ) ^ ((11 : ℝ) / 24) <
        2 * ((2 ^ p.1 : ℕ) : ℝ) := by
    simpa using hpair
  have hlast' :
      (x : ℝ) ^ ((1 : ℝ) / 3) <
        2 * ((2 ^ p.2 : ℕ) : ℝ) := by
    simpa using hlast
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hMpos : (0 : ℝ) < (2 ^ p.1 : ℕ) := by positivity
  have hKpos : (0 : ℝ) < (2 ^ p.2 : ℕ) := by positivity
  have hprodPos : 0 < ((2 ^ p.1 : ℕ) : ℝ) * (2 ^ p.2 : ℕ) := by
    positivity
  have hfirst :
      4 * (H : ℝ) ^ 2 /
          (((2 ^ p.1 : ℕ) : ℝ) * (2 ^ p.2 : ℕ)) ≤
        32 * (H : ℝ) ^ 2 / (x : ℝ) := by
    apply (div_le_div_iff₀ hprodPos hxpos).2
    have hmul := mul_le_mul_of_nonneg_left hproduct'
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (H : ℝ)))
    calc
      4 * (H : ℝ) ^ 2 * (x : ℝ) ≤
          (4 * (H : ℝ) ^ 2) *
            (8 * (((2 ^ p.1 : ℕ) : ℝ) * ((2 ^ p.2 : ℕ) : ℝ))) := hmul
      _ = 32 * (H : ℝ) ^ 2 *
          (((2 ^ p.1 : ℕ) : ℝ) * ((2 ^ p.2 : ℕ) : ℝ)) := by ring
  have hsecond :
      2 / ((2 ^ p.2 : ℕ) : ℝ) ≤
        4 / (x : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow : 0 < (x : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    apply (div_le_div_iff₀ hKpos hpow).2
    calc
      2 * (x : ℝ) ^ ((1 : ℝ) / 3) ≤
          2 * (2 * ((2 ^ p.2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlast'.le (by norm_num)
      _ = 4 * ((2 ^ p.2 : ℕ) : ℝ) := by ring
  have hthird :
      2 / ((2 ^ p.1 : ℕ) : ℝ) ≤
        4 / (x : ℝ) ^ ((11 : ℝ) / 24) := by
    have hpow : 0 < (x : ℝ) ^ ((11 : ℝ) / 24) := by positivity
    apply (div_le_div_iff₀ hMpos hpow).2
    calc
      2 * (x : ℝ) ^ ((11 : ℝ) / 24) ≤
          2 * (2 * ((2 ^ p.1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hpair'.le (by norm_num)
      _ = 4 * ((2 ^ p.1 : ℕ) : ℝ) := by ring
  rw [switchedRectangleRatio_double_eq H (2 ^ p.1) (2 ^ p.2)
    hH (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))]
  linarith

/-- Square-root envelope for a contributing high-conductor rectangle. -/
noncomputable def switchedRectangleSaving (x H : ℕ) : ℝ :=
  6 * (H : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2) +
    2 / (x : ℝ) ^ ((1 : ℝ) / 6) +
    2 / (x : ℝ) ^ ((11 : ℝ) / 48) + 1 / (H : ℝ)

theorem sqrt_switchedRectangleRatio_le
    {x H : ℕ} (hx : 1 ≤ x) (hH : 1 ≤ H) {p : ℕ × ℕ}
    (hp : unorderedDyadicPairActive x p) :
    Real.sqrt
        (((((2 * H : ℕ) : ℝ) + ((2 ^ p.1 : ℕ) : ℝ) / H) /
            (2 ^ p.1 : ℕ)) *
          ((((2 * H : ℕ) : ℝ) + ((2 ^ p.2 : ℕ) : ℝ) / H) /
            (2 ^ p.2 : ℕ))) ≤
      switchedRectangleSaving x H := by
  let a : ℝ := 6 * (H : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2)
  let b : ℝ := 2 / (x : ℝ) ^ ((1 : ℝ) / 6)
  let c : ℝ := 2 / (x : ℝ) ^ ((11 : ℝ) / 48)
  let d : ℝ := 1 / (H : ℝ)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hd0 : 0 ≤ d := by dsimp only [d]; positivity
  have hxhalf : ((x : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (x : ℝ) := by
    rw [← Real.rpow_mul_natCast hxpos.le]
    norm_num
  have hxsixth : ((x : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 =
      (x : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_mul_natCast hxpos.le]
    congr 1
    norm_num
  have hxfortyEight : ((x : ℝ) ^ ((11 : ℝ) / 48)) ^ 2 =
      (x : ℝ) ^ ((11 : ℝ) / 24) := by
    rw [← Real.rpow_mul_natCast hxpos.le]
    congr 1
    norm_num
  have haSq :
      32 * (H : ℝ) ^ 2 / (x : ℝ) ≤ a ^ 2 := by
    have haEq : a ^ 2 = 36 * (H : ℝ) ^ 2 / (x : ℝ) := by
      dsimp only [a]
      rw [div_pow, hxhalf]
      ring
    rw [haEq]
    exact div_le_div_of_nonneg_right (by gcongr; norm_num) hxpos.le
  have hbSq : 4 / (x : ℝ) ^ ((1 : ℝ) / 3) = b ^ 2 := by
    dsimp only [b]
    rw [div_pow, hxsixth]
    norm_num
  have hcSq : 4 / (x : ℝ) ^ ((11 : ℝ) / 24) = c ^ 2 := by
    dsimp only [c]
    rw [div_pow, hxfortyEight]
    norm_num
  have hdSq : 1 / (H : ℝ) ^ 2 = d ^ 2 := by
    dsimp only [d]
    ring
  have hsumSq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤
      (a + b + c + d) ^ 2 := by
    nlinarith [mul_nonneg ha0 hb0, mul_nonneg ha0 hc0,
      mul_nonneg ha0 hd0, mul_nonneg hb0 hc0,
      mul_nonneg hb0 hd0, mul_nonneg hc0 hd0]
  rw [Real.sqrt_le_iff]
  constructor
  · dsimp only [switchedRectangleSaving, a, b, c, d]
    positivity
  · calc
      (((((2 * H : ℕ) : ℝ) + ((2 ^ p.1 : ℕ) : ℝ) / H) /
            (2 ^ p.1 : ℕ)) *
          ((((2 * H : ℕ) : ℝ) + ((2 ^ p.2 : ℕ) : ℝ) / H) /
            (2 ^ p.2 : ℕ))) ≤
          32 * (H : ℝ) ^ 2 / (x : ℝ) +
            4 / (x : ℝ) ^ ((1 : ℝ) / 3) +
            4 / (x : ℝ) ^ ((11 : ℝ) / 24) +
            1 / (H : ℝ) ^ 2 := switchedRectangleRatio_le hx hH hp
      _ ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
        rw [hbSq, hcSq, hdSq]
        gcongr
      _ ≤ (a + b + c + d) ^ 2 := hsumSq
      _ = switchedRectangleSaving x H ^ 2 := by rfl

/-- Primitive-character mean of the restricted switched twist. -/
noncomputable def unorderedRestrictedPrimitiveMean
    (x k D Q : ℕ) : ℝ :=
  ∑ i ∈ characterIndicesIoc D Q,
    primitiveDyadicWeight i * ‖unorderedRestrictedFactorTwist x k i.2‖

/-- Triangle inequality after the exact dyadic reconstruction. -/
theorem unorderedRestrictedPrimitiveMean_le_rectangle_sum
    (x k D Q : ℕ) (hx : 2 ≤ x) :
    unorderedRestrictedPrimitiveMean x k D Q ≤
      ∑ a ∈ typeIIDyadicIndices (x * x),
        ∑ b ∈ typeIIDyadicIndices x,
          ∑ i ∈ characterIndicesIoc D Q,
            primitiveDyadicWeight i *
              ‖unorderedRestrictedIntervalRectangle
                x k (2 ^ a) (2 ^ b) i.2‖ := by
  unfold unorderedRestrictedPrimitiveMean
  calc
    (∑ i ∈ characterIndicesIoc D Q,
        primitiveDyadicWeight i * ‖unorderedRestrictedFactorTwist x k i.2‖) ≤
        ∑ i ∈ characterIndicesIoc D Q,
          ∑ a ∈ typeIIDyadicIndices (x * x),
            ∑ b ∈ typeIIDyadicIndices x,
              primitiveDyadicWeight i *
                ‖unorderedRestrictedIntervalRectangle
                  x k (2 ^ a) (2 ^ b) i.2‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [unorderedRestrictedFactorTwist_eq_sum_dyadicRectangles
        x k i.2 hx]
      have houter :
          ‖∑ a ∈ typeIIDyadicIndices (x * x),
              ∑ b ∈ typeIIDyadicIndices x,
                unorderedRestrictedIntervalRectangle
                  x k (2 ^ a) (2 ^ b) i.2‖ ≤
            ∑ a ∈ typeIIDyadicIndices (x * x),
              ‖∑ b ∈ typeIIDyadicIndices x,
                unorderedRestrictedIntervalRectangle
                  x k (2 ^ a) (2 ^ b) i.2‖ := norm_sum_le _ _
      have hinner :
          (∑ a ∈ typeIIDyadicIndices (x * x),
              ‖∑ b ∈ typeIIDyadicIndices x,
                unorderedRestrictedIntervalRectangle
                  x k (2 ^ a) (2 ^ b) i.2‖) ≤
            ∑ a ∈ typeIIDyadicIndices (x * x),
              ∑ b ∈ typeIIDyadicIndices x,
                ‖unorderedRestrictedIntervalRectangle
                  x k (2 ^ a) (2 ^ b) i.2‖ := by
        apply Finset.sum_le_sum
        intro a ha
        exact norm_sum_le _ _
      calc
        primitiveDyadicWeight i *
            ‖∑ a ∈ typeIIDyadicIndices (x * x),
              ∑ b ∈ typeIIDyadicIndices x,
                unorderedRestrictedIntervalRectangle
                  x k (2 ^ a) (2 ^ b) i.2‖ ≤
            primitiveDyadicWeight i *
              ∑ a ∈ typeIIDyadicIndices (x * x),
                ‖∑ b ∈ typeIIDyadicIndices x,
                  unorderedRestrictedIntervalRectangle
                    x k (2 ^ a) (2 ^ b) i.2‖ :=
          mul_le_mul_of_nonneg_left houter (primitiveDyadicWeight_nonneg i)
        _ ≤ primitiveDyadicWeight i *
              ∑ a ∈ typeIIDyadicIndices (x * x),
                ∑ b ∈ typeIIDyadicIndices x,
                  ‖unorderedRestrictedIntervalRectangle
                    x k (2 ^ a) (2 ^ b) i.2‖ :=
          mul_le_mul_of_nonneg_left hinner (primitiveDyadicWeight_nonneg i)
        _ = ∑ a ∈ typeIIDyadicIndices (x * x),
              ∑ b ∈ typeIIDyadicIndices x,
                primitiveDyadicWeight i *
                  ‖unorderedRestrictedIntervalRectangle
                    x k (2 ^ a) (2 ^ b) i.2‖ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.mul_sum]
    _ = ∑ a ∈ typeIIDyadicIndices (x * x),
        ∑ b ∈ typeIIDyadicIndices x,
          ∑ i ∈ characterIndicesIoc D Q,
            primitiveDyadicWeight i *
              ‖unorderedRestrictedIntervalRectangle
                x k (2 ^ a) (2 ^ b) i.2‖ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]

/-- Uniform large-sieve estimate on one high-conductor doubling block. -/
theorem unorderedRestrictedPrimitiveMean_dyadic_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x k H : ℕ),
      2 ≤ x → 1 ≤ H →
        unorderedRestrictedPrimitiveMean x k H (2 * H) ≤
          ((Nat.log 2 (x * x) + 1 : ℕ) : ℝ) *
            ((Nat.log 2 x + 1 : ℕ) : ℝ) *
            ((20 * C / Real.pi) * (x : ℝ) *
              Real.log (2 * (x : ℝ)) * switchedRectangleSaving x H) := by
  rcases unorderedRestrictedIntervalRectangle_mean_explicit with
    ⟨C, hC, hrectangle⟩
  refine ⟨C, hC, ?_⟩
  intro x k H hx hH
  let B : ℝ := (20 * C / Real.pi) * (x : ℝ) *
    Real.log (2 * (x : ℝ)) * switchedRectangleSaving x H
  have hcoeff : 0 ≤ 20 * C / Real.pi :=
    div_nonneg (mul_nonneg (by norm_num) hC.le) Real.pi_pos.le
  have hlog : 0 ≤ Real.log (2 * (x : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * x by omega))
  have hsaving : 0 ≤ switchedRectangleSaving x H := by
    unfold switchedRectangleSaving
    positivity
  have hscale : 0 ≤
      (20 * C / Real.pi) * (x : ℝ) * Real.log (2 * (x : ℝ)) :=
    mul_nonneg (mul_nonneg hcoeff (Nat.cast_nonneg x)) hlog
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg hscale hsaving
  have hpBound (a : ℕ) (ha : a ∈ typeIIDyadicIndices (x * x))
      (b : ℕ) (hb : b ∈ typeIIDyadicIndices x) :
      (∑ i ∈ characterIndicesIoc H (2 * H),
          primitiveDyadicWeight i *
            ‖unorderedRestrictedIntervalRectangle
              x k (2 ^ a) (2 ^ b) i.2‖) ≤ B := by
    let p : ℕ × ℕ := (a, b)
    by_cases hp : unorderedDyadicPairActive x p
    · have hraw := hrectangle x k H (2 * H) (2 ^ a) (2 ^ b)
        hx hH (by omega) (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by norm_num))
      have hsqrt := sqrt_switchedRectangleRatio_le
        (show 1 ≤ x by omega) hH hp
      dsimp only [p, Prod.fst, Prod.snd] at hp hsqrt
      calc
        (∑ i ∈ characterIndicesIoc H (2 * H),
            primitiveDyadicWeight i *
              ‖unorderedRestrictedIntervalRectangle
                x k (2 ^ a) (2 ^ b) i.2‖) ≤
            (20 * C / Real.pi) * (x : ℝ) *
              Real.log (2 * (x : ℝ)) *
                Real.sqrt
                  (((((2 * H : ℕ) : ℝ) + ((2 ^ a : ℕ) : ℝ) / H) /
                      (2 ^ a : ℕ)) *
                    ((((2 * H : ℕ) : ℝ) + ((2 ^ b : ℕ) : ℝ) / H) /
                      (2 ^ b : ℕ))) := hraw
        _ ≤ B := by
          dsimp only [B]
          exact mul_le_mul_of_nonneg_left hsqrt hscale
    · have hzero (i : (q : ℕ) × DirichletCharacter ℂ q)
        (hi : i ∈ characterIndicesIoc H (2 * H)) :
        unorderedRestrictedIntervalRectangle
          x k (2 ^ a) (2 ^ b) i.2 = 0 := by
        exact unorderedRestrictedIntervalRectangle_eq_zero_of_not_active
          x k (a, b) i.2 hx hp
      have hsumzero :
          (∑ i ∈ characterIndicesIoc H (2 * H),
            primitiveDyadicWeight i *
              ‖unorderedRestrictedIntervalRectangle
                x k (2 ^ a) (2 ^ b) i.2‖) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [hzero i hi]
      rw [hsumzero]
      exact hB
  calc
    unorderedRestrictedPrimitiveMean x k H (2 * H) ≤
        ∑ a ∈ typeIIDyadicIndices (x * x),
          ∑ b ∈ typeIIDyadicIndices x,
            ∑ i ∈ characterIndicesIoc H (2 * H),
              primitiveDyadicWeight i *
                ‖unorderedRestrictedIntervalRectangle
                  x k (2 ^ a) (2 ^ b) i.2‖ :=
      unorderedRestrictedPrimitiveMean_le_rectangle_sum x k H (2 * H) hx
    _ ≤ ∑ _a ∈ typeIIDyadicIndices (x * x),
          ∑ _b ∈ typeIIDyadicIndices x, B := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      exact hpBound a ha b hb
    _ = ((Nat.log 2 (x * x) + 1 : ℕ) : ℝ) *
          ((Nat.log 2 x + 1 : ℕ) : ℝ) * B := by
      simp [typeIIDyadicIndices]
      ring
    _ = ((Nat.log 2 (x * x) + 1 : ℕ) : ℝ) *
          ((Nat.log 2 x + 1 : ℕ) : ℝ) *
          ((20 * C / Real.pi) * (x : ℝ) *
            Real.log (2 * (x : ℝ)) * switchedRectangleSaving x H) := by
      rfl

/-- The four rectangle-saving terms collapse to one fixed power and the
reciprocal of the lower conductor cutoff. -/
theorem switchedRectangleSaving_le
    {x H B : ℕ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log (x : ℝ))
    (hHupper : (H : ℝ) ≤ (x : ℝ) ^ ((4999 : ℝ) / 10000))
    (hHlower : Real.log (x : ℝ) ^ B ≤ (H : ℝ)) :
    switchedRectangleSaving x H ≤
      10 / (x : ℝ) ^ ((1 : ℝ) / 10000) +
        1 / Real.log (x : ℝ) ^ B := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hxone : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hlogpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have hdelta : 0 < (x : ℝ) ^ ((1 : ℝ) / 10000) := by positivity
  have hhalf : 0 < (x : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  have hfirst :
      6 * (H : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2) ≤
        6 / (x : ℝ) ^ ((1 : ℝ) / 10000) := by
    calc
      6 * (H : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2) ≤
          6 * (x : ℝ) ^ ((4999 : ℝ) / 10000) /
            (x : ℝ) ^ ((1 : ℝ) / 2) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHupper (by norm_num)) hhalf.le
      _ = 6 * ((x : ℝ) ^ ((4999 : ℝ) / 10000) /
            (x : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = 6 / (x : ℝ) ^ ((1 : ℝ) / 10000) := by
        rw [← Real.rpow_sub hxpos]
        norm_num
        rw [Real.rpow_neg hxpos.le]
        ring
  have hpowSix :
      (x : ℝ) ^ ((1 : ℝ) / 10000) ≤
        (x : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_exponent_le hxone (by norm_num)
  have hsecond :
      2 / (x : ℝ) ^ ((1 : ℝ) / 6) ≤
        2 / (x : ℝ) ^ ((1 : ℝ) / 10000) :=
    div_le_div_of_nonneg_left (by norm_num) hdelta hpowSix
  have hpowFortyEight :
      (x : ℝ) ^ ((1 : ℝ) / 10000) ≤
        (x : ℝ) ^ ((11 : ℝ) / 48) :=
    Real.rpow_le_rpow_of_exponent_le hxone (by norm_num)
  have hthird :
      2 / (x : ℝ) ^ ((11 : ℝ) / 48) ≤
        2 / (x : ℝ) ^ ((1 : ℝ) / 10000) :=
    div_le_div_of_nonneg_left (by norm_num) hdelta hpowFortyEight
  have hlast :
      1 / (H : ℝ) ≤ 1 / Real.log (x : ℝ) ^ B :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hlogpos B) hHlower
  unfold switchedRectangleSaving
  calc
    6 * (H : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2) +
          2 / (x : ℝ) ^ ((1 : ℝ) / 6) +
          2 / (x : ℝ) ^ ((11 : ℝ) / 48) + 1 / (H : ℝ) ≤
        6 / (x : ℝ) ^ ((1 : ℝ) / 10000) +
          2 / (x : ℝ) ^ ((1 : ℝ) / 10000) +
          2 / (x : ℝ) ^ ((1 : ℝ) / 10000) +
          1 / Real.log (x : ℝ) ^ B := by
      exact add_le_add (add_le_add (add_le_add hfirst hsecond) hthird) hlast
    _ = 10 / (x : ℝ) ^ ((1 : ℝ) / 10000) +
          1 / Real.log (x : ℝ) ^ B := by ring

/-- After summing the variable rectangles, a primitive doubling block has
only three logarithmic factors in addition to the rectangle saving. -/
theorem unorderedRestrictedPrimitiveMean_polylog_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x k H B : ℕ),
      2 ≤ x → 1 ≤ Real.log (x : ℝ) →
      Real.log (x : ℝ) ^ B ≤ (H : ℝ) →
      (H : ℝ) ≤ (x : ℝ) ^ ((4999 : ℝ) / 10000) →
        unorderedRestrictedPrimitiveMean x k H (2 * H) ≤
          C * (x : ℝ) * Real.log (x : ℝ) ^ 3 *
            (10 / (x : ℝ) ^ ((1 : ℝ) / 10000) +
              1 / Real.log (x : ℝ) ^ B) := by
  rcases unorderedRestrictedPrimitiveMean_dyadic_le with
    ⟨C, hC, hmean⟩
  refine ⟨720 * C / Real.pi, div_pos (mul_pos (by norm_num) hC)
    Real.pi_pos, ?_⟩
  intro x k H B hx hlog hHlower hHupper
  have hxone : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < x := by positivity
  have hlognonneg : 0 ≤ Real.log (x : ℝ) := zero_le_one.trans hlog
  have hlogxx :
      Real.log (((x * x : ℕ) : ℝ)) = 2 * Real.log (x : ℝ) := by
    push_cast
    rw [Real.log_mul hxpos.ne' hxpos.ne']
    ring
  have hgridFirst :
      (((Nat.log 2 (x * x) + 1 : ℕ) : ℝ)) ≤
        6 * Real.log (x : ℝ) := by
    have hxNatPos : 0 < x := by omega
    have hxxone : (1 : ℕ) ≤ x * x := Nat.mul_pos hxNatPos hxNatPos
    have hlogxxone :
        1 ≤ Real.log (((x * x : ℕ) : ℝ)) := by
      rw [hlogxx]
      linarith
    have hscale := bvLogScale_cast_le_three_mul_log hxxone hlogxxone
    rw [hlogxx] at hscale
    change (((Nat.log 2 (x * x) + 1 : ℕ) : ℝ)) ≤
      3 * (2 * Real.log (x : ℝ)) at hscale
    nlinarith
  have hgridSecond :
      (((Nat.log 2 x + 1 : ℕ) : ℝ)) ≤
        3 * Real.log (x : ℝ) := by
    simpa only [bvLogScale] using
      (bvLogScale_cast_le_three_mul_log hxone hlog)
  have hlogTwo :
      Real.log (2 * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) :=
    log_two_mul_nat_le_two_mul_log x hx
  have hcoeff : 0 ≤ 20 * C / Real.pi :=
    div_nonneg (mul_nonneg (by norm_num) hC.le) Real.pi_pos.le
  have hsaving : 0 ≤ switchedRectangleSaving x H := by
    unfold switchedRectangleSaving
    positivity
  have hlogTwoNonneg : 0 ≤ Real.log (2 * (x : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * x by omega))
  have hHoneR : (1 : ℝ) ≤ H :=
    (one_le_pow₀ hlog).trans hHlower
  have hHone : 1 ≤ H := by exact_mod_cast hHoneR
  calc
    unorderedRestrictedPrimitiveMean x k H (2 * H) ≤
        (((Nat.log 2 (x * x) + 1 : ℕ) : ℝ)) *
          (((Nat.log 2 x + 1 : ℕ) : ℝ)) *
          ((20 * C / Real.pi) * (x : ℝ) *
            Real.log (2 * (x : ℝ)) * switchedRectangleSaving x H) :=
      hmean x k H hx hHone
    _ ≤ (6 * Real.log (x : ℝ)) * (3 * Real.log (x : ℝ)) *
          ((20 * C / Real.pi) * (x : ℝ) *
            (2 * Real.log (x : ℝ)) * switchedRectangleSaving x H) := by
      gcongr
    _ = (720 * C / Real.pi) * (x : ℝ) *
          Real.log (x : ℝ) ^ 3 * switchedRectangleSaving x H := by ring
    _ ≤ (720 * C / Real.pi) * (x : ℝ) *
          Real.log (x : ℝ) ^ 3 *
            (10 / (x : ℝ) ^ ((1 : ℝ) / 10000) +
              1 / Real.log (x : ℝ) ^ B) := by
      gcongr
      exact switchedRectangleSaving_le hxone hlog hHupper hHlower

/-- Primitive characters in every conductor block above a chosen
polylogarithmic cutoff have an arbitrarily strong logarithmic saving. -/
theorem eventually_unorderedRestrictedPrimitiveMean_high (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ k H : ℕ,
      Real.log (x : ℝ) ^ (A + 4) ≤ (H : ℝ) →
      (H : ℝ) ≤ (x : ℝ) ^ ((4999 : ℝ) / 10000) →
        unorderedRestrictedPrimitiveMean x k H (2 * H) ≤
          (x : ℝ) / Real.log (x : ℝ) ^ A := by
  rcases unorderedRestrictedPrimitiveMean_polylog_le with
    ⟨C, hC, hpoly⟩
  have habsorb := Chen.eventually_const_mul_log_pow_le_rpow
    (20 * C) (A + 3) (show (0 : ℝ) < 1 / 10000 by norm_num)
  have hloglarge : ∀ᶠ x : ℕ in atTop,
      max (2 * C) 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max (2 * C) 1))
  filter_upwards [eventually_ge_atTop 2, habsorb, hloglarge] with
      x hx habsorb hloglarge
  intro k H hHlower hHupper
  have hxpos : (0 : ℝ) < x := by positivity
  have hlog : 1 ≤ Real.log (x : ℝ) :=
    (le_max_right (2 * C) 1).trans hloglarge
  have hlogpos : 0 < Real.log (x : ℝ) := zero_lt_one.trans_le hlog
  have htwiceC : 2 * C ≤ Real.log (x : ℝ) :=
    (le_max_left (2 * C) 1).trans hloglarge
  have hxpowerpos :
      0 < (x : ℝ) ^ ((1 : ℝ) / 10000) := by positivity
  have hfirst :
      10 * C * Real.log (x : ℝ) ^ (A + 3) /
          (x : ℝ) ^ ((1 : ℝ) / 10000) ≤ 1 / 2 := by
    apply (div_le_iff₀ hxpowerpos).2
    nlinarith [habsorb]
  have hsecond :
      C / Real.log (x : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hlogpos).2
    nlinarith
  have hnormalize :
      (C * (x : ℝ) * Real.log (x : ℝ) ^ 3 *
          (10 / (x : ℝ) ^ ((1 : ℝ) / 10000) +
            1 / Real.log (x : ℝ) ^ (A + 4))) *
          Real.log (x : ℝ) ^ A =
        (x : ℝ) *
          (10 * C * Real.log (x : ℝ) ^ (A + 3) /
              (x : ℝ) ^ ((1 : ℝ) / 10000) +
            C / Real.log (x : ℝ)) := by
    simp only [pow_add]
    field_simp [hxpowerpos.ne', hlogpos.ne']
  apply (hpoly x k H (A + 4) hx hlog hHlower hHupper).trans
  apply (le_div_iff₀ (pow_pos hlogpos A)).2
  rw [hnormalize]
  calc
    (x : ℝ) *
          (10 * C * Real.log (x : ℝ) ^ (A + 3) /
              (x : ℝ) ^ ((1 : ℝ) / 10000) +
            C / Real.log (x : ℝ)) ≤
        (x : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left (by linarith) hxpos.le
    _ = (x : ℝ) := by ring

end Chen.DyadicInterval
