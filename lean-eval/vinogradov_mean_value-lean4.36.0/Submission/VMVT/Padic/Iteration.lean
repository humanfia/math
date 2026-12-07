import Submission.VMVT.Padic.Extraction

noncomputable section

open scoped BigOperators

namespace Submission.VMVT.Padic

lemma Ures_zero_eq_U (p B s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (hs : 0 < s) :
    Ures p B 0 s k γ φ = U p B s k γ φ := by
  by_cases hM : massSq γ = 0
  · rw [Ures, if_pos hM, U]
    have hzero : ∀ α : Fin k → ZMod (p ^ B),
        ‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * s) = 0 := by
      intro α
      simp [normalizedResidueSum, residueMassSq_zero, hM, hs.ne']
    simp_rw [hzero]
    simp [padicAverage]
  rw [Ures, if_neg hM, U]
  have hsum :
      (∑ ξ : ZMod (p ^ 0), residueMassSq p 0 γ ξ *
        padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B 0 k γ φ α ξ‖ ^ (2 * s))) =
        residueMassSq p 0 γ 0 * padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * s)) := by
    apply Finset.sum_eq_single (0 : ZMod (p ^ 0))
    · intro ξ hξ hξ0
      have heq : ξ = 0 := by
        exact (Subsingleton.elim (show ZMod 1 from ξ) (0 : ZMod 1))
      exact (hξ0 heq).elim
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [hsum, residueMassSq_zero]
  field_simp

theorem criticalConcentrationFor_of_lambda_eq_zero
    (p d : ℕ) [Fact p.Prime] (hd : 0 < d) (hdp : d < p)
    (hlambda : lambda (p := p) (k := d)
      (Submission.VMVT.criticalIndex d) d = 0) :
    CriticalConcentrationFor p d := by
  intro ε τ hε hτ
  let σ := min (τ / 2) (1 / 4 : ℝ)
  let δ : ℝ := 1 / 2
  have hσ : 0 < σ := by
    dsimp [σ]
    exact lt_min (half_pos hτ) (by norm_num)
  have hστ : σ < τ := by
    exact (min_le_left (τ / 2) (1 / 4 : ℝ)).trans_lt (half_lt_self hτ)
  have hσδ : σ < δ := by
    exact (min_le_right (τ / 2) (1 / 4 : ℝ)).trans_lt (by norm_num)
  have hδ : δ < 1 := by dsimp [δ]; norm_num
  let K := Submission.VMVT.criticalIndex d
  have hK : 0 < K := by
    simpa [K, Submission.VMVT.criticalIndex, triangular] using triangular_pos hd
  obtain ⟨B₁, huniform⟩ := uniform_restricted_estimate_one
    p d K ε σ δ hdp hε hσ hσδ hδ
  let B₀ := max 1 B₁
  refine ⟨1, B₀, by norm_num, ?_⟩
  intro B c γ φ hB hspacing A
  have hB₁ : B₁ ≤ B := (Nat.le_max_right 1 B₁).trans hB
  have hBpos : 0 < B := (Nat.le_max_left 1 B₁).trans hB
  let H := Nat.ceil (B / (d : ℝ))
  have hHle : H ≤ B := by
    dsimp [H]
    apply Nat.ceil_le.mpr
    exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hσspacing : Nat.ceil (σ * B) ≤ c := by
    exact (Nat.ceil_mono (mul_le_mul_of_nonneg_right hστ.le (by positivity))).trans hspacing
  by_cases hterminal : Ures p B H K d γ φ = 0
  · have hM : 0 < massSq γ := massSq_pos_of_ne_zero γ A.coeff_ne_zero
    have hUzero : U p B K d γ φ = 0 := by
      apply le_antisymm
      · simpa [hterminal] using U_le_pow_mul_Ures p B H K d γ φ hM
      · exact U_nonneg p B K d γ φ
    simp [K, H, hterminal, hUzero]
  · have hterminalPos : 0 < Ures p B H K d γ φ :=
      lt_of_le_of_ne (Ures_nonneg p B H K d γ φ) (Ne.symm hterminal)
    let admissible : RestrictedAdmissible p c d B 0 H K ε σ δ γ φ := {
      toBaseAdmissible := A
      epsilon_pos := hε
      tau_pos := hσ
      tau_lt_delta := hσδ
      delta_lt_one := hδ
      height_eq := rfl
      depth_large := hσspacing
      restricted_depth := by
        have hhalf : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * (H : ℝ) := by positivity
        simpa only [Nat.cast_zero, δ] using hhalf
      terminalMean_pos := hterminalPos }
    have hbound := huniform B c 0 H γ φ hB₁ admissible
    rw [Ures_zero_eq_U p B K d γ φ hK, hlambda, zero_add] at hbound
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hexponent : (H : ℝ) * ε ≤ B * ε :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hHle) hε.le
    have hpow : (((p : ℝ) ^ H) : ℝ) ^ ε ≤ (p : ℝ) ^ (B * ε) := by
      calc
        (((p : ℝ) ^ H) : ℝ) ^ ε = (p : ℝ) ^ ((H : ℝ) * ε) := by
          rw [Real.rpow_mul (Nat.cast_nonneg p)]
          simp only [Real.rpow_natCast]
        _ ≤ (p : ℝ) ^ (B * ε) :=
          Real.rpow_le_rpow_of_exponent_le hpone hexponent
    simpa [K, H] using hbound.trans
      (mul_le_mul_of_nonneg_right hpow (Ures_nonneg p B H K d γ φ))

lemma sum_weighted_geometric_le {ι : Type*} [Fintype ι]
    (w A B : ι → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hw : ∀ i, 0 ≤ w i) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    (∑ i, (w i * A i) ^ (1 / (n : ℝ)) *
      (w i * B i) ^ (((n - 1 : ℕ) : ℝ) / n)) ≤
      (∑ i, w i * A i) ^ (1 / (n : ℝ)) *
        (∑ i, w i * B i) ^ (((n - 1 : ℕ) : ℝ) / n) := by
  have hnreal : (1 : ℝ) < n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans hnreal
  have hnsub : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hpq : (n : ℝ).HolderConjugate ((n : ℝ) / (n - 1 : ℕ)) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hnreal, ?_⟩
    field_simp
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun i => (w i * A i) ^ (1 / (n : ℝ)))
    (g := fun i => (w i * B i) ^ (((n - 1 : ℕ) : ℝ) / n)) hpq
    (fun i _ => Real.rpow_nonneg (mul_nonneg (hw i) (hA i)) _)
    (fun i _ => Real.rpow_nonneg (mul_nonneg (hw i) (hB i)) _)
  have hfirst : (n : ℝ)⁻¹ * n = 1 := by field_simp
  have hsecond : ((n - 1 : ℕ) : ℝ) / n * ((n : ℝ) / (n - 1 : ℕ)) = 1 := by
    field_simp
  simp_rw [← Real.rpow_mul (mul_nonneg (hw _) (hA _))] at hholder
  simp_rw [← Real.rpow_mul (mul_nonneg (hw _) (hB _))] at hholder
  simp only [one_div, hfirst, hsecond, Real.rpow_one, inv_div] at hholder
  simpa only [Finset.mem_univ, one_div, inv_div] using hholder

lemma natPow_rpow_eq (x : ℝ) (m : ℕ) (q : ℝ) (hx : 0 ≤ x) :
    (x ^ m) ^ q = x ^ ((m : ℝ) * q) := by
  rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx]

lemma finiteAverage_geometric_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (A B : ι → ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) :
    (∑ i, A i ^ (1 / (n : ℝ)) *
        B i ^ (((n - 1 : ℕ) : ℝ) / n)) / Fintype.card ι ≤
      ((∑ i, A i) / Fintype.card ι) ^ (1 / (n : ℝ)) *
        ((∑ i, B i) / Fintype.card ι) ^ (((n - 1 : ℕ) : ℝ) / n) := by
  let D : ℝ := Fintype.card ι
  let SA : ℝ := ∑ i, A i
  let SB : ℝ := ∑ i, B i
  let q : ℝ := 1 / (n : ℝ)
  let q' : ℝ := ((n - 1 : ℕ) : ℝ) / n
  have hD : 0 < D := by
    dsimp [D]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun i _ => hA i
  have hSB : 0 ≤ SB := Finset.sum_nonneg fun i _ => hB i
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : 0 ≤ q' := by dsimp [q']; positivity
  have hqsum : q + q' = 1 := by
    dsimp [q, q']
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    field_simp
    ring
  have hraw := sum_weighted_geometric_le (fun _ : ι => (1 : ℝ)) A B n hn
    (fun _ => by norm_num) hA hB
  simp only [one_mul] at hraw
  have hdiv := div_le_div_of_nonneg_right hraw hD.le
  change _ ≤ (SA / D) ^ q * (SB / D) ^ q'
  calc
    _ ≤ (SA ^ q * SB ^ q') / D := by
      simpa [SA, SB, q, q', D] using hdiv
    _ = (SA / D) ^ q * (SB / D) ^ q' := by
      rw [Real.div_rpow hSA hD.le, Real.div_rpow hSB hD.le]
      rw [div_mul_div_comm]
      congr 1
      rw [← Real.rpow_add hD, hqsum, Real.rpow_one]

lemma holder_moment_identity (k r : ℕ) (x y : ℝ)
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (2 * triangular r) *
        y ^ (2 * Submission.VMVT.criticalIndex k - 2 * triangular r) =
      (y ^ (2 * triangular (k - r)) *
          x ^ (2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r))) ^
          (1 / (k - r + 1 : ℝ)) *
        (x ^ (2 * triangular (r - 1)) *
          y ^ (2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1))) ^
          (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) := by
  have hrk' : r < k := by omega
  have hkrpos : 0 < k - r := by omega
  have hKkr : triangular (k - r) ≤ Submission.VMVT.criticalIndex k :=
    (triangular_lt_criticalIndex (by omega : k - r < k)).le
  have hKrm : triangular (r - 1) ≤ Submission.VMVT.criticalIndex k :=
    (triangular_lt_criticalIndex (by omega : r - 1 < k)).le
  have hsubkr : 2 * triangular (k - r) ≤
      2 * Submission.VMVT.criticalIndex k := Nat.mul_le_mul_left 2 hKkr
  have hsubrm : 2 * triangular (r - 1) ≤
      2 * Submission.VMVT.criticalIndex k := Nat.mul_le_mul_left 2 hKrm
  have hn : (0 : ℝ) < k - r + 1 := by
    rw [← Nat.cast_sub hrk'.le]
    positivity
  have hxexp :
      ((2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r) : ℕ) : ℝ) *
          (1 / (k - r + 1 : ℝ)) +
        ((2 * triangular (r - 1) : ℕ) : ℝ) *
          (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) =
        (2 * triangular r : ℕ) := by
    rw [Nat.cast_sub hsubkr]
    push_cast
    simp_rw [triangular_cast]
    rw [Submission.VMVT.criticalIndex_cast, Nat.cast_sub hrk'.le,
      Nat.cast_sub (by omega : 1 ≤ r)]
    field_simp
    ring
  have hyexp :
      ((2 * triangular (k - r) : ℕ) : ℝ) * (1 / (k - r + 1 : ℝ)) +
        ((2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1) : ℕ) : ℝ) *
          (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) =
        (2 * Submission.VMVT.criticalIndex k - 2 * triangular r : ℕ) := by
    have hsubr : 2 * triangular r ≤ 2 * Submission.VMVT.criticalIndex k :=
      Nat.mul_le_mul_left 2 (triangular_lt_criticalIndex hrk').le
    rw [Nat.cast_sub hsubrm, Nat.cast_sub hsubr]
    push_cast
    simp_rw [triangular_cast]
    rw [Submission.VMVT.criticalIndex_cast, Nat.cast_sub hrk'.le,
      Nat.cast_sub (by omega : 1 ≤ r)]
    field_simp
    ring
  symm
  calc
    (y ^ (2 * triangular (k - r)) *
          x ^ (2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r))) ^
          (1 / (k - r + 1 : ℝ)) *
        (x ^ (2 * triangular (r - 1)) *
          y ^ (2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1))) ^
          (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) =
      (y ^ (2 * triangular (k - r))) ^ (1 / (k - r + 1 : ℝ)) *
          (x ^ (2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r))) ^
            (1 / (k - r + 1 : ℝ)) *
        ((x ^ (2 * triangular (r - 1))) ^
            (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) *
          (y ^ (2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1))) ^
            (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ))) := by
        rw [Real.mul_rpow (pow_nonneg hy _) (pow_nonneg hx _),
          Real.mul_rpow (pow_nonneg hx _) (pow_nonneg hy _)]
    _ = y ^ (((2 * triangular (k - r) : ℕ) : ℝ) *
            (1 / (k - r + 1 : ℝ))) *
          x ^ (((2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r) : ℕ) : ℝ) *
            (1 / (k - r + 1 : ℝ))) *
        (x ^ (((2 * triangular (r - 1) : ℕ) : ℝ) *
            (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ))) *
          y ^ (((2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1) : ℕ) : ℝ) *
            (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)))) := by
        rw [natPow_rpow_eq _ _ _ hy, natPow_rpow_eq _ _ _ hx,
          natPow_rpow_eq _ _ _ hx, natPow_rpow_eq _ _ _ hy]
    _ = x ^ ((2 * triangular r : ℕ) : ℝ) *
        y ^ ((2 * Submission.VMVT.criticalIndex k - 2 * triangular r : ℕ) : ℝ) := by
      rw [show y ^ (((2 * triangular (k - r) : ℕ) : ℝ) *
              (1 / (k - r + 1 : ℝ))) *
            x ^ (((2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r) : ℕ) : ℝ) *
              (1 / (k - r + 1 : ℝ))) *
          (x ^ (((2 * triangular (r - 1) : ℕ) : ℝ) *
              (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ))) *
            y ^ (((2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1) : ℕ) : ℝ) *
              (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)))) =
          (x ^ (((2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r) : ℕ) : ℝ) *
              (1 / (k - r + 1 : ℝ))) *
            x ^ (((2 * triangular (r - 1) : ℕ) : ℝ) *
              (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)))) *
          (y ^ (((2 * triangular (k - r) : ℕ) : ℝ) *
              (1 / (k - r + 1 : ℝ))) *
            y ^ (((2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1) : ℕ) : ℝ) *
              (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)))) by ring]
      rw [← Real.rpow_add_of_nonneg hx (by positivity) (by positivity),
        ← Real.rpow_add_of_nonneg hy (by positivity) (by positivity), hxexp, hyexp]
    _ = x ^ (2 * triangular r) *
        y ^ (2 * Submission.VMVT.criticalIndex k - 2 * triangular r) := by
      simp only [Real.rpow_natCast]

lemma padicAverage_holder_split (p B a b k r : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (ξ : ZMod (p ^ a)) (η : ZMod (p ^ b))
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) :
    padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular r) *
          ‖normalizedResidueSum p B b k γ φ α η‖ ^
            (2 * Submission.VMVT.criticalIndex k - 2 * triangular r)) ≤
      (padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * triangular (k - r)) *
          ‖normalizedResidueSum p B a k γ φ α ξ‖ ^
            (2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r)))) ^
          (1 / (k - r + 1 : ℝ)) *
        (padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular (r - 1)) *
            ‖normalizedResidueSum p B b k γ φ α η‖ ^
              (2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1)))) ^
          (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) := by
  let A : (Fin k → ZMod (p ^ B)) → ℝ := fun α =>
    ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * triangular (k - r)) *
      ‖normalizedResidueSum p B a k γ φ α ξ‖ ^
        (2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r))
  let C : (Fin k → ZMod (p ^ B)) → ℝ := fun α =>
    ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular (r - 1)) *
      ‖normalizedResidueSum p B b k γ φ α η‖ ^
        (2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1))
  have hn : 2 ≤ k - r + 1 := by omega
  have hA : ∀ α, 0 ≤ A α := fun α =>
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
  have hC : ∀ α, 0 ≤ C α := fun α =>
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
  have haverage := finiteAverage_geometric_le A C (k - r + 1) hn hA hC
  change padicAverage p B k _ ≤ _
  rw [show padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular r) *
          ‖normalizedResidueSum p B b k γ φ α η‖ ^
            (2 * Submission.VMVT.criticalIndex k - 2 * triangular r)) =
      padicAverage p B k (fun α =>
        (A α) ^ (1 / (k - r + 1 : ℝ)) *
          (C α) ^ (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ))) by
    unfold padicAverage
    congr 1
    apply Finset.sum_congr rfl
    intro α hα
    exact holder_moment_identity k r _ _ hr hrk (norm_nonneg _) (norm_nonneg _)]
  have hrk' : r ≤ k := hrk.trans (Nat.sub_le k 1)
  simpa [padicAverage, A, C, Nat.cast_sub hrk'] using haverage

def mixedPairWeight (p a b ν : ℕ) [Fact p.Prime] (γ : Coeff)
    (q : ZMod (p ^ a) × ZMod (p ^ b)) : ℝ :=
  if ((q.1.val : ℕ) : ZMod (p ^ ν)) = ((q.2.val : ℕ) : ZMod (p ^ ν)) then 0
  else (massSq γ)⁻¹ ^ 2 * residueMassSq p a γ q.1 * residueMassSq p b γ q.2

lemma mixedPairWeight_nonneg (p a b ν : ℕ) [Fact p.Prime] (γ : Coeff) :
    ∀ q, 0 ≤ mixedPairWeight p a b ν γ q := by
  intro q
  dsimp [mixedPairWeight]
  split
  · exact le_rfl
  · exact mul_nonneg
      (mul_nonneg (sq_nonneg _) (residueMassSq_nonneg p a γ q.1))
      (residueMassSq_nonneg p b γ q.2)

lemma mixedK_eq_pair_sum (p B a b c ν r K k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (hM : massSq γ ≠ 0) :
    mixedK p B a b c ν r K k γ φ =
      ∑ q : ZMod (p ^ a) × ZMod (p ^ b),
        mixedPairWeight p a b ν γ q *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α q.1‖ ^ (2 * triangular r) *
              ‖normalizedResidueSum p B b k γ φ α q.2‖ ^
                (2 * K - 2 * triangular r)) := by
  rw [mixedK, if_neg hM, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ hξ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η hη
  by_cases hξη : ((ξ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν))
  · simp [mixedPairWeight, hξη]
  · simp only [mixedPairWeight, hξη, if_false]
    ring

lemma mixedK_swapped_eq_pair_sum (p B a b c ν r K k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (hM : massSq γ ≠ 0) :
    mixedK p B b a c ν r K k γ φ =
      ∑ q : ZMod (p ^ a) × ZMod (p ^ b),
        mixedPairWeight p a b ν γ q *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B b k γ φ α q.2‖ ^ (2 * triangular r) *
              ‖normalizedResidueSum p B a k γ φ α q.1‖ ^
                (2 * K - 2 * triangular r)) := by
  rw [mixedK_eq_pair_sum p B b a c ν r K k γ φ hM,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ξ hξ
  apply Finset.sum_congr rfl
  intro η hη
  congr 1
  unfold mixedPairWeight
  by_cases hξη : ((ξ.val : ℕ) : ZMod (p ^ ν)) = ((η.val : ℕ) : ZMod (p ^ ν))
  · rw [if_pos hξη, if_pos hξη.symm]
  · rw [if_neg hξη, if_neg (Ne.symm hξη)]
    ring

lemma mixedK_holder_split (p B a b c ν k r : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) :
    mixedK p B a b c ν r (Submission.VMVT.criticalIndex k) k γ φ ≤
      (mixedK p B b a c ν (k - r) (Submission.VMVT.criticalIndex k) k γ φ) ^
          (1 / (k - r + 1 : ℝ)) *
        (mixedK p B a b c ν (r - 1) (Submission.VMVT.criticalIndex k) k γ φ) ^
          (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) := by
  by_cases hM : massSq γ = 0
  · simp only [mixedK, hM, if_pos]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _)
  let w : ZMod (p ^ a) × ZMod (p ^ b) → ℝ := mixedPairWeight p a b ν γ
  let A : ZMod (p ^ a) × ZMod (p ^ b) → ℝ := fun q =>
    padicAverage p B k (fun α =>
      ‖normalizedResidueSum p B b k γ φ α q.2‖ ^ (2 * triangular (k - r)) *
        ‖normalizedResidueSum p B a k γ φ α q.1‖ ^
          (2 * Submission.VMVT.criticalIndex k - 2 * triangular (k - r)))
  let C : ZMod (p ^ a) × ZMod (p ^ b) → ℝ := fun q =>
    padicAverage p B k (fun α =>
      ‖normalizedResidueSum p B a k γ φ α q.1‖ ^ (2 * triangular (r - 1)) *
        ‖normalizedResidueSum p B b k γ φ α q.2‖ ^
          (2 * Submission.VMVT.criticalIndex k - 2 * triangular (r - 1)))
  have hn : 2 ≤ k - r + 1 := by omega
  have hw : ∀ q, 0 ≤ w q := mixedPairWeight_nonneg p a b ν γ
  have hA : ∀ q, 0 ≤ A q := by
    intro q
    exact padicAverage_nonneg p B k _ fun α =>
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
  have hC : ∀ q, 0 ≤ C q := by
    intro q
    exact padicAverage_nonneg p B k _ fun α =>
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _)
  have hqsum :
      1 / (k - r + 1 : ℝ) + ((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ) = 1 := by
    have hkr : (r : ℝ) ≤ k := by exact_mod_cast (by omega : r ≤ k)
    have hden : 0 < (k : ℝ) - r + 1 := by linarith
    rw [Nat.cast_sub (by omega : r ≤ k)]
    field_simp [ne_of_gt hden]
    ring
  have hkr : (r : ℝ) ≤ k := by exact_mod_cast (by omega : r ≤ k)
  have hden : 0 < (k : ℝ) - r + 1 := by linarith
  have hqnonneg : 0 ≤ 1 / (k - r + 1 : ℝ) := one_div_nonneg.mpr hden.le
  have hq'nonneg : 0 ≤ ((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hden.le
  rw [mixedK_eq_pair_sum p B a b c ν r (Submission.VMVT.criticalIndex k) k γ φ hM]
  calc
    (∑ q : ZMod (p ^ a) × ZMod (p ^ b),
        w q * padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B a k γ φ α q.1‖ ^ (2 * triangular r) *
            ‖normalizedResidueSum p B b k γ φ α q.2‖ ^
              (2 * Submission.VMVT.criticalIndex k - 2 * triangular r))) ≤
      ∑ q, (w q * A q) ^ (1 / (k - r + 1 : ℝ)) *
        (w q * C q) ^ (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        w q * padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B a k γ φ α q.1‖ ^ (2 * triangular r) *
              ‖normalizedResidueSum p B b k γ φ α q.2‖ ^
                (2 * Submission.VMVT.criticalIndex k - 2 * triangular r)) ≤
            w q * (A q ^ (1 / (k - r + 1 : ℝ)) *
              C q ^ (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (padicAverage_holder_split p B a b k r γ φ q.1 q.2 hr hrk) (hw q)
        _ = (w q * A q) ^ (1 / (k - r + 1 : ℝ)) *
            (w q * C q) ^ (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) := by
          rw [Real.mul_rpow (hw q) (hA q), Real.mul_rpow (hw q) (hC q),
            mul_mul_mul_comm,
            ← Real.rpow_add_of_nonneg (hw q) hqnonneg hq'nonneg,
            hqsum, Real.rpow_one]
    _ ≤ (∑ q, w q * A q) ^ (1 / (k - r + 1 : ℝ)) *
        (∑ q, w q * C q) ^ (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) := by
      have hgeom := sum_weighted_geometric_le w A C (k - r + 1) hn hw hA hC
      have hrk' : r ≤ k := hrk.trans (Nat.sub_le k 1)
      simpa [mul_assoc, Nat.cast_sub hrk'] using hgeom
    _ = _ := by
      rw [← mixedK_swapped_eq_pair_sum p B a b c ν (k - r)
        (Submission.VMVT.criticalIndex k) k γ φ hM]
      rw [← mixedK_eq_pair_sum p B a b c ν (r - 1)
        (Submission.VMVT.criticalIndex k) k γ φ hM]

lemma mixedK_holder_split_of_criticalIndex_eq
    (p B a b c ν K k r : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (hK : K = Submission.VMVT.criticalIndex k)
    (hr : 1 ≤ r) (hrk : r ≤ k - 1) :
    mixedK p B a b c ν r K k γ φ ≤
      (mixedK p B b a c ν (k - r) K k γ φ) ^
          (1 / (k - r + 1 : ℝ)) *
        (mixedK p B a b c ν (r - 1) K k γ φ) ^
          (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) := by
  subst K
  exact mixedK_holder_split p B a b c ν k r γ φ hr hrk


lemma mixedK_zero_le_Ures (p B a b c ν K k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) :
    mixedK p B a b c ν 0 K k γ φ ≤ Ures p B b K k γ φ := by
  by_cases hM : massSq γ = 0
  · simp [mixedK, Ures, hM]
  let A : ZMod (p ^ b) → ℝ := fun η =>
    padicAverage p B k (fun α =>
      ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * K))
  have hA : ∀ η, 0 ≤ A η := by
    intro η
    exact padicAverage_nonneg p B k _ fun α => pow_nonneg (norm_nonneg _) _
  have hterm : ∀ ξ : ZMod (p ^ a), ∀ η : ZMod (p ^ b),
      (if ((ξ.val : ℕ) : ZMod (p ^ ν)) = (η.val : ZMod (p ^ ν)) then 0
        else residueMassSq p a γ ξ * residueMassSq p b γ η * A η) ≤
      residueMassSq p a γ ξ * residueMassSq p b γ η * A η := by
    intro ξ η
    split
    · exact mul_nonneg
        (mul_nonneg (residueMassSq_nonneg p a γ ξ)
          (residueMassSq_nonneg p b γ η)) (hA η)
    · exact le_rfl
  have hsum :
      (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
        if ((ξ.val : ℕ) : ZMod (p ^ ν)) = (η.val : ZMod (p ^ ν)) then 0
        else residueMassSq p a γ ξ * residueMassSq p b γ η * A η) ≤
      ∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
        residueMassSq p a γ ξ * residueMassSq p b γ η * A η :=
    Finset.sum_le_sum fun ξ _ => Finset.sum_le_sum fun η _ => hterm ξ η
  have hfull :
      (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
        residueMassSq p a γ ξ * residueMassSq p b γ η * A η) =
      massSq γ * ∑ η : ZMod (p ^ b), residueMassSq p b γ η * A η := by
    calc
      _ = ∑ ξ : ZMod (p ^ a), residueMassSq p a γ ξ *
          (∑ η : ZMod (p ^ b), residueMassSq p b γ η * A η) := by
        apply Finset.sum_congr rfl
        intro ξ hξ
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro η hη
        ring
      _ = _ := by rw [← Finset.sum_mul, sum_residueMassSq]
  rw [mixedK, if_neg hM, Ures, if_neg hM]
  have htri : triangular 0 = 0 := by norm_num [triangular]
  rw [htri]
  simp only [Nat.mul_zero, pow_zero, one_mul, Nat.sub_zero]
  change (massSq γ)⁻¹ ^ 2 * _ ≤ (massSq γ)⁻¹ * ∑ η, residueMassSq p b γ η * A η
  calc
    _ ≤ (massSq γ)⁻¹ ^ 2 *
        (∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
          residueMassSq p a γ ξ * residueMassSq p b γ η * A η) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by
      rw [hfull]
      field_simp [hM]


theorem holder_split_ge_two
    (p k r K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hr : 2 ≤ r) (hrk : r ≤ k - 1)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hcritical : CriticalConcentrationFor p r) :
    ∃ C : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧
      ∀ (threshold : ℕ)
        (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
        (a b : ℕ),
        0 < threshold → ν₀ ≤ witness.ν → triangular r < K →
        δ * witness.θ ≤ a → δ * witness.θ ≤ b →
        r * a ≤ (k - r + 1) * b →
        (k - r + 1) * b ≤ witness.B →
        mixedK p witness.B a b witness.spacingDepth witness.ν r K k
            witness.coeff witness.system ≤
          C * (p : ℝ) ^ (k ^ 2 * witness.ν) *
            ((mixedK p witness.B b (nestedScale k r b) witness.spacingDepth
                witness.ν (k - r) K k witness.coeff witness.system) ^
                (1 / (k - r + 1 : ℝ)) *
              (mixedK p witness.B (nestedScale k r b) b witness.spacingDepth
                witness.ν (r - 1) K k witness.coeff witness.system) ^
                (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ))) := by
  obtain ⟨C, ν₀, hC, hextract⟩ := nested_congruence_extraction
    p k r K N Λ ε τ δ μ (by omega) hrk hierarchy hcritical
  refine ⟨C, ν₀, hC, ?_⟩
  intro threshold witness a b hthreshold hν hRK ha hb hab hB
  have hextracted := hextract threshold witness a b hthreshold hν hRK ha hb hab hB
  have hholder :
      mixedK p witness.B (nestedScale k r b) b witness.spacingDepth witness.ν
          r K k witness.coeff witness.system ≤
        (mixedK p witness.B b (nestedScale k r b) witness.spacingDepth
          witness.ν (k - r) K k witness.coeff witness.system) ^
            (1 / (k - r + 1 : ℝ)) *
        (mixedK p witness.B (nestedScale k r b) b witness.spacingDepth
          witness.ν (r - 1) K k witness.coeff witness.system) ^
            (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) := by
    exact mixedK_holder_split_of_criticalIndex_eq p witness.B (nestedScale k r b) b
      witness.spacingDepth witness.ν K k r witness.coeff witness.system
      hierarchy.criticalIndex_eq (by omega) hrk
  exact hextracted.trans (mul_le_mul_of_nonneg_left hholder
    (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg p) _)))

theorem holder_split_one
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hcritical : CriticalConcentrationFor p 1) :
    ∃ C : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧
      ∀ (threshold : ℕ)
        (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
        (a b : ℕ),
        0 < threshold → ν₀ ≤ witness.ν → triangular 1 < K →
        δ * witness.θ ≤ a → δ * witness.θ ≤ b →
        a ≤ k * b → k * b ≤ witness.B →
        mixedK p witness.B a b witness.spacingDepth witness.ν 1 K k
            witness.coeff witness.system ≤
          C * (p : ℝ) ^ (k ^ 2 * witness.ν) *
            ((mixedK p witness.B b (k * b) witness.spacingDepth witness.ν
                (k - 1) K k witness.coeff witness.system) ^ (1 / (k : ℝ)) *
              (Ures p witness.B b K k witness.coeff witness.system) ^
                (1 - 1 / (k : ℝ))) := by
  have hkdegree := hierarchy.degree_ge_two
  have hkone : 1 ≤ k := by omega
  have hrk : 1 ≤ k - 1 := by omega
  obtain ⟨C, ν₀, hC, hextract⟩ := nested_congruence_extraction
    p k 1 K N Λ ε τ δ μ le_rfl hrk hierarchy hcritical
  refine ⟨C, ν₀, hC, ?_⟩
  intro threshold witness a b hthreshold hν hRK ha hb hab hB
  have hextracted := hextract threshold witness a b hthreshold hν hRK ha hb
    (by simpa only [Nat.one_mul, Nat.sub_add_cancel hkone] using hab)
    (by simpa only [Nat.sub_add_cancel hkone] using hB)
  have hscale : nestedScale k 1 b = k * b := by
    unfold nestedScale
    rw [Nat.sub_add_cancel hkone, Nat.cast_one, div_one, Nat.ceil_natCast]
  have hholder :
      mixedK p witness.B (nestedScale k 1 b) b witness.spacingDepth witness.ν
          1 K k witness.coeff witness.system ≤
        (mixedK p witness.B b (nestedScale k 1 b) witness.spacingDepth
          witness.ν (k - 1) K k witness.coeff witness.system) ^
            (1 / (k - 1 + 1 : ℝ)) *
        (mixedK p witness.B (nestedScale k 1 b) b witness.spacingDepth
          witness.ν 0 K k witness.coeff witness.system) ^
            (((k - 1 : ℕ) : ℝ) / (k - 1 + 1 : ℝ)) := by
    simpa only [Nat.sub_self, Nat.cast_one] using
      (mixedK_holder_split_of_criticalIndex_eq p witness.B (nestedScale k 1 b) b
        witness.spacingDepth witness.ν K k 1 witness.coeff witness.system
        hierarchy.criticalIndex_eq le_rfl hrk)
  have hzero := mixedK_zero_le_Ures p witness.B (nestedScale k 1 b) b
    witness.spacingDepth witness.ν K k witness.coeff witness.system
  have hkpos : (0 : ℝ) < k := by exact_mod_cast
    (lt_of_lt_of_le (by norm_num : 0 < 2) hierarchy.degree_ge_two)
  have hq : (((k - 1 : ℕ) : ℝ) / (k - 1 + 1 : ℝ)) = 1 - 1 / (k : ℝ) := by
    rw [Nat.cast_sub hkone]
    field_simp [ne_of_gt hkpos]
    ring
  have hden : 0 < (k : ℝ) - 1 + 1 := by linarith
  have hqnonneg : 0 ≤ ((k - 1 : ℕ) : ℝ) / (k - 1 + 1 : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hden.le
  have hzeroPow :
      (mixedK p witness.B (nestedScale k 1 b) b witness.spacingDepth witness.ν
        0 K k witness.coeff witness.system) ^
          (((k - 1 : ℕ) : ℝ) / (k - 1 + 1 : ℝ)) ≤
      (Ures p witness.B b K k witness.coeff witness.system) ^
          (1 - 1 / (k : ℝ)) := by
    rw [← hq]
    exact Real.rpow_le_rpow
      (mixedK_nonneg p witness.B (nestedScale k 1 b) b witness.spacingDepth
        witness.ν 0 K k witness.coeff witness.system)
      hzero hqnonneg
  have hsplit :
      mixedK p witness.B (nestedScale k 1 b) b witness.spacingDepth witness.ν
          1 K k witness.coeff witness.system ≤
        (mixedK p witness.B b (k * b) witness.spacingDepth witness.ν
          (k - 1) K k witness.coeff witness.system) ^ (1 / (k : ℝ)) *
        (Ures p witness.B b K k witness.coeff witness.system) ^
          (1 - 1 / (k : ℝ)) := by
    calc
      _ ≤ (mixedK p witness.B b (nestedScale k 1 b) witness.spacingDepth
            witness.ν (k - 1) K k witness.coeff witness.system) ^
              (1 / (k - 1 + 1 : ℝ)) *
          (mixedK p witness.B (nestedScale k 1 b) b witness.spacingDepth
            witness.ν 0 K k witness.coeff witness.system) ^
              (((k - 1 : ℕ) : ℝ) / (k - 1 + 1 : ℝ)) := hholder
      _ ≤ (mixedK p witness.B b (nestedScale k 1 b) witness.spacingDepth
            witness.ν (k - 1) K k witness.coeff witness.system) ^
              (1 / (k - 1 + 1 : ℝ)) *
          (Ures p witness.B b K k witness.coeff witness.system) ^
              (1 - 1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hzeroPow (Real.rpow_nonneg
          (mixedK_nonneg p witness.B b (nestedScale k 1 b) witness.spacingDepth
            witness.ν (k - 1) K k witness.coeff witness.system) _)
      _ = _ := by
        rw [hscale]
        congr 2
        rw [show (k - 1 + 1 : ℝ) = (k : ℝ) by ring]
  exact hextracted.trans (mul_le_mul_of_nonneg_left hsplit
    (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg p) _)))


lemma normalized_geometric_transfer
    (x y z A D e f q q' α : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hA : 0 ≤ A) (hD : 0 < D)
    (he : 0 ≤ e)
    (hraw : x ≤ A * (y ^ q * z ^ q'))
    (hqsum : q + q' = 1) (hzexp : q' * e = f * α) :
    (x / D) ^ e ≤
      A ^ e * ((y / D) ^ e) ^ q * ((z / D) ^ f) ^ α := by
  have hYD : 0 ≤ y / D := div_nonneg hy hD.le
  have hZD : 0 ≤ z / D := div_nonneg hz hD.le
  have hDq : 0 < D ^ q := Real.rpow_pos_of_pos hD q
  have hDq' : 0 < D ^ q' := Real.rpow_pos_of_pos hD q'
  have hDprod : D ^ q * D ^ q' = D := by
    rw [← Real.rpow_add hD, hqsum, Real.rpow_one]
  have hratio : x / D ≤ A * (y / D) ^ q * (z / D) ^ q' := by
    calc
      x / D ≤ (A * (y ^ q * z ^ q')) / D :=
        div_le_div_of_nonneg_right hraw hD.le
      _ = A * (y / D) ^ q * (z / D) ^ q' := by
        rw [Real.div_rpow hy hD.le, Real.div_rpow hz hD.le]
        field_simp [hD.ne', hDq.ne', hDq'.ne']
        calc
          A * y ^ q * z ^ q' * D ^ q * D ^ q' =
              A * y ^ q * z ^ q' * (D ^ q * D ^ q') := by ring
          _ = A * y ^ q * z ^ q' * D := by rw [hDprod]
  calc
    (x / D) ^ e ≤ (A * (y / D) ^ q * (z / D) ^ q') ^ e :=
      Real.rpow_le_rpow (div_nonneg hx hD.le) hratio he
    _ = A ^ e * ((y / D) ^ e) ^ q * ((z / D) ^ f) ^ α := by
      rw [Real.mul_rpow (mul_nonneg hA (Real.rpow_nonneg hYD q))
          (Real.rpow_nonneg hZD q'),
        Real.mul_rpow hA (Real.rpow_nonneg hYD q),
        ← Real.rpow_mul hYD q e, mul_comm q e, Real.rpow_mul hYD e q,
        ← Real.rpow_mul hZD q' e, hzexp, Real.rpow_mul hZD f α]


lemma normalizationExponent_swap {k r : ℕ} (hrk : r ≤ k) :
    ((k - 1 : ℕ) : ℝ) / (((k - r) * (k - (k - r)) : ℕ) : ℝ) =
      ((k - 1 : ℕ) : ℝ) / ((r * (k - r) : ℕ) : ℝ) := by
  rw [Nat.sub_sub_self hrk, Nat.mul_comm]

lemma normalizationExponent_predecessor_identity {k r : ℕ}
    (hr : 2 ≤ r) (hrk : r ≤ k - 1) :
    (((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)) *
        (((k - 1 : ℕ) : ℝ) / ((r * (k - r) : ℕ) : ℝ)) =
      (((k - 1 : ℕ) : ℝ) / (((r - 1) * (k - (r - 1)) : ℕ) : ℝ)) *
        (1 - 1 / (r : ℝ)) := by
  have hrk' : r ≤ k := by omega
  have hkr : 0 < k - r := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hkrpos : (0 : ℝ) < k - r := by exact_mod_cast hkr
  have hkrrpos : (0 : ℝ) < k - r + 1 := by linarith
  have hrmpos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < r - 1)
  have hrmreal : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hpred : k - (r - 1) = k - r + 1 := by omega
  rw [hpred]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hrk', Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ r)]
  field_simp [hrpos.ne', hkrpos.ne', hkrrpos.ne', hrmpos.ne', hrmreal.ne']


lemma LargeWitness.restricted_ratio_le
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold b : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (hB : 2 * k * b ≤ witness.B) :
    Ures p witness.B b K k witness.coeff witness.system /
        ((p : ℝ) ^ (Λ * witness.H) *
          Ures p witness.B witness.H K k witness.coeff witness.system) ≤
      (p : ℝ) ^ (k ^ 2 * witness.ν) *
        ((p : ℝ) ^ (-(b : ℝ))) ^ Λ := by
  have hkdegree := hierarchy.degree_ge_two
  have hkNat : 0 < k := by omega
  have hk : (0 : ℝ) < k := by exact_mod_cast hkNat
  have hkge : (2 : ℝ) ≤ k := by exact_mod_cast hierarchy.degree_ge_two
  have hceil : (witness.B : ℝ) / k ≤ witness.H := by
    rw [witness.height_eq]
    exact Nat.le_ceil _
  have hBH : (witness.B : ℝ) ≤ k * witness.H := by
    have hBH' := (div_le_iff₀ hk).mp hceil
    simpa [mul_comm] using hBH'
  have hBreal : (2 : ℝ) * k * b ≤ witness.B := by exact_mod_cast hB
  have h2bH : (2 : ℝ) * b ≤ witness.H := by nlinarith
  have hbterminal : (b : ℝ) ≤ (1 - δ) * witness.H := by
    have hH : (0 : ℝ) ≤ witness.H := by positivity
    nlinarith [hierarchy.delta_lt_half]
  let admissible : RestrictedAdmissible p witness.spacingDepth k witness.B b witness.H
      K ε τ δ witness.coeff witness.system := {
    toBaseAdmissible := witness.admissible
    epsilon_pos := hierarchy.epsilon_pos
    tau_pos := hierarchy.tau_pos
    tau_lt_delta := hierarchy.tau_lt_delta
    delta_lt_one := hierarchy.delta_lt_half.trans (by norm_num)
    height_eq := witness.height_eq
    depth_large := witness.spacing
    restricted_depth := hbterminal
    terminalMean_pos := witness.restrictedMean_pos }
  have hUb := witness.uniformRestricted b witness.spacingDepth witness.coeff
    witness.system admissible
  have hbHreal : (b : ℝ) ≤ witness.H := by
    have hfactor : 1 - δ ≤ (1 : ℝ) := by
      have hδ : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
      linarith
    apply hbterminal.trans
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hfactor
      (show (0 : ℝ) ≤ witness.H by positivity)
  have hbH : b ≤ witness.H := by exact_mod_cast hbHreal
  let E : ℝ := ((witness.H - b : ℕ) : ℝ) * (Λ + ε) - Λ * witness.H
  let D : ℝ := (p : ℝ) ^ (Λ * witness.H) *
    Ures p witness.B witness.H K k witness.coeff witness.system
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hp _)
    witness.restrictedMean_pos
  have hratio : Ures p witness.B b K k witness.coeff witness.system / D ≤
      (p : ℝ) ^ E := by
    apply (div_le_iff₀ hD).2
    calc
      Ures p witness.B b K k witness.coeff witness.system ≤
          (((p : ℝ) ^ (witness.H - b)) : ℝ) ^ (Λ + ε) *
            Ures p witness.B witness.H K k witness.coeff witness.system := hUb
      _ = (p : ℝ) ^ E * D := by
        dsimp [E, D]
        rw [← Real.rpow_natCast (p : ℝ) (witness.H - b),
          ← Real.rpow_mul (le_of_lt hp), ← mul_assoc,
          ← Real.rpow_add hp]
        congr 2
        ring
  have hνlower : 4 * ε * witness.H / Λ ≤ witness.ν := by
    rw [witness.nu_eq]
    exact Nat.le_ceil _
  have hεHν : ε * witness.H ≤ (k : ℝ) ^ 2 * witness.ν := by
    have hΛk : Λ ≤ (k : ℝ) ^ 2 := by
      calc
        Λ ≤ K := hierarchy.lambda_le_critical
        _ = Submission.VMVT.criticalIndex k := by
          exact_mod_cast hierarchy.criticalIndex_eq
        _ ≤ (k : ℝ) ^ 2 := by
          rw [Submission.VMVT.criticalIndex_cast]
          have hkone : (1 : ℝ) ≤ k := by linarith
          nlinarith
    have hΛ : 0 < Λ := hierarchy.lambda_pos
    have hνnonneg : (0 : ℝ) ≤ witness.ν := by positivity
    have hmain : 4 * ε * witness.H ≤ Λ * witness.ν := by
      have hmain' := (div_le_iff₀ hΛ).mp hνlower
      simpa [mul_comm] using hmain'
    nlinarith [mul_le_mul_of_nonneg_right hΛk hνnonneg]
  have hE : E ≤ (k : ℝ) ^ 2 * witness.ν - (b : ℝ) * Λ := by
    dsimp [E]
    rw [Nat.cast_sub hbH]
    have hbnonneg : (0 : ℝ) ≤ b := by positivity
    have hε : 0 ≤ ε := hierarchy.epsilon_pos.le
    nlinarith [mul_nonneg hbnonneg hε]
  have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hpow := Real.rpow_le_rpow_of_exponent_le hpone hE
  calc
    Ures p witness.B b K k witness.coeff witness.system /
        ((p : ℝ) ^ (Λ * witness.H) *
          Ures p witness.B witness.H K k witness.coeff witness.system) =
        Ures p witness.B b K k witness.coeff witness.system / D := rfl
    _ ≤ (p : ℝ) ^ E := hratio
    _ ≤ (p : ℝ) ^ ((k : ℝ) ^ 2 * witness.ν - (b : ℝ) * Λ) := hpow
    _ = (p : ℝ) ^ (k ^ 2 * witness.ν) *
        ((p : ℝ) ^ (-(b : ℝ))) ^ Λ := by
      rw [show ((k : ℝ) ^ 2 * witness.ν : ℝ) = (k ^ 2 * witness.ν : ℕ) by
        push_cast
        ring]
      rw [← Real.rpow_natCast (p : ℝ) (k ^ 2 * witness.ν),
        ← Real.rpow_mul (le_of_lt hp), ← Real.rpow_add hp]
      congr 1
      ring_nf


theorem normalized_holder_split_ge_two
    (p k r K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hr : 2 ≤ r) (hrk : r ≤ k - 1)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hcritical : CriticalConcentrationFor p r) :
    ∃ C : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧
      ∀ (threshold : ℕ)
        (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
        (a b : ℕ),
        0 < threshold → ν₀ ≤ witness.ν → triangular r < K →
        δ * witness.θ ≤ a → δ * witness.θ ≤ b →
        r * a ≤ (k - r + 1) * b →
        (k - r + 1) * b ≤ witness.B →
        normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
            r K k Λ witness.coeff witness.system ≤
          C * (p : ℝ) ^ (k ^ 2 * witness.ν) *
            ((normalizedK p witness.B witness.H b (nestedScale k r b)
                witness.spacingDepth witness.ν (k - r) K k Λ witness.coeff
                witness.system) ^ (1 / (k - r + 1 : ℝ)) *
              (normalizedK p witness.B witness.H (nestedScale k r b) b
                witness.spacingDepth witness.ν (r - 1) K k Λ witness.coeff
                witness.system) ^ (1 - 1 / (r : ℝ))) := by
  obtain ⟨C, ν₀, hC, hsplit⟩ := holder_split_ge_two
    p k r K N Λ ε τ δ μ hr hrk hierarchy hcritical
  refine ⟨max 1 C, ν₀, by positivity, ?_⟩
  intro threshold witness a b hthreshold hν hRK ha hb hab hB
  have hraw₀ := hsplit threshold witness a b hthreshold hν hRK ha hb hab hB
  let x := mixedK p witness.B a b witness.spacingDepth witness.ν r K k
    witness.coeff witness.system
  let y := mixedK p witness.B b (nestedScale k r b) witness.spacingDepth
    witness.ν (k - r) K k witness.coeff witness.system
  let z := mixedK p witness.B (nestedScale k r b) b witness.spacingDepth
    witness.ν (r - 1) K k witness.coeff witness.system
  let P : ℝ := (p : ℝ) ^ (k ^ 2 * witness.ν)
  let A : ℝ := max 1 C * P
  let D : ℝ := (p : ℝ) ^ (Λ * witness.H) *
    Ures p witness.B witness.H K k witness.coeff witness.system
  let e : ℝ := ((k - 1 : ℕ) : ℝ) / ((r * (k - r) : ℕ) : ℝ)
  let f : ℝ := ((k - 1 : ℕ) : ℝ) / (((r - 1) * (k - (r - 1)) : ℕ) : ℝ)
  let q : ℝ := 1 / (k - r + 1 : ℝ)
  let q' : ℝ := ((k - r : ℕ) : ℝ) / (k - r + 1 : ℝ)
  let α : ℝ := 1 - 1 / (r : ℝ)
  have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hP : 1 ≤ P := by dsimp [P]; exact one_le_pow₀ hpone
  have hAone : 1 ≤ A := by
    dsimp [A]
    simpa only [one_mul] using
      mul_le_mul (le_max_left 1 C) hP (by norm_num) (by positivity)
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    witness.restrictedMean_pos
  have hx : 0 ≤ x := mixedK_nonneg p witness.B a b witness.spacingDepth
    witness.ν r K k witness.coeff witness.system
  have hy : 0 ≤ y := mixedK_nonneg p witness.B b (nestedScale k r b)
    witness.spacingDepth witness.ν (k - r) K k witness.coeff witness.system
  have hz : 0 ≤ z := mixedK_nonneg p witness.B (nestedScale k r b) b
    witness.spacingDepth witness.ν (r - 1) K k witness.coeff witness.system
  have heIcc := normalizationExponent_mem_Icc (show 1 ≤ r by omega) hrk
  have hraw : x ≤ A * (y ^ q * z ^ q') := by
    calc
      x ≤ C * P * (y ^ q * z ^ q') := by
        simpa [x, y, z, P, q, q'] using hraw₀
      _ ≤ max 1 C * P * (y ^ q * z ^ q') := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by linarith))
          (mul_nonneg (Real.rpow_nonneg hy q) (Real.rpow_nonneg hz q'))
      _ = A * (y ^ q * z ^ q') := rfl
  have hqsum : q + q' = 1 := by
    dsimp [q, q']
    have hkr : (r : ℝ) ≤ k := by exact_mod_cast (by omega : r ≤ k)
    have hden : 0 < (k : ℝ) - r + 1 := by linarith
    rw [Nat.cast_sub (by omega : r ≤ k)]
    field_simp [hden.ne']
    ring
  have hzexp : q' * e = f * α := by
    exact normalizationExponent_predecessor_identity hr hrk
  have htransfer := normalized_geometric_transfer x y z A D e f q q' α
    hx hy hz (zero_le_one.trans hAone) hD heIcc.1 hraw hqsum hzexp
  have htail : 0 ≤ ((y / D) ^ e) ^ q * ((z / D) ^ f) ^ α :=
    mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (div_nonneg hy hD.le) e) q)
      (Real.rpow_nonneg (Real.rpow_nonneg (div_nonneg hz hD.le) f) α)
  have hcoefficient : A ^ e ≤ A := Real.rpow_le_self_of_one_le hAone heIcc.2
  have hbound : (x / D) ^ e ≤
      A * (((y / D) ^ e) ^ q * ((z / D) ^ f) ^ α) :=
    htransfer.trans (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcoefficient htail)
  have heswap :
      ((k - 1 : ℕ) : ℝ) /
          (((k - r : ℕ) : ℝ) * ((k : ℝ) - ((k - r : ℕ) : ℝ))) = e := by
    simpa only [e, Nat.cast_mul, Nat.cast_sub (Nat.sub_le k r)] using
      (normalizationExponent_swap (by omega : r ≤ k))
  simpa [normalizedK, x, y, z, P, A, D, e, f, q, α, hD.ne', heswap,
    mul_assoc] using hbound

theorem normalized_holder_split_one
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hcritical : CriticalConcentrationFor p 1) :
    ∃ C : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧
      ∀ (threshold : ℕ)
        (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
        (a b : ℕ),
        0 < threshold → ν₀ ≤ witness.ν → triangular 1 < K →
        δ * witness.θ ≤ a → δ * witness.θ ≤ b →
        a ≤ k * b → 2 * k * b ≤ witness.B →
        normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
            1 K k Λ witness.coeff witness.system ≤
          C * (p : ℝ) ^ (2 * k ^ 2 * witness.ν) *
            (normalizedK p witness.B witness.H b (k * b) witness.spacingDepth
              witness.ν (k - 1) K k Λ witness.coeff witness.system) ^
                (1 / (k : ℝ)) *
            ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ * (1 - 1 / (k : ℝ))) := by
  obtain ⟨C, ν₀, hC, hsplit⟩ := holder_split_one
    p k K N Λ ε τ δ μ hierarchy hcritical
  refine ⟨C, ν₀, hC, ?_⟩
  intro threshold witness a b hthreshold hν hRK ha hb hab hB
  have hkdegree := hierarchy.degree_ge_two
  have hkone : 1 ≤ k := by omega
  have hkb : k * b ≤ 2 * k * b := by nlinarith
  have hraw₀ := hsplit threshold witness a b hthreshold hν hRK ha hb hab
    (hkb.trans hB)
  let x := mixedK p witness.B a b witness.spacingDepth witness.ν 1 K k
    witness.coeff witness.system
  let y := mixedK p witness.B b (k * b) witness.spacingDepth witness.ν
    (k - 1) K k witness.coeff witness.system
  let z := Ures p witness.B b K k witness.coeff witness.system
  let P : ℝ := (p : ℝ) ^ (k ^ 2 * witness.ν)
  let D : ℝ := (p : ℝ) ^ (Λ * witness.H) *
    Ures p witness.B witness.H K k witness.coeff witness.system
  let q : ℝ := 1 / (k : ℝ)
  let q' : ℝ := 1 - 1 / (k : ℝ)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hP : 1 ≤ P := by dsimp [P]; exact one_le_pow₀ hpone
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hp _)
    witness.restrictedMean_pos
  have hx : 0 ≤ x := mixedK_nonneg p witness.B a b witness.spacingDepth
    witness.ν 1 K k witness.coeff witness.system
  have hy : 0 ≤ y := mixedK_nonneg p witness.B b (k * b) witness.spacingDepth
    witness.ν (k - 1) K k witness.coeff witness.system
  have hz : 0 ≤ z := Ures_nonneg p witness.B b K k witness.coeff witness.system
  have hqnonneg : 0 ≤ q := by dsimp [q]; positivity
  have hq'nonneg : 0 ≤ q' := by
    dsimp [q']
    have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast hkone
    have hkpos : (0 : ℝ) < k := by linarith
    have := (div_le_one₀ hkpos).2 hkreal
    linarith
  have hq'le : q' ≤ 1 := by
    dsimp [q']
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have hqsum : q + q' = 1 := by dsimp [q, q']; ring
  have hraw : x ≤ (C * P) * (y ^ q * z ^ q') := by
    simpa [x, y, z, P, q, q', mul_assoc] using hraw₀
  have htransfer := normalized_geometric_transfer x y z (C * P) D 1 1 q q' q'
    hx hy hz (mul_nonneg hC (zero_le_one.trans hP)) hD (by norm_num) hraw hqsum
      (by ring)
  have hratio := witness.restricted_ratio_le hB
  have hratioPow : (z / D) ^ q' ≤
      (P * ((p : ℝ) ^ (-(b : ℝ))) ^ Λ) ^ q' := by
    exact Real.rpow_le_rpow (div_nonneg hz hD.le)
      (by simpa [z, D, P] using hratio) hq'nonneg
  have hPpow : P ^ q' ≤ P := Real.rpow_le_self_of_one_le hP hq'le
  have hdecay : 0 ≤ ((p : ℝ) ^ (-(b : ℝ))) ^ Λ :=
    Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _
  have hratioBound : (z / D) ^ q' ≤
      P * ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ * q') := by
    calc
      (z / D) ^ q' ≤ (P * ((p : ℝ) ^ (-(b : ℝ))) ^ Λ) ^ q' := hratioPow
      _ = P ^ q' * (((p : ℝ) ^ (-(b : ℝ))) ^ Λ) ^ q' := by
        rw [Real.mul_rpow (zero_le_one.trans hP) hdecay]
      _ ≤ P * (((p : ℝ) ^ (-(b : ℝ))) ^ Λ) ^ q' :=
        mul_le_mul_of_nonneg_right hPpow (Real.rpow_nonneg hdecay q')
      _ = P * ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ * q') := by
        rw [Real.rpow_mul (Real.rpow_nonneg (by positivity) _) Λ q']
  have hnormalized : (x / D) ≤
      C * P * ((y / D) ^ q) *
        (P * ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ * q')) := by
    have htransfer' : x / D ≤ C * P * ((y / D) ^ q * (z / D) ^ q') := by
      simpa [mul_assoc] using htransfer
    calc
      x / D ≤ C * P * ((y / D) ^ q * (z / D) ^ q') := htransfer'
      _ ≤ C * P * ((y / D) ^ q *
          (P * ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ * q'))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hratioBound
            (Real.rpow_nonneg (div_nonneg hy hD.le) q))
          (mul_nonneg hC (zero_le_one.trans hP))
      _ = C * P * ((y / D) ^ q) *
          (P * ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ * q')) := by ring
  have heOne :
      ((k - 1 : ℕ) : ℝ) / ((1 * (k - 1) : ℕ) : ℝ) = 1 := by
    simp only [Nat.one_mul]
    exact div_self (by exact_mod_cast (show k - 1 ≠ 0 by omega))
  have heOneReal : ((k - 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) = 1 := by
    simpa only [Nat.one_mul] using heOne
  have heSwap :
      ((k - 1 : ℕ) : ℝ) /
          (((k - 1 : ℕ) : ℝ) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ))) = 1 := by
    calc
      _ = ((k - 1 : ℕ) : ℝ) / ((1 * (k - 1) : ℕ) : ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_sub (Nat.sub_le k 1)] using
          (normalizationExponent_swap (k := k) (r := 1) hkone)
      _ = 1 := heOne
  have hPP : P * P = (p : ℝ) ^ (2 * k ^ 2 * witness.ν) := by
    dsimp [P]
    rw [← pow_add]
    congr 2
    ring
  rw [← hPP]
  simpa [normalizedK, x, y, D, q, q', hD.ne', heOne, heOneReal, heSwap, mul_assoc,
    mul_left_comm] using hnormalized


lemma LargeWitness.degree_lt_delta_mul_theta
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (hthreshold : 0 < threshold) :
    (k : ℝ) < δ * witness.θ := by
  have hBpos : 0 < witness.B := hthreshold.trans_le witness.threshold_le
  have hdepth := witness.depth_mul_epsilon_sq_lt_nu hthreshold
  have hνposReal : (0 : ℝ) < witness.ν := by
    have hleft : 0 < (witness.B : ℝ) * ε ^ 2 := by
      exact mul_pos (by exact_mod_cast hBpos) (sq_pos_of_pos hierarchy.epsilon_pos)
    exact hleft.trans hdepth
  have hνone : (1 : ℝ) ≤ witness.ν := by
    exact_mod_cast (show 1 ≤ witness.ν by exact_mod_cast hνposReal)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast
    (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two)
  have hδpos : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hδone : δ < 1 := hierarchy.delta_lt_half.trans (by norm_num)
  have hextract := witness.extraction_scale
  have hkν : (k : ℝ) ≤ k * witness.ν := by nlinarith
  have hθpos : 0 < (witness.θ : ℝ) := by nlinarith [hextract]
  have hδsq : δ ^ 2 < δ := by nlinarith
  have hδθ := mul_lt_mul_of_pos_right hδsq hθpos
  nlinarith

lemma nestedScale_predecessor_admissible
    {k r b : ℕ} {d : ℝ} (hk : 2 ≤ k) (hr : 2 ≤ r) (hrk : r ≤ k - 1)
    (hdk : (k : ℝ) < d) (hb : (k : ℝ) * d ≤ b) :
    d ≤ nestedScale k r b ∧
      (r - 1) * nestedScale k r b ≤ (k - (r - 1) + 1) * b := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrkReal : (r : ℝ) ≤ k := by exact_mod_cast (by omega : r ≤ k)
  have hkReal : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hbnonneg : (0 : ℝ) ≤ b := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hdpos : 0 < d := hkpos.trans hdk
  let n : ℕ := (k - r + 1) * b
  let s : ℕ := nestedScale k r b
  have hnnonneg : (0 : ℝ) ≤ n := by positivity
  have hsLower : (n : ℝ) / r ≤ s := by
    dsimp [s, nestedScale, n]
    exact Nat.le_ceil _
  have hsUpper : (s : ℝ) < (n : ℝ) / r + 1 := by
    dsimp [s, nestedScale, n]
    exact Nat.ceil_lt_add_one (div_nonneg (by positivity) hrpos.le)
  have hdb : d * k ≤ b := by simpa [mul_comm] using hb
  have hdn : d * r ≤ n := by
    dsimp [n]
    push_cast
    have hcoef : (1 : ℝ) ≤ k - r + 1 := by
      have : (r : ℝ) ≤ k := hrkReal
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hcoef hbnonneg]
  have hdle : d ≤ (n : ℝ) / r := (le_div_iff₀ hrpos).2 (by simpa [mul_comm] using hdn)
  constructor
  · exact hdle.trans hsLower
  · have hsbig : (r : ℝ) * (r - 2) ≤ (k + 1) * b := by
      have hbge : (k : ℝ) ≤ b := by nlinarith
      have hrupper : (r : ℝ) ≤ k := hrkReal
      have hr2non : (0 : ℝ) ≤ r - 2 := by
        have hrReal : (2 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      have hr2le : (r : ℝ) - 2 ≤ k + 1 := by linarith
      calc
        (r : ℝ) * (r - 2) ≤ k * (k + 1) :=
          mul_le_mul hrupper hr2le hr2non (by linarith)
        _ ≤ b * (k + 1) :=
          mul_le_mul_of_nonneg_right hbge (by linarith)
        _ = (k + 1) * b := by ring
    have hsScaled : (r : ℝ) * s < n + r := by
      calc
        (r : ℝ) * s < r * ((n : ℝ) / r + 1) :=
          mul_lt_mul_of_pos_left hsUpper hrpos
        _ = n + r := by field_simp
    have htargetReal : ((r - 1) * s : ℕ) < (k - (r - 1) + 1) * b + 1 := by
      have hpred : (k - (r - 1) + 1 : ℕ) = k - r + 2 := by omega
      rw [hpred]
      apply_mod_cast (show (((r - 1) * s : ℕ) : ℝ) <
        (((k - r + 2) * b + 1 : ℕ) : ℝ) from ?_)
      push_cast
      dsimp [n] at hsScaled
      push_cast at hsScaled
      rw [Nat.cast_sub (by omega : r ≤ k)] at hsScaled ⊢
      rw [Nat.cast_sub (by omega : 1 ≤ r)] at ⊢
      nlinarith
    simpa only [s, Nat.lt_add_one_iff] using htargetReal


lemma normalizedK_nonneg (p B H a b c ν r K k : ℕ) [Fact p.Prime] (Λ : ℝ)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) :
    0 ≤ normalizedK p B H a b c ν r K k Λ γ φ := by
  unfold normalizedK
  dsimp only
  split
  · exact le_rfl
  · exact Real.rpow_nonneg
      (div_nonneg (mixedK_nonneg p B a b c ν r K k γ φ)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (Ures_nonneg p B H K k γ φ))) _

def multigradeWeight (k j : ℕ) : ℝ := (j : ℝ) / (k - j + 1 : ℝ)

def multigradeMean
    (p B H c ν K k : ℕ) [Fact p.Prime] (Λ : ℝ)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (b j : ℕ) : ℝ :=
  normalizedK p B H b (nestedScale k j b) c ν (k - j) K k Λ γ φ

structure UniformNormalizedBranches
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (C : ℝ) (ν₀ : ℕ) : Prop where
  constant_one : 1 ≤ C
  rank_one : ∀ (threshold : ℕ)
      (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
      (a b : ℕ),
      0 < threshold → ν₀ ≤ witness.ν →
      δ * witness.θ ≤ a → δ * witness.θ ≤ b →
      a ≤ k * b → 2 * k * b ≤ witness.B →
      normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
          1 K k Λ witness.coeff witness.system ≤
        C * (p : ℝ) ^ (2 * k ^ 2 * witness.ν) *
          (multigradeMean p witness.B witness.H witness.spacingDepth witness.ν
            K k Λ witness.coeff witness.system b 1) ^ (1 / (k : ℝ)) *
          ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ * (1 - 1 / (k : ℝ)))
  higher_rank : ∀ (s : ℕ), 2 ≤ s → s ≤ k - 1 →
      ∀ (threshold : ℕ)
        (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
        (a b : ℕ),
        0 < threshold → ν₀ ≤ witness.ν →
        δ * witness.θ ≤ a → δ * witness.θ ≤ b →
        s * a ≤ (k - s + 1) * b → 2 * k * b ≤ witness.B →
        normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
            s K k Λ witness.coeff witness.system ≤
          C * (p : ℝ) ^ (k ^ 2 * witness.ν) *
            ((multigradeMean p witness.B witness.H witness.spacingDepth witness.ν
                K k Λ witness.coeff witness.system b s) ^
                (1 / (k - s + 1 : ℝ)) *
              (normalizedK p witness.B witness.H (nestedScale k s b) b
                witness.spacingDepth witness.ν (s - 1) K k Λ witness.coeff
                witness.system) ^ (1 - 1 / (s : ℝ)))

set_option maxHeartbeats 1200000 in
theorem multigrade_product_bound
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ}
    {C : ℝ} {ν₀ : ℕ}
    (branches : UniformNormalizedBranches p k K N Λ ε τ δ μ hierarchy C ν₀)
    (r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k - 1)
    (threshold : ℕ)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (a b : ℕ)
    (hthreshold : 0 < threshold) (hν : ν₀ ≤ witness.ν)
    (ha : δ * witness.θ ≤ a) (hb : (k : ℝ) * δ * witness.θ ≤ b)
    (hab : r * a ≤ (k - r + 1) * b) (hB : 2 * k * b ≤ witness.B) :
    normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
        r K k Λ witness.coeff witness.system ≤
      C ^ r * (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
        ((p : ℝ) ^ (-(b : ℝ))) ^
          (((1 - 1 / (k : ℝ)) * Λ) / r) *
        ∏ j ∈ Finset.Icc 1 r,
          (multigradeMean p witness.B witness.H witness.spacingDepth witness.ν
            K k Λ witness.coeff witness.system b j) ^
              (multigradeWeight k j / r) := by
  induction r using Nat.case_strong_induction_on generalizing a with
  | zero => omega
  | succ r ih =>
      by_cases hrzero : r = 0
      · subst r
        have hb' : δ * witness.θ ≤ b := by
          have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkreal
          nlinarith
        have hone := branches.rank_one threshold witness a b hthreshold hν ha hb'
          (by simpa only [Nat.zero_add, Nat.one_mul,
              Nat.sub_add_cancel (show 1 ≤ k by omega)]
            using hab) hB
        have hscaleOne : nestedScale k 1 b = k * b := by
          unfold nestedScale
          rw [Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.cast_one, div_one,
            Nat.ceil_natCast]
        have hweightOne : multigradeWeight k 1 = 1 / (k : ℝ) := by
          unfold multigradeWeight
          norm_num
        have hdecay : ((1 - 1 / (k : ℝ)) * Λ) / (1 : ℕ) =
            Λ * (1 - 1 / (k : ℝ)) := by ring
        simpa [multigradeMean, hscaleOne, hweightOne, hdecay, mul_assoc, mul_comm,
          mul_left_comm] using hone
      · have hrpos : 1 ≤ r := by omega
        have hsucc : r + 1 ≤ k - 1 := hrk
        have hb' : δ * witness.θ ≤ b := by
          have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
          have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkreal
          nlinarith
        have hd := witness.degree_lt_delta_mul_theta hthreshold
        have hscale := nestedScale_predecessor_admissible hierarchy.degree_ge_two
          (show 2 ≤ r + 1 by omega) hsucc hd (by simpa [mul_assoc] using hb)
        have hbranch := branches.higher_rank (r + 1) (by omega) hsucc threshold
          witness a b hthreshold hν ha hb' hab hB
        have hprev := ih r (by omega) hrpos (by omega)
          (nestedScale k (r + 1) b) hscale.1 hscale.2
        let M : ℕ → ℝ := fun j => multigradeMean p witness.B witness.H
          witness.spacingDepth witness.ν K k Λ witness.coeff witness.system b j
        let P : ℝ := (p : ℝ) ^ (k ^ 2 * witness.ν)
        let decay : ℝ := (p : ℝ) ^ (-(b : ℝ))
        let c : ℝ := (1 - 1 / (k : ℝ)) * Λ
        let α : ℝ := (r : ℝ) / (r + 1 : ℝ)
        let previousProduct : ℝ := ∏ j ∈ Finset.Icc 1 r,
          M j ^ (multigradeWeight k j / r)
        let nextPreviousProduct : ℝ := ∏ j ∈ Finset.Icc 1 r,
          M j ^ (multigradeWeight k j / (r + 1 : ℝ))
        have hP : 1 ≤ P := by
          dsimp [P]
          exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
        have hCpow : 1 ≤ C ^ r := one_le_pow₀ branches.constant_one
        have hαnonneg : 0 ≤ α := by dsimp [α]; positivity
        have hαle : α ≤ 1 := by
          dsimp [α]
          have hrReal : (0 : ℝ) ≤ r := by positivity
          have hden : (0 : ℝ) < r + 1 := by positivity
          exact (div_le_one₀ hden).2 (by linarith)
        have hdecay : 0 ≤ decay := Real.rpow_nonneg (by positivity) _
        have hM : ∀ j, 0 ≤ M j := by
          intro j
          exact normalizedK_nonneg p witness.B witness.H b (nestedScale k j b)
            witness.spacingDepth witness.ν (k - j) K k Λ witness.coeff witness.system
        have hpreviousProduct : 0 ≤ previousProduct := by
          dsimp [previousProduct]
          exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hM j) _
        have hnextPreviousProduct : 0 ≤ nextPreviousProduct := by
          dsimp [nextPreviousProduct]
          exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hM j) _
        have hdecayPow :
            (decay ^ (c / r)) ^ α = decay ^ (c / (r + 1 : ℝ)) := by
          rw [← Real.rpow_mul hdecay]
          congr 1
          dsimp [α]
          have hrReal : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
          field_simp [hrReal.ne']
        have hproductPow : previousProduct ^ α = nextPreviousProduct := by
          dsimp [previousProduct, nextPreviousProduct]
          rw [← Real.finsetProd_rpow (Finset.Icc 1 r)
            (fun j => M j ^ (multigradeWeight k j / r))
            (fun j _ => Real.rpow_nonneg (hM j) _) α]
          apply Finset.prod_congr rfl
          intro j hj
          rw [← Real.rpow_mul (hM j)]
          congr 1
          dsimp [α]
          have hrReal : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
          field_simp [hrReal.ne']
        have hprev' :
            normalizedK p witness.B witness.H (nestedScale k (r + 1) b) b
                witness.spacingDepth witness.ν r K k Λ witness.coeff witness.system ≤
              C ^ r * (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
                decay ^ (c / r) * previousProduct := by
          simpa [decay, c, previousProduct, M] using hprev
        have hprevPow := Real.rpow_le_rpow
          (normalizedK_nonneg p witness.B witness.H (nestedScale k (r + 1) b) b
            witness.spacingDepth witness.ν r K k Λ witness.coeff witness.system)
          hprev' hαnonneg
        have hprevPowerBound :
            (normalizedK p witness.B witness.H (nestedScale k (r + 1) b) b
              witness.spacingDepth witness.ν r K k Λ witness.coeff witness.system) ^ α ≤
              C ^ r * (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
                decay ^ (c / (r + 1 : ℝ)) * nextPreviousProduct := by
          calc
            _ ≤ (C ^ r * (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
                decay ^ (c / r) * previousProduct) ^ α := hprevPow
            _ = (C ^ r) ^ α *
                ((p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν)) ^ α *
                (decay ^ (c / r)) ^ α * previousProduct ^ α := by
              rw [Real.mul_rpow
                  (mul_nonneg
                    (mul_nonneg (zero_le_one.trans hCpow) (pow_nonneg (by positivity) _))
                    (Real.rpow_nonneg hdecay _))
                  hpreviousProduct,
                Real.mul_rpow
                  (mul_nonneg (zero_le_one.trans hCpow) (pow_nonneg (by positivity) _))
                  (Real.rpow_nonneg hdecay _),
                Real.mul_rpow (zero_le_one.trans hCpow) (pow_nonneg (by positivity) _)]
            _ ≤ C ^ r * (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
                (decay ^ (c / r)) ^ α * previousProduct ^ α := by
              gcongr
              · exact Real.rpow_le_self_of_one_le hCpow hαle
              · exact Real.rpow_le_self_of_one_le
                  (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)) hαle
            _ = _ := by rw [hdecayPow, hproductPow]
        have halpha : 1 - 1 / ((r : ℝ) + 1) = α := by
          dsimp [α]
          have hden : (0 : ℝ) < r + 1 := by positivity
          field_simp [hden.ne']
          ring
        have hq : 1 / ((k : ℝ) - ((r : ℝ) + 1) + 1) =
            multigradeWeight k (r + 1) / (r + 1 : ℝ) := by
          unfold multigradeWeight
          have hden : (0 : ℝ) < r + 1 := by positivity
          have hkr : (0 : ℝ) < k - r := by
            have : (r : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : r + 2 ≤ k)
            linarith
          push_cast
          field_simp [hden.ne', hkr.ne']
        have hbranch' :
            normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
                (r + 1) K k Λ witness.coeff witness.system ≤
              C * P * (M (r + 1) ^
                (multigradeWeight k (r + 1) / (r + 1 : ℝ)) *
              (normalizedK p witness.B witness.H (nestedScale k (r + 1) b) b
                witness.spacingDepth witness.ν r K k Λ witness.coeff witness.system) ^ α) := by
          rw [← halpha]
          simpa [P, M, hq] using hbranch
        calc
          normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
              (r + 1) K k Λ witness.coeff witness.system ≤
            C * P * (M (r + 1) ^
              (multigradeWeight k (r + 1) / (r + 1 : ℝ)) *
            (normalizedK p witness.B witness.H (nestedScale k (r + 1) b) b
              witness.spacingDepth witness.ν r K k Λ witness.coeff witness.system) ^ α) := hbranch'
          _ ≤ C * P * (M (r + 1) ^
              (multigradeWeight k (r + 1) / (r + 1 : ℝ)) *
            (C ^ r * (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
              decay ^ (c / (r + 1 : ℝ)) * nextPreviousProduct)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hprevPowerBound
                (Real.rpow_nonneg (hM (r + 1)) _))
              (mul_nonneg (zero_le_one.trans branches.constant_one)
                (zero_le_one.trans hP))
          _ = C ^ (r + 1) * (p : ℝ) ^ ((r + 1 + 1) * k ^ 2 * witness.ν) *
              decay ^ (c / (r + 1 : ℝ)) *
              ∏ j ∈ Finset.Icc 1 (r + 1),
                M j ^ (multigradeWeight k j / (r + 1 : ℝ)) := by
            rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ r + 1)]
            dsimp [P, nextPreviousProduct]
            rw [show C ^ (r + 1) = C * C ^ r by rw [pow_succ']]
            rw [show (p : ℝ) ^ ((r + 1 + 1) * k ^ 2 * witness.ν) =
                (p : ℝ) ^ (k ^ 2 * witness.ν) *
                  (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) by
              rw [← pow_add]
              congr 1
              ring]
            ring
          _ = _ := by simp [decay, c, M]


lemma exists_weighted_product_factor
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ℕ) (hr : 0 < r)
    (X w : ι → ℝ) (hX : ∀ i, 0 ≤ X i) (hcard : s.card = r)
    (hs : s.Nonempty) :
    ∃ j ∈ s, (∏ i ∈ s, X i ^ (w i / r)) ≤ X j ^ w j := by
  let T : ι → ℝ := fun i => X i ^ w i
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s T hs
  refine ⟨j, hj, ?_⟩
  let root : ℝ := (T j) ^ (1 / (r : ℝ))
  have hroot : 0 ≤ root := Real.rpow_nonneg (Real.rpow_nonneg (hX j) _) _
  have hterm : ∀ i ∈ s, X i ^ (w i / r) ≤ root := by
    intro i hi
    have hTi : T i ≤ T j := hmax i hi
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hX i) _) hTi
      (show 0 ≤ 1 / (r : ℝ) by positivity)
    rw [div_eq_mul_inv, Real.rpow_mul (hX i)]
    simpa [T, root, one_div] using hpow
  calc
    (∏ i ∈ s, X i ^ (w i / r)) ≤ ∏ _i ∈ s, root :=
      Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hX i) _)
        (fun i hi => hterm i hi)
    _ = root ^ s.card := by simp
    _ = root ^ r := by rw [hcard]
    _ = T j := by
      dsimp [root]
      simpa [one_div] using Real.rpow_inv_natCast_pow
        (Real.rpow_nonneg (hX j) (w j)) hr.ne'
    _ = X j ^ w j := rfl


set_option maxHeartbeats 600000 in
theorem exists_multigrade_factor
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ}
    {C : ℝ} {ν₀ : ℕ}
    (branches : UniformNormalizedBranches p k K N Λ ε τ δ μ hierarchy C ν₀)
    (r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k - 1)
    (threshold : ℕ)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (a b : ℕ)
    (hthreshold : 0 < threshold) (hν : ν₀ ≤ witness.ν)
    (ha : δ * witness.θ ≤ a) (hb : (k : ℝ) * δ * witness.θ ≤ b)
    (hab : r * a ≤ (k - r + 1) * b) (hB : 2 * k * b ≤ witness.B)
    (habsorb : (2 : ℝ) * (r + 1) * k ^ 2 * witness.ν ≤
      (b : ℝ) * Λ / k) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧
      normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
          r K k Λ witness.coeff witness.system ≤
        C ^ r *
          (multigradeMean p witness.B witness.H witness.spacingDepth witness.ν
            K k Λ witness.coeff witness.system b j) ^ (multigradeWeight k j) *
          ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ / (2 * k)) := by
  have hproduct := multigrade_product_bound branches r hr hrk threshold witness a b
    hthreshold hν ha hb hab hB
  let M : ℕ → ℝ := fun j => multigradeMean p witness.B witness.H
    witness.spacingDepth witness.ν K k Λ witness.coeff witness.system b j
  have hM : ∀ j, 0 ≤ M j := by
    intro j
    exact normalizedK_nonneg p witness.B witness.H b (nestedScale k j b)
      witness.spacingDepth witness.ν (k - j) K k Λ witness.coeff witness.system
  have hs : (Finset.Icc 1 r).Nonempty := ⟨r, by simp [hr]⟩
  have hcard : (Finset.Icc 1 r).card = r := by
    rw [Nat.card_Icc]
    omega
  obtain ⟨j, hj, hselect⟩ := exists_weighted_product_factor
    (Finset.Icc 1 r) r (by omega) M (multigradeWeight k) hM hcard hs
  have hjbounds : 1 ≤ j ∧ j ≤ r := by simpa only [Finset.mem_Icc] using hj
  have hk : (0 : ℝ) < k := by exact_mod_cast
    (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  let E : ℝ := ((r + 1) * k ^ 2 * witness.ν : ℕ)
  let c : ℝ := ((1 - 1 / (k : ℝ)) * Λ) / r
  let d : ℝ := Λ / (2 * k)
  have hrReal : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hΛ : 0 < Λ := hierarchy.lambda_pos
  have hbr : (0 : ℝ) ≤ b := by positivity
  have hcLower : Λ / (k : ℝ) ≤ c := by
    dsimp [c]
    have hrkle : (r : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hrk
    rw [Nat.cast_sub (show 1 ≤ k by omega)] at hrkle
    norm_num at hrkle
    apply (le_div_iff₀ hrReal).2
    field_simp [hk.ne']
    nlinarith
  have hE : E ≤ (b : ℝ) * Λ / (2 * k) := by
    dsimp [E]
    push_cast
    field_simp [hk.ne'] at habsorb ⊢
    nlinarith
  have hexponent : E + (-(b : ℝ)) * c ≤ (-(b : ℝ)) * d := by
    dsimp [d]
    have hbc := mul_le_mul_of_nonneg_left hcLower hbr
    field_simp [hk.ne'] at hbc
    field_simp [hk.ne'] at hE ⊢
    nlinarith
  have hscalar :
      (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
          ((p : ℝ) ^ (-(b : ℝ))) ^ c ≤
        ((p : ℝ) ^ (-(b : ℝ))) ^ d := by
    rw [← Real.rpow_natCast (p : ℝ) ((r + 1) * k ^ 2 * witness.ν),
      ← Real.rpow_mul (le_of_lt hp), ← Real.rpow_mul (le_of_lt hp),
      ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hpone hexponent
  refine ⟨j, hjbounds.1, hjbounds.2, ?_⟩
  calc
    normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
        r K k Λ witness.coeff witness.system ≤
      C ^ r * (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
        ((p : ℝ) ^ (-(b : ℝ))) ^ c *
        ∏ j ∈ Finset.Icc 1 r, M j ^ (multigradeWeight k j / r) := by
          simpa [M, c] using hproduct
    _ ≤ C ^ r * (p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
        ((p : ℝ) ^ (-(b : ℝ))) ^ c * (M j ^ multigradeWeight k j) :=
      mul_le_mul_of_nonneg_left hselect
        (mul_nonneg
          (mul_nonneg (pow_nonneg (zero_le_one.trans branches.constant_one) _)
            (pow_nonneg (by positivity) _))
          (Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _))
    _ ≤ C ^ r * (M j ^ multigradeWeight k j) *
        ((p : ℝ) ^ (-(b : ℝ))) ^ d := by
      have hfactor : 0 ≤ C ^ r * M j ^ multigradeWeight k j :=
        mul_nonneg (pow_nonneg (zero_le_one.trans branches.constant_one) _)
          (Real.rpow_nonneg (hM j) _)
      calc
        _ = (C ^ r * M j ^ multigradeWeight k j) *
            ((p : ℝ) ^ ((r + 1) * k ^ 2 * witness.ν) *
              ((p : ℝ) ^ (-(b : ℝ))) ^ c) := by ring
        _ ≤ (C ^ r * M j ^ multigradeWeight k j) *
            ((p : ℝ) ^ (-(b : ℝ))) ^ d :=
          mul_le_mul_of_nonneg_left hscalar hfactor
    _ = _ := by simp [M, d]



def extractionWitnessThreshold (ε : ℝ) (ν₀ : ℕ) : ℕ :=
  max 1 (Nat.ceil ((ν₀ : ℝ) / ε ^ 2))

lemma LargeWitness.uniform_threshold_le_nu
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {ν₀ : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (extractionWitnessThreshold ε ν₀)) :
    ν₀ ≤ witness.ν := by
  have hthreshold : 0 < extractionWitnessThreshold ε ν₀ :=
    lt_of_lt_of_le (by norm_num) (Nat.le_max_left _ _)
  have hdepth := witness.depth_mul_epsilon_sq_lt_nu hthreshold
  have hceil : (ν₀ : ℝ) / ε ^ 2 ≤ extractionWitnessThreshold ε ν₀ := by
    have hceilNat : Nat.ceil ((ν₀ : ℝ) / ε ^ 2) ≤
        extractionWitnessThreshold ε ν₀ := Nat.le_max_right _ _
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceilNat)
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hierarchy.epsilon_pos
  have hνB : (ν₀ : ℝ) ≤ witness.B * ε ^ 2 := by
    have hT := witness.threshold_le
    have hTreal : (extractionWitnessThreshold ε ν₀ : ℝ) ≤ witness.B := by
      exact_mod_cast hT
    have hνT : (ν₀ : ℝ) ≤ extractionWitnessThreshold ε ν₀ * ε ^ 2 := by
      exact (div_le_iff₀ hεsq).mp hceil
    exact hνT.trans (mul_le_mul_of_nonneg_right hTreal hεsq.le)
  have hreal : (ν₀ : ℝ) ≤ witness.ν := (hνB.trans_lt hdepth).le
  exact_mod_cast hreal

lemma LargeWitness.multigrade_absorption
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold s b : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (hs : s + 1 ≤ k)
    (hb : (k : ℝ) * (s + 1) * δ * witness.θ ≤ b) :
    (2 : ℝ) * (s + 1) * k ^ 2 * witness.ν ≤ (b : ℝ) * Λ / k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast
    (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two)
  have hδ : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hμ : 0 < μ := hδ.trans hierarchy.delta_lt_mu
  have hΛ : 0 < Λ := hierarchy.lambda_pos
  have hθμ := witness.mu_mul_height_le_theta
  have hdecay := witness.decay_scale
  have hsreal : ((s + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hs
  have hθnonneg : (0 : ℝ) ≤ witness.θ := by positivity
  have hδθ : δ * μ * witness.H ≤ δ * witness.θ :=
    by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hθμ hδ.le
  have hscale : (k : ℝ) * (s + 1) * δ * μ * witness.H ≤ b := by
    calc
      (k : ℝ) * (s + 1) * δ * μ * witness.H =
          ((k : ℝ) * (s + 1)) * (δ * μ * witness.H) := by ring
      _ ≤ ((k : ℝ) * (s + 1)) * (δ * witness.θ) :=
        mul_le_mul_of_nonneg_left hδθ
          (mul_nonneg hk.le (by positivity))
      _ ≤ b := by simpa [mul_assoc] using hb
  apply (le_div_iff₀ hk).2
  have hsuccpos : (0 : ℝ) < s + 1 := by positivity
  have hsreal' : (s : ℝ) + 1 ≤ k := by simpa using hsreal
  have hleft : (2 : ℝ) * (s + 1) * k ^ 3 * witness.ν ≤
      2 * k ^ 4 * witness.ν := by
    have hfactor : 0 ≤ (2 : ℝ) * k ^ 3 * witness.ν := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsreal' hfactor
    nlinarith
  have hdecayK := mul_lt_mul_of_pos_left hdecay hk
  have hbase : (k : ℝ) * δ * μ * witness.H ≤ b := by
    nlinarith [hscale, hsuccpos]
  have hbaseΛ := mul_le_mul_of_nonneg_right hbase hΛ.le
  nlinarith


private def HigherNormalizedBranchBound
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (s : ℕ) (C : ℝ) (ν₀ : ℕ) : Prop :=
  2 ≤ s → s ≤ k - 1 → ∀ (threshold : ℕ)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (a b : ℕ),
    0 < threshold → ν₀ ≤ witness.ν →
    δ * witness.θ ≤ a → δ * witness.θ ≤ b →
    s * a ≤ (k - s + 1) * b → 2 * k * b ≤ witness.B →
    normalizedK p witness.B witness.H a b witness.spacingDepth witness.ν
        s K k Λ witness.coeff witness.system ≤
      C * (p : ℝ) ^ (k ^ 2 * witness.ν) *
        ((multigradeMean p witness.B witness.H witness.spacingDepth witness.ν
            K k Λ witness.coeff witness.system b s) ^
            (1 / (k - s + 1 : ℝ)) *
          (normalizedK p witness.B witness.H (nestedScale k s b) b
            witness.spacingDepth witness.ν (s - 1) K k Λ witness.coeff
            witness.system) ^ (1 - 1 / (s : ℝ)))

set_option maxHeartbeats 900000 in
theorem exists_uniform_normalized_branches
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0) :
    ∃ C : ℝ, ∃ ν₀ : ℕ,
      UniformNormalizedBranches p k K N Λ ε τ δ μ hierarchy C ν₀ := by
  have hcritical : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 → CriticalConcentrationFor p d := by
    intro d hd hdk
    apply criticalConcentrationFor_of_lambda_eq_zero p d (by omega)
      (lt_of_le_of_lt (hdk.trans (Nat.sub_le k 1)) hierarchy.degree_lt_prime)
    exact hlower d hd hdk
  have hkdegree := hierarchy.degree_ge_two
  have hkone : 1 ≤ k - 1 := by omega
  obtain ⟨C₁, ν₁, hC₁, hOne⟩ := normalized_holder_split_one
    p k K N Λ ε τ δ μ hierarchy (hcritical 1 le_rfl hkone)
  have hexists : ∀ s : ℕ, ∃ C : ℝ, ∃ νs : ℕ, 0 ≤ C ∧
      HigherNormalizedBranchBound p k K N Λ ε τ δ μ hierarchy s C νs := by
    intro s
    by_cases hs : 2 ≤ s ∧ s ≤ k - 1
    · obtain ⟨Cs, νs, hCs, hbound⟩ := normalized_holder_split_ge_two
        p k s K N Λ ε τ δ μ hs.1 hs.2 hierarchy
          (hcritical s (by omega) hs.2)
      refine ⟨Cs, νs, hCs, ?_⟩
      intro hs' hsk' threshold witness a b hthreshold hν ha hb hab hB
      have hRK : triangular s < K := by
        rw [hierarchy.criticalIndex_eq]
        exact triangular_lt_criticalIndex (by omega)
      have hupper : (k - s + 1) * b ≤ witness.B := by
        have hcoef : k - s + 1 ≤ 2 * k := by omega
        apply (Nat.mul_le_mul_right b hcoef).trans
        exact hB
      exact hbound threshold witness a b hthreshold hν hRK ha hb hab hupper
    · refine ⟨0, 0, by norm_num, ?_⟩
      intro hs' hsk' threshold witness a b hthreshold hν ha hb hab hB
      exact (hs ⟨hs', hsk'⟩).elim
  choose Cs νs hCs hHigher using hexists
  let ranks := Finset.Icc 2 (k - 1)
  let C : ℝ := max 1 (C₁ + ∑ s ∈ ranks, Cs s)
  let ν₀ : ℕ := ν₁ + ∑ s ∈ ranks, νs s
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, ν₀, ?_⟩
  constructor
  · exact hC
  · intro threshold witness a b hthreshold hν ha hb hab hB
    have hν₁ : ν₁ ≤ witness.ν := (Nat.le_add_right ν₁ _).trans hν
    have hRK : triangular 1 < K := by
      rw [hierarchy.criticalIndex_eq]
      exact triangular_lt_criticalIndex (by omega)
    have hone := hOne threshold witness a b hthreshold hν₁ hRK ha hb hab hB
    have hC₁C : C₁ ≤ C := by
      dsimp [C]
      exact le_max_of_le_right (le_add_of_nonneg_right
        (Finset.sum_nonneg fun s _ => hCs s))
    have hscaleOne : nestedScale k 1 b = k * b := by
      unfold nestedScale
      rw [Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.cast_one, div_one,
        Nat.ceil_natCast]
    have hweaken := mul_le_mul_of_nonneg_right hC₁C
      (show 0 ≤ (p : ℝ) ^ (2 * k ^ 2 * witness.ν) *
        (normalizedK p witness.B witness.H b (k * b) witness.spacingDepth witness.ν
          (k - 1) K k Λ witness.coeff witness.system ^ (1 / (k : ℝ)) *
        ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ * (1 - 1 / (k : ℝ)))) by
          exact mul_nonneg (pow_nonneg (by positivity) _)
            (mul_nonneg
              (Real.rpow_nonneg (normalizedK_nonneg p witness.B witness.H b (k * b)
                witness.spacingDepth witness.ν (k - 1) K k Λ witness.coeff
                witness.system) _)
              (Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _)))
    exact hone.trans (by
      simpa [multigradeMean, hscaleOne, mul_assoc] using hweaken)
  · intro s hs hsk threshold witness a b hthreshold hν ha hb hab hB
    have hsMem : s ∈ ranks := by simp [ranks, hs, hsk]
    have hνsSum : νs s ≤ ∑ t ∈ ranks, νs t := by
      exact Finset.single_le_sum (fun t ht => Nat.zero_le (νs t)) hsMem
    have hνs : νs s ≤ witness.ν :=
      hνsSum.trans (Nat.le_add_left _ ν₁) |>.trans hν
    have hold := hHigher s hs hsk threshold witness a b hthreshold hνs ha hb hab hB
    have hCsSum : Cs s ≤ ∑ t ∈ ranks, Cs t := by
      exact Finset.single_le_sum (fun t ht => hCs t) hsMem
    have hCsC : Cs s ≤ C := by
      dsimp [C]
      exact hCsSum.trans (le_add_of_nonneg_left hC₁) |>.trans (le_max_right _ _)
    have hweaken := mul_le_mul_of_nonneg_right hCsC
      (show 0 ≤ (p : ℝ) ^ (k ^ 2 * witness.ν) *
        (multigradeMean p witness.B witness.H witness.spacingDepth witness.ν
          K k Λ witness.coeff witness.system b s ^ (1 / (k - s + 1 : ℝ)) *
        normalizedK p witness.B witness.H (nestedScale k s b) b
          witness.spacingDepth witness.ν (s - 1) K k Λ witness.coeff
          witness.system ^ (1 - 1 / (s : ℝ))) by
          exact mul_nonneg (pow_nonneg (by positivity) _)
            (mul_nonneg
              (Real.rpow_nonneg (normalizedK_nonneg p witness.B witness.H b
                (nestedScale k s b) witness.spacingDepth witness.ν (k - s) K k Λ
                witness.coeff witness.system) _)
              (Real.rpow_nonneg (normalizedK_nonneg p witness.B witness.H
                (nestedScale k s b) b witness.spacingDepth witness.ν (s - 1) K k Λ
                witness.coeff witness.system) _)))
    exact hold.trans (by simpa [mul_assoc] using hweaken)

def iterationMean (p B H a b c ν r K k : ℕ) [Fact p.Prime] (Λ : ℝ)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) : ℝ :=
  normalizedK p B H a b c ν r K k Λ γ φ

structure MonogradeStepResult (p B H c ν K k : ℕ) [Fact p.Prime]
    (Λ δ : ℝ) (θ : ℕ) (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (Cstep : ℝ) (a b r : ℕ) where
  nextA : ℕ
  nextB : ℕ
  nextR : ℕ
  rho : ℝ
  mean_bound :
    iterationMean p B H a b c ν r K k Λ γ φ ≤
      Cstep *
        (iterationMean p B H nextA nextB c ν nextR K k Λ γ φ) ^ rho *
        ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ / (2 * k))
  nextA_lower : δ * θ ≤ nextA
  nextB_lower : (k : ℝ) ^ 2 * δ * θ ≤ nextB
  rank_scale : nextR * nextA ≤ (k - nextR + 1) * nextB
  rank_pos : 1 ≤ nextR
  rank_le : nextR ≤ k - 1
  rho_pos : 0 < rho
  rho_lt : rho < (1 - 1 / (k : ℝ)) ^ 2
  nextB_expands : (1 + 2 / (k : ℝ)) * b ≤ nextB
  nextB_le : nextB ≤ k ^ 2 * b
  nextB_eq :
    nextB = Nat.ceil ((((nextR + 1) * nextA : ℕ) : ℝ) / (k - nextR : ℝ))
  rho_nextB : (b : ℝ) ≤ rho * nextB
  nextA_le : nextA ≤ k ^ 2 * b

structure IterativeStepResult (p B H c ν K k : ℕ) [Fact p.Prime]
    (Λ δ : ℝ) (θ : ℕ) (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (Cstep : ℝ) (a b r : ℕ) where
  nextA : ℕ
  nextB : ℕ
  nextR : ℕ
  rho : ℝ
  mean_bound :
    iterationMean p B H a b c ν r K k Λ γ φ ≤
      Cstep *
        (iterationMean p B H nextA nextB c ν nextR K k Λ γ φ) ^ rho *
        ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ / (2 * k))
  nextA_lower : δ * θ ≤ nextA
  nextB_lower : (k : ℝ) ^ 2 * δ * θ ≤ nextB
  rank_scale : nextR * nextA ≤ (k - nextR + 1) * nextB
  rank_pos : 1 ≤ nextR
  rank_le : nextR ≤ k - 1
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  nextB_expands : (1 + 2 / (k : ℝ)) * b ≤ nextB
  nextB_le : nextB ≤ k ^ 2 * b
  nextB_eq :
    nextB = Nat.ceil ((((nextR + 1) * nextA : ℕ) : ℝ) / (k - nextR : ℝ))
  rho_nextB : (b : ℝ) ≤ rho * nextB
  nextA_le : nextA ≤ k ^ 2 * b

def MonogradeStepResult.toIterativeStepResult
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ} {a b r : ℕ} (hdegree : 2 ≤ k)
    (result : MonogradeStepResult p B H c ν K k Λ δ θ γ φ Cstep a b r) :
    IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep a b r where
  nextA := result.nextA
  nextB := result.nextB
  nextR := result.nextR
  rho := result.rho
  mean_bound := result.mean_bound
  nextA_lower := result.nextA_lower
  nextB_lower := result.nextB_lower
  rank_scale := result.rank_scale
  rank_pos := result.rank_pos
  rank_le := result.rank_le
  rho_pos := result.rho_pos
  rho_lt_one := by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (by norm_num) hk
    have hfrac : 0 ≤ 1 / (k : ℝ) ∧ 1 / (k : ℝ) ≤ 1 := by
      exact ⟨by positivity, (div_le_one hkpos).2 hk⟩
    have hsquare : (1 - 1 / (k : ℝ)) ^ 2 ≤ 1 := by nlinarith
    exact result.rho_lt.trans_le hsquare
  nextB_expands := result.nextB_expands
  nextB_le := result.nextB_le
  nextB_eq := result.nextB_eq
  rho_nextB := result.rho_nextB
  nextA_le := result.nextA_le

private lemma nestedScale_lower_real {k j b : ℕ} :
    ((((k - j + 1) * b : ℕ) : ℝ) / j) ≤ nestedScale k j b := by
  unfold nestedScale
  exact Nat.le_ceil _

private lemma nestedScale_two_one (b : ℕ) : nestedScale 2 1 b = 2 * b := by
  unfold nestedScale
  norm_num
  convert Nat.ceil_natCast (R := ℝ) (2 * b) using 1
  all_goals norm_num

private lemma nestedScale_two_one_twice (b : ℕ) :
    nestedScale 2 1 (nestedScale 2 1 b) = 4 * b := by
  rw [nestedScale_two_one, nestedScale_two_one]
  omega

private lemma nestedScale_le_k_mul {k j b : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ k - 1) : nestedScale k j b ≤ k * b := by
  unfold nestedScale
  apply Nat.ceil_le.mpr
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  rw [div_le_iff₀ hjpos]
  push_cast
  rw [Nat.cast_sub (by omega : j ≤ k)]
  have hjone : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk : (0 : ℝ) ≤ k := by positivity
  have hkj : (k : ℝ) ≤ k * j := by nlinarith [mul_nonneg hk (sub_nonneg.mpr hjone)]
  have hb : (0 : ℝ) ≤ b := by positivity
  calc
    ((k : ℝ) - j + 1) * b ≤ k * b := by nlinarith
    _ ≤ k * b * j := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hjone (mul_nonneg hk hb)

private lemma nestedScale_rank_scale {k j b : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k - 1) :
    (k - j) * b ≤ (j + 1) * nestedScale k j b := by
  have hlower := nestedScale_lower_real (k := k) (j := j) (b := b)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hcast : (((k - j) * b : ℕ) : ℝ) ≤
      (((j + 1) * nestedScale k j b : ℕ) : ℝ) := by
    push_cast at hlower ⊢
    rw [Nat.cast_sub (by omega : j ≤ k)] at hlower ⊢
    have hlower' := (div_le_iff₀ hjpos).mp hlower
    have hs : (0 : ℝ) ≤ nestedScale k j b := by positivity
    have hb : (0 : ℝ) ≤ b := by positivity
    nlinarith
  exact_mod_cast hcast

private lemma multigradeWeight_mul_nestedScale {k j b : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k - 1) :
    (b : ℝ) ≤ multigradeWeight k j * nestedScale k j b := by
  have hlower := nestedScale_lower_real (k := k) (j := j) (b := b)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hden : (0 : ℝ) < k - j + 1 := by
    have : (j : ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
    linarith
  unfold multigradeWeight
  push_cast at hlower ⊢
  rw [Nat.cast_sub (by omega : j ≤ k)] at hlower
  have hlower' := (div_le_iff₀ hjpos).mp hlower
  have hs : (0 : ℝ) ≤ nestedScale k j b := by positivity
  have hb : (0 : ℝ) ≤ b := by positivity
  field_simp [hjpos.ne', hden.ne'] at hlower' ⊢
  nlinarith

private lemma nestedScale_result_eq {k j b : ℕ} (hjk : j ≤ k - 1) :
    nestedScale k j b =
      Nat.ceil (((((k - j) + 1) * b : ℕ) : ℝ) / (k - (k - j) : ℝ)) := by
  unfold nestedScale
  norm_num [Nat.cast_sub (show j ≤ k by omega)]

private lemma multigradeWeight_pos {k j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k - 1) : 0 < multigradeWeight k j := by
  unfold multigradeWeight
  apply div_pos
  · exact_mod_cast hj
  · have : (j : ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
    linarith

private lemma ratio_le_degree_bound {k x : ℕ} (hk : 1 ≤ k)
    (hx : x ≤ k - 1) :
    (x : ℝ) / (x + 1) ≤ ((k - 1 : ℕ) : ℝ) / k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hxden : (0 : ℝ) < x + 1 := by positivity
  rw [div_le_div_iff₀ hxden hkpos]
  have hxreal : (x : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hx
  norm_num [Nat.cast_sub hk] at hxreal ⊢
  nlinarith

private lemma ratio_lt_degree_bound {k x : ℕ} (hk : 2 ≤ k)
    (hx : x ≤ k - 2) :
    (x : ℝ) / (x + 1) < ((k - 1 : ℕ) : ℝ) / k := by
  have hkpos : (0 : ℝ) < k := by positivity
  have hxden : (0 : ℝ) < x + 1 := by positivity
  rw [div_lt_div_iff₀ hxden hkpos]
  have hxreal : (x : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hx
  norm_num [Nat.cast_sub (show 1 ≤ k by omega),
    Nat.cast_sub (show 2 ≤ k by omega)] at hxreal ⊢
  nlinarith

private lemma multigradeWeight_lt_iteration_bound {k j : ℕ}
    (hk : 3 ≤ k) (hj : 1 ≤ j) (hhalf : 2 * j < k) :
    multigradeWeight k j < (1 - 1 / (k : ℝ)) ^ 2 := by
  have hjk : j ≤ k - 1 := by omega
  have hq : multigradeWeight k j ≤ (j : ℝ) / (j + 2) := by
    unfold multigradeWeight
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    have hden : (0 : ℝ) < k - j + 1 := by
      have : (j : ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
      linarith
    have hjtwo : (0 : ℝ) < j + 2 := by positivity
    apply (div_le_div_iff_of_pos_left hjpos hden hjtwo).2
    have hhalfReal : (2 : ℝ) * j < k := by exact_mod_cast hhalf
    have hhalfReal' : (2 : ℝ) * j + 1 ≤ k := by
      exact_mod_cast (show 2 * j + 1 ≤ k by omega)
    linarith
  have hjbound : (j : ℝ) / (j + 2) ≤ (k - 1) / (k + 3) := by
    have hjtwo : (0 : ℝ) < j + 2 := by positivity
    have hkthree : (0 : ℝ) < k + 3 := by positivity
    rw [div_le_div_iff₀ hjtwo hkthree]
    have hjreal : (2 : ℝ) * j ≤ (((k - 1 : ℕ) : ℝ)) := by
      exact_mod_cast (show 2 * j ≤ k - 1 by omega)
    norm_num [Nat.cast_sub (show 1 ≤ k by omega)] at hjreal
    nlinarith
  have hfinal : (k - 1 : ℝ) / (k + 3) < (1 - 1 / (k : ℝ)) ^ 2 := by
    have hkpos : (0 : ℝ) < k := by positivity
    have hkthree : (0 : ℝ) < k + 3 := by positivity
    field_simp [hkpos.ne', hkthree.ne']
    have hkreal : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have h₁ : (0 : ℝ) < k - 1 := by linarith
    have h₂ : (0 : ℝ) < 2 * k - 3 := by linarith
    nlinarith [mul_pos h₁ h₂]
  exact hq.trans_lt (hjbound.trans_lt hfinal)

private lemma multigradeWeight_product_lt_iteration_bound {k j₁ j₂ : ℕ}
    (hk : 3 ≤ k) (hj₁ : 1 ≤ j₁) (hj₁k : j₁ ≤ k - 1)
    (hj₂ : 1 ≤ j₂) (hj₂k : j₂ ≤ k - j₁) :
    multigradeWeight k j₁ * multigradeWeight k j₂ <
      (1 - 1 / (k : ℝ)) ^ 2 := by
  let d : ℝ := ((k - 1 : ℕ) : ℝ) / k
  have hj₂full : j₂ ≤ k - 1 := by omega
  have hq₂ : multigradeWeight k j₂ ≤
      ((k - j₁ : ℕ) : ℝ) / (j₁ + 1) := by
    unfold multigradeWeight
    have hd₁ : (0 : ℝ) < j₁ + 1 := by positivity
    have hd₂ : (0 : ℝ) < k - j₂ + 1 := by
      have : (j₂ : ℝ) ≤ k := by exact_mod_cast (show j₂ ≤ k by omega)
      linarith
    rw [div_le_div_iff₀ hd₂ hd₁]
    rw [Nat.cast_sub (show j₁ ≤ k by omega)]
    have hj₂real : (j₂ : ℝ) ≤ k - j₁ := by
      have : (j₂ : ℝ) ≤ (((k - j₁ : ℕ) : ℝ)) := by exact_mod_cast hj₂k
      rw [Nat.cast_sub (show j₁ ≤ k by omega)] at this
      exact this
    have hcomp : (j₁ : ℝ) + 1 ≤ k - j₂ + 1 := by nlinarith
    have hy0 : (0 : ℝ) ≤ k - j₁ := by nlinarith
    have hj0 : (0 : ℝ) ≤ j₁ + 1 := by positivity
    exact mul_le_mul hj₂real hcomp hj0 hy0
  have hq₁nonneg := (multigradeWeight_pos hj₁ hj₁k).le
  have hproduct : multigradeWeight k j₁ * multigradeWeight k j₂ ≤
      ((j₁ : ℝ) / (j₁ + 1)) * (((k - j₁ : ℕ) : ℝ) / (k - j₁ + 1)) := by
    calc
      _ ≤ multigradeWeight k j₁ * (((k - j₁ : ℕ) : ℝ) / (j₁ + 1)) :=
        mul_le_mul_of_nonneg_left hq₂ hq₁nonneg
      _ = _ := by
        unfold multigradeWeight
        rw [Nat.cast_sub (show j₁ ≤ k by omega)]
        field_simp
  have hx := ratio_le_degree_bound (show 1 ≤ k by omega) hj₁k
  have hy := ratio_le_degree_bound (show 1 ≤ k by omega)
    (show k - j₁ ≤ k - 1 by omega)
  have hdpos : 0 < d := by
    dsimp [d]
    exact div_pos (by exact_mod_cast (show 0 < k - 1 by omega)) (by positivity)
  have hyNorm : (((k - j₁ : ℕ) : ℝ) / (k - j₁ + 1)) ≤ d := by
    dsimp [d]
    norm_num [Nat.cast_sub (show j₁ ≤ k by omega)] at hy ⊢
    exact hy
  have hstrict : ((j₁ : ℝ) / (j₁ + 1)) *
      (((k - j₁ : ℕ) : ℝ) / (k - j₁ + 1)) < d ^ 2 := by
    by_cases hjtop : j₁ = k - 1
    · have hxEq : (j₁ : ℝ) / (j₁ + 1) = d := by
        dsimp [d]
        rw [hjtop]
        norm_num [Nat.cast_sub (show 1 ≤ k by omega)]
      have hy' := ratio_lt_degree_bound (show 2 ≤ k by omega)
        (show k - j₁ ≤ k - 2 by omega)
      have hyStrict : (((k - j₁ : ℕ) : ℝ) / (k - j₁ + 1)) < d := by
        dsimp [d]
        norm_num [Nat.cast_sub (show j₁ ≤ k by omega)] at hy' ⊢
        exact hy'
      rw [hxEq]
      calc
        d * (((k - j₁ : ℕ) : ℝ) / (k - j₁ + 1)) < d * d :=
          mul_lt_mul_of_pos_left hyStrict hdpos
        _ = d ^ 2 := by ring
    · have hx' := ratio_lt_degree_bound (show 2 ≤ k by omega)
        (show j₁ ≤ k - 2 by omega)
      have hypos : 0 < (((k - j₁ : ℕ) : ℝ) / (k - j₁ + 1)) := by
        have hnum : (0 : ℝ) < ((k - j₁ : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < k - j₁ by omega)
        have hden : (0 : ℝ) < k - j₁ + 1 := by
          have : (j₁ : ℝ) ≤ k := by exact_mod_cast (show j₁ ≤ k by omega)
          linarith
        exact div_pos hnum hden
      calc
        ((j₁ : ℝ) / (j₁ + 1)) * (((k - j₁ : ℕ) : ℝ) / (k - j₁ + 1)) <
            d * (((k - j₁ : ℕ) : ℝ) / (k - j₁ + 1)) :=
          mul_lt_mul_of_pos_right hx' hypos
        _ ≤ d * d := mul_le_mul_of_nonneg_left hyNorm hdpos.le
        _ = d ^ 2 := by ring
  have hdEq : d ^ 2 = (1 - 1 / (k : ℝ)) ^ 2 := by
    dsimp [d]
    norm_num [Nat.cast_sub (show 1 ≤ k by omega)]
    congr 1
    field_simp
  exact hproduct.trans_lt (hstrict.trans_eq hdEq)

private lemma compose_multigrade_bounds
    {A X Y c₁ c₂ D₁ D₂ q₁ q₂ : ℝ}
    (hA : A ≤ c₁ * X ^ q₁ * D₁)
    (hXbound : X ≤ c₂ * Y ^ q₂ * D₂)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hq₁ : 0 ≤ q₁)
    (hD₂pow : D₂ ^ q₁ ≤ 1) :
    A ≤ (c₁ * c₂ ^ q₁) * Y ^ (q₁ * q₂) * D₁ := by
  have hpow := Real.rpow_le_rpow hX hXbound hq₁
  calc
    A ≤ c₁ * X ^ q₁ * D₁ := hA
    _ ≤ c₁ * (c₂ * Y ^ q₂ * D₂) ^ q₁ * D₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc₁) hD₁
    _ = (c₁ * c₂ ^ q₁) * Y ^ (q₁ * q₂) * D₂ ^ q₁ * D₁ := by
      rw [Real.mul_rpow (mul_nonneg hc₂ (Real.rpow_nonneg hY q₂)) hD₂,
        Real.mul_rpow hc₂ (Real.rpow_nonneg hY q₂),
        ← Real.rpow_mul hY]
      ring_nf
    _ ≤ (c₁ * c₂ ^ q₁) * Y ^ (q₁ * q₂) * 1 * D₁ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD₂pow
          (mul_nonneg (mul_nonneg hc₁ (Real.rpow_nonneg hc₂ q₁))
            (Real.rpow_nonneg hY (q₁ * q₂)))) hD₁
    _ = (c₁ * c₂ ^ q₁) * Y ^ (q₁ * q₂) * D₁ := by ring

set_option maxHeartbeats 1200000 in
theorem quadratic_iterative_step
    (p K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p 2 K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0) :
    ∃ Cstep : ℝ, 0 ≤ Cstep ∧ ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (witness : LargeWitness p 2 K N Λ ε τ δ μ hierarchy threshold)
        (a b r : ℕ),
        1 ≤ r → r ≤ 1 → δ * witness.θ ≤ a →
        (2 : ℝ) ^ 2 * δ * witness.θ ≤ b →
        r * a ≤ (2 - r + 1) * b → 8 * b ≤ witness.B →
        Nonempty (IterativeStepResult p witness.B witness.H witness.spacingDepth
          witness.ν K 2 Λ δ witness.θ witness.coeff witness.system Cstep a b r) := by
  obtain ⟨C, ν₀, branches⟩ := exists_uniform_normalized_branches
    p 2 K N Λ ε τ δ μ hierarchy hlower
  let threshold := extractionWitnessThreshold ε ν₀
  let Cstep : ℝ := C * C ^ (1 / 2 : ℝ)
  have hC : 1 ≤ C := branches.constant_one
  have hCnonneg : 0 ≤ C := zero_le_one.trans hC
  have hCstep : 0 ≤ Cstep :=
    mul_nonneg hCnonneg (Real.rpow_nonneg hCnonneg _)
  have hthreshold : 0 < threshold := by
    dsimp [threshold, extractionWitnessThreshold]
    omega
  refine ⟨Cstep, hCstep, threshold, hthreshold, ?_⟩
  intro witness a b r hr hrle ha hb hab hB
  have hrEq : r = 1 := by omega
  subst r
  have hδ : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hHpos : 0 < witness.H :=
    lt_of_le_of_lt (Nat.zero_le _) witness.terminal_scale
  have hHposReal : (0 : ℝ) < witness.H := by exact_mod_cast hHpos
  have hμ : 0 < μ := hδ.trans hierarchy.delta_lt_mu
  have hθpos : (0 : ℝ) < witness.θ :=
    (mul_pos hμ hHposReal).trans_le witness.mu_mul_height_le_theta
  have hδθ : 0 < δ * witness.θ := mul_pos hδ hθpos
  have hbposReal : (0 : ℝ) < b := by nlinarith
  have hbpos : 0 < b := by exact_mod_cast hbposReal
  have hν : ν₀ ≤ witness.ν := witness.uniform_threshold_le_nu
  have hbBase : (2 : ℝ) * δ * witness.θ ≤ b := by nlinarith
  have hBfirst : 2 * 2 * b ≤ witness.B := by omega
  have habsorb₁ := witness.multigrade_absorption (s := 1) (b := b)
    (by omega : 1 + 1 ≤ 2) (by norm_num at hb ⊢; simpa [mul_assoc] using hb)
  obtain ⟨j₁, hj₁, hj₁le, hfirst⟩ := exists_multigrade_factor branches
    1 le_rfl le_rfl threshold witness a b hthreshold hν ha hbBase hab
      hBfirst habsorb₁
  have hj₁Eq : j₁ = 1 := by omega
  subst j₁
  let b₁ := nestedScale 2 1 b
  let q₁ := multigradeWeight 2 1
  let D₁ := ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ / (2 * 2))
  have hb₁Eq : b₁ = 2 * b := by
    simp [b₁, nestedScale_two_one]
  have hfirst' : iterationMean p witness.B witness.H a b witness.spacingDepth
      witness.ν 1 K 2 Λ witness.coeff witness.system ≤
      C * (iterationMean p witness.B witness.H b b₁ witness.spacingDepth
        witness.ν 1 K 2 Λ witness.coeff witness.system) ^ q₁ * D₁ := by
    simpa [iterationMean, multigradeMean, b₁, q₁, D₁] using hfirst
  have hb₁Base : (2 : ℝ) * δ * witness.θ ≤ b₁ := by
    rw [hb₁Eq]
    push_cast
    nlinarith
  have hab₂ : 1 * b ≤ (2 - 1 + 1) * b₁ := by
    rw [hb₁Eq]
    omega
  have hBsecond : 2 * 2 * b₁ ≤ witness.B := by
    rw [hb₁Eq]
    omega
  have habsorb₂ := witness.multigrade_absorption (s := 1) (b := b₁)
    (by omega : 1 + 1 ≤ 2) (by
      rw [hb₁Eq]
      push_cast
      norm_num
      nlinarith)
  obtain ⟨j₂, hj₂, hj₂le, hsecond⟩ := exists_multigrade_factor branches
    1 le_rfl le_rfl threshold witness b b₁ hthreshold hν
      (by nlinarith) hb₁Base hab₂ hBsecond habsorb₂
  have hj₂Eq : j₂ = 1 := by omega
  subst j₂
  let b₂ := nestedScale 2 1 b₁
  let q₂ := multigradeWeight 2 1
  let ρ := q₁ * q₂
  let D₂ := ((p : ℝ) ^ (-(b₁ : ℝ))) ^ (Λ / (2 * 2))
  have hb₂Eq : b₂ = 4 * b := by
    dsimp [b₂, b₁]
    exact nestedScale_two_one_twice b
  have hsecond' : iterationMean p witness.B witness.H b b₁ witness.spacingDepth
      witness.ν 1 K 2 Λ witness.coeff witness.system ≤
      C * (iterationMean p witness.B witness.H b₁ b₂ witness.spacingDepth
        witness.ν 1 K 2 Λ witness.coeff witness.system) ^ q₂ * D₂ := by
    simpa [iterationMean, multigradeMean, b₂, q₂, D₂] using hsecond
  have hX : 0 ≤ iterationMean p witness.B witness.H b b₁
      witness.spacingDepth witness.ν 1 K 2 Λ witness.coeff witness.system :=
    normalizedK_nonneg p witness.B witness.H b b₁ witness.spacingDepth
      witness.ν 1 K 2 Λ witness.coeff witness.system
  have hY : 0 ≤ iterationMean p witness.B witness.H b₁ b₂
      witness.spacingDepth witness.ν 1 K 2 Λ witness.coeff witness.system :=
    normalizedK_nonneg p witness.B witness.H b₁ b₂ witness.spacingDepth
      witness.ν 1 K 2 Λ witness.coeff witness.system
  have hD₁ : 0 ≤ D₁ := Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _
  have hD₂ : 0 ≤ D₂ := Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _
  have hq₁pos : 0 < q₁ := by norm_num [q₁, multigradeWeight]
  have hD₂pow : D₂ ^ q₁ ≤ 1 := by
    have hbase : (p : ℝ) ^ (-(b₁ : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (Fact.out : p.Prime).one_le)
        (neg_nonpos.mpr (by positivity))
    have hinner : D₂ ≤ 1 := Real.rpow_le_one
      (Real.rpow_nonneg (by positivity) _) hbase
      (div_nonneg hierarchy.lambda_pos.le (by norm_num))
    exact Real.rpow_le_one hD₂ hinner hq₁pos.le
  have hmeanRaw := compose_multigrade_bounds hfirst' hsecond' hX hY
    hCnonneg hCnonneg hD₁ hD₂ hq₁pos.le hD₂pow
  have hmean : iterationMean p witness.B witness.H a b witness.spacingDepth
      witness.ν 1 K 2 Λ witness.coeff witness.system ≤
      Cstep * (iterationMean p witness.B witness.H (2 * b) (4 * b)
        witness.spacingDepth witness.ν 1 K 2 Λ witness.coeff witness.system) ^
          (1 / 4 : ℝ) * D₁ := by
    have hqprod : q₁ * q₂ = (1 / 4 : ℝ) := by
      norm_num [q₁, q₂, multigradeWeight]
    rw [hqprod] at hmeanRaw
    simpa [Cstep, q₁, q₂, ρ, multigradeWeight, hb₁Eq, hb₂Eq] using hmeanRaw
  refine ⟨{
    nextA := 2 * b
    nextB := 4 * b
    nextR := 1
    rho := 1 / 4
    mean_bound := by simpa [D₁] using hmean
    nextA_lower := by push_cast; nlinarith
    nextB_lower := by push_cast; nlinarith
    rank_scale := by omega
    rank_pos := le_rfl
    rank_le := le_rfl
    rho_pos := by norm_num
    rho_lt_one := by norm_num
    nextB_expands := by
      push_cast
      norm_num
      nlinarith [show (0 : ℝ) ≤ b by positivity]
    nextB_le := by norm_num [pow_two]
    nextB_eq := by
      norm_num
      have hcast : (2 : ℝ) * (2 * (b : ℝ)) = ((4 * b : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hcast, Nat.ceil_natCast]
    rho_nextB := by
      push_cast
      rw [show (1 / 4 : ℝ) * (4 * (b : ℝ)) = b by ring]
    nextA_le := by omega }
  ⟩

set_option maxHeartbeats 2000000 in
theorem expanding_monograde_step
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hdegree3 : 3 ≤ k)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0) :
    ∃ Cstep : ℝ, 0 ≤ Cstep ∧ ∃ threshold : ℕ, 0 < threshold ∧
      ∀ (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
        (a b r : ℕ),
        1 ≤ r → r ≤ k - 1 → δ * witness.θ ≤ a →
        (k : ℝ) ^ 2 * δ * witness.θ ≤ b →
        r * a ≤ (k - r + 1) * b → k ^ 2 * b ≤ witness.B →
        Nonempty (MonogradeStepResult p witness.B witness.H witness.spacingDepth
          witness.ν K k Λ δ witness.θ witness.coeff witness.system Cstep a b r) := by
  obtain ⟨C, ν₀, branches⟩ := exists_uniform_normalized_branches
    p k K N Λ ε τ δ μ hierarchy hlower
  let threshold := extractionWitnessThreshold ε ν₀
  let Cstep : ℝ := C ^ k + ∑ s ∈ Finset.range (k + 1),
    ∑ j ∈ Finset.range (k + 1),
      C ^ s * (C ^ (k - j)) ^ multigradeWeight k j
  have hC : 1 ≤ C := branches.constant_one
  have hCnonneg : 0 ≤ C := zero_le_one.trans hC
  have hCstep : 0 ≤ Cstep := by
    dsimp [Cstep]
    exact add_nonneg (pow_nonneg hCnonneg _) (Finset.sum_nonneg fun s _ =>
      Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hCnonneg _)
        (Real.rpow_nonneg (pow_nonneg hCnonneg _) _))
  have hthreshold : 0 < threshold := by
    dsimp [threshold, extractionWitnessThreshold]
    omega
  refine ⟨Cstep, hCstep, threshold, hthreshold, ?_⟩
  intro witness a b r hr hrk ha hb hab hB
  have hkpos : 0 < k := by omega
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkSqOne : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkone
  have hδ : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hHpos : 0 < witness.H := by
    exact lt_of_le_of_lt (Nat.zero_le _) witness.terminal_scale
  have hHposReal : (0 : ℝ) < witness.H := by exact_mod_cast hHpos
  have hμ : 0 < μ := hδ.trans hierarchy.delta_lt_mu
  have hθpos : (0 : ℝ) < witness.θ :=
    (mul_pos hμ hHposReal).trans_le witness.mu_mul_height_le_theta
  have hδθ : 0 < δ * witness.θ := mul_pos hδ hθpos
  have hbposReal : (0 : ℝ) < b := by nlinarith [mul_pos (sq_pos_of_pos hkReal) hδθ]
  have hbpos : 0 < b := by exact_mod_cast hbposReal
  have hν : ν₀ ≤ witness.ν := witness.uniform_threshold_le_nu
  have hb' : (k : ℝ) ^ 2 * (δ * witness.θ) ≤ b := by
    simpa [mul_assoc] using hb
  have hbLower : δ * witness.θ ≤ b := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hkSqOne hδθ.le).trans hb'
  have hbBase : (k : ℝ) * δ * witness.θ ≤ b := by
    have hkleSq : (k : ℝ) ≤ k ^ 2 := by nlinarith
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_right hkleSq hδθ.le).trans hb'
  have hBfirst : 2 * k * b ≤ witness.B := by
    have hcoef : 2 * k ≤ k ^ 2 := by nlinarith
    exact (Nat.mul_le_mul_right b hcoef).trans hB
  have habsorb : (2 : ℝ) * (r + 1) * k ^ 2 * witness.ν ≤
      (b : ℝ) * Λ / k := by
    apply witness.multigrade_absorption (by omega : r + 1 ≤ k)
    have hcoef : (k : ℝ) * (r + 1) ≤ k ^ 2 := by
      have : ((r + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show r + 1 ≤ k by omega)
      norm_num at this
      calc
        (k : ℝ) * (r + 1) ≤ k * k := mul_le_mul_of_nonneg_left this hkReal.le
        _ = k ^ 2 := by ring
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_right hcoef hδθ.le).trans hb'
  obtain ⟨j₁, hj₁, hj₁r, hfirst⟩ := exists_multigrade_factor branches r hr hrk
    threshold witness a b hthreshold hν ha hbBase hab hBfirst habsorb
  have hj₁k : j₁ ≤ k - 1 := hj₁r.trans hrk
  let b₁ := nestedScale k j₁ b
  let q₁ := multigradeWeight k j₁
  let D₁ := ((p : ℝ) ^ (-(b : ℝ))) ^ (Λ / (2 * k))
  have hfirst' : iterationMean p witness.B witness.H a b witness.spacingDepth
      witness.ν r K k Λ witness.coeff witness.system ≤
      C ^ r * (iterationMean p witness.B witness.H b b₁ witness.spacingDepth
        witness.ν (k - j₁) K k Λ witness.coeff witness.system) ^ q₁ * D₁ := by
    simpa [iterationMean, multigradeMean, b₁, q₁, D₁] using hfirst
  have hb₁Upper : b₁ ≤ k * b := nestedScale_le_k_mul hj₁ hj₁k
  have hb₁Weight : (b : ℝ) ≤ q₁ * b₁ := by
    simpa [b₁, q₁] using multigradeWeight_mul_nestedScale hj₁ hj₁k
  have hq₁pos : 0 < q₁ := by simpa [q₁] using multigradeWeight_pos hj₁ hj₁k
  have hD₁ : 0 ≤ D₁ := Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _
  by_cases hdirect : 2 * j₁ < k
  · have hq₁lt : q₁ < (1 - 1 / (k : ℝ)) ^ 2 := by
      simpa [q₁] using multigradeWeight_lt_iteration_bound hdegree3 hj₁ hdirect
    have hcoefficient : C ^ r ≤ Cstep := by
      have hpow : C ^ r ≤ C ^ k := pow_le_pow_right₀ hC (by omega)
      exact hpow.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun s _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg hCnonneg _)
          (Real.rpow_nonneg (pow_nonneg hCnonneg _) _)))
    have hnextNonneg : 0 ≤ iterationMean p witness.B witness.H b b₁
        witness.spacingDepth witness.ν (k - j₁) K k Λ witness.coeff
        witness.system := normalizedK_nonneg p witness.B witness.H b b₁
          witness.spacingDepth witness.ν (k - j₁) K k Λ witness.coeff witness.system
    have hmean := hfirst'.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoefficient
          (Real.rpow_nonneg hnextNonneg q₁)) hD₁)
    have hexpands : (1 + 2 / (k : ℝ)) * b ≤ b₁ := by
      have hlower := nestedScale_lower_real (k := k) (j := j₁) (b := b)
      dsimp [b₁]
      push_cast at hlower ⊢
      rw [Nat.cast_sub (show j₁ ≤ k by omega)] at hlower
      have hjpos : (0 : ℝ) < j₁ := by exact_mod_cast hj₁
      have hlower' := (div_le_iff₀ hjpos).mp hlower
      have hhalf : (2 : ℝ) * j₁ + 1 ≤ k := by
        exact_mod_cast (show 2 * j₁ + 1 ≤ k by omega)
      field_simp [hkReal.ne']
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by positivity)
        (sub_nonneg.mpr hhalf)]
    refine ⟨{
      nextA := b
      nextB := b₁
      nextR := k - j₁
      rho := q₁
      mean_bound := hmean
      nextA_lower := hbLower
      nextB_lower := by
        have hbone : (b : ℝ) ≤ b₁ := by
          calc
            (b : ℝ) ≤ (1 + 2 / (k : ℝ)) * b := by
              nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkReal.le]
            _ ≤ b₁ := hexpands
        exact hb.trans hbone
      rank_scale := by
        rw [Nat.sub_sub_self (show j₁ ≤ k by omega)]
        simpa [b₁] using nestedScale_rank_scale hj₁ hj₁k
      rank_pos := by omega
      rank_le := by omega
      rho_pos := hq₁pos
      rho_lt := hq₁lt
      nextB_expands := hexpands
      nextB_le := hb₁Upper.trans (Nat.mul_le_mul_right b (show k ≤ k ^ 2 by nlinarith))
      nextB_eq := by
        dsimp [b₁]
        convert nestedScale_result_eq (k := k) (j := j₁) (b := b) hj₁k using 1
        norm_num [Nat.cast_sub (show j₁ ≤ k by omega)]
      rho_nextB := hb₁Weight
      nextA_le := Nat.le_mul_of_pos_left b (pow_pos hkpos 2) }
    ⟩
  · have hlarge : k ≤ 2 * j₁ := by omega
    have hsPos : 1 ≤ k - j₁ := by omega
    have hsLe : k - j₁ ≤ k - 1 := by omega
    have hb₁Base : (k : ℝ) * δ * witness.θ ≤ b₁ := by
      have hlower := nestedScale_lower_real (k := k) (j := j₁) (b := b)
      push_cast at hlower
      rw [Nat.cast_sub (show j₁ ≤ k by omega)] at hlower
      have hjpos : (0 : ℝ) < j₁ := by exact_mod_cast hj₁
      have hlower' := (div_le_iff₀ hjpos).mp hlower
      have hjle : (j₁ : ℝ) ≤ k := by exact_mod_cast (show j₁ ≤ k by omega)
      have hnum : (1 : ℝ) ≤ k - j₁ + 1 := by linarith
      have hbnonneg : (0 : ℝ) ≤ b := by positivity
      have hb₁nonneg : (0 : ℝ) ≤ b₁ := by positivity
      have hbkb₁ : (b : ℝ) ≤ k * b₁ := by
        calc
          (b : ℝ) ≤ (k - j₁ + 1) * b := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hnum hbnonneg
          _ ≤ b₁ * j₁ := hlower'
          _ ≤ b₁ * k := mul_le_mul_of_nonneg_left hjle hb₁nonneg
          _ = k * b₁ := by ring
      have hscaled : (k : ℝ) ^ 2 * (δ * witness.θ) ≤ k * b₁ := hb'.trans hbkb₁
      exact le_of_mul_le_mul_left (by simpa [mul_assoc, pow_two] using hscaled) hkReal
    have hBsecond : 2 * k * b₁ ≤ witness.B := by
      by_cases heq : 2 * j₁ = k
      · have hb₁Two : b₁ ≤ 2 * b := by
          dsimp [b₁]
          unfold nestedScale
          apply Nat.ceil_le.mpr
          have hjpos : (0 : ℝ) < j₁ := by exact_mod_cast hj₁
          rw [div_le_iff₀ hjpos]
          push_cast
          rw [Nat.cast_sub (show j₁ ≤ k by omega)]
          have heqReal : (2 : ℝ) * j₁ = k := by exact_mod_cast heq
          have hjone : (1 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
          have hbnonneg : (0 : ℝ) ≤ b := by positivity
          nlinarith [mul_nonneg (sub_nonneg.mpr hjone) hbnonneg]
        have hkFour : 4 * k ≤ k ^ 2 := by
          have : 4 ≤ k := by omega
          nlinarith
        calc
          2 * k * b₁ ≤ 2 * k * (2 * b) := Nat.mul_le_mul_left _ hb₁Two
          _ = (4 * k) * b := by ring
          _ ≤ k ^ 2 * b := Nat.mul_le_mul_right b hkFour
          _ ≤ witness.B := hB
      · have hb₁b : b₁ ≤ b := by
          dsimp [b₁]
          unfold nestedScale
          apply Nat.ceil_le.mpr
          have hjpos : (0 : ℝ) < j₁ := by exact_mod_cast hj₁
          rw [div_le_iff₀ hjpos]
          push_cast
          rw [Nat.cast_sub (show j₁ ≤ k by omega)]
          have hlt : k < 2 * j₁ := by omega
          have hcoef : (k : ℝ) - j₁ + 1 ≤ j₁ := by
            have hcoefNat : k - j₁ + 1 ≤ j₁ := by omega
            have hcoefReal : (((k - j₁ + 1 : ℕ) : ℝ)) ≤ j₁ := by
              exact_mod_cast hcoefNat
            norm_num [Nat.cast_sub (show j₁ ≤ k by omega)] at hcoefReal
            exact hcoefReal
          simpa [mul_comm] using
            mul_le_mul_of_nonneg_right hcoef (show (0 : ℝ) ≤ b by positivity)
        exact (Nat.mul_le_mul_left (2 * k) hb₁b).trans hBfirst
    have hab₂ : (k - j₁) * b ≤ (k - (k - j₁) + 1) * b₁ := by
      rw [Nat.sub_sub_self (show j₁ ≤ k by omega)]
      simpa [b₁] using nestedScale_rank_scale hj₁ hj₁k
    have habsorbScale₂ : (k : ℝ) * ((k - j₁ + 1 : ℕ) : ℝ) *
        δ * witness.θ ≤ b₁ := by
      have hlower := nestedScale_lower_real (k := k) (j := j₁) (b := b)
      push_cast at hlower
      rw [Nat.cast_sub (show j₁ ≤ k by omega)] at hlower
      have hjpos : (0 : ℝ) < j₁ := by exact_mod_cast hj₁
      have hlower' := (div_le_iff₀ hjpos).mp hlower
      have hjle : (j₁ : ℝ) ≤ k := by exact_mod_cast (show j₁ ≤ k by omega)
      have hscale := mul_le_mul_of_nonneg_left hb'
        (show (0 : ℝ) ≤ k - j₁ + 1 by positivity)
      have hlower'' : (k - j₁ + 1) * (b : ℝ) ≤ j₁ * b₁ := by
        simpa [b₁, mul_comm] using hlower'
      have hright : (j₁ : ℝ) * b₁ ≤ k * b₁ :=
        mul_le_mul_of_nonneg_right hjle (by positivity)
      norm_num [Nat.cast_sub (show j₁ ≤ k by omega)]
      apply le_of_mul_le_mul_left (a := (k : ℝ))
      · calc
          (k : ℝ) * (k * ((k - j₁ : ℝ) + 1) * δ * witness.θ) =
              (k - j₁ + 1) * (k ^ 2 * (δ * witness.θ)) := by ring
          _ ≤ (k - j₁ + 1) * b := hscale
          _ ≤ j₁ * b₁ := hlower''
          _ ≤ k * b₁ := hright
      · exact hkReal
    have habsorbScale₂' : (k : ℝ) * (((k - j₁ : ℕ) : ℝ) + 1) *
        δ * witness.θ ≤ b₁ := by
      simpa only [Nat.cast_add, Nat.cast_one] using habsorbScale₂
    have habsorb₂ := witness.multigrade_absorption
      (s := k - j₁) (b := b₁) (by omega : k - j₁ + 1 ≤ k) habsorbScale₂'
    obtain ⟨j₂, hj₂, hj₂s, hsecond⟩ := exists_multigrade_factor branches
      (k - j₁) hsPos hsLe threshold witness b b₁ hthreshold hν
      hbLower hb₁Base hab₂ hBsecond habsorb₂
    have hj₂k : j₂ ≤ k - 1 := hj₂s.trans hsLe
    let b₂ := nestedScale k j₂ b₁
    let q₂ := multigradeWeight k j₂
    let ρ := q₁ * q₂
    let D₂ := ((p : ℝ) ^ (-(b₁ : ℝ))) ^ (Λ / (2 * k))
    have hsecond' : iterationMean p witness.B witness.H b b₁ witness.spacingDepth
        witness.ν (k - j₁) K k Λ witness.coeff witness.system ≤
        C ^ (k - j₁) *
          (iterationMean p witness.B witness.H b₁ b₂ witness.spacingDepth
            witness.ν (k - j₂) K k Λ witness.coeff witness.system) ^ q₂ * D₂ := by
      simpa [iterationMean, multigradeMean, b₂, q₂, D₂] using hsecond
    have hq₂pos : 0 < q₂ := by simpa [q₂] using multigradeWeight_pos hj₂ hj₂k
    have hρpos : 0 < ρ := mul_pos hq₁pos hq₂pos
    have hρlt : ρ < (1 - 1 / (k : ℝ)) ^ 2 := by
      simpa [ρ, q₁, q₂] using
        multigradeWeight_product_lt_iteration_bound hdegree3 hj₁ hj₁k hj₂ hj₂s
    have hb₂Weight : (b₁ : ℝ) ≤ q₂ * b₂ := by
      simpa [b₂, q₂] using multigradeWeight_mul_nestedScale hj₂ hj₂k
    have hb₂rho : (b : ℝ) ≤ ρ * b₂ := by
      have hmul := mul_le_mul_of_nonneg_left hb₂Weight hq₁pos.le
      dsimp [ρ]
      nlinarith [hb₁Weight, hmul]
    have hY : 0 ≤ iterationMean p witness.B witness.H b₁ b₂
        witness.spacingDepth witness.ν (k - j₂) K k Λ witness.coeff
        witness.system := normalizedK_nonneg p witness.B witness.H b₁ b₂
          witness.spacingDepth witness.ν (k - j₂) K k Λ witness.coeff witness.system
    have hX : 0 ≤ iterationMean p witness.B witness.H b b₁
        witness.spacingDepth witness.ν (k - j₁) K k Λ witness.coeff
        witness.system := normalizedK_nonneg p witness.B witness.H b b₁
          witness.spacingDepth witness.ν (k - j₁) K k Λ witness.coeff witness.system
    have hD₂ : 0 ≤ D₂ := Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _
    have hD₂pow : D₂ ^ q₁ ≤ 1 := by
      have hbase : (p : ℝ) ^ (-(b₁ : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast (Fact.out : p.Prime).one_le)
          (neg_nonpos.mpr (by positivity))
      have hinner : D₂ ≤ 1 := Real.rpow_le_one
        (Real.rpow_nonneg (by positivity) _) hbase
        (div_nonneg hierarchy.lambda_pos.le (by positivity))
      exact Real.rpow_le_one hD₂ hinner hq₁pos.le
    have hrawMean := compose_multigrade_bounds hfirst' hsecond' hX hY
      (pow_nonneg hCnonneg _) (pow_nonneg hCnonneg _) hD₁ hD₂ hq₁pos.le hD₂pow
    have hcoefficient : C ^ r * (C ^ (k - j₁)) ^ q₁ ≤ Cstep := by
      have hmemr : r ∈ Finset.range (k + 1) := by simp; omega
      have hmemj : j₁ ∈ Finset.range (k + 1) := by simp; omega
      have hinner : C ^ r * (C ^ (k - j₁)) ^ multigradeWeight k j₁ ≤
          ∑ j ∈ Finset.range (k + 1), C ^ r *
            (C ^ (k - j)) ^ multigradeWeight k j :=
        Finset.single_le_sum (fun j _ => mul_nonneg (pow_nonneg hCnonneg _)
          (Real.rpow_nonneg (pow_nonneg hCnonneg _) _)) hmemj
      have houter :
          (∑ j ∈ Finset.range (k + 1), C ^ r *
              (C ^ (k - j)) ^ multigradeWeight k j) ≤
            ∑ s ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              C ^ s * (C ^ (k - j)) ^ multigradeWeight k j :=
        Finset.single_le_sum
          (f := fun s => ∑ j ∈ Finset.range (k + 1),
            C ^ s * (C ^ (k - j)) ^ multigradeWeight k j)
          (fun s _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (pow_nonneg hCnonneg _)
              (Real.rpow_nonneg (pow_nonneg hCnonneg _) _)) hmemr
      dsimp [Cstep, q₁]
      exact (hinner.trans houter).trans (le_add_of_nonneg_left (pow_nonneg hCnonneg _))
    have hmean : iterationMean p witness.B witness.H a b witness.spacingDepth
        witness.ν r K k Λ witness.coeff witness.system ≤
        Cstep * (iterationMean p witness.B witness.H b₁ b₂ witness.spacingDepth
          witness.ν (k - j₂) K k Λ witness.coeff witness.system) ^ ρ * D₁ :=
      hrawMean.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoefficient (Real.rpow_nonneg hY ρ)) hD₁)
    have hexpands : (1 + 2 / (k : ℝ)) * b ≤ b₂ := by
      have hsquare : (1 + 2 / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ 2 < 1 := by
        field_simp [hkReal.ne']
        nlinarith
      have hfactorPos : 0 < 1 + 2 / (k : ℝ) := by positivity
      have hρbound : (1 + 2 / (k : ℝ)) * ρ < 1 :=
        (mul_lt_mul_of_pos_left hρlt hfactorPos).trans_le hsquare.le
      nlinarith [hb₂rho, mul_pos hbposReal hρpos]
    refine ⟨{
      nextA := b₁
      nextB := b₂
      nextR := k - j₂
      rho := ρ
      mean_bound := hmean
      nextA_lower := by nlinarith [hb₁Base, hδθ]
      nextB_lower := by
        have hbone : (b : ℝ) ≤ b₂ := by
          calc
            (b : ℝ) ≤ (1 + 2 / (k : ℝ)) * b := by
              nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hkReal.le]
            _ ≤ b₂ := hexpands
        exact hb.trans hbone
      rank_scale := by
        rw [Nat.sub_sub_self (show j₂ ≤ k by omega)]
        simpa [b₂] using nestedScale_rank_scale hj₂ hj₂k
      rank_pos := by omega
      rank_le := by omega
      rho_pos := hρpos
      rho_lt := hρlt
      nextB_expands := hexpands
      nextB_le := (nestedScale_le_k_mul hj₂ hj₂k).trans
        ((Nat.mul_le_mul_left k hb₁Upper).trans (by simp [pow_two, mul_assoc]))
      nextB_eq := by
        dsimp [b₂]
        convert nestedScale_result_eq (k := k) (j := j₂) (b := b₁) hj₂k using 1
        norm_num [Nat.cast_sub (show j₂ ≤ k by omega)]
      rho_nextB := hb₂rho
      nextA_le := hb₁Upper.trans
        (Nat.mul_le_mul_right b (show k ≤ k ^ 2 by nlinarith)) }
    ⟩

structure IterationState (B k θ : ℕ) (δ : ℝ) where
  fuel : ℕ
  a : ℕ
  b : ℕ
  r : ℕ
  rho : ℝ
  rank_pos : 1 ≤ r
  rank_le : r ≤ k - 1
  a_lower : δ * θ ≤ a
  b_lower : (k : ℝ) ^ 2 * δ * θ ≤ b
  rank_scale : r * a ≤ (k - r + 1) * b
  ambient_depth : k ^ (2 * fuel + 2) * b ≤ B

def IterativeStepResult.toIterationState
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ} (previous : IterationState B k θ δ)
    (result : IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
      previous.a previous.b previous.r)
    (hactive : 0 < previous.fuel) : IterationState B k θ δ where
  fuel := previous.fuel - 1
  a := result.nextA
  b := result.nextB
  r := result.nextR
  rho := result.rho
  rank_pos := result.rank_pos
  rank_le := result.rank_le
  a_lower := result.nextA_lower
  b_lower := result.nextB_lower
  rank_scale := result.rank_scale
  ambient_depth := by
    obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero hactive.ne'
    rw [hfuel]
    calc
      k ^ (2 * fuel + 2) * result.nextB ≤
          k ^ (2 * fuel + 2) * (k ^ 2 * previous.b) :=
        Nat.mul_le_mul_left _ result.nextB_le
      _ = k ^ (2 * (fuel + 1) + 2) * previous.b := by
        rw [← mul_assoc, ← pow_add]
        congr 2
      _ ≤ B := by simpa [hfuel] using previous.ambient_depth

def IterationTransition (p B H c ν K k : ℕ) [Fact p.Prime]
    (Λ δ : ℝ) (θ : ℕ) (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (Cstep : ℝ) (previous next : IterationState B k θ δ) : Prop :=
  ∃ (hactive : 0 < previous.fuel)
      (result : IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
        previous.a previous.b previous.r),
    next = result.toIterationState previous hactive

def initialIterationState (B k θ N : ℕ) (δ : ℝ)
    (hdegree : 2 ≤ k)
    (hdelta_small : (k : ℝ) ^ 2 * δ ≤ 1)
    (hdepth : k ^ (2 * N + 2) * θ ≤ B) : IterationState B k θ δ where
  fuel := N
  a := θ
  b := θ
  r := 1
  rho := 1
  rank_pos := le_rfl
  rank_le := by omega
  a_lower := by
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hk' : (1 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hk 2
    nlinarith
  b_lower := by
    nlinarith
  rank_scale := by
    simp only [Nat.one_mul]
    nlinarith
  ambient_depth := hdepth

def LargeWitness.initialIterationState
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold) :
    IterationState witness.B k witness.θ δ := by
  apply Submission.VMVT.Padic.initialIterationState
      witness.B k witness.θ N δ hierarchy.degree_ge_two
      hierarchy.delta_small.le
  have hheight_le : witness.H ≤ witness.B := by
    rw [witness.height_eq]
    apply Nat.ceil_le.mpr
    have hkNat : 0 < k := lt_of_lt_of_le (by norm_num) hierarchy.degree_ge_two
    have hk : (0 : ℝ) < k := by exact_mod_cast hkNat
    rw [div_le_iff₀ hk]
    have hkoneNat : 1 ≤ k := le_trans (by norm_num) hierarchy.degree_ge_two
    have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hkoneNat
    simpa using mul_le_mul_of_nonneg_left hkone
      (show (0 : ℝ) ≤ witness.B by positivity)
  have hscale_lt : k ^ (2 * N + 2) * witness.θ < witness.H := by
    nlinarith [witness.terminal_scale]
  exact (Nat.le_of_lt hscale_lt).trans hheight_le

def LargeWitness.restrictThreshold
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ}
    {largeThreshold smallThreshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy largeThreshold)
    (hthreshold : smallThreshold ≤ largeThreshold) :
    LargeWitness p k K N Λ ε τ δ μ hierarchy smallThreshold :=
  { witness with threshold_le := hthreshold.trans witness.threshold_le }

structure UniformIterativeStepPackage
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ) where
  Cstep : ℝ
  constant_nonneg : 0 ≤ Cstep
  threshold : ℕ
  threshold_pos : 0 < threshold
  step : ∀ (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
      (previous : IterationState witness.B k witness.θ δ),
      0 < previous.fuel →
      Nonempty (IterativeStepResult p witness.B witness.H witness.spacingDepth
        witness.ν K k Λ δ witness.θ witness.coeff witness.system Cstep
        previous.a previous.b previous.r)

set_option maxHeartbeats 400000 in
theorem exists_uniform_iterative_step_package
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0) :
    Nonempty (UniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy) := by
  by_cases hquadratic : k = 2
  · subst k
    obtain ⟨Cstep, hCstep, threshold, hthreshold, hstep⟩ :=
      quadratic_iterative_step p K N Λ ε τ δ μ hierarchy hlower
    refine ⟨{
      Cstep := Cstep
      constant_nonneg := hCstep
      threshold := threshold
      threshold_pos := hthreshold
      step := ?_ }
    ⟩
    intro witness previous hactive
    apply hstep witness previous.a previous.b previous.r
      previous.rank_pos previous.rank_le previous.a_lower previous.b_lower
      previous.rank_scale
    obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero hactive.ne'
    have hpow : 8 ≤ 2 ^ (2 * previous.fuel + 2) := by
      rw [hfuel]
      calc
        8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (2 * (fuel + 1) + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.mul_le_mul_right previous.b hpow).trans previous.ambient_depth
  · have hdegree3 : 3 ≤ k := by
      have hdegree2 := hierarchy.degree_ge_two
      omega
    obtain ⟨Cstep, hCstep, threshold, hthreshold, hstep⟩ :=
      expanding_monograde_step p k K N Λ ε τ δ μ hdegree3 hierarchy hlower
    refine ⟨{
      Cstep := Cstep
      constant_nonneg := hCstep
      threshold := threshold
      threshold_pos := hthreshold
      step := ?_ }
    ⟩
    intro witness previous hactive
    have hpow : k ^ 2 ≤ k ^ (2 * previous.fuel + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hdepth : k ^ 2 * previous.b ≤ witness.B :=
      (Nat.mul_le_mul_right previous.b hpow).trans previous.ambient_depth
    obtain ⟨result⟩ := hstep witness previous.a previous.b previous.r
      previous.rank_pos previous.rank_le previous.a_lower previous.b_lower
      previous.rank_scale hdepth
    exact ⟨result.toIterativeStepResult hierarchy.degree_ge_two⟩

noncomputable def uniformIterativeStepPackage
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0) :
    UniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy :=
  Classical.choice
    (exists_uniform_iterative_step_package p k K N Λ ε τ δ μ hierarchy hlower)

private def nextIterationState
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ}
    (step : ∀ previous : IterationState B k θ δ,
      0 < previous.fuel →
        Nonempty (IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
          previous.a previous.b previous.r))
    (previous : IterationState B k θ δ) : IterationState B k θ δ :=
  if hactive : 0 < previous.fuel then
    (Classical.choice (step previous hactive)).toIterationState previous hactive
  else previous

private def iterationParams
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ}
    (initial : IterationState B k θ δ)
    (step : ∀ previous : IterationState B k θ δ,
      0 < previous.fuel →
        Nonempty (IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
          previous.a previous.b previous.r)) :
    ℕ → IterationState B k θ δ
  | 0 => initial
  | n + 1 => nextIterationState step (iterationParams initial step n)

@[simp] private theorem iterationParams_zero
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ}
    (initial : IterationState B k θ δ)
    (step : ∀ previous : IterationState B k θ δ,
      0 < previous.fuel →
        Nonempty (IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
          previous.a previous.b previous.r)) :
    iterationParams initial step 0 = initial := rfl

@[simp] private theorem iterationParams_succ
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ}
    (initial : IterationState B k θ δ)
    (step : ∀ previous : IterationState B k θ δ,
      0 < previous.fuel →
        Nonempty (IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
          previous.a previous.b previous.r))
    (n : ℕ) :
    iterationParams initial step (n + 1) =
      nextIterationState step (iterationParams initial step n) := rfl

private theorem iterationParams_transition
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ}
    (initial : IterationState B k θ δ)
    (step : ∀ previous : IterationState B k θ δ,
      0 < previous.fuel →
        Nonempty (IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
          previous.a previous.b previous.r))
    (n : ℕ) (hactive : 0 < (iterationParams initial step n).fuel) :
    IterationTransition p B H c ν K k Λ δ θ γ φ Cstep
      (iterationParams initial step n) (iterationParams initial step (n + 1)) := by
  rw [iterationParams_succ]
  unfold nextIterationState
  rw [dif_pos hactive]
  exact ⟨hactive, Classical.choice (step _ hactive), rfl⟩

private theorem iterationParams_fuel
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ}
    (initial : IterationState B k θ δ)
    (step : ∀ previous : IterationState B k θ δ,
      0 < previous.fuel →
        Nonempty (IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
          previous.a previous.b previous.r))
    (n : ℕ) :
    (iterationParams initial step n).fuel = initial.fuel - n := by
  induction n with
  | zero => simp
  | succ n inductionHypothesis =>
      rw [iterationParams_succ]
      unfold nextIterationState
      split_ifs with hactive
      · change (iterationParams initial step n).fuel - 1 = initial.fuel - (n + 1)
        rw [inductionHypothesis]
        omega
      · rw [inductionHypothesis]
        omega

private theorem iterationParams_bound_10_3
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ}
    (hdegree : 2 ≤ k)
    (initial : IterationState B k θ δ)
    (hinitial : initial.a = θ ∧ initial.b = θ)
    (step : ∀ previous : IterationState B k θ δ,
      0 < previous.fuel →
        Nonempty (IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
          previous.a previous.b previous.r))
    (n : ℕ) (hn : n ≤ initial.fuel) :
    1 ≤ (iterationParams initial step n).r ∧
      (iterationParams initial step n).r ≤ k - 1 ∧
      (k : ℝ) ^ 2 * δ * θ ≤ (iterationParams initial step n).b ∧
      max (iterationParams initial step n).a (iterationParams initial step n).b ≤
        k ^ (2 * n + 2) * θ := by
  have hscale : ∀ m : ℕ, m ≤ initial.fuel →
      max (iterationParams initial step m).a
        (iterationParams initial step m).b ≤ k ^ (2 * m + 2) * θ := by
    intro m hm
    induction m with
    | zero =>
        simp only [iterationParams_zero, hinitial.1, hinitial.2, max_self]
        exact Nat.le_mul_of_pos_left θ (pow_pos (by omega) 2)
    | succ m inductionHypothesis =>
        have hprevious : m ≤ initial.fuel := by omega
        have hactive : 0 < (iterationParams initial step m).fuel := by
          rw [iterationParams_fuel]
          omega
        obtain ⟨_, result, hnext⟩ :=
          iterationParams_transition initial step m hactive
        rw [iterationParams_succ] at hnext
        rw [iterationParams_succ]
        rw [hnext]
        change max result.nextA result.nextB ≤ k ^ (2 * (m + 1) + 2) * θ
        have hnextMax : max result.nextA result.nextB ≤ k ^ 2 *
            (iterationParams initial step m).b :=
          max_le result.nextA_le result.nextB_le
        calc
          max result.nextA result.nextB ≤
              k ^ 2 * (iterationParams initial step m).b := hnextMax
          _ ≤ k ^ 2 * max (iterationParams initial step m).a
              (iterationParams initial step m).b :=
            Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
          _ ≤ k ^ 2 * (k ^ (2 * m + 2) * θ) :=
            Nat.mul_le_mul_left _ (inductionHypothesis hprevious)
          _ = k ^ (2 * (m + 1) + 2) * θ := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            omega
  exact ⟨(iterationParams initial step n).rank_pos,
    (iterationParams initial step n).rank_le,
    (iterationParams initial step n).b_lower, hscale n hn⟩

theorem iterationParams_bound_10_4
    {B k θ : ℕ} {δ : ℝ} (state : IterationState B k θ δ) :
    δ * θ ≤ state.a ∧
      (state.a : ℝ) ≤ (((k - state.r + 1) * state.b : ℕ) : ℝ) / state.r := by
  refine ⟨state.a_lower, ?_⟩
  rw [le_div_iff₀]
  · exact_mod_cast (show state.a * state.r ≤ (k - state.r + 1) * state.b by
      simpa [Nat.mul_comm] using state.rank_scale)
  · exact_mod_cast state.rank_pos

private theorem iterationParams_bound_10_5
    {p B H c ν K k : ℕ} [Fact p.Prime]
    {Λ δ : ℝ} {θ : ℕ} {γ : Coeff} {φ : Fin k → Polynomial ℤ}
    {Cstep : ℝ}
    (initial : IterationState B k θ δ)
    (step : ∀ previous : IterationState B k θ δ,
      0 < previous.fuel →
        Nonempty (IterativeStepResult p B H c ν K k Λ δ θ γ φ Cstep
          previous.a previous.b previous.r))
    (n : ℕ) (hn : n < initial.fuel) :
    0 < (iterationParams initial step (n + 1)).rho ∧
      (iterationParams initial step (n + 1)).rho < 1 ∧
      ((iterationParams initial step n).b : ℝ) ≤
        (iterationParams initial step (n + 1)).rho *
          (iterationParams initial step (n + 1)).b := by
  have hactive : 0 < (iterationParams initial step n).fuel := by
    rw [iterationParams_fuel]
    omega
  obtain ⟨_, result, hnext⟩ := iterationParams_transition initial step n hactive
  rw [iterationParams_succ] at hnext
  rw [iterationParams_succ]
  rw [hnext]
  exact ⟨result.rho_pos, result.rho_lt_one, result.rho_nextB⟩

noncomputable def UniformIterativeStepPackage.canonicalIterationParams
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ}
    (package : UniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy package.threshold) :
    ℕ → IterationState witness.B k witness.θ δ :=
  iterationParams witness.initialIterationState (package.step witness)

@[simp] theorem UniformIterativeStepPackage.canonicalIterationParams_zero
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ}
    (package : UniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy package.threshold) :
    package.canonicalIterationParams witness 0 = witness.initialIterationState := rfl

theorem UniformIterativeStepPackage.canonicalIterationParams_transition
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ}
    (package : UniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy package.threshold)
    (n : ℕ)
    (hactive : 0 < (package.canonicalIterationParams witness n).fuel) :
    IterationTransition p witness.B witness.H witness.spacingDepth witness.ν K k
      Λ δ witness.θ witness.coeff witness.system package.Cstep
      (package.canonicalIterationParams witness n)
      (package.canonicalIterationParams witness (n + 1)) := by
  exact iterationParams_transition witness.initialIterationState
    (package.step witness) n hactive

theorem UniformIterativeStepPackage.canonicalIterationParams_fuel
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ}
    (package : UniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy package.threshold)
    (n : ℕ) :
    (package.canonicalIterationParams witness n).fuel = N - n := by
  exact iterationParams_fuel witness.initialIterationState (package.step witness) n

theorem UniformIterativeStepPackage.canonicalIterationParams_bound_10_3
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ}
    (package : UniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy package.threshold)
    (n : ℕ) (hn : n ≤ N) :
    1 ≤ (package.canonicalIterationParams witness n).r ∧
      (package.canonicalIterationParams witness n).r ≤ k - 1 ∧
      (k : ℝ) ^ 2 * δ * witness.θ ≤
        (package.canonicalIterationParams witness n).b ∧
      max (package.canonicalIterationParams witness n).a
          (package.canonicalIterationParams witness n).b ≤
        k ^ (2 * n + 2) * witness.θ := by
  exact iterationParams_bound_10_3 hierarchy.degree_ge_two
    witness.initialIterationState ⟨rfl, rfl⟩ (package.step witness) n hn

theorem UniformIterativeStepPackage.canonicalIterationParams_bound_10_5
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ}
    (package : UniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy package.threshold)
    (n : ℕ) (hn : n < N) :
    0 < (package.canonicalIterationParams witness (n + 1)).rho ∧
      (package.canonicalIterationParams witness (n + 1)).rho < 1 ∧
      ((package.canonicalIterationParams witness n).b : ℝ) ≤
        (package.canonicalIterationParams witness (n + 1)).rho *
          (package.canonicalIterationParams witness (n + 1)).b := by
  exact iterationParams_bound_10_5 witness.initialIterationState
    (package.step witness) n hn

noncomputable def uniformIterationParams
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold) :
    ℕ → IterationState witness.B k witness.θ δ :=
  UniformIterativeStepPackage.canonicalIterationParams
    (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower) witness

@[simp] theorem uniformIterationParams_zero
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold) :
    uniformIterationParams hierarchy hlower witness 0 =
      witness.initialIterationState := rfl

theorem uniformIterationParams_fuel
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) :
    (uniformIterationParams hierarchy hlower witness n).fuel = N - n := by
  exact UniformIterativeStepPackage.canonicalIterationParams_fuel
    (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower) witness n

theorem uniformIterationParams_transition
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) (hactive : 0 < (uniformIterationParams hierarchy hlower witness n).fuel) :
    IterationTransition p witness.B witness.H witness.spacingDepth witness.ν K k
      Λ δ witness.θ witness.coeff witness.system
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).Cstep
      (uniformIterationParams hierarchy hlower witness n)
      (uniformIterationParams hierarchy hlower witness (n + 1)) := by
  exact UniformIterativeStepPackage.canonicalIterationParams_transition
    (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower)
      witness n hactive

theorem uniformIterationParams_bound_10_3
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) (hn : n ≤ N) :
    1 ≤ (uniformIterationParams hierarchy hlower witness n).r ∧
      (uniformIterationParams hierarchy hlower witness n).r ≤ k - 1 ∧
      (k : ℝ) ^ 2 * δ * witness.θ ≤
        (uniformIterationParams hierarchy hlower witness n).b ∧
      max (uniformIterationParams hierarchy hlower witness n).a
          (uniformIterationParams hierarchy hlower witness n).b ≤
        k ^ (2 * n + 2) * witness.θ := by
  exact UniformIterativeStepPackage.canonicalIterationParams_bound_10_3
    (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower)
      witness n hn

theorem uniformIterationParams_bound_10_5
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) (hn : n < N) :
    0 < (uniformIterationParams hierarchy hlower witness (n + 1)).rho ∧
      (uniformIterationParams hierarchy hlower witness (n + 1)).rho < 1 ∧
      ((uniformIterationParams hierarchy hlower witness n).b : ℝ) ≤
        (uniformIterationParams hierarchy hlower witness (n + 1)).rho *
          (uniformIterationParams hierarchy hlower witness (n + 1)).b := by
  exact UniformIterativeStepPackage.canonicalIterationParams_bound_10_5
    (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower)
      witness n hn

private lemma accumulateMeanBounds
    (N : ℕ) (M R rho b : ℕ → ℝ) (C P d θ : ℝ)
    (hC : 0 ≤ C) (hP : 1 ≤ P) (hd : 0 ≤ d)
    (hM : ∀ n, 0 ≤ M n)
    (hRzero : R 0 = 1)
    (hRsucc : ∀ n, R (n + 1) = R n * rho (n + 1))
    (hR : ∀ n, n ≤ N → 0 < R n ∧ R n ≤ 1)
    (hRb : ∀ n, n ≤ N → θ ≤ R n * b n)
    (hstep : ∀ n, n < N →
      M n ≤ C * (M (n + 1)) ^ (rho (n + 1)) * P ^ (-(b n) * d)) :
    ∀ n, n ≤ N →
      M 0 ≤ (max 1 C) ^ n * (M n) ^ (R n) *
        P ^ (-((n : ℝ) * θ) * d) := by
  intro n hn
  induction n with
  | zero => simp [hRzero]
  | succ n inductionHypothesis =>
      have hnN : n < N := by omega
      have ih := inductionHypothesis (by omega)
      have hRn := hR n (by omega)
      have hstepN := hstep n hnN
      have hstepPow := Real.rpow_le_rpow (hM n) hstepN hRn.1.le
      have hAone : 1 ≤ max 1 C := le_max_left _ _
      have hAnonneg : 0 ≤ max 1 C := zero_le_one.trans hAone
      have hCpow : C ^ (R n) ≤ max 1 C := by
        calc
          C ^ (R n) ≤ (max 1 C) ^ (R n) :=
            Real.rpow_le_rpow hC (le_max_right _ _) hRn.1.le
          _ ≤ max 1 C := Real.rpow_le_self_of_one_le hAone hRn.2
      have hstepPow' :
          (M n) ^ (R n) ≤ max 1 C * (M (n + 1)) ^ (R (n + 1)) *
            P ^ ((-(b n) * d) * R n) := by
        calc
          (M n) ^ (R n) ≤
              (C * (M (n + 1)) ^ (rho (n + 1)) * P ^ (-(b n) * d)) ^
                (R n) := hstepPow
          _ = C ^ (R n) * (M (n + 1)) ^ (rho (n + 1) * R n) *
                P ^ ((-(b n) * d) * R n) := by
            rw [Real.mul_rpow
                (mul_nonneg hC (Real.rpow_nonneg (hM (n + 1)) _))
                (Real.rpow_nonneg (zero_le_one.trans hP) _),
              Real.mul_rpow hC (Real.rpow_nonneg (hM (n + 1)) _),
              ← Real.rpow_mul (hM (n + 1)),
              ← Real.rpow_mul (zero_le_one.trans hP)]
          _ ≤ max 1 C * (M (n + 1)) ^ (rho (n + 1) * R n) *
                P ^ ((-(b n) * d) * R n) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hCpow
                (Real.rpow_nonneg (hM (n + 1)) _))
              (Real.rpow_nonneg (zero_le_one.trans hP) _)
          _ = max 1 C * (M (n + 1)) ^ (R (n + 1)) *
                P ^ ((-(b n) * d) * R n) := by
            rw [hRsucc]
            congr 3
            ring
      have hscaled := mul_le_mul_of_nonneg_right (hRb n (by omega)) hd
      have hexponent :
          ((-(b n) * d) * R n) + (-((n : ℝ) * θ) * d) ≤
            (-(((n + 1 : ℕ) : ℝ) * θ) * d) := by
        push_cast
        nlinarith
      have hdecay :
          P ^ ((-(b n) * d) * R n) * P ^ (-((n : ℝ) * θ) * d) ≤
            P ^ (-(((n + 1 : ℕ) : ℝ) * θ) * d) := by
        rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hP)]
        exact Real.rpow_le_rpow_of_exponent_le hP hexponent
      calc
        M 0 ≤ (max 1 C) ^ n * (M n) ^ (R n) *
            P ^ (-((n : ℝ) * θ) * d) := ih
        _ ≤ (max 1 C) ^ n *
              (max 1 C * (M (n + 1)) ^ (R (n + 1)) *
                P ^ ((-(b n) * d) * R n)) *
              P ^ (-((n : ℝ) * θ) * d) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hstepPow' (pow_nonneg hAnonneg _))
              (Real.rpow_nonneg (zero_le_one.trans hP) _)
        _ = (max 1 C) ^ (n + 1) * (M (n + 1)) ^ (R (n + 1)) *
              (P ^ ((-(b n) * d) * R n) * P ^ (-((n : ℝ) * θ) * d)) := by
            rw [pow_succ]
            ring
        _ ≤ (max 1 C) ^ (n + 1) * (M (n + 1)) ^ (R (n + 1)) *
              P ^ (-(((n + 1 : ℕ) : ℝ) * θ) * d) := by
            exact mul_le_mul_of_nonneg_left hdecay
              (mul_nonneg (pow_nonneg hAnonneg _)
                (Real.rpow_nonneg (hM (n + 1)) _))

def uniformIterationWeight
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, (uniformIterationParams hierarchy hlower witness i).rho

@[simp] theorem uniformIterationWeight_zero
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold) :
    uniformIterationWeight hierarchy hlower witness 0 = 1 := by
  simp [uniformIterationWeight]

theorem uniformIterationWeight_succ
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) :
    uniformIterationWeight hierarchy hlower witness (n + 1) =
      uniformIterationWeight hierarchy hlower witness n *
        (uniformIterationParams hierarchy hlower witness (n + 1)).rho := by
  unfold uniformIterationWeight
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]

theorem uniformIterationWeight_pos_le_one
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) (hn : n ≤ N) :
    0 < uniformIterationWeight hierarchy hlower witness n ∧
      uniformIterationWeight hierarchy hlower witness n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n inductionHypothesis =>
      have ih := inductionHypothesis (by omega)
      have hρ := uniformIterationParams_bound_10_5 hierarchy hlower witness n (by omega)
      rw [uniformIterationWeight_succ]
      exact ⟨mul_pos ih.1 hρ.1, mul_le_one₀ ih.2 hρ.1.le hρ.2.1.le⟩

theorem uniformIterationWeight_mul_b_lower
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) (hn : n ≤ N) :
    (witness.θ : ℝ) ≤ uniformIterationWeight hierarchy hlower witness n *
      (uniformIterationParams hierarchy hlower witness n).b := by
  induction n with
  | zero =>
      rw [uniformIterationWeight_zero, uniformIterationParams_zero]
      simp [LargeWitness.initialIterationState, initialIterationState]
  | succ n inductionHypothesis =>
      have ih := inductionHypothesis (by omega)
      have hR := uniformIterationWeight_pos_le_one hierarchy hlower witness n (by omega)
      have hρ := uniformIterationParams_bound_10_5 hierarchy hlower witness n (by omega)
      rw [uniformIterationWeight_succ]
      calc
        (witness.θ : ℝ) ≤ uniformIterationWeight hierarchy hlower witness n *
            (uniformIterationParams hierarchy hlower witness n).b := ih
        _ ≤ uniformIterationWeight hierarchy hlower witness n *
            ((uniformIterationParams hierarchy hlower witness (n + 1)).rho *
              (uniformIterationParams hierarchy hlower witness (n + 1)).b) :=
          mul_le_mul_of_nonneg_left hρ.2.2 hR.1.le
        _ = (uniformIterationWeight hierarchy hlower witness n *
              (uniformIterationParams hierarchy hlower witness (n + 1)).rho) *
            (uniformIterationParams hierarchy hlower witness (n + 1)).b := by ring

def uniformIterationMean
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) : ℝ :=
  let state := uniformIterationParams hierarchy hlower witness n
  iterationMean p witness.B witness.H state.a state.b witness.spacingDepth
    witness.ν state.r K k Λ witness.coeff witness.system

@[simp] theorem uniformIterationMean_zero
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold) :
    uniformIterationMean hierarchy hlower witness 0 =
      iterationMean p witness.B witness.H witness.θ witness.θ
        witness.spacingDepth witness.ν 1 K k Λ witness.coeff witness.system := by
  simp [uniformIterationMean, LargeWitness.initialIterationState,
    initialIterationState]

lemma uniformIterationMean_nonneg
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) :
    0 ≤ uniformIterationMean hierarchy hlower witness n := by
  exact normalizedK_nonneg p witness.B witness.H
    (uniformIterationParams hierarchy hlower witness n).a
    (uniformIterationParams hierarchy hlower witness n).b witness.spacingDepth
    witness.ν (uniformIterationParams hierarchy hlower witness n).r K k Λ
    witness.coeff witness.system

theorem uniformIterationMean_step
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) (hn : n < N) :
    uniformIterationMean hierarchy hlower witness n ≤
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).Cstep *
        (uniformIterationMean hierarchy hlower witness (n + 1)) ^
          (uniformIterationParams hierarchy hlower witness (n + 1)).rho *
        (p : ℝ) ^
          (-((uniformIterationParams hierarchy hlower witness n).b : ℝ) *
            (Λ / (2 * k))) := by
  have hactive : 0 < (uniformIterationParams hierarchy hlower witness n).fuel := by
    rw [uniformIterationParams_fuel]
    omega
  obtain ⟨_, result, hnext⟩ :=
    uniformIterationParams_transition hierarchy hlower witness n hactive
  have hmean := result.mean_bound
  rw [← Real.rpow_mul (Nat.cast_nonneg p)] at hmean
  have haNext := congrArg IterationState.a hnext
  have hbNext := congrArg IterationState.b hnext
  have hrNext := congrArg IterationState.r hnext
  have hρNext := congrArg IterationState.rho hnext
  simp only [uniformIterationMean]
  rw [haNext, hbNext, hrNext, hρNext]
  simpa [iterationMean, IterativeStepResult.toIterationState, mul_assoc] using hmean

theorem uniformIterationParams_bound_10_6_dynamic
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) (hn : n ≤ N) :
    uniformIterationMean hierarchy hlower witness 0 ≤
      (max 1 (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).Cstep) ^ n *
        (uniformIterationMean hierarchy hlower witness n) ^
          (uniformIterationWeight hierarchy hlower witness n) *
        (p : ℝ) ^
          (-((n : ℝ) * witness.θ) * (Λ / (2 * k))) := by
  apply accumulateMeanBounds N
    (uniformIterationMean hierarchy hlower witness)
    (uniformIterationWeight hierarchy hlower witness)
    (fun i => (uniformIterationParams hierarchy hlower witness i).rho)
    (fun i => ((uniformIterationParams hierarchy hlower witness i).b : ℝ))
    (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).Cstep
    (p : ℝ) (Λ / (2 * k)) witness.θ
  · exact UniformIterativeStepPackage.constant_nonneg
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower)
  · exact_mod_cast (Fact.out : p.Prime).one_le
  · exact div_nonneg hierarchy.lambda_pos.le (by positivity)
  · exact uniformIterationMean_nonneg hierarchy hlower witness
  · exact uniformIterationWeight_zero hierarchy hlower witness
  · exact uniformIterationWeight_succ hierarchy hlower witness
  · exact uniformIterationWeight_pos_le_one hierarchy hlower witness
  · exact uniformIterationWeight_mul_b_lower hierarchy hlower witness
  · exact uniformIterationMean_step hierarchy hlower witness
  · exact hn

noncomputable def uniformIterationAccumulatedConstant
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0) : ℝ :=
  (max 1 (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).Cstep) ^ N

lemma uniformIterationAccumulatedConstant_nonneg
    (p k K N : ℕ) [Fact p.Prime] (Λ ε τ δ μ : ℝ)
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0) :
    0 ≤ uniformIterationAccumulatedConstant p k K N Λ ε τ δ μ hierarchy hlower := by
  exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _

theorem uniformIterationParams_bound_10_6
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (n : ℕ) (hn : n ≤ N) :
    uniformIterationMean hierarchy hlower witness 0 ≤
      uniformIterationAccumulatedConstant p k K N Λ ε τ δ μ hierarchy hlower *
        (uniformIterationMean hierarchy hlower witness n) ^
          (uniformIterationWeight hierarchy hlower witness n) *
        (p : ℝ) ^
          (-((n : ℝ) * witness.θ) * (Λ / (2 * k))) := by
  have hdynamic := uniformIterationParams_bound_10_6_dynamic
    hierarchy hlower witness n hn
  have hAone : 1 ≤
      max 1 (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).Cstep :=
    le_max_left _ _
  have hpower := pow_le_pow_right₀ hAone hn
  have hmeanPower : 0 ≤ (uniformIterationMean hierarchy hlower witness n) ^
      (uniformIterationWeight hierarchy hlower witness n) :=
    Real.rpow_nonneg (uniformIterationMean_nonneg hierarchy hlower witness n) _
  have hdecay : 0 ≤ (p : ℝ) ^
      (-((n : ℝ) * witness.θ) * (Λ / (2 * k))) :=
    Real.rpow_nonneg (Nat.cast_nonneg p) _
  refine hdynamic.trans ?_
  simpa [uniformIterationAccumulatedConstant] using
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpower hmeanPower) hdecay

theorem iterationParams_terminal_depth
    {B H k θ N : ℕ} {δ : ℝ}
    (state : IterationState B k θ δ)
    (hscale : max state.a state.b ≤ k ^ (2 * N + 2) * θ)
    (hterminal : 2 * k ^ (2 * N + 2) * θ < H)
    (hdelta : δ < 1 / 2) :
    (max state.a state.b : ℝ) < H / 2 ∧ H / 2 ≤ (1 - δ) * H := by
  have hscaleReal : (max state.a state.b : ℝ) ≤
      k ^ (2 * N + 2) * θ := by exact_mod_cast hscale
  have hterminalReal : ((2 * k ^ (2 * N + 2) * θ : ℕ) : ℝ) < H := by
    exact_mod_cast hterminal
  push_cast at hterminalReal
  have hH : 0 ≤ (H : ℝ) := by positivity
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    calc
      (max state.a state.b : ℝ) * 2 ≤
          ((k : ℝ) ^ (2 * N + 2) * θ) * 2 := by
        exact mul_le_mul_of_nonneg_right hscaleReal (by norm_num)
      _ < H := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hterminalReal
  · have hmul := mul_le_mul_of_nonneg_right (le_of_lt hdelta) hH
    nlinarith

lemma LargeWitness.nu_le_iterationState_scales
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (state : IterationState witness.B k witness.θ δ) :
    witness.ν ≤ state.a ∧ witness.ν ≤ state.b := by
  have hδpos : 0 < δ := hierarchy.tau_pos.trans hierarchy.tau_lt_delta
  have hδone : δ < 1 := hierarchy.delta_lt_half.trans (by norm_num)
  have hδsq : δ ^ 2 * witness.θ ≤ δ * witness.θ := by
    have hθ : (0 : ℝ) ≤ witness.θ := by positivity
    have hδsqbase : δ ^ 2 ≤ δ := by nlinarith
    exact mul_le_mul_of_nonneg_right hδsqbase hθ
  have hkνa : k * witness.ν ≤ state.a := by
    have hreal : ((k * witness.ν : ℕ) : ℝ) ≤ state.a := by
      simpa only [Nat.cast_mul] using
        witness.extraction_scale.le.trans (hδsq.trans state.a_lower)
    exact_mod_cast hreal
  have hνa : witness.ν ≤ state.a :=
    (Nat.le_mul_of_pos_left witness.ν
      (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two)).trans hkνa
  have hδb : δ * witness.θ ≤ state.b := by
    have hkoneNat : 1 ≤ k := le_trans (by norm_num) hierarchy.degree_ge_two
    have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hkoneNat
    have hksq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hkone
    have hδθ : 0 ≤ δ * witness.θ := mul_nonneg hδpos.le (by positivity)
    exact (le_mul_of_one_le_left hδθ hksq).trans (by
      simpa only [mul_assoc] using state.b_lower)
  have hkνb : k * witness.ν ≤ state.b := by
    have hreal : ((k * witness.ν : ℕ) : ℝ) ≤ state.b := by
      simpa only [Nat.cast_mul] using
        witness.extraction_scale.le.trans (hδsq.trans hδb)
    exact_mod_cast hreal
  have hνb : witness.ν ≤ state.b :=
    (Nat.le_mul_of_pos_left witness.ν
      (Nat.zero_lt_two.trans_le hierarchy.degree_ge_two)).trans hkνb
  exact ⟨hνa, hνb⟩

theorem terminal_normalizedK_le
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0) :
    ∃ (C : ℝ) (terminalThreshold : ℕ), 0 ≤ C ∧
      ∀ witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
          (max
            (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold
            terminalThreshold),
        let packageWitness := witness.restrictThreshold
          (Nat.le_max_left
            (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold
            terminalThreshold)
        let terminalState := uniformIterationParams hierarchy hlower packageWitness N
        normalizedK p witness.B witness.H terminalState.a terminalState.b
            witness.spacingDepth witness.ν terminalState.r K k Λ
            witness.coeff witness.system ≤
          C * ((p : ℝ) ^ witness.H) ^ ε := by
  obtain ⟨C, terminalThreshold, hC, hestimate⟩ :=
    uniform_normalizedK_estimate p k ε τ δ hierarchy.degree_lt_prime
      hierarchy.epsilon_pos hierarchy.tau_pos hierarchy.tau_lt_delta
      (hierarchy.delta_lt_half.trans (by norm_num))
  refine ⟨C, terminalThreshold, hC, ?_⟩
  intro witness
  let packageWitness := witness.restrictThreshold
    (Nat.le_max_left
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold
      terminalThreshold)
  let terminalState := uniformIterationParams hierarchy hlower packageWitness N
  have hparams := uniformIterationParams_bound_10_3 hierarchy hlower packageWitness N le_rfl
  have hseparation := packageWitness.nu_le_iterationState_scales terminalState
  have hterminal := iterationParams_terminal_depth terminalState hparams.2.2.2
    packageWitness.terminal_scale hierarchy.delta_lt_half
  let admissibleK : MixedAdmissible p witness.spacingDepth k witness.B witness.H
      terminalState.a terminalState.b witness.ν terminalState.r K τ δ
      witness.coeff witness.system :=
    { toBaseAdmissible := witness.admissible
      tau_pos := hierarchy.tau_pos
      tau_lt_delta := hierarchy.tau_lt_delta
      delta_lt_one := hierarchy.delta_lt_half.trans (by norm_num)
      height_eq := witness.height_eq
      depth_large := witness.spacing
      rank_pos := hparams.1
      rank_le := hparams.2.1
      separation_depth_le_first := hseparation.1
      separation_depth_le_second := hseparation.2
      terminal_depth := hterminal.1.le.trans hterminal.2
      terminalMean_pos := witness.restrictedMean_pos }
  have admissible : MixedAdmissible p witness.spacingDepth k witness.B witness.H
      terminalState.a terminalState.b witness.ν terminalState.r
      (Submission.VMVT.criticalIndex k) τ δ witness.coeff witness.system := by
    simpa only [← hierarchy.criticalIndex_eq] using admissibleK
  have hΛupper : Λ ≤ lambda (p := p) (k := k)
      (Submission.VMVT.criticalIndex k) k + ε := by
    rw [← hierarchy.criticalIndex_eq, hierarchy.lambda_eq]
    exact le_add_of_nonneg_right hierarchy.epsilon_pos.le
  have hbound := hestimate Λ witness.B witness.spacingDepth witness.H
    terminalState.a terminalState.b witness.ν terminalState.r witness.coeff
    witness.system hierarchy.lambda_pos.le hΛupper
    ((Nat.le_max_right
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold
      terminalThreshold).trans witness.threshold_le) admissible
  have he := normalizationExponent_mem_Icc hparams.1 hparams.2.1
  have hPone : (1 : ℝ) ≤ (p : ℝ) ^ witness.H :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hexponent : ε *
      ((k - 1 : ℕ) / ((terminalState.r * (k - terminalState.r) : ℕ) : ℝ)) ≤ ε := by
    exact mul_le_of_le_one_right hierarchy.epsilon_pos.le he.2
  have hpow := Real.rpow_le_rpow_of_exponent_le hPone hexponent
  calc
    normalizedK p witness.B witness.H terminalState.a terminalState.b
        witness.spacingDepth witness.ν terminalState.r K k Λ
        witness.coeff witness.system ≤
      C * ((p : ℝ) ^ witness.H) ^
        (ε * ((k - 1 : ℕ) /
          ((terminalState.r * (k - terminalState.r) : ℕ) : ℝ))) := by
            simpa only [← hierarchy.criticalIndex_eq, hierarchy.lambda_eq,
              add_sub_cancel_left] using hbound
    _ ≤ C * ((p : ℝ) ^ witness.H) ^ ε :=
      mul_le_mul_of_nonneg_left hpow hC

lemma LargeWitness.initial_iterationMean_lower
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    {hierarchy : IterationHierarchy p k K N Λ ε τ δ μ} {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold)
    (C : ℝ)
    (hconditioning : U p witness.B K k witness.coeff witness.system ≤
      C * (p : ℝ) ^ (K * witness.θ) *
        mixedK p witness.B witness.θ witness.θ witness.spacingDepth
          witness.ν 1 K k witness.coeff witness.system) :
    1 ≤ C * (p : ℝ) ^ (K * witness.θ) *
      (((p : ℝ) ^ witness.H) : ℝ) ^ ε *
        iterationMean p witness.B witness.H witness.θ witness.θ
          witness.spacingDepth witness.ν 1 K k Λ witness.coeff witness.system := by
  let Q : ℝ := (p : ℝ) ^ witness.H
  let T : ℝ := Ures p witness.B witness.H K k witness.coeff witness.system
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hT : 0 < T := witness.restrictedMean_pos
  have hden : 0 < (p : ℝ) ^ (Λ * witness.H) * T :=
    mul_pos (Real.rpow_pos_of_pos hp _) hT
  have hkone : 1 ≤ k - 1 := by
    have hk := hierarchy.degree_ge_two
    omega
  have hexponent : ((k - 1 : ℕ) / (((1 * (k - 1) : ℕ) : ℝ))) = (1 : ℝ) := by
    simp only [Nat.one_mul]
    exact div_self (by positivity)
  have hmean :
      iterationMean p witness.B witness.H witness.θ witness.θ
          witness.spacingDepth witness.ν 1 K k Λ witness.coeff witness.system =
        mixedK p witness.B witness.θ witness.θ witness.spacingDepth
          witness.ν 1 K k witness.coeff witness.system /
            ((p : ℝ) ^ (Λ * witness.H) * T) := by
    rw [iterationMean, normalizedK]
    simp only [T, if_neg hden.ne', hexponent, Real.rpow_one]
  have hscale : Q ^ (Λ - ε) * Q ^ ε = (p : ℝ) ^ (Λ * witness.H) := by
    rw [← Real.rpow_add hQ]
    have hnat : Q ^ Λ = (p : ℝ) ^ ((witness.H : ℝ) * Λ) := by
      dsimp [Q]
      rw [← Real.rpow_natCast]
      exact (Real.rpow_mul hp.le _ _).symm
    rw [show Λ - ε + ε = Λ by ring, hnat]
    congr 1
    ring
  have hlower : Q ^ (Λ - ε) * T ≤
      C * (p : ℝ) ^ (K * witness.θ) *
        mixedK p witness.B witness.θ witness.θ witness.spacingDepth
          witness.ν 1 K k witness.coeff witness.system := by
    exact witness.concentration_lower.trans hconditioning
  have hL : 0 < Q ^ (Λ - ε) * T :=
    mul_pos (Real.rpow_pos_of_pos hQ _) hT
  apply (le_mul_iff_one_le_left hL).mp
  calc
    Q ^ (Λ - ε) * T ≤
        C * (p : ℝ) ^ (K * witness.θ) *
          mixedK p witness.B witness.θ witness.θ witness.spacingDepth
            witness.ν 1 K k witness.coeff witness.system := hlower
    _ = (C * (p : ℝ) ^ (K * witness.θ) * Q ^ ε *
          iterationMean p witness.B witness.H witness.θ witness.θ
            witness.spacingDepth witness.ν 1 K k Λ witness.coeff witness.system) *
          (Q ^ (Λ - ε) * T) := by
      rw [hmean]
      field_simp [hden.ne']
      rw [← hscale]
      ring

lemma exists_iteration_constant_threshold
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ) (C : ℝ) :
    ∃ threshold : ℕ, ∀ witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold,
      C ≤ (p : ℝ) ^ (K * witness.θ) := by
  have hp : (1 : ℝ) < p := by
    exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt C hp
  let Htarget := Nat.ceil ((D : ℝ) / μ)
  let threshold := k * Htarget
  refine ⟨threshold, ?_⟩
  intro witness
  have hkNat : 0 < k := lt_of_lt_of_le (by norm_num) hierarchy.degree_ge_two
  have hk : (0 : ℝ) < k := by exact_mod_cast hkNat
  have hμ : 0 < μ :=
    hierarchy.tau_pos.trans hierarchy.tau_lt_delta |>.trans hierarchy.delta_lt_mu
  have htargetH : Htarget ≤ witness.H := by
    have hthreshold : k * Htarget ≤ witness.B := witness.threshold_le
    have htargetReal : (Htarget : ℝ) ≤ (witness.B : ℝ) / k := by
      rw [le_div_iff₀ hk]
      exact_mod_cast (by simpa [Nat.mul_comm] using hthreshold)
    have hceil : (witness.B : ℝ) / k ≤ witness.H := by
      rw [witness.height_eq]
      exact Nat.le_ceil _
    exact_mod_cast htargetReal.trans hceil
  have hDthetaReal : (D : ℝ) ≤ witness.θ := by
    have hDtarget : (D : ℝ) ≤ μ * Htarget := by
      have hceil : (D : ℝ) / μ ≤ Htarget := by
        dsimp [Htarget]
        exact Nat.le_ceil _
      exact (by simpa [mul_comm] using (div_le_iff₀ hμ).mp hceil)
    have htargetMu : μ * Htarget ≤ μ * witness.H :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast htargetH) hμ.le
    have hmuTheta : μ * witness.H ≤ witness.θ := by
      rw [witness.theta_eq]
      exact Nat.le_ceil _
    exact hDtarget.trans (htargetMu.trans hmuTheta)
  have hDtheta : D ≤ witness.θ := by exact_mod_cast hDthetaReal
  have hK : 1 ≤ K := by
    rw [hierarchy.criticalIndex_eq]
    have hkpos : 0 < k := lt_of_lt_of_le (by norm_num) hierarchy.degree_ge_two
    change 1 ≤ triangular k
    exact triangular_pos hkpos
  have hDexp : D ≤ K * witness.θ :=
    hDtheta.trans (Nat.le_mul_of_pos_left witness.θ (by omega))
  exact hD.le.trans (pow_le_pow_right₀ hp.le hDexp)

lemma IterationHierarchy.epsilon_mul_height_le
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    {threshold : ℕ}
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy threshold) :
    ε * witness.H ≤ K * witness.θ := by
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast hierarchy.degree_ge_two
  have hkpos : (0 : ℝ) < k := by positivity
  have hKposNat : 0 < K := by
    rw [hierarchy.criticalIndex_eq]
    change 0 < triangular k
    exact triangular_pos (lt_of_lt_of_le (by norm_num) hierarchy.degree_ge_two)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hKposNat
  have hKsq : (K : ℝ) ≤ (k : ℝ) ^ 2 := by
    rw [hierarchy.criticalIndex_eq, Submission.VMVT.criticalIndex_cast]
    nlinarith
  have hKbig : (K : ℝ) ≤ 16 * (k : ℝ) ^ 3 := by
    calc
      (K : ℝ) ≤ (k : ℝ) ^ 2 := hKsq
      _ = (k : ℝ) ^ 2 * 1 := by ring
      _ ≤ (k : ℝ) ^ 2 * (16 * k) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        nlinarith
      _ = 16 * (k : ℝ) ^ 3 := by ring
  have hΛsq : Λ ^ 2 ≤ (K : ℝ) ^ 2 :=
    pow_le_pow_left₀ hierarchy.lambda_pos.le hierarchy.lambda_le_critical 2
  have hδone : δ ≤ 1 := hierarchy.delta_lt_half.le.trans (by norm_num)
  have hδΛ : δ * Λ ^ 2 ≤ 16 * (k : ℝ) ^ 3 * K := by
    calc
      δ * Λ ^ 2 ≤ 1 * (K : ℝ) ^ 2 := by
        exact mul_le_mul hδone hΛsq (sq_nonneg Λ)
          zero_le_one
      _ ≤ (16 * (k : ℝ) ^ 3) * K := by
        simpa [pow_two] using mul_le_mul_of_nonneg_right hKbig hKpos.le
  have hμpos : 0 < μ :=
    hierarchy.tau_pos.trans hierarchy.tau_lt_delta |>.trans hierarchy.delta_lt_mu
  have hscaled : δ * μ * Λ ^ 2 ≤ 16 * (k : ℝ) ^ 3 * (μ * K) := by
    calc
      δ * μ * Λ ^ 2 = μ * (δ * Λ ^ 2) := by ring
      _ ≤ μ * (16 * (k : ℝ) ^ 3 * K) :=
        mul_le_mul_of_nonneg_left hδΛ hμpos.le
      _ = 16 * (k : ℝ) ^ 3 * (μ * K) := by ring
  have hεμK : ε ≤ μ * K := by
    have hcoef : 0 < 16 * (k : ℝ) ^ 3 := by positivity
    nlinarith [hierarchy.decay_small, hscaled]
  have hμH : μ * witness.H ≤ witness.θ := by
    rw [witness.theta_eq]
    exact Nat.le_ceil _
  calc
    ε * witness.H ≤ (μ * K) * witness.H :=
      mul_le_mul_of_nonneg_right hεμK (by positivity)
    _ = (K : ℝ) * (μ * witness.H) := by ring
    _ ≤ (K : ℝ) * witness.θ :=
      mul_le_mul_of_nonneg_left hμH hKpos.le

lemma uniformIterationMean_terminal_rpow_le
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0)
    (witness : LargeWitness p k K N Λ ε τ δ μ hierarchy
      (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold)
    (C : ℝ) (hC : 0 ≤ C)
    (hterminal : uniformIterationMean hierarchy hlower witness N ≤
      C * (((p : ℝ) ^ witness.H) : ℝ) ^ ε) :
    (uniformIterationMean hierarchy hlower witness N) ^
        (uniformIterationWeight hierarchy hlower witness N) ≤
      max 1 C * (((p : ℝ) ^ witness.H) : ℝ) ^ ε := by
  let R := uniformIterationWeight hierarchy hlower witness N
  let Q : ℝ := (p : ℝ) ^ witness.H
  have hR := uniformIterationWeight_pos_le_one hierarchy hlower witness N le_rfl
  have hM := uniformIterationMean_nonneg hierarchy hlower witness N
  have hQone : 1 ≤ Q := by
    dsimp [Q]
    exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hQε : 0 ≤ Q ^ ε := Real.rpow_nonneg (by positivity) _
  have hpow := Real.rpow_le_rpow hM hterminal hR.1.le
  calc
    (uniformIterationMean hierarchy hlower witness N) ^ R ≤
        (C * Q ^ ε) ^ R := hpow
    _ = C ^ R * (Q ^ ε) ^ R := by rw [Real.mul_rpow hC hQε]
    _ ≤ max 1 C * Q ^ ε := by
      have hCpow : C ^ R ≤ max 1 C := by
        calc
          C ^ R ≤ (max 1 C) ^ R :=
            Real.rpow_le_rpow hC (le_max_right _ _) hR.1.le
          _ ≤ max 1 C :=
            Real.rpow_le_self_of_one_le (le_max_left _ _) hR.2
      have hQR : (Q ^ ε) ^ R ≤ Q ^ ε := by
        rw [← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hQone
          (mul_le_of_le_one_right hierarchy.epsilon_pos.le hR.2)
      exact mul_le_mul hCpow hQR (Real.rpow_nonneg hQε _)
        (zero_le_one.trans (le_max_left _ _))

lemma IterationHierarchy.not_of_iteration_decay_bound
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hbound : (N : ℝ) * Λ / (2 * k) ≤ 4 * K) : False := by
  have hk : (0 : ℝ) < k := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) hierarchy.degree_ge_two)
  have hKposNat : 0 < K := by
    rw [hierarchy.criticalIndex_eq]
    change 0 < triangular k
    exact triangular_pos (lt_of_lt_of_le (by norm_num) hierarchy.degree_ge_two)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hKposNat
  have hceil : 16 * (K : ℝ) * k / Λ ≤ N := by
    rw [hierarchy.iterationCount_eq]
    exact Nat.le_ceil _
  have hfactor : 0 < Λ / (2 * k) :=
    div_pos hierarchy.lambda_pos (by positivity)
  have hscaled := mul_le_mul_of_nonneg_right hceil hfactor.le
  have h8 : 8 * (K : ℝ) ≤ (N : ℝ) * Λ / (2 * k) := by
    calc
      8 * (K : ℝ) = (16 * (K : ℝ) * k / Λ) * (Λ / (2 * k)) := by
        field_simp [hierarchy.lambda_pos.ne', hk.ne']
        ring_nf
      _ ≤ (N : ℝ) * (Λ / (2 * k)) := hscaled
      _ = (N : ℝ) * Λ / (2 * k) := by ring
  nlinarith

theorem iterationHierarchy_false
    {p k K N : ℕ} [Fact p.Prime] {Λ ε τ δ μ : ℝ}
    (hierarchy : IterationHierarchy p k K N Λ ε τ δ μ)
    (hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
      lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0) : False := by
  obtain ⟨Ccondition, hCcondition, hcondition⟩ :=
    conditioning_to_theta p k K N Λ ε τ δ μ hierarchy
  obtain ⟨Cterminal, terminalThreshold, hCterminal, hterminal⟩ :=
    terminal_normalizedK_le hierarchy hlower
  let Cacc := uniformIterationAccumulatedConstant p k K N Λ ε τ δ μ hierarchy hlower
  have hCacc : 0 ≤ Cacc :=
    uniformIterationAccumulatedConstant_nonneg p k K N Λ ε τ δ μ hierarchy hlower
  let Ctotal := Ccondition * Cacc * max 1 Cterminal
  have hCtotal : 0 ≤ Ctotal := by
    exact mul_nonneg (mul_nonneg hCcondition hCacc)
      (zero_le_one.trans (le_max_left _ _))
  obtain ⟨constantThreshold, hconstant⟩ :=
    exists_iteration_constant_threshold hierarchy Ctotal
  let packageThreshold :=
    (uniformIterativeStepPackage p k K N Λ ε τ δ μ hierarchy hlower).threshold
  let terminalCombined := max packageThreshold terminalThreshold
  let threshold := max terminalCombined constantThreshold
  let witness := Classical.choice
    (exists_large_witness p k K N Λ ε τ δ μ hierarchy threshold)
  let terminalWitness := witness.restrictThreshold
    (show terminalCombined ≤ threshold by exact Nat.le_max_left _ _)
  let constantWitness := witness.restrictThreshold
    (show constantThreshold ≤ threshold by exact Nat.le_max_right _ _)
  let packageWitness := terminalWitness.restrictThreshold
    (show packageThreshold ≤ terminalCombined by exact Nat.le_max_left _ _)
  have hconditioned := hcondition terminalCombined terminalWitness
  have hlowerMean := terminalWitness.initial_iterationMean_lower Ccondition hconditioned
  have hlowerCanonical :
      1 ≤ Ccondition * (p : ℝ) ^ (K * terminalWitness.θ) *
        (((p : ℝ) ^ terminalWitness.H) : ℝ) ^ ε *
          uniformIterationMean hierarchy hlower packageWitness 0 := by
    simpa [terminalWitness, packageWitness, packageThreshold, LargeWitness.restrictThreshold] using hlowerMean
  have haccumulated :=
    uniformIterationParams_bound_10_6 hierarchy hlower packageWitness N le_rfl
  have hterminalRaw := hterminal terminalWitness
  have hterminalCanonical :
      uniformIterationMean hierarchy hlower packageWitness N ≤
        Cterminal * (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε := by
    simpa [terminalWitness, packageWitness, packageThreshold, terminalCombined,
      LargeWitness.restrictThreshold, uniformIterationMean, iterationMean] using hterminalRaw
  have hterminalPower := uniformIterationMean_terminal_rpow_le
    hierarchy hlower packageWitness Cterminal hCterminal hterminalCanonical
  have hdecayNonneg : 0 ≤ (p : ℝ) ^
      (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k))) :=
    Real.rpow_nonneg (by positivity) _
  have hupperCanonical :
      uniformIterationMean hierarchy hlower packageWitness 0 ≤
        Cacc * max 1 Cterminal *
          (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
          (p : ℝ) ^ (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k))) := by
    calc
      uniformIterationMean hierarchy hlower packageWitness 0 ≤
          Cacc * (uniformIterationMean hierarchy hlower packageWitness N) ^
            (uniformIterationWeight hierarchy hlower packageWitness N) *
            (p : ℝ) ^ (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k))) :=
        haccumulated
      _ ≤ Cacc * (max 1 Cterminal *
            (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε) *
            (p : ℝ) ^ (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hterminalPower hCacc) hdecayNonneg
      _ = _ := by ring
  have hprefix : 0 ≤ Ccondition * (p : ℝ) ^ (K * packageWitness.θ) *
      (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε := by positivity
  have hcombined :
      1 ≤ Ctotal * (p : ℝ) ^ (K * packageWitness.θ) *
        (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
        (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
        (p : ℝ) ^ (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k))) := by
    calc
      1 ≤ Ccondition * (p : ℝ) ^ (K * packageWitness.θ) *
          (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
            uniformIterationMean hierarchy hlower packageWitness 0 :=
        hlowerCanonical
      _ ≤ Ccondition * (p : ℝ) ^ (K * packageWitness.θ) *
          (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
          (Cacc * max 1 Cterminal *
            (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
            (p : ℝ) ^ (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k)))) :=
        mul_le_mul_of_nonneg_left hupperCanonical hprefix
      _ = _ := by simp only [Ctotal]; ring
  have hconstantBound : Ctotal ≤ (p : ℝ) ^ (K * packageWitness.θ) := by
    have := hconstant constantWitness
    simpa [constantWitness, packageWitness, terminalWitness, LargeWitness.restrictThreshold] using this
  have hQbound : (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε ≤
      (p : ℝ) ^ (K * packageWitness.θ) := by
    have hpone : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hexponent := hierarchy.epsilon_mul_height_le packageWitness
    calc
      (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε =
          (p : ℝ) ^ ((packageWitness.H : ℝ) * ε) := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_mul (by positivity) _ _).symm
      _ = (p : ℝ) ^ (ε * packageWitness.H) := by
        rw [mul_comm (packageWitness.H : ℝ) ε]
      _ ≤ (p : ℝ) ^ ((K * packageWitness.θ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hpone (by
          simpa only [Nat.cast_mul] using hexponent)
      _ = (p : ℝ) ^ (K * packageWitness.θ) := Real.rpow_natCast _ _
  have hbaseNonneg : 0 ≤ (p : ℝ) ^ (K * packageWitness.θ) := by positivity
  have hscalar :
      Ctotal * (p : ℝ) ^ (K * packageWitness.θ) *
          (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
          (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε ≤
        ((p : ℝ) ^ (K * packageWitness.θ)) ^ 4 := by
    calc
      Ctotal * (p : ℝ) ^ (K * packageWitness.θ) *
          (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
          (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε ≤
        (p : ℝ) ^ (K * packageWitness.θ) *
          (p : ℝ) ^ (K * packageWitness.θ) *
          (p : ℝ) ^ (K * packageWitness.θ) *
          (p : ℝ) ^ (K * packageWitness.θ) := by
            gcongr
      _ = ((p : ℝ) ^ (K * packageWitness.θ)) ^ 4 := by ring
  have hpower :
      1 ≤ (p : ℝ) ^
        (4 * (K : ℝ) * packageWitness.θ -
          (N : ℝ) * packageWitness.θ * (Λ / (2 * k))) := by
    calc
      1 ≤ Ctotal * (p : ℝ) ^ (K * packageWitness.θ) *
          (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
          (((p : ℝ) ^ packageWitness.H) : ℝ) ^ ε *
          (p : ℝ) ^ (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k))) :=
        hcombined
      _ ≤ ((p : ℝ) ^ (K * packageWitness.θ)) ^ 4 *
          (p : ℝ) ^ (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k))) :=
        mul_le_mul_of_nonneg_right hscalar hdecayNonneg
      _ = (p : ℝ) ^
          (4 * (K : ℝ) * packageWitness.θ -
            (N : ℝ) * packageWitness.θ * (Λ / (2 * k))) := by
        calc
          ((p : ℝ) ^ (K * packageWitness.θ)) ^ 4 *
              (p : ℝ) ^ (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k))) =
            (p : ℝ) ^ (((K * packageWitness.θ : ℕ) : ℝ) * 4) *
              (p : ℝ) ^ (-((N : ℝ) * packageWitness.θ) * (Λ / (2 * k))) := by
                rw [← Real.rpow_natCast (p : ℝ) (K * packageWitness.θ),
                  ← Real.rpow_natCast ((p : ℝ) ^ ((K * packageWitness.θ : ℕ) : ℝ)) 4,
                  ← Real.rpow_mul (by positivity)]
                norm_num
          _ = _ := by
            rw [← Real.rpow_add (by exact_mod_cast (Fact.out : p.Prime).pos)]
            congr 1
            push_cast
            ring
  have hpgt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hexponentNonneg : 0 ≤
      4 * (K : ℝ) * packageWitness.θ -
        (N : ℝ) * packageWitness.θ * (Λ / (2 * k)) := by
    by_contra hneg
    have hlt := Real.rpow_lt_one_of_one_lt_of_neg hpgt (lt_of_not_ge hneg)
    linarith
  have hHpos : 0 < packageWitness.H := by
    exact lt_of_le_of_lt (Nat.zero_le _) packageWitness.terminal_scale
  have hμpos : 0 < μ :=
    hierarchy.tau_pos.trans hierarchy.tau_lt_delta |>.trans hierarchy.delta_lt_mu
  have hθpos : 0 < packageWitness.θ := by
    rw [packageWitness.theta_eq]
    exact Nat.ceil_pos.mpr (mul_pos hμpos (by exact_mod_cast hHpos))
  have hdecayBound : (N : ℝ) * Λ / (2 * k) ≤ 4 * K := by
    have hθreal : (0 : ℝ) < packageWitness.θ := by exact_mod_cast hθpos
    have hkreal : (0 : ℝ) < k := by
      exact_mod_cast (lt_of_lt_of_le (by norm_num) hierarchy.degree_ge_two)
    field_simp [hkreal.ne'] at hexponentNonneg ⊢
    nlinarith [hierarchy.lambda_pos]
  exact hierarchy.not_of_iteration_decay_bound hdecayBound

theorem lambda_criticalIndex_eq_zero (p : ℕ) [Fact p.Prime] :
    ∀ k : ℕ, 0 < k → k < p →
      lambda (p := p) (k := k) (Submission.VMVT.criticalIndex k) k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k inductionHypothesis =>
      intro hk hkp
      by_cases hkone : k = 1
      · subst k
        simpa [Submission.VMVT.criticalIndex] using lambda_one_one p
      · have hkge : 2 ≤ k := by omega
        let K := Submission.VMVT.criticalIndex k
        let Λ := lambda (p := p) (k := k) K k
        have hΛnonneg : 0 ≤ Λ := lambda_nonneg K k hk hkp
        by_cases hΛzero : Λ = 0
        · exact hΛzero
        · have hΛpos : 0 < Λ := lt_of_le_of_ne hΛnonneg (Ne.symm hΛzero)
          obtain ⟨ε, τ, δ, μ, N, hierarchy⟩ :=
            exists_iteration_hierarchy p k K Λ hkge hkp rfl rfl hΛpos
          have hlower : ∀ d : ℕ, 1 ≤ d → d ≤ k - 1 →
              lambda (p := p) (k := d) (Submission.VMVT.criticalIndex d) d = 0 := by
            intro d hd hdk
            exact inductionHypothesis d (by omega) (by omega) (by omega)
          exact (iterationHierarchy_false hierarchy hlower).elim

theorem critical_concentration (p k : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hkp : k < p) : CriticalConcentrationFor p k := by
  exact criticalConcentrationFor_of_lambda_eq_zero p k hk hkp
    (lambda_criticalIndex_eq_zero p k hk hkp)

end Submission.VMVT.Padic
