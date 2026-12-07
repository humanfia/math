import Submission.FiniteSystems

open LeanEval.Analysis.IsingPhaseTransition
open scoped BigOperators

namespace Submission.Helpers

@[simp]
theorem spinValue_true : spinValue true = 1 := by
  simp [spinValue]

@[simp]
theorem spinValue_false : spinValue false = -1 := by
  simp [spinValue]

@[simp]
theorem spinValue_sq (b : Bool) : spinValue b ^ 2 = 1 := by
  cases b <;> norm_num

@[simp]
theorem abs_spinValue (b : Bool) : |spinValue b| = 1 := by
  cases b <;> norm_num

@[simp]
theorem card_isingsite (L : ℕ) [NeZero L] : Fintype.card (IsingSite L) = L ^ 2 := by
  simp [IsingSite, pow_two]

/-- The two oriented, positively directed bonds starting at each lattice site. -/
abbrev IsingBond (L : ℕ) [NeZero L] := IsingSite L ⊕ IsingSite L

@[simp]
theorem card_isingBond (L : ℕ) [NeZero L] : Fintype.card (IsingBond L) = 2 * L ^ 2 := by
  simp [IsingBond, pow_two, two_mul]

def bondStart {L : ℕ} [NeZero L] : IsingBond L → IsingSite L
  | Sum.inl p => p
  | Sum.inr p => p

def bondEnd {L : ℕ} [NeZero L] : IsingBond L → IsingSite L
  | Sum.inl p => rightNeighbour p
  | Sum.inr p => upNeighbour p

def bondSpin {L : ℕ} [NeZero L] (σ : IsingSite L → Bool) (e : IsingBond L) : ℝ :=
  spinValue (σ (bondStart e)) * spinValue (σ (bondEnd e))

theorem exp_spinProduct (β : ℝ) (a b : Bool) :
    Real.exp (β * (spinValue a * spinValue b)) =
      Real.cosh β + spinValue a * spinValue b * Real.sinh β := by
  cases a <;> cases b
  · convert (Real.cosh_add_sinh β).symm using 1 <;> norm_num [spinValue]
  · simpa [spinValue, sub_eq_add_neg] using (Real.cosh_sub_sinh β).symm
  · simpa [spinValue, sub_eq_add_neg] using (Real.cosh_sub_sinh β).symm
  · convert (Real.cosh_add_sinh β).symm using 1 <;> norm_num [spinValue]

theorem exp_bondSpin (β : ℝ) {L : ℕ} [NeZero L] (σ : IsingSite L → Bool)
    (e : IsingBond L) :
    Real.exp (β * bondSpin σ e) =
      Real.cosh β * (1 + bondSpin σ e * Real.tanh β) := by
  rw [bondSpin, exp_spinProduct, Real.tanh_eq_sinh_div_cosh]
  field_simp [ne_of_gt (Real.cosh_pos β)]

@[simp]
theorem sum_spinValue_pow (k : ℕ) :
    (∑ b : Bool, spinValue b ^ k) = if Even k then 2 else 0 := by
  by_cases h : Even k <;> simp [spinValue, neg_one_pow_eq_ite, h]

def incidenceCount {L : ℕ} [NeZero L] (A : Finset (IsingBond L))
    (v : IsingSite L) : ℕ :=
  (A.filter fun e => bondStart e = v).card +
    (A.filter fun e => bondEnd e = v).card

def IsEvenSubgraph {L : ℕ} [NeZero L] (A : Finset (IsingBond L)) : Prop :=
  ∀ v : IsingSite L, Even (incidenceCount A v)

@[simp]
theorem isEvenSubgraph_empty {L : ℕ} [NeZero L] :
    IsEvenSubgraph (∅ : Finset (IsingBond L)) := by
  simp [IsEvenSubgraph, incidenceCount]

noncomputable instance instDecidableIsEvenSubgraph {L : ℕ} [NeZero L]
    (A : Finset (IsingBond L)) : Decidable (IsEvenSubgraph A) :=
  Classical.propDecidable _

theorem prod_bondSpin_eq_prod_incidence {L : ℕ} [NeZero L]
    (A : Finset (IsingBond L)) (σ : IsingSite L → Bool) :
    (∏ e ∈ A, bondSpin σ e) =
      ∏ v : IsingSite L, spinValue (σ v) ^ incidenceCount A v := by
  have hstart :
      (∏ e ∈ A, spinValue (σ (bondStart e))) =
        ∏ v : IsingSite L,
          spinValue (σ v) ^ (A.filter fun e => bondStart e = v).card := by
    simpa only [Finset.prod_const] using
      (Finset.prod_fiberwise' A bondStart (fun v => spinValue (σ v))).symm
  have hend :
      (∏ e ∈ A, spinValue (σ (bondEnd e))) =
        ∏ v : IsingSite L,
          spinValue (σ v) ^ (A.filter fun e => bondEnd e = v).card := by
    simpa only [Finset.prod_const] using
      (Finset.prod_fiberwise' A bondEnd (fun v => spinValue (σ v))).symm
  simp only [bondSpin, Finset.prod_mul_distrib, hstart, hend]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  simp [incidenceCount, pow_add]

theorem sum_prod_spin_pow {L : ℕ} [NeZero L] (A : Finset (IsingBond L)) :
    (∑ σ : IsingSite L → Bool,
        ∏ v : IsingSite L, spinValue (σ v) ^ incidenceCount A v) =
      if IsEvenSubgraph A then (2 : ℝ) ^ Fintype.card (IsingSite L) else 0 := by
  have hfactor :
      (∑ σ : IsingSite L → Bool,
          ∏ v : IsingSite L, spinValue (σ v) ^ incidenceCount A v) =
        ∏ v : IsingSite L, ∑ b : Bool, spinValue b ^ incidenceCount A v :=
    (Fintype.prod_sum
      (fun (v : IsingSite L) (b : Bool) => spinValue b ^ incidenceCount A v)).symm
  rw [hfactor]
  simp_rw [sum_spinValue_pow]
  by_cases h : IsEvenSubgraph A
  · have hv : ∀ v : IsingSite L, Even (incidenceCount A v) := h
    simp [h, hv]
  · rw [if_neg h]
    simp only [IsEvenSubgraph] at h
    push Not at h
    obtain ⟨v, hv⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [hv]

theorem sum_prod_bondSpin {L : ℕ} [NeZero L] (A : Finset (IsingBond L)) :
    (∑ σ : IsingSite L → Bool, ∏ e ∈ A, bondSpin σ e) =
      if IsEvenSubgraph A then (2 : ℝ) ^ Fintype.card (IsingSite L) else 0 := by
  simp_rw [prod_bondSpin_eq_prod_incidence]
  exact sum_prod_spin_pow A

theorem prod_one_add_bondSpin {L : ℕ} [NeZero L] (σ : IsingSite L → Bool)
    (t : ℝ) :
    (∏ e : IsingBond L, (1 + bondSpin σ e * t)) =
      ∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset,
        (∏ e ∈ A, bondSpin σ e) * t ^ A.card := by
  calc
    _ = ∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset,
          ∏ e ∈ A, (bondSpin σ e * t) := by
      simpa using
        (Finset.prod_one_add
          (f := fun e : IsingBond L => bondSpin σ e * t) Finset.univ)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.prod_mul_distrib, Finset.prod_const]

noncomputable def highTempSpinSum (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑ σ : IsingSite L → Bool, ∏ e : IsingBond L, (1 + bondSpin σ e * t)

noncomputable def evenSubgraphPolynomial (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (IsingBond L)).powerset,
    if IsEvenSubgraph A then t ^ A.card else 0

theorem evenSubgraphPolynomial_pos (L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    0 < evenSubgraphPolynomial L t := by
  rw [evenSubgraphPolynomial]
  apply Finset.sum_pos'
  · intro A _
    by_cases hA : IsEvenSubgraph A <;> simp [hA, pow_nonneg ht]
  · refine ⟨∅, by simp, ?_⟩
    simp

theorem highTempSpinSum_eq_evenSubgraphPolynomial (L : ℕ) [NeZero L] (t : ℝ) :
    highTempSpinSum L t =
      (2 : ℝ) ^ Fintype.card (IsingSite L) * evenSubgraphPolynomial L t := by
  rw [highTempSpinSum, evenSubgraphPolynomial]
  simp_rw [prod_one_add_bondSpin]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_prod_bondSpin]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : IsEvenSubgraph A <;> simp [h]

@[simp]
theorem sum_bondSpin {L : ℕ} [NeZero L] (σ : IsingSite L → Bool) :
    (∑ e : IsingBond L, bondSpin σ e) =
      (∑ p : IsingSite L, spinValue (σ p) * spinValue (σ (rightNeighbour p))) +
        ∑ p : IsingSite L, spinValue (σ p) * spinValue (σ (upNeighbour p)) := by
  simp [IsingBond, bondSpin, bondStart, bondEnd]

theorem boltzmannWeight_eq_prod {L : ℕ} [NeZero L] (β : ℝ)
    (σ : IsingSite L → Bool) :
    Real.exp (-β * isingEnergy L σ) =
      ∏ e : IsingBond L, Real.exp (β * bondSpin σ e) := by
  rw [isingEnergy]
  calc
    Real.exp
        (-β *
          -((∑ p : IsingSite L,
              spinValue (σ p) * spinValue (σ (rightNeighbour p))) +
            ∑ p : IsingSite L,
              spinValue (σ p) * spinValue (σ (upNeighbour p)))) =
        Real.exp (∑ e : IsingBond L, β * bondSpin σ e) := by
      congr 1
      rw [← Finset.mul_sum, sum_bondSpin]
      ring
    _ = ∏ e : IsingBond L, Real.exp (β * bondSpin σ e) :=
      Real.exp_sum Finset.univ _

theorem isingPartitionFunction_eq_spinPartition (L : ℕ) [NeZero L] (β : ℝ) :
    isingPartitionFunction L β =
      Submission.FiniteSystems.spinPartition
        (bondStart (L := L)) (bondEnd (L := L)) β := by
  classical
  rw [isingPartitionFunction, Submission.FiniteSystems.spinPartition]
  apply Finset.sum_congr
  · ext σ
    simp
  intro σ _
  congr 1
  rw [isingEnergy]
  change
    -β *
        -((∑ p : IsingSite L,
            spinValue (σ p) * spinValue (σ (rightNeighbour p))) +
          ∑ p : IsingSite L,
            spinValue (σ p) * spinValue (σ (upNeighbour p))) =
      β * ∑ e : IsingBond L, bondSpin σ e
  rw [sum_bondSpin]
  ring

/-- Bonds whose endpoint spins disagree in a configuration. -/
def disagreeEdges {L : ℕ} [NeZero L] (σ : IsingSite L → Bool) :
    Finset (IsingBond L) :=
  Finset.univ.filter fun e => σ (bondStart e) ≠ σ (bondEnd e)

def disagreeCount {L : ℕ} [NeZero L] (σ : IsingSite L → Bool) : ℕ :=
  (disagreeEdges σ).card

theorem bondSpin_eq_one_sub_disagree {L : ℕ} [NeZero L]
    (σ : IsingSite L → Bool) (e : IsingBond L) :
    bondSpin σ e =
      1 - 2 * if σ (bondStart e) ≠ σ (bondEnd e) then (1 : ℝ) else 0 := by
  cases h₁ : σ (bondStart e) <;> cases h₂ : σ (bondEnd e) <;>
    simp [bondSpin, spinValue, h₁, h₂] <;> norm_num

theorem sum_bondSpin_eq_card_sub_disagree {L : ℕ} [NeZero L]
    (σ : IsingSite L → Bool) :
    (∑ e : IsingBond L, bondSpin σ e) =
      Fintype.card (IsingBond L) - 2 * disagreeCount σ := by
  classical
  have hcount :
      (∑ e : IsingBond L,
        if σ (bondStart e) ≠ σ (bondEnd e) then (1 : ℝ) else 0) =
        (disagreeCount σ : ℝ) := by
    simpa [disagreeCount, disagreeEdges] using
      (Finset.sum_boole
        (R := ℝ) (fun e : IsingBond L => σ (bondStart e) ≠ σ (bondEnd e)) Finset.univ)
  simp_rw [bondSpin_eq_one_sub_disagree]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hcount]
  simp

theorem boltzmannWeight_eq_lowTemp {L : ℕ} [NeZero L] (β : ℝ)
    (σ : IsingSite L → Bool) :
    Real.exp (-β * isingEnergy L σ) =
      Real.exp (2 * β * (L : ℝ) ^ 2) *
        Real.exp (-2 * β) ^ disagreeCount σ := by
  have henergy : isingEnergy L σ = -(∑ e : IsingBond L, bondSpin σ e) := by
    rw [isingEnergy, sum_bondSpin]
  rw [henergy, sum_bondSpin_eq_card_sub_disagree, card_isingBond,
    ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  norm_num [Nat.cast_mul, Nat.cast_pow]
  ring

noncomputable def lowTempSpinSum (L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑ σ : IsingSite L → Bool, t ^ disagreeCount σ

theorem isingPartitionFunction_eq_lowTemp (L : ℕ) [NeZero L] (β : ℝ) :
    isingPartitionFunction L β =
      Real.exp (2 * β * (L : ℝ) ^ 2) * lowTempSpinSum L (Real.exp (-2 * β)) := by
  rw [isingPartitionFunction, lowTempSpinSum]
  simp_rw [boltzmannWeight_eq_lowTemp]
  rw [Finset.mul_sum]

theorem isingPartitionFunction_eq_highTemp (L : ℕ) [NeZero L] (β : ℝ) :
    isingPartitionFunction L β =
      Real.cosh β ^ (2 * L ^ 2) * highTempSpinSum L (Real.tanh β) := by
  rw [isingPartitionFunction, highTempSpinSum]
  simp_rw [boltzmannWeight_eq_prod, exp_bondSpin, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, card_isingBond]
  rw [Finset.mul_sum]

theorem isingPartitionFunction_eq_evenSubgraphs (L : ℕ) [NeZero L] (β : ℝ) :
    isingPartitionFunction L β =
      (2 : ℝ) ^ (L ^ 2) * Real.cosh β ^ (2 * L ^ 2) *
        evenSubgraphPolynomial L (Real.tanh β) := by
  rw [isingPartitionFunction_eq_highTemp,
    highTempSpinSum_eq_evenSubgraphPolynomial, card_isingsite]
  ring

theorem finiteIsingFreeEnergy_eq_evenSubgraphs (L : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) :
    finiteIsingFreeEnergy L β =
      Real.log 2 + 2 * Real.log (Real.cosh β) +
        Real.log (evenSubgraphPolynomial L (Real.tanh β)) / (L : ℝ) ^ 2 := by
  have ht : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hβ) (Real.cosh_pos β).le
  have hp : 0 < evenSubgraphPolynomial L (Real.tanh β) :=
    evenSubgraphPolynomial_pos L ht
  have htwo : (2 : ℝ) ^ (L ^ 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcosh : Real.cosh β ^ (2 * L ^ 2) ≠ 0 :=
    pow_ne_zero _ (Real.cosh_pos β).ne'
  rw [finiteIsingFreeEnergy, isingPartitionFunction_eq_evenSubgraphs,
    Real.log_mul (mul_ne_zero htwo hcosh) hp.ne', Real.log_mul htwo hcosh,
    Real.log_pow, Real.log_pow]
  field_simp [NeZero.ne L]
  norm_num [Nat.cast_pow, Nat.cast_mul]
  ring

theorem abs_isingEnergy_le (L : ℕ) [NeZero L] (σ : IsingSite L → Bool) :
    |isingEnergy L σ| ≤ 2 * (L : ℝ) ^ 2 := by
  rw [isingEnergy, abs_neg]
  calc
    _ ≤
        |∑ p : IsingSite L, spinValue (σ p) * spinValue (σ (rightNeighbour p))| +
          |∑ p : IsingSite L, spinValue (σ p) * spinValue (σ (upNeighbour p))| :=
      by simpa [Real.norm_eq_abs] using
        norm_add_le
          (∑ p : IsingSite L, spinValue (σ p) * spinValue (σ (rightNeighbour p)))
          (∑ p : IsingSite L, spinValue (σ p) * spinValue (σ (upNeighbour p)))
    _ ≤
        (∑ p : IsingSite L, |spinValue (σ p) * spinValue (σ (rightNeighbour p))|) +
          ∑ p : IsingSite L, |spinValue (σ p) * spinValue (σ (upNeighbour p))| := by
      apply add_le_add
      · simpa [Real.norm_eq_abs] using
          norm_sum_le (Finset.univ : Finset (IsingSite L))
            (fun p => spinValue (σ p) * spinValue (σ (rightNeighbour p)))
      · simpa [Real.norm_eq_abs] using
          norm_sum_le (Finset.univ : Finset (IsingSite L))
            (fun p => spinValue (σ p) * spinValue (σ (upNeighbour p)))
    _ = 2 * (L : ℝ) ^ 2 := by
      simp [abs_mul]
      ring

theorem isingPartitionFunction_pos (L : ℕ) [NeZero L] (β : ℝ) :
    0 < isingPartitionFunction L β := by
  rw [isingPartitionFunction]
  apply Finset.sum_pos
  · intro σ _
    exact Real.exp_pos _
  · exact ⟨fun _ => false, Finset.mem_univ _⟩

theorem isingPartitionFunction_le_mul (L : ℕ) [NeZero L] (β γ : ℝ) :
    isingPartitionFunction L β ≤
      Real.exp (2 * (L : ℝ) ^ 2 * |β - γ|) * isingPartitionFunction L γ := by
  simp only [isingPartitionFunction]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro σ _
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hprod :
      -((β - γ) * isingEnergy L σ) ≤ |β - γ| * |isingEnergy L σ| := by
    calc
      _ ≤ |(β - γ) * isingEnergy L σ| := neg_le_abs _
      _ = |β - γ| * |isingEnergy L σ| := abs_mul _ _
  have hscale :
      |β - γ| * |isingEnergy L σ| ≤ |β - γ| * (2 * (L : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (abs_isingEnergy_le L σ) (abs_nonneg _)
  calc
    -β * isingEnergy L σ =
        -γ * isingEnergy L σ - (β - γ) * isingEnergy L σ := by ring
    _ ≤ -γ * isingEnergy L σ + |β - γ| * |isingEnergy L σ| := by
      linarith
    _ ≤ -γ * isingEnergy L σ + |β - γ| * (2 * (L : ℝ) ^ 2) :=
      add_le_add_right hscale _
    _ = 2 * (L : ℝ) ^ 2 * |β - γ| + -γ * isingEnergy L σ := by ring

theorem log_isingPartitionFunction_sub_le (L : ℕ) [NeZero L] (β γ : ℝ) :
    Real.log (isingPartitionFunction L β) - Real.log (isingPartitionFunction L γ) ≤
      2 * (L : ℝ) ^ 2 * |β - γ| := by
  have hβ := isingPartitionFunction_pos L β
  have hγ := isingPartitionFunction_pos L γ
  have hlog := Real.log_le_log hβ (isingPartitionFunction_le_mul L β γ)
  rw [Real.log_mul (Real.exp_ne_zero _) hγ.ne', Real.log_exp] at hlog
  linarith

theorem abs_log_isingPartitionFunction_sub_le (L : ℕ) [NeZero L] (β γ : ℝ) :
    |Real.log (isingPartitionFunction L β) - Real.log (isingPartitionFunction L γ)| ≤
      2 * (L : ℝ) ^ 2 * |β - γ| := by
  rw [abs_le]
  constructor
  · have h := log_isingPartitionFunction_sub_le L γ β
    rw [abs_sub_comm] at h
    linarith
  · exact log_isingPartitionFunction_sub_le L β γ

theorem abs_finiteIsingFreeEnergy_sub_le (L : ℕ) [NeZero L] (β γ : ℝ) :
    |finiteIsingFreeEnergy L β - finiteIsingFreeEnergy L γ| ≤ 2 * |β - γ| := by
  have hLnat : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL : 0 < (L : ℝ) := by exact_mod_cast hLnat
  rw [finiteIsingFreeEnergy, finiteIsingFreeEnergy, ← sub_div, abs_div,
    abs_of_pos (sq_pos_of_pos hL)]
  apply (div_le_iff₀ (sq_pos_of_pos hL)).2
  have h := abs_log_isingPartitionFunction_sub_le L β γ
  simpa [mul_assoc, mul_left_comm, mul_comm] using h

theorem abs_finiteIsingFreeEnergySeq_sub_le (n : ℕ) (β γ : ℝ) :
    |finiteIsingFreeEnergySeq n β - finiteIsingFreeEnergySeq n γ| ≤ 2 * |β - γ| := by
  exact abs_finiteIsingFreeEnergy_sub_le (n + 1) β γ

theorem isingPartitionFunction_zero (L : ℕ) [NeZero L] :
    isingPartitionFunction L 0 = (2 : ℝ) ^ Fintype.card (IsingSite L) := by
  simp [isingPartitionFunction]

@[simp]
theorem finiteIsingFreeEnergy_zero (L : ℕ) [NeZero L] :
    finiteIsingFreeEnergy L 0 = Real.log 2 := by
  rw [finiteIsingFreeEnergy, isingPartitionFunction_zero, card_isingsite, Real.log_pow]
  norm_num [NeZero.ne L]

@[simp]
theorem finiteIsingFreeEnergySeq_zero (n : ℕ) :
    finiteIsingFreeEnergySeq n 0 = Real.log 2 := by
  simp [finiteIsingFreeEnergySeq]

theorem abs_finiteIsingFreeEnergySeq_sub_log_two_le (n : ℕ) (β : ℝ) :
    |finiteIsingFreeEnergySeq n β - Real.log 2| ≤ 2 * |β| := by
  simpa using abs_finiteIsingFreeEnergySeq_sub_le n β 0

theorem exists_tendsto_subseq_finiteIsingFreeEnergySeq (β : ℝ) :
    ∃ a : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (fun n => finiteIsingFreeEnergySeq (φ n) β)
        Filter.atTop (nhds a) := by
  let r : ℝ := 2 * |β|
  have hmem : ∀ n : ℕ,
      finiteIsingFreeEnergySeq n β ∈ Set.Icc (Real.log 2 - r) (Real.log 2 + r) := by
    intro n
    have h := abs_finiteIsingFreeEnergySeq_sub_log_two_le n β
    rw [abs_le] at h
    constructor <;> dsimp [r] <;> linarith
  obtain ⟨a, _, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨a, φ, hφ, by simpa [Function.comp_def] using ht⟩

end Submission.Helpers
