import Submission.ChenTheorem.DyadicInterval.TripleSymmetry

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

/-!
# The sparse diagonal in the triple symmetrization

When the last two prime factors agree, their square is larger than the
rough-square cutoff already counted in the fixed-shift proof.  Encoding a
diagonal triple by this repeated prime and the remaining factor injects it
into `keyRoughSquareWitnesses`, giving a power saving.
-/

/-- All diagonal representations, with their interval index retained. -/
noncomputable def diagonalTripleWitnesses (x : ℕ) :
    Finset (Σ _n : ℕ, ((ℕ × ℕ) × ℕ)) :=
  (Icc (lowerEndpoint x) (upperEndpoint x)).sigma fun n =>
    diagonalTriples x (n + 2)

@[simp] theorem diagonalTripleWitnesses_card (x : ℕ) :
    (diagonalTripleWitnesses x).card =
      ∑ n ∈ Icc (lowerEndpoint x) (upperEndpoint x),
        diagonalTripleMultiplicity x (n + 2) := by
  unfold diagonalTripleWitnesses diagonalTripleMultiplicity
  rw [Finset.card_sigma]

/-- Encode `n+2 = q₁ q²` by `(q,q₁)`. -/
def diagonalSquareWitness
    (w : Σ _n : ℕ, ((ℕ × ℕ) × ℕ)) : Σ _q : ℕ, ℕ :=
  ⟨w.2.1.2, w.2.1.1⟩

theorem diagonalSquareWitness_mem {x : ℕ} (hx : 1 ≤ x)
    {w : Σ _n : ℕ, ((ℕ × ℕ) × ℕ)}
    (hw : w ∈ diagonalTripleWitnesses x) :
    diagonalSquareWitness w ∈ keyRoughSquareWitnesses x := by
  have hwData := Finset.mem_sigma.mp hw
  have hnI := Finset.mem_Icc.mp hwData.1
  have hdiag := Finset.mem_filter.mp hwData.2
  have htriple := (Finset.mem_filter.mp hdiag.1).2
  rcases htriple with
    ⟨hqaPrime, hqbPrime, hqcPrime, hqaLower, hqaUpper,
      hqbLower, hqcLower, hm⟩
  have hbc : w.2.1.2 = w.2.2 := hdiag.2
  have hxTwo : 2 ≤ x := by
    by_contra hx
    have hnZero : w.1 = 0 := by
      unfold upperEndpoint at hnI
      omega
    have hmTwo : 2 = w.2.1.1 * w.2.1.2 * w.2.2 := by
      simpa only [hnZero, zero_add] using hm
    have hprodEight : 8 ≤ w.2.1.1 * w.2.1.2 * w.2.2 := by
      have := Nat.mul_le_mul
        (Nat.mul_le_mul hqaPrime.two_le hqbPrime.two_le) hqcPrime.two_le
      norm_num at this ⊢
      exact this
    omega
  have hmx : w.1 + 2 ≤ x := by
    calc
      w.1 + 2 ≤ upperEndpoint x + 2 := Nat.add_le_add_right hnI.2 2
      _ = x := upperEndpoint_add_two hxTwo
  have hqSqLe : w.2.1.2 * w.2.1.2 ≤ x := by
    have haPos : 1 ≤ w.2.1.1 := hqaPrime.one_le
    have hprod :
        w.2.1.2 * w.2.1.2 ≤
          w.2.1.1 * w.2.1.2 * w.2.1.2 := by
      nlinarith [hqbPrime.two_le]
    calc
      w.2.1.2 * w.2.1.2 ≤
          w.2.1.1 * w.2.1.2 * w.2.1.2 := hprod
      _ = w.1 + 2 := by simpa only [hbc] using hm.symm
      _ ≤ x := hmx
  have hqLe : w.2.1.2 ≤ x := by
    have hqq : w.2.1.2 ≤ w.2.1.2 * w.2.1.2 := by
      nlinarith [hqbPrime.two_le]
    exact hqq.trans hqSqLe
  have hxBase : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hpowCompare :
      (x : ℝ) ^ ((1 : ℝ) / 10) ≤
        (x : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hxBase (by norm_num)
  have hqLowerReal :
      (x : ℝ) ^ ((1 : ℝ) / 10) < w.2.1.2 :=
    hpowCompare.trans_lt hqbLower
  have hqLower :
      ⌊(x : ℝ) ^ ((1 : ℝ) / 10)⌋₊ + 1 ≤ w.2.1.2 := by
    have hfloor :
        ⌊(x : ℝ) ^ ((1 : ℝ) / 10)⌋₊ < w.2.1.2 :=
      (Nat.floor_lt (Real.rpow_nonneg (by positivity) _)).2 hqLowerReal
    omega
  have hfactorLe :
      w.2.1.1 * (w.2.1.2 * w.2.1.2) ≤ x := by
    calc
      w.2.1.1 * (w.2.1.2 * w.2.1.2) = w.1 + 2 := by
        simpa only [hbc, mul_assoc] using hm.symm
      _ ≤ x := hmx
  unfold diagonalSquareWitness keyRoughSquareWitnesses
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hqLower, hqLe⟩, ?_⟩
  apply Finset.mem_Icc.mpr
  constructor
  · exact hqaPrime.one_le
  · apply (Nat.le_div_iff_mul_le
      (Nat.mul_pos hqbPrime.pos hqbPrime.pos)).2
    simpa only [mul_assoc] using hfactorLe

theorem diagonalSquareWitness_injective (x : ℕ) :
    Set.InjOn diagonalSquareWitness (diagonalTripleWitnesses x) := by
  intro w hw v hv hwv
  have hwData := Finset.mem_sigma.mp hw
  have hvData := Finset.mem_sigma.mp hv
  have hwDiag := Finset.mem_filter.mp hwData.2
  have hvDiag := Finset.mem_filter.mp hvData.2
  have hwEq : w.2.1.2 = w.2.2 := hwDiag.2
  have hvEq : v.2.1.2 = v.2.2 := hvDiag.2
  have hwProd := (Finset.mem_filter.mp hwDiag.1).2.2.2.2.2.2.2.2
  have hvProd := (Finset.mem_filter.mp hvDiag.1).2.2.2.2.2.2.2.2
  have hq : w.2.1.2 = v.2.1.2 := congrArg Sigma.fst hwv
  have ha : w.2.1.1 = v.2.1.1 := congrArg Sigma.snd hwv
  have htriple : w.2 = v.2 := by
    apply Prod.ext
    · apply Prod.ext
      · exact ha
      · exact hq
    · exact hwEq.symm.trans (hq.trans hvEq)
  have hnAdd : w.1 + 2 = v.1 + 2 := by
    calc
      w.1 + 2 = w.2.1.1 * w.2.1.2 * w.2.2 := hwProd
      _ = v.2.1.1 * v.2.1.2 * v.2.2 := by rw [htriple]
      _ = v.1 + 2 := hvProd.symm
  have hn : w.1 = v.1 := Nat.add_right_cancel hnAdd
  exact Sigma.ext hn (by
    simp only [heq_eq_eq]
    exact htriple)

theorem diagonalTripleWitnesses_card_le_key
    (x : ℕ) (hx : 1 ≤ x) :
    (diagonalTripleWitnesses x).card ≤
      (keyRoughSquareWitnesses x).card := by
  let f := fun w : {w // w ∈ diagonalTripleWitnesses x} =>
    (⟨diagonalSquareWitness w,
      diagonalSquareWitness_mem hx w.property⟩ :
        {v // v ∈ keyRoughSquareWitnesses x})
  have hf : Function.Injective f := by
    intro w v hwv
    apply Subtype.ext
    apply diagonalSquareWitness_injective x w.property v.property
    exact congrArg Subtype.val hwv
  simpa using Fintype.card_le_of_injective f hf

theorem diagonalA₃_eq_witness_sum (x : ℕ) :
    diagonalA₃ x =
      ∑ w ∈ diagonalTripleWitnesses x,
        ArithmeticFunction.vonMangoldt w.1 := by
  unfold diagonalA₃ diagonalTripleWitnesses diagonalTripleMultiplicity
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro n hn
  simp [mul_comm]

theorem diagonalA₃_le_rpow (x : ℕ) (hx : 1 ≤ x)
    (hroot : 2 ≤ (x : ℝ) ^ ((1 : ℝ) / 10)) :
    diagonalA₃ x ≤
      2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ) := by
  have hlog0 : 0 ≤ Real.log (x : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hx)
  have hcard := diagonalTripleWitnesses_card_le_key x hx
  have hcardReal :
      ((diagonalTripleWitnesses x).card : ℝ) ≤
        (keyRoughSquareWitnesses x).card := by
    exact_mod_cast hcard
  have hkey := keyRoughSquareWitnesses_card_real_le x hroot
  rw [diagonalA₃_eq_witness_sum]
  calc
    (∑ w ∈ diagonalTripleWitnesses x,
        ArithmeticFunction.vonMangoldt w.1) ≤
        ∑ _w ∈ diagonalTripleWitnesses x, Real.log (x : ℝ) := by
      apply Finset.sum_le_sum
      intro w hw
      have hwData := Finset.mem_sigma.mp hw
      have hnI := Finset.mem_Icc.mp hwData.1
      have hnpos : 0 < w.1 := (lowerEndpoint_pos hx).trans_le hnI.1
      have hnle : w.1 ≤ x := by
        unfold upperEndpoint at hnI
        omega
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hnle))
    _ = ((diagonalTripleWitnesses x).card : ℝ) * Real.log (x : ℝ) := by
      simp
    _ ≤ ((keyRoughSquareWitnesses x).card : ℝ) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_right hcardReal hlog0
    _ ≤ (2 * (x : ℝ) ^ (0.9 : ℝ)) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_right hkey hlog0
    _ = 2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ) := rfl

theorem diagonalA₃_nonneg (x : ℕ) : 0 ≤ diagonalA₃ x := by
  unfold diagonalA₃
  exact Finset.sum_nonneg fun n _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

theorem diagonalA₃_isLittleO :
    diagonalA₃ =o[atTop]
      (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hrootReal : ∀ᶠ y : ℝ in atTop,
      2 ≤ y ^ ((1 : ℝ) / 10) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (eventually_ge_atTop 2)
  have hroot := tendsto_natCast_atTop_atTop.eventually hrootReal
  filter_upwards [squarefulMajorant_isLittleO.bound hc, hroot,
      eventually_ge_atTop 1] with x hbound hroot hx
  have hdiag0 := diagonalA₃_nonneg x
  have hmajor0 :
      0 ≤ 2 * (x : ℝ) ^ (0.9 : ℝ) * Real.log (x : ℝ) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hdiag0]
  rw [Real.norm_eq_abs, abs_of_nonneg hmajor0] at hbound
  exact (diagonalA₃_le_rpow x hx (by simpa using hroot)).trans hbound

end Chen.DyadicInterval
