import Submission.VMVT.Padic.Definitions

noncomputable section

open scoped BigOperators ComplexConjugate

namespace Submission.VMVT.Padic

def modularFrequency (p B s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (x y : Fin s → γ.support) :
    Fin k → ZMod (p ^ B) :=
  fun j => ∑ i, polyEvalMod (p ^ B) (φ j) (x i) -
    ∑ i, polyEvalMod (p ^ B) (φ j) (y i)

def weightedSolutionSum (p B s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) : ℂ :=
  ((massSq γ)⁻¹ ^ s : ℝ) *
    ∑ x : Fin s → γ.support, ∑ y : Fin s → γ.support,
      if modularFrequency p B s k γ φ x y = 0 then
        (∏ i, γ (x i).1) * conj (∏ i, γ (y i).1)
      else 0

def residueWeight (p h : ℕ) [Fact p.Prime] (γ : Coeff)
    (ξ : ZMod (p ^ h)) : ℝ :=
  residueMassSq p h γ ξ / massSq γ

def reduceResidue (p a b : ℕ) [Fact p.Prime] (hab : a ≤ b) :
    ZMod (p ^ b) →+* ZMod (p ^ a) :=
  ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ a))

def refinementFiber (p a b : ℕ) [Fact p.Prime] (hab : a ≤ b)
    (ξ : ZMod (p ^ a)) : Finset (ZMod (p ^ b)) :=
  Finset.univ.filter (fun ζ => reduceResidue p a b hab ζ = ξ)

@[simp] theorem reduceResidue_intCast (p a b : ℕ) [Fact p.Prime]
    (hab : a ≤ b) (n : ℤ) :
    reduceResidue p a b hab (n : ZMod (p ^ b)) = (n : ZMod (p ^ a)) := by
  simp [reduceResidue]

theorem modularFrequency_zero (p B k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (x y : Fin 0 → γ.support) :
    modularFrequency p B 0 k γ φ x y = 0 := by
  funext j
  simp [modularFrequency]

theorem residueMassSq_zero (p : ℕ) [Fact p.Prime] (γ : Coeff) :
    residueMassSq p 0 γ 0 = massSq γ := by
  have hfilter : γ.support.filter (fun n : ℤ => (n : ZMod (p ^ 0)) = 0) = γ.support := by
    apply Finset.filter_true_of_mem
    intro n _
    exact (ZMod.subsingleton_iff.mpr (by simp)).elim _ _
  simp only [residueMassSq, massSq, hfilter]

theorem residueNumerator_zero (p B k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B)) :
    residueNumerator p B 0 k γ φ α 0 =
      ∑ n ∈ γ.support, γ n * phaseChar p B k φ α n := by
  have hfilter : γ.support.filter (fun n : ℤ => (n : ZMod (p ^ 0)) = 0) = γ.support := by
    apply Finset.filter_true_of_mem
    intro n _
    exact (ZMod.subsingleton_iff.mpr (by simp)).elim _ _
  simp only [residueNumerator, hfilter]

theorem sum_residueNumerator (p B h k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B)) :
    ∑ ξ : ZMod (p ^ h), residueNumerator p B h k γ φ α ξ =
      residueNumerator p B 0 k γ φ α 0 := by
  classical
  rw [residueNumerator_zero]
  unfold residueNumerator
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp

theorem sum_refinementFiber_residueMassSq (p a b : ℕ) [Fact p.Prime]
    (hab : a ≤ b) (γ : Coeff) (ξ : ZMod (p ^ a)) :
    ∑ ζ ∈ refinementFiber p a b hab ξ, residueMassSq p b γ ζ =
      residueMassSq p a γ ξ := by
  classical
  unfold refinementFiber residueMassSq
  simp_rw [Finset.sum_filter]
  calc
    (∑ ζ, if reduceResidue p a b hab ζ = ξ then
        ∑ n ∈ γ.support, if (n : ZMod (p ^ b)) = ζ then ‖γ n‖ ^ 2 else 0
      else 0) =
        ∑ ζ, ∑ n ∈ γ.support,
          if reduceResidue p a b hab ζ = ξ then
            if (n : ZMod (p ^ b)) = ζ then ‖γ n‖ ^ 2 else 0
          else 0 := by
      apply Finset.sum_congr rfl
      intro ζ _
      split <;> simp_all
    _ = ∑ n ∈ γ.support, ∑ ζ,
          if reduceResidue p a b hab ζ = ξ then
            if (n : ZMod (p ^ b)) = ζ then ‖γ n‖ ^ 2 else 0
          else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      calc
        (∑ ζ, if reduceResidue p a b hab ζ = ξ then
            if (n : ZMod (p ^ b)) = ζ then ‖γ n‖ ^ 2 else 0 else 0) =
          ∑ ζ, if (n : ZMod (p ^ b)) = ζ then
            if reduceResidue p a b hab ζ = ξ then ‖γ n‖ ^ 2 else 0 else 0 := by
          apply Finset.sum_congr rfl
          intro ζ _
          split_ifs <;> simp_all
        _ = _ := by simp

theorem sum_refinementFiber_residueNumerator
    (p B a b k : ℕ) [Fact p.Prime] (hab : a ≤ b) (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ a)) :
    ∑ ζ ∈ refinementFiber p a b hab ξ,
        residueNumerator p B b k γ φ α ζ =
      residueNumerator p B a k γ φ α ξ := by
  classical
  unfold refinementFiber residueNumerator
  simp_rw [Finset.sum_filter]
  calc
    (∑ ζ, if reduceResidue p a b hab ζ = ξ then
        ∑ n ∈ γ.support,
          if (n : ZMod (p ^ b)) = ζ then γ n * phaseChar p B k φ α n else 0
      else 0) =
        ∑ ζ, ∑ n ∈ γ.support,
          if reduceResidue p a b hab ζ = ξ then
            if (n : ZMod (p ^ b)) = ζ then γ n * phaseChar p B k φ α n else 0
          else 0 := by
      apply Finset.sum_congr rfl
      intro ζ _
      split <;> simp_all
    _ = ∑ n ∈ γ.support, ∑ ζ,
          if reduceResidue p a b hab ζ = ξ then
            if (n : ZMod (p ^ b)) = ζ then γ n * phaseChar p B k φ α n else 0
          else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      calc
        (∑ ζ, if reduceResidue p a b hab ζ = ξ then
            if (n : ZMod (p ^ b)) = ζ then γ n * phaseChar p B k φ α n else 0 else 0) =
          ∑ ζ, if (n : ZMod (p ^ b)) = ζ then
            if reduceResidue p a b hab ζ = ξ then γ n * phaseChar p B k φ α n else 0 else 0 := by
          apply Finset.sum_congr rfl
          intro ζ _
          split_ifs <;> simp_all
        _ = _ := by simp

theorem refinementFiber_card (p a b : ℕ) [Fact p.Prime] (hab : a ≤ b)
    (ξ : ZMod (p ^ a)) :
    (refinementFiber p a b hab ξ).card = p ^ (b - a) := by
  classical
  let f : ZMod (p ^ b) →+* ZMod (p ^ a) := reduceResidue p a b hab
  have hsurj : Function.Surjective f :=
    ZMod.castHom_surjective (pow_dvd_pow p hab)
  have hfiber : ∀ η : ZMod (p ^ a),
      (Finset.univ.filter (fun ζ : ZMod (p ^ b) => f ζ = η)).card =
        (refinementFiber p a b hab ξ).card := by
    intro η
    have h := AddMonoidHom.card_fiber_eq_of_mem_range f.toAddMonoidHom
      (Set.mem_range.mpr (hsurj η)) (Set.mem_range.mpr (hsurj ξ))
    simpa [f, refinementFiber] using h
  have htotal := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (ZMod (p ^ b))))
    (t := (Finset.univ : Finset (ZMod (p ^ a))))
    (f := f) (by simp)
  simp_rw [hfiber] at htotal
  simp only [Finset.card_univ, Finset.sum_const, nsmul_eq_mul, ZMod.card] at htotal
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Fact.out : p.Prime).pos)
  calc
    p ^ a * (refinementFiber p a b hab ξ).card = p ^ b := htotal.symm
    _ = p ^ a * p ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab]

def fiberWeight (p a b : ℕ) [Fact p.Prime] (hab : a ≤ b) (γ : Coeff)
    (ξ : ZMod (p ^ a)) (ζ : ↥(refinementFiber p a b hab ξ)) : ℝ :=
  residueMassSq p b γ ζ.1 / residueMassSq p a γ ξ

theorem fiberWeight_nonneg (p a b : ℕ) [Fact p.Prime] (hab : a ≤ b)
    (γ : Coeff) (ξ : ZMod (p ^ a))
    (ζ : ↥(refinementFiber p a b hab ξ)) :
    0 ≤ fiberWeight p a b hab γ ξ ζ := by
  exact div_nonneg (residueMassSq_nonneg p b γ ζ.1)
    (residueMassSq_nonneg p a γ ξ)

theorem sum_fiberWeight (p a b : ℕ) [Fact p.Prime] (hab : a ≤ b)
    (γ : Coeff) (ξ : ZMod (p ^ a)) (hm : residueMassSq p a γ ξ ≠ 0) :
    ∑ ζ : ↥(refinementFiber p a b hab ξ), fiberWeight p a b hab γ ξ ζ = 1 := by
  unfold fiberWeight
  have hsum :
      (∑ ζ : ↥(refinementFiber p a b hab ξ), residueMassSq p b γ ζ.1) =
        residueMassSq p a γ ξ := by
    have hsource := sum_refinementFiber_residueMassSq p a b hab γ ξ
    rw [← (refinementFiber p a b hab ξ).sum_attach] at hsource
    simpa using hsource
  rw [← Finset.sum_div, hsum, div_self hm]

theorem sqrt_fiberWeight_mul_normalizedResidueSum
    (p B a b k : ℕ) [Fact p.Prime] (hab : a ≤ b) (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ a)) (ζ : ↥(refinementFiber p a b hab ξ))
    (hm : 0 < residueMassSq p a γ ξ) :
    ((Real.sqrt (fiberWeight p a b hab γ ξ ζ) : ℝ) : ℂ) *
        normalizedResidueSum p B b k γ φ α ζ.1 =
      residueNumerator p B b k γ φ α ζ.1 /
        Real.sqrt (residueMassSq p a γ ξ) := by
  by_cases hmζ : residueMassSq p b γ ζ.1 = 0
  · rw [normalizedResidueSum, if_pos hmζ, mul_zero,
      residueNumerator_eq_zero p B b k γ φ α ζ.1 hmζ, zero_div]
  · have hmζpos : 0 < residueMassSq p b γ ζ.1 :=
      lt_of_le_of_ne (residueMassSq_nonneg p b γ ζ.1) (Ne.symm hmζ)
    rw [normalizedResidueSum, if_neg hmζ, fiberWeight,
      Real.sqrt_div (residueMassSq_nonneg p b γ ζ.1)]
    have hsqrtm : (Real.sqrt (residueMassSq p a γ ξ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hm).ne'
    have hsqrtmζ : (Real.sqrt (residueMassSq p b γ ζ.1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hmζpos).ne'
    push_cast
    field_simp

theorem normalizedResidueSum_eq_fiber_sum
    (p B a b k : ℕ) [Fact p.Prime] (hab : a ≤ b) (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ a)) (hm : 0 < residueMassSq p a γ ξ) :
    normalizedResidueSum p B a k γ φ α ξ =
      ∑ ζ : ↥(refinementFiber p a b hab ξ),
        ((Real.sqrt (fiberWeight p a b hab γ ξ ζ) : ℝ) : ℂ) *
          normalizedResidueSum p B b k γ φ α ζ.1 := by
  rw [normalizedResidueSum, if_neg hm.ne']
  simp_rw [sqrt_fiberWeight_mul_normalizedResidueSum
    p B a b k hab γ φ α ξ _ hm]
  rw [← Finset.sum_div]
  have hsum :
      (∑ ζ : ↥(refinementFiber p a b hab ξ),
        residueNumerator p B b k γ φ α ζ.1) =
        residueNumerator p B a k γ φ α ξ := by
    have hsource := sum_refinementFiber_residueNumerator p B a b k hab γ φ α ξ
    rw [← (refinementFiber p a b hab ξ).sum_attach] at hsource
    simpa using hsource
  rw [hsum]

theorem sqrt_residueWeight_mul_normalizedResidueSum
    (p B h k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ h)) (hM : 0 < massSq γ) :
    ((Real.sqrt (residueWeight p h γ ξ) : ℝ) : ℂ) *
        normalizedResidueSum p B h k γ φ α ξ =
      residueNumerator p B h k γ φ α ξ / Real.sqrt (massSq γ) := by
  by_cases hm : residueMassSq p h γ ξ = 0
  · rw [normalizedResidueSum, if_pos hm, mul_zero,
      residueNumerator_eq_zero p B h k γ φ α ξ hm, zero_div]
  · have hmpos : 0 < residueMassSq p h γ ξ :=
      lt_of_le_of_ne (residueMassSq_nonneg p h γ ξ) (Ne.symm hm)
    rw [normalizedResidueSum, if_neg hm, residueWeight,
      Real.sqrt_div (residueMassSq_nonneg p h γ ξ)]
    have hsqrtM : (Real.sqrt (massSq γ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hM).ne'
    have hsqrtm : (Real.sqrt (residueMassSq p h γ ξ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hmpos).ne'
    push_cast
    field_simp

theorem normalizedResidueSum_zero_eq_sum (p B h k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (α : Fin k → ZMod (p ^ B)) (hM : 0 < massSq γ) :
    normalizedResidueSum p B 0 k γ φ α 0 =
      ∑ ξ : ZMod (p ^ h),
        ((Real.sqrt (residueWeight p h γ ξ) : ℝ) : ℂ) *
          normalizedResidueSum p B h k γ φ α ξ := by
  have hMne : massSq γ ≠ 0 := hM.ne'
  rw [normalizedResidueSum, residueMassSq_zero, if_neg hMne]
  simp_rw [sqrt_residueWeight_mul_normalizedResidueSum p B h k γ φ α _ hM]
  rw [← Finset.sum_div, sum_residueNumerator]

theorem prod_phaseChar (p B s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (x : Fin s → γ.support) :
    ∏ i, phaseChar p B k φ α (x i) =
      ZMod.stdAddChar
        (∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (x i)) := by
  classical
  have hmap : ∀ t : Finset (Fin s),
      ∏ i ∈ t, ZMod.stdAddChar
          (∑ j, α j * polyEvalMod (p ^ B) (φ j) (x i)) =
        ZMod.stdAddChar
          (∑ i ∈ t, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (x i)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi,
          ZMod.stdAddChar.map_add_eq_mul, ih]
  simpa only [phaseChar] using hmap Finset.univ

theorem prod_coeff_phaseChar (p B s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (x : Fin s → γ.support) :
    ∏ i, γ (x i).1 * phaseChar p B k φ α (x i) =
      (∏ i, γ (x i).1) *
        ZMod.stdAddChar
          (∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (x i)) := by
  rw [Finset.prod_mul_distrib, prod_phaseChar]

theorem residueNumerator_zero_pow (p B s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B)) :
    residueNumerator p B 0 k γ φ α 0 ^ s =
      ∑ x : Fin s → γ.support,
        (∏ i, γ (x i).1) *
          ZMod.stdAddChar
            (∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (x i)) := by
  rw [residueNumerator_zero]
  have hsum : ∑ n ∈ γ.support, γ n * phaseChar p B k φ α n =
      ∑ n : γ.support, γ n.1 * phaseChar p B k φ α n.1 := by
    rw [← γ.support.sum_attach]
    simp
  rw [hsum]
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro x _
  exact prod_coeff_phaseChar p B s k γ φ α x

theorem tuplePhase_sub_eq (p B s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (x y : Fin s → γ.support) :
    (∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (x i)) -
        (∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (y i)) =
      ∑ j, α j * (modularFrequency p B s k γ φ x y) j := by
  calc
    _ = (∑ j, ∑ i, α j * polyEvalMod (p ^ B) (φ j) (x i)) -
        (∑ j, ∑ i, α j * polyEvalMod (p ^ B) (φ j) (y i)) := by
      rw [Finset.sum_comm (f := fun i j =>
        α j * polyEvalMod (p ^ B) (φ j) (x i))]
      rw [Finset.sum_comm (f := fun i j =>
        α j * polyEvalMod (p ^ B) (φ j) (y i))]
    _ = _ := by
      simp only [modularFrequency, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]

theorem numerator_mul_conj_pow (p B s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B)) :
    residueNumerator p B 0 k γ φ α 0 ^ s *
        conj (residueNumerator p B 0 k γ φ α 0) ^ s =
      ∑ x : Fin s → γ.support, ∑ y : Fin s → γ.support,
        (∏ i, γ (x i).1) * conj (∏ i, γ (y i).1) *
          ZMod.stdAddChar
            (∑ j, α j * (modularFrequency p B s k γ φ x y) j) := by
  rw [← map_pow]
  rw [residueNumerator_zero_pow]
  simp only [map_sum, map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [show (starRingEnd ℂ)
      (ZMod.stdAddChar
        (∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (y i))) =
      ZMod.stdAddChar
        (-(∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (y i))) from
    (AddChar.map_neg_eq_conj
      (ZMod.stdAddChar : AddChar (ZMod (p ^ B)) ℂ) _).symm]
  have hchar :
      ZMod.stdAddChar
          (∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (x i)) *
        ZMod.stdAddChar
          (-(∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (y i))) =
        ZMod.stdAddChar
          (∑ j, α j * (modularFrequency p B s k γ φ x y) j) := by
    rw [← ZMod.stdAddChar.map_add_eq_mul]
    congr 1
    rw [← tuplePhase_sub_eq p B s k γ φ α x y]
    abel
  calc
    _ = (∏ i, γ (x i).1) * conj (∏ i, γ (y i).1) *
        (ZMod.stdAddChar
            (∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (x i)) *
          ZMod.stdAddChar
            (-(∑ i, ∑ j, α j * polyEvalMod (p ^ B) (φ j) (y i)))) := by ring
    _ = _ := by rw [hchar]

theorem ofReal_norm_even_pow (z : ℂ) (s : ℕ) :
    ((‖z‖ ^ (2 * s) : ℝ) : ℂ) = z ^ s * conj z ^ s := by
  have hnormSq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.sq_norm, ← Complex.mul_conj]
  rw [pow_mul, Complex.ofReal_pow, hnormSq, mul_pow]

theorem normalized_even_pow (z : ℂ) (M : ℝ) (s : ℕ) (hM : 0 < M) :
    ((‖z / Real.sqrt M‖ ^ (2 * s) : ℝ) : ℂ) =
      ((M⁻¹ ^ s : ℝ) : ℂ) * (z ^ s * conj z ^ s) := by
  rw [ofReal_norm_even_pow]
  simp only [div_pow, map_div₀, Complex.conj_ofReal,
    Complex.ofReal_inv, Complex.ofReal_pow]
  have hsqrt : (Real.sqrt M : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hM).ne'
  have hsqrt_sq : (Real.sqrt M : ℂ) ^ 2 = (M : ℂ) := by
    exact_mod_cast Real.sq_sqrt hM.le
  rw [← hsqrt_sq]
  simp only [inv_pow]
  field_simp [hsqrt]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 s]
  ring

theorem normalizedResidueSum_zero_moment (p B s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (hM : massSq γ ≠ 0) :
    ((‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * s) : ℝ) : ℂ) =
      (((massSq γ)⁻¹ ^ s : ℝ) : ℂ) *
        ∑ x : Fin s → γ.support, ∑ y : Fin s → γ.support,
          (∏ i, γ (x i).1) * conj (∏ i, γ (y i).1) *
            ZMod.stdAddChar
              (∑ j, α j * (modularFrequency p B s k γ φ x y) j) := by
  have hMpos : 0 < massSq γ := lt_of_le_of_ne (massSq_nonneg γ) (Ne.symm hM)
  simp only [normalizedResidueSum, residueMassSq_zero, hM, if_false]
  rw [normalized_even_pow _ _ _ hMpos, numerator_mul_conj_pow]

theorem padicAverage_sum (p B k : ℕ) [Fact p.Prime]
    {𝕜 ι : Type*} [Field 𝕜] [Fintype ι]
    (F : ι → (Fin k → ZMod (p ^ B)) → 𝕜) :
    padicAverage p B k (fun α => ∑ i, F i α) =
      ∑ i, padicAverage p B k (F i) := by
  unfold padicAverage
  rw [Finset.sum_comm, Finset.sum_div]

theorem ofReal_padicAverage (p B k : ℕ) [Fact p.Prime]
    (F : (Fin k → ZMod (p ^ B)) → ℝ) :
    ((padicAverage p B k F : ℝ) : ℂ) =
      padicAverage p B k (fun α => (F α : ℂ)) := by
  unfold padicAverage
  push_cast
  rfl

theorem norm_sqrtWeighted_sum_pow_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (s : ℕ) :
    ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ (2 * s) ≤
      (Fintype.card ι : ℝ) ^ s * ∑ i, w i * ‖z i‖ ^ (2 * s) := by
  let t : ι → ℝ := fun i => Real.sqrt (w i) * ‖z i‖
  have ht : ∀ i, 0 ≤ t i := fun i => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hnorm : ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ≤ ∑ i, t i := by
    refine (norm_sum_le Finset.univ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    simp [t, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsquare : (∑ i, t i) ^ 2 ≤
      (Fintype.card ι : ℝ) * ∑ i, t i ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := t))
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w
    (fun i => ‖z i‖ ^ 2) (fun i _ => hw i) (by simpa using hw_sum)
    (fun i _ => sq_nonneg ‖z i‖) s
  calc
    ‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ (2 * s) =
        (‖∑ i, ((Real.sqrt (w i) : ℝ) : ℂ) * z i‖ ^ 2) ^ s := by
      rw [pow_mul]
    _ ≤ ((∑ i, t i) ^ 2) ^ s :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) s
    _ ≤ ((Fintype.card ι : ℝ) * ∑ i, t i ^ 2) ^ s :=
      pow_le_pow_left₀ (sq_nonneg _) hsquare s
    _ = (Fintype.card ι : ℝ) ^ s * (∑ i, w i * ‖z i‖ ^ 2) ^ s := by
      rw [mul_pow]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      simp only [t, mul_pow]
      rw [Real.sq_sqrt (hw i)]
    _ ≤ (Fintype.card ι : ℝ) ^ s * ∑ i, w i * (‖z i‖ ^ 2) ^ s := by
      exact mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ = (Fintype.card ι : ℝ) ^ s * ∑ i, w i * ‖z i‖ ^ (2 * s) := by
      congr 2
      funext i
      rw [pow_mul]

theorem sum_residueMassSq (p h : ℕ) [Fact p.Prime] (γ : Coeff) :
    ∑ ξ : ZMod (p ^ h), residueMassSq p h γ ξ = massSq γ := by
  classical
  unfold residueMassSq massSq
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  simp

theorem residueWeight_nonneg (p h : ℕ) [Fact p.Prime] (γ : Coeff)
    (ξ : ZMod (p ^ h)) : 0 ≤ residueWeight p h γ ξ := by
  exact div_nonneg (residueMassSq_nonneg p h γ ξ) (massSq_nonneg γ)

theorem sum_residueWeight (p h : ℕ) [Fact p.Prime] (γ : Coeff)
    (hM : massSq γ ≠ 0) :
    ∑ ξ : ZMod (p ^ h), residueWeight p h γ ξ = 1 := by
  unfold residueWeight
  rw [← Finset.sum_div, sum_residueMassSq, div_self hM]

theorem normalizedResidueSum_zero_pow_le (p B h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (α : Fin k → ZMod (p ^ B)) (hM : 0 < massSq γ) :
    ‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * s) ≤
      (Fintype.card (ZMod (p ^ h)) : ℝ) ^ s *
        ∑ ξ : ZMod (p ^ h), residueWeight p h γ ξ *
          ‖normalizedResidueSum p B h k γ φ α ξ‖ ^ (2 * s) := by
  rw [normalizedResidueSum_zero_eq_sum p B h k γ φ α hM]
  exact norm_sqrtWeighted_sum_pow_le
    (fun ξ : ZMod (p ^ h) => residueWeight p h γ ξ)
    (fun ξ => normalizedResidueSum p B h k γ φ α ξ)
    (fun ξ => residueWeight_nonneg p h γ ξ)
    (sum_residueWeight p h γ hM.ne') s

theorem padicAverage_mono (p B k : ℕ) [Fact p.Prime]
    (F G : (Fin k → ZMod (p ^ B)) → ℝ) (hFG : ∀ α, F α ≤ G α) :
    padicAverage p B k F ≤ padicAverage p B k G := by
  unfold padicAverage
  gcongr with α
  exact hFG α

theorem massSq_pos_of_ne_zero (γ : Coeff) (hγ : γ ≠ 0) : 0 < massSq γ := by
  apply lt_of_le_of_ne (massSq_nonneg γ)
  intro hzero
  apply hγ
  ext n
  change γ n = 0
  by_cases hn : n ∈ γ.support
  · have hnormSq : ‖γ n‖ ^ 2 = 0 := by
      apply (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => sq_nonneg ‖γ i‖)).mp (by simpa [massSq] using hzero.symm)
      exact hn
    simpa only [sq_eq_zero_iff, norm_eq_zero] using hnormSq
  · exact Finsupp.notMem_support_iff.mp hn

theorem U_nonneg (p B s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) : 0 ≤ U p B s k γ φ := by
  exact padicAverage_nonneg p B k _ fun _ => by positivity

theorem Ures_nonneg (p B h s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) : 0 ≤ Ures p B h s k γ φ := by
  unfold Ures
  split
  · exact le_rfl
  · apply mul_nonneg (inv_nonneg.mpr (massSq_nonneg γ))
    exact Finset.sum_nonneg fun ξ _ => mul_nonneg
      (residueMassSq_nonneg p h γ ξ)
      (padicAverage_nonneg p B k _ fun _ => by positivity)

theorem padicAverage_phaseChar (p B k : ℕ) [Fact p.Prime]
    (frequency : Fin k → ZMod (p ^ B)) :
    padicAverage p B k (fun α =>
      ZMod.stdAddChar (∑ j, α j * frequency j)) =
      if frequency = 0 then 1 else 0 := by
  classical
  let ψ : AddChar (Fin k → ZMod (p ^ B)) ℂ := AddChar.mk
    (fun α => ZMod.stdAddChar (∑ j, α j * frequency j))
    (by simp)
    (by
      intro α β
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      exact ZMod.stdAddChar.map_add_eq_mul _ _)
  by_cases hfrequency : frequency = 0
  · subst frequency
    simp [padicAverage]
  · have hψ : ψ ≠ 1 := by
      intro hψ
      have hexists : ∃ j, frequency j ≠ 0 := by
        by_contra h
        push Not at h
        apply hfrequency
        funext j
        exact h j
      obtain ⟨j, hj⟩ := hexists
      have heval := DFunLike.congr_fun hψ
        (Pi.single j (1 : ZMod (p ^ B)) : Fin k → ZMod (p ^ B))
      have hchar : ZMod.stdAddChar (frequency j) = 1 := by
        change ZMod.stdAddChar
          (∑ j', (Pi.single j (1 : ZMod (p ^ B)) : Fin k → ZMod (p ^ B)) j' *
            frequency j') = 1 at heval
        simpa [Pi.single_apply] using heval
      apply hj
      apply ZMod.injective_stdAddChar
      simpa using hchar
    have hsum : ∑ α, ψ α = 0 := AddChar.sum_eq_zero_of_ne_one hψ
    change (∑ α, ψ α) / Fintype.card (Fin k → ZMod (p ^ B)) = _
    rw [hsum]
    simp [hfrequency]

theorem U_eq_weightedSolutionSum (p B s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) :
    ((U p B s k γ φ : ℝ) : ℂ) = weightedSolutionSum p B s k γ φ := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [U, weightedSolutionSum, modularFrequency_zero, padicAverage]
  by_cases hM : massSq γ = 0
  · simp [U, weightedSolutionSum, normalizedResidueSum, residueMassSq_zero,
      hM, hs.ne', padicAverage]
  rw [U, ofReal_padicAverage]
  calc
    padicAverage p B k (fun α =>
        ((‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * s) : ℝ) : ℂ)) =
        padicAverage p B k (fun α =>
          (((massSq γ)⁻¹ ^ s : ℝ) : ℂ) *
            ∑ x : Fin s → γ.support, ∑ y : Fin s → γ.support,
              (∏ i, γ (x i).1) * conj (∏ i, γ (y i).1) *
                ZMod.stdAddChar
                  (∑ j, α j * (modularFrequency p B s k γ φ x y) j)) := by
      congr 1
      funext α
      exact normalizedResidueSum_zero_moment p B s k γ φ α hM
    _ = (((massSq γ)⁻¹ ^ s : ℝ) : ℂ) *
        padicAverage p B k (fun α =>
          ∑ x : Fin s → γ.support, ∑ y : Fin s → γ.support,
            (∏ i, γ (x i).1) * conj (∏ i, γ (y i).1) *
              ZMod.stdAddChar
                (∑ j, α j * (modularFrequency p B s k γ φ x y) j)) := by
      rw [padicAverage_smul]
    _ = weightedSolutionSum p B s k γ φ := by
      rw [padicAverage_sum]
      unfold weightedSolutionSum
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [padicAverage_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [padicAverage_smul, padicAverage_phaseChar]
      split <;> simp_all

theorem U_le_pow_mul_Ures (p B h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (hM : 0 < massSq γ) :
    U p B s k γ φ ≤ (p : ℝ) ^ (s * h) * Ures p B h s k γ φ := by
  unfold U
  calc
    padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * s)) ≤
      padicAverage p B k (fun α =>
        (Fintype.card (ZMod (p ^ h)) : ℝ) ^ s *
          ∑ ξ : ZMod (p ^ h), residueWeight p h γ ξ *
            ‖normalizedResidueSum p B h k γ φ α ξ‖ ^ (2 * s)) := by
      apply padicAverage_mono
      intro α
      exact normalizedResidueSum_zero_pow_le p B h s k γ φ α hM
    _ = (Fintype.card (ZMod (p ^ h)) : ℝ) ^ s *
        ∑ ξ : ZMod (p ^ h), residueWeight p h γ ξ *
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p B h k γ φ α ξ‖ ^ (2 * s)) := by
      rw [padicAverage_smul, padicAverage_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro ξ _
      rw [padicAverage_smul]
    _ = (p : ℝ) ^ (s * h) * Ures p B h s k γ φ := by
      rw [Ures, if_neg hM.ne']
      unfold residueWeight
      simp_rw [div_eq_mul_inv]
      have hsum :
          (∑ x : ZMod (p ^ h),
            residueMassSq p h γ x * (massSq γ)⁻¹ *
              padicAverage p B k (fun α =>
                ‖normalizedResidueSum p B h k γ φ α x‖ ^ (2 * s))) =
            (massSq γ)⁻¹ * ∑ x : ZMod (p ^ h),
              residueMassSq p h γ x *
                padicAverage p B k (fun α =>
                  ‖normalizedResidueSum p B h k γ φ α x‖ ^ (2 * s)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [hsum]
      congr 1
      simp [ZMod.card, ← pow_mul, Nat.mul_comm]

theorem normalizedResidueSum_refine
    (p B a b s k : ℕ) [Fact p.Prime] (hab : a ≤ b) (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ a)) :
    residueMassSq p a γ ξ *
        ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * s) ≤
      ((p : ℝ) ^ (b - a)) ^ s *
        ∑ ζ ∈ refinementFiber p a b hab ξ,
          residueMassSq p b γ ζ *
            ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ (2 * s) := by
  by_cases hm : residueMassSq p a γ ξ = 0
  · rw [hm, zero_mul]
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun ζ _ =>
      mul_nonneg (residueMassSq_nonneg p b γ ζ) (by positivity)
  have hmpos : 0 < residueMassSq p a γ ξ :=
    lt_of_le_of_ne (residueMassSq_nonneg p a γ ξ) (Ne.symm hm)
  have hholder := norm_sqrtWeighted_sum_pow_le
    (fun ζ : ↥(refinementFiber p a b hab ξ) => fiberWeight p a b hab γ ξ ζ)
    (fun ζ => normalizedResidueSum p B b k γ φ α ζ.1)
    (fiberWeight_nonneg p a b hab γ ξ)
    (sum_fiberWeight p a b hab γ ξ hm) s
  rw [← normalizedResidueSum_eq_fiber_sum p B a b k hab γ φ α ξ hmpos] at hholder
  have hmul := mul_le_mul_of_nonneg_left hholder
    (residueMassSq_nonneg p a γ ξ)
  have hweighted :
      (∑ ζ : ↥(refinementFiber p a b hab ξ),
        fiberWeight p a b hab γ ξ ζ *
          ‖normalizedResidueSum p B b k γ φ α ζ.1‖ ^ (2 * s)) =
        (residueMassSq p a γ ξ)⁻¹ *
          ∑ ζ : ↥(refinementFiber p a b hab ξ),
            residueMassSq p b γ ζ.1 *
              ‖normalizedResidueSum p B b k γ φ α ζ.1‖ ^ (2 * s) := by
    unfold fiberWeight
    simp_rw [div_eq_mul_inv]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ζ _
    ring
  rw [hweighted] at hmul
  have hsubtype :
      (∑ ζ : ↥(refinementFiber p a b hab ξ),
        residueMassSq p b γ ζ.1 *
          ‖normalizedResidueSum p B b k γ φ α ζ.1‖ ^ (2 * s)) =
        ∑ ζ ∈ refinementFiber p a b hab ξ,
          residueMassSq p b γ ζ *
            ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ (2 * s) := by
    simpa using (refinementFiber p a b hab ξ).sum_attach
      (fun ζ => residueMassSq p b γ ζ *
        ‖normalizedResidueSum p B b k γ φ α ζ‖ ^ (2 * s))
  calc
    _ ≤ residueMassSq p a γ ξ *
        ((Fintype.card ↥(refinementFiber p a b hab ξ) : ℝ) ^ s *
          ((residueMassSq p a γ ξ)⁻¹ *
            ∑ ζ : ↥(refinementFiber p a b hab ξ),
              residueMassSq p b γ ζ.1 *
                ‖normalizedResidueSum p B b k γ φ α ζ.1‖ ^ (2 * s))) := hmul
    _ = _ := by
      rw [Fintype.card_coe, refinementFiber_card p a b hab ξ, hsubtype]
      field_simp
      push_cast
      ring

theorem eq_of_modEq_of_mem_Icc (p H X x y : ℕ) [Fact p.Prime]
    (hx : x ∈ Finset.Icc 1 X) (hy : y ∈ Finset.Icc 1 X)
    (hsize : X < p ^ H)
    (hmod : (x : ZMod (p ^ H)) = (y : ZMod (p ^ H))) : x = y := by
  have hxy := (ZMod.natCast_eq_natCast_iff x y (p ^ H)).mp hmod
  exact hxy.eq_of_lt_of_lt ((Finset.mem_Icc.mp hx).2.trans_lt hsize)
    ((Finset.mem_Icc.mp hy).2.trans_lt hsize)

end Submission.VMVT.Padic
