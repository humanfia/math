import Submission.ChenTheorem.DyadicInterval.DiagonalTriple
import Submission.ChenTheorem.DyadicInterval.GenericSharpBilinear
import Submission.ChenTheorem.DyadicInterval.SwitchedTripleDistribution

set_option autoImplicit false

open Filter Real Finset
open scoped Classical

namespace Chen.DyadicInterval

/-!
# A separable model of the unordered switched triples

The first two prime variables are grouped by their product.  The resulting
coefficient and the last-prime indicator are independent; only the final
product interval couples them.  This is the finite model used by the
character-sum estimates.
-/

/-- Admissible pairs formed by the first and second prime variables. -/
noncomputable def unorderedFirstPairs (x : ℕ) : Finset (ℕ × ℕ) :=
  ((range (x + 1)) ×ˢ range (x + 1)).filter fun q =>
    q.1.Prime ∧ q.2.Prime ∧
      (x : ℝ) ^ ((1 : ℝ) / 8) < q.1 ∧
      (q.1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) ∧
      (x : ℝ) ^ ((1 : ℝ) / 3) < q.2

/-- Admissible values of the last prime variable. -/
noncomputable def unorderedLastPrimes (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter fun q =>
    q.Prime ∧ (x : ℝ) ^ ((1 : ℝ) / 3) < q

/-- Product represented by a separated pair and last factor. -/
def unorderedFactorArgument (q : (ℕ × ℕ) × ℕ) : ℕ :=
  q.1.1 * q.1.2 * q.2

/-- All separated triples whose product lies in the shifted target interval. -/
noncomputable def unorderedFactorTriples (x : ℕ) :
    Finset ((ℕ × ℕ) × ℕ) :=
  (unorderedFirstPairs x ×ˢ unorderedLastPrimes x).filter fun q =>
    unorderedFactorArgument q ∈ tripleSupport x

/-- The fibre over one represented product. -/
noncomputable def unorderedFactorFiber (x m : ℕ) :
    Finset ((ℕ × ℕ) × ℕ) :=
  (unorderedFirstPairs x ×ˢ unorderedLastPrimes x).filter fun q =>
    unorderedFactorArgument q = m

private theorem factor_components_le {a b c m : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : m = a * b * c) : a ≤ m ∧ b ≤ m ∧ c ≤ m := by
  have hmpos : 0 < m := by
    rw [hm]
    positivity
  have haDvd : a ∣ m := ⟨b * c, by rw [hm]; ring⟩
  have hbDvd : b ∣ m := ⟨a * c, by rw [hm]; ring⟩
  have hcDvd : c ∣ m := ⟨a * b, by rw [hm]; ring⟩
  exact ⟨Nat.le_of_dvd hmpos haDvd, Nat.le_of_dvd hmpos hbDvd,
    Nat.le_of_dvd hmpos hcDvd⟩

/-- On the target support, the globally ranged separated fibre is exactly
the original unordered-triple finset. -/
theorem unorderedFactorFiber_eq_unorderedTriples {x m : ℕ}
    (hm : m ∈ tripleSupport x) :
    unorderedFactorFiber x m = unorderedTriples x m := by
  ext q
  have hmx : m ≤ x := (Finset.mem_Icc.mp hm).2
  constructor
  · intro hq
    have hqFiber := Finset.mem_filter.mp hq
    have hqProduct := Finset.mem_product.mp hqFiber.1
    have hab := Finset.mem_filter.mp hqProduct.1
    have hc := Finset.mem_filter.mp hqProduct.2
    rcases hab.2 with
      ⟨haPrime, hbPrime, haLower, haUpper, hbLower⟩
    rcases hc.2 with ⟨hcPrime, hcLower⟩
    have hle := factor_components_le haPrime.pos hbPrime.pos hcPrime.pos
      hqFiber.2.symm
    apply Finset.mem_filter.mpr
    refine ⟨?_, haPrime, hbPrime, hcPrime, haLower, haUpper,
      hbLower, hcLower, hqFiber.2.symm⟩
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle.1),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hle.2.1)⟩,
      Finset.mem_range.mpr (Nat.lt_succ_of_le hle.2.2)⟩
  · intro hq
    have hqOld := Finset.mem_filter.mp hq
    have hqRanges := Finset.mem_product.mp hqOld.1
    have habRanges := Finset.mem_product.mp hqRanges.1
    rcases hqOld.2 with
      ⟨haPrime, hbPrime, hcPrime, haLower, haUpper, hbLower, hcLower,
        hprod⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr
                (Nat.lt_succ_of_le
                  ((Nat.le_of_lt_succ
                    (Finset.mem_range.mp habRanges.1)).trans hmx)),
              Finset.mem_range.mpr
                (Nat.lt_succ_of_le
                  ((Nat.le_of_lt_succ
                    (Finset.mem_range.mp habRanges.2)).trans hmx))⟩,
          haPrime, hbPrime, haLower, haUpper, hbLower⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr
            (Nat.lt_succ_of_le
              ((Nat.le_of_lt_succ
                (Finset.mem_range.mp hqRanges.2)).trans hmx)),
          hcPrime, hcLower⟩
    · exact hprod.symm

theorem unorderedFactorFiber_card {x m : ℕ} (hm : m ∈ tripleSupport x) :
    (unorderedFactorFiber x m).card = unorderedTripleMultiplicity x m := by
  rw [unorderedFactorFiber_eq_unorderedTriples hm]
  rfl

/-- Restricting all separated triples to one supported product gives its
fibre. -/
theorem unorderedFactorTriples_filter_eq_fiber {x m : ℕ}
    (hm : m ∈ tripleSupport x) :
    (unorderedFactorTriples x).filter
        (fun q => unorderedFactorArgument q = m) =
      unorderedFactorFiber x m := by
  ext q
  simp only [unorderedFactorTriples, unorderedFactorFiber,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨hq, hsupport⟩, harg⟩
    exact ⟨hq, harg⟩
  · rintro ⟨hq, harg⟩
    exact ⟨⟨hq, harg ▸ hm⟩, harg⟩

/-- Multiplicity of a product of the first two prime variables. -/
noncomputable def unorderedPairMultiplicity (x u : ℕ) : ℕ :=
  ((unorderedFirstPairs x).filter fun q => q.1 * q.2 = u).card

/-- Complex coefficient used on the grouped first-two-prime polynomial. -/
noncomputable def unorderedPairCoefficient (x u : ℕ) : ℂ :=
  unorderedPairMultiplicity x u

/-- Indicator coefficient for the last prime variable. -/
noncomputable def unorderedLastPrimeCoefficient (x n : ℕ) : ℂ :=
  if n ∈ unorderedLastPrimes x then 1 else 0

@[simp] theorem norm_unorderedLastPrimeCoefficient (x n : ℕ) :
    ‖unorderedLastPrimeCoefficient x n‖ =
      if n ∈ unorderedLastPrimes x then 1 else 0 := by
  unfold unorderedLastPrimeCoefficient
  split_ifs <;> simp

@[simp] theorem norm_unorderedPairCoefficient (x u : ℕ) :
    ‖unorderedPairCoefficient x u‖ = unorderedPairMultiplicity x u := by
  unfold unorderedPairCoefficient
  simp

/-- Regroup the first-pair character polynomial by the pair product. -/
theorem sum_unorderedFirstPairs_eq_pairCoefficient
    (x : ℕ) (f : ℕ → ℂ) :
    (∑ q ∈ unorderedFirstPairs x, f (q.1 * q.2)) =
      ∑ u ∈ Icc 1 (x * x),
        unorderedPairCoefficient x u * f u := by
  let prod : ℕ × ℕ → ℕ := fun q => q.1 * q.2
  let term : ℕ × ℕ → ℂ := fun q => f (q.1 * q.2)
  have hsupp : ∀ q ∈ unorderedFirstPairs x, prod q ∈ Icc 1 (x * x) := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with
      ⟨hqa, hqb, _haLower, _haUpper, _hbLower⟩
    have hqRanges := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have hprodPos : 0 < q.1 * q.2 := Nat.mul_pos hqa.pos hqb.pos
    have hqaLeX := Nat.le_of_lt_succ (Finset.mem_range.mp hqRanges.1)
    have hqbLeX := Nat.le_of_lt_succ (Finset.mem_range.mp hqRanges.2)
    have hprodLe : q.1 * q.2 ≤ x * x := Nat.mul_le_mul hqaLeX hqbLeX
    exact Finset.mem_Icc.mpr ⟨hprodPos, hprodLe⟩
  have hfiber := Finset.sum_fiberwise_eq_sum_filter
    (unorderedFirstPairs x) (Icc 1 (x * x)) prod term
  rw [Finset.filter_eq_self.mpr hsupp] at hfiber
  rw [← hfiber]
  apply Finset.sum_congr rfl
  intro u hu
  unfold unorderedPairCoefficient unorderedPairMultiplicity
  rw [show (∑ q ∈ (unorderedFirstPairs x).filter
      (fun q => q.1 * q.2 = u), term q) =
      (((unorderedFirstPairs x).filter
        (fun q => q.1 * q.2 = u)).card : ℂ) * f u by
    calc
      _ = ∑ _q ∈ (unorderedFirstPairs x).filter
          (fun q => q.1 * q.2 = u), f u := by
        apply Finset.sum_congr rfl
        intro q hq
        dsimp only [term]
        rw [(Finset.mem_filter.mp hq).2]
      _ = _ := by simp]

/-- Regroup any real weight on represented products by the original
unordered multiplicity. -/
theorem sum_unorderedFactorTriples_real (x : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ unorderedFactorTriples x, f (unorderedFactorArgument q)) =
      ∑ m ∈ tripleSupport x,
        (unorderedTripleMultiplicity x m : ℝ) * f m := by
  let S := unorderedFactorTriples x
  let A := tripleSupport x
  let arg := unorderedFactorArgument
  let term : ((ℕ × ℕ) × ℕ) → ℝ := fun q => f (arg q)
  have hmaps : ∀ q ∈ S, arg q ∈ A := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  have hfiber := Finset.sum_fiberwise_eq_sum_filter S A arg term
  rw [Finset.filter_eq_self.mpr hmaps] at hfiber
  calc
    (∑ q ∈ unorderedFactorTriples x,
        f (unorderedFactorArgument q)) = ∑ q ∈ S, term q := rfl
    _ = ∑ m ∈ A, ∑ q ∈ S.filter (fun q => arg q = m), term q :=
      hfiber.symm
    _ = ∑ m ∈ tripleSupport x,
        (unorderedTripleMultiplicity x m : ℝ) * f m := by
      apply Finset.sum_congr rfl
      intro m hm
      have hset : S.filter (fun q => arg q = m) =
          unorderedFactorFiber x m := by
        simpa only [S, arg] using unorderedFactorTriples_filter_eq_fiber hm
      rw [hset]
      calc
        (∑ q ∈ unorderedFactorFiber x m, term q) =
            ∑ _q ∈ unorderedFactorFiber x m, f m := by
          apply Finset.sum_congr rfl
          intro q hq
          dsimp only [term, arg]
          rw [(Finset.mem_filter.mp hq).2]
        _ = ((unorderedFactorFiber x m).card : ℝ) * f m := by simp
        _ = (unorderedTripleMultiplicity x m : ℝ) * f m := by
          rw [unorderedFactorFiber_card hm]

/-- The same fibre regrouping for complex character weights. -/
theorem sum_unorderedFactorTriples_complex (x : ℕ) (f : ℕ → ℂ) :
    (∑ q ∈ unorderedFactorTriples x, f (unorderedFactorArgument q)) =
      ∑ m ∈ tripleSupport x,
        (unorderedTripleMultiplicity x m : ℂ) * f m := by
  let S := unorderedFactorTriples x
  let A := tripleSupport x
  let arg := unorderedFactorArgument
  let term : ((ℕ × ℕ) × ℕ) → ℂ := fun q => f (arg q)
  have hmaps : ∀ q ∈ S, arg q ∈ A := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  have hfiber := Finset.sum_fiberwise_eq_sum_filter S A arg term
  rw [Finset.filter_eq_self.mpr hmaps] at hfiber
  calc
    (∑ q ∈ unorderedFactorTriples x,
        f (unorderedFactorArgument q)) = ∑ q ∈ S, term q := rfl
    _ = ∑ m ∈ A, ∑ q ∈ S.filter (fun q => arg q = m), term q :=
      hfiber.symm
    _ = ∑ m ∈ tripleSupport x,
        (unorderedTripleMultiplicity x m : ℂ) * f m := by
      apply Finset.sum_congr rfl
      intro m hm
      have hset : S.filter (fun q => arg q = m) =
          unorderedFactorFiber x m := by
        simpa only [S, arg] using unorderedFactorTriples_filter_eq_fiber hm
      rw [hset]
      calc
        (∑ q ∈ unorderedFactorFiber x m, term q) =
            ∑ _q ∈ unorderedFactorFiber x m, f m := by
          apply Finset.sum_congr rfl
          intro q hq
          dsimp only [term, arg]
          rw [(Finset.mem_filter.mp hq).2]
        _ = ((unorderedFactorFiber x m).card : ℂ) * f m := by simp
        _ = (unorderedTripleMultiplicity x m : ℂ) * f m := by
          rw [unorderedFactorFiber_card hm]

/-- Total mass of the separated unordered sequence. -/
noncomputable def unorderedFactorMass (x : ℕ) : ℝ :=
  ∑ _q ∈ unorderedFactorTriples x, 1

/-- Mass restricted to products coprime to an ambient modulus. -/
noncomputable def unorderedFactorCoprimeMass (x d : ℕ) : ℝ :=
  ∑ q ∈ unorderedFactorTriples x,
    if (unorderedFactorArgument q).Coprime d then 1 else 0

/-- Mass in the residue class `2` modulo an ambient modulus. -/
noncomputable def unorderedFactorResidueMass (x d : ℕ) : ℝ :=
  ∑ q ∈ unorderedFactorTriples x,
    if unorderedFactorArgument q ≡ 2 [MOD d] then 1 else 0

/-- Progression remainder for the unordered sequence. -/
noncomputable def unorderedFactorRemainder (x d : ℕ) : ℝ :=
  unorderedFactorResidueMass x d -
    unorderedFactorCoprimeMass x d / (Nat.totient d : ℝ)

/-- Character polynomial of the unordered factor triples. -/
noncomputable def unorderedFactorTwist {d : ℕ} (x : ℕ)
    (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ q ∈ unorderedFactorTriples x,
    χ (unorderedFactorArgument q)

/-- Separable grouped form of the same character polynomial. -/
noncomputable def unorderedGroupedTwist {d : ℕ} (x : ℕ)
    (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ u ∈ Icc 1 (x * x),
    ∑ n ∈ unorderedLastPrimes x,
      if u * n ∈ tripleSupport x then
        unorderedPairCoefficient x u * χ (u * n)
      else 0

theorem unorderedFactorTwist_eq_grouped {d : ℕ} (x : ℕ)
    (χ : DirichletCharacter ℂ d) :
    unorderedFactorTwist x χ = unorderedGroupedTwist x χ := by
  let F : ℕ → ℂ := fun u =>
    ∑ n ∈ unorderedLastPrimes x,
      if u * n ∈ tripleSupport x then χ (u * n) else 0
  calc
    unorderedFactorTwist x χ =
        ∑ q ∈ unorderedFirstPairs x,
          ∑ n ∈ unorderedLastPrimes x,
            if q.1 * q.2 * n ∈ tripleSupport x then
              χ (q.1 * q.2 * n)
            else 0 := by
      unfold unorderedFactorTwist unorderedFactorTriples
      rw [Finset.sum_filter, Finset.sum_product]
      simp only [unorderedFactorArgument, Nat.cast_mul]
    _ = ∑ q ∈ unorderedFirstPairs x, F (q.1 * q.2) := by
      simp only [F, Nat.cast_mul]
    _ = ∑ u ∈ Icc 1 (x * x),
        unorderedPairCoefficient x u * F u :=
      sum_unorderedFirstPairs_eq_pairCoefficient x F
    _ = unorderedGroupedTwist x χ := by
      unfold unorderedGroupedTwist
      apply Finset.sum_congr rfl
      intro u hu
      dsimp only [F]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hsupport : u * n ∈ tripleSupport x
      · rw [ite_eq_left hsupport, ite_eq_left hsupport]
      · rw [ite_eq_right hsupport, ite_eq_right hsupport, mul_zero]

theorem unorderedFactorMass_eq (x : ℕ) :
    unorderedFactorMass x =
      ∑ m ∈ tripleSupport x, (unorderedTripleMultiplicity x m : ℝ) := by
  unfold unorderedFactorMass
  simpa using sum_unorderedFactorTriples_real x (fun _ => 1)

theorem unorderedFactorCoprimeMass_eq (x d : ℕ) :
    unorderedFactorCoprimeMass x d =
      ∑ m ∈ tripleSupport x,
        if m.Coprime d then (unorderedTripleMultiplicity x m : ℝ) else 0 := by
  unfold unorderedFactorCoprimeMass
  simpa only [mul_ite, mul_one, mul_zero] using
    sum_unorderedFactorTriples_real x
      (fun m => if m.Coprime d then 1 else 0)

theorem unorderedFactorResidueMass_eq (x d : ℕ) :
    unorderedFactorResidueMass x d =
      ∑ m ∈ tripleSupport x,
        if m ≡ 2 [MOD d] then (unorderedTripleMultiplicity x m : ℝ) else 0 := by
  unfold unorderedFactorResidueMass
  simpa only [mul_ite, mul_one, mul_zero] using
    sum_unorderedFactorTriples_real x
      (fun m => if m ≡ 2 [MOD d] then 1 else 0)

theorem unorderedFactorTwist_eq {d : ℕ} (x : ℕ)
    (χ : DirichletCharacter ℂ d) :
    unorderedFactorTwist x χ =
      ∑ m ∈ tripleSupport x,
        (unorderedTripleMultiplicity x m : ℂ) * χ m := by
  unfold unorderedFactorTwist
  exact sum_unorderedFactorTriples_complex x (fun m => χ m)

private theorem two_coprime_of_odd {d : ℕ} (hd : Odd d) :
    (2 : ℕ).Coprime d := by
  exact Nat.Coprime.symm (Nat.coprime_two_right.mpr hd)

/-- Exact character-orthogonality expansion of the unordered progression
remainder, with the principal character removed. -/
theorem unorderedFactorRemainder_eq_character_average
    {x d : ℕ} (hd : 0 < d) (hdOdd : Odd d) :
    (unorderedFactorRemainder x d : ℂ) =
      Chen.nontrivialCharSum d (fun χ =>
        χ (2 : ZMod d)⁻¹ * unorderedFactorTwist x χ) /
          (Nat.totient d : ℂ) := by
  have htwo := two_coprime_of_odd hdOdd
  have hfilter := Chen.weighted_residueSum_eq_filter_coprime htwo
    (unorderedFactorTriples x) unorderedFactorArgument (fun _ => (1 : ℂ))
  have horth := Chen.weighted_mappedResidueSum_eq_principal_add_nontrivial
    hd htwo
    ((unorderedFactorTriples x).filter
      (fun q => (unorderedFactorArgument q).Coprime d))
    unorderedFactorArgument (fun _ => (1 : ℝ))
    (fun q hq => (Finset.mem_filter.mp hq).2)
  norm_num at hfilter horth
  have hchar (χ : DirichletCharacter ℂ d) :
      (∑ q ∈ (unorderedFactorTriples x).filter
          (fun q => (unorderedFactorArgument q).Coprime d),
          χ (unorderedFactorArgument q)) =
        unorderedFactorTwist x χ := by
    unfold unorderedFactorTwist
    simpa only [one_mul] using
      (Chen.weighted_characterSum_filter_coprime χ
        (unorderedFactorTriples x) unorderedFactorArgument
        (fun _ => (1 : ℂ)))
  simp_rw [hchar] at horth
  have hresidue :
      ((unorderedFactorResidueMass x d : ℝ) : ℂ) =
        ∑ q ∈ unorderedFactorTriples x,
          (((if 2 ≡ unorderedFactorArgument q [MOD d] then 1 else 0 : ℝ) : ℂ)) := by
    unfold unorderedFactorResidueMass
    push_cast
    apply Finset.sum_congr rfl
    intro q hq
    by_cases hmod : unorderedFactorArgument q ≡ 2 [MOD d]
    · rw [ite_eq_left hmod, ite_eq_left hmod.symm]
    · rw [ite_eq_right hmod, ite_eq_right (fun h => hmod h.symm)]
  have hcoprime :
      ((unorderedFactorCoprimeMass x d : ℝ) : ℂ) =
        (((unorderedFactorTriples x).filter
          (fun q => (unorderedFactorArgument q).Coprime d)).card : ℕ) := by
    have hreal : unorderedFactorCoprimeMass x d =
        (((unorderedFactorTriples x).filter
          (fun q => (unorderedFactorArgument q).Coprime d)).card : ℝ) := by
      unfold unorderedFactorCoprimeMass
      rw [← Finset.sum_filter]
      simp
    rw [hreal]
    push_cast
    rfl
  rw [unorderedFactorRemainder]
  push_cast
  rw [hresidue, hfilter, horth]
  rw [← hcoprime]
  ring

/-- Triangle-inequality consequence of character orthogonality. -/
theorem abs_unorderedFactorRemainder_le_character_mean
    {x d : ℕ} (hd : 0 < d) (hdOdd : Odd d) :
    |unorderedFactorRemainder x d| ≤
      (Nat.totient d : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ d,
          if χ = 1 then 0 else ‖unorderedFactorTwist x χ‖ := by
  have htot : (0 : ℝ) < Nat.totient d := by
    exact_mod_cast Nat.totient_pos.mpr hd
  have heq := unorderedFactorRemainder_eq_character_average
    (x := x) hd hdOdd
  rw [← Real.norm_eq_abs, ← Complex.norm_real, heq, norm_div,
    Complex.norm_natCast]
  calc
    ‖Chen.nontrivialCharSum d (fun χ =>
        χ (2 : ZMod d)⁻¹ * unorderedFactorTwist x χ)‖ /
          (Nat.totient d : ℝ) ≤
        (∑ χ : DirichletCharacter ℂ d,
          if χ = 1 then 0 else ‖unorderedFactorTwist x χ‖) /
            (Nat.totient d : ℝ) := by
      apply div_le_div_of_nonneg_right _ htot.le
      unfold Chen.nontrivialCharSum
      rw [dite_eq_right hd.ne']
      calc
        ‖∑ χ : DirichletCharacter ℂ d,
            if χ = 1 then 0
            else χ (2 : ZMod d)⁻¹ * unorderedFactorTwist x χ‖ ≤
            ∑ χ : DirichletCharacter ℂ d,
              ‖if χ = 1 then 0
                else χ (2 : ZMod d)⁻¹ * unorderedFactorTwist x χ‖ :=
          norm_sum_le _ _
        _ = ∑ χ : DirichletCharacter ℂ d,
            if χ = 1 then 0 else ‖unorderedFactorTwist x χ‖ := by
          apply Finset.sum_congr rfl
          intro χ hχ
          by_cases hone : χ = 1
          · simp [hone]
          · rw [ite_eq_right hone, ite_eq_right hone, norm_mul]
            have hunit : IsUnit ((2 : ZMod d)⁻¹) := by
              have htwoUnit : IsUnit (2 : ZMod d) :=
                (ZMod.isUnit_iff_coprime 2 d).2 (two_coprime_of_odd hdOdd)
              have htwoUnitInt : IsUnit ((2 : ℤ) : ZMod d) := by
                simpa using htwoUnit
              simpa only [Int.cast_ofNat] using ZMod.isUnit_inv htwoUnitInt
            have hnorm : ‖χ ((2 : ZMod d)⁻¹)‖ = 1 := by
              simpa only [IsUnit.unit_spec] using
                χ.unit_norm_eq_one hunit.unit
            rw [hnorm, one_mul]
    _ = (Nat.totient d : ℝ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ d,
          if χ = 1 then 0 else ‖unorderedFactorTwist x χ‖ := by ring

end Chen.DyadicInterval
