import Submission.VMVT.Padic.Elementary

noncomputable section

open scoped BigOperators ComplexConjugate

namespace Submission.VMVT.Padic


def residueAffineEmbedding (p h : ℕ) [Fact p.Prime] (ξ : ℤ) : ℤ ↪ ℤ where
  toFun y := (p ^ h : ℤ) * y + ξ
  inj' := by
    intro x y hxy
    apply mul_left_cancel₀ (show (p ^ h : ℤ) ≠ 0 by
      exact_mod_cast (pow_pos (Fact.out : p.Prime).pos h).ne')
    exact add_right_cancel hxy

def residueFilteredCoeff (p h : ℕ) [Fact p.Prime] (γ : Coeff) (ξ : ℤ) : Coeff :=
  γ.filter fun n => (n : ZMod (p ^ h)) = ξ

lemma residueAffineEmbedding_bijOn (p h : ℕ) [Fact p.Prime] (γ : Coeff) (ξ : ℤ) :
    Set.BijOn (residueAffineEmbedding p h ξ)
      ((residueAffineEmbedding p h ξ) ⁻¹' ↑(residueFilteredCoeff p h γ ξ).support)
      (residueFilteredCoeff p h γ ξ).support := by
  refine ⟨?_, (residueAffineEmbedding p h ξ).injective.injOn, ?_⟩
  · exact fun _ h => h
  · intro n hn
    have hcast : (n : ZMod (p ^ h)) = ξ := by
      have hn' := hn
      simp [residueFilteredCoeff] at hn'
      exact hn'.2
    have hdvd : (p ^ h : ℤ) ∣ ξ - n :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub n ξ (p ^ h)).mp hcast
    rcases hdvd with ⟨d, hd⟩
    refine ⟨-d, ?_, ?_⟩
    · change residueAffineEmbedding p h ξ (-d) ∈
        (residueFilteredCoeff p h γ ξ).support
      have heq : residueAffineEmbedding p h ξ (-d) = n := by
        change (p ^ h : ℤ) * (-d) + ξ = n
        calc
          (p ^ h : ℤ) * (-d) + ξ = ξ - (p ^ h : ℤ) * d := by ring
          _ = n := by linarith
      simpa [heq] using hn
    · change (p ^ h : ℤ) * (-d) + ξ = n
      calc
        (p ^ h : ℤ) * (-d) + ξ = ξ - (p ^ h : ℤ) * d := by ring
        _ = n := by linarith

def translatedCoeff (p h : ℕ) [Fact p.Prime] (γ : Coeff) (ξ : ℤ) : Coeff :=
  Finsupp.comapDomain (residueAffineEmbedding p h ξ)
    (residueFilteredCoeff p h γ ξ)
    (residueAffineEmbedding p h ξ).injective.injOn

lemma translatedCoeff_apply (p h : ℕ) [Fact p.Prime] (γ : Coeff) (ξ y : ℤ) :
    translatedCoeff p h γ ξ y = γ ((p ^ h : ℤ) * y + ξ) := by
  rw [translatedCoeff, Finsupp.comapDomain_apply, residueFilteredCoeff,
    Finsupp.filter_apply, if_pos]
  · rfl
  · rw [show residueAffineEmbedding p h ξ y = (p ^ h : ℤ) * y + ξ by rfl]
    push_cast
    rw [add_eq_right]
    rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]

lemma translatedCoeff_massSq (p h : ℕ) [Fact p.Prime] (γ : Coeff) (ξ : ℤ) :
    massSq (translatedCoeff p h γ ξ) = residueMassSq p h γ ξ := by
  have hsum := Finsupp.sum_comapDomain (residueAffineEmbedding p h ξ)
    (residueFilteredCoeff p h γ ξ) (fun (_ : ℤ) (z : ℂ) => ‖z‖ ^ 2)
    (residueAffineEmbedding_bijOn p h γ ξ)
  have hfiltered :
      (residueFilteredCoeff p h γ ξ).sum (fun _ z => ‖z‖ ^ 2) =
        ∑ n ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ h)) = ξ),
          ‖γ n‖ ^ 2 := by
    unfold residueFilteredCoeff Finsupp.sum
    apply Finset.sum_congr
    · ext n
      simp
    · intro n hn
      rw [Finsupp.filter_apply, if_pos]
      exact (Finset.mem_filter.mp hn).2
  change (translatedCoeff p h γ ξ).sum (fun _ z => ‖z‖ ^ 2) = _
  calc
    _ = (residueFilteredCoeff p h γ ξ).sum (fun _ z => ‖z‖ ^ 2) := by
      simpa [translatedCoeff, Function.comp_def] using hsum
    _ = _ := hfiltered


structure TranslatedCoeffSpec (p h : ℕ) [Fact p.Prime] (γ : Coeff) (ξ : ℤ) where
  coeff : Coeff
  apply_eq : ∀ y, coeff y = γ ((p ^ h : ℤ) * y + ξ)
  massSq_eq : massSq coeff = residueMassSq p h γ ξ

def translatedCoeff_spec (p h : ℕ) [Fact p.Prime] (γ : Coeff) (ξ : ℤ) :
    TranslatedCoeffSpec p h γ ξ where
  coeff := translatedCoeff p h γ ξ
  apply_eq := translatedCoeff_apply p h γ ξ
  massSq_eq := translatedCoeff_massSq p h γ ξ

theorem translatedCoeff_product (p h s : ℕ) [Fact p.Prime] (γ : Coeff) (ξ : ℤ)
    (x y : Fin s → ℤ) :
    (∏ i, translatedCoeff p h γ ξ (x i)) *
        (starRingEnd ℂ) (∏ i, translatedCoeff p h γ ξ (y i)) =
      (∏ i, γ ((p ^ h : ℤ) * x i + ξ)) *
        (starRingEnd ℂ) (∏ i, γ ((p ^ h : ℤ) * y i + ξ)) := by
  simp only [translatedCoeff_apply]

def phaseTwistedTranslatedCoeff (p B h k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (α : Fin k → ZMod (p ^ B)) : Coeff :=
  let b := translatedCoeff p h γ ξ
  Finsupp.onFinset b.support
    (fun y => b y * phaseChar p B k φ α ((p ^ h : ℤ) * y + ξ))
    (fun _y hy => Finsupp.mem_support_iff.mpr (mul_ne_zero_iff.mp hy).1)

lemma phaseTwistedTranslatedCoeff_apply (p B h k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ y : ℤ)
    (α : Fin k → ZMod (p ^ B)) :
    phaseTwistedTranslatedCoeff p B h k γ φ ξ α y =
      translatedCoeff p h γ ξ y *
        phaseChar p B k φ α ((p ^ h : ℤ) * y + ξ) := by
  simp [phaseTwistedTranslatedCoeff]

lemma norm_phaseChar (p B k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B)) (n : ℤ) :
    ‖phaseChar p B k φ α n‖ = 1 := by
  simp [phaseChar, ZMod.stdAddChar_apply, Circle.norm_coe]

lemma phaseChar_ne_zero (p B k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B)) (n : ℤ) :
    phaseChar p B k φ α n ≠ 0 := by
  simp [phaseChar, ZMod.stdAddChar_apply, Circle.coe_ne_zero]

def affineSystem (p h k : ℕ) (φ : Fin k → Polynomial ℤ) (ξ : ℤ) :
    Fin k → Polynomial ℤ :=
  fun j => (φ j).comp
    (Polynomial.C ξ + Polynomial.C (p ^ h : ℤ) * Polynomial.X)

lemma polyEvalMod_affineSystem (p B h k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ y : ℤ) (j : Fin k) :
    polyEvalMod (p ^ B) (affineSystem p h k φ ξ j) y =
      polyEvalMod (p ^ B) (φ j) ((p ^ h : ℤ) * y + ξ) := by
  simp [polyEvalMod, affineSystem, Polynomial.map_comp, Polynomial.eval_comp]
  ring_nf

lemma phaseChar_affineSystem (p B h k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (ξ y : ℤ)
    (α : Fin k → ZMod (p ^ B)) :
    phaseChar p B k (affineSystem p h k φ ξ) α y =
      phaseChar p B k φ α ((p ^ h : ℤ) * y + ξ) := by
  simp only [phaseChar, polyEvalMod_affineSystem]

lemma phaseTwistedTranslatedCoeff_support (p B h k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (α : Fin k → ZMod (p ^ B)) :
    (phaseTwistedTranslatedCoeff p B h k γ φ ξ α).support =
      (translatedCoeff p h γ ξ).support := by
  ext y
  simp [phaseTwistedTranslatedCoeff_apply, phaseChar_ne_zero]

def phaseTwistedSupportEquiv (p B h k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (α : Fin k → ZMod (p ^ B)) :
    (phaseTwistedTranslatedCoeff p B h k γ φ ξ α).support ≃
      (translatedCoeff p h γ ξ).support where
  toFun y := ⟨y.1, by
    rw [← phaseTwistedTranslatedCoeff_support p B h k γ φ ξ α]
    exact y.2⟩
  invFun y := ⟨y.1, by
    rw [phaseTwistedTranslatedCoeff_support p B h k γ φ ξ α]
    exact y.2⟩
  left_inv y := by ext; rfl
  right_inv y := by ext; rfl

@[simp] lemma phaseTwistedSupportEquiv_apply_val (p B h k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (α : Fin k → ZMod (p ^ B))
    (y : (phaseTwistedTranslatedCoeff p B h k γ φ ξ α).support) :
    (phaseTwistedSupportEquiv p B h k γ φ ξ α y).1 = y.1 := rfl

lemma phaseTwistedTranslatedCoeff_massSq (p B h k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (α : Fin k → ZMod (p ^ B)) :
    massSq (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) =
      residueMassSq p h γ ξ := by
  rw [massSq, phaseTwistedTranslatedCoeff_support]
  simp_rw [phaseTwistedTranslatedCoeff_apply, norm_mul, norm_phaseChar, mul_one]
  exact translatedCoeff_massSq p h γ ξ

lemma translatedCoeff_weighted_sum (p h : ℕ) [Fact p.Prime]
    (γ : Coeff) (ξ : ℤ) (F : ℤ → ℂ) :
    ∑ y ∈ (translatedCoeff p h γ ξ).support,
        translatedCoeff p h γ ξ y * F ((p ^ h : ℤ) * y + ξ) =
      ∑ n ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ h)) = ξ),
        γ n * F n := by
  have hsum := Finsupp.sum_comapDomain (residueAffineEmbedding p h ξ)
    (residueFilteredCoeff p h γ ξ) (fun n z => z * F n)
    (residueAffineEmbedding_bijOn p h γ ξ)
  have hfiltered :
      (residueFilteredCoeff p h γ ξ).sum (fun n z => z * F n) =
        ∑ n ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ h)) = ξ),
          γ n * F n := by
    unfold residueFilteredCoeff Finsupp.sum
    apply Finset.sum_congr
    · ext n
      simp
    · intro n hn
      rw [Finsupp.filter_apply, if_pos]
      exact (Finset.mem_filter.mp hn).2
  change (translatedCoeff p h γ ξ).sum
    (fun y z => z * F ((p ^ h : ℤ) * y + ξ)) = _
  calc
    _ = (residueFilteredCoeff p h γ ξ).sum (fun n z => z * F n) := by
      change (Finsupp.comapDomain (residueAffineEmbedding p h ξ)
          (residueFilteredCoeff p h γ ξ)
          (residueAffineEmbedding_bijOn p h γ ξ).injOn).sum
          ((fun n z => z * F n) ∘ residueAffineEmbedding p h ξ) = _
      exact hsum
    _ = _ := hfiltered

lemma phaseTwistedTranslatedCoeff_sum (p B h k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (α : Fin k → ZMod (p ^ B)) :
    ∑ y ∈ (phaseTwistedTranslatedCoeff p B h k γ φ ξ α).support,
        phaseTwistedTranslatedCoeff p B h k γ φ ξ α y =
      residueNumerator p B h k γ φ α ξ := by
  rw [phaseTwistedTranslatedCoeff_support]
  simp_rw [phaseTwistedTranslatedCoeff_apply]
  exact translatedCoeff_weighted_sum p h γ ξ (phaseChar p B k φ α)

lemma normalizedResidueSum_twisted_zero (p B Q h k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (α : Fin k → ZMod (p ^ B)) :
    normalizedResidueSum p Q 0 k
        (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ 0 0 =
      normalizedResidueSum p B h k γ φ α ξ := by
  rw [normalizedResidueSum, normalizedResidueSum, residueMassSq_zero,
    phaseTwistedTranslatedCoeff_massSq]
  split
  · rfl
  · refine congrArg (· / _) ?_
    rw [residueNumerator_zero]
    simpa [phaseChar] using
      phaseTwistedTranslatedCoeff_sum p B h k γ φ ξ α

lemma phaseTwistedTranslatedCoeff_product (p B h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (α : Fin k → ZMod (p ^ B))
    (x y : Fin s → (translatedCoeff p h γ ξ).support) :
    (∏ i, phaseTwistedTranslatedCoeff p B h k γ φ ξ α (x i).1) *
        conj (∏ i, phaseTwistedTranslatedCoeff p B h k γ φ ξ α (y i).1) =
      (∏ i, translatedCoeff p h γ ξ (x i).1) *
        conj (∏ i, translatedCoeff p h γ ξ (y i).1) *
          ZMod.stdAddChar
            (∑ j, α j * (modularFrequency p B s k
              (translatedCoeff p h γ ξ) (affineSystem p h k φ ξ) x y) j) := by
  simp_rw [phaseTwistedTranslatedCoeff_apply, ← phaseChar_affineSystem]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [prod_phaseChar p B s k (translatedCoeff p h γ ξ)
    (affineSystem p h k φ ξ) α x]
  rw [prod_phaseChar p B s k (translatedCoeff p h γ ξ)
    (affineSystem p h k φ ξ) α y]
  rw [map_mul]
  rw [show conj (ZMod.stdAddChar
      (∑ i, ∑ j, α j * polyEvalMod (p ^ B)
        (affineSystem p h k φ ξ j) (y i))) =
      ZMod.stdAddChar
        (-(∑ i, ∑ j, α j * polyEvalMod (p ^ B)
          (affineSystem p h k φ ξ j) (y i))) from
    (AddChar.map_neg_eq_conj
      (ZMod.stdAddChar : AddChar (ZMod (p ^ B)) ℂ) _).symm]
  have hchar :
      ZMod.stdAddChar
          (∑ i, ∑ j, α j * polyEvalMod (p ^ B)
            (affineSystem p h k φ ξ j) (x i)) *
        ZMod.stdAddChar
          (-(∑ i, ∑ j, α j * polyEvalMod (p ^ B)
            (affineSystem p h k φ ξ j) (y i))) =
      ZMod.stdAddChar
        (∑ j, α j * (modularFrequency p B s k
          (translatedCoeff p h γ ξ) (affineSystem p h k φ ξ) x y) j) := by
    rw [← ZMod.stdAddChar.map_add_eq_mul]
    congr 1
    rw [← tuplePhase_sub_eq p B s k (translatedCoeff p h γ ξ)
      (affineSystem p h k φ ξ) α x y]
    abel
  calc
    _ = ((∏ i, translatedCoeff p h γ ξ (x i).1) *
          conj (∏ i, translatedCoeff p h γ ξ (y i).1)) *
        (ZMod.stdAddChar
          (∑ i, ∑ j, α j * polyEvalMod (p ^ B)
            (affineSystem p h k φ ξ j) (x i)) *
        ZMod.stdAddChar
          (-(∑ i, ∑ j, α j * polyEvalMod (p ^ B)
            (affineSystem p h k φ ξ j) (y i)))) := by ring
    _ = _ := by rw [hchar]

set_option maxHeartbeats 4000000 in
lemma padicAverage_phaseTwisted_moment (p B Q h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (β : Fin k → ZMod (p ^ Q))
    (hm : residueMassSq p h γ ξ ≠ 0) :
    ((padicAverage p B k (fun α =>
        ‖normalizedResidueSum p Q 0 k
          (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β 0‖ ^
            (2 * s)) : ℝ) : ℂ) =
      (((residueMassSq p h γ ξ)⁻¹ ^ s : ℝ) : ℂ) *
        ∑ x : Fin s → (translatedCoeff p h γ ξ).support,
          ∑ y : Fin s → (translatedCoeff p h γ ξ).support,
            (∏ i, translatedCoeff p h γ ξ (x i).1) *
              conj (∏ i, translatedCoeff p h γ ξ (y i).1) *
              (if modularFrequency p B s k (translatedCoeff p h γ ξ)
                    (affineSystem p h k φ ξ) x y = 0 then 1 else 0) *
              ZMod.stdAddChar
                (∑ j, β j * (modularFrequency p Q s k
                  (translatedCoeff p h γ ξ) ψ x y) j) := by
  rw [ofReal_padicAverage]
  have hmoment : ∀ α : Fin k → ZMod (p ^ B),
      ((‖normalizedResidueSum p Q 0 k
        (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β 0‖ ^
          (2 * s) : ℝ) : ℂ) =
        ((((residueMassSq p h γ ξ)⁻¹ ^ s : ℝ) : ℂ) *
          ∑ x : Fin s → (translatedCoeff p h γ ξ).support,
            ∑ y : Fin s → (translatedCoeff p h γ ξ).support,
              (∏ i, phaseTwistedTranslatedCoeff p B h k γ φ ξ α (x i).1) *
                conj (∏ i, phaseTwistedTranslatedCoeff p B h k γ φ ξ α (y i).1) *
                ZMod.stdAddChar
                  (∑ j, β j * (modularFrequency p Q s k
                    (translatedCoeff p h γ ξ) ψ x y) j)) := by
    intro α
    have ht := normalizedResidueSum_zero_moment p Q s k
      (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β
      (by rw [phaseTwistedTranslatedCoeff_massSq]; exact hm)
    rw [phaseTwistedTranslatedCoeff_massSq] at ht
    refine ht.trans ?_
    congr 1
    let e := phaseTwistedSupportEquiv p B h k γ φ ξ α
    let E := Equiv.arrowCongr (Equiv.refl (Fin s)) e
    apply Fintype.sum_equiv E
    intro x
    apply Fintype.sum_equiv E
    intro y
    simp only [E, e, Equiv.arrowCongr_apply]
    rfl
  simp_rw [hmoment]
  rw [padicAverage_smul, padicAverage_sum]
  apply congrArg
  apply Finset.sum_congr rfl
  intro x hx
  rw [padicAverage_sum]
  apply Finset.sum_congr rfl
  intro y hy
  simp_rw [phaseTwistedTranslatedCoeff_product]
  let base : ℂ :=
    (∏ i, translatedCoeff p h γ ξ (x i).1) *
      conj (∏ i, translatedCoeff p h γ ξ (y i).1)
  let inner : ℂ := ZMod.stdAddChar
    (∑ j, β j * (modularFrequency p Q s k
      (translatedCoeff p h γ ξ) ψ x y) j)
  let frequency := modularFrequency p B s k (translatedCoeff p h γ ξ)
    (affineSystem p h k φ ξ) x y
  calc
    padicAverage p B k (fun α =>
        base * ZMod.stdAddChar (∑ j, α j * frequency j) * inner) =
      (base * inner) * padicAverage p B k (fun α =>
        ZMod.stdAddChar (∑ j, α j * frequency j)) := by
        rw [← padicAverage_smul]
        congr 1
        funext α
        ring
    _ = (base * inner) * (if frequency = 0 then 1 else 0) := by
      rw [padicAverage_phaseChar]
    _ = base * (if frequency = 0 then 1 else 0) * inner := by
      split <;> simp_all [base, inner, frequency]

def tupleCongruent (p B s k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) (x y : Fin s → ℤ) : Prop :=
  ∀ j, ∑ i, polyEvalMod (p ^ B) (φ j) (x i) =
    ∑ i, polyEvalMod (p ^ B) (φ j) (y i)

lemma modularFrequency_eq_zero_iff_tupleCongruent (p B s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    (x y : Fin s → γ.support) :
    modularFrequency p B s k γ φ x y = 0 ↔
      tupleCongruent p B s k φ (fun i => (x i).1) (fun i => (y i).1) := by
  constructor
  · intro h j
    have hj := congrFun h j
    simp only [modularFrequency, Pi.zero_apply] at hj
    exact sub_eq_zero.mp hj
  · intro h
    funext j
    simp only [modularFrequency, Pi.zero_apply]
    exact sub_eq_zero.mpr (h j)

lemma affine_modularFrequency_eq_zero_iff (p B h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (x y : Fin s → (translatedCoeff p h γ ξ).support) :
    modularFrequency p B s k (translatedCoeff p h γ ξ)
        (affineSystem p h k φ ξ) x y = 0 ↔
      tupleCongruent p B s k φ
        (fun i => (p ^ h : ℤ) * (x i).1 + ξ)
        (fun i => (p ^ h : ℤ) * (y i).1 + ξ) := by
  rw [modularFrequency_eq_zero_iff_tupleCongruent]
  simp only [tupleCongruent, polyEvalMod_affineSystem]

set_option maxHeartbeats 4000000 in
lemma padicAverage_phaseTwisted_moment_eq_zero
    (p B Q h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (β : Fin k → ZMod (p ^ Q))
    (hm : residueMassSq p h γ ξ ≠ 0)
    (himp : ∀ y z : Fin s → ℤ,
      tupleCongruent p B s k φ
          (fun i => (p ^ h : ℤ) * y i + ξ)
          (fun i => (p ^ h : ℤ) * z i + ξ) →
        tupleCongruent p Q s k ψ y z) :
    padicAverage p B k (fun α =>
        ‖normalizedResidueSum p Q 0 k
          (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β 0‖ ^
            (2 * s)) =
      padicAverage p B k (fun α =>
        ‖normalizedResidueSum p Q 0 k
          (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ 0 0‖ ^
            (2 * s)) := by
  apply Complex.ofReal_injective
  rw [padicAverage_phaseTwisted_moment p B Q h s k γ φ ψ ξ β hm]
  rw [padicAverage_phaseTwisted_moment p B Q h s k γ φ ψ ξ 0 hm]
  apply congrArg
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hfrequency : modularFrequency p B s k (translatedCoeff p h γ ξ)
      (affineSystem p h k φ ξ) x y = 0
  · have horiginal := (affine_modularFrequency_eq_zero_iff
      p B h s k γ φ ξ x y).mp hfrequency
    have hsystem : modularFrequency p Q s k (translatedCoeff p h γ ξ)
        ψ x y = 0 :=
      (modularFrequency_eq_zero_iff_tupleCongruent p Q s k
        (translatedCoeff p h γ ξ) ψ x y).2
        (himp (fun i => (x i).1) (fun i => (y i).1) horiginal)
    simp [hfrequency, hsystem]
  · simp [hfrequency]

lemma padicAverage_comm (p B Q k : ℕ) [Fact p.Prime] {𝕜 : Type*} [Field 𝕜]
    (F : (Fin k → ZMod (p ^ B)) → (Fin k → ZMod (p ^ Q)) → 𝕜) :
    padicAverage p B k (fun α => padicAverage p Q k (F α)) =
      padicAverage p Q k (fun β => padicAverage p B k (fun α => F α β)) := by
  unfold padicAverage
  simp_rw [Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β hβ
  apply Finset.sum_congr rfl
  intro α hα
  ring

lemma padicAverage_const (p B k : ℕ) [Fact p.Prime] {𝕜 : Type*}
    [Field 𝕜] [CharZero 𝕜] (c : 𝕜) :
    padicAverage p B k (fun _ => c) = c := by
  unfold padicAverage
  rw [Finset.sum_const]
  simp only [nsmul_eq_mul, Finset.card_univ]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def padicMonomialSystem (k : ℕ) : Fin k → Polynomial ℤ :=
  fun j => Polynomial.X ^ (j.1 + 1)

lemma padicMonomialSystem_spaced (p c k : ℕ) [Fact p.Prime] :
    SpacedSystem p c k (padicMonomialSystem k) := by
  intro j
  simp [padicMonomialSystem, Polynomial.map_pow]

def powerSumDiff (d s : ℕ) (y z : Fin s → ℤ) : ℤ :=
  (∑ i, y i ^ d) - ∑ i, z i ^ d

lemma polyEvalMod_padicMonomialSystem (p B k : ℕ) [Fact p.Prime]
    (j : Fin k) (n : ℤ) :
    polyEvalMod (p ^ B) (padicMonomialSystem k j) n =
      (n : ZMod (p ^ B)) ^ (j.1 + 1) := by
  simp [polyEvalMod, padicMonomialSystem, Polynomial.map_pow]

lemma affine_powerSumDiff (p h d s : ℕ) (ξ : ℤ) (y z : Fin s → ℤ) :
    powerSumDiff d s (fun i => (p ^ h : ℤ) * y i + ξ)
        (fun i => (p ^ h : ℤ) * z i + ξ) =
      ∑ m ∈ Finset.range (d + 1),
        ((p ^ h : ℤ) ^ m * ξ ^ (d - m) * (d.choose m : ℤ)) *
          powerSumDiff m s y z := by
  simp only [powerSumDiff, add_pow]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (d + 1))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (d + 1))]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  let C : ℤ := (p ^ h : ℤ) ^ m * ξ ^ (d - m) * (d.choose m : ℤ)
  have hy : (∑ i, ((p ^ h : ℤ) * y i) ^ m * ξ ^ (d - m) *
      (d.choose m : ℤ)) = C * ∑ i, y i ^ m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [C, mul_pow]
    ring
  have hz : (∑ i, ((p ^ h : ℤ) * z i) ^ m * ξ ^ (d - m) *
      (d.choose m : ℤ)) = C * ∑ i, z i ^ m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [C, mul_pow]
    ring
  rw [hy, hz]
  simp only [C]
  ring

lemma int_pow_sub_dvd_of_pow_mul_dvd (p B e : ℕ) (hp : 0 < p) {D : ℤ}
    (hdiv : (p ^ B : ℤ) ∣ (p ^ e : ℤ) * D) :
    (p ^ (B - e) : ℤ) ∣ D := by
  by_cases he : e ≤ B
  · rcases hdiv with ⟨q, hq⟩
    have hpow : (p ^ B : ℤ) = (p ^ e : ℤ) * (p ^ (B - e) : ℤ) := by
      rw [← pow_add, Nat.add_sub_of_le he]
    rw [hpow] at hq
    refine ⟨q, ?_⟩
    apply mul_left_cancel₀ (show (p ^ e : ℤ) ≠ 0 by
      exact_mod_cast (pow_pos hp e).ne')
    simpa [mul_assoc] using hq
  · have hzero : B - e = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge he)
    simp [hzero]

lemma int_pow_dvd_pow_mul_of_sub_dvd (p B e : ℕ) {D : ℤ}
    (hdiv : (p ^ (B - e) : ℤ) ∣ D) :
    (p ^ B : ℤ) ∣ (p ^ e : ℤ) * D := by
  by_cases he : e ≤ B
  · rcases hdiv with ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le he]
  · have hBe : B ≤ e := Nat.le_of_not_ge he
    exact dvd_mul_of_dvd_left (by exact_mod_cast pow_dvd_pow p hBe) D

lemma tupleCongruent_padicMonomial_iff (p B s k : ℕ) [Fact p.Prime]
    (y z : Fin s → ℤ) :
    tupleCongruent p B s k (padicMonomialSystem k) y z ↔
      ∀ j : Fin k, (p ^ B : ℤ) ∣ powerSumDiff (j.1 + 1) s y z := by
  simp only [tupleCongruent, polyEvalMod_padicMonomialSystem]
  constructor
  · intro h j
    unfold powerSumDiff
    change ((p ^ B : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub
      (∑ i, z i ^ (j.1 + 1)) (∑ i, y i ^ (j.1 + 1))]
    push_cast
    exact (h j).symm
  · intro h j
    have hj := h j
    unfold powerSumDiff at hj
    change ((p ^ B : ℕ) : ℤ) ∣ _ at hj
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub
      (∑ i, z i ^ (j.1 + 1)) (∑ i, y i ^ (j.1 + 1))] at hj
    push_cast at hj
    exact hj.symm

lemma affine_padicMonomial_powerSumDiff_dvd (p B h s k d : ℕ) [Fact p.Prime]
    (ξ : ℤ) (y z : Fin s → ℤ) (hd : 1 ≤ d) (hdk : d ≤ k)
    (hcongr : tupleCongruent p B s k (padicMonomialSystem k)
      (fun i => (p ^ h : ℤ) * y i + ξ)
      (fun i => (p ^ h : ℤ) * z i + ξ)) :
    (p ^ (B - d * h) : ℤ) ∣ powerSumDiff d s y z := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      let j : Fin k := ⟨d - 1, by omega⟩
      have hjdegree : j.1 + 1 = d := by
        simp only [j]
        omega
      have htotal : (p ^ B : ℤ) ∣
          powerSumDiff d s (fun i => (p ^ h : ℤ) * y i + ξ)
            (fun i => (p ^ h : ℤ) * z i + ξ) := by
        have := (tupleCongruent_padicMonomial_iff p B s k _ _).mp hcongr j
        simpa only [hjdegree] using this
      rw [affine_powerSumDiff] at htotal
      have hlower : (p ^ B : ℤ) ∣
          ∑ m ∈ Finset.range d,
            ((p ^ h : ℤ) ^ m * ξ ^ (d - m) * (d.choose m : ℤ)) *
              powerSumDiff m s y z := by
        apply Finset.dvd_sum
        intro m hm
        simp only [Finset.mem_range] at hm
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp [powerSumDiff]
        · have hmdiv : (p ^ (B - m * h) : ℤ) ∣ powerSumDiff m s y z :=
            ih m hm hmpos (by omega)
          have hpdiv : (p ^ B : ℤ) ∣
              (p ^ (m * h) : ℤ) * powerSumDiff m s y z :=
            int_pow_dvd_pow_mul_of_sub_dvd p B (m * h) hmdiv
          have hpow : (p ^ h : ℤ) ^ m = (p ^ (m * h) : ℤ) := by
            simp only [pow_mul, Nat.mul_comm]
          rw [hpow]
          ring_nf
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            dvd_mul_of_dvd_left hpdiv (ξ ^ (d - m) * (d.choose m : ℤ))
      rw [Finset.sum_range_succ] at htotal
      have hlast : (p ^ B : ℤ) ∣
          ((p ^ h : ℤ) ^ d * ξ ^ (d - d) * (d.choose d : ℤ)) *
            powerSumDiff d s y z := by
        simpa using dvd_sub htotal hlower
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at hlast
      have hpow : (p ^ h : ℤ) ^ d = (p ^ (d * h) : ℤ) := by
        simp only [pow_mul, Nat.mul_comm]
      rw [hpow] at hlast
      exact int_pow_sub_dvd_of_pow_mul_dvd p B (d * h)
        (Fact.out : p.Prime).pos hlast

lemma padicMonomial_tupleCongruent_dilate (p B h s k : ℕ) [Fact p.Prime]
    (ξ : ℤ) (y z : Fin s → ℤ)
    (hcongr : tupleCongruent p B s k (padicMonomialSystem k)
      (fun i => (p ^ h : ℤ) * y i + ξ)
      (fun i => (p ^ h : ℤ) * z i + ξ)) :
    tupleCongruent p (B - k * h) s k (padicMonomialSystem k) y z := by
  rw [tupleCongruent_padicMonomial_iff]
  intro j
  let d := j.1 + 1
  have hd : 1 ≤ d := by simp [d]
  have hdk : d ≤ k := by simp only [d]; omega
  have hstrong := affine_padicMonomial_powerSumDiff_dvd p B h s k d ξ y z
    hd hdk hcongr
  have hexponent : B - k * h ≤ B - d * h :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right h hdk) B
  exact dvd_trans (by exact_mod_cast pow_dvd_pow p hexponent) hstrong

def localFiberMean (p B h s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (ξ : ZMod (p ^ h)) : ℝ :=
  padicAverage p B k fun α =>
    ‖normalizedResidueSum p B h k γ φ α ξ‖ ^ (2 * s)

lemma localFiberMean_eq_doubledAverage (p B Q h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ ψ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (himp : ∀ y z : Fin s → ℤ,
      tupleCongruent p B s k φ
          (fun i => (p ^ h : ℤ) * y i + ξ)
          (fun i => (p ^ h : ℤ) * z i + ξ) →
        tupleCongruent p Q s k ψ y z) :
    localFiberMean p B h s k γ φ ξ =
      padicAverage p B k (fun α =>
        U p Q s k (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ) := by
  by_cases hm : residueMassSq p h γ ξ = 0
  · simp only [localFiberMean, U, normalizedResidueSum, residueMassSq_zero,
      phaseTwistedTranslatedCoeff_massSq, hm, if_pos]
    simp_rw [padicAverage_const]
  · rw [localFiberMean]
    calc
      padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B h k γ φ α ξ‖ ^ (2 * s)) =
        padicAverage p B k (fun α =>
          ‖normalizedResidueSum p Q 0 k
            (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ 0 0‖ ^
              (2 * s)) := by
          congr 1
          funext α
          rw [normalizedResidueSum_twisted_zero]
      _ = padicAverage p Q k (fun β =>
          padicAverage p B k (fun α =>
            ‖normalizedResidueSum p Q 0 k
              (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β 0‖ ^
                (2 * s))) := by
          simp_rw [padicAverage_phaseTwisted_moment_eq_zero
            p B Q h s k γ φ ψ ξ _ hm himp]
          rw [padicAverage_const]
      _ = padicAverage p B k (fun α =>
          padicAverage p Q k (fun β =>
            ‖normalizedResidueSum p Q 0 k
              (phaseTwistedTranslatedCoeff p B h k γ φ ξ α) ψ β 0‖ ^
                (2 * s))) := by
          rw [padicAverage_comm]
      _ = _ := by rfl

structure DilationSpec (p B c h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ) where
  system : Fin k → Polynomial ℤ
  spaced : SpacedSystem p (c + h) k system
  congruence_imp : ∀ y z : Fin s → ℤ,
    tupleCongruent p B s k φ
        (fun i => (p ^ h : ℤ) * y i + ξ)
        (fun i => (p ^ h : ℤ) * z i + ξ) →
      tupleCongruent p (B - k * h) s k system y z
  twistedCoeff : (Fin k → ZMod (p ^ B)) → Coeff
  twistedCoeff_massSq : ∀ α,
    massSq (twistedCoeff α) = residueMassSq p h γ ξ
  localMean_eq :
    localFiberMean p B h s k γ φ ξ =
      padicAverage p B k (fun α =>
        U p (B - k * h) s k (twistedCoeff α) system)

def dilationSpecOfSystem (p B c h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (ξ : ℤ)
    (system : Fin k → Polynomial ℤ)
    (hspaced : SpacedSystem p (c + h) k system)
    (himp : ∀ y z : Fin s → ℤ,
      tupleCongruent p B s k φ
          (fun i => (p ^ h : ℤ) * y i + ξ)
          (fun i => (p ^ h : ℤ) * z i + ξ) →
        tupleCongruent p (B - k * h) s k system y z) :
    DilationSpec p B c h s k γ φ ξ where
  system := system
  spaced := hspaced
  congruence_imp := himp
  twistedCoeff := phaseTwistedTranslatedCoeff p B h k γ φ ξ
  twistedCoeff_massSq := phaseTwistedTranslatedCoeff_massSq p B h k γ φ ξ
  localMean_eq := localFiberMean_eq_doubledAverage
    p B (B - k * h) h s k γ φ system ξ himp

def monomialDilationSpec (p B c h s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (ξ : ℤ) :
    DilationSpec p B c h s k γ (padicMonomialSystem k) ξ :=
  dilationSpecOfSystem p B c h s k γ (padicMonomialSystem k) ξ
    (padicMonomialSystem k) (padicMonomialSystem_spaced p (c + h) k)
    (padicMonomial_tupleCongruent_dilate p B h s k ξ)

theorem rawConcentrationRatio_le (p B H s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) (hγ : γ ≠ 0) :
    rawConcentrationRatio p B H s k γ φ ≤ s := by
  unfold rawConcentrationRatio
  split
  · exact Nat.cast_nonneg s
  · rename_i hguard
    push Not at hguard
    rcases hguard with ⟨hH, hUres⟩
    have hM := massSq_pos_of_ne_zero γ hγ
    have hUresPos : 0 < Ures p B H s k γ φ :=
      lt_of_le_of_ne (Ures_nonneg p B H s k γ φ) (Ne.symm hUres)
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hq : (1 : ℝ) < (p : ℝ) ^ H := one_lt_pow₀ hp hH
    have hlogq : 0 < Real.log ((p : ℝ) ^ H) := Real.log_pos hq
    by_cases hU : U p B s k γ φ = 0
    · simp [hU]
    have hUPos : 0 < U p B s k γ φ :=
      lt_of_le_of_ne (U_nonneg p B s k γ φ) (Ne.symm hU)
    have hquotPos : 0 < U p B s k γ φ / Ures p B H s k γ φ :=
      div_pos hUPos hUresPos
    have hquot : U p B s k γ φ / Ures p B H s k γ φ ≤
        ((p : ℝ) ^ H) ^ s := by
      rw [div_le_iff₀ hUresPos]
      simpa [← pow_mul, Nat.mul_comm] using
        U_le_pow_mul_Ures p B H s k γ φ hM
    have hlog := Real.log_le_log hquotPos hquot
    rw [Real.log_pow] at hlog
    rw [div_le_iff₀ hlogq]
    simpa [mul_comm] using hlog

private def singletonCoeff : Coeff :=
  Finsupp.single 0 1

private def pureMonomialSystem (k : ℕ) : Fin k → Polynomial ℤ :=
  fun j => Polynomial.X ^ (j.1 + 1)

private theorem singletonCoeff_massSq : massSq singletonCoeff = 1 := by
  simp [massSq, singletonCoeff]

private theorem pureMonomialSystem_spaced (p c k : ℕ) [Fact p.Prime] :
    SpacedSystem p c k (pureMonomialSystem k) := by
  intro j
  simp [pureMonomialSystem, Polynomial.map_pow]

private theorem residueMassSq_singleton (p h : ℕ) [Fact p.Prime]
    (ξ : ZMod (p ^ h)) :
    residueMassSq p h singletonCoeff ξ = if ξ = 0 then 1 else 0 := by
  classical
  rw [residueMassSq, show singletonCoeff.support = {0} by simp [singletonCoeff]]
  rw [Finset.filter_singleton]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [singletonCoeff]
  · simp [singletonCoeff, hξ, eq_comm]

private theorem residueNumerator_singleton (p B h k : ℕ) [Fact p.Prime]
    (α : Fin k → ZMod (p ^ B)) (ξ : ZMod (p ^ h)) :
    residueNumerator p B h k singletonCoeff (pureMonomialSystem k) α ξ =
      if ξ = 0 then 1 else 0 := by
  classical
  rw [residueNumerator, show singletonCoeff.support = {0} by simp [singletonCoeff]]
  rw [Finset.filter_singleton]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [singletonCoeff, phaseChar, polyEvalMod, pureMonomialSystem]
  · simp [singletonCoeff, phaseChar, polyEvalMod, pureMonomialSystem, hξ, eq_comm]

private theorem normalizedResidueSum_singleton (p B h k : ℕ) [Fact p.Prime]
    (α : Fin k → ZMod (p ^ B)) (ξ : ZMod (p ^ h)) :
    normalizedResidueSum p B h k singletonCoeff (pureMonomialSystem k) α ξ =
      if ξ = 0 then 1 else 0 := by
  rw [normalizedResidueSum, residueMassSq_singleton, residueNumerator_singleton]
  by_cases hξ : ξ = 0 <;> simp [hξ]

private theorem U_singleton (p B s k : ℕ) [Fact p.Prime] :
    U p B s k singletonCoeff (pureMonomialSystem k) = 1 := by
  have hnormalized (α : Fin k → ZMod (p ^ B)) :
      normalizedResidueSum p B 0 k singletonCoeff (pureMonomialSystem k) α 0 = 1 := by
    rw [normalizedResidueSum_singleton, if_pos rfl]
  have hp : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp [U, padicAverage, hnormalized, hp]

private theorem Ures_singleton (p B H s k : ℕ) [Fact p.Prime] :
    Ures p B H s k singletonCoeff (pureMonomialSystem k) = 1 := by
  classical
  rw [Ures, if_neg (by simp [singletonCoeff_massSq])]
  rw [singletonCoeff_massSq]
  simp_rw [residueMassSq_singleton, normalizedResidueSum_singleton]
  simp [padicAverage]

theorem zero_mem_rawWorstRatioSet (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ)
    (hk : 0 < k) (hkp : k < p) :
    0 ∈ worstRatioSet p B H s k τ := by
  let datum : ConcentrationDatum p B H s k τ :=
    { spacingDepth := Nat.ceil (τ * B)
      coeff := singletonCoeff
      system := pureMonomialSystem k
      admissible :=
        { degree_pos := hk
          degree_lt_prime := hkp
          spaced := pureMonomialSystem_spaced p _ k
          coeff_ne_zero := by simp [singletonCoeff] }
      spacing := le_rfl
      restrictedMean_pos := by rw [Ures_singleton]; norm_num }
  refine ⟨datum, ?_⟩
  simp [rawConcentrationRatio, datum, U_singleton, Ures_singleton]

theorem worstRatioSet_nonempty (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ)
    (hk : 0 < k) (hkp : k < p) :
    (worstRatioSet p B H s k τ).Nonempty :=
  ⟨0, zero_mem_rawWorstRatioSet p B H s k τ hk hkp⟩

theorem worstRatioSet_bddAbove (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ) :
    BddAbove (worstRatioSet p B H s k τ) := by
  refine ⟨s, ?_⟩
  intro r hr
  rcases hr with ⟨datum, rfl⟩
  exact rawConcentrationRatio_le p B H s k datum.coeff datum.system
    datum.admissible.coeff_ne_zero

theorem worstRatio_nonneg (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ)
    (hk : 0 < k) (hkp : k < p) :
    0 ≤ worstRatio p B H s k τ := by
  apply le_csSup (worstRatioSet_bddAbove p B H s k τ)
  exact zero_mem_rawWorstRatioSet p B H s k τ hk hkp

theorem worstRatio_le (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ)
    (hk : 0 < k) (hkp : k < p) :
    worstRatio p B H s k τ ≤ s := by
  apply csSup_le (worstRatioSet_nonempty p B H s k τ hk hkp)
  intro r hr
  rcases hr with ⟨datum, rfl⟩
  exact rawConcentrationRatio_le p B H s k datum.coeff datum.system
    datum.admissible.coeff_ne_zero

theorem worstRatio_mem_Icc (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ)
    (hk : 0 < k) (hkp : k < p) :
    worstRatio p B H s k τ ∈ Set.Icc (0 : ℝ) (s : ℝ) :=
  ⟨worstRatio_nonneg p B H s k τ hk hkp,
    worstRatio_le p B H s k τ hk hkp⟩

theorem rawConcentrationRatio_le_worstRatio
    (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ)
    (datum : ConcentrationDatum p B H s k τ) :
    rawConcentrationRatio p B H s k datum.coeff datum.system ≤
      worstRatio p B H s k τ := by
  apply le_csSup (worstRatioSet_bddAbove p B H s k τ)
  exact ⟨datum, rfl⟩

theorem rpow_mul_Ures_lt_U_of_lt_rawConcentrationRatio
    (p B H s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (q : ℝ) (hH : 0 < H)
    (hUres : 0 < Ures p B H s k γ φ) (hq : 0 ≤ q)
    (hratio : q < rawConcentrationRatio p B H s k γ φ) :
    ((p : ℝ) ^ H) ^ q * Ures p B H s k γ φ < U p B s k γ φ := by
  have hguard : ¬(H = 0 ∨ Ures p B H s k γ φ = 0) := by
    intro h
    rcases h with h | h
    · exact hH.ne' h
    · exact hUres.ne' h
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbase : 0 < (p : ℝ) ^ H := pow_pos hp0 H
  have hlogbase : 0 < Real.log ((p : ℝ) ^ H) :=
    Real.log_pos (one_lt_pow₀ hp hH.ne')
  rw [rawConcentrationRatio, if_neg hguard] at hratio
  have hU : 0 < U p B s k γ φ := by
    apply lt_of_le_of_ne (U_nonneg p B s k γ φ)
    intro hzero
    have hUzero : U p B s k γ φ = 0 := hzero.symm
    rw [hUzero, zero_div, Real.log_zero, zero_div] at hratio
    exact (not_lt_of_ge hq) hratio
  have hquot : 0 < U p B s k γ φ / Ures p B H s k γ φ :=
    div_pos hU hUres
  apply (lt_div_iff₀ hUres).mp
  apply (Real.rpow_lt_iff_lt_log hbase hquot).2
  exact (lt_div_iff₀ hlogbase).mp hratio

theorem U_lt_rpow_mul_Ures_of_rawConcentrationRatio_lt
    (p B H s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (q : ℝ) (hH : 0 < H)
    (hUres : 0 < Ures p B H s k γ φ)
    (hratio : rawConcentrationRatio p B H s k γ φ < q) :
    U p B s k γ φ < ((p : ℝ) ^ H) ^ q * Ures p B H s k γ φ := by
  have hguard : ¬(H = 0 ∨ Ures p B H s k γ φ = 0) := by
    intro h
    rcases h with h | h
    · exact hH.ne' h
    · exact hUres.ne' h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbase : 0 < (p : ℝ) ^ H := pow_pos hp0 H
  by_cases hUzero : U p B s k γ φ = 0
  · rw [hUzero]
    exact mul_pos (Real.rpow_pos_of_pos hbase q) hUres
  have hU : 0 < U p B s k γ φ :=
    lt_of_le_of_ne (U_nonneg p B s k γ φ) (Ne.symm hUzero)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogbase : 0 < Real.log ((p : ℝ) ^ H) :=
    Real.log_pos (one_lt_pow₀ hp hH.ne')
  have hquot : 0 < U p B s k γ φ / Ures p B H s k γ φ :=
    div_pos hU hUres
  rw [rawConcentrationRatio, if_neg hguard] at hratio
  apply (div_lt_iff₀ hUres).mp
  apply (Real.lt_rpow_iff_log_lt hquot hbase).2
  exact (div_lt_iff₀ hlogbase).mp hratio

theorem lambdaStar_nonneg {p k : ℕ} [Fact p.Prime] (s θ : ℕ) (τ : ℝ)
    (hk : 0 < k) (hkp : k < p) :
    0 ≤ lambdaStar (p := p) (k := k) s θ τ := by
  let u : ℕ → ℝ := fun B => worstRatio p B (Nat.ceil (B / (θ : ℝ))) s k τ
  have hu_nonneg : ∀ B, 0 ≤ u B := fun B =>
    worstRatio_nonneg p B _ s k τ hk hkp
  have hu_bdd : Filter.atTop.IsBoundedUnder (· ≤ ·) u :=
    Filter.isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall fun B =>
      worstRatio_le p B _ s k τ hk hkp)
  have hconst_cob : Filter.atTop.IsCoboundedUnder (· ≤ ·) (fun _ : ℕ => (0 : ℝ)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ => le_rfl
  have h := Filter.limsup_le_limsup
    (Filter.Eventually.of_forall hu_nonneg) hconst_cob hu_bdd
  simpa [lambdaStar, u, Filter.limsup_const] using h

theorem lambdaStar_le {p k : ℕ} [Fact p.Prime] (s θ : ℕ) (τ : ℝ)
    (hk : 0 < k) (hkp : k < p) :
    lambdaStar (p := p) (k := k) s θ τ ≤ s := by
  apply Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun B =>
      worstRatio_nonneg p B (Nat.ceil (B / (θ : ℝ))) s k τ hk hkp)
  exact Filter.Eventually.of_forall fun B =>
    worstRatio_le p B (Nat.ceil (B / (θ : ℝ))) s k τ hk hkp

theorem eventually_worstRatio_lt_lambdaStar_add
    {p k : ℕ} [Fact p.Prime] (s θ : ℕ) (τ ε : ℝ)
    (hk : 0 < k) (hkp : k < p) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in Filter.atTop,
      worstRatio p B (Nat.ceil (B / (θ : ℝ))) s k τ <
        lambdaStar (p := p) (k := k) s θ τ + ε := by
  apply Filter.eventually_lt_add_pos_of_limsup_le
    (Filter.isBoundedUnder_of_eventually_le
      (Filter.Eventually.of_forall fun B =>
        worstRatio_le p B (Nat.ceil (B / (θ : ℝ))) s k τ hk hkp))
    le_rfl hε

theorem exists_large_worstRatio_gt_lambdaStar_sub
    {p k : ℕ} [Fact p.Prime] (s θ : ℕ) (τ ε : ℝ)
    (hk : 0 < k) (hkp : k < p) (hε : 0 < ε) (threshold : ℕ) :
    ∃ B ≥ threshold,
      lambdaStar (p := p) (k := k) s θ τ - ε <
        worstRatio p B (Nat.ceil (B / (θ : ℝ))) s k τ := by
  let u : ℕ → ℝ := fun B => worstRatio p B (Nat.ceil (B / (θ : ℝ))) s k τ
  have hu_cob : Filter.atTop.IsCoboundedUnder (· ≤ ·) u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun B =>
      worstRatio_nonneg p B (Nat.ceil (B / (θ : ℝ))) s k τ hk hkp
  have hlt : lambdaStar (p := p) (k := k) s θ τ - ε <
      Filter.limsup u Filter.atTop := by
    simpa [lambdaStar, u] using
      sub_lt_self (lambdaStar (p := p) (k := k) s θ τ) hε
  have hfrequent : ∃ᶠ B : ℕ in Filter.atTop,
      lambdaStar (p := p) (k := k) s θ τ - ε < u B :=
    Filter.frequently_lt_of_lt_limsup hu_cob hlt
  rw [Filter.frequently_atTop] at hfrequent
  simpa [u] using hfrequent threshold

theorem exists_large_concentrationDatum
    {p k : ℕ} [Fact p.Prime] (s θ : ℕ) (τ ε : ℝ)
    (hk : 0 < k) (hkp : k < p) (hε : 0 < ε) (threshold : ℕ) :
    ∃ (B : ℕ) (datum : ConcentrationDatum p B
        (Nat.ceil (B / (θ : ℝ))) s k τ),
      threshold ≤ B ∧
      lambdaStar (p := p) (k := k) s θ τ - ε <
        rawConcentrationRatio p B (Nat.ceil (B / (θ : ℝ))) s k
          datum.coeff datum.system := by
  obtain ⟨B, hB, hratio⟩ :=
    exists_large_worstRatio_gt_lambdaStar_sub s θ τ ε hk hkp hε threshold
  obtain ⟨ratio, hratio_mem, hratio_lt⟩ := exists_lt_of_lt_csSup
    (worstRatioSet_nonempty p B (Nat.ceil (B / (θ : ℝ))) s k τ hk hkp) hratio
  rcases hratio_mem with ⟨datum, rfl⟩
  exact ⟨B, datum, hB, hratio_lt⟩

theorem lambda_nonneg {p k : ℕ} [Fact p.Prime] (s θ : ℕ)
    (hk : 0 < k) (hkp : k < p) :
    0 ≤ lambda (p := p) (k := k) s θ := by
  let u : ℕ → ℝ := fun n =>
    lambdaStar (p := p) (k := k) s θ (1 / (n + 1 : ℝ))
  have hu_nonneg : ∀ n, 0 ≤ u n := fun n => lambdaStar_nonneg s θ _ hk hkp
  have hu_bdd : Filter.atTop.IsBoundedUnder (· ≤ ·) u :=
    Filter.isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall fun n =>
      lambdaStar_le s θ (1 / (n + 1 : ℝ)) hk hkp)
  have hconst_cob : Filter.atTop.IsCoboundedUnder (· ≤ ·) (fun _ : ℕ => (0 : ℝ)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ => le_rfl
  have h := Filter.limsup_le_limsup
    (Filter.Eventually.of_forall hu_nonneg) hconst_cob hu_bdd
  simpa [lambda, u, Filter.limsup_const] using h

theorem lambda_le {p k : ℕ} [Fact p.Prime] (s θ : ℕ)
    (hk : 0 < k) (hkp : k < p) :
    lambda (p := p) (k := k) s θ ≤ s := by
  apply Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop fun (n : ℕ) =>
      lambdaStar_nonneg s θ (1 / (n + 1 : ℝ)) hk hkp)
  exact Filter.Eventually.of_forall fun (n : ℕ) =>
    lambdaStar_le s θ (1 / (n + 1 : ℝ)) hk hkp

end Submission.VMVT.Padic
