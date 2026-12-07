import Submission.PeriodEnergy

namespace Submission.PeriodOrbit

open NumberField
open scoped ZMod
open AddChar ZMod

noncomputable def algebraicPeriod
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (S : Finset (ZMod p)) : K :=
  ∑ r ∈ S, Cassels.algebraicPhaseChar (K := K) p m r

lemma embedding_algebraicPhaseChar
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (ι : K →+* ℂ) (r : ZMod p) :
    ι (Cassels.algebraicPhaseChar (K := K) p m r) =
      AddChar.zmodChar p (Cassels.phaseRoot_isPrimitive p m ι).pow_eq_one r := by
  rw [Cassels.algebraicPhaseChar, AddChar.zmodChar_apply,
    AddChar.zmodChar_apply, map_pow]
  rfl

lemma dilate_card_eq
    {p : ℕ} [NeZero p] [Fact p.Prime]
    (q : ZMod p) (hq : q ≠ 0) (S : Finset (ZMod p)) :
    (PeriodEnergy.dilate q S).card = S.card := by
  rw [PeriodEnergy.dilate, Finset.card_image_iff]
  intro r _ s _ hrs
  exact mul_left_cancel₀ hq hrs

lemma dilate_negationStable
    {p : ℕ} [NeZero p] [Fact p.Prime]
    (q : ZMod p) (S : Finset (ZMod p))
    (hneg : PeriodEnergy.NegationStable S) :
    PeriodEnergy.NegationStable (PeriodEnergy.dilate q S) := by
  intro r
  constructor
  · intro hr
    obtain ⟨s, hs, hsr⟩ := Finset.mem_image.mp hr
    apply Finset.mem_image.mpr
    refine ⟨-s, (hneg s).mpr hs, ?_⟩
    have := congrArg Neg.neg hsr
    simpa only [neg_neg, mul_neg] using this
  · intro hr
    obtain ⟨s, hs, hsr⟩ := Finset.mem_image.mp hr
    apply Finset.mem_image.mpr
    refine ⟨-s, (hneg s).mpr hs, ?_⟩
    have := congrArg Neg.neg hsr
    simpa only [neg_neg, mul_neg] using this

lemma sum_squarefreeWeight_eq_algebraicPeriod_dilate
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (S : Finset (ZMod p)) :
    (∑ r ∈ S, Cassels.squarefreeWeight (K := K) p m r) =
      algebraicPeriod (K := K) p m
        (PeriodEnergy.dilate (Cassels.excludedPhase p m) S) := by
  classical
  rw [algebraicPeriod, PeriodEnergy.dilate, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Cassels.squarefreeWeight]
    congr 1
    ring
  · intro r _ s _ hrs
    exact mul_left_cancel₀ (Cassels.excludedPhase_ne_zero p m hpm) hrs

lemma algebraicPeriod_mem_maximalRealSubfield_of_negationStable
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (S : Finset (ZMod p)) (hneg : PeriodEnergy.NegationStable S) :
    algebraicPeriod (K := K) p m S ∈ NumberField.maximalRealSubfield K := by
  rw [NumberField.mem_maximalRealSubfield_iff]
  intro ι
  rw [algebraicPeriod, map_sum]
  simp_rw [embedding_algebraicPhaseChar]
  change (starRingEnd ℂ) (∑ r ∈ S,
      AddChar.zmodChar p (Cassels.phaseRoot_isPrimitive p m ι).pow_eq_one r) = _
  rw [map_sum]
  simp_rw [PeriodEnergy.star_zmodChar (Cassels.phaseRoot_isPrimitive p m ι)]
  apply Finset.sum_bij (fun r _ => -r)
  · intro r hr
    exact (hneg r).mpr hr
  · intro r _ s _ hrs
    simpa using congrArg Neg.neg hrs
  · intro r hr
    refine ⟨-r, (hneg r).mpr hr, by simp⟩
  · intro r _
    rfl

lemma periodValue_eq_embedding_dilate
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (ι : K →+* ℂ) (S : Finset (ZMod p)) (q : ZMod p) (hq : q ≠ 0) :
    PeriodEnergy.periodValue (Cassels.phaseRoot_isPrimitive p m ι) S q =
      ι (algebraicPeriod (K := K) p m (PeriodEnergy.dilate (-q) S)) := by
  classical
  rw [algebraicPeriod, map_sum]
  simp_rw [embedding_algebraicPhaseChar]
  rw [PeriodEnergy.periodValue, PeriodEnergy.dilate, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro r _
    congr 1
    ring
  · intro r _ s _ hrs
    exact mul_left_cancel₀ (neg_ne_zero.mpr hq) hrs

lemma primitiveRoot_pow_eq_of_natCast_eq
    {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [NeZero p] {ω : R} (hω : IsPrimitiveRoot ω p)
    (a b : ℕ) (hab : (a : ZMod p) = b) : ω ^ a = ω ^ b := by
  rw [(hω.isOfFinOrder (NeZero.ne p)).pow_eq_pow_iff_modEq,
    ← hω.eq_orderOf]
  exact (ZMod.natCast_eq_natCast_iff a b p).mp hab

lemma algEquiv_algebraicPeriod_eq_dilate
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (S : Finset (ZMod p)) (g : K ≃ₐ[ℚ] K) :
    ∃ q : ZMod p, q ≠ 0 ∧
      g (algebraicPeriod (K := K) p m S) =
        algebraicPeriod (K := K) p m (PeriodEnergy.dilate q S) := by
  classical
  let ω : K := Cassels.algebraicPhaseRoot (K := K) p m
  have hω : IsPrimitiveRoot ω p := Cassels.algebraicPhaseRoot_isPrimitive p m
  have hgω : IsPrimitiveRoot (g ω) p := hω.map_of_injective g.injective
  obtain ⟨i, hi, hicoprime, hipow⟩ := hω.isPrimitiveRoot_iff.mp hgω
  let q : ZMod p := i
  have hq : q ≠ 0 := by
    change (i : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp hicoprime.symm)
  have hchar (r : ZMod p) :
      g (Cassels.algebraicPhaseChar (K := K) p m r) =
        Cassels.algebraicPhaseChar (K := K) p m (q * r) := by
    rw [Cassels.algebraicPhaseChar, AddChar.zmodChar_apply,
      AddChar.zmodChar_apply, map_pow]
    change (g ω) ^ r.val = ω ^ (q * r).val
    rw [← hipow, ← pow_mul]
    apply primitiveRoot_pow_eq_of_natCast_eq hω
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val, q]
  refine ⟨q, hq, ?_⟩
  rw [algebraicPeriod, map_sum]
  simp_rw [hchar]
  rw [algebraicPeriod, PeriodEnergy.dilate, Finset.sum_image]
  intro r _ s _ hrs
  exact mul_left_cancel₀ hq hrs

noncomputable def algebraicPeriodOrbit
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m]
    [IsCyclotomicExtension {p * m} ℚ K]
    (S : Finset (ZMod p)) : Finset K := by
  classical
  exact Finset.univ.image fun g : K ≃ₐ[ℚ] K =>
    g (algebraicPeriod (K := K) p m S)

lemma algebraicPeriodOrbit_card_le_nonzeroDilationOrbit_card
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (S : Finset (ZMod p)) :
    (algebraicPeriodOrbit (K := K) p m S).card ≤
      (PeriodEnergy.nonzeroDilationOrbit S).card := by
  classical
  let values : Finset K :=
    (PeriodEnergy.nonzeroDilationOrbit S).image fun T =>
      algebraicPeriod (K := K) p m T
  have hsubset : algebraicPeriodOrbit (K := K) p m S ⊆ values := by
    intro y hy
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, hq, hg⟩ := algEquiv_algebraicPeriod_eq_dilate p m S g
    apply Finset.mem_image.mpr
    refine ⟨PeriodEnergy.dilate q S, ?_, hg.symm⟩
    rw [PeriodEnergy.nonzeroDilationOrbit]
    apply Finset.mem_image.mpr
    exact ⟨q, by simp [hq], rfl⟩
  calc
    (algebraicPeriodOrbit (K := K) p m S).card ≤ values.card :=
      Finset.card_le_card hsubset
    _ ≤ (PeriodEnergy.nonzeroDilationOrbit S).card := Finset.card_image_le

lemma squarefreePhaseAut_algebraicPhaseRoot
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (k : ZMod p) (hk : k ≠ Cassels.excludedPhase p m) :
    Cassels.squarefreePhaseAut p m hpm k hk
        (Cassels.algebraicPhaseRoot (K := K) p m) =
      (Cassels.algebraicPhaseRoot (K := K) p m) ^
        (1 + (-k).val * m) := by
  let ζ : K := IsCyclotomicExtension.zeta (p * m) ℚ K
  let e : ℕ := 1 + (-k).val * m
  calc
    Cassels.squarefreePhaseAut p m hpm k hk
        (Cassels.algebraicPhaseRoot (K := K) p m) =
        (ζ ^ e) ^ m := by
          rw [Cassels.algebraicPhaseRoot, map_pow,
            Cassels.squarefreePhaseAut_zeta]
    _ = ζ ^ (e * m) := by rw [pow_mul]
    _ = ζ ^ (m * e) := by rw [Nat.mul_comm]
    _ = (Cassels.algebraicPhaseRoot (K := K) p m) ^ e := by
      rw [Cassels.algebraicPhaseRoot, pow_mul]

lemma exists_algEquiv_algebraicPeriod_eq_dilate
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (S : Finset (ZMod p))
    (q : ZMod p) (hq : q ≠ 0) :
    ∃ g : K ≃ₐ[ℚ] K,
      g (algebraicPeriod (K := K) p m S) =
        algebraicPeriod (K := K) p m (PeriodEnergy.dilate q S) := by
  classical
  have hm0 : (m : ZMod p) ≠ 0 := by
    intro hm
    have hpdiv : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp hm
    exact ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mp hpm) hpdiv
  have hexcluded : Cassels.excludedPhase p m = (m : ZMod p)⁻¹ := by
    simp [Cassels.excludedPhase, Cassels.badPhase]
  let k : ZMod p := (1 - q) * (m : ZMod p)⁻¹
  have hk : k ≠ Cassels.excludedPhase p m := by
    intro hk
    rw [hexcluded] at hk
    have hmul := congrArg (fun x : ZMod p => x * (m : ZMod p)) hk
    dsimp [k] at hmul
    field_simp [hm0] at hmul
    have hnq : -q = 0 := by
      apply add_left_cancel (a := (1 : ZMod p))
      simpa [sub_eq_add_neg] using hmul
    exact hq (neg_eq_zero.mp hnq)
  let g : K ≃ₐ[ℚ] K := Cassels.squarefreePhaseAut p m hpm k hk
  let e : ℕ := 1 + (-k).val * m
  have heq : (e : ZMod p) = q := by
    dsimp [e]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [k]
    field_simp [hm0]
    ring
  let ω : K := Cassels.algebraicPhaseRoot (K := K) p m
  have hω : IsPrimitiveRoot ω p := Cassels.algebraicPhaseRoot_isPrimitive p m
  have hgω : g ω = ω ^ q.val := by
    rw [show g ω = ω ^ e by
      simpa only [g, e, ω] using
        squarefreePhaseAut_algebraicPhaseRoot p m hpm k hk]
    exact primitiveRoot_pow_eq_of_natCast_eq hω e q.val (by simpa using heq)
  have hchar (r : ZMod p) :
      g (Cassels.algebraicPhaseChar (K := K) p m r) =
        Cassels.algebraicPhaseChar (K := K) p m (q * r) := by
    rw [Cassels.algebraicPhaseChar, AddChar.zmodChar_apply,
      AddChar.zmodChar_apply, map_pow]
    change (g ω) ^ r.val = ω ^ (q * r).val
    rw [hgω, ← pow_mul]
    apply primitiveRoot_pow_eq_of_natCast_eq hω
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  refine ⟨g, ?_⟩
  rw [algebraicPeriod, map_sum]
  simp_rw [hchar]
  rw [algebraicPeriod, PeriodEnergy.dilate, Finset.sum_image]
  intro r _ s _ hrs
  exact mul_left_cancel₀ hq hrs

lemma periodValue_norm_lt_of_algebraicPeriod_house_lt
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (S : Finset (ZMod p))
    (hhouse : house (algebraicPeriod (K := K) p m S) < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (q : ZMod p) (hq : q ≠ 0) :
    ‖PeriodEnergy.periodValue (Cassels.phaseRoot_isPrimitive p m ι) S q‖ <
      (76 : ℝ) / 33 := by
  rw [periodValue_eq_embedding_dilate p m ι S q hq]
  obtain ⟨g, hg⟩ := exists_algEquiv_algebraicPeriod_eq_dilate
    (K := K) p m hpm S (-q) (neg_ne_zero.mpr hq)
  rw [← hg]
  exact Helpers.embedding_norm_lt_of_house_lt hhouse (ι.comp g.toRingHom)

theorem algebraicPeriodOrbit_card_le_four_thirteen
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {13 * m} ℚ K]
    (hpm : Nat.Coprime 13 m) (S : Finset (ZMod 13))
    (hneg : PeriodEnergy.NegationStable S)
    (hcard : S.card = 5 ∨ S.card = 6 ∨ S.card = 7)
    (hhouse : house (algebraicPeriod (K := K) 13 m S) < (76 : ℝ) / 33) :
    (algebraicPeriodOrbit (K := K) 13 m S).card ≤ 4 := by
  letI : NeZero 13 := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  have hnonempty : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS
    rcases hcard with hcard | hcard <;> simp [hS] at hcard
  have hproper : S.card < 13 := by omega
  have hupper (q : ZMod 13) (hq : q ≠ 0) :
      ‖PeriodEnergy.periodValue (Cassels.phaseRoot_isPrimitive 13 m ι) S q‖ <
        (76 : ℝ) / 33 :=
    periodValue_norm_lt_of_algebraicPeriod_house_lt
      13 m hpm S hhouse ι q hq
  have hthreshold := PeriodEnergy.belowHouseFourthMomentThreshold_of_period_norm_lt
    (Cassels.phaseRoot_isPrimitive 13 m ι) S hnonempty hproper hupper
  have hdilate := PeriodEnergy.below_threshold_forces_small_orbit_thirteen
    S hneg hcard hthreshold
  exact (algebraicPeriodOrbit_card_le_nonzeroDilationOrbit_card
    (K := K) 13 m S).trans hdilate

end Submission.PeriodOrbit
