import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.PrimeIdealSums
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField IsDedekindDomain Filter
open scoped Topology
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
def rationalPrime (P : PrimeIdeal K) : Nat.Primes :=
  ⟨(P.asIdeal.under ℤ).absNorm, Nat.absNorm_under_prime P.asIdeal⟩
private lemma primes_over_bound (r : Nat.Primes) :
    Nat.card ((Ideal.span {(r.val : ℤ)}).primesOver (𝓞 K)) ≤ Module.finrank ℤ (𝓞 K) := by
  let p : Ideal ℤ := Ideal.span {(r.val : ℤ)}
  let : Fact r.val.Prime := ⟨r.property⟩
  let : p.IsMaximal := Int.ideal_span_isMaximal_of_prime r.val
  change Nat.card (p.primesOver (𝓞 K)) ≤ _
  rw [← Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K), Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun Q _ ↦ Nat.mul_pos
    (Ideal.ramificationIdx_pos ℤ Q.val) (Ideal.inertiaDeg_pos Q.val ℤ)
private def primes_over_embedding (r : Nat.Primes) :
    {P : PrimeIdeal K // rationalPrime K P = r} ↪ Fin (Module.finrank ℤ (𝓞 K)) := by
  let p : Ideal ℤ := Ideal.span {(r.val : ℤ)}
  let : Fact r.val.Prime := ⟨r.property⟩
  let : p.IsMaximal := Int.ideal_span_isMaximal_of_prime r.val
  let f : {P : PrimeIdeal K // rationalPrime K P = r} ↪ p.primesOver (𝓞 K) :=
    ⟨fun P ↦ ⟨P.val.asIdeal, P.val.isPrime, ⟨by
      change Ideal.span {(r.val : ℤ)} = P.val.asIdeal.under ℤ
      exact (congrArg (fun t : Nat.Primes ↦ Ideal.span {(t.val : ℤ)}) P.property.symm).trans
        (Int.ideal_span_absNorm_eq_self _)⟩⟩,
      fun _ _ h ↦ Subtype.ext (HeightOneSpectrum.ext_iff.mpr (congrArg Subtype.val h))⟩
  exact (f.trans (Finite.equivFin _).toEmbedding).trans (Fin.castLEEmb (primes_over_bound K r))
private def primeIndex : PrimeIdeal K ↪ Nat.Primes × Fin (Module.finrank ℤ (𝓞 K)) :=
  ((Equiv.sigmaFiberEquiv (rationalPrime K)).symm.toEmbedding.trans
    ((Function.Embedding.refl _).sigmaMap (primes_over_embedding K))).trans
    (Equiv.sigmaEquivProd _ _).toEmbedding
/-- Degree greater than one and primes above a finite exceptional set contribute
a bounded sum, already at exponent one. -/
theorem summable_exceptional (bad : Finset ℕ) :
    Summable (fun P : {P : PrimeIdeal K // ¬(P.asIdeal.inertiaDeg ℤ = 1 ∧
      (rationalPrime K P).val ∉ bad)} ↦ weight K P.val 1) := by
  classical
  let B (n : ℕ) := (bad : Set ℕ).indicator (fun _ ↦ (1:ℝ)) n + (n:ℝ)^(-(2:ℝ))
  have hB : Summable B := (summable_subtype_iff_indicator.mp (bad.finite_toSet.summable (fun _ ↦ (1:ℝ)))).add
    (Real.summable_nat_rpow.mpr (by norm_num))
  have hB' : Summable (fun r : Nat.Primes ↦ B r.val) := hB.comp_injective Subtype.val_injective
  have h0 (n) : 0 ≤ B n := add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpair : Summable (fun x : Nat.Primes × Fin (Module.finrank ℤ (𝓞 K)) ↦ B x.1.val) := by
    rw [summable_prod_of_nonneg (fun x ↦ h0 _)]
    exact ⟨fun _ ↦ Summable.of_finite, by simpa [tsum_fintype, nsmul_eq_mul] using
      (hB'.mul_left (Module.finrank ℤ (𝓞 K) : ℝ))⟩
  have hmaj := (hpair.comp_injective (primeIndex K).injective).comp_injective
    (Subtype.val_injective (p := fun P : PrimeIdeal K ↦ ¬(P.asIdeal.inertiaDeg ℤ = 1 ∧
      (rationalPrime K P).val ∉ bad)))
  refine hmaj.of_nonneg_of_le (fun P ↦ weight_nonneg K P.val 1) fun ⟨P,hP⟩ ↦ ?_
  change weight K P 1 ≤ B (rationalPrime K P).val
  let r := (rationalPrime K P).val
  have hr : (1:ℝ) ≤ r := by exact_mod_cast (rationalPrime K P).property.one_le
  have he : r ^ P.asIdeal.inertiaDeg ℤ = P.asIdeal.absNorm :=
    Ideal.absNorm_pow_inertiaDeg (P.asIdeal.under ℤ) P.asIdeal
  by_cases hb : r ∈ bad
  · have h1 : weight K P 1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (Nat.one_le_cast.mpr (NumberField.Odlyzko.one_lt_primeIdealNorm K P).le) (by norm_num)
    exact h1.trans (by simp [B, r, hb, Set.indicator_of_mem])
  · have hn : 2 ≤ P.asIdeal.inertiaDeg ℤ := by
      have hpos := Ideal.inertiaDeg_pos P.asIdeal ℤ
      have hne : P.asIdeal.inertiaDeg ℤ ≠ 1 := fun h ↦ hP ⟨h,hb⟩
      omega
    change (P.asIdeal.absNorm : ℝ)^(-(1:ℝ)) ≤ B r
    rw [← he, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    simp only [B, Set.indicator_of_notMem (show r ∉ (bad : Set ℕ) from hb), zero_add]
    exact Real.rpow_le_rpow_of_exponent_le hr (by simp only [mul_neg, mul_one]; exact neg_le_neg (by exact_mod_cast hn))
variable (L : Type*) [Field L] [NumberField L]
/-- Some degree-one prime outside any prescribed finite set has fewer than two
lifts of unchanged norm, in every extension for which such a lift map is given. -/
theorem exists_degree_one_without_two_lifts (bad : Finset ℕ)
    (res : PrimeIdeal L → PrimeIdeal K) :
    ∃ P : PrimeIdeal K, P.asIdeal.inertiaDeg ℤ = 1 ∧ (rationalPrime K P).val ∉ bad ∧
      ¬ ∃ f : Bool ↪ PrimeIdeal L, ∀ i, res (f i) = P ∧ (f i).asIdeal.absNorm = P.asIdeal.absNorm := by
  classical
  let G : Set (PrimeIdeal K) := {P | P.asIdeal.inertiaDeg ℤ = 1 ∧ (rationalPrime K P).val ∉ bad}
  by_contra! h
  have hf (x : G) : ∃ f : Bool ↪ PrimeIdeal L,
      ∀ i, res (f i) = x.val ∧ (f i).asIdeal.absNorm = x.val.asIdeal.absNorm :=
    h x.val x.property.1 x.property.2
  choose f H using hf
  let F (x : Bool × G) := f x.2 x.1
  have hi : Function.Injective F := by
    rintro ⟨i,P⟩ ⟨j,Q⟩ e
    have hp : P = Q := Subtype.ext (((H P i).1.symm.trans (congrArg res e)).trans (H Q j).1)
    subst Q
    exact Prod.ext ((f P).injective e) rfl
  let C := ∑' P : ↥(Gᶜ), weight K P.val 1
  have hthin : Summable (fun P : ↥(Gᶜ) ↦ weight K P.val 1) := summable_exceptional K bad
  have hlim := tendsto_atTop.mp (twice_primeSum_sub_atTop K L) (2*C+1)
  obtain ⟨s, hs, hs1⟩ := (hlim.and (self_mem_nhdsWithin (s := Set.Ioi (1:ℝ)))).exists
  change 1 < s at hs1
  have hg := (summable_weight K hs1).subtype (· ∈ G)
  have hc := (summable_weight K hs1).subtype (· ∈ Gᶜ)
  have hbad : ∑' P : ↥(Gᶜ), weight K P.val s ≤ C := by
    apply hc.tsum_le_tsum _ hthin
    intro P
    exact Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (NumberField.Odlyzko.one_lt_primeIdealNorm K P.val).le) (by linarith)
  have hpair : Summable (fun x : Bool × G ↦ weight K x.2.val s) := by
    apply (summable_prod_of_nonneg (f := fun x : Bool × G ↦ weight K x.2.val s) (fun x ↦ weight_nonneg K x.2.val s)).mpr
    exact ⟨fun _ ↦ hg, Summable.of_finite⟩
  have hle := hpair.tsum_le_tsum_of_inj F hi (fun Q _ ↦ weight_nonneg L Q s)
    (g := fun Q ↦ weight L Q s) (fun x ↦ by simp [F,weight,(H x.2 x.1).2]) (summable_weight L hs1)
  rw [hpair.tsum_prod, tsum_bool] at hle
  have hall := (summable_weight K hs1).tsum_subtype_add_tsum_subtype_compl G
  change 2*C+1 ≤ 2 * primeSum K s - primeSum L s at hs
  change _ + _ ≤ primeSum L s at hle
  change _ + _ = primeSum K s at hall
  linarith
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
