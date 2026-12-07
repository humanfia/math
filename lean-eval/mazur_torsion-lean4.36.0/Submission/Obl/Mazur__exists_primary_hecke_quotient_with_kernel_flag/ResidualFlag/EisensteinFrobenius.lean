import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.FrobeniusDetection
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
open NumberField IsDedekindDomain
noncomputable section
variable (E : Type*) [Field E] [NumberField E] [IsGalois ℚ E] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
/-- If all Frobenius elements in a subgroup outside finitely many rational
primes have ℓ-power order, that subgroup is an ℓ-group. -/
theorem isPGroup_of_frobenius (N : Subgroup Gal(E/ℚ)) (bad : Finset ℕ)
    (hf : ∀ (Q : PrimeIdeal E), (rationalPrime E Q).val ∉ bad →
      ∀ g ∈ N, IsArithFrobAt ℤ g Q.asIdeal → ∃ k : ℕ, g ^ ℓ^k = 1) :
    IsPGroup ℓ N := by
  classical
  let := Fintype.ofFinite N
  apply IsPGroup.of_card
  apply Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
  intro r hr hd
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := N) r (by simpa only [← Nat.card_eq_fintype_card] using hd)
  let H := Subgroup.zpowers (x.val : Gal(E/ℚ))
  have hcard : Nat.card H = r := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe x).trans hx)
  let : Nontrivial H := (Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hr.one_lt))
  obtain ⟨Q,g,hb,hg,hF⟩ := exists_subgroup_frob E H bad
  have hle : H ≤ N := Subgroup.zpowers_le.mpr x.property
  obtain ⟨k,hk⟩ := hf Q hb g.val (hle g.property) hF
  have ho : orderOf g = r := orderOf_eq_prime (hcard ▸ pow_card_eq_one' (x := g)) hg
  have hd' := orderOf_dvd_of_pow_eq_one hk
  rw [Subgroup.orderOf_coe, ho] at hd'
  exact (Nat.prime_dvd_prime_iff_eq hr hℓ.out).mp (hr.dvd_of_dvd_pow hd')
/-- A unipotent linear transformation in characteristic ℓ has ℓ-power order. -/
theorem exists_prime_pow_eq_one_of_nilpotent_sub_one {R : Type*} [Ring R] [CharP R ℓ]
    {T : R} (h : IsNilpotent (T - 1)) : ∃ k : ℕ, T ^ ℓ^k = 1 := by
  obtain ⟨m,hm⟩ := h
  have H := pow_eq_zero_of_le (Nat.lt_pow_self (n := m) hℓ.out.one_lt).le hm
  rw [sub_pow_expChar_pow_of_commute ℓ m (Commute.one_right T), one_pow, sub_eq_zero] at H
  exact ⟨m,H⟩
variable {V : Type*} [AddCommGroup V] [Module (ZMod ℓ) V]
/-- On the joint splitting field of a representation and the cyclotomic
character, the Eisenstein Frobenius equation forces the cyclotomic kernel to be an ℓ-group. -/
theorem cyclotomic_kernel_isPGroup [Nontrivial V] (ρ : Representation (ZMod ℓ) Gal(E/ℚ) V)
    (χ : Gal(E/ℚ) →* (ZMod ℓ)ˣ) (bad : Finset ℕ)
    (hfaith : ∀ g, χ g = 1 → ρ g = 1 → g = 1)
    (hf : ∀ (Q : PrimeIdeal E), (rationalPrime E Q).val ∉ bad →
      ∀ g, IsArithFrobAt ℤ g Q.asIdeal →
        IsNilpotent ((ρ g - 1) * (ρ g - (χ g).val • 1))) :
    IsPGroup ℓ χ.ker := by
  apply isPGroup_of_frobenius E ℓ χ.ker bad
  intro Q hb g hg hF
  have hχ := MonoidHom.mem_ker.mp hg
  have hn := hf Q hb g hF
  rw [hχ, Units.val_one, one_smul, ← sq] at hn
  let : CharP (Module.End (ZMod ℓ) V) ℓ := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod ℓ) _) ℓ hℓ.out.ne_zero
  obtain ⟨k,hk⟩ := exists_prime_pow_eq_one_of_nilpotent_sub_one ℓ (IsNilpotent.of_pow hn)
  exact ⟨k,hfaith _ (by rw [map_pow,hχ,one_pow]) (by rwa [map_pow])⟩
/-- A Frobenius realizing any given nonzero residue class exists outside any
prescribed finite set of rational primes. -/
theorem exists_frob_at_residue (bad : Finset ℕ) (a : (ZMod ℓ)ˣ) :
    ∃ (Q : PrimeIdeal E) (g : Gal(E/ℚ)), (rationalPrime E Q).val ∉ bad ∧
      ((rationalPrime E Q).val : ZMod ℓ) = a.val ∧ IsArithFrobAt ℤ g Q.asIdeal := by
  classical
  obtain ⟨p,hp,he⟩ := (Nat.infinite_setOfPred_prime_and_eq_mod a.isUnit).exists_notMem_finset bad
  change p.Prime ∧ (p : ZMod ℓ) = a.val at hp
  let : Fact p.Prime := ⟨hp.1⟩
  let P : Ideal ℤ := Ideal.span {(p:ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨I,hm,hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P
  let Q : PrimeIdeal E := ⟨I,hm.isPrime,Ideal.IsMaximal.ne_bot_of_isIntegral_int _⟩
  have hq : (rationalPrime E Q).val = p := by
    change (I.under ℤ).absNorm = p
    rw [← hl.over]
    simp [P]
  refine ⟨Q,arithFrobAt ℤ Gal(E/ℚ) I,hq ▸ he,hq ▸ hp.2,?_⟩
  exact IsArithFrobAt.arithFrobAt ℤ Gal(E/ℚ) I
omit [IsGalois ℚ E] in
/-- Away from ℓ, the mod-ℓ cyclotomic character takes Frobenius to the
underlying rational prime. -/
theorem cyclotomic_frob {ζ : E} (hζ : IsPrimitiveRoot ζ ℓ) (Q : PrimeIdeal E)
    (g : Gal(E/ℚ)) (hg : IsArithFrobAt ℤ g Q.asIdeal)
    (hgood : (rationalPrime E Q).val ≠ ℓ) :
    (hζ.autToPow ℚ g).val = ((rationalPrime E Q).val : ZMod ℓ) := by
  let r := (rationalPrime E Q).val
  have hnr : (ℓ : 𝓞 E) ∉ Q.asIdeal := by
    intro h
    have H : (ℓ : ℤ) ∈ Q.asIdeal.under ℤ := (Ideal.mem_under ℤ Q.asIdeal).mpr (by simpa using h)
    rw [← Int.ideal_span_absNorm_eq_self (Q.asIdeal.under ℤ), Ideal.mem_span_singleton,
      Int.natCast_dvd_natCast] at H
    exact hgood ((Nat.prime_dvd_prime_iff_eq (rationalPrime E Q).property hℓ.out).mp H)
  have hpow : hζ.toInteger ^ ℓ = 1 := Subtype.ext hζ.pow_eq_one
  have H := hg.apply_of_pow_eq_one hpow hnr
  have H' : g ζ = ζ ^ r := by
    change g ζ = ζ ^ (Q.asIdeal.under ℤ).absNorm
    rw [Ideal.absNorm_eq_natCard]
    exact congrArg Subtype.val H
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [IsPrimitiveRoot.autToPow_spec, H', ZMod.val_natCast]
  have he : ζ ^ (r % ℓ) = ζ ^ r := by
    rw [hζ.eq_orderOf]
    exact pow_mod_orderOf ..
  exact he.symm
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag
