import Submission.PeriodOrbit

namespace Submission.SquarefreeLinear

open NumberField
open scoped ZMod

lemma squarefreePhaseAut_fixed_of_mem_lower
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (k : ZMod p)
    (hk : k ≠ Cassels.excludedPhase p m) {x : K}
    (hx : x ∈ Cassels.lowerCyclotomicField (K := K) p m) :
    Cassels.squarefreePhaseAut p m hpm k hk x = x := by
  let ζ : K := IsCyclotomicExtension.zeta (p * m) ℚ K
  change x ∈ IntermediateField.adjoin ℚ {ζ ^ p} at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
      simp only [Set.mem_singleton_iff] at hy
      subst y
      exact Cassels.squarefreePhaseAut_zeta_pow_p p m hpm k hk
  | algebraMap q =>
      simp
  | add x y _ _ hx hy =>
      rw [map_add, hx, hy]
  | inv x _ hx =>
      rw [map_inv₀, hx]
  | mul x y _ _ hx hy =>
      rw [map_mul, hx, hy]

lemma exists_fixing_aut_weight_dilate
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (q : ZMod p) (hq : q ≠ 0) :
    ∃ g : K ≃ₐ[ℚ] K,
      (∀ x : K, x ∈ Cassels.lowerCyclotomicField (K := K) p m → g x = x) ∧
      ∀ r : ZMod p,
        g (Cassels.squarefreeWeight (K := K) p m r) =
          Cassels.squarefreeWeight (K := K) p m (q * r) := by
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
        PeriodOrbit.squarefreePhaseAut_algebraicPhaseRoot p m hpm k hk]
    exact PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω e q.val
      (by simpa using heq)
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    exact squarefreePhaseAut_fixed_of_mem_lower p m hpm k hk hx
  · intro r
    simp only [Cassels.squarefreeWeight, Cassels.algebraicPhaseChar,
      AddChar.zmodChar_apply, map_pow]
    change (g ω) ^ (r * Cassels.excludedPhase p m).val =
      ω ^ ((q * r) * Cassels.excludedPhase p m).val
    rw [hgω, ← pow_mul]
    apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq hω
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    ring

theorem eq_of_all_nonzero_fourier_eq_zero
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p : ℕ) [NeZero p] {ω : K} (hω : IsPrimitiveRoot ω p)
    (coeff : ZMod p → K)
    (hzero : ∀ q : ZMod p, q ≠ 0 →
      ∑ r : ZMod p, ω ^ (-(r * q)).val * coeff r = 0) :
    ∀ r s : ZMod p, coeff r = coeff s := by
  classical
  let ι : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let c : ZMod p → ℂ := fun r => ι (coeff r)
  let ωC : ℂ := ι ω
  have hωC : IsPrimitiveRoot ωC p := hω.map_of_injective ι.injective
  let χ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hωC.pow_eq_one
  let fourier : ZMod p → ℂ := fun q =>
    ∑ r : ZMod p, χ (-(r * q)) * c r
  have hfourier (q : ZMod p) (hq : q ≠ 0) : fourier q = 0 := by
    have hmap := congrArg ι (hzero q hq)
    simp only [map_sum, map_mul, map_pow, map_zero] at hmap
    simpa only [fourier, χ, c, AddChar.zmodChar_apply,
      ZMod.natCast_zmod_val, ωC] using hmap
  have hparseval := Cassels.sum_normSq_zmodChar hωC c
  change ∑ q : ZMod p, Complex.normSq (fourier q) =
      p * ∑ r : ZMod p, Complex.normSq (c r) at hparseval
  have hleft :
      ∑ q : ZMod p, Complex.normSq (fourier q) =
        Complex.normSq (∑ r : ZMod p, c r) := by
    have hsplit := Finset.sum_erase_add
      (s := (Finset.univ : Finset (ZMod p)))
      (f := fun q => Complex.normSq (fourier q))
      (Finset.mem_univ (0 : ZMod p))
    have herase : ∑ q ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        Complex.normSq (fourier q) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      rw [hfourier q (Finset.ne_of_mem_erase hq), Complex.normSq_zero]
    rw [herase, zero_add] at hsplit
    rw [← hsplit]
    congr 1
    simp [fourier, χ, c]
  rw [hleft] at hparseval
  have hpcast : (Fintype.card (ZMod p) : ℝ) = p := by
    simp [ZMod.card]
  have hpairs := Cassels.sum_pairwise_normSq_sub c
  rw [hpcast] at hpairs
  have hpairzero :
      ∑ r : ZMod p, ∑ s : ZMod p, Complex.normSq (c r - c s) = 0 := by
    rw [hpairs]
    rw [hparseval]
    ring
  intro r s
  have hnonneg (a b : ZMod p) : 0 ≤ Complex.normSq (c a - c b) :=
    Complex.normSq_nonneg _
  have houter :
      (∑ b : ZMod p, Complex.normSq (c r - c b)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Finset.sum_nonneg fun b _ => hnonneg a b)).mp hpairzero
        r (Finset.mem_univ _)
  have hrs : Complex.normSq (c r - c s) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => hnonneg r b)).mp houter s (Finset.mem_univ _)
  have hc : c r = c s := sub_eq_zero.mp (Complex.normSq_eq_zero.mp hrs)
  exact ι.injective (by simpa only [c] using hc)

theorem coefficients_constant_of_weighted_sum_eq_zero
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) (coeff : ZMod p → K)
    (hlower : ∀ r, coeff r ∈ Cassels.lowerCyclotomicField (K := K) p m)
    (hzero : ∑ r : ZMod p,
      Cassels.squarefreeWeight (K := K) p m r * coeff r = 0) :
    ∀ r s : ZMod p, coeff r = coeff s := by
  classical
  let ω : K := Cassels.algebraicPhaseRoot (K := K) p m
  have hexcluded : Cassels.excludedPhase p m ≠ 0 :=
    Cassels.excludedPhase_ne_zero p m hpm
  have hω : IsPrimitiveRoot ω p :=
    Cassels.algebraicPhaseRoot_isPrimitive p m
  apply eq_of_all_nonzero_fourier_eq_zero p hω coeff
  intro q hq
  let t : ZMod p := -q * (Cassels.excludedPhase p m)⁻¹
  have ht : t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq) (inv_ne_zero hexcluded)
  obtain ⟨g, hfix, hweight⟩ :=
    exists_fixing_aut_weight_dilate (K := K) p m hpm t ht
  have hmap := congrArg g hzero
  simp only [map_sum, map_mul, map_zero, hweight, hfix _ (hlower _)] at hmap
  have hpow (r : ZMod p) :
      Cassels.squarefreeWeight (K := K) p m (t * r) =
        ω ^ (-(r * q)).val := by
    simp only [Cassels.squarefreeWeight, Cassels.algebraicPhaseChar,
      AddChar.zmodChar_apply]
    change Cassels.algebraicPhaseRoot (K := K) p m ^
        ((t * r) * Cassels.excludedPhase p m).val =
      Cassels.algebraicPhaseRoot (K := K) p m ^ (-(r * q)).val
    apply PeriodOrbit.primitiveRoot_pow_eq_of_natCast_eq
      (Cassels.algebraicPhaseRoot_isPrimitive (K := K) p m)
    simp only [ZMod.natCast_zmod_val]
    dsimp [t]
    field_simp [hexcluded]
  simpa only [hpow] using hmap

end Submission.SquarefreeLinear
