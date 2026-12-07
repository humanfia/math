import Submission.SquarefreeLinear
import Submission.RootGeometry
import Submission.TwoPowerReality

namespace Submission.SquarefreeRoots

open NumberField
open scoped ZMod

lemma signed_power_form
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {u : K} (hu : IsOfFinOrder u) :
    let z : K := IsCyclotomicExtension.zeta n ℚ K
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∃ a : ℕ, a < n ∧ u = (s : K) * z ^ a := by
  have halg : (inferInstance : Algebra ℚ K) =
      (DivisionRing.toRatAlgebra : Algebra ℚ K) := Subsingleton.elim _ _
  cases halg
  let z : K := IsCyclotomicExtension.zeta n ℚ K
  have hz : IsPrimitiveRoot z n := IsCyclotomicExtension.zeta_spec n ℚ K
  by_cases heven : Even n
  · have hun : u ^ n = 1 :=
      TwoPowerReality.isOfFinOrder_pow_conductor_of_even n heven hu
    obtain ⟨a, ha, hza⟩ := hz.eq_pow_of_pow_eq_one hun
    exact ⟨1, Or.inl rfl, a, ha, by simpa using hza.symm⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
    have horder_pos : 0 < orderOf u := hu.orderOf_pos
    letI : NeZero (orderOf u) := ⟨horder_pos.ne'⟩
    have hdiv : orderOf u ∣ NumberField.Units.torsionOrder K :=
      NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
        (IsPrimitiveRoot.orderOf u)
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n),
      if_neg heven] at hdiv
    have hu_two : u ^ (2 * n) = 1 :=
      (IsPrimitiveRoot.orderOf u).pow_eq_one_iff_dvd (2 * n) |>.2 hdiv
    have hu_sq : (u ^ n) ^ 2 = 1 := by
      rw [← pow_mul]
      simpa [mul_comm] using hu_two
    rcases sq_eq_one_iff.mp hu_sq with hun | hun
    · obtain ⟨a, ha, hza⟩ := hz.eq_pow_of_pow_eq_one hun
      exact ⟨1, Or.inl rfl, a, ha, by simpa using hza.symm⟩
    · have hneg_pow : (-u) ^ n = 1 := by
        rw [neg_pow, hodd.neg_one_pow, hun]
        norm_num
      obtain ⟨a, ha, hza⟩ := hz.eq_pow_of_pow_eq_one hneg_pow
      refine ⟨-1, Or.inr rfl, a, ha, ?_⟩
      have hneg : -u = z ^ a := hza.symm
      rw [← hneg]
      norm_num

theorem root_eq_weight_mul_lower_root
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    (p m : ℕ) [NeZero p] [NeZero m] [Fact p.Prime]
    [IsCyclotomicExtension {p * m} ℚ K]
    (hpm : p.Coprime m) {u : K} (hu : IsOfFinOrder u) :
    ∃ r : ZMod p, ∃ d : K,
      IsOfFinOrder d ∧
      d ∈ Cassels.lowerCyclotomicField (K := K) p m ∧
      u = Cassels.squarefreeWeight (K := K) p m r * d := by
  classical
  let n : ℕ := p * m
  let z : K := IsCyclotomicExtension.zeta n ℚ K
  obtain ⟨s, hs, a, ha, huform⟩ := signed_power_form n hu
  let r : ZMod p := a
  let weight : K := Cassels.squarefreeWeight (K := K) p m r
  let d : K := weight⁻¹ * u
  have hweight : IsOfFinOrder weight :=
    Cassels.squarefreeWeight_isOfFinOrder (K := K) p m r
  have hweight_ne : weight ≠ 0 :=
    RootGeometry.ne_zero_of_isOfFinOrder hweight
  have hdroot : IsOfFinOrder d :=
    RootGeometry.inv_isOfFinOrder hweight |>.mul hu
  have hu_eq : u = weight * d := by
    dsimp only [d]
    field_simp
  have hwinv :
      weight⁻¹ =
        Cassels.algebraicPhaseChar (K := K) p m
          (-(r * Cassels.excludedPhase p m)) := by
    dsimp only [weight, Cassels.squarefreeWeight]
    rw [← AddChar.map_neg_eq_inv]
  have hrval : r.val = a % p := by
    simp [r]
  have ha_split : a = r.val + p * (a / p) := by
    rw [hrval]
    exact (Nat.mod_add_div a p).symm
  have htail :
      (z ^ p) ^ (a / p) ∈
        Cassels.lowerCyclotomicField (K := K) p m := by
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (z ^ p)) _
  have hadjusted :
      Cassels.algebraicPhaseChar (K := K) p m
          (-(r * Cassels.excludedPhase p m)) * z ^ r.val ∈
        Cassels.lowerCyclotomicField (K := K) p m := by
    simpa only [n, z] using
      Cassels.squarefree_phase_adjusted_zeta_mem_lower
        (K := K) p m hpm r
  have hd_lower :
      d ∈ Cassels.lowerCyclotomicField (K := K) p m := by
    dsimp only [d]
    rw [hwinv, huform, ha_split, pow_add, pow_mul]
    have hs_lower :
        (s : K) ∈ Cassels.lowerCyclotomicField (K := K) p m :=
      intCast_mem _ s
    have hmem := mul_mem (mul_mem hs_lower hadjusted) htail
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hmem
  exact ⟨r, d, hdroot, hd_lower, hu_eq⟩

end Submission.SquarefreeRoots
