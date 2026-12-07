import Submission.Obl.Mazur__conductor_thirtyfive_quotient_points.Cubic35
namespace Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
namespace Conductor35
open NumberField NumberField.InfinitePlace
noncomputable section
abbrev Residue := 𝓞 L ⧸ Ideal.span {primeTwo^2}
def reduce : 𝓞 L →+* Residue := Ideal.Quotient.mk _
theorem reduce_sq_theta : reduce primeTwo^2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
theorem reduce_theta_ne : reduce primeTwo ≠ 0 := by
  intro h
  have hdiv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_span_singleton.mpr hdiv)
  rw [← Ideal.span_singleton_pow,map_pow,norm_primeTwo] at hn
  exact (by decide : ¬ 2^2 ∣ (2:ℕ)) hn
scoped instance : Nontrivial Residue := ⟨⟨_,_,reduce_theta_ne⟩⟩
theorem two_factor : (2 : 𝓞 L) = primeTwo^3*(3+primeTwo+primeTwo^2) := by
  linear_combination -(1+primeTwo+primeTwo^2)*primeTwo_cubic
theorem reduce_two : (2 : Residue) = 0 := by
  have h := congrArg reduce two_factor
  simpa only [map_ofNat,map_mul,map_pow,pow_succ (reduce primeTwo) 2,reduce_sq_theta,zero_mul] using h
theorem reduce_odd {a : ℤ} (ha : Odd a) : reduce (a : 𝓞 L) = 1 := by
  obtain ⟨k,rfl⟩ := ha
  push_cast
  simp only [map_add,map_mul,map_ofNat,map_one,reduce_two,zero_mul,zero_add]
/-- Every residue is 0 or 1 modulo θ. Hence every square is 0 or 1 modulo θ². -/
theorem reduce_square (z : 𝓞 L) : reduce z ^ 2 = 0 ∨ reduce z ^ 2 = 1 := by
  let I := Ideal.span {primeTwo}
  let e := reducePrime I (by decide : Nat.Prime 2) norm_primeTwo
  let f := e.toRingHom.comp (Ideal.Quotient.mk I)
  have ht (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases ht (f z) with h | h
  · have hmem : z ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h.trans (map_zero e).symm))
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hmem
    exact Or.inl (by simp only [ht,map_mul,mul_pow,reduce_sq_theta,zero_mul])
  · have h0 : f (z-1) = 0 := by simp [h]
    have hmem : z-1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (e.injective (h0.trans (map_zero e).symm))
    obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hmem
    have hz : z = primeTwo*t+1 := sub_eq_iff_eq_add.mp ht
    exact Or.inr (by simp [hz,add_sq,mul_pow,reduce_sq_theta,reduce_two])
private theorem unit_representation :
    ∃ g : (𝓞 L)ˣ, ∀ u : (𝓞 L)ˣ, ∃ n : ℤ, u = g^n ∨ u = -(g^n) := by
  have h := card_add_two_mul_card_eq_rank L
  rw [dim,complex_places] at h
  have hr : NumberField.Units.rank L = 1 := by
    rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,complex_places]
    omega
  let i : Fin (NumberField.Units.rank L) := ⟨0, by omega⟩
  let g := NumberField.Units.fundSystem L i
  refine ⟨g, fun u ↦ ?_⟩
  obtain ⟨⟨ζ,v⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
  have hprod : (∏ j, NumberField.Units.fundSystem L j ^ v j) = g^v i := by
    apply Finset.prod_eq_single i
    · intro j _ hj
      exact False.elim (hj (Fin.ext (by have := j.isLt; dsimp [i]; omega)))
    · simp
  rw [hprod] at he
  refine ⟨v i,?_⟩
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank
    (by rw [dim]; decide) ζ with hz | hz <;> simp [he,hz]
/-- A unit congruent to 1 modulo θ² is a square up to sign. Dirichlet gives
one free generator, and the unit 1−θ detects its odd powers. -/
theorem unit_square (u : (𝓞 L)ˣ) (hu : reduce (u : 𝓞 L) = 1) :
    ∃ v : (𝓞 L)ˣ, u = v^2 ∨ u = -(v^2) := by
  obtain ⟨g,hg⟩ := unit_representation
  let h := Units.map reduce.toMonoidHom
  have hneg (w : (𝓞 L)ˣ) : h (-w) = h w := by
    apply Units.ext
    change reduce (-(w : 𝓞 L)) = reduce (w : 𝓞 L)
    rw [map_neg,neg_eq_iff_add_eq_zero,← two_mul,reduce_two,zero_mul]
  have hg' : h g ≠ 1 := by
    intro he
    have hunit : IsUnit (1-primeTwo) := IsUnit.of_mul_eq_one (3+primeTwo+primeTwo^2)
      (by linear_combination -primeTwo_cubic)
    obtain ⟨w,hw⟩ := hunit
    obtain ⟨n,hn | hn⟩ := hg w
    all_goals
      have H : h w = 1 := by rw [hn]; simp [hneg,map_zpow,he]
      have H' := congrArg Units.val H
      change reduce (w : 𝓞 L) = 1 at H'
      rw [hw,map_sub,map_one] at H'
      exact reduce_theta_ne (sub_eq_self.mp H')
  have hg2 : h g ^ 2 = 1 := by
    apply Units.ext
    exact (reduce_square (g : 𝓞 L)).resolve_left ((g.isUnit.map reduce).pow 2).ne_zero
  have hu1 : h u = 1 := Units.ext hu
  obtain ⟨n,hn⟩ := hg u
  have hpow : h (g^n) = 1 := by
    rcases hn with H | H
    · rwa [← H]
    · rwa [H,hneg] at hu1
  have he : n = n/2 + n/2 := by
    by_contra hne
    have hn' : n = 1 + 2*(n/2) := by omega
    rw [map_zpow,hn',zpow_add,zpow_mul,zpow_one,zpow_ofNat,hg2,one_zpow,mul_one] at hpow
    exact hg' hpow
  refine ⟨g^(n/2), ?_⟩
  simpa only [pow_two,← zpow_add,← he] using hn
end
end Conductor35
end Submission.Obl.Mazur__conductor_thirtyfive_quotient_points
