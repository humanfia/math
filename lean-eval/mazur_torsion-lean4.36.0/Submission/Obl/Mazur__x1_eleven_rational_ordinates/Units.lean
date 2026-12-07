import Submission.Obl.Mazur__x1_eleven_rational_ordinates.CubicField
namespace Submission.Obl.Mazur__x1_eleven_rational_ordinates
open NumberField NumberField.InfinitePlace
noncomputable section
theorem pi_ne_zero : pi ≠ 0 := by
  intro h
  have H := pi_relation
  norm_num [h] at H
theorem pi_not_unit : ¬ IsUnit pi := by
  intro h
  have hN := NumberField.isUnit_iff_norm.mp h
  rw [NumberField.RingOfIntegers.coe_norm] at hN
  have h2 := norm_linear 0 1
  norm_num at h2
  change |Algebra.norm ℚ rho| = 1 at hN
  norm_num [h2] at hN
theorem two_factor : (2 : 𝓞 K) = pi ^ 3 * (1+pi)^2 := by
  linear_combination -(pi^2+1) * pi_relation
theorem uniformizer_unit : IsUnit (1+pi) := by
  apply IsUnit.of_mul_eq_one (pi^2+pi-1)
  linear_combination pi_relation
abbrev Residue := (𝓞 K) ⧸ Ideal.span {pi^2}
def residue : 𝓞 K →+* Residue := Ideal.Quotient.mk _
theorem res_pi_sq : residue pi ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
theorem res_pi_ne : residue pi ≠ 0 := by
  intro h
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have he : pi ^ 2 ∣ pi ^ 1 := by simpa using hd
  have := (pow_dvd_pow_iff pi_ne_zero pi_not_unit).mp he
  omega
scoped instance : Nontrivial Residue := ⟨⟨_, _, res_pi_ne⟩⟩
theorem res_two : (2 : Residue) = 0 := by
  have ht := congrArg residue two_factor
  simp only [map_ofNat, map_mul, map_pow, pow_succ (residue pi) 2, res_pi_sq, zero_mul] at ht
  exact ht
theorem res_neg (z : Residue) : -z = z := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [← two_mul, res_two, zero_mul]
theorem res_int (a : ℤ) : residue (a : 𝓞 K) = 0 ∨ residue (a : 𝓞 K) = 1 := by
  rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    rw [hk, ← two_mul]
    push_cast
    simp only [map_mul, map_ofNat, res_two, zero_mul]
  · right
    rw [hk]
    push_cast
    simp only [map_add, map_mul, map_ofNat, map_one, res_two, zero_mul, zero_add]
theorem res_sq (z : 𝓞 K) : residue z ^ 2 = 0 ∨ residue z ^ 2 = 1 := by
  obtain ⟨a,b,c,rfl⟩ := integral_coordinates z
  simp only [map_add, map_mul, map_pow, res_pi_sq, mul_zero, add_zero, add_sq, res_two,
    zero_mul, mul_pow]
  rcases res_int a with h | h <;> simp [h]
theorem res_unit_sq (v : (𝓞 K)ˣ) : residue (v : 𝓞 K) ^ 2 = 1 := by
  refine (res_sq v).resolve_left ?_
  exact ((v.isUnit.map residue).pow 2).ne_zero
/-- In signature (1,1), one unit and the signs generate the unit group modulo squares. -/
private theorem unit_classes :
    ∃ g : (𝓞 K)ˣ, ∀ u : (𝓞 K)ˣ, ∃ v : (𝓞 K)ˣ,
      u = v^2 ∨ u = -(v^2) ∨ u = g*v^2 ∨ u = -(g*v^2) := by
  classical
  have hsig := card_add_two_mul_card_eq_rank K
  rw [finrank_K, complexPlaces_K] at hsig
  have hrank : NumberField.Units.rank K = 1 := by
    rw [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces, complexPlaces_K]
    omega
  let i : Fin (NumberField.Units.rank K) := ⟨0, by omega⟩
  let g := NumberField.Units.fundSystem K i
  refine ⟨g, fun u ↦ ?_⟩
  obtain ⟨⟨z,e⟩, hz, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  have he : u = (z : (𝓞 K)ˣ) * g^(e i) := by
    convert hz using 2
    symm
    apply Finset.prod_eq_single i
    · intro j _ h
      exact False.elim (h (Fin.ext (by have := j.isLt; dsimp [i]; omega)))
    · simp
  have hzsgn := NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank
    (by rw [finrank_K]; decide) z
  let v := g^(e i / 2)
  have hv : v^2 = g^(e i / 2 + e i / 2) := by rw [pow_two, zpow_add]
  refine ⟨v, ?_⟩
  rcases (show e i = e i / 2 + e i / 2 ∨ e i = 1 + (e i / 2 + e i / 2) by omega) with h | h
  · rw [← show g^(e i / 2 + e i / 2) = g^(e i) by rw [← h], ← hv] at he
    rcases hzsgn with h | h <;> simp [h] at he <;> tauto
  · have H : g^(e i) = g*v^2 := by conv_lhs => rw [h, zpow_add, zpow_one, ← hv]
    rw [H] at he
    rcases hzsgn with h | h <;> simp [h] at he <;> tauto
theorem signed_square_of_unit (u : (𝓞 K)ˣ) (h : residue (u : 𝓞 K) = 1) :
    ∃ v : (𝓞 K)ˣ, u = v^2 ∨ u = -(v^2) := by
  obtain ⟨g,hg⟩ := unit_classes
  have hng : residue (g : 𝓞 K) ≠ 1 := by
    intro he
    obtain ⟨w,hw⟩ := uniformizer_unit
    obtain ⟨v,hv⟩ := hg w
    have H : residue (w : 𝓞 K) = 1 := by
      rcases hv with h | h | h | h <;>
        simp [h, map_neg, res_neg, res_unit_sq, he]
    rw [hw, map_add, map_one] at H
    exact res_pi_ne (by simpa using H)
  obtain ⟨v,hv⟩ := hg u
  refine ⟨v, ?_⟩
  rcases hv with he | he | he | he
  · exact Or.inl he
  · exact Or.inr he
  all_goals exfalso; apply hng; simpa [he, res_neg, res_unit_sq] using h
end
end Submission.Obl.Mazur__x1_eleven_rational_ordinates
