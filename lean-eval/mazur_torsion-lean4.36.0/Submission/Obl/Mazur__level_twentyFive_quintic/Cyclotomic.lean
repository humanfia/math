import Mathlib
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
open NumberField NumberField.InfinitePlace IsCyclotomicExtension Ideal
abbrev K := CyclotomicField 5 ℚ
scoped instance cyclotomic : IsCyclotomicExtension {5} ℚ K :=
  CyclotomicField.isCyclotomicExtension 5 ℚ
abbrev O := 𝓞 K
noncomputable abbrev t : O := (zeta_spec 5 ℚ K).toInteger
noncomputable abbrev lam : O := 1-t
noncomputable abbrev phi : O := -t^2-t^3
local instance cyclotomicPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem rel : t^4+t^3+t^2+t+1=0 := by
  have h := (zeta_spec 5 ℚ K).toInteger_isPrimitiveRoot.isRoot_cyclotomic (by decide)
  rw [Polynomial.cyclotomic_prime] at h
  simpa [Polynomial.IsRoot.def,Finset.sum_range_succ,add_comm,add_left_comm,add_assoc] using h
theorem phi_sq : phi^2 = phi+1 := by
  unfold phi
  linear_combination (t^2+t-1)*rel
theorem phi_unit : IsUnit phi := IsUnit.of_mul_eq_one (phi-1) (by linear_combination phi_sq)
theorem pid : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.five_pid K
local instance : IsCyclotomicExtension {5^(0+1)} ℚ K := cyclotomic
private theorem residue_card : Nat.card (O ⧸ span {t-1}) = 5 := by
  rw [← Ideal.absNorm_eq_natCard]
  exact IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one 5 0 (zeta_spec 5 ℚ K)
noncomputable def red : O →+* ZMod 5 := by
  let I : Ideal O := span {t-1}
  have hc : Nat.card (O ⧸ I) = 5 := residue_card
  have : Finite (O ⧸ I) := Nat.finite_of_card_ne_zero (by omega)
  letI := Fintype.ofFinite (O ⧸ I)
  let e := ZMod.ringEquivOfPrime (O ⧸ I) Nat.prime_five ((Nat.card_eq_fintype_card).symm.trans hc)
  exact e.symm.toRingHom.comp (Ideal.Quotient.mk I)
theorem red_t : red t = 1 := by
  rw [← sub_eq_zero,← map_one red,← map_sub]
  unfold red
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,RingHom.coe_coe]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self _),map_zero]
theorem red_phi : red phi = 3 := by
  unfold phi
  simp [red_t]
  decide
private theorem torsion_square (a : NumberField.Units.torsion K) :
    ∃ b : Oˣ, (a : Oˣ) = b^2 ∨ (a : Oˣ) = -(b^2) := by
  have h := NumberField.Units.pow_torsionOrder_eq_one K a.property
  rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := 5) (K := K)] at h
  have h10 : (a.val:Oˣ)^10=1 := by simpa [show ¬Even (5 : ℕ) by decide] using h
  have hh : ((a.val:O)^5)^2=1 := by
    rw [← pow_mul]
    exact congrArg Units.val h10
  have hs : a.val^5=1 ∨ a.val^5 = -1 :=
    (sq_eq_one_iff.mp hh).imp (fun h => Units.ext h) (fun h => Units.ext h)
  refine ⟨a.val⁻¹^2,?_⟩
  have H : a.val = a.val^5*(a.val⁻¹^2)^2 := by group
  rcases hs with hp|hp
  · exact Or.inl (by simpa [hp] using H)
  · exact Or.inr (by simpa [hp] using H)
private theorem units_mod_squares :
    ∃ g : Oˣ, ∀ u : Oˣ, ∃ v : Oˣ, u = v^2 ∨ u = -(v^2) ∨ u = g*v^2 ∨ u = -(g*v^2) := by
  classical
  have hr : NumberField.Units.rank K = 1 := by
    have hs := card_add_two_mul_card_eq_rank K
    have hd : Module.finrank ℚ K = 4 := IsCyclotomicExtension.Rat.finrank 5 K
    have hc : nrComplexPlaces K = 2 := IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 5 K
    rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces, hc]
    omega
  let i : Fin (NumberField.Units.rank K) := ⟨0,by omega⟩
  let g := NumberField.Units.fundSystem K i
  refine ⟨g, fun u => ?_⟩
  obtain ⟨⟨z,e⟩,hz,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  have he : u = (z : Oˣ)*g^(e i) := by
    convert hz using 2
    symm
    apply Finset.prod_eq_single i
    · intro j _ hne; exact False.elim (hne (Fin.ext (by have := j.isLt; dsimp [i]; omega)))
    · simp
  obtain ⟨b,hb|hb⟩ := torsion_square z <;> rw [hb] at he
  all_goals
    refine ⟨b*g^(e i / 2),?_⟩
    have heven : e i = e i/2+e i/2 ∨ e i = 1+(e i/2+e i/2) := by omega
    rcases heven with H|H
    · rw [H,zpow_add] at he
      simp only [he,pow_two,neg_mul,mul_comm,mul_assoc,mul_left_comm,true_or,or_true]
    · rw [H,zpow_add,zpow_one,zpow_add] at he
      simp only [he,pow_two,neg_mul,mul_comm,mul_assoc,mul_left_comm,true_or,or_true]
/-- The squareclasses of units with square residue are represented by the
two signs. -/
theorem unit_signed_square (u : Oˣ) (hu : IsSquare (red u)) :
    ∃ v : O, (u:O)=v^2 ∨ (u:O)=-(v^2) := by
  obtain ⟨g,hg⟩ := units_mod_squares
  have h3 : ¬ IsSquare (3 : ZMod 5) := by decide
  have ht : ∀ a b : ZMod 5, b ≠ 0 → (IsSquare (a*b^2) ↔ IsSquare a) := by decide
  have hneg : ∀ x : ZMod 5, IsSquare (-x) ↔ IsSquare x := by decide
  have hn : ¬ IsSquare (red g) := by
    intro he
    apply h3
    rw [← red_phi,← phi_unit.unit_spec]
    obtain ⟨v,h | h | h | h⟩ := hg phi_unit.unit
    all_goals
      rw [h]
      simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_mul,map_neg,map_mul,map_pow,hneg]
      first | exact ⟨red v, pow_two _⟩ | exact (ht _ _ ((v.isUnit.map red).ne_zero)).mpr he
  obtain ⟨v,h | h | h | h⟩ := hg u
  · exact ⟨v,Or.inl (congrArg Units.val h)⟩
  · exact ⟨v,Or.inr (congrArg Units.val h)⟩
  all_goals
    exfalso
    rw [h] at hu
    simp only [Units.val_neg,Units.val_mul,Units.val_pow_eq_pow_val,map_neg,map_mul,map_pow,hneg] at hu
    exact hn ((ht _ _ (v.isUnit.map red).ne_zero).mp hu)
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
