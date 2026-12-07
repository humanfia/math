import Submission.Lib.NinthCyclotomicDescent
import Submission.Obl.Mazur__x1_18_rational_abscissas.UnitGroup
namespace Submission.Obl.Mazur__x1_18_rational_abscissas
open Submission.Lib.NinthCyclotomicDescent NumberField NumberField.InfinitePlace
open scoped Submission.Lib.NinthCyclotomicDescent
/-- The two real cyclotomic units and ζ₉ form a basis of unit classes modulo cubes. -/
theorem ninth_unit_classes (v : Oˣ) :
    ∃ (i j k : Fin 3) (t : Oˣ), (v : O) = unitRep i j k * (t : O)^3 := by
  classical
  let a := ((IsCyclotomicExtension.zeta_spec 9 ℚ L).toInteger_isPrimitiveRoot.isUnit
    (by decide)).unit
  let b := real_generators_are_units.1.unit
  let c := real_generators_are_units.2.unit
  have ha : (a : O) = zetaInt := IsUnit.unit_spec _
  have hb : (b : O) = rUnit := IsUnit.unit_spec _
  have hc : (c : O) = sUnit := IsUnit.unit_spec _
  let F := classProduct (classOf a) (classOf b) (classOf c)
  have Fval (i j k : Fin 3) : F (i,j,k) = classOf (a^i.val*b^j.val*c^k.val) := by simp [F,classProduct]
  have coeff (i j k : Fin 3) : ((a^i.val*b^j.val*c^k.val : Oˣ) : O) = unitRep i j k := by
    simp [unitRep,ha,hb,hc]
  have hi : Function.Injective F := by
    apply classProduct_injective
    rintro ⟨i,j,k⟩ hq
    change F (i,j,k) = 1 at hq
    rw [Fval] at hq
    obtain ⟨t,ht⟩ := (QuotientGroup.eq_one_iff _).mp hq
    change t^3 = _ at ht
    have he := congrArg (fun u : Oˣ => ((u : O) : L)) ht
    simp only [Units.val_pow_eq_pow_val, map_pow] at he
    rw [coeff] at he
    change (algebraMap O L) ((t : O)^3) = _ at he
    rw [map_pow] at he
    apply hesse_minus_two_classes (u := 1) (v := ((t : O) : L)^2) (w := 0) (Or.inl one_ne_zero)
    rw [← he]
    unfold hesse
    ring
  obtain ⟨hfin,hcard⟩ := unit_cube_bound L
  have hrank : NumberField.Units.rank L = 2 := by
    rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,complexPlaces_ninth,
      IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 9) L (by decide)]
  rw [hrank] at hcard
  have hs := hi.bijective_of_nat_card_le (by simpa [UnitExponents,Nat.card_prod] using hcard) |>.surjective
  obtain ⟨⟨i,j,k⟩,he⟩ := hs (classOf v)
  rw [Fval] at he
  obtain ⟨t,ht⟩ := QuotientGroup.eq_iff_div_mem.mp he.symm
  change t^3 = v / _ at ht
  refine ⟨i,j,k,t,?_⟩
  rw [← coeff]
  exact congrArg Units.val (show v = a^i.val*b^j.val*c^k.val * t^3 by simp [ht])
end Submission.Obl.Mazur__x1_18_rational_abscissas
