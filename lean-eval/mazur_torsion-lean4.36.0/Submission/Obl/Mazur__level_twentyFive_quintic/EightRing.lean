import Submission.Obl.Mazur__level_twentyFive_quintic.SquareClasses
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo.Eight
open IsCyclotomicExtension Polynomial
local instance eightRingPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev Base := QuadraticAlgebra (ZMod 8) 1 1
abbrev R := QuadraticAlgebra Base (-1) (QuadraticAlgebra.omega-1)
def root : R := QuadraticAlgebra.omega
private noncomputable abbrev powerBasis := (zeta_spec 5 ℚ K).integralPowerBasis
private theorem minpoly_root : aeval root (minpoly ℤ powerBasis.gen)=0 := by
  have H := cyclotomic_eq_minpoly (zeta_spec 5 ℚ K) (by decide)
  rw [← show algebraMap O K powerBasis.gen = zeta 5 ℚ K by
    rw [IsPrimitiveRoot.integralPowerBasis_gen]; rfl,
    minpoly.algebraMap_eq (FaithfulSMul.algebraMap_injective O K)] at H
  rw [← H,cyclotomic_prime]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add,map_pow,
    aeval_X,pow_zero,pow_one,map_one]
  decide
noncomputable def red8 : O →+* R := (powerBasis.lift root minpoly_root).toRingHom
theorem red8_t : red8 t=root := by
  rw [← show powerBasis.gen=t from (zeta_spec 5 ℚ K).integralPowerBasis_gen]
  exact powerBasis.lift_gen root minpoly_root
def ph : R := -root^2-root^3
def la : R := 1-root
def ra : R := root+root^2
def rb : R := -1-root-root^2
def rc : R := -1-root-root^3
theorem red8_roots : red8 a=ra ∧ red8 b=rb ∧ red8 c=rc := by
  simp [a,b,c,ra,rb,rc,red8_t]
def rep (I : Fin 8) : R :=
  (-1)^(I.val/4)*ph^(I.val/2%2)*la^(I.val%2)
def elt (a b c d : ZMod 8) : R := ⟨⟨a,b⟩,⟨c,d⟩⟩
def pack (x : R) : ℕ :=
  x.re.re.val+8*x.re.im.val+64*x.im.re.val+512*x.im.im.val
private theorem eight_zero : (8:R)=0 := by decide
private theorem shift_square (x y : R) : (x+4*y)^2=x^2 := by
  calc (x+4*y)^2 = x^2+8*(x*y+2*y^2) := by ring
       _ = _ := by rw [eight_zero]; ring
/-- Squares only depend on the four coefficients modulo four. -/
theorem represent_square (x : R) : ∃ a b c d : Fin 4,
    x^2=(elt a.val b.val c.val d.val)^2 := by
  let lo (v : ZMod 8) : Fin 4 := ⟨v.val%4,Nat.mod_lt _ (by decide)⟩
  let hi (v : ZMod 8) : ZMod 8 := (v.val/4:ℕ)
  have digit : ∀ v : ZMod 8, ((lo v).val : ZMod 8)+4*hi v=v := by decide
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := x
  refine ⟨lo a,lo b,lo c,lo d,?_⟩
  conv_rhs => rw [← shift_square _ (elt (hi a) (hi b) (hi c) (hi d))]
  congr 1
  have four_mul (v : R) : 4*v=v+v+v+v := by ring
  rw [four_mul]
  ext <;> simp only [elt,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add] <;>
    first | linear_combination -(digit a) | linear_combination -(digit b) |
            linear_combination -(digit c) | linear_combination -(digit d)
private theorem four_ne : (4:R) ≠ 0 := by decide
theorem four_primitive {p q : R} (hc : IsCoprime p q) (hq : 4*q=0) : 4*p ≠ 0 := by
  obtain ⟨u,v,hu⟩ := hc
  intro hp
  apply four_ne
  linear_combination u*hp+v*hq-4*hu
private theorem unit_or_double (x : R) : IsUnit x ∨ ∃ z : R, x=2*z := by
  let lo (v : ZMod 8) : Fin 2 := ⟨v.val%2,Nat.mod_lt _ (by decide)⟩
  let hi (v : ZMod 8) : ZMod 8 := (v.val/2:ℕ)
  have digit : ∀ v : ZMod 8, ((lo v).val : ZMod 8)+2*hi v=v := by decide
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := x
  let z := elt (hi a) (hi b) (hi c) (hi d)
  let v := elt (lo a).val (lo b).val (lo c).val (lo d).val
  have hsplit : elt a b c d = v+2*z := by
    rw [two_mul]
    ext <;> simp only [elt,v,z,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add] <;>
      first | linear_combination -(digit a) | linear_combination -(digit b) |
              linear_combination -(digit c) | linear_combination -(digit d)
  change IsUnit (elt a b c d) ∨ ∃ z : R, elt a b c d=2*z
  by_cases hv : v=0
  · exact Or.inr ⟨z,by simpa [hv] using hsplit⟩
  · left
    have hpow : ∀ a b c d : Fin 2, elt a.val b.val c.val d.val ≠ 0 →
        elt a.val b.val c.val d.val ^ 60 = 1 := by decide +kernel
    have H : IsUnit v := IsUnit.of_mul_eq_one (v^59) (by rw [← pow_succ' v 59]; exact hpow _ _ _ _ hv)
    have hz : IsNilpotent (2*z) := ⟨3,by rw [mul_pow,show (2:R)^3=0 by decide,zero_mul]⟩
    rw [hsplit]
    exact hz.isUnit_add_left_of_commute H (Commute.all _ _)
def scalar : Fin 3 → R := ![1,4,0]
/-- The square denominator on the projective chart is a unit square times
one of 1, 4, or 0 modulo eight. In the last two cases the numerator is odd. -/
theorem denominator_chart {p q : R} (hc : IsCoprime p q) :
    ∃ s : Fin 3, ∃ u : Rˣ, q^2=scalar s*(u:R)^2 ∧ (s ≠ 0 → 4*p≠0) := by
  rcases unit_or_double q with ⟨u,rfl⟩|⟨z,hz⟩
  · exact ⟨0,u,by change _=1*_; rw [one_mul],by simp⟩
  have hfour : 4*q=0 := by
    calc 4*q=8*z := by rw [hz]; ring
         _=0 := by rw [eight_zero,zero_mul]
  have hp := four_primitive hc hfour
  rcases unit_or_double z with ⟨u,hu⟩|⟨w,hw⟩
  · exact ⟨1,u,by change _=4*_; rw [hz,←hu]; ring,fun _ => hp⟩
  · refine ⟨2,1,?_,fun _ => hp⟩
    change q^2=0*_
    rw [hz,hw]
    calc (2*(2*w))^2=8*(2*w^2) := by ring
         _ = _ := by rw [eight_zero,zero_mul,zero_mul]
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo.Eight
