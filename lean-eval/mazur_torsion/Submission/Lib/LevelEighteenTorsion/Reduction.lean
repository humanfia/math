import Submission.Lib.LevelEighteenTorsion.Arithmetic
namespace Submission.Lib.LevelEighteenTorsion
open Submission.Lib.LevelEighteenQuotient
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
noncomputable section
set_option linter.concreteInstances false
abbrev E := (curve CubicField).toAffine
abbrev G := E.Point
theorem point_equation {x y : CubicField} (h : E.Nonsingular x y) :
    y^2+(3*x-2)*y=x^3 := by
  have he := h.1
  rw [equation_iff] at he
  change y^2+3*x*y+(-2)*y=x^3+0*x^2+0*x+0 at he
  linear_combination he
theorem point_nonsingular {x y : CubicField} (h : y^2+(3*x-2)*y=x^3) :
    E.Nonsingular x y := by
  let : (curve CubicField).IsElliptic := by
    constructor
    rw [isUnit_iff_ne_zero]
    norm_num [curve, Δ, b₂, b₄, b₆, b₈]
  apply equation_iff_nonsingular.mp
  rw [equation_iff]
  change y^2+3*x*y+(-2)*y=x^3+0*x^2+0*x+0
  linear_combination h
theorem val_nat (n : ℕ) : twoVal n ≤ 1 :=
  (twoVal.mem_valuationSubring_iff _).1 (natCast_mem twoVal.valuationSubring.toSubring n)
theorem two_small : twoVal 2 < 1 := twoVal_two ▸ WithZero.exp_lt_one_iff.mpr (by decide)
private theorem four_small : twoVal 4 < 1 := by
  rw [show (4 : CubicField) = 2^2 by norm_num,map_pow]
  exact pow_lt_one₀ zero_le two_small (by decide)
private theorem double_larger {x y : CubicField} (h : E.Nonsingular x y) (hx : 1 < twoVal x) :
    twoVal x < twoVal ((some x y h + some x y h).xRep 0) := by
  classical
  have hd : 4*x^3+9*x^2-12*x+4 ≠ 0 := fun e => no_two_root x (by linear_combination e)
  have hy : y ≠ E.negY x y := by
    intro e
    apply hd
    have hh := (den_duplication_eq_zero_iff h.1).2 e
    change 4*x^3+(3^2+4*0)*x^2+2*(2*0+3*(-2))*x+((-2)^2+4*0)=0 at hh
    linear_combination hh
  have hdup := congrFun (xRep_add_self_of_Y_ne h hy) 0
  have he : (some x y h + some x y h).xRep 0 = (x^4+(6*x^2-8*x))/(4*x^3+9*x^2-12*x+4) := by
    rw [hdup]
    simp only [Matrix.cons_val_zero]
    congr 1 <;> norm_num [E, curve, b₂,b₄,b₆,b₈] <;> ring
  have coeff (n : ℕ) (a : CubicField) : twoVal ((n : CubicField)*a) ≤ twoVal a := by
    rw [map_mul]
    exact mul_le_of_le_one_left zero_le (val_nat n)
  have hmore (i j : ℕ) (hij : i<j) : twoVal (x^i)<twoVal x^j := by
    rw [map_pow]
    exact pow_lt_pow_right₀ hx hij
  have hx₁ (i : ℕ) (hi : 1 < i) : twoVal x < twoVal x^i := by simpa using hmore 1 i hi
  have ha : twoVal (x^4+(6*x^2-8*x)) = twoVal x^4 := by
    rw [twoVal.map_add_eq_of_lt_left, map_pow]
    apply (twoVal.map_sub _ _).trans_lt
    rw [map_pow]
    exact max_lt ((coeff 6 _).trans_lt (hmore 2 4 (by decide)))
      ((coeff 8 _).trans_lt (hx₁ 4 (by decide)))
  have hb : twoVal (4*x^3+9*x^2-12*x+4) < twoVal x^3 := by
    apply (twoVal.map_add _ _).trans_lt
    refine max_lt ((twoVal.map_sub _ _).trans_lt (max_lt ((twoVal.map_add _ _).trans_lt (max_lt ?_ ?_)) ?_)) ?_
    · rw [map_mul,map_pow]
      simpa only [one_mul] using mul_lt_mul_of_pos_right four_small (pow_pos ((zero_lt_one.trans hx)) 3)
    · exact (coeff 9 _).trans_lt (hmore 2 3 (by decide))
    · exact (coeff 12 _).trans_lt (hx₁ 3 (by decide))
    · exact four_small.trans (one_lt_pow₀ hx (by decide))
  rw [he,map_div₀,ha]
  apply (lt_div_iff₀ ((zero_lt_iff).mpr ((map_ne_zero twoVal).mpr hd))).2
  simpa [pow_succ,mul_comm] using mul_lt_mul_of_pos_left hb (zero_lt_one.trans hx)
/-- All affine points are integral at the place above two if the whole
group is finite. Doubling would strictly increase an abscissa of maximal
absolute value outside the valuation ring. -/
theorem abscissa_integral [Finite G] (P : G) : twoVal (P.xRep 0) ≤ 1 := by
  classical
  by_contra! h
  obtain ⟨Q,-,hQ⟩ := Set.exists_max_image (Set.univ : Set G) (fun A => twoVal (A.xRep 0))
    (Set.toFinite _) Set.univ_nonempty
  have hq := h.trans_le (hQ P (Set.mem_univ P))
  cases Q with
  | zero => simp [Point.xRep] at hq
  | some x y e =>
    exact (not_lt_of_ge (hQ _ (Set.mem_univ _))) (double_larger e hq)
theorem ordinate_integral [Finite G] {x y : CubicField} (h : E.Nonsingular x y) :
    twoVal y ≤ 1 := by
  have hx : twoVal x ≤ 1 := abscissa_integral (some x y h)
  by_contra! hy
  have hv : twoVal (3*x-2) ≤ 1 := by
    apply (twoVal.map_sub _ _).trans
    rw [map_mul]
    exact max_le ((mul_le_of_le_one_left zero_le (val_nat 3)).trans hx) two_small.le
  have he : twoVal x^3 = twoVal y^2 := by
    rw [← map_pow, ← point_equation h, twoVal.map_add_eq_of_lt_left, map_pow]
    rw [map_mul,map_pow]
    exact (mul_le_of_le_one_left zero_le hv).trans_lt
      (by simpa using pow_lt_pow_right₀ hy (show 1 < 2 by decide))
  exact (not_lt_of_ge (pow_le_one₀ zero_le hx)).elim (he ▸ one_lt_pow₀ hy (by decide))
private abbrev O := twoVal.valuationSubring
private abbrev ρ := IsLocalRing.residue O
private theorem red_zero (a : O) : ρ a = 0 ↔ twoVal a.val < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans (twoVal.mem_maximalIdeal_iff _)
private theorem red_unit (a : O) : ρ a ≠ 0 ↔ twoVal a.val = 1 := by
  rw [ne_eq,red_zero,not_lt]
  exact ⟨fun h => a.property.antisymm h, fun h => h.ge⟩
private theorem char_two : (2 : Residue)=0 := by
  rw [← map_ofNat ρ 2]
  exact (red_zero 2).2 two_small
private theorem reduce_injective [Finite G] {X Y U V : O}
    {h : E.Nonsingular X Y} {h' : E.Nonsingular U V}
    (hu : ρ U ≠ 0) (hx : ρ X = ρ U) (hy : ρ Y = ρ V) :
    some _ _ h = some _ _ h' := by
  classical
  let n : O := Y+V+3*U-2
  have hn : ρ n = ρ U := by
    dsimp only [n]
    rw [map_sub,map_add,map_add,map_mul,map_ofNat,map_ofNat,hy]
    linear_combination (ρ V + ρ U - 1) * char_two
  have hn' : twoVal (n : CubicField)=1 := (red_unit _).1 (hn ▸ hu)
  have he : (n : CubicField) = (Y : CubicField)-E.negY U V := by
    change (Y : CubicField)+V+3*U-2 = Y-(-V-3*U-(-2))
    ring
  by_cases hxu : (X : CubicField) = (U : CubicField)
  · rcases (X_eq_iff (h₁ := h) (h₂ := h')).1 hxu with e | e
    · exact e
    · have ey := (some.inj e).2
      rw [he,ey,sub_self,twoVal.map_zero] at hn'
      exact (zero_ne_one hn').elim
  have hd : ρ (X-U)=0 := by rw [map_sub,hx,sub_self]
  have hd' := (red_zero _).1 hd
  change twoVal ((X : CubicField)-U)<1 at hd'
  let l := E.slope X U Y (E.negY U V)
  have hl : 1 < twoVal l := by
    dsimp only [l]
    rw [slope_of_X_ne hxu,← he,map_div₀,hn']
    exact (lt_div_iff₀ (zero_lt_iff.mpr ((map_ne_zero twoVal).mpr (sub_ne_zero.mpr hxu)))).2
      (by simpa using hd')
  have hrest : twoVal (3*l-(X : CubicField)-U) ≤ twoVal l := by
    apply (twoVal.map_sub _ _).trans
    apply max_le _ (U.property.trans hl.le)
    apply (twoVal.map_sub _ _).trans
    rw [map_mul]
    exact max_le (mul_le_of_le_one_left zero_le (val_nat 3)) (X.property.trans hl.le)
  have hbig : 1 < twoVal (E.addX X U l) := by
    rw [show E.addX X U l = l^2+(3*l-X-U) by change l^2+3*l-0-X-U=_; ring,
      twoVal.map_add_eq_of_lt_left,map_pow]
    · exact one_lt_pow₀ hl (by decide)
    · rw [map_pow]
      exact hrest.trans_lt (by simpa using pow_lt_pow_right₀ hl (show 1 < 2 by decide))
  have hsmall := abscissa_integral (some _ _ h - some _ _ h')
  rw [sub_eq_add_neg,neg_some,add_of_X_ne hxu] at hsmall
  exact (not_lt_of_ge hsmall hbig).elim
/-- The points reducing into the smooth part of the special fiber. For
the point at infinity the first homogeneous x-coordinate equals one. -/
abbrev Smooth := {P : G // twoVal (P.xRep 0) = 1}
private def redX [Finite G] {x y : CubicField} (h : E.Nonsingular x y) : O :=
  ⟨x,abscissa_integral (some _ _ h)⟩
private def redY [Finite G] {x y : CubicField} (h : E.Nonsingular x y) : O :=
  ⟨y,ordinate_integral h⟩
private def parameter [Finite G] : Smooth → Residue
  | ⟨.zero,_⟩ => 0
  | ⟨.some _ _ h,_⟩ => ρ (redY h) / ρ (redX h)
private theorem parameter_coords [Finite G] {x y : CubicField} (h : E.Nonsingular x y)
    (hx : twoVal x = 1) :
    let s := ρ (redY h) / ρ (redX h)
    ρ (redX h) = s^2+s ∧ ρ (redY h) = s*ρ (redX h) ∧ s ≠ 0 ∧ s ≠ 1 := by
  let X := redX h
  let Y := redY h
  have he : Y^2+(3*X-2)*Y=X^3 := Subtype.ext (point_equation h)
  have e := congrArg ρ he
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat] at e
  have hn : ρ X ≠ 0 := (red_unit _).2 hx
  let s := ρ Y / ρ X
  have hs : s*ρ X = ρ Y := div_mul_cancel₀ _ hn
  have hh : ρ X = s^2+s := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    rw [← hs] at e
    linear_combination -e + (s*ρ X*(ρ X-1))*char_two
  refine ⟨hh,hs.symm,?_,?_⟩
  · intro hzero
    change s=0 at hzero
    exact hn (by simpa [hzero] using hh)
  · intro hone
    change s=1 at hone
    exact hn (by rw [hh,hone]; simpa only [one_pow,one_add_one_eq_two] using char_two)
private theorem parameter_injective [Finite G] : Function.Injective parameter := by
  rintro ⟨p,hp⟩ ⟨q,hq⟩ he
  apply Subtype.ext
  match p,q with
  | .zero, .zero => rfl
  | .zero, .some _ _ h => exact ((parameter_coords h hq).2.2.1 he.symm).elim
  | .some _ _ h, .zero => exact ((parameter_coords h hp).2.2.1 he).elim
  | .some _ _ h, .some _ _ h' =>
    obtain ⟨hx,hy,-⟩ := parameter_coords h hp
    obtain ⟨hu,hv,-⟩ := parameter_coords h' hq
    change ρ (redY h) / ρ (redX h) = ρ (redY h') / ρ (redX h') at he
    have e : ρ (redX h)=ρ (redX h') := hx.trans (he ▸ hu.symm)
    exact reduce_injective (X := redX h) (Y := redY h) (U := redX h') (V := redY h')
      ((red_unit _).2 hq) e (by rw [hy,he,e]; exact hv.symm)
theorem smooth_card_le [Finite G] : Nat.card Smooth ≤ 7 := by
  classical
  let : Finite Residue := residue_finite
  let := Fintype.ofFinite Residue
  let := Fintype.ofFinite Smooth
  have h := Fintype.card_lt_of_injective_of_notMem parameter parameter_injective (b := 1) (by
    rintro ⟨⟨p,hp⟩,he⟩
    cases p with
    | zero => exact zero_ne_one he
    | some x y h => exact (parameter_coords h hp).2.2.2 he)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h
  have := residue_card_le
  omega
end
end Submission.Lib.LevelEighteenTorsion
