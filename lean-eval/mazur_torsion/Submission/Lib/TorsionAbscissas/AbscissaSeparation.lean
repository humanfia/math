import Submission.Lib.TorsionAbscissas.IntegralAbscissa
namespace Submission.Lib.TorsionAbscissas
open WeierstrassCurve WeierstrassCurve.Affine.Point IsLocalRing
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K]
private theorem mem_cyclic (V : ValuationSubring K) {W : WeierstrassCurve K} {N : ℕ}
    (hN : (N : ResidueField V) ≠ 0) (h₂ : W.b₂ ∈ V) (h₄ : W.b₄ ∈ V) (h₆ : W.b₆ ∈ V)
    (h₈ : W.b₈ ∈ V) (P : W.toAffine.Point) (hP : N • P = 0) : P.xRep 0 ∈ V := by
  have hn : N ≠ 0 := fun h ↦ hN (by simp [h])
  let G := AddSubgroup.zmultiples P
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [Nat.card_zmultiples]
    exact fun h ↦ hn (zero_dvd_iff.mp (h ▸ addOrderOf_dvd_of_nsmul_eq_zero hP)))
  apply mem_of_torsion V G N hN _ h₂ h₄ h₆ h₈ ⟨P,AddSubgroup.mem_zmultiples P⟩
  rintro ⟨x,z,rfl⟩
  apply Subtype.ext
  change N • (z • P) = 0
  rw [smul_comm,hP,smul_zero]
omit [DecidableEq K] in
private theorem rep_one_of_ne {W : WeierstrassCurve K} {P : W.toAffine.Point}
    (hP : P ≠ 0) : P.xRep 1 = 1 := by
  cases P with
  | zero => exact (hP rfl).elim
  | some => rfl
private theorem affine_forms {W : WeierstrassCurve K} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hS : P+Q ≠ 0) (hT : P-Q ≠ 0) :
    let x := P.xRep 0
    let y := Q.xRep 0
    let z := (P+Q).xRep 0
    let w := (P-Q).xRep 0
    (x-y)^2*(z*w) = firstForm W.b₄ W.b₆ W.b₈ x 1 y 1 ∧
    (x-y)^2*(z+w) = middleForm W.b₂ W.b₄ W.b₆ x 1 y 1 := by
  obtain ⟨c,_,hc⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  have e (i : Fin 3) := congrFun hc i
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  simp only [sym2x_eq,rep_one_of_ne hP,rep_one_of_ne hQ,rep_one_of_ne hS,rep_one_of_ne hT,
    WeierstrassCurve.addSubMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_add,
    MvPolynomial.eval_mul, MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    MvPolynomial.eval_pow, mul_one,one_mul] at e₀ e₁ e₂
  have ec : c = (P.xRep 0 - Q.xRep 0)^2 := by linear_combination e₂
  simp only [firstForm,middleForm,middle,mul_one,one_mul,one_pow,← ec]
  simpa only [one_pow,mul_one] using And.intro e₀ e₁
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (f : R →+* K)
/-- At any valuative specialization keeping the exponent invertible, torsion abscissas are integral. -/
theorem mem_at (V : ValuationSubring K) (hv : ∀ r, f r ∈ V) {N : ℕ}
    (hN : (N : ResidueField V) ≠ 0) (P : (W.map f).toAffine.Point) (hP : N • P = 0) :
    P.xRep 0 ∈ V := by
  exact mem_cyclic V hN (W.map_b₂ f ▸ hv _) (W.map_b₄ f ▸ hv _)
    (W.map_b₆ f ▸ hv _) (W.map_b₈ f ▸ hv _) P hP
/-- For two nonzero torsion points which are distinct modulo sign, the difference of their
abscissas is a unit at any place of good reduction away from the exponent. -/
theorem inv_difference_mem [W.IsElliptic] (V : ValuationSubring K) (hv : ∀ r, f r ∈ V)
    {N : ℕ} (hN : (N : ResidueField V) ≠ 0) {P Q : (W.map f).toAffine.Point}
    (hP : N • P = 0) (hQ : N • Q = 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hS : P+Q ≠ 0) (hT : P-Q ≠ 0) : (P.xRep 0-Q.xRep 0)⁻¹ ∈ V := by
  let red := residue V
  let g : R →+* V := f.codRestrict V.toSubring hv
  let E := W.map g
  let x : V := ⟨_,mem_at W f V hv hN P hP⟩
  let y : V := ⟨_,mem_at W f V hv hN Q hQ⟩
  let z : V := ⟨_,mem_at W f V hv hN (P+Q) (by rw [nsmul_add,hP,hQ,add_zero])⟩
  let w : V := ⟨_,mem_at W f V hv hN (P-Q) (by rw [nsmul_sub,hP,hQ,sub_zero])⟩
  have eg (r : R) : V.subtype (g r) = f r := rfl
  have ex : V.subtype x = P.xRep 0 := rfl
  have ey : V.subtype y = Q.xRep 0 := rfl
  have ez : V.subtype z = (P+Q).xRep 0 := rfl
  have ew : V.subtype w = (P-Q).xRep 0 := rfl
  obtain ⟨h₀,h₁⟩ := affine_forms hp hq hS hT
  have first : (x-y)^2*(z*w) = firstForm E.b₄ E.b₆ E.b₈ x 1 y 1 := by
    apply V.subtype_injective
    simpa only [eg,ex,ey,ez,ew,E,firstForm,middle,map_b₄,map_b₆,map_b₈,map_mul,map_add,map_sub,map_pow,map_one] using h₀
  have mid : (x-y)^2*(z+w) = middleForm E.b₂ E.b₄ E.b₆ x 1 y 1 := by
    apply V.subtype_injective
    simpa only [eg,ex,ey,ez,ew,E,middleForm,middle,map_b₂,map_b₄,map_b₆,map_mul,map_add,map_pow,map_sub,map_one,map_ofNat] using h₁
  have hxy : red (x-y) ≠ 0 := by
    intro hh
    let v : Fin 3 → ResidueField V := ![red x * red y,red x + red y,1]
    have hv₁ : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h 2)
    apply (E.map red).addSubMap_ne_zero hv₁
    have eq₀ := congrArg red first
    have eq₁ := congrArg red mid
    rw [map_sub] at hh
    simp only [firstForm,middleForm,middle,map_add,map_sub,map_pow,map_mul,map_ofNat,
      hh,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_one,one_mul,one_pow] at eq₀ eq₁
    ext i
    fin_cases i <;> simp [addSubMap,v,map_b₂,map_b₄,map_b₆,map_b₈]
    · linear_combination -eq₀
    · linear_combination -eq₁
    · rw [sub_eq_zero.mp hh]
      ring
  obtain ⟨u,hu⟩ := (residue_ne_zero_iff_isUnit _).mp hxy
  have e : (u.map V.subtype.toMonoidHom : Kˣ).val = (x:K)-(y:K) := congrArg V.subtype hu
  have hi := ((u⁻¹ : Vˣ).val).property
  change ((u.map V.subtype.toMonoidHom : Kˣ)⁻¹).val ∈ V at hi
  rwa [Units.val_inv_eq_inv_val,e] at hi
end
end Submission.Lib.TorsionAbscissas
