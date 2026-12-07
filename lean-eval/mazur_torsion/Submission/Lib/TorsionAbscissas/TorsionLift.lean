import Submission.Lib.TorsionAbscissas.TorsionSplitting
namespace Submission.Lib.TorsionAbscissas
open WeierstrassCurve Polynomial
noncomputable section
variable {R K F : Type*} [CommRing R] [Field K] [Field F] [Algebra R K] [Algebra R F]
    [Algebra K F] [IsScalarTower R K F] [DecidableEq F]
omit [DecidableEq F] in
private theorem integral_ordinate {A : Type*} [CommRing A] [Algebra A F] (E : WeierstrassCurve A)
    (x : A) (y : F) (h : (E.map (algebraMap A F)).toAffine.Equation (algebraMap A F x) y) :
    IsIntegral A y := by
  let q := E.toAffine.polynomial.map (evalRingHom x)
  refine ⟨q,E.toAffine.monic_polynomial.map _,?_⟩
  have he := ((E.map (algebraMap A F)).toAffine.equation_iff' _ _).mp h
  change eval₂ (algebraMap A F) y q = 0
  simp only [q,Affine.polynomial,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,map_X,map_C,coe_evalRingHom,
    eval_X,eval_C,map_add,map_mul,map_pow,eval₂_sub,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
  dsimp only [WeierstrassCurve.toAffine,WeierstrassCurve.map] at he ⊢
  linear_combination he
private theorem lift_x (K : Type*) [Field K] [Algebra R K] [Algebra K F] [IsScalarTower R K F]
    (W : WeierstrassCurve R) {N : ℕ} (hn : IsUnit (N:R)) {x : F} (h : IsTorsionX W N x) :
    let L := algebraicClosure K F
    ∃ z : L, z.val = x ∧ IsTorsionX W N z := by
  classical
  obtain ⟨P,hp,hP,rfl⟩ := h
  cases P with
  | zero => exact (hp rfl).elim
  | some x y e =>
    let L := algebraicClosure K F
    have : IsScalarTower R L F := IsScalarTower.to₁₃₄ R K L F
    let i : L →ₐ[K] F := (algebraicClosure K F).val
    let E := W.map (algebraMap R L)
    let P := Affine.Point.some x y e
    have hx : IsIntegral R x := integral_of_nsmul W hn P hP
    let z : L := ⟨x,mem_algebraicClosure_iff.mpr (hx.tower_top (A := K)).isAlgebraic⟩
    have hy : IsIntegral L y := by
      apply integral_ordinate E z y
      rw [show E.map (algebraMap L F) = W.map (algebraMap R F) by
        dsimp only [E]; rw [WeierstrassCurve.map_map,← IsScalarTower.algebraMap_eq]]
      exact e.1
    let v : L := ⟨y,mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic_iff K L).mpr hy.isAlgebraic)⟩
    have ev : E.toAffine.Nonsingular z v :=
      (W.toAffine.baseChange_nonsingular (f := i) i.injective z v).mp e
    let Q := Affine.Point.some z v ev
    let m := Affine.Point.map (W' := W.toAffine) i
    have heQ : m Q = P := rfl
    refine ⟨z,rfl,Q,Affine.Point.some_ne_zero _,?_,rfl⟩
    apply Affine.Point.map_injective (W' := W.toAffine) i
    change m (N • Q) = m 0
    exact (m.map_nsmul N Q).trans ((congrArg (N • ·) heQ).trans (hP.trans m.map_zero.symm))
/-- A finite set of nonzero torsion abscissas in an algebraically closed overfield
is contained in one finite étale equation over the original normal domain. -/
theorem equation_in_overfield (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K F] [IsScalarTower R K F] [IsIntegrallyClosed R] [IsAlgClosed F] [CharZero K]
    (W : WeierstrassCurve R) [W.IsElliptic] {N : ℕ} (hn : IsUnit (N:R))
    (s : Finset F) (h : ∀ x ∈ s, IsTorsionX W N x) :
    ∃ f : R[X], f.Monic ∧ f.Separable ∧ ∀ x ∈ s, aeval x f = 0 := by
  classical
  let L := algebraicClosure K F
  have : IsScalarTower R L F := IsScalarTower.to₁₃₄ R K L F
  choose z hz hx using fun i : s ↦ lift_x K W hn (h i.val i.property)
  obtain ⟨f,hm,hs,hf⟩ := torsion_polynomial K W hn (Finset.univ.image z)
    (by simpa only [Finset.mem_image,Finset.mem_univ,true_and,forall_exists_index,forall_apply_eq_imp_iff] using hx)
  refine ⟨f,hm,hs,fun x hx ↦ ?_⟩
  let j : s := ⟨x,hx⟩
  have hroot := hf (z j) (Finset.mem_image_of_mem z (Finset.mem_univ j))
  change aeval j.val f = 0
  rw [← hz j]
  change aeval ((algebraMap L F) (z j)) f = 0
  exact (aeval_algHom_apply (IsScalarTower.toAlgHom R L F) (z j) f).trans
    (by rw [hroot,map_zero])
end
end Submission.Lib.TorsionAbscissas
