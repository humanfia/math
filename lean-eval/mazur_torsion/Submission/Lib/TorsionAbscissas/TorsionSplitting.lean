import Submission.Lib.TorsionAbscissas.AbscissaPolynomial
namespace Submission.Lib.TorsionAbscissas
open WeierstrassCurve Polynomial
noncomputable section
variable {R K L : Type*} [CommRing R] [Field K] [Field L] [Algebra R L] [DecidableEq L]
def IsTorsionX (W : WeierstrassCurve R) (N : ℕ) (x : L) : Prop :=
  ∃ P : (W.map (algebraMap R L)).toAffine.Point, P ≠ 0 ∧ N • P = 0 ∧ P.xRep 0 = x
variable [Algebra R K] [Algebra K L] [IsScalarTower R K L]
theorem IsTorsionX.conjugate {W : WeierstrassCurve R} {N : ℕ} {x : L}
    (h : IsTorsionX W N x) (σ : Gal(L/K)) : IsTorsionX W N (σ x) := by
  obtain ⟨P,hP,hN,rfl⟩ := h
  let m := Affine.Point.map (W' := W.toAffine) σ.toAlgHom
  refine ⟨m P,fun e ↦ hP ((Affine.Point.map_injective _ ) (e.trans m.map_zero.symm)),
    (m.map_nsmul N P).symm.trans (hN ▸ m.map_zero),?_⟩
  cases P with
  | zero => exact (hP rfl).elim
  | some => rfl
omit [DecidableEq L] in
private theorem orbit_finite [IsGalois K L] (x : L) :
    (MulAction.orbit Gal(L/K) x).Finite := by
  let g := (minpoly K x).map (algebraMap K L)
  have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) x)
  refine (Polynomial.finite_setOfPred_isRoot ((hmon.map (algebraMap K L)).ne_zero)).subset ?_
  rintro y ⟨σ,rfl⟩
  change ((minpoly K x).map (algebraMap K L)).eval (σ x) = 0
  rw [eval_map,← aeval_def,aeval_algHom_apply,minpoly.aeval,map_zero]
variable [IsGalois K L] [IsIntegrallyClosed R] [IsFractionRing R K]
/-- A monic separable polynomial over the base contains every specified
geometric torsion abscissa as a root. -/
theorem torsion_polynomial (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [IsScalarTower R K L] [IsGalois K L] (W : WeierstrassCurve R)
    [W.IsElliptic] {N : ℕ} (hn : IsUnit (N:R)) (s : Finset L)
    (h : ∀ x ∈ s, IsTorsionX W N x) :
    ∃ f : R[X], f.Monic ∧ f.Separable ∧ ∀ x ∈ s, aeval x f = 0 := by
  classical
  let t : Finset L := s.biUnion fun x ↦ (orbit_finite (K := K) x).toFinset
  have eqmem (y : L) : y ∈ t ↔ ∃ x ∈ s, y ∈ MulAction.orbit Gal(L/K) x := by simp [t]
  have prop (y : L) (hy : y ∈ t) : IsTorsionX W N y := by
    obtain ⟨x,hx,σ,rfl⟩ := (eqmem _).mp hy
    exact (h x hx).conjugate σ
  obtain ⟨f,hm,hs,hf⟩ := equation_of_invariant_set (R := R) K t (fun σ y hy ↦ by
    obtain ⟨x,hx,τ,rfl⟩ := (eqmem _).mp hy
    exact (eqmem _).mpr ⟨x,hx,σ*τ,rfl⟩) (fun x hx ↦ by
    obtain ⟨P,_,hP,rfl⟩ := prop x hx
    exact integral_of_nsmul W hn P hP) (fun x hx y hy hxy ↦ by
    obtain ⟨P,hp,hP,rfl⟩ := prop x hx
    obtain ⟨Q,hq,hQ,rfl⟩ := prop y hy
    exact inverse_integral W hn hP hQ hp hq hxy)
  refine ⟨f,hm,hs,fun x hx ↦ ?_⟩
  have ht := (eqmem x).mpr ⟨x,hx,1,rfl⟩
  rw [aeval_def,← eval_map,hf,eval_prod]
  exact Finset.prod_eq_zero ht (by simp)
end
end Submission.Lib.TorsionAbscissas
