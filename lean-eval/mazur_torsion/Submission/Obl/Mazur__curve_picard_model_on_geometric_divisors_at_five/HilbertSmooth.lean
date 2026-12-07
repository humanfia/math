import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertLifting
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open Module Polynomial
open scoped TensorProduct
noncomputable section
variable {R A T : Type*} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
variable (a : A) (n : ℕ)
/-- The powers of the chosen coordinate on the affine scheme. -/
def powers : Fin n → A := fun j => a ^ j.val
variable {I : Ideal T}
theorem lift_powers [Nontrivial T] [Algebra.FormallySmooth R A] (hn : IsNilpotent I)
    (p : Point R (powers a n) (T ⧸ I)) :
    ∃ q : Point R (powers a n) T, q.map _ (Ideal.Quotient.mkₐ R I) = p := by
  choose c hc using fun i => Ideal.Quotient.mk_surjective (p.coeff (a ^ n) i)
  let P : T[X] := X ^ n - ∑ j : Fin n, C (c j) * X ^ j.val
  have hm : P.Monic := monic_X_pow_sub (degree_sum_fin_lt c)
  have hd : P.natDegree = n := by
    apply natDegree_eq_of_degree_eq_some
    rw [show P = _ from rfl, degree_sub_eq_left_of_degree_lt, degree_X_pow]
    simpa only [degree_X_pow] using degree_sum_fin_lt c
  let e : Basis (Fin n) T (AdjoinRoot P) := (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)
  have heb (i : Fin n) : e i = AdjoinRoot.root P ^ i.val := by
    rw [show e = _ from rfl, Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  let s : T →ₐ[R] p.Quot := (IsScalarTower.toAlgHom R (T ⧸ I) p.Quot).comp (Ideal.Quotient.mkₐ R I)
  have hs (t : T) : s t = algebraMap (T ⧸ I) p.Quot (Ideal.Quotient.mk I t) := rfl
  have hroot : P.eval₂ s.toRingHom (p.quotientMap a) = 0 := by
    change (eval₂RingHom s.toRingHom (p.quotientMap a)) P = 0
    rw [show P = _ from rfl, map_sub, map_sum, map_pow, sub_eq_zero]
    simp only [map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C]
    change p.quotientMap a ^ n = ∑ j, s (c j) * p.quotientMap a ^ j.val
    simp_rw [hs, hc, ← Algebra.smul_def]
    have h := (p.reconstruct (p.quotientMap (a ^ n))).symm
    rw [p.coordinates_fromA] at h
    simpa only [powers, map_pow] using h
  let g := AdjoinRoot.liftAlgHom P s (p.quotientMap a) hroot
  apply lift_of_algebra p e g _ _ hn
  · intro t
    exact AdjoinRoot.liftAlgHom_of P _ _ _ t
  · intro i
    rw [heb, map_pow, powers, map_pow]
    exact congrArg (· ^ i.val) (AdjoinRoot.liftAlgHom_root P _ _ _)
theorem formallySmooth_powers [Algebra.FormallySmooth R A] :
    Algebra.FormallySmooth R (CoordinateRing R (powers a n)) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro T _ _ I hI f
  cases subsingleton_or_nontrivial T with
  | inl ht =>
    exact ⟨AlgHom.ofLinearMap (0 : CoordinateRing R (powers a n) →ₗ[R] T)
      (Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _), Subsingleton.elim _ _⟩
  | inr ht =>
    obtain ⟨p, hp⟩ := lift_powers a n ⟨2,hI⟩ (homEquiv f)
    refine ⟨classify p, homEquiv.injective ?_⟩
    rw [← hp]
    ext x i
    change Ideal.Quotient.mk I (classify p ((universal _).coeff x i)) = _
    rw [show classify p ((universal _).coeff x i) = p.coeff x i from classify_coord p x i]
    rfl
theorem smooth_powers [IsNoetherianRing R] [Algebra.Smooth R A] :
    Algebra.Smooth R (CoordinateRing R (powers a n)) := by
  exact ⟨formallySmooth_powers a n, Algebra.FinitePresentation.of_finiteType.mp (finiteType _)⟩
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
