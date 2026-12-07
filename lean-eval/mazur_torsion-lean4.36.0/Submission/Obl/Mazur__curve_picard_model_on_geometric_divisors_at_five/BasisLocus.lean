import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.NonspecialLocus
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertIdeals
import Mathlib.RingTheory.Flat.LocallyFree
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
open Module
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R A T M : Type*} [CommRing R] [CommRing A] [CommRing T] [AddCommGroup M] [Module R M]
variable {n : ℕ}
def columns (v : Fin n → M) : (Fin n → R) →ₗ[R] M := (Pi.basisFun R (Fin n)).constr ℕ v
theorem columns_single (v : Fin n → M) (j : Fin n) :
    columns (R := R) v (Pi.single j 1) = v j := by
  have h : (Pi.single j (1 : R)) = Pi.basisFun R (Fin n) j := by
    ext i
    simp [Pi.basisFun_apply,Pi.single_apply]
  rw [h,columns, Basis.constr_basis]
variable (v : Fin n → M) [Module.Finite R M] [Module.Projective R M]
def basisLocus : Set (PrimeSpectrum R) :=
  {x | Function.Bijective ((columns (R := R) v).baseChange x.asIdeal.ResidueField)}
theorem mem_basisLocus (x : PrimeSpectrum R) : x ∈ basisLocus (R := R) v ↔
    Function.Surjective ((columns (R := R) v).baseChange x.asIdeal.ResidueField) ∧
      rankAtStalk M x = n := by
  let K := x.asIdeal.ResidueField
  let f := (columns (R := R) v).baseChange K
  have : Nontrivial R := ⟨0,1,fun h => x.asIdeal.one_notMem (h ▸ x.asIdeal.zero_mem)⟩
  have ha : finrank K (K ⊗[R] (Fin n → R)) = n := by rw [finrank_baseChange]; simp
  have hb : finrank K (K ⊗[R] M) = rankAtStalk M x := (rankAtStalk_eq x).symm
  constructor
  · intro h
    exact ⟨h.2, hb.symm.trans ((LinearEquiv.ofBijective f h).finrank_eq.symm.trans ha)⟩
  · rintro ⟨hs,hr⟩
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (ha.trans (hb.trans hr).symm)).mpr hs,hs⟩
theorem isOpen_basisLocus : IsOpen (basisLocus (R := R) v) := by
  have := Module.finitePresentation_of_projective R M
  convert! (ChartComplex.isOpen_fiber_surjective (columns (R := R) v)).inter
    ((Module.isLocallyConstant_rankAtStalk (R := R) (M := M)).isOpen_fiber n) using 1
  ext x
  exact mem_basisLocus (R := R) v x
theorem bijective_of_basisLocus (h : ∀ x, x ∈ basisLocus (R := R) v) : Function.Bijective (columns (R := R) v) := by
  apply Module.bijective_of_surjective_of_rankAtStalk_eq
  · exact ChartComplex.surjective_of_all_fibers _ (fun x => (h x).2)
  · intro I hI
    let x : PrimeSpectrum R := ⟨I,hI.isPrime⟩
    have : Nontrivial R := ⟨0,1,fun h => x.asIdeal.one_notMem (h ▸ x.asIdeal.zero_mem)⟩
    change rankAtStalk (Fin n → R) x = rankAtStalk M x
    rw [((mem_basisLocus (R := R) v x).mp (h x)).2,Module.rankAtStalk_eq_finrank_of_free]
    simp
variable [Algebra R A] [Algebra R T]
def quotientColumns (b : Fin n → A) (I : Ideal (T ⊗[R] A)) : Fin n → ((T ⊗[R] A) ⧸ I) :=
  fun j => Ideal.Quotient.mk I (1 ⊗ₜ[R] b j)
theorem based_iff_columns (b : Fin n → A) (I : Ideal (T ⊗[R] A)) :
    (∃ K : BasedIdeal R T b, K.val = I) ↔ Function.Bijective (columns (R := T) (quotientColumns b I)) := by
  let f := columns (R := T) (quotientColumns b I)
  constructor
  · rintro ⟨⟨J,e,he⟩,rfl⟩
    have h : (columns (R := T) (quotientColumns b J)) = e.symm.toLinearMap := by
      apply (Pi.basisFun T (Fin n)).ext
      intro j
      apply e.injective
      rw [LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
      rw [columns, Basis.constr_basis]
      ext i
      simpa only [Pi.basisFun_apply,Pi.single_apply,eq_comm,quotientColumns] using he j i
    rw [h]
    exact e.symm.bijective
  · intro hf
    let e := LinearEquiv.ofBijective f hf
    refine ⟨⟨I,e.symm,fun j i => ?_⟩,rfl⟩
    have hh : e (Pi.single j 1) = quotientColumns b I j := columns_single .. 
    change e.symm (quotientColumns b I j) i = _
    rw [← hh,LinearEquiv.symm_apply_apply]
    simp [Pi.single_apply, eq_comm]
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertChart
