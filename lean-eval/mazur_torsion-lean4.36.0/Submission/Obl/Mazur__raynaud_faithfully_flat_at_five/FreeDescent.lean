import Mathlib
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open TensorProduct Module
variable {R S M ι : Type*} [CommRing R] [CommRing S] [Nontrivial S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Finite (MaximalSpectrum R)] [Fintype ι]
/-- Over a semilocal ring, bases of the closed fibers of common size lift to
a generating family. An injective scalar extension on which the module is
free of this size detects linear independence of the lifts. -/
theorem free_of_residue_bases_of_baseChange
    (hinj : Function.Injective (algebraMap R S))
    (a : Basis ι S (S ⊗[R] M))
    (bases : ∀ P : MaximalSpectrum R,
      Nonempty (Basis ι (R ⧸ P.asIdeal) ((R ⧸ P.asIdeal) ⊗[R] M))) :
    Module.Free R M := by
  classical
  let b := fun P ↦ (bases P).some
  have hs := Ideal.pi_tensorProductMk_quotient_surjective M
    (fun P : MaximalSpectrum R ↦ P.asIdeal) (fun _ _ h ↦ MaximalSpectrum.isCoprime_of_ne h)
  choose v hv using fun i : ι ↦ hs (fun P ↦ b P i)
  have hred (P : MaximalSpectrum R) (i : ι) :
      (1 : R ⧸ P.asIdeal) ⊗ₜ[R] v i = b P i := congrFun (hv i) P
  have hspan : Submodule.span R (Set.range v) = ⊤ := by
    by_contra h
    obtain ⟨N, hN, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left h
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hN)
    let P : MaximalSpectrum R := ⟨I, hI⟩
    let L : M →ₗ[R] R ⧸ I := e.toLinearMap.comp N.mkQ
    have hzero : L.liftBaseChange (R ⧸ I) = 0 := by
      apply (b P).ext
      intro i
      rw [← hred P i]
      change L.liftBaseChange (R ⧸ I) (1 ⊗ₜ[R] v i) = 0
      rw [LinearMap.liftBaseChange_one_tmul]
      change e (N.mkQ (v i)) = 0
      rw [show N.mkQ (v i) = 0 from (Submodule.Quotient.mk_eq_zero N).mpr
        (hle (Submodule.subset_span ⟨i, rfl⟩)), map_zero]
    obtain ⟨z, hz⟩ := (e.surjective.comp N.mkQ_surjective) 1
    have he := DFunLike.congr_fun hzero (1 ⊗ₜ[R] z)
    rw [LinearMap.liftBaseChange_one_tmul] at he
    exact one_ne_zero (hz.symm.trans he)
  let f := TensorProduct.mk R S M 1
  have hspan' : Submodule.span S (Set.range (f ∘ v)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.baseChange_span, hspan, Submodule.baseChange_top]
  have hli : LinearIndependent S (f ∘ v) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan'.ge (finrank_eq_card_basis a).symm
  have hli' : LinearIndependent R (f ∘ v) :=
    hli.restrict_scalars (by simpa only [Algebra.smul_def, mul_one] using hinj)
  exact Module.Free.of_basis (Basis.mk (LinearIndependent.of_comp f hli') hspan.ge)
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
