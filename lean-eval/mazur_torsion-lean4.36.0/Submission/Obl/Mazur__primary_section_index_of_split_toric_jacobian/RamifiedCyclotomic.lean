import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.OddCongruence
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.PrimeLocalTangent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open IsLocalRing AlgebraicGeometry CategoryTheory MonObj GrpObj
open scoped TensorProduct CategoryTheory.Obj
universe u
noncomputable section
variable {R C : Type u} [CommRing R] [CommRing C] [Algebra R C]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [CharZero R]
  [Module.Finite R C] [Algebra.Etale R C]
/-- An étale finite algebra over a characteristic-zero unramified local base
has no nontrivial roots of unity of odd residue-prime order. -/
theorem odd_root_eq_one_etale (ℓ : ℕ) (hp : ℓ.Prime) (ho : 2 < ℓ)
    (hm : maximalIdeal R = Ideal.span {(ℓ : R)}) (c : C) (hc : c^ℓ = 1) : c = 1 := by
  have : Fact ℓ.Prime := ⟨hp⟩
  let k := ResidueField R
  have : CharP k ℓ := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (residue R)]
    exact (residue_eq_zero_iff _).mpr (hm.symm ▸ Ideal.subset_span (Set.mem_singleton (ℓ : R))))
  let D := k ⊗[R] C
  let j : C →ₐ[R] D := Algebra.TensorProduct.includeRight
  have hz : j (c-1) = 0 := by
    rcases subsingleton_or_nontrivial D with hD | hD
    · exact Subsingleton.elim ..
    have : CharP D ℓ := (Algebra.charP_iff k D ℓ).mp inferInstance
    have : Algebra.Etale k D := inferInstanceAs (Algebra.Etale k (k ⊗[R] C))
    have := Submission.Lib.AbelianHomExtension.isReduced_of_smooth k D
    apply IsNilpotent.eq_zero
    exact ⟨ℓ, by rw [map_sub, map_one, sub_pow_char, ← map_pow, hc, map_one, one_pow, sub_self]⟩
  have hj : c - 1 ∈ (maximalIdeal R).map (algebraMap R C) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor C (maximalIdeal R)).injective
    rw [map_zero, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
    exact hz
  rw [hm, Ideal.map_span, Set.image_singleton, map_natCast, Ideal.mem_span_singleton] at hj
  obtain ⟨b, hb⟩ := hj
  have := HasUniqueDiv.of_isTorsionFree R C
  apply eq_one_of_prime_order_congruence ℓ hp ho _ c ⟨b, by rw [nsmul_eq_mul, ← hb]; abel⟩ hc
  intro x hx
  have eq := (maximalIdeal R).iInf_pow_smul_eq_bot_of_isLocalRing (M := C) (maximalIdeal.isMaximal R).ne_top
  apply eq.le
  apply (Submodule.mem_iInf _).mpr
  intro n
  obtain ⟨w, hw⟩ := hx n
  rw [hw, ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  apply Submodule.smul_mem_smul _ (Submodule.mem_top : w ∈ (⊤ : Submodule R C))
  exact Ideal.pow_mem_pow (hm.symm ▸ Ideal.subset_span (Set.mem_singleton (ℓ : R))) n
variable {K : Type u} [Field K] [CharZero K] {V : ValuationSubring K} [IsNoetherianRing V]
  {X Y : Over (Spec (.of V))} [GrpObj X] [GrpObj Y] (h : X ⟶ Y) [IsMonHom h]
  [AlgebraicGeometry.IsFinite h.left] [Flat h.left] [Surjective h.left]
/-- A finite flat isogeny with a generically cyclotomic kernel of odd prime
order cannot be étale over a DVR with that prime as uniformizer. -/
theorem not_etale_of_odd_cyclotomic (ℓ : ℕ) (hp : ℓ.Prime) (ho : 2 < ℓ)
    (hm : maximalIdeal V = Ideal.span {(ℓ : V)})
    (κ : CyclotomicKernel ((generic K).map h) ℓ) : ¬ Etale h.left := by
  intro he
  obtain ⟨P⟩ := exists_fiberPresentation h 1
  have hP := MorphismProperty.of_isPullback (P := @Etale) P.square he
  have : Algebra.Etale V P.ring := RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hP)
  have := P.flat
  have := P.finite
  have : Module.Free V P.ring := Module.free_of_flat_of_isLocalRing
  let L := AlgebraicClosure K
  have : NeZero ℓ := ⟨hp.ne_zero⟩
  have : NeZero (ℓ : L) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L ℓ
  obtain ⟨g, hg, hn⟩ := exists_integral_root_of_generic P κ hζ.toRootsOfUnity
    (fun e ↦ hζ.ne_one hp.one_lt (congrArg (fun t : rootsOfUnity ℓ L ↦ t.val.val) e))
  exact hn (odd_root_eq_one_etale ℓ hp ho hm g hg)
section
variable {A B : Over (Spec (.of ℚ))} [GrpObj A] [GrpObj B]
  (g : A ⟶ B) [IsMonHom g] [AlgebraicGeometry.IsFinite g.left] [Etale g.left] [Surjective g.left]
  {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L] [IsGalois ℚ L]
/-- The geometric Galois character of a rational isogeny detects
non-étaleness on every finite flat model at the odd residual prime. -/
theorem FiniteFlatModel.ramified_at_odd_prime {ℓ : ℕ} [hp : Fact ℓ.Prime] (ho : 2 < ℓ)
    (χ : (geometricMap g L).ker ≃* rootsOfUnity ℓ L) (hc : IsCyclotomic g χ)
    (N : FiniteFlatModel g (primeLocalRing ℓ)) : ¬ Etale N.isogeny.hom.hom.left := by
  have := N.finite
  have := N.flat
  have := N.surjective
  have := primeLocalRing_dvr ℓ
  have : NeZero ℓ := ⟨hp.out.ne_zero⟩
  obtain ⟨κ, -⟩ := exists_cyclotomicKernel χ hc
  exact not_etale_of_odd_cyclotomic N.isogeny.hom.hom ℓ hp.out ho (maximalIdeal_primeLocalRing ℓ)
    (N.genericKernel κ)
end
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
