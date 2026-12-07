import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.OddAffineTorsion
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GenericCosets
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.OddConstantAlgebra
open IsLocalRing WithConv Kummer
open scoped TensorProduct
universe u
noncomputable section
variable {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A]
  {ι : Type*} [Finite ι]
/-- Distinct residue sections separate all integral coordinates by the Chinese remainder theorem. -/
theorem surjective_evaluation (s : ι → A →ₐ[R] R)
    (sep : ∀ i j, i ≠ j → ∃ a, residue R (s i a) ≠ residue R (s j a)) :
    Function.Surjective (AlgHom.pi s) := by
  let I (i : ι) := RingHom.ker (s i).toRingHom
  have hc : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    obtain ⟨a,ha⟩ := sep i j hij
    have hu : IsUnit (s i a - s j a) :=
      (residue_ne_zero_iff_isUnit _).mp (by rwa [map_sub, sub_ne_zero])
    have h₁ : algebraMap R A (s i a) - a ∈ I i := by
      change (s i) _ = 0
      simp
    have h₂ : a - algebraMap R A (s j a) ∈ I j := by
      change (s j) _ = 0
      simp
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply Ideal.eq_top_of_isUnit_mem _ _ (hu.map (algebraMap R A))
    rw [map_sub]
    rw [← sub_add_sub_cancel (algebraMap R A (s i a)) a (algebraMap R A (s j a))]
    exact Submodule.add_mem_sup h₁ h₂
  intro t
  obtain ⟨a,ha⟩ := Ideal.pi_quotient_surjective hc (fun i ↦ Ideal.Quotient.mk (I i) (algebraMap R A (t i)))
  refine ⟨a, funext fun i ↦ ?_⟩
  have e := Ideal.Quotient.eq.mp (ha i)
  change (s i) (a - algebraMap R A (t i)) = 0 at e
  simpa [sub_eq_zero] using e
variable {K L : Type u} [Field K] [Field L] [Algebra K L] {V : ValuationSubring K}
  [Algebra V L] [IsScalarTower V K L]
/-- An exponent killing all geometric points of a generically étale flat group kills its
points on every test algebra, including square-zero thickenings of the special fiber. -/
theorem killed_on_algebras {B : Type u} [CommRing B] [HopfAlgebra V B] [Module.Flat V B]
    [Algebra.Etale K (K ⊗[V] B)] [IsAlgClosed L] (n : ℕ)
    (hpow : ∀ x : WithConv (B →ₐ[V] L), x^n = 1)
    {D : Type u} [CommRing D] [Algebra V D] (x : WithConv (B →ₐ[V] D)) : x^n = 1 := by
  let u := toConv (AlgHom.id V B)
  have hu : u^n = 1 := by
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    apply generic_evaluation_ext (R := V) (K := K) (L := L)
    intro t
    let f := postCharacter (A := B) t
    have e : f (u^n) = f 1 := (map_pow f u n).trans ((hpow (f u)).trans f.map_one.symm)
    exact congrArg (fun w : WithConv (B →ₐ[V] L) ↦ w.ofConv a) e
  let f := postCharacter (A := B) x.ofConv
  have hx : f u = x := WithConv.ext (AlgHom.ext fun _ ↦ rfl)
  rw [← hx, ← map_pow, hu, map_one]
variable {B : Type u} [CommRing B] [HopfAlgebra V B] [Module.Finite V B] [Module.Free V B]
  [Algebra.Etale K (K ⊗[V] B)] [IsAlgClosed L] [IsGalois K L] [IsNoetherianRing V] [CharZero K]
/-- A generically étale finite flat group killed by an odd unramified residue prime
has split étale integral coordinates if Galois fixes all its geometric points. -/
theorem etale_of_fixed_points (ℓ : ℕ) (hp : ℓ.Prime) (ho : 2 < ℓ)
    (hm : maximalIdeal V = Ideal.span {(ℓ : V)})
    (hpow : ∀ x : WithConv (B →ₐ[V] L), x ^ ℓ = 1)
    (hfix : ∀ (s : B →ₐ[V] L) (g : Gal(L/K)) a, g (s a) = s a) : Algebra.Etale V B := by
  let J := B →ₐ[V] V
  let E := K ⊗[V] B
  let Y := B →ₐ[V] L
  have : Finite Y := Finite.of_equiv (E →ₐ[K] L) (AlgHom.liftEquiv V K B L).symm
  have hi : Function.Injective (algebraMap V L) := by
    rw [IsScalarTower.algebraMap_eq V K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective V K)
  let j := postCharacter (A := B) (Algebra.ofId V L)
  have hj : Function.Injective j := postCharacter_injective _ hi
  have : Finite J := Finite.of_injective (fun s : J ↦ (Algebra.ofId V L).comp s)
    (fun s t h ↦ AlgHom.ext fun a ↦ hi (DFunLike.congr_fun h a))
  let u : B →ₐ[V] (J → V) := AlgHom.pi id
  let red := postCharacter (A := B) (Algebra.ofId V (ResidueField V))
  have hr : Function.Injective red := by
    apply (injective_iff_map_eq_one red).mpr
    intro s hs
    apply odd_prime_character_of_trivial_reduction ℓ hp ho hm s
    · apply hj
      rw [map_pow, hpow, map_one]
    · intro a
      exact congrArg (fun z : WithConv (B →ₐ[V] ResidueField V) ↦ z.ofConv a) (hs.trans red.map_one.symm)
  have onto : Function.Surjective u := by
    apply surjective_evaluation
    intro i j hij
    by_contra! hu
    exact hij (congrArg ofConv (hr (show red (toConv i) = red (toConv j) from WithConv.ext (AlgHom.ext hu))))
  have inj : Function.Injective u := by
    intro b c h
    apply generic_evaluation_ext (R := V) (K := K) (L := L)
    intro z
    obtain ⟨s, hs⟩ := character_of_fixed z (hfix z)
    rw [← hs]
    exact congrArg (algebraMap V L) (congrFun h s)
  exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective u ⟨inj, onto⟩).symm
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.OddConstantAlgebra
