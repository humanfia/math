import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.FiniteChart
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.ReciprocalChart
import Submission.Obl.Mazur__hecke_translate_unramified_stalk.DivisionCoordinates
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open AlgebraicGeometry CategoryTheory Polynomial
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open scoped TensorProduct
universe u
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra AddCommGroup.toIntModule
attribute [local instance 2100] Algebra.toModule
variable {k : Type u} [Field k]
def componentMap (p : ℕ) (Q : k[X]) (side : Bool) : polynomialGluing p Q →ₐ[k] k[X] :=
  (if side then AlgHom.snd k k[X] k[X] else AlgHom.fst k k[X] k[X]).comp (polynomialGluing p Q).val
theorem componentMap_surjective (p : ℕ) (Q : k[X]) (hQ : Q ∣ X-X^(p*p))
    (side : Bool) : Function.Surjective (componentMap p Q side) := by
  cases side
  · intro z
    exact ⟨⟨(z,z.comp (X^p)),(mem_polynomialGluing p Q _).mpr (by simp)⟩,rfl⟩
  · intro z
    have hz : Q ∣ z - z.comp (X^(p*p)) := by
      have H := Polynomial.sub_dvd_eval_sub (X : k[X]) (X^(p*p)) (z.map C)
      rw [Polynomial.eval_map,Polynomial.eval_map] at H
      change X-X^(p*p) ∣ z.comp X - z.comp (X^(p*p)) at H
      rw [comp_X] at H
      exact hQ.trans H
    refine ⟨⟨(z.comp (X^p),z),(mem_polynomialGluing p Q _).mpr ?_⟩,rfl⟩
    change Q ∣ z - (z.comp (X^p)).comp (X^p)
    rwa [Polynomial.comp_assoc,pow_comp,X_comp,←pow_mul]
theorem componentMap_cover (p : ℕ) (Q : k[X]) (hQ : Q ∣ X-X^(p*p))
    (z : PrimeSpectrum (polynomialGluing p Q)) :
    ∃ s : Bool, z ∈ Set.range (PrimeSpectrum.comap (componentMap p Q s).toRingHom) := by
  let A := polynomialGluing p Q
  let l := (componentMap p Q false).toRingHom
  let r := (componentMap p Q true).toRingHom
  have H (s : Bool) (hk : RingHom.ker (componentMap p Q s).toRingHom ≤ z.asIdeal) :
      z ∈ Set.range (PrimeSpectrum.comap (componentMap p Q s).toRingHom) := by
    rw [range_comap_of_surjective _ _ (componentMap_surjective p Q hQ s)]
    exact hk
  by_cases hl : RingHom.ker l ≤ z.asIdeal
  · exact ⟨false,H false hl⟩
  · obtain ⟨a,ha,ha'⟩ := IsConcreteLE.not_le_iff_exists.mp hl
    refine ⟨true,H true (fun b hb ↦ (z.isPrime.mem_or_mem ?_).resolve_left ha')⟩
    have eq : a*b=0 := Subtype.ext (Prod.ext
      (show a.val.1*b.val.1=0 by rw [show a.val.1=0 from ha,zero_mul])
      (show a.val.2*b.val.2=0 by rw [show b.val.2=0 from hb,mul_zero]))
    exact eq.symm ▸ z.asIdeal.zero_mem
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
def affineAlgMap (f : R →ₐ[k] S) : affine k S ⟶ affine k R :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext f.comp_algebraMap))
/-- The k-morphisms from the two affine components, over either marked chart. -/
def chartComponents (p : ℕ) [Fact p.Prime] {k : Type} [Field k] (c : Fin 2)
    {Q : k[X]} (e : k ⊗[ℤ] chartOrder p c ≃ₐ[k] polynomialGluing p Q) (s : Bool) :
    affine k k[X] ⟶ affine k (k ⊗[ℤ] chartOrder p c) :=
  affineAlgMap ((componentMap p Q s).comp e.toAlgHom)
theorem chartComponents_closed (p : ℕ) [Fact p.Prime] {k : Type} [Field k] (c : Fin 2)
    {Q : k[X]} (e : k ⊗[ℤ] chartOrder p c ≃ₐ[k] polynomialGluing p Q)
    (hQ : Q ∣ X-X^(p*p)) (s : Bool) : IsClosedImmersion (chartComponents p c e s).left :=
  IsClosedImmersion.spec_of_surjective _ ((componentMap_surjective p Q hQ s).comp e.surjective)
theorem chartComponents_cover (p : ℕ) [Fact p.Prime] {k : Type} [Field k] (c : Fin 2)
    {Q : k[X]} (e : k ⊗[ℤ] chartOrder p c ≃ₐ[k] polynomialGluing p Q)
    (hQ : Q ∣ X-X^(p*p)) (y : PrimeSpectrum (k ⊗[ℤ] chartOrder p c)) :
    ∃ s : Bool, y ∈ Set.range (chartComponents p c e s).left := by
  let z := PrimeSpectrum.comap e.symm.toRingHom y
  obtain ⟨s,w,hw⟩ := componentMap_cover p Q hQ z
  refine ⟨s,w,?_⟩
  change PrimeSpectrum.comap ((componentMap p Q s).toRingHom.comp e.toRingHom) w = _
  rw [PrimeSpectrum.comap_comp_apply,hw]
  exact (PrimeSpectrum.comapEquiv e.toRingEquiv).symm_apply_apply y
/-- The reciprocal conductor polynomial also divides the fixed-locus equation. -/
theorem reciprocal_fixed_dvd {p : ℕ} (hp : p.Prime) {Q : k[X]} (hQ : Q ∣ X^(p*p-1)-1) :
    Q ∣ X-X^(p*p) := by
  have h := hp.two_le
  have hpos : 0 < p*p := by positivity
  have he : p*p-1+1=p*p := by omega
  have eq : (X^(p*p-1)-1)*(-X) = (X-X^(p*p) : k[X]) := by
    rw [← he, Nat.add_sub_cancel, pow_succ]
    ring
  exact eq ▸ dvd_mul_of_dvd_left hQ _
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
