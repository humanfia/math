import Submission.Lib.FiniteCurveDescent.OrbitPolynomial
import Submission.Lib.FiniteCurveDescent.CurveFiber
import Submission.Lib.FiniteCurveDescent.FiberFlatness
namespace Submission.Lib.FiniteCurveDescent
noncomputable section
open Polynomial
open scoped TensorProduct nonZeroDivisors
variable (R A D S : Type*) [CommRing R] [CommRing A] [CommRing D] [CommRing S]
  [Algebra R A] [Algebra R D] [Algebra R S] [Algebra D S] [Algebra A S]
  [IsScalarTower R A S] [IsScalarTower R D S]
/-- A geometric fiber of the intermediate order is a finite closed subscheme of the
unramified parameter curve. -/
theorem exists_generator_fiber (k : Type*) [Field k] [IsAlgClosed k] [Algebra R k]
    [Algebra A k] [IsScalarTower R A k] [Module.Finite A S]
    [Module.Finite D S] [Algebra.FormallyUnramified D S] [IsDedekindDomain (D ⊗[R] k)] :
    ∃ x : k ⊗[A] S, Function.Surjective (aeval (R := k) x) := by
  let U := D ⊗[R] k
  let T := U ⊗[D] S
  let E := k ⊗[A] S
  let e := ((Algebra.TensorProduct.comm D U S).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange R D S S k).toRingEquiv).trans
    (Algebra.TensorProduct.comm R S k).toRingEquiv
  let q := Algebra.TensorProduct.mapOfCompatibleSMul A R k k S
  let f : T →+* E := q.toRingHom.comp e.toRingHom
  have hf : Function.Surjective f :=
    (Algebra.TensorProduct.mapOfCompatibleSMul_surjective A R k k S).comp e.surjective
  let := (f.comp (algebraMap U T)).toAlgebra
  let g : T →ₐ[U] E := { f with commutes' _ := rfl }
  have : Module.Finite U E := Module.Finite.of_surjective g.toLinearMap hf
  have : Algebra.FormallyUnramified U E := Algebra.FormallyUnramified.of_surjective g hf
  exact exists_generator_of_unramified U E
section Descent
/-- Faithfully flat descent of integral closedness in the total ring of fractions.
This applies to disconnected fibers. -/
theorem integrallyClosed_of_faithfullyFlat (B T : Type*) [CommRing B] [CommRing T]
    [Algebra B T] [Module.FaithfullyFlat B T] [IsIntegrallyClosed T] : IsIntegrallyClosed B := by
  let f := algebraMap B T
  have hd : B⁰ ≤ T⁰.comap f := by
    intro d hd
    apply mem_nonZeroDivisors_iff_left.mpr
    intro t ht
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T) hd
    simpa only [Algebra.smul_def, mul_zero] using ht
  let F : FractionRing B →+* FractionRing T := IsLocalization.map _ f hd
  have hF (b : B) : F (algebraMap B _ b) = algebraMap T _ (f b) := IsLocalization.map_eq hd b
  refine (isIntegrallyClosed_iff (FractionRing B)).2 fun {x} hx ↦ ?_
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (FractionRing T)).1 ‹IsIntegrallyClosed T›
    (IsIntegral.map_of_comp_eq f F (RingHom.ext fun b ↦ (hF b).symm) hx)
  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj B⁰ x
  have had : f n = f d * a := by
    apply IsFractionRing.injective T (FractionRing T)
    rw [map_mul, ha, ← hF, ← hF, mul_comm, ← map_mul, hnd]
  have hmem : n ∈ ((Ideal.span {(d : B)}).map f).comap f := by
    change f n ∈ (Ideal.span {(d : B)}).map f
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
    exact ⟨a, had⟩
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  refine ⟨b, (IsLocalization.map_units (FractionRing B) d).mul_left_inj.mp ?_⟩
  rw [← map_mul, hnd, hb, mul_comm]
/-- For a faithfully flat cover the geometric fiber inherits reducedness and normality
from the fiber upstairs. -/
theorem reduced_normal_fiber_of_faithfullyFlat (R k B T : Type*) [CommRing R] [CommRing k]
    [CommRing B] [CommRing T] [Algebra R k] [Algebra R B] [Algebra R T] [Algebra B T]
    [IsScalarTower R B T] [Module.FaithfullyFlat B T]
    [IsReduced (k ⊗[R] T)] [IsIntegrallyClosed (k ⊗[R] T)] :
    IsReduced (k ⊗[R] B) ∧ IsIntegrallyClosed (k ⊗[R] B) := by
  let U := B ⊗[R] k
  let V := U ⊗[B] T
  let e := ((Algebra.TensorProduct.comm B U T).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange R B T T k).toRingEquiv).trans
    (Algebra.TensorProduct.comm R T k).toRingEquiv
  have : IsReduced V := isReduced_of_injective e e.injective
  have : IsIntegrallyClosed V := IsIntegrallyClosed.of_equiv e.symm
  have : IsReduced U := isReduced_of_injective (algebraMap U V) (FaithfulSMul.algebraMap_injective U V)
  have := integrallyClosed_of_faithfullyFlat U V
  let c := (Algebra.TensorProduct.comm R k B).toRingEquiv
  exact ⟨isReduced_of_injective c c.injective, IsIntegrallyClosed.of_equiv c.symm⟩
end Descent
end
end Submission.Lib.FiniteCurveDescent
