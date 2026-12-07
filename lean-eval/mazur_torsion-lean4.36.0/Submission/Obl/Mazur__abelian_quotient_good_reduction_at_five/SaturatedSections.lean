import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.NormalTests
import Mathlib.RingTheory.Flat.Equalizer
namespace Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
open TensorProduct
universe u
/-- An integral algebra extension of a relatively normal DVR-algebra has
torsion-free cokernel when the extension is flat over the DVR. Clearing a
denominator in the extension makes it integral already in the generic fiber. -/
theorem torsionFree_cokernel_of_integral {R K C E : Type u} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [CommRing C] [CommRing E]
    [Algebra R C] [Algebra R E] [Algebra C E] [IsScalarTower R C E]
    [IsIntegrallyClosedIn C (C ⊗[R] K)] [Algebra.IsIntegral C E] [Module.Flat R E]
    (hf : Function.Injective (algebraMap C E)) :
    Module.IsTorsionFree R (E ⧸ LinearMap.range (IsScalarTower.toAlgHom R C E).toLinearMap) := by
  let f := IsScalarTower.toAlgHom R C E
  let N := LinearMap.range f.toLinearMap
  let φ := Algebra.TensorProduct.map (R := R) (Algebra.ofId C E) (AlgHom.id R K)
  have : Module.Flat R K := IsLocalization.flat K (nonZeroDivisors R)
  have hφ : Function.Injective φ :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := K) f.toLinearMap hf
  have hi := Algebra.TensorProduct.includeLeft_injective (S := R) (A := E) (B := K)
    (IsFractionRing.injective R K)
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x hx
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  obtain ⟨y, rfl⟩ := N.mkQ_surjective x
  have hy : r • y ∈ N := N.ker_mkQ ▸ (show r • y ∈ LinearMap.ker N.mkQ by
    rw [LinearMap.mem_ker, map_smul, hx])
  obtain ⟨a, ha : f a = r • y⟩ := hy
  let d := (algebraMap R K r)⁻¹
  have hd : algebraMap R K r * d = 1 := mul_inv_cancel₀ (by simpa using (IsFractionRing.injective R K).ne hr)
  have hφa : φ (a ⊗ₜ[R] d) = y ⊗ₜ[R] 1 := by
    change f a ⊗ₜ[R] d = _
    rw [ha, TensorProduct.smul_tmul, Algebra.smul_def, hd]
  have hint : IsIntegral C (a ⊗ₜ[R] d) := (isIntegral_algHom_iff φ hφ).mp (hφa ▸
    (Algebra.IsIntegral.isIntegral (R := C) y).map
      (Algebra.TensorProduct.includeLeft : E →ₐ[C] E ⊗[R] K))
  obtain ⟨b, hb⟩ := (IsIntegralClosure.isIntegral_iff (A := C)).mp hint
  apply (Submodule.Quotient.mk_eq_zero N).mpr
  refine ⟨b, hi ?_⟩
  exact (congrArg φ hb).trans hφa
/-- Flatness of the cokernel makes the inclusion of algebras universally injective
on the underlying modules. -/
theorem tensor_injective_of_flat_cokernel {R C E : Type u} [CommRing R] [CommRing C] [CommRing E]
    [Algebra R C] [Algebra R E] (a : C →ₐ[R] E) (ha : Function.Injective a)
    [Module.Flat R (E ⧸ LinearMap.range a.toLinearMap)] (L : Type u) [CommRing L] [Algebra R L] :
    Function.Injective (Algebra.TensorProduct.map a (AlgHom.id R L)) := by
  let f := a.toLinearMap
  let N := LinearMap.range f
  have hex : Function.Exact f N.mkQ := LinearMap.exact_iff.mpr N.ker_mkQ
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat N.mkQ N.mkQ_surjective f ha hex L
  intro x y h
  apply (TensorProduct.comm R C L).injective
  apply hinj
  rw [LinearMap.lTensor_comm, LinearMap.lTensor_comm]
  exact congrArg (TensorProduct.comm R E L) h
/-- The inclusion stays injective after tensoring with any algebra over the
DVR, in particular after passage to geometric fibers. -/
theorem tensor_injective_of_integral {R K C E : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing C] [CommRing E] [Algebra R C] [Algebra R E] [Algebra C E] [IsScalarTower R C E]
    [IsIntegrallyClosedIn C (C ⊗[R] K)] [Algebra.IsIntegral C E] [Module.Flat R E]
    (hf : Function.Injective (algebraMap C E)) (L : Type u) [CommRing L] [Algebra R L] :
    Function.Injective (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R C E) (AlgHom.id R L)) := by
  have := torsionFree_cokernel_of_integral (R := R) (K := K) hf
  exact tensor_injective_of_flat_cokernel _ hf L
end Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five
