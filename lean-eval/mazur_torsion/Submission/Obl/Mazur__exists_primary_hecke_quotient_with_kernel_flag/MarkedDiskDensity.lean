import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
import Submission.Lib.PrimeChartGenericFiber
import Submission.Lib.HeckeCuspDisk.JetProduct
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedDiskDensity
open CategoryTheory AlgebraicGeometry Limits PowerSeries
open Polynomial (aeval aeval_X)
open TensorProduct
open Submission.Lib.PrimeChartCusps Submission.Lib.PrimeChartGenericFiber Submission.Lib.HeckeCuspDisk
open Submission.Obl.Mazur__hecke_translate_unramified_stalk.MarkedRestriction
open ArithmeticCurve
open scoped PowerSeries Polynomial TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Algebra.toModule Ring.toIntAlgebra
variable (p : ℕ) [Fact p.Prime]
abbrev A := MarkedModularOrders.order (sourceParameter p)
abbrev diskRing (k : Type) [CommRing k] : k ⊗[ℤ] A p →ₐ[k] k⟦X⟧ :=
  AlgHom.liftEquiv ℤ k (A p) k⟦X⟧
    (((PowerSeries.map (Int.castRingHom k)).comp (IntegralModularDisk.disk p)).toIntAlgHom)
/-- On the rational or residual reciprocal chart the formal point of the
actual normalized order is given by extension of coefficients. -/
def disk (k : Type) [CommRing k] : testScheme (C (R := k)) ⟶ fiber p k :=
  testMap (diskRing p k).toRingHom (RingHom.ext (diskRing p k).commutes) ≫
    specialMark ℤ k (inclusion p 1)
theorem disk_fst (k : Type) [CommRing k] :
    (disk p k).left ≫ pullback.fst (model p).hom (scalarMap ℤ k) =
      Spec.map (CommRingCat.ofHom (PowerSeries.map (Int.castRingHom k))) ≫ ArithmeticCurve.disk p := by
  change (Spec.map _ ≫ (specialMark ℤ k (inclusion p 1)).left) ≫ _ = _
  rw [Category.assoc,specialMark_square,← Category.assoc,← Spec.map_comp]
  change Spec.map _ ≫ _ = Spec.map _ ≫ Spec.map _ ≫ _
  rw [← Category.assoc,← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change (1:k) • PowerSeries.map (algebraMap ℤ k) (IntegralModularDisk.disk p x) = _
  rw [one_smul]
  rfl
private theorem parameter_transcendental (k : Type) [Field k] :
    Transcendental k (PowerSeries.map (Int.castRingHom k) IntegralModularDisk.reciprocal) := by
  let t := PowerSeries.map (Int.castRingHom k) IntegralModularDisk.reciprocal
  have hlin : coeff 1 t = 1 := by rw [coeff_map, IntegralModularDisk.reciprocal_linear,map_one]
  have ht : t ≠ 0 := fun e ↦ one_ne_zero (hlin.symm.trans (by rw [e,map_zero]))
  have hc : constantCoeff t = 0 := by
    change constantCoeff (PowerSeries.map _ (X * _)) = 0
    rw [map_mul, PowerSeries.map_X,map_mul,constantCoeff_X,zero_mul]
  intro h
  obtain ⟨a,ha,b,hb⟩ := h.exists_ne_zero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr ht)
  have hh := congrArg PowerSeries.constantCoeff hb
  change constantCoeff (C a) = constantCoeff (t*b) at hh
  rw [constantCoeff_C,map_mul,hc,zero_mul] at hh
  exact ha hh
/-- Finiteness of the marked polynomial map forces injectivity over the
transcendental reduced parameter. -/
theorem diskRing_injective (k : Type) [Field k] [IsDomain (k ⊗[ℤ] A p)] :
    Function.Injective (diskRing p k) := by
  let g := (MarkedModularOrders.polynomialMap (sourceParameter p)).toIntAlgHom
  let i := (Algebra.TensorProduct.map (AlgHom.id k k) g).comp (polyEquivTensor' ℤ k).toAlgHom
  let v := diskRing p k
  obtain ⟨hfin,_⟩ := MarkedModularOrders.finite_orders (p := p)
  have fin : i.Finite := (RingHom.Finite.tensorProductMap (f := AlgHom.id ℤ k) (RingHom.Finite.id k)
    (g := g) hfin).comp (polyEquivTensor' ℤ k).toRingEquiv.finite
  have ev : v.comp i = aeval (PowerSeries.map (Int.castRingHom k) IntegralModularDisk.reciprocal) := by
    apply Polynomial.algHom_ext
    have hx : (polyEquivTensor' ℤ k) Polynomial.X = (1:k) ⊗ₜ[ℤ] Polynomial.X := by
      simp [polyEquivTensor_apply]
    change v ((Algebra.TensorProduct.map (AlgHom.id k k) g) ((polyEquivTensor' ℤ k) Polynomial.X)) = _
    rw [hx, Algebra.TensorProduct.map_tmul, aeval_X]
    change (1:k) • PowerSeries.map (algebraMap ℤ k)
      (IntegralModularDisk.disk p (MarkedModularOrders.polynomialMap (sourceParameter p) Polynomial.X)) = _
    rw [one_smul,IntegralModularDisk.disk_parameter]
    rfl
  let := i.toRingHom.toAlgebra
  have : Module.Finite k[X] (k ⊗[ℤ] A p) := fin
  apply (RingHom.injective_iff_ker_eq_bot v.toRingHom).mpr
  apply Ideal.eq_bot_of_under_eq_bot (R := k[X])
  exact (RingHom.injective_iff_ker_eq_bot (v.comp i).toRingHom).mp
    (ev ▸ transcendental_iff_injective.mp (parameter_transcendental k))
/-- The integral chart disk has dominant reduction over every coefficient
field on which the normalized projective curve is integral. -/
theorem dominant (k : Type) [Field k] [IsIntegral (fiber p k).left] : IsDominant (disk p k).left := by
  let j := specialMark ℤ k (inclusion p 1)
  have := open_inclusion p 1
  have : IsOpenImmersion ((baseChange k).map (inclusion p 1)).left :=
    MorphismProperty.overPullbackMap _ _ inferInstance
  have : IsOpenImmersion j.left := by dsimp [j,specialMark]; infer_instance
  let u : testScheme (C (R := k)) ⟶ affine k (k ⊗[ℤ] A p) :=
    testMap (diskRing p k).toRingHom (RingHom.ext (diskRing p k).commutes)
  have : Nonempty (affine k (k ⊗[ℤ] A p)).left := ⟨u.left (IsLocalRing.closedPoint k⟦X⟧)⟩
  have : IsIntegral (affine k (k ⊗[ℤ] A p)).left := isIntegral_of_isOpenImmersion j.left
  have : IsDomain (k ⊗[ℤ] A p) := (affine_isIntegral_iff _).mp this
  have : IsDominant u.left := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (((RingHom.injective_iff_ker_eq_bot (diskRing p k).toRingHom).mp (diskRing_injective p k)).le.trans bot_le)⟩
  have : IsDominant j.left := ⟨j.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  exact inferInstanceAs (IsDominant (u.left ≫ j.left))
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.MarkedDiskDensity
