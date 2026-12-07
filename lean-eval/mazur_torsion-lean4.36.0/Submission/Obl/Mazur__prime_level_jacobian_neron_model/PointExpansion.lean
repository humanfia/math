import Mathlib
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open Algebra IsLocalRing MvPolynomial
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A]
/-- Center the polynomial coordinates at the given section. -/
private def shiftVariables {σ : Type*} (w : σ → R) : MvPolynomial σ R ≃ₐ[R] MvPolynomial σ R :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + C (w i)) (aeval fun i ↦ X i - C (w i))
    (by ext; simp) (by ext; simp)
/-- On an étale coordinate chart, lift the section into the ring of formal
series in the differences of the coordinates from their section values. -/
theorem etale_section_expansion (n : ℕ) [Algebra (MvPolynomial (Fin n) R) A]
    [IsScalarTower R (MvPolynomial (Fin n) R) A] [Etale (MvPolynomial (Fin n) R) A]
    (s : A →ₐ[R] R) : ∃ e : A →ₐ[R] MvPowerSeries (Fin n) R,
      e.toRingHom.Flat ∧ MvPowerSeries.constantCoeff.comp e.toRingHom = s.toRingHom := by
  let P := MvPolynomial (Fin n) R
  let B := MvPowerSeries (Fin n) R
  let c := MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin n) (R := R)
  let w (j : Fin n) := s (algebraMap P A (X j))
  let a := shiftVariables w
  let f := c.comp a.toRingHom
  have hflat : f.Flat := by
    let v := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) R).toRingEquiv
    have hv : v.toRingHom.comp c = algebraMap P (AdicCompletion (idealOfVars (Fin n) R) P) :=
      RingHom.ext fun x ↦ MvPowerSeries.toAdicCompletion_coe x
    have hc : c.Flat := (RingHom.Flat.comp_iff_of_bijective_left (g := v.toRingHom) v.bijective).mp
      (hv ▸ RingHom.flat_algebraMap_iff.mpr inferInstance)
    exact (RingHom.Flat.of_bijective a.bijective).comp hc
  let : Algebra P B := f.toAlgebra
  have : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change MvPowerSeries.C x = c (a (C x))
    rw [show a (C x) = C x from a.commutes x]
    exact (MvPolynomial.coe_C x).symm
  let I : Ideal B := Ideal.span (Set.range MvPowerSeries.X)
  let b₀ := (Ideal.Quotient.mk I).comp (MvPowerSeries.C.comp s.toRingHom)
  have comm : b₀.comp (algebraMap P A) = (Ideal.Quotient.mk I).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change Ideal.Quotient.mk I (MvPowerSeries.C (s (algebraMap P A (C x)))) =
        Ideal.Quotient.mk I (f (C x))
      rw [show algebraMap P A (C x) = algebraMap R A x from
        (IsScalarTower.algebraMap_apply R P A x).symm, s.commutes]
      simp only [Algebra.algebraMap_self_apply]
      exact congrArg (Ideal.Quotient.mk I) (IsScalarTower.algebraMap_apply R P B x)
    · intro j
      change Ideal.Quotient.mk I (MvPowerSeries.C (w j)) = Ideal.Quotient.mk I (c (a (X j)))
      have hx : Ideal.Quotient.mk I (MvPowerSeries.X j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
      simp [c, a, shiftVariables, hx]
  let b : A →ₐ[P] B ⧸ I := ⟨b₀, DFunLike.congr_fun comm⟩
  obtain ⟨l, hl⟩ := FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete b
  let : Algebra A B := l.toRingHom.toAlgebra
  have : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq fun x ↦ (l.commutes x).symm
  have : Module.Flat P B := hflat
  have : Module.Flat A B := FormallyUnramified.flat_of_restrictScalars P A B
  refine ⟨l.restrictScalars R, ‹Module.Flat A B›, ?_⟩
  let γ := MvPowerSeries.constantCoeff (σ := Fin n) (R := R)
  have hI : I ≤ RingHom.ker γ := Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact MvPowerSeries.constantCoeff_X j)
  let v := Ideal.Quotient.lift I γ hI
  apply RingHom.ext
  intro x
  have he := congrArg v (DFunLike.congr_fun hl x)
  change γ (l x) = γ (MvPowerSeries.C (s x)) at he
  exact he.trans (MvPowerSeries.constantCoeff_C _)
/-- A smooth affine scheme with a section over a local base has a flat formal
expansion centered at this section. Only a chart through its closed point is needed. -/
theorem smooth_section_expansion [IsLocalRing R] [Algebra.Smooth R A] (s : A →ₐ[R] R) :
    ∃ (n : ℕ) (e : A →ₐ[R] MvPowerSeries (Fin n) R),
      e.toRingHom.Flat ∧ MvPowerSeries.constantCoeff.comp e.toRingHom = s.toRingHom := by
  let Q := (maximalIdeal R).comap s.toRingHom
  obtain ⟨f, hf, n, a, ht, hE⟩ := IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := Q)
  let D := Localization.Away f
  have hu : IsUnit (s f) := not_not.mp hf
  let s' : D →ₐ[R] R := {
    toRingHom := IsLocalization.Away.lift (S := D) f (g := s.toRingHom) hu
    commutes' r := by
      rw [IsScalarTower.algebraMap_apply R A D]
      exact (IsLocalization.Away.lift_eq f (S := D) (g := s.toRingHom) hu _).trans (s.commutes r) }
  obtain ⟨l, hflat, hc⟩ := etale_section_expansion n s'
  let e := l.comp (IsScalarTower.toAlgHom R A D)
  have hloc : (algebraMap A D).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  refine ⟨n, e, hloc.comp hflat, RingHom.ext fun x ↦ ?_⟩
  change MvPowerSeries.constantCoeff (l (algebraMap A D x)) = s x
  exact (DFunLike.congr_fun hc (algebraMap A D x)).trans
    (IsLocalization.Away.lift_eq f (S := D) (g := s.toRingHom) hu x)
open AlgebraicGeometry CategoryTheory Limits TensorProduct
open scoped TensorProduct
/-- Scalar extension preserves an injective multivariable expansion over a field. -/
theorem tensor_domain_of_expansion {k A L : Type u} [Field k] [CommRing A] [Algebra k A]
    [Field L] [Algebra k L] {σ : Type} (e : A →ₐ[k] MvPowerSeries σ k) (he : Function.Injective e) :
    IsDomain (L ⊗[k] A) := by
  classical
  let b := Module.Free.chooseBasis k L
  let u := TensorProduct.equivFinsuppOfBasisLeft (N := A) b
  let c := MvPowerSeries.mapAlgHom (σ := σ) (Algebra.ofId k L)
  let v : L ⊗[k] A →ₐ[L] MvPowerSeries σ L := AlgHom.liftEquiv k L A _ (c.comp e)
  have h (x : L ⊗[k] A) (d : σ →₀ ℕ) (i : Module.Free.ChooseBasisIndex k L) :
      MvPowerSeries.coeff d (e (u x i)) = b.repr (MvPowerSeries.coeff d (v x)) i := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx, hy]
    | tmul z a =>
      simp only [u, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul,
        v, AlgHom.liftEquiv_tmul, c, AlgHom.comp_apply,
        MvPowerSeries.mapAlgHom_apply, MvPowerSeries.coeff_map]
      change b.repr z i * MvPowerSeries.coeff d (e a) =
        b.repr (z * algebraMap k L (MvPowerSeries.coeff d (e a))) i
      rw [mul_comm z, ← Algebra.smul_def, map_smul]
      exact mul_comm _ _
  have : IsDomain (MvPowerSeries σ L) := NoZeroDivisors.to_isDomain _
  apply Function.Injective.isDomain v
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply u.injective
  simp only [map_zero]
  ext i
  apply he
  ext d
  simp [h, hx]
/-- A smooth affine domain with a rational point is geometrically integral. -/
theorem geometricallyIntegral_of_smooth_point {k A : Type u} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.Smooth k A] (b : A →ₐ[k] k) :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  obtain ⟨n, e, hflat, _⟩ := smooth_section_expansion b
  let := e.toRingHom.toAlgebra
  have : Module.Flat A (MvPowerSeries (Fin n) k) := hflat
  have he : Function.Injective e := FaithfulSMul.algebraMap_injective A _
  constructor
  intro L _ q Z fst snd h
  obtain ⟨φ, rfl⟩ := Spec.map_surjective q
  let := φ.hom.toAlgebra
  have : IsDomain (L ⊗[k] A) := tensor_domain_of_expansion e he
  exact IsIntegral.of_isIso (h.flip.isoPullback ≪≫ pullbackSpecIso k L A).inv
/-- The local ring at the center of a section on a smooth affine scheme over
a Noetherian local domain is a domain. -/
theorem domain_stalk_section [IsLocalRing R] [IsDomain R] [Algebra.Smooth R A] (b : A →ₐ[R] R) :
    IsDomain ((Spec (.of A)).presheaf.stalk ((Spec.map (CommRingCat.ofHom b.toRingHom)) (closedPoint R))) := by
  obtain ⟨n, e, hflat, he⟩ := smooth_section_expansion b
  let B := MvPowerSeries (Fin n) R
  have : IsDomain B := NoZeroDivisors.to_isDomain _
  let f := Spec.map (CommRingCat.ofHom e.toRingHom)
  let y := closedPoint B
  have hc : f y = (Spec.map (CommRingCat.ofHom b.toRingHom)) (closedPoint R) := by
    apply PrimeSpectrum.ext
    ext z
    change (¬ IsUnit (e z)) ↔ ¬ IsUnit (b z)
    exact not_congr (MvPowerSeries.isUnit_iff_constantCoeff.trans (by
      rw [show MvPowerSeries.constantCoeff (e z) = b z from DFunLike.congr_fun he z]))
  rw [← hc]
  have hf : Flat f := Flat.SpecMap_iff.mpr hflat
  have hg := Flat.stalkMap f y
  let := (f.stalkMap y).hom.toAlgebra
  have : Module.Flat ((Spec (.of A)).presheaf.stalk (f y)) ((Spec (.of B)).presheaf.stalk y) := hg
  have : IsLocalHom (algebraMap ((Spec (.of A)).presheaf.stalk (f y)) ((Spec (.of B)).presheaf.stalk y)) := f.toLRSHom.prop y
  have : Module.FaithfullyFlat ((Spec (.of A)).presheaf.stalk (f y))
      ((Spec (.of B)).presheaf.stalk y) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Function.Injective.isDomain (f.stalkMap y).hom (FaithfulSMul.algebraMap_injective _ _)
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
