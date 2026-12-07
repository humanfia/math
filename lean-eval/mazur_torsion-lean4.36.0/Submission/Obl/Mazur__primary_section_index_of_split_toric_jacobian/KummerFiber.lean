import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GeometricKernel
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.SeparableCover
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj GrpObj Polynomial
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
universe u
noncomputable section
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] [IsCommMonObj A] [IsCommMonObj B]
  {h : A ⟶ B} [IsMonHom h] {n : ℕ} [NeZero n]
  {κ : CyclotomicKernel h n} {b : Over.mk (𝟙 (Spec (.of K))) ⟶ B}
  (W : κ.FiberCoordinate b)
/-- Changing a fiber coordinate by a scalar preserves its weight. -/
def CyclotomicKernel.FiberCoordinate.scale (s : Kˣ) : κ.FiberCoordinate b where
  scalar := s^n * W.scalar
  value {D} _ _ x := Units.map (algebraMap K D).toMonoidHom s * W.value x
  power x := by rw [mul_pow, W.power, map_mul, map_pow]
  natural f x := by
    rw [map_mul,W.natural]
    exact congrArg (· * _) (Units.ext (f.commutes s.val).symm)
  eigen x t := by rw [W.eigen, _root_.mul_assoc]
variable {D : Type u} [CommRing D] [Algebra K D]
omit [IsCommMonObj A] [IsCommMonObj B] [NeZero n] in
theorem CyclotomicKernel.FiberCoordinate.value_injective : Function.Injective (W.value (D := D)) := by
  intro x y he
  obtain ⟨t, ht, _⟩ := κ.simply_transitive x y
  have et : t.val = 1 := by
    apply mul_left_cancel (a := W.value x)
    rw [← W.eigen x t, ht, ← he, _root_.mul_one]
  have kt : (κ.root D t).val = 1 := by rw [show t = 1 from Subtype.ext et, map_one]; rfl
  apply Subtype.ext
  rw [← ht]
  change x.val = x.val * (κ.root D t).val
  rw [kt, _root_.mul_one]
omit [IsCommMonObj A] [IsCommMonObj B] [NeZero n] in
private theorem value_surjective_on_roots (x : fiberPoints h b D) (v : Dˣ)
    (hv : v^n = Units.map (algebraMap K D).toMonoidHom W.scalar) :
    ∃ y : fiberPoints h b D, W.value y = v := by
  let t : rootsOfUnity n D := ⟨v / W.value x, by
    change (v / W.value x)^n = 1
    rw [div_pow, hv, W.power, div_self']⟩
  exact ⟨κ.translate x t, (W.eigen x t).trans (mul_div_cancel _ _)⟩
private abbrev rootPolynomial (n : ℕ) (a : Kˣ) : K[X] := X^n - C a.val
private def CyclotomicKernel.FiberCoordinate.rootHom (x : fiberPoints h b D) : AdjoinRoot (rootPolynomial n W.scalar) →ₐ[K] D :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId K D) (W.value x).val (by
    simpa [rootPolynomial, sub_eq_zero] using congrArg Units.val (W.power x))
omit [IsCommMonObj A] [IsCommMonObj B] [NeZero n] in
private theorem CyclotomicKernel.FiberCoordinate.rootHom_value (x : fiberPoints h b D) :
    W.rootHom x (AdjoinRoot.root _) = (W.value x).val :=
  AdjoinRoot.liftAlgHom_root ..
variable [AlgebraicGeometry.IsFinite h.left] [Etale h.left] [Surjective h.left]
  [CharZero K] [IsAlgClosed L] [IsGalois K L]
variable (P : FiberPresentation h b)
omit [IsCommMonObj A] [IsCommMonObj B] in
include W L in
/-- The coordinate algebra of a cyclotomic isogeny fiber has the Kummer
equation given by a weight-one coordinate on that fiber. -/
theorem CyclotomicKernel.FiberCoordinate.equation :
    Nonempty (AdjoinRoot (rootPolynomial n W.scalar) ≃ₐ[K] P.ring) := by
  let f := rootPolynomial n W.scalar
  have hmon : f.Monic := monic_X_pow_sub_C _ (NeZero.ne n)
  have := hmon.finite_adjoinRoot
  have := etale_adjoinRoot_of_monic_separable hmon
    (separable_X_pow_sub_C W.scalar.val (Nat.cast_ne_zero.mpr (NeZero.ne n)) W.scalar.ne_zero)
  have := P.finite
  have hp := MorphismProperty.of_isPullback (P := @Etale) P.square (inferInstance : Etale h.left)
  have : Algebra.Etale K P.ring :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hp)
  let t : (P.ring →ₐ[K] L) → (AdjoinRoot f →ₐ[K] L) := fun x ↦ W.rootHom (P.pointsEquiv L x)
  have hi : Function.Injective t := by
    intro x y e
    apply (P.pointsEquiv L).injective
    apply W.value_injective
    apply Units.ext
    exact ((W.rootHom_value _).symm.trans (DFunLike.congr_fun e (AdjoinRoot.root f))).trans (W.rootHom_value _)
  have hs : Function.Surjective t := by
    intro z
    let v := z (AdjoinRoot.root f)
    have he : v^n = algebraMap K L W.scalar.val := by
      simpa [f, rootPolynomial, sub_eq_zero, v] using AdjoinRoot.aeval_algHom_eq_zero f z
    have hv : v ≠ 0 := by
      rintro e
      have := (map_ne_zero (algebraMap K L)).mpr W.scalar.ne_zero
      rw [e, zero_pow (NeZero.ne n)] at he
      exact this he.symm
    obtain ⟨x, hx⟩ := Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective h
      (test K L).hom (sectionAt b L)
    obtain ⟨y, hy⟩ := value_surjective_on_roots W (⟨x,hx⟩ : fiberPoints h b L)
      (Units.mk0 v hv) (Units.ext he)
    refine ⟨(P.pointsEquiv L).symm y, AdjoinRoot.algHom_ext ?_⟩
    change W.rootHom (P.pointsEquiv L _) (AdjoinRoot.root f) = v
    rw [Equiv.apply_symm_apply, rootHom_value, hy]
    rfl
  obtain ⟨e, _⟩ := EtaleCoordinates.equiv_of_equivariant (Equiv.ofBijective t ⟨hi,hs⟩) (fun g x ↦ by
    apply AdjoinRoot.algHom_ext
    change W.rootHom (P.pointsEquiv L (g.toAlgHom.comp x)) (AdjoinRoot.root f) =
      g (W.rootHom (P.pointsEquiv L x) (AdjoinRoot.root f))
    rw [rootHom_value, rootHom_value, P.pointsEquiv_natural, W.natural]
    rfl)
  exact ⟨e⟩
variable {χ : (geometricMap h L).ker ≃* rootsOfUnity n L} {a : Kˣ}
/-- Every representative of the geometric Kummer class gives an equation
for the actual affine fiber in its given presentation. -/
theorem Represents.equation (hc : IsCyclotomic h χ) (r : Represents h χ b a) :
    Nonempty (AdjoinRoot (X^n - C a.val) ≃ₐ[K] P.ring) := by
  obtain ⟨κ, he⟩ := exists_cyclotomicKernel χ hc
  obtain ⟨W⟩ := κ.exists_fiberCoordinate b
  have hr := W.represents κ (L := L)
  rw [he] at hr
  obtain ⟨s, hs⟩ := QuotientGroup.eq_iff_div_mem.mp (class_unique h χ hc r hr)
  have e : (W.scale s).scalar = a := by
    change s^n * W.scalar = a
    rw [show s^n = a / W.scalar from hs, div_mul_cancel]
  have H := (W.scale s).equation (L := L) P
  exact (congrArg (fun c : Kˣ ↦ Nonempty (AdjoinRoot (rootPolynomial n c) ≃ₐ[K] P.ring)) e).mp H
/-- The rational point lifts over any test algebra exactly when its
Kummer representative becomes an nth power there. -/
theorem Represents.lift_iff_power (hc : IsCyclotomic h χ) (r : Represents h χ b a) :
    Nonempty (fiberPoints h b D) ↔ ∃ t : D, t^n = algebraMap K D a.val := by
  obtain ⟨P⟩ := exists_fiberPresentation h b
  obtain ⟨e⟩ := r.equation P hc
  let f := rootPolynomial n a
  constructor
  · rintro ⟨x⟩
    let z := ((P.pointsEquiv D).symm x).comp e.toAlgHom
    exact ⟨z (AdjoinRoot.root f), by
      simpa only [f, rootPolynomial, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
        using AdjoinRoot.aeval_algHom_eq_zero f z⟩
  · rintro ⟨t, ht⟩
    let z : AdjoinRoot f →ₐ[K] D := AdjoinRoot.liftAlgHom _ (Algebra.ofId K D) t (by
      simpa [f, rootPolynomial, sub_eq_zero] using ht)
    exact ⟨P.pointsEquiv D (z.comp e.symm.toAlgHom)⟩
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
