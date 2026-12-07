import Submission.Obl.Mazur__normalized_finite_j_open_smooth.EtaleNormalization
import Submission.Lib.ChartSmoothParameter.LocalParameter
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open AlgebraicGeometry Polynomial
open scoped TensorProduct nonZeroDivisors
noncomputable section
/-- The generic fiber of a finite torsion-free algebra over a domain is its total
ring of fractions, also when the algebra has several components. -/
theorem isFractionRing_of_finite_generic_fiber (D S K T : Type*) [CommRing D] [IsDomain D]
    [CommRing S] [Field K] [CommRing T] [Algebra D S] [Module.IsTorsionFree D S]
    [Algebra D K] [IsFractionRing D K] [Algebra D T] [Algebra S T] [Algebra K T]
    [IsScalarTower D S T] [IsScalarTower D K T] [Algebra.IsPushout D S K T]
    [Module.Finite K T] : IsFractionRing S T := by
  let M := Algebra.algebraMapSubmonoid S D⁰
  have : IsLocalization M T := (Algebra.isLocalization_iff_isPushout D⁰ K).2 inferInstance
  have hM : M ≤ S⁰ := by
    rintro _ ⟨d, hd, rfl⟩
    refine mem_nonZeroDivisors_iff_left.mpr fun s hs ↦ ?_
    exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hd)).mp (by rwa [Algebra.smul_def])
  have : IsArtinianRing T := isArtinian_of_tower K inferInstance
  exact IsLocalization.of_le M S⁰ hM fun _ hx ↦
    IsArtinianRing.isUnit_of_mem_nonZeroDivisors (IsLocalization.nonZeroDivisors_le_comap M T hx)
/-- A finite étale algebra over a normal domain is reduced and integrally closed
in its total ring of fractions. -/
theorem reduced_normal_of_finite_etale (D S : Type*) [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [CommRing S] [Algebra D S] [Module.Finite D S] [Algebra.Etale D S] :
    IsReduced S ∧ IsIntegrallyClosed S := by
  let K := FractionRing D
  let T := K ⊗[D] S
  let := Algebra.TensorProduct.rightAlgebra (R := D) (A := K) (B := S)
  have : Algebra.IsPushout D S K T := Algebra.IsPushout.symm inferInstance
  have := isFractionRing_of_finite_generic_fiber D S K T
  have : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field K T
  exact ⟨isReduced_of_injective (algebraMap S T) (IsFractionRing.injective S T),
    (isIntegrallyClosed_iff_isIntegrallyClosedIn T).2 (integrallyClosedIn_of_smooth_pushout D S K T)⟩
/-- The fibers of a finite étale cover of a family of normal domains are
reduced and integrally closed, including when the cover is disconnected. -/
theorem normal_baseChange_of_finite_etale (R k D B : Type*) [CommRing R] [CommRing k]
    [CommRing D] [CommRing B] [Algebra R k] [Algebra R D] [Algebra D B] [Algebra R B]
    [IsScalarTower R D B] [Module.Finite D B] [Algebra.Etale D B]
    [IsDomain (k ⊗[R] D)] [IsIntegrallyClosed (k ⊗[R] D)] :
    IsReduced (k ⊗[R] B) ∧ IsIntegrallyClosed (k ⊗[R] B) := by
  let d := (Algebra.TensorProduct.comm R D k).toRingEquiv
  have : IsDomain (D ⊗[R] k) := Function.Injective.isDomain d.toRingHom d.injective
  have : IsIntegrallyClosed (D ⊗[R] k) := IsIntegrallyClosed.of_equiv d.symm
  let e := ((Algebra.TensorProduct.comm D (D ⊗[R] k) B).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange R D B B k).toRingEquiv).trans (Algebra.TensorProduct.comm R B k).toRingEquiv
  obtain ⟨h₁, h₂⟩ := reduced_normal_of_finite_etale (D ⊗[R] k) ((D ⊗[R] k) ⊗[D] B)
  exact ⟨isReduced_of_injective e.symm e.symm.injective, IsIntegrallyClosed.of_equiv e⟩
/-- Integral closure commutes with finite products of ambient algebras. -/
def integralClosurePi (D : Type*) [CommRing D] {ι : Type*} [Finite ι] (F : ι → Type*)
    [∀ i, CommRing (F i)] [∀ i, Algebra D (F i)] :
    integralClosure D (Π i, F i) ≃ₐ[D] (Π i, integralClosure D (F i)) := by
  classical
  let f := AlgHom.pi fun i ↦ ((Pi.evalAlgHom D F i).comp (integralClosure D _).val).codRestrict
    (integralClosure D (F i)) fun x ↦ x.property.map (Pi.evalAlgHom D F i)
  refine AlgEquiv.ofBijective f ⟨fun x y h ↦ Subtype.ext (funext fun i ↦
    congrArg Subtype.val (congrFun h i)), ?_⟩
  intro x
  let := Fintype.ofFinite ι
  choose p hm hp using fun i ↦ (x i).property
  let y : Π i, F i := fun i ↦ (x i).val
  refine ⟨⟨y, ∏ i, p i, monic_prod_of_monic _ _ (fun i _ ↦ hm i), ?_⟩, rfl⟩
  ext i
  change Pi.evalAlgHom D F i (aeval y _) = 0
  rw [← aeval_algHom_apply]
  change aeval (x i).val (∏ j, p j) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hp i)
universe u
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
