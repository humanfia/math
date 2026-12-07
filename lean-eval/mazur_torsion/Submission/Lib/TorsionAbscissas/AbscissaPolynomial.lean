import Submission.Lib.TorsionAbscissas.AbscissaSeparation
namespace Submission.Lib.TorsionAbscissas
open Polynomial WeierstrassCurve IsLocalRing
noncomputable section
variable {R K L : Type*} [CommRing R] [Field K] [Field L]
private theorem integral_of_mem_valuation [Algebra R L] (x : L)
    (h : ∀ V : ValuationSubring L, (∀ r, algebraMap R L r ∈ V) → x ∈ V) : IsIntegral R x := by
  let C := (integralClosure R L).toSubring
  have : IsIntegrallyClosedIn C L := inferInstanceAs (IsIntegrallyClosedIn (integralClosure R L) L)
  by_contra hn
  obtain ⟨V,hV,hx⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := C) hn
  exact hx (h V fun r ↦ hV ((integralClosure R L).algebraMap_mem r))
variable [Algebra R L]
private theorem residue_unit {n : ℕ} (hn : IsUnit (n:R)) (V : ValuationSubring L)
    (hv : ∀ r, algebraMap R L r ∈ V) : (n : ResidueField V) ≠ 0 := by
  let i := (algebraMap R L).codRestrict V.toSubring hv
  simpa only [map_natCast] using (hn.map ((residue V).comp i)).ne_zero
variable [DecidableEq L] (W : WeierstrassCurve R) {N : ℕ} (hN : IsUnit (N:R))
include hN in
theorem integral_of_nsmul (P : (W.map (algebraMap R L)).toAffine.Point) (hP : N • P = 0) :
    IsIntegral R (P.xRep 0) :=
  integral_of_mem_valuation _ fun V hv ↦ mem_at W _ V hv (residue_unit hN _ hv) P hP
include hN in
/-- Geometrically distinct abscissas of affine torsion points have integral inverse difference. -/
theorem inverse_integral [W.IsElliptic] {P Q : (W.map (algebraMap R L)).toAffine.Point}
    (hP : N • P = 0) (hQ : N • Q = 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hne : P.xRep 0 ≠ Q.xRep 0) : IsIntegral R ((P.xRep 0 - Q.xRep 0)⁻¹) := by
  have hs : P + Q ≠ 0 := fun h ↦ hne (by rw [add_eq_zero_iff_eq_neg.mp h,Affine.Point.xRep_neg])
  have ht : P - Q ≠ 0 := fun h ↦ hne (sub_eq_zero.mp h ▸ rfl)
  exact integral_of_mem_valuation _ fun V hv ↦ inv_difference_mem W _ V hv (residue_unit hN _ hv)
    hP hQ hp hq hs ht
section Descent
variable [IsDomain R] [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [IsScalarTower R K L] [IsGalois K L]
omit [IsDomain R] [IsIntegrallyClosed R] in
private theorem separable_of_integral_map {A : Type*} [CommRing A] [Algebra R A] [Nontrivial A]
    [Algebra.IsIntegral R A] (hinj : Function.Injective (algebraMap R A)) {f : R[X]}
    (hm : f.Monic) (hs : (f.map (algebraMap R A)).Separable) : f.Separable := by
  let i := algebraMap R A
  have h' := (isUnit_resultant_iff_isCoprime (hm.map i)).mpr hs
  change IsUnit ((f.map i).resultant ((f.map i).derivative)) at h'
  have hi : Function.Injective i := hinj
  rw [derivative_map f i,natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi,
    resultant_map_map] at h'
  apply (isUnit_resultant_iff_isCoprime hm).mp
  rw [← Ideal.span_singleton_eq_top, ← Ideal.map_eq_top_iff i hinj (algebraMap_isIntegral_iff.mpr inferInstance)]
  rwa [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
omit [DecidableEq L] [IsDomain R] in
/-- An invariant finite set of integral roots with integral reciprocal differences
descends to a monic polynomial which stays separable over the whole normal domain. -/
theorem equation_of_invariant_set (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [Algebra K L] [IsScalarTower R K L] [IsGalois K L]
    (s : Finset L) (hg : ∀ σ : Gal(L/K), ∀ x ∈ s, σ x ∈ s)
    (hi : ∀ x ∈ s, IsIntegral R x)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsIntegral R (x-y)⁻¹) :
    ∃ f : R[X], f.Monic ∧ f.Separable ∧ f.map (algebraMap R L) = ∏ x ∈ s, (X-C x) := by
  classical
  let A := integralClosure R L
  let u (i : s) : A := ⟨i.val,hi _ i.property⟩
  let G : A[X] := ∏ i : s, (X-C (u i))
  let F : L[X] := ∏ x ∈ s, (X-C x)
  have eGF : G.map (algebraMap A L) = F := by
    simp only [G,F,Polynomial.map_prod,Polynomial.map_sub,map_C,map_X]
    exact Finset.prod_coe_sort s (fun x ↦ X-C x)
  have fixed (σ : Gal(L/K)) : F.map σ.toRingHom = F := by
    simp only [F,Polynomial.map_prod,Polynomial.map_sub,map_C,map_X]
    exact Finset.prod_nbij' σ σ.symm (hg σ) (hg σ.symm) (fun x _ ↦ σ.symm_apply_apply x)
      (fun x _ ↦ σ.apply_symm_apply x) (fun _ _ ↦ rfl)
  have coeff (n : ℕ) : F.coeff n ∈ Set.range (algebraMap R L) := by
    obtain ⟨z,hz⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (k := K) _).mpr
      fun σ ↦ by
        change σ.toRingHom (F.coeff n) = F.coeff n
        rw [← coeff_map, fixed σ])
    have hI : IsIntegral R (F.coeff n) := by
      rw [← eGF,coeff_map]
      exact (G.coeff n).property
    have hzI : IsIntegral R z := isIntegral_algebraMap_iff.mp (hz ▸ hI)
    obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzI
    exact ⟨r,by rw [IsScalarTower.algebraMap_apply R K L, hr,hz]⟩
  obtain ⟨f,hf⟩ := Polynomial.mem_lifts _ |>.mp ((lifts_iff_coeff_lifts F).mpr coeff)
  have hinj := (algebraMap K L).injective.comp (IsFractionRing.injective R K)
  rw [← RingHom.coe_comp,← IsScalarTower.algebraMap_eq R K L] at hinj
  have hm : f.Monic := by
    rw [hinj.monic_map_iff,hf]
    exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have fA : f.map (algebraMap R A) = G := by
    apply (Polynomial.map_injective _ A.subtype_injective)
    rw [Polynomial.map_map]
    change f.map (algebraMap R L) = G.map (algebraMap A L)
    rw [hf,eGF]
  refine ⟨f,hm,separable_of_integral_map
    (fun x y h ↦ hinj (by simpa only [IsScalarTower.algebraMap_apply R A L] using congrArg (algebraMap A L) h)) hm ?_,hf⟩
  rw [fA]
  apply separable_prod (fun {i j : s} hij ↦ isCoprime_X_sub_C_of_isUnit_sub ?_)
    (fun _ ↦ separable_X_sub_C)
  have hne : i.val ≠ j.val := fun he ↦ hij (Subtype.ext he)
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,hd _ i.property _ j.property hne⟩,?_⟩
  exact Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.mpr hne))
end Descent
end
end Submission.Lib.TorsionAbscissas
