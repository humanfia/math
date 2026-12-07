import Submission.Obl.Mazur__normalized_finite_j_open_smooth.EtaleNormalization
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open Polynomial Algebra
noncomputable section
/-- A quotient by a monic separable polynomial is finite étale. -/
theorem etale_adjoinRoot_of_monic_separable {R : Type*} [CommRing R] {f : R[X]}
    (hm : f.Monic) (hs : f.Separable) : Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, h⟩ := hs
  let P : StandardEtalePair R := ⟨f, hm, 1, b, a, 0, by simpa [mul_comm, add_comm] using h⟩
  have hu : IsUnit (AdjoinRoot.mk P.f P.g) := by change IsUnit (AdjoinRoot.mk f 1); simp
  let e := (IsLocalization.atUnit (AdjoinRoot f) (Localization.Away (AdjoinRoot.mk P.f P.g)) _ hu).restrictScalars R
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans e.symm)
/-- A single root of a genuinely separable polynomial generates a finite étale
algebra over a normal domain. -/
theorem finite_etale_adjoin_root {R F : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [Module.IsTorsionFree R F] (f : R[X]) (hm : f.Monic) (hs : f.Separable)
    (x : F) (hx : aeval x f = 0) :
    Module.Finite R (Algebra.adjoin R {x}) ∧ Algebra.Etale R (Algebra.adjoin R {x}) := by
  have hi : IsIntegral R x := ⟨f, hm, hx⟩
  have hm' := minpoly.monic hi
  have := hm'.finite_adjoinRoot
  have := etale_adjoinRoot_of_monic_separable hm' (hs.of_dvd (minpoly.isIntegrallyClosed_dvd hi hx))
  exact ⟨Module.Finite.equiv (minpoly.equivAdjoin hi).toLinearEquiv, Algebra.Etale.of_equiv (minpoly.equivAdjoin hi)⟩
/-- Adjoining a finite set of roots preserves finite étaleness, since every
intermediate root algebra is a normal domain. -/
theorem finite_etale_adjoin_roots {R F : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [Module.IsTorsionFree R F] (f : R[X]) (hm : f.Monic)
    (hs : f.Separable) (s : Finset F) (h : ∀ x ∈ s, aeval x f = 0) :
    Module.Finite R (Algebra.adjoin R (s : Set F)) ∧ Algebra.Etale R (Algebra.adjoin R (s : Set F)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Algebra.adjoin_empty]
    let e := (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective R F)).symm
    exact ⟨Module.Finite.equiv e.toLinearEquiv, Algebra.Etale.of_equiv e⟩
  | insert x s hx ih =>
    let A := Algebra.adjoin R (s : Set F)
    obtain ⟨hfin, het⟩ := ih (fun y hy ↦ h y (Finset.mem_insert_of_mem hy))
    have : Module.Finite R A := hfin
    have : Algebra.Etale R A := het
    have : IsIntegrallyClosed A := integrallyClosed_of_finite_smooth R A
    let B := Algebra.adjoin A {x}
    have hx' : aeval x (f.map (algebraMap R A)) = 0 := by
      rw [aeval_map_algebraMap]
      exact h x (Finset.mem_insert_self x s)
    obtain ⟨hf', he'⟩ := finite_etale_adjoin_root (f.map (algebraMap R A)) (hm.map _) hs.map x hx'
    have e : Algebra.adjoin R (↑(insert x s : Finset F) : Set F) = B.restrictScalars R := by
      rw [Finset.coe_insert, ← Set.union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin]
    rw [e]
    let : Algebra A (B.restrictScalars R) := inferInstanceAs (Algebra A B)
    have : IsScalarTower R A (B.restrictScalars R) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Module.Finite A (B.restrictScalars R) := hf'
    have : Algebra.Etale A (B.restrictScalars R) := he'
    exact ⟨Module.Finite.trans A (B.restrictScalars R), Algebra.Etale.comp R A (B.restrictScalars R)⟩
/-- If the roots generate the generic field, their integral algebra has precisely
that field of fractions. -/
private theorem fractionRing_adjoin_generators (R K F : Type*) [CommRing R] [IsDomain R]
    [Field K] [Field F] [Algebra R K] [IsFractionRing R K] [Algebra K F] [Algebra R F]
    [IsScalarTower R K F] (s : Set F) (h : Algebra.adjoin K s = ⊤) :
    IsFractionRing (Algebra.adjoin R s) F := by
  let A := Algebra.adjoin R s
  let ψ : FractionRing A →ₐ[A] F := IsFractionRing.liftAlgHom (g := Algebra.ofId A F) Subtype.val_injective
  let E := ψ.toRingHom.fieldRange
  have hA (a : A) : (a : F) ∈ E := ⟨algebraMap A (FractionRing A) a, ψ.commutes a⟩
  have hK (x : K) : algebraMap K F x ∈ E := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective R x
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact E.div_mem (hA (algebraMap R A a)) (hA (algebraMap R A b))
  have hsurj : Function.Surjective ψ := by
    intro z
    have hz : z ∈ Algebra.adjoin K s := h ▸ Algebra.mem_top
    exact Algebra.adjoin_induction (p := fun z _ ↦ z ∈ E)
      (fun x hx ↦ hA ⟨x, Algebra.subset_adjoin hx⟩) hK (fun _ _ _ _ ↦ E.add_mem)
      (fun _ _ _ _ ↦ E.mul_mem) hz
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩)
/-- A finite separable extension contained in the splitting field of a monic
separable equation is unramified over the entire normal affine base. -/
theorem finite_etale_normalization_of_splittingField (R K F L : Type*)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Field F] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K F] [Algebra R F] [IsScalarTower R K F]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (f : R[X]) (hm : f.Monic) (hs : f.Separable) [IsSplittingField K F (f.map (algebraMap R K))]
    (φ : L →ₐ[K] F) : Module.Finite R (integralClosure R L) ∧ Algebra.Etale R (integralClosure R L) := by
  classical
  have : Module.IsTorsionFree R F := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    rw [IsScalarTower.algebraMap_eq R K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective R K))
  let g := f.map (algebraMap R K)
  let s := g.rootSet F
  let S := Algebra.adjoin R (s : Set F)
  have h (x : F) (hx : x ∈ s) : aeval x f = 0 := by
    have hx' := (Polynomial.mem_rootSet_of_ne (hm.map (algebraMap R K)).ne_zero).mp hx
    simpa only [aeval_map_algebraMap] using hx'
  obtain ⟨hf, he⟩ := finite_etale_adjoin_roots f hm hs s.toFinset (by simpa using h)
  rw [Set.coe_toFinset] at hf he
  have : Module.Finite R S := hf
  have : Algebra.Etale R S := he
  have : Normal K F := Normal.of_isSplittingField g
  have : IsFractionRing S F := fractionRing_adjoin_generators R K F _ (IsSplittingField.adjoin_rootSet F g)
  exact finite_etale_integralClosure_of_embedding R S K F L φ
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
