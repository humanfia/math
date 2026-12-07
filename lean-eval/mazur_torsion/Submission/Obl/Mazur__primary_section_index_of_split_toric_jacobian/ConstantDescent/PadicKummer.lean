import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.ConstantLayer
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.PadicPrime
/-! Adapted from the merged o035 branch x0178, PadicKummer.lean.
local-global lifting principle at the level. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
open AlgebraicGeometry CategoryTheory MonObj GrpObj IntermediateField NumberField
open Submission.Lib.HeckeChartTrace
open scoped NumberField
noncomputable section
set_option backward.isDefEq.respectTransparency false
/-- A character unramified away from p which vanishes over a subfield
embedding in a valuation field of absolute ramification index one at p is trivial. -/
theorem character_eq_one_of_trait_subfield {L A : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    [Group A] (p : ℕ) [Fact p.Prime] (V : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {F : Type*} [Field F] [Algebra V F] [IsFractionRing V F] (hπ : Irreducible (p : V))
    (χ : Gal(L/ℚ) →* A) (hχ : CharacterUnramifiedAway p χ)
    (D : IntermediateField ℚ L) (j : D →+* F) (hD : D.fixingSubgroup ≤ χ.ker) :
    ∀ σ, χ σ = 1 := by
  let E := IntermediateField.fixedField χ.ker
  have hED : E ≤ D := (IntermediateField.fixedField_le hD).trans_eq (IsGalois.fixedField_fixingSubgroup D)
  let h := j.comp (IntermediateField.inclusion hED).toRingHom
  have hunr (q : ℕ) (hq : q.Prime) (hne : q ≠ p) :
      Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(q : ℤ)}) := by
    have : (Ideal.span {(q : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hq.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hq)
    exact fixedField_unramified_of_inertia_le χ.ker _ (hχ q hq hne)
  have hbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp (finrank_one_of_trait_embedding p V hπ h hunr)
  have ht := IntermediateField.fixingSubgroup_fixedField χ.ker
  change E.fixingSubgroup = χ.ker at ht
  rw [hbot, IntermediateField.fixingSubgroup_bot] at ht
  exact fun σ => show σ ∈ χ.ker from ht ▸ Subgroup.mem_top σ
/-- If a rational point lifts over the fraction field of a DVR with uniformizer p through a finite
homomorphism with constant geometric kernel, and all lifts are unramified
away from p, it lifts rationally. -/
theorem rational_lift_of_unramified_trait_lift {S : Scheme} (p : ℕ) [Fact p.Prime]
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {F : Type} [Field F] [CharZero F] [Algebra V F] [IsFractionRing V F] (hπ : Irreducible (p : V))
    (s : Spec (.of ℚ) ⟶ S) {A B : Grp (Over S)} [IsCommMonObj A.X] [IsCommMonObj B.X]
    (f : A ⟶ B) [IsFinite f.hom.hom.left]
    (hu : ∀ q : ℕ, q.Prime → q ≠ p → HasUnramifiedLiftsAt f.hom.hom.left q)
    (hfix : ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (σ : Gal(L/ℚ)) (z : pointKernel s f L),
      conjugation s σ ≫ z.val = z.val)
    (y : Over.mk s ⟶ B.X) (u : geometricDomain s F ⟶ A.X)
    (hy : u ≫ f.hom.hom = extensionMap s F ≫ y) : ∃ v : Over.mk s ⟶ A.X, v ≫ f.hom.hom = y := by
  obtain ⟨D, hD, ⟨j⟩, d, hd⟩ := algebraic_lift_of_field_lift f.hom.hom.left y.left u.left
    (congrArg Over.Hom.left hy)
  let L := normalClosure ℚ D (AlgebraicClosure ℚ)
  have := normalClosure.is_finiteDimensional ℚ D (AlgebraicClosure ℚ)
  have := normalClosure.normal ℚ D (AlgebraicClosure ℚ)
  let : NumberField L := ⟨⟩
  let i : D →ₐ[ℚ] L := IntermediateField.inclusion D.le_normalClosure
  let k := Spec.map (CommRingCat.ofHom i.toRingHom)
  have him : (k ≫ d) ≫ f.hom.hom.left = (extensionMap s L).left ≫ y.left := by
    rw [Category.assoc, hd, ← Category.assoc]
    apply congrArg (· ≫ y.left)
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext (RingHom.ext i.commutes)
  let a : geometricDomain s L ⟶ A.X := Over.homMk (k ≫ d) (by
    rw [← f.hom.hom.w, ← Category.assoc, him, Category.assoc, y.w]
    rfl)
  have ha : a ≫ f.hom.hom = extensionMap s L ≫ y := Over.OverMorphism.ext him
  let χ := constantKummerCharacter s f (hfix L) a ha
  have hur : CharacterUnramifiedAway p χ := by
    intro q hq hne P hP hPl σ hσ
    apply Subtype.ext
    change (conjugation s σ ≫ a) / a = 1
    apply div_eq_one.mpr
    exact Over.OverMorphism.ext (hu q hq hne L (k ≫ d) y.left him P ⟨σ, hσ⟩)
  let D' := i.fieldRange
  have hd' : D'.fixingSubgroup ≤ χ.ker := by
    intro σ hσ
    have hcomp : σ.toRingHom.comp i.toRingHom = i.toRingHom := RingHom.ext fun z =>
      (IntermediateField.mem_fixingSubgroup_iff D' σ).mp hσ (i z) ⟨z, rfl⟩
    apply Subtype.ext
    change (conjugation s σ ≫ a) / a = 1
    apply div_eq_one.mpr
    apply Over.OverMorphism.ext
    change Spec.map _ ≫ k ≫ d = k ≫ d
    rw [← Category.assoc]
    apply congrArg (· ≫ d)
    dsimp only [k]
    rw [← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext hcomp
  have hχ := character_eq_one_of_trait_subfield p V hπ χ hur D' (j.comp i.equivFieldRange.symm.toRingHom) hd'
  have hfixed (σ : Gal(L/ℚ)) : conjugation s σ ≫ a = a := div_eq_one.mp (congrArg Subtype.val (hχ σ))
  obtain ⟨v, hv⟩ := exists_point_of_galois_invariant (K := ℚ) a.left
    (fun σ => congrArg Over.Hom.left (hfixed σ))
  let ℓ := Spec.map (CommRingCat.ofHom (algebraMap ℚ L))
  have : Epi ℓ := field_base_epi ℚ L
  have hw : v ≫ A.X.hom = s := by
    apply (cancel_epi ℓ).mp
    rw [← Category.assoc, hv]
    exact a.w
  refine ⟨Over.homMk v hw, Over.OverMorphism.ext ((cancel_epi ℓ).mp ?_)⟩
  change ℓ ≫ v ≫ f.hom.hom.left = ℓ ≫ y.left
  rw [← Category.assoc, hv]
  exact him
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
