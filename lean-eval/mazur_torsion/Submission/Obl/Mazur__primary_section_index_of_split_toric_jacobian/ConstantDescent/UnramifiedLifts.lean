import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.LocalInertia
import Submission.Lib.CuspSpecialization
import Mathlib.AlgebraicGeometry.ValuativeCriterion
/-! Adapted from the merged o035 branch x0178, UnramifiedLifts.lean.
 Inertia acts trivially on rational lifts through an unramified integral model. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
open AlgebraicGeometry CategoryTheory Limits IsLocalRing NumberField
open scoped NumberField
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
private abbrev spectrumMap {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :=
  Spec.map (CommRingCat.ofHom f)
private theorem spectrumMap_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) : spectrumMap (g.comp f) = spectrumMap g ≫ spectrumMap f := by
  rw [spectrumMap, CommRingCat.ofHom_comp, Spec.map_comp]
/-- A generic lift with invariant image is fixed by any inertia automorphism of
a valuation ring over which the source is proper and the map is unramified. -/
theorem fixed_lift_of_unramified_model {V K : Type u} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K] (τ : V →+* V) (σ : K →+* K)
    (hστ : σ.comp (algebraMap V K) = (algebraMap V K).comp τ)
    (hres : (residue V).comp τ = residue V)
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) [IsProper (f ≫ g)]
    [IsSeparated g] [FormallyUnramified f] [LocallyOfFiniteType f]
    (x : Spec (.of K) ⟶ X) (b : Spec (.of V) ⟶ S)
    (hx : spectrumMap (algebraMap V K) ≫ b = x ≫ f ≫ g)
    (hb : spectrumMap τ ≫ b = b) (hy : spectrumMap σ ≫ x ≫ f = x ≫ f) :
    spectrumMap σ ≫ x = x := by
  let i := spectrumMap (algebraMap V K)
  have hi : IsDominant i := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
    (((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective V K)).le.trans bot_le)⟩
  have he : spectrumMap σ ≫ i = i ≫ spectrumMap τ := by
    dsimp only [i]
    rw [← spectrumMap_comp, ← spectrumMap_comp, hστ]
  let sq : ValuativeCommSq (f ≫ g) := {
    R := V, K := K, i₁ := x, i₂ := b, commSq := ⟨hx.symm⟩ }
  have proper : IsProper (f ≫ g) := inferInstance
  rw [IsProper.eq_valuativeCriterion] at proper
  obtain ⟨lift⟩ := proper.1.1.1 sq
  let z := lift.default.l
  have hz : i ≫ z = x := lift.default.fac_left
  have hbz : z ≫ f ≫ g = b := lift.default.fac_right
  have hres' : spectrumMap (residue V) ≫ spectrumMap τ = spectrumMap (residue V) := by
    rw [← spectrumMap_comp, hres]
  have hfix : spectrumMap τ ≫ z = z := by
    apply Submission.Lib.CuspSpecialization.hom_eq_of_unramified_at_specialization f
    · rw [← Category.assoc, hres']
    · apply ext_of_isDominant_of_isSeparated g (by simpa only [Category.assoc, hbz] using hb) i
      calc i ≫ (spectrumMap τ ≫ z) ≫ f = (i ≫ spectrumMap τ) ≫ z ≫ f := by simp only [Category.assoc]
           _ = (spectrumMap σ ≫ i) ≫ z ≫ f := by rw [he]
           _ = spectrumMap σ ≫ x ≫ f := by simp only [Category.assoc, reassoc_of% hz]
           _ = x ≫ f := hy
           _ = i ≫ z ≫ f := by rw [← Category.assoc, hz]
  rw [← hz, ← Category.assoc, he, Category.assoc, hfix]
private def localIntegerToField {L : Type u} [Field L] [NumberField L] (P : Ideal (𝓞 L)) [P.IsPrime] :
    Localization.AtPrime P →+* L := IsLocalization.lift (M := P.primeCompl) (g := algebraMap (𝓞 L) L)
      (fun s => isUnit_iff_ne_zero.mpr (by
        apply (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr
        exact fun h => s.prop (h ▸ P.zero_mem)))
/-- At a prime left uninverted in a localization of the integers, an
unramified morphism with proper source and separated target fixes every
lift of a rational point under inertia. -/
theorem inertia_fixes_lifts_of_localization {L : Type} [Field L] [NumberField L]
    (M : Submonoid ℤ) (R : Type) [CommRing R] [Algebra ℤ R] [IsLocalization M R]
    {X Y : Scheme} (f : X ⟶ Y) (g : Y ⟶ Spec (.of R))
    [IsProper (f ≫ g)] [IsSeparated g] [FormallyUnramified f] [LocallyOfFiniteType f]
    (x : Spec (.of L) ⟶ X) (y : Spec (.of ℚ) ⟶ Y)
    (hxy : x ≫ f = spectrumMap (algebraMap ℚ L) ≫ y)
    (q : ℕ) (hq : q.Prime) (hinv : ∀ z : M, z.val ∉ Ideal.span {(q : ℤ)})
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (Ideal.span {(q : ℤ)})] (σ : P.inertia Gal(L/ℚ)) :
    spectrumMap σ.val.toRingHom ≫ x = x := by
  let V := Localization.AtPrime P
  let τ := localInertiaMap P σ
  let φ := localIntegerToField P
  let := φ.toAlgebra
  have hcomp : (algebraMap V L).comp (algebraMap (𝓞 L) V) = algebraMap (𝓞 L) L :=
    IsLocalization.lift_comp ..
  have : IsScalarTower (𝓞 L) V L := IsScalarTower.of_algebraMap_eq' hcomp.symm
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl V L
  have hp0 : (Ideal.span {(q : ℤ)}) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hq.ne_zero)
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 L)
    (Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P) V
  let β : R →+* V := IsLocalization.lift (M := M) (g := Int.castRingHom V) fun z => by
    have h : (z.val : 𝓞 L) ∉ P := by
      simpa only [algebraMap_int_eq, Int.coe_castRingHom] using (Ideal.mem_of_liesOver P (Ideal.span {(q : ℤ)}) z.val).not.mp (hinv z)
    simpa only [map_intCast, Int.coe_castRingHom] using
      (IsLocalization.AtPrime.isUnit_to_map_iff V P (z.val : 𝓞 L)).mpr h
  have uniqueHom {A : Type} [CommRing A] (e₁ e₂ : R →+* A) : e₁ = e₂ :=
    IsLocalization.ringHom_ext M (Subsingleton.elim _ _)
  have hστ : σ.val.toRingHom.comp (algebraMap V L) = (algebraMap V L).comp τ := by
    apply IsLocalization.ringHom_ext P.primeCompl
    apply RingHom.ext
    intro z
    simp only [RingHom.comp_apply, τ]
    rw [localInertiaMap_algebraMap P σ z]
    change σ.val (algebraMap V L (algebraMap (𝓞 L) V z)) = algebraMap V L (algebraMap (𝓞 L) V (σ.val • z))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    rfl
  apply fixed_lift_of_unramified_model τ σ.val.toRingHom hστ (residue_localInertiaMap P σ) f g x (spectrumMap β)
  · obtain ⟨u, hu⟩ := Spec.map_surjective (x ≫ f ≫ g)
    rw [← hu, ← spectrumMap_comp]
    exact congrArg (fun e : R →+* L => spectrumMap e) (uniqueHom _ u.hom)
  · rw [← spectrumMap_comp, uniqueHom (τ.comp β) β]
  · rw [hxy, ← Category.assoc, ← spectrumMap_comp]
    exact congrArg (fun e : ℚ →+* L => spectrumMap e ≫ y) (Subsingleton.elim _ _)
/-- Inertia invariance is a property of the generic morphism and can be
checked using a different integral model at each rational prime. -/
def HasUnramifiedLiftsAt {X Y : Scheme} (f : X ⟶ Y) (q : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (x : Spec (.of L) ⟶ X) (y : Spec (.of ℚ) ⟶ Y),
    x ≫ f = spectrumMap (algebraMap ℚ L) ≫ y →
    ∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (Ideal.span {(q : ℤ)})] (σ : P.inertia Gal(L/ℚ)),
      spectrumMap σ.val.toRingHom ≫ x = x
/-- A model over an integral localization unramified at the chosen prime
gives inertia-invariant lifts for the generic morphism. -/
theorem unramifiedLiftsAt_of_model {X Y X₀ Y₀ : Scheme} (q : ℕ) (hq : q.Prime)
    (M : Submonoid ℤ) (R : Type) [CommRing R] [Algebra ℤ R] [IsLocalization M R]
    (hinv : ∀ z : M, z.val ∉ Ideal.span {(q : ℤ)})
    (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀) (g : Y₀ ⟶ Spec (.of R))
    (i : X ⟶ X₀) [Mono i] (j : Y ⟶ Y₀) (hi : i ≫ f₀ = f ≫ j)
    [IsProper (f₀ ≫ g)] [IsSeparated g] [FormallyUnramified f₀] [LocallyOfFiniteType f₀] :
    HasUnramifiedLiftsAt f q := by
  intro L _ _ _ x y hx P _ _ σ
  apply (cancel_mono i).mp
  rw [Category.assoc]
  apply inertia_fixes_lifts_of_localization M R f₀ g (x ≫ i) (y ≫ j) _ q hq hinv P σ
  rw [Category.assoc, hi, ← Category.assoc, hx, Category.assoc]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
