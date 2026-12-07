import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtalePencil
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace SectionComponent
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
variable {X S : Scheme.{u}}
/-- The image of a section of an étale morphism is open. -/
theorem openImmersion_of_section (f : X ⟶ S) [Etale f] (s : S ⟶ X)
    (hs : s ≫ f = 𝟙 _) : IsOpenImmersion s := by
  let g := pullback.lift (𝟙 X) (f ≫ s) (show 𝟙 X ≫ f = (f ≫ s) ≫ f by simp [hs])
  have h : IsPullback s s g (pullback.diagonal f) := by
    refine ⟨⟨pullback.hom_ext (by simp [g]) (by simp [g, reassoc_of% hs])⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun t ↦ t.fst ≫ f) ?_ ?_ ?_⟩⟩
    · intro t
      have h₁ := congrArg (· ≫ pullback.fst f f) t.condition
      have h₂ := congrArg (· ≫ pullback.snd f f) t.condition
      simp only [Category.assoc, g, pullback.lift_fst, pullback.diagonal_fst,
        pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at h₁ h₂
      exact (Category.assoc ..).trans (h₂.trans h₁.symm)
    · intro t
      simpa only [Category.assoc, g, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id]
        using congrArg (· ≫ pullback.snd f f) t.condition
    · intro t l h₁ _
      simp only [← h₁, Category.assoc, hs, Category.comp_id]
  exact MorphismProperty.of_isPullback h.flip (inferInstance : IsOpenImmersion (pullback.diagonal f))
/-- Inside the inverse image of an embedded section of the target, a lift
through a separated morphism splits off as a clopen subset if the morphism
is étale in a neighborhood of the lift. -/
theorem clopen_preimage {P U T : Scheme.{u}} (v : X ⟶ P) [IsSeparated v]
    (z : S ⟶ P) [IsPreimmersion z] (i : U ⟶ X) [IsOpenImmersion i]
    [Etale (i ≫ v)] (c : S ⟶ U) (hc : c ≫ i ≫ v = z)
    (a : T ⟶ X) (b : T ⟶ S) (hw : a ≫ v = b ≫ z) :
    IsClopen (a ⁻¹' Set.range (c ≫ i)) := by
  let v' := pullback.snd v z
  let k := pullback.lift c (𝟙 S) (show c ≫ (i ≫ v) = 𝟙 S ≫ z by simpa using hc)
  let h := pullback.map (i ≫ v) z v z i (𝟙 _) (𝟙 _) (by simp) (by simp)
  let l := k ≫ h
  have : IsOpenImmersion h := MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (inferInstance : IsOpenImmersion i) (inferInstance : IsOpenImmersion (𝟙 S))
    rfl (Category.id_comp _)
  have : IsOpenImmersion k := openImmersion_of_section (pullback.snd (i ≫ v) z) k
    (pullback.lift_snd ..)
  have : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion (k ≫ h))
  have hl : l ≫ pullback.fst v z = c ≫ i := by simp [l,k,h]
  have hls : l ≫ v' = 𝟙 S := by simp [l,k,h,v']
  have : IsClosedImmersion (l ≫ v') := hls ▸ inferInstanceAs (IsClosedImmersion (𝟙 S))
  have : IsClosedImmersion l := IsClosedImmersion.of_comp l v'
  have hcl : IsClopen (Set.range l) :=
    ⟨l.isClosedEmbedding.isClosed_range,l.isOpenEmbedding.isOpen_range⟩
  let g := pullback.lift a b hw
  have hinj := (pullback.fst v z).isEmbedding.injective
  have he : g ⁻¹' Set.range l = a ⁻¹' Set.range (c ≫ i) := by
    ext x
    constructor
    · rintro ⟨y,hy⟩
      exact ⟨y, congr($(hl.symm) y) |>.trans ((congrArg (pullback.fst v z) hy).trans
        congr($(pullback.lift_fst a b hw) x))⟩
    · rintro ⟨y,hy⟩
      exact ⟨y, hinj ((congr($(hl) y)).trans (hy.trans (congr($(pullback.lift_fst a b hw) x)).symm))⟩
  exact he ▸ hcl.preimage g.continuous
/-- A clopen subset of the zero locus of `t` admits an affine lift of its
idempotent. The relation exhibited here gives a second expression for
`e / t` wherever `e - 1` is invertible. -/
theorem exists_separator {A : Type*} [CommRing A] (t : A) (Z : Set (PrimeSpectrum A))
    (hc : IsClopen (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {t})) ⁻¹' Z)) :
    ∃ e z : A, e * (e - 1) = t * z ∧
      ∀ p : PrimeSpectrum A, t ∈ p.asIdeal → (e ∉ p.asIdeal ↔ p ∈ Z) := by
  let I := Ideal.span {t}
  let q := Ideal.Quotient.mk I
  obtain ⟨v,hv,hZ⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hc
  obtain ⟨e,he⟩ := Ideal.Quotient.mk_surjective (I := I) v
  have hz : q (e * (e - 1)) = 0 := by
    rw [map_mul, map_sub, map_one]
    change Ideal.Quotient.mk I e * (Ideal.Quotient.mk I e - 1) = 0
    rw [he, mul_sub, hv.eq, mul_one, sub_self]
  obtain ⟨z,hz'⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
  refine ⟨e,z,hz',fun p hp ↦ ?_⟩
  obtain ⟨w, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap q) := by
    rw [range_comap_of_surjective _ _ (Ideal.Quotient.mk_surjective (I := I)),
      Ideal.mk_ker, PrimeSpectrum.zeroLocus_span]
    exact Set.singleton_subset_iff.mpr hp
  change q e ∉ w.asIdeal ↔ w ∈ PrimeSpectrum.comap q ⁻¹' Z
  rw [show q e = v from he, hZ]
  rfl
open Polynomial EtalePencil
open scoped Polynomial
/-- Isolate the chosen lift of zero on the affine chart by an idempotent
modulo its coordinate. -/
theorem separator_of_etale_lift {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (t : A) {U : Scheme.{u}} (i : U ⟶ Spec (.of A)) [IsOpenImmersion i]
    [Etale (i ≫ Spec.map (CommRingCat.ofHom (aeval (R := R) t).toRingHom))]
    (c : Spec (.of R) ⟶ U)
    (hc : c ≫ i ≫ Spec.map (CommRingCat.ofHom (aeval t).toRingHom) = zeroSection R) :
    ∃ e z : A, e * (e - 1) = t * z ∧ ∀ p : PrimeSpectrum A, t ∈ p.asIdeal →
      (e ∉ p.asIdeal ↔ p ∈ Set.range (c ≫ i)) := by
  let I := Ideal.span {t}
  let q := Ideal.Quotient.mk I
  let a := Spec.map (CommRingCat.ofHom q)
  let b := Spec.map (CommRingCat.ofHom (q.comp (algebraMap R A)))
  let v := Spec.map (CommRingCat.ofHom (aeval (R := R) t).toRingHom)
  have : IsClosedImmersion (zeroSection R) :=
    IsClosedImmersion.spec_of_surjective _ (fun r ↦ ⟨C r, by simp⟩)
  have hw : a ≫ v = b ≫ zeroSection R := by
    rw [show a ≫ v = Spec.map _ from (Spec.map_comp _ _).symm,
      show b ≫ zeroSection R = Spec.map _ from (Spec.map_comp _ _).symm]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro r
      change q (aeval t (C r)) = q (algebraMap R A (Polynomial.eval 0 (C r)))
      simp
    · change q (aeval t Polynomial.X) = q (algebraMap R A (Polynomial.eval 0 Polynomial.X))
      simp only [aeval_X, eval_X, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
  exact exists_separator t _ (clopen_preimage v (zeroSection R) i c hc a b hw)
end
end SectionComponent
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
