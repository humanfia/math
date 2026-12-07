import Mathlib
namespace Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
namespace GenericBlocks
noncomputable section
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
/-- Embeddings into a normal field are conjugate under its automorphism group. -/
theorem conjugate [Normal K E] (f g : F →ₐ[K] E) :
    ∃ σ : Gal(E/K), σ.toAlgHom.comp f = g := by
  let t := f.equivFieldRange.symm.trans g.equivFieldRange
  refine ⟨t.liftNormal E, AlgHom.ext fun x ↦ ?_⟩
  exact (t.liftNormal_commutes E (f.equivFieldRange x)).trans
    (congrArg Subtype.val (congrArg g.equivFieldRange (f.equivFieldRange.symm_apply_apply x)))
/-- A Galois-invariant equivalence relation on the embeddings into a finite
Galois extension is agreement on an intermediate field of the source. -/
theorem exists_field [IsGalois K E] [FiniteDimensional K E] (i : F →ₐ[K] E)
    (r : (F →ₐ[K] E) → (F →ₐ[K] E) → Prop) (hr : Equivalence r)
    (stable : ∀ (σ : Gal(E/K)) (f g : F →ₐ[K] E), r f g →
      r (σ.toAlgHom.comp f) (σ.toAlgHom.comp g)) :
    ∃ L : IntermediateField K F, ∀ f g : F →ₐ[K] E, r f g ↔ ∀ x ∈ L, f x = g x := by
  let H : Subgroup Gal(E/K) :=
    { carrier := {σ | r i (σ.toAlgHom.comp i)}
      one_mem' := hr.refl i
      mul_mem' := fun {σ τ} hσ hτ ↦ hr.trans hσ (stable σ _ _ hτ)
      inv_mem' := fun {σ} hσ ↦ hr.symm (by
        have h := stable σ.symm _ _ hσ
        rwa [show σ.symm.toAlgHom.comp (σ.toAlgHom.comp i) = i from
          AlgHom.ext fun x ↦ σ.symm_apply_apply (i x)] at h) }
  let P := IntermediateField.fixedField H
  have hp : P ≤ i.fieldRange := by
    rw [← IsGalois.fixedField_fixingSubgroup i.fieldRange]
    apply IntermediateField.fixedField_le
    intro σ hσ
    have hi : σ.toAlgHom.comp i = i := AlgHom.ext fun x ↦
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ (i x) ⟨x,rfl⟩
    change r i (σ.toAlgHom.comp i)
    rw [hi]
    exact hr.refl i
  let L := P.comap i
  have base (f : F →ₐ[K] E) : r i f ↔ ∀ x ∈ L, i x = f x := by
    obtain ⟨σ,rfl⟩ := conjugate i f
    change σ ∈ H ↔ _
    rw [← IntermediateField.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · exact fun h x hx ↦ (h (i x) hx).symm
    · intro h y hy
      obtain ⟨x,rfl⟩ := hp hy
      exact (h x hy).symm
  refine ⟨L, fun f g ↦ ?_⟩
  obtain ⟨σ,rfl⟩ := conjugate i f
  let d := σ.symm.toAlgHom.comp g
  have h₁ : σ.symm.toAlgHom.comp (σ.toAlgHom.comp i) = i :=
    AlgHom.ext fun x ↦ σ.symm_apply_apply (i x)
  have h₂ : σ.toAlgHom.comp d = g := AlgHom.ext fun x ↦ σ.apply_symm_apply (g x)
  constructor
  · intro h x hx
    have t := stable σ.symm _ _ h
    rw [h₁] at t
    exact (congrArg σ ((base d).mp t x hx)).trans (σ.apply_symm_apply _)
  · intro h
    rw [← h₂]
    apply stable σ _ _ ((base d).mpr ?_)
    exact fun x hx ↦ σ.injective ((h x hx).trans (σ.apply_symm_apply _).symm)
/-- In an algebraic closure it suffices to apply the finite result to the
normal closure of the field indexing the embeddings. -/
theorem exists_field_closure [FiniteDimensional K F] [CharZero K]
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Normal K Ω]
    (r : (F →ₐ[K] Ω) → (F →ₐ[K] Ω) → Prop) (hr : Equivalence r)
    (stable : ∀ (σ : Gal(Ω/K)) (f g : F →ₐ[K] Ω), r f g →
      r (σ.toAlgHom.comp f) (σ.toAlgHom.comp g)) :
    ∃ L : IntermediateField K F, ∀ f g : F →ₐ[K] Ω, r f g ↔ ∀ x ∈ L, f x = g x := by
  let N := IntermediateField.normalClosure K F Ω
  let ι : F →ₐ[K] Ω := IsAlgClosed.lift
  let t : F →ₐ[K] N := ι.codRestrict _ fun x ↦ ι.fieldRange_le_normalClosure ⟨x,rfl⟩
  let r' (f g : F →ₐ[K] N) := r (N.val.comp f) (N.val.comp g)
  have equiv : Equivalence r' := ⟨fun x ↦ hr.refl _, fun h ↦ hr.symm h, fun h h' ↦ hr.trans h h'⟩
  have inv (σ : Gal(N/K)) (f g : F →ₐ[K] N) (h : r' f g) :
      r' (σ.toAlgHom.comp f) (σ.toAlgHom.comp g) := by
    have he (j : F →ₐ[K] N) : (σ.liftNormal Ω).toAlgHom.comp (N.val.comp j) =
        N.val.comp (σ.toAlgHom.comp j) := AlgHom.ext fun x ↦ σ.liftNormal_commutes Ω (j x)
    have hs := stable (σ.liftNormal Ω) _ _ h
    rw [he f, he g] at hs
    exact hs
  have : IsGalois K N := ⟨⟩
  obtain ⟨L,hL⟩ := exists_field t r' equiv inv
  refine ⟨L,fun f g ↦ ?_⟩
  let f' : F →ₐ[K] N := f.codRestrict _ fun x ↦ f.fieldRange_le_normalClosure ⟨x,rfl⟩
  let g' : F →ₐ[K] N := g.codRestrict _ fun x ↦ g.fieldRange_le_normalClosure ⟨x,rfl⟩
  exact (hL f' g').trans ⟨fun h x hx ↦ congrArg Subtype.val (h x hx),
    fun h x hx ↦ Subtype.ext (h x hx)⟩
end
end GenericBlocks
end Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag
