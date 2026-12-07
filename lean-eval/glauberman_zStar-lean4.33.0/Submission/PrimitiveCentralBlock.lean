import Submission.ModularCentralCharacterBlock

namespace Submission

open CategoryTheory

noncomputable section

private theorem ofModule'_asAlgebraHom_apply_apply
    {k G M : Type} [Field k] [Group G] [AddCommGroup M]
    [Module k M] [Module (MonoidAlgebra k G) M]
    [IsScalarTower k (MonoidAlgebra k G) M]
    (a : MonoidAlgebra k G) (x : M) :
    (Representation.ofModule' M).asAlgebraHom a x = a • x := by
  apply MonoidAlgebra.induction_on a
  · intro g
    simp only [one_smul, MonoidAlgebra.lift_symm_apply,
      MonoidAlgebra.of_apply, Representation.asAlgebraHom_single,
      Representation.ofModule', Algebra.lsmul_apply]
  · intro b c hb hc
    simp only [hb, hc, map_add, add_smul, LinearMap.add_apply]
  · intro r b hb
    simp only [hb, map_smul, LinearMap.smul_apply, smul_assoc]

theorem exists_blockIdempotent_eq_of_primitiveCentral
    {G : Type} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G)
    (he : IsPrimitiveCentralIdempotent e) :
    ∃ B : BrauerBlock G, e = blockIdempotent B := by
  let ideal : Ideal (MonoidAlgebra BrauerField G) := Ideal.span {e}
  let representation : FDRep BrauerField G :=
    FDRep.of (Representation.ofModule' ideal)
  let generator : ideal := ⟨e, Ideal.mem_span_singleton_self e⟩
  have hgeneratorNe : generator ≠ 0 := by
    intro hzero
    apply he.2.2.1
    exact congrArg Subtype.val hzero
  letI : Nontrivial ideal := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hsubsingleton
    exact hgeneratorNe (Subsingleton.elim generator 0)
  have heAction : modularRepresentationAction representation e = 1 := by
    apply LinearMap.ext
    intro x
    change (Representation.ofModule' ideal).asAlgebraHom e x = x
    rw [ofModule'_asAlgebraHom_apply_apply]
    apply Subtype.ext
    change e * (x : MonoidAlgebra BrauerField G) = x
    refine Submodule.span_induction
      (p := fun y _ ↦ e * y = y) ?_ ?_ ?_ ?_ x.property
    · intro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst y
      exact he.1.eq
    · simp
    · intro left right _ _ hleft hright
      rw [mul_add, hleft, hright]
    · intro a y _ hy
      calc
        e * (a * y) = (e * a) * y := by rw [mul_assoc]
        _ = (a * e) * y := by rw [he.2.1]
        _ = a * (e * y) := by rw [mul_assoc]
        _ = a * y := by rw [hy]
  letI : Nontrivial representation := by
    change Nontrivial ideal
    infer_instance
  obtain ⟨W, _, hWsimple⟩ :=
    exists_nonzero_simpleSubrepresentation_public representation
  let simpleRepresentation : FDRep BrauerField G :=
    brauerSubrepresentation representation W
  letI : Simple simpleRepresentation := hWsimple
  let φ : BrauerIrrep G := IrrepIndex.mk
    (⟨simpleRepresentation, hWsimple⟩ : SimpleFDRep BrauerField G)
  have hφIso : Nonempty (φ.rep ≅ simpleRepresentation) :=
    IrrepIndex.rep_mk_iso
      (⟨simpleRepresentation, hWsimple⟩ : SimpleFDRep BrauerField G)
  have hsimpleAction :
      modularRepresentationAction simpleRepresentation e = 1 :=
    modularRepresentationAction_subrepresentation_eq_one
      representation W e heAction
  have hφAction : modularGroupAlgebraAction φ e = 1 := by
    change modularRepresentationAction φ.rep e = 1
    exact modularRepresentationAction_iso_eq_one hφIso.some.symm e
      hsimpleAction
  let B : BrauerBlock G := Quotient.mk' (Sum.inr φ : BlockVertex G)
  refine ⟨B, primitiveCentralIdempotent_eq_of_actions_one φ he
    (blockIdempotent_primitive B) hφAction ?_⟩
  exact (blockIdempotent_represents B φ).mp rfl

end

end Submission
