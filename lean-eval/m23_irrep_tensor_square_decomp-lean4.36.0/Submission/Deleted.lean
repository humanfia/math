import Submission.Complements
import Submission.Helpers

namespace Submission.Deleted

open Representation

attribute [local instance] Helpers.fixedByFintype

variable {G X : Type*} [Group G] [Fintype X] [MulAction G X]

@[reducible] noncomputable def deletedComplexField : Field ℂ :=
  { Complex.instField with
    toSemiring := Complex.instSemiring }

attribute [local instance] deletedComplexField

noncomputable def complexCharacter {H W : Type*} [Monoid H]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ H W) : H → ℂ :=
  @Representation.character H ℂ W inferInstance deletedComplexField inferInstance
    inferInstance ρ

noncomputable def permRep : Representation ℂ G (X →₀ ℂ) where
  toFun g := Finsupp.lmapDomain ℂ ℂ (g • ·)
  map_one' := by
    ext x y
    simp
  map_mul' g h := by
    ext x y
    simp [mul_smul]

omit [Fintype X] in
@[simp] theorem permRep_single (g : G) (x : X) (r : ℂ) :
    permRep (G := G) (X := X) g (Finsupp.single x r) =
      Finsupp.single (g • x) r := by
  simp [permRep]

noncomputable def allOnes : X →₀ ℂ :=
  (Finsupp.equivFunOnFinite : (X →₀ ℂ) ≃ (X → ℂ)).symm (fun _ => 1)

@[simp] theorem allOnes_apply (x : X) : allOnes (X := X) x = 1 := by
  simp [allOnes]

@[simp] theorem permRep_allOnes (g : G) :
    permRep (G := G) (X := X) g (allOnes (X := X)) = allOnes (X := X) := by
  ext x
  change (Finsupp.mapDomain (g • ·) (allOnes (X := X))) x = 1
  rw [show x = g • (g⁻¹ • x) by simp]
  exact (Finsupp.mapDomain_apply_of_injective (f := (g • ·)) (MulAction.injective g) _ _).trans
    (allOnes_apply _)

noncomputable def constantSubrep : Subrepresentation (permRep (G := G) (X := X)) where
  toSubmodule := ℂ ∙ allOnes (X := X)
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨a, rfl⟩ := hv
    refine ⟨a, ?_⟩
    rw [map_smul, permRep_allOnes]

theorem allOnes_ne_zero [Nonempty X] : (allOnes : X →₀ ℂ) ≠ 0 := by
  intro h
  let x := Classical.arbitrary X
  have hx := congrArg (fun f : X →₀ ℂ => f x) h
  have hx' : (1 : ℂ) = 0 := by
    change allOnes (X := X) x = (0 : X →₀ ℂ) x at hx
    rw [allOnes_apply, Finsupp.zero_apply] at hx
    exact hx
  exact one_ne_zero hx'

theorem finrank_constantSubrep [Nonempty X] :
    Module.finrank ℂ (constantSubrep (G := G) (X := X)).toSubmodule = 1 := by
  exact finrank_span_singleton (allOnes_ne_zero (X := X))

theorem constantSubrep_apply (g : G)
    (v : (constantSubrep (G := G) (X := X)).toSubmodule) :
    (constantSubrep (G := G) (X := X)).toRepresentation g v = v := by
  apply Subtype.ext
  change permRep (G := G) (X := X) g (v : X →₀ ℂ) = v
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.property
  rw [← ha, map_smul, permRep_allOnes]

theorem character_constantSubrep [Nonempty X] (g : G) :
    complexCharacter
        (W := (constantSubrep (G := G) (X := X)).toSubmodule)
        ((constantSubrep (G := G) (X := X)).toRepresentation) g =
      (1 : ℂ) := by
  rw [complexCharacter, Representation.character]
  have heq : (constantSubrep (G := G) (X := X)).toRepresentation g =
      LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact constantSubrep_apply g v
  rw [heq, LinearMap.trace_id, finrank_constantSubrep]
  norm_num

section FiniteGroup

variable [Finite G]

local instance groupCard_neZero : NeZero (Nat.card G : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr (Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩)⟩

noncomputable abbrev deletedSubrep : Subrepresentation (permRep (G := G) (X := X)) :=
  Complements.complement permRep constantSubrep

noncomputable abbrev deletedRep : Representation ℂ G
    (deletedSubrep (G := G) (X := X)).toSubmodule :=
  deletedSubrep.toRepresentation

omit [Finite G] in
theorem finrank_permRep : Module.finrank ℂ (X →₀ ℂ) = Fintype.card X := by
  simp

theorem finrank_deletedRep [Nonempty X] :
    Module.finrank ℂ (deletedSubrep (G := G) (X := X)).toSubmodule =
      Fintype.card X - 1 := by
  have h := Complements.finrank_add_finrank_complement
    (permRep (G := G) (X := X)) (constantSubrep (G := G) (X := X))
  have h' : 1 + Module.finrank ℂ
      (deletedSubrep (G := G) (X := X)).toSubmodule = Fintype.card X := by
    simpa only [finrank_constantSubrep, finrank_permRep] using h
  have hx : 0 < Fintype.card X := Fintype.card_pos
  omega

omit [Finite G] in
theorem character_permRep (g : G) :
    complexCharacter (W := X →₀ ℂ) (permRep (G := G) (X := X)) g =
      (Fintype.card (MulAction.fixedBy X g) : ℂ) := by
  classical
  rw [complexCharacter, Representation.character,
    LinearMap.trace_eq_matrix_trace ℂ
      (Finsupp.basisSingleOne (R := ℂ) (ι := X)), Matrix.trace]
  simp [LinearMap.toMatrix_apply, permRep_single,
    MulAction.fixedBy, Finsupp.single_apply, eq_comm, Fintype.card_subtype]

theorem character_deletedRep [Nonempty X] (g : G) :
    complexCharacter
        (W := (deletedSubrep (G := G) (X := X)).toSubmodule)
        (deletedRep (G := G) (X := X)) g =
      (Fintype.card (MulAction.fixedBy X g) : ℂ) - 1 := by
  have h := @Complements.character_eq_add_character_complement
    ℂ G (X →₀ ℂ) deletedComplexField inferInstance inferInstance inferInstance
    (permRep (G := G) (X := X)) inferInstance inferInstance
    (constantSubrep (G := G) (X := X)) g
  change complexCharacter (permRep (G := G) (X := X)) g =
      complexCharacter
          (W := (constantSubrep (G := G) (X := X)).toSubmodule)
          ((constantSubrep (G := G) (X := X)).toRepresentation) g +
        complexCharacter
          (W := (deletedSubrep (G := G) (X := X)).toSubmodule)
          (deletedRep (G := G) (X := X)) g at h
  rw [character_permRep, character_constantSubrep] at h
  apply (eq_sub_iff_add_eq).2
  simpa only [add_comm] using h.symm

end FiniteGroup

end Submission.Deleted
