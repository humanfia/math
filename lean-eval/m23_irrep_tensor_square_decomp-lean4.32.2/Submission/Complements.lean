import Mathlib

open scoped MonoidAlgebra

namespace Submission.Complements

open Representation

variable {k G V : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V]

noncomputable def complement (rho : Representation k G V)
    [rho.IsSemisimpleRepresentation] (S : Subrepresentation rho) :
    Subrepresentation rho :=
  (exists_isCompl S).choose

theorem isCompl_complement (rho : Representation k G V)
    [rho.IsSemisimpleRepresentation] (S : Subrepresentation rho) :
    IsCompl S (complement rho S) :=
  (exists_isCompl S).choose_spec

theorem isCompl_toSubmodule (rho : Representation k G V)
    [rho.IsSemisimpleRepresentation] (S : Subrepresentation rho) :
    IsCompl S.toSubmodule (complement rho S).toSubmodule := by
  constructor
  · rw [disjoint_iff] at ⊢
    exact congrArg Subrepresentation.toSubmodule
      (show S ⊓ complement rho S = ⊥ from (isCompl_complement rho S).inf_eq_bot)
  · rw [codisjoint_iff] at ⊢
    exact congrArg Subrepresentation.toSubmodule
      (show S ⊔ complement rho S = ⊤ from (isCompl_complement rho S).sup_eq_top)

noncomputable def prodEquiv (rho : Representation k G V)
    [rho.IsSemisimpleRepresentation] (S : Subrepresentation rho) :
    (S.toSubmodule × (complement rho S).toSubmodule) ≃ₗ[k] V :=
  S.toSubmodule.prodEquivOfIsCompl (complement rho S).toSubmodule
    (isCompl_toSubmodule rho S)

noncomputable def representationEquiv (rho : Representation k G V)
    [rho.IsSemisimpleRepresentation] (S : Subrepresentation rho) :
    (S.toRepresentation.prod (complement rho S).toRepresentation).Equiv rho :=
  Representation.Equiv.mk (prodEquiv rho S) fun g => by
    apply LinearMap.ext
    intro x
    change rho g (x.1 : V) + rho g (x.2 : V) =
      rho g ((x.1 : V) + (x.2 : V))
    exact ((rho g).map_add (x.1 : V) (x.2 : V)).symm

theorem finrank_add_finrank_complement (rho : Representation k G V)
    [rho.IsSemisimpleRepresentation] [Module.Finite k V]
    (S : Subrepresentation rho) :
    Module.finrank k S.toSubmodule +
      Module.finrank k (complement rho S).toSubmodule = Module.finrank k V := by
  rw [← Module.finrank_prod]
  exact LinearEquiv.finrank_eq (prodEquiv rho S)

theorem character_eq_add_character_complement (rho : Representation k G V)
    [rho.IsSemisimpleRepresentation] [Module.Finite k V]
    (S : Subrepresentation rho) (g : G) :
    rho.character g = S.toRepresentation.character g +
      (complement rho S).toRepresentation.character g := by
  have hchar := Representation.char_iso (representationEquiv rho S)
  calc
    rho.character g =
        (S.toRepresentation.prod
          (complement rho S).toRepresentation).character g :=
      (congrFun hchar g).symm
    _ = S.toRepresentation.character g +
        (complement rho S).toRepresentation.character g := by
      simp only [Representation.character]
      change LinearMap.trace k
          (S.toSubmodule × (complement rho S).toSubmodule)
          ((S.toRepresentation g).prodMap
            ((complement rho S).toRepresentation g)) = _
      exact LinearMap.trace_prodMap' _ _

end Submission.Complements
