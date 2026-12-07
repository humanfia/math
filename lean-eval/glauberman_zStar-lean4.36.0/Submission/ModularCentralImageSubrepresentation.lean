import Submission.ModularSubrepresentationTrace
import Submission.ModularCentralCharacter

namespace Submission

noncomputable section

noncomputable def modularCentralActionIntertwiningMap
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (e : ModularGroupAlgebraCenter G) :
    Representation.IntertwiningMap (FDRep.ρ V) (FDRep.ρ V) :=
  (modularRepresentationAction V e.1).intertwiningMap_of_isIntertwiningMap
    (FDRep.ρ V) (FDRep.ρ V)
    (fun g v ↦ by
      have hcenter := Subalgebra.mem_center_iff.mp e.2
        (MonoidAlgebra.single g 1)
      have hmapped := congrArg (modularRepresentationAction V) hcenter
      rw [map_mul, map_mul] at hmapped
      have hmapped' : FDRep.ρ V g * modularRepresentationAction V e.1 =
          modularRepresentationAction V e.1 * FDRep.ρ V g := by
        simpa only [modularRepresentationAction, MonoidAlgebra.of_apply,
          Representation.asAlgebraHom_single, one_smul] using hmapped
      exact LinearMap.congr_fun hmapped'.symm v)

noncomputable def modularCentralActionRange
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (e : ModularGroupAlgebraCenter G) :
    Subrepresentation (FDRep.ρ V) :=
  (modularCentralActionIntertwiningMap V e).range

set_option backward.isDefEq.respectTransparency false in
theorem modularRepresentationAction_centralRange_eq_one
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (e : ModularGroupAlgebraCenter G)
    (he : IsIdempotentElem e.1) :
    modularRepresentationAction
        (brauerSubrepresentation V (modularCentralActionRange V e)) e.1 = 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [modularRepresentationAction_subrepresentation_val]
  change modularRepresentationAction V e.1 x.1 = x.1
  obtain ⟨v, hv⟩ := x.2
  change modularRepresentationAction V e.1 v = x.1 at hv
  calc
    modularRepresentationAction V e.1 x.1 =
        modularRepresentationAction V e.1
          (modularRepresentationAction V e.1 v) := by rw [hv]
    _ = modularRepresentationAction V (e.1 * e.1) v := by
      rw [map_mul]
      rfl
    _ = modularRepresentationAction V e.1 v := by rw [he.eq]
    _ = x.1 := hv

theorem modularRepresentationAction_centralRangeQuotient_eq_zero
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (e : ModularGroupAlgebraCenter G)
    (z : MonoidAlgebra BrauerField G) (hz : e.1 * z = z) :
    modularRepresentationAction
        (brauerQuotientRepresentation V (modularCentralActionRange V e)) z = 0 := by
  apply LinearMap.ext
  intro quotient
  refine Submodule.Quotient.induction_on
    (modularCentralActionRange V e).toSubmodule quotient ?_
  intro v
  rw [modularRepresentationAction_quotient_mk]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change modularRepresentationAction V z v ∈ modularCentralActionRange V e
  refine ⟨modularRepresentationAction V z v, ?_⟩
  change modularRepresentationAction V e.1
      (modularRepresentationAction V z v) = modularRepresentationAction V z v
  calc
    modularRepresentationAction V e.1
        (modularRepresentationAction V z v) =
      modularRepresentationAction V (e.1 * z) v := by
        rw [map_mul]
        rfl
    _ = modularRepresentationAction V z v := by rw [hz]

theorem trace_modularRepresentationAction_eq_centralRange
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (e : ModularGroupAlgebraCenter G)
    (z : MonoidAlgebra BrauerField G) (hz : e.1 * z = z) :
    LinearMap.trace BrauerField V (modularRepresentationAction V z) =
      LinearMap.trace BrauerField
        (brauerSubrepresentation V (modularCentralActionRange V e))
        (modularRepresentationAction
          (brauerSubrepresentation V (modularCentralActionRange V e)) z) := by
  rw [trace_modularRepresentationAction_eq_subrepresentation_add_quotient
    V (modularCentralActionRange V e) z,
    modularRepresentationAction_centralRangeQuotient_eq_zero V e z hz,
    map_zero, add_zero]

end

end Submission
