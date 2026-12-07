import Submission.InvariantSubspaceTrace
import Submission.BrauerCompositionSupport

namespace Submission

noncomputable section

theorem modularRepresentationAction_subrepresentation_invariant
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V))
    (e : MonoidAlgebra BrauerField G) :
    W.toSubmodule ≤ W.toSubmodule.comap (modularRepresentationAction V e) := by
  intro v hv
  let x : W := ⟨v, hv⟩
  have haction := modularRepresentationAction_subrepresentation_val V W e x
  change modularRepresentationAction V e v ∈ W.toSubmodule
  rw [← haction]
  exact (modularRepresentationAction (brauerSubrepresentation V W) e x).property

theorem modularRepresentationAction_restrict_subrepresentation
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V))
    (e : MonoidAlgebra BrauerField G) :
    (modularRepresentationAction V e).restrict
        (modularRepresentationAction_subrepresentation_invariant V W e) =
      modularRepresentationAction (brauerSubrepresentation V W) e := by
  ext x
  exact (modularRepresentationAction_subrepresentation_val V W e x).symm

theorem modularRepresentationAction_quotient
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V))
    (e : MonoidAlgebra BrauerField G) :
    W.toSubmodule.mapQ W.toSubmodule (modularRepresentationAction V e)
        (modularRepresentationAction_subrepresentation_invariant V W e) =
      modularRepresentationAction (brauerQuotientRepresentation V W) e := by
  apply LinearMap.ext
  intro quotient
  refine Submodule.Quotient.induction_on W.toSubmodule quotient ?_
  intro x
  rw [Submodule.mapQ_apply]
  exact (modularRepresentationAction_quotient_mk V W e x).symm

set_option maxHeartbeats 2000000 in
theorem trace_modularRepresentationAction_eq_subrepresentation_add_quotient
    {G : Type*} [Group G]
    (V : FDRep BrauerField G) (W : Subrepresentation (FDRep.ρ V))
    (e : MonoidAlgebra BrauerField G) :
    LinearMap.trace BrauerField V (modularRepresentationAction V e) =
      LinearMap.trace BrauerField (brauerSubrepresentation V W)
          (modularRepresentationAction (brauerSubrepresentation V W) e) +
        LinearMap.trace BrauerField (brauerQuotientRepresentation V W)
          (modularRepresentationAction (brauerQuotientRepresentation V W) e) := by
  change LinearMap.trace BrauerField V (modularRepresentationAction V e) =
    LinearMap.trace BrauerField W.toSubmodule
        (modularRepresentationAction (brauerSubrepresentation V W) e) +
      LinearMap.trace BrauerField (V ⧸ W.toSubmodule)
        (modularRepresentationAction (brauerQuotientRepresentation V W) e)
  have htrace := trace_eq_trace_restrict_add_trace_quotient
    (K := BrauerField) (V := V) W.toSubmodule
    (modularRepresentationAction V e)
      (modularRepresentationAction_subrepresentation_invariant V W e)
  simpa only [modularRepresentationAction_restrict_subrepresentation,
    modularRepresentationAction_quotient] using htrace

end

end Submission
