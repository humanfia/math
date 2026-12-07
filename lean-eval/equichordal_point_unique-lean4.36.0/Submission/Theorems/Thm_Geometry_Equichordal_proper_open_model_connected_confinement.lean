import Submission.P2M.Sol_26478553fec441179fd40563a8f4d66d
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.Clopen

open Set Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_open_model_connected_confinement {M X B : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [T2Space X] [TopologicalSpace B]
    (q : X → B) (hq : Continuous q) (U : Set B) (hU : IsOpen U)
    (e : M → X) (he : Continuous e) (heo : IsOpen (range e))
    (heU : ∀ m, q (e m) ∈ U)
    (hp : IsProperMap (fun m => (⟨q (e m), heU m⟩ : U))) :
    IsClopen (Subtype.val ⁻¹' range e : Set (q ⁻¹' U)) ∧
      ∀ A : Set X, IsPreconnected A → A ⊆ q ⁻¹' U →
        (A ∩ range e).Nonempty →
        A ⊆ range e ∧
          (IsClosed A → ∀ K : Set B, IsCompact K → K ⊆ U →
            q '' A ⊆ K → IsCompact A) := by
  first
    | (revert M X B q hq U hU e he heo heU hp; exact @_root_.P2M_Sol_26478553fec441179fd40563a8f4d66d.solution)
    | (revert M X B q hq U hU e he heo heU hp; exact no_implicit_lambda% _root_.P2M_Sol_26478553fec441179fd40563a8f4d66d.solution)
    | (revert M X B q hq U hU e he heo heU hp; exact _root_.P2M_Sol_26478553fec441179fd40563a8f4d66d.solution)
    | (apply _root_.P2M_Sol_26478553fec441179fd40563a8f4d66d.solution <;> assumption)
    | exact _root_.P2M_Sol_26478553fec441179fd40563a8f4d66d.solution
    | (intros; apply _root_.P2M_Sol_26478553fec441179fd40563a8f4d66d.solution <;> assumption)
