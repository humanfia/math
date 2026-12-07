import Submission.P2M.Context_f225696f21e644c1969de80f6adeebb7
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
                                                        

open Topology Filter Set

theorem _root_.P2M_Sol_e55e0602a2d548a797a10c739d3852e5.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (F G : Filter X)
    (hF : e.source ∈ F) (hG : e.source ∈ G) :
    Filter.map e F = Filter.map e G ↔ F = G := by
  have hleft (l : Filter X) (hl : e.source ∈ l) :
      Filter.map e.symm (Filter.map e l) = l := by
    rw [Filter.map_map]
    calc
      Filter.map ((e.symm : Y → X) ∘ (e : X → Y)) l = Filter.map id l := by
        apply Filter.map_congr
        filter_upwards [hl] with x hx
        exact e.left_inv hx
      _ = l := Filter.map_id
  constructor
  · intro heq
    rw [← hleft F hF, ← hleft G hG, heq]
  · rintro rfl
    rfl

