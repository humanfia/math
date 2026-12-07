import Submission.P2M.Sol_cf64e33d831b427fb8fe3318ce1659f2
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.ContinuousOn
open Geometry.Equichordal
open Topology TopologicalSpace Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.imageGermQuotient_projection {I H E : Type*} [TopologicalSpace H] [TopologicalSpace E]
    (U : I → Set H) (f : I → H → E)
    (hU : ∀ i, IsOpen (U i)) (hf : ∀ i, ContinuousOn (f i) (U i))
    (hchart : ∀ i, IsOpenEmbedding (imageGermChart U f i)) :
    Continuous (imageGermProjection U f) ∧
      Set.range (imageGermProjection U f) = ⋃ i, f i '' U i ∧
      ∀ i (z : U i),
        pointedImageGerm (imageGermProjection U f) (imageGermChart U f i z) =
          pointedImageGerm (f i) z.1 := by
  first
    | (revert I H E U f hU hf hchart; exact @_root_.P2M_Sol_cf64e33d831b427fb8fe3318ce1659f2.solution)
    | (revert I H E U f hU hf hchart; exact no_implicit_lambda% _root_.P2M_Sol_cf64e33d831b427fb8fe3318ce1659f2.solution)
    | (revert I H E U f hU hf hchart; exact _root_.P2M_Sol_cf64e33d831b427fb8fe3318ce1659f2.solution)
    | (apply _root_.P2M_Sol_cf64e33d831b427fb8fe3318ce1659f2.solution <;> assumption)
    | exact _root_.P2M_Sol_cf64e33d831b427fb8fe3318ce1659f2.solution
    | (intros; apply _root_.P2M_Sol_cf64e33d831b427fb8fe3318ce1659f2.solution <;> assumption)
