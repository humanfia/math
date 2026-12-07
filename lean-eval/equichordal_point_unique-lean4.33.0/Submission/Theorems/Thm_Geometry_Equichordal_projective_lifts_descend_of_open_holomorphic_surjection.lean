import Submission.P2M.Sol_f2e2e92ab281445f811feeae828157cf
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Maps.OpenQuotient

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.projective_lifts_descend_of_open_holomorphic_surjection {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    (q : X → Y) (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q)
    (hopen : IsOpenQuotientMap q)
    (n : ℕ) (f : X → CP n) (p : Y → CP n)
    (hf : HasLocalHolomorphicProjectiveLifts n f) (hcomm : p ∘ q = f) :
    HasLocalHolomorphicProjectiveLifts n p := by
  first
    | (revert X Y q hq hopen n f p hf hcomm; exact @_root_.P2M_Sol_f2e2e92ab281445f811feeae828157cf.solution)
    | (revert X Y q hq hopen n f p hf hcomm; exact no_implicit_lambda% _root_.P2M_Sol_f2e2e92ab281445f811feeae828157cf.solution)
    | (revert X Y q hq hopen n f p hf hcomm; exact _root_.P2M_Sol_f2e2e92ab281445f811feeae828157cf.solution)
    | (apply _root_.P2M_Sol_f2e2e92ab281445f811feeae828157cf.solution <;> assumption)
    | exact _root_.P2M_Sol_f2e2e92ab281445f811feeae828157cf.solution
    | (intros; apply _root_.P2M_Sol_f2e2e92ab281445f811feeae828157cf.solution <;> assumption)
