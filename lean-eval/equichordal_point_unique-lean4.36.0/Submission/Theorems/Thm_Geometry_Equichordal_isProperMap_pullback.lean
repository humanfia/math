import Submission.P2M.Sol_051c2eb6f48b45409e4b97c241abb6b9
import Mathlib.Topology.Maps.Proper.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.isProperMap_pullback {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → Z) (g : X → Z)
    (hf : IsProperMap f) (hg : Continuous g) :
    IsProperMap (fun z : {z : X × Y // g z.1 = f z.2} => z.val.1) := by
  first
    | (revert X Y Z f g hf hg; exact @_root_.P2M_Sol_051c2eb6f48b45409e4b97c241abb6b9.solution)
    | (revert X Y Z f g hf hg; exact no_implicit_lambda% _root_.P2M_Sol_051c2eb6f48b45409e4b97c241abb6b9.solution)
    | (revert X Y Z f g hf hg; exact _root_.P2M_Sol_051c2eb6f48b45409e4b97c241abb6b9.solution)
    | (apply _root_.P2M_Sol_051c2eb6f48b45409e4b97c241abb6b9.solution <;> assumption)
    | exact _root_.P2M_Sol_051c2eb6f48b45409e4b97c241abb6b9.solution
    | (intros; apply _root_.P2M_Sol_051c2eb6f48b45409e4b97c241abb6b9.solution <;> assumption)
