import Submission.P2M.Sol_363b848f81204f5584031031299b7f55
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Topology.Maps.Basic

open Geometry.Equichordal Set Filter Topology Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.pointedImageGerm_primitive_product_composition {X M N A B : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
    (P : M → A) (Q : N → B) (π : X → M × N)
    (hP : ∀ a, ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ InjOn P U)
    (hQ : ∀ b, ∃ V : Set N, IsOpen V ∧ b ∈ V ∧ InjOn Q V)
    (hPg : Injective (pointedImageGerm P))
    (hQg : Injective (pointedImageGerm Q))
    (hπ : Continuous π)
    (hπlocal : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn π U)
    (hπg : Injective (pointedImageGerm π))
    (hfst : IsOpenMap (fun x => (π x).1))
    (hsnd : IsOpenMap (fun x => (π x).2)) :
    (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      InjOn (fun x => (P (π x).1, Q (π x).2)) U) ∧
    Injective (pointedImageGerm (fun x => (P (π x).1, Q (π x).2))) := by
  first
    | (revert X M N A B P Q π hP hQ hPg hQg hπ hπlocal hπg hfst hsnd; exact @_root_.P2M_Sol_363b848f81204f5584031031299b7f55.solution)
    | (revert X M N A B P Q π hP hQ hPg hQg hπ hπlocal hπg hfst hsnd; exact no_implicit_lambda% _root_.P2M_Sol_363b848f81204f5584031031299b7f55.solution)
    | (revert X M N A B P Q π hP hQ hPg hQg hπ hπlocal hπg hfst hsnd; exact _root_.P2M_Sol_363b848f81204f5584031031299b7f55.solution)
    | (apply _root_.P2M_Sol_363b848f81204f5584031031299b7f55.solution <;> assumption)
    | exact _root_.P2M_Sol_363b848f81204f5584031031299b7f55.solution
    | (intros; apply _root_.P2M_Sol_363b848f81204f5584031031299b7f55.solution <;> assumption)
