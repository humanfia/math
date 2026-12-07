import Submission.P2M.Sol_c3e4b9f9a9c34b93b459d5e1da945e14
import Submission.Definitions.Def_Geometry_Equichordal_CurrentImageGermQuotient
import Mathlib.Topology.Maps.Basic

open Geometry.Equichordal Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.currentImageGermQuotient_open_projection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f)
    (hlocal : ∀ a b, pointedImageGerm f a = pointedImageGerm f b →
      ∃ U V : Set X, IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
        ∀ x ∈ U, ∀ y ∈ V, f x = f y →
          pointedImageGerm f x = pointedImageGerm f y) :
    IsOpenQuotientMap (currentImageGermQuotientMap f) ∧
      Continuous (currentImageGermProjection f) ∧
      range (currentImageGermProjection f) = range f ∧
      (∀ p : CurrentImageGermQuotient f, ∃ W : Set (CurrentImageGermQuotient f),
        IsOpen W ∧ p ∈ W ∧ InjOn (currentImageGermProjection f) W) ∧
      (∀ a, pointedImageGerm (currentImageGermProjection f)
        (currentImageGermQuotientMap f a) = pointedImageGerm f a) := by
  first
    | (revert X Y f hf hlocal; exact @_root_.P2M_Sol_c3e4b9f9a9c34b93b459d5e1da945e14.solution)
    | (revert X Y f hf hlocal; exact no_implicit_lambda% _root_.P2M_Sol_c3e4b9f9a9c34b93b459d5e1da945e14.solution)
    | (revert X Y f hf hlocal; exact _root_.P2M_Sol_c3e4b9f9a9c34b93b459d5e1da945e14.solution)
    | (apply _root_.P2M_Sol_c3e4b9f9a9c34b93b459d5e1da945e14.solution <;> assumption)
    | exact _root_.P2M_Sol_c3e4b9f9a9c34b93b459d5e1da945e14.solution
    | (intros; apply _root_.P2M_Sol_c3e4b9f9a9c34b93b459d5e1da945e14.solution <;> assumption)
